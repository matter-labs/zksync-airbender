module
public import Proven.UnifiedReduced.Proth120.InlineRows
public import Proven.Trace.ListTransport
public import Human.Trace.UnifiedReduced.Proth120Padding

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120.Inline
open Trace PaddingBoundary Compiler.NativeMemory
set_option warningAsError true
set_option maxRecDepth 32768

def Related (base next : Row proth120Modulus Kind) : Prop := ∃ extra, next = row base extra

noncomputable def fill (trace : WrapTrace) (extra : Nat → Nat → F) : WrapTrace :=
  {trace with rows := trace.rows.mapIdx fun i base => row base (extra i)}

theorem related (rows : List (Row proth120Modulus Kind)) (extra : Nat → Nat → F) :
    List.Forall₂ Related rows (rows.mapIdx fun i base => row base (extra i)) := by
  induction rows generalizing extra with
  | nil => exact .nil
  | cons base rest ih =>
    rw [List.mapIdx_cons]
    exact .cons ⟨extra 0,rfl⟩ (ih (fun i => extra (i+1)))

theorem contributions_eq {α : Type} {base next : List (Row proth120Modulus Kind)}
    (same : List.Forall₂ Related base next) (values : Row proth120Modulus Kind → List α)
    (preserved : ∀ r extra, values (row r extra) = values r) :
    contributions base (fun r => r.assignment r.columns.execute) values =
      contributions next (fun r => r.assignment r.columns.execute) values := by
  apply ListTransport.flatMap_eq same
  intro a b paired
  obtain ⟨extra,rfl⟩ := paired
  change (values a).map (contribution (a.assignment a.columns.execute)) =
    (values (row a extra)).map (contribution ((row a extra).assignment (row a extra).columns.execute))
  rw [row_execute,preserved]

theorem masked_eq (trace : WrapTrace) (extra : Nat → Nat → F)
    (state : PCState.State proth120Modulus) (boundary : List (MemoryToken proth120Modulus))
    (pc : Row proth120Modulus Kind → PCState.State proth120Modulus)
    (ports : Row proth120Modulus Kind → List (MemoryToken proth120Modulus))
    (pcSame : ∀ r e, pc (row r e) = pc r) (portSame : ∀ r e, ports (row r e) = ports r) :
    maskedTokens (fill trace extra) state boundary pc ports = maskedTokens trace state boundary pc ports := by
  have states := contributions_eq (related trace.rows extra) (fun r => [stateToken (pc r)])
    (fun r e => congrArg (fun x => [stateToken x]) (pcSame r e))
  have memory := contributions_eq (related trace.rows extra) ports portSame
  dsimp only [maskedTokens,fill]
  rw [←states,←memory]

theorem active_related (trace : WrapTrace) (extra : Nat → Nat → F) :
    List.Forall₂ Related (active trace).rows (active (fill trace extra)).rows := by
  apply ListTransport.filter (related trace.rows extra)
  intro a b paired
  obtain ⟨extra,rfl⟩ := paired
  rfl

theorem populate {trace initial cells} (inputs : PaddedInputs trace initial cells) (extra : Nat → Nat → F) :
    PaddedInputs (fill trace extra) initial cells := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨inputs.image, inputs.distinct, inputs.aligned, inputs.pc,
      ⟨inputs.clocks.initial,inputs.clocks.aligned,inputs.clocks.memory⟩, inputs.setup, ?_⟩
    apply ListTransport.stream (active_related trace extra) Row.clock Row.clock isRead isRead
      (fun r => (wordAt r.assignment 50).toBitVec) (fun r => (wordAt r.assignment 50).toBitVec)
      (fun a b h => ?_) (fun a b h => ?_) (fun a b h => ?_) initial.input inputs.stream
    all_goals obtain ⟨e,rfl⟩ := h; rfl
  · rw [masked_eq trace extra _ _ Row.finish Row.writes row_finish row_writes,
      masked_eq trace extra _ _ Row.start Row.reads row_start row_reads]
    exact inputs.permutation
  · intro next member
    obtain ⟨base,present,e,rfl⟩ := ListTransport.mem_right (related trace.rows extra) member
    have old := inputs.rows base present
    exact ⟨old.1,evidence e old.2⟩

theorem length_fill (trace : WrapTrace) (extra : Nat → Nat → F) :
    (fill trace extra).rows.length = trace.rows.length := by simp [fill]

theorem active_length_fill (trace : WrapTrace) (extra : Nat → Nat → F) :
    (active (fill trace extra)).rows.length = (active trace).rows.length :=
  (ListTransport.length_eq (active_related trace extra)).symm

theorem reads_fill (trace : WrapTrace) (extra : Nat → Nat → F) :
    ExternalStream.count isRead (active (fill trace extra)).rows = ExternalStream.count isRead (active trace).rows := by
  apply Eq.symm
  apply ListTransport.filter_length (active_related trace extra)
  intro a b paired
  obtain ⟨e,rfl⟩ := paired
  rfl

end Airbender.UnifiedReduced.Proth120.Inline
