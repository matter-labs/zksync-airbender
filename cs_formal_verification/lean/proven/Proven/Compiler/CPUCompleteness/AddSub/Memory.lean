module
import all Mathlib.Data.List.Sort
public import Proven.Compiler.CPUCompleteness.AddSub.DecoderView
public import Proven.Trace.Construction.RegisterPorts

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.AddSub
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

private theorem alias0 : equal
    (add (atom (⟨38,by decide⟩ : Fin 137)) (negate (atom ⟨6,by decide⟩)))
    (relations[26]'(by change 26 < 120; decide)) = true := by kernel_rfl
private theorem alias1 : equal (atom (⟨39,by decide⟩ : Fin 137))
    (relations[27]'(by change 27 < 120; decide)) = true := by kernel_rfl
private theorem alias2 : equal
    (add (atom (⟨44,by decide⟩ : Fin 137)) (negate (atom ⟨7,by decide⟩)))
    (relations[28]'(by change 28 < 120; decide)) = true := by kernel_rfl
private theorem alias3 : equal (atom (⟨45,by decide⟩ : Fin 137))
    (relations[29]'(by change 29 < 120; decide)) = true := by kernel_rfl

theorem address_aliases (logical : Nat → F) (active : logical 4 = 1)
    (inactive : ∀ i, 20 ≤ i → i < 30 → logical i = 0)
    (holds : ∀ e ∈ Airbender.Compiler.CPUCompleteness.AddSub.source,
      e.eval (Verification.environment logical) = 0) :
    logical 38 = logical 6 ∧ logical 39 = 0 ∧ logical 44 = logical 7 ∧ logical 45 = 0 := by
  have accepted := source_satisfied logical active inactive holds
  have first := (equal_sound alias0 (fun i : Fin 137 => logical i.val)).trans
    (accepted _ (List.getElem_mem (n := 26) (by change 26 < 120; decide)))
  have second := (equal_sound alias1 (fun i : Fin 137 => logical i.val)).trans
    (accepted _ (List.getElem_mem (n := 27) (by change 27 < 120; decide)))
  have third := (equal_sound alias2 (fun i : Fin 137 => logical i.val)).trans
    (accepted _ (List.getElem_mem (n := 28) (by change 28 < 120; decide)))
  have fourth := (equal_sound alias3 (fun i : Fin 137 => logical i.val)).trans
    (accepted _ (List.getElem_mem (n := 29) (by change 29 < 120; decide)))
  simp only [evaluate_add,evaluate_atom,evaluate_negate] at first second third fourth
  exact ⟨sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using first),second,
    sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using third),fourth⟩

theorem projected_steps (logical : Nat → F) (second : logical 38 = logical 6) (third : logical 44 = logical 7) :
    (Airbender.AddSub.importedConstraintsMemoryPorts.toList.map fun port =>
      (readToken (project logical) port,writeToken Airbender.AddSub.importedConstraintsTraceColumns (project logical) port)) =
      Construction.RegisterPorts.steps logical := by
  simp [Airbender.AddSub.importedConstraintsMemoryPorts,Airbender.AddSub.importedConstraintsTraceColumns,
    readToken,writeToken,MemoryAddress.code,MemoryPort.readCode,MemoryPort.writeCode,
    WordColumns.code,WordColumns.evaluate,pairCode,rawPair,Construction.RegisterPorts.steps,
    Construction.RegisterPorts.address,Construction.RegisterPorts.wordCode,project,targetSymbol,indices,symbol,
    Airbender.Expression.eval,Verification.environment,second,third]

theorem memory_projection (logical : Nat → F) (active : logical 4 = 1)
    (inactive : ∀ i, 20 ≤ i → i < 30 → logical i = 0)
    (holds : ∀ e ∈ Airbender.Compiler.CPUCompleteness.AddSub.source,
      e.eval (Verification.environment logical) = 0) :
    (⟨.addSub,project logical⟩ : Row babyBearModulus PooledFamily).memorySteps =
      (⟨.machine,logical⟩ : Row babyBearModulus UnifiedFamily).memorySteps := by
  obtain ⟨second,secondHi,third,thirdHi⟩ := address_aliases logical active inactive holds
  change (Airbender.AddSub.importedConstraintsMemoryPorts.toList.map (fun port =>
    (readToken (project logical) port,writeToken Airbender.AddSub.importedConstraintsTraceColumns (project logical) port))) =
    (UnifiedReduced.importedConstraintsMemoryPorts.toList.map (fun port =>
    (readToken logical port,writeToken UnifiedReduced.importedConstraintsTraceColumns logical port)))
  rw [Construction.RegisterPorts.imported_steps logical (inactive 28 (by decide) (by decide))
    (inactive 29 (by decide) (by decide)) secondHi thirdHi]
  exact projected_steps logical second third

theorem boundary_projection (logical : Nat → F) :
    (⟨.addSub,project logical⟩ : Row babyBearModulus PooledFamily).start =
      (⟨.machine,logical⟩ : Row babyBearModulus UnifiedFamily).start ∧
    (⟨.addSub,project logical⟩ : Row babyBearModulus PooledFamily).finish =
      (⟨.machine,logical⟩ : Row babyBearModulus UnifiedFamily).finish := ⟨rfl,rfl⟩

end Airbender.Compiler.CPUCompleteness.AddSub
