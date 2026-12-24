module
public import Proven.Trace.Construction.RegisterPathPublic

@[expose] public section
namespace Airbender.Trace.Construction.RegisterRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

noncomputable def trace (initial after : RV.State) (image last : TimedMemory.Image)
    (time finalTime : Nat) (rows : List (Row proth120Modulus Proth120.Kind)) : Proth120.WrapTrace where
  rows := rows
  rom := Proth120.tableWith (ROM.wordsRV initial)
  initial := PCState.boundary initial.pc (Clock.encode time)
  terminal := PCState.boundary after.pc (Clock.encode finalTime)
  initialMemory := Witness.registerCells.map (token (TimedMemory.nativeImage image))
  terminalMemory := Witness.registerCells.map (token (TimedMemory.nativeImage last))

/-- Full native trace assembly from the constructed architectural path. -/
theorem Path.native_inputs {before image time rows after last finalTime}
    (path : Path before image time rows after last finalTime)
    (imageEq : initialImageRV (p := proth120Modulus) before Witness.registerCells =
      some (Witness.registerCells.map (token (TimedMemory.nativeImage image))))
    (fits : time < 524288 * 524288) (aligned : time % 4 = 0)
    (seedBounds : ∀ cell ∈ Witness.registerCells,
      (timeOfPair (Clock.encode (p := proth120Modulus) (image cell).1)).Bounded) :
    Proth120.NativeTraceInputs (trace before after image last time finalTime rows) before Witness.registerCells := by
  have publicRows := path.public_rows before rfl
  refine ⟨⟨imageEq, Witness.registerCells_nodup, Witness.registerCells_aligned,
    (boundary_word before.pc time).symm, ?_, rfl, ?_⟩, ?_, ?_⟩
  · refine ⟨Clock.encode_bounded time fits, ?_, ?_⟩
    · change (timeOfPair (Clock.encode (p := proth120Modulus) time)).value % 4 = 0
      rw [Clock.decode_encode time fits]
      simpa only [Timestamp.value, Nat.mod_add_div] using aligned
    · intro tok member
      obtain ⟨cell, present, rfl⟩ := List.mem_map.mp member
      exact seedBounds cell present
  · intro row member read
    have impossible := (publicRows row member).2.2.2.2
    rw [impossible] at read
    contradiction
  · simpa only [Proth120.WrapPermutation, trace, List.append_assoc] using
      (path.states.map Compiler.NativeMemory.stateToken).append path.memory
  · intro row member
    have facts := publicRows row member
    exact ⟨facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.1⟩

end Airbender.Trace.Construction.RegisterRow
