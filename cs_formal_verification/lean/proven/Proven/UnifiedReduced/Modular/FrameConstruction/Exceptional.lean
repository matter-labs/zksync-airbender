module
public import Proven.UnifiedReduced.Modular.FrameConstruction.Equations

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
open AddSub.Modular
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem exceptional85 (profile : Standard.Profile) (op : Opcode) (a b old : BitVec 32)
    (frame : Frame (ZMod profile.modulus)) (valid : frame.Valid profile) :
    ((FlatOperation.constraints (Standard.importedConstraints profile arithmeticSetup)).get
      ⟨85, by change 85 < 120; decide⟩).eval
      (Verification.environment (frame.apply (Construction.assignment op a b old))) = 0 := by
  op_index
  cases op <;> simp [Expression.eval, Verification.environment, Frame.apply,
    Construction.assignment, Opcode.selector]
  all_goals linear_combination valid.pcLow

theorem exceptional86 (profile : Standard.Profile) (op : Opcode) (a b old : BitVec 32)
    (frame : Frame (ZMod profile.modulus)) (valid : frame.Valid profile) :
    ((FlatOperation.constraints (Standard.importedConstraints profile arithmeticSetup)).get
      ⟨86, by change 86 < 120; decide⟩).eval
      (Verification.environment (frame.apply (Construction.assignment op a b old))) = 0 := by
  op_index
  cases op <;> simp [Expression.eval, Verification.environment, Frame.apply,
    Construction.assignment, Opcode.selector]
  all_goals linear_combination valid.pcHigh

theorem exceptional89 (profile : Standard.Profile) (op : Opcode) (a b old : BitVec 32)
    (frame : Frame (ZMod profile.modulus)) (valid : frame.Valid profile) :
    ((FlatOperation.constraints (Standard.importedConstraints profile arithmeticSetup)).get
      ⟨89, by change 89 < 120; decide⟩).eval
      (Verification.environment (frame.apply (Construction.assignment op a b old))) = 0 := by
  op_index
  simp only [Expression.eval, Verification.environment, Frame.apply]
  have h := valid.clockBoolean
  simp only [Standard.Profile.clockInv, Int.cast_neg, Int.cast_natCast] at h
  norm_num
  linear_combination h

theorem exceptional90 (profile : Standard.Profile) (op : Opcode) (a b old : BitVec 32)
    (frame : Frame (ZMod profile.modulus)) (valid : frame.Valid profile) :
    ((FlatOperation.constraints (Standard.importedConstraints profile arithmeticSetup)).get
      ⟨90, by change 90 < 120; decide⟩).eval
      (Verification.environment (frame.apply (Construction.assignment op a b old))) = 0 := by
  op_index
  simp only [Expression.eval, Verification.environment, Frame.apply]
  have h := valid.clockHigh
  simp only [Standard.Profile.clockInv, Int.cast_neg, Int.cast_natCast] at h
  norm_num
  linear_combination h

theorem exceptional116 (profile : Standard.Profile) (op : Opcode) (a b old : BitVec 32)
    (frame : Frame (ZMod profile.modulus)) (valid : frame.Valid profile) :
    ((FlatOperation.constraints (Standard.importedConstraints profile arithmeticSetup)).get
      ⟨116, by change 116 < 120; decide⟩).eval
      (Verification.environment (frame.apply (Construction.assignment op a b old))) = 0 := by
  op_index
  simp only [Expression.eval, Verification.environment, Frame.apply]
  norm_num
  simpa [sub_eq_add_neg] using valid.pcBoolean

theorem exceptional117 (profile : Standard.Profile) (op : Opcode) (a b old : BitVec 32)
    (frame : Frame (ZMod profile.modulus)) (valid : frame.Valid profile) :
    ((FlatOperation.constraints (Standard.importedConstraints profile arithmeticSetup)).get
      ⟨117, by change 117 < 120; decide⟩).eval
      (Verification.environment (frame.apply (Construction.assignment op a b old))) = 0 := by
  op_index
  simp only [Expression.eval, Verification.environment, Frame.apply]
  norm_num
  simpa [sub_eq_add_neg] using valid.borrowBoolean 0

theorem exceptional118 (profile : Standard.Profile) (op : Opcode) (a b old : BitVec 32)
    (frame : Frame (ZMod profile.modulus)) (valid : frame.Valid profile) :
    ((FlatOperation.constraints (Standard.importedConstraints profile arithmeticSetup)).get
      ⟨118, by change 118 < 120; decide⟩).eval
      (Verification.environment (frame.apply (Construction.assignment op a b old))) = 0 := by
  op_index
  simp only [Expression.eval, Verification.environment, Frame.apply]
  norm_num
  simpa [sub_eq_add_neg] using valid.borrowBoolean 1

theorem exceptional119 (profile : Standard.Profile) (op : Opcode) (a b old : BitVec 32)
    (frame : Frame (ZMod profile.modulus)) (valid : frame.Valid profile) :
    ((FlatOperation.constraints (Standard.importedConstraints profile arithmeticSetup)).get
      ⟨119, by change 119 < 120; decide⟩).eval
      (Verification.environment (frame.apply (Construction.assignment op a b old))) = 0 := by
  op_index
  simp only [Expression.eval, Verification.environment, Frame.apply]
  norm_num
  simpa [sub_eq_add_neg] using valid.borrowBoolean 2

end Airbender.UnifiedReduced.Modular.FrameConstruction
