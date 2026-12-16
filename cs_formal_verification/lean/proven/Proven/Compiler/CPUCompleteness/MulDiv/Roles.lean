module
public import Proven.Compiler.CPUCompleteness.MulDiv.Natural
public import Proven.Compiler.CPUCompleteness.MulDiv.Retained

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem role45 (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    assignment mode s args 45 = ((low mode args).lo : F) := by
  change ((mode.flag 0 : Nat) : F)*((output mode args).lo : F)+((mode.flag 1 : Nat) : F)*((extra mode args).lo : F)+(((mode.flag 2 : Nat) : F)+((mode.flag 3 : Nat) : F))*((args.left.toNat%65536 : Nat) : F) = _
  have ld := low_division .divu args rfl
  have lr := low_division .remu args rfl
  have hd := high_division .divu args rfl
  have hr := high_division .remu args rfl
  have qm := qword_multiplication .mul args rfl
  have qh := qword_multiplication .mulhu args rfl
  have rm := rword_multiplication .mul args rfl
  have rh := rword_multiplication .mulhu args rfl
  cases mode
  all_goals norm_num [Mode.flag,output,extra,ld,lr,hd,hr,qm,qh,rm,rh,
    dword,Word.ofBitVec,limbBase,Nat.cast_zero,Nat.cast_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,
    zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]

theorem role46 (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    assignment mode s args 46 = ((low mode args).hi : F) := by
  change ((mode.flag 0 : Nat) : F)*((output mode args).hi : F)+((mode.flag 1 : Nat) : F)*((extra mode args).hi : F)+(((mode.flag 2 : Nat) : F)+((mode.flag 3 : Nat) : F))*((args.left.toNat/65536 : Nat) : F) = _
  have ld := low_division .divu args rfl
  have lr := low_division .remu args rfl
  have hd := high_division .divu args rfl
  have hr := high_division .remu args rfl
  have qm := qword_multiplication .mul args rfl
  have qh := qword_multiplication .mulhu args rfl
  have rm := rword_multiplication .mul args rfl
  have rh := rword_multiplication .mulhu args rfl
  cases mode
  all_goals norm_num [Mode.flag,output,extra,ld,lr,hd,hr,qm,qh,rm,rh,
    dword,Word.ofBitVec,limbBase,Nat.cast_zero,Nat.cast_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,
    zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]

theorem role47 (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    assignment mode s args 47 = ((high mode args).lo : F) := by
  change ((mode.flag 1 : Nat) : F)*((output mode args).lo : F)+((mode.flag 0 : Nat) : F)*((extra mode args).lo : F) = _
  have ld := low_division .divu args rfl
  have lr := low_division .remu args rfl
  have hd := high_division .divu args rfl
  have hr := high_division .remu args rfl
  have qm := qword_multiplication .mul args rfl
  have qh := qword_multiplication .mulhu args rfl
  have rm := rword_multiplication .mul args rfl
  have rh := rword_multiplication .mulhu args rfl
  cases mode
  all_goals norm_num [Mode.flag,output,extra,ld,lr,hd,hr,qm,qh,rm,rh,
    dword,Word.ofBitVec,limbBase,Nat.cast_zero,Nat.cast_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,
    zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]

theorem role48 (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    assignment mode s args 48 = ((high mode args).hi : F) := by
  change ((mode.flag 1 : Nat) : F)*((output mode args).hi : F)+((mode.flag 0 : Nat) : F)*((extra mode args).hi : F) = _
  have ld := low_division .divu args rfl
  have lr := low_division .remu args rfl
  have hd := high_division .divu args rfl
  have hr := high_division .remu args rfl
  have qm := qword_multiplication .mul args rfl
  have qh := qword_multiplication .mulhu args rfl
  have rm := rword_multiplication .mul args rfl
  have rh := rword_multiplication .mulhu args rfl
  cases mode
  all_goals norm_num [Mode.flag,output,extra,ld,lr,hd,hr,qm,qh,rm,rh,
    dword,Word.ofBitVec,limbBase,Nat.cast_zero,Nat.cast_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,
    zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]

theorem role49 (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    assignment mode s args 49 = ((qword mode args).lo : F) := by
  change (((mode.flag 0 : Nat) : F)+((mode.flag 1 : Nat) : F))*((args.left.toNat%65536 : Nat) : F)+((mode.flag 2 : Nat) : F)*((output mode args).lo : F)+((mode.flag 3 : Nat) : F)*((extra mode args).lo : F) = _
  have ld := low_division .divu args rfl
  have lr := low_division .remu args rfl
  have hd := high_division .divu args rfl
  have hr := high_division .remu args rfl
  have qm := qword_multiplication .mul args rfl
  have qh := qword_multiplication .mulhu args rfl
  have rm := rword_multiplication .mul args rfl
  have rh := rword_multiplication .mulhu args rfl
  cases mode
  all_goals norm_num [Mode.flag,output,extra,ld,lr,hd,hr,qm,qh,rm,rh,
    dword,Word.ofBitVec,limbBase,Nat.cast_zero,Nat.cast_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,
    zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]

theorem role50 (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    assignment mode s args 50 = ((qword mode args).hi : F) := by
  change (((mode.flag 0 : Nat) : F)+((mode.flag 1 : Nat) : F))*((args.left.toNat/65536 : Nat) : F)+((mode.flag 2 : Nat) : F)*((output mode args).hi : F)+((mode.flag 3 : Nat) : F)*((extra mode args).hi : F) = _
  have ld := low_division .divu args rfl
  have lr := low_division .remu args rfl
  have hd := high_division .divu args rfl
  have hr := high_division .remu args rfl
  have qm := qword_multiplication .mul args rfl
  have qh := qword_multiplication .mulhu args rfl
  have rm := rword_multiplication .mul args rfl
  have rh := rword_multiplication .mulhu args rfl
  cases mode
  all_goals norm_num [Mode.flag,output,extra,ld,lr,hd,hr,qm,qh,rm,rh,
    dword,Word.ofBitVec,limbBase,Nat.cast_zero,Nat.cast_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,
    zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]

theorem role51 (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    assignment mode s args 51 = ((rword mode args).lo : F) := by
  change ((mode.flag 2 : Nat) : F)*((extra mode args).lo : F)+((mode.flag 3 : Nat) : F)*((output mode args).lo : F) = _
  have ld := low_division .divu args rfl
  have lr := low_division .remu args rfl
  have hd := high_division .divu args rfl
  have hr := high_division .remu args rfl
  have qm := qword_multiplication .mul args rfl
  have qh := qword_multiplication .mulhu args rfl
  have rm := rword_multiplication .mul args rfl
  have rh := rword_multiplication .mulhu args rfl
  cases mode
  all_goals norm_num [Mode.flag,output,extra,ld,lr,hd,hr,qm,qh,rm,rh,
    dword,Word.ofBitVec,limbBase,Nat.cast_zero,Nat.cast_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,
    zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]

theorem role52 (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    assignment mode s args 52 = ((rword mode args).hi : F) := by
  change ((mode.flag 2 : Nat) : F)*((extra mode args).hi : F)+((mode.flag 3 : Nat) : F)*((output mode args).hi : F) = _
  have ld := low_division .divu args rfl
  have lr := low_division .remu args rfl
  have hd := high_division .divu args rfl
  have hr := high_division .remu args rfl
  have qm := qword_multiplication .mul args rfl
  have qh := qword_multiplication .mulhu args rfl
  have rm := rword_multiplication .mul args rfl
  have rh := rword_multiplication .mulhu args rfl
  cases mode
  all_goals norm_num [Mode.flag,output,extra,ld,lr,hd,hr,qm,qh,rm,rh,
    dword,Word.ofBitVec,limbBase,Nat.cast_zero,Nat.cast_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,
    zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]

theorem role53 (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    assignment mode s args 53 = ((dword args).lo : F) := by
  change (((mode.flag 0 : Nat) : F)+((mode.flag 1 : Nat) : F)+(((mode.flag 2 : Nat) : F)+((mode.flag 3 : Nat) : F)))*((args.right.toNat%65536 : Nat) : F) = _
  have ld := low_division .divu args rfl
  have lr := low_division .remu args rfl
  have hd := high_division .divu args rfl
  have hr := high_division .remu args rfl
  have qm := qword_multiplication .mul args rfl
  have qh := qword_multiplication .mulhu args rfl
  have rm := rword_multiplication .mul args rfl
  have rh := rword_multiplication .mulhu args rfl
  cases mode
  all_goals norm_num [Mode.flag,output,extra,ld,lr,hd,hr,qm,qh,rm,rh,
    dword,Word.ofBitVec,limbBase,Nat.cast_zero,Nat.cast_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,
    zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]

theorem role54 (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    assignment mode s args 54 = ((dword args).hi : F) := by
  change (((mode.flag 0 : Nat) : F)+((mode.flag 1 : Nat) : F)+(((mode.flag 2 : Nat) : F)+((mode.flag 3 : Nat) : F)))*((args.right.toNat/65536 : Nat) : F) = _
  have ld := low_division .divu args rfl
  have lr := low_division .remu args rfl
  have hd := high_division .divu args rfl
  have hr := high_division .remu args rfl
  have qm := qword_multiplication .mul args rfl
  have qh := qword_multiplication .mulhu args rfl
  have rm := rword_multiplication .mul args rfl
  have rh := rword_multiplication .mulhu args rfl
  cases mode
  all_goals norm_num [Mode.flag,output,extra,ld,lr,hd,hr,qm,qh,rm,rh,
    dword,Word.ofBitVec,limbBase,Nat.cast_zero,Nat.cast_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,
    zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero]

theorem role_values (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    let w := assignment mode s args
    w 45 = ((low mode args).lo : F) ∧ w 46 = ((low mode args).hi : F) ∧
    w 47 = ((high mode args).lo : F) ∧ w 48 = ((high mode args).hi : F) ∧
    w 49 = ((qword mode args).lo : F) ∧ w 50 = ((qword mode args).hi : F) ∧
    w 51 = ((rword mode args).lo : F) ∧ w 52 = ((rword mode args).hi : F) ∧
    w 53 = ((dword args).lo : F) ∧ w 54 = ((dword args).hi : F) :=
  ⟨role45 mode s args,role46 mode s args,role47 mode s args,role48 mode s args,role49 mode s args,role50 mode s args,role51 mode s args,role52 mode s args,role53 mode s args,role54 mode s args⟩

end Airbender.Compiler.CPUCompleteness.MulDiv
