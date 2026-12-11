module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Modular.FrameConstruction.Certificate

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
set_option maxRecDepth 32768

theorem babyBear_checked (op : AddSub.Modular.Opcode) : check .babyBear op = true := by
  cases op <;> kernel_rfl

end Airbender.UnifiedReduced.Modular.FrameConstruction
