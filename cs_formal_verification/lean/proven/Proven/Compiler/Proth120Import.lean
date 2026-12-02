module
public import Human.Compiler.Proth120Native
public import Proven.KernelRfl
import all Init.Data.Range.Basic
import all Init.Data.Repr
import all Init.Data.String.Defs
import all Init.Data.Int.Repr
import all Human.Import.Proth120Native

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120

set_option maxRecDepth 32768 in
theorem native_import_projection : NativeImportClaim := by
  unfold NativeImportClaim
  kernel_rfl

end Airbender.UnifiedReduced.Proth120
