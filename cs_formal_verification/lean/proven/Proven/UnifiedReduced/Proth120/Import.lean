module
public import Human.Circuits.UnifiedReduced.Proth120Artifact
public import Proven.KernelRfl
import all Init.Data.Array.Basic
import all Init.Data.List.Control
import all Init.Data.Range.Basic
import all Init.Data.Repr
import all Init.Data.String.Defs
import all Init.Data.Int.Repr
import all Human.Import.Proth120

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120
set_option maxRecDepth 32768

theorem row_source_import :
    RowSource.read importedConstraintsJson = .ok importedConstraintsSource := by
  kernel_rfl

theorem layout_metadata_import :
    layoutMetadata importedConstraintsJson = .ok importedConstraintsLayoutSource := by
  kernel_rfl

end Airbender.UnifiedReduced.Proth120
