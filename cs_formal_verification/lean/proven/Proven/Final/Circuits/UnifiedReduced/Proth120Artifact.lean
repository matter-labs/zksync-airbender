module
public import Human.Circuits.UnifiedReduced.Proth120Artifact
public import Proven.UnifiedReduced.Proth120.Import
public import Proven.KernelRfl
import all Init.Data.Array.Basic
import all Init.Data.Range.Basic

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120

set_option maxRecDepth 32768 in
theorem artifact_import : ArtifactImportClaim := by
  refine ⟨row_source_import, layout_metadata_import, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> kernel_rfl

end Airbender.UnifiedReduced.Proth120
