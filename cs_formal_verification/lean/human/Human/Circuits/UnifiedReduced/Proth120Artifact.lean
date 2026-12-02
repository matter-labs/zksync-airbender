module
public import Human.Import.Exec.Proth120Rows

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120

import_json importedConstraintsJson from
  "../../circuit_defs/unrolled_circuits/unified_reduced_machine_proth120_2_21/generated/layout.json"

set_option maxRecDepth 8192 in
import_proth120_rows importedConstraints importedLayout from
  "../../circuit_defs/unrolled_circuits/unified_reduced_machine_proth120_2_21/generated/layout.json"

/-- The emitted Clean row and window/port descriptors are the interpretations of the four
    source JSON sections and their placement, memory and inline gate geometry projection. -/
def ArtifactImportClaim : Prop :=
  RowSource.read importedConstraintsJson = .ok importedConstraintsSource ∧
  layoutMetadata importedConstraintsJson = .ok importedConstraintsLayoutSource ∧
  (∀ (setup : Table (ZMod proth120Modulus) (fields 10)),
    importedConstraintsSource.operations importedConstraintsLayoutSource.geometry setup =
      .ok (importedConstraints setup, importedConstraintsTimestampLookups)) ∧
  Circuit.initsTeardownsLayout importedConstraintsLayoutSource.geometry false = .ok importedLayout ∧
  Circuit.traceColumns importedConstraintsLayoutSource.geometry = .ok importedConstraintsTraceColumns ∧
  Circuit.memoryPorts importedConstraintsLayoutSource.geometry = .ok importedConstraintsMemoryPorts ∧
  Circuit.decoderColumns importedConstraintsLayoutSource.geometry = .ok importedConstraintsDecoderColumns

end Airbender.UnifiedReduced.Proth120
