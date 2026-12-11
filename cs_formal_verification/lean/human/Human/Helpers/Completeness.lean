module
public import Human.Helpers.Properties

@[expose] public section
namespace Airbender.Properties

/-- Every transition allowed by the specification has a satisfying circuit witness. -/
def Completeness {Input Output Witness : Type} (circuit : Input → Output → Witness → Prop)
    (spec : Input → Output → Prop) : Prop :=
  ∀ input output, spec input output → ∃ witness, circuit input output witness

end Airbender.Properties
