module
public import Proven.Bigint.Construction.Completeness
public import Proven.Bigint.Construction.NativeScalar
public import Proven.Compiler.WorkerWitnesses.Common

@[expose] public section
namespace Airbender.Bigint.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Arbitrary operands, any supported opcode/carry and a valid clock frame
    construct every native bigint gate, placement and actual public query. -/
noncomputable def native (args : Arguments) (valid : Valid args) : Compiler.WorkerCertificate :=
  Compiler.WorkerWitnesses.ofExtension .bigint (assignment args) (native_scalar args)
    (fun physical placement => Compiler.WorkerConstraints.Bigint.arguments_of_description physical _ placement
      (source_holds args valid))
    (execute_value args)

theorem native_family (args : Arguments) (valid : Valid args) : (native args valid).family = .bigint := rfl

theorem native_assignment (args : Arguments) (valid : Valid args) :
    (native args valid).assignment = assignment args := rfl

end Airbender.Bigint.Construction
