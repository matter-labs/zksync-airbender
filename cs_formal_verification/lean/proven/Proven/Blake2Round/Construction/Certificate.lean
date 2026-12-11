module
import all Mathlib.Data.List.Sort
public import Proven.Blake2Round.Construction.Data
public import Proven.KernelRfl

@[expose] public section
namespace Airbender.Blake2Round.Construction
open Trace.Construction
set_option warningAsError true
set_option maxRecDepth 32768

theorem assertion_scope : (equations.take 177).all (WorkerClock.expressionScope 632 43) = true := by kernel_rfl

theorem core_lookup_scope : coreLookups.all (WorkerClock.lookupScope 632 43) = true := by kernel_rfl

theorem clock_tail_scope : (clockLookups.drop 87).all (WorkerClock.lookupScope 632 43) = true := by kernel_rfl

theorem borrow_shapes : equations.drop 177 =
    (List.range 43).map (fun j => (Templates.flag (632+3*j+2) : Expression (ZMod babyBearModulus))) := by
  kernel_rfl

end Airbender.Blake2Round.Construction
