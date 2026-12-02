module
import all Mathlib.Data.List.Sort
public import Proven.Blake2G.Construction.Data
public import Proven.KernelRfl

@[expose] public section
namespace Airbender.Blake2G.Construction
open Trace.Construction
set_option warningAsError true
set_option maxRecDepth 32768

theorem assertion_scope : (equations.take 23).all (WorkerClock.expressionScope 83 9) = true := by kernel_rfl

theorem core_lookup_scope : coreLookups.all (WorkerClock.lookupScope 83 9) = true := by kernel_rfl

theorem clock_tail_scope : (clockLookups.drop 19).all (WorkerClock.lookupScope 83 9) = true := by kernel_rfl

theorem borrow_shapes : equations.drop 23 =
    (List.range 9).map (fun j => (Templates.flag (83+3*j+2) : Expression (ZMod babyBearModulus))) := by
  kernel_rfl

end Airbender.Blake2G.Construction
