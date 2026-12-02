module
public import Proven.Compiler.CPUCompleteness.Jump.Native
public import Human.Compiler.NativeFixedRows

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- The full table reads no bit below the second operand's sign bit. -/
theorem conditional_truncate (key : Nat) :
    Verification.conditionalValue key = Verification.conditionalValue (key/32768*32768) := by
  have d1 : key/32768*32768/32768 = key/32768 := by omega
  have d2 : key/32768*32768/65536 = key/65536 := by omega
  have d4 : key/32768*32768/131072 = key/131072 := by omega
  have d8 : key/32768*32768/262144 = key/262144 := by omega
  have d16 : key/32768*32768/524288 = key/524288 := by omega
  unfold Verification.conditionalValue
  rw [d1,d2,d4,d8,d16]

theorem conditional_key (key : Nat) (bound : key < 128) : UnifiedReduced.Setup.conditionalKey key = key*32768 := by
  unfold UnifiedReduced.Setup.conditionalKey
  omega

def fullKey (rightHigh signFirst unsignedLess equal tag : Nat) : Nat :=
  rightHigh+65536*signFirst+131072*unsignedLess+262144*equal+524288*tag

def shortKey (rightHigh signFirst unsignedLess equal tag : Nat) : Nat :=
  rightHigh/32768+2*signFirst+4*unsignedLess+8*equal+16*tag

theorem fullKey_bound (r a b z t : Nat) (hr : r < 65536) (ha : a < 2) (hb : b < 2) (hz : z < 2) (ht : t < 8) :
    fullKey r a b z t < 4194304 := by unfold fullKey; omega

theorem shortKey_bound (r a b z t : Nat) (hr : r < 65536) (ha : a < 2) (hb : b < 2) (hz : z < 2) (ht : t < 8) :
    shortKey r a b z t < 128 := by unfold shortKey; omega

/-- The native full key and the unified compact key resolve the same condition. -/
theorem conditional_bridge (r a b z t : Nat) (hr : r < 65536) (ha : a < 2) (hb : b < 2) (hz : z < 2) (ht : t < 8) :
    Verification.conditionalValue (fullKey r a b z t) =
      Verification.conditionalValue (UnifiedReduced.Setup.conditionalKey (shortKey r a b z t)) := by
  have divided : fullKey r a b z t/32768 = shortKey r a b z t := by unfold fullKey shortKey; omega
  rw [conditional_key _ (shortKey_bound r a b z t hr ha hb hz ht),← divided]
  exact conditional_truncate _

end Airbender.Compiler.CPUCompleteness.Jump
