module
public import Proof.RV.Link
public import Image
public import Proof.RV.Code.COEFFS
public import Proof.RV.Code.COEFFS4
public import Proof.RV.Code.add_mod
public import Proof.RV.Code.blake2s_compress
public import Proof.RV.Code.combine
public import Proof.RV.Code.double
public import Proof.RV.Code.ext4_horner
public import Proof.RV.Code.ext4_mul_add
public import Proof.RV.Code.ext4_poly
public import Proof.RV.Code.finish_error
public import Proof.RV.Code.finish_success
public import Proof.RV.Code.finish_success_extended
public import Proof.RV.Code.fs_check
public import Proof.RV.Code.inc
public import Proof.RV.Code.init
public import Proof.RV.Code.main
public import Proof.RV.Code.memcpy
public import Proof.RV.Code.merkle_check
public import Proof.RV.Code.merkle_step
public import Proof.RV.Code.mul_mod
public import Proof.RV.Code.poly_eval
public import Proof.RV.Code.start

@[expose] public section

/-! Link check for the plain image: the code the proofs use, by address, is in the image bytes. -/

namespace RV

/-- The code pieces of the plain image, by increasing address. -/
def layoutPlain : List (Nat × List Word) := [
    (0, Code.start),
    (0x38, Code.main),
    (0x1c0, Code.blake2s_compress),
    (0x1800, Code.ext4_horner),
    (0x18a8, Code.ext4_mul_add),
    (0x1e8c, Code.ext4_poly),
    (0x20bc, Code.fs_check),
    (0x2280, Code.add_mod),
    (0x22b4, Code.mul_mod),
    (0x22f0, Code.poly_eval),
    (0x236c, Code.merkle_check),
    (0x2528, Code.merkle_step),
    (0x2648, Code.combine),
    (0x2690, Code.double),
    (0x26b4, Code.inc),
    (0x2740, Code.finish_error),
    (0x2758, Code.finish_success),
    (0x27d0, Code.finish_success_extended),
    (0x287c, Code.init),
    (0x2904, Code.memcpy),
    (0x4334, Code.COEFFS),
    (0x4334 + 0x190, Code.COEFFS4)]

set_option maxRecDepth 100000 in
theorem linked_plain : linkedFrom Image.bytes.toList 0 layoutPlain = true := by decide +kernel

/-- The image fits in ROM. -/
theorem fits_plain : Image.bytes.size ≤ ROM_END .regular := by decide +kernel

end RV
