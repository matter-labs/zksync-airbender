module
public import Slop.RV.Link
public import Image
public import Slop.RV.Code.COEFFS
public import Slop.RV.Code.COEFFS4
public import Slop.RV.Code.add_mod
public import Slop.RV.Code.blake2s_compress
public import Slop.RV.Code.combine
public import Slop.RV.Code.double
public import Slop.RV.Code.ext4_horner
public import Slop.RV.Code.ext4_mul_add
public import Slop.RV.Code.ext4_poly
public import Slop.RV.Code.finish_error
public import Slop.RV.Code.finish_success
public import Slop.RV.Code.finish_success_extended
public import Slop.RV.Code.fs_check
public import Slop.RV.Code.inc
public import Slop.RV.Code.init
public import Slop.RV.Code.main
public import Slop.RV.Code.memcpy
public import Slop.RV.Code.merkle_check
public import Slop.RV.Code.merkle_step
public import Slop.RV.Code.mul_mod
public import Slop.RV.Code.poly_eval
public import Slop.RV.Code.start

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
