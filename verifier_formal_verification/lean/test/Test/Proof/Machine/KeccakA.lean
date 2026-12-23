module
public import Test.Proof.Machine.Delegations
public import Proof.Deleg.Vectors

@[expose] public section

/-! Keccak-f[1600] of the lanes of `Expected.keccak`'s runs, rounds 0 … 11, evaluated in the kernel: the states
after round 12 (`keccakMid0`, `keccakMid1`, computed once). Rounds 12 … 23 are in `KeccakB.lean` (the module
budget). -/

namespace RV.Checks
open Spec

def keccakMid0 : Vector Lane 25 :=
  #v[0x18074ec40e71cb62, 0xc39d1798766b81cb, 0xb139f0d0a2a524c9, 0x377fc38b5f526083, 0x41aa2ec1411b2cbc,
    0x571a4d5d7dba597e, 0xf524255bbf9905ae, 0x104a40989c6e0591, 0xcf983d9592266f53, 0x80faf3943248f8c3,
    0x38335a2b2e0c7608, 0xdbd8ad28c1cc7a5d, 0x38982062ed905f7e, 0x90a50396541c881f, 0xb9d7d32bff3af3af,
    0x8d67281154885c02, 0x01cf6e166172a14a, 0x047bcb41dffadf76, 0x108583d8607a374e, 0x44f4b6eb94d840ea,
    0xb23e67eb73fb048f, 0x3b11e0078537ab61, 0xab8186d211af701f, 0x897ea8df14f95dbe, 0x9cc6a85f8c684c57]

def keccakMid1 : Vector Lane 25 :=
  #v[0x86f5df5cb7dc4db8, 0x2b80b1af3a1a0148, 0xc5ea0ab04e2a0a16, 0x53623548db82806c, 0x263a9c0e6671c3a9,
    0x17eab99c481cdc14, 0x45a13c2f36a36d22, 0xb046c0e6dcac77bb, 0x68e4d295a6db0581, 0x2b30e8d50d99a3dd,
    0xee5899040fedd401, 0xbfe0205809321c79, 0x8446a46bc8eb4ee6, 0x5fb569f659e28f6e, 0x0c723c88397cb806,
    0xee03b74feb39311c, 0x849f76e8693bc5bb, 0xc941884137144850, 0x122a7059aff60bd6, 0x4798c1651ddc8578,
    0x31a81a36fafcfef7, 0xad7dda7002e513ef, 0xc5966b339dad9c3a, 0x40a4e32ae66b452f, 0x5ecdb9507e5019ec]

theorem keccak_first0 : keccakRounds ((List.finRange 24).take 12)
    (readLanes (wordsAtBase (Expected.keccak[0]'(by decide)).1) base 25) = keccakMid0 := by
  decide +kernel

theorem keccak_first1 : keccakRounds ((List.finRange 24).take 12)
    (readLanes (wordsAtBase (Expected.keccak[1]'(by decide)).1) base 25) = keccakMid1 := by
  decide +kernel

end RV.Checks
