module
public import Proof.Block.ParSym
public import Proof.RV.Code.blake2s_compress
public import Proof.RV.Blake.BlockStates

@[expose] public section

/-! Part 5 of `blake2s_compress`'s symbolic run (`Block.lean`): its kernel check, from the previous boundary state. -/

namespace RV
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

sym_part Blake 240 5 := Code.blake2s_compress

end RV
