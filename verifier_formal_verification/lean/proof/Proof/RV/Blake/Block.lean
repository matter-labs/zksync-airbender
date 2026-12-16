module
public import Proof.RV.Code.blake2s_compress
public import Proof.Block.ParSym
public import Proof.RV.Blake.BlockStates
public import Proof.RV.Blake.BlockP1
public import Proof.RV.Blake.BlockP2
public import Proof.RV.Blake.BlockP3
public import Proof.RV.Blake.BlockP4
public import Proof.RV.Blake.BlockP5
public import Proof.RV.Blake.BlockP6

@[expose] public section

/-! `blake2s_compress` (the verifier's `Blake2RoundFunctionEvaluator`, baseline, 7 rounds, fully unrolled): the
symbolic run of its body, in six parts (`BlockP1` … `BlockP6`, checked in parallel) and the glue `sym_glue`. -/

namespace RV
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

sym_glue Blake 240 := Code.blake2s_compress

end RV
