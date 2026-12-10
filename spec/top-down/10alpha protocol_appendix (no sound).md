# Appendix — Protocol algorithms

Implementation reference: `av_gkr_compiler` at [`8c24e61e`](https://github.com/matter-labs/zksync-airbender/commit/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24).

![Algorithm map of the BabyBear and Proth120 wrapper paths through chunk verification, memory closure and terminal checks](diagrams/10-protocol-map_style-digitakt-pixel-console.svg)

See **Recursion chain** for how one proof feeds into the next.

> **Fiat–Shamir challenges**
>
> **Parameters:**
>
> - **BabyBear:** seven-round BLAKE2s with messages absorbed as raw 32-bit words. At the end of an absorption phase, the last input block is marked final and the resulting digest is the transcript seed. $E$ is BabyBear's quartic extension, with base modulus $p=2^{31}-2^{27}+1$.
> - **Proth120:** Keccak256 with field elements encoded as canonical 16-byte big-endian values and 32-bit messages, including boundary-state and Merkle-cap digest words, encoded little-endian. $E$ is the prime field with modulus $q=7\cdot2^{120}+1$. Each subsequent absorption of an encoded message $m$ updates the seed as $S\leftarrow\mathrm{Keccak256}(S\mathbin{\|}m)$.
>
> **Field elements in the proof.** For BabyBear, Verifier reads an extension-field element as four 32-bit Montgomery words in coefficient order and reduces each word modulo $p$. For Proth120, Verifier reads each packed field element as a 123-bit integer, most significant bit first, and rejects values $\ge q$.
>
> **Proof of work (PoW).** When challenge drawing requires $b$ bits of proof of work, Prover supplies a 64-bit nonce (low 32-bit word first for BabyBear, eight big-endian bytes for Proth120). To absorb the nonce, both parties hash the current transcript seed followed by the nonce. The first output word, 32 bits for BabyBear or 256 bits for Proth120, is reserved for PoW: Verifier accepts only if it has $b$ leading zero bits, and field challenges are sampled from subsequent drawn words. For Proth120 and only when sampling WHIR queries, the first 32-bit word following the 256-bit PoW digest is additionally discarded. At $b=0$, except for WHIR OOD draws (Algorithm 7, step 3.2) and WHIR sumcheck folding challenges (Algorithm 7, step 3.1.3), the nonce is still absorbed and the PoW word skipped, so every nonce passes.
>
> **Transcript flow across FullStatement.** In base/continuation mode, `FullStatement` first absorbs the final state (register values, PC and timestamps) and all chunks' memory commitments (Merkle tree caps), with circuit-family identifiers and RAM initialization/teardown window identifiers. These identify the circuit types and RAM ranges associated with the commitments. Before absorbing a Merkle-cap sequence, it zero-pads to the next block boundary; successive absorb calls otherwise concatenate without padding. The shared challenges $\mathbf{r}_{\mathrm{mem}}$ are drawn after this precommitment (Algorithms 1a and 2).
>
> Each chunk starts a fresh transcript by absorbing its window identifiers, $\mathbf{r}_{\mathrm{mem}}$, and commitments to its setup, memory and remaining witness, omitting absent witness groups (Algorithm 3a). Chunk transcripts proceed in parallel through GKR and WHIR; in the end, chunks' verified memory products are combined without further challenges.
>
> Prover prepares the memory commitments and computes the shared challenges before emitting the proof. Verifier reconstructs the memory transcript during `VerifyChunks` and authenticates the supplied challenges afterward.
>
> The `TerminalStatement` (Algorithm 1b) variant instead initializes one transcript by absorbing the final state, window identifiers, setup cap and merged memory/witness cap. After the combined memory/lookup PoW, both parties draw $\mathbf{r}_{\mathrm{mem}}$ followed by $\mathbf{r}_{\mathrm{lookup}}$ and continue that same transcript through GKR and WHIR.
>
> **Modular reduction sampling.** For BabyBear, each base-field challenge is a drawn 32-bit word reduced modulo $p$. Each extension-field challenge combines four such samples as coefficients in a fixed basis of $E$.
>
> For Proth120, let $S_0$ be the transcript seed before drawing. For each successive challenge $i\ge1$, compute $S_i=\mathrm{Keccak256}(S_{i-1})$ and reduce the first 128 bits of $S_i$, interpreted as a big-endian integer, modulo $q$. Retain $S_i$ as the seed for the next transcript operation.

---

> **Algorithm 1 — Statement verification**
>
> Algorithm 1a is the BabyBear protocol’s entry point for recursive or terminal verification. Algorithm 1b is the Proth120 protocol’s entry point for terminal verification on L1.
>
> **Algorithm 1a — FullStatement**
>
> **Configuration**
>
> Prover and Verifier use common values for the following parameters, fixed throughout the protocol:
>
> - $\mathrm{profile}\in\{\mathrm{unrolled},\mathrm{unified}\}$. Unrolled uses separate instruction-family circuits; unified uses one combined instruction-family circuit (delegation circuits stay separate).
> - $\mathrm{history\text{-}mode}\in\{\mathrm{base},\mathrm{continuation}\}$. Base starts a new program-history chain and is meant for proving application execution; continuation validates and continues an incoming chain and is meant for proving recursive Verifier execution.
> - $\mathrm{commitment\text{-}config}\in\{\mathrm{separate},\ (\mathrm{merged}\text{ or }\mathrm{merged\text{-}feeder})\text{ if }\mathrm{profile}=\mathrm{unified}\land\mathrm{history\text{-}mode}=\mathrm{continuation}\}$. Separate uses distinct Merkle trees for each chunk's memory and remaining-witness columns. Merged and merged-feeder commit both column groups under one shared Merkle tree for repeatable and final BabyBear compression, respectively. These options further impose restrictions on the WHIR (Algorithm 7) trace dimensions, LDE ratios, query counts, and PoW grinding difficulties selected for instruction circuits by Algorithm 10.
> - $\mathrm{opening\text{-}config}\in\{\mathrm{full\text{-}paths},\mathrm{pruned\text{-}paths}\}$. Full-paths sends a complete Merkle path for each opening. Pruned-paths omits sibling hashes that Verifier can reconstruct from other openings in the same tree, in the WHIR rounds specified by Algorithm 7.
> - $\mathrm{verification}\in\{\mathrm{recursive},\mathrm{terminal}\}$. Recursive forwards the application result and updated history digest in registers to the next layer. Terminal closes recursion by checking the digest against the caller's `ExpectedHistoryDigest`.
>
> **Input ($\mathrm{verification}=\mathrm{terminal}$):** `ExpectedHistoryDigest` for the program-history digest expected by the caller for this recursion path. **Output ($\mathrm{verification}=\mathrm{terminal}$):** the verified program's output $\mathbf{y}$, returned to the caller (the recursion chain uses $\mathbf{y}$ to forward the base program's result).
>
> **Protocol**
>
> 1. Prover sends `ProgramSetupCaps`, one program-dependent setup cap per instruction family selected by $\mathrm{profile}$ and $\mathrm{history\text{-}mode}$ (Algorithm 10). Each cap jointly commits to that family's committed setup columns, including any program-independent columns grouped with the program-dependent ones. Prover then sends the final RISC-V register values $x_0..x_{31}$ and timestamp limbs, then PC and timestamp limbs. The claimed final state contains 99 raw 32-bit words:
>
>    $$
>    \mathrm{fin}=\bigl((x_j,\mathrm{ts}_{j,\mathrm{lo}},\mathrm{ts}_{j,\mathrm{hi}})_{j=0}^{31},(\mathrm{pc},\mathrm{ts}_{\mathrm{pc},\mathrm{lo}},\mathrm{ts}_{\mathrm{pc},\mathrm{hi}})\bigr).
>    $$
>
>    Both parties initialize the memory transcript $T_{\mathrm{mem}}$ by absorbing $\mathrm{fin}$ in the order above, then zero-pad to fill the current input block (13 words). Verifier requires $x_0=0$.
> 2. Prover calculates and sends the claimed shared challenges:
>
>    $$
>    \mathbf{r}_{\mathrm{mem}}=(r_{\mathrm{mem},0},\ldots,r_{\mathrm{mem},5},r_{\mathrm{mem},\eta})\in E^7
>    $$
>
> 3. Run $\mathrm{VerifyChunks}(\mathtt{ProgramSetupCaps},\mathbf r_{\mathrm{mem}},T_{\mathrm{mem}})$ (Algorithm 2), obtaining the read/write products $\mathrm{RS},\mathrm{WS}\in E$ and the completed memory transcript $T_{\mathrm{mem}}$.
> 4. Prover sends the 64-bit memory-PoW nonce. Both parties absorb it into $T_{\mathrm{mem}}$, draw one 32-bit PoW word, then sample the shared challenges from subsequent words. Verifier requires at least 19 leading zero bits in the PoW word and equality between the sampled challenges and the supplied $\mathbf r_{\mathrm{mem}}$.
> 5. Run $\mathrm{CloseMemory}(\mathrm{fin},\mathbf{r}_{\mathrm{mem}},\mathrm{RS},\mathrm{WS})$ (Algorithm 8).
> 6. Run $\mathrm{UpdateProgramHistory}$ (Algorithm 9) with $\mathrm{fin}$ and `ProgramSetupCaps`, obtaining the updated program-history digest $h$.
> 7. Verifier rejects if any check or subalgorithm fails. Verifier reads the program output $\mathbf{y}=(x_{10},\ldots,x_{17})$ from $\mathrm{fin}$ (the base program's output, carried forward by each recursive verifier).
>
>    - **$\mathrm{verification}=\mathrm{recursive}$:** Verifier accepts, writes $\mathbf{y}$ to its own registers $x_{10},\ldots,x_{17}$ and $h$ to $x_{18},\ldots,x_{25}$, then exits successfully.
>    - **$\mathrm{verification}=\mathrm{terminal}$:**
>      1. **Terminal checks:** Verifier requires $h=\mathtt{ExpectedHistoryDigest}$, where $h$ includes the verified program’s identity.
>      2. On success, Verifier accepts and returns $\mathbf{y}$ to the caller.
>
> **Algorithm 1b — TerminalStatement**
>
> **Configuration**
>
> - $\mathrm{verification}=\mathrm{terminal}$. Terminal closes recursion by checking the history digest against its expected value (step 6).
>
> **Input:** `ExpectedHistoryDigest` for the program-history digest expected by the caller for this recursion path. **Output:** the verified program's output $\mathbf{y}$, returned to the caller as eight little-endian 32-bit words in register order (the recursion chain uses $\mathbf{y}$ to forward the base program's result).
>
> **Protocol**
>
> 1. Prover sends the final register values $x_0,\ldots,x_{31}$ as little-endian 32-bit words, then the register timestamps in the same order and the PC timestamp, followed by the wrapper chunk’s merged memory/witness cap `MemoryCaps` (eight digests, each truncated to 25 bytes as specified in Algorithm 10, step 3). Prover packs the 33 timestamps consecutively as pairs of 19-bit limbs, low then high, with the most significant bit first in each limb. Verifier pads each received cap digest with seven trailing zero bytes, requires the two trailing timestamp padding bits to be zero and uses the hardcoded successful exit PC for the feeder to reconstruct $\mathrm{fin}$ in the 99-word format from Algorithm 1a, step 1.
> 2. Both parties set the RAM initialization/teardown window identifiers $\mathbf{b}\leftarrow(0,1)$ and take `SetupCaps` to be the Verifier's hardcoded cap. They then initialize $T_{\mathrm{mem{+}}}$ with seed $\mathrm{Keccak256}(\mathrm{fin}\mathbin{\|}\mathbf{b}\mathbin{\|}\mathtt{SetupCaps}\mathbin{\|}\mathtt{MemoryCaps})$, using little-endian 32-bit words for the seed preimage and reversing the bytes within each word of the padded `MemoryCaps` digests.
> 3. Prover sends the 64-bit memory/lookup-PoW nonce. Both parties absorb it into $T_{\mathrm{mem{+}}}$ and draw one 256-bit PoW word. Verifier requires the number of leading zero bits to meet the combined memory/lookup-PoW threshold specified in Algorithm 10. Both parties then sample $\mathbf{r}_{\mathrm{mem}}=(r_{\mathrm{mem},0},\ldots,r_{\mathrm{mem},5},r_{\mathrm{mem},\eta})\in E^7$, followed by $\mathbf{r}_{\mathrm{lookup}}=(r_{\mathrm{lookup},\alpha},r_{\mathrm{lookup},\beta})\in E^2$, from subsequent drawn words.
> 4. Let `SetupFrontierCaps` be the Verifier's hardcoded cap at depth 10, prechecked to hash up to `SetupCaps` (depth 3). Using circuit $C$ from Algorithm 10's terminal-wrapper entry, run $\mathrm{SeededChunk}(C,\mathbf{r}_{\mathrm{mem}},\mathbf{r}_{\mathrm{lookup}},\mathbf{b},(\mathtt{MemoryCaps},\varnothing,\mathtt{SetupFrontierCaps}),T_{\mathrm{mem{+}}})$ (Algorithm 3b), obtaining $(\mathrm{RS}_{\mathrm{chunk}},\mathrm{WS}_{\mathrm{chunk}})$ and $(\mathrm{RS}_{\mathrm{IT}},\mathrm{WS}_{\mathrm{IT}})$, together with the updated $T_{\mathrm{mem{+}}}$.
> 5. Run $\mathrm{CloseMemory}(\mathrm{fin},\mathbf{r}_{\mathrm{mem}},\mathrm{RS}_{\mathrm{chunk}}\mathrm{RS}_{\mathrm{IT}},\mathrm{WS}_{\mathrm{chunk}}\mathrm{WS}_{\mathrm{IT}})$ (Algorithm 8).
> 6. **Terminal checks:** Verifier reads the previous program-history digest $h_{\mathrm{prev}}\leftarrow(x_{18},\ldots,x_{25})$ from $\mathrm{fin}$ and requires $h_{\mathrm{prev}}=\mathtt{ExpectedHistoryDigest}$.
> 7. On success, Verifier accepts and returns $\mathbf{y}=(x_{10},\ldots,x_{17})$ from $\mathrm{fin}$ to the caller.
>
> *On L1, the EVM verifier embeds the successful exit PC and setup cap. The consuming contract completes step 6 by checking the reported history digest against its expected value.*

---

> **Algorithm 2 — VerifyChunks**
>
> **Configuration:** Inherit $\mathrm{profile}$, $\mathrm{history\text{-}mode}$, $\mathrm{commitment\text{-}config}$ and $\mathrm{opening\text{-}config}$ from Algorithm 1a.
>
> **Input:** `ProgramSetupCaps` Merkle tree caps, $\mathbf{r}_{\mathrm{mem}}$ challenges, and the running memory transcript $T_{\mathrm{mem}}$ initialized with $\mathrm{fin}$. **Output:** accumulated read/write products $\mathrm{RS},\mathrm{WS}\in E$ and $T_{\mathrm{mem}}$ extended with the participating memory commitments and identifiers.
>
> 1. Verifier initializes $\mathrm{RS}\leftarrow1$, $\mathrm{WS}\leftarrow1$ and forms the ordered circuit list according to $\mathrm{profile}$:
>
>    - **$\mathrm{profile}=\mathrm{unrolled}$:** the instruction circuits selected by Algorithm 10 for $(\mathrm{profile},\mathrm{history\text{-}mode})$, in their listed order; then the standalone IT circuit; then the delegation circuits in Algorithm 10's fixed order.
>    - **$\mathrm{profile}=\mathrm{unified}$:** the unified instruction circuit selected by Algorithm 10 for $\mathrm{commitment\text{-}config}$; then the delegation circuits in Algorithm 10's fixed order.
>
> 2. For each circuit $C$ in this list:
>
>    1. Prover sends the 32-bit chunk count $n$: the number of proofs for the selected circuit. Each proof covers one chunk, a trace with the fixed number of rows specified for that circuit in Algorithm 10. If the selected circuit is the unified instruction circuit, Prover then sends a second 32-bit count $n_{\mathrm{IT}}$, the number of final chunks whose initialization/teardown products also contribute to the memory argument (see step 2.3.4).
>    2. Verifier checks the chunk counts:
>
>       - **Standalone IT circuit:** Verifier requires $1\le n \le 8$.
>       - **Unified instruction circuit:** Verifier requires $1\le n_{\mathrm{IT}}\le n$.
>       - **Delegation circuit:** Verifier requires $n=0$ if $C$ is outside the allowed delegation set specified by Algorithm 10 for $(\mathrm{history\text{-}mode},\mathrm{commitment\text{-}config})$.
>
>    3. For each chunk, in proof order:
>
>       1. Verifier runs $\mathrm{Chunk}(C,\mathbf{r}_{\mathrm{mem}})$† (Algorithm 3a), obtaining the chunk's main read/write products $(\mathrm{RS}_{\mathrm{chunk}},\mathrm{WS}_{\mathrm{chunk}})$, the additional initialization/teardown products $(\mathrm{RS}_{\mathrm{IT}},\mathrm{WS}_{\mathrm{IT}})$ for unified instruction chunks, memory caps `MemoryCaps`, setup caps `SetupCaps` and window identifiers $\mathbf{b}$.
>
>          † _Chunk calls may run in parallel, each consuming the separate, non-overlapping portion of proof data corresponding to that chunk._
>
>       2. Verifier checks the returned outputs according to $C$:
>
>          - **Unrolled instruction circuit:** require $\mathbf{b}$ to be empty and `SetupCaps` to match the cap for $C$ in `ProgramSetupCaps`.
>          - **Unified instruction circuit:** require two window identifiers in $\mathbf{b}$ and `SetupCaps` to match the cap for $C$ in `ProgramSetupCaps`. For the first $n-n_{\mathrm{IT}}$ chunks, require $\mathbf{b}=(0,0)$. Across the final $n_{\mathrm{IT}}$ chunks, require the window identifiers, in proof order, to form a strictly increasing sequence in $[0,2^{29}/R)$, where $R$ is the number of trace rows in $C$ (Algorithm 10).
>          - **Standalone IT circuit:** require eight window identifiers in $\mathbf{b}$ and require the identifiers, in proof order across chunks, to form a strictly increasing sequence in $[0,64)$. This circuit has no committed setup tables, so `SetupCaps` is empty and requires no comparison.
>          - **Delegation circuit:** require $\mathbf{b}$ to be empty and `SetupCaps` to match the Verifier's hardcoded cap for $C$.
>
>       3. Both parties absorb the following into $T_{\mathrm{mem}}$, using $C$'s 32-bit family label from Algorithm 10:
>
>          - **Unrolled instruction or delegation circuit:** if this is the first chunk for $C$, absorb its family label padded with fifteen zero words. Then absorb this chunk's `MemoryCaps`.
>          - **Standalone IT circuit:** if this is the first chunk for $C$, absorb its family label padded with fifteen zero words. Then absorb this chunk's `MemoryCaps`, followed by its eight window identifiers $\mathbf{b}$ padded with eight zero words.
>          - **Unified instruction circuit:** absorb $C$'s family label and this chunk's two window identifiers $\mathbf{b}$, padded with thirteen zero words. Then absorb this chunk's `MemoryCaps`.
>       4. Update $\mathrm{RS}\leftarrow\mathrm{RS}\cdot\mathrm{RS}_{\mathrm{chunk}}$ and $\mathrm{WS}\leftarrow\mathrm{WS}\cdot\mathrm{WS}_{\mathrm{chunk}}$. For the final $n_{\mathrm{IT}}$ unified instruction chunks, Verifier also updates $\mathrm{RS}\leftarrow\mathrm{RS}\cdot\mathrm{RS}_{\mathrm{IT}}$ and $\mathrm{WS}\leftarrow\mathrm{WS}\cdot\mathrm{WS}_{\mathrm{IT}}$.
> 3. Verifier requires the following memory-term capacity bounds, using the fixed circuit parameters listed before Algorithm 10. The bounds count only one side of the memory argument ($\mathrm{RS}$ or $\mathrm{WS}$), for soundness analysis purposes:
>
>    - **Instruction cycles $<2^{36}$:** count each instruction chunk by its trace rows, except that a unified chunk with separate commitments to the memory and remaining-witness columns ($\mathrm{commitment\text{-}config}=\mathrm{separate}$) counts as $2^{24}$ cycles for its $2^{23}$ rows.
>    - **Non-IT memory-argument terms $<2^{40}$:** For each instruction chunk, count four terms per cycle (the fixed bound used for all instruction circuits), using the cycle count specified above. For each delegation chunk, count its rows multiplied by its terms per row, using the fixed circuit parameters listed before Algorithm 10. Sum these contributions across all instruction and delegation chunks and require the total to be below $2^{40}$.
>
>    The remaining contributions are accounted for separately:
>
>    - **Standalone-IT memory-argument terms $\le 2^{30}$:** this follows from the earlier limit of eight chunks and the fixed eight windows of $2^{24}$ terms per chunk (listed before Algorithm 10).
>    - **Unified-IT memory-argument terms $\le 2^{29}$:** the identifier checks permit at most $2^{29}/R$ distinct windows, each contributing $R$ terms, where $R$ is the number of trace rows in $C$ (Algorithm 10).
>    - **33 machine-state boundary terms:** Algorithm 8, step 2 adds 33 initialization writes to $\mathrm{WS}$ and 33 final-state reads to $\mathrm{RS}$, one for each register and the PC.
>
> 4. Return $\mathrm{RS},\mathrm{WS},T_{\mathrm{mem}}$.

---

> **Algorithm 3 — Chunk preparation and verification**
>
> On the BabyBear path (Algorithm 1a), Algorithm 2 calls Algorithm 3a to prepare each chunk for verification by Algorithm 3b. On the Proth120 wrapper path (Algorithm 1b), the caller prepares its single chunk and calls Algorithm 3b directly.
>
> **Algorithm 3a — Chunk**
>
> **Configuration:** Inherit $\mathrm{commitment\text{-}config}$ and $\mathrm{opening\text{-}config}$ from Algorithm 2.
>
> **Input:** compiled arithmetic circuit $C$ and memory challenges $\mathbf{r}_{\mathrm{mem}}$. **Output:** read/write products $(\mathrm{RS}_{\mathrm{chunk}},\mathrm{WS}_{\mathrm{chunk}})$, the additional initialization/teardown products $(\mathrm{RS}_{\mathrm{IT}},\mathrm{WS}_{\mathrm{IT}})$ for unified instruction chunks, memory caps `MemoryCaps`, setup caps `SetupCaps` and window identifiers $\mathbf{b}$.
>
> 1. Prover sends the RAM initialization/teardown window identifiers $\mathbf{b}$ as 32-bit values according to $C$:
>
>    - **Standalone IT circuit:** eight values.
>    - **Unified instruction circuit:** two values.
>    - **Otherwise:** $\mathbf{b}$ is empty and no values are sent.
>
> 2. Prover sends `SetupCaps`, `MemoryCaps` and `WitnessCaps` in that order, using the layout specified by Algorithm 10 for $C$ and $\mathrm{commitment\text{-}config}$ (number of caps per group and number of 256-bit hashes per cap).
>
> 3. Both parties start a fresh transcript $T_{\mathrm{chunk}}$ by absorbing the ordered prefix below:
>
>    $$
>    \mathbf{b}\mathbin{\|}\mathbf{r}_{\mathrm{mem}}\mathbin{\|}\mathtt{SetupCaps}\mathbin{\|}\mathtt{MemoryCaps}\mathbin{\|}\mathtt{WitnessCaps}
>    $$
>
> 4. Prover sends the 64-bit lookup-PoW nonce. Both parties absorb it into $T_{\mathrm{chunk}}$ and draw one 32-bit PoW word. Verifier requires the number of leading zero bits to meet the lookup-PoW threshold specified in Algorithm 10. Both parties then sample the lookup challenges $\mathbf{r}_{\mathrm{lookup}}=(r_{\mathrm{lookup},\alpha},r_{\mathrm{lookup},\beta})\in E^2$ from subsequent words.
> 5. Run $\mathrm{SeededChunk}(C,\mathbf{r}_{\mathrm{mem}},\mathbf{r}_{\mathrm{lookup}},\mathbf{b},(\mathtt{MemoryCaps},\mathtt{WitnessCaps},\mathtt{SetupCaps}),T_{\mathrm{chunk}})$ (Algorithm 3b), obtaining $(\mathrm{RS}_{\mathrm{chunk}},\mathrm{WS}_{\mathrm{chunk}})$, the additional pair $(\mathrm{RS}_{\mathrm{IT}},\mathrm{WS}_{\mathrm{IT}})$ when present, and the updated $T_{\mathrm{chunk}}$.
> 6. Return $(\mathrm{RS}_{\mathrm{chunk}},\mathrm{WS}_{\mathrm{chunk}})$ and $(\mathrm{RS}_{\mathrm{IT}},\mathrm{WS}_{\mathrm{IT}})$, when present, from step 5, together with `MemoryCaps`, `SetupCaps` and $\mathbf{b}$ from steps 1–2.
>
> **Algorithm 3b — SeededChunk**
>
> **Configuration:** When called by Algorithm 3a, inherit $\mathrm{commitment\text{-}config}$ and $\mathrm{opening\text{-}config}$.
>
> **Input:** compiled arithmetic circuit $C$, memory challenges $\mathbf{r}_{\mathrm{mem}}$, lookup challenges $\mathbf{r}_{\mathrm{lookup}}$, window identifiers $\mathbf{b}$, cap groups $(\mathtt{MemoryCaps},\mathtt{WitnessCaps},\mathtt{SetupCaps})$ and the prepared transcript $T_{\mathrm{chunk}}$. **Output:** read/write products $(\mathrm{RS}_{\mathrm{chunk}},\mathrm{WS}_{\mathrm{chunk}})$, the additional initialization/teardown products $(\mathrm{RS}_{\mathrm{IT}},\mathrm{WS}_{\mathrm{IT}})$ for unified instruction chunks, and the updated transcript $T_{\mathrm{chunk}}$.
>
> 1. Both parties run GKR:
>
>    1. Prover sends $s$ claimed output tables $A_0,\ldots,A_{s-1}$ of $C$, each containing $2^d$ elements of $E$ (16 for BabyBear, 4 for the terminal wrapper). Algorithm 10 specifies the output dimension $d$, and $C$'s output layout specifies $s$ and the table order. Both parties absorb the tables into $T_{\mathrm{chunk}}$ as one concatenated message in that order, then sample the GKR evaluation point $\mathbf{z}_{\mathrm{gkr}}=(z_{\mathrm{gkr},0},\ldots,z_{\mathrm{gkr},d-1})\in E^d$ and batching challenge $r_{\mathrm{batch},\mathrm{gkr}}\in E$.
>
>       *For Proth120, Prover packs the 40 output evaluations as 123-bit field elements (615 bytes). Both parties absorb the same evaluations together as 16-byte big-endian values (640 bytes).*
>
>    2. Initialize $\mathbf{a}_{\mathrm{gkr}}\leftarrow(\mathrm{MLE}(A_0)(\mathbf{z}_{\mathrm{gkr}}),\ldots,\mathrm{MLE}(A_{s-1})(\mathbf{z}_{\mathrm{gkr}}))$, where $\mathrm{MLE}(A)$ is $A$'s multilinear extension.
>    3. Let $2^n$ be $C$'s trace row count from Algorithm 10. Process $C$'s compression layers for $k=d,\ldots,n-1$, followed by its main layers from outputs towards inputs. For each layer $C_{\mathrm{layer}}$, update using Algorithm 4:
>
>       $$
>       ((\mathbf{z}_{\mathrm{gkr}},\mathbf{a}_{\mathrm{gkr}}),r_{\mathrm{batch},\mathrm{gkr}},T_{\mathrm{chunk}})\leftarrow\mathrm{GKRLayer}(C_{\mathrm{layer}},(\mathbf{z}_{\mathrm{gkr}},\mathbf{a}_{\mathrm{gkr}}),r_{\mathrm{batch},\mathrm{gkr}},\mathbf{r}_{\mathrm{mem}},\mathbf{r}_{\mathrm{lookup}},\mathbf{b},T_{\mathrm{chunk}}).
>       $$
>    4. Take the column-packing factor $\mathrm{pack}=2^k$ from Algorithm 10, step 2, using $\mathrm{commitment\text{-}config}$ for BabyBear.
>
>       - **$k=0$:** set $(\mathbf{z}_{\mathrm{whir}},\mathbf{a}_{\mathrm{whir}})\leftarrow(\mathbf{z}_{\mathrm{gkr}},\mathbf{a}_{\mathrm{gkr}})$.
>       - **$k>0$:** In $\mathbf{a}_{\mathrm{gkr}}$, pad each commitment group's claims with trailing zeros to a multiple of $\mathrm{pack}$ entries, preserving their order (Algorithm 10). Both parties sample $(z_{\mathrm{gkr},n},\ldots,z_{\mathrm{gkr},n+k-1})\in E^k$ from $T_{\mathrm{chunk}}$. For BabyBear, they discard the unused words in the current transcript output block and start this draw from the next block. Set:
>
>         $$
>         \begin{aligned}
>         \mathbf{a}_{\mathrm{whir}}&\leftarrow\bigl(\mathrm{MLE}((a_{\mathrm{gkr},0},\ldots,a_{\mathrm{gkr},\mathrm{pack}-1}))(z_{\mathrm{gkr},n},\ldots,z_{\mathrm{gkr},n+k-1}),\\
>         &\qquad\mathrm{MLE}((a_{\mathrm{gkr},\mathrm{pack}},\ldots,a_{\mathrm{gkr},2\mathrm{pack}-1}))(z_{\mathrm{gkr},n},\ldots,z_{\mathrm{gkr},n+k-1}),\ldots\bigr),\\
>         \mathbf{z}_{\mathrm{whir}}&\leftarrow(\mathbf{z}_{\mathrm{gkr}},z_{\mathrm{gkr},n},\ldots,z_{\mathrm{gkr},n+k-1}).
>         \end{aligned}
>         $$
>
> 2. Run $\mathrm{OutputChecks}(C,A_0,\ldots,A_{s-1})$ (Algorithm 6), obtaining the read/write products $(\mathrm{RS}_{\mathrm{chunk}},\mathrm{WS}_{\mathrm{chunk}})$ and, if $C$ is the unified instruction circuit, the additional initialization/teardown products $(\mathrm{RS}_{\mathrm{IT}},\mathrm{WS}_{\mathrm{IT}})$.
>
> 3. Prover sends the 64-bit batching/proximity-PoW nonce. Both parties absorb it into $T_{\mathrm{chunk}}$ and draw one 32-bit PoW word (256-bit for Proth120 transcript). Verifier requires the number of leading zero bits to meet the batching-PoW threshold specified in Algorithm 10 for $C$ and, for BabyBear, $\mathrm{commitment\text{-}config}$. Both parties then sample the WHIR batching challenge $r_{\mathrm{batch},\mathrm{whir}}\in E$ from subsequent words.
>
> 4. Set $T_{\mathrm{chunk}}\leftarrow\mathrm{WHIR}(C,(\mathtt{MemoryCaps},\mathtt{WitnessCaps},\mathtt{SetupCaps}),(\mathbf{z}_{\mathrm{whir}},\mathbf{a}_{\mathrm{whir}}),r_{\mathrm{batch},\mathrm{whir}},T_{\mathrm{chunk}})$ (Algorithm 7).
>
> 5. Return $(\mathrm{RS}_{\mathrm{chunk}},\mathrm{WS}_{\mathrm{chunk}})$, the additional pair $(\mathrm{RS}_{\mathrm{IT}},\mathrm{WS}_{\mathrm{IT}})$ when present, and the updated $T_{\mathrm{chunk}}$.

---

> **Algorithm 4 — GKRLayer**
>
> **Input:** fixed circuit layer $C_{\mathrm{layer}}$, output evaluation point $\mathbf{z}_{\mathrm{gkr}}$ and claims $\mathbf{a}_{\mathrm{gkr}}$, batching challenge $r_{\mathrm{batch},\mathrm{gkr}}$, shared memory challenges $\mathbf{r}_{\mathrm{mem}}$, lookup challenges $\mathbf{r}_{\mathrm{lookup}}$, window identifiers $\mathbf{b}$ and the running chunk transcript $T_{\mathrm{chunk}}$. **Output:** preceding-layer evaluation point $\mathbf{z}'_{\mathrm{gkr}}$, claims $\mathbf{a}'_{\mathrm{gkr}}$, next batching challenge $r'_{\mathrm{batch},\mathrm{gkr}}$, and the updated transcript $T_{\mathrm{chunk}}$.
>
> 1. Both parties batch the incoming claims $\mathbf{a}_{\mathrm{gkr}}$ via RLC using powers of $r_{\mathrm{batch},\mathrm{gkr}}$ in the order specified by $C_{\mathrm{layer}}$ (counting each zero constraint as a zero claim), obtaining the initial sumcheck claim $v_{\mathrm{sumcheck}}$.
>
> 2. Run $\mathrm{EQSumcheck}(C_{\mathrm{layer}},(\mathbf{z}_{\mathrm{gkr}},v_{\mathrm{sumcheck}}),r_{\mathrm{batch},\mathrm{gkr}},T_{\mathrm{chunk}})$ (Algorithm 5) for the layer's batched gate polynomial, obtaining the sumcheck evaluation point $\mathbf{z}_{\mathrm{sumcheck}}$, scalar residual claim $v_{\mathrm{sumcheck}}$, final-coordinate EQ factor $e$ ($1$ for Proth120) and updated transcript $T_{\mathrm{chunk}}$.
>
> 3. Prover sends the evaluations required by $C_{\mathrm{layer}}$ to form $\mathbf{a}_{\mathrm{sumcheck}}$ for the sumcheck point $\mathbf{z}_{\mathrm{sumcheck}}$:
>
>    - **Compression layer:** Prover sends $\mathbf{a}_{\mathrm{sumcheck}}$, the two endpoint evaluations for each input polynomial in the layer's prescribed order.
>
>    - **Main layer:**
>
>      - **BabyBear:** Prover sends the input-polynomial evaluations used directly by the gates, then the virtual setup evaluations and cached relation outputs, and finally any input evaluations needed only by cached relations, giving $\mathbf{a}_{\mathrm{sumcheck}}$ in the layer's prescribed order.
>      - **Proth120:** Prover sends all input evaluations by increasing column offset at higher main layers, but at the base layer he sends them in memory, witness, then setup order, by increasing offset within each group. In both cases, Prover pads unused offsets with zeros. Verifier computes the virtual setup evaluations and cached relation outputs in step 4 and assembles $\mathbf{a}_{\mathrm{sumcheck}}$ in the same order as for BabyBear.
>
>    *For Proth120, Prover packs the transmitted evaluations as 123-bit field elements, then pads to the next byte boundary with zeros.*
>
> 4. Verifier evaluates the gates specified by $C_{\mathrm{layer}}$ using the following entries of $\mathbf{a}_{\mathrm{sumcheck}}$:
>
>    - **Compression layer:** Verifier combines the pairwise claimed evaluations at $(0,\mathbf{z}_{\mathrm{sumcheck}})$ and $(1,\mathbf{z}_{\mathrm{sumcheck}})$ using the layer's memory-product or rational-sum LogUp accumulation relations.
>
>    - **Main layer:** Verifier evaluates the cached relations using their claimed inputs and computes the virtual setup evaluations at $\mathbf{z}_{\mathrm{sumcheck}}$. He uses the gate-input evaluations at $\mathbf{z}_{\mathrm{sumcheck}}$, including cached relation outputs where applicable, to evaluate copy/linear relations, quadratic arithmetic, memory-product and lookup relations (using $\mathbf{r}_{\mathrm{mem}}$, $\mathbf{r}_{\mathrm{lookup}}$ and $\mathbf{b}$ where required), and zero-constraint expressions as specified by $C_{\mathrm{layer}}$'s gates. For BabyBear, he requires the claimed cached outputs, including virtual setup evaluations, to equal the corresponding computed values.
>
>
>    Verifier batches the resulting scalar gate evaluations using the same powers of $r_{\mathrm{batch},\mathrm{gkr}}$ and the same order as in step 1. He then scales this batch by the final-coordinate EQ factor $e$ returned by Algorithm 5, and requires the result to equal $v_{\mathrm{sumcheck}}$.
>
> 5. Both parties update the transcript and draw challenges according to the layer type:
>
>    - **Compression layer:** Both parties absorb $\mathbf{a}_{\mathrm{sumcheck}}$ into $T_{\mathrm{chunk}}$ and draw $z_{\mathrm{sumcheck},\mathrm{pair}}$ for interpolating the endpoint claims and $r'_{\mathrm{batch},\mathrm{gkr}}$ for batching the next layer's claims.
>
>    - **Main layer:** Both parties absorb $\mathbf{a}_{\mathrm{sumcheck}}$ into $T_{\mathrm{chunk}}$ and draw $r'_{\mathrm{batch},\mathrm{gkr}}$ for batching the next layer's claims.
>
> 6. Both parties prepare the preceding-layer point and claims according to the layer type:
>
>    - **Compression layer:** Both parties set $\mathbf{z}'_{\mathrm{gkr}}\leftarrow(z_{\mathrm{sumcheck},\mathrm{pair}},\mathbf{z}_{\mathrm{sumcheck}})$ and obtain $\mathbf{a}'_{\mathrm{gkr}}$ by evaluating the MLE of each pair in $\mathbf{a}_{\mathrm{sumcheck}}$ at $z_{\mathrm{sumcheck},\mathrm{pair}}$.
>
>    - **Main layer:** Both parties set $\mathbf{z}'_{\mathrm{gkr}}\leftarrow\mathbf{z}_{\mathrm{sumcheck}}$ and obtain $\mathbf{a}'_{\mathrm{gkr}}$ by filtering $\mathbf{a}_{\mathrm{sumcheck}}$ to retain only claimed evaluations of input polynomials, then reordering them according to the next layer's layout or, for the final main layer, the fixed WHIR order: memory, witness, setup, with increasing column index within each group.
>
> 7. Both parties return $(\mathbf{z}'_{\mathrm{gkr}},\mathbf{a}'_{\mathrm{gkr}},r'_{\mathrm{batch},\mathrm{gkr}},T_{\mathrm{chunk}})$.

---

> **Algorithm 5 — EQSumcheck**
>
> **Input:** fixed circuit layer $C_{\mathrm{layer}}$ of degree at most 2, incoming point $\mathbf{z}_{\mathrm{gkr}}$, initial batched claim $v_{\mathrm{sumcheck}}$, batching challenge $r_{\mathrm{batch},\mathrm{gkr}}$ and the running chunk transcript $T_{\mathrm{chunk}}$. **Output:** point $\mathbf{z}_{\mathrm{sumcheck}}$, updated scalar residual claim $v_{\mathrm{sumcheck}}$, EQ factor $e$ (the final-coordinate EQ factor for BabyBear, $1$ for Proth120), and the updated transcript $T_{\mathrm{chunk}}$.
>
>> This algorithm reduces the initial weighted sum claim below to a polynomial evaluation claim. Here $m$ is the number of coordinates of $\mathbf{z}_{\mathrm{gkr}}$, $G$ is the batched gate polynomial computed in step 2, and $\mathrm{eq}$ is the Boolean-cube interpolation kernel:
>>
>> $$
>> \begin{aligned}
>> v_{\mathrm{sumcheck}}&=\sum_{\mathbf{x}\in\{0,1\}^m}\mathrm{eq}(\mathbf{z}_{\mathrm{gkr}},\mathbf{x})G(\mathbf{x}),\\
>> \mathrm{eq}(\mathbf{u},\mathbf{x})&=\prod_j((1-u_j)(1-x_j)+u_jx_j).
>> \end{aligned}
>> $$
>>
> 1. Both parties initialize $e\leftarrow1$.
> 2. Prover computes $G\in E^{\le2}[X_0,\ldots,X_{m-1}]$ (degree at most two in each variable) by batching the layer gate expressions from Algorithm 4, step 4, with the same powers of $r_{\mathrm{batch},\mathrm{gkr}}$ and ordering as in Algorithm 4, step 1.
> 3. Both parties run the following rounds for $j=0,\ldots,m-1$:
>    1. Prover computes the univariate round polynomial
>
>       $$
>       g_j(X)=\mathrm{eq}(z_{\mathrm{gkr},j},X)\sum_{\mathbf{x}'\in\{0,1\}^{m-j-1}}\mathrm{eq}(\mathbf{z}_{\mathrm{gkr},>j},\mathbf{x}')G(\mathbf{z}_{\mathrm{sumcheck},<j},X,\mathbf{x}')
>       $$
>
>       with $\deg g_j\le3$.
>    2. Prover sends the round coefficients as follows:
>
>       - **BabyBear:** Prover sends the four coefficients of $g_j$. Verifier requires $e\,(g_j(0)+g_j(1))=v_{\mathrm{sumcheck}}$.
>       - **Proth120:** Write $g_j(X)=\mathrm{eq}(z_{\mathrm{gkr},j},X)\,u_j(X)$, where $u_j(X)=a+bX+cX^2$. Prover sends $(b,c)$ packed as consecutive 123-bit field elements, padding to the next byte boundary with zeros only after the last round. Verifier reconstructs the constant coefficient $a\leftarrow v_{\mathrm{sumcheck}}-z_{\mathrm{gkr},j}(b+c)$ and computes the four coefficients of $g_j$ by multiplying the derived $u_j(X)$ by $\mathrm{eq}(z_{\mathrm{gkr},j},X)$.
>
>    3. Both parties absorb the four coefficients of $g_j$ in increasing degree order into $T_{\mathrm{chunk}}$, then draw $z_{\mathrm{sumcheck},j}\in E$.
>    4. For BabyBear, both parties update:
>
>       $$
>       \begin{aligned}
>       v_{\mathrm{sumcheck}} &\leftarrow g_j(z_{\mathrm{sumcheck},j}) \\
>       e &\leftarrow \mathrm{eq}(z_{\mathrm{gkr},j},z_{\mathrm{sumcheck},j})
>       \end{aligned}
>       $$
>
>       For Proth120, both parties set $v_{\mathrm{sumcheck}}\leftarrow u_j(z_{\mathrm{sumcheck},j})$ and keep $e=1$.
>
> 4. Both parties return $(\mathbf{z}_{\mathrm{sumcheck}},v_{\mathrm{sumcheck}},e,T_{\mathrm{chunk}})$, leaving the residual claim $v_{\mathrm{sumcheck}}=e\,G(\mathbf{z}_{\mathrm{sumcheck}})$ to be checked by the caller algorithm.

---

> **Algorithm 6 — OutputChecks: memory products and LogUp**
>
> **Input:** compiled arithmetic circuit $C$ of output dimension $d$ and its claimed output tables $A_0,\ldots,A_{s-1}\in E^{2^d}$, received in Algorithm 3b, step 1.1. **Output:** read/write products $(\mathrm{RS}_{\mathrm{chunk}},\mathrm{WS}_{\mathrm{chunk}})$ and, for unified instruction circuits, the additional initialization/teardown products $(\mathrm{RS}_{\mathrm{IT}},\mathrm{WS}_{\mathrm{IT}})$.
>
> 1. Verifier selects the two main read/write tables $(A_{\mathrm{RS},\mathrm{chunk}},A_{\mathrm{WS},\mathrm{chunk}})$ from $A_0,\ldots,A_{s-1}$ according to $C$'s output layout. For standalone IT circuits, these are the initialization/teardown tables. He computes the product of the entries in each table:
>
>    $$
>    \begin{aligned}
>    \mathrm{RS}_{\mathrm{chunk}} &\leftarrow \prod_{j=0}^{2^d-1}A_{\mathrm{RS},\mathrm{chunk}}[j] \\
>    \mathrm{WS}_{\mathrm{chunk}} &\leftarrow \prod_{j=0}^{2^d-1}A_{\mathrm{WS},\mathrm{chunk}}[j]
>    \end{aligned}
>    $$
>
>    If $C$ is the unified instruction circuit, Verifier also selects the two additional initialization/teardown tables $(A_{\mathrm{RS},\mathrm{IT}},A_{\mathrm{WS},\mathrm{IT}})$ from $A_0,\ldots,A_{s-1}$ according to $C$'s output layout and computes the product of the entries in each table:
>
>    $$
>    \begin{aligned}
>    \mathrm{RS}_{\mathrm{IT}} &\leftarrow \prod_{j=0}^{2^d-1}A_{\mathrm{RS},\mathrm{IT}}[j] \\
>    \mathrm{WS}_{\mathrm{IT}} &\leftarrow \prod_{j=0}^{2^d-1}A_{\mathrm{WS},\mathrm{IT}}[j]
>    \end{aligned}
>    $$
>
> 2. For each lookup category present in $C$'s output layout (at most three: 16-bit range, timestamp range and generic), Verifier selects its numerator and denominator tables $(A_N,A_D)$ from $A_0,\ldots,A_{s-1}$ and performs the following checks:
>    1. Verifier initializes $N\leftarrow 0$, $D\leftarrow 1$.
>    2. For $j=0,\ldots,2^d-1$, Verifier updates simultaneously:
>
>       $$
>       (N,D)\leftarrow\bigl(N\,A_D[j]+A_N[j]D,\;D\,A_D[j]\bigr)
>       $$
>
>    3. Verifier requires $N=0$ and $D\ne 0$.
> 3. Verifier returns $(\mathrm{RS}_{\mathrm{chunk}},\mathrm{WS}_{\mathrm{chunk}})$ and, if $C$ is the unified instruction circuit, $(\mathrm{RS}_{\mathrm{IT}},\mathrm{WS}_{\mathrm{IT}})$.

---

> **Algorithm 7 — WHIR**
>
> **Configuration:** For BabyBear, inherit $\mathrm{commitment\text{-}config}$ and $\mathrm{opening\text{-}config}$ from Algorithm 3b.
>
> **Input:** compiled arithmetic circuit $C$, cap groups $(\mathtt{MemoryCaps},\mathtt{WitnessCaps},\mathtt{SetupCaps})$, opening point $\mathbf{z}_{\mathrm{whir}}$ and claims $\mathbf{a}_{\mathrm{whir}}$, batching challenge $r_{\mathrm{batch},\mathrm{whir}}$ and the running chunk transcript $T_{\mathrm{chunk}}$. **Output:** the updated transcript $T_{\mathrm{chunk}}$.
>
>> The running claim is
>>
>> $$
>> v_{\mathrm{whir}}=\sum_{\mathbf{x}}F(\mathbf{x})W(\mathbf{x}).
>> $$
>>
>> Here $F$ is Prover's current multilinear polynomial, initially computed in step 2 and subsequently folded in step 3.1. The polynomial $W$ accumulates the EQ weights of the claims. The sum ranges over the Boolean cube on their remaining variables.
>
> 1. Both parties batch $\mathbf{a}_{\mathrm{whir}}$ via RLC using powers of $r_{\mathrm{batch},\mathrm{whir}}$ in the order inherited from Algorithm 3b, obtaining $v_{\mathrm{whir}}$, and initialize $W(\mathbf{x})\leftarrow\mathrm{eq}(\mathbf{z}_{\mathrm{whir}},\mathbf{x})$ using the EQ kernel from Algorithm 5.
>
> 2. Prover computes $F\in E^{\le1}[X_0,\ldots,X_{m-1}]$, where $m$ is the number of coordinates of $\mathbf{z}_{\mathrm{whir}}$, by batching the committed polynomials corresponding to $\mathbf{a}_{\mathrm{whir}}$ via RLC with the same powers of $r_{\mathrm{batch},\mathrm{whir}}$ and order as in step 1.
>
> 3. Both parties process each round $r$ of the WHIR schedule selected by Algorithm 10 for $C$ and, for BabyBear, $\mathrm{commitment\text{-}config}$, with $m_r=m-\sum_{i<r}k_i$ variables at the start of round $r$:
>    1. Both parties run $k_r$ sumcheck rounds, indexed by $j=0,\ldots,k_r-1$, where $k_r$ is the fold count selected by Algorithm 10 for WHIR round $r$. Denote their challenges by $\mathbf{z}_{\mathrm{fold},r}=(z_{\mathrm{fold},r,0},\ldots,z_{\mathrm{fold},r,k_r-1})$:
>       1. Prover computes the univariate round polynomial
>
>          $$
>          g_j(X)=\sum_{\mathbf{x}\in\{0,1\}^{m_r-j-1}}F(X,\mathbf{x})W(X,\mathbf{x})
>          $$
>
>          with $g_j(X)=c_0+c_1X+c_2X^2$.
>       2. Prover sends the round coefficients as follows:
>
>          - **BabyBear:** Prover sends all three coefficients. Verifier requires $g_j(0)+g_j(1)=v_{\mathrm{whir}}$.
>          - **Proth120:** Prover sends $(c_0,c_2)$ packed as consecutive 123-bit field elements, padding to the next byte boundary with zeros only after the last fold of round $r$. Verifier reconstructs $c_1\leftarrow v_{\mathrm{whir}}-2c_0-c_2$.
>
>       3. Both parties absorb the three coefficients in increasing degree order into $T_{\mathrm{chunk}}$. If Algorithm 10 specifies a positive folding-PoW threshold for round $r$, Prover sends a 64-bit nonce, both parties absorb it into $T_{\mathrm{chunk}}$, and Verifier requires the PoW word to have at least that many leading zero bits. Both parties then draw $z_{\mathrm{fold},r,j}\in E$.
>
>          *Within each WHIR round, Proth120 calldata stores the coefficient pairs for all folds together and, when folding PoW is required, the nonces follow the padded pairs in fold order.*
>
>       4. Prover sets $F\leftarrow F(z_{\mathrm{fold},r,j},\cdot)$; both parties set $W\leftarrow W(z_{\mathrm{fold},r,j},\cdot)$ and $v_{\mathrm{whir}}\leftarrow g_j(z_{\mathrm{fold},r,j})$.
>    2. Prover supplies the folded polynomial according to the round, writing $\mathrm{powers}(x)=(x,x^2,\ldots,x^{2^{m_r-k_r-1}})$ for the $m_r-k_r$ remaining variables:
>
>       - **Intermediate round:**
>
>         1. Prover sends `WhirCap_r`, committing to $F$ on the next domain from Algorithm 10. Both parties absorb `WhirCap_r` into $T_{\mathrm{chunk}}$.
>         2. If Algorithm 10 specifies a positive OOD-PoW threshold for round $r$, both parties perform the PoW check as in step 3.1.3, using that threshold. Both parties then draw $z_{\mathrm{ood},r}\in E$. Prover sends $a_{\mathrm{ood},r}$ (a canonical 16-byte big-endian value for Proth120), claiming $a_{\mathrm{ood},r}=F(\mathbf{z}_{\mathrm{ood},r})$, where $\mathbf{z}_{\mathrm{ood},r}=\mathrm{powers}(z_{\mathrm{ood},r})$. Both parties absorb $a_{\mathrm{ood},r}$ into $T_{\mathrm{chunk}}$.
>
>       - **Final round:** Prover sends the $2^{m_r-k_r}$ coefficients $\mathbf{c}=(c_0,\ldots,c_{2^{m_r-k_r}-1})$ of the univariate polynomial $f(x)=F(\mathrm{powers}(x))$, in increasing degree order. For Proth120, Prover packs the vector as 123-bit field elements, with zero padding as needed to reach a byte boundary. Both parties absorb $\mathbf{c}$ into $T_{\mathrm{chunk}}$.
>
>    3. Prover sends the 64-bit query-PoW nonce. Both parties absorb it into $T_{\mathrm{chunk}}$ and draw one 32-bit PoW word (256-bit for Proth120). Verifier requires the number of leading zero bits to meet the query-PoW threshold specified in Algorithm 10 for round $r$. For Proth120, both parties discard the first 32-bit word following the PoW digest and read the remaining stream in digest byte order, least significant bit first within each byte. Both parties sample $t_r$ folding-coset indices $I_{r,j}\in\{0,\ldots,|D_r|/2^{k_r}-1\}$ from subsequently drawn transcript bits, taking $\log_2(|D_r|/2^{k_r})$ consecutive bits per index, least significant bit first, where $t_r$ is the round's query count and $D_r$ its pre-folding domain, both specified by Algorithm 10, and set $z_{\mathrm{query},r,j}\leftarrow(\omega^{I_{r,j}})^{2^{k_r}}$ and $\mathbf{z}_{\mathrm{query},r,j}\leftarrow\mathrm{powers}(z_{\mathrm{query},r,j})$ for each query, where $\omega$ generates $D_r$.
>
>       If this is not the last round, both parties discard any unused bits in the current 256-bit transcript output block, then draw $r_{\mathrm{batch},\mathrm{evals},r}\in E$ from fresh transcript output to batch the OOD and query evaluation claims.
>    4. For each query $j=0,\ldots,t_r-1$, sorted by Merkle leaf index for BabyBear (Algorithm 10) and in draw order for Proth120:
>       1. Prover sends leaves and Merkle authentication paths for the trees belonging to nonempty `MemoryCaps`, `WitnessCaps` and `SetupCaps` in the first round (evaluation leaves for all base polynomials at the $2^{k_r}$-th roots of $z_{\mathrm{query},r,j}$), and to `WhirCap_{r-1}` in later rounds (coefficient leaves for the single batched polynomial, determining its values at those same roots).
>
>          - **BabyBear:** Prover sends a full path to the cap unless $\mathrm{opening\text{-}config}=\mathrm{pruned\text{-}paths}$ and $t_r\ge2h$, where $h$ is the number of digests in the cap (Algorithm 10). In that case, Verifier processes the queried leaves in increasing index order, hashing upward toward the cap. Whenever a sibling subtree contains no queried leaf, Prover supplies its hash. If the next queried leaf lies in the right sibling's subtree, Verifier saves the completed left subtree's hash and moves to that leaf. Once the right subtree's hash is computed, Verifier combines it with the saved left hash and continues upward. For repeated indices, he checks that the leaf hashes agree and continues up the tree from the last occurrence.
>          - **Proth120:** Prover always sends the full authentication path from each queried leaf to its tree's cap, packing each leaf's values separately as 123-bit field elements with zero padding as needed to reach a byte boundary. Verifier hashes the leaf's decoded values as 16-byte big-endian field elements.
>
>       2. Verifier authenticates each leaf against its cap at the tree position specified by Algorithm 10 and folds each polynomial's leaf values using $\mathbf{z}_{\mathrm{fold},r}$ to compute its evaluation at $\mathbf{z}_{\mathrm{query},r,j}$ (evaluation in the remaining variables is already incorporated in the leaf values), according to the leaf encoding:
>
>          - **Coefficient leaves:** For $i=0,\ldots,k_r-1$, Verifier replaces each adjacent pair $c_0,c_1$ of the current values, starting from each polynomial's authenticated coefficients in leaf order, by
>
>            $$
>            \operatorname{Int}[(0,A),(1,B)](z_{\mathrm{fold},r,i})
>            =A+z_{\mathrm{fold},r,i}(B-A)
>            =c_0+z_{\mathrm{fold},r,i}c_1,
>            $$
>
>            where $A$ and $B$ are the corresponding evaluations at $0,1$, and $\operatorname{Int}$ denotes linear interpolation through the specified points.
>
>          - **Evaluation leaves:** For $i=0,\ldots,k_r-1$, Verifier pairs the current values $A,B$ at nonzero coset points $x,-x$ in the configured coset order and replaces each pair by
>
>            $$
>            \frac{A+B+z_{\mathrm{fold},r,i}(A-B)/x}{2}.
>            $$
>
>            Between folding steps, Verifier updates each point $x\leftarrow x^2$.
>
>       3. Verifier sets $a_{\mathrm{query},r,j}$ as follows:
>
>          - **First round:** batch the per-polynomial folded evaluations from step 3.4.2 using the same powers of $r_{\mathrm{batch},\mathrm{whir}}$ and order as in step 1.
>          - **Later rounds:** use the single folded evaluation from step 3.4.2.
>    5. Both parties finish the round according to its type:
>
>       - **Intermediate round:** Both parties update, with $j$ indexing queries in their original draw order:
>
>         $$
>         \begin{aligned}
>         W(\mathbf{x}) &\leftarrow W(\mathbf{x})+r_{\mathrm{batch},\mathrm{evals},r}\,\mathrm{eq}(\mathbf{z}_{\mathrm{ood},r},\mathbf{x})
>           +\sum_{j=0}^{t_r-1}r_{\mathrm{batch},\mathrm{evals},r}^{j+2}\mathrm{eq}(\mathbf{z}_{\mathrm{query},r,j},\mathbf{x}),\\
>         v_{\mathrm{whir}} &\leftarrow v_{\mathrm{whir}}+r_{\mathrm{batch},\mathrm{evals},r} a_{\mathrm{ood},r}+\sum_{j=0}^{t_r-1}r_{\mathrm{batch},\mathrm{evals},r}^{j+2}a_{\mathrm{query},r,j}.
>         \end{aligned}
>         $$
>
>       - **Final round:** Verifier requires $a_{\mathrm{query},r,j}=f(z_{\mathrm{query},r,j})$ for every query. He interprets $\mathbf{c}$ as the monomial coefficients of $F_{\mathrm{final}}$ using the encoding in step 3.2 and requires
>
>         $$
>         v_{\mathrm{whir}}=\sum_{\mathbf{x}\in\{0,1\}^{m_r-k_r}}F_{\mathrm{final}}(\mathbf{x})W(\mathbf{x}).
>         $$
>
> 4. Both parties return $T_{\mathrm{chunk}}$.

---

> **Algorithm 8 — CloseMemory**
>
> **Input:** final state $\mathrm{fin}=\bigl((x_j,\mathrm{ts}_{j,\mathrm{lo}},\mathrm{ts}_{j,\mathrm{hi}})_{j=0}^{31},(\mathrm{pc},\mathrm{ts}_{\mathrm{pc},\mathrm{lo}},\mathrm{ts}_{\mathrm{pc},\mathrm{hi}})\bigr)$, shared challenges $\mathbf{r}_{\mathrm{mem}}=(r_{\mathrm{mem},0},\ldots,r_{\mathrm{mem},5},r_{\mathrm{mem},\eta})$, authenticated products $\mathrm{RS},\mathrm{WS}$.
>
> 1. Verifier forms two multisets for the remaining boundary events. `Initial` contains one write event of value 0 at timestamp 0 for each register, with $\mathrm{addr}$ running from 0 through 31, and one write event of value 0 at timestamp 4 for the PC, using $\mathrm{addr}=0$. `Final` contains one read event for each register and the PC at those same addresses, using their respective values and timestamp limbs from $\mathrm{fin}$. The input products $\mathrm{RS}$ and $\mathrm{WS}$ already include the IT products for RAM ($\mathrm{addr}_{\mathrm{space}}=1$) initialization and teardown.
> 2. Verifier encodes the events by setting $\mathrm{addr}_{\mathrm{space}}=0$ for registers and $\mathrm{addr}_{\mathrm{space}}=2$ for the PC, representing addresses and values with low and high 16-bit limbs and timestamps with low and high 19-bit limbs (reduced modulo $p$ on BabyBear). He then includes the boundary factors
>
>    $$
>    \begin{aligned}
>    \mathrm{WS} &\leftarrow \mathrm{WS}\prod_{\mathbf{t}\in\mathrm{Initial}}L(\mathbf{t}) \\
>    \mathrm{RS} &\leftarrow \mathrm{RS}\prod_{\mathbf{t}\in\mathrm{Final}}L(\mathbf{t})
>    \end{aligned}
>    $$
>
>    where each event $\mathbf{t}=(\mathrm{addr}_{\mathrm{space}},\mathrm{addr}_{\mathrm{lo}},\mathrm{addr}_{\mathrm{hi}},\mathrm{ts}_{\mathrm{lo}},\mathrm{ts}_{\mathrm{hi}},\mathrm{val}_{\mathrm{lo}},\mathrm{val}_{\mathrm{hi}})$ has encoding $L(\mathbf{t})=r_{\mathrm{mem},\eta}+t_0+\sum_{j=0}^5 r_{\mathrm{mem},j}t_{j+1}$.
>
> 3. Verifier requires $\mathrm{RS}=\mathrm{WS}$.

---

> **Algorithm 9 — UpdateProgramHistory**
>
> **Configuration:** Inherit $\mathrm{history\text{-}mode}$ from Algorithm 1a.
>
> **Input:** final state $\mathrm{fin}=\bigl((x_j,\mathrm{ts}_{j,\mathrm{lo}},\mathrm{ts}_{j,\mathrm{hi}})_{j=0}^{31},(\mathrm{pc},\mathrm{ts}_{\mathrm{pc},\mathrm{lo}},\mathrm{ts}_{\mathrm{pc},\mathrm{hi}})\bigr)$ and the verified program’s ordered setup caps `SetupCaps`. **Output:** updated program-history digest $h$.
>
> 1. Verifier reads the previous program-history digest $h_{\mathrm{prev}}\leftarrow(x_{18},\ldots,x_{25})$ from $\mathrm{fin}$ and sets the verified program’s identity digest $\mathtt{EndParams}\leftarrow\mathrm{BLAKE2s}^{\dagger}(\mathrm{pc}\mathbin{\|}0^{15}\mathbin{\|}\mathtt{SetupCaps})$, zero-padding the PC to a block of sixteen 32-bit words and taking the caps in input order.
>
> 2. Verifier computes the new program-history digest $h$ according to $\mathrm{history\text{-}mode}$:
>
>    - **$\mathrm{history\text{-}mode}=\mathrm{base}$:**
>      1. Verifier requires $h_{\mathrm{prev}}=0^8$.
>      2. Verifier sets
>
>         $$
>         h\leftarrow\mathrm{BLAKE2s}^{\dagger}(0^8\mathbin{\|}\mathtt{EndParams}).
>         $$
>
>    - **$\mathrm{history\text{-}mode}=\mathrm{continuation}$:**
>      1. Prover sends the preimage $(h_{\mathrm{prevprev}},\mathtt{EndParams}_{\mathrm{prev}})$, eight 32-bit words each.
>      2. Verifier requires $h_{\mathrm{prev}}=\mathrm{BLAKE2s}^{\dagger}(h_{\mathrm{prevprev}}\mathbin{\|}\mathtt{EndParams}_{\mathrm{prev}})$ to validate Prover's opening of $h_{\mathrm{prev}}$.
>      3. Verifier sets
>
>         $$
>         h\leftarrow
>         \begin{cases}
>         h_{\mathrm{prev}}, & \text{if }\mathtt{EndParams}_{\mathrm{prev}}=\mathtt{EndParams},\\
>         \mathrm{BLAKE2s}^{\dagger}(h_{\mathrm{prev}}\mathbin{\|}\mathtt{EndParams}), & \text{otherwise.}
>         \end{cases}
>         $$
>
> 3. Return $h$.
>
> † _Airbender uses a BLAKE3-inspired variant of BLAKE2s reduced to seven rounds._

---

**Circuit and memory parameters for base/continuation FullStatement.** $\mathrm{profile}$ and $\mathrm{history\text{-}mode}$ fix the instruction-family selection in Algorithm 10; the families have the following row counts and capacity charges.

- **Unrolled instructions:** add/sub/LUI/AUIPC/MOP (family 1); jump/branch/compare (2); shift/binary (3); unsigned multiply/divide (4); word memory (16); subword memory (17). Trace logarithms are 24 except multiply/divide, which uses 23.
- **Delegations:** BLAKE2s, bigint, Keccak special5, theta/rho, column parity and chi5, with trace logarithms $(20,22,22,22,22,22)$ and memory/permutation-argument terms per chunk $(A_d)_d=(44\cdot2^{20},20\cdot2^{22},15\cdot2^{22},17\cdot2^{22},15\cdot2^{22},13\cdot2^{22})$ in that order.
- **IT windows:** standalone IT has $2^{24}$ rows and eight windows of $2^{24}$ 32-bit words per proof. For a unified circuit with $2^n$ rows, each chunk has two windows of $2^n$ words, with identifiers below $2^{29-n}$. Unified covers the first $2^{31}$ bytes and unrolled the full $2^{32}$-byte range.
- **Unified capacity:** Algorithm 2's cycle-count check charges $2^{24}$ cycles per ordinary unified chunk of $2^{23}$ rows and $2^n$ per chunk under `Compression` or `CompressionFinal`.

> **Algorithm 10 — SelectParameters**
>
> **Input:** fixed circuit description $C$ and, for BabyBear, $\mathrm{profile}$, $\mathrm{history\text{-}mode}$ and $\mathrm{commitment\text{-}config}$. **Output:** ordered instruction-family list where applicable, field and transcript, commitment layout, column-packing factor $\mathrm{pack}$ and GKR/WHIR parameters. All layout choices and proof parameters below are fixed before proof messages are read.
>
> **Packing.** The physical column-packing factor $\mathrm{pack}$ is $2^{\mathtt{physical\_packing\_log2}}$ in the WHIR base round. Each packed polynomial represents $\mathrm{pack}$ consecutive columns within one commitment set in its fixed column order. An incomplete final group is completed with identically zero columns; their evaluation claims are therefore zero at every point. Merged memory/witness columns form one set; groups do not cross commitment-set boundaries. Claim groups use the same ordering and zero padding. Coordinate $z_{\mathrm{gkr},n+i}$ binds bit $i$ of the column index within the group, least-significant bit first; these coordinates are appended as the high variables after the trace coordinates.
>
> A set of $c$ columns has $\lceil c/\mathrm{pack}\rceil$ committed polynomials, each with $N=n+\log_2(\mathrm{pack})$ variables. GKR and lookup calculations use $n$; WHIR domain, fold and final-size calculations use $N$. Merged memory/witness columns contribute $\lceil(c_M+c_W)/\mathrm{pack}\rceil$ polynomials.
>
> **Fixed circuit data.** $C$ is the caller’s compiled circuit artifact at the reference revision. The artifact contains the circuit's layer relations, arithmetic constraints, lookup specifications, column layouts and output map:
>
> | Data used by the algorithms | Artifact fields |
> |---|---|
> | Trace row count $2^n$ | `trace_len` |
> | Main layers, their gates and auxiliary relations; main-layer count $L_{\mathrm{main}}$ | `layers`; $L_{\mathrm{main}}$ is its length |
> | Output-table count $s$ and order | `global_output_map`; $s$ is the total number of output addresses |
> | Memory and witness column layouts, committed setup width | `memory_layout`, `witness_layout`, `generic_lookup_tables_width` |
> | Arithmetic constraints and lookup specifications | `degree_1_constraints`, `degree_2_constraints`, `structured_statements`, `generic_lookups`, `range_check_16_lookup_expressions`, `timestamp_range_check_lookup_expressions` |
> | Lookup accesses per row $a$ | `num_generic_lookups` plus the lengths of `range_check_16_lookup_expressions` and `timestamp_range_check_lookup_expressions` |
> | Committed-table entries | `total_tables_size` |
>
> Output tables follow `global_output_map` in `OutputType` order: `PermutationProduct`, `Lookup16Bits`, `LookupTimestamps`, `GenericLookup`, `InitsAndTeardownsProduct`, omitting absent categories and preserving the address order within each category.
>
> Let $d$ be the output dimension (`sumcheck_explicit_output_size_log_2`), equal to $4$ for BabyBear and $2$ for the terminal wrapper. Each output table contains $2^d$ entries. Algorithm 3b makes $n-d$ compression-layer calls and $L_{\mathrm{main}}$ main-layer calls to Algorithm 4, for $L_{\mathrm{main}}+n-d$ GKR layers in total. The main layers are stored in `layers`; the compression layers are derived from the output map and $d$.
>
> **Circuit artifacts and GKR dimensions:**
>
> | Circuit (compiled artifact) | Family ID | $n$ | Main layers $L_{\mathrm{main}}$ | Compression layers $n-d$ | Total GKR layers | Output tables $s$ |
> |---|---|---|---|---|---|---|
> | [add/sub/LUI/AUIPC/MOP](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/circuit_defs/unrolled_circuits/add_sub_lui_auipc_mop/generated/layout.json) | 1 | 24 | 4 | 20 | 24 | 8 |
> | [jump/branch/compare](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/circuit_defs/unrolled_circuits/jump_branch_slt/generated/layout.json) | 2 | 24 | 4 | 20 | 24 | 8 |
> | [shift/binary](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/circuit_defs/unrolled_circuits/shift_binary/generated/layout.json) | 3 | 24 | 4 | 20 | 24 | 8 |
> | [unsigned multiply/divide](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/circuit_defs/unrolled_circuits/mul_div_unsigned/generated/layout.json) | 4 | 23 | 4 | 19 | 23 | 8 |
> | [word memory](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/circuit_defs/unrolled_circuits/load_store_word_only/generated/layout.json) | 16 | 24 | 4 | 20 | 24 | 8 |
> | [subword memory](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/circuit_defs/unrolled_circuits/load_store_subword_only/generated/layout.json) | 17 | 24 | 4 | 20 | 24 | 8 |
> | [unified instructions](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/circuit_defs/unrolled_circuits/unified_reduced_machine/generated/layout.json) | 128 | 23 | 4 | 19 | 23 | 10 |
> | [unified instructions (`CompressionFinal`)](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/circuit_defs/unrolled_circuits/unified_reduced_machine_2_22/generated/layout.json) | 128 | 22 | 4 | 18 | 22 | 10 |
> | [unified instructions (terminal wrapper)](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/circuit_defs/unrolled_circuits/unified_reduced_machine_proth120/generated/layout.json) | 128 | 21 | 5 | 19 | 24 | 10 |
> | [standalone IT](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/circuit_defs/unrolled_circuits/inits_and_teardowns/generated/layout.json) | 255 | 24 | 3 | 20 | 23 | 2 |
> | [BLAKE2s](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/circuit_defs/blake2_with_compression/generated/layout.json) | 0x7c7 | 20 | 8 | 16 | 24 | 6 |
> | [bigint](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/circuit_defs/bigint_with_control/generated/layout.json) | 0x7ca | 22 | 6 | 18 | 24 | 8 |
> | [Keccak special5](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/circuit_defs/keccak_special5/generated/layout.json) | 0x7cb | 22 | 6 | 18 | 24 | 6 |
> | [Keccak theta/rho](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/circuit_defs/keccak_theta_rho/generated/layout.json) | 0x7cc | 22 | 6 | 18 | 24 | 6 |
> | [Keccak column parity](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/circuit_defs/keccak_column_parity/generated/layout.json) | 0x7cd | 22 | 5 | 18 | 23 | 6 |
> | [Keccak chi5](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/circuit_defs/keccak_chi5/generated/layout.json) | 0x7ce | 22 | 5 | 18 | 23 | 6 |
>
> **Program setup caps (Algorithm 1a, base/continuation):**
>
> | $\mathrm{profile}$ | $\mathrm{history\text{-}mode}$ | Instruction-family IDs, in order | Setup-cap count |
> |---|---|---|---|
> | Unrolled | Base | 1, 2, 3, 4, 16, 17 | 6 |
> | Unrolled | Continuation | 1, 2, 3, 16 | 4 |
> | Unified | Base or continuation | 128 (unified) | 1 |
>
> **Other family identifiers:** standalone IT uses 255. Delegation types BLAKE2s, bigint, Keccak special5, theta/rho, column parity and chi5 use their fixed CSR numbers: 0x7c7, 0x7ca, 0x7cb, 0x7cc, 0x7cd and 0x7ce, respectively.
>
> In Algorithm 2, Prover sends all six delegation counts in this order. Base mode permits all six types. Continuation mode permits only BLAKE2s when $\mathrm{commitment\text{-}config}=\mathrm{separate}$ and none for either merged configuration.
>
> In base/continuation mode, `ProgramSetupCaps` contains one cap per selected instruction family, including families with zero chunks. Neither its count nor its family list is sent in the proof. $\mathrm{commitment\text{-}config}$ does not change this selection.
>
> 1. For BabyBear, select the ordered instruction-family list from the program setup caps table and the other families from their fixed identifiers. For Proth120, use the fixed terminal wrapper entry in the circuit artifacts table. The BabyBear instruction circuits use a $2^{22}$-byte ROM and the Proth120 wrapper circuit uses a $2^{19}$-byte ROM. From $C$, take the trace dimension $n$, memory/witness/committed-setup widths $(c_M,c_W,c_S)$, output-table count $s$ and order, and GKR layer relations and counts.
> 2. For BabyBear, use the shared memory challenges from Algorithm 1a and select a parameter row:
>
>    - **$\mathrm{commitment\text{-}config}=\mathrm{separate}$:** for instruction circuits and standalone IT, set $\mathrm{pack}=1$ and select the ordinary row by $n$, using the $n=23$ circuit for unified instructions. For delegation circuits, select the delegation row with $\mathrm{pack}=4$ for BLAKE2s and $1$ for the other five.
>    - **$\mathrm{commitment\text{-}config}\in\{\mathrm{merged},\mathrm{merged\text{-}feeder}\}$:** require $\mathrm{profile}=\mathrm{unified}$, $\mathrm{history\text{-}mode}=\mathrm{continuation}$ and a unified instruction circuit $C$. Set $\mathrm{pack}=1$. For merged, select the $n=23$ unified instruction circuit and the `Compression` row. For merged-feeder, select the $n=22$ unified instruction circuit and the `CompressionFinal` row.
>
>    For the Proth120 wrapper, use one chunk without delegation calls, with $n=21$, $\mathrm{pack}=8$ and the terminal wrapper row.
>
>    Use the selected field's transcript rules defined above. Unsupported combinations have no Verifier instance.
> 3. Set the cap size $h$ to 4 digests for `Compression`, 8 for the terminal wrapper and 16 otherwise. BabyBear uses 256-bit seven-round BLAKE2s digests. The wrapper keeps the first 25 bytes of each Keccak256 Merkle digest and zero-pads it to 32 bytes for node hashing and cap absorption. For the ordinary and delegation rows, `MemoryCaps`, `WitnessCaps` and `SetupCaps` commit the nonempty groups $M,W,S$, respectively. For `Compression`, `CompressionFinal` and the terminal wrapper, `MemoryCaps` commits $M\mathbin{\|}W$, `SetupCaps` commits $S$ and `WitnessCaps` is empty. Each nonempty group has one cap. Use the fixed column order within each group and batch the resulting polynomial claims in memory/witness/setup order.
> 4. Set $N=n+\log_2(\mathrm{pack})$. For each round $r$, set $m_r=N-\sum_{i<r}k_i$, $|D_r|=2^{m_r}L_r$ and $2^{k_r}$ leaf values per committed polynomial. A full path to the cap has $\log_2|D_r|-k_r-\log_2h$ siblings. The terminal wrapper's round-zero setup paths stop at the embedded setup frontier, at depth 10 from the root (21 siblings). Base leaves contain base-field values; later leaves contain elements of $E$.
>
>    Take the generator of $D_r$ from the field's `TWO_ADICITY_GENERATORS` table at index $\log_2|D_r|$. For query index $I=I_{r,j}$, the Merkle leaf index is
>
>    $$
>    2^{m_r-k_r}\operatorname{bitrev}_{\log_2 L_r}(I\bmod L_r)+\lfloor I/L_r\rfloor,
>    $$
>
>    where $\operatorname{bitrev}_b$ reverses $b$ bits. Require power-of-two domains, $L_r\ge2$, $1\le k_r\le m_r$ except for the delegation row's $k_0=0$, $h2^{k_r}\le|D_r|$, $m_r-k_r\ge4$ before intermediate commitments and $1\le N-\sum_rk_r$. The largest domains in the selected rows have size $2^{27}$ for BabyBear and $2^{32}$ for the terminal wrapper. Set the final coefficient count to $2^{N-\sum_r k_r}$.
> 5. Set $\ell$ to the total number of committed polynomials after packing and $F=\lfloor\log_2|E|\rfloor$ (123 for BabyBear, 122 for Proth120). Set $D_{\mathrm{lookup}}=(a2^n+T)\max(1,c_S)$, where $a$ counts lookup accesses per row and $T$ counts committed-table entries plus the $2^{16}$ range table and $2^{19}$ timestamp table when used. With $B(x)=\lceil\log_2\max(1,x)\rceil$, select:
>
>    $$
>    \begin{aligned}
>    \ell_{\mathrm{lookup}}&=\max(0,100-\max(0,F-B(D_{\mathrm{lookup}}))) \\
>    \ell_{\mathrm{batch}}&=\max(0,100-\max(0,F-N-\log_2L_0-B(\ell)))
>    \end{aligned}
>    $$
>
>    Use $\ell_{\mathrm{lookup}}$ for the lookup-PoW threshold in Algorithm 3a, step 4, and $\max(20,\ell_{\mathrm{lookup}})$ for the combined memory/lookup-PoW threshold in Algorithm 1b, step 3. Use $\ell_{\mathrm{batch}}$ for the batching-PoW threshold in Algorithm 3b, step 3.
>
> 6. Return the ordered instruction-family list where applicable, and the selected field, transcript, commitment layout, column-packing factor, schedules, sizes and PoW thresholds.
>
> **Parameter rows:** The schedules below use `Sec100` under `PessimisticConjecture`. $\mathbf{L}=(L_0,L_1,\ldots)$ lists base then intermediate expansion factors; $\mathbf{k},\mathbf{t},\mathbf{b}$ list folds, query counts and query-PoW bits per round. The delegation row has one value per committed polynomial in each base leaf. Its first round commits to the batched polynomial before any folding. The ordinary schedules cover $N=20,\ldots,24$; the listed instruction and standalone IT circuits use $N=23$ or $24$.
>
> | Parameter row | $N$ | $\mathbf{k}$ | $\mathbf{L}$ | $\mathbf{t}$ | $\mathbf{b}$ |
> |---|---|---|---|---|---|
> | Ordinary | 20 | (1,5,5,4,4) | (2,256,4096,8192,16384) | (89,12,8,7,7) | (26,20,20,25,19) |
> | Ordinary | 21 | (1,5,5,5,4) | (2,64,2048,8192,16384) | (89,15,9,7,7) | (26,25,18,25,19) |
> | Ordinary | 22 | (1,5,5,5,5) | (2,64,2048,8192,16384) | (89,15,9,7,7) | (26,25,18,25,19) |
> | Ordinary | 23 | (1,5,5,5,4) | (2,16,512,8192,16384) | (89,23,10,8,7) | (26,24,25,14,19) |
> | Ordinary | 24 | (1,5,5,5,4,3) | (2,16,512,8192,16384,131072) | (89,23,10,8,7,6) | (26,24,25,14,19,15) |
> | Delegation | 22 | (0,6,5,5,5) | (2,32,2048,8192,16384) | (89,18,9,7,7) | (26,25,18,25,19) |
> | `Compression` | 23 | (1,5,5,5,4) | (4,32,1024,32768,1048576) | (45,18,9,6,5) | (25,25,25,25,17) |
> | `CompressionFinal` | 22 | (1,5,5,5,3) | (16,32,1024,32768,1048576) | (23,18,9,6,5) | (24,25,25,25,17) |
> | Terminal wrapper | 24 | (1,4,4,4,5) | $(2^8,2^9,2^{12},2^{17},2^{21})$ | (11,10,7,5,4) | (27,25,30,30,30) |
>
> Each intermediate commitment has one OOD sample. For the terminal wrapper, each fold in a round uses that round's folding-PoW threshold from $(10,10,9,10,10)$, and the four OOD draws use $(18,20,26,30)$ bits in order. These thresholds are zero for the BabyBear rows.
>
> Parameter sources: [ordinary schedules](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/prover/src/gkr/prover_config/example_configs/pessimistic_conjecture.rs#L19-L131), [delegation packing and schedule](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/prover/src/gkr/prover_config/example_configs/pessimistic_conjecture.rs#L446-L482), [compression and terminal wrapper schedules](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/prover/src/gkr/prover_config/example_configs/special_configs.rs#L64-L237), [lookup and batching PoW](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/prover/src/gkr/prover_config/pow_bits.rs#L37-L201), [terminal wrapper Merkle hashing](https://github.com/matter-labs/zksync-airbender/blob/8c24e61e90b23da0a0c50fedf3e5e9d98c277c24/prover/src/merkle_trees/keccak256_hash_leafs.rs#L42-L66).

---

> **Recursion chain**
>
> **Public input:** the base program binary $B$, the agreed circuit definitions and parameters (Algorithm 10), and the expected sequence of changes in binary or proving configuration along the recursion path. **Prover input:** the sequence of 32-bit words Prover supplies to $B$ during execution. **Prover output:** the final proof $\pi_T$. **Verifier output:** the base program's output $\mathbf{y}$ on acceptance.
>
> **Protocol**
>
> 1. **Base layer.** Prover runs $B$ on the program input and uses the resulting execution trace to construct the circuit witness. Prover proves this execution using Algorithm 1a with $\mathrm{profile}_0\leftarrow\mathrm{unrolled}$, $\mathrm{history\text{-}mode}_0\leftarrow\mathrm{base}$ and $\mathrm{commitment\text{-}config}_0\leftarrow\mathrm{separate}$. The resulting base proof $\pi_0$ contains the setup caps `ProgramSetupCaps` identifying the program's circuit setup, the final Airbender RISC-V machine state $\mathrm{fin}$ (with the PC expected at the unique address where $B$ terminates successfully), and one proof per chunk of the execution. The final registers $x_{10},\ldots,x_{17}$ hold the base program's output $\mathbf{y}$, and the history registers $x_{18},\ldots,x_{25}$ must all be zero because the base proof has no preceding program history.
> 2. **Recursive steps.** Let $T\ge0$ be the number of recursive steps Prover decides to take. At each step $j=1,\ldots,T$, Prover proves the execution of a Verifier program that checks the preceding proof $\pi_{j-1}$.
>    1. **Proving configuration.** Prover sets how $\pi_j$ will be verified:
>
>       $$
>       \mathrm{verification}_j\leftarrow
>       \begin{cases}
>       \mathrm{terminal}, & \text{if }j=T,\\
>       \mathrm{recursive}, & \text{otherwise.}
>       \end{cases}
>       $$
>
>       Let $\mathrm{algorithm}_j$ denote the algorithm Prover uses to produce $\pi_j$ at recursion step $j$:
>
>       $$
>       \mathrm{algorithm}_j\leftarrow
>       \begin{cases}
>       \text{Algorithm 1a}, & \text{if }\mathrm{commitment\text{-}config}_{j-1}\ne\mathrm{merged\text{-}feeder},\\
>       \text{Algorithm 1b}, & \text{if }\mathrm{verification}_j=\mathrm{terminal}\land\mathrm{commitment\text{-}config}_{j-1}=\mathrm{merged\text{-}feeder}.
>       \end{cases}
>       $$
>
>       If $\mathrm{algorithm}_j=\text{Algorithm 1a}$, Prover also sets the history mode, profile, commitment configuration and opening configuration.
>
>       $$
>       \begin{aligned}
>       \mathrm{history\text{-}mode}_j &\leftarrow \mathrm{continuation},\\
>       \mathrm{profile}_j &\leftarrow
>       \begin{cases}
>       \mathrm{unrolled}\text{ or }\mathrm{unified}, & \text{if }\mathrm{profile}_{j-1}=\mathrm{unrolled},\\
>       \mathrm{unified}, & \text{if }\mathrm{profile}_{j-1}=\mathrm{unified},
>       \end{cases}\\
>       \mathrm{commitment\text{-}config}_j &\leftarrow
>       \begin{cases}
>       \mathrm{separate}, & \text{during ordinary recursion},\\
>       \mathrm{merged}, & \text{for the first two merged-commitment compression steps},\\
>       \mathrm{merged\text{-}feeder}, & \text{for the third merged-commitment compression step,}
>       \end{cases}\\
>       \mathrm{opening\text{-}config}_j &\leftarrow \mathrm{full\text{-}paths}\text{ or }\mathrm{pruned\text{-}paths}.
>       \end{aligned}
>       $$
>
>       *On profile: Prover typically switches from unrolled to unified circuits once the estimated cycle count for the next Verifier execution is below a chosen threshold, then repeats unified recursion until the proof has one unified instruction chunk and one BLAKE2s delegation chunk.*
>
>       *On commitment-config: Once a unified proof with separate commitments has one instruction chunk and one BLAKE2s delegation chunk, Prover may stop or perform all three merged-commitment compression steps consecutively. For terminal verification, the third and final compression proof can go directly to Algorithm 1a or be wrapped in one further recursion step for Algorithm 1b.*
>
>    2. **Verifier program.** Prover selects the RISC-V build of Algorithm 1a that checks $\pi_{j-1}$. Each build fixes $\mathrm{verification}_{j-1}=\mathrm{recursive}$ and on success returns the base program's output and the updated program-history digest in its final registers. Its circuit verifiers and proof parameters match the configuration of $\pi_{j-1}$:
>
>       | Verifier build | $\mathrm{profile}_{j-1}$ | $\mathrm{history\text{-}mode}_{j-1}$ | $\mathrm{commitment\text{-}config}_{j-1}$ | $\mathrm{opening\text{-}config}_{j-1}$ | Delegations accepted in $\pi_{j-1}$ | Blake2s implementation | ROM bytes |
>       |---|---|---|---|---|---|---|---|
>       | Unrolled base | unrolled | base | separate | full-paths | all | delegation calls | $2^{22}$ |
>       | Unrolled continuation | unrolled | continuation | separate | full-paths | Blake2s | delegation calls | $2^{22}$ |
>       | Unified continuation | unified | continuation | separate | full-paths | Blake2s | delegation calls | $2^{22}$ |
>       | Unified continuation (for compression) | unified | continuation | separate | pruned-paths | Blake2s | special opcodes | $2^{22}$ |
>       | Unified compression | unified | continuation | merged | pruned-paths | none | special opcodes | $2^{22}$ |
>       | Unified feeder (for L1) | unified | continuation | merged-feeder | pruned-paths | none | special opcodes | $2^{19}$ |
>
>       *On Verifier builds: For the unified BabyBear and L1 paths, Prover starts with Unrolled base and continues recursively in table order, moving from unrolled to unified circuits. If Prover chooses merged-commitment compression, it switches to the unified build that computes BLAKE2s inline, so the build needs no delegation calls. Prover proves that execution with merged memory/witness commitments, a proof format that only Unified compression and Unified feeder accept. Unified compression checks the first two compression proofs in turn. If Prover chooses L1 wrapping, Unified feeder then checks the third and final compression proof, running under a smaller ROM so that its lookup tables fit the wrapper's smaller chunk size.*
>
>    3. **Prove the Verifier's execution.** Prover runs the binary selected in step 2.2 with $\pi_{j-1}$ as its input (read using Airbender's non-determinism CSR instruction) and uses the execution trace to construct the circuit witness. Prover proves this execution using the algorithm and configuration from step 2.1 to obtain $\pi_j$.
>
>       *On compression: For direct BabyBear verification, Prover chooses how far to recurse, weighing the cost of another proving step against the savings in verification work. If Prover chooses merged-commitment compression, it reduces the number of unified instruction chunks from two in the first merged proof to one in the second, keeping $2^{23}$ rows per chunk. For the merged-feeder proof, Prover then halves the chunk size to $2^{22}$ rows so that verifying the proof fits in one Proth120 wrapper chunk. Column packing and the terminal-wrapper WHIR schedule from Algorithm 10 keep Ethereum calldata for $\pi_T$ small.*
>
> 3. **Terminal verification.** Prover outputs $\pi_T$ and sends it to Verifier for terminal verification. Verifier derives the expected program-history digest, then checks $\pi_T$ with Algorithm 1a for BabyBear or Algorithm 1b for L1 wrapping:
>
>    1. **Expected terminal history digest.** Verifier follows the expected sequence of changes in binary or proving configuration from the public input, starting with $B$ and continuing through the last BabyBear proof. For each binary, Verifier selects the instruction families using the $(\mathrm{profile},\mathrm{history\text{-}mode})$ under which its execution is proved, then builds their setup columns, using the binary to populate the relevant ROM and decoder tables. Verifier commits to each family's setup columns in order using Algorithm 10's base commitment parameters for that proof's $\mathrm{commitment\text{-}config}$ to obtain `SetupCaps`. Let $\mathrm{PC}_{\mathrm{ok}}$ be the address of the last instruction in the binary's unique successful exit sequence. Verifier computes `EndParams`, the binary's identity digest under this configuration, as in Algorithm 9:
>
>       $$
>       \mathtt{EndParams}\leftarrow\mathrm{BLAKE2s}^{\dagger}(\mathrm{PC}_{\mathrm{ok}}\mathbin{\|}0^{15}\mathbin{\|}\mathtt{SetupCaps}).
>       $$
>
>       Verifier initializes $h\leftarrow0^8$ and hashes the identity digests in order through the last BabyBear proof, skipping consecutive repeats:
>
>       $$
>       h\leftarrow\mathrm{BLAKE2s}^{\dagger}(h\mathbin{\|}\mathtt{EndParams}).
>       $$
>
>       Verifier sets $\mathtt{ExpectedHistoryDigest}\leftarrow h$.
>
>       - **BabyBear:** The history digest covers the entire expected recursion path.
>       - **L1 wrapping:** The history digest covers every step of the expected path except the final one (the L1 wrapper). For the final wrapper step, derive the Unified feeder build's successful exit PC as above and compute its setup cap using Algorithm 10's Proth120 wrapper parameters. Both values are hardcoded in the L1 verifier.
>
>       *On precomputation: Verifier can precompute this digest once per accepted path and reuse it across proofs.*
>
>    2. **Verify the final proof.** Using the path's configuration and the expected history digest from step 3.1, Verifier checks $\pi_T$ with Algorithm 1a ($\mathrm{verification}=\mathrm{terminal}$) for a BabyBear proof or Algorithm 1b for an L1 wrapper proof. On success, Verifier accepts and returns $\mathbf{y}$. Otherwise Verifier rejects.

---

**References:** [GKR](https://people.cs.georgetown.edu/jthaler/GKRNote.pdf), [LogUp](https://eprint.iacr.org/2022/1530), [GKR lookup compression](https://eprint.iacr.org/2023/1284), [WHIR](https://eprint.iacr.org/2024/1586), [Two Shuffles Make a RAM](https://eprint.iacr.org/2023/1115).
