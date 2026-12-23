# Appendix — Protocol algorithms and soundness

Implementation reference: `av_gkr_compiler` at [`5b09074d`](https://github.com/matter-labs/zksync-airbender/commit/5b09074d72452a435b9b4b2a31a7a6e5115d4030).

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
> **Transcript flow across FullStatement.** In base/continuation mode, `FullStatement` first absorbs the final state (register values, PC and timestamps) and all chunks' memory commitments (Merkle tree caps), with circuit-family identifiers and RAM initialization/teardown window identifiers. These identify the circuit types and RAM ranges associated with the commitments. Before absorbing a Merkle-cap sequence, it zero-pads to the next block boundary; successive absorb calls otherwise concatenate without padding. This precommitment binds the selected memory events before the shared challenges $\mathbf{r}_{\mathrm{mem}}$ are drawn (Algorithms 1a and 2).
>
> Each chunk starts a fresh transcript by absorbing its window identifiers, $\mathbf{r}_{\mathrm{mem}}$, and commitments to its setup, memory and remaining witness, omitting absent witness groups (Algorithm 3a). Chunk transcripts proceed in parallel through GKR and WHIR; in the end, chunks' verified memory products are combined without further challenges.
>
> Prover prepares the memory commitments and computes the shared challenges before emitting the proof. Verifier reconstructs the memory transcript during `VerifyChunks` and authenticates the supplied challenges afterward.
>
> The `TerminalStatement` (Algorithm 1b) variant instead initializes one transcript by absorbing the final state, window identifiers, setup cap and merged memory/witness cap. After the combined memory/lookup PoW, both parties draw $\mathbf{r}_{\mathrm{mem}}$ followed by $\mathbf{r}_{\mathrm{lookup}}$ and continue that same transcript through GKR and WHIR.
>
> **Modular reduction sampling.** For BabyBear, each base-field challenge is a drawn 32-bit word reduced modulo $p$. Each extension-field challenge combines four such samples as coefficients in a fixed basis of $E$. Assuming independent uniform transcript words, each reduced coefficient has at most three preimages.
>
> For Proth120, let $S_0$ be the transcript seed before drawing. For each successive challenge $i\ge1$, compute $S_i=\mathrm{Keccak256}(S_{i-1})$ and reduce the first 128 bits of $S_i$, interpreted as a big-endian integer, modulo $q$. Retain $S_i$ as the seed for the next transcript operation. Assuming independent uniform hash outputs, each reduced field element has at most $\lceil2^{128}/q\rceil=37$ preimages among the 128-bit inputs.
>
> Assuming independent uniform hash output, for any fixed $a\in E$:
>
> $$
> \Pr[\text{challenge}=a]\le\mu=
> \begin{cases}
> (3/2^{32})^4=81/2^{128}\approx 2^{-121.66}, & \text{BabyBear},\\
> \lceil2^{128}/q\rceil/2^{128}=37/2^{128}\approx 2^{-122.79}, & \text{Proth120}.
> \end{cases}
> $$
>
> This accounts for modulo bias, so a fixed nonzero polynomial of total degree $d$ vanishes with probability $\le d\mu$ under independent challenge sampling.
>
> **Soundness.** In an idealized model with fresh, independent uniform draw words, for any algebraic check using challenges from a PoW-protected absorb–draw round and any transcript prefix and candidate nonce chosen before seeing those words:
>
> $$
> \Pr[\text{PoW check passes}\;\land\;\text{a false algebraic claim is accepted}] \le 2^{-b}\varepsilon
> $$
>
> where $\varepsilon$ bounds the algebraic soundness error of the ensuing protocol step, conditioned on the preceding transcript and no earlier soundness failure. The protocol analyses below determine $\varepsilon$, including sampling bias through $\mu$ and any permitted adaptive continuation. Algorithm 10, step 5 selects the lookup-PoW threshold using $\mu$ and the base list-size bound. It remains to show that the PoW thresholds meet their targets for the protected tests with their corresponding algebraic degrees. Composition must account for all such rounds, adversarial attempts, and earlier soundness failures. A Fiat–Shamir soundness reduction in the random-oracle model remains to be established.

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
> - $\mathrm{commitment\text{-}config}\in\{\mathrm{separate},\ \mathrm{merged}\text{ if }\mathrm{profile}=\mathrm{unified}\land\mathrm{history\text{-}mode}=\mathrm{continuation}\}$. Separate uses distinct Merkle trees for each chunk's memory and remaining-witness columns. Merged commits both column groups under one shared Merkle tree for all three BabyBear compression steps. These options further impose restrictions on the WHIR (Algorithm 7) trace dimensions, LDE ratios, query counts, and PoW grinding difficulties selected for instruction circuits by Algorithm 10.
> - $\mathrm{opening\text{-}config}\in\{\mathrm{full\text{-}paths},\mathrm{pruned\text{-}paths}\}$. Full-paths sends a complete Merkle path for each opening. Pruned-paths omits sibling hashes that Verifier can reconstruct from other openings in the same tree, in the WHIR rounds specified by Algorithm 7.
> - $\mathrm{verification}\in\{\mathrm{recursive},\mathrm{terminal}\}$. Recursive forwards the application result and updated history digest in registers to the next layer. Terminal closes recursion by checking the digest against the caller's `ExpectedHistoryDigest`.
>
> **Input ($\mathrm{verification}=\mathrm{terminal}$):** `ExpectedHistoryDigest` for the program-history digest expected by the caller for this recursion path. **Output ($\mathrm{verification}=\mathrm{terminal}$):** the verified program's output $\mathbf{y}$, returned to the caller (the recursion chain uses $\mathbf{y}$ to forward the base program's result).
>
> **Protocol**
>
> 1. Prover sends `ProgramSetupCaps` (each cap containing the 256-bit digests of all nodes at depth 4 of its Merkle tree, or depth 3 for merged commitments), one program-dependent setup cap per instruction family selected by $\mathrm{profile}$ and $\mathrm{history\text{-}mode}$ (Algorithm 10). Each cap jointly commits to that family's committed setup columns, including any program-independent columns grouped with the program-dependent ones. Prover then sends the final RISC-V register values $x_0..x_{31}$ and timestamp limbs, then PC and timestamp limbs. The claimed final state contains 99 raw 32-bit words:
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
> 1. Prover sends the final register values $x_0,\ldots,x_{31}$ as little-endian 32-bit words, then the register timestamps in the same order and the PC timestamp, followed by the wrapper chunk’s merged memory/witness cap `MemoryCaps` (the digests of all 32 nodes at depth 5 of the Merkle tree, each truncated to 25 bytes as specified in Algorithm 10, step 3). Prover packs the 33 timestamps consecutively as pairs of 19-bit limbs, low then high, with the most significant bit first in each limb. Verifier pads each received cap digest with seven trailing zero bytes, requires the two trailing timestamp padding bits to be zero and uses the hardcoded successful exit PC for the feeder to reconstruct $\mathrm{fin}$ in the 99-word format from Algorithm 1a, step 1.
> 2. Both parties set the RAM initialization/teardown window identifiers $\mathbf{b}\leftarrow(0,1)$ and take `SetupCaps` to be the Verifier’s hardcoded cap (the digests of all 32 nodes at depth 5 of the setup Merkle tree). They then initialize $T_{\mathrm{mem{+}}}$ with seed $\mathrm{Keccak256}(\mathrm{fin}\mathbin{\|}\mathbf{b}\mathbin{\|}\mathtt{SetupCaps}\mathbin{\|}\mathtt{MemoryCaps})$, using little-endian 32-bit words for the seed preimage and reversing the bytes within each word of the padded `MemoryCaps` digests.
> 3. Prover sends the 64-bit memory/lookup-PoW nonce. Both parties absorb it into $T_{\mathrm{mem{+}}}$ and draw one 256-bit PoW word. Verifier requires the number of leading zero bits to meet the combined memory/lookup-PoW threshold specified in Algorithm 10. Both parties then sample $\mathbf{r}_{\mathrm{mem}}=(r_{\mathrm{mem},0},\ldots,r_{\mathrm{mem},5},r_{\mathrm{mem},\eta})\in E^7$, followed by $\mathbf{r}_{\mathrm{lookup}}=(r_{\mathrm{lookup},\alpha},r_{\mathrm{lookup},\beta})\in E^2$, from subsequent drawn words.
> 4. Let `SetupFrontierCaps` be the Verifier's hardcoded cap at depth 10, prechecked to hash up to `SetupCaps` (depth 5). Using circuit $C$ from Algorithm 10's terminal-wrapper entry, run $\mathrm{SeededChunk}(C,\mathbf{r}_{\mathrm{mem}},\mathbf{r}_{\mathrm{lookup}},\mathbf{b},(\mathtt{MemoryCaps},\varnothing,\mathtt{SetupFrontierCaps}),T_{\mathrm{mem{+}}})$ (Algorithm 3b), obtaining $(\mathrm{RS}_{\mathrm{chunk}},\mathrm{WS}_{\mathrm{chunk}})$ and $(\mathrm{RS}_{\mathrm{IT}},\mathrm{WS}_{\mathrm{IT}})$, together with the updated $T_{\mathrm{mem{+}}}$.
> 5. Run $\mathrm{CloseMemory}(\mathrm{fin},\mathbf{r}_{\mathrm{mem}},\mathrm{RS}_{\mathrm{chunk}}\mathrm{RS}_{\mathrm{IT}},\mathrm{WS}_{\mathrm{chunk}}\mathrm{WS}_{\mathrm{IT}})$ (Algorithm 8).
> 6. **Terminal checks:** Verifier reads the previous program-history digest $h_{\mathrm{prev}}\leftarrow(x_{18},\ldots,x_{25})$ from $\mathrm{fin}$ and requires $h_{\mathrm{prev}}=\mathtt{ExpectedHistoryDigest}$.
> 7. On success, Verifier accepts and returns $\mathbf{y}=(x_{10},\ldots,x_{17})$ from $\mathrm{fin}$ to the caller.
>
> *On L1, the EVM verifier embeds the successful exit PC and setup cap. The consuming contract completes step 6 by checking the reported history digest against its expected value.*
>
> **Soundness — statement composition (conditional)**
>
> **Standard path (Algorithm 1a; adapted).** For base/continuation mode, assume commitment binding, Algorithm 2's participant-binding lemma, and Algorithm 8's event-encoding and execution-reconstruction premises. Outside the chunk-verification failure events, all accepted chunks satisfy their local relations and export the correct selected memory-event products. Participant binding fixes the event multisets before memory-challenge sampling; Algorithm 1a, step 4 authenticates the supplied challenges against that transcript. Algorithm 8 then bounds acceptance of unequal read/write multisets by $\varepsilon_{\mathrm{mem}}\le N\mu$. If the multisets are equal, their boundary conditions and the local relations jointly imply an execution ending at $\mathrm{fin}$. Thus false execution acceptance requires a chunk-verification failure or a memory-fingerprint collision, giving
>
> $$
> \varepsilon_{\mathrm{exec}}\le\varepsilon_{\mathrm{mem}}+\sum_i\varepsilon_{\mathrm{chunk},i}.
> $$
>
> Here $\varepsilon_{\mathrm{chunk},i}$ includes all local lookup, GKR and PCS errors of Algorithm 3b, counted once, with the sum bounded over permitted participant collections. Each component bound must hold for adversarial choices conditioned on the preceding transcript and no earlier soundness failure. The resulting execution claim is relative to the supplied setup identities; Algorithm 9 binds the program history, and Algorithm 1a, step 7 checks it against the expected history for the chosen path.
>
> **Terminal path (Algorithm 1b; conditional).** Algorithm 1b fixes one circuit and absorbs $\mathrm{fin}$, window identifiers and setup/memory caps before drawing the memory and lookup challenges, then invokes the shared local verification in Algorithm 3b. Applying the same local-verification and memory-closure decomposition requires terminal-specific memory-table/event binding, event-count and Algorithm 8 reconstruction premises; Algorithm 2's participant-binding argument is not invoked. These remain proof obligations, together with the packed-claim reduction and configuration-specific opening guarantees identified below. The approved wrapper fixes the feeder’s setup and successful exit PC, and Algorithm 1b, step 6 checks the carried history digest. The recursion-chain section supplies the recursive handoff premises.
>
> These component bounds enter the whole-system Fiat–Shamir analysis described in the final soundness section.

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
>       - **Unified instruction circuit:** Verifier requires $1\le n_{\mathrm{IT}}\le n$ and, if $\mathrm{commitment\text{-}config}=\mathrm{merged}$, $n\le3$.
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
>
> **Soundness — participant/window binding (new, conditional).** Assume Algorithm 3b's local correctness. The required precommitment guarantee links the participating circuits, their memory data and window identifiers to the memory events tested by Algorithm 8, before the shared memory challenges are sampled. Participant interpretation despite the omitted proof counts, and memory-table binding exported by Algorithm 7 through Algorithm 3b, are the two parts of this requirement. Both remain conditional imports here. Together they justify the fingerprint analysis; local circuit correctness and Algorithm 8's memory-consistency and reconstruction arguments then connect the accepted events to the claimed computation.
>
> For each fixed circuit, its committed memory columns and window identifiers determine the exported events. Addresses, values, timestamps and execution selectors come from those columns or fixed circuit constants; initialization/teardown addresses combine the window identifiers with fixed virtual row addresses. The circuit's access layout and execution selectors determine multiplicities and inactive-row contributions. Program setup and separate witness columns constrain whether these values satisfy the circuit, but cannot change the exported events in a locally correct completion with the same memory columns, circuit and identifiers. This explains why their omission from the memory prefix preserves the events under the stated binding assumptions.
>
> The bound participant list fixes the chunk counts. For unified chunks, excluded identifier pairs are $(0,0)$ and selected pairs are strictly increasing, so the identifiers fix the contributing suffix. The absorbed final state fixes Algorithm 8's register/PC boundary events. Algorithm 2 therefore accumulates the prescribed products of events fixed before the shared challenges; its capacity accounting bounds their number. After Algorithm 1a authenticates those challenges, Algorithm 8 supplies the memory-fingerprint bound and the event-encoding, RAM-boundary-coverage and execution-reconstruction premises.
>
> **TODO — numerical composition:** after resolving participant binding and Algorithm 7's memory-table binding export, account for any candidate-list or alternative-interpretation losses, combine them with the imported local and memory-fingerprint errors, and charge each failure once.
>
> **Retained draft obligations (to reconcile with the argument above):**
>
> Required participant-binding lemma: under commitment binding, for each fixed memory-transcript prefix immediately before the nonce, all completions satisfying the local chunk relations and participant checks induce the same selected read/write event multisets, including multiplicities and Algorithm 8's boundary events, independently of the subsequently sampled memory challenges. Its proof must establish that the encoding fixes the participating caps and their interpretation sufficiently to determine these multisets. In particular, proof counts, `ProgramSetupCaps` and separate witness caps are omitted from this prefix: varying them while preserving the prefix must not change event selection, tuple values or multiplicities. Later absorption of setup/witness caps into chunk transcripts does not establish this earlier binding. This lemma remains a proof obligation.
>
> For unified chunks, the authenticated window identifiers determine which IT products contribute: excluded chunks have $\mathbf{b}=(0,0)$, whereas selected chunks have strictly increasing identifiers. Once the ordered chunk list and its identifiers are bound, these conditions uniquely determine the selected suffix and $n_{\mathrm{IT}}$. Establishing that the selected IT windows supply every RAM boundary required by the execution remains part of Algorithm 8's reconstruction lemma.
>
> Outside local verification failures, setup-cap equality ties instruction chunks to the supplied program setups and delegation chunks to the fixed delegation setups. Circuit-bound, strictly increasing IT windows exclude repeated initialization/teardown windows; complete coverage remains a premise of Algorithm 8's reconstruction lemma. The capacity argument must additionally show that the charged counts bound all selected events, including IT and boundary events in the final $N$ bound. Subject to these obligations, the accumulated products are fingerprints of the fixed multisets, so Algorithm 8's collision bound applies after Algorithm 1a authenticates the shared challenges.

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
> 2. Prover sends `SetupCaps`, `MemoryCaps` and `WitnessCaps` in that order (each cap containing the 256-bit digests of all nodes at depth 4 of its Merkle tree, or depth 3 for merged commitments), using the layout specified by Algorithm 10 for $C$ and $\mathrm{commitment\text{-}config}$.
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
>
> **Soundness — chunk verification (conditional)**
>
> **Preparation premises.** Algorithm 3a supplies the standard prefix and lookup challenges; Algorithm 1b supplies the terminal prefix and both challenge sets. Algorithm 3b continues the supplied transcript without reinitialization. The local argument below assumes the required lookup-data binding before lookup sampling on either path; merely supplying a transcript does not establish that premise. Standard memory-challenge authentication and participant binding remain in Algorithms 1a and 2, while the terminal obligations are stated in Algorithm 1b's soundness discussion.
>
> **GKR composition (step 1).** Fix the circuit, memory and lookup challenges, window identifiers, and memory, witness, and setup columns before the initial point is drawn. If an absorbed output table is wrong, choose one before that draw. Its difference from the correct table has a nonzero multilinear extension of total degree at most $d$, so the initial evaluation misses it with probability at most $d\mu$. In each layer $\ell$ with a violated zero constraint, choose one before its incoming point is drawn. Its multilinear extension has degree at most $m_\ell$, the number of point coordinates. The probability of reaching that layer with the chosen constraint evaluating to zero is at most $m_\ell\mu$, applying the transcript sampling bound in draw order (sumcheck coordinates first, then the pair coordinate for compression).
>
> Otherwise a wrong output or violated constraint yields a wrong incoming claim. Each batch’s claims are fixed before its challenge, including folded claims determined by the endpoints and the pair coordinate. If all layers accept with correct base claims, the last layer with a wrong incoming claim must return only correct claims. Algorithm 4 bounds this event for each layer. Summing over the layers and the set $\mathcal Z$ of layers with zero constraints gives
>
> $$
> \varepsilon_{\mathrm{GKR}}=\min\!\left(1,d\mu+\sum_{\ell\in\mathcal Z}m_\ell\mu+\sum_\ell\varepsilon_{\mathrm{layer},\ell}\right).
> $$
>
> For the Algorithm 10 layouts, let $B=\sum_\ell(k_\ell-1)$ sum the batching degrees. Count one claim per output table in each compression layer, and one per scalar output or zero constraint and two per numerator/denominator pair in each main layer. With $2^n$ rows and $L$ main layers, the total round count is $R=\sum_{j=d}^{n-1}j+Ln$. The coefficient of $\mu$ is $d+B+cR+(n-d)+\sum_{\ell\in\mathcal Z}m_\ell$, where $c=3$ for BabyBear and $c=2$ for Proth120. Its maximum over the 14 BabyBear layouts is $2045$ for BLAKE2s ($4+973+3\cdot344+16+20$). The Proth120 wrapper gives $1118$ ($2+394+2\cdot340+20+22$). Algorithm 7 must bind the base evaluations to the same fixed columns, accounting for any choice among candidate tables.
>
> **Shared local composition (Algorithm 3b; adapted, conditional).** Fix the circuit, layout and transcript prefix before the caller’s PoW check for $\alpha,\beta$. Assume binding commitments, the layer-reduction premises of Algorithm 4, the premises of Algorithm 6’s LogUp theorem and membership corollary, and the opening guarantee of Algorithm 7. Lookup tuples, selectors, tables and multiplicities must be determined by committed columns or public data before $\mathbf{r}_{\mathrm{lookup}}$ is sampled. Outside the GKR and PCS failure events, the supplied output tables are the circuit's actual outputs and its zero constraints hold. Algorithm 6 then returns the selected memory products. If an active query lies outside its table, the membership corollary implies a multiplicity error. Algorithm 6 then bounds the probability that both the caller’s PoW check and the lookup checks pass by $\varepsilon_{\mathrm{lookup}}$. Hence
>
> $$
> \varepsilon_{\mathrm{chunk}}\le\varepsilon_{\mathrm{GKR}}+\varepsilon_{\mathrm{WHIR}}+\varepsilon_{\mathrm{lookup}}.
> $$
>
> **Memory-table binding export (conditional).** By Algorithm 7’s memory corollary, the memory precommitment fixes a list of possible memory columns before $\mathbf r_{\mathrm{mem}}$ is sampled. The local correctness argument and Algorithm 2 must use the same columns. For $L_0>1$, account for the prover’s choice among candidates in the GKR and lookup bounds above and in Algorithm 2’s memory analysis.
>
> Algorithm 4 owns the algebraic verification of the product/rational compression trees; Algorithm 6 owns the lookup fingerprint error; Algorithm 7 owns base-claim batching and opening verification. Algorithm 1a uses the resulting local relation with Algorithm 2's event binding and Algorithm 8's reconstruction premises. The displayed bound covers the unpacked BabyBear path; packed variants require an additional reduction for the pack-coordinate claim merge.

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
>
> **Soundness.**
>
> - **Lemma (pair reduction).** Fix the multilinear input polynomials $f_i$ and the sumcheck point $\mathbf z$. For each endpoint $b\in\{0,1\}$, let $a_{i,b}$ be the value claimed in step 3 for $f_i(b,\mathbf z)$ and let $\Delta_{i,b}=a_{i,b}-f_i(b,\mathbf z)$ be its error. After absorbing the endpoint claims, step 5 draws a single challenge $z_{\mathrm{sumcheck},\mathrm{pair}}$ for all pairs. If any endpoint is wrong, we bound the probability that step 6 nevertheless returns the true value for every pair at the resulting point.
>
>   $$
>   (\exists i,b:\Delta_{i,b}\ne0)\quad\Longrightarrow\quad
>   \Pr\!\left[\forall i:\mathrm{MLE}((a_{i,0},a_{i,1}))(z_{\mathrm{sumcheck},\mathrm{pair}})=f_i(z_{\mathrm{sumcheck},\mathrm{pair}},\mathbf z)\right]\le\varepsilon_{\mathrm{pairs}}.
>   $$
>
>   $$
>   \varepsilon_{\mathrm{pairs}}=\mu.
>   $$
>
>   *__Proof.__ Choose one wrong pair $i$ before the draw. For all interpolated claims to be correct, step 6 must give the correct value for this pair. Folding the true endpoints at $X$ gives $f_i(X,\mathbf z)$ by multilinearity, so the claimed value minus the true value is*
>
>   $$
>   (1-X)a_{i,0}+Xa_{i,1}-f_i(X,\mathbf z)=(1-X)\Delta_{i,0}+X\Delta_{i,1}.
>   $$
>
>   *This error polynomial is nonzero at $0$ or $1$ and has degree at most one. Hence at most one challenge value makes this pair’s folded claim correct, and that value is drawn with probability at most $\mu$.*
>
> - **Theorem (layer reduction).** The gates and input polynomials are fixed before batching and determine each claim’s correct value. For each of the $k\ge1$ claims batched in step 1, let $\Delta_i$ be the claimed value (zero for a zero constraint) minus this correct value. Let $f_j$ be the input polynomial for returned claim $j$. Step 4 computes the cached and virtual setup values. Assume each gate expression in step 2 has degree at most two per coordinate when written out with the full cached and virtual setup expressions.
>
>   $$
>   (\exists i\in\{0,\ldots,k-1\}:\Delta_i\ne0)\quad\Longrightarrow\quad
>   \Pr\!\left[\text{GKRLayer returns and }(\forall j:a'_{\mathrm{gkr},j}=f_j(\mathbf z'_{\mathrm{gkr}}))\right]\le\varepsilon_{\mathrm{layer}}.
>   $$
>
>   $$
>   \begin{aligned}
>   \varepsilon_{\mathrm{layer}}&=
>   \begin{cases}
>   \min(1,\varepsilon_{\mathrm{batch}}+\varepsilon_{\mathrm{sumcheck}}) & \text{if this is a main layer},\\
>   \min(1,\varepsilon_{\mathrm{batch}}+\varepsilon_{\mathrm{sumcheck}}+\varepsilon_{\mathrm{pairs}}) & \text{if this is a compression layer},
>   \end{cases}\\
>   \varepsilon_{\mathrm{batch}}&=\min(1,(k-1)\mu),\\
>   \varepsilon_{\mathrm{sumcheck}}&=
>   \begin{cases}
>   \min(1,3m\mu) & \text{if the circuit uses BabyBear},\\
>   \min(1,2m\mu) & \text{if the circuit uses Proth120},
>   \end{cases}\qquad(m\text{ sumcheck rounds}).
>   \end{aligned}
>   $$
>
>   *__Proof (steps 1–2).__ Step 1 batches the incoming claims into one sumcheck claim. Step 2 runs EQSumcheck on the gate expressions batched with the same powers of the batching challenge. With the incoming claim errors fixed before the batching draw, Algorithm 5’s batching lemma bounds cancellation by $\varepsilon_{\mathrm{batch}}$. If the batched claim is false, Algorithm 5 bounds the probability that EQSumcheck returns the correct scaled gate evaluation at the new point by $\varepsilon_{\mathrm{sumcheck}}$.*
>
>   *__Steps 3–4.__ Step 4 deterministically evaluates the gate side of the batch checked in step 2. It applies the original challenge powers to the gate outputs, including quadratic gate outputs, so $\varepsilon_{\mathrm{batch}}$ is counted only once. With correct step 3 inputs, step 4 rejects a wrong step 2 claim.*
>
>   *__Steps 5–7.__ If that claim is wrong and step 4 passes, step 6 forwards a wrong input evaluation on a main layer or folds a pair with a wrong endpoint on a compression layer. By the pair lemma, the probability that all folded claims are correct is at most $\varepsilon_{\mathrm{pairs}}$. A union bound gives $\varepsilon_{\mathrm{layer}}$ for the claims returned in step 7.*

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
>
> **Soundness.**
>
> - **Lemma (batching).** For each of $k\ge 1$ claims, let $\Delta_i=(\text{claimed value})-(\text{true value})$ denote its error, let $\rho\in E$ be the batching challenge sampled after these errors are fixed, and let $\mu$ be the transcript section’s upper bound on the probability of sampling any particular field element.
>
>   $$
>   (\exists i\in\{0,\ldots,k-1\}:\Delta_i\ne 0)
>   \quad\Longrightarrow\quad
>   \Pr\!\left[\sum_{i=0}^{k-1}\Delta_i\rho^i=0\right]\le\varepsilon_{\mathrm{batch}}.
>   $$
>
>   $$
>   \varepsilon_{\mathrm{batch}}=\min(1,(k-1)\mu).
>   $$
>
>   *__Proof.__ The error polynomial is nonzero and has degree at most $k-1$, so it has at most $k-1$ roots, each sampled with probability at most $\mu$.*
>
> - **Theorem (sumcheck soundness).** Let the evaluation point $\mathbf z_{\mathrm{gkr}}$ of the incoming claim and the gate polynomial $G$ of degree at most two in each coordinate be fixed before the first round. At the start of round $j$, let $v_j$ be the claimed value, $e_j$ the carried EQ factor, and $H_j$ the honest EQ-weighted sum over the remaining Boolean coordinates after substituting all earlier challenges.
>
>   With the prover’s coefficients fixed in step 3.2, the challenge draw in step 3.3 gives the following bound:
>
>   $$
>   v_j\ne e_jH_j
>   \quad\Longrightarrow\quad
>   \Pr[v_{j+1}=e_{j+1}H_{j+1}]\le\varepsilon_j.
>   $$
>
>   $$
>   \varepsilon_j =
>   \begin{cases}
>   3\mu & \text{for BabyBear},\\
>   2\mu & \text{for Proth120}.
>   \end{cases}
>   $$
>
>   Across all $m$ sumcheck rounds,
>
>   $$
>   v_0\ne H_0
>   \quad\Longrightarrow\quad
>   \Pr[\text{EQSumcheck returns }v_m=e_mG(\mathbf z_{\mathrm{sumcheck}})]
>   \le \varepsilon_{\mathrm{sumcheck}},
>   $$
>
>   $$
>   \varepsilon_{\mathrm{sumcheck}}
>   = \min\!\left(1,\sum_{j=0}^{m-1}\varepsilon_j\right)
>   = \begin{cases}
>   \min(1,3m\mu) & \text{for BabyBear},\\
>   \min(1,2m\mu) & \text{for Proth120}.
>   \end{cases}
>   $$
>
>   *__Proof.__ Write $U_j(X)$ for the honest sum over the coordinates after $j$, leaving coordinate $j$ at $X$. It has degree at most two. The honest round polynomial $P_j(X)=\mathrm{eq}(z_{\mathrm{gkr},j},X)U_j(X)$ satisfies $P_j(0)+P_j(1)=H_j$. At the new challenge $r$, we have $U_j(r)=H_{j+1}$.*
>
>   - *__BabyBear.__ Assume $v_j\ne e_jH_j$ and that $g_j$ passes the check $e_j(g_j(0)+g_j(1))=v_j$ in step 3.2. To compare $e_jH_j$ with $e_j(g_j(0)+g_j(1))$, we wish to divide by $e_j$. If $e_j=0$, the check gives $v_j=0=e_jH_j$, contradicting the assumption. Thus $e_j\ne 0$, and dividing by $e_j$ gives $H_j\ne g_j(0)+g_j(1)$. Since $P_j(0)+P_j(1)=H_j$, the polynomials $g_j$ and $P_j$ must differ. In step 3.4, the updated claim is correct exactly when $g_j(r)=P_j(r)$, where $r$ is the challenge drawn in step 3.3. The nonzero polynomial $g_j-P_j$ has degree at most three, so this happens with probability at most $3\mu$.*
>   - *__Proth120.__ The reconstructed quadratic $u_j=a+bX+cX^2$ satisfies $a+z_{\mathrm{gkr},j}(b+c)=v_{\mathrm{sumcheck}}$. The honest quadratic $U_j$ gives $H_j$ under the same linear functional. A false incoming residual therefore forces $u_j\ne U_j$, and their values agree at $r$ with probability at most $2\mu$.*
>
>   *To return a true final claim $v_{\mathrm{sumcheck}}=eG(\mathbf z_{\mathrm{sumcheck}})$ from a false initial claim, some round must be the first to turn a false residual true. Summing over those rounds gives the stated bound.*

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
>
> **Soundness.**
>
> - **Theorem (LogUp identity).** For each lookup category $a$, let $N_a,D_a$ be the values tested in step 2.3 on the circuit’s correct output tables. Assume the lookup output pairs together represent the sum of the active query fractions minus the multiplicity-weighted table fractions, with every denominator included in the product $D_a$. The active queries, table entries and claimed multiplicities are fixed before $\alpha,\beta$ are drawn. Assume each category uses distinct fixed-width field encodings for distinct tuples (including the table identifier when used). For each tuple $\mathbf t$, let $\Delta m_{a,\mathbf t}$ be its actual query count minus its total claimed table multiplicity in category $a$, computed in $E$. This is the coefficient that remains when the proof collects the positive query terms and negative table terms for $\mathbf t$. Let $\mu$ be the transcript’s bound on the probability of any one challenge value and $b$ the number of PoW bits specified in Algorithm 10, step 5 for the lookup challenges ($20$ for Proth120). Assume $D_{\mathrm{lookup}}$ from Algorithm 10, step 5 bounds the total degree of each category’s numerator after clearing denominators.
>
>   $$
>   (\exists a,\mathbf t:\Delta m_{a,\mathbf t}\ne0)\quad\Longrightarrow\quad
>   \Pr\!\left[\text{PoW passes}\land\bigl(\forall a:(N_a=0\land D_a\ne0)\bigr)\right]\le\varepsilon_{\mathrm{lookup}}.
>   $$
>
>   $$
>   \varepsilon_{\mathrm{lookup}}=2^{-b}\min(1,D_{\mathrm{lookup}}\mu).
>   $$
>
>   *__Proof.__ Choose one category $a$ and one tuple $\mathbf u$ with $\Delta m_{a,\mathbf u}\ne0$ before the draws. Passing every category requires passing this one. First condition on the PoW check passing. Within this category write $\Delta m_{\mathbf t}$ for $\Delta m_{a,\mathbf t}$. Steps 2.1–2.2 add the partial sums exactly, and $D_a\ne0$ ensures every denominator is nonzero. Let $K$ count the distinct tuples among the queries and table entries, and let $W$ be their width. When $D_a\ne0$, collecting the terms for each tuple gives*
>
>   $$
>   \frac{N_a}{D_a}=\sum_{\mathbf t}\frac{\Delta m_{\mathbf t}}{\beta+s_{\mathbf t}(\alpha)},
>   \qquad s_{\mathbf t}(X)=\sum_{j=0}^{W-1}t_jX^j.
>   $$
>
>   - *__Tuple compression ($\alpha$).__ For the nonzero multiplicity error $\Delta m_{\mathbf u}$ to cancel during compression, another tuple $\mathbf t\ne\mathbf u$ must contribute to the same denominator. This requires $s_{\mathbf t}(\alpha)=s_{\mathbf u}(\alpha)$, so $\alpha$ must be a root of $s_{\mathbf u}-s_{\mathbf t}$. Since the tuples differ in at least one coordinate, this polynomial has a nonzero coefficient. Its degree is at most $W-1$, so for fixed $\mathbf t$ there are at most $W-1$ roots, each drawn with probability at most $\mu$. A union bound over the other $K-1$ distinct tuples gives*
>
>     $$
>     \begin{aligned}
>     \Pr[\exists\,\mathbf t\ne\mathbf u:s_{\mathbf t}(\alpha)=s_{\mathbf u}(\alpha)]
>     &\le \sum_{\mathbf t\ne\mathbf u}\Pr[s_{\mathbf t}(\alpha)=s_{\mathbf u}(\alpha)]\\
>     &\le \sum_{\mathbf t\ne\mathbf u}(W-1)\mu
>      = (K-1)(W-1)\mu.
>     \end{aligned}
>     $$
>
>     *The probability that the PoW check passes and $\mathbf u$ collides with another tuple is therefore at most*
>
>     $$
>     \varepsilon_{\mathrm{tuple}}=2^{-b}\min(1,(K-1)(W-1)\mu).
>     $$
>
>     *The 16-bit and timestamp range-check categories both have $W=1$, giving $\varepsilon_{\mathrm{tuple}}=0$. Only the generic lookup category can incur this error.*
>
>   - *__Lookup identity ($\beta$, step 2.3).__ Fix any $\alpha$ that keeps $\mathbf u$ distinct. Adding the $K$ fractions multiplies each constant numerator by the other $K-1$ denominators, all linear in $\beta$, so the resulting numerator has degree at most $K-1$. It is nonzero because $\Delta m_{\mathbf u}\ne0$ has its own denominator.* [LogUp, Lemma 4](https://eprint.iacr.org/2022/1530.pdf#page=6)
>
>     $$
>     \Pr[N_a=0\land D_a\ne0]\le\Pr[N_a=0].
>     $$
>
>     *Repeated factors can make $N_a$ vanish where $D_a=0$. We bound the left-hand side directly. When $D_a\ne0$, $N_a=0$ implies that the collected numerator vanishes. In this case, the numerator’s degree and the PoW requirement bound the probability of passing both checks by*
>
>     $$
>     \varepsilon_{\mathrm{identity}}=2^{-b}\min(1,(K-1)\mu).
>     $$
>
>   - *__Joint bound.__ Either $\alpha$ hides the mismatch in a collision, or it survives and $\beta$ must be a root. Adding the two bounds gives*
>
>     $$
>     \begin{aligned}
>     \Pr[\text{PoW passes}\land N_a=0\land D_a\ne0]
>     &\le \varepsilon_{\mathrm{tuple}}+\varepsilon_{\mathrm{identity}}\\
>     &\le 2^{-b}\bigl((K-1)(W-1)\mu+(K-1)\mu\bigr)\\
>     &=2^{-b}W(K-1)\mu.
>     \end{aligned}
>     $$
>
>     *Now keep both challenges as variables $x_1,x_2$ in the same fraction addition. For $W=1$ the denominator is $x_2+t_0$. For $W\ge2$ it is*
>
>     $$
>     x_2+s_{\mathbf t}(x_1)=x_2+t_0+x_1t_1+\cdots+x_1^{W-1}t_{W-1}.
>     $$
>
>     *The total degree is the largest sum of exponents in any one monomial. Since $x_1$ and $x_2$ occur in separate terms, each denominator has total degree at most $\max(1,W-1)$. Adding the $K$ fractions again multiplies each constant numerator by the other $K-1$ denominators, giving a total degree of at most $(K-1)\max(1,W-1)$. Distinct tuples have distinct encoding polynomials in $x_1$, so $\mathbf u$ still has its own denominator. By the same lemma, the numerator is a nonzero polynomial in $x_1,x_2$.*
>
>     *Step 2.3 can pass only if this numerator vanishes at $(x_1,x_2)=(\alpha,\beta)$. Applying multivariate Schwartz–Zippel to the two independent draws with the transcript’s sampling bound gives*
>
>     $$
>     \Pr[\text{PoW passes}\land N_a=0\land D_a\ne0]\le 2^{-b}(K-1)\max(1,W-1)\mu.
>     $$
>
>     *Using the circuit’s degree bound $D_{\mathrm{lookup}}$ gives the stated bound for both draws together. If the categories use different degree bounds, their maximum suffices because passing every category requires passing the chosen category with a multiplicity error.*
>
> - **Corollary (lookup membership).** Assume each category has fewer than $p=\operatorname{char}(E)$ active queries, counting repeats. For category $a$, let $Q_a$ and $T_a$ be the sets of active query tuples and table tuples, respectively. For each choice of table multiplicities $m$, compute $\Delta m_{a,\mathbf t}$ using the multiplicity assigned to $\mathbf t$ by $m$, or zero if $\mathbf t$ is outside the table.
>
>   $$
>   Q_a\subseteq T_a
>   \quad\Longleftrightarrow\quad
>   \exists m:T_a\to E,\quad \forall\mathbf t\in Q_a\cup T_a:\Delta m_{a,\mathbf t}=0.
>   $$
>
>   *__Proof.__ As in [LogUp, Lemma 5](https://eprint.iacr.org/2022/1530.pdf#page=6), if every query is in the table, assign each table tuple its query count. Conversely, an out-of-table query $\mathbf t$ has table multiplicity zero for every choice of $m$ and query count between $1$ and $p-1$. Thus $\Delta m_{a,\mathbf t}\ne0$ and the LogUp identity theorem applies.*
>
> - **Memory products.** Given correct output tables, steps 1 and 3 return their exact read/write products. Algorithm 8 checks the global product equality.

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
>
> **Soundness.**
>
> - **Lemma (Merkle binding).** A vector commitment is [position binding](https://iacr.org/archive/pkc2013/77780054/77780054.pdf#page=7) if no efficient prover can open the same commitment to two different values at the same index except with negligible probability. For the tree layout in Algorithm 10, two such openings under the same cap accepted in step 3.4.2 [yield a collision](https://scholar.harvard.edu/files/salil/files/moody.pdf#page=13) in the Merkle hash, so collision resistance implies position binding.
>
>   For the algebraic analysis, assume further that once a cap is absorbed, a single vector of leaves is fixed and every accepted opening reveals its entry at the requested index.
>
> - **Lemma (list size).** Let $D\subseteq E$ be the evaluation domain of the Reed–Solomon code that encodes the $2^m$ coefficients of a multilinear polynomial in $m$ variables as $|D|$ evaluations. Let $\rho=2^m/|D|=1/\mathrm{LDE}$ be the code rate and $J$ the Johnson multiplicity when list decoding is used. The decoding radius $\delta$ and list-size bound $L$ are
>
>   $$
>   (\delta,L)=
>   \begin{cases}
>   \left(\dfrac{1-\rho}{2},1\right), & \text{for unique decoding},\\[0.6em]
>   \left(1-\sqrt{\rho}\left(1+\dfrac{1}{2J}\right),\dfrac{J+\tfrac12}{\sqrt{\rho}}\right), & \text{for Johnson list decoding}.
>   \end{cases}
>   $$
>
>   For a vector $V$ on $D$, let $\mathcal C(V)$ be the list of candidate polynomials for $V$. It contains exactly the multilinear polynomials over $E$ in $m$ variables whose Reed–Solomon encodings differ from $V$ on at most a $\delta$ fraction of $D$. Then
>
>   $$
>   \forall V:\quad |\mathcal C(V)|\le L.
>   $$
>
>   *__Proof.__ Apply SoundCalc’s list-size bounds for [unique decoding](https://github.com/ethereum/soundcalc/blob/2af5e7d/soundcalc/proxgaps/unique_decoding.py) and [Johnson list decoding](https://github.com/ethereum/soundcalc/blob/2af5e7d/soundcalc/proxgaps/johnson_bound.py).*
>
> - **Lemma (proximity under batching and folding).** For $k\ge1$, let $V_0,\ldots,V_{k-1}$ be vectors on a common evaluation domain $D$, let $\alpha\in E$ be the batching challenge, and let $\mu$ be the transcript section’s upper bound on the probability of sampling any particular field element. Assume the vectors are fixed before $\alpha$ is drawn. Fix the Reed–Solomon code rate $\rho$ and decoding radius $\delta$ as in the preceding lemma.
>
>   Let $\mathcal C(V_0,\ldots,V_{k-1})$ denote the set of jointly close tuples $(P_0,\ldots,P_{k-1})$, where each $P_i$ belongs to the list $\mathcal C(V_i)$. Write $\mathrm{powers}(x)=(x,x^2,\ldots,x^{2^{m-1}})$ for $m=\log_2(\rho|D|)$. A point $x\in D$ counts as one disagreement if the encoding $P_i(\mathrm{powers}(x))$ differs from $V_i(x)$ for at least one $i$. Joint closeness allows at most $\lfloor\delta|D|\rfloor$ such points across all $k$ vectors.
>
>   $$
>   \mathcal C(V_0,\ldots,V_{k-1})=
>   \left\{(P_0,\ldots,P_{k-1}):
>   \begin{aligned}
>   &\exists S\subseteq D:\ |S|\ge(1-\delta)|D|,\\
>   &\forall x\in S,\ \forall i<k:\ P_i(\mathrm{powers}(x))=V_i(x)
>   \end{aligned}
>   \right\}.
>   $$
>
>   We bound the probability that the list for the batched vector contains a polynomial that cannot be obtained by batching any jointly close tuple. Let $B$ bound the number of values of $\alpha$ for which this happens. For Johnson decoding, use $L=(J+\tfrac12)/\sqrt{\rho}$ from the list-size lemma.
>
>   $$
>   \Pr\!\left[
>   \mathcal C\!\left(\sum_{i<k}\alpha^i V_i\right)
>   \not\subseteq
>   \left\{\sum_{i<k}\alpha^i P_i:(P_0,\ldots,P_{k-1})\in\mathcal C(V_0,\ldots,V_{k-1})\right\}
>   \right]\le\varepsilon_{\mathrm{proximity}}.
>   $$
>
>   $$
>   \begin{aligned}
>   \varepsilon_{\mathrm{proximity}}&=\min(1,B\mu),\\
>   B&=
>   \begin{cases}
>   (k-1)(1+\delta|D|), & \text{for unique decoding},\\[0.4em]
>   (k-1)L\left(1+|D|\left(\delta+\tfrac23\rho L^4\right)\right), & \text{for Johnson list decoding}.
>   \end{cases}
>   \end{aligned}
>   $$
>
>   *__Proof.__ Following the argument of [WHIR, Lemma 4.13](https://eprint.iacr.org/2024/1586.pdf#page=25), we assume the mutual correlated agreement bounds from [SoundCalc](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/prover/src/gkr/prover_config/example_configs/soundcalc/README.md)’s [`get_error_powers`](https://github.com/ethereum/soundcalc/blob/2af5e7d/soundcalc/proxgaps/proxgaps_regime.py#L37-L49) for [unique decoding](https://github.com/ethereum/soundcalc/blob/2af5e7d/soundcalc/proxgaps/unique_decoding.py#L17-L24) and [Johnson list decoding](https://github.com/ethereum/soundcalc/blob/2af5e7d/soundcalc/proxgaps/johnson_bound.py#L119-L140). Each value of $\alpha$ has probability at most $\mu$, giving a total of at most $B\mu$.*
>
> - **Lemma (WHIR batching).** Let $V_0,\ldots,V_{k-1}$ be the $k$ committed vectors on $D_0$ (Algorithm 10, step 4) and $\alpha$ the batching challenge used in step 1. Assume the caps, opening point and claims are fixed before Algorithm 3b draws $\alpha$ in step 3. Let $L_0$ and $\varepsilon_{\mathrm{proximity}}$ be the bounds from the list-size and proximity lemmas for WHIR round $0$ (the base layer). Let $b_{\mathrm{batch}}$ be the number of batching-PoW bits from Algorithm 10, step 5.
>
>   For each jointly close tuple of polynomials $(P_0,\ldots,P_{k-1})\in\mathcal C(V_0,\ldots,V_{k-1})$, let $\Delta_i=a_{\mathrm{whir},i}-P_i(\mathbf z_{\mathrm{whir}})$ denote the difference between the claimed evaluation and the evaluation of $P_i$, and assume that at least one opening claim $a_{\mathrm{whir},i}$ is wrong ($\Delta_i\ne 0$). We bound the probability that the PoW check passes and, after batching in steps 1–2, some polynomial in the resulting list satisfies the combined claim.
>
>   $$
>   \begin{gathered}
>   \left(\forall(P_0,\ldots,P_{k-1})\in\mathcal C(V_0,\ldots,V_{k-1}):
>   \exists i<k:\Delta_i\ne 0\right)\\
>   \Longrightarrow\quad
>   \Pr\!\left[\text{PoW passes}\land\exists P\in\mathcal C\!\left(\sum_{i<k}\alpha^i V_i\right):P(\mathbf z_{\mathrm{whir}})=v_{\mathrm{whir}}\right]\le\varepsilon_{\mathrm{batch},\mathrm{whir}}.
>   \end{gathered}
>   $$
>
>   $$
>   \varepsilon_{\mathrm{batch},\mathrm{whir}}=2^{-b_{\mathrm{batch}}}\min(1,\varepsilon_{\mathrm{proximity}}+L_0\varepsilon_{\mathrm{batch}}).
>   $$
>
>   *__Proof.__ For the batched claim to hold, either proximity fails or the opening errors cancel for some jointly close tuple. A union bound gives $\varepsilon_{\mathrm{proximity}}+L_0\varepsilon_{\mathrm{batch}}$. One PoW check covers both errors, so the PoW factor applies once (see also [SoundCalc’s batching calculation](https://github.com/ethereum/soundcalc/blob/2af5e7d/soundcalc/pcs/pcs.py#L54-L72)).*
>
>   - *__Proximity.__ By the proximity lemma, every polynomial in the batched vector’s list is the batch of a jointly close tuple except with probability at most $\varepsilon_{\mathrm{proximity}}$.*
>
>   - *__Algebraic batching.__ There are at most $L_0$ such tuples by the list-size lemma applied over an extension field $K\supseteq E$ with $|K|=|E|^k$, as in the [proof of WHIR, Lemma 4.4](https://eprint.iacr.org/2024/1586.pdf#page=21). For each such tuple, at least one claimed evaluation is wrong. Algorithm 5’s batching lemma bounds the probability that the errors cancel by $\varepsilon_{\mathrm{batch}}$ per tuple.*
>
>   *With the EQ weights $W$ from step 1, $P$ satisfies the initial running claim exactly when $v_{\mathrm{whir}}=\sum_{\mathbf x}P(\mathbf x)W(\mathbf x)=P(\mathbf z_{\mathrm{whir}})$. Thus if no polynomial in the batched vector’s list satisfies the batched claim, none satisfies the initial running claim in the WHIR folding lemma below.*
>
> - **Lemma (WHIR folding).** For sumcheck fold $j$ of WHIR round $r$, let $V_j$ be the evaluation vector on $D_r^{2^j}$ and $V_{j+1}$ its fold on $D_r^{2^{j+1}}$ at the folding challenge $z_{\mathrm{fold},j}$ drawn in step 3.1.3. Each fold maps the pair $x,-x\in D_r^{2^j}$ to $x^2\in D_r^{2^{j+1}}$. Assume $V_j$, $W$, $v_{\mathrm{whir}}$ and $g_j$ are fixed before $z_{\mathrm{fold},j}$ is drawn. Use $\delta_r$ and $L_r$ from the list-size lemma at rate $\rho_r=1/\mathrm{LDE}_r$ and the folding-PoW threshold $b_{\mathrm{fold},r}$ from Algorithm 10.
>
>   Starting from a running claim that no polynomial in $\mathcal C(V_j)$ satisfies, we bound the probability that the PoW check passes and a polynomial in the folded vector’s list satisfies the updated claim in step 3.1.4.
>
>   $$
>   \begin{gathered}
>   \left(\forall P\in\mathcal C(V_j):v_{\mathrm{whir}}\ne\sum_{\mathbf x}P(\mathbf x)W(\mathbf x)\right)\\
>   \land\quad g_j(0)+g_j(1)=v_{\mathrm{whir}}\quad\text{(step 3.1.2)}\\
>   \Longrightarrow\quad
>   \Pr\!\left[\text{PoW passes}\land\exists P'\in\mathcal C(V_{j+1}):g_j(z_{\mathrm{fold},j})=\sum_{\mathbf x}P'(\mathbf x)W(z_{\mathrm{fold},j},\mathbf x)\right]\le\varepsilon_{\mathrm{fold},r,j}.
>   \end{gathered}
>   $$
>
>   $$
>   \varepsilon_{\mathrm{fold},r,j}=2^{-b_{\mathrm{fold},r}}\min(1,\varepsilon_{\mathrm{proximity}}+2L_r\mu).
>   $$
>
>   *__Proof.__ For the updated claim to hold, either proximity fails or the sumcheck error vanishes for some polynomial in $\mathcal C(V_j)$. A union bound gives $\varepsilon_{\mathrm{proximity}}+2L_r\mu$. [SoundCalc’s folding calculation](https://github.com/ethereum/soundcalc/blob/2af5e7d/soundcalc/pcs/whir.py#L600-L622) adds the same two contributions, here with degree two and sampling bound $\mu$. The same challenge $z_{\mathrm{fold},j}$ folds the vector and tests the running claim, so the PoW factor applies once.*
>
>   - *__Proximity.__ Each fold halves both the code dimension and the domain size, preserving the rate. Step 3.4.2 performs the same fold for evaluation and coefficient leaves, batching two vectors on the domain of $V_{j+1}$. Apply the proximity lemma with $k=2$ and $|D|=|D_r|/2^{j+1}$. Except with probability at most $\varepsilon_{\mathrm{proximity}}$, every $P'\in\mathcal C(V_{j+1})$ is the fold $P(z_{\mathrm{fold},j},\cdot)$ of some $P\in\mathcal C(V_j)$ ([WHIR, Claim 4.23](https://eprint.iacr.org/2024/1586.pdf#page=30)).*
>
>   - *__Sumcheck.__ Step 3.1.2 enforces $g_j(0)+g_j(1)=v_{\mathrm{whir}}$ by checking the sum or reconstructing $c_1$. For each $P\in\mathcal C(V_j)$, this sum differs from the Boolean sum of $PW$. Thus $g_j(X)$ and $\sum_{\mathbf x}P(X,\mathbf x)W(X,\mathbf x)$ are distinct polynomials of degree at most two. By Algorithm 5’s round argument, they agree at $z_{\mathrm{fold},j}$ with probability at most $2\mu$ per polynomial $P$, hence $2L_r\mu$ in total.*
>
>   *Step 3.1.4 sets $v_{\mathrm{whir}}=g_j(z_{\mathrm{fold},j})$ and $W'(\mathbf x)=W(z_{\mathrm{fold},j},\mathbf x)$. Thus the updated running claim is exactly*
>
>   $$
>   v_{\mathrm{whir}}=\sum_{\mathbf x}P'(\mathbf x)W'(\mathbf x)=\sum_{\mathbf x}P'(\mathbf x)W(z_{\mathrm{fold},j},\mathbf x).
>   $$
>
> - **Lemma (OOD sampling).** In an intermediate round, assume step 3.2 fixes the next vector $V$ before drawing $z_{\mathrm{ood}}$. Let $m$ be the number of variables in each polynomial in $\mathcal C(V)$, $L$ the bound on $|\mathcal C(V)|$ from the list-size lemma and $b_{\mathrm{ood}}$ the number of OOD-PoW bits from Algorithm 10. We bound the probability that the PoW check passes and two distinct polynomials in $\mathcal C(V)$ agree at $\mathbf z_{\mathrm{ood}}=\mathrm{powers}(z_{\mathrm{ood}})$, making the two polynomials indistinguishable at the sampled point.
>
>   $$
>   \Pr[\text{PoW passes}\land\exists P,P'\in\mathcal C(V):P\ne P'\land P(\mathbf z_{\mathrm{ood}})=P'(\mathbf z_{\mathrm{ood}})]\le\varepsilon_{\mathrm{ood}}.
>   $$
>
>   $$
>   \varepsilon_{\mathrm{ood}}=2^{-b_{\mathrm{ood}}}\min\!\left(1,\frac{L^2}{2}\,2^{m}\mu\right).
>   $$
>
>   *__Proof.__ As in [WHIR, Lemma 4.25](https://eprint.iacr.org/2024/1586.pdf#page=31), for $P\ne P'$ the difference $(P-P')(\mathrm{powers}(X))$ is a nonzero polynomial of degree at most $2^{m}-1$. Thus each pair agrees at fewer than $2^{m}$ challenge values. Choosing two distinct polynomials from the list gives at most $\binom{\lfloor L\rfloor}{2}\le\frac{L(L-1)}{2}\le\frac{L^2}{2}$ unordered pairs. A union bound over these pairs gives [SoundCalc’s single-sample OOD bound](https://github.com/ethereum/soundcalc/blob/2af5e7d/soundcalc/pcs/whir.py#L637-L647) using $\mu$ for the probability of any one value. In the absence of a collision, the prover’s claimed evaluation identifies at most one polynomial in the list, as required by the query lemma.*
>
> - **Lemma (queries).** Let $V$ be the result of folding the entire current vector with the challenges from step 3.1 of WHIR round $r$ and, in an intermediate round, $V'$ the vector the prover commits to on the next domain in step 3.2. For an honest prover, both vectors encode the same folded polynomial on their respective domains.
>
>   Assume the OOD answer or $F_{\mathrm{final}}$ from step 3.2 is fixed before step 3.3 samples the query indices uniformly with replacement. In intermediate rounds, assume the indices are fixed before the evaluation-batching challenge is drawn.
>
>   **Intermediate round.** Let $v'_{\mathrm{whir}}$ and $W'$ denote the claim and EQ weights after batching in step 3.5. Starting from a running claim that no polynomial in $\mathcal C(V)$ satisfies, with at most one unique polynomial in $\mathcal C(V')$ matching the OOD answer (see the OOD sampling lemma), we bound the probability that the PoW check passes and some polynomial in $\mathcal C(V')$ satisfies the updated claim.
>
>   $$
>   \begin{gathered}
>   \left(\forall P\in\mathcal C(V):v_{\mathrm{whir}}\ne\sum_{\mathbf x}P(\mathbf x)W(\mathbf x)\right)\\
>   \land\quad\left|\{P\in\mathcal C(V'):P(\mathbf z_{\mathrm{ood},r})=a_{\mathrm{ood},r}\}\right|\le 1\\
>   \Longrightarrow\quad
>   \Pr\!\left[\text{PoW passes}\land\exists P\in\mathcal C(V'):v'_{\mathrm{whir}}=\sum_{\mathbf x}P(\mathbf x)W'(\mathbf x)\right]\le\varepsilon_{\mathrm{query},r}.
>   \end{gathered}
>   $$
>
>   **Final round.** Starting from a running claim that no polynomial in $\mathcal C(V)$ satisfies, we bound the probability that the PoW check passes and the polynomial supplied in step 3.2 passes both checks in step 3.5.
>
>   $$
>   \begin{gathered}
>   \left(\forall P\in\mathcal C(V):v_{\mathrm{whir}}\ne\sum_{\mathbf x}P(\mathbf x)W(\mathbf x)\right)\\
>   \Longrightarrow\quad
>   \Pr\!\left[
>   \begin{aligned}
>   &\text{PoW passes}\\
>   &\land\ \left(\forall j<t_r:f(z_{\mathrm{query},r,j})=a_{\mathrm{query},r,j}\right)\\
>   &\land\ v_{\mathrm{whir}}=\sum_{\mathbf x}F_{\mathrm{final}}(\mathbf x)W(\mathbf x)
>   \end{aligned}
>   \right]\le\varepsilon_{\mathrm{query},r}.
>   \end{gathered}
>   $$
>
>   Let $t_r$ be the query count and $b_r$ the number of query-PoW bits from Algorithm 10. Let $\varepsilon_{\mathrm{sampling},r}$ bound the probability of missing every disagreement and, in an intermediate round, $\varepsilon_{\mathrm{batch},r}$ the probability that the errors cancel for some polynomial in $\mathcal C(V')$. Use Algorithm 5’s $\varepsilon_{\mathrm{batch}}$ with $k=t_r+2$ claims, one per query, one for the OOD evaluation and one for the running claim.
>
>   $$
>   \begin{aligned}
>   \varepsilon_{\mathrm{sampling},r}&=(1-\delta_r)^{t_r},\\
>   \varepsilon_{\mathrm{batch},r}&=L_{r+1}\varepsilon_{\mathrm{batch}}\quad\text{(intermediate rounds only)},\\
>   \varepsilon_{\mathrm{query},r}&=
>   \begin{cases}
>   2^{-b_r}\min\!\left(1,\varepsilon_{\mathrm{sampling},r}+\varepsilon_{\mathrm{batch},r}\right) & \text{if intermediate},\\
>   2^{-b_r}\varepsilon_{\mathrm{sampling},r} & \text{if final}.
>   \end{cases}
>   \end{aligned}
>   $$
>
>   *__Proof.__ In an intermediate round, a polynomial $P\in\mathcal C(V')$ can satisfy the updated claim in two ways. In the first case, $P$ satisfies the running claim, the OOD claim and all query claims. It therefore lies outside $\mathcal C(V)$, yet its encoding agrees with $V$ at every sampled point. In the second case, the claim errors cancel during batching. A union bound gives $\varepsilon_{\mathrm{sampling},r}+\varepsilon_{\mathrm{batch},r}$. One PoW check covers both errors (see also [SoundCalc’s intermediate query bound](https://github.com/ethereum/soundcalc/blob/2af5e7d/soundcalc/pcs/whir.py#L657-L672)).*
>
>   *In the final round, step 3.5 checks the running claim and query answers directly, so only $\varepsilon_{\mathrm{sampling},r}$ contributes before PoW (see also [SoundCalc’s final query bound](https://github.com/ethereum/soundcalc/blob/2af5e7d/soundcalc/pcs/whir.py#L674-L679)).*
>
>   - *__Sampling (both cases, steps 3.3–3.4).__ Let $P$ be the polynomial matching the OOD answer, if any, or $F_{\mathrm{final}}$ in the final round. Since the running claim is wrong for every polynomial in $\mathcal C(V)$, any $P$ satisfying it must lie outside $\mathcal C(V)$. By the definition of $\mathcal C(V)$ in the list-size lemma, its encoding differs from $V$ on more than a $\delta_r$ fraction of the folded domain. For $P$ to satisfy all query claims, every sampled point $x$ must satisfy $P(\mathrm{powers}(x))=V(x)$. Such points cover at most a $1-\delta_r$ fraction of the domain. Step 3.3 samples uniformly with replacement, so this happens with probability at most $\varepsilon_{\mathrm{sampling},r}=(1-\delta_r)^{t_r}$.*
>
>     *Under the Merkle binding lemma’s fixed-vector assumption, each sampled index determines which leaves can pass authentication in step 3.4.2. Merkle authentication therefore adds no algebraic soundness error.*
>
>     *In the first round, the prover batches before folding (steps 2 and 3.1), while the verifier folds before batching (steps 3.4.2–3.4.3). Since folding is linear and both use the same challenges, either order gives $a_{\mathrm{query},r,j}=V(z_{\mathrm{query},r,j})$ with no additional error.*
>
>   - *__Batching (intermediate rounds only, step 3.5).__ The query answers are therefore fixed before the batching challenge is drawn, even though the prover sends the leaves afterwards. Step 3.5 batches these $t_r+2$ claims, keeping the query answers in draw order and counting repeated positions separately. Outside the sampling error, each polynomial in $\mathcal C(V')$ disagrees with at least one of these claims. Algorithm 5’s batching lemma bounds cancellation by $\varepsilon_{\mathrm{batch}}$ per polynomial, hence $\varepsilon_{\mathrm{batch},r}=L_{r+1}\varepsilon_{\mathrm{batch}}$ in total.*
>
> - **Theorem (WHIR opening).** As in the WHIR batching lemma, assume the caps, opening point and claims are fixed before the batching challenge is drawn. If every tuple of polynomials in $\mathcal C(V_0,\ldots,V_{k-1})$ disagrees with at least one opening claim $a_{\mathrm{whir},i}$ ($\Delta_i\ne 0$), then
>
>   $$
>   \begin{gathered}
>   \left(\forall(P_0,\ldots,P_{k-1})\in\mathcal C(V_0,\ldots,V_{k-1}):
>   \exists i<k:\Delta_i\ne 0\right)\\
>   \Longrightarrow\quad
>   \Pr[\text{batching PoW passes}\land\mathrm{WHIR}\text{ returns}]\le\varepsilon_{\mathrm{WHIR}}.
>   \end{gathered}
>   $$
>
>   We give the interactive soundness bound for one WHIR execution, the round-by-round bound for a single verifier round, and the corresponding Fiat–Shamir bound for an adversary making at most $Q$ random-oracle queries.
>
>   $$
>   \begin{aligned}
>   \varepsilon_{\mathrm{WHIR}}&=\min\!\left(1,\varepsilon_{\mathrm{batch},\mathrm{whir}}+
>   \sum_r\left(\sum_{j<k_r}\varepsilon_{\mathrm{fold},r,j}+\varepsilon_{\mathrm{ood},r}+\varepsilon_{\mathrm{query},r}\right)\right),\\[0.5em]
>   \varepsilon_{\mathrm{WHIR},\text{round-by-round}}&=\max\!\left\{
>   \varepsilon_{\mathrm{batch},\mathrm{whir}},
>   \max_{r,\,j<k_r}\varepsilon_{\mathrm{fold},r,j},
>   \max_r\varepsilon_{\mathrm{ood},r},
>   \max_r\varepsilon_{\mathrm{query},r}
>   \right\},\\[0.5em]
>   \varepsilon_{\mathrm{WHIR},\mathrm{FS}}&\le Q\cdot\varepsilon_{\mathrm{WHIR},\text{round-by-round}}.
>   \end{aligned}
>   $$
>
>   Here $\varepsilon_{\mathrm{ood},r}$ is the OOD sampling bound with $m=m_{r+1}$, $L=L_{r+1}$ and $b_{\mathrm{ood}}=b_{\mathrm{ood},r}$ in intermediate rounds, and zero in the final round.
>
>   The bound on $\varepsilon_{\mathrm{WHIR},\mathrm{FS}}$ is conditional on a Fiat–Shamir reduction that charges at most one verifier round to each of the adversary’s $Q$ random-oracle queries.
>
>   *__Proof.__ Outside the WHIR batching error, no polynomial in the batched vector’s list satisfies the running claim. Apply the WHIR folding lemma once per fold in step 3.1. In each intermediate round, the OOD sampling lemma lets us apply the query lemma to carry the same property to the next vector. In the final round the query lemma bounds the probability that both checks pass.*
>
>   *A union bound over these events gives $\varepsilon_{\mathrm{WHIR}}$. For round-by-round soundness, take the largest error bound for a single verifier round (see also [SoundCalc](https://github.com/ethereum/soundcalc/blob/2af5e7d/README.md#L75-L76)). Step 3.3 groups the queries and their batching challenge in one verifier round.*
>
> - **Corollary (consistent openings).** Except with probability at most $\varepsilon_{\mathrm{WHIR}}$, WHIR guarantees that the accepted openings derived from the final GKR claims in Algorithm 3b are consistent with the original commitments.
>
>   $$
>   \text{batching PoW passes}\land\mathrm{WHIR}\text{ returns}\quad\Longrightarrow\quad
>   \exists(P_0,\ldots,P_{k-1})\in\mathcal C(V_0,\ldots,V_{k-1}):
>   \forall i<k:P_i(\mathbf z_{\mathrm{whir}})=a_{\mathrm{whir},i}.
>   $$
>
>   *__Proof.__ If no such tuple exists, every tuple has at least one nonzero error $\Delta_i$, so the WHIR opening theorem applies.*
>
> - **Corollary (memory columns).** Assume the memory cap fixes its vector before the memory challenges $\mathbf r_{\mathrm{mem}}$ are drawn. This fixes a list of at most $\lfloor L_0\rfloor$ tuples of memory columns before the draw, even if the prover can choose among them afterwards.
>
>   By the consistent openings corollary, all memory openings in one accepted WHIR invocation agree with the same tuple on this list.
>
>   *__Proof.__ By the WHIR batching lemma, once the prover commits to the memory tree, at most $\lfloor L_0\rfloor$ candidate tuples of polynomials remain to choose from (see SoundCalc’s [unique](https://github.com/ethereum/soundcalc/blob/2af5e7d/soundcalc/proxgaps/unique_decoding.py) and [Johnson](https://github.com/ethereum/soundcalc/blob/2af5e7d/soundcalc/proxgaps/johnson_bound.py#L92-L99) decoding bounds and the [proof of WHIR, Lemma 4.4](https://eprint.iacr.org/2024/1586.pdf#page=21)). Each such tuple represents a possible set of memory columns. Any tuple that agrees with all the committed vectors on a set $S$ must also agree with the memory vector on $S$.*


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
>
> **Soundness — memory fingerprint (conditional).** Let $R,W$ be the statement's read/write event multisets, including the boundary events. Assume Algorithm 2 (Algorithm 1b for the single wrapper chunk) fixes $R,W$ before the shared challenges are sampled, and the event encoding is injective on accepted data. If $R\ne W$, unique factorization makes the difference of their products nonzero: each affine factor has $r_{\mathrm{mem},\eta}$-coefficient 1, fixing its normalization. This difference has total degree at most $N=\max(|R|,|W|)$, so acceptance of unequal multisets has probability $\varepsilon_{\mathrm{mem}}\le\min(1,N\mu)$. Algorithm 1a or 1b charges this error once per statement, using a capacity bound that includes all instruction, delegation, IT and boundary events. Accepted-boundary injectivity on BabyBear, particularly for timestamp limbs reduced modulo $p$, remains a proof obligation. The reconstruction argument below supplies the execution interpretation of multiset equality.
>
> For unrolled memory, let $n_f$ count chunks of instruction family $f$, let $2^{\ell_f}$ be its trace rows per chunk, and let $n_d$ count chunks of delegation type $d$. Let $A_d$ be that delegation type's per-chunk term count from the circuit and memory parameters preceding Algorithm 10, and let $n_{\mathrm{IT}}$ count standalone IT chunks. If Algorithm 2's charges bound all selected instruction/delegation events and each IT proof contributes at most $8\cdot2^{24}$ events on each side, then
>
> $$
> \begin{aligned}
> N &\le 4\sum_f n_f2^{\ell_f} + \sum_d n_dA_d + 8n_{\mathrm{IT}}2^{24} + 33 \\
>   &\le (2^{40}-1) + 2^{30} + 33 \\
> \varepsilon_{\mathrm{mem}} &\le N\mu < 2^{-81.65}.
> \end{aligned}
> $$
>
> The 33 boundary events are the ordinary registers and PC. This bounds the memory-fingerprint error in the algebraic model. For unified BabyBear, Algorithm 2 bounds the IT contribution by $2^{29}$, giving $N\le(2^{40}-1)+2^{29}+33$ under the same counting premise. For the Proth120 wrapper, the fixed circuit has three RAM access sets, one machine-state term and two IT sets per row. Counting one event per set or term on each side gives $N\le6\cdot2^{22}+33$ and $N\mu<2^{-98.20}$ before PoW.
>
> **Soundness — execution reconstruction (adapted/new).** Required reconstruction lemma: assume the following properties of the accepted chunks and their combined events:
>
> - **Local semantics:** instruction and delegation relations hold under the supplied program setups and fixed delegation setups, including instruction decoding, lookup membership and local PC updates. Range constraints give addresses, values and timestamps their intended integer interpretation; inactive rows contribute neutral memory products.
> - **Memory consistency:** the read/write event multisets, including boundary events, are equal with multiplicity under the injective encoding above. Timestamps strictly increase along each location's state transitions, and each read identifies a unique preceding write by location and timestamp.
> - **Boundary coverage:** register and PC boundary events are exactly those in Algorithm 8, step 1. Disjoint IT windows cover every RAM location used by the execution and supply its zero-valued initialization and matching teardown.
> - **Global connectivity:** PC events connect all active instruction transitions into a single chain from the initial PC/time to the final PC/time in $\mathrm{fin}$. Delegation requests and responses match with multiplicity, including their operation identities, arguments and results.
>
> These premises imply an execution of the program identified by the supplied setups, from $(\mathrm{pc},\mathrm{time})=(0,4)$ and zero ordinary registers/RAM to $\mathrm{fin}$. Proving this implication and deriving its premises from the accepted circuit and participant checks remain reconstruction proof obligations.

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
>
> **Soundness — program-history binding (conditional).** Assume binding of the encoded setup/ending-PC identities and hash-chain nodes. In continuation mode, assume authenticated execution of the intended Verifier returns the genuine child result and history $(\mathbf{y},h_{\mathrm{prev}})$. The base case starts the history with the current identity `EndParams`. In continuation mode, the checked preimage identifies the incoming history's last identity: equality with `EndParams` preserves the history, while inequality appends `EndParams`. Induction therefore binds $h$ to the sequence of identities with consecutive repetitions collapsed. The recursion-chain section describes the handoffs between proofs. Charge failures of identity/node binding once to $\varepsilon_{\mathrm{chain}}$ in the computational analysis; recursion depth and work use the external bound in the recursion-chain section.

---

**Circuit and memory parameters for base/continuation FullStatement.** $\mathrm{profile}$ and $\mathrm{history\text{-}mode}$ fix the instruction-family selection in Algorithm 10; the families have the following row counts and capacity charges.

- **Unrolled instructions:** add/sub/LUI/AUIPC/MOP (family 1); jump/branch/compare (2); shift/binary (3); unsigned multiply/divide (4); word memory (16); subword memory (17). Trace logarithms are 24 except multiply/divide, which uses 23.
- **Delegations:** BLAKE2s, bigint, Keccak special5, theta/rho, column parity and chi5, with trace logarithms $(20,22,22,22,22,22)$ and memory/permutation-argument terms per chunk $(A_d)_d=(44\cdot2^{20},20\cdot2^{22},15\cdot2^{22},17\cdot2^{22},15\cdot2^{22},13\cdot2^{22})$ in that order.
- **IT windows:** standalone IT has $2^{24}$ rows and eight windows of $2^{24}$ 32-bit words per proof. For a unified circuit with $2^n$ rows, each chunk has two windows of $2^n$ words, with identifiers below $2^{29-n}$. Unified covers the first $2^{31}$ bytes and unrolled the full $2^{32}$-byte range.
- **Unified capacity:** the participant bound conservatively charges $2^{24}$ cycles per ordinary unified chunk of $2^{23}$ rows and $2^n$ per chunk under `Compression`.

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
> | [add/sub/LUI/AUIPC/MOP](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/circuit_defs/unrolled_circuits/add_sub_lui_auipc_mop/generated/layout.json) | 1 | 24 | 4 | 20 | 24 | 8 |
> | [jump/branch/compare](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/circuit_defs/unrolled_circuits/jump_branch_slt/generated/layout.json) | 2 | 24 | 4 | 20 | 24 | 8 |
> | [shift/binary](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/circuit_defs/unrolled_circuits/shift_binary/generated/layout.json) | 3 | 24 | 4 | 20 | 24 | 8 |
> | [unsigned multiply/divide](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/circuit_defs/unrolled_circuits/mul_div_unsigned/generated/layout.json) | 4 | 23 | 4 | 19 | 23 | 8 |
> | [word memory](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/circuit_defs/unrolled_circuits/load_store_word_only/generated/layout.json) | 16 | 24 | 4 | 20 | 24 | 8 |
> | [subword memory](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/circuit_defs/unrolled_circuits/load_store_subword_only/generated/layout.json) | 17 | 24 | 4 | 20 | 24 | 8 |
> | [unified instructions](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/circuit_defs/unrolled_circuits/unified_reduced_machine/generated/layout.json) | 128 | 23 | 4 | 19 | 23 | 10 |
> | [unified instructions (terminal wrapper)](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/circuit_defs/unrolled_circuits/unified_reduced_machine_proth120_2_22/generated/layout.json) | 128 | 22 | 5 | 20 | 25 | 10 |
> | [standalone IT](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/circuit_defs/unrolled_circuits/inits_and_teardowns/generated/layout.json) | 255 | 24 | 3 | 20 | 23 | 2 |
> | [BLAKE2s](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/circuit_defs/blake2_with_compression/generated/layout.json) | 0x7c7 | 20 | 8 | 16 | 24 | 6 |
> | [bigint](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/circuit_defs/bigint_with_control/generated/layout.json) | 0x7ca | 22 | 6 | 18 | 24 | 8 |
> | [Keccak special5](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/circuit_defs/keccak_special5/generated/layout.json) | 0x7cb | 22 | 6 | 18 | 24 | 6 |
> | [Keccak theta/rho](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/circuit_defs/keccak_theta_rho/generated/layout.json) | 0x7cc | 22 | 6 | 18 | 24 | 6 |
> | [Keccak column parity](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/circuit_defs/keccak_column_parity/generated/layout.json) | 0x7cd | 22 | 5 | 18 | 23 | 6 |
> | [Keccak chi5](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/circuit_defs/keccak_chi5/generated/layout.json) | 0x7ce | 22 | 5 | 18 | 23 | 6 |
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
> In Algorithm 2, Prover sends all six delegation counts in this order. Base mode permits all six types. Continuation mode permits only BLAKE2s when $\mathrm{commitment\text{-}config}=\mathrm{separate}$ and none for merged commitments.
>
> In base/continuation mode, `ProgramSetupCaps` contains one cap per selected instruction family, including families with zero chunks. Neither its count nor its family list is sent in the proof. $\mathrm{commitment\text{-}config}$ does not change this selection.
>
> 1. For BabyBear, select the ordered instruction-family list from the program setup caps table and the other families from their fixed identifiers. For Proth120, use the fixed terminal wrapper entry in the circuit artifacts table. The BabyBear instruction circuits use a $2^{22}$-byte ROM and the Proth120 wrapper circuit uses a $2^{19}$-byte ROM. From $C$, take the trace dimension $n$, memory/witness/committed-setup widths $(c_M,c_W,c_S)$, output-table count $s$ and order, and GKR layer relations and counts.
> 2. For BabyBear, use the shared memory challenges from Algorithm 1a and select a parameter row:
>
>    - **$\mathrm{commitment\text{-}config}=\mathrm{separate}$:** for instruction circuits and standalone IT, set $\mathrm{pack}=1$ and select the ordinary row by $n$, using the $n=23$ circuit for unified instructions. For delegation circuits, select the delegation row with $\mathrm{pack}=4$ for BLAKE2s and $1$ for the other five.
>    - **$\mathrm{commitment\text{-}config}=\mathrm{merged}$:** require $\mathrm{profile}=\mathrm{unified}$, $\mathrm{history\text{-}mode}=\mathrm{continuation}$ and a unified instruction circuit $C$. Set $\mathrm{pack}=1$ and select the $n=23$ unified instruction circuit and the `Compression` row for all three compression steps.
>
>    For the Proth120 wrapper, use one chunk without delegation calls, with $n=22$, $\mathrm{pack}=8$ and the terminal wrapper row.
>
>    Use the selected field's transcript rules defined above. Unsupported combinations have no Verifier instance.
> 3. Set the cap size $h$ to 8 digests for `Compression`, 32 for the terminal wrapper and 16 otherwise. BabyBear uses 256-bit seven-round BLAKE2s digests. The wrapper keeps the first 25 bytes of each Keccak256 Merkle digest and zero-pads it to 32 bytes for node hashing and cap absorption. For the ordinary and delegation rows, `MemoryCaps`, `WitnessCaps` and `SetupCaps` commit the nonempty groups $M,W,S$, respectively. For `Compression` and the terminal wrapper, `MemoryCaps` commits $M\mathbin{\|}W$, `SetupCaps` commits $S$ and `WitnessCaps` is empty. Each nonempty group has one cap. Use the fixed column order within each group and batch the resulting polynomial claims in memory/witness/setup order.
> 4. Set $N=n+\log_2(\mathrm{pack})$. For each round $r$, set $m_r=N-\sum_{i<r}k_i$, $|D_r|=2^{m_r}\mathrm{LDE}_r$ and $2^{k_r}$ leaf values per committed polynomial. A full path to the cap has $\log_2|D_r|-k_r-\log_2h$ siblings. The terminal wrapper's round-zero setup paths stop at the embedded setup frontier, at depth 10 from the root (21 siblings). Base leaves contain base-field values; later leaves contain elements of $E$.
>
>    Take the generator of $D_r$ from the field's `TWO_ADICITY_GENERATORS` table at index $\log_2|D_r|$. For query index $I=I_{r,j}$, the Merkle leaf index is
>
>    $$
>    2^{m_r-k_r}\operatorname{bitrev}_{\log_2 \mathrm{LDE}_r}(I\bmod \mathrm{LDE}_r)+\lfloor I/\mathrm{LDE}_r\rfloor,
>    $$
>
>    where $\operatorname{bitrev}_b$ reverses $b$ bits. Require power-of-two domains, $\mathrm{LDE}_r\ge2$, $1\le k_r\le m_r$ except for the delegation row's $k_0=0$, $h2^{k_r}\le|D_r|$, $m_r-k_r\ge4$ before intermediate commitments and $1\le N-\sum_rk_r$. The largest domains in the selected rows have size $2^{27}$ for BabyBear and $2^{32}$ for the terminal wrapper. Set the final coefficient count to $2^{N-\sum_r k_r}$.
> 5. Set $\ell$ to the total number of committed polynomials after packing. Set $D_{\mathrm{lookup}}=(a2^n+T)\max(1,c_S)$, where $a$ counts lookup accesses per row and $T$ counts committed-table entries plus the $2^{16}$ range table and $2^{19}$ timestamp table when used.
>
>    Let $\mu$ be the maximum probability of any one field challenge under modular reduction of uniform words ($81/2^{128}$ for BabyBear, $37/2^{128}$ for Proth120). With base expansion factor $\mathrm{LDE}_0$, the list-size bound is $L_0=1$ for ordinary and delegation proofs and $L_0=(3+\tfrac12)\sqrt{\mathrm{LDE}_0}$ for compression and the terminal wrapper. With $B(x)=\lceil\log_2\max(1,x)\rceil$, set
>
>    $$
>    \begin{aligned}
>    F&=\lfloor-\log_2(\mu L_0)\rfloor,\\
>    b_{\mathrm{lookup}}&=\max(0,100-\max(0,F-B(D_{\mathrm{lookup}}))).
>    \end{aligned}
>    $$
>
>    Use $b_{\mathrm{lookup}}$ for the lookup-PoW threshold in Algorithm 3a, step 4, and $\max(20,b_{\mathrm{lookup}})$ for the combined memory/lookup-PoW threshold in Algorithm 1b, step 3. Use $b_{\mathrm{batch}}$ from the rows below for the batching-PoW threshold in Algorithm 3b, step 3.
>
> 6. Return the ordered instruction-family list where applicable, and the selected field, transcript, commitment layout, column-packing factor, schedules, sizes and PoW thresholds.
>
> **Parameter rows:** The schedules below use `Sec100` under `EthproofsSoundnessCalc`. $\mathbf{LDE}=(\mathrm{LDE}_0,\mathrm{LDE}_1,\ldots)$ lists base then intermediate expansion factors. $\mathbf{k},\mathbf{t},\mathbf{b}$ list folds, query counts and query-PoW bits per round. The delegation row has one value per committed polynomial in each base leaf. Its first round commits to the batched polynomial before any folding. For separate commitments, instruction and standalone IT circuits use the ordinary rows for $N=23$ or $24$. The batching thresholds cover up to $\ell=128$ committed polynomials for ordinary and compression proofs and $\ell=512$ for delegation proofs.
>
> | Parameter row | $N$ | $\mathbf{k}$ | $\mathbf{LDE}$ | $\mathbf{t}$ | $\mathbf{b}$ | $b_{\mathrm{batch}}$ |
> |---|---|---|---|---|---|---|
> | Ordinary | 23 | (1,5,5,5,4) | (2,8,256,1024,4096) | (179,53,20,16,13) | (26,26,25,24,25) | 10 |
> | Ordinary | 24 | (1,5,5,5,4,3) | (2,4,256,1024,4096,8192) | (179,79,20,16,13,12) | (26,26,25,24,25,25) | 11 |
> | Delegation | 22 | (0,6,5,5,5) | (2,8,256,1024,4096) | (179,53,20,16,13) | (26,26,25,24,25) | 11 |
> | `Compression` | 23 | (1,5,5,5,4) | (8,32,256,1024,4096) | (59,32,20,16,13) | (25,25,25,24,25) | 25 |
> | Terminal wrapper | 25 | (1,1,4,4,4,4) | (128,256,512,1024,4096,8192) | (22,19,17,15,12,11) | (31,29,28,29,31,31) | 32 |
>
> Each intermediate commitment has one OOD sample. The OOD-PoW thresholds are listed in commitment order. Each fold in a round uses that round's folding-PoW threshold. The decoding column starts with the base round. U denotes unique decoding and numbers denote Johnson multiplicities.
>
> | Parameter row | $N$ | Folding-PoW bits | OOD-PoW bits | Decoding |
> |---|---|---|---|---|
> | Ordinary | 23 | (0,22,23,23,23) | (9,6,3,0) | (U,8,3,3,3) |
> | Ordinary | 24 | (1,23,24,24,24,23) | (10,7,4,1,0) | (U,12,3,3,3,3) |
> | Delegation | 22 | (0,22,22,22,22) | (9,5,2,0) | (U,8,3,3,3) |
> | `Compression` | 23 | (17,24,23,23,23) | (10,6,3,0) | (3,5,3,3,3) |
> | Terminal wrapper | 25 | (28,29,31,29,30,29) | (12,12,9,7,4) | (3,3,3,3,3,3) |
>
> Parameter sources: [BabyBear schedules, including compression](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/prover/src/gkr/prover_config/example_configs/ethproofs_soundcalc.rs#L435-L604), [terminal wrapper schedule](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/prover/src/gkr/prover_config/example_configs/special_configs.rs#L252-L294), [lookup PoW](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/prover/src/gkr/prover_config/pow_bits.rs#L27-L121), [batching PoW](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/prover/src/gkr/prover_config/example_configs/ethproofs_soundcalc.rs#L203-L253), [terminal wrapper Merkle hashing](https://github.com/matter-labs/zksync-airbender/blob/5b09074d72452a435b9b4b2a31a7a6e5115d4030/prover/src/merkle_trees/keccak256_hash_leafs.rs#L42-L66).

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
>       \text{Algorithm 1b}, & \text{if }j\ge3\land\mathrm{verification}_j=\mathrm{terminal}\land\mathrm{commitment\text{-}config}_{j-1}=\mathrm{commitment\text{-}config}_{j-2}=\mathrm{commitment\text{-}config}_{j-3}=\mathrm{merged},\\
>       \text{Algorithm 1a}, & \text{otherwise.}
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
>       \mathrm{merged}, & \text{for all three merged-commitment compression steps,}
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
>       | Unified feeder (for L1) | unified | continuation | merged | pruned-paths | none | special opcodes | $2^{19}$ |
>
>       *On Verifier builds: For the unified BabyBear and L1 paths, Prover starts with Unrolled base and continues recursively in table order, moving from unrolled to unified circuits. If Prover chooses merged-commitment compression, it switches to the unified build that computes BLAKE2s inline, so the build needs no delegation calls. Prover proves that execution with merged memory/witness commitments, a proof format that only Unified compression and Unified feeder accept. Unified compression checks the first two compression proofs in turn. If Prover chooses L1 wrapping, Unified feeder then checks the third and final compression proof, running under a smaller ROM so that its lookup tables fit the wrapper's smaller chunk size.*
>
>    3. **Prove the Verifier's execution.** Prover runs the binary selected in step 2.2 with $\pi_{j-1}$ as its input (read using Airbender's non-determinism CSR instruction) and uses the execution trace to construct the circuit witness. Prover proves this execution using the algorithm and configuration from step 2.1 to obtain $\pi_j$.
>
>       *On compression: For direct BabyBear verification, Prover chooses how far to recurse, weighing the cost of another proving step against the savings in verification work. If Prover chooses merged-commitment compression, it reduces the number of unified instruction chunks from three in the first merged proof to two in the second and one in the third, keeping $2^{23}$ rows per chunk. For L1 wrapping, this reduces the size of the final compression proof so that verifying it with Unified feeder fits in one Proth120 wrapper chunk of $2^{22}$ rows. Column packing and the terminal-wrapper WHIR schedule from Algorithm 10 keep Ethereum calldata for $\pi_T$ small.*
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
>
> **Soundness — recursive composition (conditional).** If terminal verification accepts, the agreed base program $B$ executed successfully and produced the returned result $\mathbf{y}$, except with the composed soundness error. The public claim fixes $B$, the unrolled and unified Verifier programs, and the expected setup identities, successful PCs and history.
>
> For a base proof the claim follows directly from Algorithm 1a's execution guarantee. For a recursive proof, the terminal checks and Algorithm 9's history binding identify a successful execution of the expected outer Verifier on a chain matching the expected sequence of program identities derived from the public input. Each matching Verifier runs `FullStatement` on its child proof and forwards the same $\mathbf{y}$ in $x_{10},\ldots,x_{17}$. Following these accepted proofs back to $B$ requires Algorithm 1a's guarantee for each configuration and correct child-input parsing, acceptance and transfer of $(\mathbf{y},h)$ at every handoff.
>
> The recursive reduction must justify applying the component bounds to child proofs inside execution witnesses, with an external bound $d$ on proved invocations and their query and work budgets. Under these premises the algebraic errors sum over invocations, with history binding accounted for in Algorithm 9. The reduction and implementation handoffs remain proof obligations. The L1 route also requires Algorithm 1b's terminal verification guarantee and correct serialization, public-claim mapping and contract linkage.

---

**Composed error (conditional).** In the fresh-word algebraic model, assume the binding, encoding, reconstruction and recursive-composition premises above. For each statement, use Algorithm 3b's chunk bound and Algorithm 8's memory bound. For packed chunks, applying the chunk bound requires the packed-claim reduction and opening guarantee for the selected configuration. For an externally bounded collection of at most $d$ proved invocations,

$$
\begin{aligned}
\varepsilon_{\mathrm{stmt}} &\le \varepsilon_{\mathrm{mem}} + \sum_i\varepsilon_{\mathrm{chunk},i} \\
\varepsilon_{\mathrm{alg,total}} &\le \min\!\left(1,\sum_{\ell=1}^d \varepsilon_{\mathrm{stmt},\ell}\right).
\end{aligned}
$$

Each bound must hold under the preceding transcript and permitted adaptive choices, with sums bounded over the allowed participant collections. Algorithm 9's $\varepsilon_{\mathrm{chain}}$ accounts for history-binding failures in the computational analysis. The terminal comparisons (Algorithm 1a, step 7 and Algorithm 1b, step 6) and the handoff conditions in the recursion-chain section are deterministic premises. For L1 wrapping, the sum includes the Algorithm 1b invocation once.

**Fiat–Shamir security.** The bounds above give conditional algebraic soundness guarantees under fresh transcript randomness, including field-sampling bias and the stated per-candidate PoW bounds. Let $Q$ bound the adversary's total random-oracle queries across all transcript and nonce trials. A complete Fiat–Shamir proof must establish round-by-round soundness for the composed protocol and derive its computational soundness bound as a function of $Q$, accounting for adaptive trials, repeated oracle inputs and commitment binding. The main unresolved obligations are WHIR's proximity/list-decoding invariant and the memory participant-binding, event-encoding and execution-reconstruction lemmas. Recursive composition additionally requires the handoff guarantees stated in the recursion-chain section.

---

**References:** [GKR](https://people.cs.georgetown.edu/jthaler/GKRNote.pdf), [LogUp](https://eprint.iacr.org/2022/1530), [GKR lookup compression](https://eprint.iacr.org/2023/1284), [WHIR](https://eprint.iacr.org/2024/1586), [Two Shuffles Make a RAM](https://eprint.iacr.org/2023/1115).
