# leanXMSS and leanSPHINCS from concrete properties of Keccak-256: standard-model reduction design

Scope: a written design for reducing quantum SUF-CMA security of leanXMSS (`doc/lean_xmss/main.tex`) and leanSPHINCS (`doc/lean_sphincs/main.tex`) to a short list of concrete security properties of Keccak-256, following Bernstein et al. CCS 2019 [BHK+19], Hulsing and Kudinov ASIACRYPT 2022 [HK22], SPHINCS+C [HKRY23] and the EasyCrypt proofs [BDG+23, BDHMS24]. No Lean was edited. Claims marked [INFERENCE] are design claims not checked in Lean or in the cited papers; numbers were computed (Python, scratch deleted), not proved. Notation: n = 128 bits; H is Keccak-256 (Ethereum padding 0x01); Th(P, T, M) is the first 16 bytes of H(P || T || M); q is the adversary's number of quantum hash (QROM) or permutation (QRPM) calls; t is running time.

## 0. Summary

Design decision 1 (relativized reduction). The reduction is stated relative to an arbitrary fixed oracle table phi (a fixed function HashDomain -> HashOutput, or a fixed permutation of the Keccak state with the sponge on top) to which the adversary A and every reduction B_P have the same quantum access, B_P forwarding A's queries unchanged. At phi = Keccak-f it is the standard-model theorem; averaging over a uniform function gives the QROM corollary and over a uniform permutation the QRPM corollary, because every term is a (signed) probability and averaging is linear. No step programs, rewinds or measures A, so the reduction is straight-line and holds for quantum A with classical signing queries.

Design decision 2 (properties shaped for our machinery and for cryptanalysts). The chain and FORS-leaf properties are stated as one "chain preimage with openings" property (CPRE) instead of the textbook triple SM-UD, SM-PRE, SM-DSPR; CPRE is directly a multi-target preimage problem on iterated truncated Keccak-256, our QROM/QRPM event machinery bounds it as it stands (Struct event plus hidden-cell hybrid), and the textbook decompositions are optional bridge lemmas (HK22 for selective openings, BH19 Theorem 38 for one-step chains). No property needs collision resistance, which 128-bit outputs could not provide (2^64 classical, about 2^43 quantum by BHT).

Property list, leanXMSS: (X-PRF) key-in-the-middle PRF security of Keccak-256 under the master seed S_0 (covers S, P, chain starts, randomizer bases R_0); (X-ENC) salted encoding target-collision resistance with grinding, EncTCR$, for the WOTS+C digest Th(P, A_msg, M || rho); (X-CPRE) chain preimage resistance with adaptive openings for the chain step Th(P, A_chain, x || LE(i)), chains of length 3; (X-TCR) single-function multi-target target-collision resistance (distinct tweaks) of the leaf compression T_v and the node hash H.

Property list, leanSPHINCS: (S-PRF) key-in-the-middle PRF security under SK.seed (covers PK.seed, SK.prf, WOTS chain starts, FORS secrets); (S-PRFmsg) PRF security of PRF_msg under SK.prf; (S-ITSR) interleaved target-subset resilience of H_msg (MGF1 over Keccak-256, 34-byte digest); (S-ENC) counter encoding target-collision resistance with grinding, EncTCR+C, the SUF variant of S-TCR(+C) of [HKRY23]; (S-CPRE) chain preimage resistance with openings for F: WOTS chains of length 3 (openings fixed by honest data) and FORS leaves as chains of length 1 (adaptive openings); (S-TCR) SM-TCR of the collection {H (hypertree and FORS nodes), T_v, T_k}.

Loss terms: tight and additive, no multiplicative factor. leanXMSS: Adv_suf <= Adv_prf(B1; q1 = 2^36.91) + Succ_enc$(B2; 2^32.00 targets) + Succ_cpre(B3; 2^37.86 chains) + Succ_tcr(B4; 2^33.0 targets). leanSPHINCS: Adv_suf <= Adv_prf(B1; q1 = 2^40.59) + Adv_prf_msg(B2; q_s) + Succ_itsr(B3; q_s) + Succ_enc+C(B4; 2^26.01 targets) + Succ_cpre(B5; 2^32.01 WOTS chains, 2^40.58 FORS leaves) + Succ_tcr(B6; 2^40.6 targets). Every B runs A once with the same quantum query count; time(B) <= t + 2^39.7 (leanXMSS) or 2^41.6 (leanSPHINCS) Keccak-f calls of honest precomputation plus the signer's grinding.

Corollaries [INFERENCE]: with the per-property QROM bounds of section 4 the QROM SUF bounds become about 31.8 q^2/2^128 (leanXMSS, 0.68 bits worse than the direct 19.8 q^2/2^128) and 40.6 q^2/2^128 (leanSPHINCS, 0.25 bits worse than the direct 34.2 q^2/2^128). Lean: 11 slices under `formal/quantum/Quantum/StdModel/`, about 20k to 35k lines, the risk concentrated in the per-property QROM and QRPM bounds (section 6).

## 1. Where Keccak-256 is used

### 1.1 leanXMSS

All calls are Keccak-256; Th keeps the first 16 bytes (H_0), the chain starts use both halves (H_0, H_1). A one-block input (at most 135 bytes) costs one permutation. P and addresses A are 16 bytes each (address `enc(tau, mu, hi, lo)`, type in byte 8, top layer bit 23 of `hi`).

| Id | Use | Formula (spec) | Input bytes | Calls | Secret inputs | Who chooses the free input | Output |
|---|---|---|---|---|---|---|---|
| X1 | master derivation | S = H("leanXMSS" \|\| S_0) | 40 | 1 | S_0 | nobody | secret, 256 bits |
| X2 | public parameter | P = Th(0^128, A_param, S) | 64 | 1 | S | nobody | public |
| X3 | chain starts (two per call) | C_{2j,0} \|\| C_{2j+1,0} = H(P \|\| A_prf(l,e,j) \|\| S) | 64 | 29 per key | S | nobody | secret until opened |
| X4 | randomizer base (PRF_msg role) | R_0 = Th(P, A_rnd(l,e), S \|\| M) | 96 bottom, 80 top | 1 per signed key | S | adversary (bottom m), honest (top root) | revealed up to the counter: rho = R_0 + c |
| X5 | encoding digest (H_msg and WOTS+C encoding role), grinding | D_c = Th(P, A_msg(l,e), M \|\| rho_c) | 80 bottom, 64 top | about 2^20 expected, at most 2^32 per signed key | none | adversary (bottom m), honest (top) | the selected D is the signed codeword |
| X6 | chain step | C_{i,mu+1} = Th(P, A_chain(l,e,mu), C_{i,mu} \|\| LE_128(i)) | 64 | 174 per key | chain values | none | opened at the codeword position |
| X7 | leaf compression T_v | X_{0,e} = Th(P, A_leaf(l,e), C_{0,3} \|\| ... \|\| C_{57,3}) | 960 (8 perms) | 1 per key | none | none | revealed in paths |
| X8 | Merkle node H | X_{lambda,j} = Th(P, A_node(l,lambda,j), left \|\| right) | 64 | 2^32 - 1 in all (2^32 - 2^16 bottom, 2^16 - 1 top) | none | none | revealed in paths |

There is no separate H_msg or PRF_msg: X4 is the randomizer PRF and X5 merges message hashing with the WOTS+C encoding (a digest is a codeword when digits 58 to 63 are 0 and the 58 digits sum to T = 106; density 2^-20.00, 2^108.00 codewords). The chain index i is not in the address: two chains of one key at one step share A_chain(l,e,mu) and differ by the suffix LE_128(i), so the tweak of a chain step is the pair (A_chain(l,e,mu), i). Inputs of distinct roles are distinct: X1 has 40 bytes, X2 has P replaced by 0^128 and the unique type 5, the others are separated by address type and position.

### 1.2 leanSPHINCS

Th(PK.seed, ADRS, M) keeps 16 bytes of H(PK.seed || ADRS || M); ADRS is FIPS 205's 32-byte address plus type 7 for encodings.

| Id | Use | Formula (spec) | Input bytes | Calls | Secret inputs | Who chooses the free input | Output |
|---|---|---|---|---|---|---|---|
| S1 | public seed derivation | PK.seed = Trunc_16 H("leanSPHINCS" \|\| SK.seed \|\| 0x00) | 44 | 1 | SK.seed | nobody | public |
| S2 | message-PRF key derivation | SK.prf = H("leanSPHINCS" \|\| SK.seed \|\| 0x01) | 44 | 1 | SK.seed | nobody | secret, 256 bits |
| S3 | PRF: WOTS chain starts, FORS secrets | Th(PK.seed, ADRS_prf or ADRS_fprf, SK.seed) | 80 | 64 per WOTS key, 24 * 2^10 per FORS instance | SK.seed | nobody | secret until opened |
| S4 | PRF_msg | R = Trunc_16 H(SK.prf \|\| PK.seed \|\| M'), M' the 45-byte framing of M | 93 | 1 per message | SK.prf | adversary (M) | revealed in the signature |
| S5 | H_msg (MGF1, two calls) | Trunc_34(H(Z \|\| BE32(0)) \|\| H(Z \|\| BE32(1))), Z = R \|\| PK.seed \|\| PK.root \|\| M | 84 each | 2 per message | none | adversary (R, M) | selects idx (26 bits) and 24 FORS leaves of 10 bits |
| S6 | WOTS+C encoding, grinding | D = Th(PK.seed, ADRS_enc(K), M \|\| BE32(c)) | 68 | 1/p = 2^13.84 expected, at most 2^32 per key | none | honest (M is a FORS key or a root) | the selected D is the signed codeword |
| S7 | chain step F | C_{i,mu+1} = Th(PK.seed, ADRS_chain(K,i,mu), C_{i,mu}) | 64 | 192 per key | chain values | none | opened at the codeword position |
| S8 | FORS leaf F | Y_{0,s} = Th(PK.seed, ADRS_fors(idx,0,j), sk_{kappa,s}) | 64 | 2^40.58 in all | FORS secrets | none | secret revealed when selected |
| S9 | nodes H (hypertree and FORS) | Th(PK.seed, ADRS_node or ADRS_fors, left \|\| right) | 80 | about 2^40.6 in all | none | none | revealed in paths |
| S10 | WOTS leaf compression T_v | Th(PK.seed, ADRS_pk(K), 64 chain ends) | 1072 (8 perms) | 1 per key | none | none | revealed in paths |
| S11 | FORS root compression T_k | Th(PK.seed, ADRS_roots(idx), 24 roots) | 432 (4 perms) | 1 per instance | none | none | signed by layer 0 |

Codewords: x in {0..3}^64 with sum T = 128, density p = 2^-13.84, 2^114.16 codewords; a codeword determines D. Unaddressed calls (S1, S2, S4, S5) have lengths 44, 93 and 84 that no addressed call has (spec, "Hash domains"). Counts: 2^26 + 2^18 + 2^10 = 2^26.006 WOTS keys, 2^26 FORS instances.

## 2. The properties

Common conventions. A tweakable hash Th: P x T x M -> {0,1}^128 with public parameter P (16 bytes) and tweak T (the address, plus the chain index for leanXMSS chain steps). A collection is a family of tweakable hashes with different input lengths sharing P [BDHMS24]. DIST means pairwise distinct tweaks. Challenger oracles are classical; the adversary is a quantum algorithm (in the relativized form it also has the hash ports, section 4). Advantages of indistinguishability properties are signed differences, so that they average linearly over oracle tables. All properties count a pair inequality (input differs as a whole), which is what strong unforgeability needs.

**D1 KIM-PRF (key-in-the-middle PRF).** For a finite format set Fmt of pairs (a, b) of byte strings and output length o, F_K(a, b) = Trunc_o H(a || K || b). The adversary gets classical oracle access to either F_K for a uniform 256-bit K or a uniform random function on Fmt, and outputs a bit; Adv_prf = Pr[1 | real] - Pr[1 | ideal]. Instances: leanXMSS uses the composite key S_0 with F'_{S_0}(a, b) = F_{H("leanXMSS" || S_0)}(a, b) on the formats of X2, X3, X4 (the derived S is never output, so the single assumption is about the composite); leanSPHINCS uses K = SK.seed on the formats of S1, S2 (a = "leanSPHINCS", b = one byte) and S3 (a = PK.seed || ADRS, b empty). P and PK.seed are themselves PRF outputs that later appear in a: the definition allows it (they are oracle answers).

**D2 PRF_msg.** D1 with a empty: F_{SK.prf}(b) = Trunc_16 H(SK.prf || b), b = PK.seed || M', a prefix-keyed sponge, up to q_s queries (a repeated message is answered from the table). Keyed-sponge evidence: [BDPV11, ADMV15, GPT15, MRV15] in the ideal-permutation model and [Hos25] against quantum adversaries.

**D3 SM-TCR-C (single-function, multi-target, distinct-tweak target-collision resistance of a collection)** [BHK+19 Def. 2, HK22, BDHMS24 "SM-DT-TCR-C"]. Phase 1: P is sampled and hidden; the adversary submits target queries (T_j, M_j) with distinct tweaks to the oracle Th(P, ., .) and may query a second oracle Th_lambda(P, ., .) at tweaks never used as targets [HKRY23 section 5.1]. Phase 2: it receives P and outputs (j, M') with M' != M_j and Th(P, T_j, M') = Th(P, T_j, M_j). Generic QROM bound for Th = H(P || T || M) (BHK+19 Construction 7): 8(2q+1)^2/2^n [BHK+19 Thm. 11, footnote 3 corrects 16(q+1)^2], independent of the number of targets; classical (q+1)/2^n.

**D4 CPRE (chain preimage resistance with openings).** Parameters: a chain step Th(P, T_{j,mu}, .) per chain j and step mu < L with distinct tweaks, L = 3 (WOTS) or L = 1 (FORS leaf). The challenger samples P and uniform 128-bit chain starts C_{j,0}, computes C_{j,mu+1} = Th(P, T_{j,mu}, C_{j,mu}), and gives P and all ends C_{j,L}. Openings: the adversary may ask open(j, mu) once per chain and learns C_{j,mu} (hence all values above). It wins with (j, mu', z), mu' < L, such that walking z from position mu' reaches C_{j,L} and either z != C_{j,mu'} (a second preimage or preimage into the honest chain) or mu' is below the opened position of chain j (or chain j was never opened). Variants: adaptive (openings at any time after P is public; used for leanXMSS and for the FORS leaves), selective (open positions fixed in a phase 1 in which P is hidden and Th(P, ., .) is an oracle; revelation may stay adaptive; enough for leanSPHINCS WOTS chains, whose positions are fixed by honest data). For L = 1 and adaptive openings, CPRE is FV's SM-DT-OpenPRE [BDHMS24 Def. of SM-DT-OpenPRE] extended by second preimages of opened targets, and BH19's T-openPRE [BH19 Thm. 38] gives CPRE_{L=1} <= Adv_sm-dspr + 3 Succ_sm-tcr (unopened) + Succ_sm-tcr (opened) [INFERENCE: the extension adds one SM-TCR term]. For L = 3 and selective openings, HK22's WOTS-TW analysis (as restated in HKRY23 App. C) gives CPRE_sel <= w * Adv_sm-ud + Succ_sm-pre + Succ_sm-tcr with w = 4 positions. For L = 3 and adaptive openings no tight reduction to textbook notions is known: KKF20's flaw and BDG+23 show that the WOTS-TW route needs the opened positions before P, and BDG+23 close the gap for RFC 8391 XMSS only by modelling the message hash as a random oracle; guessing the forged key, chain and position loses about (2^32 + 2^16) * 58 * 3 = 2^39.4 [INFERENCE].

**D5a EncTCR$ (leanXMSS salted encoding TCR with grinding).** P public. The adversary adaptively submits (T_j, M_j) with distinct tweaks T_j = A_msg(l,e); the challenger samples a uniform 128-bit R_0, tries rho_c = R_0 + c mod 2^128 for c = 0, 1, ... until D_c = Th(P, T_j, M_j || rho_c) is a codeword, and returns (rho_c, D_c), or bottom after 2^32 failures. Win: (j, M', rho') with (M', rho') != (M_j, rho_j) and Th(P, T_j, M' || rho') = D_j. This is nM-eTCR of [BHRvV21] (the index is the tweak) with the target conditioned on being a codeword. Generic QROM bound of the unconditioned notion: 8(q_s + q)^2/2^128 + 1.5 q_s sqrt((q + q_s)/2^128) [GHHM21 section 3.2]; the second term is vacuous at q_s = 2^32 and q near 2^64, our machinery's bound is far better (section 4).

**D5b EncTCR+C (leanSPHINCS counter encoding TCR with grinding).** S-TCR(+C) of [HKRY23 App. C]: phase-1 targets (T_j, M_j) with distinct tweaks, the oracle O^{+C} returning the least counter c_j < 2^32 with Th(P, T_j, M_j || BE32(c_j)) a codeword and that digest (or bottom); phase 2 reveals P. Our SUF variant wins with (j, M', c') where (M', c') != (M_j, c_j) (HKRY23 require M' != M_j). Generic QROM bound of HKRY23 Lemma E.4: 32(q + 1/2)^2/2^n + 16 q^2/|P|.

**D6 ITSR of H_msg** [BHK+19 Def. 18]. G = MAP_{h,k,t} o H_msg with h = 26, k = 24, t = 2^10. The adversary fixes the public prefix (PK.seed, PK.root) and queries messages M_i; the oracle samples R_i uniform 128-bit and returns R_i and G(R_i, M_i) = (I_i, J_{i,1..24}). Win: (R*, M*) not among the (R_i, M_i) with G(R*, M*) contained in the union of the G(R_i, M_i). Generic: classical Theta((q+1) X), quantum Theta((q+1)^2 X) [BHK+19 Table 2], X = sum_gamma Binom(q_s, gamma) 2^-26 gamma (1 - 2^-26)^(q_s - gamma) (1 - (1 - 2^-10)^gamma)^24 = 2^-127.44 = 1.4726 * 2^-128 at q_s = 1,182,000,000 (computed; the same rho-bar as the direct QROM design).

Properties not needed. Collision resistance of any truncation (never needed: every target is honest or salted). SM-UD, SM-PRE, SM-DSPR enter only through the optional bridges of D4. The address and length separations are syntactic facts proved once (slice SM1).

## 3. The reduction

### 3.1 Theorem 1 (leanXMSS)

For every quantum adversary A that makes at most 2^32 classical signing requests at distinct leaf indices, there are explicit adversaries B1 to B4, each running A once without rewinding, such that

Adv_suf-cma(leanXMSS, A) <= Adv_kim-prf(F'_{S_0}; B1) + Succ_enc$(Th; B2) + Succ_cpre-adaptive(chain steps; B3) + Succ_sm-tcr-c({T_v, H}; B4),

with B1 making q1 = 30 (2^32 + 2^16) + 2 = 2^36.91 PRF queries; B2 at most 2^32 + 2^16 targets; B3 on 58 (2^32 + 2^16) = 2^37.86 chains of length 3; B4 on 2^32 + 2^16 leaf targets and 2^32 - 1 node targets (2^33.0 in all). Each B's time is t plus the honest structure (212 (2^32 + 2^16) = 2^39.73 Keccak-f calls) plus the signer's grinding for the signed keys (expected 2^20, at most 2^32 per key). Relativized form: the same inequality holds at every fixed oracle table phi, with A and the B's querying phi's ports, the B's forwarding A's queries, so each B makes exactly A's q quantum queries.

Games. G0 is SUF-CMA. G1 replaces every output of F'_{S_0} (S, P, chain starts, R_0) by a lazily sampled random function: |G0 - G1| = Adv_prf(B1), B1 running the signer with its PRF oracle. In G1, P and the chain starts are uniform, each signed key gets a fresh uniform R_0 (one message per key: the game forbids repeated indices; a top key signs only its bottom root). G2 declares lost any forgery that yields an EncTCR$ solution; G3 any forgery that yields a T_v or H target collision against an honest input; the rest is a CPRE win.

Extraction (classical, from the forgery and the transcript). Let the forgery be (m*, sigma*) at index idx* with b = floor(idx*/2^16). Top layer: the recovered top leaf and the fold to the root. If the fold meets the honest path from a different input, the first meeting node is an H collision on an honest target (G3). Else the leaf equals the honest leaf of key b; if the chain ends differ, T_v collides on its honest input (G3). Else the ends are honest. If key b signed (honest root, rho, codeword x) and the forged (X*, rho'*) gives D'* = D with (X*, rho'*) != (root, rho): EncTCR$ (G2). If (X*, rho'*) = (root, rho): same codeword, and a differing chain value is a CPRE second-preimage win; equal values mean the top layer is honest and X* is the honest bottom root. If D'* != D, the two codewords have equal digit sums, so some digit x'*_i < x_i (incomparability, `EncodingLemmas`), and the chain value y'*_i walks to the honest end from below the opening: CPRE win. If key b never signed, every codeword has a digit below 3 (sum 106 < 174), and that chain is unopened: CPRE win. The bottom layer repeats this with the honest root of bottom tree b and the request at idx* (if any). If everything equals the honest signature at idx*, then m* = m and sigma* = sigma, which is not a SUF win. Hence Pr[G3] <= Succ_cpre(B3).

### 3.2 Theorem 2 (leanSPHINCS)

For every quantum adversary A making at most q_s = 1,182,000,000 (2^30.14) classical signing requests, there are explicit B1 to B6, each running A once without rewinding, such that

Adv_suf-cma(leanSPHINCS, A) <= Adv_kim-prf(F_{SK.seed}; B1) + Adv_prf(PRF_msg; B2) + Succ_itsr(H_msg; B3) + Succ_enc+C(Th; B4) + Succ_cpre(F; B5) + Succ_sm-tcr-c({H, T_v, T_k}; B6),

with q1 = 2 + 64 * 2^26.006 + 24 * 2^10 * 2^26 = 2^40.59 PRF queries; B2 and B3 at most q_s distinct messages; B4 at most 2^26.006 targets; B5 on 64 * 2^26.006 = 2^32.01 WOTS chains (selective openings) and 2^40.58 FORS leaves (adaptive openings); B6 on about 2^40.6 node, T_v and T_k targets. Time: t plus 2^41.59 Keccak-f calls (all keys and all FORS instances) plus grinding. Relativized as in Theorem 1.

Games. G1: SK.seed-PRF to random (S1, S2, S3), so PK.seed, SK.prf, chain starts and FORS secrets are uniform. G2: PRF_msg to a random function (R is a function of M; repeated messages repeat signatures). G3: lost if the forgery's (R*, M*) is not a signed pair and its digest is covered by the signed digests: Succ_itsr(B3), B3 obtaining (R_i, digest) from its ITSR oracle for each new message. G4: lost on an EncTCR+C solution at any WOTS+C key (all signed messages are honest roots or FORS keys, known after phase 1). G5: lost on a T_v, T_k or H collision against an honest input. The rest is a CPRE win.

Extraction. Top-down over the three layers exactly as in 3.1 with the honest message of each key (EncTCR+C, CPRE, TCR cases). At the FORS instance idx* of the forgery's digest: the recovered FORS key equals the honest one (otherwise the layer-0 case analysis applies), so T_k's input is the honest roots or T_k collides; each root's fold is honest or H collides; each revealed secret z maps under F to the honest leaf: z != sk is a CPRE (L = 1) second preimage; z = sk with sk unopened is a CPRE win. If every selected secret was opened, the digest is covered: a fresh pair (R*, M*) is excluded by G3; a signed pair (R*, M*) = (R_j, M_j) fixes idx and s, and any difference from sigma_j sits in an opening, a path, a counter or a chain value, each of which is one of the cases above. Hence Pr[G5] <= Succ_cpre(B5).

### 3.3 Why the reduction is valid against quantum adversaries

Each B is A with its signing ports substituted by classical code (a `CommandSubstitution`, as `challenge` already is in `Quantum.SufCma.Game`): B never copies, rewinds or measures A's state beyond A's own classical outputs. Indistinguishability hops (PRF, PRF_msg) compare two classical oracles behind a classical interface, so the post-quantum PRF notion with classical queries suffices; no quantum-query (QPRF) security is needed because only the challenger evaluates the PRFs. Bad-event hops are identical-until-bad with the bad event a classical predicate of the transcript, the honest values and the forgery, decided after A halts, so the fundamental lemma applies to any A. No random-oracle programming, no extraction from quantum queries, no forking. In the relativized form B forwards A's quantum queries verbatim, which is why the averaging corollaries of section 4 hold.

### 3.4 Steps known only in an idealized model

I1. Generic evidence: every property is a standard-model statement about Keccak-256, but the only proofs of their generic hardness are in the QROM (SM-TCR [BHK+19 Thm. 11], S-TCR(+C) [HKRY23 Lemma E.4], ITSR [BHK+19 Table 2, estimated rather than proved for this MAP], PRF by exhaustive search) or the ideal-permutation model (keyed sponge: [BDPV11, ADMV15, GPT15, MRV15], quantum [Hos25]). Section 4 supplies our own QROM and QRPM proofs.

I2. leanXMSS bottom layer: CPRE with adaptive openings on length-3 chains is a new assumption. Its decomposition into SM-UD, SM-PRE, SM-TCR is known only non-tightly (loss about 2^39.4 [INFERENCE]) or with the encoding hash as a random oracle and adaptive reprogramming, whose generic QROM cost 1.5 R sqrt(q/2^128) [GHHM21 Prop. 2] is vacuous at R = 2^32 signatures and q near 2^64. Its plausibility rests on its own QROM/QRPM bounds (section 4) and on cryptanalysis (section 5). The top layer signs honest roots and needs only the selective variant.

I3. The SM-DSPR bridge for FORS leaves: SM-DSPR of Th = H(P || T || M) has only a conjectured QROM bound [BHK+19 Conj. 16]; single-target DSPR of a length-preserving random function is proved, 32 q^2/2^n [BH19 Thm. 30]. Stating S-CPRE directly avoids it.

I4. Grinding: HKRY23 assume a counter always exists. Our games keep the bottom answer when all 2^32 counters fail and the reduction simulates it exactly, so no idealization enters security; only completeness (failure at most exp(-2^11) for leanXMSS, exp(-2^18) for leanSPHINCS) is a random-oracle statement.

I5. ITSR has no reduction to simpler properties [BHK+19, HK22].

I6. The indifferentiability route from the QRPM to the QROM (ePrint 2025/731, Thm. 7.22) currently has no valid proof ([indiff-design.md](indiff-design.md), Finding 1: its Lemma 7.6 is false), so the QRPM corollaries use the direct sponge machinery.

## 4. What our QRPM/QROM machinery bounds directly

Corollary structure. Slice SM0 proves that our QROM winning probabilities are averages over a uniform function H of fixed-H runs (from `qromEvalDistMap_eq_spongeEvalDistMap_liftH`, `evalDistMap_hardwired_eq_avg`, `qromEvalDistMap_eq_tableAvg`), and the QRPM ones averages over uniform permutations of fixed-permutation runs. Averaging Theorems 1 and 2 gives Adv_suf^QROM(A) <= sum_P eps_P^QROM(B_P) with each B_P making A's q quantum calls; so leanXmss_qrom_security and leanSphincs_qrom_security become corollaries of per-property bounds, and likewise in the QRPM. One requirement on the per-property bounds: the B's make many classical calls at tweaks outside the property's challenge tweaks (honest structure, other keys' grinding); in the QROM these are independent of the challenge (distinct inputs), so the per-property event must be insensitive to them. The existing machinery already has this shape (an event that reads only its own slots: `not_mem_bad_read_keep`, label-free record ports cost 0), so the bounds below charge only the adversary's q plus the challenger's own calls at challenge tweaks.

| Property | Machinery component (existing) | Expected QROM bound [INFERENCE] | Expected QRPM bound [INFERENCE], T = 6q |
|---|---|---|---|
| KIM-PRF (256-bit key), PRF_msg | hidden-cell hybrid (`Qrom/*/Hybrid`, `Xmss/Hybrid`), O2H at a hidden 256-bit key | about (2q 2^-128)^2 times the number of formats: negligible | (2T 2^-128)^2 plus capacity terms below 2^-200: negligible |
| SM-TCR-C (T_v, H, T_k) | Struct event, one 128-bit target per tweak (`TgtBad`, `CellEvent`, `Sponge/Target`) | (sqrt6 q + sqrt6 v)^2/2^128, about 6 q^2/2^128 | (14.70 q)^2/2^128 = 216 q^2/2^128 |
| CPRE (WOTS chains, FORS leaves) | Struct event at chain slots plus hidden-cell hybrid (2q 2^-64) | ((sqrt6 + 2) q)^2/2^128 = 19.8 q^2/2^128 | ((14.70 + 4) q)^2/2^128 = 350 q^2/2^128 |
| EncTCR$ (leanXMSS) | Enc event at selected digests, trial-cell costs, re-grind floor (`EncCost`, `Costs/EncRead`) | ((sqrt6 q + 2^17.1 sqrt q + 2^33.1)/2^64)^2 | 216 q^2/2^128 leading, plus the in-game selection term sqrt(2T) 2^-56 of the direct design |
| EncTCR+C (leanSPHINCS) | same, honest messages | ((sqrt6 q + 2^8.7 sqrt q)/2^64 + 2^-31.6)^2 | 216 q^2/2^128 leading |
| ITSR | Cov event with the static-stream price rho-bar (`CovBad`, `HmsgCovers*`) | 6 * 1.4726 q^2/2^128 = 8.8 q^2/2^128 | route A (half-digest event): (14.70 sqrt(1.859) 2^8 q)^2/2^128 = q^2/2^103.4; route B (joint-digest lemma, not yet provable): 402 q^2/2^128 |
| SM-UD, SM-PRE (bridges only) | hidden-cell hybrid; Struct event | O(q^2/2^128) | O(T^2/2^128) |
| SM-DSPR (bridge only) | none: a decisional notion with a trivial-attack baseline, not an event | not covered | not covered |

Totals [INFERENCE, computed]. QROM leanXMSS: 6 + 19.8 + 6 = 31.8 q^2/2^128 (Pr <= 1/2 at q = 2^61.0) against the direct 19.8 q^2/2^128 (2^61.3): 0.68 bits. QROM leanSPHINCS: 8.8 + 6 + 19.8 + 6 = 40.6 q^2/2^128 (2^60.83) against the direct 34.2 q^2/2^128 (2^60.95): 0.25 bits. QRPM leanXMSS: 216 + 350 + 216 = 782 q^2/2^128 (2^58.7) against the direct 350 q^2/2^128 (design: Pr <= 1/2 at 2^59.7). QRPM leanSPHINCS: route A dominated by ITSR, q^2/2^103.4, the same as the direct route A; route B 1183 q^2/2^128 (2^58.4) against 576 q^2/2^128 (2^58.9). The loss comes from summing probabilities of separate games instead of one joint event; it is the price of modularity. Recommendation: keep the direct theorems as headline numbers and add the property corollaries next to them (the properties are what cryptanalysts can attack); do not delete the direct proofs.

What the standard-model theorems mean numerically. If every property is as hard as for a random function (generic attacks only), Theorems 1 and 2 give classical security about 2^128 / (number of property terms) per unit time and quantum security q^2/2^128 up to the constants above, the same level as the idealized results: the reduction itself loses nothing.

## 5. Published cryptanalysis of Keccak-f relevant to each property

Setting. Our properties concern Keccak[r = 1088, c = 512] with Ethereum padding 0x01 (FIPS 202 uses 0x06; round-reduced results on SHA3-256 transfer up to the two padding bits [INFERENCE]), outputs truncated to 128 bits, most inputs one block with a fixed public prefix P || A of 32 (leanXMSS) or 48 (leanSPHINCS) bytes, and few free input bits: 128 for chain steps and FORS leaves, 256 for nodes, 256 to 416 for encodings. Results below are on full 256-bit digests unless stated; a 128-bit target has generic cost 2^128 classically and 2^64 quantumly, so a round-reduced attack is relevant only if it beats those.

| Property | Attack class | Best published (rounds of 24, complexity) | Relevance | Margin |
|---|---|---|---|---|
| SM-TCR-C, CPRE, EncTCR (second preimages, preimages of 128-bit truncations) | linear structures and algebraic preimage attacks | practical 3-round Keccak-256 preimage, 2^57.2 [LHY23]; 4 rounds: 2^218 [HLY21], 2^151.5 for SHA3-256 [ZHL25 squeeze-MITM], 2^246 bit operations [Din21]; 5 rounds: 2^254.33 bit operations [ZHL25]; quantum 4-round rotational preimage about 2^128.57 for 256-bit output, near the generic quantum cost [WLGLW23] | the 4-round and 5-round attacks cost more than 2^128 on full digests and need many free message bits (linear structures keep about 194 to 512 free bits after 2 rounds [GLS16, LS19]); ours have 128 to 416 free bits behind a fixed prefix; whether 4-round attacks drop below 2^128 for 128-bit truncated targets is not covered by the literature [INFERENCE] | 20 rounds (21 if 4 rounds stay above 2^128) |
| (not needed) collision resistance | differential connectors, internal differentials | actual collisions for 5-round SHA3-256 [GLLLQS20]; 6-round quantum collision for SHA3-256 at 2^104.25/sqrt(S) [GLST22]; 6-round SHAKE256 collision [ZHL24] | upper bound on what a TCR attacker can do with free choice of both inputs; our targets are honest or salted | 18 rounds |
| KIM-PRF, PRF_msg (keyed Keccak, key in the first block) | conditional cube and cube-like key recovery | Keccak-MAC 7 rounds at 2^72 [HWXWZ17], 2^71 for capacities 256 to 768 [LCW19]; KMAC128 7 rounds 2^76, KMAC256 9 rounds 2^147 [SGSL18], improved to 2^139 [LDBJWM19]; keystream prediction 9 rounds at 2^256 [DMPSS15] | these need chosen-message data near their time complexity; our PRFs give at most 2^32 (leanXMSS R_0) or 2^30.14 (PRF_msg) chosen-input outputs, the rest on fixed address-determined inputs | 15 rounds against the longest attack, 17 at our data limits [INFERENCE] |
| ITSR (H_msg) | preimage into a structured set, partial-target preimage | no dedicated result; 64-bit partial preimages of 4 rounds are practical [HLY21] | the target set has measure 2^-127.44 per query; generic Grover over (R, M) about 2^63.7 iterations | about 20 rounds, as for preimages |
| QRPM idealization (Keccak-f as a random permutation) | permutation distinguishers | zero-sum distinguisher of all 24 rounds at 2^1573 via the division property (Yan, Lai, Wang, Yu, Xing, listed at [KT]); 8-round unaligned-rebound differential distinguisher at 2^491 [DGPW12] | complexities far above any relevant budget; none gives a hash-level attack | n/a |

Further remarks. Multi-target structure: Perlner, Kelsey and Cooper broke category-5 SPHINCS+ with SHA-256 through its Merkle-Damgard compression [PKC22], a concrete failure of the "distinct tweaks prevent multi-target attacks" intuition; for the Keccak sponge each call starts from the fixed IV with P || A in the first block, so an analogous attack needs inner collisions in the 512-bit capacity (generic 2^256) [INFERENCE]. Data limits: the honest values a cryptanalyst sees number at most 2^41 (leanSPHINCS) or 2^40 (leanXMSS), all with distinct prefixes. Open items for cryptanalysts that the literature does not cover: second preimages and preimages of 128-bit truncations of Keccak-256 with at most 128 to 416 free bits behind a fixed 32 or 48-byte prefix; iterated (chain) preimages; partial-output (ITSR-style) targets on MGF1-Keccak; keyed Keccak with the key after a public prefix.

## 6. Lean slices under formal/quantum/Quantum/StdModel/

Approach: definitions and the reduction relative to a fixed oracle table (standard model at Keccak-f), corollaries by averaging. Lean does not formalize running time: each B is an explicit definition `B_P A` (A with its signing ports substituted by classical code), and the slices prove the syntactic facts that matter (A is called once; the hash-port charge is preserved; the classical honest calls are counted, as `isTotalQueryBound_challenged` does). Sizes are estimates from comparable existing files (`Xmss/Classify.lean` 989 lines, `Qrom/Xmss/Scheme.lean` about 330, `lean_sphincs/FORS/Reduction/SeedElimination.lean`).

| Slice | File(s) | Statement | Depends on | Size (lines) | Risk |
|---|---|---|---|---|---|
| SM0 World | `StdModel/World.lean` | `structure OracleWorld` (table type, adversary hash ports, `hashOf : Tab -> HashInput -> HashOutput`, fixed-table runtime); instances `keccakWorld` (Keccak-f), `romWorld`, `rpmWorld`; `winProb_qrom_eq_avg`, `winProb_qrpm_eq_avg`: the QROM/QRPM winning probabilities are uniform averages of fixed-table winning probabilities | `Qrom/SufCma/Game`, `SufCma/Game`, `Qrom/Embed` (`qromEvalDistMap_eq_spongeEvalDistMap_liftH`, `run_spongeFnRuntime_liftH`), `Qrom/TableLaw`, `Sponge/Oracle/Hardwired` | 500 to 900 | medium: the fixed-table runtime must match the compressed-oracle semantics; the QRPM fixed-permutation runtime may need new glue |
| SM1 Formats | `StdModel/Formats.lean` | input layouts as functions of (P, tweak, payload) for every row of section 1; `DIST` lemmas: distinct roles and positions give distinct inputs; Keccak-256 = `hashOf keccakWorld` | `Qrom/Xmss/Scheme`, `Qrom/Sphincs/Scheme` (`xmssOver`, `sphincsOver` and fidelity), `Xmss/Keccak` (`Slot`, `slotOf`), `Sphincs/Keccak` | 400 to 700 | low |
| SM2 Property games | `StdModel/Props/{Prf,Tcr,Cpre,EncTcr,Itsr}.lean` | D1 to D6 as quantum games with classical challenger ports over an `OracleWorld`, signed advantages, two-phase P hiding (phase-1 ports before a `reveal P` port), SUF pair inequalities, CPRE adaptive and selective, EncTCR$ and EncTCR+C with the bottom answer | SM0, SM1, VCVio `QComp`, `IFreeM.IsChargeBound` | 1500 to 2300 | medium: definitions must be reviewed by a cryptographer before proofs build on them |
| SM3 Straight-line | `StdModel/Straightline.lean` | `B = substitute A sigma` with classical `sigma`: preserves the hash-port charge, calls A once; honest-call counts | SM0, `Quantum.SufCma.Game` (`CommandSubstitution`, `challenge`) | 200 to 400 | low |
| SM4 leanXMSS reduction | `StdModel/Xmss/{Hops,Extract,Reduction}.lean` | B1 to B4; PRF hop (lazy random function signer, code equivalence); extraction lemma: accepted fresh forgery with no EncTCR$ or TCR event gives a CPRE win; `xmss_suf_le_props (phi)` (Theorem 1) | SM2, SM3, `Xmss/Classify` (`path_meet`), `Xmss/Assembly/EndReads` (`layer_meet_sel`), `XmssSecurity.Proof.EncodingLemmas` | 2500 to 4000 | medium-high: the PRF hop rewrites the whole signer; the extraction is a long but classical case analysis |
| SM5 leanSPHINCS reduction | `StdModel/Sphincs/{Hops,Extract,Reduction}.lean` | B1 to B6; PRF and PRF_msg hops; ITSR hop; extraction through FORS and three layers; `sphincs_suf_le_props (phi)` (Theorem 2) | SM2, SM3, `Sphincs/Classify` (`win_imp_bad_sel`), `Sphincs/Codeword`, `lean_sphincs/FORS/Reduction/SeedElimination` (pattern) | 3500 to 5500 | high: largest slice; deterministic signer and repeated messages; FORS coverage bookkeeping |
| SM6 QROM property bounds | `StdModel/Qrom/{Prf,Tcr,Cpre,EncTcr,Itsr}.lean` | eps_P^QROM(q) bounds of the section 4 table for adversaries with q quantum calls and arbitrary classical calls off the challenge tweaks | SM2, `Qrom/CellEvent`, `Qrom/TableLaw`, `Qrom/Xmss/Hybrid`, `Qrom/Sphincs/Hybrid`, `Qrom/*/Costs`, `Sig/Sampled` | 4000 to 7000 | high: the existing event templates are per scheme; they must be re-instantiated per property, and the off-tweak insensitivity lemma must be proved generally |
| SM7 QROM corollaries | `StdModel/Qrom/Corollary.lean` | `leanXmss_qrom_security_props`, `leanSphincs_qrom_security_props` with bound sum_P eps_P | SM0, SM4, SM5, SM6 | 200 to 400 | low once the rest is done; bounds 0.25 to 0.7 bits weaker than the direct theorems |
| SM8 QRPM property bounds and corollaries | `StdModel/Qrpm/*.lean` | eps_P^QRPM(q) via the hardwired sponge machinery (T = 6q); ITSR route A now, route B after the joint-digest lemma; corollaries | SM0, SM2, `Sponge/Oracle/Hardwired/*`, `Xmss/Hybrid`, `Sphincs/Assembly/*` | 5000 to 9000 | very high: as costly as the direct QRPM proofs; indifferentiability shortcut blocked (I6) |
| SM9 Textbook bridges (optional) | `StdModel/Bridges/{OpenPre,WotsTw}.lean` | CPRE_{L=1} <= SM-DSPR + 4 SM-TCR (BH19 Thm. 38 pattern); CPRE_sel <= 4 SM-UD + SM-PRE + SM-TCR (HK22) | SM2 | 2000 to 3500 | high: BH19's proof compares four games by case analysis (BDHMS24 needed a new EasyCrypt technique); HK22's WOTS-TW argument is where the KKF20 flaw lived |
| SM10 Statement | `StdModel/Statement.lean` | the standard-model theorems at `keccakWorld`, with every property definition printed for audit | SM4, SM5 | 150 to 300 | low |

Order and critical path: SM0, SM1, SM2 (review gate), SM3, then SM4 and SM5 in parallel (independent schemes), then SM6 and SM7; SM8 and SM9 are separate tracks. Total about 20k to 35k lines.

Risks. (R1) Definitions: the value of the work rests on D1 to D6 being the right, attackable statements; CPRE-adaptive and EncTCR$ are new and need outside review. (R2) Two-phase P hiding in `QComp`: phase 1 must be a classical prefix before the adversary sees P; for leanXMSS the reduction gives P to A immediately, which is why the leanXMSS properties are stated with P public (salted EncTCR$, adaptive CPRE), while leanSPHINCS uses the HK22 two-phase forms. (R3) Honest-call accounting: in the QROM corollaries the reductions make up to about 2^64 classical calls (grinding); per-property bounds must not charge calls off the challenge tweaks (SM6), otherwise the corollaries collapse. (R4) The PRF hops require code-level equivalence of the signer with lazily sampled randomness; the existing hybrid stages (`Xmss/Hybrid/SeedStage`, `lean_sphincs/FORS/Reduction/SeedElimination`) are the model. (R5) No running-time formalization: the standard-model statements quantify over explicit reductions, as the EasyCrypt proofs do [BDG+23, BDHMS24].

## References

[ADMV15] E. Andreeva, J. Daemen, B. Mennink, G. Van Assche. Security of keyed sponge constructions using a modular proof approach. FSE 2015.

[BDG+23] M. Barbosa, F. Dupressoir, B. Gregoire, A. Hulsing, M. Meijers, P.-Y. Strub. Machine-checked security for XMSS as in RFC 8391 and SPHINCS+. CRYPTO 2023. https://eprint.iacr.org/2023/408

[BDHMS24] M. Barbosa, F. Dupressoir, A. Hulsing, M. Meijers, P.-Y. Strub. A tight security proof for SPHINCS+, formally verified. ASIACRYPT 2024. https://eprint.iacr.org/2024/910

[BDPV11] G. Bertoni, J. Daemen, M. Peeters, G. Van Assche. On the security of the keyed sponge construction. SKEW 2011.

[BH19] D. J. Bernstein, A. Hulsing. Decisional second-preimage resistance: when does SPR imply PRE? ASIACRYPT 2019. https://eprint.iacr.org/2019/492

[BHK+19] D. J. Bernstein, A. Hulsing, S. Kolbl, R. Niederhagen, J. Rijneveld, P. Schwabe. The SPHINCS+ signature framework. CCS 2019. http://cr.yp.to/papers/spx-20190923.pdf

[BHRvV21] J. W. Bos, A. Hulsing, J. Renes, C. van Vredendaal. Rapidly verifiable XMSS signatures. TCHES 2021.

[DGPW12] A. Duc, J. Guo, T. Peyrin, L. Wei. Unaligned rebound attack: application to Keccak. FSE 2012.

[Din21] I. Dinur. Cryptanalytic applications of the polynomial method for solving multivariate equation systems over GF(2). EUROCRYPT 2021.

[DMPSS15] I. Dinur, P. Morawiecki, J. Pieprzyk, M. Srebrny, M. Straus. Cube attacks and cube-attack-like cryptanalysis on the round-reduced Keccak sponge function. EUROCRYPT 2015.

[GHHM21] A. B. Grilo, K. Hovelmanns, A. Hulsing, C. Majenz. Tight adaptive reprogramming in the QROM. ASIACRYPT 2021. https://arxiv.org/abs/2010.15103

[GLLLQS20] J. Guo, G. Liao, G. Liu, M. Liu, K. Qiao, L. Song. Practical collision attacks against round-reduced SHA-3. J. Cryptology 33(1), 2020. https://eprint.iacr.org/2019/147

[GLS16] J. Guo, M. Liu, L. Song. Linear structures: applications to cryptanalysis of round-reduced Keccak. ASIACRYPT 2016.

[GLST22] J. Guo, G. Liu, L. Song, Y. Tu. Exploring SAT for cryptanalysis: (quantum) collision attacks against 6-round SHA-3. ASIACRYPT 2022. https://eprint.iacr.org/2022/184

[GPT15] P. Gazi, K. Pietrzak, S. Tessaro. The exact PRF security of truncation: tight bounds for keyed sponges and truncated CBC. CRYPTO 2015.

[HK22] A. Hulsing, M. Kudinov. Recovering the tight security proof of SPHINCS+. ASIACRYPT 2022. https://eprint.iacr.org/2022/346

[HKRY23] A. Hulsing, M. Kudinov, E. Ronen, E. Yogev. SPHINCS+C: compressing SPHINCS+ with (almost) no cost. IEEE S&P 2023. https://eprint.iacr.org/2022/778

[HLY21] L. He, X. Lin, H. Yu. Improved preimage attacks on 4-round Keccak-224/256. ToSC 2021(1). https://doi.org/10.46586/tosc.v2021.i1.217-238

[Hos25] A. Hosoyamada. Post-quantum security of keyed sponge-based constructions through a modular approach. ASIACRYPT 2025.

[HWXWZ17] S. Huang, X. Wang, G. Xu, M. Wang, J. Zhao. Conditional cube attack on reduced-round Keccak sponge function. EUROCRYPT 2017.

[KKF20] M. Kudinov, E. Kiktenko, A. Fedorov. Security analysis of the W-OTS+ signature scheme: updating security bounds. arXiv 2002.07419, 2020 (the flaw addressed by HK22). https://arxiv.org/abs/2002.07419

[LCW19] F. Liu, Z. Cao, G. Wang. Finding ordinary cube variables for Keccak-MAC with greedy algorithm. IWSEC 2019. https://eprint.iacr.org/2018/799

[LDBJWM19] Z. Li, X. Dong, W. Bi, K. Jia, X. Wang, W. Meier. New conditional cube attack on Keccak keyed modes. ToSC 2019(2). https://eprint.iacr.org/2019/392

[LHY23] X. Lin, L. He, H. Yu. Practical preimage attacks on 3-round Keccak-256 and 4-round Keccak[r=640, c=160]. https://eprint.iacr.org/2023/101

[LS19] T. Li, Y. Sun. Preimage attacks on round-reduced Keccak-224/256 via an allocating approach. EUROCRYPT 2019.

[MRV15] B. Mennink, R. Reyhanitabar, D. Vizar. Security of full-state keyed sponge and duplex: applications to authenticated encryption. ASIACRYPT 2015.

[PKC22] R. Perlner, J. Kelsey, D. Cooper. Breaking category five SPHINCS+ with SHA-256. PQCrypto 2022.

[SGSL18] L. Song, J. Guo, D. Shi, S. Ling. New MILP modeling: improved conditional cube attacks on Keccak-based constructions. ASIACRYPT 2018. https://eprint.iacr.org/2017/1030

[WLGLW23] R. Wang, X. Li, J. Gao, H. Li, B. Wang. Quantum rotational cryptanalysis for preimage recovery of round-reduced Keccak. Quantum Inf. Comput. 23(3,4), 2023.

[KT] Keccak team, third-party cryptanalysis list (summaries of all results above, including the Yan et al. full-round zero-sum distinguisher). https://keccak.team/third_party.html

[ZHL24] Z. Zhang, C. Hou, M. Liu. Probabilistic linearization: internal differential collisions in up to 6 rounds of SHA-3. CRYPTO 2024. https://eprint.iacr.org/2024/1136

[ZHL25] Z. Zhang, C. Hou, M. Liu. Preimage attacks on up to 5 rounds of SHA-3 using internal differentials. EUROCRYPT 2025. https://eprint.iacr.org/2025/439
