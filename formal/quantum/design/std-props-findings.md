# SM2 property games: cryptographer review findings

Scope: `formal/quantum/Quantum/StdModel/Props/{Basic,Prf,Tcr,Cpre,EncTcr,Itsr}.lean`, umbrella `Props.lean`, over `World.lean`. Checked against Zhandry FOCS 2012 (standard PRF security, classical queries); BHK+19 Defs 2, 18, 25 (re-read from cr.yp.to/papers/spx-20190923.pdf); HKRY23 Def C.1 S-TCR(Prop), §5.1 Thλ, App. D d-EU-naCMA, Def F.1 to F.3 (re-read from the NIST PQC 2022 copy); BHRvV21 nM-eTCR (eq. 2, App. B) and cnM-eTCR (§4, Thms 2 and 3) (re-read from joostrenes.nl/publications/xmss.pdf). HK22 itself could not be fetched (Cloudflare challenge); its notions were checked through HKRY23 App. F, which restates them. Lean was read, not built.

## Verdict

Every game encodes its notion correctly. I found no off-by-one in phases (`phaseTwo` keeps the first reveal and everything after it), in tweak distinctness, in the opening rules (an end query `value j μ` with `μ ≥ len j` never counts as an opening, because `ν ≤ μ' < len j`), in the win conditions or in the truncations. None of the four declared differences you asked about breaks soundness. No property needs collision resistance of a 128-bit output.

The only finding that affects the reduction is F1: the SM-TCR-C collection named in the design is not enough for B4 or B6. F2 to F4 are obligations that the instances must meet, and corrections to the documentation or citations. Nothing is P0 or P1.

## Findings

### F1 (P2): the SM-TCR-C collection must also contain the chain/FORS-leaf hash F, or B4 and B6 cannot be built
- Where: `Props/Tcr.lean:104-116` (`smTcr`: the `eval` port answers `C.eval W l P t m` for the *same* collection `C` that holds the targets). The design (D3; Theorem 1 "Succ_sm-tcr-c({T_v, H}; B4)"; Theorem 2 "Succ_sm-tcr-c({H, T_v, T_k}; B6)") and std-props-review.md D3 name only the target functions.
- Evidence: `P` is hidden until the first `reveal`, and `TcrValid` forbids targets after it. So B4 and B6 must submit every leaf target `T_v(P, A_leaf, ends)` before the reveal. The chain ends are `Th(P, A_chain, ·)` iterated from the uniform starts, so the only way to get them before the reveal is the `eval` port. In leanSPHINCS, F (64 bytes: PK.seed‖ADRS‖x) has no layout in {H (80 bytes), T_v (1072), T_k (432)}. With `Fn = {H, T_v, T_k}`, B6 cannot compute any WOTS leaf or FORS leaf in phase 1, so it cannot place the T_v, T_k or node targets. leanXMSS has the same problem unless H's layout is the untyped `P‖T‖M` over every address. With the typed slots of `Formats.lean` (`.node l λ j` against `.chain l e μ i`) it is not.
- Fix: state X-TCR and S-TCR over the collection {chain step / F, T_v, H (, T_k)}, with no targets on F. This is HKRY23's Thλ, which is the whole family. The generic bound does not change, because a function with no target adds no event. Equivalently, give `smTcr` a separate evaluation collection, as `cpre` and `encTcrCtr` already have. Then the design's lists can stay as they are and the eval collection is spelled out.

### F2 (P3): instance obligations the generic games do not state; violating one makes a game trivially winnable
- (a) QROM world, `World.lean:166` (`hashOf H l := (encodeInput l).elim 0 H`; `Qrom/Model.lean` `maxLen = 1088`). Any input longer than 1088 bytes hashes to 0. If an instance's `Msg` or `layout` can exceed 1088 bytes, these games become trivially winnable in `romWorld`:
  - SM-TCR-C and EncTCR: submit a long target, then forge with another long message; both digests are `trunc 0`.
  - ITSR: query one long `M`, then output a different long `M*`; they select the same cells.
  
  In that case the QROM corollary of the property is false. The intended instances are fixed-length (T_v of leanSPHINCS is the longest, at 1072 bytes), so there is no impact today. Fix: give SM1 a lemma that every layout used in a property is at most `maxLen` bytes, or use fixed-size `Msg` types only.
- (b) `Props/Prf.lean:72-75` (`kimFn`). If two domain points `x ≠ x'` have `fmt x = fmt x'` and `trunc x = trunc x'`, the real outputs are equal but the ideal outputs are independent: a distinguisher with advantage about 1. Two formats with the same bytes and *different* truncations are harmless, for example the H_0 and H_1 halves of one X3 call. Fix: SM1 must prove that `x ↦ (fmt x, trunc x)` is injective on the format type. `xmss_slotInput_inj` and `sphincs_slotInput_inj` give this for typed slots. It fails if `Dom` is a generic (prefix, address) pair: X3 with `P' = 0^128` and an untyped address could reproduce X2's bytes.
- (c) The eval-port restrictions compare tweak *values*, not bytes: `TcrValid`, `CpreValid` and `EncCtrValid` (`Tcr.lean:96-99`, `Cpre.lean:123-127`, `EncTcr.lean:177-180`). They mean "no oracle access to a challenge function at hidden P" only if no function of the collection maps a different tweak to the bytes of a challenge input. DIST of the slot inputs gives this; it must be stated in the instance.

### F3 (P3): EncTCR$ cites the wrong published notion; the published generic bound is vacuous at these parameters
- Where: `Props/EncTcr.lean:15-20` and std-props-review.md D5a cite nM-eTCR [BHRvV21].
- Evidence: nM-eTCR (BHRvV21 App. B, eq. 2) has no grinding. The grinding notion in that paper is cnM-eTCR (§4): Box_cost returns a uniform R_j and a counter `ctr_j = select_cost(R_j, j, id, M_j)`. EncTCR$ is cnM-eTCR with the salt and counter merged additively (ρ = R_0 + c). It is also the pair-inequality (SUF) variant, where cnM-eTCR requires `M' ≠ M_i`, and P is uniform rather than chosen by the adversary.
  - BHRvV21 Thm 3's quantum bound is 8(2q + p·2^t)^2·2^-m + 8(2q+1)^2·p·2^-k.
  - At p = 2^32 targets, t = 32 and m = 128, the first term is at least 8·(2^64)^2/2^128 = 8.
  - With k = 128, the second term is about q^2/2^91.
  - So the published bound is vacuous, exactly like GHHM21's.
- Fix: cite cnM-eTCR as the base notion and list the merged salt/counter as a difference. State that EncTCR$'s generic plausibility rests only on the design's own SM6 bound and on cryptanalysis. As a definition the game is sound: with distinct tweaks and a fresh uniform salt drawn after M is chosen, the best generic attack is a second preimage on a 128-bit digest per tweak.

### F4 (P3): the selective-opening "difference" in CPRE matches HK22; it is not a strengthening
- Where: `Props/Cpre.lean:31-33`, and std-props-review.md D4 difference (2) and its first review point.
- Evidence: in the d-EU-naCMA experiment that HK22 introduces and HKRY23 App. D restates, A1 has the signing oracle and gets each signature at once, in phase 1, before it receives Seed in phase 2. Answering a selective opening at once is therefore the HK22 shape. Weakening it to commit-then-learn is unnecessary, and the HK22 bridge (SM9) needs no change for it. The one real extra power is that the chain ends (`value j (len j)`) are available in phase 1. An HK22-style reduction can supply them: it computes the values above an opening with SM-TCR target queries at hidden P.
- Fix: reword the comment ("as in HK22's d-EU-naCMA, where signatures are answered in phase 1; only the early chain ends go beyond it") and close review point 1.

## The four declared differences (question 2)

| Difference | Sound? | Why |
|---|---|---|
| Selective openings answered at once | yes | Same as HK22 d-EU-naCMA (F4). B5 can open all 2^32.01 WOTS chains before the reveal, because every leanSPHINCS WOTS message is honest. It gets the codeword positions from encodings evaluated through the CPRE eval port (ADRS_enc is not a step tweak), the FORS keys from `value j 1` ends and node evals, and then reveals. |
| Pair inequality (SUF) | yes | EncTCR$ and EncTCR+C: a forgery that changes only ρ, or only c, while keeping digest D is a distinct signature, so it must be a win. Generically this is still a second preimage on a 128-bit digest. `c' < limit` correctly blocks the trivial counter `c + 2^32`, which has the same BE32 encoding. TCR keeps message inequality at a fixed (function, tweak); that is enough because targets are honest. In CPRE, `z ≠ C_{j,μ'}` at or above the opening is what SUF needs. Same codeword implies same D in both schemes (64 digits × 2 bits = 128 bits), so no case is missed. |
| Per-format truncation in the PRF ideal side | yes | Truncating a uniform 256-bit value gives a uniform result. Distinct formats get independent values, and repeated queries are answered consistently. The only failure mode is a duplicate (bytes, truncation) pair: F2(b). |
| All chains adaptive for leanXMSS | yes, and necessary | P is in the public key and the bottom codewords depend on adversary messages chosen after it. With `adaptive = true` the second conjunct of `CpreValid` is vacuous, B3 reveals first, and the game is SM-DT-OpenPRE for L = 3 with second preimages. |

Also confirmed:
- The composite KIM-PRF assumption on `F'_{S0}` is implied by the two-hop form (PRF of `H("leanXMSS"‖·)` for one query plus KIM-PRF under a uniform S). It is therefore the weaker, preferable assumption.
- Pooling ITSR coverage across prefixes only adds power to the adversary, and the generic bound is unchanged because cells carry no prefix.
- The TCR eval-tweak exclusion over the whole transcript matches HKRY23 §5.1.

## Plausibility at the stated sizes (question 3)

No property is false for a random function. Each is at worst a single-target second-preimage or preimage per distinct tweak, or ITSR coverage.
- **KIM-PRF and PRF_msg:** 256-bit keys, at most 2^40.6 classical queries, one-block inputs.
- **SM-TCR-C and EncTCR+C:** P is hidden while targets are chosen, so they need no CR. Published QROM bounds: 8(2q+1)^2/2^128 and 32(q+½)^2/2^128 + 16q^2/2^128.
- **EncTCR$:** P is public and M is chosen, but the salt is drawn afterwards. The published bound is vacuous (F3), so plausibility rests on the design's own SM6 bound and on cryptanalysis.
- **CPRE:** distinct tweaks per (chain, step) rule out multi-target gains. The spec's tightness attack (2^127.2) is exactly a CPRE preimage plus the cost of finding a nearby codeword.
- **ITSR:** I recomputed X with the design's formula at q_s = 1,182,000,000 and got 2^-127.44, matching the design.
