# SM2 property games: justification for cryptographer review

Lean: `formal/quantum/Quantum/StdModel/Props/{Basic,Prf,Tcr,Cpre,EncTcr,Itsr}.lean`, umbrella `Quantum/StdModel/Props.lean`. Design: [stdmodel-design.md](stdmodel-design.md) (D1 to D6).

## Common frame (`Props/Basic.lean`)

- World: `Quantum.StdModel.OracleWorld` (SM0). The adversary has superposition access to the world's hash ports (`advSpec W.spec R`, ports `.hash p`) and classical access to the challenger (`.call q`, answered in `R.Range q`). At `tab = Keccak-f` (`keccakWorld`) the adversary's oracle is the oracle of the concrete function, which it could compute itself: the oracle only makes the statement uniform across the standard model, QROM and QRPM.
- Challenger (`Experiment W R Pub Out`): `setup` (classical, coins and hash calls), `pub` (adversary's input), `answer` (classical, stateless given the setup; fresh coins per query are allowed), `judge` (sees the setup, the ordered classical transcript and the adversary's output). The game (`Experiment.game`) runs the adversary once, hash ports forwarded, classical ports substituted (`answerSub`), so it is the straight-line shape of the reductions. `succAt tab A = W.probAt tab (game A)`.
- Adversary restrictions (distinct tweaks, phase order, disjoint evaluation tweaks) are checked by `judge` on the classical transcript: a transcript that breaks them loses. Equivalent to a challenger that refuses such queries (an adversary can always check its own classical transcript).
- Two-phase games: `P` is given by a classical `reveal` port; queries before the first reveal are phase 1 (`phaseTwo` = the rest). An adversary that calls `reveal` first has `P` public.
- `TwColl Par Tw Fn Msg Out`: `Th_l(P, T, M) = trunc (H (layout l P T M))`, `H` the world's Keccak-256 (`W.hash`). Layouts and truncations are parameters; SM1 (`Formats.lean`) supplies the concrete ones.
- Randomness: uniform samples via `$ᵗ` lifted into the world's coins (`sample`).
- Decisions: classical (`holds p = decide p` under `Classical.propDecidable`).

## D1 KIM-PRF and D2 PRF_msg (`Props/Prf.lean`)

- `prfReal W F`: uniform key `K`, query `x` answered `F K x`. `prfIdeal W post`: uniform function `f : Dom -> U` sampled up front, query `x` answered `post x (f x)` (`post` = the per-format truncation, so the ideal outputs are uniform of the right length per format; identity for a plain random function). `prfAdv W F post tab A = Pr[1 | real] - Pr[1 | ideal]` in ℝ (signed, averages linearly over tables).
- Instances: `kimFn fmt keyBytes trunc` = `trunc x (H (a ‖ K ‖ b))` over a finite format type with per-format truncation (D1: X3 chain starts and S2 SK.prf use all 256 bits; X2 P, X4 R_0, S1 PK.seed, S3 use 16 bytes); `derivedKimFn pre seedBytes keyBytes fmt trunc` = `F_{H(pre ‖ S0)}` with uniform `S0` (leanXMSS composite; the derived key is never output); `prefixFn` = `trunc (H (K ‖ b))` (D2). Named advantages `kimPrfAdv`, `derivedKimPrfAdv`, `prfMsgAdv` compare against the same truncations of a uniform 256-bit function.
- Published notion: post-quantum PRF with classical queries (Zhandry FOCS 2012 "standard security"); keyed-sponge PRF results [BDPV11, ADMV15, GPT15, MRV15, Hos25] for the prefix-keyed case.
- Differences: (1) relativized: the adversary has quantum access to the hash the PRF is built from; (2) KIM: the key follows a public prefix `a` (P ‖ ADRS, or "leanSPHINCS"), not covered verbatim by the keyed-sponge theorems, though for one-block inputs both key and prefix lie in the first rate block [INFERENCE]; (3) the domain is a finite format set; repeated queries are answered consistently in both worlds.
- Review points: is a single assumption on the composite `F'_{S0}` (leanXMSS) acceptable, rather than PRF of `H("leanXMSS" ‖ ·)` plus KIM-PRF under a uniform 256-bit key? The latter is a two-hop variant if preferred.

## D3 SM-TCR-C (`Props/Tcr.lean`)

- Ports: `target l T M` of the target collection `C` (answered `Th_l(P,T,M)`), `eval l T M` of a separate evaluation collection `D` (after review F1: `D` holds every function sharing `P`, including the chain step / FORS-leaf F, so B4 and B6 can compute the honest structure at hidden `P`; this is HKRY23's Thλ), `reveal` (P). `P` uniform, hidden until revealed. Win `(l, T, M')`: a target `(l, T, M)` with `⟨l, T, M⟩ ≠ ⟨l, T, M'⟩` and equal digest. Rules (`TcrValid`): target tweaks pairwise distinct across the whole collection; no target after the first reveal; no evaluation at a target tweak. Instance obligation `TwColl.TweakSeparated D C` (F2c).
- Published notion: SM-DT-TCR [BHK+19 Def. 2] for a collection (SM-DT-TCR-C [BDHMS24]), with the HKRY23 §5.1 extra oracle at non-target tweaks.
- Differences: (1) quantum hash access; (2) the evaluation oracle is available in both phases (after the reveal it adds nothing); (3) tweak distinctness is over tweaks only, not (function, tweak): stronger restriction on the adversary, satisfied by the reductions because addresses separate roles.
- Review point: evaluation tweak disjointness is checked over the whole transcript, including evaluations made before the target at that tweak is submitted.

## D4 CPRE (`Props/Cpre.lean`)

- `Chains Par Tw J Val`: step `Th(P, T, x)`, lengths `len j`, step tweaks `tweak j μ`, per-chain flag `adaptive j`. `DistinctTweaks` is stated separately (the game does not need it).
- Setup: uniform `P` and uniform starts `C_{j,0}`. Ports: `value j μ` answered `C_{j, min μ (len j)}` (an opening if `μ < len j`, the end otherwise), `eval l T M` of a collection, `reveal`.
- Rules (`CpreValid`): no evaluation at a chain step tweak; every opening of a selective chain (`adaptive j = false`) before the first reveal. Openings may repeat; the lowest counts (it determines all values above).
- Win `(j, μ', z)`: `μ' < len j`, walking `z` from position `μ'` reaches `C_{j, len j}`, and `z ≠ C_{j,μ'}` or chain `j` has no opening at or below `μ'`.
- One game covers both schemes: leanXMSS uses all chains adaptive (the adversary may reveal first, so `P` is effectively public); leanSPHINCS uses WOTS chains selective and FORS leaves (length 1) adaptive in one instance, as B5 needs.
- Published notions: length 1, adaptive = SM-DT-OpenPRE [BDHMS24] / T-openPRE [BH19 Thm. 38] extended by second preimages of opened targets; WOTS selective = the event HK22's WOTS-TW analysis bounds by SM-UD + SM-PRE + SM-TCR; length > 1 adaptive = new (design I2).
- Differences: (1) quantum hash access; (2) a selective opening's value is returned immediately, as in HK22's d-EU-naCMA (signatures answered in phase 1; review F4); only the chain ends available in phase 1 go beyond it, and an HK22-style reduction computes them by SM-TCR target queries at hidden P; (3) the chain ends are given on request (`value j (len j)`) rather than all at once: same information; (4) the evaluation oracle excludes all chain step tweaks (obligation F2c).
- Review point: whether the win condition `z ≠ C_{j,μ'} ∨ unopened` is the right SUF event (it counts a second preimage at an opened position, which strong unforgeability needs); confirmed by review.

## D5a EncTCR$ (`Props/EncTcr.lean`, `encTcrSalt`)

- `SaltEnc`: digest `Th(P, T, (M, ρ))`, `isCode`, `limit`, `shift R0 c` (= R0 + c mod 2^128 in the instance). `P` uniform and public (the adversary's input). Target `(T, M)`: fresh uniform `R0`, first `c < limit` with codeword digest, answer `some (ρ_c, D)` or `none`. Rule: target tweaks pairwise distinct. Win `(T, M', ρ')`: a target at `T` answered `some (ρ, D)` with `(M', ρ') ≠ (M, ρ)` and `Th(P, T, (M', ρ')) = D`.
- Published notion: cnM-eTCR [BHRvV21 §4] (uniform salt plus grinding counter per target), index = tweak; differences: salt and counter merged additively (ρ = R0 + c), pair inequality (SUF) instead of M' ≠ M, P uniform. BHRvV21 Thm 3's quantum bound is vacuous at 2^32 targets, t = 32, 128-bit digests (first term at least 8), so plausibility rests on the design's own SM6 bound and on cryptanalysis (review F3).
- Differences: quantum hash access; the `none` answer after `limit` failures is kept (no assumption that a counter exists); pair inequality (SUF).
- Review point: the adversary sees all trial salts implicitly (they are `R0 + c` for the answered `ρ`); this matches the signature, which reveals `ρ`.

## D5b EncTCR+C (`Props/EncTcr.lean`, `encTcrCtr`)

- `CtrEnc`: digest `Th(P, T, (M, c))`, `isCode`, `limit`. Ports: `target T M` answered with the least codeword counter `c < limit` and its digest, or `none`; `eval l T M` of a collection; `reveal`. Rules: distinct target tweaks, targets before the first reveal, no evaluation at a target tweak. Win `(T, M', c')`: `c' < limit`, a target at `T` answered `some (c, D)` with `(M', c') ≠ (M, c)` and digest `D`.
- Published notion: S-TCR(+C) [HKRY23 App. C].
- Differences: quantum hash access; SUF variant (pair inequality instead of `M' ≠ M`); `none` kept; extra evaluation oracle at non-target tweaks (needed by B4 to compute the hypertree in phase 1; HKRY23 §5.1 has it for SM-TCR).

## D6 ITSR (`Props/Itsr.lean`)

- `MsgMap`: hash inputs `inputs R M` (the MGF1 calls) and `cells` of the digests (FORS instance and one leaf per tree). Query `M`: fresh uniform `R`, answer `(R, G(R, M))`. Win `(R*, M*)`: not a queried pair and `G(R*, M*) ⊆ ⋃ G(R_i, M_i)`.
- Published notion: ITSR [BHK+19 Def. 18].
- Differences: quantum hash access; the public-key prefix is part of the message type (the adversary may vary it; pooled coverage across prefixes only helps the adversary, so the notion is at least as strong as one with a fixed prefix).

## Instance obligations (review F2; `Props/Basic.lean` docstring)

- (a) `TwColl.LengthLe C Qrom.maxLen`, `KimLengthLe fmt keyBytes Qrom.maxLen`, and the same for ITSR inputs: inputs over 1088 bytes all hash to 0 in `romWorld`.
- (b) `KimFmtInjective fmt trunc`: `x ↦ (fmt x, trunc x)` injective.
- (c) `TwColl.TweakSeparated D C`: an evaluation input with the bytes of a challenge input has the same tweak (from DIST of the slot inputs).
