# formal/quantum: leanXMSS and leanSPHINCS against quantum adversaries

A Lean project on VCVio's quantum oracle programs (`VCVio.Quantum`, in the VCVio pin every project uses). It requires `Statement` for the schemes' definitions. The theorems below are pinned to Lean's three axioms in `Quantum.lean`, `../check-all.sh` (`quantum`) and `.github/workflows/lean.yml`. The design notes the docstrings cite ("design, section N", games `G0` to `G4`, slices, properties `D1` to `D6`) are in [design/](design/README.md), with an index saying which note each part of `Quantum/` follows.

This text is the overview of PR #760 and the summary comment on it, kept here so it versions with the code.

## Proved (all axioms Lean's three, pinned in `Quantum.lean`, `check-all.sh quantum`, CI)

- **The model** (`Quantum.Model`): the quantum random-permutation model (QRPM), `φ` and `φ⁻¹` called on superpositions, `φ` uniform, as a VCVio sampled oracle.
- **Quantum collision and preimage resistance of the sponge in the QRPM**, explicit constants (`Quantum.Sponge.Assembly.Collision`), following Alagic, Carolan, Majenz, Tokat, [ePrint 2025/731](https://eprint.iacr.org/2025/731) §5-6:
  - `qrpm_sponge_collision_le`: `q` superposition calls, messages of `≤ l` blocks, output map with fibers `≤ F`: Pr ≤ Pr[π not good] + 6T²·rate(T, G, F) + 2(2l/|X| + 4l/|Z|), T = 6q + 6l.
  - `qrpm_sponge_preimage_le`: likewise, T = 6q + 3l.
  - At Keccak-256's sizes (rate 2^1088, capacity 2^512, 256-bit output): collision ≤ 2^-777 + 2^-64 + (read terms) for 6q + 6l ≤ 2^63; preimage ≤ 2^-777 + 2^-125 + … for 6q + 3l ≤ 2^64.

| Module | Content |
|---|---|
| `Decomposition` | φ = ω_h ∘ σ_k' ∘ π ∘ σ_k with uniform keys and π is uniform |
| `Sponge/Database`, `Combinatorics` | tails, intermediate pairs, good databases; Lemmas 5.12-5.18 with explicit counts, including the new-pair collisions the paper's counts omit |
| `Sponge/PermTail` | a uniform π is good except with explicit probability (union bounds; Appendix B) |
| `Sponge/Outputs`, `Bound` | collision/preimage predicates over a general output map; per-port flip counts |
| `Sponge/Simulate` | Lemma 6.2: a QRPM adversary is a program over h, k, k' given π (6 queries per call), equal runs |
| `Sponge/Oracle` | the three-function compressed oracle, exactly the real experiment; event bound 6T²ε |
| `Sponge/Reads` | classical reads agree with the measured compressed database up to 2(l_h/|X| + (l_k + l_k')/|Z|) |
| `Sponge/Keccak` | the bounds at Keccak-256's sizes |

## The signature schemes directly in the QRPM

- **leanXMSS directly in the QRPM**. Committed, each building with Lean's three axioms:
  - the quantum SUF-CMA game over the statement's scheme (`Xmss.Game`), equal to the statement's classical game on classical adversaries (`Xmss.winProb_classicalAdversary`; `Quantum.Classical`: the QRPM on classical programs is the lazily sampled RPM);
  - the statement's Keccak-256 as the sponge, digests, slots (`Xmss.Keccak`); honest data as sponge reads (`Xmss.HonestTable`); the game as a read program (`Xmss.GameReads`); the honest table's law down to runtime 1 (`Xmss.TableLaw`);
  - a winning forgery puts the database in the target event, both layers (`Xmss.Classify`); the bad set, its fresh bounds and flip counts (`Xmss.Events`), as event-bound costs (`Xmss.FlipCost`);
  - the hardwired compressed oracle with classical read/program ports and its event bound for interleaved classical steps (`Sponge.Oracle.Hardwired`);
  - the hidden-cell hybrid (`Xmss.Hybrid.Kraus`), averaged over tables (`Hybrid.Seed`), the master seed's view lemma (`Hybrid.View`, `Hybrid.Seed`), and hidden-cell masses under adaptive disclosure (`Hybrid.Disclose`) with the lazy-sampling hypothesis proved for runtime 2 (`Hybrid.ViewBy`).
  - seed and coin hiding: coins answer randomizer-base reads (`Hybrid.Coins`, `Hybrid.CoinsHiding`), few seeds share a coin path's cells (`Hybrid.CoinPath`), the scheme seed hidden with parameter and chain starts public (`Hybrid.SchemeSplit`); the encoding-event cost (`Xmss.EncCost`, with the 1/ρ_c factor the design missed);
  - the assembly: the table as hardwired cells (`Assembly.TableComp`), runtime 1 as the hardwired read runtime (`Assembly.Runtime1`), cell and call caps (`Assembly.Costs`), the challenger as a template program over public data (`Assembly.Template`), record ports at zero cost in the hybrids, masses and event bound (`Assembly.RecordPorts`);
  - `Assembly.Security`: `leanXmss_qrpm_security : QuantumStronglyUnforgeable keccakStateEquiv qrpmBound`, **unconditional**, axioms pinned (`propext`, `Classical.choice`, `Quot.sound`). A run that reuses a leaf loses, so the adversary is first normalized to refuse its own reused requests (`Xmss.NoReuse`); then one chain: runtime 1 with the full honest table (`Assembly.FullTable`, `Assembly.CoversFull`), the template game against the read program (`Assembly.GameT`, `Assembly.RecordDrop`), a graded hybrid with the bad fraction charged once (`Hybrid.Graded`, `Hybrid.GradedMasked`) over the composed reparametrization (`Assembly.ReparamR0`, `Hybrid.R0Stage`, `Hybrid.SeedStage`, `Hybrid.Mismatch`), the event bound with verification reads graded like sponge calls (`Sponge.Oracle.Hardwired.ReadCost`, `Assembly.EventSqrt`), the end reads (`Assembly.WinDecomp`, `Assembly.PrefixFacts`, `Assembly.TrialHit`, `Sponge.Oracle.Hardwired.DecUniform`), the trial reads (`Assembly.TrialSource`, `Assembly.HTrial`) and the classical costs (`Assembly.CostLift`, `Assembly.CostRun`, `Assembly.CostJoint`, `Assembly.EncPotential`, `Assembly.EncPorts`, `Assembly.ProgSafe`, `Assembly.KeyLazy`, `Assembly.KeysReparam`, `Assembly.RecJ`), refined so a recorded read cell is charged only where its value flips the event (`Assembly.CostRefined`, `Assembly.EncRefined`, `Assembly.HwHeads`, `Assembly.CwRec`, `Assembly.CwRev`, `Assembly.RecBadMass`, `Sponge.Oracle.Hardwired.Persistence`, `Assembly.CwReFail`, `Assembly.RecOffDecHit`, `Assembly.NoReuse`). Its value is Lean-checked and pinned: `qrpmBound_le` gives qrpmBound q ≤ ((28q + 21·2^14·√q + 75·2^30)/2^64)² for q ≤ 2^64, so ≤ 2^-54 for q ≤ 2^30 (`qrpmBound_two_pow_30_le`) and ≤ 2^-18 for q ≤ 2^50 (`qrpmBound_two_pow_50_le`): about q²·2^-118.4 for large q (~59 quantum bits), and a floor near 2^-55.5 for small q from a crude bound on the trials' recorded mass in the hybrid, which can be sharpened.
- **leanSPHINCS directly in the QRPM**: `Sphincs.Assembly.Security`: `leanSphincs_qrpm_security : LeanSphincsQrpmSecurity sphincsQrpmBound` (the statement's leanSPHINCS over a uniform Keccak-f permutation, `q` permutation calls, `signatureLimit` signing requests), **unconditional**, axioms pinned. Closed form (`Sphincs.Assembly.BoundValue`): for `q ≤ 2^64`, `sphincsQrpmBound q ≤ ((4611 q + 2^11 √q + 2^36)/2^64)²`; at most 2^-43 for `q ≤ 2^30` (`sphincsQrpmBound_two_pow_30_le`) and 2^-23 for `q ≤ 2^40` (`sphincsQrpmBound_two_pow_40_le`), about q²/2^103.7 for large `q` (FORS coverage dominant), so about 52 quantum bits. The chain mirrors leanXMSS's: runtime 1 with the full honest table, a masked graded hybrid against runtime 2 over the composed reparametrization (scheme seed, SK.seed, randomizer and digest stages; `Sphincs.Assembly.ReparamFull`, bad fraction 2^-197), the table average moved to template data by a win-level mismatch (`Sphincs.Hybrid.Masked`), the sponge and read masses with the H_msg cells sourced at the randomizers (`Sphincs.Assembly.Masses`, `HmsgCoversMass`), the first-meeting record masses with collisions charging both messages (`Sphincs.Assembly.ChgRevAvg`), and the event side (`Sphincs.Assembly.EventSide`, `GoodES`: coverage, codeword re-fail 2^-157, H_msg conflicts).
## Comparison routes

- **QROM** (`Quantum.Qrom`, Keccak-256 as one random function on inputs of at most 1088 bytes), **both schemes proved**, axioms pinned:
  - `Quantum.Qrom.Xmss.leanXmss_qrom_security : QuantumStronglyUnforgeable xmssRom lifetime xmssQromBound`, `xmssQromBound_le`: ((4.45q + 0.523·2^17·√q + 0.709·2^33)/2^64)² for q ≤ 2^64.
  - `Quantum.Qrom.Sphincs.leanSphincs_qrom_security : QuantumStronglyUnforgeable sphincsRom signatureLimit sphincsQromBound`, `sphincsQromBound_le`: ((5.86q + 257.3·√q + 1.818·2^32)/2^64)² for q ≤ 2^64. The two `H_msg` calls of a message are one random-oracle cell (`Qrom.Regroup`), which makes FORS coverage a one-cell event at the certified price and removes the direct route's 2^16 loss.
  - The model's classical sanity theorem `Qrom.SufCma.winProb_classicalAdversary` (a classical adversary wins the statement's game against a lazily sampled random oracle) is pinned too. Route: QROM programs on the sponge framework's `h` port (`Qrom.Embed`), runtime 1 with the honest table, the hidden-value hybrid against runtime 2, and runtime 2's event bound with its read costs.

| q | leanXMSS QRPM | leanXMSS QROM | leanSPHINCS QRPM | leanSPHINCS QROM |
|---|---|---|---|---|
| 2^30 | ≤ 2^-54 | ≤ 2^-60 | ≤ 2^-43 | ≤ 2^-60 |
| 2^40 | | ≤ 2^-43 | ≤ 2^-23 | ≤ 2^-42 |
| 2^50 | ≤ 2^-18 | ≤ 2^-23 | | ≤ 2^-22 |
| large q | ≈ q²/2^118.4 | ≈ q²/2^123.7 | ≈ q²/2^103.7 | ≈ q²/2^122.9 |

All entries are proved corollaries except the large-q rows (leading terms of the proved closed forms). `q` counts permutation calls in the QRPM and hash calls in the QROM; a QRPM adversary with `q` permutation calls computes at most `q` hashes. The QROM treats Keccak-256 as ideal; the QRPM proofs assume only an ideal permutation, which is what Keccak's design targets.
- **Indifferentiability** (ePrint 2025/731 Thm 7.22): the parts independent of the commutator lemmas are in (`Sponge.Indifferentiability`: paths, a tail selection total on bad databases, Lemma 5.5's transform and circuits, Keccak padding). A numerical simulation of the paper's definitions shows that Lemma 7.6 is false (the commutator approaches √2 on good states) and that Theorem 7.10's proof does not hold, although its statement is not refuted (the counterexample distinguisher's advantage decays with N). Lemma 3.12 also charges the challenger's own Keccak calls (up to 2^65 for leanXMSS) to the distinguisher. A candidate repair (an ideal-to-real map W) commutes exactly with `k`, `k'` and the construction port but is not an isometry, and its `h`-port bound fails as an operator bound. On reachable states the bounds hold for the counterexample configurations (Gram excess ≤ 16n⁴/N, via Markov's inequality on polynomial derivatives), and an exhaustive search of small adversaries found no violation, but the general reachable-state lemma is unproved; the route is paused there. If it held, the composed bounds would gain leanSPHINCS 3.6 to 7.6 bits over the direct QRPM bound and change leanXMSS by -3.5 to +0.6 bits.

## Toward NIST's model

NIST's post-quantum categories count quantum gates under a depth limit (MAXDEPTH), across many keys, against the concrete hash function. Status per gap (all proved items pinned, Lean's three axioms):

- **Gate counts** (`Quantum.Cost`): a gate-set interpretation of quantum programs and `GateSecure` corollaries of all four theorems (`leanXmss_qrom_gates`, `leanSphincs_qrom_gates`, `leanXmss_qrpm_gates`, `leanSphincs_qrpm_gates`, and `_closed` forms), with `q = G/G_K` for `G` gates and `G_K` gates per Keccak call.
- **Depth, both schemes proved in the QROM.** `q` hash calls in `d` rounds of parallel calls; the sequential `q²` becomes `q·min(d,q)`.
  - leanXMSS: `Quantum.Qrom.Xmss.leanXmss_qrom_depth_security`; `xmssQromDepthBound_le` for `q ≤ 2^100`: ((4.45√(q·min(d,q)) + 0.7072·2^-35·q + 0.523·2^17·√q + 0.709·2^33)/2^64)²; ≤ 2^-19 at `q ≤ 2^64, d ≤ 2^40`, ≤ 2^-13 at `q ≤ 2^80, d ≤ 2^28` (the sequential bound exceeds 1 from `q = 2^62`).
  - leanSPHINCS: `Quantum.Qrom.Sphincs.leanSphincs_qrom_depth_security`; `sphincsQromDepthBound_le` for every `q`: ((5.86√(q·min(d,q)) + 2^-55·q + 257.3√q + 1.818·2^32)/2^64)²; ≤ 2^-18 at `q ≤ 2^64, d ≤ 2^40`, ≤ 2^-14 at `q ≤ 2^80, d ≤ 2^28`. Its challenger answers `H` by isometry, `h`, adjoint, so a serialized round interleaves them; `roundsCommute` shows interleaved and batched rounds run alike.
  - Ingredients: the parallel games (`SufCma.GamePar`), serialization (`Par.Subst`), the per-round commutator √(6wε) (`Sponge.Oracle.Parallel`), the event bound and hybrid per round (`Sponge.Oracle.Hardwired.EventPar`, `Xmss.Hybrid.GradedPar`).
  - QRPM, **both schemes proved** (Keccak-f an ideal permutation, `q` permutation calls in `d` rounds). The lockstep simulation (`Par.Lockstep`, `Par.LockstepRounds`) turns a round of `w` permutation calls into 2 rounds of `h` and 8 rounds of `k`, `k'` calls (the hardwired `k` cells carry the digest too, so `k`, `k'` calls must be in rounds). The ranges stop where the recorded program-jump term, growing like q^1.75, reaches 1; a sharper estimate would extend them.
    - leanXMSS: `Quantum.Xmss.Assembly.leanXmss_qrpm_depth_security`; `qrpmDepthBound_le` for `q ≤ 2^84`: ((20.4√(q·min(d,q)) + 11·2^-28·q + 21·2^14·√q + 75·2^30)/2^64)²; ≤ 2^-15 at `q ≤ 2^64, d ≤ 2^40`, ≤ 2^-9 at `q ≤ 2^80, d ≤ 2^28`. 20.4 = 4.90 (event, `h` rounds) + 15.49 (hybrid over all 10 rounds).
    - leanSPHINCS: `Quantum.Sphincs.Assembly.leanSphincs_qrpm_depth_security`; `sphincsQrpmDepthBound_le` for `q ≤ 2^88`: ((1566√(q·min(d,q)) + 2^-25·q + 641√q + 57·2^30)/2^64)²; ≤ 1/6 at `q ≤ 2^64, d ≤ 2^40`. 1566 = 4.9 (`h` rounds) + 1522 (the FORS coverage Half event on `h` cells, the direct QRPM route's 2^16 loss) + 39 (hybrid).
- **NIST category 1 in the QROM** (`Quantum.Cost.Parallel{,Sphincs}`, `Quantum.Cost.Nist{,Sphincs}`): `GateDepthSecure` (G gates, depth MD, Keccak query circuits of `G_K` gates and depth `D_K`). For MAXDEPTH in [2^40, 2^96] and `G·MD ≤ 2^157` (AES-128's 2022 curve, AES success `G·MD/2^157`), success is at most:

  | Keccak-f query circuit | leanXMSS | leanSPHINCS |
  |---|---|---|
  | low depth (Song, Jang, Seo 2023) | 4.14·G·MD/2^157 + 2^-28: **not** category 1 (2^2.05 above AES) | 1.79·G·MD/2^157 + 2^-29: **not** category 1 (2^0.84 above AES) |
  | in place (Amy et al. 2016) | 0.072·G·MD/2^157 + 2^-32: **category 1** | 0.0122·G·MD/2^157 + 2^-32: **category 1** |
  | in place, 2016 curve 2^170/MD | 590·G·MD/2^170: not category 1 | 100·G·MD/2^170: not category 1 |

  (`leanXmss_qrom_cat1_{lowDepth,inPlace,inPlace_2016}`, `leanSphincs_qrom_cat1_*`.) No construction with 128-bit digests meets the 2016 curve, ideal Grover search included.

  In the QRPM (`Quantum.Cost.{ParallelQrpm,NistQrpm,ParallelQrpmSphincs,NistQrpmSphincs}`, Keccak-f query circuits), additionally assuming the closed forms' ranges `G/G_K ≤ 2^84` (leanXMSS) or `2^88` (leanSPHINCS), which NIST's conditions alone do not imply: **neither scheme is category 1** with either circuit. leanXMSS: low depth 141·G·MD/2^157 + 2^-23, in place 3.13·G·MD/2^157 + 2^-25. leanSPHINCS: low depth 132040·G·MD/2^157 + 2^-18, in place 935.4·G·MD/2^157 + 2^-22, dominated by the direct QRPM route's FORS coverage term. The QRPM bounds' linear terms cannot be folded into the AES curve; `linTermQrpm_le`, `linTermQrpmS_le` bound them via q ≤ √(G/G_K·2^range).
- **Many keys, both schemes proved in the QROM.** leanXMSS: `Quantum.Qrom.Xmss.Multi.leanXmss_qrom_mu_security`, `n` users, the adversary forging for any one of them with `q` hash calls and at most `total` signing requests across all users; `xmssQromMuBound_le`: for `total, q ≤ 2^64` and every `n`, Pr ≤ 1.5·n²/2^128 + ((4.45q + 0.61·2^17·√q + 2^9)/2^64)², no factor `n` beyond parameter and seed collisions. leanSPHINCS: `Quantum.Qrom.Sphincs.Multi.leanSphincs_qrom_mu_security`; `sphincsQromMuBound_le`: Pr ≤ 0.51·n²/2^128 + (((√6·√(1+ρ) + 2)q + 257.3√q + 909√(1+ρ) + 30)/2^64)², with ρ·2^-128 the certified price of the worst-covered user's FORS coverage (`rhoMaxQ_le`: 1.47 at one user, 10.95 at 2^20, 116.4 at 2^32, 483.3 at 2^40). That growth is a real multi-user attack (grinding against the worst-covered user), not slack. Corollary: ≤ 2^-58 for `n ≤ 2^32, q ≤ 2^30`. A memo of all three hypertree layers removes the single-user theorem's 1.818·2^32 floor: one user gives ((5.86q + 257.3√q + 1460)/2^64)².
- **Concrete Keccak-256, both schemes proved** (`Quantum.StdModel`): `Xmss.xmss_suf_le_props_keccak` and `Sphincs.sphincs_suf_le_props_keccak` bound a classical adversary's SUF-CMA success against the statement's schemes over the real Keccak-256 by the sum of straight-line reductions' advantages against named properties: leanXMSS KIM-PRF, EncTCR$, CPRE (adaptive openings), SM-TCR-C; leanSPHINCS PRF, PRF_msg, ITSR, EncTCR+C, CPRE, SM-TCR. No collision resistance and no ideal model, so a structural attack must break one of them. The property definitions await a cryptographer's review (CPRE with adaptive openings is a new assumption).
  - **Definitional finding, fixed.** As first written, SM-TCR (both schemes) and EncTCR+C (leanSPHINCS) hash only `P ‖ message` at out-of-kind or out-of-range tweaks, independent of the tweak, so an adversary placing v targets there wins at about v²/2^128 with no calls. Restricted games (`smTcrIn`, `encTcrCtrIn`: every target at an in-kind, in-range slot) fix it; the reductions' successes are equal in both games, and `xmss_suf_le_props_in(_keccak)`, `sphincs_suf_le_propsIn(_keccak)` restate both theorems over them.
  - **QROM bounds on the properties** (`StdModel.Qrom`), with a calls-off-the-challenge lemma (`OffTweak`: a reduction's classical calls at cells with no target cost exactly 0, so the reductions' up to 2^64 grinding calls never enter): PRF and PRF_msg for any adversary (4q·√(2/2^256)); CPRE at the reductions, ((5.001q + 2650)/2^64)² (leanXMSS) and ((5.001q + 3645)/2^64)² (leanSPHINCS); restricted SM-TCR at the reductions, ((3.001(q + 294))/2^64)² and ((3.001(q + 11813))/2^64)².
  - **leanXMSS through its properties, proved and pinned** (`Quantum.StdModel.Xmss.leanXmss_qrom_security_props_closed`): for `q` hash calls and `m ≤ 2^32` signing requests, Pr ≤ ((5.001q + 2650)² + (3.001q + 883)² + 2(3.001(q + 4))² + (2^35 + 2)(q + 2) + 6q + 3·2^67 + 2^34)/2^128, about 52·q²/2^128 + 2^-60.4: Theorem 1 over the restricted games, averaged over QROM tables, each property bounded in the QROM at its reduction (EncTCR$ at B2: `probAvg_encTcrSalt_encRed_le_closed`). Against the direct theorem `xmssQromBound_le`: q² coefficient about 52 vs 19.8 (0.7 bits, the design's estimate), floor 2^-60.4 vs 2^-63. So leanXMSS's QROM security follows from four named properties, each separately proved to hold in the QROM.
  - **leanSPHINCS through its properties, proved and pinned** (`Quantum.StdModel.Sphincs.leanSphincs_qrom_security_props_closed`): for `q` hash calls and at most `signatureLimit` signing requests, Pr ≤ ((5.86q + 2^33)² + (2.45q + 21.01)² + (5.001q + 3645)² + (3.001q + 35451)² + 10q + 2^68 + 2^67)/2^128, about 74·q²/2^128 + 2^-59.2. ITSR at B3 (`SphItsr.probAvg_itsrRed_le_closed`, ((5.86q + 2^33)/2^64)²) is bounded from `ideal_itsr_eq` without any SUF-CMA theorem: an ITSR win is a FORS coverage hit on the regrouped `H_msg` cell. EncTCR+C at B4 (`SphInst.probAvg_encTcrCtrIn_encRed_le_closed`, ((2.45q + 21.01)/2^64)²): the signer's re-grinds are proved free on live runs. Against the direct theorem: q² coefficient about 74 vs 34.3 (0.55 bits), floor 2^-59.2 vs 2^-62.3; the floor comes from the two PRF terms counting the reductions' honest hash calls.
  - **Open.** ITSR for arbitrary adversaries: the bound above is at B3 only; a generic bound needs a compressed-oracle lemma (reading a fresh cell ≈ programming a fresh value), and the generic hidden-table route gives only about 2^32·q²/2^128. Restricted SM-TCR and EncTCR for arbitrary adversaries: an adversary can Grover-search the hidden key P before the reveal, so the true bound has a q²/2^128 term but stays q-only; proving it needs a phase-aware hiding (O2H) hybrid that the read runtime cannot express, so the bounds are stated for straight-line reductions (all challenger calls in setup), which every reduction used satisfies.

`Statement/` is untouched.


## Quantum security levels proved so far

All four theorems below are proved in Lean, unconditional, and depend only on Lean's three standard axioms (pinned in `formal/quantum/Quantum.lean`, `formal/check-all.sh` and `lean.yml`). Each bounds the probability that a quantum adversary making `q` superposition queries (and up to the signing limit of signing requests) produces a strong forgery.

"Bits" below is half the exponent of the leading `q²/2^k` term, so that 64 bits is the generic ceiling: Grover search against a 128-bit hash output succeeds with probability about `q²/2^128`.

| Scheme | Model | Theorem | Forgery probability, large `q` | Bits | `q` where the bound reaches 1/2 |
|---|---|---|---|---|---|
| leanXMSS | QRPM (Keccak-f an ideal permutation) | `Quantum.Xmss.Assembly.leanXmss_qrpm_security` | ≈ `q²/2^118.4` | ≈ 59 | ≈ `2^58.7` |
| leanXMSS | QROM (Keccak-256 an ideal hash) | `Quantum.Qrom.Xmss.leanXmss_qrom_security` | ≈ `q²/2^123.7` | ≈ 62 | ≈ `2^61.4` |
| leanSPHINCS | QRPM | `Quantum.Sphincs.Assembly.leanSphincs_qrpm_security` | ≈ `q²/2^103.7` | ≈ 52 | ≈ `2^51.3` |
| leanSPHINCS | QROM | `Quantum.Qrom.Sphincs.leanSphincs_qrom_security` | ≈ `q²/2^122.9` | ≈ 61 | ≈ `2^61.0` |

The leading terms come from the proved closed forms (valid for `q ≤ 2^64`):

- leanXMSS QRPM: `((28q + 21·2^14·√q + 75·2^30)/2^64)²` (`qrpmBound_le`)
- leanXMSS QROM: `((4.45q + 0.523·2^17·√q + 0.709·2^33)/2^64)²` (`xmssQromBound_le`)
- leanSPHINCS QRPM: `((4611q + 2^11·√q + 2^36)/2^64)²` (`sphincsQrpmBound_le`)
- leanSPHINCS QROM: `((5.86q + 257.3·√q + 1.818·2^32)/2^64)²` (`sphincsQromBound_le`)

The bits and crossover columns are arithmetic on these closed forms, not separate theorems.

### At concrete attacker budgets (proved corollaries)

| Queries `q` | leanXMSS QRPM | leanXMSS QROM | leanSPHINCS QRPM | leanSPHINCS QROM |
|---|---|---|---|---|
| ≤ 2^30 | ≤ 2^-54 | ≤ 2^-60 | ≤ 2^-43 | ≤ 2^-60 |
| ≤ 2^40 | | ≤ 2^-43 | ≤ 2^-23 | ≤ 2^-42 |
| ≤ 2^50 | ≤ 2^-18 | ≤ 2^-23 | | ≤ 2^-22 |

An empty cell means no corollary was stated at that `q`.

### Why the numbers differ

- **Which model to quote.** The QRPM bounds are the ones to rely on: they assume only that Keccak-f is an ideal permutation, which is what Keccak's design targets, and `q` counts permutation calls. The QROM bounds assume all of Keccak-256 behaves as a random function, a stronger assumption, and `q` counts hash calls. At equal `q` the comparison favours the QRPM side, since `q` permutation calls compute at most `q` hashes.
- **Why leanSPHINCS loses about 9 bits in the QRPM.** The bound is dominated by FORS coverage. In the QRPM proof, the two `H_msg` calls per message are separate permutation outputs, and coverage has to be paid at half-cells, which costs about `2^16` in probability. In the QROM the two calls are regrouped into one random-oracle cell (`Quantum.Qrom.Regroup`), so coverage is a one-cell event at the certified price and the loss disappears. This is an artifact of the proof, not a known attack; closing it in the QRPM would need a better coverage argument.
- **Why leanXMSS loses about 2.6 bits in the QRPM.** The leading coefficient is 28 in the QRPM against 4.45 in the QROM, and almost all of that factor of about 6.3 is the simulation of one permutation call by 6 calls to the compressed oracles of `h`, `k`, `k'` (ePrint 2025/731 Lemma 6.2, `Quantum.Sponge.Simulate`). Both leading terms scale with it: the event term is `15q/2^64` (from `6q` oracle calls) against `2.45q/2^64`, and the hidden-value hybrid is `√(4·6q·6q·2^-128) ≤ 13q/2^64` against `√(4·q·q·2^-128) = 2q/2^64`. The permutation's bad-database fractions are additive and negligible (`2^-777` scale) and do not touch the leading coefficient.
- **The floor.** Every bound has a constant term from charges on the honest signer's own hashing: about `2^-55` to `2^-56` for the QRPM bounds and `2^-62` to `2^-63` for the QROM bounds. It only matters for very small attackers.
- **Range.** The QRPM closed forms are stated for `q ≤ 2^64`; above that the bounds exceed 1 anyway.

### The indifferentiability route gives nothing yet

Composing the sponge's indifferentiability (ePrint 2025/731 Thm 7.22) with the QROM proofs does not currently give a bound. A numerical simulation of the paper's definitions shows Lemma 7.6 is false (the commutator approaches √2 on good states), so Theorem 7.10's proof fails, although its statement is not refuted. Lemma 3.12 also charges the challenger's own Keccak calls to the distinguisher. A candidate repair holds on the reachable configurations we could check, but its general reachable-state lemma is unproved. If it held, leanSPHINCS would gain roughly 4 to 8 bits over its direct QRPM bound and leanXMSS would change by about −3.5 to +0.6 bits.

### Classical security

The classical-adversary proofs in `formal/lean_xmss` and `formal/lean_sphincs` (127 bits in the classical random-oracle model) are separate and unchanged.

