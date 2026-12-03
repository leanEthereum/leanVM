# Design notes for `formal/quantum`

These are the design and plan notes the proofs were written from. Docstrings in `Quantum/` cite them as "design, section N", "design D3", "slice S7", "item I2" and so on. They were written before and during the proofs, so they record intent, estimates and decisions, not results. Where a note and the Lean code disagree, the code is right: the proved statements are the theorems pinned in `../Quantum.lean`. Numbers in the notes are estimates made while planning; the proved constants are in the `BoundValue` files and in `../README.md`.

Labels are local to each note. `G0` to `G4` are the games of whichever chain the citing file belongs to, `S3` is a slice of that area's plan, and so on. The table below says which note a docstring's "design" refers to, by the directory of the citing file.

| Lean area | Note | Labels it defines |
|---|---|---|
| `Sponge/`, `Decomposition`, `Model`, `Classical` (QRPM sponge bounds) | [qrpm-plan.md](qrpm-plan.md) | milestone plan and contracts |
| `Xmss/` except depth (leanXMSS directly in the QRPM) | [xmss-qrpm-design.md](xmss-qrpm-design.md) | sections 0 to 9, games `G0` to `G4` (section 2), the target function (3.3), slices `S0` to `S8` (section 7), corrections (section 9) |
| `Xmss/Assembly/ReparamR0`, `Xmss/Hybrid/R0Stage`, `SeedStage`, `Mismatch`, `FullTable` | [r0-design.md](r0-design.md), [reparamr0-plan.md](reparamr0-plan.md), [schemeseed-plan.md](schemeseed-plan.md), [rerun-design.md](rerun-design.md) | randomizer bases `R0`, the scheme-seed hiding step, re-run charges of the randomizer search |
| `Sphincs/` except depth (leanSPHINCS directly in the QRPM) | [sphincs-qrpm-design.md](sphincs-qrpm-design.md), [sphincs-plan-v2.md](sphincs-plan-v2.md) | the leanSPHINCS chain and its slices on the leanXMSS machinery |
| `Qrom/` except `Multi/` and depth (both schemes in the QROM) | [qrom-design.md](qrom-design.md) | sections 0 to 6, the chain of games (2.1), slices `F1` to `F8`, `X1` to `X11`, `S0` to `S11` (section 5) |
| `Qrom/Xmss/Multi/`, `Qrom/SufCma/Multi*`, `Qrom/MultiUser/` (many keys) | [multikey-design.md](multikey-design.md) | slices `M1` to `M5`, `X-mu1` to `X-mu8`, `noSelectedRead` |
| `Qrom/Sphincs/Multi/` | [mu-sphincs-design.md](mu-sphincs-design.md) | slices `S1` to `S16` of the multi-user leanSPHINCS chain (not the QROM slices of the same names), the worst-user coverage price |
| `Par/`, `Sponge/Oracle/Parallel`, `EventPar`, `EventSplit`, `Xmss/Hybrid/GradedPar`, `Qrom/*/Depth*` (depth limits) | [depth-design.md](depth-design.md) | slices `D1` to `D7`, `XD`, `SD`, `XPD`, `SPD` (section 8) |
| `Xmss/Assembly/Depth/` | [xpd-plan.md](xpd-plan.md), [xpd-chain-map.md](xpd-chain-map.md) | the leanXMSS QRPM depth slices and a map of the sequential chain they mirror |
| `Sphincs/Assembly/Depth/` | [spd-plan.md](spd-plan.md) | the leanSPHINCS QRPM depth slices |
| `Cost/` (gate counts, NIST categories) | [gatecost-design.md](gatecost-design.md) | slices `C1` to `C9`, the AES curves and Keccak-f circuit constants |
| `StdModel/` (reductions to properties of Keccak-256, their QROM bounds) | [stdmodel-design.md](stdmodel-design.md) | properties `D1` to `D6` (section 2), Theorems 1 and 2 (section 3), items `I1` to `I6` (3.4), the call tables (section 1), risks `R1` to `R5` and slices `SM0` to `SM9` (section 6) |
| `StdModel/Props/` | [std-props-review.md](std-props-review.md), [std-props-findings.md](std-props-findings.md) | the justification of each property game for review, and the review findings `F1` to `F4` |
| `StdModel/Qrom/SphincsItsr*` | [sph-itsr-plan.md](sph-itsr-plan.md) | the ITSR bound at the leanSPHINCS reduction `B3`, routes A and C |
| `Sponge/Indifferentiability/` (paused route) | [indiff-design.md](indiff-design.md), [indiff-I0.md](indiff-I0.md), [indiff-reach.md](indiff-reach.md) | slices `I0` to `I13`; the counterexample to Lemma 7.6 of ePrint 2025/731; the reachable-state lemma the repair needs |

Within `StdModel/`, `D1` to `D6` are the standard-model properties of [stdmodel-design.md](stdmodel-design.md), not the depth slices of [depth-design.md](depth-design.md); `B1` to `B6` are the reductions, one per property.

## Where the proofs departed from the notes

The notes record plans; some steps turned out false or were replaced while proving. The main departures, each recorded in the corresponding Lean files:

- **Multi-user games (multikey-design.md).** The design refused a single run log; the proved game requires every user's log to be valid (`SufCma/MultiGame`), because the single-log refusal step was false. The collision term is 3·C(n,2)·2^-128 (closed form 1.5·n²/2^128, `xmssQromMuBound_le`), not n²/2^128, since the users' seed halves must also be distinct. The averaged read-cost bound holds only on tables where the users' public parameters are distinct (`twMaskN`, masked by `PDistinct`); without the mask it is false (two users sharing a parameter).
- **Depth in the QRPM (depth-design.md, xpd-plan.md).** The design's lockstep schedule of 6 sub-rounds per permutation round became 2 rounds of `h` (`Par.Lockstep`), and then, because the hardwired `k` cells also hide the 128-bit digest, 2 rounds of `h` plus 8 rounds of `k`, `k'` (`Par.LockstepRounds`). The closed forms hold for q ≤ 2^84 (leanXMSS) and q ≤ 2^88 (leanSPHINCS), not 2^90, because the recorded program-jump term grows like q^1.75.
- **Property games (stdmodel-design.md).** As designed, SM-TCR (both schemes) and EncTCR+C (leanSPHINCS) hashed `P ‖ message` at out-of-kind or out-of-range tweaks, independently of the tweak, so they could be won with no hash calls. The proofs use restricted games (`smTcrIn`, `encTcrCtrIn`, in `StdModel/Xmss/PropsIn.lean` and `StdModel/Sphincs/PropsIn.lean`) and restate Theorems 1 and 2 over them (`xmss_suf_le_props_in`, `sphincs_suf_le_propsIn`). Every theorem over an oracle world also assumes `W.CoinsFair`, which `keccakWorld` and `romWorld` satisfy.
- **QROM property bounds (stdmodel-design.md, SM6).** The TCR and EncTCR bounds are proved for straight-line reductions only (all challenger calls in setup), not for arbitrary adversaries; the arbitrary-adversary bound needs a phase-aware hiding hybrid that the read runtime cannot express. ITSR is bounded at the leanSPHINCS reduction `B3` by route C of [sph-itsr-plan.md](sph-itsr-plan.md) (the coverage machinery of the direct proof), not by a generic route-A lemma.
- **Indifferentiability (indiff-design.md).** The route is paused: Lemma 7.6 of ePrint 2025/731 is false (see [indiff-I0.md](indiff-I0.md)), and the reachable-state lemma its repair needs is unproved ([indiff-reach.md](indiff-reach.md)).
