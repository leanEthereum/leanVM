# SphItsr: ITSR of H_msg at leanSPHINCS B3 in the QROM (plan)

Target (namespace `Quantum.StdModel.Sphincs.SphItsr`, files `Quantum/StdModel/Qrom/SphincsItsr*.lean`):
```
theorem probAvg_itsrRed_le_closed
    (A : Quantum.Qrom.SufCma.Adversary PublicKey Message (Option Signature) Forgery) {q : ℕ}
    (hq : ∀ pk, IFreeM.IsChargeBound (A pk) (SufCma.cmdCharge SufCma.hashCharge) q)
    (hs : ∀ pk, IFreeM.IsChargeBound (A pk) (SufCma.cmdCharge SufCma.signCharge) signatureLimit)
    [(hq64 : q ≤ 2 ^ 64)] :
    romWorld.probAvg ((Props.itsr romWorld itsrMap).game (itsrRed romWorld (ofQrom A))) ≤
      ENNReal.ofReal (((a * q + b) / 2 ^ 64) ^ 2)
```

## Route: (C), the direct pipeline re-instantiated at B3

Why C, not A: A needs a new compressed-oracle lemma (reading a fresh random cell ≈ programming it, with an adaptive, growing cover). Its statement and proof are open; C reuses ~45k lines that already bound exactly the Cov event (`Qrom/Sphincs/{Cov,Classify,Costs,End,Hybrid,Stream}`). Not derived from any SUF theorem: the chain starts from `ideal_itsr_eq` (B3's ITSR success equals the ideal game read through `itsrDec`) and bounds that game directly.

Chain (all per adversary, averaged over the hidden values `θ : TVals`):
1. **Runtime 1 (R1).** `probAvg(B3) = avg_H ideal H A (itsrDec h)`; the ideal table `digTable h P s r` has the same keys/signatures/randomizers as an honest table with uniform secret values (`tabOf θ` with structural cells honest); a lazy table over the NON-secret positions only (secrets external, never cells) gives `probAvg(B3) ≤ uavg_θ p1I A θ`, runtime 1 with the non-secret cells `hwI θ` hardwired running the template game `gameIQ msgPol A θ`. The decision of the template is `itsrDecT` (`true` past `signatureLimit` messages, else ITSR), pointwise ≥ `itsrDec`, hence `≤`.
2. **Hybrid (Hyb).** `Covers (hwI θ) (hidCells θ) ∅ ∅` (hwI ⊆ hwT), so the graded hybrid (`uavg_win_runtime1R_le_graded_total`) with the existing `sourcesQ`/`kappaQ` gives `uavg p1I ≤ (√uavg p2I msgPol + hybTermQ q)²`; the stream reindexing (renSim) moves to `strPol`.
3. **End.** At `strPol` a winning run puts the state in `CovBad S★ ⊆ BadRQ (pkQ θ) (honQ θ) S★`: the forgery's call-0 H_msg cell is not hardwired (hardwired H_msg cells are signed pairs, `HwDigests`), its pair's view is covered by the signed digests' views ⊆ `S★`. The prefix with the fold has the prefix's classical costs (`twPQ`, the fold's ports cost 0), so Costs' `uavg_twPQ_le` applies; the tail is 2 reads (graded like adversary calls).
4. **Value.** `(√eventTermI q + hybTermQ q)²` with the event term of End at 2 tail reads instead of `verifyCalls`, in closed form `((a q + b)/2^64)²`.

## The template game (`SphincsItsrGame.lean`, built)
`foldT pol B msgs` (per message: reveal {seedC, rootC, rndC M}, reveal pol.need L M, progThen digPort; datum (M, R(M), digestT)), `prefixIT = prefixT >>= foldT on logMsgsT`, `tailIT` (reads of `LeanSphincsOver.messageDigest Qrom.hashQ pk R* M*`, then `itsrDecT`), `gameIT = prefixIT >>= tailIT`, `gameIQ pol A θ = realizeT θ (gameIT SelMem cwUpd pol A)`, `prefixIQ`, `p2I`.

## Slices
- Me: game defs, charges (`SphincsItsrCalls.lean`), assembly, closed form.
- `SphItsrRt1`: step 1 (`SphincsItsrRt1*.lean`).
- `SphItsrHyb`: step 2 (`SphincsItsrHyb*.lean`).
- `SphItsrEndWin`: step 3, win ⇒ event (`SphincsItsrEndWin*.lean`).
- `SphItsrEndEw`: step 3, event weight and the average (`SphincsItsrEndEw*.lean`).
