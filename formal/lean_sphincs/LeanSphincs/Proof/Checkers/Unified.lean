module

public import LeanSphincs.Proof.Checkers.Covers

@[expose] public section

/-! Pure decidable rational checker for the unified Monotone-Poissonization + Cell-Thinning + Bellman
small-budget bound (`Proof/Unified/ThinningCert.lean`). No proof is imported, so certificates evaluate
fast under `decide +kernel`. -/

set_option exponentiation.threshold 512

namespace leanSphincs.Security.Unified

open leanSphincs.Base.H0 leanSphincs.Security.H0

/-- A big-count cell `(n6, n7, n8, n9)`. -/
abbrev UCell := ℕ × ℕ × ℕ × ℕ

def cellSumQ (c : UCell) : ℕ := c.1 + c.2.1 + c.2.2.1 + c.2.2.2

/-- `O(k)` kernel-fast binomial coefficient `n.choose k` via `descFactorial`. -/
def chooseFast (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

def cellCountQ (M : ℕ) (c : UCell) : ℕ :=
  chooseFast M c.1 * chooseFast (M - c.1) c.2.1 * chooseFast (M - c.1 - c.2.1) c.2.2.1 *
    chooseFast (M - c.1 - c.2.1 - c.2.2.1) c.2.2.2

/-- Rounded-up binary exponentiation `x ^ e` (valid for `0 ≤ x`, fuel `bits` ≥ `log2 e + 1`). -/
def powUpGo (P : ℕ) : ℕ → ℚ → ℕ → ℚ
  | 0, _, _ => 1
  | _ + 1, _, 0 => 1
  | bits + 1, x, e =>
      let h := powUpGo P bits (rup (x * x) P) (e / 2)
      if e % 2 = 0 then h else rup (x * h) P

/-- Rounded-down binary exponentiation `x ^ e` (valid for `0 ≤ x`, fuel `bits` ≥ `log2 e + 1`). -/
def powLoGo (P : ℕ) : ℕ → ℚ → ℕ → ℚ
  | 0, _, _ => 0
  | _ + 1, _, 0 => 1
  | bits + 1, x, e =>
      let h := powLoGo P bits (rdown (x * x) P) (e / 2)
      if e % 2 = 0 then h else rdown (x * h) P

def powUpQ (P : ℕ) (x : ℚ) (e : ℕ) : ℚ := powUpGo P 32 x e
def powLoQ (P : ℕ) (x : ℚ) (e : ℕ) : ℚ := powLoGo P 32 x e

/-- Exact integer ceiling over `2^128` for `Ψ1R n` and `Ψ2R n` (direct `O(1)` lookup without building a 256-entry list). -/
def p1HiQ (a n : ℕ) : ℚ := (p1N a n : ℚ) / 2 ^ 128
def p2HiQ (a n : ℕ) : ℚ := (p2N a n : ℚ) / 2 ^ 128

/-- Exact integer floor over `2^64` for `Ψ1R n = ((2^a)^n - (2^a - 1)^n) / (2^a)^n`. -/
def p1LoQ (a n : ℕ) : ℚ :=
  ((2 ^ 64 * ((2 ^ a) ^ n - (2 ^ a - 1) ^ n) / (2 ^ a) ^ n : ℕ) : ℚ) / 2 ^ 64

/-- Scaled moments (`× 2^(D - H)`) of `yM`, `yN`, `yZ = yM + yN` at count `n`, rounded to 64 bits. -/
def yM1Hi (D H k a n : ℕ) : ℚ := rup ((p1HiQ a n) ^ k * (2 : ℚ) ^ (D - H)) 64
def yM1Lo (D H k a n : ℕ) : ℚ := rdown ((p1LoQ a n) ^ k * (2 : ℚ) ^ (D - H)) 64
def yM2Hi (D H k a n : ℕ) : ℚ := rup ((p2HiQ a n) ^ k * (2 : ℚ) ^ (2 * (D - H))) 64
def yMMax (D H k a n : ℕ) : ℚ := rup (((n : ℚ) / 2 ^ a) ^ k * (2 : ℚ) ^ (D - H)) 64

def yN1Hi (D H k a n : ℕ) : ℚ := rup ((k : ℚ) * (p1HiQ a n) ^ (k - 1) * (2 : ℚ) ^ (D - H)) 64
def yN1Lo (D H k a n : ℕ) : ℚ := rdown ((k : ℚ) * (p1LoQ a n) ^ (k - 1) * (2 : ℚ) ^ (D - H)) 64
def yN2Hi (D H k a n : ℕ) : ℚ :=
  rup (((k : ℚ) * (p2HiQ a n) ^ (k - 1) +
        ((k * (k - 1) : ℕ) : ℚ) * (p1HiQ a n) ^ 2 * (p2HiQ a n) ^ (k - 2)) *
       (2 : ℚ) ^ (2 * (D - H))) 64
def yNMax (D H k a n : ℕ) : ℚ := rup ((k : ℚ) * ((n : ℚ) / 2 ^ a) ^ (k - 1) * (2 : ℚ) ^ (D - H)) 64

def yZ1Hi (D H k a n : ℕ) : ℚ := yM1Hi D H k a n + yN1Hi D H k a n
def yZ1Lo (D H k a n : ℕ) : ℚ := yM1Lo D H k a n + yN1Lo D H k a n
def yZ2Hi (D H k a n : ℕ) : ℚ :=
  rup (yM2Hi D H k a n +
    2 * (k : ℚ) * (p1HiQ a n) * (p2HiQ a n) ^ (k - 1) * (2 : ℚ) ^ (2 * (D - H)) +
    yN2Hi D H k a n) 64
def yZMax (D H k a n : ℕ) : ℚ := yMMax D H k a n + yNMax D H k a n

/-- Variable selector: `0 = P (yM)`, `1 = C (yN)`, `2 = Z (yM + yN)`. -/
def varM1Hi (D H k a var n : ℕ) : ℚ :=
  if var = 0 then yM1Hi D H k a n else if var = 1 then yN1Hi D H k a n else yZ1Hi D H k a n

def varM1Lo (D H k a var n : ℕ) : ℚ :=
  if var = 0 then yM1Lo D H k a n else if var = 1 then yN1Lo D H k a n else yZ1Lo D H k a n

def varM2Hi (D H k a var n : ℕ) : ℚ :=
  if var = 0 then yM2Hi D H k a n else if var = 1 then yN2Hi D H k a n else yZ2Hi D H k a n

def varMax (D H k a var n : ℕ) : ℚ :=
  if var = 0 then yMMax D H k a n else if var = 1 then yNMax D H k a n else yZMax D H k a n

/-- Poisson environment certificate (shared across all `x`-intervals; one for `exc`, one for `delta`). -/
structure PoisEnvCert where
  kMax : ℕ
  mu : ℚ
  jExp : ℕ
  sExp : ℕ
  jTail : ℕ
  pW : List ℚ         -- length 16: upper bounds on `poisW mu n` for `n = 0..15`
  pWLo : List ℚ       -- length 10: lower bounds on `poisW mu n` for `n = 0..9`
  pSmHi : ℚ
  pSmLo : ℚ
  tail : ℚ            -- Stirling upper bound on `Pr[Pois(2^b * mu) < N + kMax]`
  cells : List UCell
  cellP : List ℚ      -- upper bounds on `cellProb mu c`
  cellPLo : List ℚ    -- lower bounds on `cellProb mu c`
  restProb : ℚ        -- upper bound on `1 - ∑ cellProb`
  meanPTot : ℚ        -- upper bound on `poisIID mu (avgK (2^D * price)) 0`
  meanCTot : ℚ        -- upper bound on `poisIID mu (avgK (2^D * priceNear)) 0`
  restP : ℚ           -- upper bound on `2^D * restPrice`
  restC : ℚ           -- upper bound on `2^D * restNear`

/-- Precomputed per-cell conditional mean upper/lower bounds. -/
def cellMeanHi (D H b k a var : ℕ) (env : PoisEnvCert) (c : UCell) : ℚ :=
  let sm := ((List.range 6).map fun n => (env.pW.getD n 0 / env.pSmLo) * varM1Hi D H k a var n).sum
  (c.1 : ℚ) * varM1Hi D H k a var 6 + (c.2.1 : ℚ) * varM1Hi D H k a var 7 +
    (c.2.2.1 : ℚ) * varM1Hi D H k a var 8 + (c.2.2.2 : ℚ) * varM1Hi D H k a var 9 +
    ((2 ^ b - cellSumQ c : ℕ) : ℚ) * sm

def cellMeanLo (D H b k a var : ℕ) (env : PoisEnvCert) (c : UCell) : ℚ :=
  let sm := ((List.range 6).map fun n => (env.pWLo.getD n 0 / env.pSmHi) * varM1Lo D H k a var n).sum
  (c.1 : ℚ) * varM1Lo D H k a var 6 + (c.2.1 : ℚ) * varM1Lo D H k a var 7 +
    (c.2.2.1 : ℚ) * varM1Lo D H k a var 8 + (c.2.2.2 : ℚ) * varM1Lo D H k a var 9 +
    ((2 ^ b - cellSumQ c : ℕ) : ℚ) * sm

/-- Verify a `PoisEnvCert`. -/
def checkPoisEnv (D H b k a N : ℕ) (env : PoisEnvCert) : Bool :=
  let S := N + env.kMax
  let m := S - 1
  let lam := (2 ^ b : ℚ) * env.mu
  let delta := lam - (m : ℚ)
  let eLo := delta * delta / (2 * (m : ℚ)) - delta * delta * delta / (3 * (m : ℚ) * (m : ℚ))
  let cellSumP := env.cellPLo.sum
  let sumP := ((List.range 44).map fun n => env.pW.getD n 0 * yM1Hi D H k a n).sum
  let sumC := ((List.range 44).map fun n => env.pW.getD n 0 * yN1Hi D H k a n).sum
  let tail44 := env.pW.getD 44 0 / (1 - env.mu / 45)
  let cellsMeanPLo := (env.cells.zip env.cellPLo).map (fun p => p.2 * cellMeanLo D H b k a 0 env p.1) |>.sum
  let cellsMeanCLo := (env.cells.zip env.cellPLo).map (fun p => p.2 * cellMeanLo D H b k a 1 env p.1) |>.sum
  decide (0 < env.mu) &&
  decide (env.mu < 45) &&
  decide (env.mu < (2 : ℚ) ^ env.sExp) &&
  decide (2 ^ b < 2 ^ 32) &&
  decide (2 ≤ S) &&
  decide (0 < delta) &&
  decide (0 ≤ eLo) &&
  decide (0 < env.tail) &&
  decide (env.tail < 1) &&
  -- Stirling lower tail check: `lam^2 ≤ tail^2 * delta^2 * (628/100 * m) * expLow(eLo)^2`
  decide (lam * lam ≤ env.tail * env.tail * delta * delta * ((628 / 100 : ℚ) * (m : ℚ)) *
    (expLow eLo env.jTail 64) ^ 2) &&
  -- Poisson upper weights `pW[0..44]`
  decide (env.pW.length = 45) &&
  decide (env.pW.all fun x => decide (0 ≤ x)) &&
  decide (1 ≤ env.pW.getD 0 0 * expLow env.mu env.jExp 64) &&
  ((List.range 44).all fun n =>
    decide (env.pW.getD n 0 * env.mu ≤ ((n + 1 : ℕ) : ℚ) * env.pW.getD (n + 1) 0)) &&
  -- Poisson lower weights `pWLo[0..9]`
  decide (env.pWLo.length = 10) &&
  decide (env.pWLo.all fun x => decide (0 ≤ x)) &&
  decide (env.pWLo.getD 0 0 * expUp env.mu env.sExp 128 ≤ 1) &&
  ((List.range 9).all fun n =>
    decide (((n + 1 : ℕ) : ℚ) * env.pWLo.getD (n + 1) 0 ≤ env.pWLo.getD n 0 * env.mu)) &&
  -- Small-count probability sum
  decide (((List.range 6).map fun n => env.pW.getD n 0).sum ≤ env.pSmHi) &&
  decide (env.pSmLo ≤ ((List.range 6).map fun n => env.pWLo.getD n 0).sum) &&
  decide (0 < env.pSmLo) &&
  decide (env.pSmHi ≤ 1) &&
  -- Cells distinctness and probability bounds
  decide (env.cells.Nodup) &&
  decide (env.cellP.length = env.cells.length) &&
  decide (env.cellPLo.length = env.cells.length) &&
  ((List.range env.cells.length).all fun i =>
    let c := env.cells.getD i (0, 0, 0, 0)
    let cnt : ℚ := (cellCountQ (2 ^ b) c : ℚ)
    let pHi := cnt * env.pW.getD 6 0 ^ c.1 * env.pW.getD 7 0 ^ c.2.1 *
      env.pW.getD 8 0 ^ c.2.2.1 * env.pW.getD 9 0 ^ c.2.2.2 *
      powUpQ 128 env.pSmHi (2 ^ b - cellSumQ c)
    let pLo := cnt * env.pWLo.getD 6 0 ^ c.1 * env.pWLo.getD 7 0 ^ c.2.1 *
      env.pWLo.getD 8 0 ^ c.2.2.1 * env.pWLo.getD 9 0 ^ c.2.2.2 *
      powLoQ 128 env.pSmLo (2 ^ b - cellSumQ c)
    decide (cellSumQ c ≤ 2 ^ b) &&
    decide (0 ≤ env.cellPLo.getD i 0) &&
    decide (env.cellPLo.getD i 0 ≤ pLo) &&
    decide (pHi ≤ env.cellP.getD i 0)) &&
  -- Rest probability and global/rest means
  decide (0 ≤ env.restProb) &&
  decide (1 - cellSumP ≤ env.restProb) &&
  decide ((2 ^ b : ℚ) * (sumP + tail44 * (2 : ℚ) ^ (D - H)) ≤ env.meanPTot) &&
  decide ((2 ^ b : ℚ) * (sumC + tail44 * (k : ℚ) * (2 : ℚ) ^ (D - H)) ≤ env.meanCTot) &&
  decide (0 ≤ env.restP) &&
  decide (env.meanPTot - cellsMeanPLo ≤ env.restP) &&
  decide (0 ≤ env.restC) &&
  decide (env.meanCTot - cellsMeanCLo ≤ env.restC)

/-- Witness for a single-cell hinge `E[(Y - thr)_+]` or tail probability `Pr[Y > thr]` bound.
- `mode = 0`: trivial bound (`cellMeanHi` for hinge, `1` for prob)
- `mode = 1`: positive-tail Chernoff (`t > 0`), using `ClassLaw (T = 4)` on `n ∈ 6..9` when `var = 0`, quadratic MGF otherwise
- `mode = 2`: negative-tail Chernoff (`t > 0`, hinge only), using `avgN_classLaw_antitone (T = 4)` on `n ∈ 6..9` when `var = 0` -/
structure ChernoffCert where
  mode : ℕ
  t : ℚ
  sM : ℕ          -- squaring steps for `expUp` in MGF
  jE : ℕ          -- series terms for `expLow` in Chernoff denominator / antitone ClassLaw
  mSm : ℚ         -- bound on `smAvg (exp(±t * y_sc))`
  m6 : ℚ
  m7 : ℚ
  m8 : ℚ
  m9 : ℚ
  negVal : ℚ      -- only used in `mode = 2`: upper bound on `E[(thr - Y)_+]`
  val : ℚ         -- claimed upper bound

/-- Quadratic positive MGF upper bound at count `n` (`n ≤ 5` or `var ≠ 0`):
`1 + t * m1 + ((expUp(t * ymax) - 1 - t * ymax) / ymax^2) * m2`, returning excess above `1`. -/
def quadPosExcess (D H k a var n sM : ℕ) (t : ℚ) : ℚ :=
  if n = 0 then 0
  else
    let ym := varMax D H k a var n
    let e := expUp (t * ym) sM 64
    let a2 := (e - 1 - t * ym) / (ym * ym)
    rup (t * varM1Hi D H k a var n + a2 * varM2Hi D H k a var n) 64

/-- ClassLaw (`T = 4`) positive MGF upper bound on `avgN (exp(t * yM_sc)) n 0` for `n ∈ 6..9`. -/
def classLawPosMGF (D H k a n sM : ℕ) (t : ℚ) : ℚ :=
  let den : ℚ := ((2 ^ a : ℚ) ^ (n * k))
  let sc : ℚ := (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k
  let s1 := ((lawStates 4).map fun p =>
    (lawWt k a n p.1 p.2 : ℚ) * expUp (t * (lawY k n p.1 p.2 : ℚ) * sc) sM 64).sum
  let rem : ℚ := (((2 ^ a) ^ (n * k) - lawMass k a n 4 : ℕ) : ℚ)
  let eT := expUp (t * (lawY k n 4 0 : ℚ) * sc) sM 64
  rup ((s1 + rem * eT) / den) 64

/-- Quadratic negative MGF deficit `1 - avgN (exp(-t * y_sc)) n ≥ max(0, t * m1Lo - t^2/2 * m2Hi)`. -/
def quadNegDeficit (D H k a var n : ℕ) (t : ℚ) : ℚ :=
  if n = 0 then 0
  else
    let d := t * varM1Lo D H k a var n - (t * t / 2) * varM2Hi D H k a var n
    if d ≤ 0 then 0 else rdown d 64

/-- Antitone ClassLaw (`T = 4`) negative MGF upper bound on `avgN (exp(-t * yM_sc)) n 0` for `n ∈ 6..9`. -/
def classLawNegMGF (D H k a n jE : ℕ) (t : ℚ) : ℚ :=
  let den : ℚ := ((2 ^ a : ℚ) ^ (n * k))
  let sc : ℚ := (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k
  let s1 := ((List.range 4).map fun w =>
    (lawWt k a n w 0 : ℚ) / expLow (t * (lawY k n w 0 : ℚ) * sc) jE 64).sum
  let mass0 := ((List.range 4).map fun w => lawWt k a n w 0).sum
  let rem : ℚ := (((2 ^ a) ^ (n * k) - mass0 : ℕ) : ℚ)
  rup ((s1 + rem) / den) 64

/-- Check a `ChernoffCert` on cell `c` for variable `var`, threshold `thr`, and `isHinge` flag. -/
def checkChernoff (D H b k a var : ℕ) (env : PoisEnvCert) (c : UCell) (thr : ℚ) (isHinge : Bool)
    (ch : ChernoffCert) : Bool :=
  decide (0 ≤ ch.val) &&
  if ch.mode = 0 then
    if isHinge then decide (cellMeanHi D H b k a var env c ≤ ch.val)
    else decide (1 ≤ ch.val)
  else if ch.mode = 1 then
    let sc : ℚ := (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k
    let okArgs :=
      decide (0 < ch.t) &&
      decide (0 ≤ thr) &&
      ((List.range 6).all fun n => decide (ch.t * varMax D H k a var n < (2 : ℚ) ^ ch.sM)) &&
      (if var = 0 then
        (c.1 = 0 || decide (ch.t * (lawY k 6 0 0 : ℚ) * sc < (2 : ℚ) ^ ch.sM)) &&
        (c.2.1 = 0 || decide (ch.t * (lawY k 7 0 0 : ℚ) * sc < (2 : ℚ) ^ ch.sM)) &&
        (c.2.2.1 = 0 || decide (ch.t * (lawY k 8 0 0 : ℚ) * sc < (2 : ℚ) ^ ch.sM)) &&
        (c.2.2.2 = 0 || decide (ch.t * (lawY k 9 0 0 : ℚ) * sc < (2 : ℚ) ^ ch.sM))
      else
        (c.1 = 0 || decide (ch.t * varMax D H k a var 6 < (2 : ℚ) ^ ch.sM)) &&
        (c.2.1 = 0 || decide (ch.t * varMax D H k a var 7 < (2 : ℚ) ^ ch.sM)) &&
        (c.2.2.1 = 0 || decide (ch.t * varMax D H k a var 8 < (2 : ℚ) ^ ch.sM)) &&
        (c.2.2.2 = 0 || decide (ch.t * varMax D H k a var 9 < (2 : ℚ) ^ ch.sM)))
    let smEx := ((List.range 6).map fun n =>
      (env.pW.getD n 0 / env.pSmLo) * quadPosExcess D H k a var n ch.sM ch.t).sum
    let b6 := if var = 0 then classLawPosMGF D H k a 6 ch.sM ch.t else 1 + quadPosExcess D H k a var 6 ch.sM ch.t
    let b7 := if var = 0 then classLawPosMGF D H k a 7 ch.sM ch.t else 1 + quadPosExcess D H k a var 7 ch.sM ch.t
    let b8 := if var = 0 then classLawPosMGF D H k a 8 ch.sM ch.t else 1 + quadPosExcess D H k a var 8 ch.sM ch.t
    let b9 := if var = 0 then classLawPosMGF D H k a 9 ch.sM ch.t else 1 + quadPosExcess D H k a var 9 ch.sM ch.t
    let mgfProd :=
      (if c.1 = 0 then 1 else ch.m6 ^ c.1) *
      (if c.2.1 = 0 then 1 else ch.m7 ^ c.2.1) *
      (if c.2.2.1 = 0 then 1 else ch.m8 ^ c.2.2.1) *
      (if c.2.2.2 = 0 then 1 else ch.m9 ^ c.2.2.2) *
      powUpQ 64 ch.mSm (2 ^ b - cellSumQ c)
    okArgs &&
    decide (0 ≤ ch.mSm) &&
    decide (1 + smEx ≤ ch.mSm) &&
    (c.1 = 0 || (decide (0 ≤ ch.m6) && decide (b6 ≤ ch.m6))) &&
    (c.2.1 = 0 || (decide (0 ≤ ch.m7) && decide (b7 ≤ ch.m7))) &&
    (c.2.2.1 = 0 || (decide (0 ≤ ch.m8) && decide (b8 ≤ ch.m8))) &&
    (c.2.2.2 = 0 || (decide (0 ≤ ch.m9) && decide (b9 ≤ ch.m9))) &&
    if isHinge then
      decide (mgfProd ≤ ch.val * ch.t * expLow (ch.t * thr + 1) ch.jE 64)
    else
      decide (mgfProd ≤ ch.val * expLow (ch.t * thr) ch.jE 64)
  else if ch.mode = 2 && isHinge then
    let smDef := ((List.range 6).map fun n =>
      (env.pWLo.getD n 0 / env.pSmHi) * quadNegDeficit D H k a var n ch.t).sum
    let b6 := if var = 0 then classLawNegMGF D H k a 6 ch.jE ch.t else 1 - quadNegDeficit D H k a var 6 ch.t
    let b7 := if var = 0 then classLawNegMGF D H k a 7 ch.jE ch.t else 1 - quadNegDeficit D H k a var 7 ch.t
    let b8 := if var = 0 then classLawNegMGF D H k a 8 ch.jE ch.t else 1 - quadNegDeficit D H k a var 8 ch.t
    let b9 := if var = 0 then classLawNegMGF D H k a 9 ch.jE ch.t else 1 - quadNegDeficit D H k a var 9 ch.t
    let mgfProd :=
      (if c.1 = 0 then 1 else ch.m6 ^ c.1) *
      (if c.2.1 = 0 then 1 else ch.m7 ^ c.2.1) *
      (if c.2.2.1 = 0 then 1 else ch.m8 ^ c.2.2.1) *
      (if c.2.2.2 = 0 then 1 else ch.m9 ^ c.2.2.2) *
      powUpQ 64 ch.mSm (2 ^ b - cellSumQ c)
    let meanHi := cellMeanHi D H b k a var env c
    decide (0 < ch.t) &&
    decide (0 ≤ thr) &&
    decide (0 ≤ ch.mSm) &&
    decide (1 - smDef ≤ ch.mSm) &&
    (c.1 = 0 || (decide (0 ≤ ch.m6) && decide (b6 ≤ ch.m6))) &&
    (c.2.1 = 0 || (decide (0 ≤ ch.m7) && decide (b7 ≤ ch.m7))) &&
    (c.2.2.1 = 0 || (decide (0 ≤ ch.m8) && decide (b8 ≤ ch.m8))) &&
    (c.2.2.2 = 0 || (decide (0 ≤ ch.m9) && decide (b9 ≤ ch.m9))) &&
    decide (0 ≤ ch.negVal) &&
    -- `exp(t * thr - 1) / t * mgfProd ≤ negVal`: split `t * thr ≥ 1` vs `< 1` via `exp(t*thr) / (e * t)`!
    decide (ch.t * thr < (2 : ℚ) ^ ch.sM) &&
    decide (expUp (ch.t * thr) ch.sM 64 * mgfProd ≤ ch.negVal * ch.t * eLowQ) &&
    decide ((if meanHi ≤ thr then 0 else meanHi - thr) + ch.negVal ≤ ch.val)
  else false

/-- A precomputed `bellmanDelta` linear lower bound candidate on a specific cell `c` in `envDelta`. -/
structure DeltaCandCert where
  cellIdx : ℕ
  pLo : ℚ
  z0 : ℚ
  rEff : ℚ
  m0 : ℚ
  mNet : ℚ
  eP : ChernoffCert
  eZ : ChernoffCert
  pCut : ChernoffCert

def checkDeltaCand (D H b k a : ℕ) (envD : PoisEnvCert) (dc : DeltaCandCert) : Bool :=
  let c := envD.cells.getD dc.cellIdx (0, 0, 0, 0)
  let wLo := 2 - dc.pLo
  let pZ1 := cellMeanHi D H b k a 2 envD c / (2 : ℚ) ^ D
  decide (dc.cellIdx < envD.cells.length) &&
  decide (0 ≤ dc.pLo) &&
  decide (0 < wLo) &&
  decide (1261 * wLo ≤ dc.z0) &&
  decide (0 < dc.z0) &&
  decide (1 / (2 : ℚ) ^ 100 ≤ dc.rEff) &&
  decide (dc.rEff ≤ 1) &&
  decide (0 < dc.m0) &&
  decide (dc.m0 = wLo / dc.z0) &&
  decide (dc.rEff / dc.m0 ≤ (2 : ℚ) ^ D) &&
  decide (0 ≤ dc.mNet) &&
  checkChernoff D H b k a 0 envD c dc.pLo true dc.eP &&
  checkChernoff D H b k a 2 envD c dc.z0 true dc.eZ &&
  checkChernoff D H b k a 0 envD c (2 - dc.rEff) false dc.pCut &&
  decide (dc.mNet ≤ (wLo - dc.eP.val) / dc.z0 - (wLo / (dc.z0 * dc.z0)) * dc.eZ.val -
    dc.m0 * (dc.pCut.val + pZ1))

/-- A precomputed threshold table of `ChernoffCert`s over all cells of `envExc`. -/
structure HingeTableCert where
  thr : ℚ
  certs : List ChernoffCert

def checkHingeTable (D H b k a var : ℕ) (env : PoisEnvCert) (tab : HingeTableCert) : Bool :=
  decide (0 ≤ tab.thr) &&
  decide (tab.certs.length = env.cells.length) &&
  ((List.range env.cells.length).all fun i =>
    checkChernoff D H b k a var env (env.cells.getD i (0, 0, 0, 0)) tab.thr true
      (tab.certs.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩))

/-- The cells `lo, …, lo + n - 1` of `checkHingeTable`. A certificate module checks a table in several
declarations (`checkHingeCells_append`, `hingeTables_one_of_cells`): the kernel then holds the terms of
fewer cells at once. -/
def checkHingeCells (D H b k a var : ℕ) (env : PoisEnvCert) (tab : HingeTableCert) (lo n : ℕ) : Bool :=
  (List.range' lo n).all fun i =>
    checkChernoff D H b k a var env (env.cells.getD i (0, 0, 0, 0)) tab.thr true
      (tab.certs.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)

theorem checkHingeCells_append {D H b k a var : ℕ} {env : PoisEnvCert} {tab : HingeTableCert}
    {lo m n : ℕ} (h₁ : checkHingeCells D H b k a var env tab lo m = true)
    (h₂ : checkHingeCells D H b k a var env tab (lo + m) n = true) :
    checkHingeCells D H b k a var env tab lo (m + n) = true := by
  unfold checkHingeCells at *
  rw [← List.range'_append_1, List.all_append, h₁, h₂, Bool.and_self]

/-- A one-table list passes `checkHingeTable` when its table passes the cell ranges `[0, n)`, `n` cells. -/
theorem hingeTables_one_of_cells {D H b k a var : ℕ} {env : PoisEnvCert} {l : List HingeTableCert}
    (n : ℕ) (hl : l.length = 1) (hn : env.cells.length = n)
    (h0 : (decide (0 ≤ (l.getD 0 ⟨0, []⟩).thr) &&
      decide ((l.getD 0 ⟨0, []⟩).certs.length = n)) = true)
    (h : checkHingeCells D H b k a var env (l.getD 0 ⟨0, []⟩) 0 n = true) :
    l.all (checkHingeTable D H b k a var env) = true := by
  match l, hl with
  | [t], _ =>
    subst hn
    simp only [List.getD_cons_zero] at h0 h
    simp only [List.all_cons, List.all_nil, Bool.and_true, checkHingeTable, List.range_eq_range']
    unfold checkHingeCells at h
    rw [h0, h, Bool.true_and]

/-- Certificate for one `x`-interval `[xLo, xHi]`. -/
structure IntervalCert where
  xLo : ℕ
  xHi : ℕ
  useBellman : Bool
  useMulDelta : Bool
  excIdx : ℕ          -- index into `excTabs` (threshold `bStarSc`)
  nearIdx : ℕ         -- index into `nearTabs` (threshold `C_0`, only used when `useBellman`)
  p1Idx : ℕ           -- index into `p1Tabs` (threshold `P_1`, only used when `useBellman`)
  bLo : ℚ             -- lower bound on `budget 0 xLo`
  bHi : ℚ             -- lower bound on `budget 0 xHi` (also used for `B_min ≤ (1-ν)*budget 0 xHi`)
  rCap : ℚ            -- `s_cap = rCap * bHi`
  covCap : ℚ          -- `covCap ≤ 1`
  jDel : ℕ            -- series terms for `expLow` in `bellmanDelta`
  candChoices : List (Option ℕ)  -- per cell in `envDelta.cells`, index into `deltaCands` (or `none` for 0)

def checkInterval (D v H b k a N : ℕ) (envE envD : PoisEnvCert)
    (excTabs nearTabs p1Tabs : List HingeTableCert) (deltaCands : List DeltaCandCert)
    (iv : IntervalCert) : Bool :=
  let S : ℚ := (2 : ℚ) ^ D
  let uLo : ℚ := (iv.xLo : ℚ) / S
  let uHi : ℚ := (iv.xHi : ℚ) / S
  let Mscan := scanMb H b
  let lmaxHi := lmaxB H b iv.xHi
  let denHi : ℚ := S - ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ)
  let lwHi : ℚ := (2 * (Mscan : ℚ) - 1) / ((Mscan : ℚ) * denHi)
  let xlw := (iv.xHi : ℚ) * lwHi
  let binE := expUp xlw 4 64 / (2 : ℚ) ^ (envE.kMax + 1)
  let binD := expUp xlw 4 64 / (2 : ℚ) ^ (envD.kMax + 1)
  let excTab := excTabs.getD iv.excIdx ⟨0, []⟩
  let bStar := excTab.thr
  let cStar := bStar / (1 - bStar / S) - 1
  -- Upper bound on `budget 0 x` for `x ≥ xLo`: `budget 0 x ≤ (1 - uLo) * exp(-uLo) ≤ (1 - uLo) / expLow(uLo)`
  let bLoUb : ℚ := (1 - uLo) / expLow uLo 16 64
  -- Exc ratio
  let excCells := ((List.range envE.cells.length).map fun i =>
    let p := envE.cellP.getD i 0
    let h := (excTab.certs.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).val
    let a0 := h / (S - bStar)
    let lin := (iv.xLo : ℚ) * a0
    let expB := if (iv.xLo : ℚ) * a0 / (1 - a0) < 16 then
        1 - 1 / expUp ((iv.xLo : ℚ) * a0 / (1 - a0)) 4 64 else 1
    p * (if lin ≤ expB then lin else expB)).sum
  let excRest := if bLoUb * envE.restProb ≤ uLo * envE.restP then bLoUb * envE.restProb else uLo * envE.restP
  let excRat := ((bLoUb * excCells + excRest) / (1 - envE.tail) + binE) / (2 * uLo)
  -- Loss ratio `(1 - budget 0 x) / (2 * x * ν)`
  let lossRat := (1 - iv.bLo) / (2 * uLo)
  -- `gNew` and `x * ν * landing * wbar * price` terms (divided by `2 * x * ν`)
  let meanP_mul := envE.meanPTot / (1 - envE.tail) + S * binE
  let meanC_mul := envE.meanCTot / (1 - envE.tail) + (k : ℚ) * S * binE
  let gNewRat := (lwHi / 2) * (meanP_mul + meanC_mul * (if iv.useBellman then iv.bHi / 1261 else 0))
  let price2Rat := (uHi * lwHi / 2) * meanP_mul
  -- Common `probeFactor` / `wMinOf` lower bounds on `[xLo, xHi]`
  let pfLo := 1 - 1 / (S - (iv.xHi : ℚ))
  let wMinArg := (2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)
  let wMinLo := 1 / expUp wMinArg 4 64
  let l0 := (N : ℚ) / (2 : ℚ) ^ b + ((2 * iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S + uHi
  -- Common sanity checks
  let okCommon :=
    decide (1 ≤ iv.xLo) &&
    decide (iv.xLo ≤ iv.xHi) &&
    decide (2 * iv.xHi < 2 ^ D) &&
    decide (iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi + (2 * Mscan - 1) ≤ 2 ^ D) &&
    decide (xlw < 16) &&
    decide (wMinArg < 16) &&
    decide (iv.excIdx < excTabs.length) &&
    decide (0 ≤ bStar) && decide (bStar < S) &&
    decide (0 ≤ cStar) && decide (uLo * cStar < 16) &&
    (decide (cStar ≤ 1) || decide ((1 - uLo) * expUp (uLo * cStar) 4 64 ≤ 1)) &&
    -- `bLo ≤ budget 0 xLo` and `bHi ≤ (1 - 1/S) * budget 0 xHi` (via Bernoulli or `expUp`)
    decide (0 ≤ iv.bLo) &&
    (decide (iv.bLo ≤ (1 - uLo) * (1 - uLo)) ||
      (decide ((iv.xLo : ℚ) / (S - 1) < 16) &&
       decide (iv.bLo * expUp ((iv.xLo : ℚ) / (S - 1)) 10 64 ≤ 1 - uLo))) &&
    decide (0 ≤ iv.bHi) &&
    (decide (iv.bHi ≤ (1 - 1 / S) * (1 - uHi) * (1 - uHi)) ||
      (decide ((iv.xHi : ℚ) / (S - 1) < 16) &&
       decide (iv.bHi * expUp ((iv.xHi : ℚ) / (S - 1)) 10 64 ≤ (1 - 1 / S) * (1 - uHi)))) &&
    decide (0 ≤ iv.covCap) && decide (iv.covCap ≤ 1) &&
    -- All `a0 < 1` in `excCells`
    ((List.range envE.cells.length).all fun i =>
      let h := (excTab.certs.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).val
      decide (h < S - bStar))
  -- Target upper bound on total ratio:
  -- `cHit = 1 - 2^32 / 2^D`, target is `(2*x + 2)*ν`, so we require ratio `≤ (1 - 2^(-40)) * (1 + 1 / xHi)`!
  let targetRat : ℚ := (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ))
  -- `hExtraRate` bound via `nearTab` (`C_0`) and `p1Tab` (`P_1`) (or trivial `C_0 = 0, P_1 = 0` if `nearIdx ≥ nearTabs.length`)
  let useTabs := decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length)
  let nearTab := nearTabs.getD iv.nearIdx ⟨0, []⟩
  let p1Tab := p1Tabs.getD iv.p1Idx ⟨0, []⟩
  let c0Thr := if useTabs then nearTab.thr else 0
  let p1Thr := if useTabs then p1Tab.thr else 0
  let nearHinge :=
    if useTabs then
      let nearCells := ((List.range envE.cells.length).map fun i =>
        envE.cellP.getD i 0 * (nearTab.certs.getD i ⟨0,0,0,0,0,0,0,0,0,0,0⟩).val).sum
      (nearCells + envE.restC) / (1 - envE.tail) + (k : ℚ) * S * binE
    else meanC_mul
  let p1Hinge :=
    if useTabs then
      let p1Cells := ((List.range envE.cells.length).map fun i =>
        envE.cellP.getD i 0 * (p1Tab.certs.getD i ⟨0,0,0,0,0,0,0,0,0,0,0⟩).val).sum
      (p1Cells + envE.restP) / (1 - envE.tail) + S * binE
    else meanP_mul
  let hRat := ((uHi / (2 ^ a : ℚ)) * nearHinge + uHi * p1Hinge) / 2
  let covRat := (iv.covCap / 2) * (uHi * meanP_mul)
  if !iv.useBellman then
    -- Pure `RouteOnlyA` (`large_seedFree_boundOnlyA`): ZERO `covRat`, ZERO `hRat`, ZERO `nearDropRat`!
    okCommon &&
    decide (lossRat + excRat + gNewRat ≤ targetRat)
  else
    let ccArg := ((iv.xHi : ℚ) * ((v + 1 : ℕ) : ℚ)) / (S - ((v + 1 : ℕ) : ℚ))
    let ccLo := 1 / expUp ccArg 4 64
    let dcap := iv.bHi / 1261
    let sCap := iv.rCap * iv.bHi
    -- `bellmanDelta` lower bound on `envD.cells` using `dcap_x = min(deltaCap, x * sCap * ν)`!
    let okCands :=
      decide (iv.candChoices.length = envD.cells.length) &&
      ((List.range envD.cells.length).all fun i =>
        match iv.candChoices.getD i none with
        | none => true
        | some j =>
            let dc := deltaCands.getD j ⟨0, 0, 0, 0, 0, 0, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩⟩
            decide (j < deltaCands.length) && decide (dc.cellIdx = i) && decide (dc.rEff ≤ iv.rCap))
    let dlbPois := ((List.range envD.cells.length).map fun i =>
      match iv.candChoices.getD i none with
      | none => 0
      | some j =>
          let dc := deltaCands.getD j ⟨0, 0, 0, 0, 0, 0, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩⟩
          let arg := ((iv.xHi - 1 : ℕ) : ℚ) / S * (dc.rEff / dc.m0)
          let expF := 1 - 1 / expLow arg iv.jDel 64
          envD.cellPLo.getD i 0 * iv.bHi * dc.mNet * expF).sum
    let dcapRatHi : ℚ := if dcap / (2 * uLo) ≤ sCap / 2 then dcap / (2 * uLo) else sCap / 2
    let dlbPosRat : ℚ := (((iv.xLo - 1 : ℕ) : ℚ) / (iv.xLo : ℚ)) * (dlbPois / (2 * (((iv.xHi - 1 : ℕ) : ℚ) / S)))
    let dlbRat : ℚ :=
      if iv.useMulDelta then
        dlbPosRat / (1 - envD.tail) - dcapRatHi * (envD.tail / (1 - envD.tail) + binD)
      else
        dlbPosRat - dcapRatHi * (envD.tail + binD)
    -- `cNearDrop` bound: `(2^32 / S) * (sCap + 3 * dcap) / 2`
    let nearDropRat := ((2 : ℚ) ^ 32 / S) * (sCap + 3 * dcap) / 2
    okCommon &&
    decide (2 ≤ iv.xLo) &&
    decide (0 < iv.bHi) &&
    decide (0 ≤ iv.rCap) && decide (iv.rCap ≤ 1) &&
    decide (ccArg < 16) &&
    -- `BellmanParams`: `sCap + 3 * dcap ≤ (1/2) * (1 - ν) * pfLo * bHi` and `≤ pfLo * ccLo * bHi`
    decide (sCap + 3 * dcap ≤ (1 / 2 : ℚ) * (1 - 1 / S) * pfLo * iv.bHi) &&
    decide (sCap + 3 * dcap ≤ pfLo * ccLo * iv.bHi) &&
    -- `hExtraRate_le` hypotheses
    decide (l0 + (uHi / (2 ^ a : ℚ)) * c0Thr ≤ iv.covCap) &&
    decide (iv.covCap + sCap + 2 * dcap ≤ wMinLo * pfLo * iv.bHi) &&
    decide (iv.covCap + sCap + 2 * dcap + wMinLo * pfLo * (uHi * p1Thr) ≤ wMinLo * pfLo) &&
    okCands &&
    decide (0 ≤ dlbRat) &&
    decide (lossRat - dlbRat + excRat + covRat + hRat + gNewRat + price2Rat + nearDropRat ≤ targetRat)

/-- Verify that a list of intervals covers `[1, qCut]` contiguously. -/
def checkIntervalsCover (qCut : ℕ) : ℕ → List IntervalCert → Bool
  | cur, [] => decide (qCut < cur)
  | cur, iv :: rest =>
      decide (iv.xLo ≤ cur) && decide (cur ≤ iv.xHi) &&
      checkIntervalsCover qCut (iv.xHi + 1) rest

/-- Complete unified small-budget certificate covering `x ∈ [1, qCut]`. -/
structure UnifiedCert where
  qCut : ℕ
  envExc : PoisEnvCert
  envDelta : PoisEnvCert
  excTabs : List HingeTableCert
  nearTabs : List HingeTableCert
  p1Tabs : List HingeTableCert
  deltaCands : List DeltaCandCert
  intervals : List IntervalCert

def checkUnifiedCert (D v H b k a N : ℕ) (cert : UnifiedCert) : Bool :=
  decide (H ≤ D) &&
  decide (4 ≤ k) &&
  decide (1 ≤ cert.qCut) &&
  checkPoisEnv D H b k a N cert.envExc &&
  checkPoisEnv D H b k a N cert.envDelta &&
  cert.excTabs.all (checkHingeTable D H b k a 0 cert.envExc) &&
  cert.nearTabs.all (checkHingeTable D H b k a 1 cert.envExc) &&
  cert.p1Tabs.all (checkHingeTable D H b k a 0 cert.envExc) &&
  cert.deltaCands.all (checkDeltaCand D H b k a cert.envDelta) &&
  checkIntervalsCover cert.qCut 1 cert.intervals &&
  cert.intervals.all (checkInterval D v H b k a N cert.envExc cert.envDelta
    cert.excTabs cert.nearTabs cert.p1Tabs cert.deltaCands)

theorem list_all_append {α : Type*} {p : α → Bool} {l₁ l₂ : List α}
    (h₁ : l₁.all p = true) (h₂ : l₂.all p = true) : (l₁ ++ l₂).all p = true := by
  simp [List.all_append, h₁, h₂]

theorem checkUnifiedCert_of_parts {D v H b k a N : ℕ} {cert : UnifiedCert}
    (hH : H ≤ D) (hk : 4 ≤ k) (hq : 1 ≤ cert.qCut)
    (hEnvE : checkPoisEnv D H b k a N cert.envExc = true)
    (hEnvD : checkPoisEnv D H b k a N cert.envDelta = true)
    (hExc : cert.excTabs.all (checkHingeTable D H b k a 0 cert.envExc) = true)
    (hNear : cert.nearTabs.all (checkHingeTable D H b k a 1 cert.envExc) = true)
    (hP1 : cert.p1Tabs.all (checkHingeTable D H b k a 0 cert.envExc) = true)
    (hDC : cert.deltaCands.all (checkDeltaCand D H b k a cert.envDelta) = true)
    (hCov : checkIntervalsCover cert.qCut 1 cert.intervals = true)
    (hIvs : cert.intervals.all (checkInterval D v H b k a N cert.envExc cert.envDelta
      cert.excTabs cert.nearTabs cert.p1Tabs cert.deltaCands) = true) :
    checkUnifiedCert D v H b k a N cert = true := by
  simp [checkUnifiedCert, hH, hk, hq, hEnvE, hEnvD, hExc, hNear, hP1, hDC, hCov, hIvs]

end leanSphincs.Security.Unified
