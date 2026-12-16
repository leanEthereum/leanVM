/-
  LeanVM.Pcs.Params.Check

  The check of leanPCS's certificates against its ladder, every entry of the round-by-round
  analysis in natural numbers, passed by every valid shape by kernel evaluation.
-/

module

public import LeanVM.Pcs.Params.Cert
public import LeanVM.Pcs.Params.Table
public import LeanVM.Protocol.ToArkLib.Whir.JohnsonCount
public import Spec.Schemes.LeanPcsVerifier

/-!
# The check of the certificates

For each valid shape `(n, ν_0)`, `pcsCertTable` (written by `scripts/lean-pcs-params/gen.py`,
untrusted) gives one `PcsCert` per level of `ladder n ν_0`. Level `i` is analysed at the degree
`D_i = laneLen_i − 1`, on `n_i = 2^logDomain_i` points, at the threshold `A_i = thrHi`, with the
list bound `L_i = jl n_i A_i D_i` and the exception count `exc_i = excHi`. Every entry of the
analysis is a count over `|E| = 2^192` and is at most `τ = 7 / 2^131 = (1 − 1/8) 2^-128`, that is
the count is at most `τ |E| = 7 · 2^61` (`tauNum`). `pcsShapeOK n ν_0` checks, in natural numbers:

* each level: its certificate is `OK`, has the level's degree and block length, the Johnson gap
  `n D < A²`; the fold `2 L + 2^(ℓ − 1) exc`; the batching `3 L` at level `0`, `L` after;
* each level before the last, with the next one's list `L'`: the out-of-domain point
  `C(L', 2) (logLaneLen + 1)`; the query message with the next batching, after the grind of `q`
  bits, `((A − 1)/n)^t + (t + 1) L'/|E| ≤ 2^q τ`, as `(A − 1)^t 2^192 + (t + 1) L' n^t ≤
  τ |E| 2^q n^t`;
* the last level: `γ*`, `L + exc`; its queries, `(A − 1)^t 2^192 ≤ τ |E| 2^q n^t`;
* level `0`: the commitment's out-of-domain points `C(L₀, 2) (n + 1)`, and `L₀ ≤ 2^12`.

`pcsShapeOK_all`: every valid shape passes, by kernel evaluation.
-/

namespace LeanPcs

open LeanVM LeanVM.Parameters

@[expose] public section

noncomputable section

/-- `τ |E| = 7 · 2^61`: an entry `x / |E|` is at most `τ = 7 / 2^131` when `x ≤ tauNum`. -/
def tauNum : ℕ := 7 * 2 ^ 61

/-- The fallback certificate, never read at a valid shape. -/
def junkCert : PcsCert := ⟨1, 2, 1, 1⟩

/-- The certificates of the levels of the shape `(n, logInvRate)`. -/
def pcsCertsOf (n logInvRate : ℕ) : List PcsCert :=
  ((pcsCertTable.getD (logInvRate - 1) []).getD (n - minVariables) []).map
    fun c ↦ ⟨c.1, c.2.1, c.2.2.1, c.2.2.2⟩

/-- A certificate's list bound, `jl n A D` at the threshold `A = thrHi`. -/
def PcsCert.L (c : PcsCert) : ℕ := LeanVM.Protocol.Whir.jl c.n c.thrHi c.D

/-- A query message's count against `τ |E| 2^q n^t`: `(A − 1)^t 2^192 + Y n^t`, `Y` the next
batching's count (`0` at the last level). -/
def queryOK (c : PcsCert) (t Y : ℕ) : Bool :=
  decide ((c.thrHi - 1) ^ t * 2 ^ 192 + Y * c.n ^ t ≤
    tauNum * 2 ^ Whir.queryGrindingBits * c.n ^ t)

/-- A level's own checks, `batch` the batching's factor: its certificate, the Johnson gap, the
fold and the batching. -/
def levelOK (batch : ℕ) (level : Level) (c : PcsCert) : Bool :=
  decide (c.D = level.laneLen - 1) && decide (c.logN = level.logDomain) && decide c.OK &&
    decide (c.n * c.D < c.thrHi * c.thrHi) &&
    decide (2 * c.L + 2 ^ (level.fold - 1) * c.excHi ≤ tauNum) && decide (batch * c.L ≤ tauNum)

/-- A level before the last, `c'` the next level's certificate: the next out-of-domain point and
the query message with the next batching. -/
def nextOK (level : Level) (c c' : PcsCert) : Bool :=
  decide (c'.L * (c'.L - 1) / 2 * (level.logLaneLen + 1) ≤ tauNum) &&
    queryOK c level.queries ((level.queries + 1) * c'.L)

/-- The last level: `γ*` and the queries. -/
def lastOK (level : Level) (c : PcsCert) : Bool :=
  decide (c.L + c.excHi ≤ tauNum) && queryOK c level.queries 0

/-- The checks of the levels from one on, `batch` its batching's factor. -/
def chainOK (batch : ℕ) : List Level → List PcsCert → Bool
  | [level], [c] => levelOK batch level c && lastOK level c
  | level :: level' :: rest, c :: c' :: cs =>
    levelOK batch level c && nextOK level c c' && chainOK 1 (level' :: rest) (c' :: cs)
  | _, _ => false

/-- **The check of a shape.** -/
def pcsShapeOK (n logInvRate : ℕ) : Bool :=
  match ladder n logInvRate, pcsCertsOf n logInvRate with
  | some levels, c :: cs =>
    chainOK 3 levels (c :: cs) && decide (c.L * (c.L - 1) / 2 * (n + 1) ≤ tauNum) &&
      decide (c.L ≤ 2 ^ 12)
  | _, _ => false

theorem pcsShapeOK_range :
    (List.range' 16 17).all (fun n ↦ (List.range' 1 4).all (pcsShapeOK n)) = true := by
  decide +kernel

/-- **Every valid shape passes.** -/
theorem pcsShapeOK_all (n logInvRate : ℕ) (h : Shape.Valid ⟨n, logInvRate⟩) :
    pcsShapeOK n logInvRate = true := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only [minVariables, maxVariables] at h1 h2 h3 h4
  have hc := List.all_eq_true.1 pcsShapeOK_range n (List.mem_range'_1.2 (by omega))
  exact List.all_eq_true.1 hc logInvRate (List.mem_range'_1.2 (by omega))

end

end
end LeanPcs
