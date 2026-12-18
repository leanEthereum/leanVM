module

public import LeanVM.Pcs.Params.Table
public import LeanVM.Protocol.Whir.Params.Cert
public import LeanVM.Protocol.ToArkLib.Whir.JohnsonCount
public import Spec.Schemes.LeanPcsVerifier

/-!
# The check of the certificates

leanPCS's opening is leanVM's WHIR opening, so a level's code is leanVM's and its certificate is
leanVM's `Cert` (`LeanVM.Protocol.Whir.Params.Cert`). For each valid shape `(n, ν_0)`,
`pcsCertTable` (written by `scripts/lean-pcs-params/gen.py`, untrusted) gives one certificate per
level of `ladder n ν_0`. Level `i` is analysed at the degree `D_i = 2^(κ_i) − 1`, `κ_i` the
variables left after its folds, on `n_i = 2^(κ_i + ν_i)` points, at the threshold `A_i = thrHi`,
with the list bound `L_i = jl n_i A_i D_i` and the exception count `exc_i = excHi`. Every entry of
the analysis is a count over `|E| = 2^192` and is at most `2^-securityBits`, a ground message's
after its grind. `pcsShapeOK n ν_0` checks, in natural numbers:

* each level: its certificate is `OK`, the ladder's arithmetic (`κ_i + ℓ_i = κ_(i−1)`, the rate,
  `κ + ν ≤ 64`, at least one fold), the Johnson gap `n D < A²`, a fold grind of at most `16` bits;
  the fold of the interleaved code after its grind of `g` bits, `2 L + exc ≤ 2^g |E| / 2^160`,
  with no factor for its lanes; its queries after their grind of `q` bits,
  `((A − 1)/n)^t ≤ 2^q / 2^160`;
* each level before the last, with the next one's list `L'`: the query message with the next
  batching, `((A − 1)/n)^t + (t + 1) L'/|E| ≤ 2^q / 2^160`, and the next level's out-of-domain
  point, `C(L', 2) κ`;
* level `0`: its rate is the shape's, it folds the `2^6` lanes, its list is at most `2^11`, the
  batching of the claim with the out-of-domain claim, `L₀`, and a coordinate of the commitment's
  out-of-domain point, `C(L₀, 2) + L₀`.

`pcsShapeOK_all`: every valid shape passes, by kernel evaluation.
-/

namespace LeanPcs

open LeanVM LeanVM.Parameters
open LeanVM.Protocol.Whir (jl)
open LeanVM.Protocol.Whir.Params (Cert)

@[expose] public section

noncomputable section

/-- The fallback certificate, never read at a valid shape. -/
def junkCert : Cert := ⟨1, 1, 2 ^ 20, 2 ^ 39⟩

/-- The certificates of the levels of the shape `(n, logInvRate)`. -/
def pcsCertsOf (n logInvRate : ℕ) : List Cert :=
  ((pcsCertTable.getD (logInvRate - 1) []).getD (n - minVariables) []).map
    fun c ↦ ⟨c.1, c.2.1, c.2.2.1, c.2.2.2⟩

/-- A level's list bound, `jl n A D` at the threshold `A = thrHi` and the degree `D = 2^κ − 1`. -/
def listOf (c : Cert) : ℕ := jl c.n c.thrHi c.D

/-- One level's checks against its ladder level, `κprev` the variables before its folds. -/
def levelChecks (κprev : ℕ) (c : Cert) (level : Level) : Bool :=
  decide c.OK && decide (c.κ + level.whir.fold = κprev) &&
    decide (level.whir.logInvRate = c.R) && decide (c.κ + c.R ≤ 64) &&
    decide (1 ≤ level.whir.fold) && decide (c.n * c.D < c.thrHi * c.thrHi) &&
    decide (level.foldGrindingBits ≤ 16) &&
    decide ((2 * listOf c + c.excHi) * 2 ^ (securityBits - level.foldGrindingBits) ≤ 2 ^ 192) &&
    decide ((c.thrHi - 1) ^ level.whir.queries * 2 ^ (securityBits - Whir.queryGrindingBits) ≤
      c.n ^ level.whir.queries)

/-- The levels' checks, and between consecutive levels the query message with the next batching
and the out-of-domain point. -/
def chainChecks : ℕ → List Cert → List Level → Bool
  | κprev, [c], [level] => levelChecks κprev c level
  | κprev, c :: c' :: rest, level :: level' :: levels =>
    levelChecks κprev c level &&
      decide (((c.thrHi - 1) ^ level.whir.queries * 2 ^ 192 + (level.whir.queries + 1) *
          listOf c' * c.n ^ level.whir.queries) * 2 ^ (securityBits - Whir.queryGrindingBits) ≤
        c.n ^ level.whir.queries * 2 ^ 192) &&
      decide ((listOf c').choose 2 * c.κ * 2 ^ securityBits ≤ 2 ^ 192) &&
      decide (1 ≤ c.κ) && chainChecks c.κ (c' :: rest) (level' :: levels)
  | _, _, _ => false

/-- **The check of a shape.** -/
def pcsShapeOK (n logInvRate : ℕ) : Bool :=
  match ladder n logInvRate, pcsCertsOf n logInvRate with
  | some levels, c :: rest =>
    chainChecks n (c :: rest) levels && decide (c.R = logInvRate) &&
      decide (levels.head?.map (·.whir.fold) = some Whir.initialFold) &&
      decide (listOf c ≤ 2 ^ 11) && decide (listOf c * 2 ^ securityBits ≤ 2 ^ 192) &&
      decide (((listOf c).choose 2 + listOf c) * 2 ^ securityBits ≤ 2 ^ 192)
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
