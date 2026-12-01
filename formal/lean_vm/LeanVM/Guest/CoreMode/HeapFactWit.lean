/-
  LeanVM.Guest.CoreMode.HeapFactWit

  The heap check's witnesses on facts: each read's cell written from the few facts its witness cites.
-/

module

public import LeanVM.Guest.CoreMode.HeapFact

/-!
# Witnesses on facts

`heapOkC`'s witness checks (`ptOk`, `rnOk`, `HeapC.lean`) read the whole state; their soundness (`ptRun_ok`,
`runRun_ok`, `hasF_ok`, `subPt_ok`, `HeapCRun.lean`, `HeapCInv.lean`) is restated here on the facts (`HFact`) a
witness cites, each holding, and equalities of monomials that a checker decides arithmetically. Each lemma is one step
of a lean check, in the order of `HeapLoc.lean`'s item kinds:

* a cell of a run: `HFact.w_of_runIdx` (the exponents of the bounds bracket the index), so `w_of_runConst` (constant
  bounds), `w_of_runFact` (a constant lower bound, an order fact `(k, hi)` above the index), `w_of_idx` (any index
  `J`, `c = base · J^S`: `ptIdx`), `w_of_sub` (a residual `sub c R`);
* a run inside a run: `HFact.run_of_cov`, its bounds compared by `LoLe` and `HiLe`, each from one of the checker's
  cases (`loLe_eq`, `loLe_const`, `loLe_succ`; `hiLe_eq`, `hiLe_const`, `hiLe_lt`, `hiLe_pred`, `hiLe_next`,
  `hiLe_constFact`); `run_of_subR` (a residual `subR`);
* a value's monomial: `cellAt_env` (a load's cell), `env_base`, `env_const`, `env_copy`, `env_mul`, `env_congr`;
* order and residual facts: `lt_congr`, `lt_of_term`, `lt_of_res`, `lt_of_arm`, `sub_of_res`, `subR_of_res`;
* a callee's signature at a site: `MsOk` from the words' monomials (`msOk_of`), a post cell or run instantiated
  (`instC`, `instR`) written where its slot form is (`w_of_inst`, `run_of_inst`) and conversely (`inst_of_w`,
  `inst_of_run`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.Exec (Trie)
open LeanVM.Guest.Check (getF setF)

@[expose] public section

/-- **The lower bound of `Q` at or past `R`'s**: where `Q`'s has an exponent, so has `R`'s, not larger. -/
def LoLe (w : ℕ → E) (Q R : PRun) : Prop :=
  ∀ yq, rep (Q.lo.valW w) = some yq → ∃ yr, rep (R.lo.valW w) = some yr ∧ yr ≤ yq

/-- **The upper bound of `Q` at or below `R`'s**: where `Q`'s has an exponent, so has `R`'s, not smaller. -/
def HiLe (w : ℕ → E) (Q R : PRun) : Prop :=
  ∀ yq, rep (Q.hi.valW w) = some yq → ∃ yr, rep (R.hi.valW w) = some yr ∧ yq ≤ yr

section

variable {rd : Reader} {W : K → Prop} {σ : Val}

/-! ## Cells of runs -/

/-- **A cell of a run at an index the bounds' exponents bracket**: written. -/
theorem HFact.w_of_runIdx {R : PRun} (hR : (HFact.run R).Holds rd W σ) {ylo yhi j : ℕ}
    (hl : rep (R.lo.valW (vw σ)) = some ylo) (hh : rep (R.hi.valW (vw σ)) = some yhi) (h1 : ylo ≤ j) (h2 : j < yhi)
    {c : CCell} (hc : c.valW (vw σ) = R.base.valW (vw σ) * ofK (addressOfIndex (R.stride * j))) :
    (HFact.w c).Holds rd W σ := by
  show W (c.addr σ)
  rw [addr_eq, CCell.addrW, hc]
  exact hR _ ⟨ylo, yhi, j, hl, hh, h1, h2, rfl⟩

theorem rep_nil' {w : ℕ → E} {c : CCell} (hb : c.bases = []) (h : c.off < capE) : rep (c.valW w) = some c.off :=
  rep_nil (by rw [hb]; rfl) h

/-- **A cell of a run with constant bounds** (`HLoc` kind `runC`): `c = base · g^(S·j)`, `lo ≤ j < hi`. -/
theorem HFact.w_of_runConst {R : PRun} (hR : (HFact.run R).Holds rd W σ) (hlb : R.lo.bases = [])
    (hhb : R.hi.bases = []) (hcap : R.hi.off < capE) {j : ℕ} (h1 : R.lo.off ≤ j) (h2 : j < R.hi.off) {c : CCell}
    (hc : c = R.base.shift (R.stride * j)) : (HFact.w c).Holds rd W σ :=
  HFact.w_of_runIdx hR (rep_nil' hlb (by omega)) (rep_nil' hhb hcap) h1 h2 (by rw [hc, valW_shift])

/-- **A cell of a run of constant lower bound below an order fact's constant** (`HLoc` kind `runFC`):
`c = base · g^(S·j)`, `lo ≤ j ≤ k`, `(g^k, hi)` a fact. -/
theorem HFact.w_of_runFact {R : PRun} (hR : (HFact.run R).Holds rd W σ) (hlb : R.lo.bases = [])
    {k : ℕ} (hk : k < capE) (hF : (HFact.lt ⟨[], k⟩ R.hi).Holds rd W σ) {j : ℕ} (h1 : R.lo.off ≤ j) (h2 : j ≤ k)
    {c : CCell} (hc : c = R.base.shift (R.stride * j)) : (HFact.w c).Holds rd W σ := by
  obtain ⟨ya, yb, ha, hb, hab⟩ := hF
  rw [rep_const hk, Option.some.injEq] at ha
  exact HFact.w_of_runIdx hR (rep_nil' hlb (by omega)) hb h1 (by omega) (by rw [hc, valW_shift])

/-- **A cell of a run extended by the points before it** (`HLoc` kind `prep`): `c = Q·g^(S·j)`, the run's base
`Q·g^S`, its lower bound the constant `lo ≤ 1`, `j` at most the upper bound's exponent: for `j ≤ lo` one of the
points `Q·g^(S·i)`, `i ≤ lo`, else a cell of the run. -/
theorem HFact.w_of_prep {R : PRun} (hR : (HFact.run R).Holds rd W σ) {Q c : CCell} {lo j yh : ℕ}
    (hlo : R.lo = ⟨[], lo⟩) (hl1 : lo ≤ 1) (hh : rep (R.hi.valW (vw σ)) = some yh) (hj : j ≤ yh)
    (hb : R.base.valW (vw σ) = Q.valW (vw σ) * ofK (addressOfIndex R.stride))
    (hc : c.valW (vw σ) = Q.valW (vw σ) * ofK (addressOfIndex (R.stride * j)))
    (hq : ∀ i ≤ lo, W ((Q.shift (R.stride * i)).addr σ)) : (HFact.w c).Holds rd W σ := by
  show W (c.addr σ)
  by_cases hjl : j ≤ lo
  · have := hq j hjl
    rwa [addr_eq, CCell.addrW, valW_shift, ← hc, ← CCell.addrW, ← addr_eq] at this
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    refine HFact.w_of_runIdx (j := k) hR (by rw [hlo]; exact rep_const (by norm_num [capE]; omega)) hh (by omega)
      (by omega) ?_
    rw [hc, hb, mul_assoc, ← ofK_mul, addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add, Nat.mul_succ,
      Nat.add_comm (R.stride * k)]

/-- **A cell of a run at any index `J`** (`HLoc` kind `idx`, `ptIdx`): `c = base · J^S` as words, `J` below the upper
bound by a fact, past the lower one (`g^0`, `J` itself, or a fact `(lo, J·g)`). -/
theorem HFact.w_of_idx {R : PRun} (hR : (HFact.run R).Holds rd W σ) {c J : CCell}
    (hc : c.valW (vw σ) = (R.base.mul (J.pow R.stride)).valW (vw σ)) (hJ : (HFact.lt J R.hi).Holds rd W σ)
    (hlo : (R.lo.bases = [] ∧ R.lo.off = 0) ∨ R.lo.valW (vw σ) = J.valW (vw σ) ∨
      (HFact.lt R.lo (J.shift 1)).Holds rd W σ) : (HFact.w c).Holds rd W σ := by
  obtain ⟨yj, yhi, hyj, hyhi, hab⟩ := hJ
  have hcap := (rep_spec hyhi).1
  obtain ⟨ylo, hylo, hle⟩ : ∃ ylo, rep (R.lo.valW (vw σ)) = some ylo ∧ ylo ≤ yj := by
    rcases hlo with ⟨h4, h5⟩ | h4 | h4
    · refine ⟨0, ?_, Nat.zero_le _⟩
      have := rep_nil' (w := vw σ) h4 (by rw [h5]; norm_num [capE])
      rwa [h5] at this
    · exact ⟨yj, by rw [h4]; exact hyj, le_rfl⟩
    · obtain ⟨yl, yj1, hyl, hyj1, hlt⟩ := h4
      rw [valW_shift, rep_succ hyj (by omega), Option.some.injEq] at hyj1
      exact ⟨yl, hyl, by omega⟩
  refine HFact.w_of_runIdx hR hylo hyhi hle hab ?_
  rw [hc, valW_mul, valW_pow, (rep_spec hyj).2, ← ofK_pow, addressOfIndex, addressOfIndex, ← pow_mul, mul_comm yj]

/-- **A cell a residual places in a written run** (`HLoc` kind `sub`). -/
theorem HFact.w_of_sub {c : CCell} {R : PRun} (hs : (HFact.sub c R).Holds rd W σ) (hR : (HFact.run R).Holds rd W σ) :
    (HFact.w c).Holds rd W σ :=
  hR _ hs

/-- A precondition of the function (`HLoc` kind `pre`): written where the preconditions are. -/
theorem HFact.w_of_pre {H : HCert} (hpre : ∀ c ∈ H.sig.pre, W (c.addr σ)) {c : CCell} (hc : c ∈ H.sig.pre) :
    (HFact.w c).Holds rd W σ :=
  hpre c hc

/-! ## Runs inside runs -/

/-- **A run inside a written run** (`HLoc` kind `cov`, `runRun`): the same base and stride, its bounds within. -/
theorem HFact.run_of_cov {Q R : PRun} (hR : (HFact.run R).Holds rd W σ) (hb : Q.base.valW (vw σ) = R.base.valW (vw σ))
    (hS : Q.stride = R.stride) (hlo : LoLe (vw σ) Q R) (hhi : HiLe (vw σ) Q R) : (HFact.run Q).Holds rd W σ := by
  rintro x ⟨ql, qh, j, hql, hqh, h1, h2, hx⟩
  obtain ⟨rl, hrl, hl⟩ := hlo ql hql
  obtain ⟨rh, hrh, hh⟩ := hhi qh hqh
  rw [hb, hS] at hx
  exact hR x ⟨rl, rh, j, hrl, hrh, by omega, by omega, hx⟩

/-- **A run a residual places in a written run** (`subR`). -/
theorem HFact.run_of_subR {Q R : PRun} (hs : (HFact.subR Q R).Holds rd W σ) (hR : (HFact.run R).Holds rd W σ) :
    (HFact.run Q).Holds rd W σ :=
  fun x hx ↦ hR x (hs x hx)

variable {w : ℕ → E} {Q R : PRun}

/-- Lower bound `0`: the same word. -/
theorem loLe_eq (h : Q.lo.valW w = R.lo.valW w) : LoLe w Q R := fun yq hq ↦ ⟨yq, h ▸ hq, le_rfl⟩

/-- Lower bound `1`: both constant, `R`'s not larger, `Q`'s below `2^62`. -/
theorem loLe_const (hq : Q.lo.bases = []) (hr : R.lo.bases = []) (hle : R.lo.off ≤ Q.lo.off) (hc : Q.lo.off < capE) :
    LoLe w Q R := fun yq hyq ↦ by
  rw [rep_nil' hq hc, Option.some.injEq] at hyq
  exact ⟨R.lo.off, rep_nil' hr (by omega), by omega⟩

/-- Lower bound `2`: `Q`'s is `R`'s times `g`, and `(R.lo, R.hi)` a fact. -/
theorem loLe_succ (hq : Q.lo.valW w = (R.lo.shift 1).valW w) (hF : LtF w R.lo R.hi) : LoLe w Q R := fun yq hyq ↦ by
  obtain ⟨yl, yh, hyl, hyh, hlt⟩ := hF
  have hcap := (rep_spec hyh).1
  rw [hq, valW_shift, rep_succ hyl (by omega), Option.some.injEq] at hyq
  exact ⟨yl, hyl, by omega⟩

/-- Upper bound `0`: the same word. -/
theorem hiLe_eq (h : Q.hi.valW w = R.hi.valW w) : HiLe w Q R := fun yq hq ↦ ⟨yq, h ▸ hq, le_rfl⟩

/-- Upper bound `1`: both constant, `Q`'s not larger, `R`'s below `2^62`. -/
theorem hiLe_const (hq : Q.hi.bases = []) (hr : R.hi.bases = []) (hle : Q.hi.off ≤ R.hi.off) (hc : R.hi.off < capE) :
    HiLe w Q R := fun yq hyq ↦ by
  rw [rep_nil' hq (by omega), Option.some.injEq] at hyq
  exact ⟨R.hi.off, rep_nil' hr hc, by omega⟩

/-- Upper bound `2`: `(Q.hi, R.hi)` a fact. -/
theorem hiLe_lt (hF : LtF w Q.hi R.hi) : HiLe w Q R := fun yq hyq ↦ by
  obtain ⟨a, b, ha, hb, hab⟩ := hF
  rw [hyq, Option.some.injEq] at ha
  exact ⟨b, hb, by omega⟩

/-- Upper bound `3`: `Q`'s is `P·g` and `(P, R.hi)` a fact. -/
theorem hiLe_pred {P : CCell} (hq : Q.hi.valW w = (P.shift 1).valW w) (hF : LtF w P R.hi) : HiLe w Q R :=
  fun yq hyq ↦ by
  obtain ⟨a, b, ha, hb, hab⟩ := hF
  have hcap := (rep_spec hb).1
  rw [hq, valW_shift, rep_succ ha (by omega), Option.some.injEq] at hyq
  exact ⟨b, hb, by omega⟩

/-- Upper bound `4`: `(Q.hi, R.hi·g)` a fact. -/
theorem hiLe_next (hF : LtF w Q.hi (R.hi.shift 1)) : HiLe w Q R := fun yq hyq ↦ by
  obtain ⟨a, b, ha, hb, hab⟩ := hF
  rw [hyq, Option.some.injEq] at ha
  exact ⟨b - 1, rep_of_shift hb (by omega), by omega⟩

/-- Upper bound `5`: `Q`'s a constant `≤ k + 1`, `(g^k, R.hi)` a fact. -/
theorem hiLe_constFact (hq : Q.hi.bases = []) (hc : Q.hi.off < capE) {k : ℕ} (hk : k < capE) (hle : Q.hi.off ≤ k + 1)
    (hF : LtF w ⟨[], k⟩ R.hi) : HiLe w Q R := fun yq hyq ↦ by
  obtain ⟨a, b, ha, hb, hab⟩ := hF
  rw [rep_const hk, Option.some.injEq] at ha
  rw [rep_nil' hq hc, Option.some.injEq] at hyq
  exact ⟨b, hb, by omega⟩

end

section

variable {rd : Reader} {W : K → Prop} {σ : Val}

/-! ## Values' monomials -/

/-- **A load's cell**: `p·g^off`, `p`'s monomial `m`, is the cell `m·g^off` (`HLoc` kind `load`). -/
theorem cellAt_env {k : ℕ} {m : CCell} (h : (HFact.env k m).Holds rd W σ) (off : ℕ) :
    cellAt σ (V.n k) off = (m.shift off).addr σ := by
  have h' : σ (V.n k) = m.val σ := h
  rw [addr_eq, CCell.addrW, valW_shift, ← val_eq, ← h', cellAt, limb0_mul_ofK]

/-- The word of an environment row's monomial. -/
theorem HFact.env_valW {k : ℕ} {m : CCell} (h : (HFact.env k m).Holds rd W σ) : vw σ k = m.valW (vw σ) := by
  rw [← val_eq]; exact h

theorem HFact.env_of_valW {k : ℕ} {m : CCell} (h : vw σ k = m.valW (vw σ)) : (HFact.env k m).Holds rd W σ := by
  show σ (V.n k) = m.val σ
  rw [val_eq]; exact h

/-- **A value is its own base** (`HLoc` kind `base`). -/
theorem HFact.env_base (k : ℕ) : (HFact.env k (baseC k)).Holds rd W σ := HFact.env_of_valW (valW_baseC k).symm

/-- **A constant** `g^n` (`HLoc` kind `const`). -/
theorem HFact.env_const {k n : ℕ} (h : σ (V.n k) = ofK (addressOfIndex n)) : (HFact.env k ⟨[], n⟩).Holds rd W σ :=
  HFact.env_of_valW (by rw [valW_const]; exact h)

/-- **A copy** (`HLoc` kind `copy`). -/
theorem HFact.env_copy {d s : ℕ} {m : CCell} (h : σ (V.n d) = σ (V.n s)) (hs : (HFact.env s m).Holds rd W σ) :
    (HFact.env d m).Holds rd W σ :=
  h.trans hs

/-- **A product** (`HLoc` kind `mul`): the monomial `m` of the product's word, by the product row. -/
theorem HFact.env_mul {d a b : ℕ} {ma mb m : CCell} (h : σ (V.n d) = σ (V.n a) * σ (V.n b))
    (ha : (HFact.env a ma).Holds rd W σ) (hb : (HFact.env b mb).Holds rd W σ)
    (hm : m.valW (vw σ) = (ma.mul mb).valW (vw σ)) : (HFact.env d m).Holds rd W σ :=
  HFact.env_of_valW (by rw [hm, valW_mul, ← (HFact.env_valW ha), ← (HFact.env_valW hb)]; exact h)

/-- An environment row by another monomial of the same word. -/
theorem HFact.env_congr {k : ℕ} {m m' : CCell} (h : (HFact.env k m).Holds rd W σ)
    (he : m.valW (vw σ) = m'.valW (vw σ)) :
    (HFact.env k m').Holds rd W σ :=
  HFact.env_of_valW ((HFact.env_valW h).trans he)

/-- **An index's monomial** (`idxF`) by an environment row. -/
theorem idxC_valW_env {k : ℕ} {m : CCell} (h : (HFact.env k m).Holds rd W σ) :
    (idxC (.val k)).valW (vw σ) = m.valW (vw σ) := by
  rw [idxC, valW_baseC]; exact (HFact.env_valW h)

/-! ## Order and residual facts -/

theorem HFact.lt_congr {a b a' b' : CCell} (h : (HFact.lt a b).Holds rd W σ) (ha : a.valW (vw σ) = a'.valW (vw σ))
    (hb : b.valW (vw σ) = b'.valW (vw σ)) : (HFact.lt a' b').Holds rd W σ :=
  (ltF_congr ha hb).mp h

/-- **A termination fact** of the function (`HLoc` kind `fact`): its sides' words given. -/
theorem HFact.lt_of_term {sigOf : FnId → HSig} {H : HCert} {f : Fn} {X : CX} (hX : XOk sigOf H rd f σ X)
    {p : CIdx × CIdx} (hp : p ∈ H.sig.term) {a b : CCell} (ha : (idxC p.1).valW (vw σ) = a.valW (vw σ))
    (hb : (idxC p.2).valW (vw σ) = b.valW (vw σ)) : (HFact.lt a b).Holds rd W σ :=
  (ltF_congr ha hb).mp (hX.term p hp)

/-- **A residual order fact** at the site (`HLoc` kind `fact`). -/
theorem HFact.lt_of_res {sigOf : FnId → HSig} {H : HCert} {f : Fn} {X : CX} (hX : XOk sigOf H rd f σ X) {i : ℕ}
    {x y : CIdx} (hr : resAt X i = some (.lt x y)) {a b : CCell} (ha : (idxC x).valW (vw σ) = a.valW (vw σ))
    (hb : (idxC y).valW (vw σ) = b.valW (vw σ)) : (HFact.lt a b).Holds rd W σ :=
  (ltF_congr ha hb).mp (resAt_ok (r := .lt x y) hX hr)

/-- **The facts of a selector's arm** (`HLoc` kind `fact`): under `x = g^j`, `x`'s monomial `m` has exponent `j`
(`expFacts`), and `m`'s base `j - t` (`baseFacts`). -/
theorem HFact.lt_of_arm {x j : ℕ} {m : CCell} (hc : (HFact.cond (.arm x j)).Holds rd W σ)
    (he : (HFact.env x m).Holds rd W σ) : ∀ p ∈ expFacts m j ++ baseFacts m j, (HFact.lt p.1 p.2).Holds rd W σ := by
  have hm : m.valW (vw σ) = ofK (addressOfIndex j) := (HFact.env_valW he).symm.trans hc
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  exacts [expFacts_ok hm p hp, baseFacts_ok hm p hp]

/-- **A residual `sub`** as a fact on the pass's monomials. -/
theorem HFact.sub_of_res {c : CCell} {r : CRun} (h : CRes.Holds σ (.sub c r)) {c' : CCell} {R : PRun}
    (hc : c'.valW (vw σ) = c.valW (vw σ)) (hb : R.base = r.base) (hS : R.stride = r.stride)
    (hl : R.lo.valW (vw σ) = (idxC r.lo).valW (vw σ)) (hh : R.hi.valW (vw σ) = (idxC r.hi).valW (vw σ)) :
    (HFact.sub c' R).Holds rd W σ := by
  show RunSet _ _ _ _ _ (c'.addr σ)
  rw [addr_eq, CCell.addrW, hc, ← CCell.addrW, hS, runSet_congr (by rw [hb]) hl hh]
  exact h

/-- **A residual `subR`** as a fact on the pass's runs. -/
theorem HFact.subR_of_res {q r : CRun} (h : CRes.Holds σ (.subR q r)) {Q R : PRun}
    (hQ : Q.base = q.base ∧ Q.stride = q.stride ∧ Q.lo.valW (vw σ) = (idxC q.lo).valW (vw σ) ∧
      Q.hi.valW (vw σ) = (idxC q.hi).valW (vw σ))
    (hR : R.base = r.base ∧ R.stride = r.stride ∧ R.lo.valW (vw σ) = (idxC r.lo).valW (vw σ) ∧
      R.hi.valW (vw σ) = (idxC r.hi).valW (vw σ)) : (HFact.subR Q R).Holds rd W σ := fun x hx ↦ by
  obtain ⟨b1, s1, l1, h1⟩ := hQ
  obtain ⟨b2, s2, l2, h2⟩ := hR
  rw [s2, runSet_congr (by rw [b2]) l2 h2]
  rw [s1, runSet_congr (by rw [b1]) l1 h1] at hx
  exact h x hx

/-! ## A callee's signature at a site -/

/-- **The slot monomials of words**: `ms[i]` the monomial of the `i`-th word. -/
theorem msOk_of : ∀ {ms : List CCell} {ws : List E}, List.Forall₂ (fun m x ↦ m.valW (vw σ) = x) ms ws →
    MsOk (vw σ) ms (slotW ws)
  | [], [], _, b, m, hm => by cases hm
  | m :: ms, x :: ws, .cons h1 h2, b, m', hm => by
    cases b with
    | zero => cases hm; exact h1
    | succ b => exact msOk_of h2 b m' hm

/-- **A signature cell written at the slots' words gives its instance written** (a callee's `post`). -/
theorem HFact.w_of_inst {ms : List CCell} {ws : List E} (hms : MsOk (vw σ) ms (slotW ws)) {c c' : CCell}
    (hi : instC ms c = some c') (hw : W (c.addrW (slotW ws))) : (HFact.w c').Holds rd W σ := by
  show W (c'.addr σ)
  rwa [addr_eq, CCell.addrW, instC_ok hms hi]

/-- **An instance written gives the signature cell written at the slots' words** (a callee's `pre`). -/
theorem HFact.inst_of_w {ms : List CCell} {ws : List E} (hms : MsOk (vw σ) ms (slotW ws)) {c c' : CCell}
    (hi : instC ms c = some c') (hw : (HFact.w c').Holds rd W σ) : W (c.addrW (slotW ws)) := by
  have hw' : W (c'.addr σ) := hw
  rwa [addr_eq, CCell.addrW, instC_ok hms hi] at hw'

/-- **A signature run written at the slots' words gives its instance written.** -/
theorem HFact.run_of_inst {ms : List CCell} {ws : List E} (hms : MsOk (vw σ) ms (slotW ws)) {r : CRun} {q : PRun}
    (hi : instR ms r = some q) (hw : r.F W (slotW ws)) : (HFact.run q).Holds rd W σ :=
  (instR_runF hms hi).mpr hw

/-- **An instance run written gives the signature run written at the slots' words.** -/
theorem HFact.inst_of_run {ms : List CCell} {ws : List E} (hms : MsOk (vw σ) ms (slotW ws)) {r : CRun} {q : PRun}
    (hi : instR ms r = some q) (hw : (HFact.run q).Holds rd W σ) : r.F W (slotW ws) :=
  (instR_runF hms hi).mp hw

end

end

end LeanVM.Guest.CoreMode
