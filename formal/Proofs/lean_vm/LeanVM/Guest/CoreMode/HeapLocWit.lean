/-
  LeanVM.Guest.CoreMode.HeapLocWit

  What the lean heap walk's items at a position establish: each witness's cell or run written, a product's factors,
  and so each needed signature cell and run at the statement's slots.
-/

module

import LeanVM.Guest.CoreMode.HeapLocCall
import LeanVM.Guest.CoreMode.HeapLocFact
public import LeanVM.Guest.CoreMode.HeapLocSig
public import LeanVM.Guest.CoreMode.HeapLocStep
import LeanVM.Guest.CoreMode.HeapLocSpec
import LeanVM.Parameters.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Witnesses

`ExObl`: what the items after an expectation establish at `q` (`steps_obl`), given the rows live there, the branch
conditions and residuals (`PathOk`) and the site's guard (`Gd`): a witness's cell written (`witAt_w`: kinds 0 to 5,
`witItem_w`, kind 4 through a residual, `sub_w`; kind 18 among a residual's cells; kind 30 past the word at a pointer
run's cell, in its offset range (`QR`) or at a pointer fact's, `pfr_parts`; kind 31 a cell of a run or a point before
it, `prep_w`, or the point after it, `app_w`; kind 3 a cell of a run witnessed next, `der_in`), a run written
(`witRV_obl`: kind 6, `cov_run`; kind 27 point by point, `ptsEx_obl`, `pts_obl`, or empty; kind 18 inside a derived run,
split, merged, `runs_obl`, or rebased), a cell of a pointer run (`.mem`), a pointer fact (kind 12, `pf_obl`), a pointer
run (kind 26, its offsets `offsK`; kind 27 cell by cell, `ptsPEx_obl`, `ptsP_obl`), a product's word its factors' (kind
23). So each point, run, pointer fact and pointer run a statement needs is written at its slots (`steps_pre`, a needed
pointer run's offsets by `qNeed_spec`).
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq_eq)

@[expose] public noncomputable section

/-- **What a site's witnesses rest on** besides its live rows: the branch conditions of the frames around it, the
residuals. -/
def PathOk (g : G) (S : Sem) (fs : List Fr) : Prop :=
  (∀ cd ∈ pathG g fs, cd.Holds S.σ) ∧ ∀ r ∈ g.res, r.Holds S.σ

/-- **What the items after an expectation establish** at `q`. -/
def ExObl (T : Tabs) (S : Sem) (q : ℕ) : Ex → Prop
  | .wit c => S.Hd (.w (dec T c)) q
  | .witR c0 S' lo hi nx => S.Hd (.run ⟨dec T c0, S', dec T lo, dec T hi⟩) q ∧ ExObl T S q nx
  | .witQ c0 S' lo hi k => ∀ a, RunSet (vw S.σ) (dec T c0) S' (dec T lo) (dec T hi) a →
      k < 4503599627370496 ∧ ∀ x, PtrSet S.rd a (offsK k) x → S.W q x
  | .pts c S' n nx => (∀ j < n, S.W q (((dec T c).shift (S' * j)).addr S.σ)) ∧ ExObl T S q nx
  | .ptsP c S' n k => ∀ j < n, k < 1048576 ∧
      ∀ x, PtrSet S.rd (((dec T c).shift (S' * j)).addr S.σ) (List.range k) x → S.W q x
  | .cells l nx => (∀ cc ∈ l, S.W q (cc.addrW (vw S.σ))) ∧ ExObl T S q nx
  | .mem c r nx => (r < T.nQ ∧ live (lane T.Q (6 * r + 5)) q = true ∧
      RunSet (vw S.σ) (qrOf T r).base (qrOf T r).stride (qrOf T r).lo (qrOf T r).hi ((dec T c).addr S.σ)) ∧
      ExObl T S q nx
  | .fac l acc fin nx => (dec T fin).valW (vw S.σ) = (dec T acc).valW (vw S.σ) * facW S.σ l ∧ ExObl T S q nx
  | .runs c S' lo hi d n nx => (∀ i < n, S.Hd (.run ⟨(dec T c).shift (d * i), S', dec T lo, dec T hi⟩) q) ∧
      ExObl T S q nx
  | _ => True

variable {g : G} {S : Sem} {q : ℕ}

theorem exObl_cellsEx {l : List CCell} {nx : Ex} (h : ExObl g.T S q (cellsEx l nx)) :
    (∀ cc ∈ l, S.W q (cc.addrW (vw S.σ))) ∧ ExObl g.T S q nx := by
  unfold cellsEx at h
  split at h
  · exact ⟨fun _ h ↦ (by cases h), h⟩
  · exact h

/-- **A cell in a residual's run** (kind 4, `subJ`): the run of `R[r1]`, live, holds the cell `c` where the residual
does. -/
theorem sub_w (h0 : B0 g.T) (hG : GoodAt g.T S q) {fs : List Fr} (hpo : PathOk g S fs) {x : ℕ}
    (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q) (hk : x % 32 = 4) (hv : fld x 301 16 = 0)
    (hJ : subJ g (pathG g fs) x = true) : S.Hd (.w (dec g.T (fld x 25 18446744073709551616))) q := by
  have h := item_wit hIx (by omega)
  rw [hk] at h
  unfold witItem at h
  simp only [show Nat.beq 4 0 = false from rfl, show Nat.beq 4 1 = false from rfl, show Nat.beq 4 6 = false from rfl,
    show Nat.beq 4 2 = false from rfl, show Nat.beq 4 3 = false from rfl, show Nat.beq 4 4 = true from rfl, hv,
    show Nat.beq 0 1 = false from rfl, bseq, Bool.false_and, natSeq_eq, runLane,
    Bool.and_eq_true] at h
  obtain ⟨⟨hr1, hlv⟩, hlo, hhi⟩ := h
  unfold subJ at hJ
  split at hJ
  · rename_i r hr
    split at hJ
    · rename_i cc qr hu
      simp only [natSeq_eq, Bool.and_eq_true] at hJ
      obtain ⟨⟨⟨⟨hc, hb⟩, hs⟩, hil⟩, hih⟩ := hJ
      have hres := unU_ok hpo.1 hu (hpo.2 r (resAt_mem hr))
      have hR := hG.R _ (blt_t hr1) (hxq ▸ hlv)
      refine hR _ ?_
      rw [addr_eq, CCell.addrW, valW_cellV hc]
      have := (runSet_congr (valW_cellV hb S.σ).symm (side_idx h0 hG.E (hxq ▸ hlo) hil)
        (side_idx h0 hG.E (hxq ▸ hhi) hih) (S := qr.stride)).mp hres
      rw [← beq_t hs] at this
      exact this
    · cases hJ
  · cases hJ

/-- **A read's witness** (`witOne`): the cell `cw` written at `q`. -/
theorem witOne_w (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr} (hpo : PathOk g S fs)
    {x cw : ℕ} (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q) (hg : GdX S (x % 32) x)
    (h : witOne g fs x cw = true) : S.Hd (.w (dec g.T cw)) q := by
  unfold witOne at h
  simp only [natSeq_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hk, hv⟩, hc⟩, h4⟩ := h
  rw [← beq_t hc]
  by_cases e4 : x % 32 = 4
  · rcases h4 with h4 | h4
    · exact absurd e4 (beq_f h4)
    · exact sub_w h0 hG hpo hIx hxq e4 (beq_t hv) h4
  · subst hxq
    exact witItem_w h0 hp hG (blt_t hk) e4 hg (beq_t hv) (item_wit hIx (blt_t hk |>.trans (by norm_num)))

/-- **A cell of a run extended by the points before it** (kind 31, `dPrep`): the run `R[r1]` live, the points before
it written (`hq`, its witnesses' obligation), under the item's guard. -/
theorem prep_w (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {x : ℕ} (hIx : item g.T x = true)
    (hxq : fld x 5 1048576 = q) (hk : x % 32 = 31) (hv : fld x 301 16 ≠ 3) (hg : Gd S (fld x 305 18446744073709551616))
    (hq : ∀ j < kif (Nat.beq (fld x 301 16) 2) 2 1, S.W q (((dec g.T (lane g.T.R (5 * fld x 89 1048576) -
      lane g.T.R (5 * fld x 89 1048576 + 1))).shift (lane g.T.R (5 * fld x 89 1048576 + 1) * j)).addr S.σ)) :
    S.Hd (.w (dec g.T (fld x 25 18446744073709551616))) q := by
  subst hxq
  have hd := def_prep (item_k hIx hk (by omega)) hv
  simp only [dPrep, natSeq_eq, Bool.and_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨⟨hr1, hlv⟩, hlo⟩, hS⟩, hM⟩, ho⟩, hJ⟩ := hd
  have hS := ble_t hS
  simp only [nmod] at hS
  have hR := hG.R _ (blt_t hr1) hlv
  have hb : (dec g.T (lane g.T.R (5 * fld x 89 1048576))).valW (vw S.σ) =
      (dec g.T (lane g.T.R (5 * fld x 89 1048576) - lane g.T.R (5 * fld x 89 1048576 + 1))).valW (vw S.σ) *
        ofK (addressOfIndex (lane g.T.R (5 * fld x 89 1048576 + 1))) := by
    have hpl : plus (lane g.T.R (5 * fld x 89 1048576) - lane g.T.R (5 * fld x 89 1048576 + 1))
        (lane g.T.R (5 * fld x 89 1048576 + 1)) (lane g.T.R (5 * fld x 89 1048576)) = true := by
      simp only [plus, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, nadd, nmod]; omega
    rw [dec_plus hpl, valW_shift]
  have hc := valW_isM hp hM (by have := beq_t ho; simp only [nmod, nadd, nsub, nmul] at this ⊢; omega) (vw S.σ)
  obtain ⟨yj, yh, hyj, hyh, hle⟩ : ∃ yj yh, rep ((dec g.T (fld x 169 18446744073709551616)).valW (vw S.σ)) = some yj ∧
      rep ((dec g.T (lane g.T.R (5 * fld x 89 1048576 + 3))).valW (vw S.σ)) = some yh ∧ yj ≤ yh := by
    rcases kif_t hJ with ⟨-, hJ⟩ | ⟨-, hJ⟩
    · simp only [Bool.and_eq_true] at hJ
      have hF := hG.lt hJ.2 hg
      rw [nadd, dec_succ (nc_of hJ.1)] at hF
      obtain ⟨ya, yb, ha, hb', hab⟩ := hF
      exact ⟨ya, yb - 1, ha, rep_of_shift hb' (by omega), by omega⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at hJ
      obtain ⟨⟨⟨hid, hoff⟩, hexh⟩, hexj⟩ := hJ
      obtain ⟨yh, hyh⟩ := hG.exp h0 hexh hg
      obtain ⟨yj, hyj⟩ : ∃ yj, rep ((dec g.T (fld x 169 18446744073709551616)).valW (vw S.σ)) = some yj := by
        rcases hexj with he | he
        · rw [beq_t he]; exact ⟨yh, hyh⟩
        · exact hG.exp h0 he hg
      refine ⟨yj, yh, hyj, hyh, ?_⟩
      have hoff := ble_t hoff
      simp only [nmod, ndiv] at hoff hid
      obtain ⟨hyjc, hjv⟩ := rep_spec hyj
      obtain ⟨hyhc, hhv⟩ := rep_spec hyh
      have hhi : (dec g.T (lane g.T.R (5 * fld x 89 1048576 + 3))).valW (vw S.σ) =
          (dec g.T (fld x 169 18446744073709551616)).valW (vw S.σ) * ofK (addressOfIndex
            (lane g.T.R (5 * fld x 89 1048576 + 3) % 4294967296 - fld x 169 18446744073709551616 % 4294967296)) := by
        rw [valW_dec, valW_dec, beq_t hid, mul_assoc, ← ofK_mul, addressOfIndex, addressOfIndex, addressOfIndex,
          ← pow_add, Nat.add_sub_cancel' hoff]
      have : yh = yj + (lane g.T.R (5 * fld x 89 1048576 + 3) % 4294967296 -
          fld x 169 18446744073709551616 % 4294967296) := by
        rw [capE_eq] at hyjc hyhc
        refine gpow_inj_lt (by omega) (by omega) ?_
        rw [← hhv, hhi, hjv, ← ofK_mul, addressOfIndex, addressOfIndex, addressOfIndex, pow_add]
      omega
  have hlo' : dec g.T (lane g.T.R (5 * fld x 89 1048576 + 2)) = ⟨[], kif (Nat.beq (fld x 301 16) 2) 1 0⟩ := by
    rw [beq_t hlo, dec_const h0 (by cases Nat.beq (fld x 301 16) 2 <;> norm_num)]
  refine HFact.w_of_prep (R := runOf g.T (fld x 89 1048576)) hR hlo' (by cases Nat.beq (fld x 301 16) 2 <;> decide)
    hyh hle hb ?_ fun i hi ↦ hq i (by
      revert hi; cases Nat.beq (fld x 301 16) 2 <;> dsimp only <;> omega)
  rw [hc, (rep_spec hyj).2, ← ofK_pow, addressOfIndex, addressOfIndex, ← pow_mul, mul_comm yj]
  rfl

/-- **A cell of a run extended by the point after it** (kind 31, `hv = 3`, `dApp`): the run `R[r1]` live, of lower
bound `0`, the point after it `X` written (`hX`, its witness's obligation), under the item's guard. -/
theorem app_w (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {x : ℕ} (hIx : item g.T x = true)
    (hxq : fld x 5 1048576 = q) (hk : x % 32 = 31) (hv : fld x 301 16 = 3) (hg : Gd S (fld x 305 18446744073709551616))
    (hX : S.W q ((dec g.T (fld x 233 18446744073709551616)).addr S.σ)) :
    S.Hd (.w (dec g.T (fld x 25 18446744073709551616))) q := by
  subst hxq
  have hd := def_app (item_k hIx hk (by omega)) hv
  simp only [dApp, natSeq_eq, Bool.and_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hr1, hlv⟩, hlo⟩, hM⟩, ho⟩, hhi⟩, hF⟩, hMX⟩, hoX⟩ := hd
  have hR := hG.R _ (blt_t hr1) hlv
  have hc := valW_isM hp hM (by simpa only [nmod, nadd, nmul] using beq_t ho) (vw S.σ)
  have hXv := valW_isM hp hMX (by simpa only [nmod, nadd, nmul] using beq_t hoX) (vw S.σ)
  have hF := hG.lt hF hg
  rw [nadd, dec_succ (nc_of hhi)] at hF
  obtain ⟨yj, yb, hyj, hyb, hjb⟩ := hF
  have hyh := rep_of_shift hyb (by omega)
  have hpow : ∀ {y : ℕ} {J : ℕ}, rep ((dec g.T J).valW (vw S.σ)) = some y →
      (dec g.T (lane g.T.R (5 * fld x 89 1048576))).valW (vw S.σ) * (dec g.T J).valW (vw S.σ) ^
        lane g.T.R (5 * fld x 89 1048576 + 1) = (dec g.T (lane g.T.R (5 * fld x 89 1048576))).valW (vw S.σ) *
          ofK (addressOfIndex (lane g.T.R (5 * fld x 89 1048576 + 1) * y)) := fun hy ↦ by
    rw [(rep_spec hy).2, ← ofK_pow, addressOfIndex, addressOfIndex, ← pow_mul, mul_comm _ (lane g.T.R _)]
  rcases Nat.lt_or_ge yj (yb - 1) with hlt | hge
  · refine HFact.w_of_runIdx (R := runOf g.T (fld x 89 1048576)) hR ?_ hyh (Nat.zero_le _) hlt ?_
    · show rep ((dec g.T (lane g.T.R (5 * fld x 89 1048576 + 2))).valW (vw S.σ)) = some 0
      rw [beq_t hlo, dec_const h0 (by norm_num)]
      exact rep_const (by norm_num [capE])
    · rw [hc, hpow hyj]
      rfl
  · show S.W _ _
    rwa [addr_eq, CCell.addrW, hc, hpow hyj, show yj = yb - 1 by omega, ← hpow hyh, ← hXv, ← CCell.addrW,
      ← addr_eq]

/-- **A read past a stored word** (kind 30): `W[r2]` live at `q` stores the value `Y - 1`'s word, and the cell `c`
is that word's address plus `c`'s offset; the pointer run's or pointer fact's part (`hv`) for the caller. -/
theorem pfr_parts (hG : GoodAt g.T S q) {x r1 c : ℕ} (h : defItem g.T x 30 q r1 c = true) :
    kif (Nat.beq (fld x 301 16) 1)
      (Nat.blt r1 g.T.nPF && live (lane g.T.PF (3 * r1 + 2)) q &&
        Nat.blt (c % 4294967296) (lane g.T.PF (3 * r1 + 1)) &&
        Nat.beq (lane g.T.PF (3 * r1)) (lane g.T.W (3 * fld x 109 1048576)))
      (Nat.blt r1 g.T.nQ && live (lane g.T.Q (6 * r1 + 5)) q &&
        kif (Nat.beq (fld x 301 16) 2)
          (Nat.blt r1 g.T.nQR && Nat.ble (lane g.T.QR (2 * r1)) (c % 4294967296) &&
            Nat.blt (c % 4294967296) (lane g.T.QR (2 * r1 + 1)))
          (Nat.blt (c % 4294967296) (lane g.T.Q (6 * r1 + 4)))) = true ∧
      S.rd ((dec g.T (lane g.T.W (3 * fld x 109 1048576))).addr S.σ) =
        some (S.σ (V.n (fld x 305 18446744073709551616 - 1))) ∧
      (dec g.T c).addr S.σ =
        (S.σ (V.n (fld x 305 18446744073709551616 - 1))).limb 0 * addressOfIndex (c % 4294967296) := by
  unfold defItem dPfr at h
  simp only [natSeq_eq, show Nat.beq 30 7 = false from rfl, show Nat.beq 30 8 = false from rfl,
    show Nat.beq 30 9 = false from rfl, show Nat.beq 30 10 = false from rfl, show Nat.beq 30 11 = false from rfl,
    show Nat.beq 30 13 = false from rfl, show Nat.beq 30 14 = false from rfl, show Nat.beq 30 15 = false from rfl,
    show Nat.beq 30 19 = false from rfl, show Nat.beq 30 20 = false from rfl, show Nat.beq 30 22 = false from rfl,
    show Nat.beq 30 21 = false from rfl, show Nat.beq 30 23 = false from rfl, show Nat.beq 30 24 = false from rfl,
    show Nat.beq 30 25 = false from rfl, show Nat.beq 30 16 = false from rfl, show Nat.beq 30 12 = false from rfl,
    show Nat.beq 30 26 = false from rfl, show Nat.beq 30 28 = false from rfl, show Nat.beq 30 29 = false from rfl,
    show Nat.beq 30 30 = true from rfl, Bool.or_false] at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hpq, hr2⟩, hlw⟩, hY⟩, hYl⟩, hbase⟩ := h
  have hY := blt_t hY
  refine ⟨hpq, (hG.W _ (blt_t hr2) hlw).2 (fld x 305 18446744073709551616 - 1) (by rw [beq_t hYl]; omega), ?_⟩
  rw [dec_isBase hbase, addr_eq, CCell.addrW, CCell.valW]
  simp only [prodW, pow_one, mul_one]
  rw [limb0_mul_ofK]
  rfl

/-- **A witness, then `nx`** (`witAt`): the cell `cw` written at `q`, from what is expected after it. -/
theorem witAt_w (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr} (hpo : PathOk g S fs)
    {x cw : ℕ} {nx e : Ex} (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q) (hg : GdX S (x % 32) x)
    (h : witAt g fs x cw nx = some e) (he : ExObl g.T S q e) : S.Hd (.w (dec g.T cw)) q ∧ ExObl g.T S q nx := by
  rcases witAt_cases h with ⟨h1, rfl⟩ | ⟨hk, hc, l, hl, rfl⟩ | ⟨hk, hc, hv, rfl⟩ | ⟨hk, hc, hv, rfl⟩ |
    ⟨hk, hc, hv, rfl⟩ | ⟨hk, hc, hv, rfl⟩ | ⟨hk, hc, hv, rfl⟩
  · exact ⟨witOne_w h0 hp hG hpo hIx hxq hg h1, he⟩
  · obtain ⟨hall, hnx⟩ := exObl_cellsEx he
    refine ⟨?_, hnx⟩
    unfold permJ at hl
    split at hl
    · rename_i r hr
      split at hl
      · rename_i cc cs hu
        obtain ⟨hcv, hl⟩ := kif_some hl
        cases hl
        obtain ⟨c', hc', heq⟩ := unU_ok (pathY_ok hpo.1 (hg (by unfold GdK; omega))) hu (hpo.2 r (resAt_mem hr))
        show S.W q ((dec g.T cw).addr S.σ)
        rw [← hc, addr_eq, CCell.addrW, valW_cellV hcv, ← CCell.addrW, heq]
        exact hall c' hc'
      · cases hl
    · cases hl
  · obtain ⟨⟨hr1, hlv, hin⟩, hnx⟩ := he
    obtain ⟨hpq, hw, hb⟩ := pfr_parts hG (hxq ▸ item_k hIx hk (by omega))
    rw [Bool.eq_false_iff.mpr fun h ↦ hv (beq_t h)] at hpq; dsimp only at hpq; rw [Bool.and_eq_true] at hpq
    rw [← hc]
    refine ⟨?_, hnx⟩
    rcases kif_t hpq.2 with ⟨-, hq⟩ | ⟨-, hq⟩
    · simp only [Bool.and_eq_true] at hq
      have ho : fld x 25 18446744073709551616 % 4294967296 ∈ qrOffs g.T (fld x 89 1048576) :=
        List.mem_range'_1.mpr ⟨ble_t hq.1.2, by have := blt_t hq.2; omega⟩
      exact hG.QR _ (blt_t hq.1.1) _ hin _ ⟨_, hw, _, ho, hb⟩
    · exact hG.Q _ hr1 hlv _ hin _ ⟨_, hw, _, List.mem_range.mpr (blt_t hq), hb⟩
  · obtain ⟨hpq, hw, hb⟩ := pfr_parts hG (hxq ▸ item_k hIx hk (by omega))
    rw [hv, show Nat.beq 1 1 = true from rfl] at hpq; dsimp only at hpq
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hpq
    obtain ⟨⟨⟨hr1, hlv⟩, hoff⟩, hcell⟩ := hpq
    have hpf := hG.PF _ (blt_t hr1) (hxq ▸ hlv)
    unfold Sem.Hd pfOf HFact.Holds at hpf
    rw [beq_t hcell] at hpf
    rw [← hc]
    exact ⟨hpf _ ⟨_, hw, _, List.mem_range.mpr (blt_t hoff), hb⟩, he⟩
  · obtain ⟨hX, hnx⟩ := he
    have hX := hX 0 Nat.one_pos
    rw [Nat.mul_zero, shift_zero] at hX
    rw [← hc]
    exact ⟨app_w h0 hp hG hIx hxq hk hv (hg (by unfold GdK; omega)) hX, hnx⟩
  · obtain ⟨hq, hnx⟩ := he
    rw [← hc]
    exact ⟨prep_w h0 hp hG hIx hxq hk hv (hg (by unfold GdK; omega)) hq, hnx⟩
  · obtain ⟨hrun, hnx⟩ := he
    have hw := item_wit hIx (by omega)
    rw [hk, hxq] at hw
    rw [← hc]
    exact ⟨hrun _ (der_in h0 hp hG hv (hk ▸ hg) hw), hnx⟩

/-- **The witnesses of a run's cells from `c`, `S` apart** (`ptsNext`): the first written, the rest and `nx` from
what is expected after it. -/
theorem pts_obl {c S' n : ℕ} {nx e : Ex} (h : ptsNext c S' n nx = some e) (hw : S.Hd (.w (dec g.T c)) q)
    (he : ExObl g.T S q e) : ExObl g.T S q (.pts c S' n nx) := by
  unfold ptsNext at h
  rcases kif_or h with ⟨h1, h⟩ | ⟨h1, h⟩
  · cases h
    refine ⟨fun j hj ↦ ?_, he⟩
    obtain rfl : j = 0 := by have := beq_t h1; omega
    rw [Nat.mul_zero, shift_zero]
    exact hw
  · obtain ⟨hpl, h⟩ := kif_some h
    cases h
    refine ⟨fun j hj ↦ ?_, he.2⟩
    cases j with
    | zero => rw [Nat.mul_zero, shift_zero]; exact hw
    | succ j =>
      have := he.1 j (by simp only [nsub] at *; omega)
      have hd : dec g.T (Nat.add c S') = (dec g.T c).shift S' := dec_plus hpl
      rw [hd, shift_shift] at this
      rwa [show S' + S' * j = S' * (j + 1) by ring] at this

/-- A cell of a run of constant bounds `[lo, hi)`: at index `j - lo` from its first, `c + S * lo`. -/
theorem runSet_const (h0 : B0 g.T) {c S' lo hi : ℕ} (hlo : lo < 4294967296) (hhi : hi < 4294967296)
    (hpl : plus c (Nat.mul S' lo) (Nat.add c (Nat.mul S' lo)) = true) {a : K}
    (ha : RunSet (vw S.σ) (dec g.T c) S' (dec g.T lo) (dec g.T hi) a) :
    ∃ j, lo + j < hi ∧ a = ((dec g.T (Nat.add c (Nat.mul S' lo))).shift (S' * j)).addr S.σ := by
  obtain ⟨ylo, yhi, j, h1, h2, h3, h4, rfl⟩ := ha
  simp only [dec_const h0 hlo, dec_const h0 hhi] at h1 h2
  rw [rep_const (by unfold capE; omega), Option.some.injEq] at h1 h2
  subst h1 h2
  refine ⟨j - lo, by omega, ?_⟩
  rw [dec_plus hpl, shift_shift, show S'.mul lo + S' * (j - lo) = S' * j by
    rw [nmul, ← Nat.mul_add]; congr 1; omega, addr_eq, CCell.addrW, valW_shift]

/-- **A run of constant bounds met point by point** (kind 27, `ptsEx`): written, from its cells' witnesses. -/
theorem ptsEx_obl (h0 : B0 g.T) {c S' lo hi : ℕ} {nx e : Ex} (hlo : lo < 4294967296) (hhi : hi < 4294967296)
    (h : ptsEx c S' lo hi nx = some e) (he : ExObl g.T S q e) :
    S.Hd (.run ⟨dec g.T c, S', dec g.T lo, dec g.T hi⟩) q ∧ ExObl g.T S q nx := by
  unfold ptsEx at h
  rcases kif_or h with ⟨h5, h⟩ | ⟨-, h⟩
  · cases h
    refine ⟨fun a ha ↦ ?_, he⟩
    obtain ⟨ylo, yhi, j, h1, h2, h3, h4, -⟩ := ha
    simp only [dec_const h0 hlo, dec_const h0 hhi] at h1 h2
    rw [rep_const (by unfold capE; omega), Option.some.injEq] at h1 h2
    have := ble_t h5; omega
  rw [natSeq_eq] at h
  obtain ⟨hpl, h⟩ := kif_some h
  cases h
  refine ⟨fun a ha ↦ ?_, he.2⟩
  obtain ⟨j, hj, rfl⟩ := runSet_const h0 hlo hhi hpl ha
  exact he.1 j (by simp only [nsub]; omega)

/-- **The pointer facts of a pointer run's cells from `c`, `S` apart** (`ptsPNext`): the first's, the rest from
what is expected after it. -/
theorem ptsP_obl {c S' n k : ℕ} {e : Ex} (h : ptsPNext c S' n k = some e) (hk : k < 1048576)
    (hw : ∀ x, PtrSet S.rd ((dec g.T c).addr S.σ) (List.range k) x → S.W q x) (he : ExObl g.T S q e) :
    ExObl g.T S q (.ptsP c S' n k) := by
  intro j hj
  refine ⟨hk, ?_⟩
  unfold ptsPNext at h
  rcases kif_or h with ⟨h1, -⟩ | ⟨-, h⟩
  · obtain rfl : j = 0 := by have := beq_t h1; omega
    rw [Nat.mul_zero, shift_zero]
    exact hw
  · obtain ⟨hpl, h⟩ := kif_some h
    cases h
    cases j with
    | zero => rw [Nat.mul_zero, shift_zero]; exact hw
    | succ j =>
      have := (he j (by simp only [nsub] at *; omega)).2
      rwa [dec_plus hpl, shift_shift, show S' + S' * j = S' * (j + 1) by ring] at this

/-- **A pointer run of constant bounds met cell by cell** (kind 27, `ptsPEx`): its pointer facts from its cells'. -/
theorem ptsPEx_obl (h0 : B0 g.T) {c S' lo hi k : ℕ} {e : Ex} (hlo : lo < 4294967296) (hhi : hi < 4294967296)
    (h : ptsPEx c S' lo hi k = some e) (he : ExObl g.T S q e) : ExObl g.T S q (.witQ c S' lo hi k) := by
  intro a ha
  unfold ptsPEx at h
  rcases kif_or h with ⟨h5, -⟩ | ⟨-, h⟩
  · obtain ⟨ylo, yhi, j, h1, h2, h3, h4, -⟩ := ha
    simp only [dec_const h0 hlo, dec_const h0 hhi] at h1 h2
    rw [rep_const (by unfold capE; omega), Option.some.injEq] at h1 h2
    have := ble_t h5; omega
  rw [natSeq_eq] at h
  obtain ⟨hpl, h⟩ := kif_some h
  cases h
  obtain ⟨j, hj, rfl⟩ := runSet_const h0 hlo hhi hpl ha
  obtain ⟨hk, hw⟩ := he j (by simp only [nsub]; omega)
  exact ⟨by omega, by rw [offsK_of_lt hk]; exact hw⟩

/-- **One of `n` runs `d` apart** (`runsNext`): the first written, the rest and `nx` from what is expected after
it. -/
theorem runs_obl {c S' lo hi d n : ℕ} {nx e : Ex} (h : runsNext c S' lo hi d n nx = some e)
    (hw : S.Hd (.run ⟨dec g.T c, S', dec g.T lo, dec g.T hi⟩) q) (he : ExObl g.T S q e) :
    ExObl g.T S q (.runs c S' lo hi d n nx) := by
  unfold runsNext at h
  rcases kif_or h with ⟨h1, h⟩ | ⟨-, h⟩
  · cases h
    refine ⟨fun i hin ↦ ?_, he⟩
    obtain rfl : i = 0 := by have := beq_t h1; omega
    rw [Nat.mul_zero, shift_zero]
    exact hw
  · obtain ⟨hpl, h⟩ := kif_some h
    cases h
    refine ⟨fun i hin ↦ ?_, he.2⟩
    cases i with
    | zero => rw [Nat.mul_zero, shift_zero]; exact hw
    | succ i =>
      have := he.1 i (by simp only [nsub] at *; omega)
      rwa [dec_plus hpl, shift_shift, show d + d * i = d * (i + 1) by ring] at this

/-- **A run's witness** (`witROne`), then `nx`: the run `(c0, S', lo, hi)` written at `q`, from what is expected
after it: inside a run in scope (`cov_run`), empty (its bounds one word), point by point (`ptsEx_obl`), inside a
derived run (the residual `subR`), split at a symbolic index (`catM_ok`), merged (`mrg_ok`), split at a constant, or
rebased. -/
theorem witRV_obl (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr}
    (hpo : PathOk g S fs) {x c0 S' lo hi : ℕ} {nx e : Ex} (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q)
    (hg : GdX S (x % 32) x) (h : WitRV g q fs x c0 S' lo hi nx e) (he : ExObl g.T S q e) :
    S.Hd (.run ⟨dec g.T c0, S', dec g.T lo, dec g.T hi⟩) q ∧ ExObl g.T S q nx := by
  cases h with
  | cov hk hc hS hlo hhi =>
    subst hxq
    have := cov_run h0 hG (hg (by unfold GdK; omega)) (hk ▸ item_wit hIx (by omega))
    rw [hc, hS, hlo, hhi] at this
    exact ⟨this, he⟩
  | empty hk hlv _ _ hlo hhi =>
    refine ⟨fun a ha ↦ absurd ha ?_, he⟩
    subst hxq
    have hd := def_empty (item_k hIx hk (by omega)) hlv
    simp only [dEmpty, natSeq_eq, Bool.and_eq_true] at hd
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hd
    have e1 := hG.env h1
    have e2 := hG.env h2
    rw [beq_t h3, hhi] at e1
    rw [beq_t h4, hlo] at e2
    rintro ⟨ylo, yhi, j, hl, hh, hj1, hj2, -⟩
    rw [← e2] at hl
    rw [← e1, hl, Option.some.injEq] at hh
    omega
  | pts _ _ _ hlo hhi hpe => exact ptsEx_obl h0 hlo hhi hpe he
  | der hk _ hJ =>
    obtain ⟨hrun, hnx⟩ := he
    refine ⟨fun a ha ↦ hrun a ?_, hnx⟩
    unfold subRJ at hJ
    split at hJ
    · rename_i r hr
      split at hJ
      · rename_i qr r' hu
        simp only [Bool.and_eq_true] at hJ
        have hres := unU_ok (pathY_ok hpo.1 (hg (by unfold GdK; omega))) hu
          (hpo.2 r (resAt_mem hr))
        obtain ⟨hb, hS, hl, hh⟩ := runC_valW h0 hJ.1 S.σ
        obtain ⟨hb', hS', hl', hh'⟩ := runC_valW h0 hJ.2 S.σ
        have := (runSet_congr hb hl hh (S := S')).mp ha
        rw [hS] at this
        have h2 : RunSet (vw S.σ) r'.base r'.stride (idxC r'.lo) (idxC r'.hi) a := hres a this
        rw [← hS'] at h2
        exact (runSet_congr hb' hl' hh').mpr h2
      · cases hJ
    · cases hJ
  | cat hk _ hJ =>
    obtain ⟨hR1, hR2, hnx⟩ := he
    refine ⟨?_, hnx⟩
    subst hxq
    have hgY := hg (by unfold GdK; omega)
    unfold catJ at hJ
    simp only [natSeq_eq, Bool.and_eq_true, nmod, nadd, nmul] at hJ
    obtain ⟨⟨⟨⟨⟨⟨ho, hM⟩, hhv⟩, hM3⟩, hoff⟩, hek⟩, heh⟩ := hJ
    have ho := blt_t ho
    have hkh := valW_isM hp hM (by omega) (vw S.σ)
    rw [pow_one] at hkh
    have hhi : (dec g.T hi).valW (vw S.σ) = ((dec g.T (fld x 169 18446744073709551616)).mul
        (dec g.T (fld x 233 18446744073709551616))).valW (vw S.σ) := by
      rw [valW_mul, ← hkh]
      rcases kif_t hhv with ⟨-, hv⟩ | ⟨-, hv⟩
      · simp only [Bool.and_eq_true] at hv
        obtain ⟨⟨⟨ha, hb⟩, ha'⟩, hb'⟩ := hv
        have e1 := hG.env ha
        have e2 := hG.env hb
        rw [beq_t ha'] at e1
        rw [beq_t hb'] at e2
        exact e1.symm.trans e2
      · rcases kif_t hv with ⟨-, hv⟩ | ⟨-, hv⟩
        · exact (hG.eq hv).symm
        · rw [beq_t hv]
    obtain ⟨yk, hyk⟩ := hG.exp h0 hek hgY
    obtain ⟨yh, hyh⟩ := hG.exp h0 heh hgY
    have hc := valW_isM hp hM3 (by have := beq_t hoff; omega) (vw S.σ)
    refine catM_ok (Q := ⟨dec g.T c0, S', dec g.T lo, dec g.T hi⟩) hhi.symm hyk hyh hR1 fun a ha ↦ hR2 a ?_
    refine (runSet_congr ?_ (by rw [dec_const h0 (c := 0) (by norm_num)]) rfl).mpr ha
    rw [hc, valW_mul, valW_pow]
  | mrg hk _ hJ =>
    obtain ⟨hparts, hnx⟩ := he
    refine ⟨?_, hnx⟩
    subst hxq
    have hgY := hg (by unfold GdK; omega)
    unfold mrgJ at hJ
    simp only [natSeq_eq, Bool.and_eq_true, nmod, nmul] at hJ
    obtain ⟨⟨⟨⟨⟨hn, hM⟩, hoff⟩, hlo⟩, hdiv⟩, hex⟩ := hJ
    have hn := blt_t hn
    have hlo := blt_t hlo
    obtain ⟨yr, hyr⟩ := hG.exp h0 hex hgY
    have hroot := valW_isM hp hM (by have := beq_t hoff; omega) (vw S.σ)
    rw [dec_const h0 (c := 0) (by norm_num), valW_const, show addressOfIndex 0 = 1 from pow_zero _,
      show ofK (1 : K) = 1 from _root_.map_one (algebraMap K E), one_mul] at hroot
    rw [dec_const h0 hlo]
    refine mrg_ok (Q := ⟨dec g.T c0, S', ⟨[], lo⟩, dec g.T hi⟩) hn rfl (show lo < capE by unfold capE; omega) hroot hyr
      fun r hr ↦ ?_
    have := hparts r hr
    rwa [dec_const h0 (lt_of_le_of_lt (Nat.div_le_self _ _) hlo)] at this
  | split _ _ hJ =>
    obtain ⟨hR1, hR2, hnx⟩ := he
    refine ⟨fun a ha ↦ ?_, hnx⟩
    obtain ⟨ylo, yhi, j, h1, h2, h3, h4, rfl⟩ := ha
    have hJc : rep ((dec g.T (fld x 169 18446744073709551616)).valW (vw S.σ)) =
        some (fld x 169 18446744073709551616) := by
      rw [dec_const h0 hJ]; exact rep_const (by unfold capE; omega)
    by_cases hj : j < fld x 169 18446744073709551616
    · exact hR1 _ ⟨ylo, _, j, h1, hJc, h3, hj, rfl⟩
    · exact hR2 _ ⟨_, yhi, j, hJc, h2, by omega, h4, rfl⟩
  | rebase _ _ _ hlo hJ hJt hpl =>
    obtain ⟨hR, hnx⟩ := he
    refine ⟨fun a ha ↦ hR a ?_, hnx⟩
    obtain ⟨ylo, yhi, j, h1, h2, h3, h4, rfl⟩ := ha
    rw [dec_const h0 hlo, rep_const (by unfold capE; omega), Option.some.injEq] at h1
    subst h1
    refine ⟨fld x 169 18446744073709551616, yhi, j - fld x 369 1048576,
      by rw [dec_const h0 hJ]; exact rep_const (by unfold capE; omega), h2, by omega, by omega, ?_⟩
    rw [dec_plus hpl, valW_shift_mul, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)]

/-- **A pointer fact needed** (kind 12, `dPf`), then `nx`: the cells at the offsets `[0, Z)` past the word at the
cell `c` written, by a pointer fact row, a pointer run (`.mem`) or the word stored at `c` and the run past it
(`.witR`, `pfuEx`). -/
theorem pf_obl (h0 : B0 g.T) (hG : GoodAt g.T S q) {x : ℕ} (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q)
    (hk : x % 32 = 12) {nx : Ex} (h : ExObl g.T S q (pfuEx x nx)) :
    (∀ z, PtrSet S.rd ((dec g.T (fld x 25 18446744073709551616)).addr S.σ) (List.range (fld x 369 1048576)) z →
      S.W q z) ∧ ExObl g.T S q nx := by
  have hd := def_pf (item_k hIx hk (by omega))
  simp only [dPf, natSeq_eq, Bool.and_eq_true] at hd
  obtain ⟨-, hd⟩ := hd
  subst hxq
  unfold pfuEx at h
  cases hb : Nat.beq (fld x 301 16) 1
  · rw [hb] at hd h; dsimp only at hd h
    cases hb2 : Nat.beq (fld x 301 16) 2
    · rw [hb2] at hd h; dsimp only at hd h
      simp only [Bool.and_eq_true] at hd
      obtain ⟨⟨⟨hr4, hcl⟩, hle⟩, hlv⟩ := hd
      refine ⟨fun z hz ↦ hG.PF _ (blt_t hr4) hlv z ?_, h⟩
      rw [beq_t hcl]
      exact ptrSet_mono (fun o ho ↦ List.mem_range.mpr (lt_of_lt_of_le (List.mem_range.mp ho) (ble_t hle))) hz
    · rw [hb2] at hd h; dsimp only at hd h
      simp only [Bool.and_eq_true] at hd
      obtain ⟨⟨⟨⟨⟨hr4, hcl⟩, hlw⟩, hY⟩, hYl⟩, hJ⟩ := hd
      obtain ⟨hrun, hnx⟩ := h
      refine ⟨fun z hz ↦ ?_, hnx⟩
      have hY := blt_t hY
      have hw := (hG.W _ (blt_t hr4) hlw).2 (fld x 305 18446744073709551616 - 1) (by rw [beq_t hYl]; omega)
      rw [beq_t hcl] at hw
      obtain ⟨w', hw', o, ho, rfl⟩ := hz
      rw [hw, Option.some.injEq] at hw'
      subst hw'
      refine hrun _ ⟨0, fld x 369 1048576, o, ?_, ?_, Nat.zero_le _, List.mem_range.mp ho, ?_⟩
      · rw [dec_const h0 (c := 0) (by norm_num)]; exact rep_const (by norm_num [capE])
      · have := fld_lt x 369 1048576 (by norm_num)
        rw [dec_const h0 (c := fld x 369 1048576) (by omega)]; exact rep_const (by unfold capE; omega)
      · rw [ptrIs_valW hG.E hJ, gpow_zero, mul_one, one_mul, limb0_mul_ofK]; rfl
  · rw [hb] at hd h; dsimp only at hd h
    simp only [Bool.and_eq_true] at hd
    obtain ⟨⟨hr4, hle⟩, hlv⟩ := hd
    obtain ⟨⟨-, -, hin⟩, hnx⟩ := h
    exact ⟨fun z hz ↦ hG.Q _ (blt_t hr4) hlv _ hin z (ptrSet_mono (fun o ho ↦ List.mem_range.mpr
      (lt_of_lt_of_le (List.mem_range.mp ho) (ble_t hle))) hz), hnx⟩

/-- **An item discharges what was expected before it**, given what is expected after it, where its site's guard
holds. -/
theorem one_obl (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr} (hpo : PathOk g S fs)
    {so : Option Stmt} {c : Ctx} {pp : List Fr} {cn : Cn} {cu : Cur} {ex : Ex} {x : ℕ} {cn' : Cn} {cu' : Cur}
    {ex' : Ex} (ho : one g q (guardAt so) (siOf g q c so) c pp fs cn cu ex x = some (cn', cu', ex'))
    (hgq : Gd S (guardAt so)) (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q) (h : ExObl g.T S q ex') :
    ExObl g.T S q ex := by
  have hg := gdX_of (one_guard ho) hgq
  cases one_view ho with
  | wit he => exact (witAt_w h0 hp hG hpo hIx hxq hg he h).1
  | pts hn he =>
    obtain ⟨hw, hnx⟩ := witAt_w h0 hp hG hpo hIx hxq hg he h
    exact pts_obl hn hw hnx
  | witR hw => exact witRV_obl h0 hp hG hpo hIx hxq hg hw h
  | runs hn hw =>
    obtain ⟨hr, hnx⟩ := witRV_obl h0 hp hG hpo hIx hxq hg hw h
    exact runs_obl hn hr hnx
  | ptsP hk hc hZ he =>
    obtain ⟨hw, hnx⟩ := pf_obl h0 hG hIx hxq hk h
    rw [hc, hZ] at hw
    exact ptsP_obl he (hZ ▸ fld_lt _ _ _ (by norm_num)) hw hnx
  | ptsQ _ _ _ hlo hhi he => exact ptsPEx_obl h0 hlo hhi he h
  | mem hk hv hc hr =>
    obtain ⟨hr1, hl, hin⟩ := witItem_run h0 hp hG hk (by omega) hg (hxq ▸ item_wit hIx (by omega))
    rw [hv, show Nat.beq 1 1 = true from rfl] at hr1 hl hin
    rw [← hc, ← hr]
    exact ⟨⟨hr1, hl, hin⟩, h⟩
  | cells hcv hw =>
    obtain ⟨hall, hnx⟩ := exObl_cellsEx h
    refine ⟨fun c' hc' ↦ ?_, hnx⟩
    rcases List.mem_cons.mp hc' with rfl | hc'
    · have := witOne_w h0 hp hG hpo hIx hxq hg hw
      show S.W q _
      rw [CCell.addrW, ← valW_cellV hcv, ← CCell.addrW, ← addr_eq]
      exact this
    · exact hall c' hc'
  | witQ hk hc hS hlo hhi hZ =>
    subst hxq hZ
    have := qcov_ptr h0 hG (hg (by unfold GdK; omega)) (item_k hIx hk (by omega))
    rw [hc, hS, hlo, hhi] at this
    have hZ := fld_lt x 369 1048576 (by norm_num)
    have hV := fld_lt x 389 4294967296 (by norm_num)
    refine fun a ha ↦ ⟨by omega, ?_⟩
    rw [offsK_pk hZ]
    exact this a ha
  | facEnd hk hY hX hZ hJ hfin =>
    subst hxq
    have := fac_valW hp hG.E (item_k hIx hk (by omega))
    rw [hY, hX, hZ, hJ, hfin] at this
    exact ⟨by rw [this]; simp only [facW, mul_one], h⟩
  | facMid _ hk hY hX hZ hJ =>
    subst hxq
    have := fac_valW hp hG.E (item_k hIx hk (by omega))
    rw [hY, hX, hZ, hJ] at this
    exact ⟨by rw [h.1, this]; simp only [facW]; ring, h.2⟩
  | _ => trivial

/-- **The items after an expectation establish it**, where the site's guard holds. -/
theorem steps_obl (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr}
    (hpo : PathOk g S fs) {so : Option Stmt} {c : Ctx} {pp : List Fr} {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex}
    {cnE : Cn} {cuE : Cur} (h : Steps g q so c pp fs L cn cu ex cnE cuE) (hgq : Gd S (guardAt so))
    (hI : ∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) :
    ExObl g.T S q ex := by
  induction h with
  | nil => trivial
  | cons ho _ ih =>
    have hx := hI _ (List.mem_cons_self ..)
    exact one_obl h0 hp hG hpo ho hgq hx.1 hx.2 (ih fun y hy ↦ hI y (List.mem_cons_of_mem _ hy))

/-- **A signature run at a site** (`sigRun`, kind 19): its base, bounds at the slots' words; what follows is the
expectation `nx`, after a product base's factors. -/
theorem sigRun_valW (h0 : B0 g.T) (hE : GoodE g.T S q) {sl : ℕ → Option (ℕ × ℕ)} {w : ℕ → E}
    (hsl : SlotOk S.σ sl w) {s' : CRun} {x : ℕ} {nx e : Ex} (hs : sigRun sl s' x nx = some e)
    (hd : dRun g.T x q (fld x 89 1048576) (fld x 25 18446744073709551616) (fld x 109 1048576) (fld x 129 1048576)
      (fld x 233 18446744073709551616) = true) (ho : ExObl g.T S q e) :
    (dec g.T (fld x 25 18446744073709551616)).valW (vw S.σ) = s'.base.valW w ∧
      (dec g.T (fld x 169 18446744073709551616)).valW (vw S.σ) = (idxC s'.lo).valW w ∧
      (dec g.T (fld x 233 18446744073709551616)).valW (vw S.σ) = (idxC s'.hi).valW w ∧ ExObl g.T S q nx := by
  unfold sigRun at hs
  obtain ⟨hidx, hs⟩ := kif_none hs
  simp only [sigIdxK_eq, Bool.and_eq_true] at hidx
  unfold dRun at hd
  simp only [natSeq_eq, Bool.and_eq_true, Bool.or_eq_true] at hd
  obtain ⟨⟨hb, hlo⟩, hhi⟩ := hd
  have hc : CellChk g.T q (kif (Nat.beq (Nat.mod (fld x 301 16) 2) 1) 2 0) (fld x 89 1048576)
      (Nat.mod (fld x 305 18446744073709551616) 2097152) (fld x 149 1048576) (fld x 25 18446744073709551616) = true :=
          by
    unfold CellChk
    cases hodd : Nat.beq (Nat.mod (fld x 301 16) 2) 1
    · rcases hb with hb | hb
      · rw [hodd] at hb; cases hb
      · show (Nat.beq 0 2 || ptrIs g.T q _ _ _ _) = true
        rw [hb, Bool.or_true]
    · rfl
  refine ⟨sigCellX_valW h0 hE hsl hs hc fun _ fl he ↦ by rw [he] at ho; exact ho.1,
    sigIdx_valW h0 hE hsl hidx.1 hlo, sigIdx_valW h0 hE hsl hidx.2 hhi, ?_⟩
  rcases sigCellX_cases hs with ⟨-, -, fl, -, -, rfl⟩ | ⟨-, -, rfl⟩
  exacts [ho.2, ho]

/-- **A signature cell at a site** (`sigCellX`, its item's `CellChk`), then `nx`: the item's cell has the word of the
signature cell at the slots' words `w`. -/
theorem sigCell_obl (h0 : B0 g.T) (hG : GoodAt g.T S q) {sl : ℕ → Option (ℕ × ℕ)} {w : ℕ → E}
    (hsl : SlotOk S.σ sl w) {x : ℕ} {cc : CCell} {lv v off : ℕ} {nx e : Ex}
    (he : sigCellX sl cc lv v off (fld x 25 18446744073709551616) nx = some e)
    (hc : CellChk g.T q lv (fld x 89 1048576) v off (fld x 25 18446744073709551616) = true)
    (hob : ExObl g.T S q e) :
    (dec g.T (fld x 25 18446744073709551616)).valW (vw S.σ) = cc.valW w ∧ ExObl g.T S q nx := by
  refine ⟨sigCellX_valW h0 hG.E hsl he hc fun _ fl he' ↦ by rw [he'] at hob; exact hob.1, ?_⟩
  rcases sigCellX_cases he with ⟨-, -, fl, -, -, rfl⟩ | ⟨-, -, rfl⟩
  exacts [hob.2, hob]

/-- **A point needed at a site** (kind 7 after `sigCellX`): written at the slots' words `w`. -/
theorem pt_need (h0 : B0 g.T) (hG : GoodAt g.T S q) {sl : ℕ → Option (ℕ × ℕ)} {w : ℕ → E}
    (hsl : SlotOk S.σ sl w) {x : ℕ} (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q) (hk : x % 32 = 7)
    {cc : CCell} {e : Ex} (he : sigCellX sl cc (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576)
      (fld x 25 18446744073709551616) (.wit (fld x 25 18446744073709551616)) = some e) (hob : ExObl g.T S q e) :
    S.W q (cc.addrW w) := by
  have hdl := def_load (item_k hIx hk (by omega))
  simp only [dLoad, natSeq_eq, Bool.and_eq_true] at hdl
  obtain ⟨hval, hw⟩ := sigCell_obl h0 hG hsl he (hxq ▸ hdl.1.1.1) hob
  rw [CCell.addrW, ← hval, ← CCell.addrW, ← addr_eq]
  exact hw

/-- **A run needed at a site** (kind 19, `lv = 0`, after `sigRun`): written at the slots' words `w`. -/
theorem run_need (h0 : B0 g.T) (hG : GoodAt g.T S q) {sl : ℕ → Option (ℕ × ℕ)} {w : ℕ → E}
    (hsl : SlotOk S.σ sl w) {x : ℕ} (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q) (hk : x % 32 = 19)
    {s : CRun} {e : Ex} (he : sigRun sl s x (.witR (fld x 25 18446744073709551616) s.stride
      (fld x 169 18446744073709551616) (fld x 233 18446744073709551616) .none) = some e) (hob : ExObl g.T S q e) :
    s.F (S.W q) w := by
  obtain ⟨hb, hl, hh, hw⟩ := sigRun_valW h0 hG.E hsl he (hxq ▸ def_run (item_k hIx hk (by omega))) hob
  exact fun z hz ↦ hw.1 z ((runSet_congr hb hl hh).mpr hz)

/-- **A pointer fact needed at a site** (kind 12 after `sigCellX`): the cells at its offsets past the word at the
signature cell, at the slots' words `w`, written. -/
theorem pf_need (h0 : B0 g.T) (hG : GoodAt g.T S q) {sl : ℕ → Option (ℕ × ℕ)} {w : ℕ → E}
    (hsl : SlotOk S.σ sl w) {x : ℕ} (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q) (hk : x % 32 = 12)
    {cc : CCell} {offs : List ℕ} {e : Ex} (he : sigCellX sl cc (fld x 297 16 % 4) (fld x 109 1048576)
      (fld x 129 1048576) (fld x 25 18446744073709551616) (pfuEx x .none) = some e)
    (hZ : fld x 369 1048576 = rngOf offs) (hob : ExObl g.T S q e) :
    ∀ z, PtrSet S.rd (cc.addrW w) offs z → S.W q z := by
  have hd := def_pf (item_k hIx hk (by omega))
  simp only [dPf, natSeq_eq, nmod, Bool.and_eq_true] at hd
  obtain ⟨hval, hnx⟩ := sigCell_obl h0 hG hsl he (hxq ▸ (siteCell_eq .. ▸ hd.1)) hob
  intro z hz
  rw [CCell.addrW, ← hval, ← CCell.addrW, ← addr_eq] at hz
  exact (pf_obl h0 hG hIx hxq hk hnx).1 z (ptrSet_mono
    (fun o ho ↦ List.mem_range.mpr (rngOf_lt hZ.symm (fld_lt _ _ _ (by norm_num)) ho)) hz)

/-- **A pointer run needed at a site** (kind 19, `lv = 2`, after `sigRun`): at each of its cells at the slots'
words `w`, the cells at its offsets past the word there written. -/
theorem q_need (h0 : B0 g.T) (hG : GoodAt g.T S q) {sl : ℕ → Option (ℕ × ℕ)} {w : ℕ → E}
    (hsl : SlotOk S.σ sl w) {x : ℕ} (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q) (hk : x % 32 = 19)
    {s : CRun} {offs : List ℕ} {e : Ex} (he : sigRun sl s x (.witQ (fld x 25 18446744073709551616) s.stride
      (fld x 169 18446744073709551616) (fld x 233 18446744073709551616) (qNeed offs)) = some e)
    (hob : ExObl g.T S q e) : ∀ a, s.Set w a → ∀ z, PtrSet S.rd a offs z → S.W q z := by
  obtain ⟨hb, hl, hh, hw⟩ := sigRun_valW h0 hG.E hsl he (hxq ▸ def_run (item_k hIx hk (by omega))) hob
  intro a ha z hz
  obtain ⟨hZ, hw⟩ := hw a ((runSet_congr hb hl hh).mpr ha)
  exact hw z (qNeed_spec hZ ▸ hz)

/-- **What a statement's needed lists say** at the slots' words `w`: each point, run, pointer fact and pointer run
written at `q`. -/
def NeedOk (S : Sem) (q : ℕ) (w : ℕ → E) (cu : Cur) : Prop :=
  (∀ y ∈ cu.pa, S.W q (y.addrW w)) ∧ (∀ y ∈ cu.ra, y.F (S.W q) w) ∧
    (∀ y ∈ cu.pp, ∀ x, PtrSet S.rd (y.1.addrW w) y.2 x → S.W q x) ∧
    (∀ y ∈ cu.qa, ∀ a, y.1.Set w a → ∀ x, PtrSet S.rd a y.2 x → S.W q x)

theorem needOk_done {w : ℕ → E} {cu : Cur} (h : cu.done = true) : NeedOk S q w cu := by
  obtain ⟨h1, h2, h3, h4⟩ := Cur.done_spec h
  rw [NeedOk, h1, h2, h3, h4]
  exact ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩

/-- **The points, runs, pointer facts and pointer runs a statement needs are written at its slots**: each one its
items take from its needed lists (`PreV`), all taken by the end. -/
theorem steps_pre (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {fs : List Fr}
    (hpo : PathOk g S fs) {s : Stmt} (hgq : Gd S (guardAt (some s))) {c : Ctx} {pp : List Fr}
    {sl : ℕ → Option (ℕ × ℕ)} {w : ℕ → E} (hsl : SlotOk S.σ sl w)
    (hv : ∀ cn cu x cn' cu' e, stmtItem g q s c cn cu x (x % 32) = some (cn', cu', e) →
      PreV sl cn cu x (x % 32) cn' cu' e ∨ cu.done = true ∨
        (cu'.pa = cu.pa ∧ cu'.ra = cu.ra ∧ cu'.pp = cu.pp ∧ cu'.qa = cu.qa)) :
    ∀ {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {cnE : Cn} {cuE : Cur},
      Steps g q (some s) c pp fs L cn cu ex cnE cuE → (∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) →
      cuE.done = true → NeedOk S q w cu
  | _, _, _, _, _, _, .nil _ _, _, hd => needOk_done hd
  | _, cn, cu, _, _, _, .cons (x := x) (cn1 := cn1) (cu1 := cu1) (ex1 := ex1) ho hst, hI, hd => by
    have hx := hI _ (List.mem_cons_self ..)
    have hI' : ∀ y ∈ _, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ hI y (List.mem_cons_of_mem _ hy)
    have ih := steps_pre h0 hp hG hpo hgq hsl hv hst hI' hd
    have hob := steps_obl h0 hp hG hpo hst hgq hI'
    cases one_view ho with
    | stmt _ _ _ hss h =>
      cases hss
      rcases hv _ _ _ _ _ _ h with h | hd' | ⟨h1, h2, h3, h4⟩
      · cases h with
        | @pt s' pa e hpa hk _ _ he =>
          rw [Cur.setPa_eq] at ih
          obtain ⟨iha, ihr, ihp, ihq⟩ := ih
          refine ⟨fun y hy ↦ ?_, ihr, ihp, ihq⟩
          rw [hpa] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact pt_need h0 hG hsl hx.1 hx.2 hk he hob
          · exact iha y hy
        | @run s' ra e hpa hra hk hlv he =>
          rw [Cur.setRa_eq] at ih
          obtain ⟨iha, ihr, ihp, ihq⟩ := ih
          refine ⟨iha, fun y hy ↦ ?_, ihp, ihq⟩
          rw [hra] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact run_need h0 hG hsl hx.1 hx.2 hk he hob
          · exact ihr y hy
        | @pf s' offs pp' e hpa hra hpp hk hZ he =>
          rw [Cur.setPp_eq] at ih
          obtain ⟨iha, ihr, ihp, ihq⟩ := ih
          refine ⟨iha, ihr, fun y hy ↦ ?_, ihq⟩
          rw [hpp] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact pf_need h0 hG hsl hx.1 hx.2 hk (by rw [Nat.mod_eq_of_lt (sigCellX_lv he)]; exact he) hZ hob
          · exact ihp y hy
        | @q s' offs qa' e hpa hra hpp hqa hk hlv he =>
          rw [Cur.setQa_eq] at ih
          obtain ⟨iha, ihr, ihp, ihq⟩ := ih
          refine ⟨iha, ihr, ihp, fun y hy ↦ ?_⟩
          rw [hqa] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact q_need h0 hG hsl hx.1 hx.2 hk he hob
          · exact ihq y hy
        | kill hk hlv =>
          exact (dead_false h0 hG (dDead_parts (def_dead (hx.2 ▸ item_k hx.1 hk (by omega)) (by omega))).1).elim
      · exact needOk_done hd'
      · rw [NeedOk, ← h1, ← h2, ← h3, ← h4]; exact ih
    | _ => exact ih

end

end LeanVM.Guest.CoreMode.HLoc
