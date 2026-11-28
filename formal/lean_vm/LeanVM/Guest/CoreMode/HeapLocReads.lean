/-
  LeanVM.Guest.CoreMode.HeapLocReads

  What the lean heap walk's items at a statement establish: a load's read written, every heap bit a `log2Ceil`
  reads, a return's returned words' monomials.
-/

module

public import LeanVM.Guest.CoreMode.HeapLocWit

/-!
# Reads and returned words

Along the items of a position (`Steps`): a `load` with a read item (`fin`: one, where the certificate names a
witness) has its cell written (`steps_load`); a `log2Ceil` of heap bits has each bit it reads written
(`steps_bits`); a return's monomial items (kind 22) give its returned words (`steps_retM`).
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq_eq)

@[expose] public noncomputable section

variable {g : G} {S : Sem} {q : ℕ}

theorem k_r1 (cn : Cn) : cn.r1.k = cn.k := by simp [Cn.r1, mkCn_eq]
theorem k_f1 (cn : Cn) : cn.f1.k = cn.k := by simp [Cn.f1, mkCn_eq]
theorem k_e1 (cn : Cn) : cn.e1.k = cn.k := by simp [Cn.e1, mkCn_eq]
theorem k_w1 (cn : Cn) : cn.w1.k = cn.k := by simp [Cn.w1, mkCn_eq]
theorem k_k1 (cn : Cn) : cn.k1.k = cn.k + 1 := by simp [Cn.k1, mkCn_eq]

/-- **A read item's cell** (kind 7, `lv = 0`, a witness after it): written at `q`, the pointer's cell plus `r3`. -/
theorem read_w (h0 : B0 g.T) (hp : prodsOk g.T = true) (hS0 : g.T.nS = 0) (hG : GoodAt g.T S q) {so : Option Stmt}
    {c : Ctx} {pp fs : List Fr} {x : ℕ} (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q) (hk : x % 32 = 7)
    (hlv : fld x 297 16 = 0) {L : List ℕ} {cn : Cn} {cu : Cur} {cnE : Cn} {cuE : Cur}
    (hst : Steps g q so c pp fs L cn cu (.wit (fld x 105 18446744073709551616)) cnE cuE)
    (hI : ∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) :
    S.W q (cellAt S.σ (V.n (fld x 45 1048576)) (fld x 65 1048576)) := by
  have hw : S.Hd (.w (dec g.T (fld x 105 18446744073709551616))) q := steps_obl h0 hp hS0 hG hst hI
  subst hxq
  rw [← (defW_load hG (item_k hIx hk (by omega)) hlv).1]
  exact hw

/-- **A load with a read item has its cell written.** -/
theorem steps_load (h0 : B0 g.T) (hp : prodsOk g.T = true) (hS0 : g.T.nS = 0) (hG : GoodAt g.T S q) {d ptr : V}
    {off : ℕ} {c : Ctx} {pp fs : List Fr} (hrd : (readWitT g.rd d ptr off).isSome) :
    ∀ {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {cnE : Cn} {cuE : Cur},
      Steps g q (some (.atom (.load d ptr off))) c pp fs L cn cu ex cnE cuE →
      (∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) → cn.k = 0 → cnE.k ≠ 0 → S.W q (cellAt S.σ ptr off)
  | _, _, _, _, _, _, .nil _ _, _, h1, h2 => absurd h1 h2
  | _, cn, cu, _, _, _, .cons (x := x) ho hst, hI, hk0, hkE => by
    have hx := hI _ (List.mem_cons_self ..)
    have hI' : ∀ y ∈ _, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ hI y (List.mem_cons_of_mem _ hy)
    cases one_view ho with
    | wit => exact steps_load h0 hp hS0 hG hrd hst hI' hk0 hkE
    | witR => exact steps_load h0 hp hS0 hG hrd hst hI' hk0 hkE
    | rdef => exact steps_load h0 hp hS0 hG hrd hst hI' (by rw [k_r1, hk0]) hkE
    | facEnd => exact steps_load h0 hp hS0 hG hrd hst hI' hk0 hkE
    | facMid => exact steps_load h0 hp hS0 hG hrd hst hI' hk0 hkE
    | src => exact steps_load h0 hp hS0 hG hrd hst hI' hk0 hkE
    | fact => exact steps_load h0 hp hS0 hG hrd hst hI' (by rw [k_f1, hk0]) hkE
    | base => exact steps_load h0 hp hS0 hG hrd hst hI' (by rw [k_e1, hk0]) hkE
    | joinW => exact steps_load h0 hp hS0 hG hrd hst hI' (by rw [k_w1, hk0]) hkE
    | joinR => exact steps_load h0 hp hS0 hG hrd hst hI' (by rw [k_r1, hk0]) hkE
    | stmt _ _ _ hss h =>
      have hv := stmtItem_view h
      clear h
      cases hss
      cases hv with
      | load hs hk _ hlv hptr hoff hJ _ =>
        cases hs
        rcases hJ with hJ | ⟨-, hJ⟩
        · rw [hJ, Nat.beq_refl, Bool.cond_true] at hst
          have := read_w h0 hp hS0 hG hx.1 hx.2 hk hlv hst hI'
          rwa [← vIs_eq hptr, hoff] at this
        · rw [hJ] at hrd; cases hrd
      | loadW hs hk _ hlv hptr hoff hJ _ _ _ =>
        cases hs
        rcases hJ with hJ | ⟨-, hJ⟩
        · rw [hJ, Nat.beq_refl, Bool.cond_true] at hst
          have := read_w h0 hp hS0 hG hx.1 hx.2 hk hlv hst hI'
          rwa [← vIs_eq hptr, hoff] at this
        · rw [hJ] at hrd; cases hrd
      | log2 h1 => cases h1
      | mul h1 => cases h1
      | copy h1 => rcases h1 with h1 | h1 <;> cases h1
      | const h1 => cases h1
      | add h1 => cases h1
      | hint h1 => cases h1
      | call h1 => cases h1
      | callIf h1 => cases h1
      | ret h1 => cases h1
      | loopRet h1 => cases h1

/-- **A `log2Ceil` of heap bits has each bit it reads written**, from the items' count `cn.k`. -/
theorem steps_bits (h0 : B0 g.T) (hp : prodsOk g.T = true) (hS0 : g.T.nS = 0) (hG : GoodAt g.T S q) {ptr : V}
    {off len nbits : ℕ} {a : ℕ} {b : V} {c : Ctx} {pp fs : List Fr} :
    ∀ {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {cnE : Cn} {cuE : Cur},
      Steps g q (some (.atom (.hint (.log2Ceil (.heap ptr off len) nbits a b)))) c pp fs L cn cu ex cnE cuE →
      (∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) →
      ∀ k, cn.k ≤ k → k < cnE.k → S.W q (cellAt S.σ ptr (off + k))
  | _, _, _, _, _, _, .nil _ _, _, _, h1, h2 => absurd h2 (by omega)
  | _, cn, cu, _, _, _, .cons (x := x) ho hst, hI, k, hk1, hk2 => by
    have hx := hI _ (List.mem_cons_self ..)
    have hI' : ∀ y ∈ _, item g.T y = true ∧ fld y 5 1048576 = q := fun y hy ↦ hI y (List.mem_cons_of_mem _ hy)
    cases one_view ho with
    | wit => exact steps_bits h0 hp hS0 hG hst hI' k hk1 hk2
    | witR => exact steps_bits h0 hp hS0 hG hst hI' k hk1 hk2
    | rdef => exact steps_bits h0 hp hS0 hG hst hI' k (by rw [k_r1]; exact hk1) hk2
    | facEnd => exact steps_bits h0 hp hS0 hG hst hI' k hk1 hk2
    | facMid => exact steps_bits h0 hp hS0 hG hst hI' k hk1 hk2
    | src => exact steps_bits h0 hp hS0 hG hst hI' k hk1 hk2
    | fact => exact steps_bits h0 hp hS0 hG hst hI' k (by rw [k_f1]; exact hk1) hk2
    | base => exact steps_bits h0 hp hS0 hG hst hI' k (by rw [k_e1]; exact hk1) hk2
    | joinW => exact steps_bits h0 hp hS0 hG hst hI' k (by rw [k_w1]; exact hk1) hk2
    | joinR => exact steps_bits h0 hp hS0 hG hst hI' k (by rw [k_r1]; exact hk1) hk2
    | stmt _ _ _ hss h =>
      have hv := stmtItem_view h
      clear h
      cases hss
      cases hv with
      | log2 hs hk _ hlv hptr hoff _ _ =>
        cases hs
        rcases Nat.lt_or_ge cn.k k with hlt | hge
        · exact steps_bits h0 hp hS0 hG hst hI' k (by rw [k_k1]; omega) hk2
        · obtain rfl : k = cn.k := by omega
          have := read_w h0 hp hS0 hG hx.1 hx.2 hk hlv hst hI'
          rwa [← vIs_eq hptr, hoff] at this
      | load h1 => cases h1
      | loadW h1 => cases h1
      | mul h1 => cases h1
      | copy h1 => rcases h1 with h1 | h1 <;> cases h1
      | const h1 => cases h1
      | add h1 => cases h1
      | hint h1 hh => cases h1; cases hh
      | call h1 => cases h1
      | callIf h1 => cases h1
      | ret h1 => cases h1
      | loopRet h1 => cases h1

end

end LeanVM.Guest.CoreMode.HLoc
