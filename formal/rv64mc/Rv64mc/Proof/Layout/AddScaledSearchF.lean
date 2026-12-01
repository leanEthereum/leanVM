/-
  Rv64mc.Proof.Layout.AddScaledSearchF

  `Form::add_scaled`'s search (`AddScaledSearchT`) computes `Model.partitionPointRust`: with `self`'s terms' monomials
  `ms` and `other`'s current monomial `mo` in memory as `usize`s (`MonoAt`), it reaches instruction 54 with
  `partitionPointRust ms (· < mo)` in `x27`. `AddScaledSearchT`'s three loops again, each invariant with the values:
  the word comparisons with the prefix compared so far equal (`lt_iff_at`, `lt_iff_len`: the lexicographic order of
  `List ℕ` is the code's), the binary search with the Model's loop left to run (`partitionLoop`) equal to the whole.

  ## Main definitions

  * `MonoAt`, `MonosAt`, `AInvF`, `BInvF`, `HInvF`

  ## Main results

  * `lt_iff_at`, `lt_iff_len`
  * `loopAF`, `finalF`, `loopBF`, `bsearchF`, `searchF`
-/

import Rv64mc.Proof.Layout.AddScaledSearchT
import Rv64mc.Model.Layout

namespace Rv64mc.Proof.Layout.AddScaledSearchF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.AddScaledSearchT
open Rv64mc.Gen.Verifier.Layout.Form.AddScaled (Link tmpl)

/-! ## The order of monomials -/

theorem lt_iff_at : ∀ (j : Nat) {l1 l2 : List Nat} (h1 : j < l1.length) (h2 : j < l2.length),
    (∀ k, k < j → l1[k]? = l2[k]?) → l1[j] ≠ l2[j] → (l1 < l2 ↔ l1[j] < l2[j])
  | 0, a :: xs, b :: ys, _, _, _, hne => by
    simp only [List.getElem_cons_zero] at hne ⊢
    rw [List.cons_lt_cons_iff]; exact ⟨fun h => h.resolve_right fun h' => hne h'.1, .inl⟩
  | j + 1, a :: xs, b :: ys, h1, h2, heq, hne => by
    have hab : a = b := by simpa using heq 0 (by omega)
    subst hab
    simp only [List.getElem_cons_succ] at hne ⊢
    rw [List.cons_lt_cons_iff, lt_iff_at j (by simpa using h1) (by simpa using h2)
      (fun k hk => by simpa using heq (k + 1) (by omega)) hne]
    simp

theorem lt_iff_len : ∀ {l1 l2 : List Nat}, (∀ k, k < min l1.length l2.length → l1[k]? = l2[k]?) →
    (l1 < l2 ↔ l1.length < l2.length)
  | [], [], _ => by simp
  | [], _ :: _, _ => by simp [List.nil_lt_cons]
  | _ :: _, [], _ => by simp [List.not_lt_nil]
  | a :: xs, b :: ys, heq => by
    have hab : a = b := by simpa using heq 0 (by simp)
    subst hab
    rw [List.cons_lt_cons_iff, lt_iff_len fun k hk => by simpa using heq (k + 1) (by simp; omega)]
    simp

/-! ## Monomials in memory -/

/-- **The monomial `ms` at the vector header `a`**: its length word and its elements as `usize`s. -/
def MonoAt (M : MachineState) (a : Word) (ms : List Nat) : Prop :=
  (M.getMem (a + 16#64)).toNat = ms.length ∧ (∀ x ∈ ms, x < 2 ^ 64) ∧
    ∀ k (h : k < ms.length), M.getMem (M.getMem (a + 8#64) + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 ms[k]

/-- **The monomials `ms` of the terms from `P`**, 40 bytes each. -/
def MonosAt (M : MachineState) (P : Word) (ms : List (List Nat)) : Prop :=
  ∀ t (h : t < ms.length), MonoAt M (P + BitVec.ofNat 64 (40 * t)) ms[t]

/-- An unsigned comparison of two `usize`s is the `Nat` one. -/
theorem ult_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BinOp.ult.eval (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)).toNat = if x < y then 1 else 0 := by
  simp only [BinOp.eval, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases h : x < y <;> simp [h]

theorem ofNat_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : BitVec.ofNat 64 x = BitVec.ofNat 64 y) :
    x = y := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- A cursor `j` words into a buffer, as a word. -/
theorem cur_eq {x q : Word} {j : Nat} (h : x.toNat = q.toNat + 8 * j) : x = q + BitVec.ofNat 64 (8 * j) :=
  BitVec.eq_of_toNat_eq (by rw [h, toNat_add_ofNat (by have := x.isLt; omega)])

/-! ## The comparison after the search -/

/-- `AInv` with the two monomials' values, the `j` words compared so far equal. -/
def AInvF (sp a o e P n idx l1 l2 q1 q2 : Word) (ms1 ms2 : List Nat) (M : MachineState) (c : Nat)
    (R : Reg → Word) (M' : MachineState) : Prop :=
  M' = M ∧ SKeep sp a o e P n R ∧ R .x12 = idx ∧ R .x13 = l1 ∧ R .x10 = l2 ∧ R .x14 = BitVec.ofNat 64 (c + 1) ∧
    c + 1 < 2 ^ 64 ∧ ∃ j, j + c = min l1.toNat l2.toNat ∧ (R .x15).toNat = q1.toNat + 8 * j ∧
      (R .x11).toNat = q2.toNat + 8 * j ∧ ∀ k, k < j → ms1[k]? = ms2[k]?

/-- The two monomials' words, `ms1` from `q1` and `ms2` from `q2`, as `usize`s. -/
def Vals (M : MachineState) (l1 l2 q1 q2 : Word) (ms1 ms2 : List Nat) : Prop :=
  l1.toNat = ms1.length ∧ l2.toNat = ms2.length ∧ (∀ x ∈ ms1, x < 2 ^ 64) ∧ (∀ x ∈ ms2, x < 2 ^ 64) ∧
    (∀ k (h : k < ms1.length), M.getMem (q1 + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 ms1[k]) ∧
    ∀ k (h : k < ms2.length), M.getMem (q2 + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 ms2[k]

/-- The two words at `j` differ: the comparison is theirs. -/
theorem at_ne {M : MachineState} {l1 l2 q1 q2 : Word} {ms1 ms2 : List Nat} (hv : Vals M l1 l2 q1 q2 ms1 ms2)
    {j : Nat} (hj1 : j < l1.toNat) (hj2 : j < l2.toNat) (heq : ∀ k, k < j → ms1[k]? = ms2[k]?)
    (hne : M.getMem (q1 + BitVec.ofNat 64 (8 * j)) ≠ M.getMem (q2 + BitVec.ofNat 64 (8 * j))) :
    (BinOp.ult.eval (M.getMem (q1 + BitVec.ofNat 64 (8 * j))) (M.getMem (q2 + BitVec.ofNat 64 (8 * j)))).toNat =
      if ms1 < ms2 then 1 else 0 := by
  obtain ⟨e1, e2, b1, b2, w1, w2⟩ := hv
  have h1 : j < ms1.length := by omega
  have h2 : j < ms2.length := by omega
  rw [w1 j h1, w2 j h2] at hne ⊢
  have hn : ms1[j] ≠ ms2[j] := fun h => hne (by rw [h])
  rw [ult_ofNat (b1 _ (List.getElem_mem h1)) (b2 _ (List.getElem_mem h2))]
  have := lt_iff_at j h1 h2 heq hn
  by_cases h : ms1 < ms2
  · simp only [h, this.1 h, ↓reduceIte]
  · have h' : ¬ ms1[j] < ms2[j] := fun h' => h (this.2 h')
    simp only [h, h', ↓reduceIte]

/-- The two words at `j` equal: the next prefix is equal. -/
theorem at_eq {M : MachineState} {l1 l2 q1 q2 : Word} {ms1 ms2 : List Nat} (hv : Vals M l1 l2 q1 q2 ms1 ms2)
    {j : Nat} (hj1 : j < l1.toNat) (hj2 : j < l2.toNat) (heq : ∀ k, k < j → ms1[k]? = ms2[k]?)
    (he : M.getMem (q1 + BitVec.ofNat 64 (8 * j)) = M.getMem (q2 + BitVec.ofNat 64 (8 * j))) :
    ∀ k, k < j + 1 → ms1[k]? = ms2[k]? := by
  obtain ⟨e1, e2, b1, b2, w1, w2⟩ := hv
  have h1 : j < ms1.length := by omega
  have h2 : j < ms2.length := by omega
  rw [w1 j h1, w2 j h2] at he
  have := ofNat_inj (b1 _ (List.getElem_mem h1)) (b2 _ (List.getElem_mem h2)) he
  intro k hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · exact heq k hk
  · rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, this]

/-- The whole common prefix equal: the comparison is the lengths'. -/
theorem at_end {l1 l2 q1 q2 : Word} {M : MachineState} {ms1 ms2 : List Nat} (hv : Vals M l1 l2 q1 q2 ms1 ms2)
    {j : Nat} (hj : j = min l1.toNat l2.toNat) (heq : ∀ k, k < j → ms1[k]? = ms2[k]?) :
    (BinOp.ult.eval l1 l2).toNat = if ms1 < ms2 then 1 else 0 := by
  obtain ⟨e1, e2, -, -, -, -⟩ := hv
  have := lt_iff_len (l1 := ms1) (l2 := ms2) fun k hk => heq k (by omega)
  simp only [BinOp.eval, BitVec.ult]
  by_cases h : ms1 < ms2
  · have := this.1 h; split <;> simp_all
  · have := fun h' => h (this.2 h'); split <;> simp_all; omega

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- A candidate plus a comparison, as a number. -/
theorem add_ult {x n : Word} {b : Nat} (a c : Word) (h : x.toNat < n.toNat) (hb : (BinOp.ult.eval a c).toNat = b) :
    (x + BinOp.ult.eval a c).toNat = x.toNat + b := by
  have := ult_le a c; have := n.isLt; rw [BitVec.toNat_add, hb]; omega

set_option rv_sym.heap true in
/-- **The comparison after the search**, from its head (41) to instruction 54: the index `idx` plus whether `ms1`
    is below `ms2`. -/
theorem loopAF (hp : p[i]? = some (tmpl L)) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M : MachineState} {sp a o e P n idx l1 l2 q1 q2 : Word} {ms1 ms2 : List Nat}
    (hnx : (env.next M).toNat ≤ 0x78000000) (hb1 : BufT env M l1 q1 8) (hb2 : BufT env M l2 q2 8)
    (hv : Vals M l1 l2 q1 q2 ms1 ms2) (hidx : idx.toNat < n.toNat)
    (h54 : ∀ R', SKeep sp a o e P n R' → (R' .x27).toNat = idx.toNat + (if ms1 < ms2 then 1 else 0) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R', M⟩) :
    ∀ c R M', AInvF sp a o e P n idx l1 l2 q1 q2 ms1 ms2 M c R M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 82, ret, top⟩ :: rest, R, M'⟩ := by
  refine Total.loop (I := rvIsa) (AInvF sp a o e P n idx l1 l2 q1 q2 ms1 ms2 M) fun c R M' hI ih => ?_
  obtain ⟨rfl, ⟨k2, k18, k19, k22, k23, k24, k25⟩, h12, h13, h10, h14, hc1, j, hj, h15, h11, heq⟩ := hI
  have hR := And.intro k2 (And.intro k18 (And.intro k19 (And.intro k22 (And.intro k23 (And.intro k24 (And.intro k25
    (And.intro h12 (And.intro h13 (And.intro h10 h14)))))))))
  clear k2 k18 k19 k22 k23 k24 k25 h12 h13 h10 h14
  have hlt : c ≠ 0 → j < l1.toNat ∧ j < l2.toNat := fun h => by omega
  have w15 := fun h => buf_word hb1 hnx (hlt h).1 h15
  have w11 := fun h => buf_word hb2 hnx (hlt h).2 h11
  have e14 := cnt_dec hc1
  have c15 := cur_eq h15
  have c11 := cur_eq h11
  have hk : ∀ R', R' .x2 = sp → R' .x18 = a → R' .x19 = o → R' .x22 = e → R' .x23 = 1#64 → R' .x24 = P →
      R' .x25 = n → SKeep sp a o e P n R' := fun _ h1 h2 h3 h4 h5 h6 h7 => ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rv_introT hR
  rv_symT hp stop [108]
  · have hc0 : c = 0 := by
      have := congrArg BitVec.toNat hc; rw [e14] at this; simpa using this
    exact h54 _ (hk _ rfl rfl rfl rfl rfl rfl rfl)
      (add_ult _ _ hidx (at_end hv (by omega) heq))
  all_goals try (have hc0 : c ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [e14, h]; rfl)))
  all_goals try (have hc0 : c ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq (by rw [e14, h]; rfl)))
  · exact (w15 hc0).1
  · exact (w15 hc0).2
  · exact (w11 hc0).1
  · exact (w11 hc0).2
  · refine ih (c - 1) _ _ (by omega) ⟨rfl, hk _ rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl,
      BitVec.eq_of_toNat_eq ?_, by omega, j + 1, by omega, buf_next hb1 hnx (hlt hc0).1 h15,
      buf_next hb2 hnx (hlt hc0).2 h11, at_eq hv (hlt hc0).1 (hlt hc0).2 heq (by rw [← c15, ← c11]; exact hc)⟩
    simp only [Tactic.rf]; rw [e14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · exact h54 _ (hk _ rfl rfl rfl rfl rfl rfl rfl)
      (add_ult _ _ hidx (by rw [c15, c11]; exact at_ne hv (hlt hc0).1 (hlt hc0).2 heq (by rw [← c15, ← c11]; exact hc)))

/-- `other`'s monomial `ms` from `q`, of length `l`. -/
def OVals (M : MachineState) (l q : Word) (ms : List Nat) : Prop :=
  l.toNat = ms.length ∧ (∀ x ∈ ms, x < 2 ^ 64) ∧
    ∀ k (h : k < ms.length), M.getMem (q + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 ms[k]

theorem vals_of {M : MachineState} {T l2 q2 : Word} {ms1 ms2 : List Nat} (h1 : MonoAt M T ms1)
    (h2 : OVals M l2 q2 ms2) : Vals M (M.getMem (T + 16#64)) l2 (M.getMem (T + 8#64)) q2 ms1 ms2 :=
  ⟨h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2, h2.2.2⟩

set_option rv_sym.heap true in
/-- **The search's last comparison**, from instruction 31 (pc 62), candidate `idx` below the length, its monomial
    `ms1`, to instruction 54. -/
theorem finalF (hp : p[i]? = some (tmpl L)) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M : MachineState} {sp a o e P n idx l2 q2 : Word} {ms1 ms2 : List Nat} (hnx : (env.next M).toNat ≤ 0x78000000)
    (hW1 : env.heapEnd.toNat ≤ 0x78000000) (hna : 0xa0000000 ≤ env.nextAddr.toNat)
    (hT : VecT env M (P + (idx <<< 5 + idx <<< 3)) 8) (hb2 : BufT env M l2 q2 8) (hidx : idx.toNat < n.toNat)
    (hm1 : MonoAt M (P + (idx <<< 5 + idx <<< 3)) ms1) (hm2 : OVals M l2 q2 ms2)
    (h54 : ∀ R', SKeep sp a o e P n R' → (R' .x27).toNat = idx.toNat + (if ms1 < ms2 then 1 else 0) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R', M⟩) :
    ∀ R, SKeep sp a o e P n R → R .x12 = idx → R .x10 = l2 → R .x11 = q2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩ := by
  intro R ⟨k2, k18, k19, k22, k23, k24, k25⟩ h12 h10 h11
  have hR := And.intro k2 (And.intro k18 (And.intro k19 (And.intro k22 (And.intro k23 (And.intro k24 (And.intro k25
    (And.intro h12 (And.intro h10 h11))))))))
  clear k2 k18 k19 k22 k23 k24 k25 h12 h10 h11
  obtain ⟨hb1, hle, hcap⟩ := vecT_buf hT
  rw [vecLen_eq, vecPtr_eq] at hb1
  rw [vecLen_eq] at hle
  rw [vecCap_eq] at hle hcap
  have w8 : inWindow (P + (idx <<< 5 + idx <<< 3) + 8#64) 8 = true := inWin_word hT.1 (by decide) hW1 hna
  have w16 : inWindow (P + (idx <<< 5 + idx <<< 3) + 16#64) 8 = true := inWin_word hT.1 (by decide) hW1 hna
  have hA := loopAF hp (sp := sp) (a := a) (o := o) (e := e) (P := P) hnx hb1 hb2 (vals_of hm1 hm2) hidx h54
  rv_introT hR
  rv_symT hp stop [82]
  all_goals
    simp only [BitVec.lt_def, BitVec.le_def] at hc
    refine hA (min (M.getMem (P + (idx <<< 5 + idx <<< 3) + 16#64)).toNat l2.toNat) _ _ ⟨rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, BitVec.eq_of_toNat_eq ?_, by omega, 0, by omega,
      by simp only [Tactic.rf]; omega, by simp only [Tactic.rf]; omega, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    simp only [Tactic.rf]
    rw [toNat_add_ofNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem pick_pos {u x y : Word} {b : Prop} [Decidable b] (hu : u.toNat = if b then 1 else 0) (h : ¬ u = 0#64) :
    x = if b then x else y := by
  by_cases hb : b
  · simp [hb]
  · simp only [hb, ↓reduceIte] at hu; exact absurd (BitVec.eq_of_toNat_eq hu) h

theorem pick_neg {u x y : Word} {b : Prop} [Decidable b] (hu : u.toNat = if b then 1 else 0) (h : u = 0#64) :
    y = if b then x else y := by
  by_cases hb : b
  · simp only [hb, ↓reduceIte, h] at hu; simp at hu
  · simp [hb]

/-- `BInv` with the two monomials' values, the `j` words compared so far equal. -/
def BInvF (sp a o e P n l1 l2 q1 q2 Z B mid h : Word) (ms1 ms2 : List Nat) (M : MachineState) (c : Nat)
    (R : Reg → Word) (M' : MachineState) : Prop :=
  M' = M ∧ SKeep sp a o e P n R ∧ R .x10 = l2 ∧ R .x11 = q2 ∧ R .x12 = mid ∧ R .x13 = Z ∧ R .x14 = B ∧ R .x15 = h ∧
    R .x16 = l1 ∧ R .x17 = BitVec.ofNat 64 (c + 1) ∧ c + 1 < 2 ^ 64 ∧
    ∃ j, j + c = min l1.toNat l2.toNat ∧ (R .x5).toNat = q1.toNat + 8 * j ∧ (R .x6).toNat = q2.toNat + 8 * j ∧
      ∀ k, k < j → ms1[k]? = ms2[k]?

set_option rv_sym.heap true in
/-- **The comparison inside the search**, from its head (148, pc 296) to the search's join (132, pc 264): the
    candidate `mid` kept when `ms1` is below `ms2`, else the range's start `B`. -/
theorem loopBF (hp : p[i]? = some (tmpl L)) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M : MachineState} {sp a o e P n l1 l2 q1 q2 Z B mid h : Word} {ms1 ms2 : List Nat}
    (hnx : (env.next M).toNat ≤ 0x78000000) (hb1 : BufT env M l1 q1 8) (hb2 : BufT env M l2 q2 8)
    (hv : Vals M l1 l2 q1 q2 ms1 ms2)
    (h264 : ∀ R', SKeep sp a o e P n R' → R' .x10 = l2 → R' .x11 = q2 → R' .x12 = (if ms1 < ms2 then mid else B) →
      R' .x13 = Z → R' .x14 = B → R' .x15 = h →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 264, ret, top⟩ :: rest, R', M⟩) :
    ∀ c R M', BInvF sp a o e P n l1 l2 q1 q2 Z B mid h ms1 ms2 M c R M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 296, ret, top⟩ :: rest, R, M'⟩ := by
  refine Total.loop (I := rvIsa) (BInvF sp a o e P n l1 l2 q1 q2 Z B mid h ms1 ms2 M) fun c R M' hI ih => ?_
  obtain ⟨rfl, ⟨k2, k18, k19, k22, k23, k24, k25⟩, h10, h11, h12, h13, h14, h15, h16, h17, hc1, j, hj, h5, h6,
    heq⟩ := hI
  have hR := And.intro k2 (And.intro k18 (And.intro k19 (And.intro k22 (And.intro k23 (And.intro k24 (And.intro k25
    (And.intro h10 (And.intro h11 (And.intro h12 (And.intro h13 (And.intro h14 (And.intro h15 (And.intro h16
    h17)))))))))))))
  clear k2 k18 k19 k22 k23 k24 k25 h10 h11 h12 h13 h14 h15 h16 h17
  have hlt : c ≠ 0 → j < l1.toNat ∧ j < l2.toNat := fun h => by omega
  have w5 := fun h => buf_word hb1 hnx (hlt h).1 h5
  have w6 := fun h => buf_word hb2 hnx (hlt h).2 h6
  have e17 := cnt_dec hc1
  have c5 := cur_eq h5
  have c6 := cur_eq h6
  rv_introT hR
  rv_symT hp stop [264]
  · exact h264 _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
      (pick_pos (at_end hv (by have := congrArg BitVec.toNat hc_1; rw [e17] at this; simp at this; omega) heq) hc)
      rfl rfl rfl
  · exact h264 _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
      (pick_neg (at_end hv (by have := congrArg BitVec.toNat hc_1; rw [e17] at this; simp at this; omega) heq) hc)
      rfl rfl rfl
  all_goals try (have hc0 : c ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [e17, h]; rfl)))
  all_goals try (have hc0 : c ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq (by rw [e17, h]; rfl)))
  · exact (w5 hc0).1
  · exact (w5 hc0).2
  · exact (w6 hc0).1
  · exact (w6 hc0).2
  · refine ih (c - 1) _ _ (by omega) ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      BitVec.eq_of_toNat_eq ?_, by omega, j + 1, by omega, buf_next hb1 hnx (hlt hc0).1 h5,
      buf_next hb2 hnx (hlt hc0).2 h6, at_eq hv (hlt hc0).1 (hlt hc0).2 heq (by rw [← c5, ← c6]; exact hc)⟩
    simp only [Tactic.rf]; rw [e17, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · have hu := at_ne hv (hlt hc0).1 (hlt hc0).2 heq (by rw [← c5, ← c6]; exact hc_2)
    rw [← c5, ← c6] at hu
    exact h264 _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (pick_pos hu hc) rfl rfl rfl
  · have hu := at_ne hv (hlt hc0).1 (hlt hc0).2 heq (by rw [← c5, ← c6]; exact hc_2)
    rw [← c5, ← c6] at hu
    exact h264 _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (pick_neg hu hc) rfl rfl rfl

/-! ## The binary search -/

/-- The search's predicate on `self`'s monomials: below `other`'s monomial `mo`. -/
def lessP (mo : List Nat) (m : List Nat) : Bool := decide (m < mo)

theorem predAt_eq {α : Type} {l : List α} {pred : α → Bool} {k : Nat} (h : k < l.length) :
    Model.predAt l pred k = pred l[k] := by
  simp [Model.predAt, List.getElem?_eq_getElem h]

theorem loop_step {α : Type} (l : List α) (pred : α → Bool) {k B : Nat} (h : 1 < k) :
    Model.partitionLoop l pred k B =
      Model.partitionLoop l pred (k - k / 2) (if Model.predAt l pred (B + k / 2) then B + k / 2 else B) := by
  rw [Model.partitionLoop]; simp [h]

theorem loop_end {α : Type} (l : List α) (pred : α → Bool) {k B : Nat} (h : k ≤ 1) :
    Model.partitionLoop l pred k B = B := by
  rw [Model.partitionLoop]; simp [show ¬ 1 < k by omega]

/-- The candidate kept, as a number: the Model's choice. -/
theorem pick_toNat {ms : List (List Nat)} {mo : List Nat} {mid B : Word} (h : mid.toNat < ms.length) :
    (if ms[mid.toNat] < mo then mid else B).toNat =
      if Model.predAt ms (lessP mo) mid.toNat then mid.toNat else B.toNat := by
  rw [predAt_eq h]; unfold lessP; by_cases hc : ms[mid.toNat] < mo <;> simp [hc]

/-- The binary search at its head (135): `HInv`, with the Model's loop from the range left (`k` from `x14`) the
    whole search's `W`. -/
def HInvF (sp a o e P n l2 q2 : Word) (ms : List (List Nat)) (mo : List Nat) (M : MachineState) (k : Nat)
    (R : Reg → Word) (M' : MachineState) : Prop :=
  HInv sp a o e P n l2 q2 M k R M' ∧
    Model.partitionLoop ms (lessP mo) k (R .x14).toNat = Model.partitionLoop ms (lessP mo) ms.length 0

/-- The final index: the candidate `v` where the Model's loop ends, plus its comparison. -/
theorem final_idx {ms : List (List Nat)} {mo : List Nat} {v : Word} (hv : v.toNat < ms.length)
    (hW : v.toNat = Model.partitionLoop ms (lessP mo) ms.length 0) :
    v.toNat + (if ms[v.toNat] < mo then 1 else 0) = Model.partitionPointRust ms (lessP mo) := by
  unfold Model.partitionPointRust
  have hne : ms.length ≠ 0 := by omega
  simp only [hne, ↓reduceIte, ← hW, predAt_eq hv, lessP]
  by_cases hc : ms[v.toNat] < mo <;> simp [hc]

set_option rv_sym.heap true in
/-- **The binary search**, from its head (135, pc 270) to instruction 54, the index the Model's. -/
theorem bsearchF (hp : p[i]? = some (tmpl L)) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M : MachineState} {sp a o e P n l2 q2 : Word} {ms : List (List Nat)} {mo : List Nat}
    (hnx : (env.next M).toNat ≤ 0x78000000)
    (hW1 : env.heapEnd.toNat ≤ 0x78000000) (hna : 0xa0000000 ≤ env.nextAddr.toNat)
    (hterms : TermsT env M P n.toNat) (hn40 : 40 * n.toNat < 2 ^ 64) (hb2 : BufT env M l2 q2 8)
    (hms : MonosAt M P ms) (hlen : n.toNat = ms.length) (hmo : OVals M l2 q2 mo)
    (h54 : ∀ R', SKeep sp a o e P n R' → (R' .x27).toNat = Model.partitionPointRust ms (lessP mo) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R', M⟩) :
    ∀ k R M', HInvF sp a o e P n l2 q2 ms mo M k R M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 270, ret, top⟩ :: rest, R, M'⟩ := by
  refine Total.loop (I := rvIsa) (HInvF sp a o e P n l2 q2 ms mo M) fun k R M' hI ih => ?_
  obtain ⟨⟨rfl, ⟨k2, k18, k19, k22, k23, k24, k25⟩, h10, h11, h13, hk2, h14⟩, hW⟩ := hI
  have hR := And.intro k2 (And.intro k18 (And.intro k19 (And.intro k22 (And.intro k23 (And.intro k24 (And.intro k25
    (And.intro h10 h11)))))))
  clear k2 k18 k19 k22 k23 k24 k25 h10 h11
  have ehalf : (R .x13 >>> 1).toNat = k / 2 := by
    rw [BitVec.toNat_ushiftRight, h13, Nat.shiftRight_eq_div_pow]
  have erest : (R .x13 - R .x13 >>> 1).toNat = k - k / 2 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ehalf, h13]; omega), ehalf, h13]
  have hmid : (R .x13 >>> 1 + R .x14).toNat = k / 2 + (R .x14).toNat := by
    rw [BitVec.toNat_add, ehalf]; have := n.isLt; omega
  have hmonoT : ∀ x : Word, ∀ hx : x.toNat < ms.length, MonoAt M' (P + (x <<< 5 + x <<< 3)) ms[x.toNat] :=
    fun x hx => by
      rw [sh40 (by omega)]; exact hms _ hx
  have h264 : ∀ v : Word, v.toNat + (k - k / 2) ≤ n.toNat →
      Model.partitionLoop ms (lessP mo) (k - k / 2) v.toNat = Model.partitionLoop ms (lessP mo) ms.length 0 →
      ∀ R', SKeep sp a o e P n R' → R' .x10 = l2 →
      R' .x11 = q2 → R' .x12 = v → R' .x13 = R .x13 → R' .x14 = R .x14 → R' .x15 = R .x13 >>> 1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 264, ret, top⟩ :: rest, R', M'⟩ := by
    intro v hv hWv R' ⟨k2, k18, k19, k22, k23, k24, k25⟩ h10 h11 h12 h13' h14' h15
    have hR' := And.intro k2 (And.intro k18 (And.intro k19 (And.intro k22 (And.intro k23 (And.intro k24
      (And.intro k25 (And.intro h10 (And.intro h11 (And.intro h12 (And.intro h13' (And.intro h14' h15)))))))))))
    clear k2 k18 k19 k22 k23 k24 k25 h10 h11 h12 h13' h14' h15
    have hvn : v.toNat < n.toNat := by omega
    rv_introT hR'
    rv_symT hp stop [62, 270]
    · rw [BitVec.le_def, erest] at hc
      simp only [BitVec.toNat_ofNat] at hc
      refine finalF hp hnx hW1 hna (termT hterms hvn hn40) hb2 hvn (hmonoT v (by omega)) hmo
        (fun R'' hk hx => h54 R'' hk ?_) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
      rw [hx]
      exact final_idx (by omega) (by rw [← hWv, loop_end _ _ (by omega)])
    · rw [BitVec.lt_def, erest] at hc
      exact ih (k - k / 2) _ _ (by omega) ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, erest,
        by simp only [BitVec.toNat_ofNat] at hc; omega, by simp only [Tactic.rf]; omega⟩, by
          simp only [Tactic.rf]; exact hWv⟩
  have hmn : (R .x13 >>> 1 + R .x14).toNat < n.toNat := by omega
  have hT := termT hterms hmn hn40
  obtain ⟨hb1, hle, hcap⟩ := vecT_buf hT
  rw [vecLen_eq, vecPtr_eq] at hb1
  rw [vecLen_eq] at hle
  rw [vecCap_eq] at hle hcap
  have hal := hT.2.1.2.1
  have w8 : inWindow (P + ((R .x13 >>> 1 + R .x14) <<< 5 + (R .x13 >>> 1 + R .x14) <<< 3) + 8#64) 8 = true :=
    inWin_word hT.1 (by decide) hW1 hna
  have w16 : inWindow (P + ((R .x13 >>> 1 + R .x14) <<< 5 + (R .x13 >>> 1 + R .x14) <<< 3) + 16#64) 8 = true :=
    inWin_word hT.1 (by decide) hW1 hna
  have hlt := vecT_lt hT
  have hmn' : (R .x13 >>> 1 + R .x14).toNat < ms.length := by omega
  have hm1 := hmonoT (R .x13 >>> 1 + R .x14) hmn'
  have hB := loopBF hp (sp := sp) (a := a) (o := o) (e := e) (P := P) (n := n) (mid := R .x13 >>> 1 + R .x14)
    (B := R .x14) (Z := R .x13) (h := R .x13 >>> 1) hnx hb1 hb2 (vals_of hm1 hmo)
    fun R' hk h10 h11 h12 h13' h14' h15 => by
      refine h264 _ ?_ ?_ R' hk h10 h11 h12 h13' h14' h15
      · by_cases hc : ms[(R .x13 >>> 1 + R .x14).toNat] < mo <;> simp only [hc, ↓reduceIte] <;> omega
      · rw [pick_toNat (by omega), hmid, ← hW, loop_step _ _ (show 1 < k by omega), Nat.add_comm]
  rv_introT hR
  rv_symT hp stop [296]
  all_goals
    simp only [BitVec.lt_def, BitVec.le_def] at hc
    refine hB (min (M'.getMem (P + ((R .x13 >>> 1 + R .x14) <<< 5 + (R .x13 >>> 1 + R .x14) <<< 3) +
      16#64)).toNat l2.toNat) _ _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      BitVec.eq_of_toNat_eq ?_, by omega, 0, by omega, by simp only [Tactic.rf]; omega,
      by simp only [Tactic.rf]; omega, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    simp only [Tactic.rf]
    rw [toNat_add_ofNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

set_option rv_sym.heap true in
/-- **The search**, from the outer loop's head (25, pc 50) to instruction 54: `self`'s monomials `ms`, `other`'s
    current one `mo`, the index `partitionPointRust ms (· < mo)`. -/
theorem searchF (hp : p[i]? = some (tmpl L)) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M : MachineState} {sp a o e : Word} {ms : List (List Nat)} {mo : List Nat}
    (hnx : (env.next M).toNat ≤ 0x78000000)
    (hW1 : env.heapEnd.toNat ≤ 0x78000000) (hna : 0xa0000000 ≤ env.nextAddr.toNat)
    (hself : FormT env M a) (ho : VecT env M o 8) (hms : MonosAt M (M.getMem (a + 8#64)) ms)
    (hlen : (M.getMem (a + 16#64)).toNat = ms.length) (hmo : OVals M (M.getMem (o + 16#64)) (M.getMem (o + 8#64)) mo)
    (h54 : ∀ R', SKeep sp a o e (M.getMem (a + 8#64)) (M.getMem (a + 16#64)) R' →
      (R' .x27).toNat = Model.partitionPointRust ms (lessP mo) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R', M⟩) :
    ∀ R, R .x2 = sp → R .x18 = a → R .x19 = o → R .x22 = e → R .x23 = 1#64 → R .x24 = M.getMem (a + 8#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩ := by
  intro R k2 k18 k19 k22 k23 k24
  have hR := And.intro k2 (And.intro k18 (And.intro k19 (And.intro k22 (And.intro k23 k24))))
  clear k2 k18 k19 k22 k23 k24
  have hterms := hself.2
  rw [vecPtr_eq, vecLen_eq] at hterms
  have hn40 : 40 * (M.getMem (a + 16#64)).toNat < 2 ^ 64 := by
    have h := vecT_buf hself.1
    rw [vecLen_eq, vecCap_eq] at h
    omega
  have hbo := (vecT_buf ho).1
  rw [vecLen_eq, vecPtr_eq] at hbo
  have wa : inWindow (a + 16#64) 8 = true := inWin_word hself.1.1 (by decide) hW1 hna
  have wo8 : inWindow (o + 8#64) 8 = true := inWin_word ho.1 (by decide) hW1 hna
  have wo16 : inWindow (o + 16#64) 8 = true := inWin_word ho.1 (by decide) hW1 hna
  have hala := hself.1.2.1.2.1
  have halo := ho.2.1.2.1
  have hla := vecT_lt hself.1
  have hlo := vecT_lt ho
  rv_introT hR
  rv_symT hp stop [62, 108, 270]
  · refine h54 _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    have h0 : ms.length = 0 := by rw [← hlen, hc]; rfl
    simp only [Tactic.rf, Model.partitionPointRust, h0]; rfl
  · have h0 : (M.getMem (a + 16#64)).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq h)
    have h1 : (M.getMem (a + 16#64)).toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq h)
    exact bsearchF hp hnx hW1 hna hterms hn40 hbo hms hlen hmo h54 (M.getMem (a + 16#64)).toNat _ _
      ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, by omega, by simp only [Tactic.rf]; simp⟩,
        by simp only [Tactic.rf]; rw [hlen]; rfl⟩
  · have h1 : (M.getMem (a + 16#64)).toNat = 1 := by rw [hc]; rfl
    have hm0 : MonoAt M (M.getMem (a + 8#64) + ((0#64) <<< 5 + (0#64) <<< 3)) ms[0] := by
      have := hms 0 (by omega); simpa using this
    refine finalF hp hnx hW1 hna (termT hterms (x := 0#64) (by simp; omega) hn40) hbo (by simp; omega) hm0 hmo
      (fun R' hk hx => h54 R' hk ?_) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
    rw [hx]
    exact final_idx (v := 0#64) (by simp; omega) (by rw [← hlen, h1, loop_end _ _ (by omega)]; rfl)

end Rv64mc.Proof.Layout.AddScaledSearchF
