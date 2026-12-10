/-
  LeanVM.Guest.CheckSound

  Soundness of the checker: a function whose check passes satisfies its core IR relation, under
  its callees' contracts.
-/

module

public import LeanVM.Guest.Exec
public import LeanVM.Guest.Check
public import LeanVM.Guest.CoreLoc
import Mathlib.Data.List.GetD
import LeanVM.Guest.Value.FieldBits
import LeanVM.Parameters.Field
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.GroupWithZero.Idempotent

/-!
# Soundness of the checker

On a memory `L` and a frame `fp`, the valuation of a check reads every core value from its
certificate cell (`val`). A book holds when every atom filed in it holds (`BookHolds`); passing an
item keeps that (`BookHolds.addFact`), and each of the checker's tests for a core atom implies the
atom under the valuation (`atomOk_sound`).
-/

namespace LeanVM.Guest.Check

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec

@[expose] public section

/-! ## Words of the frame -/

section Words

variable {κ : ℕ} (L : MemoryImage κ) (free : Registers K → Vector UInt8 18) (fp : K)

/-- The word in frame cell `o`, `0` if none. -/
noncomputable def wd (o : ℕ) : E := (L.read (fp * addressOfIndex o)).getD 0

/-- The valuation of a check: every value is the word in its cell. -/
noncomputable def val (loc : Trie ℕ) : Core.Val := fun v ↦ wd L fp (cellOf loc v)

/-- The valuation of a function's check: every value is the word in its cell. -/
noncomputable def valG (C : Cert) : Core.Val := fun v ↦ wd L fp (C.locs.getD v.idx 0)

/-- The `n` words of the frame from cell `o`. -/
noncomputable def frameWords (o n : ℕ) : List E := (List.range n).map fun i ↦ wd L fp (o + i)

/-- The atoms filed in a book hold. -/
def BookHolds (B : Book) : Prop := ∀ o, ∀ a ∈ look B o, a.Holds L free fp

/-- The bounds hold: `fp[c] = g^e` with `e < n` for each `(c, n)`. -/
def BndHolds (bnd : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ bnd, ∃ e < p.2, L.read (fp * addressOfIndex p.1) = some (ofK (addressOfIndex e))

end Words

section Basic

variable {κ : ℕ} {L : MemoryImage κ} {free : Registers K → Vector UInt8 18} {fp : K}

theorem wd_of {o : ℕ} {v : E} (h : L.read (fp * addressOfIndex o) = some v) : wd L fp o = v := by
  simp [wd, h]

theorem look_addKey {a b : Exec.Atom} {B : Book} {o o' : ℕ} (h : b ∈ look (addKey a B o) o') :
    b = a ∨ b ∈ look B o' := by
  have e : addKey a B o = B.set (a :: look B o) envDepth o := by
    unfold addKey
    rw [listSeq_eq, setF_eq]
  rw [e] at h
  have h' : b ∈ ((B.set (a :: look B o) envDepth o).get o').getD [] := by
    simpa [look, getF_eq] using h
  rcases hg : (B.set (a :: look B o) envDepth o).get o' with _ | l
  · simp [hg] at h'
  · rw [hg] at h'
    rcases Trie.get_set hg with ⟨rfl, rfl⟩ | h''
    · simpa using h'
    · right
      simpa [look, getF_eq, h''] using h'

theorem BookHolds.nil : BookHolds L free fp .nil := fun _ _ h ↦ by simp [look, getF_eq] at h

theorem BookHolds.addFact {B : Book} (hB : BookHolds L free fp B) {a : Exec.Atom} (ha : a.Holds L free fp) :
    BookHolds L free fp (Check.addFact B a) := by
  unfold Check.addFact
  generalize keys a = ks
  induction ks generalizing B with
  | nil => exact hB
  | cons o ks ih =>
    refine ih (fun o' b hb ↦ ?_)
    rcases look_addKey hb with rfl | hb
    · exact ha
    · exact hB o' b hb

theorem BndHolds.append {b₁ b₂ : List (ℕ × ℕ)} (h₁ : BndHolds L fp b₁) (h₂ : BndHolds L fp b₂) :
    BndHolds L fp (b₁ ++ b₂) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact h₁ p hp
  · exact h₂ p hp

theorem nth_eq {α : Type} {l : List α} {n : ℕ} {d : α} (h : n < l.length) : listElementOrDefault l n
    d = l[n] :=
  Option.some.inj ((nth_eq_getElem? d h).symm.trans (List.getElem?_eq_getElem h))

theorem limb_ofK0 (a : K) : (ofK a).limb 0 = a := by simp

theorem char2 (a b : E) : a + (a + b) = b := by
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

theorem eq_imm_of_limbs {x : E} {k0 k1 : ℕ} (h0 : limbNat x 0 = k0) (h1 : limbNat x 1 = k1) :
    x = OffsetInstruction.immediateWord k0 k1 := by
  subst h0 h1
  rw [OffsetInstruction.immediateWord, limbNat, limbNat, K.ofBits_toNat, K.ofBits_toNat, ofLimbs_limb]

end Basic

/-! ## The atoms of a book -/

section Atoms

variable {κ : ℕ} {L : MemoryImage κ} {free : Registers K → Vector UInt8 18} {fp : K} {B : Book}

theorem setImm_sound (hB : BookHolds L free fp B) {c l0 l1 : ℕ} (h : setImm B c l0 l1 = true) :
    L.read (fp * addressOfIndex c) = some (OffsetInstruction.immediateWord l0 l1) := by
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
  have hh := hB c a ha
  split at hp
  · rename_i pc o k0 k1
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
    exact hh
  · simp at hp

theorem setIs_sound (hB : BookHolds L free fp B) {c : ℕ} {x : E} (h : setIs B c x = true) :
    L.read (fp * addressOfIndex c) = some x := by
  rw [eq_imm_of_limbs rfl rfl (x := x)]
  exact setImm_sound hB h

theorem perm3_sound {x y z p q r : ℕ} (h : perm3 x y z p q r = true) {vX vY : E}
    (hx : L.read (fp * addressOfIndex x) = some vX) (hy : L.read (fp * addressOfIndex y) = some vY)
    (hz : L.read (fp * addressOfIndex z) = some (vX + vY)) : wd L fp r = wd L fp p + wd L fp q := by
  simp only [perm3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) |
    ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩
  · rw [wd_of hx, wd_of hy, wd_of hz]
  · rw [wd_of hx, wd_of hy, wd_of hz, add_comm]
  · rw [wd_of hx, wd_of hy, wd_of hz, char2]
  · rw [wd_of hx, wd_of hy, wd_of hz, add_comm vX, char2]
  · rw [wd_of hx, wd_of hy, wd_of hz, add_comm, char2]
  · rw [wd_of hx, wd_of hy, wd_of hz, add_comm (vX + vY), add_comm vX, char2]

theorem xorIn_sound (hB : BookHolds L free fp B) {o p q r : ℕ} (h : xorIn B o p q r = true) :
    wd L fp r = wd L fp p + wd L fp q := by
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
  have hh := hB o a ha
  split at hp
  · obtain ⟨vX, vY, hx, hy, hz⟩ := hh
    exact perm3_sound hp hx hy hz
  · simp at hp

theorem addOk_sound (hB : BookHolds L free fp B) {d a b : ℕ} (h : addOk B d a b = true) :
    wd L fp d = wd L fp a + wd L fp b := by
  simp only [addOk, Bool.or_eq_true] at h
  rcases h with (h | h) | h <;> exact xorIn_sound hB h

theorem mulOk_sound (hB : BookHolds L free fp B) {d a b : ℕ} (h : mulOk B d a b = true) :
    ∃ vA vB, L.read (fp * addressOfIndex a) = some vA ∧ L.read (fp * addressOfIndex b) = some vB ∧
      L.read (fp * addressOfIndex d) = some (vA * vB) := by
  obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
  have hh := hB d x hx
  split at hp
  · rename_i pc x' y' z'
    obtain ⟨vX, vY, h1, h2, h3⟩ := hh
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
    obtain ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := hp
    · exact ⟨vX, vY, h1, h2, h3⟩
    · exact ⟨vY, vX, h2, h1, by rw [mul_comm vY vX]; exact h3⟩
  · simp at hp

theorem mulOk_wd (hB : BookHolds L free fp B) {d a b : ℕ} (h : mulOk B d a b = true) :
    wd L fp d = wd L fp a * wd L fp b := by
  obtain ⟨vA, vB, h1, h2, h3⟩ := mulOk_sound hB h
  rw [wd_of h1, wd_of h2, wd_of h3]

theorem sameOk_sound (hB : BookHolds L free fp B) {a b : ℕ} (h : sameOk B a b = true) :
    wd L fp a = wd L fp b := by
  simp only [sameOk, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · rfl
  obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
  have hh := hB a x hx
  split at hp
  · obtain ⟨v, h1, h2⟩ := hh
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [wd_of h1, wd_of h2]
    · rw [wd_of h1, wd_of h2]
  · obtain ⟨v, h1, h2⟩ := hh
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [wd_of h1, wd_of h2]
    · rw [wd_of h1, wd_of h2]
  · simp at hp

theorem loadOk_sound (hB : BookHolds L free fp B) {d p off : ℕ} (h : loadOk B d p off = true) :
    ∃ pv, L.read (fp * addressOfIndex p) = some pv ∧ IsInK pv ∧
      ∃ v, L.read (fp * addressOfIndex d) = some v ∧ L.read (pv.limb 0 * addressOfIndex off) = some
          v := by
  obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
  have hh := hB d x hx
  split at hp
  · simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
    obtain ⟨pv, v3, h1, hK, h3, h2⟩ := hh
    exact ⟨pv, h1, hK, v3, h3, h2⟩
  · simp at hp

theorem loadOk_holds (hB : BookHolds L free fp B) {d p off : ℕ} (h : loadOk B d p off = true) :
    Core.LoadHolds L.read (wd L fp p) off (wd L fp d) := by
  obtain ⟨pv, h1, hK, v, h3, h2⟩ := loadOk_sound hB h
  rw [wd_of h1, wd_of h3]
  exact ⟨hK, h2⟩

theorem inKOk_sound (hB : BookHolds L free fp B) {a b : ℕ} (h : inKOk B a b = true) :
    IsInK (wd L fp a) ∧ IsInK (wd L fp b) := by
  obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
  have hh := hB a x hx
  split at hp
  · simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨c, d, f, -, h2, h3, -, hd, hf⟩ := hh
    rw [wd_of h2, wd_of h3]
    exact ⟨hd, hf⟩
  · simp at hp

/-- The words of `KECCAK`'s output run from `out`, `n` cells: word `k < n` is cell `out + k`'s. -/
theorem keccakOuts_wd {out n k : ℕ} (hk : k < n) : ((keccakOuts out n).map (wd L fp)).getD k 0 = wd L fp (out + k) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, keccakOuts, List.getElem?_map, List.getElem?_range hk]
  rfl

/-- **A `KECCAK`'s relation** on the words of its cells, from the instruction's (`Guest.Holds`): its
thirteen read cells' (`keccakIns` of its offsets) and its output run's (`keccakOuts`, as long as
its flags say, a stream write's two cells long), with its hinted value. -/
theorem keccak_holds {pc m0 m1 m2 m3 m4 m5 run b8 cap out imm : ℕ} {f : LeanVM.Semantics.KeccakFlags}
    (h : Guest.Holds L free pc fp (.keccak m0 m1 m2 m3 m4 m5 run b8 cap out imm f))
    (hsw : (f.sw.isNone || f.w1) = true) :
    Core.KeccakHolds f ((keccakIns m0 m1 m2 m3 m4 m5 run b8 cap).map (wd L fp))
      ((keccakOuts out (Core.keccakOutCount f)).map (wd L fp)) imm (free ⟨addressOfIndex pc, fp⟩) := by
  obtain ⟨cells, hr, input, hin, hw⟩ := h
  have hc : Core.cellsOf f ((keccakIns m0 m1 m2 m3 m4 m5 run b8 cap).map (wd L fp)) = cells := by
    funext c
    have hrc := hr c
    unfold Core.cellsOf Core.cells13
    split_ifs at hrc ⊢
    · exact hrc.symm
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, keccakIns, List.getElem?_map,
        List.getElem?_range c.isLt]
      exact wd_of hrc
  refine ⟨input, hc ▸ hin, ?_⟩
  unfold KeccakWritesAt at hw
  unfold Core.KeccakWrites Core.keccakOutCount
  cases hst : f.st
  · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    cases hs : f.sw with
    | some c =>
      rw [hs] at hw
      have h1 : f.w1 = true := by simpa [hs] using hsw
      obtain ⟨a, ha, b, hb, hab⟩ := hw
      simp only [h1, ↓reduceIte]
      rw [keccakOuts_wd (by omega), keccakOuts_wd (by omega), Nat.add_zero, wd_of ha, wd_of hb]
      exact hab
    | none =>
      rw [hs] at hw
      refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
      · rw [keccakOuts_wd (by split_ifs <;> omega), Nat.add_zero]; exact wd_of (hw.1 h0)
      · simp only [h1, ↓reduceIte]
        rw [keccakOuts_wd (by omega)]; exact wd_of (hw.2 h1)
  · simp only [hst, ↓reduceIte] at hw ⊢
    intro c
    rw [keccakOuts_wd c.isLt]
    exact wd_of (hw c)

theorem keccakOk_sound (hB : BookHolds L free fp B) {ins outs : List ℕ} {imm : ℕ}
    {f : LeanVM.Semantics.KeccakFlags} (h : keccakOk B ins outs imm f = true) :
    ins.length = 13 ∧ outs.length = Core.keccakOutCount f ∧
      ∃ v, Core.KeccakHolds f (ins.map (wd L fp)) (outs.map (wd L fp)) imm v := by
  unfold keccakOk at h
  split at h
  · exact absurd h Bool.false_ne_true
  rename_i o rest
  simp only [Bool.and_eq_true, keccakCount_eq] at h
  obtain ⟨⟨hn, hsw⟩, h⟩ := h
  replace hn := Nat.eq_of_beq_eq_true hn
  obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
  have hh := hB o x hx
  split at hp
  · rename_i pc m0 m1 m2 m3 m4 m5 run b8 cap out im fl
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨⟨⟨hoo, rfl⟩, rfl⟩, rfl⟩, houts⟩ := hp
    subst hoo
    refine ⟨by simp [keccakIns], hn, free ⟨addressOfIndex pc, fp⟩, ?_⟩
    rw [houts, hn]
    exact keccak_holds hh hsw
  · exact absurd hp Bool.false_ne_true

theorem neOk_sound (hB : BookHolds L free fp B) {x i p : ℕ} (h : neOk B x i p = true) :
    wd L fp p = wd L fp x * wd L fp i ∧ wd L fp p = 1 := by
  simp only [neOk, Bool.and_eq_true] at h
  refine ⟨mulOk_wd hB h.1, wd_of ?_⟩
  rw [show (1 : E) = OffsetInstruction.immediateWord 1 0 from (imm_of_ofBits rfl).trans ofK_one
      |>.symm]
  exact setImm_sound hB h.2

theorem rangeOk_sound (hB : BookHolds L free fp B) {x y t1 t2 k : ℕ}
    (h : rangeOk B x y t1 t2 k = true) :
    Core.LoadHolds L.read (wd L fp x) 0 (wd L fp t1) ∧ wd L fp k = wd L fp x * wd L fp y ∧
      Core.LoadHolds L.read (wd L fp y) 0 (wd L fp t2) := by
  simp only [rangeOk, Bool.and_eq_true] at h
  exact ⟨loadOk_holds hB h.1.1, mulOk_wd hB h.1.2, loadOk_holds hB h.2⟩

theorem bounceOk_sound (hB : BookHolds L free fp B) {x : ℕ} (h : bounceOk B x = true) :
    L.read (fp * addressOfIndex x) = some (ofK fp) := by
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
  have hh := hB x a ha
  split at hp
  · rename_i pc hc x'
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨rfl, hp⟩ := hp
    obtain ⟨b, hb, hq⟩ := List.any_eq_true.mp hp
    have hh' := hB hc b hb
    split at hq
    · rename_i pc' h' o3
      simp only [beq_iff_eq] at hq
      subst hq
      obtain ⟨p, v3, h1, -, h3, h2⟩ := hh
      obtain ⟨p', v3', h1', -, -, h2'⟩ := hh'
      obtain rfl : p' = p := Option.some.inj (h1'.symm.trans h1)
      have hv := Option.some.inj (h2.symm.trans h2')
      simp only [derefSource] at hv
      rw [h3, hv]
    · simp at hq
  · simp at hp

theorem fpgAt_sound (hB : BookHolds L free fp B) {ψ : Trie Sym} (hψ : EnvHolds L fp ψ) {x e : ℕ}
    (h : fpgAt B ψ x = some e) : L.read (fp * addressOfIndex x) = some (ofK (fp * addressOfIndex
        e)) := by
  unfold fpgAt at h
  split at h
  · rename_i e' he
    obtain rfl := Option.some.inj h
    exact hψ x _ he
  · simp only [Bool.cond_eq_ite] at h
    split_ifs at h with hb
    obtain rfl := Option.some.inj h
    rw [bounceOk_sound hB hb, gpow_zero', mul_one]

theorem gpAt_sound {F : Exec.Facts} (hF : F.pows.Ok) (hB : BookHolds L free fp B) {ψ : Trie Sym}
    (hψ : EnvHolds L fp ψ) {y e : ℕ} (h : gpAt F B ψ y = some e) :
    L.read (fp * addressOfIndex y) = some (ofK (addressOfIndex e)) := by
  unfold gpAt at h
  split at h
  · rename_i e' he
    obtain rfl := Option.some.inj h
    exact hψ y _ he
  · obtain ⟨a, ha, hp⟩ := List.exists_of_findSome?_eq_some h
    have hh := hB y a ha
    split at hp
    · rename_i pc o k0
      simp only [Bool.cond_eq_ite, beq_iff_eq] at hp
      split_ifs at hp with ho
      subst ho
      have := PowTree.find_ok hF hp
      rw [hh, imm_of_ofBits this]
    · simp at hp

theorem fpgChain_sound {F : Exec.Facts} (hF : F.pows.Ok) (hB : BookHolds L free fp B) {ψ : Trie Sym}
    (hψ : EnvHolds L fp ψ) : ∀ {n x e : ℕ}, fpgChain F B ψ n x = some e →
      L.read (fp * addressOfIndex x) = some (ofK (fp * addressOfIndex e))
  | 0, x, e, h => fpgAt_sound hB hψ h
  | n + 1, x, e, h => by
    unfold fpgChain at h
    split at h
    · rename_i e' he
      obtain rfl := Option.some.inj h
      exact fpgAt_sound hB hψ he
    · obtain ⟨a, ha, hp⟩ := List.exists_of_findSome?_eq_some h
      have hh := hB x a ha
      split at hp
      · rename_i pc y z w
        simp only [Bool.cond_eq_ite, beq_iff_eq] at hp
        split_ifs at hp with hw
        subst hw
        split at hp
        · rename_i e1 e2 h1 h2
          obtain rfl := Option.some.inj hp
          obtain ⟨vY, vZ, hy, hz, hx⟩ := hh
          rw [fpgChain_sound hF hB hψ h1] at hy
          rw [gpAt_sound hF hB hψ h2] at hz
          obtain rfl := Option.some.inj hy
          obtain rfl := Option.some.inj hz
          rw [hx, ← ofK_mul, mul_assoc, addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add]
        · cases hp
      · cases hp

theorem runAt_sound {loc : Trie ℕ} : ∀ {base : ℕ} {vs : List Core.V}, runAt loc base vs = true →
    ∀ i (hi : i < vs.length), cellOf loc vs[i] = base + i
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | base, v :: vs, h, i, hi => by
    simp only [runAt, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := runAt_sound h.2 i (by simpa using hi)
      simp only [List.getElem_cons_succ]
      rw [this]
      omega

theorem addrOk_sound {F : Exec.Facts} (hF : F.pows.Ok) (hB : BookHolds L free fp B) {ψ : Trie Sym}
    (hψ : EnvHolds L fp ψ) {loc : Trie ℕ} {p : ℕ} {run : List Core.V}
    (h : addrOk F B ψ loc p run = true) :
    IsInK (wd L fp p) ∧ ∀ (k : ℕ) (hk : k < run.length) (w : E),
      L.read ((wd L fp p).limb 0 * addressOfIndex k) = some w → w = val L fp loc run[k] := by
  obtain ⟨a, ha, hq⟩ := List.any_eq_true.mp h
  have hh := hB p a ha
  split at hq
  · rename_i pc x y z
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨rfl, hq⟩ := hq
    split at hq
    · rename_i e1 e2 h1 h2
      obtain ⟨vX, vY, hx, hy, hz⟩ := hh
      rw [fpgChain_sound hF hB hψ h1] at hx
      rw [gpAt_sound hF hB hψ h2] at hy
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hy
      have hp : wd L fp z = ofK (fp * addressOfIndex (e1 + e2)) := by
        rw [wd_of hz, ← ofK_mul, mul_assoc, addressOfIndex, addressOfIndex, addressOfIndex, ←
            pow_add]
      rw [hp]
      refine ⟨(isInK_iff _).mpr ⟨_, rfl⟩, fun k hk w hw ↦ ?_⟩
      have hl : (ofK (fp * addressOfIndex (e1 + e2))).limb 0 = fp * addressOfIndex (e1 + e2) :=
          by simp
      have ha : fp * addressOfIndex (e1 + e2) * addressOfIndex k = fp * addressOfIndex (e1 + e2 +
          k) := by
        rw [mul_assoc, addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add]
      rw [hl, ha] at hw
      unfold val
      rw [runAt_sound hq k hk]
      exact (wd_of hw).symm
    · simp at hq
  · simp at hq

/-- **A core atom the book implies holds** under the valuation of the check. -/
theorem atomOk_sound {F : Exec.Facts} (hF : F.pows.Ok) (hB : BookHolds L free fp B) {ψ : Trie Sym}
    (hψ : EnvHolds L fp ψ) {loc : Trie ℕ} {a : Core.Atom} (h : atomOk F B ψ loc a = true) :
    a.Holds L.read (val L fp loc) := by
  cases a with
  | const d x => exact wd_of (setIs_sound hB h)
  | add d a b => exact addOk_sound hB h
  | mul d a b => exact mulOk_wd hB h
  | copy d s => exact sameOk_sound hB h
  | load d p off => exact loadOk_holds hB h
  | assertEq a b =>
    show wd L fp _ + wd L fp _ = 0
    rw [sameOk_sound hB h, CharTwo.add_self_eq_zero]
  | assertNe x i p => exact neOk_sound hB h
  | rangeCheck x y t1 t2 k => exact rangeOk_sound hB h
  | assertInK a b => exact inKOk_sound hB h
  | keccak ins outs imm flags =>
    obtain ⟨h1, h2, v, h3⟩ := keccakOk_sound hB h
    refine ⟨by simpa [cellsOf] using h1, by simpa [cellsOf] using h2, v, ?_⟩
    simp only [cellsOf, List.map_map] at h3
    exact h3
  | frameAddr p run => exact addrOk_sound hF hB hψ h
  | hint _ => trivial
  | touch t p => exact loadOk_holds hB h

end Atoms

/-! ## Contracts -/

section Contracts

variable {κ : ℕ} (P : Core.Program) (G : Glob) (L : MemoryImage κ) (free : Registers K → Vector UInt8 18)

/-- The valuation of function `f` at frame `fp`: its certificate's cells (`cert f`). -/
noncomputable def frameVal (cert : FnId → Cert) (f : FnId) (fp : K) : Core.Val :=
  valG L fp (cert f)

/-- A frame in a memory of `2^n` words: `fp = g^a`, `a < 2^n`. -/
def InMem (n : ℕ) (fp : K) : Prop := ∃ a < 2 ^ n, fp = addressOfIndex a

/-- **The guest's located call relation**: a callee runs at a frame `fp` with `A f fp args rets`,
its values its certificate's cells there (`Core.Program.RelL`). -/
noncomputable abbrev RL (cert : FnId → Cert) (A : FnId → K → List E → List E → Prop) : Core.CallRel :=
  P.RelL L.read (frameVal L cert) A

/-- The jump table holds: slot `s` of the frame of `main` (`fp = 1`) holds `g^t`. -/
def JTHolds : Prop := ∀ s t, G.jt.get s = some t → L.read (addressOfIndex s) = some (ofK
    (addressOfIndex t))

/-- Memory bounded through frame cells: for each `(o, c, n)`, the word at `fp[o]·g^c` is `g^e`
with `e < n`. -/
def MemPre (fp : K) (mem : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ m ∈ mem, ∃ p, L.read (fp * addressOfIndex m.1) = some p ∧ IsInK p ∧
    ∃ e < m.2.2, L.read (p.limb 0 * addressOfIndex m.2.1) = some (ofK (addressOfIndex e))

/-- The relation tagged `t < 2^32` on words: `tagNe`'s is `a ≠ b`, the checker's own (`neAt`); the
others are the program's (`Glob.sem`). -/
def SemRel0 (t : ℕ) (rd : Core.Reader) (ws : List E) : Prop :=
  if t = tagNe then ws.getD 0 0 ≠ ws.getD 1 0 else G.sem t rd ws

/-- The relation tagged `t` on words: `SemRel0`, or for a conditional tag (`impTag`, `2^32` and
above), `SemRel0` of its tag if its position's word is its immediate, or for a tag conditional on a
dispatch's arm (`selTag`, `2^31` and above), `SemRel0` of its tag on the words but the last, if the
last is `g^e` of its arm `e`. -/
def SemRel (t : ℕ) (rd : Core.Reader) (ws : List E) : Prop :=
  if 2 ^ 32 ≤ t then
    ws.getD (impPos t) 0 = OffsetInstruction.immediateWord (impImm t) 0 → SemRel0 G (impBase t) rd ws
  else if 2 ^ 31 ≤ t then
    ws.getLast? = some (ofK (addressOfIndex (selArm t))) → SemRel0 G (selBase t) rd ws.dropLast
  else SemRel0 G t rd ws

/-- The words of each tagged tuple of cells are in the relation of its tag. -/
def SemHolds (fp : K) (sems : List (ℕ × List ℕ)) : Prop :=
  ∀ s ∈ sems, SemRel G s.1 L.read (s.2.map (wd L fp))

/-- **A function's precondition** at frame `fp`: it is one the program checks, the jump table
holds, its self frame pointer cells hold `fp`, its bounded frame cells and memory are bounded,
and its tagged tuples of cells are in their relations. -/
def Pre (j : ℕ) (fp : K) : Prop :=
  G.good j = true ∧ JTHolds G L ∧ EnvHolds L fp (envOf (G.sig j).env) ∧
    BndHolds L fp (G.sig j).pre ∧ MemPre L fp (G.sig j).mem ∧ SemHolds G L fp (G.sig j).sem

/-- **Function `j` was entered at frame `fp` on the run from `(g^0, 1)`**, on the argument words
`args` and the return words `rets` of the frame: the frame is in the memory, `j`'s precondition
holds there, and the run from `(g^0, 1)` reaches `j`'s entry at `fp`. The guest's located calls
run at such frames (`Post`, `RL P L cert (EnteredAt G L free)`). -/
def EnteredAt (f : FnId) (fp : K) (args rets : List E) : Prop :=
  InMem κ fp ∧ ∃ j, (G.sig j).id = f ∧ Pre G L j fp ∧
    Reach guestProgram L free ⟨addressOfIndex 0, 1⟩ ⟨addressOfIndex (G.sig j).entry, fp⟩ ∧
    frameWords L fp 2 (G.sig j).nargs = args ∧ frameWords L fp (2 + (G.sig j).nargs) (G.sig j).nret = rets

/-- **The body of `f` holds at frame `fp`** on the argument words `args` and the return words
`rets`: under the frame's valuation, its calls located at frames with `A`. -/
def BodyHoldsAt (cert : FnId → Cert) (A : FnId → K → List E → List E → Prop) (f : FnId) (fp : K)
    (args rets : List E) : Prop :=
  ∃ fn, P.find? f = some fn ∧ fn.params.map (frameVal L cert f fp) = args ∧
    Core.Stmt.HoldsList (RL P L cert A) L.read (frameVal L cert f fp) fn.body False
      (fun rs ↦ rs = rets)

/-- **A function's postcondition** at frame `fp`: its body holds at `fp` of the argument and return
words of the frame, its calls located at frames with `A`; `A` holds of `fp` and those words; and
its bounded frame cells are bounded. -/
def Post (cert : FnId → Cert) (A : FnId → K → List E → List E → Prop) (j : ℕ) (fp : K) : Prop :=
  BodyHoldsAt P L cert A (G.sig j).id fp (frameWords L fp 2 (G.sig j).nargs)
      (frameWords L fp (2 + (G.sig j).nargs) (G.sig j).nret) ∧
    A (G.sig j).id fp (frameWords L fp 2 (G.sig j).nargs)
      (frameWords L fp (2 + (G.sig j).nargs) (G.sig j).nret) ∧ BndHolds L fp (G.sig j).post

variable {P G L free}

/-- A body holding at a frame with `A` is a located call. -/
theorem BodyHoldsAt.rl {cert : FnId → Cert} {A : FnId → K → List E → List E → Prop} {f : FnId} {fp : K}
    {args rets : List E} (h : BodyHoldsAt P L cert A f fp args rets) (hA : A f fp args rets) :
    RL P L cert A f args rets := by
  obtain ⟨fn, hf, hp, hb⟩ := h
  exact (Core.relL_iff P f args rets).mpr ⟨fn, fp, hf, hA, hp, hb⟩

/-- A postcondition gives the located call on the frame's words. -/
theorem Post.rl {cert : FnId → Cert} {A : FnId → K → List E → List E → Prop} {j : ℕ} {fp : K}
    (h : Post P G L cert A j fp) :
    RL P L cert A (G.sig j).id (frameWords L fp 2 (G.sig j).nargs)
      (frameWords L fp (2 + (G.sig j).nargs) (G.sig j).nret) :=
  h.1.rl h.2.1

/-- A postcondition's bounds. -/
theorem Post.bnd {cert : FnId → Cert} {A : FnId → K → List E → List E → Prop} {j : ℕ} {fp : K}
    (h : Post P G L cert A j fp) : BndHolds L fp (G.sig j).post :=
  h.2.2

end Contracts

/-! ## Positions of the walk -/

section Pos

variable {κ : ℕ} (L : MemoryImage κ) (free : Registers K → Vector UInt8 18) (fp : K) (f : CompiledFunction) (X : Fx)

/-- **The run is at a position** with `k` steps left, its segment entered with at most `K`: the
segment is the executor's, the book, environment and bounds hold, the rest of the segment's
items is run (`RunK`), its exits are the segment's, and a fresh position is the start of the
segment the index names. -/
structure PosOk (K : ℕ) (st : CS) (k : ℕ) : Prop where
  seg : st.seg ∈ X.segs
  book : BookHolds L free fp st.book
  psi : EnvHolds L fp st.psi
  bnd : BndHolds L fp st.bnd
  run : ∃ k₀, k₀ ≤ K ∧ k ≤ k₀ ∧
    RunK L free fp guestProgram f.entryPc k₀ (st.seg.exit.Reached L free fp guestProgram f.entryPc k₀)
        st.its k
  exits : ∀ x, x = st.seg.exit ∨ x ∈ branchExits st.its → x ∈ st.seg.exits
  fresh : ∀ t, st.fresh = some t →
    X.idx.get t = some st.seg ∧ st.seg.start = t ∧ st.its = st.seg.items ∧ st.psi = st.seg.env ∧
      SafeReached guestProgram L free k ⟨addressOfIndex (f.entryPc + t), fp⟩

/-- **The run is at the start of the segment at offset `t`**, with `k` steps left; at the
window's end, where no segment of it starts, in its environment `wenv`. -/
def SegRun (K t k : ℕ) : Prop :=
  SafeReached guestProgram L free k ⟨addressOfIndex (f.entryPc + t), fp⟩ ∧
  (∀ s, X.idx.get t = some s → s.start = t → s ∈ X.segs ∧ EnvHolds L fp s.env ∧
    ∃ k₀, k₀ ≤ K ∧ k ≤ k₀ ∧
      RunK L free fp guestProgram f.entryPc k₀ (s.exit.Reached L free fp guestProgram f.entryPc k₀)
          s.items k) ∧
  (t = X.wJ → X.idx.get t = none → EnvHolds L fp X.wenv)

/-- At a window's end `J`, what it hands on holds. -/
def HandHolds (J : ℕ) : Prop :=
  ∀ J' fs bs, X.win = some (J', fs, bs) → J = J' →
    (∀ p ∈ fs, p.2.Holds L free fp) ∧ BndHolds L fp bs

/-- **The run arrives at `t`**: at the start of the segment there, a window's hand-over in
place. -/
def Arrive (K t k : ℕ) : Prop := SegRun L free fp f X K t k ∧ HandHolds L free fp X t

end Pos

section PosLemmas

variable {κ : ℕ} {L : MemoryImage κ} {free : Registers K → Vector UInt8 18} {fp : K} {f : CompiledFunction} {X : Fx}

theorem fwdL_ok {test : Book → Bool} {e k₀ : ℕ} {Q : ℕ → Prop} :
    ∀ (its : List Exec.Item) (B : Book) (k : ℕ), BookHolds L free fp B →
      RunK L free fp guestProgram e k₀ Q its k →
      ∃ k' ≤ k, BookHolds L free fp (fwdL test its B).2.1 ∧ RunK L free fp guestProgram e k₀ Q (fwdL test its B).1 k' ∧
        ((fwdL test its B).2.2 = true → test (fwdL test its B).2.1 = true) ∧
        ∃ pre, pre ++ (fwdL test its B).1 = its
  | [], B, k, hB, h => ⟨k, le_rfl, hB, h, fun h ↦ h, [], rfl⟩
  | it :: its, B, k, hB, h => by
    unfold fwdL
    cases ht : test B
    · simp only [Bool.cond_false]
      cases it with
      | ins a =>
        simp only [Trie.seq_eq]
        obtain ⟨ha, k', rfl, h⟩ := h
        obtain ⟨k'', hk, hB', hr, hok, pre, hpre⟩ := fwdL_ok its _ k' (hB.addFact ha) h
        exact ⟨k'', by omega, hB', hr, hok, .ins a :: pre, by rw [List.cons_append, hpre]⟩
      | fact a =>
        simp only [Trie.seq_eq]
        obtain ⟨ha, h⟩ := h
        obtain ⟨k'', hk, hB', hr, hok, pre, hpre⟩ := fwdL_ok its _ k (hB.addFact ha) h
        exact ⟨k'', hk, hB', hr, hok, .fact a :: pre, by rw [List.cons_append, hpre]⟩
      | branch oc od of x =>
        exact ⟨k, le_rfl, hB, h, fun h ↦ by simp at h, [], rfl⟩
    · simp only [Bool.cond_true]
      exact ⟨k, le_rfl, hB, h, fun _ ↦ ht, [], rfl⟩

theorem exits_suffix {s : Exec.Seg} {its its' pre : List Exec.Item} (h : pre ++ its' = its)
    (hx : ∀ x, x = s.exit ∨ x ∈ branchExits its → x ∈ s.exits) :
    ∀ x, x = s.exit ∨ x ∈ branchExits its' → x ∈ s.exits := by
  intro x hx'
  refine hx x (hx'.imp id fun hm ↦ ?_)
  rw [← h, branchExits_append]
  exact List.mem_append_right _ hm

theorem fwd_eq (test : Book → Bool) (st : CS) : fwd test st =
    bif test st.book then (st, true)
    else match fwdL test st.its st.book with
      | (its, B, ok) => (⟨st.seg, its, B, st.psi, st.bnd, none⟩, ok) := by
  cases st
  rfl

theorem toEnd_eq (st : CS) : toEnd st =
    match fwdL (fun _ ↦ false) st.its st.book with
    | (its, B, _) => ⟨st.seg, its, B, st.psi, st.bnd, none⟩ := by
  cases st
  rfl

theorem fwd_ok {K : ℕ} {test : Book → Bool} {st : CS} {k : ℕ} (h : PosOk L free fp f X K st k) :
    ∃ k' ≤ k, PosOk L free fp f X K (fwd test st).1 k' ∧
      ((fwd test st).2 = true → test (fwd test st).1.book = true) ∧
      (fwd test st).1.seg = st.seg ∧ (fwd test st).1.psi = st.psi ∧
      (fwd test st).1.bnd = st.bnd := by
  rw [fwd_eq]
  cases ht : test st.book
  · simp only [Bool.cond_false]
    obtain ⟨k₀, hk₀, hk, hr⟩ := h.run
    obtain ⟨k', hk', hB, hr', hok, pre, hpre⟩ := fwdL_ok (test := test) st.its st.book k h.book hr
    refine ⟨k', hk', ⟨h.seg, hB, h.psi, h.bnd, ⟨k₀, hk₀, by omega, hr'⟩,
      exits_suffix hpre h.exits, fun t ht ↦ by simp at ht⟩, hok, by simp, by simp, by simp⟩
  · simp only [Bool.cond_true]
    exact ⟨k, le_rfl, h, fun _ ↦ ht, trivial, trivial, trivial⟩

theorem toEnd_ok {K : ℕ} {st : CS} {k : ℕ} (h : PosOk L free fp f X K st k) :
    ∃ k' ≤ k, PosOk L free fp f X K (toEnd st) k' ∧ (toEnd st).seg = st.seg ∧
      (toEnd st).psi = st.psi ∧ (toEnd st).bnd = st.bnd := by
  obtain ⟨k₀, hk₀, hk, hr⟩ := h.run
  obtain ⟨k', hk', hB, hr', -, pre, hpre⟩ :=
    fwdL_ok (test := fun _ ↦ false) st.its st.book k h.book hr
  refine ⟨k', hk', ⟨h.seg, hB, h.psi, h.bnd, ⟨k₀, hk₀, by omega, hr'⟩,
    exits_suffix hpre h.exits, fun t ht ↦ by simp [toEnd_eq] at ht⟩, by simp [toEnd_eq],
    by simp [toEnd_eq], by simp [toEnd_eq]⟩

/-- At the end of its segment, the run has reached the segment's exit. -/
theorem endAt_ok {K : ℕ} {st se : CS} {k : ℕ} (h : PosOk L free fp f X K st k)
    (he : endAt st = some se) :
    ∃ k' ≤ k, PosOk L free fp f X K se k' ∧ se.seg = st.seg ∧ se.psi = st.psi ∧ se.bnd = st.bnd ∧
      ∃ k₀ ≤ K, se.seg.exit.Reached L free fp guestProgram f.entryPc k₀ k' := by
  obtain ⟨k', hk', hp, hs, hψ, hb⟩ := toEnd_ok h
  unfold endAt at he
  split at he
  · rename_i s B ψ bnd fr heq
    obtain rfl := Option.some.inj he
    rw [heq] at hp hs hψ hb
    obtain ⟨k₀, hk₀, -, hr⟩ := hp.run
    exact ⟨k', hk', hp, hs, hψ, hb, k₀, hk₀, hr⟩
  · simp at he

/-- At a branch, the run falls through when the condition cell is `0` and leaves by the
branch's exit otherwise. -/
theorem branchAt_ok {K : ℕ} {st st' : CS} {oc : ℕ} {x : Exec.Exit} {k : ℕ}
    (h : PosOk L free fp f X K st k) (hb : branchAt st = some (st', oc, x)) :
    ∃ k' < k, ∃ c, L.read (fp * addressOfIndex oc) = some c ∧ IsInK c ∧ x ∈ st.seg.exits ∧
      st'.seg = st.seg ∧ st'.psi = st.psi ∧ st'.bnd = st.bnd ∧ BookHolds L free fp st'.book ∧
      ((c = 0 ∧ PosOk L free fp f X K st' k') ∨
        (c ≠ 0 ∧ ∃ k₀ ≤ K, x.Reached L free fp guestProgram f.entryPc k₀ k')) := by
  obtain ⟨k₁, hk₁, hp, hs, hψ, hbd⟩ := toEnd_ok h
  unfold branchAt at hb
  split at hb
  · rename_i s oc' od of x' its B ψ bnd fr heq
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    rw [heq] at hp hs hψ hbd
    obtain ⟨k₀, hk₀, hkk, hr⟩ := hp.run
    obtain ⟨⟨c, d, f', hc, -, -, hcK, -, -⟩, k', rfl, hr⟩ := hr
    have hx : x' ∈ s.exits := hp.exits x' (Or.inr (by simp [branchExits]))
    refine ⟨k', by omega, c, hc, hcK, hs ▸ hx, hs, hψ, hbd, hp.book, ?_⟩
    rcases hr with ⟨hc0, hr⟩ | ⟨⟨v, hv, hv0⟩, hr⟩
    · left
      refine ⟨Option.some.inj (hc.symm.trans hc0), hp.seg, hp.book, hp.psi, hp.bnd,
        ⟨k₀, hk₀, by omega, hr⟩, fun y hy ↦ hp.exits y ?_, fun t ht ↦ by simp at ht⟩
      rcases hy with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr (by simp only [branchExits]; exact List.mem_cons_of_mem _ hy)
    · right
      obtain rfl := Option.some.inj (hc.symm.trans hv)
      exact ⟨hv0, k₀, hk₀, hr⟩
  · simp at hb

end PosLemmas

/-! ## Segments -/

section Segs

variable {κ : ℕ} {L : MemoryImage κ} {free : Registers K → Vector UInt8 18} {fp : K} {f : CompiledFunction} {X : Fx}

/-- What a walk assumes of its context: the executor's facts hold of the frame, the code is the
program's, the segments are good (an executor's, `exec_good`), and the index and
links are theirs. -/
structure WalkHyp (L : MemoryImage κ) (free : Registers K → Vector UInt8 18) (fp : K) (f : CompiledFunction) (X : Fx) : Prop where
  ctx : Exec.Ctx X.F κ fp
  fetch : Fetches guestProgram f.entryPc f.code
  entry : X.entry = f.entryPc
  good : ∀ s ∈ X.segs, SegGood L free fp guestProgram f.entryPc s
  idx : X.idx = index X.segs
  linked : linkedWeak X.idx X.segs X.wJ X.wenv = true

theorem linkedWeak_get {idx : Trie Exec.Seg} {segs : List Exec.Seg} {wJ : ℕ} {wenv : Trie Sym}
    (hl : linkedWeak idx segs wJ wenv = true)
    {s : Exec.Seg} (hs : s ∈ segs) {x : Exec.Exit} (hx : x ∈ s.exits) {t : ℕ} (ht : t ∈ x.succ)
    {s' : Exec.Seg} (h : idx.get t = some s') : s'.start = t ∧ s'.env.sub Sym.beq x.env = true := by
  simp only [linkedWeak, List.all_eq_true] at hl
  have := hl s hs x hx t ht
  rw [getF_eq, h] at this
  simpa using this

theorem linkedWeak_none {idx : Trie Exec.Seg} {segs : List Exec.Seg} {wJ : ℕ} {wenv : Trie Sym}
    (hl : linkedWeak idx segs wJ wenv = true)
    {s : Exec.Seg} (hs : s ∈ segs) {x : Exec.Exit} (hx : x ∈ s.exits) (ht : wJ ∈ x.succ)
    (h : idx.get wJ = none) : wenv.sub Sym.beq x.env = true := by
  simp only [linkedWeak, List.all_eq_true] at hl
  have := hl s hs x hx wJ ht
  rw [getF_eq, h] at this
  simpa using this

/-- A run entering offset `t`, a successor of an exit whose environment holds, is at the start
of the segment there. -/
theorem segRun_of_safe (H : WalkHyp L free fp f X) {s : Exec.Seg} (hs : s ∈ X.segs)
    {x : Exec.Exit} (hx : x ∈ s.exits) {t : ℕ} (ht : t ∈ x.succ) (he : EnvHolds L fp x.env)
    {K k : ℕ} (hk : k ≤ K) (h : SafeReached guestProgram L free k ⟨addressOfIndex (f.entryPc + t), fp⟩) :
    SegRun L free fp f X K t k := by
  refine ⟨h, fun s' hs' hst ↦ ?_, fun htJ hn ↦ ?_⟩
  swap
  · subst htJ
    exact he.sub (linkedWeak_none H.linked hs hx ht hn)
  have hl := linkedWeak_get H.linked hs hx ht hs'
  have hmem : s' ∈ X.segs := by
    rw [H.idx] at hs'
    exact index_get hs'
  have he' := he.sub hl.2
  refine ⟨hmem, he', k, hk, le_rfl, ?_⟩
  exact (H.good s' hmem).1 k he' (by rw [hst]; exact h)

/-- A local jump to `t` leaves into the segment at `t`. -/
theorem segRun_of_next (H : WalkHyp L free fp f X) {s : Exec.Seg} (hs : s ∈ X.segs)
    {x : Exec.Exit} (hx : x ∈ s.exits) {t : ℕ} (hk : x.kind = .next t) (ht : x.succ = [t])
    {K k₀ k : ℕ} (hk₀ : k₀ ≤ K) (h : x.Reached L free fp guestProgram f.entryPc k₀ k) :
    SegRun L free fp f X K t k := by
  obtain ⟨hlt, he, -, r, hr, hsafe⟩ := h
  rw [hk] at hr
  simp only [Kind.Regs] at hr
  subst hr
  exact segRun_of_safe H hs hx (by simp [ht]) he (by omega) hsafe

theorem segAt_ok (H : WalkHyp L free fp f X) {t : ℕ} {B : Book} {bnd : List (ℕ × ℕ)} {st : CS}
    (h : segAt X t B bnd = some st) {K k : ℕ} (hr : SegRun L free fp f X K t k)
    (hB : BookHolds L free fp B) (hb : BndHolds L fp bnd) : PosOk L free fp f X K st k := by
  unfold segAt at h
  split at h
  · rename_i s hs
    rw [getF_eq] at hs
    simp only [Bool.cond_eq_ite, beq_iff_eq] at h
    split_ifs at h with hst
    obtain rfl := Option.some.inj h
    obtain ⟨hmem, he, k₀, hk₀, hk, hrun⟩ := hr.2.1 s hs hst
    exact ⟨hmem, hB, he, hb, ⟨k₀, hk₀, hk, hrun⟩,
      fun x hx ↦ (H.good s hmem).2.2 x hx, fun t' ht' ↦ by
        obtain rfl := Option.some.inj ht'
        exact ⟨hs, hst, rfl, rfl, hr.1⟩⟩
  · simp at h

end Segs

/-! ## Inverting the walk -/

section Inv

variable {X : Fx}

theorem chkL_ite {c : Core.V} {z n ss : List Core.Stmt} {st : CS} {P : List Core.Atom}
    (h : chkL X (.ite c z n :: ss) st P ≠ .fail) :
    ∃ st' x t sn J sj, branchAt st = some (st', cellOf X.loc c, x) ∧ x.kind = .next t ∧
      x.succ = [t] ∧ segAt X t st'.book st'.bnd = some sn ∧ chkL X z st' [] = .join J ∧
      chkL X n sn [] = .join J ∧ segAt X J st'.book st'.bnd = some sj ∧
      chkL X (.ite c z n :: ss) st P = chkL X ss sj P := by
  revert h
  simp only [chkL]
  split
  · rename_i st' oc x hb
    split
    · rename_i t hk
      simp only [Bool.cond_eq_ite, Bool.and_eq_true, beq_iff_eq]
      split_ifs with hc
      · split
        · rename_i sn hsn
          split
          · rename_i J J' hz hn
            split_ifs with hJ
            · subst hJ
              split
              · rename_i sj hsj
                intro _
                exact ⟨st', x, t, sn, J, sj, by rw [hb, hc.1], hk, hc.2, hsn, hz, hn, hsj, rfl⟩
              · simp
            · simp
          · simp
        · simp
      · simp
    · simp
  · simp

theorem chkL_dispatch {v : Core.V} {fs : List FnId} {args rets : List Core.V}
    {ss : List Core.Stmt} {st : CS} {P : List Core.Atom}
    (h : chkL X (.dispatch v fs args rets :: ss) st P ≠ .fail) :
    ∃ se t q r base st', endAt st = some se ∧ se.seg.exit.kind = .call (.cell t) q r ∧
      tableBase se.book t (cellOf X.loc v) = some base ∧
      boundOk X.F se.psi X.mem se.book se.bnd (cellOf X.loc v) fs.length = true ∧ X.entry ≤ r ∧
      se.seg.exit.succ = [r - X.entry] ∧
      tableCallsOk X base (fun e f s ↦ callOk X se.book se.psi se.bnd (fun _ _ ↦ false)
        (some (cellOf X.loc v, e)) s f q (cellsOf X.loc args) rets.length && s.post.isEmpty) 0 fs = true ∧
      afterCall X (r - X.entry) q (2 + args.length) (cellsOf X.loc rets) se.book se.bnd = some st' ∧
      chkL X (.dispatch v fs args rets :: ss) st P = chkL X ss st' P := by
  revert h
  simp only [chkL]
  split
  · rename_i se hse
    split
    · rename_i t q r hk
      split
      · rename_i base hb
        simp only [Bool.cond_eq_ite, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]
        split_ifs with hc
        · split
          · rename_i st' hst
            intro _
            exact ⟨se, t, q, r, base, st', hse, hk, hb, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2, hst,
              by simp only [CS.seq_eq]⟩
          · simp
        · simp
      · simp
    · simp
  · simp

theorem chkL_ret {vs : List Core.V} {ss : List Core.Stmt} {st : CS} {P : List Core.Atom}
    (h : chkL X (.ret vs :: ss) st P ≠ .fail) :
    retOk X vs st P = true ∧ chkL X (.ret vs :: ss) st P = .done := by
  revert h
  simp only [chkL, Bool.cond_eq_ite]
  split_ifs with h
  · exact fun _ ↦ ⟨h, rfl⟩
  · simp

end Inv

/-! ## Calls and tables -/

section Calls

variable {κ : ℕ} {L : MemoryImage κ} {free : Registers K → Vector UInt8 18} {fp : K} {B : Book}

theorem storesOk_sound (hB : BookHolds L free fp B) {q : ℕ} :
    ∀ {o : ℕ} {cs : List ℕ}, storesOk B q o cs = true → ∀ i (hi : i < cs.length),
      ∃ pv, L.read (fp * addressOfIndex q) = some pv ∧ IsInK pv ∧
        ∃ v, L.read (fp * addressOfIndex cs[i]) = some v ∧ L.read (pv.limb 0 * addressOfIndex (o +
            i)) = some v
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | o, c :: cs, h, i, hi => by
    simp only [storesOk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using loadOk_sound hB h.1
    | succ i =>
      obtain ⟨pv, h1, hK, v, h2, h3⟩ := storesOk_sound hB h.2 i (by simpa using hi)
      exact ⟨pv, h1, hK, v, by simpa using h2, by rw [show o + (i + 1) = o + 1 + i by omega]; exact h3⟩

/-- Stored cells are the callee frame's words. -/
theorem storesOk_words (hB : BookHolds L free fp B) {q o : ℕ} {cs : List ℕ} (h : storesOk B q o cs = true)
    {pv : E} (hq : L.read (fp * addressOfIndex q) = some pv) :
    cs.map (wd L fp) = frameWords L (pv.limb 0) o cs.length := by
  apply List.ext_getElem (by simp [frameWords])
  intro i h1 h2
  simp only [List.getElem_map, frameWords, List.getElem_range]
  obtain ⟨pv', hq', -, v, h3, h4⟩ := storesOk_sound hB h i (by simpa using h1)
  obtain rfl := Option.some.inj (hq'.symm.trans hq)
  rw [wd_of h3, wd_of h4]

theorem map_val (loc : Trie ℕ) (vs : List Core.V) :
    vs.map (val L fp loc) = (cellsOf loc vs).map (wd L fp) := by
  simp [cellsOf, val, Function.comp_def]

theorem envOf_holds {env : List (ℕ × Sym)}
    (h : ∀ p ∈ env, L.read (fp * addressOfIndex p.1) = some (p.2.val fp)) : EnvHolds L fp (envOf
        env) := by
  unfold envOf
  suffices ∀ (l : List (ℕ × Sym)) (t : Trie Sym), EnvHolds L fp t → (∀ p ∈ l, L.read (fp * addressOfIndex p.1) = some (p.2.val fp)) →
      EnvHolds L fp (l.foldl (fun t p ↦ t.set p.2 envDepth p.1) t) from this env .nil EnvHolds.nil h
  intro l
  induction l with
  | nil => exact fun _ ht _ ↦ ht
  | cons p l ih =>
    intro t ht hl
    exact ih _ (ht.set (hl p List.mem_cons_self)) fun p' hp' ↦ hl p' (List.mem_cons_of_mem _ hp')

theorem envStoresOk_sound (hB : BookHolds L free fp B) {q : ℕ} {env : List (ℕ × Sym)}
    (h : envStoresOk B q env = true) {pv : E} (hq : L.read (fp * addressOfIndex q) = some pv)
    (hK : IsInK pv) : EnvHolds L (pv.limb 0) (envOf env) := by
  apply envOf_holds
  intro p hp
  have := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true] at this
  obtain ⟨hs, hl⟩ := this
  rw [Sym.beq_eq hs]
  obtain ⟨pv', hq', -, v, h1, h2⟩ := loadOk_sound hB hl
  obtain rfl := Option.some.inj (hq'.symm.trans hq)
  obtain rfl := Option.some.inj (h1.symm.trans hq')
  rw [h2]
  simp only [Sym.val, gpow_zero', mul_one]
  exact congrArg some (inK_eq hK)

/-! ### Selectors bounded by booleanity -/

/-- The bits of `1 + g^k`, `1 ≤ k ≤ 63`: `x^k + 1`, `g` being the polynomial `x`. -/
theorem ofBits_onePlusPow : ∀ k < 63, K.ofBits (2 ^ (k + 1) + 1) = 1 + addressOfIndex (k + 1) := by
  intro k hk
  rw [addressOfIndex, Value.g_pow_eq_ofBits (by omega), K.ofBits_two_pow_add (by simp), K.ofBits_one,
    add_comm]

theorem onePlusPow_spec {k0 k : ℕ} (h : onePlusPow k0 = some k) :
    K.ofBits k0 = 1 + addressOfIndex k := by
  obtain ⟨i, hi, hk⟩ := List.exists_of_findSome?_eq_some h
  simp only [Bool.cond_eq_ite, beq_iff_eq] at hk
  split_ifs at hk with he
  obtain rfl := Option.some.inj hk
  rw [← he]
  exact ofBits_onePlusPow i (List.mem_range.mp hi)

theorem orOpt_eq_some {α : Type} {a b : Option α} {x : α} (h : orOpt a b = some x) :
    a = some x ∨ b = some x := by
  cases a with
  | some a => exact .inl h
  | none => exact .inr h

theorem optIf_eq_some {α : Type} {p : Bool} {o : Option α} {x : α} (h : optIf p o = some x) :
    p = true ∧ o = some x := by
  cases p with
  | true => exact ⟨rfl, h⟩
  | false => exact absurd h (by simp [optIf])

theorem selConst_sound (hB : BookHolds L free fp B) {q k : ℕ} (h : selConst B q = some k) :
    L.read (fp * addressOfIndex q) = some (ofK (1 + addressOfIndex k)) := by
  obtain ⟨a, ha, hp⟩ := List.exists_of_findSome?_eq_some h
  have hh := hB q a ha
  split at hp
  · rename_i pc o k0 k1
    obtain ⟨ho, hq⟩ := optIf_eq_some hp
    simp only [Bool.and_eq_true, beq_iff_eq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    rw [hh, imm_of_ofBits (onePlusPow_spec hq)]
  · simp at hp

/-- A cell of a `MUL b = b·b` holds `0` or `1`. -/
theorem boolCell_sound (hB : BookHolds L free fp B) {b : ℕ} (h : mulOk B b b b = true) :
    ∃ v, L.read (fp * addressOfIndex b) = some v ∧ (v = 0 ∨ v = 1) := by
  obtain ⟨vA, vB, h1, h2, h3⟩ := mulOk_sound hB h
  obtain rfl := Option.some.inj (h1.symm.trans h2)
  have hv : vA * vA = vA := (Option.some.inj (h1.symm.trans h3)).symm
  exact ⟨vA, h1, IsIdempotentElem.iff_eq_zero_or_one.mp hv⟩

theorem boolScaled_sound (hB : BookHolds L free fp B) {u k : ℕ} (h : boolScaled B u = some k) :
    ∃ v, L.read (fp * addressOfIndex u) = some v ∧ (v = 0 ∨ v = ofK (1 + addressOfIndex k)) := by
  obtain ⟨a, ha, hp⟩ := List.exists_of_findSome?_eq_some h
  have hh := hB u a ha
  split at hp
  · rename_i pc x y z
    obtain ⟨hz, hq⟩ := optIf_eq_some hp
    obtain rfl : z = u := beq_iff_eq.mp hz
    obtain ⟨vX, vY, hx, hy, hu⟩ := hh
    have key : ∀ {p q : ℕ} {vp vq : E}, L.read (fp * addressOfIndex p) = some vp →
        L.read (fp * addressOfIndex q) = some vq → mulOk B p p p = true → selConst B q = some k →
        vp * vq = 0 ∨ vp * vq = ofK (1 + addressOfIndex k) := by
      intro p q vp vq hp' hq' hb hc
      obtain ⟨v, hv, hv01⟩ := boolCell_sound hB hb
      obtain rfl := Option.some.inj (hp'.symm.trans hv)
      obtain rfl := Option.some.inj (hq'.symm.trans (selConst_sound hB hc))
      rcases hv01 with rfl | rfl
      · exact .inl (zero_mul _)
      · exact .inr (one_mul _)
    refine ⟨_, hu, ?_⟩
    rcases orOpt_eq_some hq with hq | hq
    · obtain ⟨hb, hc⟩ := optIf_eq_some hq
      exact key hx hy hb hc
    · obtain ⟨hb, hc⟩ := optIf_eq_some hq
      rw [mul_comm]
      exact key hy hx hb hc
  · simp at hp

theorem boolSel_sound (hB : BookHolds L free fp B) {c n : ℕ} (h : boolSel B c = some n) :
    ∃ e < n, L.read (fp * addressOfIndex c) = some (ofK (addressOfIndex e)) := by
  obtain ⟨a, ha, hp⟩ := List.exists_of_findSome?_eq_some h
  have hh := hB c a ha
  split at hp
  · rename_i pc x y z
    obtain ⟨hz, hq⟩ := optIf_eq_some hp
    obtain rfl : z = c := beq_iff_eq.mp hz
    obtain ⟨vX, vY, hx, hy, hc⟩ := hh
    have hone : OffsetInstruction.immediateWord 1 0 = 1 := (imm_of_ofBits rfl).trans ofK_one
    have key : ∀ {p q : ℕ} {vp vq : E} {k : ℕ}, L.read (fp * addressOfIndex p) = some vp →
        L.read (fp * addressOfIndex q) = some vq → setImm B p 1 0 = true → boolScaled B q =
            some k →
        ∃ e < k + 1, vp + vq = ofK (addressOfIndex e) := by
      intro p q vp vq k hp' hq' h1 hs
      obtain rfl := Option.some.inj (hp'.symm.trans ((setImm_sound hB h1).trans (by rw [hone])))
      obtain ⟨v, hv, hv0⟩ := boolScaled_sound hB hs
      obtain rfl := Option.some.inj (hq'.symm.trans hv)
      rcases hv0 with rfl | rfl
      · exact ⟨0, by omega, by rw [add_zero, gpow_zero', ofK_one]⟩
      · refine ⟨k, by omega, ?_⟩
        rw [ofK_add, ofK_one, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hq
    rcases orOpt_eq_some hk with hk | hk
    · obtain ⟨h1, hs⟩ := optIf_eq_some hk
      obtain ⟨e, he, hs⟩ := key hx hy h1 hs
      exact ⟨e, he, by rw [hc, hs]⟩
    · obtain ⟨h1, hs⟩ := optIf_eq_some hk
      obtain ⟨e, he, hs⟩ := key hy hx h1 hs
      exact ⟨e, he, by rw [hc, add_comm, hs]⟩
  · simp at hp

/-- **A selector bounded by booleanity** is `g^e` with `e` below the bound `selBound` finds. -/
theorem selBound_sound (hB : BookHolds L free fp B) :
    ∀ (fuel : ℕ) {c n : ℕ}, selBound B fuel c = some n →
      ∃ e < n, L.read (fp * addressOfIndex c) = some (ofK (addressOfIndex e))
  | 0, _, _, h => boolSel_sound hB h
  | fuel + 1, c, n, h => by
    rcases orOpt_eq_some h with h | h
    · exact boolSel_sound hB h
    · obtain ⟨a, ha, hp⟩ := List.exists_of_findSome?_eq_some h
      have hh := hB c a ha
      split at hp
      · rename_i pc x y z
        obtain ⟨hz, hq⟩ := optIf_eq_some hp
        obtain rfl : z = c := beq_iff_eq.mp hz
        cases h₁ : selBound B fuel x with
        | none => rw [h₁] at hq; exact absurd hq (by simp)
        | some n₁ =>
          cases h₂ : selBound B fuel y with
          | none => rw [h₁, h₂] at hq; exact absurd hq (by simp)
          | some n₂ =>
            rw [h₁, h₂] at hq
            obtain rfl := Option.some.inj hq
            obtain ⟨e₁, he₁, hx⟩ := selBound_sound hB fuel h₁
            obtain ⟨e₂, he₂, hy⟩ := selBound_sound hB fuel h₂
            obtain ⟨vX, vY, hx', hy', hc⟩ := hh
            obtain rfl := Option.some.inj (hx'.symm.trans hx)
            obtain rfl := Option.some.inj (hy'.symm.trans hy)
            exact ⟨e₁ + e₂, by omega, by rw [hc, ofK_gpow_mul]⟩
      · simp at hp

/-- Memory read through frame cells is bounded: for each `(o, c, n)`, a word read at `fp[o]·g^c`
is `g^e` with `e < n` (`Cut.knownIf`; what `MemPre` and `MemKnown` give, `memIf_of_pre`,
`memIf_of_known`), or, at `c = memTwice c1 c2` (`c ≥ 2^32`), a word read at `q·g^c2` for a word
`q` read at `fp[o]·g^c1`. -/
def MemIf (L : MemoryImage κ) (fp : K) (mem : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ m ∈ mem, ∀ q v,
    (if m.2.1 < 2 ^ 32 then q = wd L fp m.1 else Core.LoadHolds L.read (wd L fp m.1) (m.2.1 % 2 ^ 32) q) →
    Core.LoadHolds L.read q (if m.2.1 < 2 ^ 32 then m.2.1 else m.2.1 / 2 ^ 32 - 1) v →
      ∃ e < m.2.2, v = ofK (addressOfIndex e)

theorem MemIf.append {l₁ l₂ : List (ℕ × ℕ × ℕ)} (h₁ : MemIf L fp l₁) (h₂ : MemIf L fp l₂) :
    MemIf L fp (l₁ ++ l₂) := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h₁ m hm
  · exact h₂ m hm

/-- A bound read once (`memSmall`): a word read at `fp[o]·g^c` is `g^e`, `e < n`. -/
theorem MemIf.once {mem : List (ℕ × ℕ × ℕ)} (h : MemIf L fp mem) {m : ℕ × ℕ × ℕ} (hm : m ∈ mem)
    (hs : m.2.1 < 2 ^ 32) {v : E} (hv : Core.LoadHolds L.read (wd L fp m.1) m.2.1 v) :
    ∃ e < m.2.2, v = ofK (addressOfIndex e) :=
  h m hm _ v (by rw [ite_eq_left hs]) (by rw [ite_eq_left hs]; exact hv)

/-- The bounds read once (`memSmall`) of a list hold as `MemIf`, given each one's. -/
theorem MemIf.of_small {mem : List (ℕ × ℕ × ℕ)} (h : ∀ m ∈ mem, m.2.1 < 2 ^ 32 → ∀ v,
    Core.LoadHolds L.read (wd L fp m.1) m.2.1 v → ∃ e < m.2.2, v = ofK (addressOfIndex e)) :
    MemIf L fp (mem.filter memSmall) := by
  intro m hm q v hq hv
  obtain ⟨hm, hs⟩ := List.mem_filter.mp hm
  have hs : m.2.1 < 2 ^ 32 := by simpa [memSmall] using hs
  rw [ite_eq_left hs] at hq hv
  subst hq
  exact h m hm hs v hv

/-- A bound read twice (`memTwice c1 c2`): a word read at `q·g^c2`, `q` read at `fp[o]·g^c1`, is
`g^e`, `e < n`. -/
theorem MemIf.twice {mem : List (ℕ × ℕ × ℕ)} (h : MemIf L fp mem) {o c1 c2 n : ℕ}
    (hm : (o, memTwice c1 c2, n) ∈ mem) (hc : c1 < 2 ^ 32) {q v : E}
    (hq : Core.LoadHolds L.read (wd L fp o) c1 q) (hv : Core.LoadHolds L.read q c2 v) :
    ∃ e < n, v = ofK (addressOfIndex e) := by
  have hb : ¬ memTwice c1 c2 < 2 ^ 32 := by unfold memTwice; omega
  have e1 : memTwice c1 c2 % 2 ^ 32 = c1 := by
    unfold memTwice; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  have e2 : memTwice c1 c2 / 2 ^ 32 - 1 = c2 := by
    unfold memTwice
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hc]
    omega
  exact h _ hm q v (by rw [ite_eq_right hb, e1]; exact hq)
    (by rw [ite_eq_right hb, e2]; exact hv)

/-- The memory bounds of the semantic precondition read once (`memSmall`) hold as `MemIf`. -/
theorem memIf_of_pre {mem : List (ℕ × ℕ × ℕ)} (h : MemPre L fp mem) : MemIf L fp (mem.filter memSmall) := by
  refine MemIf.of_small fun m hm _ v hv ↦ ?_
  obtain ⟨p, hp, -, e, he, hr⟩ := h m hm
  rw [wd_of hp] at hv
  exact ⟨e, he, Option.some.inj (hv.2.symm.trans hr)⟩

theorem boundBase_sound {mem : List (ℕ × ℕ × ℕ)} (hm : MemIf L fp mem) (hB : BookHolds L free fp B)
    {bnd : List (ℕ × ℕ)} (hb : BndHolds L fp bnd) {c n : ℕ} (h : boundBase mem B bnd c n = true) :
    ∃ e < n, L.read (fp * addressOfIndex c) = some (ofK (addressOfIndex e)) := by
  simp only [boundBase, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
    have hh := hB c a ha
    split at hp
    · rename_i x y k
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hp
      obtain ⟨rfl, hk⟩ := hp
      obtain ⟨e, e', he, hx, -⟩ := hh
      exact ⟨e, by omega, hx⟩
    · rename_i pc o1 o2 o3
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
      obtain ⟨rfl, hp | hp⟩ := hp
      · obtain ⟨m, hmm, hq⟩ := List.any_eq_true.mp hp
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.blt_eq] at hq
        obtain ⟨⟨⟨rfl, ho2⟩, hs⟩, hle⟩ := hq
        obtain ⟨p, v3, h1, hK, h3, h2⟩ := hh
        simp only [derefSource] at h2
        obtain ⟨e, he, hv⟩ := hm.once hmm (by omega)
          ⟨by rw [wd_of h1]; exact hK, by rw [wd_of h1, ho2]; exact h2⟩
        exact ⟨e, by omega, by rw [h3, hv]⟩
      · obtain ⟨b, hb', hp⟩ := List.any_eq_true.mp hp
        have hh' := hB o1 b hb'
        split at hp
        · rename_i pc' p0 c1 o1'
          simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hp
          obtain ⟨⟨rfl, hc1⟩, hp2⟩ := hp
          obtain ⟨m, hmm, hq⟩ := List.any_eq_true.mp hp2
          simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hq
          obtain ⟨⟨h01, h02⟩, hle⟩ := hq
          obtain ⟨p, v3, h1, hK, h3, h2⟩ := hh
          obtain ⟨p', v1, h1', hK', h3', h2'⟩ := hh'
          simp only [derefSource] at h2 h2'
          obtain rfl := Option.some.inj (h1.symm.trans h3')
          have hmm' : (p0, memTwice c1 o2, m.2.2) ∈ mem := by
            rw [← h01, ← h02]; exact hmm
          obtain ⟨e, he, hv⟩ := hm.twice hmm' hc1 ⟨by rw [wd_of h1']; exact hK', by rw [wd_of h1']; exact h2'⟩
            ⟨hK, h2⟩
          exact ⟨e, by omega, by rw [h3, hv]⟩
        · simp at hp
    · simp at hp
  · obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hq
    obtain ⟨e, he, hr⟩ := hb p hp
    exact ⟨e, by omega, hq.1 ▸ hr⟩
  · revert h
    cases hm : selBound B selFuel c with
    | none => exact fun h ↦ absurd h Bool.false_ne_true
    | some m =>
      intro h
      obtain ⟨e, he, hr⟩ := selBound_sound hB selFuel hm
      exact ⟨e, by simp only [Nat.ble_eq] at h; omega, hr⟩

theorem boundScaled_sound {F : Exec.Facts} (hF : F.pows.Ok) {ψ : Trie Sym} (hψ : EnvHolds L fp ψ)
    {mem : List (ℕ × ℕ × ℕ)} (hm : MemIf L fp mem) (hB : BookHolds L free fp B)
    {bnd : List (ℕ × ℕ)} (hb : BndHolds L fp bnd) {x y n : ℕ}
    (h : boundScaled F ψ mem B bnd x y n = true) {vx vy : E}
    (hx : L.read (fp * addressOfIndex x) = some vx) (hy : L.read (fp * addressOfIndex y) = some vy) :
    ∃ e < n, vx * vy = ofK (addressOfIndex e) := by
  unfold boundScaled at h
  split at h
  · rename_i k hk
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨hkn, h⟩ := h
    obtain ⟨e, he, hr⟩ := boundBase_sound hm hB hb h
    obtain rfl := Option.some.inj (hx.symm.trans hr)
    obtain rfl := Option.some.inj (hy.symm.trans (gpAt_sound hF hB hψ hk))
    exact ⟨e + k, by omega, ofK_gpow_mul _ _⟩
  · exact absurd h Bool.false_ne_true

/-! ### Words read from a table of constants -/

theorem getF_node_left {α : Type} (v : Option α) (l r : Trie α) (o : ℕ) :
    getF (.node v l r) (2 * o + 1) = getF l o := by
  rw [getF_eq, getF_eq, Trie.get_node, ite_eq_right (by omega : 2 * o + 1 ≠ 0),
    ite_eq_left (by omega : (2 * o + 1) % 2 = 1), show (2 * o + 1) / 2 = o by omega]

theorem getF_node_right {α : Type} (v : Option α) (l r : Trie α) (o : ℕ) :
    getF (.node v l r) (2 * o + 2) = getF r o := by
  rw [getF_eq, getF_eq, Trie.get_node, ite_eq_right (by omega : 2 * o + 2 ≠ 0),
    ite_eq_right (by omega : (2 * o + 2) % 2 ≠ 1), show (2 * o + 2) / 2 - 1 = o by omega]

theorem bookAny_sound {p : Exec.Atom → Bool} :
    ∀ {B : Book}, bookAny p B = true → ∃ o, ∃ a ∈ look B o, p a = true
  | .nil, h => absurd h Bool.false_ne_true
  | .node v l r, h => by
    have h' : (∃ l0, v = some l0 ∧ l0.any p = true) ∨ bookAny p l = true ∨ bookAny p r = true := by
      cases v with
      | none =>
        have h'' : (false || bookAny p l || bookAny p r) = true := h
        simp only [Bool.or_eq_true, Bool.false_eq_true, false_or] at h''
        exact Or.inr h''
      | some l0 =>
        have h'' : (l0.any p || bookAny p l || bookAny p r) = true := h
        simp only [Bool.or_eq_true] at h''
        rcases h'' with (h'' | h'') | h''
        exacts [Or.inl ⟨l0, rfl, h''⟩, Or.inr (Or.inl h''), Or.inr (Or.inr h'')]
    rcases h' with ⟨l0, rfl, hv⟩ | hl | hr
    · obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp hv
      exact ⟨0, a, ha, hp⟩
    · obtain ⟨o, a, ha, hp⟩ := bookAny_sound hl
      refine ⟨2 * o + 1, a, ?_, hp⟩
      simpa only [look, getF_node_left] using ha
    · obtain ⟨o, a, ha, hp⟩ := bookAny_sound hr
      refine ⟨2 * o + 2, a, ?_, hp⟩
      simpa only [look, getF_node_right] using ha

theorem slotOk_sound {F : Exec.Facts} (hF : F.pows.Ok) (hB : BookHolds L free fp B) {ψ : Trie Sym}
    (hψ : EnvHolds L fp ψ) {w n i : ℕ} (h : slotOk F ψ B w n i = true) :
    ∃ pw, L.read (fp * addressOfIndex w) = some pw ∧ IsInK pw ∧
      ∃ e < n, L.read (pw.limb 0 * addressOfIndex i) = some (ofK (addressOfIndex e)) := by
  obtain ⟨o, a, ha, hp⟩ := bookAny_sound h
  have hh := hB o a ha
  split at hp
  · rename_i pc o1 o2 o3
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨rfl, rfl⟩, hp⟩ := hp
    revert hp
    cases hg : gpAt F B ψ o3 with
    | none => exact fun hp ↦ absurd hp Bool.false_ne_true
    | some e =>
      intro hp
      obtain ⟨p, v3, h1, hK, h3, h2⟩ := hh
      simp only [derefSource] at h2
      refine ⟨p, h1, hK, e, Nat.blt_eq.mp hp, ?_⟩
      rw [h2, Option.some.inj (h3.symm.trans (gpAt_sound hF hB hψ hg))]
  · simp at hp

theorem tabAt_sound {F : Exec.Facts} (hF : F.pows.Ok) (hB : BookHolds L free fp B) {ψ : Trie Sym}
    (hψ : EnvHolds L fp ψ) {w x o n : ℕ} (h : tabAt F ψ B w x o n = true) :
    ∃ d pw, L.read (fp * addressOfIndex x) = some (ofK (addressOfIndex d)) ∧
      L.read (fp * addressOfIndex w) = some pw ∧ IsInK pw ∧
      ∃ e < n, L.read (pw.limb 0 * addressOfIndex (d + o)) = some (ofK (addressOfIndex e)) := by
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
  have hh := hB x a ha
  split at hp
  · rename_i x' y k
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hp
    obtain ⟨rfl, hall⟩ := hp
    obtain ⟨d, d', hk, hx, -⟩ := hh
    obtain ⟨pw, hw, hK, e, he, hr⟩ := slotOk_sound hF hB hψ (hall d (by omega))
    exact ⟨d, pw, hx, hw, hK, e, he, hr⟩
  · simp at hp

/-- **A word read from a table of constants** is one of them. -/
theorem tabRead_sound {F : Exec.Facts} (hF : F.pows.Ok) (hB : BookHolds L free fp B) {ψ : Trie Sym}
    (hψ : EnvHolds L fp ψ) {c n : ℕ} (h : tabRead F ψ B c n = true) :
    ∃ e < n, L.read (fp * addressOfIndex c) = some (ofK (addressOfIndex e)) := by
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
  have hh := hB c a ha
  split at hp
  · rename_i pc p o c'
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨rfl, hl⟩ := hp
    obtain ⟨q, vc, hq, -, hc, hr⟩ := hh
    simp only [derefSource] at hr
    obtain ⟨b, hb, hm⟩ := List.any_eq_true.mp hl
    have hh' := hB p b hb
    split at hm
    · rename_i pc' w x p'
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
      obtain ⟨rfl, hor⟩ := hm
      obtain ⟨vw, vx, hw, hx, hpm⟩ := hh'
      have hqe : q = vw * vx := Option.some.inj (hq.symm.trans hpm)
      have key : ∀ {t y : ℕ} {vt vy : E}, L.read (fp * addressOfIndex t) = some vt →
          L.read (fp * addressOfIndex y) = some vy → q = vt * vy → tabAt F ψ B t y o n = true →
          ∃ e < n, vc = ofK (addressOfIndex e) := by
        intro t y vt vy ht hy hq' hta
        obtain ⟨d, pw, hyd, hpw, hK, e, he, hre⟩ := tabAt_sound hF hB hψ hta
        obtain rfl := Option.some.inj (ht.symm.trans hpw)
        obtain rfl := Option.some.inj (hy.symm.trans hyd)
        obtain ⟨a0, rfl⟩ := (isInK_iff _).mp hK
        refine ⟨e, he, Option.some.inj (hr.symm.trans ?_)⟩
        rw [hq', ← ofK_mul, limb_ofK0, mul_assoc, ← hre, limb_ofK0, addressOfIndex, addressOfIndex,
          addressOfIndex, pow_add]
      rcases hor with ht | ht
      · obtain ⟨e, he, rfl⟩ := key hw hx hqe ht
        exact ⟨e, he, hc⟩
      · obtain ⟨e, he, rfl⟩ := key hx hw (hqe.trans (mul_comm _ _)) ht
        exact ⟨e, he, hc⟩
    · simp at hm
  · simp at hp

theorem boundOk0_sound {F : Exec.Facts} (hF : F.pows.Ok) {ψ : Trie Sym} (hψ : EnvHolds L fp ψ)
    {mem : List (ℕ × ℕ × ℕ)} (hm : MemIf L fp mem) (hB : BookHolds L free fp B)
    {bnd : List (ℕ × ℕ)} (hb : BndHolds L fp bnd) {c n : ℕ}
    (h : boundOk0 F ψ mem B bnd c n = true) :
    ∃ e < n, L.read (fp * addressOfIndex c) = some (ofK (addressOfIndex e)) := by
  simp only [boundOk0, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact boundBase_sound hm hB hb h
  · revert h
    cases hk : gpAt F B ψ c with
    | none => exact fun h ↦ absurd h Bool.false_ne_true
    | some k =>
      intro h
      exact ⟨k, Nat.blt_eq.mp h, gpAt_sound hF hB hψ hk⟩
  · obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
    have hh := hB c a ha
    split at hp
    · rename_i pc x y z
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
      obtain ⟨rfl, hp⟩ := hp
      obtain ⟨vX, vY, hx, hy, hc⟩ := hh
      rcases hp with hp | hp
      · obtain ⟨e, he, hr⟩ := boundScaled_sound hF hψ hm hB hb hp hx hy
        exact ⟨e, he, by rw [hc, hr]⟩
      · obtain ⟨e, he, hr⟩ := boundScaled_sound hF hψ hm hB hb hp hy hx
        exact ⟨e, he, by rw [hc, mul_comm, hr]⟩
    · simp at hp
  · exact tabRead_sound hF hB hψ h

theorem boundOk_sound {F : Exec.Facts} (hF : F.pows.Ok) {ψ : Trie Sym} (hψ : EnvHolds L fp ψ)
    {mem : List (ℕ × ℕ × ℕ)} (hm : MemIf L fp mem) (hB : BookHolds L free fp B)
    {bnd : List (ℕ × ℕ)} (hb : BndHolds L fp bnd) {c n : ℕ}
    (h : boundOk F ψ mem B bnd c n = true) :
    ∃ e < n, L.read (fp * addressOfIndex c) = some (ofK (addressOfIndex e)) := by
  simp only [boundOk, Bool.or_eq_true] at h
  rcases h with h | h
  · exact boundOk0_sound hF hψ hm hB hb h
  · obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
    have hh := hB c a ha
    split at hp
    · rename_i d s
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨v, hs, hd⟩ := hh
      rcases hp with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
      · obtain ⟨e, he, hr⟩ := boundOk0_sound hF hψ hm hB hb hp
        exact ⟨e, he, by rw [hd, ← hs, hr]⟩
      · obtain ⟨e, he, hr⟩ := boundOk0_sound hF hψ hm hB hb hp
        exact ⟨e, he, by rw [hs, ← hd, hr]⟩
    · simp at hp

/-- Memory bounded through cells of the frame: for each `(o, c, n)`, the word at `fp[o]·g^c` is
`g^e` with `e < n`. -/
def MemKnown (L : MemoryImage κ) (fp : K) (known : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ k ∈ known, ∃ e < k.2.2, Core.LoadHolds L.read (wd L fp k.1) k.2.1 (ofK (addressOfIndex e))

theorem memIf_of_known {known : List (ℕ × ℕ × ℕ)} (h : MemKnown L fp known) :
    MemIf L fp (known.filter memSmall) :=
  MemIf.of_small fun m hm _ v hv ↦ by
    obtain ⟨e, he, hl⟩ := h m hm
    exact ⟨e, he, Option.some.inj (hv.2.symm.trans hl.2)⟩

theorem memOk_sound (hB : BookHolds L free fp B) {known : List (ℕ × ℕ × ℕ)} (hk : MemKnown L fp known)
    {args : List ℕ} {mem : List (ℕ × ℕ × ℕ)} (h : memOk known args mem = true) {q : ℕ}
    (hs : storesOk B q 2 args = true) {pv : E} (hq : L.read (fp * addressOfIndex q) = some pv) :
    MemPre L (pv.limb 0) mem := by
  intro m hm
  have := List.all_eq_true.mp h m hm
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
  obtain ⟨⟨h2, hlt⟩, hany⟩ := this
  obtain ⟨kk, hkk, hq'⟩ := List.any_eq_true.mp hany
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hq'
  obtain ⟨⟨hc1, hc⟩, hn⟩ := hq'
  obtain ⟨e, he, hK, hr⟩ := hk kk hkk
  obtain ⟨pv', hq'', -, v, h1, h3⟩ := storesOk_sound hB hs (m.1 - 2) hlt
  obtain rfl := Option.some.inj (hq''.symm.trans hq)
  rw [show 2 + (m.1 - 2) = m.1 by omega] at h3
  rw [hc1, nth_eq hlt, wd_of h1] at hK hr
  exact ⟨v, h3, hK, e, by omega, hc ▸ hr⟩

theorem selTag_decode {t e : ℕ} (ht : t < 2 ^ 26) (he : e < 32) :
    ¬ 2 ^ 32 ≤ selTag t e ∧ 2 ^ 31 ≤ selTag t e ∧ selBase (selTag t e) = t ∧ selArm (selTag t e) = e := by
  unfold selTag selBase selArm
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem semOk_sound {G : Glob} {fp' : K} {sems : List (ℕ × List ℕ)} (hs : SemHolds G L fp sems)
    {B : Book} (hB : BookHolds L free fp B)
    {ne : ℕ → ℕ → Bool} (hne : ∀ a b, ne a b = true → wd L fp a ≠ wd L fp b)
    {sel : Option (ℕ × ℕ)} (hsel : ∀ c e, sel = some (c, e) → wd L fp c = ofK (addressOfIndex e))
    {args : List ℕ} {sem : List (ℕ × List ℕ)} (h : semOk B ne sel sems args sem = true)
    (hw : ∀ i (hi : i < args.length), wd L fp' (2 + i) = wd L fp args[i]) : SemHolds G L fp' sem := by
  have hc : ∀ o, 2 ≤ o → o - 2 < args.length → wd L fp' o = wd L fp (frameCell args o) := by
    intro o h2 hl
    have e := hw _ hl
    rw [show 2 + (o - 2) = o by omega] at e
    rw [e, frameCell, nth_eq hl]
  intro s hs'
  have := List.all_eq_true.mp h s hs'
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq] at this
  have hmap : s.2.map (wd L fp') = (s.2.map (frameCell args)).map (wd L fp) := by
    rw [List.map_map]
    exact List.map_congr_left fun o ho ↦ hc o (this.1 o ho).1 (this.1 o ho).2
  obtain ⟨hr, (hq | ⟨ht, hm⟩) | hsl⟩ := this
  · obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp hq
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq, Nat.blt_eq] at hq'
    obtain ⟨hq2, hq1 | ⟨⟨⟨⟨h32, hb⟩, hlt⟩, hk⟩, hset⟩⟩ := hq'
    · rw [hmap, ← hq2, ← hq1]
      exact hs q hq
    · have hq := hs q hq
      have hkq : impPos q.1 < q.2.length := by rw [hq2, List.length_map]; exact hk
      have himm : (q.2.map (wd L fp)).getD (impPos q.1) 0 =
          OffsetInstruction.immediateWord (impImm q.1) 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hkq), List.getElem_map,
          ← nth_eq hkq]
        exact wd_of (setImm_sound hB hset)
      unfold SemRel at hq ⊢
      simp only [show ¬ 2 ^ 32 ≤ s.1 by omega, show ¬ 2 ^ 31 ≤ s.1 by omega, ↓reduceIte] at ⊢
      simp only [h32, ↓reduceIte] at hq
      rw [hmap, ← hq2, ← hb]
      exact hq himm
  · obtain ⟨t, os⟩ := s
    have ht' : t = tagNe := beq_iff_eq.mp ht
    simp only at hm hr ⊢
    rcases os with _ | ⟨a, _ | ⟨b, _ | ⟨c, os⟩⟩⟩
    · simp at hm
    · simp at hm
    · have ha := hr a (by simp)
      have hb := hr b (by simp)
      unfold SemRel SemRel0
      simp only [ht', tagNe, ↓reduceIte, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ]
      rw [hc a ha.1 ha.2, hc b hb.1 hb.2]
      exact hne _ _ hm
    · simp at hm
  · obtain - | ⟨c, e⟩ := sel
    · simp [selOk] at hsl
    · simp only [selOk, Bool.and_eq_true, Nat.blt_eq] at hsl
      obtain ⟨⟨hlt, he⟩, hq⟩ := hsl
      obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp hq
      simp only [Bool.and_eq_true, beq_iff_eq] at hq'
      obtain ⟨hq1, hq2⟩ := hq'
      have hq := hs q hq
      obtain ⟨h1, h2, hb, ha⟩ := selTag_decode hlt he
      have hlt' : s.1 < 2 ^ 31 := by omega
      unfold SemRel at hq ⊢
      rw [hq1] at hq
      simp only [h1, h2, ↓reduceIte, hb, ha] at hq
      rw [hq2] at hq
      simp only [List.map_append, List.map_cons, List.map_nil, List.getLast?_concat,
        List.dropLast_concat] at hq
      simp only [show ¬ 2 ^ 32 ≤ s.1 by omega, show ¬ 2 ^ 31 ≤ s.1 by omega, ↓reduceIte]
      rw [hmap]
      exact hq (by rw [hsel c e rfl])

theorem preOk_sound {F : Exec.Facts} (hF : F.pows.Ok) {ψ : Trie Sym} (hψ : EnvHolds L fp ψ)
    {mem : List (ℕ × ℕ × ℕ)} (hm : MemIf L fp mem) (hB : BookHolds L free fp B)
    {bnd : List (ℕ × ℕ)} (hb : BndHolds L fp bnd)
    {args : List ℕ} {pre : List (ℕ × ℕ)} (h : preOk F ψ mem B bnd args pre = true) {q : ℕ}
    (hs : storesOk B q 2 args = true) {pv : E} (hq : L.read (fp * addressOfIndex q) = some pv) :
    BndHolds L (pv.limb 0) pre := by
  intro p hp
  have := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
  obtain ⟨⟨h2, hlt⟩, hbd⟩ := this
  obtain ⟨e, he, hr⟩ := boundOk_sound hF hψ hm hB hb hbd
  obtain ⟨pv', hq', -, v, h1, h3⟩ := storesOk_sound hB hs (p.1 - 2) hlt
  obtain rfl := Option.some.inj (hq'.symm.trans hq)
  rw [nth_eq hlt, h1] at hr
  obtain rfl := Option.some.inj hr
  refine ⟨e, he, ?_⟩
  rwa [show 2 + (p.1 - 2) = p.1 by omega] at h3

theorem calleeAt_some {X : Fx} {pc j : ℕ} (h : calleeAt X pc = some j) :
    X.G.good j = true ∧ (X.G.sig j).entry = pc := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this

theorem tableCallsOk_get {X : Fx} {base : ℕ} {ok : ℕ → FnId → Sig → Bool} :
    ∀ {i : ℕ} {fs : List FnId}, tableCallsOk X base ok i fs = true →
      ∀ e (he : e < fs.length), ∃ pc j, X.G.jt.get (base + (i + e)) = some pc ∧
        calleeAt X pc = some j ∧ ok (i + e) fs[e] (X.G.sig j) = true
  | _, [], _, _, he => absurd he (Nat.not_lt_zero _)
  | i, f :: fs, h, e, he => by
    simp only [tableCallsOk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases e with
    | zero =>
      split at h1
      · rename_i pc hpc
        split at h1
        · rename_i j hj
          exact ⟨pc, j, by simpa using hpc, hj, h1⟩
        · simp at h1
      · simp at h1
    | succ e =>
      obtain ⟨pc, j, h3, h4, h5⟩ := tableCallsOk_get h2 e (by simpa using he)
      rw [show i + (e + 1) = i + 1 + e by omega]
      exact ⟨pc, j, h3, h4, h5⟩

theorem armsOk_get {G : Glob} {entry base : ℕ} :
    ∀ {i : ℕ} {ts : List ℕ}, armsOk G entry base i ts = true →
      ∀ e (he : e < ts.length), G.jt.get (base + (i + e)) = some (entry + ts[e])
  | _, [], _, _, he => absurd he (Nat.not_lt_zero _)
  | i, t :: ts, h, e, he => by
    simp only [armsOk, Bool.and_eq_true, beq_iff_eq] at h
    cases e with
    | zero => simpa using h.1
    | succ e =>
      rw [show i + (e + 1) = i + 1 + e by omega]
      simpa using armsOk_get h.2 e (by simpa using he)

theorem tableBase_sound (hB : BookHolds L free fp B) {t c base : ℕ} (h : tableBase B t c = some base) :
    ∃ pv, L.read (fp * addressOfIndex c) = some pv ∧ IsInK pv ∧
      ∃ v, L.read (fp * addressOfIndex t) = some v ∧ L.read (pv.limb 0 * addressOfIndex base) = some
          v := by
  obtain ⟨a, ha, hp⟩ := List.exists_of_findSome?_eq_some h
  have hh := hB t a ha
  split at hp
  · rename_i pc o1 o2 o3
    simp only [Bool.cond_eq_ite, Bool.and_eq_true, beq_iff_eq] at hp
    split_ifs at hp with hc
    obtain rfl := Option.some.inj hp
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨pv, v3, h1, hK, h3, h2⟩ := hh
    exact ⟨pv, h1, hK, v3, h3, h2⟩
  · simp at hp

theorem afterCall_some {X : Fx} {t q o : ℕ} {cr : List ℕ} {B : Book} {bnd : List (ℕ × ℕ)}
    {st' : CS} (h : afterCall X t q o cr B bnd = some st') :
    ∃ sr, segAt X t B bnd = some sr ∧ fwd (fun B ↦ loadsOk B q o cr) sr = (st', true) := by
  unfold afterCall at h
  split at h
  · rename_i sr hsr
    split at h
    · rename_i st'' heq
      obtain rfl := Option.some.inj h
      exact ⟨sr, hsr, heq⟩
    · simp at h
  · simp at h

theorem cellsOf_length (loc : Trie ℕ) (vs : List Core.V) : (cellsOf loc vs).length = vs.length := by
  simp [cellsOf]

end Calls

/-! ## The walk -/

section Walk

variable {κ : ℕ} {L : MemoryImage κ} {free : Registers K → Vector UInt8 18} {fp : K} {f : CompiledFunction} {X : Fx} {Prog : Core.Program}
  {cert : FnId → Cert} {A : FnId → K → List E → List E → Prop}
  {Kb : ℕ}

/-- The words a function returns and what its return does: the frame's return words, back to
the caller with fewer than `Kb` steps left (but `main`), its bounds after. -/
def RetWords (L : MemoryImage κ) (free : Registers K → Vector UInt8 18) (fp : K) (X : Fx) (Kb : ℕ) (rs : List E) : Prop :=
  rs = frameWords L fp (2 + X.nargs) X.nret ∧
    (X.main = false → ∃ k' < Kb, ∃ r, retRegs L fp = some r ∧ SafeReached guestProgram L free k' r) ∧
    BndHolds L fp X.post

/-- What a walk of runs with at most `K` steps assumes: its context, the jump table, and every
function's contract for runs shorter than `K`. -/
structure WalkEnv (Prog : Core.Program) (cert : FnId → Cert) (A : FnId → K → List E → List E → Prop) (L : MemoryImage κ) (free : Registers K → Vector UInt8 18) (fp : K) (f : CompiledFunction) (X : Fx)
    (Kb : ℕ) : Prop where
  hyp : WalkHyp L free fp f X
  jt : JTHolds X.G L
  mem : MemIf L fp X.mem
  known : MemKnown L fp X.known
  sems : SemHolds X.G L fp X.sems
  callees : ∀ j, FunSpecLtReached guestProgram L free Kb (X.G.sig j).entry (Pre X.G L j) (Post Prog X.G L cert A j)

/-- What a walk's continuation may assume where the walk ends in a chained `match`'s table jump
through `fp[x]` into the arms `succ`: the run at arm `e`'s offset, `fp[x] = g^e`. -/
def ChainK (L : MemoryImage κ) (free : Registers K → Vector UInt8 18) (fp : K) (f : CompiledFunction) (X : Fx) (Kb x : ℕ) (succ : List ℕ)
    (k : ℕ) (N : Prop) : Prop :=
  ∀ e (he : e < succ.length) k', wd L fp x = ofK (addressOfIndex e) → k' ≤ k →
    SegRun L free fp f X Kb succ[e] k' → N

/-- **The run takes a chained `match`'s table jump**: it is at arm `e`'s offset, `fp[x] = g^e`,
with a window's hand-over at the arms' first offset in place, and its environment if that is the
window's end. -/
def ChainArr (L : MemoryImage κ) (free : Registers K → Vector UInt8 18) (fp : K) (f : CompiledFunction) (X : Fx) (Kb x : ℕ) (succ : List ℕ)
    (k : ℕ) : Prop :=
  ∃ e, ∃ _ : e < succ.length, wd L fp x = ofK (addressOfIndex e) ∧ ∃ k' ≤ k,
    SegRun L free fp f X Kb succ[e] k' ∧ HandHolds L free fp X (succ.headD 0) ∧
      (succ.headD 0 = X.wJ → EnvHolds L fp X.wenv)

theorem ChainK.mono {x : ℕ} {succ : List ℕ} {k k' : ℕ} {N : Prop}
    (h : ChainK L free fp f X Kb x succ k N) (hk : k' ≤ k) : ChainK L free fp f X Kb x succ k' N :=
  fun e he k'' hx hk'' hr ↦ h e he k'' hx (le_trans hk'' hk) hr

theorem ChainArr.mono {x : ℕ} {succ : List ℕ} {k k' : ℕ} (h : ChainArr L free fp f X Kb x succ k')
    (hk : k' ≤ k) : ChainArr L free fp f X Kb x succ k := by
  obtain ⟨e, he, hx, k'', hk'', hr⟩ := h
  exact ⟨e, he, hx, k'', le_trans hk'' hk, hr⟩

/-- **What the walk of a block from a position gives**: the block's core semantics under the
check's valuation, with any continuation the run's arrival at the join, or at a chained `match`'s
arm, gives; the pending atoms; and that the run arrives at the join, or at the arm. -/
def WalkGood (Prog : Core.Program) (cert : FnId → Cert) (A : FnId → K → List E → List E → Prop) (L : MemoryImage κ) (free : Registers K → Vector UInt8 18) (fp : K) (f : CompiledFunction) (X : Fx) (Kb : ℕ)
    (ss : List Core.Stmt) (st : CS) (P : List Core.Atom) : Prop :=
  ∀ k (N : Prop), PosOk L free fp f X Kb st k → chkL X ss st P ≠ .fail →
    (∀ J, chkL X ss st P = .join J → ∀ k', k' ≤ k → SegRun L free fp f X Kb J k' → N) →
    (∀ x succ, chkL X ss st P = .chain x succ → ChainK L free fp f X Kb x succ k N) →
    Core.Stmt.HoldsList (RL Prog L cert A) L.read (val L fp X.loc) ss N (RetWords L free fp X Kb) ∧
      (∀ a ∈ P, a.Holds L.read (val L fp X.loc)) ∧
      (∀ J, chkL X ss st P = .join J → ∃ k' ≤ k, Arrive L free fp f X Kb J k') ∧
      (∀ x succ, chkL X ss st P = .chain x succ → ChainArr L free fp f X Kb x succ k)

theorem pendOk_sound (W : WalkEnv Prog cert A L free fp f X Kb) {st : CS} {k : ℕ} (hp : PosOk L free fp f X Kb st k)
    {P : List Core.Atom} (h : pendOk X st P = true) : ∀ a ∈ P, a.Holds L.read (val L fp X.loc) :=
  fun a ha ↦ atomOk_sound W.hyp.ctx.pows hp.book hp.psi (List.all_eq_true.mp h a ha)

/-- What the rest of a walk gives from the join `J`, at `k2 ≤ k` steps. -/
def RestGood (Prog : Core.Program) (cert : FnId → Cert) (A : FnId → K → List E → List E → Prop) (L : MemoryImage κ) (free : Registers K → Vector UInt8 18) (fp : K) (f : CompiledFunction) (X : Fx) (Kb : ℕ)
    (r : Res) (ss : List Core.Stmt) (N : Prop) (P : List Core.Atom) (k : ℕ) : Prop :=
  Core.Stmt.HoldsList (RL Prog L cert A) L.read (val L fp X.loc) ss N (RetWords L free fp X Kb) ∧
    (∀ a ∈ P, a.Holds L.read (val L fp X.loc)) ∧
    (∀ J, r = .join J → ∃ k' ≤ k, Arrive L free fp f X Kb J k') ∧
    (∀ x succ, r = .chain x succ → ChainArr L free fp f X Kb x succ k)

theorem walk_ite (W : WalkEnv Prog cert A L free fp f X Kb) (c : Core.V) (z n ss : List Core.Stmt) (st : CS)
    (P : List Core.Atom) (ihz : ∀ st P, WalkGood Prog cert A L free fp f X Kb z st P)
    (ihn : ∀ st P, WalkGood Prog cert A L free fp f X Kb n st P)
    (ih : ∀ st P, WalkGood Prog cert A L free fp f X Kb ss st P) :
    WalkGood Prog cert A L free fp f X Kb (.ite c z n :: ss) st P := by
  intro k N hp hne hj hcn
  obtain ⟨st', x, t, sn, J, sj, hb, hk, hsucc, hsn, hz, hn, hsj, heq⟩ := chkL_ite hne
  rw [heq] at hne hj hcn ⊢
  obtain ⟨k1, hk1, cv, hc, hcK, hx, hseg, -, hbnd, hB', hcase⟩ := branchAt_ok hp hb
  have rest : ∀ k2, k2 ≤ k → SegRun L free fp f X Kb J k2 →
      RestGood Prog cert A L free fp f X Kb (chkL X ss sj P) ss N P k := by
    intro k2 hk2 hr
    obtain ⟨h1, h2, h3, h4⟩ := ih sj P k2 N (segAt_ok W.hyp hsj hr hB' (hbnd ▸ hp.bnd)) hne
      (fun J' hJ' k3 hk3 hr3 ↦ hj J' hJ' k3 (by omega) hr3)
      (fun x s h ↦ (hcn x s h).mono hk2)
    exact ⟨h1, h2, fun J' hJ' ↦ (h3 J' hJ').imp fun k' h ↦ ⟨by omega, h.2⟩,
      fun x s h ↦ (h4 x s h).mono hk2⟩
  have hσ : val L fp X.loc c = cv := wd_of hc
  have hblk : ∀ (b : List Core.Stmt) (sb : CS), (∀ st P, WalkGood Prog cert A L free fp f X Kb b st P) →
      PosOk L free fp f X Kb sb k1 → chkL X b sb [] = .join J →
      Core.Stmt.HoldsList (RL Prog L cert A) L.read (val L fp X.loc) b
          (Core.Stmt.HoldsList (RL Prog L cert A) L.read (val L fp X.loc) ss N
            (RetWords L free fp X Kb)) (RetWords L free fp X Kb) ∧
        RestGood Prog cert A L free fp f X Kb (chkL X ss sj P) [] True P k := by
    intro b sb ihb hpb hjb
    obtain ⟨hl, -, hr, -⟩ := ihb sb [] k1 _ hpb (by rw [hjb]; simp)
      (fun J' hJ' k2 hk2 hr2 ↦ by
        rw [hjb] at hJ'
        cases hJ'
        exact (rest k2 (by omega) hr2).1)
      (fun _ _ h ↦ by rw [hjb] at h; cases h)
    obtain ⟨k2, hk2, hr2⟩ := hr J hjb
    obtain ⟨-, hP, hreach, hrc⟩ := rest k2 (by omega) hr2.1
    exact ⟨hl, trivial, hP, hreach, hrc⟩
  rcases hcase with ⟨rfl, hp'⟩ | ⟨hc0, k₀, hk₀, hr⟩
  · obtain ⟨hl, -, hP, hreach, hrc⟩ := hblk z st' ihz hp' hz
    exact ⟨⟨hσ ▸ hcK, fun _ ↦ hl, fun h0 ↦ absurd hσ h0⟩, hP, hreach, hrc⟩
  · have hrt := segRun_of_next W.hyp hp.seg (hseg ▸ hx) hk hsucc hk₀ hr
    obtain ⟨hl, -, hP, hreach, hrc⟩ :=
      hblk n sn ihn (segAt_ok W.hyp hsn hrt hB' (hbnd ▸ hp.bnd)) hn
    exact ⟨⟨hσ ▸ hcK, fun h0 ↦ absurd (hσ.symm.trans h0) hc0, fun _ ↦ hl⟩, hP, hreach, hrc⟩

/-- A block walked from `sb` to the join `J`, the rest walked from the join's segment `sj`. -/
theorem walk_block (W : WalkEnv Prog cert A L free fp f X Kb) {b ss : List Core.Stmt} {sb sj : CS}
    {P : List Core.Atom} {J k k1 : ℕ} {N : Prop} {B : Book} {bnd : List (ℕ × ℕ)}
    (hk1 : k1 ≤ k) (ihb : ∀ st P, WalkGood Prog cert A L free fp f X Kb b st P)
    (ih : ∀ st P, WalkGood Prog cert A L free fp f X Kb ss st P) (hpb : PosOk L free fp f X Kb sb k1)
    (hjb : chkL X b sb [] = .join J) (hsj : segAt X J B bnd = some sj)
    (hB : BookHolds L free fp B) (hbnd : BndHolds L fp bnd) (hne : chkL X ss sj P ≠ .fail)
    (hj : ∀ J', chkL X ss sj P = .join J' → ∀ k', k' ≤ k → SegRun L free fp f X Kb J' k' → N)
    (hcn : ∀ x succ, chkL X ss sj P = .chain x succ → ChainK L free fp f X Kb x succ k N) :
    Core.Stmt.HoldsList (RL Prog L cert A) L.read (val L fp X.loc) b
        (Core.Stmt.HoldsList (RL Prog L cert A) L.read (val L fp X.loc) ss N
          (RetWords L free fp X Kb)) (RetWords L free fp X Kb) ∧
      RestGood Prog cert A L free fp f X Kb (chkL X ss sj P) [] True P k := by
  have rest : ∀ k2, k2 ≤ k1 → SegRun L free fp f X Kb J k2 →
      RestGood Prog cert A L free fp f X Kb (chkL X ss sj P) ss N P k := by
    intro k2 hk2 hr
    obtain ⟨h1, h2, h3, h4⟩ := ih sj P k2 N (segAt_ok W.hyp hsj hr hB hbnd) hne
      (fun J' hJ' k3 hk3 hr3 ↦ hj J' hJ' k3 (by omega) hr3)
      (fun x s h ↦ (hcn x s h).mono (by omega))
    exact ⟨h1, h2, fun J' hJ' ↦ (h3 J' hJ').imp fun k' h ↦ ⟨by omega, h.2⟩,
      fun x s h ↦ (h4 x s h).mono (by omega)⟩
  obtain ⟨hl, -, hr, -⟩ := ihb sb [] k1 _ hpb (by rw [hjb]; simp)
    (fun J' hJ' k2 hk2 hr2 ↦ by
      rw [hjb] at hJ'
      cases hJ'
      exact (rest k2 hk2 hr2).1)
    (fun _ _ h ↦ by rw [hjb] at h; cases h)
  obtain ⟨k2, hk2, hr2⟩ := hr J hjb
  obtain ⟨-, hP, hreach, hrc⟩ := rest k2 hk2 hr2.1
  exact ⟨hl, trivial, hP, hreach, hrc⟩

/-- What a call into frame `fp[q] = pv` gives the caller: the callee ran from its entry and came
back to the return point, its contract holding of its frame. -/
theorem call_ok (W : WalkEnv Prog cert A L free fp f X Kb) {B : Book} {ψ : Trie Sym} {bnd : List (ℕ × ℕ)}
    (hB : BookHolds L free fp B) (hψ : EnvHolds L fp ψ) (hbnd : BndHolds L fp bnd) {j q r k1 : ℕ}
    {f' : FnId} {ca : List ℕ} {nr : ℕ} (hj : calleeAt X (X.G.sig j).entry = some j)
    {ne : ℕ → ℕ → Bool} (hne : ∀ a b, ne a b = true → wd L fp a ≠ wd L fp b)
    {sel : Option (ℕ × ℕ)} (hsel : ∀ c e, sel = some (c, e) → wd L fp c = ofK (addressOfIndex e))
    (hco : callOk X B ψ bnd ne sel (X.G.sig j) f' q ca nr = true) {pv : E}
    (hq : L.read (fp * addressOfIndex q) = some pv) (hpK : IsInK pv)
    (hret : retRegs L (pv.limb 0) = some ⟨addressOfIndex r, fp⟩) (hk1 : k1 < Kb)
    (hsafe : SafeReached guestProgram L free k1 ⟨addressOfIndex (X.G.sig j).entry, pv.limb 0⟩) :
    ∃ k2 < k1, Post Prog X.G L cert A j (pv.limb 0) ∧ SafeReached guestProgram L free k2 ⟨addressOfIndex
        r, fp⟩ ∧
      f' = (X.G.sig j).id ∧ ca.length = (X.G.sig j).nargs ∧ nr = (X.G.sig j).nret ∧
      ca.map (wd L fp) = frameWords L (pv.limb 0) 2 (X.G.sig j).nargs ∧
      (∀ p ∈ (X.G.sig j).post, 2 ≤ p.1 ∧ p.1 < 2 + (X.G.sig j).nargs + (X.G.sig j).nret) ∧
      storesOk B q 2 ca = true := by
  simp only [callOk, Bool.and_eq_true, beq_iff_eq] at hco
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hname, hna⟩, hnr⟩, hst⟩, henvst⟩, hpre⟩, hmem⟩, hsem⟩, hpost⟩ := hco
  obtain ⟨hgood, -⟩ := calleeAt_some hj
  have hPre : Pre X.G L j (pv.limb 0) :=
    ⟨hgood, W.jt, envStoresOk_sound hB henvst hq hpK, preOk_sound W.hyp.ctx.pows hψ W.mem hB hbnd hpre hst hq,
      memOk_sound hB W.known hmem hst hq, semOk_sound W.sems hB hne hsel hsem fun i hi ↦ by
        obtain ⟨pv', hq', -, v, h1, h2⟩ := storesOk_sound hB hst i hi
        obtain rfl := Option.some.inj (hq'.symm.trans hq)
        rw [wd_of h1, wd_of h2]⟩
  obtain ⟨k2, hk2, hPost, hsafe2⟩ := (W.callees j).call hk1 hPre hret hsafe
  refine ⟨k2, hk2, hPost, hsafe2, hname, hna, hnr, ?_, fun p hp ↦ ?_, hst⟩
  · rw [storesOk_words hB hst hq, hna]
  · have := List.all_eq_true.mp hpost p hp
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
    exact this

theorem walk_dispatch (W : WalkEnv Prog cert A L free fp f X Kb) (v : Core.V) (fs : List FnId)
    (args rets : List Core.V) (ss : List Core.Stmt) (st : CS) (P : List Core.Atom)
    (ih : ∀ st P, WalkGood Prog cert A L free fp f X Kb ss st P) :
    WalkGood Prog cert A L free fp f X Kb (.dispatch v fs args rets :: ss) st P := by
  intro k N hp hne hjn hcn
  obtain ⟨se, t, q, r, base, st', hse, hk, htb, hbd, hle, hsucc, htc, hac, heq⟩ :=
    chkL_dispatch hne
  rw [heq] at hne hjn hcn ⊢
  obtain ⟨k1, hk1, hpse, -, -, -, k₀, hk₀, hr⟩ := endAt_ok hp hse
  obtain ⟨hlt, henv, hextra, rr, hreg, hsafe⟩ := hr
  rw [hk] at hextra hreg
  obtain ⟨pv, hq, hret⟩ := hextra
  obtain ⟨pv', a, hq', hpK, ⟨w, hw, -, rfl⟩, rfl⟩ := hreg
  obtain rfl := Option.some.inj (hq.symm.trans hq')
  obtain ⟨e, he, hce⟩ := boundOk_sound W.hyp.ctx.pows hpse.psi W.mem hpse.book hpse.bnd hbd
  obtain ⟨cv, hcv, -, w', hw', hload⟩ := tableBase_sound hpse.book htb
  obtain rfl := Option.some.inj (hcv.symm.trans hce)
  obtain rfl := Option.some.inj (hw.symm.trans hw')
  obtain ⟨pc, j, hslot, hj, hok⟩ := tableCallsOk_get htc e he
  rw [Nat.zero_add] at hok
  have hadd : addressOfIndex e * addressOfIndex base = addressOfIndex (base + (0 + e)) := by
    rw [Nat.zero_add, addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add, Nat.add_comm]
  rw [limb_ofK0, hadd, W.jt _ _ hslot] at hload
  obtain rfl := Option.some.inj hload
  rw [limb_ofK0] at hsafe
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
  obtain ⟨hco, hpost0⟩ := hok
  obtain ⟨-, hentry⟩ := calleeAt_some hj
  rw [← hentry] at hj hsafe
  obtain ⟨k2, hk2, hPost, hsafe2, hname, hna, hnr, hargs, -, -⟩ :=
    call_ok W hpse.book hpse.psi hpse.bnd hj (fun _ _ h ↦ by simp at h)
      (fun c e' h ↦ by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
        exact wd_of hce) hco hq hpK hret (by omega) hsafe
  have hr2 : SegRun L free fp f X Kb (r - X.entry) k2 := by
    refine segRun_of_safe W.hyp hpse.seg (hpse.exits _ (Or.inl rfl)) (by rw [hsucc]; simp) henv
      (by omega) ?_
    rw [← W.hyp.entry, Nat.add_sub_cancel' hle]
    exact hsafe2
  obtain ⟨sr, hsr, hfw⟩ := afterCall_some hac
  obtain ⟨k3, hk3, hp3, htest, -, -, -⟩ :=
    fwd_ok (test := fun B ↦ loadsOk B q (2 + args.length) (cellsOf X.loc rets))
      (segAt_ok W.hyp hsr hr2 hpse.book hpse.bnd)
  rw [hfw] at hp3 htest
  have hloads : storesOk st'.book q (2 + args.length) (cellsOf X.loc rets) = true := htest rfl
  have hca := cellsOf_length X.loc args
  have hcr := cellsOf_length X.loc rets
  have hna' : args.length = (X.G.sig j).nargs := hca ▸ hna
  have hcall : RL Prog L cert A fs[e] (args.map (val L fp X.loc)) (rets.map (val L fp X.loc)) := by
    rw [hname, map_val, map_val, hargs, storesOk_words hp3.book hloads hq, hcr, hnr, hna']
    exact hPost.rl
  obtain ⟨hl, hP, hreach, hrc⟩ := ih st' P k3 N hp3 hne
    (fun J hJ k4 hk4 h ↦ hjn J hJ k4 (by omega) h)
    (fun x s h ↦ (hcn x s h).mono (by omega))
  exact ⟨⟨⟨e, he, wd_of hce, hcall⟩, hl⟩, hP,
    fun J hJ ↦ (hreach J hJ).imp fun k' h ↦ ⟨by omega, h.2⟩, fun x s h ↦ (hrc x s h).mono (by omega)⟩

theorem frameWords_zero (L : MemoryImage κ) (fp : K) (o : ℕ) : frameWords L fp o 0 = [] := rfl

theorem runAt_words {loc : Trie ℕ} {base : ℕ} {vs : List Core.V} (h : runAt loc base vs = true) :
    vs.map (val L fp loc) = frameWords L fp base vs.length := by
  apply List.ext_getElem (by simp [frameWords])
  intro i h1 h2
  simp only [List.getElem_map, frameWords, List.getElem_range, val]
  rw [runAt_sound h i (by simpa using h1)]

theorem walk_ret (W : WalkEnv Prog cert A L free fp f X Kb) (vs : List Core.V) (ss : List Core.Stmt) (st : CS)
    (P : List Core.Atom) : WalkGood Prog cert A L free fp f X Kb (.ret vs :: ss) st P := by
  intro k N hp hne hjn hcn
  obtain ⟨hr, heq⟩ := chkL_ret hne
  rw [heq]
  unfold retOk at hr
  split at hr
  · rename_i se hse
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hr
    obtain ⟨⟨⟨⟨hkind, hlen⟩, hrun⟩, hpend⟩, hpost⟩ := hr
    obtain ⟨k2, hk2, hpse, -, -, -, k₀, hk₀, hreach⟩ := endAt_ok hp hse
    refine ⟨⟨by rw [runAt_words hrun, hlen], fun hm ↦ ?_, fun p hp' ↦
      boundOk_sound W.hyp.ctx.pows hpse.psi W.mem hpse.book hpse.bnd (hpost p hp')⟩, pendOk_sound W hpse hpend,
      fun J hJ ↦ by simp at hJ, fun _ _ h ↦ by simp at h⟩
    rw [hm] at hkind
    simp only [Bool.cond_false, decide_eq_true_eq] at hkind
    obtain ⟨hlt, -, -, rr, hreg, hsafe⟩ := hreach
    rw [hkind] at hreg
    exact ⟨k2, by omega, rr, hreg, hsafe⟩
  · simp at hr

end Walk

/-! ## A function -/

section Reach

variable {C : Core.CallRel} {rd : Core.Reader} {σ : Core.Val}

mutual
/-- A statement holding leads on to its continuation or to a return. -/
theorem holds_reach : ∀ (s : Core.Stmt) {next : Prop} {kret : List E → Prop},
    Core.Stmt.Holds C rd σ s next kret → next ∨ ∃ rs, kret rs
  | .atom _, _, _, h => Or.inl h.2
  | .ite c z n, _, _, h => by
    by_cases hc : σ c = 0
    · exact holdsList_reach z (h.2.1 hc)
    · exact holdsList_reach n (h.2.2 hc)
  | .match_ x arms, _, _, h => holdsArms_reach x arms 0 h
  | .call .., _, _, h => Or.inl h.2
  | .callIf .., _, _, h => Or.inl h.2.2
  | .dispatch .., _, _, h => Or.inl h.2
  | .ret _, _, _, h => Or.inr ⟨_, h⟩

theorem holdsList_reach : ∀ (ss : List Core.Stmt) {next : Prop} {kret : List E → Prop},
    Core.Stmt.HoldsList C rd σ ss next kret → next ∨ ∃ rs, kret rs
  | [], _, _, h => Or.inl h
  | s :: ss, _, _, h => (holds_reach s h).elim (holdsList_reach ss) Or.inr

theorem holdsArms_reach (x : Core.V) : ∀ (arms : List (List Core.Stmt)) (j : ℕ) {next : Prop}
    {kret : List E → Prop}, Core.Stmt.HoldsArms C rd σ x j arms next kret → next ∨ ∃ rs, kret rs
  | [], _, _, _, h => h.elim
  | a :: as, j, _, _, h => h.elim (fun h ↦ holdsList_reach a h.2) (holdsArms_reach x as (j + 1))
end

end Reach

section Fn

variable {κ : ℕ} {L : MemoryImage κ} {free : Registers K → Vector UInt8 18} {G : Glob} {f : CompiledFunction} {cf : Core.Fn} {C : Cert}
  {cert : FnId → Cert} {A : FnId → K → List E → List E → Prop}
  {Prog : Core.Program}

/-! ### The cells of a window -/

theorem locTrieFrom_get : ∀ (cs : List ℕ) (k : ℕ) (t : Trie ℕ) {v c : ℕ},
    getF (locTrieFrom cs k t) v = some c →
      (∃ m, ∃ h : m < cs.length, v = k + m ∧ cs[m] = c) ∨ getF t v = some c
  | [], _, _, _, _, h => Or.inr h
  | c0 :: cs, k, t, v, c, h => by
    simp only [locTrieFrom, natSeq_eq, Trie.seq_eq] at h
    rcases locTrieFrom_get cs (k + 1) _ h with ⟨m, hm, rfl, hc⟩ | h'
    · exact Or.inl ⟨m + 1, by simpa using hm, by omega, by simpa using hc⟩
    · rw [getF_eq, setF_eq] at h'
      rcases Trie.get_set h' with ⟨rfl, rfl⟩ | h''
      · exact Or.inl ⟨0, by simp, by omega, rfl⟩
      · exact Or.inr (by rwa [getF_eq])

theorem insTrie_get : ∀ (ps : List (ℕ × ℕ × ℕ)) (t : Trie ℕ) {v c : ℕ},
    getF (insTrie ps t) v = some c → (∃ j, (v, c, j) ∈ ps) ∨ getF t v = some c
  | [], _, _, _, h => Or.inr h
  | p :: ps, t, v, c, h => by
    simp only [insTrie, Trie.seq_eq] at h
    rcases insTrie_get ps _ h with ⟨j, hj⟩ | h'
    · exact Or.inl ⟨j, List.mem_cons_of_mem _ hj⟩
    · rw [getF_eq, setF_eq] at h'
      rcases Trie.get_set h' with ⟨rfl, rfl⟩ | h''
      · exact Or.inl ⟨p.2.2, by simp⟩
      · exact Or.inr (by rwa [getF_eq])

theorem locAt_get {i v c : ℕ} (h : getF (C.locAt i) v = some c) :
    (∃ m, ∃ hm : m < (listElementOrDefault C.cells i []).length, v = listElementOrDefault C.los i 0
        + m ∧ (listElementOrDefault C.cells i [])[m] = c) ∨
      ∃ j, (v, c, j) ∈ listElementOrDefault C.ins i [] := by
  unfold Cert.locAt at h
  rw [Trie.seq_eq] at h
  rcases insTrie_get _ _ h with hj | h'
  · exact Or.inr hj
  · rcases locTrieFrom_get _ _ _ h' with hm | h''
    · exact Or.inl hm
    · simp [getF_eq] at h''

/-- The windows' cells are consecutive, up to window `n`. -/
def Cont (C : Cert) (n : ℕ) : Prop :=
  listElementOrDefault C.los 0 0 = 0 ∧ ∀ i < n, listElementOrDefault C.los (i + 1) 0 =
      listElementOrDefault C.los i 0 + (listElementOrDefault C.cells i []).length

theorem nth_of_le {α : Type} : ∀ {l : List α} {n : ℕ} {d : α}, l.length ≤ n → listElementOrDefault l
    n d = d
  | [], _, _, _ => rfl
  | _ :: _, 0, _, h => absurd h (by simp)
  | _ :: as, n + 1, _, h => nth_of_le (l := as) (by simpa using h)

theorem cont_lo {n : ℕ} (h : Cont C n) : ∀ j ≤ n,
    listElementOrDefault C.los j 0 = ((C.cells.take j).map List.length).sum := by
  intro j
  induction j with
  | zero => intro _; simpa using h.1
  | succ j ih =>
    intro hj
    rw [h.2 j (by omega), ih (by omega)]
    rcases Nat.lt_or_ge j C.cells.length with hl | hl
    · rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hl, nth_eq hl]
      simp
    · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega), nth_of_le hl]
      simp

theorem flatten_getD : ∀ (Ls : List (List ℕ)) (j : ℕ) (hl : j < Ls.length) (m : ℕ)
    (hm : m < Ls[j].length), Ls.flatten.getD (((Ls.take j).map List.length).sum + m) 0 = Ls[j][m]
  | _ :: _, 0, _, m, hm => by
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatten_cons,
      List.getD_eq_getElem?_getD, List.getElem_cons_zero] at hm ⊢
    rw [List.getElem?_append_left hm, List.getElem?_eq_getElem hm, Option.getD_some]
  | a :: Ls, j + 1, hl, m, hm => by
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
      List.getElem_cons_succ] at hm ⊢
    have ih := flatten_getD Ls j (by simpa using hl) m hm
    rw [List.getD_eq_getElem?_getD] at ih ⊢
    rw [List.getElem?_append_right (by omega), show a.length + ((Ls.take j).map List.length).sum + m -
      a.length = ((Ls.take j).map List.length).sum + m by omega, ih]

/-- **The cells of a window are the certificate's**: window `j`'s cell `m` is the cell of value
`los[j] + m`. -/
theorem cont_locs {n : ℕ} (h : Cont C n) {j : ℕ} (hj : j ≤ n) {m : ℕ}
    (hm : m < (listElementOrDefault C.cells j []).length) :
    C.locs.getD (listElementOrDefault C.los j 0 + m) 0 = (listElementOrDefault C.cells j
        [])[m] := by
  have hl : j < C.cells.length := by
    by_contra hc
    rw [nth_of_le (by omega)] at hm
    exact absurd hm (Nat.not_lt_zero _)
  have hc : listElementOrDefault C.cells j [] = C.cells[j] := nth_eq hl
  rw [cont_lo h j hj, Cert.locs_eq]
  simp only [hc] at hm ⊢
  exact flatten_getD C.cells j hl m hm

theorem locAt_val {n : ℕ} (hcont : Cont C n) {i : ℕ} (hi : i ≤ n)
    (hins : C.insOk (listElementOrDefault C.ins i []) = true) (hn : C.cuts.length = n) {v : Core.V}
        {c : ℕ}
    (h : getF (C.locAt i) v.idx = some c) : C.locs.getD v.idx 0 = c := by
  rcases locAt_get h with ⟨m, hm, hv, hc⟩ | ⟨j, hj⟩
  · rw [hv, cont_locs hcont hi hm, hc]
  · have := List.all_eq_true.mp hins _ hj
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at this
    obtain ⟨⟨hjn, hlo⟩, hget⟩ := this
    obtain ⟨hm, hget⟩ := List.getElem?_eq_some_iff.mp hget
    rw [show v.idx = listElementOrDefault C.los j 0 + (v.idx - listElementOrDefault C.los j 0)
        by omega,
      cont_locs hcont (hn ▸ hjn) hm, hget]

/-! ### The valuation of a block -/

section Congr

variable {CR : Core.CallRel} {rd : Core.Reader} {σ σ' : Core.Val}

theorem atom_congr {a : Core.Atom} (h : ∀ v ∈ atomVals a, σ v = σ' v) :
    a.Holds rd σ ↔ a.Holds rd σ' := by
  cases a with
  | frameAddr q run =>
    simp only [atomVals, List.mem_cons, forall_eq_or_imp] at h
    simp only [Core.Atom.Holds, h.1]
    refine and_congr_right fun _ ↦ forall_congr' fun k ↦ forall_congr' fun hk ↦ ?_
    rw [h.2 _ (List.getElem_mem hk)]
  | hint => simp [Core.Atom.Holds]
  | keccak ins outs imm flags =>
    simp only [atomVals, List.mem_append] at h
    have hi : ins.map σ = ins.map σ' := List.map_congr_left fun v hv ↦ h v (.inl hv)
    have ho : outs.map σ = outs.map σ' := List.map_congr_left fun v hv ↦ h v (.inr hv)
    simp only [Core.Atom.Holds, hi, ho]
  | _ => simp_all [atomVals, Core.Atom.Holds]

mutual
theorem holds_congr : ∀ (s : Core.Stmt) {next : Prop} {kret : List E → Prop},
    (∀ v ∈ stmtVals s, σ v = σ' v) →
      (Core.Stmt.Holds CR rd σ s next kret ↔ Core.Stmt.Holds CR rd σ' s next kret)
  | .atom a, _, _, h => by
    simp only [Core.Stmt.Holds]
    rw [atom_congr (by simpa [stmtVals] using h)]
  | .ite c z n, _, _, h => by
    simp only [stmtVals, List.mem_cons, List.mem_append, forall_eq_or_imp] at h
    simp only [Core.Stmt.Holds, h.1]
    rw [holdsList_congr z fun v hv ↦ h.2 v (Or.inl hv), holdsList_congr n fun v hv ↦ h.2 v (Or.inr hv)]
  | .match_ x arms, _, _, h => by
    simp only [stmtVals, List.mem_cons, forall_eq_or_imp] at h
    simp only [Core.Stmt.Holds]
    exact holdsArms_congr x arms 0 h.1 h.2
  | .call f args rets, _, _, h => by
    simp only [stmtVals, List.mem_append] at h
    simp only [Core.Stmt.Holds]
    rw [List.map_congr_left fun v hv ↦ h v (Or.inl hv), List.map_congr_left fun v hv ↦ h v (Or.inr hv)]
  | .callIf c f args, _, _, h => by
    simp only [stmtVals, List.mem_cons, forall_eq_or_imp] at h
    simp only [Core.Stmt.Holds, h.1]
    rw [List.map_congr_left h.2]
  | .dispatch x fs args rets, _, _, h => by
    simp only [stmtVals, List.mem_cons, List.mem_append, forall_eq_or_imp] at h
    simp only [Core.Stmt.Holds, h.1]
    rw [List.map_congr_left fun v hv ↦ h.2 v (Or.inl hv),
      List.map_congr_left fun v hv ↦ h.2 v (Or.inr hv)]
  | .ret vs, _, _, h => by
    simp only [Core.Stmt.Holds]
    rw [List.map_congr_left fun v hv ↦ h v (by simpa [stmtVals] using hv)]

theorem holdsList_congr : ∀ (ss : List Core.Stmt) {next : Prop} {kret : List E → Prop},
    (∀ v ∈ stmtsVals ss, σ v = σ' v) →
      (Core.Stmt.HoldsList CR rd σ ss next kret ↔ Core.Stmt.HoldsList CR rd σ' ss next kret)
  | [], _, _, _ => Iff.rfl
  | s :: ss, _, _, h => by
    simp only [stmtsVals, List.mem_append] at h
    simp only [Core.Stmt.HoldsList]
    rw [holdsList_congr ss fun v hv ↦ h v (Or.inr hv)]
    exact holds_congr s fun v hv ↦ h v (Or.inl hv)

theorem holdsArms_congr (x : Core.V) : ∀ (arms : List (List Core.Stmt)) (j : ℕ) {next : Prop}
    {kret : List E → Prop}, σ x = σ' x → (∀ v ∈ armsVals arms, σ v = σ' v) →
      (Core.Stmt.HoldsArms CR rd σ x j arms next kret ↔ Core.Stmt.HoldsArms CR rd σ' x j arms next kret)
  | [], _, _, _, _, _ => Iff.rfl
  | a :: as, j, _, _, hx, h => by
    simp only [armsVals, List.mem_append] at h
    simp only [Core.Stmt.HoldsArms, hx]
    rw [holdsList_congr a fun v hv ↦ h v (Or.inl hv), holdsArms_congr x as (j + 1) hx fun v hv ↦ h v (Or.inr hv)]
end

end Congr

end Fn

end
end LeanVM.Guest.Check
