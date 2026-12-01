module

public import X86.Pilot.ConstraintsProveKit3
public import X86.Pilot.ConstraintsProveInit
public import X86.Pilot.LeafBalanceEqTab

/-!
# `constraints::prove`: `shrink_eq_high`'s kit

A row of `shrink_eq_high` in the model (`shrink_step`: row `i` of the mix `shrink(t)[..i] ++ t[i..]` becomes
`t[i] + t[i + half]`), and what the rounds keep through writes inside the `eq` table's block (`inRounds_eqw`), its
vector given.
-/

namespace X86.Pilot.ConstraintsProveKit

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts
open X86.Pilot.StackOpenDefs (PsBytes at')
open X86.Pilot.LeafBalanceEqTab (getD_map_range)

@[expose] public section

theorem shrink_len (t : List V) : (shrink t).length = t.length / 2 := by
  simp only [shrink, List.length_map, List.length_range]

theorem shrink_getD (t : List V) {x : Nat} (hx : x < t.length / 2) :
    (shrink t).getD x 0 = t.getD x 0 ^^^ t.getD (x + t.length / 2) 0 := by
  unfold shrink
  exact getD_map_range hx

theorem mix_getD (a b : List V) {i x : Nat} (hi : i ≤ a.length) :
    (a.take i ++ b.drop i).getD x 0 = if x < i then a.getD x 0 else b.getD x 0 := by
  have hl : (a.take i).length = i := by rw [List.length_take]; omega
  simp only [List.getD_eq_getElem?_getD]
  by_cases hx : x < i
  · rw [List.getElem?_append_left (by omega), List.getElem?_take]
    simp only [hx, ↓reduceIte]
  · rw [List.getElem?_append_right (by omega), List.getElem?_drop, hl]
    simp only [hx, ↓reduceIte]
    rw [show i + (x - i) = x by omega]

theorem eq_getD {l l' : List V} (hl : l.length = l'.length) (h : ∀ x < l.length, l.getD x 0 = l'.getD x 0) :
    l = l' := by
  refine List.ext_getElem? fun x => ?_
  by_cases hx : x < l.length
  · have := h x hx
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem (hl ▸ hx),
      Option.getD_some] at this ⊢
    rw [this]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem mix_len (t : List V) {i : Nat} (hi : i ≤ t.length / 2) :
    ((shrink t).take i ++ t.drop i).length = t.length := by
  rw [List.length_append, List.length_take, List.length_drop, shrink_len]
  omega

/-- **A row of `shrink_eq_high`**: the values `f` of the mix at `i`, row `i` replaced by `f i + f (i + half)`, are the
mix at `i + 1`. -/
theorem shrink_step {t : List V} {i : Nat} (hi : i < t.length / 2) {f g : Nat → V}
    (hf : (List.range t.length).map f = (shrink t).take i ++ t.drop i) (hg : ∀ x < t.length, x ≠ i → g x = f x)
    (hgi : g i = f i ^^^ f (i + t.length / 2)) :
    (List.range t.length).map g = (shrink t).take (i + 1) ++ t.drop (i + 1) := by
  have hs := shrink_len t
  have hfx : ∀ x < t.length, f x = if x < i then (shrink t).getD x 0 else t.getD x 0 := fun x hx => by
    rw [← mix_getD _ _ (by omega), ← hf, getD_map_range hx]
  refine eq_getD (by rw [List.length_map, List.length_range, mix_len t (by omega)]) fun x hx => ?_
  rw [List.length_map, List.length_range] at hx
  rw [getD_map_range hx, mix_getD _ _ (by omega)]
  by_cases hxi : x = i
  · subst hxi
    rw [hgi, hfx x hx, hfx (x + t.length / 2) (by omega), shrink_getD t hi]
    simp only [Nat.lt_irrefl, show ¬x + t.length / 2 < x by omega, show x < x + 1 by omega, ↓reduceIte]
  · rw [hg x hx hxi, hfx x hx]
    by_cases h1 : x < i
    · simp only [h1, show x < i + 1 by omega, ↓reduceIte]
    · simp only [h1, show ¬x < i + 1 by omega, ↓reduceIte]

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- A frame word, kept through writes inside an owned block. -/
theorem fw_blk (hpre : Pre K Kc D m) {d d' : DataMem} {bs : List (BitVec 64 × Nat)} (hH : Heap K m d bs)
    {r : BitVec 64 × Nat} (hr : r ∈ bs) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange r.1 r.2 q) {o : Nat} (ho : o + 8 ≤ 800) : word d' (fa m o) = word d (fa m o) :=
  ConstraintsProveInit.ws_blk hpre hH hr (ws := [(o, word d (fa m o))])
    (fun p hp => by rw [List.mem_singleton] at hp; subst hp; rfl) (by simp; omega) hf hX (o, word d (fa m o))
    (List.mem_singleton_self _)

/-- **What the rounds keep, through writes inside the `eq` table's block**, its new vector given. -/
theorem inRounds_eqw (hpre : Pre K Kc D m) {d d' : DataMem} {tp : BitVec 64} {ts : List Tab} {kj rows : Nat → Nat}
    {eqr eqr' chi : List V} (hR : InRounds K m tp d ts kj rows eqr chi) (h8 : ∀ i, 8 < rows i → 8 ∣ rows i)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (blkR d (fa m 472) 16).1 (blkR d (fa m 472) 16).2 q) (hk : Kept d d')
    (hv : vecV d' (fa m 472) = eqr') : InRounds K m tp d' ts kj rows eqr' chi := by
  have hE : blkR d (fa m 472) 16 ∈ blks m d tp := by simp [blks]
  have hfw : ∀ o, o + 8 ≤ 800 → word d' (fa m o) = word d (fa m o) := fun o ho => fw_blk hpre hR.hp hE hf hX ho
  have hs : List.Pairwise (fun a b => a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2)
      ((tp, 72 * nA m) :: blkR d (fa m 472) 16 :: blkR d (fa m 584) 16 :: (stBlks d tp (nA m) ++ wrL K m)) :=
    hR.hp.sep
  obtain ⟨hT1, hs1⟩ := List.pairwise_cons.mp hs
  obtain ⟨hE1, -⟩ := List.pairwise_cons.mp hs1
  have nE := (hR.hp.map _ hE).2
  have hT : KeepB d d' (tp, 72 * nA m) :=
    keepB_apart hf hX nE (hR.hp.map _ (by simp [blks])).2 fun a b => hT1 _ (by simp) a b
  have hC : KeepB d d' (blkR d (fa m 584) 16) :=
    keepB_apart hf hX nE (hR.hp.map _ (by simp [blks])).2 fun a b => (hE1 _ (by simp) b a).symm
  have hS : ∀ r ∈ stBlks d tp (nA m), KeepB d d' r := fun r hr =>
    keepB_apart hf hX nE (hR.hp.map _ (List.mem_append_right _ hr)).2 fun a b =>
      (hE1 _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr)) b a).symm
  have hlv : ∀ q, live d' q = live d q := live_eq hf fun i hi hx => by
    have hq := hX _ hx
    have bn := AllocModel.base_nw
    have hA := hE1 (base, size) (List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [wrL])))
    unfold NoWrap at nE bn
    have h1 : (blkR d (fa m 472) 16).2 ≠ 0 := by intro h0; unfold InRange at hq; omega
    have hA := hA h1 (by show size ≠ 0; omega)
    unfold Apart at hA
    rw [inRange_iff nE, toNat_add_ofNat _ _ (by omega)] at hq
    simp only at hA
    omega
  have hp : ptrAt d' (fa m 472) = ptrAt d (fa m 472) := by unfold ptrAt; rw [fa_add]; exact hfw 480 (by decide)
  have hl : lenAt d' (fa m 472) = lenAt d (fa m 472) := by unfold lenAt; rw [fa_add, hfw 488 (by decide)]
  exact inRounds_core hR h8 hk (fun o ho => hfw o (by obtain ⟨r, hr, -, b⟩ := ho; have := protR_le r hr; omega))
    hT hS hC hlv (heap_blk hR.hp hE hf hX hk) ⟨hR.eqV.1.keep (hfw 472 (by decide)) hp hl hlv hk, hv⟩

end

end

end X86.Pilot.ConstraintsProveKit
