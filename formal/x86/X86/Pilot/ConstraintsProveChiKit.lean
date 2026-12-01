module

public import X86.Pilot.ConstraintsProveShrinkKit

/-!
# `constraints::prove`: `chi[m] = r`'s kit

A list's entry set (`set_step`), the airs nonempty in a round (`nA_pos`), and what the rounds keep through writes
inside `chi`'s block (`inRounds_chiw`), its new elements given.
-/

namespace X86.Pilot.ConstraintsProveKit

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts
open X86.Pilot.StackOpenDefs (PsBytes at')
open X86.Pilot.LeafBalanceEqTab (getD_map_range)

@[expose] public section

/-- **An entry set**: values `g` agreeing with `f` off `i`, `v` at `i`, give `l.set i v`. -/
theorem set_step {l : List V} {i : Nat} {f g : Nat → V} {v : V} (hf : (List.range l.length).map f = l)
    (hg : ∀ x < l.length, x ≠ i → g x = f x) (hgi : g i = v) : (List.range l.length).map g = l.set i v := by
  refine eq_getD (by rw [List.length_map, List.length_range, List.length_set]) fun x hx => ?_
  rw [List.length_map, List.length_range] at hx
  rw [getD_map_range hx]
  have hfx : f x = l.getD x 0 := by
    have := getD_map_range (f := f) hx
    rw [hf] at this
    exact this.symm
  by_cases hxi : x = i
  · subst hxi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hx, Option.getD_some]
    exact hgi
  · rw [hg x hx hxi, hfx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hxi)]

/-- A round has airs. -/
theorem nA_pos {m : MachineData} {j : Nat} (h : j < nOf m) : 0 < nA m := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have e : airsOf m = [] := by simp [airsOf, h0]
  simp [nOf, e, maxTau] at h

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **What the rounds keep, through writes inside `chi`'s block**, its new vector given. -/
theorem inRounds_chiw (hpre : Pre K Kc D m) {d d' : DataMem} {tp : BitVec 64} {ts : List Tab} {kj rows : Nat → Nat}
    {eqr chi chi' : List V} (hR : InRounds K m tp d ts kj rows eqr chi) (h8 : ∀ i, 8 < rows i → 8 ∣ rows i)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (blkR d (fa m 584) 16).1 (blkR d (fa m 584) 16).2 q) (hk : Kept d d')
    (hv : vecV d' (fa m 584) = chi') (hl : chi'.length = nOf m) :
    InRounds K m tp d' ts kj rows eqr chi' := by
  have hC : blkR d (fa m 584) 16 ∈ blks m d tp := by simp [blks]
  have hfw : ∀ o, o + 8 ≤ 800 → word d' (fa m o) = word d (fa m o) := fun o ho => fw_blk hpre hR.hp hC hf hX ho
  have hs : List.Pairwise (fun a b => a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2)
      ((tp, 72 * nA m) :: blkR d (fa m 472) 16 :: blkR d (fa m 584) 16 :: (stBlks d tp (nA m) ++ wrL K m)) :=
    hR.hp.sep
  obtain ⟨hT1, hs1⟩ := List.pairwise_cons.mp hs
  obtain ⟨hE1, hs2⟩ := List.pairwise_cons.mp hs1
  obtain ⟨hC1, -⟩ := List.pairwise_cons.mp hs2
  have nC := (hR.hp.map _ hC).2
  have hT : KeepB d d' (tp, 72 * nA m) :=
    keepB_apart hf hX nC (hR.hp.map _ (by simp [blks])).2 fun a b => hT1 _ (by simp) a b
  have hE : KeepB d d' (blkR d (fa m 472) 16) :=
    keepB_apart hf hX nC (hR.hp.map _ (by simp [blks])).2 fun a b => hE1 _ (by simp) a b
  have hS : ∀ r ∈ stBlks d tp (nA m), KeepB d d' r := fun r hr =>
    keepB_apart hf hX nC (hR.hp.map _ (List.mem_append_right _ hr)).2 fun a b =>
      (hC1 _ (List.mem_append_left _ hr) b a).symm
  have hlv : ∀ q, live d' q = live d q := live_eq hf fun i hi hx => by
    have hq := hX _ hx
    have bn := AllocModel.base_nw
    have hA := hC1 (base, size) (List.mem_append_right _ (by simp [wrL]))
    unfold NoWrap at nC bn
    have h1 : (blkR d (fa m 584) 16).2 ≠ 0 := by intro h0; unfold InRange at hq; omega
    have hA := hA h1 (by show size ≠ 0; omega)
    unfold Apart at hA
    rw [inRange_iff nC, toNat_add_ofNat _ _ (by omega)] at hq
    simp only at hA
    omega
  have hFK : FrameKept m d d' := fun o ho => hfw o (by obtain ⟨r, hr, -, b⟩ := ho; have := protR_le r hr; omega)
  have hp : ptrAt d' (fa m 584) = ptrAt d (fa m 584) := by unfold ptrAt; rw [fa_add]; exact hfw 592 (by decide)
  have hl' : lenAt d' (fa m 584) = lenAt d (fa m 584) := by unfold lenAt; rw [fa_add, hfw 600 (by decide)]
  refine ⟨ConstraintsProveInit.ws_blk hpre hR.hp hC hR.ws (by simp [wsS]) hf hX,
    TabsAt.keep hR.tabs hR.hp hT hS h8, ?_,
    vec_keep hR.hp hk hFK hlv (o := 472) (by decide) (by simp [blks]) hE hR.eqV,
    ⟨hR.chiV.1.keep (hfw 584 (by decide)) hp hl' hlv hk, hv⟩, hl⟩
  rw [blks_keep hR.hp hT hFK]
  exact heap_blk hR.hp hC hf hX hk

end

end

end X86.Pilot.ConstraintsProveKit
