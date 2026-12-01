module

public import X86.Pilot.ConstraintsProveBindDefs

/-!
# `constraints::prove`: a table's weight written

What the rounds keep through writes inside table `t`'s weight (bytes 56 to 72 of its 72): table `t` with the new
weight, every other table, the owned blocks and the frame kept (`inRounds_tw`).
-/

namespace X86.Pilot.ConstraintsProveKit

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts
open X86.Pilot.StackOpenDefs (PsBytes at')

@[expose] public section

/-- **A table through writes to its weight**: its words below 56 and its state's kept, the weight given. -/
theorem TabAt.wt {d0 d d' : DataMem} {p a : BitVec 64} {t : Tab} {rows : Nat} {w : V} (h : TabAt d0 d p a t rows)
    (h8 : 8 < rows → 8 ∣ rows) (hw : ∀ o, o + 8 ≤ 56 → word d' (at' p o) = word d (at' p o))
    (hs : word d p ≠ BitVec.allOnes 64 → lenAt d p ≤ capAt d p → ∀ o, o + 16 ≤ 128 * lenAt d p →
      word128 d' (at' (ptrAt d p) o) = word128 d (at' (ptrAt d p) o))
    (hv : word128 d' (at' p 56) = w) : TabAt d0 d' p a { t with weight := w } rows := by
  have w0 : word d' p = word d p := by
    have := hw 0 (by decide)
    rwa [at', add_ofNat_zero] at this
  have hp : ptrAt d' p = ptrAt d p := hw 8 (by decide)
  have hl : lenAt d' p = lenAt d p := congrArg BitVec.toNat (hw 16 (by decide))
  have hc : capAt d' p = capAt d p := congrArg BitVec.toNat w0
  refine ⟨h.air, (hw 24 (by decide)).trans h.form, ⟨(hw 32 (by decide)).trans h.cols.1,
    (hw 40 (by decide)).trans h.cols.2⟩, (hw 48 (by decide)).trans h.tau, hv, ?_⟩
  dsimp only
  have hst := h.state
  revert hst
  rcases t.state with _ | st <;> intro hst
  · exact w0.trans hst
  · obtain ⟨n1, n2, na, n3⟩ := hst
    refine ⟨by rw [w0]; exact n1, by rw [hl, hc]; exact n2, by rw [hp]; exact na, ?_⟩
    rw [hp, hl]
    exact StateAt.keep n3 h8 (hs n1 n2)

/-- The owned blocks' list, with the protected frame words and the tables' words 0 and 8 kept. -/
theorem blks_tw {m : MachineData} {d d' : DataMem} {tp : BitVec 64} (hfw : FrameKept m d d')
    (hw : ∀ i < nA m, word d' (tabA tp i) = word d (tabA tp i) ∧
      word d' (tabA tp i + BitVec.ofNat 64 8) = word d (tabA tp i + BitVec.ofNat 64 8)) :
    blks m d' tp = blks m d tp := by
  have hv : ∀ o, (∃ r ∈ protR, r.1 ≤ o ∧ o + 16 ≤ r.2) → blkR d' (fa m o) 16 = blkR d (fa m o) 16 := by
    intro o ho
    obtain ⟨r, hr, a, b⟩ := ho
    have hc : capAt d' (fa m o) = capAt d (fa m o) := congrArg BitVec.toNat (hfw o ⟨r, hr, a, by omega⟩)
    have hp : ptrAt d' (fa m o) = ptrAt d (fa m o) := by
      unfold ptrAt
      rw [fa_add]
      exact hfw _ ⟨r, hr, by omega, by omega⟩
    unfold blkR blkAt
    rw [hc, hp]
  have hs : stBlks d' tp (nA m) = stBlks d tp (nA m) := by
    unfold stBlks stBlksIn
    refine filterMap_congr' fun i hi => ?_
    have hi : i < nA m := by have := List.mem_range'_1.mp hi; omega
    have hb : blkR d' (tabA tp i) 128 = blkR d (tabA tp i) 128 := by
      unfold blkR blkAt capAt ptrAt
      rw [(hw i hi).1, (hw i hi).2]
    rw [(hw i hi).1, hb]
  unfold blks
  rw [hv 472 (by decide), hv 584 (by decide), hs]

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **What the rounds keep, through writes inside table `t`'s weight**, the new weight given. -/
theorem inRounds_tw (hpre : Pre K Kc D m) {d d' : DataMem} {tp : BitVec 64} {ts : List Tab} {kj rows : Nat → Nat}
    {eqr chi : List V} (hR : InRounds K m tp d ts kj rows eqr chi) (h8 : ∀ i, 8 < rows i → 8 ∣ rows i) {t : Nat}
    (ht : t < nA m) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → (tabA tp t).toNat + 56 ≤ q.toNat ∧ q.toNat < (tabA tp t).toNat + 72) (hk : Kept d d') {w : V}
    (hv : word128 d' (at' (tabA tp t) 56) = w) :
    InRounds K m tp d' (ts.set t { ts.getD t tab0 with weight := w }) kj rows eqr chi := by
  have hT : (tp, 72 * nA m) ∈ blks m d tp := by simp [blks]
  have htn := (hR.hp.map _ hT).2
  unfold NoWrap at htn
  have eT : ∀ i, i < nA m → (tabA tp i).toNat = tp.toNat + 72 * i := fun i hi =>
    toNat_add_ofNat _ _ (by simp only at htn; omega)
  have hX' : ∀ q, X q → InRange (tp, 72 * nA m).1 (tp, 72 * nA m).2 q := fun q hq => by
    have := hX q hq
    rw [eT t ht] at this
    rw [inRange_iff htn]
    simp only
    have : 72 * t + 72 ≤ 72 * nA m := by omega
    omega
  have hfw : ∀ o, o + 8 ≤ 800 → word d' (fa m o) = word d (fa m o) := fun o ho => fw_blk hpre hR.hp hT hf hX' ho
  have hs : List.Pairwise (fun a b => a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2)
      ((tp, 72 * nA m) :: blkR d (fa m 472) 16 :: blkR d (fa m 584) 16 :: (stBlks d tp (nA m) ++ wrL K m)) :=
    hR.hp.sep
  obtain ⟨hT1, -⟩ := List.pairwise_cons.mp hs
  have hE : KeepB d d' (blkR d (fa m 472) 16) :=
    keepB_apart hf hX' htn (hR.hp.map _ (by simp [blks])).2 fun a b => (hT1 _ (by simp) b a).symm
  have hC : KeepB d d' (blkR d (fa m 584) 16) :=
    keepB_apart hf hX' htn (hR.hp.map _ (by simp [blks])).2 fun a b => (hT1 _ (by simp) b a).symm
  have hS : ∀ r ∈ stBlks d tp (nA m), KeepB d d' r := fun r hr =>
    keepB_apart hf hX' htn (hR.hp.map _ (List.mem_append_right _ hr)).2 fun a b =>
      (hT1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr))) b a).symm
  have hlv : ∀ q, live d' q = live d q := live_eq hf fun i hi hx => by
    have hq := hX' _ hx
    have bn := AllocModel.base_nw
    have hA := hT1 (base, size)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [wrL]))))
    unfold NoWrap at bn
    have h1 : (tp, 72 * nA m).2 ≠ 0 := by intro h0; unfold InRange at hq; omega
    have hA := hA h1 (by show size ≠ 0; omega)
    unfold Apart at hA
    rw [inRange_iff htn, toNat_add_ofNat _ _ (by omega)] at hq
    simp only at hA hq
    omega
  have hFK : FrameKept m d d' := fun o ho => hfw o (by obtain ⟨r, hr, -, b⟩ := ho; have := protR_le r hr; omega)
  -- A table's word kept unless it is table `t`'s weight.
  have hwd : ∀ i < nA m, ∀ o, o + 8 ≤ 72 → (i ≠ t ∨ o + 8 ≤ 56) →
      word d' (at' (tabA tp i) o) = word d (at' (tabA tp i) o) := fun i hi o ho hio =>
    word_congr fun c hc => hf _ fun hx => by
      have hq := hX _ hx
      rw [eT t ht, at', BitVec.add_assoc, ← BitVec.ofNat_add,
        toNat_add_ofNat _ _ (by rw [eT i hi]; simp only at htn; omega), eT i hi] at hq
      have : 72 * i + 72 ≤ 72 * nA m := by omega
      rcases hio with h1 | h1
      · rcases Nat.lt_or_gt_of_ne h1 with h2 | h2
        · have : 72 * i + 72 ≤ 72 * t := by omega
          omega
        · have : 72 * t + 72 ≤ 72 * i := by omega
          omega
      · omega
  have hw08 : ∀ i < nA m, word d' (tabA tp i) = word d (tabA tp i) ∧
      word d' (tabA tp i + BitVec.ofNat 64 8) = word d (tabA tp i + BitVec.ofNat 64 8) := fun i hi => by
    have h0 := hwd i hi 0 (by decide) (.inr (by decide))
    rw [at', add_ofNat_zero] at h0
    exact ⟨h0, hwd i hi 8 (by decide) (.inr (by decide))⟩
  have hst : ∀ i < nA m, word d (tabA tp i) ≠ BitVec.allOnes 64 → lenAt d (tabA tp i) ≤ capAt d (tabA tp i) →
      ∀ o, o + 16 ≤ 128 * lenAt d (tabA tp i) →
      word128 d' (at' (ptrAt d (tabA tp i)) o) = word128 d (at' (ptrAt d (tabA tp i)) o) := by
    intro i hi hne hle o ho
    have hmem := mem_stBlks (d := d) (tp := tp) hi hne
    have hc0 : capAt d (tabA tp i) ≠ 0 := by omega
    have hb : (blkR d (tabA tp i) 128).2 = capAt d (tabA tp i) * 128 := by
      simp only [blkR, blkAt, hc0, ↓reduceIte]
    exact keepB_word128 (hR.hp.map _ (List.mem_append_right _ hmem)).2 (hS _ hmem) (by rw [hb]; omega)
  have hlen : ts.length = nA m := hR.tabs.len
  have hget : ∀ i, (ts.set t { ts.getD t tab0 with weight := w }).getD i tab0 =
      if i = t then { ts.getD t tab0 with weight := w } else ts.getD i tab0 := by
    intro i
    by_cases hi : i = t
    · subst hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self (show i < ts.length by omega), Option.getD_some,
        ↓reduceIte]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi), hi, ↓reduceIte]
  refine ⟨ConstraintsProveInit.ws_blk hpre hR.hp hT hR.ws (by simp [wsS]) hf hX',
    ⟨by rw [List.length_set, hlen], fun i hi => ?_, fun i hi => ?_⟩, ?_,
    vec_keep hR.hp hk hFK hlv (o := 472) (by decide) (by simp [blks]) hE hR.eqV,
    vec_keep hR.hp hk hFK hlv (o := 584) (by decide) (by simp [blks]) hC hR.chiV, hR.chiL⟩
  · rw [hget i]
    by_cases hit : i = t
    · subst hit
      simp only [↓reduceIte]
      exact TabAt.wt (hR.tabs.tab i hi) (h8 _) (fun o ho => hwd i hi o (by omega) (.inr ho)) (hst i hi) hv
    · simp only [hit, ↓reduceIte]
      exact TabAt.keep (hR.tabs.tab i hi) (h8 _) (fun o ho => hwd i hi o ho (.inl hit)) (hst i hi)
  · rw [hget i]
    by_cases hit : i = t
    · subst hit
      simp only [↓reduceIte]
      exact hR.tabs.joined i hi
    · simp only [hit, ↓reduceIte]
      exact hR.tabs.joined i hi
  · rw [blks_tw hFK hw08]
    exact heap_blk hR.hp hT hf hX' hk

end

end

end X86.Pilot.ConstraintsProveKit
