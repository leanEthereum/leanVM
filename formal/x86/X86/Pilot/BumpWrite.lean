module

public import X86.Pilot.BumpAtEff

/-!
# `Mem::bump_access_counts`: the `Mem` through a count's write

`count_write`: a change of cell `c`'s count (bytes 16 to 20), of the header's `counts` (bytes 136 to 140) and of bytes
missing the header, the `Mem`'s blocks and the registry is `setCell` and `counts` on the decoded `Mem`, keeps the
invariant and the blocks, and is an effect. `inv_agree'` and `blocks_eq'`: `Put`'s, the header agreeing below
`counts`.
-/

namespace X86.Pilot.Bump

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsKeep
  X86.Pilot.ExecScalarsMemCall X86.Pilot.PutStore X86.Pilot.Put

@[expose] public section

theorem inRange_both {a b x : BitVec 64} {n n' : Nat} (h : Apart a n b n') (ha : NoWrap a n) (hb : NoWrap b n')
    (hx : InRange a n x) (hx' : InRange b n' x) : False := by
  obtain ⟨hk, he⟩ := inRange_eq hx
  rw [← he] at hx'
  exact not_inRange_of_apart h ha hb hk hx'

/-- The blocks through a change keeping the header below `counts` and the array. -/
theorem blocks_eq' {d0 d1 : DataMem} {M : BitVec 64} (hh : Agree d0 d1 M 136)
    (ha : Agree d0 d1 (ptrAt d0 M) (24 * lenAt d0 M)) : memBlocks d1 M = memBlocks d0 M := by
  have hl : lenAt d1 M = lenAt d0 M := by unfold lenAt; rw [Agree.atR hh (o := 16) (by decide)]
  have hp : ptrAt d1 M = ptrAt d0 M := Agree.atR hh (o := 8) (by decide)
  have hpp : ∀ j < lenAt d0 M, pptr d1 M j = pptr d0 M j := fun j hj => by
    unfold pptr
    rw [hp]
    exact Agree.atR ha (o := 24 * j + 8) (by omega)
  have hA : (List.range (lenAt d1 M)).map (fun j => (pptr d1 M j, 1572864)) =
      (List.range (lenAt d0 M)).map (fun j => (pptr d0 M j, 1572864)) := by
    rw [hl]
    exact List.map_congr_left fun j hj => by rw [hpp j (List.mem_range.mp hj)]
  have eP : GPowX.mP d1 (at' M 24) = GPowX.mP d0 (at' M 24) := by
    unfold GPowX.mP; exact Agree.atR (Agree.sub hh (o := 24) (k := 32) (by decide)) (o := 8) (by decide)
  have eN : GPowX.mN d1 (at' M 24) = GPowX.mN d0 (at' M 24) := by
    unfold GPowX.mN; rw [Agree.atR (Agree.sub hh (o := 24) (k := 32) (by decide)) (o := 16) (by decide)]
  unfold memBlocks
  rw [hA, eP, eN, vblk_eq (agree_mono hh (by decide)),
    vblk_eq (Agree.sub hh (o := 56) (k := 24) (by decide)), vblk_eq (Agree.sub hh (o := 80) (k := 24) (by decide)),
    vblk_eq (Agree.sub hh (o := 104) (k := 24) (by decide))]

variable [AllocModel] {d d' : DataMem} {M : BitVec 64}

/-- **The invariant through a change** keeping the header below `counts`, the array, the links' table, the registry
and data memory: the blocks the same. -/
theorem inv_agree' (hi : MemInv d M) (hh : Agree d d' M 136) (ha : Agree d d' (ptrAt d M) (24 * lenAt d M))
    (ht : Agree d d' (GPowX.mP d (at' M 24)) (24 * GPowX.mN d (at' M 24))) (hl : ∀ q, live d' q = live d q)
    (hk : Kept d d') : MemInv d' M ∧ memBlocks d' M = memBlocks d M := by
  have eB := blocks_eq' hh ha
  have h24 : Agree d d' (at' M 24) 32 := Agree.sub hh (by decide)
  have hf : SameOutside d d' fun q => ¬(InRange (at' M 24) 32 q ∨
      InRange (GPowX.mP d (at' M 24)) (24 * GPowX.mN d (at' M 24)) q) := fun q hq => by
    rcases Classical.not_not.mp hq with h | h
    · obtain ⟨hk', he⟩ := inRange_eq h; rw [← he]; exact h24 _ hk'
    · obtain ⟨hk', he⟩ := inRange_eq h; rw [← he]; exact ht _ hk'
  obtain ⟨hlk, hlIs, -⟩ := hi.links.keep hf (fun q hq => ⟨fun h => hq (.inl h), fun _ h => hq (.inr h)⟩)
    fun _ => hl _
  have eN : GPowX.mN d' (at' M 24) = GPowX.mN d (at' M 24) := hlIs.1
  have eL : GPowX.mL d' (at' M 24) = GPowX.mL d (at' M 24) := hlIs.2.1
  have hu : usedAt d' M = usedAt d M := by unfold usedAt; rw [Agree.atR hh (o := 128) (by decide)]
  have hlen : lenAt d' M = lenAt d M := by unfold lenAt; rw [Agree.atR hh (o := 16) (by decide)]
  refine ⟨⟨(pages_agree hi.pages (agree_mono hh (by decide)) ha hl hk).1,
    by unfold UsedOk; rw [hu, hlen]; exact hi.used,
    hlk, vecAt_keep hi.chains (Agree.sub hh (o := 56) (k := 24) (by decide)) hl hk,
    vecAt_keep hi.edges (Agree.sub hh (o := 80) (k := 24) (by decide)) hl hk,
    vecAt_keep hi.unread (Agree.sub hh (o := 104) (k := 24) (by decide)) hl hk, by rw [eB]; exact hi.apart,
    fun b hb h0 => by rw [eB] at hb; exact ⟨(hi.own b hb h0).1.of_kept hk, (hi.own b hb h0).2⟩,
    by rw [eN, eL]; exact hi.half, by rw [eB]; exact hi.gh⟩, eB⟩

/-- **A count's write**: see the module doc. -/
theorem count_write (hi : MemInv d M) (hhd : HdrApart d M) (hMn : NoWrap M 144) (hMG : Apart M 144 base size)
    {c : Nat} (hc : c / 65536 < lenAt d M) {Z : BitVec 64 → Prop}
    (hf : SameOutside d d' fun q => InRange (cellAddr d M c + BitVec.ofNat 64 16) 4 q ∨
      InRange (M + BitVec.ofNat 64 136) 4 q ∨ Z q)
    (hZ : ∀ q, Z q → ¬Near d M q) (hk : Kept d d') {v w : Nat}
    (w16 : ExecScalarsDec.u32 d' (cellAddr d M c + BitVec.ofNat 64 16) = v)
    (w136 : ExecScalarsDec.u32 d' (M + BitVec.ofNat 64 136) = w) {X : BitVec 64 → Prop} (hZX : ∀ q, Z q → X q) :
    MemInv d' M ∧ HdrApart d' M ∧ memBlocks d' M = memBlocks d M ∧
      memOf d' M = { (memOf d M).setCell c { (memOf d M).cell c with count := v } with counts := w } ∧
      Eff d d' M X := by
  have hr : c % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have hP := hi.pages.own (c / 65536) hc
  have hPn : NoWrap (pptr d M (c / 65536)) 1572864 := hP.2.2.2.1
  have hPM : Apart (pptr d M (c / 65536)) 1572864 M 144 := hP.2.2.2.2.2.1
  have hCn : NoWrap (cellAddr d M c) 24 := by
    have := hPn; unfold NoWrap at this ⊢; unfold cellAddr
    rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega
  have hsub : ∀ {k q}, k ≤ 24 → InRange (cellAddr d M c) k q → InRange (pptr d M (c / 65536)) 1572864 q :=
    fun hk' h => cell_sub hPn (o := 24 * (c % 65536)) (by omega) rfl hk' h
  have h16 : ∀ {q}, InRange (cellAddr d M c + BitVec.ofNat 64 16) 4 q → InRange (cellAddr d M c) 24 q :=
    fun h => h.widen (by decide) hCn (by decide)
  have h136 : ∀ {q}, InRange (M + BitVec.ofNat 64 136) 4 q → InRange M 144 q :=
    fun h => h.widen (by decide) hMn (by decide)
  -- a byte apart from the cell's page, near the `Mem` and outside `counts` is kept
  have agB : ∀ {r : BitVec 64} {n : Nat}, NoWrap r n → Apart (pptr d M (c / 65536)) 1572864 r n →
      (∀ i < n, Near d M (r + BitVec.ofNat 64 i)) →
      (∀ i < n, ¬InRange (M + BitVec.ofNat 64 136) 4 (r + BitVec.ofNat 64 i)) → Agree d d' r n :=
    fun hrn hA hN hC i hi' => hf _ fun h => h.elim
      (fun h1 => not_inRange_of_apart (apart_symm hA) hrn hPn hi' (hsub (by decide) (h16 h1)))
      fun h2 => h2.elim (fun h3 => hC i hi' h3) fun h4 => hZ _ h4 (hN i hi')
  have blkB : ∀ b ∈ memBlocks d M, (b.2 ≠ 0 → Apart (pptr d M (c / 65536)) 1572864 b.1 b.2) →
      Agree d d' b.1 b.2 :=
    fun b hb hA i hi' => agB (hi.own b hb (by omega)).2 (hA (by omega)) (fun i hi' => .inr (.inl
      (inMem_of hi hb hi'))) (fun j hj h => inRange_both (hhd b hb (by omega)) (hi.own b hb (by omega)).2 hMn
        (inRange_self (hi.own b hb (by omega)).2 hj) (h136 h)) i hi'
  obtain ⟨sA1, sA2, sA3⟩ := split_apart hi.apart
  have hh : Agree d d' M 136 := agB (hMn.mono (by decide)) (hPM.mono (Nat.le_refl _) (by decide))
    (fun i hi' => .inl (inRange_self hMn (by omega))) fun i hi' h => by
      unfold NoWrap at hMn
      rw [X86.Sym.inRange_iff (by rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega),
        X86.Sym.toNat_add_ofNat _ _ (by omega), X86.Sym.toNat_add_ofNat _ _ (by omega)] at h
      omega
  have harB : Agree d d' (vblk d M 24).1 (vblk d M 24).2 := blkB _ mem_arr fun h0 => by
    have hc' : capAt d M ≠ 0 := by intro hz; unfold vblk blkAt at h0; simp [hz] at h0
    show Apart _ _ (ptrAt d M) (blkAt d M 24)
    rw [blk_eq hc']; exact hP.2.2.2.2.2.2
  have hlb : ∀ b ∈ lb d M, Agree d d' b.1 b.2 := fun b hb => blkB b (lb_mem hb) fun h0 => sA3 (c / 65536) hc b hb h0
  have ha : Agree d d' (ptrAt d M) (24 * lenAt d M) := agree_mono harB (vec_part hi.pages.vec)
  have ht := hlb _ (List.mem_cons_self ..)
  have hch : Agree d d' (ptrAt d (at' M 56)) (8 * lenAt d (at' M 56)) :=
    agree_mono (hlb _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (vec_part hi.chains)
  have hed : Agree d d' (ptrAt d (at' M 80)) (8 * lenAt d (at' M 80)) :=
    agree_mono (hlb _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (vec_part hi.edges)
  have hun : Agree d d' (ptrAt d (at' M 104)) (4 * lenAt d (at' M 104)) :=
    agree_mono (hlb _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))))) (vec_part hi.unread)
  have hl : ∀ q, live d' q = live d q := fun q => congrFun (live_congr fun i hi' => agB base_nw
    (hP.2.2.2.2.1) (fun i hi' => .inr (.inr (inRange_self base_nw hi')))
    (fun j hj h => inRange_both (apart_symm hMG) base_nw hMn (inRange_self base_nw hj) (h136 h)) i hi') q
  obtain ⟨hi', eB⟩ := inv_agree' hi hh ha ht hl hk
  have hlen : lenAt d' M = lenAt d M := by unfold lenAt; rw [Agree.atR hh (o := 16) (by decide)]
  have hp : ptrAt d' M = ptrAt d M := hh.atR (o := 8) (by decide)
  have hpp : ∀ j < lenAt d M, pptr d' M j = pptr d M j := fun j hj => by
    unfold pptr; rw [hp]; exact ha.atR (o := 24 * j + 8) (by omega)
  -- a byte of a page outside cell `c`'s count is kept
  have pgB : ∀ {j} (hj : j < lenAt d M) {o : Nat} (ho : o < 1572864),
      ¬InRange (cellAddr d M c + BitVec.ofNat 64 16) 4 (pptr d M j + BitVec.ofNat 64 o) →
      d'.get? (pptr d M j + BitVec.ofNat 64 o) = d.get? (pptr d M j + BitVec.ofNat 64 o) := by
    intro j hj o ho hn
    have hPj := hi.pages.own j hj
    refine hf _ fun h => h.elim hn fun h2 => h2.elim (fun h3 => ?_) fun h4 =>
      hZ _ h4 (.inr (.inl (inMem_of hi (mem_page hj) ho)))
    exact inRange_both hPj.2.2.2.2.2.1 hPj.2.2.2.1 hMn (inRange_self hPj.2.2.2.1 ho) (h136 h3)
  have hcell : ∀ c', c' ≠ c → c' / 65536 < lenAt d M → Agree d d' (cellAddr d M c') 24 := by
    intro c' hne hc' i hi'
    have hr' : c' % 65536 < 65536 := Nat.mod_lt _ (by decide)
    have hq : cellAddr d M c' + BitVec.ofNat 64 i =
        pptr d M (c' / 65536) + BitVec.ofNat 64 (24 * (c' % 65536) + i) := by
      unfold cellAddr; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hq]
    refine pgB hc' (by omega) fun h1 => ?_
    have h1 := h16 h1
    by_cases hj : c' / 65536 = (c / 65536)
    · have e1 : c' % 65536 ≠ c % 65536 := fun he =>
        hne (by rw [← Nat.div_add_mod c', ← Nat.div_add_mod c, hj, he])
      unfold NoWrap at hPn
      have eq1 : (pptr d M (c / 65536) + BitVec.ofNat 64 (24 * (c' % 65536) + i)).toNat =
          (pptr d M (c / 65536)).toNat + (24 * (c' % 65536) + i) := X86.Sym.toNat_add_ofNat _ _ (by omega)
      have eq2 : (cellAddr d M c).toNat = (pptr d M (c / 65536)).toNat + 24 * (c % 65536) := by
        unfold cellAddr; exact X86.Sym.toNat_add_ofNat _ _ (by omega)
      rw [hj, X86.Sym.inRange_iff (by omega : (cellAddr d M c).toNat + 24 ≤ 2 ^ 64), eq1, eq2] at h1
      omega
    · have hA := hi.pages.pp _ _ hc' hc hj
      have hin := hsub (by decide) h1
      exact not_inRange_of_apart hA (hi.pages.own _ hc').2.2.2.1 hPn (by omega) hin
  -- cell `c`'s bytes outside its count are kept
  have hown : ∀ o, o < 24 → (o < 16 ∨ 20 ≤ o) →
      d'.get? (cellAddr d M c + BitVec.ofNat 64 o) = d.get? (cellAddr d M c + BitVec.ofNat 64 o) := by
    intro o ho ho'
    have hq : cellAddr d M c + BitVec.ofNat 64 o =
        pptr d M (c / 65536) + BitVec.ofNat 64 (24 * (c % 65536) + o) := by
      unfold cellAddr; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hq]
    refine pgB hc (by omega) fun h1 => ?_
    rw [← hq] at h1
    unfold NoWrap at hCn
    rw [X86.Sym.inRange_iff (by rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega),
      X86.Sym.toNat_add_ofNat _ _ (by omega), X86.Sym.toNat_add_ofNat _ _ (by omega)] at h1
    omega
  have heq : memOf d' M = { (memOf d M).setCell c { (memOf d M).cell c with count := v } with counts := w } := by
    refine memW_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · funext c'
      show (if c' / 65536 < lenAt d' M then cellOf d' (cellAddr d' M c') else .unw) = upd _ c _ c'
      rw [hlen]
      unfold upd
      by_cases hce : c' = c
      · subst hce
        have ec : cellAddr d' M c' = cellAddr d M c' := by unfold cellAddr; rw [hpp _ hc]
        simp only [hc, ↓reduceIte, ec]
        have ex : (memOf d M).cell c' = cellOf d (cellAddr d M c') := by
          show (if c' / 65536 < lenAt d M then _ else _) = _
          simp only [hc, ↓reduceIte]
        rw [ex]
        have a0 : Agree d d' (cellAddr d M c') 16 := fun i hi => hown i (by omega) (.inl hi)
        have a20 : Agree d d' (cellAddr d M c' + BitVec.ofNat 64 20) 1 := fun i hi => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hown (20 + i) (by omega) (.inr (by omega))
        unfold cellOf at'
        rw [a0.wd (by decide), Agree.atR a0 (o := 8) (by decide), a20.wdN (k := 1) (by decide)]
        rw [w16]
      · simp only [hce, ↓reduceIte]
        show _ = if c' / 65536 < lenAt d M then cellOf d (cellAddr d M c') else .unw
        by_cases hc' : c' / 65536 < lenAt d M
        · have ec : cellAddr d' M c' = cellAddr d M c' := by unfold cellAddr; rw [hpp _ hc']
          simp only [hc', ↓reduceIte, ec]
          exact cellOf_congr (hcell c' hce hc')
        · simp only [hc', ↓reduceIte]
    · show usedAt d' M = usedAt d M
      unfold usedAt; rw [Agree.atR hh (o := 128) (by decide)]
    · exact w136
    · exact mapOf_congr (Agree.sub hh (o := 24) (k := 32) (by decide)) ht
    · show pairAt d' (ptrAt d' (at' M 56)) (lenAt d' (at' M 56)) = pairAt d (ptrAt d (at' M 56)) (lenAt d (at' M 56))
      rw [ptr_eq hh (o := 56) (by decide), len_eq hh (o := 56) (by decide)]
      funext i; exact pairAt_congr hch i
    · exact len_eq hh (o := 56) (by decide)
    · show pairAt d' (ptrAt d' (at' M 80)) (lenAt d' (at' M 80)) = pairAt d (ptrAt d (at' M 80)) (lenAt d (at' M 80))
      rw [ptr_eq hh (o := 80) (by decide), len_eq hh (o := 80) (by decide)]
      funext i; exact pairAt_congr hed i
    · exact len_eq hh (o := 80) (by decide)
    · show u32s d' (ptrAt d' (at' M 104)) (lenAt d' (at' M 104)) = u32s d (ptrAt d (at' M 104)) (lenAt d (at' M 104))
      rw [ptr_eq hh (o := 104) (by decide), len_eq hh (o := 104) (by decide)]
      exact u32s_congr hun
  refine ⟨hi', fun b hb => by rw [eB] at hb; exact hhd b hb, eB, heq, ⟨hf.mono fun q h => ?_,
    fun b hb i hi'' => by rw [eB] at hb; exact .inl (inMem_of hi hb hi''), fun q n _ hq _ _ => by rw [hl]; exact hq,
    fun q _ hs => hk q hs⟩⟩
  rcases h with h | h | h
  · exact .inr (.inl (by
      obtain ⟨hk', he⟩ := inRange_eq (hsub (by decide) (h16 h))
      rw [← he]; exact inMem_of hi (mem_page hc) hk'))
  · exact .inl (h136 h)
  · exact .inr (.inr (.inl (hZX q h)))

end

end X86.Pilot.Bump
