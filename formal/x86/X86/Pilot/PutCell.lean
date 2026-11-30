module

public import X86.Pilot.PutGrow

/-!
# `Mem::put`: the `Mem` through a cell's write

`cell_write`: a change of a cell's word and state (its count kept), and of bytes missing the header, the `Mem`'s
blocks and the registry, is `setCell` on the decoded `Mem`, keeps the invariant and the blocks, and is an effect.
-/

namespace X86.Pilot.Put

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsKeep
  X86.Pilot.ExecScalarsMemCall

@[expose] public section

theorem memW_ext {a b : MemW} (h1 : a.cell = b.cell) (h2 : a.used = b.used) (h3 : a.counts = b.counts)
    (h4 : a.links = b.links) (h5 : a.chains = b.chains) (h6 : a.nch = b.nch) (h7 : a.edges = b.edges)
    (h8 : a.ned = b.ned) (h9 : a.unread = b.unread) : a = b := by
  cases a; cases b; simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9; subst h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl

variable [AllocModel] {d d' : DataMem} {M : BitVec 64}

/-- The pages through a change keeping the header, the array, the registry and data memory. -/
theorem pages_agree (h : PagesAt d M) (hh : Agree d d' M 24) (ha : Agree d d' (ptrAt d M) (24 * lenAt d M))
    (hl : ∀ q, live d' q = live d q) (hk : Kept d d') :
    PagesAt d' M ∧ lenAt d' M = lenAt d M ∧ ∀ j < lenAt d M, pptr d' M j = pptr d M j := by
  have h0 : word d' M = word d M := hh.wd (by decide)
  have hp : ptrAt d' M = ptrAt d M := hh.atR (o := 8) (by decide)
  have hlen : lenAt d' M = lenAt d M := by unfold lenAt; rw [hh.atR (o := 16) (by decide)]
  have hcap : capAt d' M = capAt d M := by unfold capAt; rw [h0]
  have harr : ∀ o, o + 8 ≤ 24 * lenAt d M → word d' (ptrAt d M + BitVec.ofNat 64 o) =
      word d (ptrAt d M + BitVec.ofNat 64 o) := fun o ho => ha.atR ho
  have hpp : ∀ j < lenAt d M, pptr d' M j = pptr d M j := fun j hj => by
    unfold pptr; rw [hp]; exact harr _ (by omega)
  refine ⟨⟨h.vec.keep h0 hp hlen hl hk, by rw [hcap]; exact h.cap, by rw [hlen]; exact h.len, fun j hj => ?_,
    fun j hj => ?_, fun i j hi hj hne => ?_, fun hc => ?_⟩, hlen, hpp⟩
  · rw [hlen] at hj
    rw [hp, harr _ (by omega), harr _ (by omega)]
    exact h.desc j hj
  · rw [hlen] at hj
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := h.own j hj
    rw [hpp j hj, hl, hp, hcap]
    exact ⟨o1, o2, o3.of_kept hk, o4, o5, o6, o7⟩
  · rw [hlen] at hi hj
    rw [hpp i hi, hpp j hj]
    exact h.pp i j hi hj hne
  · rw [hcap] at hc ⊢
    rw [hp]
    exact h.am hc

/-- **The invariant through a change** keeping the header, the array, the links' table, the registry and data
memory: the blocks the same. -/
theorem inv_agree (hi : MemInv d M) (hh : Agree d d' M 144) (ha : Agree d d' (ptrAt d M) (24 * lenAt d M))
    (ht : Agree d d' (GPowX.mP d (at' M 24)) (24 * GPowX.mN d (at' M 24))) (hl : ∀ q, live d' q = live d q)
    (hk : Kept d d') : MemInv d' M ∧ memBlocks d' M = memBlocks d M := by
  have eB := blocks_eq hh ha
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

omit [AllocModel] in
/-- A byte of a cell is a byte of its page. -/
theorem cell_sub {p a q : BitVec 64} {o : Nat} (hp : NoWrap p 1572864) (ho : o + 24 ≤ 1572864)
    (ha : a = p + BitVec.ofNat 64 o) {k : Nat} (hk : k ≤ 24) (h : InRange a k q) : InRange p 1572864 q := by
  unfold NoWrap at hp
  have e : a.toNat = p.toNat + o := by rw [ha]; exact X86.Sym.toNat_add_ofNat _ _ (by omega)
  rw [X86.Sym.inRange_iff (by omega)] at h
  rw [X86.Sym.inRange_iff hp]
  omega

/-- **A cell's write**: see the module doc. -/
theorem cell_write (hi : MemInv d M) (hhd : HdrApart d M) (hMn : NoWrap M 144) {c : Nat} (hc : c / 65536 < lenAt d M)
    {Z : BitVec 64 → Prop} (hf : SameOutside d d' fun q => InRange (cellAddr d M c) 21 q ∨ Z q)
    (hZ : ∀ q, Z q → ¬Near d M q) (hk : Kept d d') {v : W2} (w0 : word d' (cellAddr d M c) = v.1)
    (w8 : word d' (cellAddr d M c + BitVec.ofNat 64 8) = v.2)
    (w20 : wordN d' (cellAddr d M c + BitVec.ofNat 64 20) 1 = BitVec.ofNat 64 2)
    (w16 : wordN d' (cellAddr d M c + BitVec.ofNat 64 16) 4 = wordN d (cellAddr d M c + BitVec.ofNat 64 16) 4)
    {X : BitVec 64 → Prop} (hZX : ∀ q, Z q → X q) :
    MemInv d' M ∧ HdrApart d' M ∧ memBlocks d' M = memBlocks d M ∧
      memOf d' M = (memOf d M).setCell c { (memOf d M).cell c with w := v, st := 2 } ∧ Eff d d' M X := by
  have hr : c % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have hP := hi.pages.own (c / 65536) hc
  have hPn : NoWrap (pptr d M (c / 65536)) 1572864 := hP.2.2.2.1
  have hsub : ∀ {k q}, k ≤ 24 → InRange (cellAddr d M c) k q → InRange (pptr d M (c / 65536)) 1572864 q :=
    fun hk' h => cell_sub hPn (o := 24 * (c % 65536)) (by omega) rfl hk' h
  -- a byte apart from the cell's page and near the `Mem` is kept
  have agB : ∀ {r : BitVec 64} {n : Nat}, NoWrap r n → Apart (pptr d M (c / 65536)) 1572864 r n →
      (∀ i < n, Near d M (r + BitVec.ofNat 64 i)) → Agree d d' r n := fun hrn hA hN i hi' =>
    hf _ fun h => h.elim (fun h1 => not_inRange_of_apart (apart_symm hA) hrn hPn hi' (hsub (by decide) h1))
      fun h2 => hZ _ h2 (hN i hi')
  have blkB : ∀ b ∈ memBlocks d M, (b.2 ≠ 0 → Apart (pptr d M (c / 65536)) 1572864 b.1 b.2) →
      Agree d d' b.1 b.2 :=
    fun b hb hA i hi' => agB (hi.own b hb (by omega)).2 (hA (by omega)) (fun i hi' => .inr (.inl
      (inMem_of hi hb hi'))) i hi'
  obtain ⟨sA1, sA2, sA3⟩ := split_apart hi.apart
  have hh : Agree d d' M 144 := agB hMn hP.2.2.2.2.2.1 fun i hi' => .inl (inRange_self hMn hi')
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
    (hP.2.2.2.2.1) (fun i hi' => .inr (.inr (inRange_self base_nw hi'))) i hi') q
  obtain ⟨hi', eB⟩ := inv_agree hi hh ha ht hl hk
  have hlen : lenAt d' M = lenAt d M := by unfold lenAt; rw [Agree.atR hh (o := 16) (by decide)]
  have hp : ptrAt d' M = ptrAt d M := hh.atR (o := 8) (by decide)
  have hpp : ∀ j < lenAt d M, pptr d' M j = pptr d M j := fun j hj => by
    unfold pptr; rw [hp]; exact ha.atR (o := 24 * j + 8) (by omega)
  have hcell : ∀ c', c' ≠ c → c' / 65536 < lenAt d M → Agree d d' (cellAddr d M c') 24 := by
    intro c' hne hc' i hi'
    have hr' : c' % 65536 < 65536 := Nat.mod_lt _ (by decide)
    have hq : cellAddr d M c' + BitVec.ofNat 64 i =
        pptr d M (c' / 65536) + BitVec.ofNat 64 (24 * (c' % 65536) + i) := by
      unfold cellAddr; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hf _ fun h => h.elim (fun h1 => ?_) fun h2 => hZ _ h2 (.inr (.inl (by
      rw [hq]; exact inMem_of hi (mem_page hc') (by omega))))
    by_cases hj : c' / 65536 = (c / 65536)
    · have e1 : c' % 65536 ≠ c % 65536 := fun he =>
        hne (by rw [← Nat.div_add_mod c', ← Nat.div_add_mod c, hj, he])
      unfold NoWrap at hPn
      have eq1 : (pptr d M (c / 65536) + BitVec.ofNat 64 (24 * (c' % 65536) + i)).toNat =
          (pptr d M (c / 65536)).toNat + (24 * (c' % 65536) + i) := X86.Sym.toNat_add_ofNat _ _ (by omega)
      have eq2 : (cellAddr d M c).toNat = (pptr d M (c / 65536)).toNat + 24 * (c % 65536) := by
        unfold cellAddr; exact X86.Sym.toNat_add_ofNat _ _ (by omega)
      rw [hq, hj, X86.Sym.inRange_iff (by omega : (cellAddr d M c).toNat + 21 ≤ 2 ^ 64), eq1, eq2] at h1
      omega
    · have hA := hi.pages.pp _ _ hc' hc hj
      have hin := hsub (by decide) h1
      rw [hq] at hin
      exact not_inRange_of_apart hA (hi.pages.own _ hc').2.2.2.1 hPn (by omega) hin
  have heq : memOf d' M = (memOf d M).setCell c { (memOf d M).cell c with w := v, st := 2 } := by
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
        unfold cellOf u32 at'
        rw [w0, w8, w16, w20]
        rfl
      · simp only [hce, ↓reduceIte]
        show _ = if c' / 65536 < lenAt d M then cellOf d (cellAddr d M c') else .unw
        by_cases hc' : c' / 65536 < lenAt d M
        · have ec : cellAddr d' M c' = cellAddr d M c' := by unfold cellAddr; rw [hpp _ hc']
          simp only [hc', ↓reduceIte, ec]
          exact cellOf_congr (hcell c' hce hc')
        · simp only [hc', ↓reduceIte]
    · show usedAt d' M = usedAt d M
      unfold usedAt; rw [Agree.atR hh (o := 128) (by decide)]
    · exact Agree.u4 hh (o := 136) (by decide)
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
  rcases h with h | h
  · exact .inr (.inl (by
      obtain ⟨hk', he⟩ := inRange_eq (hsub (by decide) h)
      rw [← he]; exact inMem_of hi (mem_page hc) hk'))
  · exact .inr (.inr (.inl (hZX q h)))

end

end X86.Pilot.Put
