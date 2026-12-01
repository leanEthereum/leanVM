module

public import X86.Pilot.ConstraintsProveCallFree
public import X86.Pilot.ConstraintsProveSetupPre
public import X86.Pilot.ConstraintsProveSetupKit

/-!
# `constraints::prove`: `free` of an owned block from the frame

A walk from a cut writes below the saves and calls `free` on an owned block (RSP 8 below the frame): `free_pre` gives
`free`'s precondition; `free_post`, after it, what every cut keeps, the other blocks, the bytes of the other blocks
and of the slot, the transcript. `outAt_keep`: the claims at the slot through writes keeping their bytes.
-/

namespace X86.Pilot.ConstraintsProveKit

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.ConstraintsProveDefs X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProvePs
open X86.Pilot.StackOpenDefs (PsBytes at')
open X86.Pilot.ConstraintsProveInit (Apart.sub)

@[expose] public section

theorem notIn_of_apart {a b q : BitVec 64} {n k : Nat} (hA : Apart a n b k) (ha : NoWrap a n)
    (hb : NoWrap b k) (hq : InRange a n q) : ¬InRange b k q := fun h => by
  unfold NoWrap at ha hb
  rw [inRange_iff ha] at hq
  rw [inRange_iff hb] at h
  unfold Apart at hA
  omega

theorem mapped_in {d : DataMem} {a q : BitVec 64} {n : Nat} (hM : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  have e : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := hM (q - a).toNat hq
  rwa [e] at this

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHostV] in
/-- `free`'s result, uniform in a null pointer: the frame outside the block, the saved registers, the registry outside
its base. -/
theorem free_out {d1 d2 : MachineData} {n : Nat} (hl : live d1.dmem (reg d1 .rdi) = some n) (hq : FreePost d1 d2) :
    AFrame d1 d2 (InRange (reg d1 .rdi) n) ∧ SavedOut d1 d2 (InRange (reg d1 .rdi) n) ∧
      ∀ q, q ≠ reg d1 .rdi → live d2.dmem q = live d1.dmem q := by
  by_cases h0 : reg d1 .rdi = 0
  · obtain ⟨hS, hA, hO⟩ := hq.1 h0
    exact ⟨hA.mono fun q hq => hq.elim (fun h => h.elim) .inr,
      ⟨hO.1, fun q _ hq => hO.2.1 q (fun h => h) hq, hO.2.2⟩,
      fun q _ => hS q⟩
  · obtain ⟨-, -, hlvo, hAF, hSO⟩ := hq.2 n hl h0
    exact ⟨hAF, hSO, hlvo⟩

/-- An owned block misses the stack below the saves. -/
theorem blk_lo (hpre : Pre K Kc D m) {d : DataMem} {bs : List (BitVec 64 × Nat)} (hH : Heap K m d bs)
    {r : BitVec 64 × Nat} (hr : r ∈ bs) {q : BitVec 64} (hq : InRange r.1 r.2 q) : ¬Lo K m q := fun hl => by
  obtain ⟨g1, g2, g3, gw, gs, -⟩ := geo hpre
  have hr0 : r.2 ≠ 0 := by intro h0; unfold InRange at hq; omega
  have hA := blk_wr hH hr (w := Stack K m) (by simp [wrL]) hr0 (by show stack + K + 8 ≠ 0; omega)
  have hnw := (hH.map r hr).2
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hq
  unfold Apart Stack at hA
  simp only at hA
  obtain ⟨l1, l2⟩ := hl
  omega

omit [XHostV] in
/-- An owned block misses the registry. -/
theorem blk_reg {d : DataMem} {bs : List (BitVec 64 × Nat)} (hH : Heap K m d bs) {r : BitVec 64 × Nat}
    (hr : r ∈ bs) {q : BitVec 64} (hq : InRange r.1 r.2 q) : ¬InRange base size q := by
  have hr0 : r.2 ≠ 0 := by intro h0; unfold InRange at hq; omega
  exact notIn_of_apart (hH.rg r hr hr0) (hH.map r hr).2 AllocModel.base_nw hq

/-- **`free`'s precondition**, the walk to the call writing below the saves. -/
theorem free_pre (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {bs : List (BitVec 64 × Nat)}
    (hH : Heap K m st.data.dmem bs) {r : BitVec 64 × Nat} (hr : r ∈ bs) (hr0 : r.2 ≠ 0) {d1 : MachineData}
    {X : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem d1.dmem X) (hX : ∀ q, X q → Lo K m q)
    (hk1 : Kept st.data.dmem d1.dmem) (hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24) (hrdi : reg d1 .rdi = r.1)
    (hdf1 : d1.df = st.data.df) : FreePre d1 := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  have hsp1N : (rspOf d1).toNat = (G m).toNat - 8 := by rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
  have hlv1 : ∀ q, live d1.dmem q = live st.data.dmem q :=
    live_eq hf1 fun i hi hx => lo_reg hpre (hX _ hx) i hi rfl
  have hko1 : KeptOut m.dmem d1.dmem (PsBlocks m) := hB.ko.trans hk1
  have hWn : (Alloc.win d1).toNat = (G m).toNat - 8 - stack := by
    unfold Alloc.win; rw [toNat_below (by omega), hsp1N]
  obtain ⟨wM, wN, wG, -⟩ := ConstraintsProveSetupPre.win hpre hko1 (b := Alloc.win d1) (n := stack + 8)
    (by omega) (by omega)
  have hpS : Apart r.1 r.2 (W K m) (stack + K + 8) :=
    blk_wr hH hr (w := Stack K m) (by simp [wrL]) hr0 (by show stack + K + 8 ≠ 0; omega)
  refine ⟨⟨by omega, wM, wN, wG, hdf1.trans (hB.df.trans hpre.df)⟩, .inr ⟨r.2, ?_⟩⟩
  rw [hrdi]
  refine ⟨(hlv1 _).trans (hH.live r hr hr0), (hH.map r hr).1.of_kept hk1, (hH.map r hr).2, hH.rg r hr hr0, ?_⟩
  exact Apart.sub hpS (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)

/-- **After `free`** of the first owned block: what every cut keeps, the other blocks and their bytes, the slot's
bytes, the transcript, the saved registers, the registry off the block's base. -/
theorem free_post (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {r : BitVec 64 × Nat}
    {bs : List (BitVec 64 × Nat)} (hH : Heap K m st.data.dmem (r :: bs)) (hr0 : r.2 ≠ 0) {d1 : MachineData}
    {X : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem d1.dmem X) (hX : ∀ q, X q → Lo K m q)
    (hk1 : Kept st.data.dmem d1.dmem) (hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24) (hrdi : reg d1 .rdi = r.1)
    (hdf1 : d1.df = st.data.df) (hcs1 : ∀ q, calleeSaved q = true → reg d1 q = reg st.data q)
    {st2 : MachineState} (hsp2 : rspOf st2.data = rspOf d1 + 8#64) (hq : FreePost d1 st2.data) :
    Body K m st2 ∧ Heap K m st2.data.dmem bs ∧ (∀ r' ∈ bs, KeepB st.data.dmem st2.data.dmem r') ∧
      KeepB st.data.dmem st2.data.dmem (outP m, 48) ∧ psAt m st2.data.dmem = psAt m st.data.dmem ∧
      (∀ q, calleeSaved q = true → reg st2.data q = reg st.data q) ∧
      (∀ q, q ≠ r.1 → live st2.data.dmem q = live st.data.dmem q) ∧
      (∀ o, o + 8 ≤ 800 → word st2.data.dmem (fa m o) = word d1.dmem (fa m o)) := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  have hr : r ∈ r :: bs := List.mem_cons_self
  have hsp1N : (rspOf d1).toNat = (G m).toNat - 8 := by rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
  have hlv1 : ∀ q, live d1.dmem q = live st.data.dmem q :=
    live_eq hf1 fun i hi hx => lo_reg hpre (hX _ hx) i hi rfl
  have hl : live d1.dmem (reg d1 .rdi) = some r.2 := by rw [hrdi, hlv1]; exact hH.live r hr hr0
  obtain ⟨hAF, hSO, hlvo⟩ := free_out hl hq
  rw [hrdi] at hAF hSO hlvo
  have hko1 : KeptOut m.dmem d1.dmem (PsBlocks m) := hB.ko.trans hk1
  have hWn : (Alloc.win d1).toNat = (G m).toNat - 8 - stack := by
    unfold Alloc.win; rw [toNat_below (by omega), hsp1N]
  obtain ⟨-, wN, -, -⟩ := ConstraintsProveSetupPre.win hpre hko1 (b := Alloc.win d1) (n := stack + 8)
    (by omega) (by omega)
  have wN' : NoWrap (Alloc.win d1) stack := by unfold NoWrap at wN ⊢; omega
  have hf := hf1.trans hAF
  have hX' : ∀ q, (X q ∨ (InRange r.1 r.2 q ∨ InRange base size q ∨ InRange (Alloc.win d1) stack q)) →
      CallX K m st.data.dmem q ∨ InRange r.1 r.2 q ∨ InRange (outP m) 48 q := by
    rintro q (hq | hq | hq | hq)
    · exact .inl (.inl (hX q hq))
    · exact .inr (.inl hq)
    · exact .inl (.inr (.inl hq))
    · rw [inRange_iff wN', hWn] at hq
      exact .inl (.inl ⟨by omega, by omega⟩)
  have hk : KeptOut st.data.dmem st2.data.dmem (InRange r.1 r.2) := fun q hn hq => hSO.2.1 q hn (hk1 q hq)
  have hlv : ∀ q, q ≠ r.1 → live st2.data.dmem q = live st.data.dmem q := fun q hq => (hlvo q hq).trans (hlv1 q)
  have hsp : rspOf st2.data = G m := by rw [hsp2, hsp1, BitVec.add_assoc]; exact r0_32 m
  have hbp : reg st2.data .rbp = SA m + 40#64 := (hSO.1 .rbp rfl).trans ((hcs1 .rbp rfl).trans hB.rbp)
  -- A byte kept: off the registry, the stack below the saves and the block.
  have hnX : ∀ q, ¬InRange base size q → ¬Lo K m q → ¬InRange r.1 r.2 q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q b c e => hf q fun hx => by
    rcases hx with hx | hx | hx | hx
    · exact c (hX q hx)
    · exact e hx
    · exact b hx
    · rw [inRange_iff wN', hWn] at hx
      exact c ⟨by omega, by omega⟩
  have hsep := List.pairwise_cons.mp hH.sep
  have oN : NoWrap (outP m) 48 := (hpre.wMap (outP m, 48) (by simp)).2
  have hS0 : Apart (outP m) 48 (W K m) (stack + K + 8) :=
    ConstraintsProveKit.Sep.ap hpre.wSep (i := 0) (j := 1) (by decide) (by simp [wrL]) (by simp [wrL])
      (by show stack + K + 8 ≠ 0; omega)
  refine ⟨body_free hpre hB hH hr hr0 hf hX' hk hlv (hSO.2.2.trans hdf1) hsp hbp,
    heap_free hB hH hr0 hf hX' hk hlv, fun r' hr' q hq => ?_, fun q hq => ?_,
    X86.Pilot.StackOpenPs.psOf_congr fun q hq => hnX q (hB.psD q hq).2 (hB.psSt q hq) (hH.ps r hr q hq),
    fun q hq => (hSO.1 q hq).trans (hcs1 q hq), hlv, fun o ho => word_congr fun i hi => hAF _ fun hx => ?_⟩
  · have hr'' : r' ∈ r :: bs := List.mem_cons_of_mem _ hr'
    have hr'0 : r'.2 ≠ 0 := by intro h0; unfold InRange at hq; omega
    refine hnX q (blk_reg hH hr'' hq) (blk_lo hpre hH hr'' hq) ?_
    exact notIn_of_apart ((hsep.1 r' (List.mem_append_left _ hr') hr0 hr'0).symm) (hH.map r' hr'').2
      (hH.map r hr).2 hq
  · refine hnX q (fun hb => ?_) (fun hl => ?_) (fun hb => ?_)
    · have hs0 : size ≠ 0 := by intro h0; unfold InRange at hb; omega
      exact notIn_of_apart (ConstraintsProveKit.Sep.ap hpre.wSep (i := 0) (j := 3) (by decide) (by simp [wrL])
        (by simp [wrL]) hs0) oN AllocModel.base_nw hq hb
    · have h4 := hpre.stk.wNw
      unfold NoWrap at h4 oN
      unfold Apart at hS0
      rw [inRange_iff oN] at hq
      obtain ⟨l1, l2⟩ := hl
      omega
    · exact notIn_of_apart (blk_wr hH hr (w := (outP m, 48)) (by simp [wrL]) hr0 (by simp)).symm oN
        (hH.map r hr).2 hq hb
  · have e : (fa m o + BitVec.ofNat 64 i).toNat = (G m).toNat + o + i := by
      rw [toNat_add_ofNat _ _ (by rw [fa_nat hpre (by omega)]; omega), fa_nat hpre (by omega)]
    have hst := stk_byte hpre hB (q := fa m o + BitVec.ofNat 64 i) (by rw [e]; omega)
    rcases hx with hx | hx | hx
    · have hpS : Apart r.1 r.2 (W K m) (stack + K + 8) :=
        blk_wr hH hr (w := Stack K m) (by simp [wrL]) hr0 (by show stack + K + 8 ≠ 0; omega)
      have hnw := (hH.map r hr).2
      unfold NoWrap at hnw
      rw [inRange_iff hnw, e] at hx
      unfold Apart at hpS
      omega
    · exact hst.2 hx
    · rw [inRange_iff wN', hWn, e] at hx
      omega

omit [XHostV] in
/-- **A vector through writes keeping its header words and its block's bytes**, its block's registry entry. -/
theorem vec_keepB {d d' : DataMem} {v : BitVec 64} {xs : List V} (h : VecAt d v 16 ∧ vecV d v = xs)
    (h0 : word d' v = word d v) (h8 : word d' (v + BitVec.ofNat 64 8) = word d (v + BitVec.ofNat 64 8))
    (h16 : word d' (v + BitVec.ofNat 64 16) = word d (v + BitVec.ofNat 64 16)) (hb : KeepB d d' (blkR d v 16))
    (hl : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v)) :
    (VecAt d' v 16 ∧ vecV d' v = xs) ∧ blkR d' v 16 = blkR d v 16 := by
  have hc : capAt d' v = capAt d v := by unfold capAt; rw [h0]
  have hp : ptrAt d' v = ptrAt d v := h8
  have hbk : blkAt d' v 16 = blkAt d v 16 := by unfold blkAt; rw [hc]
  have hbs : ∀ hc0 : capAt d v ≠ 0, (blkR d v 16).2 = capAt d v * 16 := fun hc0 => by
    simp only [blkR, blkAt, hc0, ↓reduceIte]
  refine ⟨⟨vec_keep' h.1 h0 h8 h16 hl fun hc0 => fun i hi => ?_, ?_⟩, by
    show (ptrAt d' v, blkAt d' v 16) = (ptrAt d v, blkAt d v 16); rw [hp, hbk]⟩
  · obtain ⟨-, -, hM, hnw, -, -⟩ := h.1.own hc0
    unfold NoWrap at hnw
    rw [hb _ (by
      show InRange (ptrAt d v) (blkR d v 16).2 _
      rw [hbs hc0, inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]; omega)]
    exact hM i hi
  · rw [← h.2]
    unfold vecV elV
    have hl' : lenAt d' v = lenAt d v := by unfold lenAt; rw [h16]
    rw [hp, hl']
    refine List.map_congr_left fun t ht => ?_
    have ht := List.mem_range.mp ht
    have hle := h.1.le
    have hc0 : capAt d v ≠ 0 := by omega
    have hnw : NoWrap (blkR d v 16).1 (blkR d v 16).2 := by rw [hbs hc0]; exact (h.1.own hc0).2.2.2.1
    exact keepB_word128 hnw hb (by rw [hbs hc0]; omega)

omit [XHostV] [AllocModel] in
theorem at24 (o : BitVec 64) (k : Nat) : at' o 24 + BitVec.ofNat 64 k = o + BitVec.ofNat 64 (24 + k) := by
  simp only [at', BitVec.add_assoc, BitVec.ofNat_add]

omit [XHostV] in
/-- **The claims at the slot**, through writes keeping the slot's bytes, the vectors' blocks' bytes and their
registry entries; the blocks the same. -/
theorem outAt_keep {d d' : DataMem} {chi ev : List V} (h : OutAt m d (outP m) chi ev)
    (hsN : NoWrap (outP m) 48) (hs : KeepB d d' (outP m, 48))
    (hb : ∀ v ∈ [outP m, at' (outP m) 24], KeepB d d' (blkR d v 16))
    (hl : ∀ v ∈ [outP m, at' (outP m) 24], blkAt d v 16 ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v)) :
    OutAt m d' (outP m) chi ev ∧ ∀ v ∈ [outP m, at' (outP m) 24], blkR d' v 16 = blkR d v 16 := by
  have hw : ∀ o, o + 8 ≤ 48 → word d' (outP m + BitVec.ofNat 64 o) = word d (outP m + BitVec.ofNat 64 o) :=
    fun o ho => keepB_word (r := (outP m, 48)) hsN hs ho
  have hcb : ∀ v : BitVec 64, capAt d v ≠ 0 → blkAt d v 16 ≠ 0 := fun v hc0 => by
    simp only [blkAt, hc0, ↓reduceIte]
    have := Nat.pos_of_ne_zero hc0
    omega
  obtain ⟨hv1, hb1⟩ := vec_keepB (v := outP m) ⟨h.1, h.2.1⟩
    (by have := hw 0 (by decide); rwa [add_ofNat_zero] at this) (hw 8 (by decide)) (hw 16 (by decide))
    (hb _ (by simp)) fun hc0 => hl _ (by simp) (hcb _ hc0)
  obtain ⟨hv2, hb2⟩ := vec_keepB (v := at' (outP m) 24) ⟨h.2.2.1, h.2.2.2.1⟩ (hw 24 (by decide))
    (by rw [at24]; exact hw 32 (by decide)) (by rw [at24]; exact hw 40 (by decide))
    (hb _ (by simp)) fun hc0 => hl _ (by simp) (hcb _ hc0)
  have hbl : ∀ v ∈ [outP m, at' (outP m) 24], blkR d' v 16 = blkR d v 16 := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact hb1
    · exact hb2
  refine ⟨⟨hv1.1, hv1.2, hv2.1, hv2.2, fun v hv => ?_⟩, hbl⟩
  have e := hbl v hv
  have ep : ptrAt d' v = ptrAt d v := congrArg Prod.fst e
  have eb : blkAt d' v 16 = blkAt d v 16 := congrArg Prod.snd e
  obtain ⟨h1, h2⟩ := h.2.2.2.2 v hv
  rw [ep, eb]
  exact ⟨h1, fun h0 => (hl v hv h0).trans (h2 h0)⟩

omit [XHostV] in
/-- **The owned blocks, a sublist.** -/
theorem heap_sublist {d : DataMem} {l l' : List (BitVec 64 × Nat)} (h : Heap K m d l) (hs : l'.Sublist l) :
    Heap K m d l' :=
  ⟨List.Pairwise.sublist (hs.append_right _) h.sep, fun r hr => h.new r (hs.subset hr),
    fun r hr => h.map r (hs.subset hr), fun r hr => h.live r (hs.subset hr), fun r hr => h.ps r (hs.subset hr),
    fun r hr => h.pc r (hs.subset hr), fun r hr => h.rg r (hs.subset hr)⟩

omit [XHostV] in
/-- Two nonempty owned blocks have different bases. -/
theorem heap_ne {d : DataMem} {r : BitVec 64 × Nat} {bs : List (BitVec 64 × Nat)} (hH : Heap K m d (r :: bs))
    (hr0 : r.2 ≠ 0) {r' : BitVec 64 × Nat} (hr' : r' ∈ bs) (hr'0 : r'.2 ≠ 0) : r'.1 ≠ r.1 := fun he => by
  have hA := (List.pairwise_cons.mp hH.sep).1 r' (List.mem_append_left _ hr') hr0 hr'0
  unfold Apart at hA
  rw [he] at hA
  omega

omit [XHostV] [AllocModel] in
/-- The states' blocks from table `t`: table `t`'s, then the rest. -/
theorem stBlksIn_split {d : DataMem} {tp : BitVec 64} {t n : Nat} (ht : t < n) :
    stBlksIn d tp t n = (if word d (tabA tp t) = BitVec.allOnes 64 then [] else [blkR d (tabA tp t) 128]) ++
      stBlksIn d tp (t + 1) n := by
  unfold stBlksIn
  rw [show n - t = (n - (t + 1)) + 1 by omega, List.range'_succ]
  rw [List.filterMap_cons]
  by_cases hw : word d (tabA tp t) = BitVec.allOnes 64 <;> simp only [hw, ↓reduceIte, List.nil_append,
    List.singleton_append]

omit [XHostV] [AllocModel] in
theorem stBlksIn_end (d : DataMem) (tp : BitVec 64) (n : Nat) : stBlksIn d tp n n = [] := by
  simp [stBlksIn]

omit [XHostV] [AllocModel] in
/-- The states' blocks, with the tables' block kept. -/
theorem stBlksIn_keep {d d' : DataMem} {tp : BitVec 64} (htn : NoWrap tp (72 * nA m))
    (hT : KeepB d d' (tp, 72 * nA m)) {lo hi : Nat} (hhi : hi ≤ nA m) :
    stBlksIn d' tp lo hi = stBlksIn d tp lo hi := by
  unfold stBlksIn
  refine filterMap_congr' fun i hi' => ?_
  have hi : i < nA m := by have := List.mem_range'_1.mp hi'; omega
  have w : ∀ o, o + 8 ≤ 72 → word d' (tabA tp i + BitVec.ofNat 64 o) = word d (tabA tp i + BitVec.ofNat 64 o) :=
    fun o ho => by
      rw [show tabA tp i + BitVec.ofNat 64 o = (tp, 72 * nA m).1 + BitVec.ofNat 64 (72 * i + o) by
        simp only [tabA, at', BitVec.add_assoc, BitVec.ofNat_add]]
      exact keepB_word htn hT (by simp only; omega)
  have w0 : word d' (tabA tp i) = word d (tabA tp i) := by
    have := w 0 (by decide); rwa [add_ofNat_zero] at this
  have hb : blkR d' (tabA tp i) 128 = blkR d (tabA tp i) 128 := by
    unfold blkR blkAt capAt ptrAt
    rw [w0, w 8 (by decide)]
  rw [w0, hb]

omit [XHostV] [AllocModel] in
/-- `jle` not taken: the word is positive as a signed number. -/
theorem jle_false {x : BitVec 64} (h : (!((low .W64 x).msb == CmpOp.apply .subV .W64 x (BitVec.ofNat 64 0)) ||
    CmpOp.apply .eq .W64 x (BitVec.ofNat 64 0)) = false) : x ≠ 0 ∧ x.toNat < 2 ^ 63 := by
  have hv : CmpOp.apply .subV .W64 x (BitVec.ofNat 64 0) = false := by
    simp [CmpOp.apply, low, BitVec.signed]
  rw [hv] at h
  simp only [CmpOp.apply, low_W64, Bool.or_eq_false_iff, Bool.not_eq_false', beq_iff_eq, BitVec.msb_eq_decide,
    decide_eq_false_iff_not] at h
  refine ⟨fun h0 => ?_, ?_⟩
  · subst h0; simp at h
  · simp at h; omega

end

end

end X86.Pilot.ConstraintsProveKit
