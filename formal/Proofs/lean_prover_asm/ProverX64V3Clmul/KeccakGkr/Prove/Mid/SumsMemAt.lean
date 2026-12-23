module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsPre

/-!
# `step_sums`' sums job: its memory at the call's entry (x86-64)

`sumsMem_at`: at `drain`'s or the trampoline's entry, memory changed from the head (`c1018`) only
as the publication changes it (`PubKeep`), the job's memory holds (`SumsMem (y2 …)`): the
environment's words in the frame (`frame_word`, off the site's slot), the groups and their slots,
the folds (bytes of the run's blocks, `block_same`), `committed` (read bytes, `rd_same`), the
buffer's zeros.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement (SliceAt KAt NatAt)
open ProverAsm.Statement.Commit (UsizeAt)

public section

variable [Host] {k : Nat} {c : Call}

/-- `K2`'s slot is region `0`'s `312`–`320`: the `8` bytes from `o` miss it. -/
theorem offK2 (he : Entry c) {o : Nat} (ho : o + 8 ≤ 2016)
    (h : o + 8 ≤ 312 ∨ 320 ≤ o) : ∀ i < 8, OffSlots K2 c (o + i) := fun i hi s hs ↦ by
  simp only [K2, List.mem_singleton] at hs
  subst hs
  exact offSlot_of he (by omega) (by decide) (by dsimp only; omega)

omit [Host] in
/-- A `KAt` slice, its bytes copied. -/
theorem sliceK_copy {R : BitVec 64 → Prop} {d d' : DataMem} {a : Nat}
    {xs : List LeanVM.Parameters.K} (h : SliceAt 8 8 (KAt R) d a xs)
    (hag : ∀ i < xs.length, ∀ j < 8, d'.get? (BitVec.ofNat 64 (a + 8 * i) + BitVec.ofNat 64 j) =
      d.get? (BitVec.ofNat 64 (a + 8 * i) + BitVec.ofNat 64 j)) :
    SliceAt 8 8 (KAt fun _ ↦ True) d' a xs :=
  ⟨h.1, h.2.1, h.2.2.1, fun i hi ↦ ProverX64V3Clmul.KeccakGkr.Prove.natAt_copy (h.2.2.2 i hi)
    (hag i hi)⟩

variable {g : Nat → BitVec 64} {st : MachineState}
  {tns : List (BitVec 64 × BitVec 64)} {lines : Nat → BitVec 64 × Nat} {σc : RtState}
  {sl : List (Nat × Nat × DVal)} {m : DataMem}

/-- **The job's memory at the call's entry.** -/
theorem sumsMem_at (he : Entry c) (hA : At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g st)
    (hf : FoldsT c g tns st.data)
    (hr : RunAt c lines (sumsBl c g :: blkF c g tns) (sp1 c) σc st.data)
    (hk : PubKeep K2 c sl st.data m) : SumsMem (y2 c g tns st.data.dmem) m := by
  have hP := hA.p
  have hp883 := hP.p.1.p
  have hlt := nM_lt he
  have hge := nM_ge he
  -- The frame's words.
  have fw : ∀ {o : Nat} {v : Sym}, (⟨0, o, 8, v⟩ : Write) ∈ c1018.words → 104 ≤ o → o + 8 ≤ 312 →
      WordAt m (c.base + BitVec.ofNat 64 o) 8 (v.eval (c1018.envAt k g st.data)).toNat :=
    fun hw h1 h2 ↦ frame_word he hA rfl hr hk hw (by omega) (by omega) (offK2 he (by omega) (.inl h2))
  have fw' : ∀ {o : Nat} {v : Sym}, (⟨0, o, 8, v⟩ : Write) ∈ c1018.words → 320 ≤ o → o + 8 ≤ 2016 →
      WordAt m (c.base + BitVec.ofNat 64 o) 8 (v.eval (c1018.envAt k g st.data)).toNat :=
    fun hw h1 h2 ↦ frame_word he hA rfl hr hk hw (by omega) h2 (offK2 he h2 (.inr h1))
  have hb0 := region0 hA (A := c1018) rfl
  have eptr : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval (c1018.envAt k g st.data) =
      c.base + BitVec.ofNat 64 o := fun o ↦ by
    show (c1018.envAt k g st.data).base 0 + BitVec.ofInt 64 o = _
    rw [Env.base_eq hb0, ofInt_lit]
  have hnS : nS.eval (c1018.envAt k g st.data) = BitVec.ofNat 64 (nM c) := sumsN_eval he hp883.k.g31
  have hn64 : (BitVec.ofNat 64 (nM c)).toNat = nM c := toNat_ofNat_lt (by omega)
  have hgl : (groupsM c).length < 2 ^ 64 := lt_of_le_of_lt hp883.groupsLen.2 (g 100).isLt
  have h102 : (g 102).toNat = (groupsM c).length := by
    rw [hp883.groupsLen.1, toNat_ofNat_lt hgl]
  have a8 : ∀ (o : Nat), c.base + BitVec.ofNat 64 o + 8#64 = c.base + BitVec.ofNat 64 (o + 8) :=
    fun o ↦ add_add_ofNat _ _ _
  have a16 : ∀ (o : Nat), c.base + BitVec.ofNat 64 o + 16#64 = c.base + BitVec.ofNat 64 (o + 16) :=
    fun o ↦ add_add_ofNat _ _ _
  have a24 : ∀ (o : Nat), c.base + BitVec.ofNat 64 o + 24#64 = c.base + BitVec.ofNat 64 (o + 24) :=
    fun o ↦ add_add_ofNat _ _ _
  have a32 : ∀ (o : Nat), c.base + BitVec.ofNat 64 o + 32#64 = c.base + BitVec.ofNat 64 (o + 32) :=
    fun o ↦ add_add_ofNat _ _ _
  -- The run's blocks keep their bytes.
  have hbl : AgreeBl (sumsBl c g :: blkF c g tns) st.data.dmem m := fun b hb i hi ↦
    block_same he hr hk hb (inRange_of_lt _ hi)
  have hblF : AgreeBl (blkF c g tns) st.data.dmem m := hbl.of_sub fun b hb ↦ List.mem_cons_of_mem _ hb
  have h702 : AgreeBl (blk702 c g) st.data.dmem m := hblF.of_sub fun b hb ↦ by simp [blkF, hb]
  have h0 := h702.of_sub (bl := capBl (g 103) (g 104) 8) fun b hb ↦ by simp [blk702, hb]
  have h1 := h702.of_sub (bl := capBl (g 105) (g 106) 8) fun b hb ↦ by simp [blk702, hb]
  have hg := h702.of_sub (bl := capBl (g 101) (g 100) 24) fun b hb ↦ by simp [blk702, hb]
  have hgrM := groupsAt_keep hp883.groups hp883.groupsLen.2 hg fun i hi ↦
    slotsAgree h0 h1 hp883.slots0.2 hp883.slots1.2 _
  obtain ⟨hfl, h107, hfbuf, hfold⟩ := hf.keep (d' := { st.data with dmem := m }) hblF
  refine ⟨?e, ⟨?pr1, ?pr2⟩, ?fr, ⟨?f1, ?f2, ?f3, ?f4, ?f5⟩, ⟨?v1, ?v2, ?v3⟩, ?np, ?npos,
    ⟨?gv1, ?gv2⟩, rfl, ?sps, ?groups, ⟨?fv1, ?fv2⟩, ?tns, ?folds, ?committed, ?buf⟩
  case e =>
    have := fw (o := 184) (v := .ptr 0 (344 : Nat)) (by simp [c1018, base, wordsHead, jobWords])
      (by decide) (by decide)
    rwa [eptr] at this
  case pr1 =>
    have := fw' (o := 344) (v := .ptr 0 (568 : Nat)) (by simp [c1018, base, wordsHead, jobWords])
      (by decide) (by decide)
    rwa [eptr] at this
  case pr2 =>
    show WordAt m (c.base + BitVec.ofNat 64 344 + 8#64) 8 _
    rw [a8]
    have := fw' (o := 352) (v := .ptr 0 (360 : Nat)) (by simp [c1018, base, wordsHead, jobWords])
      (by decide) (by decide)
    rwa [eptr] at this
  case fr =>
    have := fw' (o := 568) (v := .ptr 0 (592 : Nat))
      (by simp [c1018, base, wordsHead, wordsDiv, cloWords]) (by decide) (by decide)
    rwa [eptr] at this
  case f1 =>
    have := fw' (o := 592) (v := .ptr 0 (104 : Nat))
      (by simp [c1018, base, wordsHead, wordsDiv, cloWords]) (by decide) (by decide)
    rwa [eptr] at this
  case f2 =>
    show WordAt m (c.base + BitVec.ofNat 64 592 + 8#64) 8 _
    rw [a8]
    have := fw' (o := 600) (v := .ptr 0 (256 : Nat))
      (by simp [c1018, base, wordsHead, wordsDiv, cloWords]) (by decide) (by decide)
    rwa [eptr] at this
  case f3 =>
    show WordAt m (c.base + BitVec.ofNat 64 592 + 16#64) 8 (g 2).toNat
    rw [a16]
    exact fw' (o := 608) (v := .var 2) (by simp [c1018, base, wordsHead, wordsDiv, cloWords])
      (by decide) (by decide)
  case f4 =>
    show WordAt m (c.base + BitVec.ofNat 64 592 + 24#64) 8 c.committed.size
    rw [a24]
    have := fw' (o := 616) (v := .var 8) (by simp [c1018, base, wordsHead, wordsDiv, cloWords])
      (by decide) (by decide)
    have h8 : (Sym.var 8).eval (c1018.envAt k g st.data) = reg c.m0 .r8 := hA.fixed.regs .r8
    rwa [h8, he.committed.1] at this
  case f5 =>
    show WordAt m (c.base + BitVec.ofNat 64 592 + 32#64) 8 _
    rw [a32]
    have := fw' (o := 624) (v := .ptr 0 (336 : Nat))
      (by simp [c1018, base, wordsHead, wordsDiv, cloWords]) (by decide) (by decide)
    rwa [eptr] at this
  case v1 =>
    exact fw' (o := 360) (v := .var 82) (by simp [c1018, base, wordsHead, wordsDiv, cloWords])
      (by decide) (by decide)
  case v2 =>
    show WordAt m (c.base + BitVec.ofNat 64 360 + 8#64) 8 (min 512 (nM c))
    rw [a8, Nat.min_eq_left hge]
    have := fw' (o := 368) (v := .var 122) (by simp [c1018, base, wordsHead, wordsDiv, cloWords])
      (by decide) (by decide)
    have h122 : (Sym.var 122).eval (c1018.envAt k g st.data) = 512#64 := hP.chunk
    rwa [h122] at this
  case v3 =>
    show WordAt m (c.base + BitVec.ofNat 64 360 + 16#64) 8 (nM c)
    rw [a16]
    have := fw' (o := 376) (v := nS) (by simp [c1018, base, wordsHead, wordsDiv, cloWords])
      (by decide) (by decide)
    rwa [hnS, hn64] at this
  case np =>
    have := fw' (o := 336) (v := nS) (by simp [c1018, base, wordsHead, wordsDiv, words919, words883,
      scanWords]) (by decide) (by decide)
    rwa [hnS, hn64] at this
  case npos => exact nM_pos' (c := c)
  case gv1 =>
    show WordAt m (c.base + BitVec.ofNat 64 104 + 8#64) 8 (g 101).toNat
    rw [a8]
    exact fw (o := 112) (v := .var 101) (by simp [c1018, base, wordsHead, wordsDiv, words919,
      words883, groupWords]) (by decide) (by decide)
  case gv2 =>
    show WordAt m (c.base + BitVec.ofNat 64 104 + 16#64) 8 (groupsM c).length
    rw [a16]
    have := fw (o := 120) (v := .var 102) (by simp [c1018, base, wordsHead, wordsDiv, words919,
      words883, groupWords]) (by decide) (by decide)
    rwa [show (Sym.var 102).eval (c1018.envAt k g st.data) = g 102 from rfl, h102] at this
  case sps => exact (List.length_map _).trans (List.length_range)
  case groups =>
    have hgA : AgreeOn st.data.dmem m (g 101) (24 * (groupsM c).length) :=
      agreeOn_capBl hg hp883.groupsLen.2
    refine ⟨hgrM.1, fun i (hi : i < (groupsM c).length) ↦ ?_⟩
    obtain ⟨sp, o, -, -, u0, u1, u2, u3⟩ := hgrM.2 i hi
    have u1' : UsizeAt st.data.dmem (g 101 + BitVec.ofNat 64 (24 * i + 8)) sp.toNat :=
      usizeAt_keep u1 fun j hj ↦ ((hgA.sub (o := 24 * i + 8) (m := 8) (by omega)) j hj).symm
    have hspi : (y2 c g tns st.data.dmem).sps.getD i 0 = sp := by
      show ((List.range (groupsM c).length).map (spOf g st.data.dmem)).getD i 0 = sp
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      exact ProverX64V3Clmul.Pool.GPowers.ofNat_wordOf (wordAt_of_usizeAt u1')
    have hgi : (groupsM c).getD i (0, []) = (groupsM c)[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    show UsizeAt m (g 101 + _) ((groupsM c).getD i (0, [])).1 ∧
      UsizeAt m (g 101 + _) ((y2 c g tns st.data.dmem).sps.getD i 0).toNat ∧
      UsizeAt m (g 101 + _) ((groupsM c).getD i (0, [])).2.length ∧
      UsizesAt m ((y2 c g tns st.data.dmem).sps.getD i 0) ((groupsM c).getD i (0, [])).2
    rw [hspi, hgi]
    exact ⟨u0, u1, u2, u3⟩
  case fv1 =>
    show WordAt m (c.base + BitVec.ofNat 64 256 + 8#64) 8 (g 108).toNat
    rw [a8]
    exact fw (o := 264) (v := .var 108) (by simp [c1018, base, wordsHead, wordsDiv, words919,
      foldsWords2]) (by decide) (by decide)
  case fv2 =>
    show WordAt m (c.base + BitVec.ofNat 64 256 + 16#64) 8 (groupsM c).length
    rw [a16]
    have := fw (o := 272) (v := .var 102) (by simp [c1018, base, wordsHead, wordsDiv, words919,
      foldsWords2]) (by decide) (by decide)
    rwa [show (Sym.var 102).eval (c1018.envAt k g st.data) = g 102 from rfl, h102] at this
  case tns => exact hfl
  case folds =>
    refine ⟨hfbuf, fun i (hi : i < (groupsM c).length) ↦ ?_⟩
    have hi' : i < tns.length := by rw [hfl]; exact hi
    have hgi : (groupsM c).getD i (0, []) = (groupsM c)[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    have hti : tns.getD i (0, 0) = tns[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
    show FoldAt m (g 108 + _) (rowM c ((groupsM c).getD i (0, []))) (tns.getD i (0, 0)).1
      (tns.getD i (0, 0)).2
    rw [hgi, hti]
    exact hfold i hi hi'
  case committed =>
    have hc := he.committed.2
    have h2 : g 2 = reg c.m0 .rcx := hA.fixed.regs .rcx
    show SliceAt 8 8 (KAt fun _ ↦ True) m (g 2).toNat c.committed.toList
    rw [h2]
    refine sliceK_copy hc fun i hi j hj ↦ ?_
    obtain ⟨-, hby, hR⟩ := hc.2.2.2 i hi
    have hj' : j < (ProverAsm.Statement.leBytes 8 (c.committed.toList[i].lane.toNat)).length := by
      simp [ProverAsm.Statement.leBytes]; exact hj
    have hRd := hR j hj'
    have hmap : (c.m0.dmem.get? (ProverAsm.Statement.at'
        (BitVec.ofNat 64 ((reg c.m0 .rcx).toNat + 8 * i)) j)).isSome := by
      rw [hby j hj']; rfl
    exact (rd_same he hr hk hRd hmap).trans (hr.rd_get he hRd hmap)
  case buf =>
    have hnw := hr.blockNw (List.mem_cons_self (a := sumsBl c g))
    refine ⟨fun i hi ↦ ?_, hnw⟩
    simp only [List.length_replicate] at hi
    have hb := block_same he hr hk List.mem_cons_self (inRange_of_lt (sumsBl c g).1 hi)
    refine (hb.trans (hP.p.2 i hi)).trans ?_
    simp

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.sumsMem_at

end ProverX64V3Clmul.KeccakGkr.Prove
