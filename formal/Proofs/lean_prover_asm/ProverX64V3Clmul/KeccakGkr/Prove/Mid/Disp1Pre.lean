module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Head
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispPre

/-!
# `map_collect`'s `BitFold`s dispatch: the calls' precondition (x86-64)

`pre1_at`: at `drain`'s or the trampoline's entry `m` (RSP `8` into the frame's region), memory
changed from the head's `d0` (at `c746`) only as the publication changes it (`PubKeep`), the job's
memory and runtime hold (`Pre1`): the job's environment words in the frame, the groups and their
slots, the weight slices, the buffer; the runtime's state, the workers' scratches; the job's bytes,
the callee's stack and the buffer apart as `FoldsMemPre` asks.

Three kinds of byte make up the job's (`FoldsJ`): the frame's (on the call's stack), the run's
blocks' (the groups, the slots, `committed_weights`, the buffer) and the read bytes
(`block_weights`). Each keeps its value from `d0` to `m` and is off the runtime's state
(`frame_off`, `block_off'`, `rd_off`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement (SliceAt F192At)
open ProverAsm.Statement.Commit (UsizeAt)
open ProverX64V3Clmul.Mle.FillTab (Disp)

/-! ## The site's slots -/

public section

variable [Host] {c : Call}

/-- `kitK1`'s slots are region `0`'s `48`–`56`, `64`–`72`, `72`–`76`: a frame byte below `48` or from
`76` is in none. -/
theorem offSlots_K1 (he : Entry c) {o : Nat} (ho : o < 2016) (h : o < 48 ∨ 76 ≤ o) :
    OffSlots kitK1 c o := by
  unfold OffSlots
  intro s hs
  simp only [kitK1, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact offSlot_of he ho (by decide) (by dsimp only; omega)
  · exact offSlot_of he ho (by decide) (by dsimp only; omega)
  · exact offSlot_of he ho (by decide) (by dsimp only; omega)

end

/-! ## The buffer's block -/

public section

variable [Host] {c : Call} {g : Nat → BitVec 64} {d : MachineData}

/-- The groups' count, ghost `102`. -/
theorem g102_toNat (h : P702 c g d) : (g 102).toNat = nG c := by
  rw [h.groupsLen.1, toNat_ofNat_lt (nG_lt h)]

/-- **The buffer's block**, with a group: `56` bytes a group from `g 108`. -/
theorem buf_mem (h : P731 c g d) (hn : nG c ≠ 0) : (g 108, 56 * nG c) ∈ bufBl g := by
  have hn64 := nG_lt h.p
  have hcap : BitVec.ofNat 64 (nG c) ≠ 0 := fun h0 ↦ hn (by
    have := congrArg BitVec.toNat h0
    rwa [toNat_ofNat_lt hn64] at this)
  simp only [bufBl, capBl, h.cap, hcap, ↓reduceIte, toNat_ofNat_lt hn64, List.mem_singleton]

/-- A byte of the buffer is a byte of a block of the run (`blk731`). -/
theorem buf_byte (h : P731 c g d) {p : BitVec 64} (hp : InRange (g 108) (56 * nG c) p) :
    nG c ≠ 0 ∧ (g 108, 56 * nG c) ∈ blk731 c g := by
  have hn : nG c ≠ 0 := fun h0 ↦ by
    rw [h0] at hp
    unfold InRange at hp
    omega
  exact ⟨hn, List.mem_append_right _ (buf_mem h hn)⟩

end

/-! ## The job's memory at the call's entry -/

public section

variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64} {st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {σc : RtState} {sl : List (Nat × Nat × DVal)} {m : DataMem}

/-- The `8` bytes of a frame word from region `0`'s `o`, `76 ≤ o`, miss `kitK1`'s slots. -/
theorem offK1 (he : Entry c) {o : Nat} (h76 : 76 ≤ o) (ho : o + 8 ≤ 2016) :
    ∀ i < 8, OffSlots kitK1 c (o + i) := fun _ _ ↦ offSlots_K1 he (by omega) (.inr (by omega))

/-- **The job's memory at the call's entry** (`FoldsMem`): the environment's words in the frame
(`frame_ptr`, `frame_var`, off the site's slots), the groups and their slots and
`committed_weights` (bytes of the run's blocks, `block_same`), `block_weights` (read bytes,
`rd_same`), the buffer a block of the run. -/
theorem foldsMem_at (he : Entry c) (hA : At2 k c.m0 2008 (Out c) NoH c746 (P746 c) g st)
    (hr : RunAt c lines (blk731 c g) (sp1 c) σc st.data) (hk : PubKeep kitK1 c sl st.data m) :
    FoldsMem (yOf c g st.data.dmem) m := by
  have hP := hA.p.p.p
  have hp := hP.p
  have fptr : ∀ {o o' : Nat}, (⟨0, o, 8, .ptr 0 (o' : Int)⟩ : Write) ∈ c746.words → 76 ≤ o →
      o + 8 ≤ 2016 →
      WordAt m (c.base + BitVec.ofNat 64 o) 8 (c.base + BitVec.ofNat 64 o').toNat :=
    fun hw h1 h2 ↦ frame_ptr he hA rfl hr hk hw (by omega) h2 (offK1 he h1 h2)
  have fvar : ∀ {o j : Nat}, (⟨0, o, 8, .var j⟩ : Write) ∈ c746.words → 76 ≤ o →
      o + 8 ≤ 2016 → WordAt m (c.base + BitVec.ofNat 64 o) 8 (g j).toNat :=
    fun hw h1 h2 ↦ frame_var he hA rfl hr hk hw (by omega) h2 (offK1 he h1 h2)
  have hbl : AgreeBl (blk731 c g) st.data.dmem m := fun b hb i hi ↦
    block_same he hr hk hb (inRange_of_lt _ hi)
  have h702 : AgreeBl (blk702 c g) st.data.dmem m :=
    hbl.of_sub fun b hb ↦ List.mem_append_left _ hb
  have h0 := h702.of_sub (bl := capBl (g 103) (g 104) 8) fun b hb ↦ by simp [blk702, hb]
  have h1 := h702.of_sub (bl := capBl (g 105) (g 106) 8) fun b hb ↦ by simp [blk702, hb]
  have hg := h702.of_sub (bl := capBl (g 101) (g 100) 24) fun b hb ↦ by simp [blk702, hb]
  have hcw := h702 (g 61, 24 * (g 60).toNat) (by simp [blk702])
  have hgrM := groupsAt_keep hp.groups hp.groupsLen.2 hg fun i hi ↦
    slotsAgree h0 h1 hp.slots0.2 hp.slots1.2 _
  have a8 : ∀ o : Nat, c.base + BitVec.ofNat 64 o + 8#64 = c.base + BitVec.ofNat 64 (o + 8) :=
    fun o ↦ add_add_ofNat _ _ _
  have a16 : ∀ o : Nat, c.base + BitVec.ofNat 64 o + 16#64 = c.base + BitVec.ofNat 64 (o + 16) :=
    fun o ↦ add_add_ofNat _ _ _
  refine ⟨?e, ⟨?c1, ?c2⟩, ?bp, ⟨?f1, ?f2⟩, ⟨?gv1, ?gv2⟩, by simp [yOf], ?groups, ?wts, ?buf⟩
  case e =>
    exact fptr (o := 344) (o' := 256) (by simp [c746, base, d2Words, bufWords]) (by decide)
      (by decide)
  case c1 =>
    exact fptr (o := 256) (o' := 184) (by simp [c746, base, d2Words, bufWords]) (by decide)
      (by decide)
  case c2 =>
    show WordAt m (c.base + BitVec.ofNat 64 256 + 8#64) 8 _
    rw [a8]
    exact fptr (o := 264) (o' := 192) (by simp [c746, base, d2Words, bufWords]) (by decide)
      (by decide)
  case bp =>
    exact fvar (o := 184) (j := 108) (by simp [c746, base, d2Words, bufWords]) (by decide)
      (by decide)
  case f1 =>
    exact fptr (o := 192) (o' := 104) (by simp [c746, base, d2Words, d1Words, capWords])
      (by decide) (by decide)
  case f2 =>
    show WordAt m (c.base + BitVec.ofNat 64 192 + 8#64) 8 _
    rw [a8]
    exact fptr (o := 200) (o' := 1048) (by simp [c746, base, d2Words, d1Words, capWords])
      (by decide) (by decide)
  case gv1 =>
    show WordAt m (c.base + BitVec.ofNat 64 104 + 8#64) 8 (g 101).toNat
    rw [a8]
    exact fvar (o := 112) (j := 101) (by simp [c746, base, d2Words, d1Words, groupWords])
      (by decide) (by decide)
  case gv2 =>
    show WordAt m (c.base + BitVec.ofNat 64 104 + 16#64) 8 (groupsM c).length
    rw [a16]
    have := fvar (o := 120) (j := 102) (by simp [c746, base, d2Words, d1Words, groupWords])
      (by decide) (by decide)
    rwa [g102_toNat hp] at this
  case groups =>
    refine ⟨hgrM.1, fun i hi ↦ ?_⟩
    have hi' : i < (groupsM c).length := hi
    obtain ⟨sp, o, hsp, ho, u0, u1, u2, u3⟩ := hgrM.2 i hi'
    -- the slots' pointer `spOf` reads at the head is the one at the entry
    have hsp8 : AgreeOn m st.data.dmem (g 101 + BitVec.ofNat 64 (24 * i + 8)) 8 := fun j hj ↦
      (((agreeOn_capBl hg hp.groupsLen.2).sub (o := 24 * i + 8) (by omega)) j hj).symm
    have hspi : (yOf c g st.data.dmem).sps.getD i 0 = sp := by
      simp only [yOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi',
        Option.map_some, Option.getD_some, spOf]
      exact ProverX64V3Clmul.Pool.GPowers.ofNat_wordOf (wordAt_of_usizeAt (usizeAt_keep u1 hsp8))
    have hgi : (groupsM c).getD i (0, []) = (groupsM c)[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    show UsizeAt m (g 101 + _) ((groupsM c).getD i (0, [])).1 ∧
      UsizeAt m (g 101 + _) ((yOf c g st.data.dmem).sps.getD i 0).toNat ∧
      UsizeAt m (g 101 + _) ((groupsM c).getD i (0, [])).2.length ∧
      UsizesAt m ((yOf c g st.data.dmem).sps.getD i 0) ((groupsM c).getD i (0, [])).2
    rw [hspi, hgi]
    exact ⟨u0, u1, u2, u3⟩
  case wts =>
    refine ⟨rfl, rfl, fun j hj ↦ ?_⟩
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · have hl : (cwM c).size < 2 ^ 64 := by have := hp.cwLen.2; omega
      refine ⟨?_, ?_, ?_⟩
      · show WordAt m (c.base + BitVec.ofNat 64 1048 + BitVec.ofNat 64 (16 * 0)) 8 (g 61).toNat
        rw [add_add_ofNat]
        exact fvar (o := 1048 + 16 * 0) (j := 61)
          (by simp [c746, base, d2Words, d1Words, scanWords]) (by decide) (by decide)
      · show WordAt m (c.base + BitVec.ofNat 64 1048 + BitVec.ofNat 64 (16 * 0 + 8)) 8
          (cwM c).size
        rw [add_add_ofNat]
        have := fvar (o := 1048 + (16 * 0 + 8)) (j := 62)
          (by simp [c746, base, d2Words, d1Words, scanWords]) (by decide) (by decide)
        rwa [hp.cwLen.1, toNat_ofNat_lt hl] at this
      · show SliceAt 24 8 (F192At fun _ ↦ True) m (g 61).toNat (cwM c).toList
        exact sliceE_keepCap hp.cw (by simpa using hp.cwLen.2.1) hcw
    · have hl : c.output.blockWeights.size < 2 ^ 64 := by
        have := hp.bw.2.2.1
        simp only [Array.length_toList] at this
        omega
      refine ⟨?_, ?_, ?_⟩
      · show WordAt m (c.base + BitVec.ofNat 64 1048 + BitVec.ofNat 64 (16 * 1)) 8 (g 54).toNat
        rw [add_add_ofNat]
        exact fvar (o := 1048 + 16 * 1) (j := 54)
          (by simp [c746, base, d2Words, d1Words, scanWords]) (by decide) (by decide)
      · show WordAt m (c.base + BitVec.ofNat 64 1048 + BitVec.ofNat 64 (16 * 1 + 8)) 8
          c.output.blockWeights.size
        rw [add_add_ofNat]
        have := fvar (o := 1048 + (16 * 1 + 8)) (j := 55)
          (by simp [c746, base, d2Words, d1Words, scanWords]) (by decide) (by decide)
        rwa [hp.bwLen, toNat_ofNat_lt hl] at this
      · show SliceAt 24 8 (F192At fun _ ↦ True) m (g 54).toNat c.output.blockWeights.toList
        refine sliceE_keep hp.bw fun i hi ↦ ?_
        obtain ⟨hm, hR⟩ := sliceE_byte hp.bw hi
        rw [rd_same he hr hk hR hm, hr.rd_get he hR hm]
  case buf =>
    refine ⟨fun i hi ↦ ?_, hP.nw⟩
    have hi' : i < 56 * nG c := hi
    have hin : InRange (g 108) (56 * nG c) (g 108 + BitVec.ofNat 64 i) := inRange_of_lt _ hi'
    obtain ⟨-, hb⟩ := buf_byte hP hin
    show (m.get? (g 108 + BitVec.ofNat 64 i)).isSome
    rw [block_same he hr hk hb hin]
    exact (hr.block_off hb hin).2

omit [Host] in
/-- The job's bytes are the bytes it reads and the buffer. -/
theorem foldsJ_cases {y : FoldsLayout} {p : BitVec 64} (h : FoldsJ y p) :
    FoldsR y p ∨ InRange y.buf (56 * y.n) p := by
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))
  · exact .inr h

/-- **A byte the job reads**: a frame byte from region `0`'s `104` (the environment's words, the
weight slices' fat pointers), a byte of a block of the run (the groups, the slots,
`committed_weights`), or a read byte of the entry (`block_weights`). -/
theorem foldsR_cases (hP : P731 c g st.data) {p : BitVec 64}
    (h : FoldsR (yOf c g st.data.dmem) p) :
    (∃ o, 104 ≤ o ∧ o < 1080 ∧ p = c.base + BitVec.ofNat 64 o) ∨
      (∃ b ∈ blk702 c g, InRange b.1 b.2 p) ∨ (c.Rd p ∧ (c.m0.dmem.get? p).isSome) := by
  have hp := hP.p
  have fr : ∀ {a n : Nat}, 104 ≤ a → a + n ≤ 1080 → InRange (c.base + BitVec.ofNat 64 a) n p →
      (∃ o, 104 ≤ o ∧ o < 1080 ∧ p = c.base + BitVec.ofNat 64 o) := fun h1 h2 hp ↦ by
    obtain ⟨j, hj, rfl⟩ := off_of_inRange hp
    exact ⟨_, by omega, by omega, rfl⟩
  rcases h with h | h | h | h | h | h | ⟨i, hi, h⟩ | h | ⟨j, hj, h⟩
  · exact .inl (fr (a := 344) (by decide) (by decide) h)
  · exact .inl (fr (a := 256) (by decide) (by decide) h)
  · exact .inl (fr (a := 184) (by decide) (by decide) h)
  · exact .inl (fr (a := 192) (by decide) (by decide) h)
  · exact .inl (fr (a := 104) (by decide) (by decide) h)
  · -- the groups' buffer
    change InRange (g 101) (24 * (groupsM c).length) p at h
    obtain ⟨b, hb, hin⟩ := capBl_byte (size := 24) hp.groupsLen.2 (le_refl _) h
    exact .inr (.inl ⟨b, by simp [blk702, hb], hin⟩)
  · -- a group's slots
    have hi' : i < (groupsM c).length := hi
    obtain ⟨sp, o, hsp, ho, -, d1, -, -⟩ := hp.groups.2 i hi'
    beta_reduce at ho
    have hspi : (yOf c g st.data.dmem).sps.getD i 0 = sp := by
      simp only [yOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi',
        Option.map_some, Option.getD_some, spOf]
      exact ProverX64V3Clmul.Pool.GPowers.ofNat_wordOf (wordAt_of_usizeAt d1)
    have hgi : (groupsM c).getD i (0, []) = (groupsM c)[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    change InRange ((yOf c g st.data.dmem).sps.getD i 0)
      (8 * ((groupsM c).getD i (0, [])).2.length) p at h
    rw [hspi, hgi, hsp] at h
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
    rw [add_add_ofNat] at *
    have hin : InRange (slotsBuf g (groupsM c)[i].1) (8 * (slotsM c (groupsM c)[i].1).length)
        (slotsBuf g (groupsM c)[i].1 + BitVec.ofNat 64 (8 * o + j)) := inRange_of_lt _ (by omega)
    unfold slotsBuf at hin ⊢
    split at hin
    · rename_i hk0
      rw [hk0] at hin
      simp only [hk0, ↓reduceIte]
      obtain ⟨b, hb, hin'⟩ := capBl_byte (size := 8) hp.slots0.2 (le_refl _) hin
      exact .inr (.inl ⟨b, by simp [blk702, hb], hin'⟩)
    · rename_i hk0
      simp only [hk0, ↓reduceIte]
      rcases (show (groupsM c)[i].1 = 1 ∨ 2 ≤ (groupsM c)[i].1 by omega) with hk1 | hk2
      · rw [hk1] at hin
        obtain ⟨b, hb, hin'⟩ := capBl_byte (size := 8) hp.slots1.2 (le_refl _) hin
        exact .inr (.inl ⟨b, by simp [blk702, hb], hin'⟩)
      · rw [slotsM_ge2 hk2] at hin
        unfold InRange at hin
        simp at hin
  · exact .inl (fr (a := 1048) (by decide) (by decide) h)
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · -- `committed_weights`, in its block
      change InRange (g 61) (24 * (cwM c).size) p at h
      have hl := hp.cwLen.2.1
      exact .inr (.inl ⟨(g 61, 24 * (g 60).toNat), by simp [blk702],
        by show InRange (g 61) (24 * (g 60).toNat) p; unfold InRange at h ⊢; omega⟩)
    · -- `block_weights`, read bytes
      change InRange (g 54) (24 * c.output.blockWeights.size) p at h
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
      have := sliceE_byte hp.bw (i := i) (by simpa using hi)
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      exact .inr (.inr ⟨this.2, this.1⟩)

/-- **The calls' precondition at the call's entry** `m`, RSP `8` into the frame's region, `S`
bytes of stack within the call's, memory as the publication left it from the head (`PubKeep`). -/
theorem pre1_at (he : Entry c) (hA : At2 k c.m0 2008 (Out c) NoH c746 (P746 c) g st)
    (hr : RunAt c lines (blk731 c g) (sp1 c) σc st.data) {m : MachineData}
    (hk : PubKeep kitK1 c sl st.data m.dmem) (hrsp : rspOf m = c.base + 8#64) {S : Nat}
    (hS : S + 8 ≤ c.S) : Pre1 S c (yOf c g st.data.dmem) st.data σc lines m := by
  have hP := hA.p.p.p
  have hdj := List.pairwise_append.mp hP.run.2.2
  obtain ⟨h1, h2, h3, h4, hn, hS8⟩ := he.rsp_toNat
  have hJ : ∀ p, FoldsJ (yOf c g st.data.dmem) p →
      (∃ o, 104 ≤ o ∧ o < 1080 ∧ p = c.base + BitVec.ofNat 64 o) ∨
      (∃ b ∈ blk731 c g, InRange b.1 b.2 p) ∨ (c.Rd p ∧ (c.m0.dmem.get? p).isSome) :=
    fun p hp ↦ by
    rcases foldsJ_cases hp with h | h
    · rcases foldsR_cases hP h with h | ⟨b, hb, hin⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨b, List.mem_append_left _ hb, hin⟩)
      · exact .inr (.inr h)
    · exact .inr (.inl ⟨_, (buf_byte hP h).2, h⟩)
  refine ⟨⟨foldsMem_at he hA hr hk, hk.rtAt he hr, hk.tls he hr, fun p hp ↦ ?_,
    fun p hp hj ↦ ?_, fun p hb hR ↦ ?_⟩, hk.kept⟩
  · rcases hp with hj | hs
    · rcases hJ p hj with ⟨o, -, ho, rfl⟩ | ⟨b, hb, hin⟩ | ⟨hRd, hm⟩
      · exact frame_off he hr (he.frame_stack (by omega))
      · exact block_off' hr hb hin
      · exact rd_off he hr hRd hm
    · exact frame_off he hr (stack_entry he hrsp hS hs).1
  · obtain ⟨hst, hlt⟩ := stack_entry he hrsp hS hp
    rcases hJ p hj with ⟨o, ho1, ho, rfl⟩ | ⟨b, hb, hin⟩ | ⟨hRd, -⟩
    · rw [toNat_add_ofNat _ _ (by omega)] at hlt
      omega
    · exact he.block_not_stack hr hb hin hst
    · exact (he.rd _ hRd).2.1 hst
  · -- the buffer: a block of the run, apart from the others, off the frame and the read bytes
    change InRange (g 108) (56 * nG c) p at hb
    obtain ⟨hn0, hbuf⟩ := buf_byte hP hb
    rcases foldsR_cases hP hR with ⟨o, -, ho, rfl⟩ | ⟨b, hb', hin⟩ | ⟨hRd, hm⟩
    · exact he.block_not_stack hr hbuf hb (he.frame_stack (by omega))
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (hdj.2.2 b hb' _ (buf_mem hP hn0))
        (hr.blockNw (List.mem_append_left _ hb')) (hr.blockNw hbuf) hb hin
    · rcases (hr.blocks _ hbuf).2 p hb with h | h | h
      · exact (he.rd p hRd).1 h
      · exact not_unm_of_isSome hm h
      · exact (he.oldLine_off h).2.2.1 hRd

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.pre1_at

end ProverX64V3Clmul.KeccakGkr.Prove
