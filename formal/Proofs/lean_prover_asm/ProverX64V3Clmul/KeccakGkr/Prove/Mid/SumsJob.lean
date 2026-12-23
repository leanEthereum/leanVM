module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsMemAt

/-!
# `step_sums`' sums job: its bytes, and the calls' precondition (x86-64)

- `sumsR_cases`: a byte the job reads is a frame byte from region `0`'s `104` (the environment's
  words), a byte of a block of the run (the groups, the slots, the folds and their blocks), or a read
  byte (`committed`);
- `pre2_at`: at `drain`'s or the trampoline's entry, `Pre2` (`SumsMemPre`): the job's memory
  (`sumsMem_at`), the runtime and the scratches (`PubKeep.rtAt`, `PubKeep.tls`), the job's bytes and
  the callee's stack off the runtime's state, the callee's stack none of the job's bytes, the buffer
  none of the bytes the job reads.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement (SliceAt KAt NatAt)
open ProverAsm.Statement.Commit (UsizeAt)

public section

/-- A byte in `n` bytes of a `capBl` block of `size`-byte entries, `len ≤ cap` of them, is in the
block. -/
theorem capBl_byte {a cap : BitVec 64} {size len : Nat} (hl : len ≤ cap.toNat) {p : BitVec 64}
    {n : Nat} (hn : n ≤ size * len) (hp : InRange a n p) : ∃ b ∈ capBl a cap size, InRange b.1 b.2 p := by
  unfold capBl
  by_cases h0 : cap = 0
  · subst h0
    have hl0 : len = 0 := Nat.le_zero.mp (by simpa using hl)
    unfold InRange at hp
    have : size * len = 0 := by rw [hl0, Nat.mul_zero]
    omega
  · simp only [h0, ↓reduceIte, List.mem_singleton, exists_eq_left]
    unfold InRange at hp ⊢
    have : size * len ≤ size * cap.toNat := Nat.mul_le_mul_left _ hl
    omega

variable [Host] {c : Call} {g : Nat → BitVec 64} {tns : List (BitVec 64 × BitVec 64)}
  {d0 : MachineData}

/-- **A byte the job reads**: a frame byte from region `0`'s `104`, a byte of a block of the run,
or a read byte of the entry. -/
theorem sumsR_cases (he : Entry c) (hp883 : P883 c g d0) (hf : FoldsT c g tns d0)
    (h2 : g 2 = reg c.m0 .rcx) {p : BitVec 64}
    (h : SumsR (y2 c g tns d0.dmem) p) :
    (∃ o, 104 ≤ o ∧ o < 640 ∧ p = c.base + BitVec.ofNat 64 o) ∨
      (∃ b ∈ blkF c g tns, InRange b.1 b.2 p) ∨ (c.Rd p ∧ (c.m0.dmem.get? p).isSome) := by
  have fr : ∀ {a n : Nat}, 104 ≤ a → a + n ≤ 640 → InRange (c.base + BitVec.ofNat 64 a) n p →
      (∃ o, 104 ≤ o ∧ o < 640 ∧ p = c.base + BitVec.ofNat 64 o) := fun h1 h2 hp ↦ by
    obtain ⟨j, hj, rfl⟩ := off_of_inRange hp
    exact ⟨_, by omega, by omega, rfl⟩
  have in702 : ∀ {b}, b ∈ blk702 c g → b ∈ blkF c g tns := fun hb ↦
    List.mem_append_left _ (List.mem_append_left _ hb)
  rcases h with h | h | h | h | h | h | h | h | ⟨i, hi, h⟩ | h | h | ⟨b, hb, h⟩ | h
  · exact .inl (fr (a := 184) (by decide) (by decide) h)
  · exact .inl (fr (a := 344) (by decide) (by decide) h)
  · exact .inl (fr (a := 568) (by decide) (by decide) h)
  · exact .inl (fr (a := 592) (by decide) (by decide) h)
  · exact .inl (fr (a := 360) (by decide) (by decide) h)
  · exact .inl (fr (a := 336) (by decide) (by decide) h)
  · exact .inl (fr (a := 104) (by decide) (by decide) h)
  · -- the groups' buffer
    change InRange (g 101) (24 * (groupsM c).length) p at h
    obtain ⟨b, hb, hin⟩ := capBl_byte (size := 24) hp883.groupsLen.2 (le_refl _) h
    exact .inr (.inl ⟨b, in702 (by simp only [blk702, List.mem_append, List.mem_cons]; simp [hb]),
      hin⟩)
  · -- a group's slots
    have hi' : i < (groupsM c).length := hi
    obtain ⟨sp, o, hsp, ho, -, d1, -, -⟩ := hp883.groups.2 i hi'
    have ho' : o + (groupsM c)[i].2.length ≤ (slotsM c (groupsM c)[i].1).length := ho
    have hspi : (y2 c g tns d0.dmem).sps.getD i 0 = sp := by
      show ((List.range (groupsM c).length).map (spOf g d0.dmem)).getD i 0 = sp
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi']
      exact ProverX64V3Clmul.Pool.GPowers.ofNat_wordOf (wordAt_of_usizeAt d1)
    have hgi : (groupsM c).getD i (0, []) = (groupsM c)[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
    change InRange ((y2 c g tns d0.dmem).sps.getD i 0) (8 * ((groupsM c).getD i (0, [])).2.length) p
      at h
    rw [hspi, hgi, hsp] at h
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
    rw [add_add_ofNat]
    have hin : InRange (slotsBuf g (groupsM c)[i].1) (8 * (slotsM c (groupsM c)[i].1).length)
        (slotsBuf g (groupsM c)[i].1 + BitVec.ofNat 64 (8 * o + j)) := inRange_of_lt _ (by omega)
    by_cases hk0 : (groupsM c)[i].1 = 0
    · have hsb : slotsBuf g (groupsM c)[i].1 = g 103 := by simp [slotsBuf, hk0]
      rw [hsb, hk0] at hin
      rw [hsb]
      obtain ⟨b, hb, hin'⟩ := capBl_byte (size := 8) hp883.slots0.2 (le_refl _) hin
      exact .inr (.inl ⟨b, in702 (by simp only [blk702, List.mem_append, List.mem_cons]; simp [hb]),
        hin'⟩)
    · have hsb : slotsBuf g (groupsM c)[i].1 = g 105 := by simp [slotsBuf, hk0]
      rcases (show (groupsM c)[i].1 = 1 ∨ 2 ≤ (groupsM c)[i].1 by omega) with hk1 | hk2
      · rw [hsb, hk1] at hin
        rw [hsb]
        obtain ⟨b, hb, hin'⟩ := capBl_byte (size := 8) hp883.slots1.2 (le_refl _) hin
        exact .inr (.inl ⟨b, in702 (by simp only [blk702, List.mem_append, List.mem_cons]; simp [hb]),
          hin'⟩)
      · rw [slotsM_ge2 hk2] at hin
        unfold InRange at hin
        simp at hin
  · exact .inl (fr (a := 256) (by decide) (by decide) h)
  · -- the folds' buffer
    have hl : (groupsM c).length ≤ (g 107).toNat := by
      have hgl : (groupsM c).length < 2 ^ 64 := lt_of_le_of_lt hp883.groupsLen.2 (g 100).isLt
      rw [hf.2.1, toNat_ofNat_lt hgl]
    change InRange (g 108) (56 * (groupsM c).length) p at h
    obtain ⟨b, hb, hin⟩ := capBl_byte (size := 56) hl (le_refl _) h
    exact .inr (.inl ⟨b, List.mem_append_left _ (List.mem_append_right _ hb), hin⟩)
  · exact .inr (.inl ⟨b, List.mem_append_right _ hb, h⟩)
  · -- `committed`
    obtain ⟨-, -, -, hel⟩ := he.committed.2
    change InRange (g 2) (8 * c.committed.size) p at h
    rw [h2] at h
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
    have hi : j / 8 < c.committed.toList.length := by simp; omega
    obtain ⟨-, hby, hR⟩ := hel (j / 8) hi
    have hj8 : j % 8 < (ProverAsm.Statement.leBytes 8 (c.committed.toList[j / 8].lane.toNat)).length := by
      simp [ProverAsm.Statement.leBytes]; omega
    have e : ProverAsm.Statement.at' (BitVec.ofNat 64 ((reg c.m0 .rcx).toNat + 8 * (j / 8))) (j % 8) =
        reg c.m0 .rcx + BitVec.ofNat 64 j := by
      show BitVec.ofNat 64 _ + BitVec.ofNat 64 _ = _
      rw [← BitVec.ofNat_add, show (reg c.m0 .rcx).toNat + 8 * (j / 8) + j % 8 =
        (reg c.m0 .rcx).toNat + j by omega, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine .inr (.inr ⟨e ▸ hR (j % 8) hj8, ?_⟩)
    have := hby (j % 8) hj8
    simp only [ProverAsm.Statement.at'] at e
    rw [← e, this]
    rfl

variable {k : Nat}

/-- **The calls' precondition at the call's entry** `m`, RSP `8` into the frame's region, `S`
bytes of stack within the call's, memory as the publication left it (`PubKeep`). -/
theorem pre2_at (he : Entry c) {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g st) (hf : FoldsT c g tns st.data)
    {lines : Nat → BitVec 64 × Nat} {σc : RtState}
    (hr : RunAt c lines (sumsBl c g :: blkF c g tns) (sp1 c) σc st.data)
    (hdj : (sumsBl c g :: blkF c g tns).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    {sl : List (Nat × Nat × DVal)} {m : MachineData} (hk : PubKeep K2 c sl st.data m.dmem)
    (hrsp : rspOf m = c.base + 8#64) {S : Nat} (hS : S + 8 ≤ c.S) :
    Pre2 S c (y2 c g tns st.data.dmem) σc lines m := by
  have hp883 := hA.p.p.1.p
  have h2 : g 2 = reg c.m0 .rcx := hA.fixed.regs .rcx
  obtain ⟨h1, h2', h3, h4, hn, hS8⟩ := he.rsp_toNat
  have hbuf : sumsBl c g ∈ sumsBl c g :: blkF c g tns := List.mem_cons_self
  have hJ : ∀ p, SumsJ (y2 c g tns st.data.dmem) p →
      (∃ o, 104 ≤ o ∧ o < 640 ∧ p = c.base + BitVec.ofNat 64 o) ∨
      (∃ b ∈ sumsBl c g :: blkF c g tns, InRange b.1 b.2 p) ∨
      (c.Rd p ∧ (c.m0.dmem.get? p).isSome) := fun p hp ↦ by
    rcases hp with h | h
    · rcases sumsR_cases he hp883 hf h2 h with h | ⟨b, hb, hin⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨b, List.mem_cons_of_mem _ hb, hin⟩)
      · exact .inr (.inr h)
    · exact .inr (.inl ⟨_, hbuf, h⟩)
  refine ⟨sumsMem_at he hA hf hr hk, hk.rtAt he hr, hk.tls he hr, fun p hp ↦ ?_, fun p hp hj ↦ ?_,
    fun p hb hR ↦ ?_⟩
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
  · rcases sumsR_cases he hp883 hf h2 hR with ⟨o, -, ho, rfl⟩ | ⟨b, hb', hin⟩ | ⟨hRd, hm⟩
    · exact he.block_not_stack hr hbuf hb (he.frame_stack (by omega))
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart ((List.pairwise_cons.mp hdj).1 b hb')
        (hr.blockNw hbuf) (hr.blockNw (List.mem_cons_of_mem _ hb')) hin
        (hb : InRange (sumsBl c g).1 (sumsBl c g).2 p)
    · rcases (hr.blocks _ hbuf).2 p hb with h | h | h
      · exact (he.rd p hRd).1 h
      · exact not_unm_of_isSome hm h
      · exact (he.oldLine_off h).2.2.1 hRd

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.pre2_at

end ProverX64V3Clmul.KeccakGkr.Prove
