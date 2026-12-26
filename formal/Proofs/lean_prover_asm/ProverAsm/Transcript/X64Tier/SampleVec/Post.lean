module

public import Elf.X64.Sym.Cfg.RtPost
public import ProverAsm.Transcript.X64Tier.SampleVec.Contract
public import ProverAsm.Transcript.X64Tier.SampleVec.Facts
public import Elf.X64.Sym.Cfg.RtKeep
import ProverAsm.Runtime.Hole

/-!
# `sample_vec`'s postcondition

From the facts at a return: the runtime's postcondition (`rtPost_alloc` after `malloc`,
`rtPost_frame` without it), the `ProverState` with its new sponge (`ps_after`), the `Vec`'s words
and elements (`vecEAt_of`), assembled into `CallPost` (`post_alloc`, `post_zero`).
-/

namespace ProverAsm.Transcript.X64Tier.SampleVec

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Commit.X64 (sampledN)
open ProverX64V3Clmul.Runtime (inRange_iff)

public section

section
variable [Kraken.Labels] {rt : Runtime} {N : Nat} {σ : RtState} {sp : Sponge} {pf : List UInt8}
  {os : List (List UInt8)} {ph : PsHeap} {m0 : MachineData}

/-! ## The precondition's parts -/

theorem Pre.rtPre (h : CallPre rt N σ sp pf os ph m0) : RtPre rt N σ m0 := h.1.1
theorem Pre.df (h : CallPre rt N σ sp pf os ph m0) : m0.df = false := h.1.2.1
theorem Pre.rsp16 (h : CallPre rt N σ sp pf os ph m0) : (rspOf m0).toNat % 16 = 8 := h.2.1
theorem Pre.ps (h : CallPre rt N σ sp pf os ph m0) :
    ProverStateAt σ m0.dmem (reg m0 .rsi) sp pf os ph := h.1.2.2.1
theorem Pre.rc (h : CallPre rt N σ sp pf os ph m0) : RcAt m0.dmem := h.1.2.2.2.1
theorem Pre.nLt (h : CallPre rt N σ sp pf os ph m0) : nOf m0 < 2 ^ 58 := h.2.2.1
theorem Pre.gotOut (h : CallPre rt N σ sp pf os ph m0) : GotApart (reg m0 .rdi) 24 :=
  h.2.2.2.1
theorem Pre.outMap (h : CallPre rt N σ sp pf os ph m0) : Mapped m0.dmem (reg m0 .rdi) 24 :=
  h.2.2.2.2.1
theorem Pre.gotPs (h : CallPre rt N σ sp pf os ph m0) : GotApart (reg m0 .rsi) psSize :=
  h.2.2.2.2.2
theorem Pre.disj (h : CallPre rt N σ sp pf os ph m0) :
    Disjoint (stackRegion m0 N :: (reg m0 .rdi, 24) :: (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize) :: (reg m0 .rsi, psSize) ::
      ph.blocks) := h.1.2.2.2.2.2.1
theorem Pre.own (h : CallPre rt N σ sp pf os ph m0) :
    NotOwned σ [(reg m0 .rdi, 24), (reg m0 .rsi, psSize),
      (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize)] := h.1.2.2.2.2.2.2

/-! ## Ranges of the precondition -/

theorem Pre.stackOk (h : CallPre rt N σ sp pf os ph m0) : StackOk m0 N := h.1.1.1

/-- The stack's base as a number. -/
theorem Pre.stack_toNat (h : CallPre rt N σ sp pf os ph m0) :
    (rspOf m0 - BitVec.ofNat 64 N).toNat = (rspOf m0).toNat - N := by
  have := (Pre.stackOk h).1
  have := (rspOf m0).isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem Pre.nw (h : CallPre rt N σ sp pf os ph m0) {r : Region}
    (hr : r ∈ stackRegion m0 N :: (reg m0 .rdi, 24) :: (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize) :: (reg m0 .rsi, psSize) ::
      ph.blocks) : NoWrap r.1 r.2 := (Pre.disj h).1 r hr

/-- The pairwise apartness of the precondition's regions, by index. -/
theorem Pre.apart (h : CallPre rt N σ sp pf os ph m0) {i j : Nat} {a b : Region}
    (hij : i < j)
    (ha : (stackRegion m0 N :: (reg m0 .rdi, 24) :: (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize) :: (reg m0 .rsi, psSize) ::
      ph.blocks)[i]? = some a)
    (hb : (stackRegion m0 N :: (reg m0 .rdi, 24) :: (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize) :: (reg m0 .rsi, psSize) ::
      ph.blocks)[j]? = some b) : Apart a.1 a.2 b.1 b.2 := by
  have hp := (Pre.disj h).2
  rw [List.pairwise_iff_getElem] at hp
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact hp i j hi hj hij

/-- The numbers of the precondition's ranges. -/
structure Nums (N : Nat) (m0 : MachineData) [Kraken.Labels] : Prop where
  r8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64
  hN : N ≤ (rspOf m0).toNat
  out : (reg m0 .rdi).toNat + 24 ≤ (rspOf m0).toNat - N ∨ (rspOf m0).toNat + 8 ≤ (reg m0 .rdi).toNat
  ps : (reg m0 .rsi).toNat + 288 ≤ (rspOf m0).toNat - N ∨ (rspOf m0).toNat + 8 ≤ (reg m0 .rsi).toNat
  rc : ProverAsm.Statement.TranscriptTier.rcAddr.toNat + 192 ≤ (rspOf m0).toNat - N ∨ (rspOf m0).toNat + 8 ≤ ProverAsm.Statement.TranscriptTier.rcAddr.toNat
  outPs : (reg m0 .rdi).toNat + 24 ≤ (reg m0 .rsi).toNat ∨ (reg m0 .rsi).toNat + 288 ≤ (reg m0 .rdi).toNat
  outRc : (reg m0 .rdi).toNat + 24 ≤ ProverAsm.Statement.TranscriptTier.rcAddr.toNat ∨ ProverAsm.Statement.TranscriptTier.rcAddr.toNat + 192 ≤ (reg m0 .rdi).toNat
  rcPs : ProverAsm.Statement.TranscriptTier.rcAddr.toNat + 192 ≤ (reg m0 .rsi).toNat ∨ (reg m0 .rsi).toNat + 288 ≤ ProverAsm.Statement.TranscriptTier.rcAddr.toNat
  outNw : (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64
  psNw : (reg m0 .rsi).toNat + 288 ≤ 2 ^ 64
  rcNw : ProverAsm.Statement.TranscriptTier.rcAddr.toNat + 192 ≤ 2 ^ 64

theorem Pre.nums (h : CallPre rt N σ sp pf os ph m0) : Nums N m0 := by
  have hs := (Pre.stack_toNat h)
  have hst := (Pre.stackOk h)
  have a01 := Pre.apart h (i := 0) (j := 1) (by decide) rfl rfl
  have a02 := Pre.apart h (i := 0) (j := 2) (by decide) rfl rfl
  have a03 := Pre.apart h (i := 0) (j := 3) (by decide) rfl rfl
  have a12 := Pre.apart h (i := 1) (j := 2) (by decide) rfl rfl
  have a13 := Pre.apart h (i := 1) (j := 3) (by decide) rfl rfl
  have a23 := Pre.apart h (i := 2) (j := 3) (by decide) rfl rfl
  have n1 := Pre.nw h (List.mem_cons_of_mem _ List.mem_cons_self)
  have n2 := Pre.nw h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have n3 := Pre.nw h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self)))
  simp only [stackRegion, Apart, NoWrap, psSize, rcSize] at a01 a02 a03 a12 a13 a23 n1 n2 n3
  rw [hs] at a01 a02 a03
  exact ⟨hst.2.1, hst.1, by omega, by omega, by omega, a13, a12, a23, n1, n3, n2⟩

/-- The precondition's ranges that the function writes are not the runtime's. -/
theorem Pre.own_out (h : CallPre rt N σ sp pf os ph m0) {p : BitVec 64}
    (hp : InRange (reg m0 .rdi) 24 p) : ¬ σ.own p :=
  Pre.own h p ⟨_, List.mem_cons_self, hp⟩

theorem Pre.own_ps (h : CallPre rt N σ sp pf os ph m0) {p : BitVec 64}
    (hp : InRange (reg m0 .rsi) psSize p) : ¬ σ.own p :=
  Pre.own h p ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hp⟩

theorem Pre.own_rc (h : CallPre rt N σ sp pf os ph m0) {p : BitVec 64}
    (hp : InRange ProverAsm.Statement.TranscriptTier.rcAddr rcSize p) : ¬ σ.own p :=
  Pre.own h p ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hp⟩

omit [Kraken.Labels] in
/-- The frame and the callees' stack are the call's scratch stack. -/
theorem frame_scratch {a : BitVec 64} (hN : frameSize ≤ N) (h : Frame m0 a ∨ Below N m0 a) :
    scratch m0 N a := by
  unfold scratch
  unfold Frame Below InRange at h
  unfold InRange
  simp only [frameSize] at *
  generalize rspOf m0 = r at *
  rcases h with h | h <;> bv_omega

/-- The call's scratch stack is mapped and not the runtime's. -/
theorem Pre.scratch_solid (h : CallPre rt N σ sp pf os ph m0) {a : BitVec 64}
    (ha : scratch m0 N a) : (m0.dmem.get? a).isSome ∧ ¬ σ.own a := by
  have hst := (Pre.stackOk h)
  have hs := (Pre.stack_toNat h)
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ha
  refine ⟨hst.2.2 i (by omega), (Pre.rtPre h).2.2.2.1 _ ?_⟩
  unfold scratchRet
  exact ProverAsm.Commit.X64.inRange_add _ (by omega)

/-- `out`'s and the state's bytes are mapped at the entry. -/
theorem Pre.out_map (h : CallPre rt N σ sp pf os ph m0) {p : BitVec 64}
    (hp : InRange (reg m0 .rdi) 24 p) : (m0.dmem.get? p).isSome := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
  exact Pre.outMap h i hi

theorem Pre.fs_map (h : CallPre rt N σ sp pf os ph m0) {p : BitVec 64}
    (hp : InRange (reg m0 .rsi) stateSize p) : (m0.dmem.get? p).isSome := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
  exact FsAt.mapped (Pre.ps h).1 i hi

/-! ## The runtime's postcondition -/

omit [Kraken.Labels] in
/-- The call's scratch stack, with the return address. -/
theorem scratchRet_of {S : Nat} {a : BitVec 64} (h : scratch m0 S a) : scratchRet m0 S a :=
  InRange.mono h (by omega)

/-- **The runtime after `malloc` and the writes since**: its postcondition from the entry, the
call giving it `out` and the transcript, its memory only what it had or what was not data memory,
the block live. -/
theorem rtPost_alloc {Sm : Nat} (h : CallPre rt N σ sp pf os ph m0)
    (hSm : Sm + frameSize ≤ N) {buf : BitVec 64} {d : MachineData}
    (hmal : Mal rt Sm N σ m0 buf d) (hne : buf ≠ 0) (hsv : SavedOff (fun p ↦ σ.own p ∨ False) m0 d) :
    ∃ σ', RtPost rt N σ σ'
        (fun p ↦ InRange (reg m0 .rdi) 24 p ∨ InRange (reg m0 .rsi) psSize p) m0 d ∧
      (∀ p, σ'.own p → σ.own p ∨ (m0.dmem.get? p).isNone) ∧
      σ'.live = (buf, 24 * nOf m0) :: σ.live := by
  have hN : frameSize ≤ N := by omega
  have hnums := Pre.nums h
  have hbuf := hmal.handed hne
  obtain ⟨-, -, m1, m2, σ', -, hr1, hso1, hk1, ⟨hpost, hc, -⟩, hk2, hso2, -⟩ := hmal
  rcases hc with ⟨h0, -⟩ | ⟨-, hh, -, hlive⟩
  · exact absurd h0 hne
  have hgs := hpost.got
  have hthr := hpost.threads
  obtain ⟨-, hinv, hla, hso12, hown12, -⟩ := hpost
  have hown' : ∀ p, σ'.own p → σ.own p ∨ (m0.dmem.get? p).isNone := fun p hp ↦ by
    rcases hown12 p hp with h1 | h1 | h1
    · exact .inl h1
    · rcases hk1.isNoneRt h1 with ho | hn
      · exact .inl ho
      · exact .inr hn
    · exact h1.elim
  have hno : ∀ p, (m0.dmem.get? p).isSome → ¬ σ.own p → ¬ σ'.own p := fun p hm ho ho' ↦ by
    rcases hown' p ho' with h1 | h1
    · exact ho h1
    · rw [Option.isNone_iff_eq_none] at h1
      rw [h1] at hm
      exact absurd hm (by decide)
  have hps : ∀ {p}, InRange (reg m0 .rsi) stateSize p → InRange (reg m0 .rsi) psSize p :=
    fun hp ↦ InRange.mono hp (by decide)
  -- The bytes written since `malloc`'s return are not the runtime's in `σ'`.
  have hWown : ∀ p, W N m0 buf p → ¬ σ'.own p := fun p hw ↦ by
    rcases hw with hw | hw | hw | hw | hw
    · exact hno p (Pre.scratch_solid h (frame_scratch hN (.inl hw))).1
        (Pre.scratch_solid h (frame_scratch hN (.inl hw))).2
    · exact hno p (Pre.scratch_solid h (frame_scratch hN (.inr hw))).1
        (Pre.scratch_solid h (frame_scratch hN (.inr hw))).2
    · exact hno p (Pre.out_map h hw) (Pre.own_out h hw)
    · exact hno p (Pre.fs_map h hw) (Pre.own_ps h (hps hw))
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hw
      exact (hh.2.2 i hi).2.1
  refine ⟨σ', ⟨hsv, rt.inv_frame σ' _ _ hinv fun p hp ↦ hso2 p fun hw ↦ hWown p hw hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk2, fun p hp ↦ ?_,
    fun p hp ↦ (hown' p hp).elim .inl fun h1 ↦ .inr (.inl h1),
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs hso2 fun l hl i hi hw ↦ ?_, hthr⟩, hown', hlive⟩
  · -- Memory changed only where the runtime's postcondition allows.
    have hW : ¬ W N m0 buf p := fun hw ↦ hp (by
      rcases hw with hw | hw | hw | hw | hw
      · exact .inr (.inl (frame_scratch hN (.inl hw)))
      · exact .inr (.inl (frame_scratch hN (.inr hw)))
      · exact .inr (.inr (.inl (.inl hw)))
      · exact .inr (.inr (.inl (.inr (hps hw))))
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hw
        rcases hbuf.2.2 i hi with h1 | h1
        · exact .inl h1
        · exact .inr (.inr (.inr (by rw [h1]; rfl))))
    rw [hso2 p hW, hso12 p ?_, hso1 p fun hf ↦ hp (.inr (.inl (frame_scratch hN (.inl hf))))]
    rintro (h1 | h1 | h1 | h1)
    · exact hp (.inl h1)
    · exact hp (.inr (.inl (frame_scratch hN (.inr (scratch_below hr1 hSm hnums.hN h1)))))
    · exact h1
    · exact (hk1.isNoneRt h1).elim (fun ho => hp (.inl ho)) fun hn => hp (.inr (.inr (.inr hn)))
  · -- The GOT slots are off what the function writes.
    rcases hw with hw | hw | hw | hw | hw
    · exact (Pre.rtPre h).2.2.2.2.2 l hl i hi (scratchRet_of (frame_scratch hN (.inl hw)))
    · exact (Pre.rtPre h).2.2.2.2.2 l hl i hi (scratchRet_of (frame_scratch hN (.inr hw)))
    · exact Pre.gotOut h l hl i hi hw
    · exact Pre.gotPs h l hl i hi (hps hw)
    · exact hgs.2.1 _ (by rw [hlive]; exact List.mem_cons_self) l hl i hi hw

/-! ## The `ProverState` and the `Vec` -/

omit [Kraken.Labels] in
/-- The `ProverState`'s 288 bytes are data memory. -/
theorem ps_mapped {d : DataMem} {a : BitVec 64} {s : Sponge}
    (hps : ProverStateAt σ d a s pf os ph) : Mapped d a psSize := by
  obtain ⟨hfs, hpf, ho, -⟩ := hps
  have hv : ∀ (o : Nat) {hv : VecHdr} {len : Nat}, VecHdrAt d (a + BitVec.ofNat 64 o) hv len →
      ∀ j < 24, (d.get? (a + BitVec.ofNat 64 (o + j))).isSome := by
    intro o hv len hh j hj
    obtain ⟨h0, h8, h16, -⟩ := hh
    rcases (by omega : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ 16 ≤ j) with hj' | hj' | hj'
    · have := h0.1 j hj'
      rwa [addr_add] at this
    · have := h8.1 (j - 8) (by omega)
      rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, addr_add,
        show o + (8 + (j - 8)) = o + j by omega] at this
    · have := h16.1 (j - 16) (by omega)
      rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add, addr_add,
        show o + (16 + (j - 16)) = o + j by omega] at this
  intro i hi
  simp only [psSize] at hi
  rcases (by omega : i < 240 ∨ (240 ≤ i ∧ i < 264) ∨ 264 ≤ i) with hi' | hi' | hi'
  · exact FsAt.mapped hfs i hi'
  · have := hv 240 hpf.1 (i - 240) (by omega)
    rwa [show 240 + (i - 240) = i by omega] at this
  · have := hv 264 ho (i - 264) (by omega)
    rwa [show 264 + (i - 264) = i by omega] at this

omit [Kraken.Labels] in
/-- The `ProverState`'s blocks: live, data memory, not wrapping. -/
theorem blocks_live {d : DataMem} {a : BitVec 64} {s : Sponge}
    (hps : ProverStateAt σ d a s pf os ph) :
    ∀ b ∈ ph.blocks, b ∈ σ.live ∧ Mapped d b.1 b.2 ∧ NoWrap b.1 b.2 := by
  obtain ⟨-, hpf, -, hob, hlen, hsl, -⟩ := hps
  intro b hb
  simp only [PsHeap.blocks, List.mem_append] at hb
  rcases hb with (hb | hb) | hb
  · exact hpf.2.1 b hb
  · exact hob b hb
  · obtain ⟨hv, hmem, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact (hsl i (by omega) hi).2.1 b hb

/-- **A solid range apart from the stack, `out` and the state is outside what the function
writes.** -/
theorem notW_of_solid {Sm : Nat} (h : CallPre rt N σ sp pf os ph m0) (hN : frameSize ≤ N)
    {buf : BitVec 64} {d : MachineData} (hmal : Mal rt Sm N σ m0 buf d) (hne : buf ≠ 0)
    {a : BitVec 64} {n : Nat} (hs : Solid σ m0 a n)
    (hst : Apart a n (rspOf m0 - BitVec.ofNat 64 N) (N + 8)) (hout : Apart a n (reg m0 .rdi) 24)
    (hps : Apart a n (reg m0 .rsi) stateSize) {i : Nat} (hi : i < n) :
    ¬ W N m0 buf (a + BitVec.ofNat 64 i) := by
  have hnums := Pre.nums h
  have hsnw : NoWrap (rspOf m0 - BitVec.ofNat 64 N) (N + 8) := by
    unfold NoWrap; rw [Pre.stack_toNat h]; have := hnums.r8; have := hnums.hN; omega
  rintro (hw | hw | hw | hw | hw)
  · exact not_inRange_of_apart hst hs.2.1 hsnw hi
      (InRange.mono (frame_scratch hN (.inl hw)) (by omega))
  · exact not_inRange_of_apart hst hs.2.1 hsnw hi
      (InRange.mono (frame_scratch hN (.inr hw)) (by omega))
  · exact not_inRange_of_apart hout hs.2.1 (by unfold NoWrap; exact hnums.outNw) hi hw
  · exact not_inRange_of_apart hps hs.2.1 (by unfold NoWrap; have := hnums.psNw; simp only [stateSize]; omega) hi hw
  · exact not_inRange_of_apart (ProverAsm.Commit.X64.Apart.symm (buf_apart hmal hne hs)) hs.2.1
      (hmal.handed hne).1 hi hw

omit [Kraken.Labels] in
/-- The bytes of a word a walk wrote. -/
theorem bytes_byteOf {d : DataMem} {a w : BitVec 64}
    (h : BytesAt d a ((List.range 8).map (byteOf w))) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf w i) := fun i hi ↦ by
  have := h i (by simpa using hi)
  simpa using this

omit [Kraken.Labels] in
/-- A word's 8 bytes, as `NatAt`. -/
theorem natAt_of_byteOf {d : DataMem} {a w : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf w i)) :
    ProverAsm.Statement.NatAt (fun _ ↦ True) d a 8 w.toNat := by
  refine ⟨by simpa using w.isLt, fun i hi ↦ ?_, fun _ _ ↦ trivial⟩
  simp only [ProverAsm.Statement.leBytes, List.length_map, List.length_range] at hi
  rw [h i hi]
  simp only [ProverAsm.Statement.leBytes, List.getElem_map, List.getElem_range, byteOf]
  congr 1
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat', show (256 : Nat) ^ i = 2 ^ (8 * i) by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]]
  omega

omit [Kraken.Labels] in
/-- **The `Vec` of the challenges**: its words `(n, ptr, n)` at `out`, its elements' bytes at
`ptr`, nonzero, 8-aligned and not wrapping. -/
theorem vecEAt_of {d : DataMem} {out ptr : BitVec 64} {xs : List E}
    (h0 : ∀ i < 8, d.get? (out + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 xs.length) i))
    (h8 : ∀ i < 8, d.get? (out + 8#64 + BitVec.ofNat 64 i) = some (byteOf ptr i))
    (h16 : ∀ i < 8, d.get? (out + 16#64 + BitVec.ofNat 64 i) =
      some (byteOf (BitVec.ofNat 64 xs.length) i))
    (hlen : xs.length < 2 ^ 58) (hne : ptr ≠ 0) (hal : ptr.toNat % 8 = 0)
    (hnw : ptr.toNat + 24 * xs.length ≤ 2 ^ 64)
    (hel : ∀ j (hj : j < xs.length), BytesAt d (ptr + BitVec.ofNat 64 (24 * j)) xs[j].toBytes) :
    ProverAsm.Statement.VecEAt (fun _ ↦ True) d out xs := by
  have hl : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
    rw [BitVec.toNat_ofNat]; omega
  refine ⟨xs.length, ptr.toNat, ?_, ?_, ?_, le_rfl, by omega, ?_, hal, hnw, fun j hj ↦ ?_⟩
  · have := natAt_of_byteOf h0; rwa [hl] at this
  · exact natAt_of_byteOf h8
  · have := natAt_of_byteOf h16; rwa [hl] at this
  · intro h'
    exact hne (BitVec.eq_of_toNat_eq h')
  · refine F192At.of_bytes ?_
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hel j hj

omit [Kraken.Labels] in
/-- A byte of a range apart from another is not one of the other's. -/
theorem apart_notIn {a b p : BitVec 64} {n m : Nat} (h : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hp : InRange a n p) : ¬ InRange b m p := by
  unfold NoWrap at ha hb
  rw [ProverX64V3Clmul.Runtime.inRange_iff ha] at hp
  rw [ProverX64V3Clmul.Runtime.inRange_iff hb]
  unfold Apart at h
  omega

/-- The precondition's regions after the stack, `out`'s, and after `out`, the state's. -/
theorem Pre.disj_out (h : CallPre rt N σ sp pf os ph m0) :
    Disjoint ((reg m0 .rdi, 24) :: (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize) ::
      (reg m0 .rsi, psSize) :: ph.blocks) :=
  Disjoint.sublist (List.sublist_cons_self _ _) (Pre.disj h)

theorem Pre.disj_ps (h : CallPre rt N σ sp pf os ph m0) :
    Disjoint ((reg m0 .rsi, psSize) :: ph.blocks) :=
  Disjoint.sublist ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _))
    (Pre.disj_out h)

/-- The block apart from the precondition's regions: a byte of the stack, `out` or the state is
none of the `ProverState`'s blocks. -/
theorem Pre.block_apart (h : CallPre rt N σ sp pf os ph m0) {b : Region} (hb : b ∈ ph.blocks) :
    Apart (rspOf m0 - BitVec.ofNat 64 N) (N + 8) b.1 b.2 ∧ Apart (reg m0 .rdi) 24 b.1 b.2 ∧
      Apart (reg m0 .rsi) psSize b.1 b.2 :=
  ⟨Disjoint.head_apart (Pre.disj h) b (by simp [hb]),
    Disjoint.head_apart (Pre.disj_out h) b (by simp [hb]),
    Disjoint.head_apart (Pre.disj_ps h) b hb⟩

/-- **The `ProverState` at a return**: its sponge's state `s'`, the rest as at the entry, where
memory changed only in `R`, none of whose bytes is its last 48 or a block. -/
theorem ps_at {σ' : RtState} (h : CallPre rt N σ sp pf os ph m0) {d : MachineData} {s' : Sponge}
    (hfs : FsAt d.dmem (reg m0 .rsi) s') {R : BitVec 64 → Prop}
    (hs : SameOutside m0.dmem d.dmem R)
    (hR : ∀ q, R q → ¬ σ.own q ∧ (m0.dmem.get? q).isSome →
      ¬ InRange (reg m0 .rsi + BitVec.ofNat 64 proofOff) (psSize - proofOff) q ∧
        ¬ InRegions ph.blocks q)
    (hl : ∀ b ∈ σ.live, b ∈ σ'.live) :
    ProverStateAt σ' d.dmem (reg m0 .rsi) s' pf os ph := by
  have hbl := blocks_live (Pre.ps h)
  refine ProverStateAt.keep_fs_rt (Pre.ps h) hfs hs (fun q hq ↦ ?_) fun b hb ↦ hl b (hbl b hb).1
  have hps : InRange (reg m0 .rsi + BitVec.ofNat 64 proofOff) (psSize - proofOff) q →
      ¬ σ.own q ∧ (m0.dmem.get? q).isSome := fun hin ↦ by
    have hnw := (Pre.nums h).psNw
    have hin' := InRange.of_off (m := psSize) hin (by decide) (by unfold NoWrap; exact hnw)
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin'
    exact ⟨Pre.own_ps h hin', ps_mapped (Pre.ps h) i hi⟩
  have hblk : InRegions ph.blocks q → ¬ σ.own q ∧ (m0.dmem.get? q).isSome := fun ⟨b, hb, hin⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
    exact ⟨(Pre.rtPre h).2.2.1.1 b (hbl b hb).1 i hi, (hbl b hb).2.1 i hi⟩
  by_cases hc : ¬ σ.own q ∧ (m0.dmem.get? q).isSome
  · exact hR q hq hc
  · exact ⟨fun hin ↦ hc (hps hin), fun hin ↦ hc (hblk hin)⟩


/-- **`sample_vec` leaves the hole alone** after `malloc`: what it writes was data memory. -/
theorem Mal.holeKept {Sm : Nat} (h : CallPre rt N σ sp pf os ph m0) (hN : frameSize ≤ N)
    {buf : BitVec 64} {d : MachineData} (hmal : Mal rt Sm N σ m0 buf d) (hne : buf ≠ 0) :
    HoleKept m0 d := by
  obtain ⟨-, -, m1, m2, σ', -, -, hso1, hk1, ⟨hpost, hc, hhole⟩, -, hso2, -⟩ := hmal
  have hbm : Mapped m2.dmem buf (24 * nOf m0) := by
    rcases hc with ⟨h0, -⟩ | ⟨-, hh, -, -⟩
    · exact absurd h0 hne
    · exact hh.1
  have hk12 := hpost.keep
  refine ((HoleKept.of_sameOutside hso1 fun p hp ↦
    (Pre.scratch_solid h (frame_scratch hN (.inl hp))).1).trans hhole).trans
    (HoleKept.of_sameOutside hso2 fun p hp ↦ ?_)
  rcases hp with hp | hp | hp | hp | hp
  · have s := Pre.scratch_solid h (frame_scratch hN (.inl hp))
    exact hk12.getRt s.2 (hk1.getRt s.2 s.1)
  · have s := Pre.scratch_solid h (frame_scratch hN (.inr hp))
    exact hk12.getRt s.2 (hk1.getRt s.2 s.1)
  · have hno := Pre.own h _ ⟨_, List.mem_cons_self, hp⟩
    exact hk12.getRt hno (hk1.getRt hno (Pre.out_map h hp))
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
    have hno := Pre.own_ps h (ProverAsm.Commit.X64.inRange_add _ (n := psSize) (Nat.lt_of_lt_of_le hi (by decide)))
    exact hk12.getRt hno (hk1.getRt hno (Pre.fs_map h hp))
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
    exact hbm i hi


/-! ## The postcondition -/

/-- **The return after `malloc`**: `n > 0` challenges in the block, the sponge after them in the
transcript, the `Vec` at `out`. -/
theorem post_alloc {Sm : Nat} (h : CallPre rt N σ sp pf os ph m0) (hSm : Sm + frameSize ≤ N)
    {buf : BitVec 64} {d : MachineData} (hmal : Mal rt Sm N σ m0 buf d) (hne : buf ≠ 0)
    (hsv : SavedOff (fun p ↦ σ.own p ∨ False) m0 d) (hfs : FsAt d.dmem (reg m0 .rsi) (sampledN sp (nOf m0)).2)
    (hel : ∀ j (hj : j < (sampledN sp (nOf m0)).1.length),
      BytesAt d.dmem (buf + BitVec.ofNat 64 (24 * j)) (sampledN sp (nOf m0)).1[j].toBytes)
    (h0 : ∀ i < 8, d.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) = some (byteOf (reg m0 .rdx) i))
    (h8 : ∀ i < 8, d.dmem.get? (reg m0 .rdi + 8#64 + BitVec.ofNat 64 i) = some (byteOf buf i))
    (h16 : ∀ i < 8, d.dmem.get? (reg m0 .rdi + 16#64 + BitVec.ofNat 64 i) =
      some (byteOf (reg m0 .rdx) i)) :
    CallPost rt N σ sp pf os ph m0 d := by
  have hN : frameSize ≤ N := by omega
  have hnums := Pre.nums h
  have hn := hmal.1
  have hdf : d.df = false := Mal.df hmal
  obtain ⟨hnw, -, hb⟩ := hmal.handed hne
  have hal : buf.toNat % 8 = 0 := by
    obtain ⟨-, -, m1, m2, σ', -, -, -, -, ⟨-, hc, -⟩, -⟩ := hmal
    rcases hc with ⟨h0, -⟩ | ⟨-, -, hal, -⟩
    · exact absurd h0 hne
    exact hal 3 (by decide) (by unfold nOf at hn ⊢; omega)
  obtain ⟨σ', hrt, hown, hlive⟩ := rtPost_alloc h hSm hmal hne hsv
  have hlen : (sampledN sp (nOf m0)).1.length = nOf m0 := length_sampledN _ _
  have e : BitVec.ofNat 64 (sampledN sp (nOf m0)).1.length = reg m0 .rdx := by
    rw [hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨?_, Mal.holeKept h hN hmal hne⟩
  unfold SampleVecPost
  refine ⟨σ', hrt, hdf, hown, ps_at h hfs
    (R := fun q ↦ σ.own q ∨ (m0.dmem.get? q).isNone ∨ W N m0 buf q) (fun q hq ↦ ?_) ?_
    (fun b hb ↦ by rw [hlive]; exact List.mem_cons_of_mem _ hb),
    vecEAt_of (by rw [e]; exact h0) h8 (by rw [e]; exact h16) (by rw [hlen]; exact Pre.nLt h) hne hal
      (by rw [hlen]; unfold NoWrap at hnw; exact hnw) hel,
    nOf m0, buf.toNat, wordAt_of_bytes h0, wordAt_of_bytes h8,
    .inr ⟨hn, by rw [hlive, BitVec.ofNat_toNat, BitVec.setWidth_eq], fun q hq ↦ ?_⟩⟩
  · -- Memory changed only in the runtime's, where it was unmapped, or in `W`.
    refine Mal.same hmal hSm hnums.hN (fun ho ↦ hq (.inl ho)) ?_ (fun hw ↦ hq (.inr (.inr hw)))
    cases hm : m0.dmem.get? q with
    | none => exact (hq (.inr (.inl (by rw [hm]; rfl)))).elim
    | some _ => rfl
  · intro q hq ⟨ho, hm⟩
    rcases hq with hq | hq | hw
    · exact (ho hq).elim
    · rw [Option.isNone_iff_eq_none] at hq
      rw [hq] at hm
      exact absurd hm (by decide)
    · have hpsW : ∀ i < psSize - proofOff, ¬ W N m0 buf
          (reg m0 .rsi + BitVec.ofNat 64 proofOff + BitVec.ofNat 64 i) := by
        have hpn := hnums.psNw
        have t240 : (reg m0 .rsi + BitVec.ofNat 64 proofOff).toNat = (reg m0 .rsi).toNat + 240 :=
          toNat_add_ofNat _ _ (by simp only [proofOff]; omega)
        refine fun i hi ↦ notW_of_solid h hN hmal hne
          ⟨by decide, by unfold NoWrap; rw [t240]; simp only [psSize, proofOff]; omega,
            fun j hj ↦ ?_⟩ ?_ ?_ ?_ hi
        · rw [addr_add]
          have hj' : proofOff + j < psSize := by simp only [psSize, proofOff] at hj ⊢; omega
          exact ⟨ps_mapped (Pre.ps h) _ hj', Pre.own_ps h (ProverAsm.Commit.X64.inRange_add _ hj')⟩
        · unfold Apart; rw [t240, Pre.stack_toNat h]; have := hnums.ps; have := hnums.hN; simp only [psSize, proofOff]; omega
        · unfold Apart; rw [t240]; have := hnums.outPs; simp only [psSize, proofOff]; omega
        · unfold Apart; rw [t240]; simp only [stateSize, psSize, proofOff]; omega
      refine ⟨fun hin ↦ ?_, fun ⟨b, hb, hin⟩ ↦ ?_⟩
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
        exact hpsW i hi hw
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
        have hbl := blocks_live (Pre.ps h) b hb
        have hla := (Pre.rtPre h).2.2.1
        obtain ⟨hs0, ho0, hp0⟩ := Pre.block_apart h hb
        refine notW_of_solid h hN hmal hne
          ⟨((hla.2.2 b hbl.1).2.2.2.2).1, hbl.2.2, fun j hj ↦ ⟨hbl.2.1 j hj, hla.1 b hbl.1 j hj⟩⟩
          (ProverAsm.Commit.X64.Apart.symm hs0) (ProverAsm.Commit.X64.Apart.symm ho0) ?_ hi hw
        have := ProverAsm.Commit.X64.Apart.symm hp0
        unfold Apart at this ⊢
        simp only [psSize, stateSize] at *
        omega
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hq
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    rcases hb i hi with h1 | h1
    · exact .inl h1
    · exact .inr (by rw [h1]; rfl)

/-- **The return for `n = 0`**: no block, the dangling pointer `8`, memory changed only in the
frame and at `out`. -/
theorem post_zero (h : CallPre rt N σ sp pf os ph m0) (hN : frameSize ≤ N)
    {d : MachineData} (hn0 : reg m0 .rdx = 0#64) (hsv : SavedOff (fun p ↦ σ.own p ∨ False) m0 d) (hdf : d.df = false)
    (hso : SameOutside m0.dmem d.dmem (fun a ↦ Frame m0 a ∨ InRange (reg m0 .rdi) 24 a))
    (h0 : ∀ i < 8, d.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) =
      some (byteOf (BitVec.ofNat 64 0) i))
    (h8 : ∀ i < 8, d.dmem.get? (reg m0 .rdi + 8#64 + BitVec.ofNat 64 i) =
      some (byteOf (BitVec.ofNat 64 8) i))
    (h16 : ∀ i < 8, d.dmem.get? (reg m0 .rdi + 16#64 + BitVec.ofNat 64 i) =
      some (byteOf (BitVec.ofNat 64 0) i)) :
    CallPost rt N σ sp pf os ph m0 d := by
  have hnums := Pre.nums h
  have hrt := Pre.rtPre h
  have hn : (reg m0 .rdx).toNat = 0 := by rw [hn0]; rfl
  have hsnw : NoWrap (rspOf m0 - BitVec.ofNat 64 N) (N + 8) := by
    unfold NoWrap; rw [Pre.stack_toNat h]; have := hnums.r8; have := hnums.hN; omega
  have hnot : ∀ q, Frame m0 q ∨ InRange (reg m0 .rdi) 24 q →
      InRange (rspOf m0 - BitVec.ofNat 64 N) (N + 8) q ∨ InRange (reg m0 .rdi) 24 q :=
    fun q hq ↦ hq.imp_left fun hf ↦ InRange.mono (frame_scratch hN (.inl hf)) (by omega)
  refine ⟨?_, HoleKept.of_sameOutside hso fun p hp ↦ hp.elim
    (fun hf ↦ (Pre.scratch_solid h (frame_scratch hN (.inl hf))).1) (Pre.out_map h)⟩
  unfold SampleVecPost
  rw [hn]
  refine ⟨σ, ⟨hsv, rt.inv_frame σ _ _ hrt.2.1 fun p ho ↦ hso p fun hw ↦ ?_,
      ⟨hrt.2.2.1.1, hrt.2.2.1.2.1, fun b hb ↦ ⟨fun i hi ↦ hsv.2 _ (fun h' ↦ h'.elim (hrt.2.2.1.1 b hb i hi) False.elim)
        ((hrt.2.2.1.2.2 b hb).1 i hi), (hrt.2.2.1.2.2 b hb).2⟩⟩,
      hso.mono fun p hp ↦ hp.elim (fun hf ↦ .inr (.inl (frame_scratch hN (.inl hf))))
        fun ho ↦ .inr (.inr (.inl (.inl ho))),
      fun p hp ↦ .inl hp,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2.2.2.1 hso fun l hl i hi hw ↦ ?_, rfl, rfl⟩,
    hdf, fun p hp ↦ .inl hp,
    ProverStateAt.keep_rt (Pre.ps h) hso (fun q hq ↦ ?_) fun b hb ↦ (blocks_live (Pre.ps h) b hb).1,
    vecEAt_of (xs := []) h0 h8 h16 (by decide) (by decide) (by decide)
      (by decide) (fun j hj ↦ absurd hj (by simp)),
    0, 8, by simpa using wordAt_of_bytes h0, by simpa using wordAt_of_bytes h8, .inl ⟨rfl, rfl, rfl⟩⟩
  · rcases hw with hf | hw
    · exact (Pre.scratch_solid h (frame_scratch hN (.inl hf))).2 ho
    · exact Pre.own_out h hw ho
  · rcases hw with hf | hw
    · exact hrt.2.2.2.2.2 l hl i hi (scratchRet_of (frame_scratch hN (.inl hf)))
    · exact Pre.gotOut h l hl i hi hw
  · have a03 := Pre.apart h (i := 0) (j := 3) (by decide) rfl rfl
    have a13 := Pre.apart h (i := 1) (j := 3) (by decide) rfl rfl
    have hpn : NoWrap (reg m0 .rsi) psSize := by unfold NoWrap; exact hnums.psNw
    have hon : NoWrap (reg m0 .rdi) 24 := by unfold NoWrap; exact hnums.outNw
    refine ⟨fun hin ↦ ?_, fun ⟨b, hb, hin⟩ ↦ ?_⟩
    · rcases hnot q hq with hq | hq
      · exact apart_notIn a03 hsnw hpn hq hin
      · exact apart_notIn a13 hon hpn hq hin
    · have hbn := (blocks_live (Pre.ps h) b hb).2.2
      obtain ⟨hs0, ho0, -⟩ := Pre.block_apart h hb
      rcases hnot q hq with hq | hq
      · exact apart_notIn hs0 hsnw hbn hq hin
      · exact apart_notIn ho0 hon hbn hq hin

end

end

end ProverAsm.Transcript.X64Tier.SampleVec
