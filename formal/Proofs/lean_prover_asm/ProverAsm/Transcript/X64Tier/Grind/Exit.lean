module

public import ProverAsm.Transcript.X64Tier.Grind.Ground
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Transcript.X64Tier.Grind.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind

/-!
# `grind`'s return with the nonce sent

From `push` (428) the walk stores the nonce's scalar (its word, two zero limbs) in the 24 bytes after
the proof's, adds 24 to the proof's length, sets AL to `0` and returns: `GrindPost`'s found case
(`push_exit`). The openings and their blocks are as at the entry (`oblock_off`: no write of the run
reaches them).
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustcX64.Hasher NativeProver.Transcript
open ProverAsm.Statement.Commit.X64 (DispatchRt DispatchMem)
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)
open ProverAsm.Commit.X64 (Apart.symm InRange.exists)

set_option Elab.async false

sym_walk wPush := run code (jumpTable code) cuts push.i push.S

@[expose] public section

/-- `grind` returned from the entry as `GrindSpec` says, or stopped. -/
def Done [Kraken.Labels] (c : Call) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    GrindPost c.rt c.S c.tb c.cell c.σ c.T c.p c.wp c.sc c.sponge c.proof c.openings c.h c.m0
      st.data) ∨ AtStop st

/-- `MovedD` reads the later memory only for the new block's mapping. -/
theorem MovedD.kept {S : Nat} {σ σ' : RtState} {T : Nat} {lines : Nat → BitVec 64 × Nat}
    {m d d' : MachineData} {old new : List Region} (h : MovedD S σ σ' T lines m d old new)
    (hk : Kept d.dmem d'.dmem) : MovedD S σ σ' T lines m d' old new :=
  h.imp id fun hh b hb => let h' := hh b hb
    ⟨fun i hi => hk _ (h'.1 i hi), h'.2.1, h'.2.2⟩

section
variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

/-- The openings, at the entry. -/
theorem open0 : OpenAt c c.σ c.m0.dmem := ⟨he.ps.2.2.1, he.ps.2.2.2.1, he.ps.2.2.2.2.2.1⟩

omit [Kraken.Labels] he in
/-- An opening's block is a block of the `ProverState`. -/
theorem oblock_mem {q : Region} (hq : q ∈ c.oblocks) : q ∈ c.h.blocks := by
  simp only [PsCall.oblocks, PsHeap.blocks, List.mem_append] at hq ⊢
  rcases hq with hq | hq
  · exact .inl (.inr hq)
  · exact .inr hq

/-- **A byte of an opening's block**: off the stack, the state and `IN_TASK`, no outer memory, mapped
at the entry, in no block of the proof's. -/
theorem oblock_off {q : Region} (hq : q ∈ c.oblocks) {i : Nat} (hi : i < q.2) :
    ¬InRange c.stk.1 c.stk.2 (q.1 + BitVec.ofNat 64 i) ∧ ¬InRange c.ps psSize (q.1 + BitVec.ofNat 64 i) ∧
      ¬InRange c.it 1 (q.1 + BitVec.ofNat 64 i) ∧ ¬Out c (q.1 + BitVec.ofNat 64 i) ∧
      (c.m0.dmem.get? (q.1 + BitVec.ofNat 64 i)).isSome ∧ ¬InRegions c.old (q.1 + BitVec.ofNat 64 i) := by
  have hB := oblock_mem hq
  obtain ⟨hl, hmap, hnw⟩ := (open0 he).live he.ps.2.2.2.2.1 q hq
  have hin : InRange q.1 q.2 (q.1 + BitVec.ofNat 64 i) := inRange_add _ hi
  have hreg : InRegions (c.stk :: c.rest) (q.1 + BitVec.ofNat 64 i) :=
    ⟨q, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hB)), hin⟩
  have hown : ¬c.σ.own (q.1 + BitVec.ofNat 64 i) := he.liveApart.1 q hl i hi
  have hold : ¬InRegions c.old (q.1 + BitVec.ofNat 64 i) := fun ⟨r, hr, h⟩ => by
    have hrB : r ∈ c.h.blocks := by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hr)
    have hne : r ≠ q := fun e => by
      subst e
      have h' := Disjoint.append_apart (show Statement.TranscriptTier.Disjoint
        ((c.ps, psSize) :: (c.old ++ c.oblocks)) by
          simpa only [PsHeap.blocks, List.append_assoc] using he.ps.2.2.2.2.2.2) r hr r hq
      have := PsCall.oblock_pos hq
      unfold Apart at h'
      omega
    have hd := he.ps.2.2.2.2.2.2
    exact not_both_of_apart (pairwise_of_mem (fun _ _ h => Apart.symm h) (List.pairwise_cons.mp hd.2).2
      hrB hB hne) (hd.1 r (List.mem_cons_of_mem _ hrB)) hnw h hin
  refine ⟨fun h => he.not_block (.inl h) hB hin, fun h => he.not_block (.inr h) hB hin,
    fun h => ?_, ?_, hmap i hi, hold⟩
  · obtain ⟨j, hj, e⟩ := InRange.exists h
    obtain rfl : j = 0 := by omega
    rw [BitVec.add_zero] at e
    refine (he.shared c.it (.inr (.inr ?_))).1 ⟨_, List.mem_append_left _ hreg.choose_spec.1,
      by rw [← e]; exact hreg.choose_spec.2⟩
    show ((c.tb + addrOf inTaskDtpoffLabel) - (c.tb + addrOf inTaskDtpoffLabel)).toNat < 1
    rw [BitVec.sub_self]; decide
  · rintro (h | h | h | (⟨j, hj, hs⟩ | h | h) | h)
    · exact he.not_block (.inl (InRange.mono h (show c.n - 672 ≤ c.n + 8 by omega))) hB hin
    · exact hown h
    · exact (he.pool_off h.2).1 ⟨_, List.mem_append_left _ hreg.choose_spec.1,
        hreg.choose_spec.2⟩
    · exact he.not_scratch hreg hj hs
    · exact hown h
    · have := hmap i hi
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this
      exact absurd this (by decide)
    · exact hold h

/-- An opening's block is no scratch line and not the proof's old block: live after calls that
dispatch. -/
theorem oblock_live {σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc c.old lines' c.m0 d) {q : Region}
    (hq : q ∈ c.oblocks) : q ∈ σ'.live := by
  have hpos := PsCall.oblock_pos hq
  have hoff := oblock_off he hq hpos
  refine hrt.2.1 q ((open0 he).live he.ps.2.2.2.2.1 q hq).1 (fun hl => ?_)
    fun ho => hoff.2.2.2.2.2 ⟨q, ho, inRange_add _ hpos⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
  exact he.not_scratch ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_cons_of_mem _ (oblock_mem hq))), inRange_add (j := 0) _ hpos⟩ (List.mem_range.mp hi)
    (.inr (inRange_add (j := 0) _ hpos))

omit he in
/-- **A byte off the call's memory but the tables, and off the runtime's, after calls that dispatch** and may hand back
some of the proof's old block: none of the runtime's (the shared memory, the pool's and its threads'). -/
theorem shared_rt {q : BitVec 64}
    (hoff : ¬InRegions (c.stk :: (c.ps, psSize) :: c.h.blocks ++ c.sc.regions c.T) q ∧ ¬c.σ.own q)
    (hmap : (c.m0.dmem.get? q).isSome) {σ' : RtState} {f : List Region}
    {lines' : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc f lines' c.m0 d)
    (hf : ∀ b ∈ f, b ∈ c.old) : ¬σ'.own q := fun ho => by
  obtain ⟨hreg, hown⟩ := hoff
  rcases disp_owns hrt ho with h | h | ⟨r, hr, h⟩
  · exact hown h
  · rw [Option.isNone_iff_eq_none] at h
    rw [h] at hmap
    exact absurd hmap (by decide)
  · rcases List.mem_append.mp hr with hr | hr
    · exact hreg ⟨r, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl (hf r hr))))), h⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact hreg ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi,
        List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩), h⟩

omit he in
/-- **The outer memory is in `GrindPost`'s write set**: where code that dispatches may write
(`DispatchMem`), or the proof's old block. -/
theorem out_post {q : BitVec 64} (h : Out c q) :
    DispatchMem c.n c.σ c.p c.wp c.T c.sc c.m0 q ∨ InRegions c.old q := by
  rcases h with h | h | h | h | h
  · exact .inl (.inl (InRange.mono h (by omega)))
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inr (.inl h.2))))
  · exact .inl (.inr (.inr (.inr (.inr h))))
  · exact .inr h

/-- The frame's 672 bytes below the return address are the call's scratch stack. -/
theorem frame_scratch {a : BitVec 64} (h : InRange (rspOf c.m0 - BitVec.ofNat 64 672) 672 a) :
    scratch c.m0 c.n a := by
  have hsN : (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.n := stk_toNat he
  have hB := base_toNat he
  have := he.stack.1
  have := n_S c
  exact inRange_sub h (by rw [hsN, hB]; omega) (by rw [hsN, hB]; omega)

/-- The stack apart from the state and its blocks, as `GrindPost` states it. -/
theorem stk_disj : Statement.TranscriptTier.Disjoint (stackRegion c.m0 c.n :: (c.ps, psSize) :: c.h.blocks) :=
  Disjoint.sublist ((List.sublist_append_right _ _).cons_cons _) he.disj

end

/-- `AL` after a byte move of `v` into it. -/
theorem setWidth_merge8 (x : BitVec 64) (v : BitVec 64) :
    (BinOp.apply .merge .W8 x v).setWidth 8 = v.setWidth 8 := by
  show BitVec.setWidth 8 (x.replaceLow (v.setWidth 8)) = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.replaceLow, hi]
  rw [BitVec.getLsbD_append]
  simp [hi]

/-! ## From `push` -/

/-- The ranges the walk from `push` writes: the proof's length, the nonce's bytes. -/
abbrev pushLim : List (Nat × Nat × Nat) := [(1, 256, 264), (2, 0, 24)]

section
variable [Host] {k : Nat} {c : Call} (he : Entry c)
include he

/-- **From `push`**: the nonce's scalar stored after the proof's bytes, the length increased by 24,
AL `0`, the return, as `GrindPost`'s found case says. -/
theorem push_exit (hp : Placed code k) {x : UInt64} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) (HIt c) push (Pp c x) g st (rtRel c.R)) :
    Eventually (step1 Host.exe) (Done c) st := by
  obtain ⟨⟨σ', pv, lines', mid, h41⟩, h40, h38⟩ := hA.p
  have hg5 : g 5 = c.ps := hA.fixed.regs .rdi
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  refine At2.walk hp hA wPush (by simp [AllOf, Stop.RetOk])
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inl ?_), trivial⟩
  obtain ⟨hpc', hrsp, hsavedR, hsame⟩ := hA.exit hm hpc (lim := pushLim) (by decide +kernel)
  -- The call may release the runtime's memory, the workers' old lines and the proof's old block it gave up.
  have hsaved : SavedOff (fun q => RtMem c.σ c.T c.sc.lines c.m0.dmem q ∨ InRegions (c.h.proof.block 1) q) c.m0 st'.data :=
    saved_rt (K := fun p => RtMem c.σ c.T c.sc.lines c.m0.dmem p ∨ InRegions c.old p) hsavedR fun _ h => h
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf (lim := pushLim) (by decide +kernel)
  -- The proof's block.
  obtain ⟨hhdr, hblk, hbytes⟩ := mid.vec
  have hroom24 : c.proof.length + 24 ≤ pv.cap.toNat := mid.room
  have hcap0 : pv.cap ≠ 0 := fun h0 => by rw [h0] at hroom24; simp at hroom24
  have hpvb : pv.block 1 = [(pv.ptr, 1 * pv.cap.toNat)] := by
    simp only [VecHdr.block, ite_eq_right hcap0]
  have hpvM : (pv.ptr, 1 * pv.cap.toNat) ∈ pv.block 1 := by rw [hpvb]; exact List.mem_singleton_self _
  have hpvL := hblk _ hpvM
  have nwB : NoWrap pv.ptr pv.cap.toNat := by simpa using hpvL.2.2
  have hpnw := he.ps_nw
  have hlenN : (BitVec.ofNat 64 c.proof.length).toNat = c.proof.length := by
    have := pv.cap.isLt; rw [BitVec.toNat_ofNat]; omega
  have hslot : ∀ a, InRange (g 41) 24 a → InRange pv.ptr (1 * pv.cap.toNat) a := fun a h => by
    rw [h41] at h; rw [Nat.one_mul]; exact InRange.of_off h (by omega) nwB
  have hb0 : (push.envAt k g st.data).regions[0]? = some (rspOf c.m0 - BitVec.ofNat 64 672, 680) := by
    rw [← hg17]; rfl
  have hb1 : (push.envAt k g st.data).regions[1]? = some (c.ps, 288) := by rw [← hg5]; rfl
  have hb2 : (push.envAt k g st.data).regions[2]? = some (g 41, 24) := rfl
  have hnw2 : NoWrap (g 41) 24 := hA.wf.noWrap 2 _ _ hb2
  have hB := base_toNat he
  have hst := he.stack
  have hnS := n_S c
  have hst1 := hst.1
  have hst2 := hst.2.1
  have hnwF : NoWrap (rspOf c.m0 - BitVec.ofNat 64 672) 680 := by unfold NoWrap; omega
  -- The bytes the walks wrote: the frame, the state, the slot.
  have hreg : ∀ {a : BitVec 64}, InLim (push.envAt k g st.data) (push.dirty ++ pushLim) a →
      InRange (rspOf c.m0 - BitVec.ofNat 64 672) 672 a ∨ InRange c.ps psSize a ∨ InRange (g 41) 24 a :=
    fun h => by
      rcases inLim_cons h with h | h
      · exact .inl (inLim_single hb0 (by unfold NoWrap at hnwF ⊢; omega) h)
      rcases inLim_cons h with h | h
      · exact .inr (.inl (inLim_single hb1 hpnw h))
      rcases inLim_cons h with h | h
      · exact .inr (.inl (InRange.mono (inLim_single hb1 (by unfold NoWrap psSize at *; omega) h)
          (by decide)))
      · exact .inr (.inr (inLim_single hb2 hnw2 h))
  have hlim : ∀ {a : BitVec 64}, InLim (push.envAt k g st.data) pushLim a →
      (∃ j, 256 ≤ j ∧ j < 264 ∧ a = c.ps + BitVec.ofNat 64 j) ∨ InRange (g 41) 24 a := fun {a} h => by
    rcases inLim_cons h with h | h
    · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      rw [List.mem_singleton] at hq
      subst hq
      rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      refine .inl ⟨a.toNat - c.ps.toNat, by simp only at h1; omega, by simp only at h2; omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      unfold NoWrap at hpnw
      simp only at h1 h2
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · exact .inr (inLim_single hb2 hnw2 h)
  -- The slot's bytes are the proof's block's: the old one or handed out.
  have hsrc : ∀ a, InRange (g 41) 24 a → DispatchMem c.n c.σ c.p c.wp c.T c.sc c.m0 a ∨
      InRegions c.old a := fun a h => by
    obtain ⟨i, hi, rfl⟩ := InRange.exists (hslot a h)
    rcases mid.moved with e | hh
    · exact .inr ⟨(pv.ptr, 1 * pv.cap.toNat), e ▸ hpvM, inRange_add _ hi⟩
    · rcases ((hh _ hpvM).2.2 i hi).1 with h | h | h | h | h | ⟨j, hj, h⟩
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr (.inl h)))
      · exact .inr h
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr (.inl h)))
      · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨j, hj, .inr h⟩)))))
  have hsN : (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.n := stk_toNat he
  have hfrS : ∀ {a : BitVec 64}, InRange (rspOf c.m0 - BitVec.ofNat 64 672) 672 a →
      scratch c.m0 c.n a := frame_scratch he
  have hfrStk : ∀ {a : BitVec 64}, InRange (rspOf c.m0 - BitVec.ofNat 64 672) 672 a →
      InRange c.stk.1 c.stk.2 a := fun h => (frame_in he (InRange.mono h (by decide))).1
  -- The runtime and the pool: the walk's writes are the state's and the proof's block's.
  have hrt' : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc c.old lines' c.m0 st'.data :=
    mid.rt.keep hk hs (fun q h => by
      rcases hlim h with ⟨j, -, hj, rfl⟩ | h
      · exact ps_rt he (by unfold psSize; omega) mid.rt fun b hb => hb
      · obtain ⟨i, hi, e⟩ := InRange.exists (hslot _ h)
        refine ⟨?_, mid.blkReads _ hpvM _ (hslot _ h)⟩
        rw [e]
        exact mid.rt.1.2.1.1 _ hpvL.1 i hi)
      fun l hl i hi h => by
        rcases hlim h with ⟨j, -, hj, e⟩ | h
        · exact he.gotPs l hl i hi (by rw [e]; exact inRange_add _ (by unfold psSize; omega))
        · exact mid.rt.1.2.2.2.1 _ hpvL.1 l hl i hi (hslot _ h)
  -- What the run wrote.
  have hso : SameOutside c.m0.dmem st'.data.dmem (fun q => DispatchMem c.n c.σ c.p c.wp c.T c.sc c.m0 q ∨
      InRange c.ps psSize q ∨ InRegions c.old q ∨ InRange c.it 1 q) := hsame.mono fun q h => by
    rcases h with h | h | h | h
    · rcases hreg h with h | h | h
      · exact .inl (.inl (hfrS h))
      · exact .inr (.inl h)
      · rcases hsrc q h with h | h
        · exact .inl h
        · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (by rw [h]; show (c.it - c.it).toNat < 1; rw [BitVec.sub_self]; decide)))
    · exact (out_post h).imp_right fun h => .inr (.inl h)
    · exact .inl (.inr (.inr (.inl h)))
  -- The bytes not written: the state's but its length, the openings' header and blocks.
  have hnotW : ∀ {a : BitVec 64}, (∀ j, 256 ≤ j → j < 264 → a ≠ c.ps + BitVec.ofNat 64 j) →
      ¬InRange (g 41) 24 a → st'.data.dmem.get? a = st.data.dmem.get? a := fun h1 h2 =>
    hs _ fun h => (hlim h).elim (fun ⟨j, hj1, hj2, e⟩ => h1 j hj1 hj2 e) h2
  have hslotPs : ∀ i < psSize, ¬InRange (g 41) 24 (c.ps + BitVec.ofNat 64 i) := fun i hi h => by
    have hap := (Disjoint.head_apart mid.disj _ (show (pv.ptr, 1 * pv.cap.toNat) ∈
      ({ c.h with proof := pv } : PsHeap).blocks by simp [PsHeap.blocks, hpvb]))
    exact not_inRange_of_apart hap hpnw (by simpa using nwB) hi (hslot _ h)
  have hfs : FsAt st'.data.dmem c.ps (sF c x) := FsAt.keep mid.fs (R := fun a => st'.data.dmem.get? a ≠
      st.data.dmem.get? a) (fun q hq => by by_contra h; exact hq h) fun i hi h => h (hnotW
    (fun j h1 h2 e => by
      have := congrArg BitVec.toNat e
      rw [toNat_add_ofNat _ _ (by unfold NoWrap psSize at hpnw; unfold stateSize at hi; omega),
        toNat_add_ofNat _ _ (by unfold NoWrap psSize at hpnw; omega)] at this
      unfold stateSize at hi; omega)
    (hslotPs i (Nat.lt_of_lt_of_le hi (by decide))))
  -- The nonce's bytes after the proof's, the length increased by 24.
  have hfw1 : ∀ j < 8, findWrite 1 (256 + j) wPush.S0.mem =
      some (.bin .add .W64 (.lit 24) (.var 40), j) := by decide +kernel
  have hfw2 : ∀ j < 24, findWrite 2 j wPush.S0.mem =
      some (if j < 8 then (.var 38, j) else (.lit 0, j % 8)) := by decide +kernel
  have hxB : BytesAt st'.data.dmem (pv.ptr + BitVec.ofNat 64 c.proof.length)
      (LeanVM.Prover.nonceOf x.toNat).toBytes := by
    intro j hj
    rw [length_toBytes] at hj
    rw [← h41, hm.mem 2 (g 41) 24 hb2 j hj, memByte, hfw2 j hj, List.getElem_eq_getD 0, toBytes_nonceOf]
    by_cases h8 : j < 8
    · simp only [h8, ↓reduceIte, Option.some.injEq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [NativeRustc.length_wordBytes]; exact h8),
        ← List.getD_eq_getElem?_getD, NativeRustcProverX64.Transcript.Observe.getD_wordBytes _ h8]
      show Sym.byteOf (g 38) j = _
      rw [h38]
    · simp only [h8, ↓reduceIte, Option.some.injEq]
      rw [getD_append_right' _ _ (by rw [NativeRustc.length_wordBytes]; omega), NativeRustc.length_wordBytes,
        List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt (by unfold scalarSize at hj; omega)]
      simp [Sym.byteOf, Sym.eval]
  have hlenW : WordAt st'.data.dmem (c.ps + BitVec.ofNat 64 proofOff + 16#64) 8
      (c.proof ++ (LeanVM.Prover.nonceOf x.toNat).toBytes).length := by
    have hw := wordAt_of_bytes (d := st'.data.dmem) (a := c.ps + BitVec.ofNat 64 256)
      (w := BitVec.ofNat 64 24 + g 40) fun j hj => by
        rw [addr_add, ← hg5, hm.mem 1 (g 5) 288 rfl (256 + j) (by omega), memByte, hfw1 j hj]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rfl
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
    convert hw using 1
    rw [List.length_append, length_toBytes, h40, BitVec.toNat_add, BitVec.toNat_ofNat, hlenN]
    have := pv.cap.isLt
    show c.proof.length + 24 = (24 % 2 ^ 64 + c.proof.length) % 2 ^ 64
    omega
  have hhdrKeep : ∀ o, o < 16 → st'.data.dmem.get? (c.ps + BitVec.ofNat 64 proofOff + BitVec.ofNat 64 o) =
      st.data.dmem.get? (c.ps + BitVec.ofNat 64 proofOff + BitVec.ofNat 64 o) := fun o ho => by
    rw [addr_add]
    exact hnotW (fun j h1 h2 e => by
        have := congrArg BitVec.toNat e
        rw [toNat_add_ofNat _ _ (by unfold NoWrap psSize at hpnw; unfold proofOff; omega),
          toNat_add_ofNat _ _ (by unfold NoWrap psSize at hpnw; omega)] at this
        unfold proofOff at this; omega)
      (hslotPs _ (by unfold proofOff psSize; omega))
  have hvec' : BytesVecAt σ' st'.data.dmem (c.ps + BitVec.ofNat 64 proofOff) pv
      (c.proof ++ (LeanVM.Prover.nonceOf x.toNat).toBytes) := by
    refine ⟨⟨hhdr.1.of_agree fun i hi => hhdrKeep i (by omega), ?_, hlenW, ?_⟩,
      BlocksLive.keep hblk hk, BytesAt.append (BytesAt.keep hbytes (R := fun a => st'.data.dmem.get? a ≠
      st.data.dmem.get? a) (fun q hq => by by_contra h; exact hq h) fun i hi h => h ?_) hxB⟩
    · have h8 := hhdr.2.1
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl] at h8 ⊢
      exact h8.of_agree fun i hi => by
        rw [addr_add (c.ps + BitVec.ofNat 64 proofOff) 8 i]; exact hhdrKeep (8 + i) (by omega)
    · rw [List.length_append, length_toBytes]; exact hroom24
    · refine hnotW (fun j h1 h2 e => ?_) fun h => ?_
      · have hin : InRange pv.ptr (1 * pv.cap.toNat) (c.ps + BitVec.ofNat 64 j) := by
          rw [← e, Nat.one_mul]; exact inRange_add _ (by omega)
        exact not_inRange_of_apart ((Disjoint.head_apart mid.disj _ (show (pv.ptr, 1 * pv.cap.toNat) ∈
          ({ c.h with proof := pv } : PsHeap).blocks by simp [PsHeap.blocks, hpvb]))) hpnw
          (by simpa using nwB) (show j < psSize by unfold psSize; omega) hin
      · rw [h41] at h
        change (pv.ptr + BitVec.ofNat 64 i - (pv.ptr + BitVec.ofNat 64 c.proof.length)).toNat < 24 at h
        unfold NoWrap at nwB
        rw [BitVec.toNat_sub, toNat_add_ofNat _ i (by omega), toNat_add_ofNat _ c.proof.length (by omega)] at h
        omega
  -- `IN_TASK`, still clear.
  have hgi : GrindShared c.p c.wp c.T c.tb c.cell c.m0.dmem c.it := by
    refine .inr (.inr ?_)
    show ((c.tb + addrOf inTaskDtpoffLabel) - (c.tb + addrOf inTaskDtpoffLabel)).toNat < 1
    rw [BitVec.sub_self]; decide
  have hitSelf : InRange c.it 1 c.it := by
    show (c.it - c.it).toNat < 1
    rw [BitVec.sub_self]; decide
  have hit' : WordAt st'.data.dmem c.it 1 0 := WordAt.keep mid.it hs fun i hi h => by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero] at h
    rcases hlim h with ⟨j, -, hj, e⟩ | h
    · exact (he.shared _ hgi).1 ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_self ..))), by
          rw [e]; exact inRange_add _ (show j < psSize by unfold psSize; omega)⟩
    · exact mid.blkIt _ hpvM (hslot _ h)
  -- The pool's memory and `IN_TASK`, none of the runtime's.
  have hpoolNO : ∀ q, PoolMem c.p c.wp c.T st'.data.dmem q ∨ InRange c.it 1 q → ¬σ'.own q := by
    rintro q (h | h)
    · have h0 := PoolByte.of_later hrt' h
      exact shared_rt (off_call (he.pool_off h0)) (he.pool_mapped h0) hrt' fun b hb => hb
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      obtain rfl : j = 0 := by omega
      rw [BitVec.add_zero]
      have hmap := he.inTask.1 0 (by decide)
      rw [BitVec.add_zero] at hmap
      exact shared_rt (off_call (he.shared _ hgi)) (by rw [hmap]) hrt' fun b hb => hb
  -- The stack apart from the state and its blocks, the proof's block the new one.
  have hdisj : Statement.TranscriptTier.Disjoint
      (stackRegion c.m0 c.n :: (c.ps, psSize) :: ({ c.h with proof := pv } : PsHeap).blocks) := by
    refine Disjoint.cons he.stk_nw (fun r hr => ?_) mid.disj
    rcases List.mem_cons.mp hr with rfl | hr
    · exact he.stk_ps
    simp only [PsHeap.blocks, List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · exact mid.stkApart r hr
    · exact he.stk_apart r (List.mem_append_right _ (List.mem_cons_of_mem _
        (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inr hr))))
    · exact he.stk_apart r (List.mem_append_right _ (List.mem_cons_of_mem _
        (by simp only [PsHeap.blocks, List.mem_append]; exact .inr hr)))
  -- The openings: their header and blocks as at the entry, the blocks live.
  have hpw : (pv.block 1 ++ c.oblocks).Pairwise fun a b => Apart a.1 a.2 b.1 b.2 := by
    simpa [PsHeap.blocks, PsCall.oblocks, List.append_assoc] using (List.pairwise_cons.mp mid.disj.2).2
  have hopen : OpenAt c σ' st'.data.dmem := by
    refine (OpenAt.keep_rt (open0 he) (R := fun a => st'.data.dmem.get? a ≠
      c.m0.dmem.get? a) (fun q hq => by by_contra h; exact hq h) fun a ha => ⟨fun hin => ha ?_,
        fun b hb hin => ha ?_⟩).relive fun q hq => oblock_live he hrt' hq
    · obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      unfold vecSize at hi
      rw [addr_add]
      refine (hnotW (fun j h1 h2 e => ?_) (hslotPs _ (by unfold openingsOff psSize; omega))).trans
        (mid.hdrO _ (by omega) (by unfold openingsOff psSize; omega))
      have := congrArg BitVec.toNat e
      rw [toNat_add_ofNat _ _ (by unfold NoWrap psSize at hpnw; unfold openingsOff; omega),
        toNat_add_ofNat _ _ (by unfold NoWrap psSize at hpnw; omega)] at this
      unfold openingsOff at this; omega
    · obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      have off := oblock_off he hb hi
      refine hsame _ fun h => ?_
      rcases h with h | h | h | h
      · rcases hreg h with h | h | h
        · exact off.1 (hfrStk h)
        · exact off.2.1 h
        · exact not_both_of_apart ((List.pairwise_append.mp hpw).2.2 _ hpvM b hb)
            (by simpa using nwB) ((open0 he).live he.ps.2.2.2.2.1 b hb).2.2 (hslot _ h) (inRange_add _ hi)
      · exact off.2.2.1 (by rw [h]; exact hitSelf)
      · exact off.2.2.2.1 h
      · have := off.2.2.2.2.1
        unfold Unm at h
        rw [Option.isNone_iff_eq_none] at h
        rw [h] at this
        exact absurd this (by decide)
  have hal : (reg st'.data .rax).setWidth 8 = 0 := by
    rw [show reg st'.data .rax = _ from hm.regs .rax (.lit 0) (by decide +kernel)]
    rfl
  exact ⟨hpc', hrsp, σ', pv, lines', hrt', hsaved, hso, fun b hb => (hblk b hb).1, MovedD.kept mid.moved hk, hit',
    hm.df.trans mid.df, mid.psNO, hpoolNO, hdisj, .inr ⟨LeanVM.Prover.nonceOf x.toNat, mid.found, hal,
      hfs, hvec', hopen.1, hopen.2.1, he.ps.2.2.2.2.1, hopen.2.2, mid.disj⟩⟩

/-- **No nonce found**: after the last window with no hit (`join_spec`'s return leaf), `IN_TASK`
cleared, AL `1`, the return, the state, the proof and the openings as at the entry: `GrindPost`'s
case of no nonce (`grindFound_eq`: no batch of the `2^19` hits). -/
theorem miss_exit {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH joinW (Pj c n) g st (rtRel c.R0))
    (hmiss : ∀ b < 512 * 1024, batchHits (tmplOf c.sponge) (posOf c.sponge)
      (grindMask Whir.queryGrindingBits) b = false) (st' : MachineState)
    (hl : Leaf.Holds (joinW.envAt k g st.data) k
      ⟨[(.cmp .eq .W64 (.bin .sub .W64 (.var 32) (.lit 1)) (.lit 0), true),
        (.cmp .eq .W64 (.load 0 88 8) (.lit 18446744073709551615), true)], wJoinW.S0,
        .ret (.var 16)⟩ st') :
    Done c st' := by
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hex, hwin, hfw, hdec⟩ := ret_leafS
  obtain ⟨⟨-, hdf, -, -, h34, -, -, -, -, hold, σ', lines', hrt⟩, -⟩ := hA.p
  obtain ⟨hpc', hrsp, hsavedR, hsame⟩ := hA.exit hm hpc hex
  have hsaved0 : SavedOff (RtMem c.σ c.T c.sc.lines c.m0.dmem) c.m0 st'.data :=
    dispatch_saved (σ := c.σ) (T := c.T) (lines := c.sc.lines) hsavedR fun _ h => h
  have hsaved : SavedOff (fun q => RtMem c.σ c.T c.sc.lines c.m0.dmem q ∨ InRegions (c.h.proof.block 1) q) c.m0 st'.data :=
    ⟨hsaved0.1, fun p hn => hsaved0.2 p fun h => hn (.inl h)⟩
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hwin
  have hB := base_toNat he
  have hst1 := he.stack.1
  have hst2 := he.stack.2.1
  have hnwF : NoWrap (rspOf c.m0 - BitVec.ofNat 64 672) 680 := by unfold NoWrap; omega
  have hb0 : (joinW.envAt k g st.data).regions[0]? = some (rspOf c.m0 - BitVec.ofNat 64 672, 680) := by
    rw [← hg17]; rfl
  have hb3 : (joinW.envAt k g st.data).regions[3]? = some (g 34, 1) := rfl
  have hitSelf : InRange c.it 1 c.it := by
    show (c.it - c.it).toNat < 1
    rw [BitVec.sub_self]; decide
  have hit1 : ∀ {q : BitVec 64}, InLim (joinW.envAt k g st.data) [(3, 0, 1)] q → q = c.it := fun h => by
    have h' := inLim_single (r := 3) (lo := 0) (hi := 1) hb3 (by
      unfold NoWrap; have := (g 34).isLt; omega) h
    obtain ⟨j, hj, rfl⟩ := InRange.exists h'
    obtain rfl : j = 0 := by omega
    rw [BitVec.add_zero, h34]
  -- What the run wrote: the frame, `IN_TASK`, the outer memory.
  have hW : ∀ {q : BitVec 64}, InLim (joinW.envAt k g st.data) (joinW.dirty ++ [(3, 0, 1)]) q →
      InRange (rspOf c.m0 - BitVec.ofNat 64 672) 672 q ∨ q = c.it := fun h => by
    rcases inLim_cons h with h | h
    · exact .inl (inLim_single hb0 (by unfold NoWrap at hnwF ⊢; omega) h)
    rcases inLim_cons h with h | h
    · exact .inr (hit1 h)
    · exact .inr (hit1 h)
  have keep0 : ∀ q, (c.m0.dmem.get? q).isSome → ¬InRange c.stk.1 c.stk.2 q → ¬InRange c.it 1 q →
      ¬Out c q → st'.data.dmem.get? q = c.m0.dmem.get? q := fun q hmap hst hit ho => hsame q fun h => by
    rcases h with h | h | h | h
    · rcases hW h with h | rfl
      · exact hst (frame_in he (InRange.mono h (by decide))).1
      · exact hit hitSelf
    · exact h
    · exact ho h
    · unfold Unm at h
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at hmap
      exact absurd hmap (by decide)
  -- The state, the proof's old block and the openings' blocks as at the entry.
  have hps : ∀ i < psSize, st'.data.dmem.get? (c.ps + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (c.ps + BitVec.ofNat 64 i) := fun i hi => by
    obtain ⟨t1, t2, t3, t4⟩ := ps_off he hi
    exact keep0 _ t4 t1 t2 t3
  have hold' : ∀ q, InRegions c.old q → st'.data.dmem.get? q = c.m0.dmem.get? q := fun q hq =>
    (hs q fun h => (he.old_off hq).2.2.1 (by rw [hit1 h]; exact hitSelf)).trans (hold q hq)
  have hob : ∀ b ∈ c.oblocks, ∀ i < b.2, st'.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi => by
    obtain ⟨t1, -, t3, t4, t5, -⟩ := oblock_off he hb hi
    exact keep0 _ t5 t1 t3 t4
  -- The runtime and the pool: the walk wrote `IN_TASK` only.
  have hrt' : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc [] lines' c.m0 st'.data :=
    hrt.keep hk hs (fun q h => by rw [hit1 h]; exact it_rt he hrt)
      fun l hl i hi h => he.itGot l hl i hi (by rw [hit1 h]; exact hitSelf)
  have hlive : ∀ b ∈ c.old, b ∈ σ'.live := fun b hb =>
    hrt.2.1 b (he.ps.2.1.2.1 b hb).1 (old_not_line he hb) (by simp)
  have hrtO : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc c.old lines' c.m0 st'.data :=
    hrt'.freed_mono (by simp)
  have hso : SameOutside c.m0.dmem st'.data.dmem (fun q => DispatchMem c.n c.σ c.p c.wp c.T c.sc c.m0 q ∨
      InRange c.ps psSize q ∨ InRegions c.old q ∨ InRange c.it 1 q) := hsame.mono fun q h => by
    rcases h with h | h | h | h
    · rcases hW h with h | rfl
      · exact .inl (.inl (frame_scratch he h))
      · exact .inr (.inr (.inr hitSelf))
    · exact h.elim
    · exact (out_post h).imp_right fun h => .inr (.inl h)
    · exact .inl (.inr (.inr (.inl h)))
  -- `IN_TASK` cleared.
  have hit' : WordAt st'.data.dmem c.it 1 0 := by
    refine ProverAsm.Runtime.wordAt_of_digits (by decide) fun i hi => ?_
    obtain rfl : i = 0 := by omega
    have e : (joinW.envAt k g st.data).base 3 = c.it := h34
    rw [← e]
    have := hm.mem 3 (g 34) 1 rfl 0 (by decide)
    rw [show g 34 = (joinW.envAt k g st.data).base 3 from rfl] at this
    rw [this]
    unfold memByte
    rw [hfw]
    rfl
  -- The pool's memory and `IN_TASK`, none of the runtime's.
  have hgi : GrindShared c.p c.wp c.T c.tb c.cell c.m0.dmem c.it :=
    .inr (.inr hitSelf)
  have hpoolNO : ∀ q, PoolMem c.p c.wp c.T st'.data.dmem q ∨ InRange c.it 1 q → ¬σ'.own q := by
    rintro q (h | h)
    · have h0 := PoolByte.of_later hrt' h
      exact shared_rt (off_call (he.pool_off h0)) (he.pool_mapped h0) hrt' (by simp)
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      obtain rfl : j = 0 := by omega
      rw [BitVec.add_zero]
      have hmap := he.inTask.1 0 (by decide)
      rw [BitVec.add_zero] at hmap
      exact shared_rt (off_call (he.shared _ hgi)) (by rw [hmap]) hrt' (by simp)
  -- No nonce.
  have hnone : grindFound c.sponge = none := by
    rw [grindFound_eq (FsAt.count_le he.fs)]
    have hf : (List.range ProverAsm.Model.Transcript.batches).find? (fun b => batchHits (tmplOf c.sponge) (posOf c.sponge)
        (grindMask Whir.queryGrindingBits) b) = none :=
      List.find?_eq_none.mpr fun b hb => by
        have := List.mem_range.mp hb
        rw [ProverAsm.Runtime.batches_eq] at this
        simp [hmiss b (by omega)]
    rw [hf]
    rfl
  have hal : (reg st'.data .rax).setWidth 8 = 1 := by
    split at hdec
    · rename_i o hr
      rw [show reg st'.data .rax = _ from hm.regs .rax _ hr]
      exact setWidth_merge8 _ _
    · cases hdec
  -- The state, the proof and the openings as at the entry.
  have hsoR : SameOutside c.m0.dmem st'.data.dmem (fun q => st'.data.dmem.get? q ≠ c.m0.dmem.get? q) :=
    fun q hq => by by_contra h; exact hq h
  have hfs : FsAt st'.data.dmem c.ps c.sponge :=
    FsAt.keep he.fs hsoR fun i hi h => h (hps i (Nat.lt_of_lt_of_le hi (by decide)))
  have hvec := vec_now he (fun i _ h2 => hps i h2) (fun q hq => hold' q hq) (hA.kept.trans hk) hlive
  have hopen : OpenAt c σ' st'.data.dmem := by
    refine (OpenAt.keep_rt (open0 he) hsoR fun a ha => ⟨fun hin => ha ?_,
        fun b hb hin => ha ?_⟩).relive fun q hq => oblock_live he hrtO hq
    · obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      unfold vecSize at hi
      rw [addr_add]
      exact hps _ (by unfold openingsOff psSize; omega)
    · obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      exact hob b hb i hi
  exact .inl ⟨hpc', hrsp, σ', c.h.proof, lines', hrtO, hsaved, hso, fun b hb => hlive b hb, .inl rfl,
    hit', hm.df.trans hdf, fun q ⟨r, hr, hin⟩ => by
      rw [List.mem_singleton] at hr
      subst hr
      obtain ⟨j, hj, rfl⟩ := InRange.exists hin
      exact (ps_rt he hj hrt').1,
    hpoolNO, stk_disj he, .inl ⟨hnone, hal, rfl,
      List.map_congr_left fun i hi => by rw [hps i (List.mem_range.mp hi)],
      hfs, hvec, hopen.1, hopen.2.1, he.ps.2.2.2.2.1, hopen.2.2, he.ps.2.2.2.2.2.2⟩⟩

end

end

end ProverAsm.Transcript.X64Tier.Grind
