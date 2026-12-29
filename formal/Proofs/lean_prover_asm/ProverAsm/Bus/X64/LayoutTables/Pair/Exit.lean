module

public import ProverAsm.Bus.X64.LayoutTables.Pair.Push
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Pair.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesPair

/-!
# `pair`: `pull`'s store and the return

From `t2` the code stores the moved `pull` `Vec` in the slot and `pull`'s length one more, and returns
(`t2_step`): both `Vec`s hold their old elements and the moved bytes, the old blocks among the live ones
replaced by the buffers (`PairPost`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Pair

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)
open ProverX64V3Clmul.Verifier.FlushesPair

set_option Elab.async false

@[expose] public section

/-- The leaf's writes: `pull`'s length, the slot. -/
abbrev limT2 : List (Nat × Nat × Nat) := [(1, 40, 48), (3, 0, 24)]

sym_walk wT2 := run code (jumpTable code) cuts t2.i t2.S

/-- **The return.** -/
theorem t2_exit : exitOk 48 t2.toCut wT2.S0 (.var 16) limT2 = true := by decide +kernel

theorem slot_writes2 : ∀ j < 3, ∀ t < 8, findWrite 3 (8 * j + t) wT2.S0.mem = some (.load 2 (8 * j) 8, t) := by
  decide +kernel

theorem t2_unwritten : ∀ o ∈ [0, 8, 16, 24, 32], ∀ i < 8, findWrite 1 (o + i) wT2.S0.mem = none := by
  decide +kernel

theorem len_written : ∀ t < 8, findWrite 1 (40 + t) wT2.S0.mem = some (mkAdd64 (.var 26) (.lit 1), t) := by
  decide +kernel

/-- The heap with its two buffers swapped. -/
theorem Heap.swap [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {bP bL : Buf} {m0 : MachineData} {cP cL : Buf}
    {xP xL : List UInt8} {d : MachineData} (h : Heap rt σ0 bP bL m0 cP cL xP xL d) :
    Heap rt σ0 bP bL m0 cL cP xL xP d := by
  obtain ⟨σ, hrt, hperm, hP, hL⟩ := h
  exact ⟨σ, hrt, hperm.trans (List.perm_append_comm.append_right _), hL, hP⟩

/-- A `usize` of `n < 2^64` plus one. -/
theorem toNat_add_one {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) : (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simpa using h)]
  rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat}
  {m0 : MachineData}

/-- Where a run of `pair` ends: the return with `PairPost`, or a stop entry. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (bP bL : Buf) (lP lL : Nat) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ PairPost rt S σ0 bP bL lP lL m0 st.data) ∨ AtStop st

/-- A buffer's block at the end: handed out of the runtime's memory, unmapped memory or an old block. -/
theorem handed_end (hpre : PairPre rt S σ0 bP bL lP lL m0) {σ : RtState} {d : MachineData} {c : Buf}
    {xs : List UInt8} (hc : BufOk σ0 bP bL m0 σ d c xs) :
    ∀ b ∈ c.block 24, Handed S σ0 σ (InRegions (bP.block 24 ++ bL.block 24)) m0 d b.1 b.2 := fun b hb => by
  obtain ⟨-, hn⟩ := hc.2.2.2.2.1 b hb
  refine ⟨hn.1, hn.2.1, fun i hi => ⟨?_, (hn.2.2 i hi).2, fun hs => ?_⟩⟩
  · rcases (hn.2.2 i hi).1 with (h | h) | h
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  · obtain ⟨hm, hx⟩ := stack_not_x hpre hs
    rcases (hn.2.2 i hi).1 with h | h
    · exact hx h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- **The live blocks at the end**: the entry's with the old blocks replaced by the buffers. -/
theorem swapLive_end (hpre : PairPre rt S σ0 bP bL lP lL m0) {σ : RtState} {cP cL : Buf}
    (hperm : σ.live.Perm (cP.block 24 ++ cL.block 24 ++ (old bP bL).foldl List.erase σ0.live)) :
    SwapLive σ0 σ (bP.block 24 ++ bL.block 24) (cP.block 24 ++ cL.block 24) := by
  have hy : ∀ y ∈ old bP bL, ¬Apart y.1 y.2 y.1 y.2 := fun y hy => by
    rcases List.mem_append.mp hy with h | h <;>
      exact not_apart_self (by rw [(mem_block h).1]; simp only; have := (mem_block h).2; omega)
  -- the old blocks: pairwise apart, so each once, and live
  have hpwo : (old bP bL).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 :=
    (hpre.2.2.2.2.2.2.2.2.2.1.2).sublist (List.sublist_append_right [_, _, _, _] _)
  have hnd : (old bP bL).Nodup :=
    hpwo.imp_of_mem (R := fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) fun {a _} ha _ hab he =>
      hy a ha (by subst he; exact hab)
  have hlive : ∀ y ∈ old bP bL, y ∈ σ0.live := fun y hy => (hpre.2.2.2.2.2.2.1 y hy).1
  refine ⟨(old bP bL).foldl List.erase σ0.live, List.perm_iff_count.mpr fun b => ?_, ?_⟩
  · rw [List.count_append, count_foldl_erase, hnd.count]
    split
    · have := List.count_pos_iff.mpr (hlive b ‹_›)
      omega
    · omega
  · exact hperm

/-- **From `t2` to the return**: `pull`'s store, then `PairPost`. -/
theorem t2_step (hp : Placed code k) (hpre : PairPre rt S σ0 bP bL lP lL m0) (hS : 48 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 bP bL S m0) (Hp σ0 bP bL m0) t2 (PT2 rt σ0 bP bL lP lL m0) g st
        (rtRel (σX σ0 bP bL).own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 bP bL lP lL m0) st := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨⟨hdf, h22, hlt, h26, hlt2, hheap⟩, h27⟩ := hA.p
  obtain ⟨σA, -, -, -, hLA⟩ := id hheap
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have hb0 : (t2.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [← h17]; rfl
  have hb1 : (t2.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 48) := by
    rw [show reg m0 .rdi = g 5 from (hA.fixed.regs .rdi).symm]; rfl
  have hb2 : (t2.regions g)[2]? = some (reg m0 .rdx, 24) := by
    rw [show reg m0 .rdx = g 3 from (hA.fixed.regs .rdx).symm]; rfl
  have hb3 : (t2.envAt k g st.data).regions[3]? = some (g 25 + BitVec.ofNat 64 (24 * lL), 24) := by
    rw [← h27]; rfl
  have hxL : (NativeRustcX64.bytesOf m0.dmem bL.ptr (24 * lL)).length = 24 * lL := by
    simp [NativeRustcX64.bytesOf]
  have hw : writesWithin wT2.S0 limT2 = true := by decide +kernel
  -- a byte of the slot: in `pull`'s buffer
  have hslotB : ∀ a, InLim (t2.envAt k g st.data) [(3, 0, 24)] a →
      ((σX σ0 bP bL).own a ∨ Unm m0 a) := fun a h => by
    have hin := inLim_one hb3 (hA.wf.noWrap 3 _ _ hb3) le_rfl h
    have hb0 := hLA.blk (i := 24 * lL) (by show _ < 24 * (g 24).toNat; omega)
    have hnw := hb0.2.2.2.2.1
    replace hnw : (g 25).toNat + 24 * (g 24).toNat ≤ 2 ^ 64 := hnw
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hin
    obtain ⟨j, hj, rfl⟩ := addr_of_range (b := g 25) (a := a) (n := 24 * (g 24).toNat) (by omega) (by omega)
    exact (hLA.blk hj).1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wT2 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc t2_exit
  have hheap' := (hheap.swap.push (ys := NativeRustcX64.bytesOf m0.dmem (reg m0 .rdx) 24)
    (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) (holeKept_of_match hm hA.wf rfl) (fun a ha => ?_)
    (by rw [hxL]; simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]
        show _ ≤ 24 * (g 24).toNat; omega)
    (by
      rw [hxL]
      exact moved_bytes hm (rs := 2) hb3 slot_writes2 fun i hi => by
        rw [show (t2.envAt k g st.data).base 2 = reg m0 .rdx from Env.base_eq hb2]
        exact fixed_kept hpre hS hA hb2 (fun q hq => rs_take_fixed (c := t2) (p := 3) (by decide) (by decide) hq)
          (by decide +kernel) hi)).swap
  rotate_left
  · rcases inLim_append.mp (inLim_sub (l' := [(1, 40, 48)] ++ [(3, 0, 24)]) (by decide) ha) with h | h
    · obtain ⟨hmine, hg⟩ := limW_ok hpre hS hA.fixed (c := t2) (by decide +kernel) h
      exact .inl ⟨⟨hmine.not_x, hmine.not_unm⟩, hg⟩
    · refine .inr ?_
      rw [hxL]
      exact inLim_one hb3 (hA.wf.noWrap 3 _ _ hb3) le_rfl h
  obtain ⟨σ', hrt, hperm, hP, hL⟩ := hheap'
  -- the `Flushes`' words
  have hrdi1 : (t2.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 48) := hb1
  have u0 := usize_known hA hm (r := 1) (off := 0) (v := .var 20) (by decide) hb1 (by decide)
    (t2_unwritten 0 (by decide))
  have u8 := usize_known hA hm (r := 1) (off := 8) (v := .var 21) (by decide) hb1 (by decide)
    (t2_unwritten 8 (by decide))
  have u16 := usize_known hA hm (r := 1) (off := 16) (v := mkAdd64 (.var 22) (.lit 1)) (by decide) hb1
    (by decide) (t2_unwritten 16 (by decide))
  have u24 := usize_known hA hm (r := 1) (off := 24) (v := .var 24) (by decide) hb1 (by decide)
    (t2_unwritten 24 (by decide))
  have u32 := usize_known hA hm (r := 1) (off := 32) (v := .var 25) (by decide) hb1 (by decide)
    (t2_unwritten 32 (by decide))
  have u40 : UsizeAt st'.data.dmem (reg m0 .rdi + BitVec.ofNat 64 40)
      ((mkAdd64 (.var 26) (.lit 1)).eval (t2.envAt k g st.data)).toNat :=
    usizeAt_of_bytes (word_at hm hb1 (by decide) len_written)
  have hlP1 : ((mkAdd64 (.var 22) (.lit 1)).eval (t2.envAt k g st.data)).toNat = lP + 1 := by
    rw [eval_mkAdd64]
    show (g 22 + BitVec.ofNat 64 1).toNat = _
    rw [toNat_add_ofNat _ _ (by omega), h22]
  have hlL1 : ((mkAdd64 (.var 26) (.lit 1)).eval (t2.envAt k g st.data)).toNat = lL + 1 := by
    rw [eval_mkAdd64]
    show (g 26 + BitVec.ofNat 64 1).toNat = _
    rw [toNat_add_ofNat _ _ (by omega), h26]
  rw [hlP1] at u16
  rw [hlL1] at u40
  have hcap : ∀ {c : Buf} {σ d xs}, BufOk σ0 bP bL m0 σ d c xs → c.cap < 2 ^ 63 := fun h => by
    have := h.1; omega
  refine .done _ (.inl ⟨e1, e2, σ', bufOf g 20 21, bufOf g 24 25,
      ⟨rtPostFree_saved e3 fun _ h => h, hrt.1.1, hrt.1.2.1, e4.mono fun a h => ?_,
    fun a h => ?_, hrt.1.2.2, hrt.threads⟩,
    ⟨by rw [show reg m0 .rdi = reg m0 .rdi + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm]; exact u0, u8, u16,
      hlt, hcap hP, hP.2.1, hP.2.2.1⟩,
    ⟨u24, by rw [off, off, addr_add]; exact u32, by rw [off, off, addr_add]; exact u40, hlt2, hcap hL, hL.2.1,
      hL.2.2.1⟩,
    hP.1, hL.1, hP.2.2.2.2.2, hL.2.2.2.2.2, fun x hx => ?_, swapLive_end hpre hperm, .inr (handed_end hpre hP),
    .inr (handed_end hpre hL), fun p ⟨r, hr, hin⟩ => ?_, hm.df.trans hdf, hrt.hole⟩)
  · -- what changed
    have hx : ∀ {a}, (σX σ0 bP bL).own a ∨ Unm m0 a →
        σ0.own a ∨ scratch m0 S a ∨ (InRange (reg m0 .rdi) 48 a ∨ InRegions (bP.block 24 ++ bL.block 24) a) ∨
          (m0.dmem.get? a).isNone := fun h => by
      rcases h with (h | h) | h
      · exact .inl h
      · exact .inr (.inr (.inl (.inr h)))
      · exact .inr (.inr (.inr h))
    rcases h with h | h | h | h
    · rcases inLim_append.mp (inLim_sub (l' := [(0, 0, 48)] ++ ([(1, 0, 48), (1, 40, 48)] ++ [(3, 0, 24)]))
        (by decide) h) with h | h
      · have hin := inLim_one hb0 (hA.wf.noWrap 0 _ _ hb0) (by decide) h
        rw [inRange_iff (by rw [h48]; omega), h48] at hin
        refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
        omega
      · rcases inLim_append.mp h with h | h
        · exact .inr (.inr (.inl (.inl (inLim_region (by decide) hb1 (hA.wf.noWrap 1 _ _ hb1) h))))
        · exact hx (hslotB a h)
    · exact hx h
    · rcases h with h | h
      · exact hx (.inl h)
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
        omega
    · exact .inr (.inr (.inr h))
  · -- what the runtime owns
    rcases hrt.2 a h with (h | h) | h
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl h)
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨hl, hn⟩ := hP.2.2.2.2.1 x hx
      exact ⟨hl, hn.1, hn.2.1⟩
    · obtain ⟨hl, hn⟩ := hL.2.2.2.2.1 x hx
      exact ⟨hl, hn.1, hn.2.1⟩
  · rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨-, hnw, -⟩ := arg_facts (r := (reg m0 .rdi, 48)) hpre (by simp)
    replace hnw : (reg m0 .rdi).toNat + 48 ≤ 2 ^ 64 := hnw
    rw [inRange_iff hnw] at hin
    obtain ⟨i, hi, rfl⟩ := addr_of_range hin.1 hin.2
    exact (arg_mine (r := (reg m0 .rdi, 48)) hpre (by simp) hi).not_own hrt

end

end

end ProverAsm.Bus.X64.LayoutTables.Pair
