module

public import Elf.X64.Sym.Cfg.RtPost
public import ProverAsm.Transcript.X64Tier.Grind.Exit
public import ProverAsm.Transcript.X64Tier.Grown
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Transcript.X64Tier.Grind.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind

/-!
# `grind`'s growth of the proof's block

With fewer than 24 bytes free at `ground`, the walk calls `do_reserve_and_handle` on the proof's
`RawVecInner` (RDI the state's offset 240, RSI the proof's length, RDX `24`). The call stops, or
returns to `grown` (499) with the block grown (`reserve_call`): the runtime after the hit path's
dispatches and the swap of the old block for the new one (`DispatchRt.of_swap`, then
`DispatchRt.trans`), the new block handed out of the runtime's memory, unmapped memory or the old
block (`MovedD`). From `grown` the walk reloads the proof's length and joins `push` (`grown_push`).
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustcX64.Hasher NativeProver.Transcript
open ProverAsm.Statement.Commit.X64 (DispatchRt)
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)
open ProverAsm.Commit.X64 (Apart.symm InRange.exists)

set_option Elab.async false

sym_walk wGrown := run code (jumpTable code) cuts grown.i grown.S

@[expose] public section

/-- At `grown`: `Mid`, the nonce (ghost 38). -/
def Pr [Kraken.Labels] (c : Call) (x : UInt64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ σ' pv lines', Mid c x σ' pv lines' d) ∧ g 38 = x.toBitVec

/-- Two ranges of a byte at least, no byte of the first in the second, are apart. -/
theorem apart_of_inRange {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2)
    (h : ∀ i < n, ¬InRange b2 n2 (b + BitVec.ofNat 64 i)) : Apart b n b2 n2 := by
  refine Classical.byContradiction fun hc => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hc
  obtain ⟨i, hi, e⟩ := addr_of_range h1 h2
  refine h i hi (e ▸ ?_)
  show (a - b2).toNat < n2
  have := a.isLt
  have := b2.isLt
  rw [BitVec.toNat_sub]
  omega

/-- `Mid` where memory did not change. -/
theorem Mid.of_agree [Kraken.Labels] {c : Call} {x : UInt64} {σ' : RtState} {pv : VecHdr}
    {lines' : Nat → BitVec 64 × Nat} {d d' : MachineData} (h : Mid c x σ' pv lines' d)
    (hk : Kept d.dmem d'.dmem) (hag : ∀ q, d'.dmem.get? q = d.dmem.get? q) (hdf : d'.df = d.df) :
    Mid c x σ' pv lines' d' where
  df := hdf.trans h.df
  it := h.it.of_agree fun _ _ => hag _
  found := h.found
  rt := h.rt.keep hk (W := fun _ => False) (fun q _ => hag q) (fun _ h => h.elim) fun _ _ _ _ h => h
  fs := FsAt.keep h.fs (R := fun _ => False) (fun q _ => hag q) fun _ _ h => h
  vec := BytesVecAt.keep h.vec hk (R := fun _ => False) (fun q _ => hag q) (fun _ _ h => h) fun _ _ h => h
  room := h.room
  moved := MovedD.kept h.moved hk
  disj := h.disj
  stkApart := h.stkApart
  psNO := h.psNO
  hdrO := fun i h1 h2 => (hag _).trans (h.hdrO i h1 h2)
  blkReads := fun b hb q hq hr => h.blkReads b hb q hq
    (hr.imp_left (Or.imp_left (ProverX64V3Clmul.Runtime.poolMem_congr (fun q _ => hag q) q).mp))
  blkIt := h.blkIt

section
variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

/-- **The bytes a dispatch reads are data memory at the entry**: the pool's memory, `TOPOLOGY`'s,
`POOL`'s and `GLOBAL_PANIC_COUNT`'s bytes, the `WORKER_ID` word. -/
theorem reads_mapped {q : BitVec 64} (h : DispatchReads c.p c.wp c.T c.cell c.m0.dmem q) :
    (c.m0.dmem.get? q).isSome := by
  exact ProverAsm.Runtime.PoolReady.reads_mapped he.ready (.inl h)

/-- **A byte a dispatch reads, after calls that dispatch**: off the call's memory and the runtime's at the entry,
mapped then. -/
theorem reads_shared {σ' : RtState} {f : List Region} {lines' : Nat → BitVec 64 × Nat}
    {d : MachineData} (hrt : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc f lines' c.m0 d)
    {q : BitVec 64} (h : DispatchReads c.p c.wp c.T c.cell d.dmem q) :
    (¬InRegions (c.stk :: c.rest ++ c.sc.regions c.T) q ∧ ¬c.σ.own q) ∧ (c.m0.dmem.get? q).isSome := by
  rcases h with h | h
  · exact ⟨he.pool_off (.of_later hrt h), he.pool_mapped (.of_later hrt h)⟩
  · have h0 : DispatchReads c.p c.wp c.T c.cell c.m0.dmem q := .inr h
    exact ⟨he.shared q (grindShared_of_reads (.inl h0)), reads_mapped he h0⟩

/-- **A byte `PoolReady` reads, after calls that dispatch** and may hand back some of the proof's
old block: none of the runtime's, in none of the stack, the tables, the state and its blocks. -/
theorem reads_rt {σ' : RtState} {f : List Region} {lines' : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc f lines' c.m0 d) (hf : ∀ b ∈ f, b ∈ c.old)
    {q : BitVec 64} (hq : PoolReads c.p c.wp c.T c.cell c.sc.tbs c.sc.off d.dmem q) :
    ¬σ'.own q ∧ ¬InRegions (c.stk :: c.rest) q := by
  rcases hq with h | ⟨i, hi, h⟩
  · obtain ⟨hg, hmap⟩ := reads_shared he hrt h
    exact ⟨shared_rt (off_call hg) hmap hrt hf,
      fun ⟨r, hr, hin⟩ => hg.1 ⟨r, List.mem_append_left _ hr, hin⟩⟩
  · exact ⟨((hrt.2.2.1.1.2.2.2.1 i hi).2.2.2.1 q h).1, fun hr => he.scratch q
      ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩, h⟩ hr⟩

end

section
variable [Host] {k : Nat} {c : Call} (he : Entry c)
include he

/-- **The call of `do_reserve_and_handle`** from `ground`'s leaf, with fewer than 24 bytes free: the
challenge stored as the ground (`fsAt_ground`), then `ReserveSpec` on the runtime after the hit
path's dispatches. The call stops, or returns to `grown` with `Mid`: the proof's block grown, the
runtime after the dispatches and the swap (`DispatchRt.of_swap`, `.trans`). -/
theorem reserve_call (hR : ReserveSpec c.rt c.S) {x : UInt64} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 672 (Out c) (HIt c) ground (Pg c x) g st (rtRel c.R0))
    {st1 : MachineState} (hl : Leaf.Holds (ground.envAt k g st.data) k
      ⟨[(.or (.cmp .ult .W64 (.bin .sub .W64 (.load 1 240 8) (.load 1 256 8)) (.lit 23))
          (.cmp .eq .W64 (.bin .sub .W64 (.load 1 240 8) (.load 1 256 8)) (.lit 23)), true)],
        wGround.S0, .call reserveSym 499⟩ st1) :
    Eventually (step1 Host.exe)
      (fun st2 => (∃ g', At2 k c.m0 672 (Out c) (HIt c) grown (Pr c x) g' st2 (rtRel c.R)) ∨ AtStop st2) st1 := by
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hrdi, hrsi, hrdx, hrsp, hlimS, hok, hcov, hfw⟩ := reserve_leafS
  obtain ⟨⟨hdf, hrc, hold, hit, hfd, hx, htail, σ', lines', hrt⟩, hfs, hch⟩ := hA.p
  have hg5 : g 5 = c.ps := hA.fixed.regs .rdi
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  set env := ground.envAt k g st.data with henv
  have hb0 : env.regions[0]? = some (rspOf c.m0 - BitVec.ofNat 64 672, 680) := by rw [← hg17]; rfl
  have hb1 : env.regions[1]? = some (c.ps, 288) := by rw [← hg5]; rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel c.R0) c.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hs1 := hm.sameOutside_within hA.wf hlimS
  have hpnw := he.ps_nw
  have hnF := frame_nw he
  have hPS : psSize = 288 := rfl
  have hPO : proofOff = 240 := rfl
  -- The walk's writes: the return address's slot, the state's first 32 bytes.
  have hW : ∀ q, InLim env limR q → InRange c.stk.1 c.stk.2 q ∨ InRange c.ps stateSize q :=
    fun q h => by
      rcases inLim_cons h with h | h
      · exact .inl (frame_in he (InRange.mono (inLim_single hb0 (by unfold NoWrap at hnF ⊢; omega) h)
          (by decide))).1
      · exact .inr (InRange.mono (inLim_single hb1 (by unfold NoWrap at hpnw ⊢; omega) h) (by decide))
  -- The state: the challenge its ground.
  have hfs1 : FsAt st1.data.dmem c.ps (sF c x) := by
    rw [sF_eq]
    exact fsAt_ground hm hb1 (by decide) (hg5 ▸ hfs) hfw hch
  -- The proof's length the walk loads.
  have hlive0 : ∀ b ∈ c.old, b ∈ σ'.live := fun b hb =>
    hrt.2.1 b (he.ps.2.1.2.1 b hb).1 (old_not_line he hb) (by simp)
  have hlen := (hdr_loads (E := env) (vec_now he htail hold hA.kept hlive0) (Env.base_eq hb1)).2.2
  -- The runtime, the pool and the proof's `Vec` at the call.
  obtain ⟨hdf1, -, hold1, hit1, -, -, htail1, σ1, lines1, hrt1⟩ :=
    Qh.keep he ⟨hdf, hrc, hold, hit, hfd, hx, htail, σ', lines', hrt⟩ hk1 hm.df hs1 hW (g' := g) rfl
  have hlive : ∀ b ∈ c.old, b ∈ σ1.live := fun b hb =>
    hrt1.2.1 b (he.ps.2.1.2.1 b hb).1 (old_not_line he hb) (by simp)
  have hvec1 := vec_now he htail1 hold1 hk01 hlive
  have hle := hvec1.1.2.2.2
  have hcapLt := c.h.proof.cap.isLt
  -- The registers at the call.
  have hrsp1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [show rspOf st1.data = _ from (hm.regs .rsp (.ptr 0 0) hrsp).trans (eval_ptr (sz := 680) hb0 0)]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = c.ps + BitVec.ofNat 64 proofOff :=
    (hm.regs .rdi (.ptr 1 240) hrdi).trans (eval_ptr (sz := 288) hb1 240)
  have hrsi1 : (reg st1.data .rsi).toNat = c.proof.length := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    show (env.load 1 256 8).toNat = _
    rw [hlen, BitVec.toNat_ofNat]
    omega
  have hrdx1 : (reg st1.data .rdx).toNat = 24 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
    rfl
  -- The stack, the state and the old block, none of the runtime's at the call.
  have stkNO : ∀ q, InRange c.stk.1 c.stk.2 q → ¬σ1.own q := fun q h => by
    obtain ⟨j, hj, rfl⟩ := InRange.exists h
    exact (stk_rt he h hrt1 (he.stack.2.2 j hj)).1
  have hstk := stk_toNat he
  have hnS := n_S c
  have hB := base_toNat he
  have hst1 := he.stack.1
  have hpsN : (c.ps + BitVec.ofNat 64 proofOff).toNat = c.ps.toNat + 240 :=
    toNat_add_ofNat _ _ (by unfold NoWrap at hpnw; omega)
  have hS1N : (rspOf st1.data - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - 672 - c.S := by
    rw [hrsp1, BitVec.toNat_sub, hB, BitVec.toNat_ofNat]
    omega
  have hps : Statement.TranscriptTier.Disjoint ((c.ps, psSize) :: (c.old ++ c.oblocks)) := by
    simpa only [PsHeap.blocks, List.append_assoc] using he.ps.2.2.2.2.2.2
  -- `do_reserve_and_handle`'s precondition.
  have hpre : ReservePreFor 1 1 false c.rt c.S σ1 c.h.proof st1.data := by
    refine ⟨hm.df.trans hdf, ⟨stackOk_at_rt he hrsp1 hk01, hrt1.1.1, hrt1.1.2.1,
      fun q h => stkNO q (callee_stk he hrsp1 h), hrt1.1.2.2,
      fun l hl i hi h => he.gotOff l hl i hi (callee_stk he hrsp1 h)⟩, ?_, ?_, hvec1.2.1, nofun,
      ?_, ?_, ?_⟩
    · show RawVecAt _ (reg st1.data .rdi) _
      rw [hrdi1]
      exact ⟨hvec1.1.1, hvec1.1.2.1⟩
    · rw [hrsi1]
      exact hle
    · show Statement.TranscriptTier.Disjoint
        ((reg st1.data .rdi, 16) :: stackRegion st1.data c.S :: c.old)
      rw [hrdi1]
      have hold0 : Statement.TranscriptTier.Disjoint c.old :=
        Disjoint.sublist ((List.sublist_append_left _ _).cons _) hps
      have hsp := he.stk_ps
      unfold Apart at hsp
      unfold NoWrap at hpnw
      rw [hstk] at hsp
      refine Disjoint.cons ?_ (fun r hr => ?_) (Disjoint.cons ?_ (fun b hb => ?_) hold0)
      · unfold NoWrap
        rw [hpsN]
        omega
      · rcases List.mem_cons.mp hr with rfl | hr
        · unfold Apart
          simp only [stackRegion]
          rw [hpsN, hS1N]
          simp only [Call.stk, stackRegion] at hsp
          omega
        · have h := Disjoint.head_apart hps r (List.mem_append_left _ hr)
          unfold Apart at h ⊢
          simp only at h ⊢
          rw [hpsN]
          unfold psSize at h
          omega
      · unfold NoWrap
        simp only [stackRegion]
        rw [hS1N]
        omega
      · have h := he.stk_apart b (List.mem_append_right _ (List.mem_cons_of_mem _
          (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb))))
        unfold Apart at h ⊢
        simp only [stackRegion, Call.stk] at h ⊢
        rw [hS1N]
        rw [show (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.n from hstk] at h
        omega
    · rintro q ⟨r, hr, hin⟩
      rw [List.mem_singleton] at hr
      subst hr
      obtain ⟨j, hj, rfl⟩ := InRange.exists hin
      show ¬σ1.own (reg st1.data .rdi + BitVec.ofNat 64 j)
      rw [hrdi1, addr_add]
      exact (ps_rt he (by unfold proofOff psSize; simp only at hj; omega) hrt1).1
    · intro l hl i hi hin
      rw [hrdi1] at hin
      exact he.gotPs l hl i hi (InRange.of_off hin (by decide) he.ps_nw)
  -- The call: it stops, or returns as `ReservePost` says.
  refine (At2.callS (Stp := AtStop) (hA.relax_rt fun _ h => Call.R0_R h) hm hpc (hR σ1 c.h.proof) hpre rfl (σ := []) (res := [])
    (resM := []) (p := 2) (lim := limR) (clim := climR) (cp := [])
    (Rc := fun q => σ1.own q ∨ scratch st1.data c.S q ∨ InRegions c.old q ∨
      (st1.data.dmem.get? q).isNone) hok fun st2 hq => ?_).mono
    fun st2 h => h.imp_left fun h => ⟨_, h⟩
  obtain ⟨σ2, pv, hpost, hraw2, hroom, -, -, hbl2, hby2, hlive2,
    hmoved, hvno, -, -, hdf2⟩ := hq
  have hso2 := hpost.frame
  have hown2 := hpost.owns
  rw [hrdi1] at hso2 hown2 hraw2 hvno
  rw [hrsi1] at hby2
  rw [hrsi1, hrdx1] at hroom
  have hg' : ∀ j, gC [] [] [] env st2.data j = g j :=
    fun j => (gC_gok [] [] [] _ _ j (by simp [exOf])).trans rfl
  -- The bytes the call keeps.
  have hG : ∀ q, (st1.data.dmem.get? q).isSome → ¬σ1.own q → ¬InRange c.stk.1 c.stk.2 q →
      ¬InRange (c.ps + BitVec.ofNat 64 proofOff) 16 q → ¬InRegions c.old q →
      st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hmap ho hs hh hb => hso2 q fun h => by
    rcases h with h | h | (h | h) | h
    · exact ho h
    · exact hs (callee_stk he hrsp1 (InRange.mono h (Nat.le_add_right _ _)))
    · exact hh h
    · exact hb h
    · rw [Option.isNone_iff_eq_none] at h
      rw [h] at hmap
      exact absurd hmap (by decide)
  have hGps : ∀ i < psSize, (i < 240 ∨ 256 ≤ i) →
      st2.data.dmem.get? (c.ps + BitVec.ofNat 64 i) = st1.data.dmem.get? (c.ps + BitVec.ofNat 64 i) :=
    fun i hi hi' => hG _ (ps_kept he hk01 (inRange_add c.ps (n := psSize) hi)) (ps_rt he hi hrt1).1 (ps_off he hi).1
      (not_inRange_off (o := proofOff) (n := 16) (m := psSize) he.ps_nw hi (by unfold proofOff psSize; omega)
        (hi'.imp id fun h => by unfold proofOff; omega))
      fun h => (he.old_off h).2.1 (inRange_add _ hi)
  -- The runtime after the dispatches and the swap.
  have hswap : LiveSwap σ1 σ2 c.old (pv.block 1) := liveSwap_of_grown hrt1.1.2.1.2.1 hlive2
  have hbyNew : ∀ b ∈ pv.block 1, ∀ q, InRange b.1 b.2 q →
      σ1.own q ∨ (st1.data.dmem.get? q).isNone ∨ InRegions c.old q := fun b hb q hq => by
    rcases hmoved with e | hh
    · exact .inr (.inr ⟨b, show b ∈ c.h.proof.block 1 by rw [← e]; exact hb, hq⟩)
    · obtain ⟨i, hi, rfl⟩ := InRange.exists hq
      exact ((hh b hb).2.2 i hi).1
  have hcell : ∀ i < c.T, ∀ q, InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q →
      ¬InRegions c.old q := fun i hi q hq ⟨b, hb, hin⟩ => he.scratch q
    ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩, hq⟩
    ⟨b, old_rest hb, hin⟩
  have oldReg : ∀ {q}, InRegions c.old q → InRegions (c.stk :: c.rest ++ c.sc.regions c.T) q :=
    fun ⟨b, hb, hin⟩ => ⟨b, List.mem_append_left _ (old_rest hb), hin⟩
  have hlinesNo : ∀ i < c.T, 0 < (lines1 i).2 → lineBlock (lines1 i) ∉ c.old := fun i hi hpos hb => by
    have hpos' := VecHdr.pos_of_mem hb (by decide)
    have hq : InRange (lineBlock (lines1 i)).1 (lineBlock (lines1 i)).2 (lineBlock (lines1 i)).1 := by
      unfold InRange
      rw [BitVec.sub_self]
      exact hpos'
    have hoff := he.old_off ⟨_, hb, hq⟩
    rcases hrt1.2.2.2.2.1 i hi _ hq with (h | h | ⟨j, hj, h⟩) | ⟨r, hr, -⟩
    · exact hoff.2.2.2.1 h
    · rw [Option.isNone_iff_eq_none] at h
      have := hoff.2.2.2.2
      rw [h] at this
      exact absurd this (by decide)
    · exact he.scratch _ ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
        List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, h⟩ ⟨_, old_rest hb, hq⟩
    · cases hr
  have hrt2' : DispatchRt c.rt σ1 σ2 c.p c.wp c.cell c.T { c.sc with lines := lines1 } c.old lines1
      st1.data st2.data := by
    refine DispatchRt.of_swap hpost.rtAt hrt1.2.2.1 hpost.threads hpost.keepGive.off (fun q hq hmap => ?_) hswap
      (fun b hb _ q hq => hbyNew b hb q hq) (fun q hq => ?_) (fun i hi hpos hb => ?_)
      (fun i hi q hq hb => hq.elim (hcell i hi q · hb) fun hw =>
        (he.threadWord_off hi hw).1 (oldReg hb))
      (fun q hq hb => (he.pool_off (.of_later hrt1 hq)).1 (oldReg hb))
      fun i h0 hi hb => (he.pool_off (.of_record h0 hi (inRange_self (show 0 < threadBytes by decide)))).1
        (oldReg ⟨_, (congrFun (disp_threads hrt1).2 i) ▸ hb,
          inRange_self (show 0 < threadBytes by decide)⟩)
    · obtain ⟨hno, hreg⟩ := reads_rt he hrt1 (by simp) hq
      refine hG q hmap hno (fun h => hreg ⟨_, List.mem_cons_self .., h⟩) (fun h => hreg ⟨_,
        List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)),
        InRange.of_off (m := psSize) h (by unfold proofOff psSize; omega) he.ps_nw⟩) fun ⟨b, hb, hin⟩ => hreg ⟨b, old_rest hb, hin⟩
    · rcases hown2 q hq with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact absurd hq (hvno q ⟨_, List.mem_singleton_self _, h⟩)
      · exact .inr (.inr h)
    · exact hlinesNo i hi hpos hb
  have hrt2 : DispatchRt c.rt c.σ σ2 c.p c.wp c.cell c.T c.sc c.old lines1 c.m0 st2.data := by
    have h := hrt1.trans hrt2' (hk01.off.mono fun _ h => .inl h) ⟨he.inv, he.liveApart, he.got⟩ he.ready (by simp)
    rwa [List.nil_append] at h
  -- The bytes of the new block: the runtime's at the entry, unmapped then, the old block's, or a
  -- scratch line's.
  have hsrc : ∀ q, σ1.own q ∨ (st1.data.dmem.get? q).isNone ∨ InRegions c.old q →
      c.σ.own q ∨ (c.m0.dmem.get? q).isNone ∨ InRegions c.old q ∨
        ∃ i < c.T, InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 q := by
    rintro q (h | h | h)
    · rcases disp_owns hrt1 h with h | h | ⟨r, hr, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
        exact .inr (.inr (.inr ⟨i, List.mem_range.mp hi, h⟩))
    · exact (hk01.isNoneRt h).elim (fun hr => by
        rcases hr with h | h | ⟨i, hi, h⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr ⟨i, hi, h⟩))) fun h => .inr (.inl h)
    · exact .inr (.inr (.inl h))
  have hsrcStk : ∀ q, (c.σ.own q ∨ (c.m0.dmem.get? q).isNone ∨ InRegions c.old q ∨
      ∃ i < c.T, InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 q) →
      ¬InRange c.stk.1 c.stk.2 q := by
    rintro q (h | h | h | ⟨i, hi, h⟩) hs
    · exact he.scrRet q hs h
    · obtain ⟨j, hj, rfl⟩ := InRange.exists hs
      have : (c.m0.dmem.get? (c.stk.1 + BitVec.ofNat 64 j)).isSome := he.stack.2.2 j hj
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this
      exact absurd this (by decide)
    · exact (he.old_off h).1 hs
    · exact he.scratch q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, h⟩ ⟨_, List.mem_cons_self .., hs⟩
  -- The new block: room for the nonce, apart from the stack, the state and the openings' blocks.
  have hroom' : c.proof.length + scalarSize ≤ pv.cap.toNat := hroom
  have hpvb := VecHdr.block_of_lt (size := 1) (show c.proof.length < pv.cap.toNat by
    unfold scalarSize at hroom'; omega)
  have hpvM : (pv.ptr, 1 * pv.cap.toNat) ∈ pv.block 1 := by rw [hpvb]; exact List.mem_singleton_self _
  have hpvL := hbl2 _ hpvM
  have hpos : 0 < 1 * pv.cap.toNat := by unfold scalarSize at hroom'; omega
  have hnew : ∀ {r : Region}, 0 < r.2 → (∀ q, (c.σ.own q ∨ (c.m0.dmem.get? q).isNone ∨
      InRegions c.old q ∨ ∃ i < c.T, InRange (lineBlock (c.sc.lines i)).1
        (lineBlock (c.sc.lines i)).2 q) → ¬InRange r.1 r.2 q) →
      Apart pv.ptr (1 * pv.cap.toNat) r.1 r.2 := fun hr h =>
    apart_of_inRange hpos hr fun i hi => h _ (hsrc _ (hbyNew _ hpvM _ (inRange_add _ hi)))
  have hstkA : Apart c.stk.1 c.stk.2 pv.ptr (1 * pv.cap.toNat) :=
    Apart.symm (hnew (r := c.stk) (by show 0 < c.n + 8; omega) fun q h => hsrcStk q h)
  have hpsA : Apart pv.ptr (1 * pv.cap.toNat) c.ps psSize := hnew (r := (c.ps, psSize)) (by show 0 < psSize; decide) fun q h hin => by
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    rcases h with h | h | h | ⟨j, hj, h⟩
    · exact he.psNO i hi h
    · have := he.psMap i hi
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this
      exact absurd this (by decide)
    · exact (he.old_off h).2.1 hin
    · exact he.scratch _ ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
        List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, h⟩ ⟨_, List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_self ..)), hin⟩
  have hobA : ∀ q ∈ c.oblocks, Apart pv.ptr (1 * pv.cap.toNat) q.1 q.2 := fun q hq =>
    hnew (r := q) (PsCall.oblock_pos hq) fun a h hin => by
      obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      have off := oblock_off he hq hi
      rcases h with h | h | h | ⟨j, hj, h⟩
      · exact off.2.2.2.1 (.inr (.inl h))
      · have := off.2.2.2.2.1
        rw [Option.isNone_iff_eq_none] at h
        rw [h] at this
        exact absurd this (by decide)
      · exact off.2.2.2.2.2 h
      · exact off.2.2.2.1 (.inr (.inr (.inr (.inl (.inl ⟨j, hj, .inr h⟩)))))
  have hdisj : Statement.TranscriptTier.Disjoint ((c.ps, psSize) :: { c.h with proof := pv }.blocks) := by
    have h := disj_swap hps (VecHdr.block_pairwise pv 1 _)
      (fun b hb => by
        rw [hpvb, List.mem_singleton] at hb
        subst hb
        exact hpvL.2.2)
      (fun b hb => by
        rw [hpvb, List.mem_singleton] at hb
        subst hb
        exact Apart.symm hpsA)
      fun b hb q hq => by
        rw [hpvb, List.mem_singleton] at hb
        subst hb
        exact hobA q hq
    simpa only [PsHeap.blocks, List.append_assoc] using h
  have hit2 : WordAt st2.data.dmem c.it 1 0 := by
    have hitSelf : InRange c.it 1 c.it := by
      show (c.it - c.it).toNat < 1
      rw [BitVec.sub_self]; decide
    have hmap := hit1.1 0 (by decide)
    rw [BitVec.add_zero] at hmap
    refine hit1.of_agree fun i hi => ?_
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero]
    refine hG _ hmap (it_rt he hrt1).1 (it_off he).1 (fun h => ?_)
      fun h => (he.old_off h).2.2.1 hitSelf
    obtain ⟨j, hj, e⟩ := InRange.exists h
    exact (ps_off he (i := proofOff + j) (by unfold proofOff psSize; omega)).2.1
      (by rw [← addr_add, ← e]; exact hitSelf)
  have mid : Mid c x σ2 pv lines1 st2.data := {
    df := hdf2
    it := hit2
    found := hfd
    rt := hrt2
    fs := FsAt.keep hfs1 (R := fun q => st2.data.dmem.get? q ≠ st1.data.dmem.get? q)
      (fun q hq => by by_contra h; exact hq h) fun i hi h =>
        h (hGps i (Nat.lt_of_lt_of_le hi (by decide)) (.inl hi))
    vec := bytesVecAt_of_grown hraw2 hbl2 hby2 hvec1.2.2
      (hvec1.1.2.2.1.of_agree fun i hi => by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add, addr_add]
        exact hGps _ (by unfold proofOff psSize; omega) (.inr (by unfold proofOff; omega)))
      (by unfold scalarSize at hroom'; omega)
    room := hroom'
    moved := hmoved.imp id fun hh b hb => ⟨(hh b hb).1, (hh b hb).2.1, fun i hi =>
      have h := hsrc _ ((hh b hb).2.2 i hi).1
      ⟨h.imp_right (Or.imp_right (Or.imp_right fun ⟨j, hj, h⟩ => .inr (.inr ⟨j, hj, h⟩))),
        ((hh b hb).2.2 i hi).2.1, hsrcStk _ h⟩⟩
    disj := hdisj
    stkApart := fun b hb => by
      rw [hpvb, List.mem_singleton] at hb
      subst hb
      exact hstkA
    psNO := fun q ⟨r, hr, hin⟩ ho => by
      rw [List.mem_singleton] at hr
      subst hr
      obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      rcases hown2 _ ho with h | h | h | h
      · exact (ps_rt he hi hrt1).1 h
      · have := ps_kept he hk01 (inRange_add c.ps (n := psSize) hi)
        rw [Option.isNone_iff_eq_none] at h
        rw [h] at this
        exact absurd this (by decide)
      · exact hvno _ ⟨_, List.mem_singleton_self _, h⟩ ho
      · exact (he.old_off h).2.1 (inRange_add _ hi)
    hdrO := fun i h1 h2 => (hGps i h2 (.inr (by unfold openingsOff at h1; omega))).trans
      (htail1 i (by unfold openingsOff at h1; omega) h2)
    blkReads := fun b hb q hq hr => by
      have hby := hbyNew b hb q hq
      rcases hr with h | ⟨i, hi, h⟩
      · obtain ⟨hg, hmap⟩ := reads_shared he hrt2 h
        rcases hby with h | h | ⟨r, hr, hin⟩
        · exact shared_rt (off_call hg) hmap hrt1 (by simp) h
        · have := Call.kept_at hk01 (not_R0_off hg hmap) hmap
          rw [Option.isNone_iff_eq_none] at h
          rw [h] at this
          exact absurd this (by decide)
        · exact hg.1 ⟨r, List.mem_append_left _ (old_rest hr), hin⟩
      · rcases hby with h' | h' | h'
        · exact ((hrt1.2.2.1.1.2.2.2.1 i hi).2.2.2.1 q h).1 h'
        · have hm0 := (he.ready.1.2.2.2.1 i hi).1.2.2.2.2.2.2.2.2.1 _ h
          rw [eq_add_off] at hm0
          have := Call.kept_at hk01 (not_R0_cell he hi h hm0) hm0
          rw [Option.isNone_iff_eq_none] at h'
          rw [h'] at this
          exact absurd this (by decide)
        · exact hcell i hi q h h'
    blkIt := fun b hb h => by
      rcases hbyNew b hb _ h with h | h | h
      · exact (it_rt he hrt1).1 h
      · have := hit1.1 0 (by decide)
        rw [BitVec.add_zero, Option.isNone_iff_eq_none.mp h] at this
        exact absurd this (by decide)
      · exact (he.old_off h).2.2.1 (by show (c.it - c.it).toNat < 1; rw [BitVec.sub_self]; decide) }
  have hL : env.regions = [(g 17, 680), (g 5, 288)] := rfl
  refine ⟨⟨hso2.mono fun a h => ?_, fun a h => ?_, fun r b n hr i hi h => ?_,
      hpost.keepGive.map_rt (f := fun R a => (σ1.own a ∨ scratch st1.data c.S a ∨ InRegions c.old a ∨
        (st1.data.dmem.get? a).isNone) ∧ (R a ∨ Unm c.m0 a)) fun a h => ?_, hpost.regs⟩,
    (fun cc hc => by cases hc), fresh2_none (by show rsH.length ≤ 2; decide),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) hcov h))
      fun h => .inr (.inl h), ⟨σ2, pv, lines1, mid⟩, (hg' 38).trans hx⟩
  · -- The call's writes: the `RawVecInner` (in the state), its footprint.
    rcases h with h | h | (h | h) | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      refine .inl ⟨_, List.mem_singleton_self _, c.ps, 288, hb1, ?_, ?_⟩ <;>
        simp only [addr_add, toNat_add_ofNat _ _ (show c.ps.toNat + (proofOff + j) < 2 ^ 64 by
          unfold NoWrap at hpnw; unfold proofOff; omega)] <;> unfold proofOff <;> omega
    · exact .inr (.inl (.inr (.inr (.inl h))))
    · exact .inr (.inl (.inr (.inr (.inr h))))
  · -- The footprint: outer memory or unmapped at the entry.
    rcases h with h | h | h | h
    · rcases hsrc a (.inl h) with h | h | h | ⟨j, hj, h⟩
      · exact .inl (.inr (.inl h))
      · exact .inr h
      · exact .inl (.inr (.inr (.inr (.inr h))))
      · exact .inl (.inr (.inr (.inr (.inl (.inl ⟨j, hj, .inr h⟩)))))
    · exact .inl (callee_out he hrsp1 h)
    · exact .inl (.inr (.inr (.inr (.inr h))))
    · exact (hk01.isNoneRt h).elim (fun hr => .inl (Call.R0_out hr)) .inr
  · -- The footprint is apart from the frame and the state.
    rw [hL] at hr
    match r, hr with
    | 0, hr =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hg17] at h
      have hin := (frame_in he (inRange_add _ hi)).1
      rcases h with h | h | h | h
      · exact stkNO _ hin h
      · exact callee_frame he hrsp1 hi h
      · exact (he.old_off h).1 hin
      · have := frame_kept he hk01 (q := rspOf c.m0 - BitVec.ofNat 64 672 + BitVec.ofNat 64 i)
          (inRange_add _ (n := 680) (by omega)) (frame_mapped he i hi)
        rw [Option.isNone_iff_eq_none] at h
        rw [h] at this
        exact absurd this (by decide)
    | 1, hr =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hg5] at h
      rcases h with h | h | h | h
      · exact (ps_rt he hi hrt1).1 h
      · exact (ps_off he hi).1 (callee_stk he hrsp1 (InRange.mono h (Nat.le_add_right _ _)))
      · exact (he.old_off h).2.1 (inRange_add _ hi)
      · have := ps_kept he hk01 (inRange_add c.ps (n := psSize) hi)
        rw [Option.isNone_iff_eq_none] at h
        rw [h] at this
        exact absurd this (by decide)
    | r + 2, hr => simp at hr
  · -- What the call may release lies in the cut's `c.R`.
    rcases h with h | h
    · refine ⟨.inl h, ?_⟩
      rcases hsrc a (.inl h) with h | h | h | ⟨j, hj, h⟩
      · exact .inl (.inl (Call.R0_of_own h))
      · exact .inr h
      · exact .inl (.inr h)
      · exact .inl (.inl (.inr (.inr ⟨j, hj, h⟩)))
    · exact ⟨.inr (.inr (.inl h)), .inl (.inr h)⟩

/-- **From `grown`**: the proof's length reloaded, to `push`, memory as it was. -/
theorem grown_push (hp : Placed code k) {x : UInt64} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) (HIt c) grown (Pr c x) g st (rtRel c.R)) {R : MachineState → Prop}
    (kP : ∀ g st, At2 k c.m0 672 (Out c) (HIt c) push (Pp c x) g st (rtRel c.R) → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨σ', pv, lines', mid⟩, hx⟩ := hA.p
  have hg5 : g 5 = c.ps := hA.fixed.regs .rdi
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  refine At2.walk hp hA wGrown (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set env := grown.envAt k g st.data with henv
  have hb1 : env.regions[1]? = some (c.ps, 288) := by rw [← hg5]; rfl
  obtain ⟨-, hptr, hlen⟩ := hdr_loads (E := env) mid.vec (Env.base_eq hb1)
  have hs := hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)
  have mid' := mid.of_agree (hm.kept_ro hA.wf) (fun q => hs q not_inLim_nil) hm.df
  have h40 : gOf σPush env 40 = BitVec.ofNat 64 c.proof.length := hlen
  have h41 : gOf σPush env 41 = pv.ptr + BitVec.ofNat 64 c.proof.length := by
    show BinOp.apply .add .W64 (env.load 1 248 8) (env.load 1 256 8) = _
    rw [hptr, hlen]
    rfl
  exact kP _ _ (hA.next (B := push) hm hpc (σ := σPush) (p := 2) (lim := []) (by decide +kernel)
    (push_fresh he mid' hg5 hg17 h41) (push_alias mid' hg5 h40 h41) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨⟨σ', pv, lines', mid', h41⟩, h40, hx⟩)

/-- **Without room**: from `ground`'s leaf at the call of `do_reserve_and_handle`, the call stops
(`hstop`), or returns to `grown` and the walk goes on to `push` (`kP`). -/
theorem reserve_leaf (hp : Placed code k) (hR : ReserveSpec c.rt c.S) {x : UInt64}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 672 (Out c) (HIt c) ground (Pg c x) g st (rtRel c.R0))
    {R : MachineState → Prop} (hstop : ∀ st, AtStop st → R st)
    (kP : ∀ g st, At2 k c.m0 672 (Out c) (HIt c) push (Pp c x) g st (rtRel c.R) → Eventually (step1 Host.exe) R st)
    (st1 : MachineState) (hl : Leaf.Holds (ground.envAt k g st.data) k
      ⟨[(.or (.cmp .ult .W64 (.bin .sub .W64 (.load 1 240 8) (.load 1 256 8)) (.lit 23))
          (.cmp .eq .W64 (.bin .sub .W64 (.load 1 240 8) (.load 1 256 8)) (.lit 23)), true)],
        wGround.S0, .call reserveSym 499⟩ st1) :
    Eventually (step1 Host.exe) R st1 :=
  (reserve_call he hR hA hl).bind fun _ h =>
    h.elim (fun ⟨_, hA'⟩ => grown_push he hp hA' kP) fun h => .done _ (hstop _ h)

end

end

end ProverAsm.Transcript.X64Tier.Grind
