module

public import Elf.X64.Sym.Cfg.RtPost
public import ProverAsm.Transcript.X64Tier.AddScalar.Store

/-!
# `add_scalar`: the growth of the proof's block

`reserve_leaf`: with fewer than 24 bytes free, the call of `do_reserve_and_handle` stops or returns
as `ReserveSpec` says, to `grown`, the new block apart from what the runtime did not own
(`Entry.apart`).
-/

namespace ProverAsm.Transcript.X64Tier.AddScalar

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Commit.X64 (Apart.symm Apart.sub InRange.exists)
open ProverAsm.Statement.RawVec
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustcX64.Hasher NativeProver.Transcript
open NativeRustcProverX64.Transcript.Observe (stored getD_memByte)
open ProverX64V3Clmul.Transcript.ProverStateAddScalar (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

variable [Host] {k : Nat}


/-- The ranges the walk from `join` to the call of `do_reserve_and_handle` writes: the call's
return address, the state. -/
abbrev limCall : List (Nat × Nat × Nat) := [(0, 296, 304), (1, 0, stateSize)]

/-- What `do_reserve_and_handle`, called from `m` on the proof's `Vec`, may change (`RtPost`). -/
abbrev Rres (c : Call) (m : MachineData) (p : BitVec 64) : Prop :=
  c.σ.own p ∨ scratch m c.S p ∨
    (InRange (c.ps + BitVec.ofNat 64 proofOff) 16 p ∨ InRegions c.old p) ∨ (m.dmem.get? p).isNone

/-- **Without room**: from the store's leaf at the call of `do_reserve_and_handle`, the call
stops, or grows the proof's block (`ReserveSpec`) and returns to `grown`, region 3 the 24 bytes
after the proof's in the new block. -/
theorem reserve_leaf (hp : Placed code k) {c : Call} (he : Entry c) (hR : ReserveSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At k c.m0 frameSize join (X c) (Pj c) g st)
    {cc : Nat} (hcc : (g 18).toNat = cc) {S : SState} {st1 : MachineState}
    (hm : Match (join.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (join.envAt k g st.data) k st1 (.call reserveSym 60))
    (hok : retOk [] [22] join grown 3 S limCall = true) (hlimOk : writesWithin S limCall = true)
    (hrdi : S.reg .rdi = some (.ptr 1 240)) (hrsi : S.reg .rsi = some (.load 1 256 8))
    (hrdx : S.reg .rdx = some (.lit 24)) (hrsp : S.reg .rsp = some (.ptr 0 296))
    (hfw : ∀ j < 240, findWrite 1 j S.mem = storedAt cc j) :
    Eventually (step1 Host.exe) (Done c) st1 := by
  have h5 : g 5 = c.ps := hA.fixed.regs .rdi
  have h4 : g 4 = reg c.m0 .rsi := hA.fixed.regs .rsi
  have hwf := hA.wf
  have hF : frameSize = 360 := rfl
  have hPS : psSize = 288 := rfl
  have hPO : proofOff = 240 := rfl
  have hOO : openingsOff = 264 := rfl
  have hVS : vecSize = 24 := rfl
  have hSS : stateSize = 240 := rfl
  have hXS : scalarSize = 24 := rfl
  have nw0 : NoWrap (g 17) (frameSize + 8) := hwf.noWrap 0 _ _ rfl
  have nw1g : NoWrap (g 5) psSize := hwf.noWrap 1 _ _ rfl
  have nwS5 : NoWrap (g 5) stateSize := by
    unfold NoWrap at nw1g ⊢; omega
  have hlim1 : ∀ a, InLim (join.envAt k g st.data) limCall a →
      InRange c.stk.1 c.stk.2 a ∨ InRange c.ps stateSize a := fun a h => by
    rcases inLim_cons h with h | h
    · exact .inl (he.frame_in hA.fixed (n := 304) (by omega)
        (inLim_single rfl (by unfold NoWrap at nw0 ⊢; omega) h))
    · exact .inr (h5 ▸ inLim_single rfl nwS5 h)
  obtain ⟨hk, hso, hfs1, hvecSt, hvec1, hopen1, hlimbs⟩ :=
    stored_facts he hA hcc hm hlimOk hlim1 hfw
  obtain ⟨-, -, hlen⟩ := vec_loads (E := join.envAt k g st.data) hvecSt h5
  have hle := hvecSt.1.2.2.2
  have hcapLt := c.h.proof.cap.isLt
  -- The registers at the call.
  have hrsp1 : rspOf st1.data = g 17 + BitVec.ofNat 64 296 :=
    (hm.regs .rsp _ hrsp).trans (eval_ptr (sz := frameSize + 8) rfl 296)
  have hrdi1 : reg st1.data .rdi = c.ps + BitVec.ofNat 64 proofOff := by
    rw [← h5]
    exact (hm.regs .rdi _ hrdi).trans (eval_ptr (sz := psSize) rfl 240)
  have hrsi1 : (reg st1.data .rsi).toNat = c.proof.length := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    show ((join.envAt k g st.data).load 1 256 8).toNat = _
    rw [hlen, BitVec.toNat_ofNat]
    omega
  have hrdx1 : (reg st1.data .rdx).toNat = 24 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
    rfl
  -- The stack: the callee's below RSP at the call, inside the caller's.
  have hS1 := he.stack.1
  have hS2 := he.stack.2.1
  have hn : c.n = 64 + max 296 c.S := rfl
  have hstkN := he.stk_toNat
  have hg17N := he.frame_toNat hA.fixed
  have hrsp1N : (rspOf st1.data).toNat = (rspOf c.m0).toNat - 64 := by
    rw [hrsp1, toNat_add_ofNat _ _ (by omega)]
    omega
  have hr1SN : (rspOf st1.data - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - 64 - c.S := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hin1 : ∀ p, InRange (rspOf st1.data - BitVec.ofNat 64 c.S) (c.S + 8) p →
      InRange c.stk.1 c.stk.2 p := fun p h =>
    inRange_sub h (by show (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat ≤ _; omega)
      (by show _ ≤ (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat + (c.n + 8); omega)
  have hsc : ∀ p, scratch st1.data c.S p → InRange c.stk.1 c.stk.2 p := fun p h =>
    hin1 p (InRange.mono h (by omega))
  have hsc0 : ∀ p, scratch st1.data c.S p → scratch c.m0 c.n p := fun p h =>
    inRange_sub h (by omega) (by omega)
  have hnsc : ∀ o, 296 ≤ o → o < 368 → ¬scratch st1.data c.S (g 17 + BitVec.ofNat 64 o) :=
    fun o h1 h2 h => by
      unfold scratch InRange at h
      rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by unfold NoWrap at nw0; omega), hr1SN,
        hg17N] at h
      omega
  obtain ⟨nS, -, nP, -, -, aSP, -, -, -, -, aB⟩ := he.geo
  -- `do_reserve_and_handle`'s precondition.
  have hpre : ReservePreFor 1 1 false c.rt c.S c.σ c.h.proof st1.data := by
    refine ⟨hm.df.trans hA.p.2.2.2.2, ⟨⟨by rw [hrsp1N]; omega, by rw [hrsp1N]; omega,
      fun i hi => hk _ (he.stk_mapped (hin1 _ (inRange_add _ hi)))⟩,
      c.rt.inv_frame c.σ _ _ he.inv ?_, LibcWitness.LiveApart.kept he.liveApart hk,
      fun p h => he.stkNO p (hin1 p h), he.got_keep he.got hso,
      fun l hl i hi h => he.stkGot l hl i hi (hin1 _ h)⟩,
      ?_, ?_, hvec1.2.1, (fun h => nomatch h), ?_, ?_, ?_⟩
    · exact fun p hp => hso p fun h => h.elim (fun h => he.stkNO p h hp) fun h => by
        obtain ⟨j, hj, rfl⟩ := InRange.exists h
        exact he.psNO j (by omega) hp
    · show RawVecAt _ (reg st1.data .rdi) _
      rw [hrdi1]
      exact ⟨hvec1.1.1, hvec1.1.2.1⟩
    · rw [hrsi1]
      exact hvec1.1.2.2.2
    · show Statement.TranscriptTier.Disjoint
        ((reg st1.data .rdi, 16) :: stackRegion st1.data c.S :: c.old)
      rw [hrdi1]
      have hpsN : (c.ps + BitVec.ofNat 64 proofOff).toNat = c.ps.toNat + 240 :=
        toNat_add_ofNat _ _ (by unfold NoWrap at nP; omega)
      have hold : Statement.TranscriptTier.Disjoint c.old :=
        Disjoint.sublist ((List.sublist_append_left _ _).cons _) he.disj0
      have hS1N : (stackRegion st1.data c.S).1.toNat = (rspOf c.m0).toNat - 64 - c.S := hr1SN
      have hSN : c.stk.1.toNat = (rspOf c.m0).toNat - c.n := hstkN
      have hP : ∀ b ∈ c.old, Apart c.ps psSize b.1 b.2 ∧ NoWrap b.1 b.2 :=
        fun b hb => he.psBlocks b (Entry.old_mem b hb)
      have hSB : ∀ b ∈ c.old, Apart c.stk.1 c.stk.2 b.1 b.2 :=
        fun b hb => (aB b (Entry.old_mem b hb)).1
      unfold Apart at aSP
      unfold NoWrap at nP nS
      simp only [Call.stk, stackRegion] at aSP nS hSB hS1N hSN
      refine Disjoint.cons ?_ (fun r hr => ?_) (Disjoint.cons ?_ (fun b hb => ?_) hold)
      · unfold NoWrap
        dsimp only
        omega
      · rcases List.mem_cons.mp hr with rfl | hr
        · unfold Apart
          simp only [stackRegion]
          omega
        · have := (hP r hr).1
          unfold Apart at this ⊢
          dsimp only
          omega
      · unfold NoWrap
        simp only [stackRegion]
        omega
      · have := hSB b hb
        unfold Apart at this ⊢
        simp only [stackRegion]
        omega
    · rintro p ⟨r, hr, hin⟩
      rw [List.mem_singleton] at hr
      subst hr
      obtain ⟨j, hj, rfl⟩ := InRange.exists hin
      show ¬c.σ.own (reg st1.data .rdi + BitVec.ofNat 64 j)
      rw [hrdi1, addr_add]
      exact he.psNO _ (by simp only at hj; omega)
    · intro l hl i hi hin
      rw [hrdi1] at hin
      exact he.gotPs l hl i hi (InRange.of_off hin (by decide) nP)
  -- The call: it stops, or returns as `ReservePost` says.
  have hst : st1 = ⟨st1.data, Kraken.Labels.label! reserveSym⟩ := by
    rw [← hpc.1]
  rw [hst]
  refine Eventually.bind (hR c.σ c.h.proof st1.data hpre) fun st2 h2 => ?_
  rcases h2 with ⟨hpc2, hsp2, σ', pv, hrt2, hraw2, hroom, -, -, hbl2,
    hby2, hlive2, hmoved, hvno, -, -, hdf2⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  obtain ⟨hsv, hinv, hla, hso2, hown, -⟩ := id hrt2
  have hso2' : SameOutside st1.data.dmem st2.data.dmem (Rres c st1.data) := by
    have h := hso2
    rw [hrdi1] at h
    exact h
  -- The bytes the call keeps.
  have nR : ∀ p, (c.m0.dmem.get? p).isSome → ¬c.σ.own p → ¬scratch st1.data c.S p →
      ¬InRange (c.ps + BitVec.ofNat 64 proofOff) 16 p → ¬InRegions c.old p →
      ¬Rres c st1.data p := by
    intro p hmap hno hsc' hg hold h
    rcases h with h | h | (h | h) | h
    · exact hno h
    · exact hsc' h
    · exact hg h
    · exact hold h
    · have := hk p hmap
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this
      exact absurd this (by decide)
  have nRps : ∀ j < psSize, (j < 240 ∨ 256 ≤ j) → ¬Rres c st1.data (c.ps + BitVec.ofNat 64 j) :=
    fun j hj hj' => nR _ (he.psMap j hj) (he.psNO j hj)
      (fun h => not_inRange_of_apart (Apart.symm aSP) nP nS hj (hsc _ h))
      (not_inRange_off nP hj (by decide) (by omega))
      (fun ⟨r, hr, h⟩ => not_inRange_of_apart (he.psBlocks r (Entry.old_mem r hr)).1 nP
        (he.psBlocks r (Entry.old_mem r hr)).2 hj h)
  have nRob : ∀ q ∈ c.oblocks, ∀ i < q.2, ¬Rres c st1.data (q.1 + BitVec.ofNat 64 i) :=
    fun q hq i hi => by
      obtain ⟨hnwq, hmapq, hnoq, holdq⟩ := he.clear_oblock hq
      have hqB : q ∈ c.h.blocks := by
        simp only [PsCall.oblocks, PsHeap.blocks, List.mem_append] at hq ⊢
        rcases hq with hq | hq
        · exact .inl (.inr hq)
        · exact .inr hq
      exact nR _ (hmapq i hi) (hnoq i hi)
        (fun h => not_inRange_of_apart (Apart.symm (aB q hqB).1) hnwq nS hi (hsc _ h))
        (fun h => not_inRange_of_apart (Apart.symm (he.psBlocks q hqB).1) hnwq nP hi
          (InRange.of_off h (by decide) nP))
        (fun ⟨r, hr, h⟩ => not_inRange_of_apart (holdq r hr) hnwq
          (he.psBlocks r (Entry.old_mem r hr)).2 hi h)
  have nRstk : ∀ p, InRange c.stk.1 c.stk.2 p → ¬scratch st1.data c.S p → ¬Rres c st1.data p :=
    fun p hin hsc' => by
      have hmap := he.stk_mapped hin
      have hno := he.stkNO _ hin
      obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      exact nR _ hmap hno hsc'
        (fun h => not_inRange_of_apart aSP nS nP hi (InRange.of_off h (by decide) nP))
        (fun ⟨r, hr, h⟩ => not_inRange_of_apart (aB r (Entry.old_mem r hr)).1 nS
          (he.psBlocks r (Entry.old_mem r hr)).2 hi h)
  have hfs2 : FsAt st2.data.dmem c.ps (observed c.sponge c.x) :=
    FsAt.keep hfs1 hso2' fun i hi => nRps i (by omega) (.inl (by omega))
  have hswap : LiveSwap c.σ σ' c.old (pv.block 1) := liveSwap_of_grown he.liveApart.2.1 hlive2
  have hvec2 : BytesVecAt σ' st2.data.dmem (c.ps + BitVec.ofNat 64 proofOff) pv c.proof := by
    rw [hrsi1] at hby2 hroom
    refine bytesVecAt_of_grown (by rw [← hrdi1]; exact hraw2) hbl2 hby2 hvec1.2.2
      (WordAt.keep hvec1.1.2.2.1 hso2' fun i hi => ?_) (by omega)
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add, addr_add]
    exact nRps _ (by omega) (.inr (by omega))
  have hopen2 : OpenAt c σ' st2.data.dmem := by
    refine (OpenAt.keep_rt hopen1 hso2' fun p hp => ⟨fun h => ?_, fun q hq h => ?_⟩).relive
      fun q hq => (hswap q).mpr
        (.inl ⟨(hopen1.live he.ps.2.2.2.2.1 q hq).1, he.oblock_not_old hq⟩)
    · obtain ⟨j, hj, rfl⟩ := InRange.exists h
      rw [addr_add] at hp
      exact nRps _ (by omega) (.inr (by omega)) hp
    · obtain ⟨i, hi, rfl⟩ := InRange.exists h
      exact nRob q hq i hi hp
  -- The new block: room for the scalar, apart from what is clear of the runtime.
  have hroom' : c.proof.length + scalarSize ≤ pv.cap.toNat := by
    rw [hrdx1, hrsi1] at hroom
    exact hroom
  have hpvb := VecHdr.block_of_lt (size := 1) (show c.proof.length < pv.cap.toNat by omega)
  have hpvL := hvec2.2.1 _ (by rw [hpvb]; exact List.mem_singleton_self _)
  have nwB : NoWrap pv.ptr pv.cap.toNat := by simpa using hpvL.2.2
  have hby : ∀ b ∈ pv.block 1, ∀ i < b.2, c.σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨
      InRegions c.old (b.1 + BitVec.ofNat 64 i) := by
    rcases hmoved with heq | hh
    · exact fun b hb i hi => .inr (.inr ⟨b, show b ∈ c.h.proof.block 1 by rw [← heq]; exact hb,
        inRange_add b.1 hi⟩)
    · exact fun b hb i hi => ((hh b hb).2.2 i hi).1
  have hnew : ∀ {q : Region}, Clear c q → 0 < q.2 → Apart pv.ptr pv.cap.toNat q.1 q.2 :=
    fun hq hq0 => by
      have h := he.apart hk hq hq0 (b := (pv.ptr, 1 * pv.cap.toNat)) (by simp only; omega)
        (by simpa using nwB) (hby _ (by rw [hpvb]; exact List.mem_singleton_self _))
      simpa only [Nat.one_mul] using h
  have hMid : Mid c σ' pv st2.data := {
    inv := hinv
    liveApart := hla
    got := hrt2.got
    threads := hrt2.threads
    vecNO := by rw [← hrdi1]; exact hvno
    own := fun p hp => by
      rcases hown p hp with h | h | h | h
      · exact .inl h
      · exact .inr (.inl (none_of_kept hk h))
      · exact .inr (.inr (.inl (by rw [← hrdi1]; exact h)))
      · exact .inr (.inr (.inr h))
    swap := hswap
    moved := hmoved.imp id fun hh b hb => ⟨(hh b hb).1, (hh b hb).2.1, fun i hi =>
      ⟨((hh b hb).2.2 i hi).1.imp_right (Or.imp_left (none_of_kept hk)), ((hh b hb).2.2 i hi).2.1,
        fun hs => he.out hk he.clear_stk ((hh b hb).2.2 i hi).1 hs⟩⟩
    fs := hfs2
    vec := hvec2
    room := hroom'
    openings := hopen2.1
    oblocks := hopen2.2.1
    slotsLen := he.ps.2.2.2.2.1
    slots := hopen2.2.2
    disj := by
      rcases hmoved with heq | -
      · have : ({ c.h with proof := pv } : PsHeap).blocks = c.h.blocks := by
          simp only [PsHeap.blocks]
          rw [heq]
        rw [this]
        exact he.ps.2.2.2.2.2.2
      · have h := disj_swap he.disj0 (VecHdr.block_pairwise pv 1 _)
          (fun b hb => by
            rw [hpvb, List.mem_singleton] at hb
            subst hb
            simpa using nwB)
          (fun b hb => by
            rw [hpvb, List.mem_singleton] at hb
            subst hb
            simpa only [Nat.one_mul] using Apart.symm (hnew he.clear_ps (show 0 < psSize by decide)))
          (fun b hb q hq => by
            rw [hpvb, List.mem_singleton] at hb
            subst hb
            simpa only [Nat.one_mul] using hnew (he.clear_oblock hq) (PsCall.oblock_pos hq))
        simpa only [PsHeap.blocks, List.append_assoc] using h
    stkApart := fun b hb => by
      rw [hpvb, List.mem_singleton] at hb
      subst hb
      simpa only [Nat.one_mul] using Apart.symm (hnew he.clear_stk
        (by simp only [Call.stk, stackRegion]; omega)) }
  -- `grown`: ghost 22 the 24 bytes after the proof's.
  let g' : Nat → BitVec 64 := fun j => if j = 22 then pv.ptr + BitVec.ofNat 64 c.proof.length else g j
  have hg22 : g' 22 = pv.ptr + BitVec.ofNat 64 c.proof.length := ite_eq_left_of_eq_true _ _ (eq_true rfl)
  have hv : GOk [] [22] (join.envAt k g st.data) g' := fun j hj => by
    have : j ≠ 22 := by
      rintro rfl
      simp at hj
    exact (ite_eq_right_of_eq_false _ _ (eq_false this)).trans rfl
  have hslotN : (pv.ptr + BitVec.ofNat 64 c.proof.length).toNat = pv.ptr.toNat + c.proof.length :=
    toNat_add_ofNat _ _ (by unfold NoWrap at nwB; omega)
  have aSlot : ∀ {b : BitVec 64} {n : Nat}, Apart pv.ptr pv.cap.toNat b n →
      Apart (pv.ptr + BitVec.ofNat 64 c.proof.length) scalarSize b n := fun h =>
    Apart.sub h (by omega) (by omega)
  have ⟨fs1, fs2⟩ := he.frame_stk hA.fixed
  have hfr : Fresh st2.data grown g' 3 := by
    intro r hr b n hb
    have hr3 : r = 3 := by
      by_contra hne
      have : (grown.regions g')[r]? = none :=
        List.getElem?_eq_none (by simp [grown, afterDuplex, Cut.regions]; omega)
      rw [this] at hb
      cases hb
    subst hr3
    have hb' : some (g' 22, scalarSize) = some (b, n) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hg22]
    refine ⟨fun i hi => ?_, by unfold NoWrap at nwB ⊢; omega, fun r2 b2 n2 hne hb2 _ => ?_⟩
    · rw [addr_add]
      exact hpvL.2.1 _ (by simp only; omega)
    · have hr2 : r2 < 3 := by
        by_contra hge
        have : (grown.regions g')[r2]? = none :=
          List.getElem?_eq_none (by simp [grown, afterDuplex, Cut.regions]; omega)
        rw [this] at hb2
        cases hb2
      interval_cases r2
      · have hb2' : some (g 17, frameSize + 8) = some (b2, n2) := hb2
        simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        exact aSlot (Apart.symm (Apart.sub (Apart.symm (hnew he.clear_stk
          (by simp only [Call.stk, stackRegion]; omega))) fs1 fs2))
      · have hb2' : some (g 5, psSize) = some (b2, n2) := hb2
        simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        rw [h5]
        exact aSlot (hnew he.clear_ps (show 0 < psSize by decide))
      · have hb2' : some (g 4, scalarSize) = some (b2, n2) := hb2
        simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        rw [h4]
        exact aSlot (hnew he.clear_x (show 0 < scalarSize by decide))
  refine grown_spec hp he
    (At.ret_rel (B := grown) hA hm (hpc2.trans hpc.2) hsp2 (SavedRel.of_contract hsv) hso2' rfl hok hv
      ?hR ?hmap hfr (fun q hq => by cases hq) (fun q hq => by cases hq) ?hX
      ⟨⟨σ', pv, hMid, hg22⟩, hlimbs, hdf2⟩)
  case hmap =>
    intro r' b nA hb i hi
    have hr : r' < 3 := by
      by_contra hge
      have : (join.regions g)[r']? = none :=
        List.getElem?_eq_none (by simp [join, afterDuplex, Cut.regions]; omega)
      rw [this] at hb
      cases hb
    -- A byte of a clear region is data memory after the call: it is neither the runtime's nor the old block's.
    have hclr : ∀ {q : Region}, Clear c q → ∀ i < q.2,
        (st2.data.dmem.get? (q.1 + BitVec.ofNat 64 i)).isSome := fun {q} hq i hi => by
      obtain ⟨hnwq, hmapq, hnoq, holdq⟩ := hq
      exact hsv.2 _ (fun h => h.elim (hnoq i hi) fun ⟨r, hr, h⟩ =>
        not_inRange_of_apart (holdq r hr) hnwq (he.psBlocks r (Entry.old_mem r hr)).2 hi h)
        (hk _ (hmapq i hi))
    interval_cases r'
    · have hb' : some (g 17, frameSize + 8) = some (b, nA) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      have hin := he.frame_in hA.fixed (n := frameSize + 8) (le_refl _) (inRange_add (g 17) hi)
      obtain ⟨i', hi', hp⟩ := InRange.exists hin
      rw [hp]
      exact hclr he.clear_stk i' hi'
    · have hb' : some (g 5, psSize) = some (b, nA) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [h5]
      exact hclr he.clear_ps i hi
    · have hb' : some (g 4, scalarSize) = some (b, nA) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [h4]
      exact hclr he.clear_x i hi
  case hR =>
    intro w hw r' b nA hb hr j hj
    have hw0 : w.r = 0 ∧ 328 ≤ w.off ∧ w.off + w.n ≤ 368 := by
      simp only [grown, afterDuplex, words, List.mem_cons, List.mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hw0.1] at hr
    have hr0 : r' = 0 := by
      have : rmap [] [22] join grown 0 = some 0 := by decide +kernel
      rw [this] at hr
      exact (Option.some.inj hr).symm
    subst hr0
    have hb' : some (g 17, frameSize + 8) = some (b, nA) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have hin := he.frame_in hA.fixed (n := frameSize + 8) (le_refl _)
      (inRange_add (g 17) (show w.off + j < frameSize + 8 by omega))
    exact nRstk _ hin (hnsc _ (by omega) (by omega))
  case hX =>
    intro a h
    rcases h with h | h | h
    · exact h
    · rcases inLim_cons h with h | h
      · exact .inr (.inl (he.frame_scratch hA.fixed (m := 304) (by omega)
          (inLim_single rfl (by unfold NoWrap at nw0 ⊢; omega) h)))
      · exact .inr (.inr (.inl (.inl (InRange.mono (h5 ▸ inLim_single rfl nwS5 h) (by omega)))))
    · rcases h with h | h | (h | h) | h
      · exact .inl h
      · exact .inr (.inl (hsc0 a h))
      · exact .inr (.inr (.inl (.inl (InRange.of_off h (by decide) nP))))
      · exact .inr (.inr (.inl (.inr (.inl h))))
      · exact .inr (.inr (.inr (none_of_kept hk h)))

end

end ProverAsm.Transcript.X64Tier.AddScalar
