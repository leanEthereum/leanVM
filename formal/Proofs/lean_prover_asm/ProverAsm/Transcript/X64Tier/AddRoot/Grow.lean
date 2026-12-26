module

public import Elf.X64.Sym.Cfg.RtPost
public import ProverAsm.Transcript.X64Tier.AddRoot.Tail
public meta import Elf.X64.Sym.Cfg.At
public meta import ProverAsm.Transcript.X64Tier.AddRoot.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddRoot
public meta import Bridge.ProverAsm.Statement.TranscriptTier.Contracts

/-!
# `add_root`: from `obs2`, the proof's room

From `obs2`, with the root observed, the proof's room tested: with 32 bytes free, `slot`
(`room_leaf`), else the call of `do_reserve_and_handle`, which stops or grows the proof's block and
returns to `grown` (`reserve_leaf`), the new block apart from what the runtime did not own
(`Entry.apart`); `obs2_spec` the two.
-/

namespace ProverAsm.Transcript.X64Tier.AddRoot

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Commit.X64 (Apart.symm Apart.sub InRange.exists)
open ProverAsm.Statement.RawVec
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustcX64.Hasher NativeProver.Transcript
open ProverX64V3Clmul.Transcript.ProverStateAddRoot (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wObs2 := run code (jumpTable code) cuts obs2.i obs2.S

@[expose] public section

/-! ## Memory as at the entry -/

namespace Entry

variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

/-- A byte the run may write before the proof's growth is one of the stack's or the state's. -/
theorem fine_stk {a : BitVec 64} (h : InRange c.base frameSize a ∨ InRange c.ps stateSize a) :
    InRange c.stk.1 c.stk.2 a ∨ InRange c.ps stateSize a :=
  h.imp_left fun h => he.frame_in (g := fixedG c.m0 frameSize)
    ⟨fixedG_reg _ _, rfl, BitVec.sub_add_cancel _ _⟩ (n := frameSize) (by omega) h

/-- **Memory as at the entry** but in the frame and the state: the proof's `Vec`, the openings,
the root, the runtime's invariant. -/
theorem fine_facts {d : MachineData} (hk : Kept c.m0.dmem d.dmem) (hf : Fine c d) :
    BytesVecAt c.σ d.dmem (c.ps + BitVec.ofNat 64 proofOff) c.h.proof c.proof ∧
      OpenAt c c.σ d.dmem ∧ BytesAt d.dmem c.ra c.bs ∧ c.rt.Inv c.σ d.dmem := by
  have hso := hf.mono fun _ h => he.fine_stk h
  have hav : ∀ p, (InRange c.stk.1 c.stk.2 p ∨ InRange c.ps stateSize p) →
      ¬InRange (c.ps + BitVec.ofNat 64 proofOff) vecSize p ∧ ∀ b ∈ c.old, ¬InRange b.1 b.2 p :=
    fun p hp => ⟨fun h => (he.avoid p hp).2 (InRange.mono h (by decide)),
      fun b hb => (he.avoid p hp).1 b (Entry.old_mem b hb)⟩
  refine ⟨BytesVecAt.keep_proof he.ps.2.1 hk hso hav, ?_, he.root_fine hf,
    c.rt.inv_frame c.σ _ _ he.inv fun p hp => hso p fun h => h.elim
      (fun h => he.stkNO p h hp) fun h => by
        obtain ⟨j, hj, rfl⟩ := InRange.exists h
        exact he.psNO j (by simp only [stateSize, psSize] at hj ⊢; omega) hp⟩
  refine OpenAt.keep he.open0 hk hso
    fun p hp => ⟨fun h => (he.avoid p hp).2 ?_, fun b hb => (he.avoid p hp).1 b ?_⟩
  · obtain ⟨j, hj, rfl⟩ := InRange.exists h
    rw [addr_add]
    have nP := he.geo.2.2.1
    unfold NoWrap at nP
    have hPS : psSize = 288 := rfl
    have hPO : proofOff = 240 := rfl
    have hOO : openingsOff = 264 := rfl
    have hVS : vecSize = 24 := rfl
    unfold InRange
    rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · simp only [PsCall.oblocks, List.mem_append] at hb
    simp only [PsHeap.blocks, List.mem_append]
    rcases hb with hb | hb
    · exact .inl (.inr hb)
    · exact .inr hb

end Entry

variable [Host] {k : Nat}

/-- The condition of the proof's room test (`jb .LBB154_5`): fewer than 32 bytes free. -/
abbrev full : SBool :=
  SBool.cmp .ult .W64 (.bin .sub .W64 (.load 1 240 8) (.load 1 256 8)) (.lit 32)

omit [Host] in
/-- The proof's capacity, pointer and length as an environment over the `ProverState` (region 1)
loads them. -/
theorem vec_loads {c : Call} {σ : RtState} {hv : VecHdr} [Kraken.Labels] {E : Env}
    (h : BytesVecAt σ E.mem0 (c.ps + BitVec.ofNat 64 proofOff) hv c.proof) (hb : E.base 1 = c.ps) :
    E.load 1 240 8 = hv.cap ∧ E.load 1 248 8 = hv.ptr ∧
      E.load 1 256 8 = BitVec.ofNat 64 c.proof.length := by
  obtain ⟨⟨h0, h8, h16, -⟩, -⟩ := h
  have e0 : c.ps + BitVec.ofNat 64 proofOff = E.base 1 + BitVec.ofNat 64 240 := by rw [hb]
  have e8 : c.ps + BitVec.ofNat 64 proofOff + 8#64 = E.base 1 + BitVec.ofNat 64 248 := by
    rw [hb, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
  have e16 : c.ps + BitVec.ofNat 64 proofOff + 16#64 = E.base 1 + BitVec.ofNat 64 256 := by
    rw [hb, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
  rw [e0] at h0
  rw [e8] at h8
  rw [e16] at h16
  refine ⟨?_, ?_, load_of_wordAt h16⟩
  · rw [load_of_wordAt h0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [load_of_wordAt h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The ghosts at `slot` from `obs2`: region 3 the block's pointer plus the length, ghost 25 the
length. -/
abbrev σRoom : List (Nat × Sym) :=
  [(24, .bin .add .W64 (.load 1 248 8) (.load 1 256 8)), (25, .load 1 256 8)]

/-- **With room**: from `obs2`'s leaf at `.LBB154_6`, the proof's block has 32 bytes free;
`slot`, its region 3 in the proof's block. -/
theorem room_leaf (hp : Placed code k) {c : Call} (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At k c.m0 frameSize obs2 (X c) (Pr c) g st) {S : SState}
    {st' : MachineState} (hm : Match (obs2.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + slot.i)) (hcond : full.eval (obs2.envAt k g st.data) = false)
    (hok : edgeOk σRoom obs2 slot 3 S [] = true) :
    Eventually (step1 Host.exe) (Done c) st' := by
  have h5 : g 5 = c.ps := hA.fixed.regs .rdi
  have h4 : g 4 = reg c.m0 .rsi := hA.fixed.regs .rsi
  have hwf := hA.wf
  have nw1g : NoWrap (g 5) psSize := hwf.noWrap 1 _ _ rfl
  have nwS5 : NoWrap (g 5) stateSize := by
    unfold NoWrap at nw1g ⊢; simp only [psSize, stateSize] at nw1g ⊢; omega
  have hlimOk : writesWithin S [] = true := by
    simp only [edgeOk, Bool.and_eq_true] at hok
    exact hok.2
  obtain ⟨hfs, hfine, hdf⟩ := hA.p
  obtain ⟨hk, hs⟩ := hA.leaf hm hlimOk
  have hso : Fine c st'.data := (hfine.trans hs).mono fun _ h => h.elim id fun h =>
    (not_inLim_nil h).elim
  have hfs' : FsAt st'.data.dmem c.ps (rootObserved c.sponge c.root) :=
    FsAt.keep hfs hs fun _ _ => not_inLim_nil
  obtain ⟨hvecSt, -, -, -⟩ := he.fine_facts hA.kept hfine
  obtain ⟨hvec', hopen, hroot', hinv'⟩ := he.fine_facts hk hso
  obtain ⟨hcap, hptr, hlen⟩ := vec_loads (E := obs2.envAt k g st.data) hvecSt h5
  have hle := hvecSt.1.2.2.2
  have hcapLt := c.h.proof.cap.isLt
  have hlenN : (BitVec.ofNat 64 c.proof.length).toNat = c.proof.length := by
    rw [BitVec.toNat_ofNat]; omega
  have hroom : c.proof.length + digestSize ≤ c.h.proof.cap.toNat := by
    by_contra hlt
    simp only [digestSize] at hlt
    have : full.eval (obs2.envAt k g st.data) = true := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hcap, hlen]
      have hd : (c.h.proof.cap - BitVec.ofNat 64 c.proof.length).toNat =
          c.h.proof.cap.toNat - c.proof.length := by
        rw [BitVec.toNat_sub, hlenN]
        omega
      exact decide_eq_true (by rw [hd]; show _ < (32 : Nat) % 2 ^ 64; omega)
    rw [hcond] at this
    exact absurd this (by decide)
  have hob := VecHdr.block_of_lt (size := 1) (show c.proof.length < c.h.proof.cap.toNat by
    simp only [digestSize] at hroom; omega)
  have hoL := he.ps.2.1.2.1 _ (by rw [hob]; exact List.mem_singleton_self _)
  have nwB : NoWrap c.h.proof.ptr c.h.proof.cap.toNat := by simpa using hoL.2.2
  have hXS : digestSize = 32 := rfl
  have hslotN : (c.h.proof.ptr + BitVec.ofNat 64 c.proof.length).toNat =
      c.h.proof.ptr.toNat + c.proof.length := toNat_add_ofNat _ _ (by unfold NoWrap at nwB; omega)
  -- The old block is apart from the stack, the `ProverState` and the root.
  have hoM : (c.h.proof.ptr, 1 * c.h.proof.cap.toNat) ∈ c.h.blocks :=
    Entry.old_mem _ (by show _ ∈ c.h.proof.block 1; rw [hob]; exact List.mem_singleton_self _)
  obtain ⟨nS, nX, nP, -, -, -, -, -, -, -, aB⟩ := he.geo
  have aSlot : ∀ {b : BitVec 64} {n : Nat}, Apart c.h.proof.ptr c.h.proof.cap.toNat b n →
      Apart (c.h.proof.ptr + BitVec.ofNat 64 c.proof.length) digestSize b n := fun h =>
    Apart.sub h (by omega) (by omega)
  have aStk : Apart c.h.proof.ptr c.h.proof.cap.toNat c.stk.1 c.stk.2 := by
    have h := (aB _ hoM).1
    unfold Apart at h ⊢
    simp only [Nat.one_mul] at h
    omega
  have ⟨fs1, fs2⟩ := he.frame_stk hA.fixed
  have hσ24 : gOf σRoom (obs2.envAt k g st.data) 24 =
      c.h.proof.ptr + BitVec.ofNat 64 c.proof.length := by
    show BinOp.apply .add .W64 ((obs2.envAt k g st.data).load 1 248 8)
      ((obs2.envAt k g st.data).load 1 256 8) = _
    rw [hptr, hlen]
    rfl
  have hσ25 : gOf σRoom (obs2.envAt k g st.data) 25 = BitVec.ofNat 64 c.proof.length := hlen
  refine slot_spec hp he
    (hA.next (B := slot) hm hpc (σ := σRoom) (p := 3) (lim := []) hok ?fr
      (fun q hq => ?al) (fun q hq => by cases hq)
      (fun a h => h.elim id fun h => (not_inLim_nil h).elim)
      ⟨⟨⟨c.σ, c.h.proof, ?mid, hσ24⟩, hm.df.trans hdf⟩, hσ25⟩).toRel
  case fr =>
    intro r hr b n hb
    have hr3 : r = 3 := by
      by_contra hne
      have : (slot.regions (gOf σRoom (obs2.envAt k g st.data)))[r]? = none :=
        List.getElem?_eq_none (by simp [slot, grown, rs, Cut.regions]; omega)
      rw [this] at hb
      cases hb
    subst hr3
    have hb' : some (gOf σRoom (obs2.envAt k g st.data) 24, digestSize) = some (b, n) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hσ24]
    refine ⟨fun i hi => ?_, by unfold NoWrap at nwB ⊢; omega, fun r2 b2 n2 hne hb2 _ => ?_⟩
    · rw [addr_add]
      exact hoL.2.1 _ (by simp only [digestSize] at hi; omega)
    · have hr2 : r2 < 3 := by
        by_contra hge
        have : (slot.regions (gOf σRoom (obs2.envAt k g st.data)))[r2]? = none :=
          List.getElem?_eq_none (by simp [slot, grown, rs, Cut.regions]; omega)
        rw [this] at hb2
        cases hb2
      interval_cases r2
      · have hb2' : some (g 17, frameSize + 8) = some (b2, n2) := hb2
        simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        exact aSlot (Apart.sub aStk.symm fs1 fs2).symm
      · have hb2' : some (g 5, psSize) = some (b2, n2) := hb2
        simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        rw [h5]
        exact aSlot (by
          have h := (he.psBlocks _ hoM).1
          unfold Apart at h ⊢
          simp only [Nat.one_mul] at h
          omega)
      · have hb2' : some (g 4, digestSize) = some (b2, n2) := hb2
        simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        rw [h4]
        exact aSlot (by simpa only [Nat.one_mul] using Apart.symm (aB _ hoM).2)
  case al =>
    simp only [slot, List.mem_singleton] at hq
    subst hq
    obtain ⟨-, hptr', -⟩ := vec_loads (E := slot.envAt k (gOf σRoom (obs2.envAt k g st.data))
      st'.data) hvec' h5
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hptr']
    show c.h.proof.ptr + gOf σRoom (obs2.envAt k g st.data) 25 =
      gOf σRoom (obs2.envAt k g st.data) 24 + BitVec.ofInt 64 0
    rw [hσ24, hσ25, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  case mid =>
    exact {
      inv := hinv'
      liveApart := LibcWitness.LiveApart.kept he.liveApart hk
      got := he.got_keep he.got (hso.mono fun _ h => he.fine_stk h)
      threads := ⟨rfl, rfl⟩
      vecNO := fun p ⟨r, hr, hin⟩ => by
        rw [List.mem_singleton] at hr
        subst hr
        obtain ⟨j, hj, rfl⟩ := InRange.exists hin
        rw [addr_add]
        exact he.psNO _ (by simp only [proofOff, psSize] at hj ⊢; omega)
      own := fun p h => .inl h
      swap := fun b => ⟨fun h => if hb : b ∈ c.old then .inr hb else .inl ⟨h, hb⟩,
        fun h => h.elim (·.1) fun hb => (he.ps.2.1.2.1 b hb).1⟩
      moved := .inl rfl
      fs := hfs'
      root := hroot'
      vec := hvec'
      room := hroom
      openings := hopen.1
      oblocks := hopen.2.1
      slotsLen := he.ps.2.2.2.2.1
      slots := hopen.2.2
      disj := he.ps.2.2.2.2.2.2
      stkApart := fun b hb => (aB b (Entry.old_mem b hb)).1 }

/-- The range the walk from `obs2` to the call of `do_reserve_and_handle` writes: the call's
return address. -/
abbrev limCall : List (Nat × Nat × Nat) := [(0, 296, 304)]

/-- What `do_reserve_and_handle`, called from `m` on the proof's `Vec`, may change (`RtPost`). -/
abbrev Rres (c : Call) (m : MachineData) (p : BitVec 64) : Prop :=
  c.σ.own p ∨ scratch m c.S p ∨
    (InRange (c.ps + BitVec.ofNat 64 proofOff) 16 p ∨ InRegions c.old p) ∨ (m.dmem.get? p).isNone

/-- **Without room**: from `obs2`'s leaf at the call of `do_reserve_and_handle`, the call stops,
or grows the proof's block (`ReserveSpec`) and returns to `grown`, region 3 the 32 bytes after the
proof's in the new block. -/
theorem reserve_leaf (hp : Placed code k) {c : Call} (he : Entry c) (hR : ReserveSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At k c.m0 frameSize obs2 (X c) (Pr c) g st)
    {S : SState} {st1 : MachineState} (hm : Match (obs2.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (obs2.envAt k g st.data) k st1 (.call reserveSym 77))
    (hok : retOk [] [24] obs2 grown 3 S limCall = true) (hlimOk : writesWithin S limCall = true)
    (hrdi : S.reg .rdi = some (.ptr 1 240)) (hrsi : S.reg .rsi = some (.load 1 256 8))
    (hrdx : S.reg .rdx = some (.lit 32)) (hrsp : S.reg .rsp = some (.ptr 0 296)) :
    Eventually (step1 Host.exe) (Done c) st1 := by
  have h5 : g 5 = c.ps := hA.fixed.regs .rdi
  have h4 : g 4 = reg c.m0 .rsi := hA.fixed.regs .rsi
  have hwf := hA.wf
  have hF : frameSize = 376 := rfl
  have hPS : psSize = 288 := rfl
  have hPO : proofOff = 240 := rfl
  have hOO : openingsOff = 264 := rfl
  have hVS : vecSize = 24 := rfl
  have hSS : stateSize = 240 := rfl
  have hXS : digestSize = 32 := rfl
  have nw0 : NoWrap (g 17) (frameSize + 8) := hwf.noWrap 0 _ _ rfl
  have nw1g : NoWrap (g 5) psSize := hwf.noWrap 1 _ _ rfl
  have nwS5 : NoWrap (g 5) stateSize := by
    unfold NoWrap at nw1g ⊢; omega
  obtain ⟨hfs, hfine, hdf⟩ := hA.p
  have hb17 : g 17 = c.base := hA.fixed.base_eq
  obtain ⟨hk, hs⟩ := hA.leaf hm hlimOk
  have hfr0 : ∀ a, InLim (obs2.envAt k g st.data) limCall a → InRange c.base frameSize a :=
    fun a h => hb17 ▸ InRange.mono (inLim_single rfl (by unfold NoWrap at nw0 ⊢; omega) h)
      (by decide)
  have hfine1 : Fine c st1.data := (hfine.trans hs).mono fun a h => h.elim id fun h =>
    .inl (hfr0 a h)
  have hso : SameOutside c.m0.dmem st1.data.dmem
      (fun a => InRange c.stk.1 c.stk.2 a ∨ InRange c.ps stateSize a) :=
    hfine1.mono fun _ h => he.fine_stk h
  have hfs1 : FsAt st1.data.dmem c.ps (rootObserved c.sponge c.root) :=
    FsAt.keep hfs hs fun i hi => h5 ▸ not_inLim hwf (r' := 1) rfl (by decide) (by decide +kernel)
      (Nat.zero_le _) hi
  obtain ⟨hvecSt, -, -, -⟩ := he.fine_facts hA.kept hfine
  obtain ⟨hvec1, hopen1, hroot1, -⟩ := he.fine_facts hk hfine1
  obtain ⟨-, -, hlen⟩ := vec_loads (E := obs2.envAt k g st.data) hvecSt h5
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
    show ((obs2.envAt k g st.data).load 1 256 8).toNat = _
    rw [hlen, BitVec.toNat_ofNat]
    omega
  have hrdx1 : (reg st1.data .rdx).toNat = 32 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
    rfl
  -- The stack: the callee's below RSP at the call, inside the caller's.
  have hS1 := he.stack.1
  have hS2 := he.stack.2.1
  have hn : c.n = 80 + max 296 c.S := rfl
  have hstkN := he.stk_toNat
  have hg17N := he.frame_toNat hA.fixed
  have hrsp1N : (rspOf st1.data).toNat = (rspOf c.m0).toNat - 80 := by
    rw [hrsp1, toNat_add_ofNat _ _ (by omega)]
    omega
  have hr1SN : (rspOf st1.data - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - 80 - c.S := by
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
  have hnsc : ∀ o, 296 ≤ o → o < 384 → ¬scratch st1.data c.S (g 17 + BitVec.ofNat 64 o) :=
    fun o h1 h2 h => by
      unfold scratch InRange at h
      rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by unfold NoWrap at nw0; omega), hr1SN,
        hg17N] at h
      omega
  obtain ⟨nS, -, nP, -, -, aSP, -, -, -, -, aB⟩ := he.geo
  -- `do_reserve_and_handle`'s precondition.
  have hpre : ReservePreFor 1 1 false c.rt c.S c.σ c.h.proof st1.data := by
    refine ⟨hm.df.trans hdf, ⟨⟨by rw [hrsp1N]; omega, by rw [hrsp1N]; omega,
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
      have hS1N : (stackRegion st1.data c.S).1.toNat = (rspOf c.m0).toNat - 80 - c.S := hr1SN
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
  have hfs2 : FsAt st2.data.dmem c.ps (rootObserved c.sponge c.root) :=
    FsAt.keep hfs1 hso2' fun i hi => nRps i (by omega) (.inl (by omega))
  have hswap : LiveSwap c.σ σ' c.old (pv.block 1) := liveSwap_of_grown he.liveApart.2.1 hlive2
  have hvec2 : BytesVecAt σ' st2.data.dmem (c.ps + BitVec.ofNat 64 proofOff) pv c.proof := by
    rw [hrsi1] at hby2 hroom
    refine bytesVecAt_of_grown (by rw [← hrdi1]; exact hraw2) hbl2 hby2 hvec1.2.2
      (WordAt.keep hvec1.1.2.2.1 hso2' fun i hi => ?_) (by omega)
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add, addr_add]
    exact nRps _ (by omega) (.inr (by omega))
  have hroot2 : BytesAt st2.data.dmem c.ra c.bs := by
    obtain ⟨-, nX, -, -, aSX, -, -, aXP, -, -, aXB⟩ := he.geo
    refine BytesAt.keep hroot1 hso2' fun i hi => ?_
    rw [length_digestBytes] at hi
    exact nR _ (BytesAt.mapped he.root i (by rw [length_digestBytes]; exact hi)) (he.raNO i hi)
      (fun h => not_inRange_of_apart (Apart.symm aSX) nX nS hi (hsc _ h))
      (fun h => not_inRange_of_apart aXP nX nP hi (InRange.of_off h (by decide) nP))
      (fun ⟨r, hr, h⟩ => not_inRange_of_apart (aXB r (Entry.old_mem r hr)).2 nX
        (he.psBlocks r (Entry.old_mem r hr)).2 hi h)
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
  have hroom' : c.proof.length + digestSize ≤ pv.cap.toNat := by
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
    root := hroot2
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
  -- `grown`: ghost 24 the 32 bytes after the proof's.
  let g' : Nat → BitVec 64 := fun j => if j = 24 then pv.ptr + BitVec.ofNat 64 c.proof.length else g j
  have hg22 : g' 24 = pv.ptr + BitVec.ofNat 64 c.proof.length := ite_eq_left_of_eq_true _ _ (eq_true rfl)
  have hv : GOk [] [24] (obs2.envAt k g st.data) g' := fun j hj => by
    have : j ≠ 24 := by
      rintro rfl
      simp at hj
    exact (ite_eq_right_of_eq_false _ _ (eq_false this)).trans rfl
  have hslotN : (pv.ptr + BitVec.ofNat 64 c.proof.length).toNat = pv.ptr.toNat + c.proof.length :=
    toNat_add_ofNat _ _ (by unfold NoWrap at nwB; omega)
  have aSlot : ∀ {b : BitVec 64} {n : Nat}, Apart pv.ptr pv.cap.toNat b n →
      Apart (pv.ptr + BitVec.ofNat 64 c.proof.length) digestSize b n := fun h =>
    Apart.sub h (by omega) (by omega)
  have ⟨fs1, fs2⟩ := he.frame_stk hA.fixed
  have hfr : Fresh st2.data grown g' 3 := by
    intro r hr b n hb
    have hr3 : r = 3 := by
      by_contra hne
      have : (grown.regions g')[r]? = none :=
        List.getElem?_eq_none (by simp [grown, rs, Cut.regions]; omega)
      rw [this] at hb
      cases hb
    subst hr3
    have hb' : some (g' 24, digestSize) = some (b, n) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hg22]
    refine ⟨fun i hi => ?_, by unfold NoWrap at nwB ⊢; omega, fun r2 b2 n2 hne hb2 _ => ?_⟩
    · rw [addr_add]
      exact hpvL.2.1 _ (by simp only; omega)
    · have hr2 : r2 < 3 := by
        by_contra hge
        have : (grown.regions g')[r2]? = none :=
          List.getElem?_eq_none (by simp [grown, rs, Cut.regions]; omega)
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
      · have hb2' : some (g 4, digestSize) = some (b2, n2) := hb2
        simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        rw [h4]
        exact aSlot (hnew he.clear_ra (show 0 < digestSize by decide))
  refine grown_spec hp he
    (At.ret_rel (B := grown) hA hm (hpc2.trans hpc.2) hsp2 (SavedRel.of_contract hsv) hso2' rfl hok hv
      ?hR ?hmap hfr (fun q hq => by cases hq) (fun q hq => by cases hq) ?hX
      ⟨⟨σ', pv, hMid, hg22⟩, hdf2⟩)
  case hmap =>
    intro r' b nA hb i hi
    have hr : r' < 3 := by
      by_contra hge
      have : (obs2.regions g)[r']? = none :=
        List.getElem?_eq_none (by simp [obs2, rs, Cut.regions]; omega)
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
    · have hb' : some (g 4, digestSize) = some (b, nA) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [h4]
      exact hclr he.clear_ra i hi
  case hR =>
    intro w hw r' b nA hb hr j hj
    have hw0 : w.r = 0 ∧ 360 ≤ w.off ∧ w.off + w.n ≤ 384 := by
      simp only [grown, words, List.mem_cons, List.mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> decide
    rw [hw0.1] at hr
    have hr0 : r' = 0 := by
      have : rmap [] [24] obs2 grown 0 = some 0 := by decide +kernel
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
    · exact .inr (.inl (he.frame_scratch hA.fixed (m := 304) (by omega)
        (inLim_single rfl (by unfold NoWrap at nw0 ⊢; omega) h)))
    · rcases h with h | h | (h | h) | h
      · exact .inl h
      · exact .inr (.inl (hsc0 a h))
      · exact .inr (.inr (.inl (.inl (InRange.of_off h (by decide) nP))))
      · exact .inr (.inr (.inl (.inr (.inl h))))
      · exact .inr (.inr (.inr (none_of_kept hk h)))


/-- **From `obs2`**: the proof's room tested, then `slot` or the growth of the proof's block. -/
theorem obs2_spec (hp : Placed code k) {c : Call} (he : Entry c) (hR : ReserveSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At k c.m0 frameSize obs2 (X c) (Pr c) g st) :
    Eventually (step1 Host.exe) (Done c) st :=
  At.walk hp hA wObs2 (by simp [AllOf, Stop.RetOk]; rfl)
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => reserve_leaf hp he hR hA hm1 hpc1 (by decide +kernel)
      (by decide +kernel) rfl rfl rfl rfl,
    fun st1 ⟨hm1, hc1, hpc1⟩ => room_leaf hp he hA hm1 hpc1 hc1.1 (by decide +kernel), trivial⟩

end

end ProverAsm.Transcript.X64Tier.AddRoot
