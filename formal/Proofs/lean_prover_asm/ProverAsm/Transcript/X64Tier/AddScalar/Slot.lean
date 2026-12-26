module

public import ProverAsm.Transcript.X64Tier.AddScalar.Entry
public import Elf.X64.Sym.Cfg.RtKeep
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.At
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddScalar
public meta import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public meta import NativeRustcProverX64.Transcript.Proof.ObserveExec
public meta import ProverAsm.Transcript.X64Tier.AddScalar.Cuts

/-!
# `add_scalar`: from `slot` and `grown` to the return

`slot_spec`: from `slot`, the scalar stored after the proof's bytes, the length increased and the
return, as `AddScalarPost` says. `grown_spec`: from `grown`, the length reloaded, `slot`.
-/

namespace ProverAsm.Transcript.X64Tier.AddScalar

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Commit.X64 (Apart.symm InRange.exists)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustcX64.Hasher NativeProver.Transcript
open NativeRustcProverX64.Transcript.Observe (stored getD_memByte)
open ProverX64V3Clmul.Transcript.ProverStateAddScalar (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wGrown := run code (jumpTable code) [33] grown.i grown.S
sym_walk wSlot := run code (jumpTable code) [] slot.i slot.S

@[expose] public section

variable [Host] {k : Nat}

/-- `add_scalar` returned from the entry as `AddScalarSpec` says, or stopped. -/
def Done (c : Call) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    AddScalarPost c.rt c.S c.σ c.sponge c.proof c.openings c.h c.x c.m0 st.data) ∨ AtStop st


/-- What the run may have released: the runtime's memory and the proof's old block. -/
abbrev ProofRel (c : Call) : BitVec 64 → Prop := fun p => c.σ.own p ∨ InRegions c.old p

/-- The ranges the walk from `slot` writes: the proof's length, the scalar's bytes. -/
abbrev slotLim : List (Nat × Nat × Nat) := [(1, 256, 264), (3, 0, 24)]

/-- **From `slot`**: the scalar's bytes stored after the proof's, the length increased by 24, the
return, as `AddScalarPost` says. -/
theorem slot_spec (hp : Placed code k) {c : Call} (he : Entry c)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At k c.m0 frameSize slot (X c) (Pt c) g st (rtRel (ProofRel c))) :
    Eventually (step1 Host.exe) (Done c) st := by
  obtain ⟨⟨⟨σ', pv, mid, hg22⟩, hlimbs, hdf⟩, hg23⟩ := hA.p
  have hpsNO := he.psNO
  have hpsMap := he.psMap
  have hpsOld : ∀ b ∈ c.old, Apart c.ps psSize b.1 b.2 ∧ NoWrap b.1 b.2 :=
    fun b hb => he.psBlocks b (Entry.old_mem b hb)
  have hwf := hA.wf
  have h5 : g 5 = c.ps := hA.fixed.regs .rdi
  refine At.walk hp hA wSlot (by simp [AllOf, Stop.RetOk])
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inl ?_), trivial⟩
  obtain ⟨hpc', hrsp, hsaved, hsame⟩ := hA.exit_rel hm hpc (lim := slotLim) (by decide +kernel)
  have hs : SameOutside st.data.dmem st'.data.dmem (InLim (slot.envAt k g st.data) slotLim) :=
    hm.sameOutside_within hwf (by decide +kernel)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hwf
  -- The geometry: the `ProverState` (region 1), the 24 bytes after the proof's (region 3).
  have hPS : psSize = 288 := rfl
  have hXS : scalarSize = 24 := rfl
  have nw1g : NoWrap (g 5) psSize := hwf.noWrap 1 _ _ rfl
  have nw1 : NoWrap c.ps psSize := h5 ▸ nw1g
  obtain ⟨hhdr, hblk, hbytes⟩ := mid.vec
  have hroom := mid.room
  have hcap0 : pv.cap ≠ 0 := fun h0 => by rw [h0] at hroom; simp at hroom
  have hpvb : pv.block 1 = [(pv.ptr, 1 * pv.cap.toNat)] := by simp only [VecHdr.block, ite_eq_right hcap0]
  have hpvL := hblk _ (by rw [hpvb]; exact List.mem_singleton_self _)
  have nwB : NoWrap pv.ptr pv.cap.toNat := by simpa using hpvL.2.2
  have hlenN : (BitVec.ofNat 64 c.proof.length).toNat = c.proof.length :=
    by have := pv.cap.isLt; rw [BitVec.toNat_ofNat]; omega
  -- The writes lie in the `ProverState` or in the proof's block.
  have hslot : ∀ a, InRange (g 22) scalarSize a → InRange pv.ptr pv.cap.toNat a := fun a h =>
    InRange.of_off (hg22 ▸ h) (by omega) nwB
  have hRc : ∀ a, InLim (slot.envAt k g st.data) slotLim a →
      (∃ j, 256 ≤ j ∧ j < 264 ∧ a = c.ps + BitVec.ofNat 64 j) ∨ InRange (g 22) scalarSize a :=
    fun a h => by
      rcases inLim_cons h with h | h
      · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
        rw [List.mem_singleton] at hq
        subst hq
        have hb' : some (g 5, psSize) = some (b, sz) := hb
        obtain ⟨rfl, -⟩ : g 5 = b ∧ psSize = sz := by simpa using hb'
        refine .inl ⟨a.toNat - (g 5).toNat, by simp only at h1; omega, by simp only at h2; omega, ?_⟩
        rw [← h5]
        apply BitVec.eq_of_toNat_eq
        unfold NoWrap at nw1g
        simp only at h1 h2
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      · exact .inr (inLim_single rfl (hwf.noWrap 3 _ _ rfl) h)
  -- Bytes of the `ProverState` the walk does not write, and of blocks apart from it and the
  -- proof's.
  have n1 : ∀ {lo hi j : Nat}, avoid slot 1 lo hi slotLim = true → lo ≤ j → j < hi →
      hi ≤ psSize → ¬InLim (slot.envAt k g st.data) slotLim (c.ps + BitVec.ofNat 64 j) :=
    fun hav h1 h2 hhi => h5 ▸ not_inLim hwf rfl hhi hav h1 h2
  have nB : ∀ {b : BitVec 64} {n : Nat}, NoWrap b n → Apart b n c.ps psSize →
      Apart b n pv.ptr pv.cap.toNat → ∀ i < n,
        ¬InLim (slot.envAt k g st.data) slotLim (b + BitVec.ofNat 64 i) := by
    intro b n hnw ha hb i hi h
    rcases hRc _ h with ⟨j, -, hj, he⟩ | h
    · exact not_inRange_of_apart ha hnw nw1 hi (he ▸ inRange_add c.ps (by omega))
    · exact not_inRange_of_apart hb hnw nwB hi (hslot _ h)
  have hPO : proofOff = 240 := rfl
  have hOO : openingsOff = 264 := rfl
  have hVS : vecSize = 24 := rfl
  -- What the walk stores: the length, then the scalar's limbs in region 3.
  have hfw1 : ∀ j < 8, findWrite 1 (256 + j) wSlot.S0.mem =
      some (.bin .add .W64 (.lit 24) (.var 23), j) := by decide +kernel
  have hfw3 : ∀ j < 24, findWrite 3 j wSlot.S0.mem =
      some (if j < 8 then .var 19 else if j < 16 then .var 20 else .var 21, j % 8) := by
    decide +kernel
  have hlenW : WordAt st'.data.dmem (c.ps + BitVec.ofNat 64 proofOff + 16#64) 8
      (c.proof ++ c.x.toBytes).length := by
    have hw := wordAt_of_bytes (d := st'.data.dmem) (a := c.ps + BitVec.ofNat 64 256)
      (w := BitVec.ofNat 64 24 + g 23) fun j hj => by
        rw [addr_add, ← h5, hm.mem 1 (g 5) psSize rfl (256 + j) (by omega)]
        unfold memByte
        rw [hfw1 j hj]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rfl
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add, hPO]
    convert hw using 1
    rw [List.length_append, length_toBytes, hg23, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    have := pv.cap.isLt
    omega
  have hxW : BytesAt st'.data.dmem (pv.ptr + BitVec.ofNat 64 c.proof.length) c.x.toBytes := by
    intro j hj
    rw [length_toBytes] at hj
    rw [← hg22, hm.mem 3 (g 22) scalarSize rfl j hj]
    unfold memByte
    rw [hfw3 j hj]
    simp only [Option.some.injEq]
    rw [List.getElem_eq_getD 0]
    by_cases ha : j < 8
    · rw [ite_pos' ha, Nat.mod_eq_of_lt ha]
      exact (hlimbs j ha).1
    · rw [ite_neg' ha]
      by_cases hb : j < 16
      · obtain ⟨t, rfl⟩ : ∃ t, j = 8 + t := ⟨j - 8, by omega⟩
        rw [ite_pos' hb, show (8 + t) % 8 = t by omega]
        exact (hlimbs t (by omega)).2.1
      · obtain ⟨t, rfl⟩ : ∃ t, j = 16 + t := ⟨j - 16, by omega⟩
        rw [ite_neg' hb, show (16 + t) % 8 = t by omega]
        exact (hlimbs t (by omega)).2.2
  -- The blocks after the `ProverState`: the proof's, the openings', each opening's.
  have hdisj := mid.disj
  have hdP := Disjoint.head_apart hdisj
  have hdB := (show Disjoint ((c.ps, psSize) :: (pv.block 1 ++
      (c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1)))) by
    simpa [PsHeap.blocks, List.append_assoc] using hdisj) |> Disjoint.append_apart
  have hmemP : ∀ r ∈ c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1),
      r ∈ ({ c.h with proof := pv } : PsHeap).blocks := fun r hr => by
    simp only [PsHeap.blocks, List.append_assoc, List.mem_append] at hr ⊢
    exact .inr hr
  -- A byte of a block other than the proof's is not written.
  have nO : ∀ r ∈ c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1), ∀ i < r.2,
      ¬InLim (slot.envAt k g st.data) slotLim (r.1 + BitVec.ofNat 64 i) := fun r hr =>
    nB (Disjoint.noWrap hdisj r (List.mem_cons_of_mem _ (hmemP r hr)))
      (hdP r (hmemP r hr)).symm (by
        have := hdB _ (by rw [hpvb]; exact List.mem_singleton_self _) r hr
        exact Apart.symm (by simpa only [Nat.one_mul] using this))
  -- The proof's block is live after the call, so no GOT slot's.
  have hpvLive : (pv.ptr, 1 * pv.cap.toNat) ∈ σ'.live :=
    (mid.swap _).mpr (.inr (by rw [hpvb]; exact List.mem_singleton_self _))
  refine ⟨hpc', hrsp, σ', pv, ⟨saved_rt _ hsaved fun _ h => h, ?inv,
    LibcWitness.LiveApart.kept mid.liveApart hk, ?so, ?own,
    ?got⟩, ⟨?fs, ⟨⟨?cap, ?ptr, hlenW, ?le⟩, BlocksLive.keep hblk hk, ?bytes⟩, ?oh,
    BlocksLive.keep mid.oblocks hk, mid.slotsLen, ?sl, hdisj⟩,
    mid.swap, ?moved, ?no, ?sdisj, hm.df.trans hdf⟩
  case got =>
    refine ⟨LibcWitness.GotSlots.frame mid.got fun l hl i hi => hs _ fun hR => ?_, mid.threads⟩
    rcases hRc _ hR with ⟨j, -, hj, he'⟩ | h
    · exact he.gotPs l hl i hi (he' ▸ inRange_add c.ps (by omega))
    · exact mid.got.2.1 _ hpvLive l hl i hi (by simpa only [Nat.one_mul] using hslot _ h)
  case no =>
    rintro p ⟨r, hr, hin⟩ hown
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨j, hj, rfl⟩ := InRange.exists hin
    rcases mid.own _ hown with h | h | h | ⟨r, hr, h⟩
    · exact hpsNO j hj h
    · have := hpsMap j hj
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this
      exact absurd this (by decide)
    · exact mid.vecNO _ ⟨_, List.mem_singleton_self _, h⟩ hown
    · exact not_inRange_of_apart (hpsOld r hr).1 nw1 (hpsOld r hr).2 hj h
  case sdisj =>
    obtain ⟨nS, -, -, -, -, aSP, -, -, -, -, aB⟩ := he.geo
    refine Disjoint.cons nS (fun r hr => ?_) hdisj
    rcases List.mem_cons.mp hr with rfl | hr
    · exact aSP
    · simp only [PsHeap.blocks, List.append_assoc, List.mem_append] at hr
      rcases hr with hr | hr
      · exact mid.stkApart r hr
      · exact (aB r (by simp only [PsHeap.blocks, List.append_assoc, List.mem_append]; exact .inr hr)).1
  case inv =>
    refine c.rt.inv_frame σ' _ _ mid.inv fun p hp => hs p fun hR => ?_
    rcases hRc p hR with ⟨j, hj1, hj2, rfl⟩ | h
    · rcases mid.own _ hp with h | h | h | ⟨r, hr, h⟩
      · exact hpsNO j (by omega) h
      · have := hpsMap j (by omega)
        rw [Option.isNone_iff_eq_none] at h
        rw [h] at this
        exact absurd this (by decide)
      · exact not_inRange_off nw1 (by omega) (by omega) (.inr (by omega)) h
      · exact not_inRange_of_apart (hpsOld r hr).1 nw1 (hpsOld r hr).2 (by omega) h
    · obtain ⟨i, hi, rfl⟩ := InRange.exists (hslot p h)
      exact mid.liveApart.1 _ hpvLive i (by simpa using hi) hp
  case so =>
    refine hsame.mono fun p h => h.elim id fun h => ?_
    rcases hRc p h with ⟨j, -, hj, rfl⟩ | h
    · exact .inr (.inr (.inl (.inl (inRange_add c.ps (by omega)))))
    · rcases mid.moved with he | hh
      · have hmem : (pv.ptr, 1 * pv.cap.toNat) ∈ c.old := by
          rw [← he, hpvb]
          exact List.mem_singleton_self _
        exact .inr (.inr (.inl (.inr (.inl ⟨_, hmem, by simp only [Nat.one_mul]; exact hslot p h⟩))))
      · obtain ⟨i, hi, rfl⟩ := InRange.exists (hslot p h)
        have := ((hh _ (by rw [hpvb]; exact List.mem_singleton_self _)).2.2 i (by simpa using hi)).1
        rcases this with h' | h' | h'
        · exact .inl h'
        · exact .inr (.inr (.inr h'))
        · exact .inr (.inr (.inl (.inr (.inl h'))))
  case own =>
    intro p hp
    rcases mid.own p hp with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (InRange.of_off h (by decide) nw1)))
    · exact .inr (.inr (.inr (.inl h)))
  case fs =>
    exact FsAt.keep mid.fs hs fun i hi => n1 (lo := 0) (hi := stateSize) (by decide +kernel)
      (Nat.zero_le _) hi (by decide)
  case cap =>
    exact WordAt.keep hhdr.1 hs fun i hi => by
      rw [addr_add]
      exact n1 (lo := 240) (hi := 248) (by decide +kernel) (by omega) (by omega) (by decide)
  case ptr =>
    exact WordAt.keep hhdr.2.1 hs fun i hi => by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, addr_add]
      exact n1 (lo := 248) (hi := 256) (by decide +kernel) (by omega) (by omega) (by decide)
  case le =>
    rw [List.length_append, length_toBytes]
    exact hroom
  case bytes =>
    refine BytesAt.append (BytesAt.keep hbytes hs fun i hi hR => ?_) hxW
    have hiC : i < pv.cap.toNat := by omega
    rcases hRc _ hR with ⟨j, -, hj, he⟩ | h
    · have hmem : (pv.ptr, 1 * pv.cap.toNat) ∈ ({ c.h with proof := pv } : PsHeap).blocks := by
        simp [PsHeap.blocks, hpvb]
      have hap : Apart pv.ptr pv.cap.toNat c.ps psSize := by
        have := Apart.symm (hdP _ hmem)
        simpa only [Nat.one_mul] using this
      refine not_inRange_of_apart hap nwB nw1 hiC ?_
      rw [he]
      exact inRange_add c.ps (by omega)
    · change (pv.ptr + BitVec.ofNat 64 i - g 22).toNat < scalarSize at h
      unfold NoWrap at nwB
      rw [hg22, BitVec.toNat_sub, toNat_add_ofNat _ i (by omega),
        toNat_add_ofNat _ c.proof.length (by omega)] at h
      omega
  case oh =>
    exact VecHdrAt.keep mid.openings hs fun i hi => by
      rw [addr_add]
      exact n1 (lo := 264) (hi := 288) (by decide +kernel) (by omega) (by omega) (by decide)
  case sl =>
    intro i hi hsl
    have hle := (mid.openings).2.2.2
    have hoc : c.h.openings.cap ≠ 0 := fun h0 => by
      rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at hle
      omega
    have hob : c.h.openings.block vecSize =
        [(c.h.openings.ptr, vecSize * c.h.openings.cap.toNat)] := by
      simp only [VecHdr.block, ite_eq_right hoc]
    have hsi := mid.slots i hi hsl
    refine BytesVecAt.keep hsi hk hs (fun j hj => ?_) (fun j hj => ?_)
    · rw [addr_add]
      exact nO (c.h.openings.ptr, vecSize * c.h.openings.cap.toNat)
        (List.mem_append_left _ (by rw [hob]; exact List.mem_singleton_self _)) _ (by
          show vecSize * i + j < vecSize * c.h.openings.cap.toNat
          rw [hVS] at hj ⊢
          omega)
    · have hle' := hsi.1.2.2.2
      have hsc : (c.h.slots[i]).cap ≠ 0 := fun h0 => by
        rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at hle'
        omega
      have hsb : (c.h.slots[i]).block 1 = [((c.h.slots[i]).ptr, 1 * (c.h.slots[i]).cap.toNat)] := by
        simp only [VecHdr.block, ite_eq_right hsc]
      exact nO ((c.h.slots[i]).ptr, 1 * (c.h.slots[i]).cap.toNat)
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem _,
          by rw [hsb]; exact List.mem_singleton_self _⟩)) _ (by show j < 1 * _; omega)
  case moved =>
    exact mid.moved.imp id fun hh b hb => let h' := hh b hb
      ⟨fun i hi => hk _ (h'.1 i hi), h'.2.1, h'.2.2⟩


omit [Host] in
/-- `Mid` reads the machine state's memory only. -/
theorem Mid.congr [Kraken.Labels] {c : Call} {σ' : RtState} {pv : VecHdr} {d d' : MachineData}
    (h : d'.dmem = d.dmem) (hm : Mid c σ' pv d) : Mid c σ' pv d' where
  inv := by rw [h]; exact hm.inv
  liveApart := by rw [h]; exact hm.liveApart
  got := by rw [h]; exact hm.got
  threads := hm.threads
  vecNO := hm.vecNO
  own := hm.own
  swap := hm.swap
  moved := hm.moved.imp id fun hh b hb => ⟨by rw [h]; exact (hh b hb).1, (hh b hb).2⟩
  fs := by rw [h]; exact hm.fs
  vec := by rw [h]; exact hm.vec
  room := hm.room
  openings := by rw [h]; exact hm.openings
  oblocks := by rw [h]; exact hm.oblocks
  slotsLen := hm.slotsLen
  slots := by rw [h]; exact hm.slots
  disj := hm.disj
  stkApart := hm.stkApart

omit [Host] in
/-- The proof's pointer and length, as an environment over the `ProverState` (region 1) loads
them. -/
theorem Mid.loads [Kraken.Labels] {c : Call} {σ' : RtState} {pv : VecHdr} {d : MachineData}
    (hm : Mid c σ' pv d) {E : Env} (hd : E.mem0 = d.dmem) (hb : E.base 1 = c.ps) :
    E.load 1 248 8 = pv.ptr ∧ E.load 1 256 8 = BitVec.ofNat 64 c.proof.length := by
  obtain ⟨⟨-, h8, h16, -⟩, -⟩ := hm.vec
  have e8 : c.ps + BitVec.ofNat 64 proofOff + 8#64 = E.base 1 + BitVec.ofNat 64 248 := by
    rw [hb, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
  have e16 : c.ps + BitVec.ofNat 64 proofOff + 16#64 = E.base 1 + BitVec.ofNat 64 256 := by
    rw [hb, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
  rw [e8, ← hd] at h8
  rw [e16, ← hd] at h16
  refine ⟨?_, load_of_wordAt h16⟩
  rw [load_of_wordAt h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **From `grown`**: the length reloaded, `slot`. -/
theorem grown_spec (hp : Placed code k) {c : Call} (he : Entry c)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At k c.m0 frameSize grown (X c) (Pg c) g st (rtRel (ProofRel c))) :
    Eventually (step1 Host.exe) (Done c) st := by
  obtain ⟨⟨σ', pv, mid, hg22⟩, hlimbs, hdf⟩ := hA.p
  have h5 : g 5 = c.ps := hA.fixed.regs .rdi
  refine At.walk hp hA wGrown (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf rfl
  have hl := mid.loads (E := grown.envAt k g st.data) rfl h5
  refine slot_spec hp he (hA.next_rel (B := slot) hm hpc (σ := [(23, .load 1 256 8)])
    (p := 4) (lim := []) (by decide +kernel) (fresh_none (by decide)) (fun q hq => ?_)
    (fun q hq => by cases hq) (fun a h => h.elim id fun h => (not_inLim_nil h).elim)
    ⟨⟨⟨σ', pv, mid.congr hd, hg22⟩, hlimbs, hm.df.trans hdf⟩, hl.2⟩)
  simp only [slot, List.mem_singleton] at hq
  subst hq
  have hl' := (mid.congr hd).loads (E := slot.envAt k (gOf [(23, .load 1 256 8)]
    (grown.envAt k g st.data)) st'.data) rfl h5
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [hl'.1]
  show pv.ptr + gOf [(23, .load 1 256 8)] (grown.envAt k g st.data) 23 =
    gOf [(23, .load 1 256 8)] (grown.envAt k g st.data) 22 + BitVec.ofInt 64 0
  rw [show gOf [(23, .load 1 256 8)] (grown.envAt k g st.data) 22 = g 22 from rfl, hg22,
    show gOf [(23, .load 1 256 8)] (grown.envAt k g st.data) 23 =
      (grown.envAt k g st.data).load 1 256 8 from rfl, hl.2, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero]

end

end ProverAsm.Transcript.X64Tier.AddScalar
