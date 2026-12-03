/-
  Rv64mcFaithful.ProofF.Transcript.Merkle.Collect

  **`merkle`'s collect** (part 5, labels 348 to 373): from `Coll` (the phase accepted, the Model's `Ok` known), for
  no path the empty header `(0, 8, 0)`; else `__rust_alloc(16 n, 8)` (the stop where the model's allocation fails,
  so without `Room` for `merkleP`), the copy loop (labels 359 to 365) writing each path's leaf pointer and length into
  the new buffer, and the header `(n, buf, n)` at the slot; to the epilogue with `MerkleC`'s `Ok` post (`RetS`).

  ## Main definitions

  * `CW`: the run's write set from `Coll` (the callees' and the allocator's `StepW` below `sp`, the slot)
  * `CopyI`: the copy loop's head (label 359)

  ## Main results

  * `cw_facts`, `Fr.keepCW`, `Tr.keepCW`, `leaf_slice`, `copy_ok`, `coll_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.Merkle.Check

namespace Rv64mc.ProofF.Transcript.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew)
open Rv64mc.GenF.Verifier.Transcript.Transcript.Merkle (Link tmpl)

variable {X : Ctx} {need : Nat}

/-- **The run's write set from `Coll`**: `StepW` of the entry's blocks below `sp` (the allocator's call, the new
buffer) and the slot's 24 bytes. -/
def CW (X : Ctx) (y : Word) : Prop :=
  StepW X.env X.live X.sp y ∨ ((X.regs .x10).toNat ≤ y.toNat ∧ y.toNat < (X.regs .x10).toNat + 24)

/-- **What `CW` misses**: it is in the entry's write set, off the saves, the static data, the transcript, its `Proof`
and the proof's blocks. -/
theorem cw_facts (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {r : Reg → Word} {M : MachineState}
    (F : Fr X r M) {y : Word} (h : CW X y) :
    X.Wr y ∧ ¬ (X.top.toNat - 0x68 ≤ y.toNat ∧ y.toNat < X.top.toNat) ∧
      (y.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ y.toNat) ∧
      ¬ ((X.regs .x11).toNat ≤ y.toNat ∧ y.toNat < (X.regs .x11).toNat + 360) ∧
      ¬ ((X.m.getMem (X.regs .x11 + 328#64)).toNat ≤ y.toNat ∧
        y.toNat < (X.m.getMem (X.regs .x11 + 328#64)).toNat + 48) ∧
      ∀ b ∈ X.bs, ¬ (b.addr ≤ y.toNat ∧ y.toNat < b.addr + b.size) := by
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hsp := O.sp_toNat
  have hroom := O.room'
  have hx2 : X.regs .x2 = X.top := F.2.1
  have hT := F.1.2.1.2.1.1
  have hbh : ∀ b ∈ X.bs, InHeapB X.env b := hT.proof.heap
  have hAst := C.ast
  have hQs := C.qs
  have hSs := C.sst
  have hSw := C.sw
  have hSa := C.sa
  have hQsa := C.qsa
  rcases h with (⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, hp⟩) | ⟨h1, h2⟩
  · refine ⟨HeapW.stack h1 (by rw [hx2]; omega), by omega, by omega, by omega, by omega, fun b hb => ?_⟩
    have := hbh b hb; unfold InHeapB at this; omega
  · exact h.elim
  · have hW : HeapW X.env X.live [] (fun _ _ _ => False) X.regs X.m y := HeapW.static h1 h2
    refine ⟨HeapW.static h1 h2, by omega, by omega, fun h => C.uT y h.1 h.2 hW, fun h => C.uQ y h.1 h.2 hW,
      fun b hb => ?_⟩
    have := hbh b hb; unfold InHeapB at this; omega
  · have hf : ∀ b ∈ X.live, ¬ b.Mem y.toNat := fun b hb hm => hp ⟨b, hb, by simp, hm⟩
    have hW : HeapW X.env X.live [] (fun _ _ _ => False) X.regs X.m y := HeapW.free h1 h2 hf
    refine ⟨HeapW.free h1 h2 hf, by omega, by omega, fun h => C.uT y h.1 h.2 hW, fun h => C.uQ y h.1 h.2 hW,
      fun b hb hm => hf b (C.bl b hb) ⟨hm.1, hm.2⟩⟩
  · refine ⟨HeapW.out (.inl ⟨h1, h2⟩), by omega, by omega, by omega, by omega, fun b hb => ?_⟩
    have := (C.bsa b hb).2; omega

/-- **The frame through `CW`.** -/
theorem Fr.keepCW (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {r r' : Reg → Word}
    {M M' : MachineState} (F : Fr X r M) (hk : FrameW (CW X) M M') (hcode : M'.code = M.code) (h2 : r' .x2 = X.sp) :
    Fr X r' M' := by
  have F' := F
  have hroom := O.room'
  obtain ⟨hP, hx2, -, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hFr, hSt, hcd⟩ := F
  have hs : ∀ o, 0x118 ≤ o → o < 0x180 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h1 h2 =>
    hk _ fun h => (cw_facts O C F' h).2.1 (by rw [O.at_toNat (by omega)]; omega)
  refine ⟨hP, hx2, h2, (hs _ (by omega) (by omega)).trans s1, (hs _ (by omega) (by omega)).trans s2,
    (hs _ (by omega) (by omega)).trans s3, (hs _ (by omega) (by omega)).trans s4,
    (hs _ (by omega) (by omega)).trans s5, (hs _ (by omega) (by omega)).trans s6,
    (hs _ (by omega) (by omega)).trans s7, (hs _ (by omega) (by omega)).trans s8,
    (hs _ (by omega) (by omega)).trans s9, (hs _ (by omega) (by omega)).trans s10,
    (hs _ (by omega) (by omega)).trans s11, (hs _ (by omega) (by omega)).trans s12,
    (hs _ (by omega) (by omega)).trans s13, fun y hy => (hk y fun h => hy (cw_facts O C F' h).1).trans (hFr y hy),
    X.env.static_frameW hSt hk fun a ha => (cw_facts O C F' ha).2.2.1, hcode.trans hcd⟩

/-- **The transcript through `CW`.** -/
theorem Tr.keepCW (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {r : Reg → Word}
    {M M' : MachineState} (F : Fr X r M) (T : Tr X M) (hk : FrameW (CW X) M M') : Tr X M' := by
  obtain ⟨hT, hq⟩ := T
  have hq' : proofAddr M (X.regs .x11) = X.m.getMem (X.regs .x11 + 328#64) := hq
  have hQ8 := C.q8
  have hpa : proofAddr M' (X.regs .x11) = proofAddr M (X.regs .x11) := hk _ fun h => by
    have := (cw_facts O C F h).2.2.2.1
    simp only [GenF.Layouts.Transcript.proof] at this
    have hAn := hT.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hAn
    rw [toNat_add_ofNat (by omega)] at this
    omega
  refine ⟨hT.keep hk (fun x h1 h2 h => ?_) (fun x h1 h2 h => ?_) fun b hb x h1 h2 h => ?_, hpa.trans hq⟩
  · simp only [GenF.Layouts.Transcript.byteSize] at h2
    exact (cw_facts O C F h).2.2.2.1 ⟨h1, h2⟩
  · rw [hq'] at h1 h2
    simp only [GenF.Layouts.Proof.byteSize] at h2
    exact (cw_facts O C F h).2.2.2.2.1 ⟨by omega, h2⟩
  · obtain ⟨hb1, hb2, hb3⟩ := hT.proof.heap b hb
    exact (cw_facts O C F h).2.2.2.2.2 b hb ⟨by omega, h2⟩

/-- **The header's stores** (labels 370 to 372): `(cap, ptr, len)` at the slot `s`. -/
abbrev hdrMem (M : MachineState) (s c ptr : Word) : MachineState :=
  ((M.setMem s c).setMem (s + 8#64) ptr).setMem (s + 16#64) c

set_option rv_sym.heap true in
/-- **The header** (labels 369 to 373): `(s1, a1, s1)` at the slot reloaded from `0x8`, to the epilogue. -/
theorem hdr_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    (C : Cx X.env X.live X.bs X.top X.regs X.m) {Q : State rvIsa → Prop} {rest : List Frame}
    (hRet : ∀ R M, RetS X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (h2 : R .x2 = X.sp) (hcd : M.code = X.m.code)
    (h8 : M.getMem (X.at_ 0x8) = X.regs .x10)
    (hK : ∀ R' : Reg → Word, R' .x2 = X.sp → RetS X R' (hdrMem M (X.regs .x10) (R .x9) (R .x11))) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 738, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hSw := C.sw
  have hS8 := C.s8
  have hSs := C.sst
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := h2
  simp only [Ctx.at_eq, BitVec.reduceAdd] at h8
  rv_introT hx2
  rv_symTH hp stop [650]
  rw [h8]
  exact hRet _ _ (hK _ rfl)

/-- **The paths' buffer is 8-aligned** where the phase has a path: it starts a proof block. -/
theorem pp_al {r : Reg → Word} {M : MachineState} (F : Fr X r M)
    (hPh : Ph X) (hn : 0 < X.n) : X.pp.toNat % 8 = 0 := by
  have hT := F.1.2.1.2.1.1
  obtain ⟨-, eb, heb, hP⟩ := hdr_facts hT hPh.2.1
  have hn' : 0 < X.phase.length := by simpa [Ctx.n, Ctx.paths] using hn
  obtain ⟨b, hb, -, -, -, hba, -, -⟩ := VecAtH.elemBlk hP hn' (by decide)
  have := (hT.proof.heap b (heb b hb)).2.2
  rw [hba] at this
  exact this

/-- The new buffer's `16 n` bytes from `Q`. -/
def BW (X : Ctx) (Q y : Word) : Prop := Q.toNat ≤ y.toNat ∧ y.toNat < Q.toNat + 16 * X.n

/-- **Path `j`'s leaf copied** into slice `j` of the buffer at `Q`: its pointer and length, the entry's. -/
def Cp (X : Ctx) (Q : Word) (M : MachineState) (j : Nat) : Prop :=
  M.getMem (Q + BitVec.ofNat 64 (16 * j)) = X.m.getMem (X.path j + 8#64) ∧
    M.getMem (Q + BitVec.ofNat 64 (16 * j) + 8#64) = X.m.getMem (X.path j + 16#64)

/-- **The copy loop's head** (label 359), `k` slices written: `s1` the count, `a1` the buffer, `s0` its end
(plus `8`), `a2` slice `k`'s length word, `a0` path `k`'s leaf length word; the memory since `M2` written only in
the buffer. -/
def CopyI (X : Ctx) (Q : Word) (M2 : MachineState) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = X.sp ∧ R .x9 = BitVec.ofNat 64 X.n ∧ R .x11 = Q ∧ R .x8 = Q + 8#64 + BitVec.ofNat 64 (16 * X.n) ∧
    R .x12 = Q + 8#64 + BitVec.ofNat 64 (16 * k) ∧ R .x10 = X.path k + 16#64 ∧ k < X.n ∧
    (∀ j, j < k → Cp X Q M j) ∧ FrameW (BW X Q) M2 M ∧ M.code = M2.code

/-- **The copy loop's exit** (label 369): every slice written. -/
def CopyO (X : Ctx) (Q : Word) (M2 : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = X.sp ∧ R .x9 = BitVec.ofNat 64 X.n ∧ R .x11 = Q ∧ (∀ j, j < X.n → Cp X Q M j) ∧
    FrameW (BW X Q) M2 M ∧ M.code = M2.code

set_option rv_sym.heap true in
/-- **The copy loop** (labels 359 to 366): every path's leaf pointer and length into the buffer, to label 369. -/
theorem copy_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    (C : Cx X.env X.live X.bs X.top X.regs X.m) (hPh : Ph X) {Q : State rvIsa → Prop} {rest : List Frame}
    {Qw : Word} {M2 : MachineState} {r2 : Reg → Word} (F2 : Fr X r2 M2)
    (hQ : X.env.alloc.bottom ≤ Qw.toNat ∧ Qw.toNat + 16 * X.n ≤ X.env.alloc.top ∧ Qw.toNat % 8 = 0)
    (hQb : ∀ b ∈ X.bs, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.addr + b.size → ¬ BW X Qw y)
    (hx : ∀ R M, CopyO X Qw M2 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 738, X.regs .x1, X.top⟩ :: rest, R, M⟩) :
    ∀ c k R M, k + c = X.n → CopyI X Qw M2 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 718, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  intro c
  induction c with
  | zero => intro k R M hk hI; exact absurd hI.2.2.2.2.2.2.1 (by omega)
  | succ c ih =>
  intro k R M hkc hI
  obtain ⟨r2', r9, r11, r8, r12, r10, hkn, hcp, hF, hcd⟩ := hI
  have hT := F2.1.2.1.2.1.1
  obtain ⟨-, hnw, hpf⟩ := path_facts hT hPh.2.1
  obtain ⟨⟨b, hb, hb1, hb2⟩, hpk, -⟩ := hpf k hkn
  have hbh := hT.proof.heap b hb
  unfold InHeapB at hbh
  have hW := O.win.after (hcd.trans F2.code)
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have e8 : (X.path k + 16#64 + 18446744073709551608#64) = X.path k + 8#64 := by
    rw [BitVec.add_assoc]; rfl
  have ep8 : (X.path k + 8#64).toNat = (X.path k).toNat + 8 := toNat_add_lt (by omega)
  have ep16 : (X.path k + 16#64).toNat = (X.path k).toNat + 16 := toNat_add_lt (by omega)
  have hl8 : M.getMem (X.path k + 8#64) = X.m.getMem (X.path k + 8#64) :=
    (hF _ (hQb b hb _ (by omega) (by omega))).trans (blk_keep O C F2 hb (by omega) (by omega))
  have hl16 : M.getMem (X.path k + 16#64) = X.m.getMem (X.path k + 16#64) :=
    (hF _ (hQb b hb _ (by omega) (by omega))).trans (blk_keep O C F2 hb (by omega) (by omega))
  have h16k : 16 * k + 16 ≤ 16 * X.n := by omega
  have eQk : (Qw + BitVec.ofNat 64 (16 * k)).toNat = Qw.toNat + 16 * k := toNat_add_lt (by omega)
  have eQ8 : (Qw + 8#64 + BitVec.ofNat 64 (16 * k)).toNat = Qw.toNat + 16 * k + 8 := by
    rw [toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega)]; omega
  have es : Qw + 8#64 + BitVec.ofNat 64 (16 * k) + 18446744073709551608#64 = Qw + BitVec.ofNat 64 (16 * k) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, eQ8, eQk]; simp; omega
  have es8 : Qw + 8#64 + BitVec.ofNat 64 (16 * k) = Qw + BitVec.ofNat 64 (16 * k) + 8#64 := by
    apply BitVec.eq_of_toNat_eq; rw [eQ8, toNat_add_lt (by omega), eQk]
  have hpk8 : (X.path k).toNat % 8 = 0 := by rw [hpk]; have := pp_al F2 hPh (by omega); omega
  have hiff : R .x12 + 16#64 = R .x8 ↔ k + 1 = X.n := by
    rw [r12, r8]
    have e1 : (Qw + 8#64 + BitVec.ofNat 64 (16 * k) + 16#64).toNat = Qw.toNat + 16 * k + 24 := by
      rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, toNat_add_lt (by omega), eQ8]
    have e2 : (Qw + 8#64 + BitVec.ofNat 64 (16 * X.n)).toNat = Qw.toNat + 16 * X.n + 8 := by
      rw [toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega)]; omega
    constructor
    · intro h; have := congrArg BitVec.toNat h; rw [e1, e2] at this; omega
    · intro h; apply BitVec.eq_of_toNat_eq; rw [e1, e2]; omega
  have hst : ∀ j, j < k + 1 → Cp X Qw ((M.setMem (R .x12 + 18446744073709551608#64)
      (M.getMem (R .x10 + 18446744073709551608#64))).setMem (R .x12) (M.getMem (R .x10))) j := by
    intro j hj
    rw [r12, r10, e8, es, es8]
    have eQj : (Qw + BitVec.ofNat 64 (16 * j)).toNat = Qw.toNat + 16 * j := toNat_add_lt (by omega)
    have eQj8 : (Qw + BitVec.ofNat 64 (16 * j) + 8#64).toNat = Qw.toNat + 16 * j + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_lt (by omega), eQj]
    have eQk8 : (Qw + BitVec.ofNat 64 (16 * k) + 8#64).toNat = Qw.toNat + 16 * k + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_lt (by omega), eQk]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · obtain ⟨c0, c1⟩ := hcp j hj
      refine ⟨?_, ?_⟩
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), c0]
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), c1]
    · refine ⟨?_, ?_⟩
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq, hl8]
      · rw [MachineState.getMem_setMem_eq, hl16]
  have hFW : FrameW (BW X Qw) M2 ((M.setMem (R .x12 + 18446744073709551608#64)
      (M.getMem (R .x10 + 18446744073709551608#64))).setMem (R .x12) (M.getMem (R .x10))) := by
    rw [r12, es]
    refine (hF.setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := r2'
  rv_introT hx2
  rv_symTH hp stop [718, 738]
  any_goals
    rw [r10]
    try rw [e8]
    exact inWindow_iff.2 (.inl ⟨by simp only [ep8, ep16]; omega, by simp only [ep8, ep16]; omega⟩)
  · have hk1 : k + 1 < X.n := by
      refine lt_of_le_of_ne (by omega) fun h => hc ?_
      exact hiff.2 h
    refine ih (k + 1) _ _ (by omega) ⟨rfl, r9, r11, r8, ?_, ?_, hk1, hst, hFW, ?_⟩
    · show R .x12 + 16#64 = _
      rw [r12]; apply BitVec.eq_of_toNat_eq
      rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, toNat_add_lt (by omega), eQ8,
        toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega)]
      omega
    · show R .x10 + 56#64 = X.path (k + 1) + 16#64
      rw [r10]; apply BitVec.eq_of_toNat_eq
      have := (hpf (k + 1) hk1).2.1
      rw [show (56#64 : Word) = BitVec.ofNat 64 56 from rfl, toNat_add_lt (by omega), ep16,
        toNat_add_lt (by omega), this]
      omega
    · simp only [MachineState.code_setMem, hcd]
  · have hk1 : k + 1 = X.n := hiff.1 hc
    refine hx _ _ ⟨rfl, r9, r11, hk1 ▸ hst, hFW, by simp only [MachineState.code_setMem, hcd]⟩
/-- **Path `k`'s leaf at the entry**: its length word, its words from its pointer, and (unless empty) its block among
the proof's. -/
theorem leaf_vec (hT : TranscriptAtH X.env X.m (X.regs .x11) X.t X.bs) (hPh : Ph X) {k : Nat} (hk : k < X.n) :
    X.m.getMem (X.path k + 16#64) = BitVec.ofNat 64 (X.P k).leaf.length ∧
      WordsAt X.m (X.m.getMem (X.path k + 8#64)) (X.P k).leaf ∧
      ((X.P k).leaf = [] ∨ ∃ b ∈ X.bs, b.addr = (X.m.getMem (X.path k + 8#64)).toNat ∧
        (X.m.getMem (X.path k + 8#64)).toNat + 8 * (X.P k).leaf.length ≤ b.addr + b.size) := by
  obtain ⟨-, -, hpf⟩ := path_facts hT hPh.2.1
  obtain ⟨-, -, pb, hpb, bl, bsib, hK, -, -, hpbe⟩ := hpf k hk
  have hkp : k < X.phase.length := by simpa [Ctx.n, Ctx.paths] using hk
  have eP : X.P k = Model.MerklePathRust.ofOpening (X.phase[k]'hkp) := by
    unfold Ctx.P Ctx.paths
    rw [List.getD_eq_getElem _ _ (by simpa using hkp), List.getElem_map]
  rw [eP]
  obtain ⟨cap, ptr, buf, ebs, -, hptr, hlen, hle, -, hnw, hbuf, hebs, hel, hbs⟩ := hK
  have e0 : X.path k + BitVec.ofNat 64 GenF.Layouts.MerklePath.leaf = X.path k := by
    simp [GenF.Layouts.MerklePath.leaf]
  rw [e0] at hptr hlen
  change X.m.getMem (X.path k + 8#64) = ptr at hptr
  change X.m.getMem (X.path k + 16#64) = _ at hlen
  rw [hptr]
  refine ⟨hlen, ⟨by simp only [GenF.Layouts.K.byteSize] at hnw; have := Nat.mul_le_mul_left 8 hle; omega,
    fun j hj => (hel j hj (by omega)).1⟩, ?_⟩
  by_cases h : (Model.MerklePathRust.ofOpening (X.phase[k]'hkp)).leaf = []
  · exact .inl h
  · refine .inr ?_
    have hl : 0 < (Model.MerklePathRust.ofOpening (X.phase[k]'hkp)).leaf.length := List.length_pos_iff.2 h
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, ha, hs⟩
    · simp only [GenF.Layouts.K.byteSize] at h0; omega
    · refine ⟨b, hpb b (hpbe ▸ List.mem_append_left _ (hbs ▸ List.mem_append_left _ (List.mem_singleton_self b))),
        ha, ?_⟩
      have := le_alignSize (GenF.Layouts.K.byteSize * cap)
      have := Nat.mul_le_mul_left 8 hle
      simp only [GenF.Layouts.K.byteSize] at *
      omega

/-- **The slot misses a new block**: it is off the free heap (`TranscSlotPre`'s `OffFree`), the block fresh. -/
theorem slot_apart (O : X.Ok need) {r : Reg → Word} {M M' : MachineState} (F : Fr X r M) {g g' : LHeap}
    {s q : Nat} (hD : AllocNew X.env g X.live X.τ s 8 q g' M') {y : Word}
    (h1 : (X.regs .x10).toNat ≤ y.toNat) (h2 : y.toNat < (X.regs .x10).toNat + 24) (h3 : q ≤ y.toNat)
    (h4 : y.toNat < q + alignSize s) : False := by
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hlo := hD.lo
  have hhi := hD.hi
  have hst := hD.stepW (sp := X.sp) (a := y) ⟨h3, by simp only [Hole.stop]; omega⟩
  have hO : OffFree X.env X.live (X.regs .x10) GenF.Layouts.ResultVecE.byteSize := F.1.2.1.2.2.2.2.2.2.1
  simp only [GenF.Layouts.ResultVecE.byteSize] at hO
  have hsl := O.room'
  have := O.win.top_le
  rcases hst with ⟨a1, a2⟩ | h | ⟨a1, a2⟩ | ⟨-, -, hp⟩
  · omega
  · exact h.elim
  · omega
  · rcases hO with h | h | ⟨b, hb, hb1, hb2⟩
    · omega
    · omega
    · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

theorem shl4 {n : Nat} (_h : n < 2 ^ 59) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The count `a5` is `|qs|` as a number. -/
theorem x15_toNat {r : Reg → Word} {M : MachineState} (F : Fr X r M) (hn : X.n = X.qs.length) (hnw : X.n < 2 ^ 59) :
    (X.regs .x15).toNat = X.n := by
  rw [F.1.2.2.2.2.1, BitVec.toNat_ofNat, ← hn]; omega

/-- `merkleD` at a phase of `n > 0` paths: the buffer's aligned size. -/
theorem merkleD_eq {n : Nat} (hn : 0 < n) : merkleD n = alignSize (16 * n) := by
  unfold merkleD allocP; rw [ite_eq_right_iff.mpr (by simp only [GenF.Layouts.SliceE.byteSize]; omega)]

/-- **The epilogue's state after a nonempty collect**: the frame and the transcript kept, the new buffer in use, and
`MerkleC`'s `Ok` post with the header `(n, buf, n)` at the slot. -/
theorem ret_some (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) (hPh : Ph X) {r : Reg → Word}
    {M : MachineState} (F : Fr X r M) (T : Tr X M)
    (hrun : (Model.TM.merkle X.root (X.regs .x13) X.qs X.w).run X.t = some (X.paths.map (·.leaf), X.t1))
    (hnq : X.n = X.qs.length) (hn0 : 0 < X.n) {h : LHeap} {M2 M3 : MachineState} {Qw : Word} {g' : LHeap}
    (hk2 : FrameW (StepW X.env X.live X.sp) M M2) (hD : AllocNew X.env h X.live X.τ (16 * X.n) 8 Qw.toNat g' M2)
    (hc2 : M2.code = M.code) (hk3 : FrameW (BW X Qw) M2 M3) (hc3 : M3.code = M2.code)
    (hcp : ∀ j, j < X.n → Cp X Qw M3 j) {R' : Reg → Word} (h2 : R' .x2 = X.sp) :
    RetS X R' (hdrMem M3 (X.regs .x10) (BitVec.ofNat 64 X.n) Qw) := by
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hT := F.1.2.1.2.1.1
  obtain ⟨-, hnw, -⟩ := path_facts hT hPh.2.1
  have hn59 : X.n < 2 ^ 59 := by omega
  have hlo := hD.lo
  have hhi := hD.hi
  have hal := le_alignSize (16 * X.n)
  have hSw := C.sw
  have hS8 := C.s8
  set s := X.regs .x10 with hs
  have hsn : (X.regs .x10).toNat = s.toNat := by rw [hs]
  have e8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_lt (by omega)
  have e16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_lt (by omega)
  have hBW : ∀ y, BW X Qw y → StepW X.env X.live X.sp y := fun y hy =>
    hD.stepW ⟨hy.1, by unfold BW at hy; simp only [Hole.stop]; omega⟩
  have hFW : FrameW (CW X) M (hdrMem M3 s (BitVec.ofNat 64 X.n) Qw) :=
    (((((hk2.mono fun _ h => .inl h).trans hk3 fun a ha => .inl (hBW a ha)).setMem (.inr ⟨le_rfl, by omega⟩)).setMem
      (.inr ⟨by omega, by omega⟩)).setMem (.inr ⟨by omega, by omega⟩))
  have hcode : (hdrMem M3 s (BitVec.ofNat 64 X.n) Qw).code = M.code := by
    simp only [MachineState.code_setMem, hc3, hc2]
  have F' := Fr.keepCW O C F hFW hcode h2
  have T' := Tr.keepCW O C F T hFW
  -- the slot's words are apart from the buffer
  have hsa : ∀ y : Word, s.toNat ≤ y.toNat → y.toNat < s.toNat + 24 → ¬ BW X Qw y := fun y h1 h2 hy =>
    slot_apart O F hD h1 h2 hy.1 (by unfold BW at hy; omega)
  have hkS : ∀ y : Word, ¬ (s.toNat ≤ y.toNat ∧ y.toNat < s.toNat + 24) →
      (hdrMem M3 s (BitVec.ofNat 64 X.n) Qw).getMem y = M3.getMem y := fun y hy => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  -- the allocator
  have hks : ∀ y : Word, s.toNat ≤ y.toNat → y.toNat < s.toNat + 24 → Auto.KeepA X.env g' y :=
    fun y h1 h2 => Runtime.FromElemOpt.keepA_of_unw hD.mem.1 (fun b hb => List.mem_cons_of_mem _ hb) (C.uS y h1 h2)
  have hA3 : AllocAt X.env.alloc M3 g' (⟨Qw.toNat, alignSize (16 * X.n)⟩ :: X.live) :=
    Auto.allocAt_frame hD.mem hk3 fun a ha => hD.keepA ⟨ha.1, by unfold BW at ha; simp only [Hole.stop]; omega⟩
  have hAf : AllocAt X.env.alloc (hdrMem M3 s (BitVec.ofNat 64 X.n) Qw) g' _ :=
    Auto.allocAt_setMem (Auto.allocAt_setMem (Auto.allocAt_setMem hA3 (hks s le_rfl (by omega)))
      (hks (s + 8#64) (by omega) (by omega))) (hks (s + 16#64) (by omega) (by omega))
  refine ⟨F', g', _, hAf, ?_, ?_⟩
  · rw [x15_toNat F hnq hn59, merkleD_eq hn0]; exact hD.postRel []
  show match (Model.TM.merkle X.root (X.regs .x13) X.qs (X.regs .x16).toNat).run X.t with
    | some (rows, t') => _ | none => _
  rw [show (X.regs .x16).toNat = X.w from rfl, hrun]
  have hlen : (X.paths.map (·.leaf)).length = X.n := by simp [Ctx.n]
  refine ⟨[⟨Qw.toNat, alignSize (16 * X.n)⟩], List.Perm.refl _, fun b hb => (List.mem_singleton.1 hb) ▸ hD.fresh,
    ⟨X.n, Qw, [⟨Qw.toNat, alignSize (16 * X.n)⟩], List.replicate X.n [], ?_, ?_, ?_, hlen.le, by omega,
      by simp only [GenF.Layouts.SliceE.byteSize]; omega, .inr ⟨by simp only [GenF.Layouts.SliceE.byteSize]; omega,
      _, rfl, rfl, rfl⟩, by simp [hlen], fun k hk _ => ⟨?_, by simp⟩, by simp⟩, T'.1, T'.2.trans rfl⟩
  · show (hdrMem M3 s (BitVec.ofNat 64 X.n) Qw).getMem (s + BitVec.ofNat 64 0) = _
    rw [show s + BitVec.ofNat 64 0 = s by simp, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · show (hdrMem M3 s (BitVec.ofNat 64 X.n) Qw).getMem (s + 8#64) = _
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · show (hdrMem M3 s (BitVec.ofNat 64 X.n) Qw).getMem (s + 16#64) = _
    rw [MachineState.getMem_setMem_eq, hlen]
  -- slice `k`
  rw [hlen] at hk
  have eQk : (Qw + BitVec.ofNat 64 (16 * k)).toNat = Qw.toNat + 16 * k := toNat_add_lt (by omega)
  have eQk8 : (Qw + BitVec.ofNat 64 (16 * k) + 8#64).toNat = Qw.toNat + 16 * k + 8 := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_lt (by omega), eQk]
  obtain ⟨c0, c1⟩ := hcp k hk
  have hrk : (X.paths.map (·.leaf))[k]'(by omega) = (X.P k).leaf := by
    unfold Ctx.P; rw [List.getElem_map, List.getD_eq_getElem]
  obtain ⟨hl, hws, hb⟩ := leaf_vec hT hPh hk
  have g0 : (hdrMem M3 s (BitVec.ofNat 64 X.n) Qw).getMem (Qw + BitVec.ofNat 64 (16 * k) +
      BitVec.ofNat 64 GenF.Layouts.SliceE.ptr) = X.m.getMem (X.path k + 8#64) := by
    rw [show Qw + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 GenF.Layouts.SliceE.ptr = Qw + BitVec.ofNat 64 (16 * k)
      by simp [GenF.Layouts.SliceE.ptr]]
    rw [hkS _ fun h => hsa _ h.1 h.2 ⟨by omega, by omega⟩, c0]
  rw [hrk]
  refine ⟨?_, ?_, ?_⟩
  · show (hdrMem M3 s (BitVec.ofNat 64 X.n) Qw).getMem (Qw + BitVec.ofNat 64 (16 * k) + 8#64) = _
    rw [hkS _ fun h => hsa _ h.1 h.2 ⟨by omega, by omega⟩, c1, hl]
  · rw [g0]
    rcases hb with he | ⟨b, hb, hba, hbe⟩
    · rw [he]; exact ⟨by have := (X.m.getMem (X.path k + 8#64)).isLt; simp; omega, fun j hj => by simp at hj⟩
    · exact hws.keep fun y hy => blk_keep O C F' hb (by unfold InRange at hy; omega)
        (by unfold InRange at hy; omega)
  · rw [g0]; exact hb

/-- **The epilogue's state after an empty collect**: the frame and the transcript kept, no block new, and
`MerkleC`'s `Ok` post with the header `(0, v8, 0)` at the slot. -/
theorem ret_none (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {r : Reg → Word}
    {M : MachineState} (F : Fr X r M) (T : Tr X M) (H : Hp X M)
    (hrun : (Model.TM.merkle X.root (X.regs .x13) X.qs X.w).run X.t = some (X.paths.map (·.leaf), X.t1))
    (hn0 : X.n = 0) {R' : Reg → Word} (h2 : R' .x2 = X.sp) (v8 : Word) :
    RetS X R' (hdrMem M (X.regs .x10) 0#64 v8) := by
  have hw := O.win.winFacts
  unfold WinFacts at hw
  obtain ⟨h, hA, hhi⟩ := H
  have hSw := C.sw
  have hS8 := C.s8
  set s := X.regs .x10 with hs
  have hsn : (X.regs .x10).toNat = s.toNat := by rw [hs]
  have e8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_lt (by omega)
  have e16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_lt (by omega)
  have hFW : FrameW (CW X) M (hdrMem M s 0#64 v8) :=
    (((FrameW.refl _ M).setMem (.inr ⟨le_rfl, by omega⟩)).setMem (.inr ⟨by omega, by omega⟩)).setMem
      (.inr ⟨by omega, by omega⟩)
  have hcode : (hdrMem M s 0#64 v8).code = M.code := by simp only [MachineState.code_setMem]
  have F' := Fr.keepCW O C F hFW hcode h2
  have T' := Tr.keepCW O C F T hFW
  have hks : ∀ y : Word, s.toNat ≤ y.toNat → y.toNat < s.toNat + 24 → Auto.KeepA X.env h y :=
    fun y h1 h2 => Runtime.FromElemOpt.keepA_of_unw hA.1 (fun b hb => hb) (C.uS y h1 h2)
  have hAf : AllocAt X.env.alloc (hdrMem M s 0#64 v8) h X.live :=
    Auto.allocAt_setMem (Auto.allocAt_setMem (Auto.allocAt_setMem hA (hks s le_rfl (by omega)))
      (hks (s + 8#64) (by omega) (by omega))) (hks (s + 16#64) (by omega) (by omega))
  refine ⟨F', h, X.live, hAf, ⟨fun b hb _ => hb, fun b hb hbl => absurd hb hbl⟩, ?_⟩
  show match (Model.TM.merkle X.root (X.regs .x13) X.qs (X.regs .x16).toNat).run X.t with
    | some (rows, t') => _ | none => _
  rw [show (X.regs .x16).toNat = X.w from rfl, hrun]
  have hnil : X.paths.map (·.leaf) = [] := by
    have : X.paths.length = 0 := hn0
    simp [List.length_eq_zero_iff.1 this]
  rw [hnil]
  refine ⟨[], List.Perm.refl _, fun b hb => by simp at hb,
    ⟨0, v8, [], [], ?_, ?_, ?_, le_rfl, by omega, by have := v8.isLt; omega, .inl ⟨rfl, rfl⟩, rfl,
      fun k hk => by simp at hk, rfl⟩, T'.1, T'.2.trans rfl⟩
  · show (hdrMem M s 0#64 v8).getMem (s + BitVec.ofNat 64 0) = _
    rw [show s + BitVec.ofNat 64 0 = s by simp, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · show (hdrMem M s 0#64 v8).getMem (s + 8#64) = _
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · show (hdrMem M s 0#64 v8).getMem (s + 16#64) = _
    rw [MachineState.getMem_setMem_eq]; rfl

/-- **The phase accepted** where the Model succeeds. -/
theorem ph_of_run {v : List (List Word) × Model.TState}
    (h : (Model.TM.merkle X.root (X.regs .x13) X.qs X.w).run X.t = some v) : Ph X := by
  unfold Ph Ctx.height Ctx.paths Ctx.phase
  simp only [StateT.run, Model.TM.merkle] at h
  split at h
  · simp at h
  rename_i height hlog
  split at h
  · simp at h
  rename_i phase hph
  rw [hlog, hph]
  split_ifs at h with h1 h2
  · exact ⟨rfl, rfl, h1, h2⟩
  
/-- **`MerkleC`'s stop at a part**: `a0 = 2` without `Room` for `merkleP`. -/
abbrev Stop (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ ¬ Room X.env.alloc X.τ (merkleP X.w (X.regs .x15).toNat) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

set_option rv_sym.heap true in
/-- **Part 5** (labels 348 to 373): from `Coll`, the empty header, or the buffer's allocation (the stop where it
fails), the copy loop and the header, to the epilogue. -/
theorem coll_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) {needA : Nat} (hra : Alloc.Hyps.RustAllocSpecT X.env p L.rustAlloc.idx needA)
    (hnA : 0x180 + needA ≤ need) {Q : State rvIsa → Prop} {rest : List Frame} (hstop : Stop X p Q)
    (hRet : ∀ R M, RetS X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hC : Coll X R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨F, H, T, h8, r18, r15, hnq, hrun⟩ := hC
  have C := Ctx.cx O F H
  obtain ⟨h, hA, hhi⟩ := id H
  have hW := O.win.after F.code
  have hroom := O.room'
  have hroomA : X.env.stackLimit.toNat + needA ≤ X.sp.toNat := by
    have := O.room; rw [O.sp_toNat]; omega
  have hal := O.align
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  have hs := hra.site O.alloc (g := h) (lv := X.live) hhi
  have hA' := AllocAtS.intro hA
  rv_introT hx2
  have hT := F.1.2.1.2.1.1
  have hPh := ph_of_run hrun
  obtain ⟨-, hnw, -⟩ := path_facts hT hPh.2.1
  have hn59 : X.n < 2 ^ 59 := by omega
  have h8' := h8
  simp only [Ctx.at_eq, BitVec.reduceAdd] at h8'
  have e8 : (X.at_ 0x8).toNat = X.top.toNat - 0x180 + 8 := O.at_toNat (by omega)
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hsp : (X.top + 18446744073709551232#64).toNat = X.top.toNat - 0x180 :=
    Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  rv_introT hx2
  rv_symTH hp stop [718, 738] with [hL] using [hs]
  -- no path: the empty header
  · have hn0 : X.n = 0 := by
      rw [r15] at hc
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat] at this
      simp at this; omega
    refine hdr_ok hp O C hRet ?_ F.code h8 ?_
    · rfl
    · intro R' h2
      exact ret_none O C F T H hrun hn0 h2 8#64
  · exact F.static
  · rw [r15, shl4 hn59, BitVec.toNat_ofNat]
    simp only [BitVec.toNat_ofNat]
    omega
  · rintro fr st r' m' ⟨h2, hn⟩ hacc
    refine hstop fr st r' m' ⟨h2, fun hr => ?_⟩ hacc
    have hn' : galloc h (R .x15 <<< 4).toNat 8 = none := hn
    rw [r15, shl4 hn59, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn'
    refine galloc_none_not_room hA.1 hhi (by decide) hn' ?_
    have hn0 : 0 < X.n := by
      rcases Nat.eq_zero_or_pos X.n with h0 | h0
      · exact absurd (by rw [r15, h0]) hc
      · exact h0
    have key : alignSize (16 * X.n) ≤ merkleP X.w X.n := by
      unfold merkleP
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      unfold allocP
      split_ifs with hz
      · simp only [GenF.Layouts.SliceE.byteSize] at hz; omega
      · rfl
    rw [x15_toNat F hnq hn59] at hr
    unfold Room at hr ⊢
    omega
  -- the buffer: the copy loop, then the header
  · have hn0 : 0 < X.n := by
      rcases Nat.eq_zero_or_pos X.n with h0 | h0
      · exact absurd (by rw [r15, h0]) hc
      · exact h0
    obtain ⟨g', hD⟩ := hret1_16
    have hsz : (R .x15 <<< 4).toNat = 16 * X.n := by
      rw [r15, shl4 hn59, BitVec.toNat_ofNat]; omega
    have hD' : AllocNew X.env h X.live X.τ (16 * X.n) 8 (r1 .x10).toNat g' m1 := by rw [← hsz]; exact hD
    have hlo := hD'.lo
    have hhi' := hD'.hi
    have hal8 := hD'.al8
    have hle := le_alignSize (16 * X.n)
    have hk1 : FrameW (CW X) M m1 := fun a ha => hret1_14 a fun h => ha (.inl h)
    have F2 := Fr.keepCW O C F hk1 hret1_17 hret1_1
    have hQb : ∀ b ∈ X.bs, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.addr + b.size → ¬ BW X (r1 .x10) y :=
      fun b hb y h1 h2 hy => by
        have hst := hD'.stepW (sp := X.sp) (a := y) ⟨hy.1, by unfold BW at hy; simp only [Hole.stop]; omega⟩
        have hbh := hT.proof.heap b hb
        unfold InHeapB at hbh
        rcases hst with ⟨a1, a2⟩ | h | ⟨a1, a2⟩ | ⟨-, -, hp⟩
        · omega
        · exact h.elim
        · omega
        · exact hp ⟨b, C.bl b hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
    refine copy_ok hp O C hPh F2 ⟨hlo, by omega, hal8⟩ hQb ?_ X.n 0 _ _ (by omega)
      ⟨?_, ?_, rfl, ?_, ?_, ?_, hn0, fun j hj => absurd hj (by omega), FrameW.refl _ _, rfl⟩
    · rintro R3 M3 ⟨h2, r9, r11, hcp, hk3, hc3⟩
      refine hdr_ok hp O C hRet h2 (hc3.trans (hret1_17.trans F.code)) ?_ fun R' h2' => ?_
      · rw [← h8]
        refine (hk3 _ fun hy => ?_).trans (hret1_14 _ fun hy => ?_)
        · unfold BW at hy; omega
        · rcases hy with ⟨a1, a2⟩ | h | ⟨a1, a2⟩ | ⟨a1, a2, -⟩
          · rw [hsp] at a2; omega
          · exact h.elim
          · omega
          · omega
      · rw [r9, r11]
        exact ret_some O C hPh F T hrun hnq hn0 hret1_14 hD' hret1_17 hk3 hc3 hcp h2'
    · rfl
    · exact r15
    · show r1 .x10 + 8#64 + R .x15 <<< 4 = _
      rw [r15, shl4 hn59]
    · show r1 .x10 + 8#64 = _
      simp
    · show R .x18 + 16#64 = _
      rw [r18]; simp [Ctx.path]
end Rv64mc.ProofF.Transcript.Merkle
