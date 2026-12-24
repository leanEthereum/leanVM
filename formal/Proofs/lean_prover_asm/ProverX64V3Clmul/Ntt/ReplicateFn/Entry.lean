module

public import ProverX64V3Clmul.Ntt.ReplicateFn.Basic
public import ProverX64V3Clmul.Ntt.ReplicateFn.Exec
public import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import ProverX64V3Clmul.Mle.EqTabSer.Proof
public import ProverAsm.Commit.X64.Absorb.Div
public import NativeRustcX64.KeccakF.Bytes

/-!
# `replicate`'s entry, to `IN_TASK`'s test (x86-64)

The entry's walk (`wEntry`, region 0 the frame: `176` bytes below the entry's RSP and the return address):
the six pushes, `msg_len` (RCX) at `fb + 56`, `msg_len = 0` to a division by zero (a stop, infeasible: the
message has a row and a word), then `replicas = len / msg_len` by a 64- or a 32-bit `div`. After it
(`wDiv64`, `wDiv32`) the closure's captures in the frame (`FrameAt`), the chunks in RBX, the replicas in
R15, and `__tls_get_addr` on `IN_TASK`'s `tls_index`, which returns the dispatcher's block of thread-local
storage (`AtTask`, directive 52). The runtime goes to the call's `σ1` (`RInv.rtPost`), with the same live
blocks.
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Ntt.SourceReplicate (code entry_at)
open ProverX64V3Clmul.Pool (slice)
open ProverX64V3Clmul.Ntt.Replicate (Capture CaptureAt chunk)
open ProverX64V3Clmul.Calib (stackBelow_toNat)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of Mapped.sub)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverAsm.Commit.X64.Absorb (shr_or_eq_zero div64_apply div32_apply trunc32_apply low32_ne ofNat_ne
  shr_apply_toNat)

@[expose] public section

/-- `replicate`'s label in the pinned prover. -/
def fnLabel : Label := "_RNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6source9replicate"

/-- The registers the entry pushes, at `fb + 128 + 8 j`. -/
def savedAt : Nat → Reg64
  | 0 => .rbx | 1 => .r12 | 2 => .r13 | 3 => .r14 | 4 => .r15 | _ => .rbp

/-- **The frame after the entry**: the closure's captures at `env` (`CaptureAt`) and the pushed registers. -/
structure FrameAt (X : RX) (d : DataMem) : Prop where
  cap : CaptureAt d X.env X.cap
  saves : ∀ j < 6, KeccakF.WordAt d (X.fb + BitVec.ofNat 64 (128 + 8 * j)) (reg X.m0 (savedAt j))

/-- The frame's bytes `FrameAt` reads: `fb + 23`, and `fb + 48` to the return address. -/
def FrameBytes (X : RX) (q : BitVec 64) : Prop :=
  InRange (X.fb + BitVec.ofNat 64 16) 8 q ∨ InRange (X.fb + BitVec.ofNat 64 48) 128 q

section
variable [Host]

/-- **At `IN_TASK`'s test** (directive 52), after `__tls_get_addr`: RSP the frame's `fb + 8`, RAX the
dispatcher's block of thread-local storage, R15 the replicas, RBX the chunks; the run's invariant with the
runtime at `σ1`, which has the entry's live blocks; the frame; `IN_TASK` clear. -/
structure AtTask (k : Nat) (rt : Runtime) (X : RX) (σ1 : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 52)
  rsp : rspOf st.data = X.fb + 8#64
  df : st.data.df = false
  rax : reg st.data .rax = X.sc.tbs 0
  r15 : reg st.data .r15 = BitVec.ofNat 64 X.R
  rbx : reg st.data .rbx = BitVec.ofNat 64 X.cap.chunks
  inv : RInv rt X σ1 X.sc.lines st.data.dmem
  live : σ1.live = X.σ.live
  frame : FrameAt X st.data.dmem
  inTask : WordAt st.data.dmem X.it 1 0
  pool : ∀ q, 2 ≤ X.T ∧ PoolMem X.pool X.wp X.T X.m0.dmem q → st.data.dmem.get? q = X.m0.dmem.get? q
  win : ∀ q, InRange X.w X.winB q → st.data.dmem.get? q = X.m0.dmem.get? q

end

end

/-! ## Arithmetic -/

public section

/-- `⌈msg_len / 2^14⌉`, as the entry computes it. -/
theorem chunks_apply {L : Nat} (hL : L < 2 ^ 64) :
    BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 14))
        (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.apply .ult .W64 (BinOp.apply .and .W32 (BitVec.ofNat 64 L) (BitVec.ofNat 64 16383))
          (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) =
      BitVec.ofNat 64 ((L + chunk - 1) / chunk) := by
  have hshr : (BinOp.apply .shr .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 14)).toNat = L / 16384 := by
    rw [shr_apply_toNat _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL, Nat.shiftRight_eq_div_pow]
  have hm : L % 2 ^ 32 % 2 ^ 14 = L % 16384 := Nat.mod_mod_of_dvd L (by decide : 2 ^ 14 ∣ 2 ^ 32)
  have hand : BinOp.apply .and .W32 (BitVec.ofNat 64 L) (BitVec.ofNat 64 16383) = BitVec.ofNat 64 (L % 16384) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits]
    rw [Nat.mod_eq_of_lt hL, show 16383 % 2 ^ 64 % 2 ^ 32 = 2 ^ 14 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hm]
  rw [hand, ProverX64V3Clmul.Trace.ult_apply (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    (by decide)]
  generalize hA : BinOp.apply .shr .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 14) = A at hshr
  have hdl : L / 16384 < 2 ^ 50 := by omega
  have hc := Nat.div_add_mod L 16384
  have hml : L % 16384 < 16384 := Nat.mod_lt _ (by decide)
  apply BitVec.eq_of_toNat_eq
  by_cases h0 : L % 16384 < 1
  · simp only [h0, decide_true, ite_true, BinOp.apply, ext_W64, low_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [hshr]
    unfold chunk
    omega
  · simp only [h0, decide_false, Bool.false_eq_true, ite_false, BinOp.apply, ext_W64, low_W64, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    rw [hshr]
    unfold chunk
    omega

end

/-! ## The entry -/

public section

variable [Host] {k : Nat} {rt : Runtime} {X : RX}

section
variable [Kraken.Labels]

omit [Host] in
/-- The frame's geometry: `176 ≤ S`, the frame's base `176` below RSP, mapped, not wrapping. -/
theorem RX.Pre.geo (h : X.Pre rt) (hS : 176 ≤ X.S) :
    X.fb.toNat = (rspOf X.m0).toNat - 176 ∧ 176 ≤ (rspOf X.m0).toNat ∧ (rspOf X.m0).toNat + 8 ≤ 2 ^ 64 ∧
      Mapped X.m0.dmem X.fb 184 ∧ NoWrap X.fb 184 := by
  have hst := h.stackOk
  have h1 : 176 ≤ (rspOf X.m0).toNat := by have := hst.1; omega
  have hfb : X.fb.toNat = (rspOf X.m0).toNat - 176 := toNat_sub_of h1
  have hsb : (rspOf X.m0 - BitVec.ofNat 64 X.S).toNat = (rspOf X.m0).toNat - X.S := toNat_sub_of hst.1
  have hS1 := hst.1
  refine ⟨hfb, h1, hst.2.1, Mapped.sub hst.2.2 (by rw [hfb, hsb]; omega) (by rw [hfb, hsb]; omega)
    (by rw [hsb]; have := hst.2.1; omega), by unfold NoWrap; rw [hfb]; have := hst.2.1; omega⟩

omit [Host] in
/-- A byte of the frame below the return address is on the stack. -/
theorem RX.Pre.fb_scratch (h : X.Pre rt) (hS : 176 ≤ X.S) {q : BitVec 64} (hq : InRange X.fb 176 q) :
    scratch X.m0 X.S q := by
  obtain ⟨hfb, h1, h2, -, hnw⟩ := h.geo hS
  have hst := h.stackOk
  have hsb : (rspOf X.m0 - BitVec.ofNat 64 X.S).toNat = (rspOf X.m0).toNat - X.S := toNat_sub_of hst.1
  have hS1 := hst.1
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnw; omega)] at hq
  unfold scratch
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb]; omega), hsb]
  omega

omit [Host] in
/-- A byte of the frame, the return address included, is on the stack's `scratchRet`. -/
theorem RX.Pre.fb_scratchRet (h : X.Pre rt) (hS : 176 ≤ X.S) {q : BitVec 64} (hq : InRange X.fb 184 q) :
    scratchRet X.m0 X.S q := by
  obtain ⟨hfb, h1, h2, -, hnw⟩ := h.geo hS
  have hst := h.stackOk
  have hsb : (rspOf X.m0 - BitVec.ofNat 64 X.S).toNat = (rspOf X.m0).toNat - X.S := toNat_sub_of hst.1
  have hS1 := hst.1
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnw; omega)] at hq
  unfold scratchRet
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb]; omega), hsb]
  omega

omit [Host] in
/-- A byte of the stack's return address is none the run may change. -/
theorem RX.Pre.notChg (h : X.Pre rt) {q : BitVec 64} (hr : scratchRet X.m0 X.S q) (hns : ¬ scratch X.m0 X.S q) :
    ¬ X.Chg q := by
  have hst := h.stackOk
  rintro (((hs | rfl | hw | ⟨-, hpm⟩) | ho | hu | hl))
  · exact hns hs
  · exact (h.region_byte RX.Pre.it_mem (by simp [InRange])).1 hr
  · exact (h.region_byte RX.Pre.win_mem hw).1 hr
  · exact (h.reads (.inl hpm)).1 hr
  · exact h.rtPre.2.2.2.1 _ hr ho
  · have := RX.Pre.mapped_at hst.2.2 hr
    rw [Option.isNone_iff_eq_none] at hu; rw [hu] at this; cases this
  · obtain ⟨s, hs, hqs⟩ := RX.Pre.lines_sc hl
    exact h.sc_stack hs hqs hr

omit [Host] in
/-- The return address's bytes are on the stack's `scratchRet`, not its `scratch`. -/
theorem RX.Pre.ret_byte (h : X.Pre rt) {j : Nat} (hj : j < 8) :
    scratchRet X.m0 X.S (rspOf X.m0 + BitVec.ofNat 64 j) ∧ ¬ scratch X.m0 X.S (rspOf X.m0 + BitVec.ofNat 64 j) := by
  have hst := h.stackOk
  have he := ProverX64V3Clmul.Calib.frame_add (m0 := X.m0) X.S j
  rw [← he]
  refine ⟨inRange_add_lt (by omega), fun hs ↦ ?_⟩
  unfold scratch InRange stackBelow at hs
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at hs
  have := hst.2.1
  rw [Nat.mod_eq_of_lt (by have := hst.1; omega)] at hs
  omega

omit [Host] in
/-- A callee's stack below the frame is the entry's stack. -/
theorem RX.Pre.callee_scratch (h : X.Pre rt) {Sr : Nat} (hSr : Sr + 176 ≤ X.S) {m : MachineData}
    (hrsp : rspOf m = X.fb) {q : BitVec 64} (hq : scratchRet m Sr q) : scratch X.m0 X.S q := by
  obtain ⟨hfb, h1, h2, -, -⟩ := h.geo (by omega)
  have hS1 := h.stackOk.1
  have hsb : (rspOf X.m0 - BitVec.ofNat 64 X.S).toNat = (rspOf X.m0).toNat - X.S := toNat_sub_of hS1
  have hmb : (rspOf m - BitVec.ofNat 64 Sr).toNat = (rspOf X.m0).toNat - 176 - Sr := by
    rw [toNat_sub_of (by rw [hrsp, hfb]; omega), hrsp, hfb]
  unfold scratchRet at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hmb]; omega), hmb] at hq
  unfold scratch
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb]; omega), hsb]
  omega

omit [Host] in
/-- A callee's stack below the frame: the runtime's precondition from the run's invariant. -/
theorem RInv.rtPre (h : X.Pre rt) {σc : RtState} {lc : Nat → BitVec 64 × Nat} {m : MachineData}
    (hi : RInv rt X σc lc m.dmem) {Sr : Nat} (hSr : Sr + 176 ≤ X.S) (hrsp : rspOf m = X.fb) :
    RtPre rt Sr σc m := by
  obtain ⟨hfb, h1, h2, hmap, hnw⟩ := h.geo (by omega)
  have hst := h.stackOk
  have hsb : (rspOf X.m0 - BitVec.ofNat 64 X.S).toNat = (rspOf X.m0).toNat - X.S := toNat_sub_of hst.1
  have hS1 := hst.1
  have hmb : (rspOf m - BitVec.ofNat 64 Sr).toNat = (rspOf X.m0).toNat - 176 - Sr := by
    rw [toNat_sub_of (by rw [hrsp, hfb]; omega), hrsp, hfb]
  refine ⟨⟨by rw [hrsp, hfb]; omega, by rw [hrsp, hfb]; omega, ?_⟩, hi.rtAt.1, hi.rtAt.2.1, fun p hp ho ↦ ?_,
    hi.rtAt.2.2, fun l hl j hj hs ↦ ?_⟩
  · refine Mapped.of_kept (Mapped.sub hst.2.2 (by rw [hmb, hsb]; omega) (by rw [hmb, hsb]; omega)
      (by rw [hsb]; omega)) hi.kept
  · have hs := h.callee_scratch hSr hrsp hp
    obtain ⟨-, hown, -, hsc⟩ := h.wr_byte (.inl hs)
    rcases hi.own p ho with ho | hu | hl
    · exact hown ho
    · have := (h.wr_byte (.inl hs)).1
      rw [Option.isNone_iff_eq_none] at hu; rw [hu] at this; cases this
    · obtain ⟨s, hs', hqs⟩ := RX.Pre.lines_sc hl
      exact hsc s hs' hqs
  · exact h.rtPre.2.2.2.2.2 l hl j hj (Trace.scratchRet_of_scratch (h.callee_scratch hSr hrsp hs))

omit [Host] in
/-- **Across a runtime call that gives the runtime nothing** (`__tls_get_addr`'s `RtPost` with no `G`) whose
stack is the entry's, the live blocks the same. -/
theorem RInv.rtPost (h : X.Pre rt) {σc σ1 : RtState} {lc : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (hi : RInv rt X σc lc m.dmem) {Sr : Nat} (hp : RtPost rt Sr σc σ1 (fun _ ↦ False) m m')
    (hlive : σ1.live = σc.live) (hsc : ∀ q, scratch m Sr q → scratch X.m0 X.S q) :
    RInv rt X σ1 lc m'.dmem := by
  obtain ⟨hsv, hinv, hla, hso, hown, hgot⟩ := hp
  have hcell : ∀ i < X.T, ∀ q, InRange (scratchCell (X.sc.tbs i) X.sc.off) scratchCellBytes q →
      (m.dmem.get? q).isSome → ¬ (σc.own q ∨ scratch m Sr q ∨ False ∨ (m.dmem.get? q).isNone) := by
    intro i hi' q hq hmq hc
    rcases hc with ho | hs | hf | hu
    · exact ((hi.tls i hi').2.2.2 q hq).1 ho
    · exact h.sc_stack (RX.Pre.cell_mem hi') hq (Trace.scratchRet_of_scratch (hsc q hs))
    · exact hf
    · rw [Option.isNone_iff_eq_none] at hu; rw [hu] at hmq; cases hmq
  have hcm : ∀ i < X.T, ∀ q, InRange (scratchCell (X.sc.tbs i) X.sc.off) scratchCellBytes q →
      (m.dmem.get? q).isSome := fun i hi' q hq ↦ RX.Pre.mapped_at (hi.tls i hi').1.2.2.2.2.2.2.2.2.1 hq
  refine ⟨fun q hq ↦ hsv.2 q (hi.kept q hq), fun q hq ↦ ?_, ⟨hinv, hla, hgot⟩,
    fun b hb hnb ↦ by rw [hlive]; exact hi.live b hb hnb, fun q hq ↦ ?_, fun i hi' ↦ ?_,
    hi.newLines, fun b hb ↦ by rw [hlive] at hb; exact hi.newLive b hb, ?_⟩
  · rw [hso q fun hc ↦ ?_]
    · exact hi.same q hq
    rcases hc with ho | hs | hf | hu
    · rcases hi.own q ho with ho | hu | hl
      · exact hq (.inr (.inl ho))
      · exact hq (.inr (.inr (.inl hu)))
      · exact hq (.inr (.inr (.inr hl)))
    · exact hq (.inl (.inl (hsc q hs)))
    · exact hf
    · refine hq (.inr (.inr (.inl ?_)))
      rw [Option.isNone_iff_eq_none] at hu ⊢
      by_contra hne
      have := hi.kept q (Option.isSome_iff_ne_none.mpr hne)
      rw [hu] at this; cases this
  · rcases hown q hq with ho | hu | hf
    · exact hi.own q ho
    · refine .inr (.inl ?_)
      rw [Option.isNone_iff_eq_none] at hu ⊢
      by_contra hne
      have := hi.kept q (Option.isSome_iff_ne_none.mpr hne)
      rw [hu] at this; cases this
    · exact hf.elim
  · obtain ⟨hsa, hl, hdj, hno⟩ := hi.tls i hi'
    refine ⟨hsa.of_sameOutside hsv.2 hso fun j hj hmj ↦ hcell i hi' _ (ProverX64V3Clmul.Runtime.inRange_add
      (by decide) hj) hmj, fun hpos ↦ by rw [hlive]; exact hl hpos, hdj, fun q hq ↦ ⟨fun ho ↦ ?_, (hno q hq).2⟩⟩
    rcases hown q ho with ho | hu | hf
    · exact (hno q hq).1 ho
    · have := hcm i hi' q hq
      rw [Option.isNone_iff_eq_none] at hu; rw [hu] at this; cases this
    · exact hf
  · intro b hb hc
    rw [hlive] at hb
    exact hi.newIn b hb hc

/-! ### The walks -/

/-- The entry's environment: the frame, the `div`'s quotient (the replicas) and remainder `0`, the return
address after `__tls_get_addr`'s call. -/
def entryEnv (k : Nat) (X : RX) : Env :=
  Env.ofMachine X.m0 [(X.fb, 184)] (fun i ↦ if i = 0 then BitVec.ofNat 64 X.R else 0)
    (Host.addrOf (k + 52)).toBitVec

omit [Host] in
theorem RX.Pre.values (h : X.Pre rt) :
    reg X.m0 .rcx = BitVec.ofNat 64 X.L ∧ reg X.m0 .rsi = BitVec.ofNat 64 (X.held * X.numNtts) ∧
      0 < X.L ∧ X.L < 2 ^ 64 ∧ X.held * X.numNtts < 2 ^ 64 ∧ X.held * X.numNtts / X.L = X.R ∧
      X.held * X.numNtts % X.L = 0 := by
  have h1 := h.rcx
  have h2 := h.rsi
  have hn := h.nPos
  have hm := h.mPos
  obtain ⟨c, hc⟩ := h.dvd
  refine ⟨by show _ = BitVec.ofNat 64 (X.msgRows * X.numNtts); rw [← h1, BitVec.ofNat_toNat, BitVec.setWidth_eq],
    by rw [← h2, BitVec.ofNat_toNat, BitVec.setWidth_eq],
    Nat.mul_pos hm hn, by rw [RX.L, ← h1]; exact (reg X.m0 .rcx).isLt, by rw [← h2]; exact (reg X.m0 .rsi).isLt,
    ?_, ?_⟩
  · unfold RX.L RX.R
    rw [Nat.mul_div_mul_right _ _ hn]
  · unfold RX.L
    rw [hc, Nat.mul_assoc, Nat.mul_comm c, ← Nat.mul_assoc, Nat.mul_mod_right]

omit [Host] [Kraken.Labels] in
/-- A byte at offset `b` of the frame is in its run at offset `a` of `n` bytes. -/
theorem inRange_fb {F : BitVec 64} {a b n : Nat} (hab : a ≤ b) (hlt : b < a + n) : InRange (F + BitVec.ofNat 64 a) n (F + BitVec.ofNat 64 b) := by
  unfold InRange
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := F.isLt
  omega

omit [Host] [Kraken.Labels] in
theorem fb_add (F : BitVec 64) (a b : Nat) : F + BitVec.ofNat 64 a + BitVec.ofNat 64 b = F + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Host] [Kraken.Labels] in
/-- `n` bytes at offset `o` of the frame, kept where memory agrees on them. -/
theorem bytesAt_fb {F : BitVec 64} {d d' : DataMem} {o : Nat} {bs : List UInt8}
    (hag : ∀ i < bs.length, d'.get? (F + BitVec.ofNat 64 (o + i)) = d.get? (F + BitVec.ofNat 64 (o + i)))
    (h : BytesAt d (F + BitVec.ofNat 64 o) bs) : BytesAt d' (F + BitVec.ofNat 64 o) bs := fun i hi ↦ by
  have := h i hi
  rw [fb_add] at this ⊢
  rw [hag i hi]
  exact this

omit [Host] [Kraken.Labels] in
/-- **`FrameAt` reads only the frame's bytes** `FrameBytes`. -/
theorem FrameAt.of_agree {d d' : DataMem} (hf : FrameAt X d)
    (hag : ∀ q, FrameBytes X q → d'.get? q = d.get? q) : FrameAt X d' := by
  have hb : ∀ {o : Nat} {bs : List UInt8}, (16 ≤ o ∧ o + bs.length ≤ 24 ∨ 48 ≤ o ∧ o + bs.length ≤ 176) →
      BytesAt d (X.fb + BitVec.ofNat 64 o) bs → BytesAt d' (X.fb + BitVec.ofNat 64 o) bs :=
    fun {o bs} ho ↦ bytesAt_fb fun i hi ↦ hag _ (by
      rcases ho with ho | ho
      · exact .inl (inRange_fb (by omega) (by omega))
      · exact .inr (inRange_fb (by omega) (by omega)))
  have hw : ∀ {o : Nat} {v : BitVec 64}, 48 ≤ o → o + 8 ≤ 176 →
      KeccakF.WordAt d (X.fb + BitVec.ofNat 64 o) v → KeccakF.WordAt d' (X.fb + BitVec.ofNat 64 o) v :=
    fun ho1 ho2 h ↦ hb (.inr ⟨ho1, by simp; omega⟩) h
  have hw' : ∀ {a : BitVec 64} {o : Nat} {v : BitVec 64}, a = X.fb + BitVec.ofNat 64 o → 48 ≤ o → o + 8 ≤ 176 →
      KeccakF.WordAt d a v → KeccakF.WordAt d' a v := fun he ho1 ho2 h ↦ by
    subst he; exact hw ho1 ho2 h
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, rest⟩ := hf.cap
  have h23 : d'.get? (X.fb + BitVec.ofNat 64 23) = d.get? (X.fb + BitVec.ofNat 64 23) :=
    hag _ (.inl (inRange_fb (by omega) (by omega)))
  refine ⟨⟨hw' rfl (by decide) (by decide) c0, hw' rfl (by decide) (by decide) c1,
    hw' (fb_add _ 88 8) (by decide) (by decide) c2, hw' (fb_add _ 88 16) (by decide) (by decide) c3,
    hw' (fb_add _ 88 24) (by decide) (by decide) c4, hw' (fb_add _ 88 32) (by decide) (by decide) c5,
    hw' rfl (by decide) (by decide) c6, by show d'.get? (X.fb + BitVec.ofNat 64 23) = _; rw [h23]; exact c7,
    hw' rfl (by decide) (by decide) c8, hw' rfl (by decide) (by decide) c9, hw' rfl (by decide) (by decide) c10,
    rest⟩,
    fun j hj ↦ hw (by omega) (by omega) (hf.saves j hj)⟩

end

/-- The test `RDX = 0`. -/
theorem rdxZ_eval {env : Env} : rdxZ.eval env = decide (env.regs .rdx = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.regs .rdx) (env.regs .rdx)) (BitVec.ofNat 64 0) = _
  rw [ProverAsm.Commit.X64.Absorb.and_self_apply, ProverAsm.Commit.X64.Absorb.eq_apply]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_decide]
  constructor
  · intro h; exact BitVec.eq_of_toNat_eq h
  · intro h; rw [h]; rfl

/-- **At `__tls_get_addr`'s call** after either `div`, to `IN_TASK`'s test. -/
theorem tls_leaf (h : X.Pre rt) {St : Nat} (htls : TlsGetAddrSpec rt St (X.sc.tbs 0))
    (hplt : PltJmp "__tls_get_addr") (hSt : St + 176 ≤ X.S) {S : SState} {q : Sym}
    (hS : S ∈ [wDiv64.S0, wDiv32.S0]) (hq64 : wroteAt 0 64 8 q S.mem = true) (hr15 : S.reg .r15 = some q)
    (hqe : q.eval (entryEnv k X) = BitVec.ofNat 64 X.R) {st : MachineState}
    (hm : Match (entryEnv k X) S st.data) (hpc : st.pc = Kraken.label! "__tls_get_addr@PLT")
    (hret : retOf st.data = Host.addrOf (k + 52)) {Q : MachineState → Prop}
    (cont : ∀ σ1 st, AtTask k rt X σ1 st → Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) Q st := by
  have hS176 : 176 ≤ X.S := by omega
  have hS1 := h.stackOk.1
  obtain ⟨hfb, h1, h2, hFmap, hFnw⟩ := h.geo hS176
  obtain ⟨hrcx, hrsi, hL0, hL64, hN64, hdiv, hmod⟩ := h.values
  have hwf : (entryEnv k X).WFRo :=
    (Env.wf_of (env := entryEnv k X) ⟨⟨hFmap, hFnw⟩, trivial⟩ (List.pairwise_singleton _ _)).toWFRo
  obtain ⟨w48, w88, w96, w104, w112, w120, w23, w56, w72, w80, w128, w136, w144, w152, w160, w168, hwr⟩ :=
    tlsWrites S hS
  obtain ⟨hsp, hdi, hbx, hkp⟩ := tlsFacts.2.2.2.2 S hS
  have hk : Kept X.m0.dmem st.data.dmem := hm.kept_ro hwf
  have hb0 : (entryEnv k X).regions[0]? = some (X.fb, 184) := rfl
  unfold NoWrap at hFnw
  have hsame : SameOutside X.m0.dmem st.data.dmem (InRange X.fb 176) := fun a ha ↦ hm.get?_mem0_ro hwf (by
    rintro ⟨w, hw, b, sz, hb', h1', h2'⟩
    obtain ⟨hr, hn⟩ := hwr w hw
    rw [hr, hb0] at hb'
    cases hb'
    exact ha ((ProverX64V3Clmul.Runtime.inRange_iff (by omega)).mpr ⟨by omega, by omega⟩))
  have hinv : RInv rt X X.σ X.sc.lines st.data.dmem :=
    RInv.writes h (RInv.start h) hk fun a ha ↦ hsame a fun hin ↦ ha (.inl (h.fb_scratch hS176 hin))
  have hrsp : rspOf st.data = X.fb := by
    show st.data.regs.get64 .rsp = _
    rw [hm.regs _ _ hsp]
    exact Trace.add_ofInt_zero _
  have hrdi : reg st.data .rdi = addrOf inTaskTlsIndexLabel := hm.regs _ _ hdi
  have hw8 : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 184 → wroteAt 0 o 8 v S.mem = true →
      KeccakF.WordAt st.data.dmem (X.fb + BitVec.ofNat 64 o) (v.eval (entryEnv k X)) :=
    fun ho hw ↦ hm.bytesAt_write hb0 ho (wroteAt_get hw)
  have hnwo : ∀ {o n : Nat}, 0 < n → o + n ≤ 184 → NoWrap (X.fb + BitVec.ofNat 64 o) n := fun hn ho ↦ by
    unfold NoWrap
    rw [toNat_add (by omega)]
    omega
  have hR : X.R < 2 ^ 64 := by rw [← hdiv]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hN64
  -- The message's address and `in_place`, by RDX.
  have hmsgE : msgS.eval (entryEnv k X) = X.msgA := by
    show (if rdxZ.eval (entryEnv k X) = true then reg X.m0 .rdi else reg X.m0 .rdx) = _
    rw [rdxZ_eval]
    show (if decide (reg X.m0 .rdx = 0) = true then reg X.m0 .rdi else reg X.m0 .rdx) =
      (if reg X.m0 .rdx = 0 then reg X.m0 .rdi else reg X.m0 .rdx)
    by_cases hz : reg X.m0 .rdx = 0 <;> simp [hz]
  have hipE : Sym.byteOf (ipS.eval (entryEnv k X)) 0 = if X.inPlace then 1 else 0 := by
    show Sym.byteOf (if rdxZ.eval (entryEnv k X) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) 0 = _
    rw [rdxZ_eval]
    show Sym.byteOf (if decide (reg X.m0 .rdx = 0) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) 0 =
      (if decide (reg X.m0 .rdx = 0) = true then 1 else 0)
    by_cases hz : decide (reg X.m0 .rdx = 0) = true
    · rw [ite_eq_left hz, ite_eq_left hz]; rfl
    · rw [ite_eq_right hz, ite_eq_right hz]; rfl
  have hw8' : ∀ {o : Nat} {v : Sym} {x : BitVec 64}, o + 8 ≤ 184 → wroteAt 0 o 8 v S.mem = true →
      v.eval (entryEnv k X) = x → KeccakF.WordAt st.data.dmem (X.fb + BitVec.ofNat 64 o) x :=
    fun ho hw he ↦ he ▸ hw8 ho hw
  have hfr : FrameAt X st.data.dmem := by
    have e23 := hm.bytesAt_write hb0 (o := 23) (n := 1) (by decide) (wroteAt_get w23)
    have c7 : st.data.dmem.get? (X.fb + BitVec.ofNat 64 23) = some (if X.inPlace then 1 else 0) := by
      have := e23 0 (by simp)
      rw [BitVec.add_zero] at this
      rw [this]
      simp only [List.getElem_map, List.getElem_range]
      rw [hipE]
    have c0 : KeccakF.WordAt st.data.dmem X.env X.cap.cl :=
      hw8' (o := 48) (v := .ptr 0 88) (by decide) w48 rfl
    have c1 : KeccakF.WordAt st.data.dmem X.cap.cl X.cap.pR :=
      hw8' (o := 88) (v := .ptr 0 64) (by decide) w88 rfl
    have c2 : KeccakF.WordAt st.data.dmem (X.cap.cl + 8#64) X.cap.pI := by
      rw [show X.cap.cl + 8#64 = X.fb + BitVec.ofNat 64 96 from fb_add _ 88 8]
      exact hw8' (o := 96) (v := .ptr 0 23) (by decide) w96 rfl
    have c3 : KeccakF.WordAt st.data.dmem (X.cap.cl + 16#64) X.cap.pL := by
      rw [show X.cap.cl + 16#64 = X.fb + BitVec.ofNat 64 104 from fb_add _ 88 16]
      exact hw8' (o := 104) (v := .ptr 0 56) (by decide) w104 rfl
    have c4 : KeccakF.WordAt st.data.dmem (X.cap.cl + 24#64) X.cap.pD := by
      rw [show X.cap.cl + 24#64 = X.fb + BitVec.ofNat 64 112 from fb_add _ 88 24]
      exact hw8' (o := 112) (v := .ptr 0 72) (by decide) w112 rfl
    have c5 : KeccakF.WordAt st.data.dmem (X.cap.cl + 32#64) X.cap.pM := by
      rw [show X.cap.cl + 32#64 = X.fb + BitVec.ofNat 64 120 from fb_add _ 88 32]
      exact hw8' (o := 120) (v := .ptr 0 80) (by decide) w120 rfl
    have c6 : KeccakF.WordAt st.data.dmem X.cap.pR (BitVec.ofNat 64 X.cap.replicas) :=
      hw8' (o := 64) (v := q) (by decide) hq64 hqe
    have c8 : KeccakF.WordAt st.data.dmem X.cap.pL (BitVec.ofNat 64 X.cap.msgLen) :=
      hw8' (o := 56) (v := .reg .rcx) (by decide) w56 hrcx
    have c9 : KeccakF.WordAt st.data.dmem X.cap.pD X.cap.dst :=
      hw8' (o := 72) (v := .reg .rdi) (by decide) w72 rfl
    have c10 : KeccakF.WordAt st.data.dmem X.cap.pM X.cap.msg :=
      hw8' (o := 80) (v := msgS) (by decide) w80 hmsgE
    refine ⟨⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, hR, hL64, hnwo (by decide) (by decide),
      hnwo (by decide) (by decide), hnwo (by decide) (by decide), hnwo (by decide) (by decide),
      hnwo (by decide) (by decide), hnwo (by decide) (by decide), hnwo (by decide) (by decide)⟩, fun j hj ↦ ?_⟩
    interval_cases j
    · exact hw8' (o := 128) (v := .reg .rbx) (by decide) w128 rfl
    · exact hw8' (o := 136) (v := .reg .r12) (by decide) w136 rfl
    · exact hw8' (o := 144) (v := .reg .r13) (by decide) w144 rfl
    · exact hw8' (o := 152) (v := .reg .r14) (by decide) w152 rfl
    · exact hw8' (o := 160) (v := .reg .r15) (by decide) w160 rfl
    · exact hw8' (o := 168) (v := .reg .rbp) (by decide) w168 rfl
  -- The frame's bytes, not the runtime's, mapped, above the callee's stack.
  have hfrB : ∀ a, FrameBytes X a → InRange X.fb 176 a := fun a ha ↦ by
    have e16 : (X.fb + BitVec.ofNat 64 16).toNat = X.fb.toNat + 16 := toNat_add (by omega)
    have e48 : (X.fb + BitVec.ofNat 64 48).toNat = X.fb.toNat + 48 := toNat_add (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    rcases ha with ha | ha
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e16] at ha; omega
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e48] at ha; omega
  have hnsc : ∀ a, InRange X.fb 176 a → ¬ scratch st.data St a := fun a ha hs ↦ by
    have hsb : (rspOf st.data - BitVec.ofNat 64 St).toNat = X.fb.toNat - St := by
      rw [hrsp]; exact toNat_sub_of (by omega)
    unfold scratch at hs
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb]; omega), hsb] at hs
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at ha
    omega
  -- `__tls_get_addr` on `IN_TASK`'s `tls_index`.
  refine Eventually.bind (Spec.apply (TlsGetAddrSpec.plt htls hplt X.σ) hpc
    ⟨hinv.rtPre h hSt hrsp, by rw [hrdi]; exact NativeRustcX64.Mapped.of_kept h.tlsMapped hk,
      by rw [hrdi]; exact (h.regions.1 _ RX.Pre.tls_mem).1.1, hm.df.trans h.df⟩) ?_
  rintro st2 ⟨hpc2, hrsp2, ⟨σ1, hpost, hlive, hrax, -⟩, hdf2⟩
  have hso := hpost.2.2.2.1
  have hkp2 : ∀ a, (st.data.dmem.get? a).isSome → ¬ X.σ.own a → ¬ scratch st.data St a →
      st2.data.dmem.get? a = st.data.dmem.get? a := fun a hma ho hs ↦ hso a fun hc ↦ by
    rcases hc with hc | hc | hc | hc
    · exact ho hc
    · exact hs hc
    · exact hc
    · rw [Option.isNone_iff_eq_none] at hc; rw [hc] at hma; cases hma
  -- A mapped byte off the stack and not the runtime's: the entry's after the call.
  have hoff2 : ∀ a, (X.m0.dmem.get? a).isSome → ¬ scratchRet X.m0 X.S a → ¬ X.σ.own a →
      st2.data.dmem.get? a = X.m0.dmem.get? a := fun a hma hsr ho ↦ by
    have hnf : ¬ InRange X.fb 176 a := fun hin ↦ hsr (Trace.scratchRet_of_scratch (h.fb_scratch hS176 hin))
    rw [hkp2 a (by rw [hsame a hnf]; exact hma) ho
      fun hs ↦ hsr (Trace.scratchRet_of_scratch (h.callee_scratch hSt hrsp (Trace.scratchRet_of_scratch hs))),
      hsame a hnf]
  have hitIn : InRange X.it 1 X.it := by simp [InRange]
  have hit2 : WordAt st2.data.dmem X.it 1 0 := h.inTask.of_agree fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero]
    obtain ⟨hsr, ho, -⟩ := h.region_byte RX.Pre.it_mem hitIn
    have hma := h.inTask.1 0 (by decide)
    rw [BitVec.add_zero] at hma
    exact hoff2 _ hma hsr ho
  have htls0 : WordAt st.data.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 := h.tlsWord.of_agree fun i hi ↦ by
    have hin : InRange (addrOf inTaskTlsIndexLabel) 16 (addrOf inTaskTlsIndexLabel + 8#64 + BitVec.ofNat 64 i) := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, fb_add]
      exact inRange_add_lt (by omega)
    obtain ⟨hsr, -, -⟩ := h.region_byte RX.Pre.tls_mem hin
    exact hsame _ fun hin' ↦ hsr (Trace.scratchRet_of_scratch (h.fb_scratch hS176 hin'))
  have hrax2 : reg st2.data .rax = X.sc.tbs 0 := by
    rw [hrax, hrdi, htls0.2, BitVec.add_zero]
  have hr15 : reg st2.data .r15 = BitVec.ofNat 64 X.R :=
    (hpost.1.1 .r15 rfl).trans ((hm.regs _ _ hr15).trans hqe)
  have hrbx : reg st2.data .rbx = BitVec.ofNat 64 X.cap.chunks := by
    refine (hpost.1.1 .rbx rfl).trans ?_
    rw [hm.regs _ _ hbx]
    change BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (reg X.m0 .rcx)
      (BitVec.ofNat 64 14)) (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.apply .ult .W64 (BinOp.apply .and .W32 (reg X.m0 .rcx) (BitVec.ofNat 64 16383))
        (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    rw [hrcx]
    exact chunks_apply hL64
  have hfr2 : FrameAt X st2.data.dmem := hfr.of_agree fun a ha ↦ by
    have hin := hfrB a ha
    obtain ⟨hma, ho, -, -⟩ := h.wr_byte (.inl (h.fb_scratch hS176 hin))
    exact hkp2 a (hk a hma) ho (hnsc a hin)
  exact cont σ1 st2
    { pc := hpc2.trans hret
      rsp := by rw [hrsp2, hrsp]
      df := hdf2
      rax := hrax2
      r15 := hr15
      rbx := hrbx
      inv := hinv.rtPost h hpost hlive fun a ha ↦ h.callee_scratch hSt hrsp (Trace.scratchRet_of_scratch ha)
      live := hlive
      frame := hfr2
      inTask := hit2
      pool := fun q ⟨_, hpm⟩ ↦ hoff2 q (h.poolAt.2.2.2.2.2.2.2.2.2.2.2.1 q hpm) (h.reads (.inl hpm)).1
        (h.reads (.inl hpm)).2.1
      win := fun q hq ↦ hoff2 q (RX.Pre.mapped_at h.winMapped hq) (h.region_byte RX.Pre.win_mem hq).1
        (h.region_byte RX.Pre.win_mem hq).2.1 }

/-- **The entry**, to `IN_TASK`'s test: the frame, `replicas = len / msg_len`, the closure's captures,
`__tls_get_addr`. -/
theorem entry (hp : Placed code k) (h : X.Pre rt) {St : Nat} (htls : TlsGetAddrSpec rt St (X.sc.tbs 0))
    (hplt : PltJmp "__tls_get_addr") (hSt : St + 176 ≤ X.S) {Q : MachineState → Prop}
    (cont : ∀ σ1 st, AtTask k rt X σ1 st → Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) Q ⟨X.m0, Kraken.label! fnLabel⟩ := by
  rw [show Kraken.label! fnLabel = Host.addrOf (k + 0) from hp.label entry_at]
  have hS176 : 176 ≤ X.S := by omega
  obtain ⟨hfb, h1, h2, hFmap, hFnw⟩ := h.geo hS176
  obtain ⟨hrcx, hrsi, hL0, hL64, hN64, hdiv, hmod⟩ := h.values
  have hwf : (entryEnv k X).WFRo :=
    (Env.wf_of (env := entryEnv k X) ⟨⟨hFmap, hFnw⟩, trivial⟩ (List.pairwise_singleton _ _)).toWFRo
  have hm0 : Match (entryEnv k X) entryS X.m0 := match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show reg X.m0 .rsp = X.fb + BitVec.ofInt 64 176
      rw [show BitVec.ofInt 64 176 = BitVec.ofNat 64 176 from rfl]
      unfold RX.fb
      rw [BitVec.sub_add_cancel]
      rfl, trivial⟩ trivial trivial trivial
  have hdivAt : ∀ {i : Nat} {dd : Directive}, slice code i 1 = [dd] → i ≤ 239 →
      [dd].IsInfixAt Host.prog (k + i) := fun {i dd} he hi ↦ by
    have := hp.1.slice' i 1 (by have := codeLen; omega)
    rwa [he] at this
  have hrcxE : (entryEnv k X).regs .rcx = BitVec.ofNat 64 X.L := hrcx
  have hrsiE : (entryEnv k X).regs .rsi = BitVec.ofNat 64 (X.held * X.numNtts) := hrsi
  have hR : X.R < 2 ^ 64 := by rw [← hdiv]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hN64
  obtain ⟨hax2, hdx2, hcx2, hax1, hdx1, hcx1⟩ := entryFacts
  refine walk_then hp wEntry hwf (by simp [AllOf, Stop.RetOk]) rfl hm0
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- `msg_len = 0`: it is not.
    obtain ⟨hc1, -⟩ := hc
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((entryEnv k X).regs .rcx) ((entryEnv k X).regs .rcx))
      (BitVec.ofNat 64 0) = true at hc1
    rw [hrcxE, ProverAsm.Commit.X64.Absorb.and_self_apply, ProverX64V3Clmul.Trace.eq_apply hL64 (by decide)] at hc1
    have := of_decide_eq_true hc1
    omega
  · -- Both below `2^32`: a 32-bit `div`.
    obtain ⟨hc1, -, -⟩ := hc
    change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 ((entryEnv k X).regs .rsi)
      ((entryEnv k X).regs .rcx)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true at hc1
    rw [hrsiE, hrcxE, shr_or_eq_zero hN64 hL64] at hc1
    obtain ⟨hN32, hL32⟩ := of_decide_eq_true hc1
    obtain ⟨hq, hrm⟩ := div32_apply _ _ hN32 hL32
    obtain ⟨d1, pc1⟩ := st1
    simp only at hpc1
    subst hpc1
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rcx) (i := 0) (j := 1)
      (hdivAt divs.2.1 (by decide)) hm1 (by rw [hm1.regs _ _ hdx1]; rfl)
      (by rw [hm1.regs _ _ hcx1]; show low .W32 ((entryEnv k X).regs .rcx) ≠ 0; rw [hrcxE]; exact low32_ne hL32 hL0)
      (by rw [hm1.regs _ _ hax1, hm1.regs _ _ hcx1]
          show (entryEnv k X).vars 0 = udivW .W32 (UnOp.apply .trunc .W32 ((entryEnv k X).regs .rsi))
            ((entryEnv k X).regs .rcx)
          rw [hrsiE, hrcxE, hq, hdiv]; rfl)
      (by rw [hm1.regs _ _ hax1, hm1.regs _ _ hcx1]
          show (entryEnv k X).vars 1 = umodW .W32 (UnOp.apply .trunc .W32 ((entryEnv k X).regs .rsi))
            ((entryEnv k X).regs .rcx)
          rw [hrsiE, hrcxE, hrm, hmod]; rfl)) fun st2 ⟨hpc2, hm2⟩ ↦ ?_
    refine walk_then hp wDiv32 hwf ⟨rfl, trivial⟩ (by rw [hpc2]) hm2
      ⟨fun st3 ⟨hm3, _, hpc3, hret3⟩ ↦ tls_leaf h htls hplt hSt (S := wDiv32.S0) (by simp) tlsQ.2
        tlsFacts.2.2.2.1 ?_ hm3 hpc3 hret3 cont, trivial⟩
    show UnOp.apply .trunc .W32 ((entryEnv k X).vars 0) = _
    rw [show (entryEnv k X).vars 0 = BitVec.ofNat 64 X.R from rfl,
      trunc32_apply (by rw [← hdiv]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hN32)]
  · -- A 64-bit `div`.
    obtain ⟨-, -⟩ := hc
    obtain ⟨hq, hrm⟩ := div64_apply _ _ hN64 hL64
    obtain ⟨d1, pc1⟩ := st1
    simp only at hpc1
    subst hpc1
    refine Eventually.bind (step_div (Or.inr rfl) (r := .rcx) (i := 0) (j := 1)
      (hdivAt divs.1 (by decide)) hm1 (by rw [hm1.regs _ _ hdx2]; rfl)
      (by rw [hm1.regs _ _ hcx2]; show low .W64 ((entryEnv k X).regs .rcx) ≠ 0; rw [hrcxE]; exact ofNat_ne hL64 hL0)
      (by rw [hm1.regs _ _ hax2, hm1.regs _ _ hcx2]
          show (entryEnv k X).vars 0 = udivW .W64 ((entryEnv k X).regs .rsi) ((entryEnv k X).regs .rcx)
          rw [hrsiE, hrcxE, hq, hdiv]; rfl)
      (by rw [hm1.regs _ _ hax2, hm1.regs _ _ hcx2]
          show (entryEnv k X).vars 1 = umodW .W64 ((entryEnv k X).regs .rsi) ((entryEnv k X).regs .rcx)
          rw [hrsiE, hrcxE, hrm, hmod]; rfl)) fun st2 ⟨hpc2, hm2⟩ ↦ ?_
    exact walk_then hp wDiv64 hwf ⟨rfl, trivial⟩ (by rw [hpc2]) hm2
      ⟨fun st3 ⟨hm3, _, hpc3, hret3⟩ ↦ tls_leaf h htls hplt hSt (S := wDiv64.S0) (by simp) tlsQ.1
        tlsFacts.2.2.1 rfl hm3 hpc3 hret3 cont, trivial⟩

end

end ProverX64V3Clmul.Ntt.ReplicateFn
