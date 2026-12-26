module

public import ProverX64V3Clmul.Mle.EvalPar.High
public meta import ProverX64V3Clmul.Mle.EvalPar.Exec

/-!
# `mle_eval_par`'s slots (x86-64)

From `high`'s fill (`AtSlots`, directive 83): `num_threads()` `T` from `TOPOLOGY`, the closure's
words in the frame, `Layout::array::<Slot>(T)` (a stop on overflow), `posix_memalign(F + 120, 128,
128 T)` (a stop on failure), then the tags of the `T` slots cleared, four at a time (`zero4_loop`)
and one at a time (`zero1_loop`), to directive 193 (`AtTls`).

`Mid.step`: `Mid` across a callee from the frame's base whose effect is a `Frame` that writes its
stack and the frame's locals, gives the runtime nothing and keeps the live blocks.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Prover ProverX64V3Clmul.Runtime
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.MleEvalPar ProverX64V3Clmul.Field.MultilinearMleEvalPar
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Area Born Gf mleDisp)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.KeccakGkr (Frame scratch_iff)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of eq_add_of_inRange)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

@[expose] public section

/-- The frame's words at the slots' end, `(address, value)`: `low_vars` (twice), the slots' address
(twice), `T` (twice), `128 T`, `high`'s and `low`'s `Vec`s, the result, and the closure's captures:
`&high`, `&low`, the table, its length, `&low_vars`. -/
def tlsWords (m0 : MachineData) (pt : List E) (p hi sl : BitVec 64) (T tl : Nat) :
    List (BitVec 64 × Nat) :=
  [(fb m0 + BitVec.ofNat 64 16, lvOf pt), (fb m0 + BitVec.ofNat 64 72, lvOf pt),
    (fb m0 + BitVec.ofNat 64 32, sl.toNat), (fb m0 + BitVec.ofNat 64 128, sl.toNat),
    (fb m0 + BitVec.ofNat 64 40, T), (fb m0 + BitVec.ofNat 64 64, T),
    (fb m0 + BitVec.ofNat 64 96, 128 * T),
    (fb m0 + BitVec.ofNat 64 104, hOf pt), (fb m0 + BitVec.ofNat 64 112, hi.toNat),
    (fb m0 + BitVec.ofNat 64 120, hOf pt), (fb m0 + BitVec.ofNat 64 152, (reg m0 .rdi).toNat),
    (fb m0 + BitVec.ofNat 64 160, w8Of pt), (fb m0 + BitVec.ofNat 64 168, p.toNat),
    (fb m0 + BitVec.ofNat 64 176, w8Of pt),
    (fb m0 + BitVec.ofNat 64 200, (fb m0 + BitVec.ofNat 64 216).toNat),
    (fb m0 + BitVec.ofNat 64 208, (fb m0 + BitVec.ofNat 64 15).toNat),
    (fb m0 + BitVec.ofNat 64 216, (fb m0 + BitVec.ofNat 64 104).toNat),
    (fb m0 + BitVec.ofNat 64 224, (fb m0 + BitVec.ofNat 64 160).toNat),
    (fb m0 + BitVec.ofNat 64 232, (reg m0 .rsi).toNat), (fb m0 + BitVec.ofNat 64 240, tl),
    (fb m0 + BitVec.ofNat 64 248, (fb m0 + BitVec.ofNat 64 72).toNat)]

/-- **At `IN_TASK`'s `tls_index`** (directive 193): RSP `F`, the table's length in R12, the slots in
R13, `CLOSED` (`2^63`) in RBP; the run's state, the frame's words (`tlsWords`), `low`, `high` and the
slots blocks of the run, the slots' tags clear; no block newly live but those three and the
scratches' lines. -/
structure AtTls [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (m0 : MachineData) (σc : RtState)
    (linesc : Nat → BitVec 64 × Nat) (pt : List E) (tl : Nat) (p hi sl : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 193)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  r12 : reg st.data .r12 = reg m0 .rdx
  r13 : reg st.data .r13 = sl
  rbp : reg st.data .rbp = BitVec.ofNat 64 (2 ^ 63)
  T57 : X.T < 2 ^ 57
  mid : Mid rt S σ X lines m0 σc linesc st.data
  words : ∀ w ∈ tlsWords m0 pt p hi sl X.T tl, WordAt st.data.dmem w.1 8 w.2
  low : Blk σ X lines m0 σc linesc p (192 * w8Of pt)
  lowVal : ∀ threads, weightsAt st.data.dmem p (w8Of pt) =
    ProverAsm.Mle.packedEq threads (pt.take (lvOf pt))
  high : Blk σ X lines m0 σc linesc hi (24 * hOf pt)
  highVal : ∀ x < hOf pt,
    EAt st.data.dmem (hi + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight (pt.drop (lvOf pt)) x)
  slots : Blk σ X lines m0 σc linesc sl (128 * X.T)
  slAl : sl.toNat % 128 = 0
  tags : ∀ w < X.T, WordAt st.data.dmem (sl + BitVec.ofNat 64 (128 * w)) 8 0
  slLow : ∀ x, InRange p (192 * w8Of pt) x → ¬ InRange sl (128 * X.T) x
  slHigh : ∀ x, InRange hi (24 * hOf pt) x → ¬ InRange sl (128 * X.T) x
  lowHigh : ∀ x, InRange p (192 * w8Of pt) x → ¬ InRange hi (24 * hOf pt) x
  fresh : NewLiveIn σ σc X.T lines linesc [(p, 192 * w8Of pt), (hi, 24 * hOf pt), (sl, 128 * X.T)]

end

/-! ## Values -/

public section

/-- `Layout::array::<Slot>(T)` does not overflow: `T < 2^57`. -/
theorem ovf_lt {b1 b2 : Bool}
    (h : CmpOp.apply .eq .W8 (BinOp.apply .or .W8
      (BinOp.apply .merge .W8 (BitVec.ofNat 64 9223372036854775680) (if b1 then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 (BitVec.ofNat 64 144115188075855871) (if b2 then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) = true) : b2 = false := by
  revert h
  cases b1 <;> cases b2 <;> decide +kernel

/-- `x & (2^57 - 4)` is `x` rounded down to a multiple of `4`, for `x < 2^57`. -/
theorem and_mask4 {x : Nat} (hx : x < 2 ^ 57) : (144115188075855868 &&& x) = 4 * (x / 4) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show 144115188075855868 = (2 ^ 55 - 1) <<< 2 by decide,
    show 4 * (x / 4) = (x >>> 2) <<< 2 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; ring,
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases h2 : 2 ≤ i
  · by_cases h57 : i < 57
    · simp [h2, show i - 2 < 55 by omega, show 2 + (i - 2) = i by omega]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h2, show ¬ i - 2 < 55 by omega, show 2 + (i - 2) = i by omega, this]
  · simp [show ¬ i ≥ 2 by omega]

theorem byte0 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) (hv : v < 256) : WordAt d a 1 v :=
  wordAt_of_digits (by simpa using hv) fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    exact h.byte (by decide)

end

/-! ## A callee that gives the runtime nothing -/

public section

variable [Host] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData}

/-- **`Mid` across a callee** from the frame's base, with `T ≤ S - 304` bytes of stack: its effect a
`Frame` that writes its stack and the frame's first `256` bytes, gives nothing, keeps the live
blocks, takes each new block from the runtime's memory or from unmapped memory, and leaves the hole alone. -/
theorem Mid.step {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Mid rt S σ X lines m0 σc linesc m) (hb0 : Base rt S Sc σ X lines m0)
    (hrsp : rspOf m = fb m0) {T : Nat} (hT : T + 304 ≤ S) {σc' : RtState} {Wc : BitVec 64 → Prop}
    {m' : MachineData} (hf : Frame rt σc σc' Wc (fun _ ↦ False) m m') (hhk : HoleKept m m')
    (hW : ∀ q, Wc q → scratch m T q ∨ InRange (fb m0) 256 q)
    (hsub : ∀ b ∈ σc.live, b ∈ σc'.live)
    (hnew : ∀ b ∈ σc'.live, b ∈ σc.live ∨ ∀ q, InRange b.1 b.2 q → σc.own q ∨ (m.dmem.get? q).isNone) :
    Mid rt S σ X lines m0 σc' linesc m' := by
  have hWst : ∀ q, Wc q → scratchRet m0 S q := fun q hq ↦ by
    rcases hW q hq with hs | hs
    · exact (hb0.callee_scratchRet hrsp hT (FillTab.scratchRet_of_scratch hs)).1
    · exact hb0.fb_scratch (by unfold InRange at hs ⊢; omega)
  have hag : ∀ q, X.Shared linesc m.dmem q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦
    KeccakGkr.Frame.get_eq hf (h.disp.own q hq).1 (fun hw ↦ (h.stack hb0 (hWst q hw)).2.2.1 hq)
      (fun h ↦ h) (h.disp.mapped q hq)
  exact h.compose hb0 hrsp hT hf hhk (fun q hq ↦ (hW q hq).imp_right .inl) (fun _ h ↦ h.elim)
    (fun b hb _ _ ↦ hsub b hb) (fun i hi q hq ↦ .inr (.inr ⟨i, hi, hq⟩))
    (h.disp.of_frame hf hag (fun _ h ↦ False.elim h) (fun _ _ _ _ h ↦ h)
      (fun i hi hpos ↦ hsub _ ((h.disp.tls i hi).2.1 hpos)) hnew)
    fun hT' ↦ h.disp.since_frame hT' hf (fun _ h ↦ h.elim) hag

omit [Host] in
variable [Kraken.Labels] in
/-- `RtPost` with `G` the bytes `out`, and `NoGift`: a `Frame` writing the stack and `out`, giving
nothing. -/
theorem frame_of_noGift {T : Nat} {σc σc' : RtState} {G : BitVec 64 → Prop} {m m' : MachineData}
    (hp : RtPost rt T σc σc' G m m') (hng : NoGift σc σc' m) :
    Frame rt σc σc' (fun q ↦ scratch m T q ∨ G q) (fun _ ↦ False) m m' := by
  have hk := hp.keepOff
  obtain ⟨-, hinv, hla, hso, -, hgs⟩ := hp
  refine ⟨hk.mono fun _ ↦ .inl, hinv, hla, fun q hq ↦ hso q fun h' ↦ hq ?_, fun q hq ↦ (hng q hq).imp_right .inl, hgs⟩
  rcases h' with h' | h' | h' | h'
  · exact .inl h'
  · exact .inr (.inl (.inl h'))
  · exact .inr (.inl (.inr h'))
  · exact .inr (.inr (.inr h'))

end

/-! ## The zeroing's loops -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData}

/-- What the zeroing keeps: from `d0`, mapped memory kept, memory changed only in the slots, the
first `n` tags clear. -/
structure ZeroMem (sl : BitVec 64) (T : Nat) (d0 d : DataMem) (n : Nat) : Prop where
  kept : Kept d0 d
  same : SameOutside d0 d (InRange sl (128 * T))
  tags : ∀ w < n, WordAt d (sl + BitVec.ofNat 64 (128 * w)) 8 0

omit [Host] in
/-- A walk's write of `0` into the tag at `o` of a region inside the slots keeps `ZeroMem`. -/
theorem ZeroMem.step {sl : BitVec 64} {T : Nat} {d0 d d' : DataMem} {n n' : Nat} (h : ZeroMem sl T d0 d n)
    (hk : Kept d d') (hs : SameOutside d d' (InRange sl (128 * T)))
    (hnew : ∀ w, n ≤ w → w < n' → WordAt d' (sl + BitVec.ofNat 64 (128 * w)) 8 0)
    (hold : ∀ q, d'.get? q ≠ d.get? q → d'.get? q = some 0) :
    ZeroMem sl T d0 d' n' := by
  refine ⟨fun q hq ↦ hk q (h.kept q hq), fun q hq ↦ (hs q hq).trans (h.same q hq), fun w hw ↦ ?_⟩
  by_cases hwn : w < n
  · have hw0 := h.tags w hwn
    refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    have := hw0.byte hi
    by_cases he : d'.get? (sl + BitVec.ofNat 64 (128 * w) + BitVec.ofNat 64 i) =
      d.get? (sl + BitVec.ofNat 64 (128 * w) + BitVec.ofNat 64 i)
    · rw [he, this]
    · rw [hold _ he]; simp
  · exact hnew w (by omega) hw

end

end ProverX64V3Clmul.Mle.EvalPar
