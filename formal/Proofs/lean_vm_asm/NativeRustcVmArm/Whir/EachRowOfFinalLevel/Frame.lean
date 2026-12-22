module

public import NativeRustcVmArm.Whir.MathFrame
public import NativeRustcVmArm.Sumcheck.Common
public import NativeRustcVm.Transcript.Frame

namespace NativeRustcVmArm.Whir.EachRow

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm (Region EWAt WordAt)
open NativeRustcVm.Transcript (off off_off off_zero)

public section

variable {m st st' : MachineData} {F N : Nat} {slots : List (Nat × XReg)} {outs : List Region}

/-- The current block sees the full stack frame and any separate input regions. -/
abbrev frameEnv (m st : MachineData) (F : Nat) (rs : List (BitVec 64 × Nat) := []) : Env :=
  Env.ofMachine st ((stackBelow m F, F) :: rs)

theorem frameRead (h : Frame m F N slots outs st) (hs : StackOk m N) (hf : F ≤ N) :
    Readable st (stackBelow m F) F :=
  h.readable ⟨(frame_ok hs hf).1, (frame_ok hs hf).2.1⟩

theorem frameWf (h : Frame m F N slots outs st) (hs : StackOk m N) (hf : F ≤ N) :
    (frameEnv m st F).WF := wf_one (frameRead h hs hf).1 (frameRead h hs hf).2

theorem frameWf_arg (h : Frame m F N slots outs st) (hs : StackOk m N) (hf : F ≤ N)
    {a : BitVec 64} {n : Nat} (ha : WhirIn m a n N) : (frameEnv m st F [(a, n)]).WF :=
  Env.wf_of ⟨frameRead h hs hf, h.readable ha.1, trivial⟩
    (List.pairwise_pair.mpr (apart_frame ha.2 hf hs.2.1).symm)

theorem frameMatch [Kraken.Labels] (h : Frame m F N slots outs st) (hs : StackOk m N)
    (hf : F ≤ N) (hal : F % 16 = 0) :
    Match (frameEnv m st F) (init [(F, true)] (.ptr 0 0)) st :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hs hf hal, trivial⟩
    (by change st.regs.SP.toBitVec = stackBelow m F + 0#64; rw [BitVec.add_zero]; exact h.sp)
    trivial trivial trivial trivial

theorem frameMatch_arg [Kraken.Labels] (h : Frame m F N slots outs st) (hs : StackOk m N)
    (hf : F ≤ N) (hal : F % 16 = 0) {a : BitVec 64} {n : Nat} {r : XReg} {j : Int}
    (hr : (st.regs.getXReg r).toBitVec = a + BitVec.ofInt 64 j) :
    Match (frameEnv m st F [(a, n)]) (init [(F, true), (n, false)] (.ptr 0 0) [(r, .ptr 1 j)]) st :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hs hf hal, rfl, nofun, trivial⟩
    (by change st.regs.SP.toBitVec = stackBelow m F + 0#64; rw [BitVec.add_zero]; exact h.sp)
    ⟨hr, trivial⟩ trivial trivial trivial

/-- A scratch subregion in the caller's frame is readable and above the callee's stack. -/
theorem localIn (h : Frame m F N slots outs st) (hs : StackOk m N)
    {o n N' : Nat} (hon : o + n ≤ F) (hle : F + N' ≤ N) (hal : F % 16 = 0) :
    WhirIn st (off (stackBelow m F) o) n N' := by
  have hr := frameRead h hs (show F ≤ N by omega)
  have hN := h.stackOk hs hal hle
  have hsp : st.regs.SP.toNat = (stackBelow m F).toNat := congrArg BitVec.toNat h.sp
  refine ⟨Readable.sub hr hon, Or.inr ?_⟩
  have hn : (stackBelow m F).toNat + F < 2 ^ 64 := by
    rw [toNat_stackBelow (show F ≤ m.regs.SP.toNat from by have := hs.2.1; omega),
      Nat.sub_add_cancel (show F ≤ m.regs.SP.toNat from by have := hs.2.1; omega)]
    exact m.regs.SP.toNat_lt
  rw [toNat_stackBelow hN.2.1, Nat.sub_add_cancel hN.2.1, hsp,
    NativeRustcVm.Transcript.toNat_off (by omega)]
  omega

theorem argIn (h : Frame m F N slots outs st) (hs : StackOk m N) {a : BitVec 64} {n N' : Nat}
    (ha : WhirIn m a n N) (hle : F + N' ≤ N) : WhirIn st a n N' :=
  ⟨h.readable ha.1, h.offStack hs hle ha.2⟩

theorem argBytes (h : Frame m F N slots outs st) (hs : StackOk m N) {a : BitVec 64} {n : Nat}
    (ha : WhirIn m a n N) (hap : ∀ r ∈ outs, Apart a n r.addr r.size ∧ NoWrap r.addr r.size)
    {bs : List UInt8} (hn : bs.length ≤ n) (hb : NativeRustcVm.BytesAt m.dmem a bs) :
    NativeRustcVm.BytesAt st.dmem a bs :=
  fun j hj ↦ (h.get?_arg hs ha hap j (by omega)).trans (hb j hj)

/-- Lift the footprint of a callee that writes one subregion below the saved slots. -/
theorem callRegion (h : Frame m F N slots outs st) (hs : StackOk m N) {o n N' : Nat}
    (hle : F + N' ≤ N) (hon : o + n ≤ F) (hslots : ∀ p ∈ slots, o + n ≤ p.1 ∧ p.1 + 8 ≤ F)
    (hc : ChangesIn st st' N' [⟨off (stackBelow m F) o, n⟩]) (hsv : Saved st st') :
    Frame m F N slots outs st' := h.call_out hs hle hon hslots hc hsv

/-- `lsl #3` as rustc writes it (`ubfm #61, #60`). -/
theorem lsl3 (x : BitVec 64) : UnOp.apply (.ubfm 61 60) .W64 x = BitVec.ofNat 64 (8 * x.toNat) := by
  simp only [UnOp.apply, Sym.ext_W64, Sym.low_W64]
  apply BitVec.eq_of_toNat_eq
  simp [evalUBFM, BitVec.take, BitVec.extractLsb'_toNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- Load the three limbs of a field element in a symbolic environment. -/
theorem loadEW {env : Env} {r o : Nat} {x : EW}
    (h : EWAt env.mem0 (off (env.base r) o) x) :
    env.load r o 8 = x.c0.toBitVec ∧ env.load r (o + 8) 8 = x.c1.toBitVec ∧
      env.load r (o + 16) 8 = x.c2.toBitVec := by
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp h
  exact ⟨load_word h0, load_word (by simpa only [← off_off] using h1),
    load_word (by simpa only [← off_off] using h2)⟩

/-- Read the three contiguous stores that wrote a field element. -/
theorem writeEW [Kraken.Labels] {env : Env} {S : SState} {r o sz : Nat} {b : BitVec 64}
    (hm : Match env S st) (hb : env.regions[r]? = some (b, sz)) (hsz : o + 24 ≤ sz)
    (v0 v1 v2 : Sym)
    (h0 : ∀ i < 8, findWrite r (o + i) S.mem = some (v0, i))
    (h1 : ∀ i < 8, findWrite r (o + 8 + i) S.mem = some (v1, i))
    (h2 : ∀ i < 8, findWrite r (o + 16 + i) S.mem = some (v2, i)) :
    EWAt st.dmem (off b o) ⟨UInt64.ofBitVec (v0.eval env), UInt64.ofBitVec (v1.eval env),
      UInt64.ofBitVec (v2.eval env)⟩ := by
  refine NativeRustcVm.ewAt_iff.mpr ⟨Whir.Match.wordAt_write hm hb (by omega) h0, ?_, ?_⟩
  · change WordAt st.dmem (off (off b o) 8) _
    rw [off_off]
    exact Whir.Match.wordAt_write hm hb (by omega) h1
  · change WordAt st.dmem (off (off b o) 16) _
    rw [off_off]
    exact Whir.Match.wordAt_write hm hb (by omega) h2

end

end NativeRustcVmArm.Whir.EachRow
