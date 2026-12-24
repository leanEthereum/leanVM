module

public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.ProverAsm.Statement.RawVec
public import ProverX64V3Clmul.Runtime.Register
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Witness.X64.Tramp.Run.Facts

/-!
# A task closure's `with_scratch`: its context

The NTT's task closures that borrow their thread's `SCRATCH` (`transpose_lane_major`'s, the gathered
pass's, the deep pass's) share its code: `__tls_get_addr`, the state byte (`register` on first use),
the borrow flag, the lines grown by `do_reserve_and_handle` or zeroed by `memset`. `ScrCtx` is what
those facts need of a call of such a closure:

- the entry state `m0`, the runtime `rt` at `σ0`, the workers' scratches (`T`, `tbs`, `off`,
  `lines`) and the worker `w` whose `SCRATCH` the thread holds (`cell`);
- the claim's stack `n` below the entry's RSP; the frame's base `fb`, the RSP of the closure's calls,
  and below it `S + 56` bytes (`lo`) for its callees (`register`'s `56` and their own `S`);
- the outer memory `Out`: what the runtime may own along the call (the callees' stack, the runtime's
  memory at the entry, worker `w`'s lines).

`ScrCtx.Ok`: the facts of the closure's precondition the scratch's lemmas use.
-/

namespace ProverX64V3Clmul.Ntt

open NativeRustcX64 ProverAsm.Runtime
open NativeRustcX64.Sym.Cfg (Unm)

@[expose] public section

/-- **A call of a closure that borrows its thread's scratch.** -/
structure ScrCtx where
  m0 : MachineData
  rt : Runtime
  S : Nat
  n : Nat
  σ0 : RtState
  T : Nat
  tbs : Nat → BitVec 64
  off : Nat
  lines : Nat → BitVec 64 × Nat
  w : Nat
  fb : BitVec 64
  Out : BitVec 64 → Prop

namespace ScrCtx

variable (x : ScrCtx)

/-- RSP at the entry. -/
def rsp0 : BitVec 64 := rspOf x.m0

/-- The callees' stack's lowest byte: `S + 56` bytes below the frame's base. -/
def lo : BitVec 64 := x.fb - BitVec.ofNat 64 (x.S + 56)

/-- The thread's `SCRATCH` cell. -/
def cell : BitVec 64 := scratchCell (x.tbs x.w) x.off

/-- The workers' lines with worker `w`'s `l`. -/
def linesW (l : BitVec 64 × Nat) : Nat → BitVec 64 × Nat := Function.update x.lines x.w l

/-- **The hole left alone since the entry**: no byte of the hole that was not data memory at the
entry is data memory in `d` (`HoleKept` from the entry). -/
def HoleIn (d : DataMem) : Prop := ∀ p, InHole p → Unm x.m0 p → (d.get? p).isNone

/-- **The scratch's facts of a call's precondition**: the runtime's precondition on the claim's stack,
the workers' scratches in place, worker `w` one of them, the scratches off the claim's stack and the
thread's apart from the GOT slots; the callees' stack and return address inside the claim's stack;
the outer memory holding the callees' stack, the runtime's memory and worker `w`'s lines. -/
structure Ok [Kraken.Labels] (x : ScrCtx) : Prop where
  rtPre : RtPre x.rt x.n x.σ0 x.m0
  tls : TlsScratch x.σ0 x.T x.tbs x.off x.lines x.m0.dmem
  wT : x.w < x.T
  scratchOff : ∀ i < x.T, ∀ p, InScratch (scratchCell (x.tbs i) x.off) (x.lines i) p → ¬ scratchRet x.m0 x.n p
  linesGot : ∀ p, InScratch x.cell (x.lines x.w) p → GotApart p 1
  fbS : x.S + 56 ≤ x.fb.toNat
  fbTop : x.fb.toNat + 8 ≤ 2 ^ 64
  calleeIn : ∀ p, InRange x.lo (x.S + 56 + 8) p → scratchRet x.m0 x.n p
  outLo : ∀ p, InRange x.lo (x.S + 56) p → x.Out p
  outOwn : ∀ p, x.σ0.own p → x.Out p
  outLines : ∀ p, InRange (lineBlock (x.lines x.w)).1 (lineBlock (x.lines x.w)).2 p → x.Out p

end ScrCtx

end

public section

/-- The byte `a + i` of a range from `a` of more than `i` bytes is in it. -/
theorem inRange_self {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

theorem mapped_of_inRange {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n)
    (hq : InRange a n q) : (d.get? q).isSome := by
  have := h _ hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- The callee's stack below RSP is part of a larger one's. -/
theorem scratchRet_mono {m : MachineData} {S S' : Nat} (hS : S ≤ (rspOf m).toNat) (hle : S' ≤ S)
    {p : BitVec 64} (hp : scratchRet m S' p) : scratchRet m S p := by
  unfold scratchRet InRange at *
  have := p.isLt
  have := (rspOf m).isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hp ⊢
  rw [Nat.mod_eq_of_lt (show S' < 2 ^ 64 by omega)] at hp
  rw [Nat.mod_eq_of_lt (show S < 2 ^ 64 by omega)]
  omega

/-- The callee's stack below a smaller RSP-relative bound is the larger one's. -/
theorem scratch_mono_le {m : MachineData} {S S' : Nat} (hS : S ≤ (rspOf m).toNat) (hle : S' ≤ S)
    {p : BitVec 64} (hp : scratch m S' p) : scratch m S p := by
  unfold scratch InRange at *
  have := p.isLt
  have := (rspOf m).isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hp ⊢
  rw [Nat.mod_eq_of_lt (show S' < 2 ^ 64 by omega)] at hp
  rw [Nat.mod_eq_of_lt (show S < 2 ^ 64 by omega)]
  omega

namespace ScrCtx

variable {x : ScrCtx}

theorem linesW_self {l : BitVec 64 × Nat} : x.linesW l x.w = l := Function.update_self ..

theorem linesW_ne {l : BitVec 64 × Nat} {i : Nat} (h : i ≠ x.w) : x.linesW l i = x.lines i :=
  Function.update_of_ne h ..

theorem linesW_lines : x.linesW (x.lines x.w) = x.lines := Function.update_eq_self ..

variable [Kraken.Labels]

theorem Ok.stack (hx : x.Ok) : StackOk x.m0 x.n := hx.rtPre.1

/-- A byte of the claim's stack is data memory at the entry. -/
theorem Ok.stackMapped (hx : x.Ok) {p : BitVec 64} (hp : scratchRet x.m0 x.n p) :
    (x.m0.dmem.get? p).isSome :=
  mapped_of_inRange hx.stack.2.2 hp

omit [Kraken.Labels] in
/-- A write to bytes that were data memory at the entry, or are now, keeps the hole unmapped. -/
theorem HoleIn.frame {d d' : DataMem} (h : x.HoleIn d) {W : BitVec 64 → Prop}
    (hs : SameOutside d d' W) (hW : ∀ p, W p → Unm x.m0 p → (d.get? p).isSome) : x.HoleIn d' :=
  fun p hp hu ↦ by
    by_cases hw : W p
    · have := hW p hw hu
      rw [Option.isNone_iff_eq_none.mp (h p hp hu)] at this
      cases this
    · rw [hs p hw]
      exact h p hp hu

omit [Kraken.Labels] in
/-- A call that leaves the hole alone keeps it unmapped. -/
theorem HoleIn.of_kept {d d' : MachineData} (h : x.HoleIn d.dmem) (hk : HoleKept d d') :
    x.HoleIn d'.dmem := fun p hp hu ↦ hk p hp (h p hp hu)

/-- A write on the claim's stack keeps the hole unmapped: the stack was data memory at the entry. -/
theorem HoleIn.stack (hx : x.Ok) {d d' : DataMem} (h : x.HoleIn d) {W : BitVec 64 → Prop}
    (hs : SameOutside d d' W) (hW : ∀ a, W a → scratchRet x.m0 x.n a) : x.HoleIn d' :=
  h.frame hs fun p hw hu ↦ by
    have := hx.stackMapped (hW p hw)
    rw [Option.isNone_iff_eq_none.mp (show (x.m0.dmem.get? p).isNone from hu)] at this
    cases this

/-- A byte of the claim's stack is not the runtime's. -/
theorem Ok.stackNotOwn (hx : x.Ok) {p : BitVec 64} (hp : scratchRet x.m0 x.n p) : ¬ x.σ0.own p :=
  hx.rtPre.2.2.2.1 p hp

/-- A GOT slot's byte is not on the claim's stack. -/
theorem Ok.gotOffStack (hx : x.Ok) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    ¬ scratchRet x.m0 x.n (gotAddr l + BitVec.ofNat 64 i) :=
  hx.rtPre.2.2.2.2.2 l hl i hi

/-- The thread's scratch: off the claim's stack and the GOT slots. -/
theorem Ok.linesOff (hx : x.Ok) : ∀ p, InScratch x.cell (x.lines x.w) p →
    ¬ scratchRet x.m0 x.n p ∧ GotApart p 1 :=
  fun p h ↦ ⟨hx.scratchOff x.w hx.wT p h, hx.linesGot p h⟩

/-- A byte of the claim's stack is none of the runtime's memory at the entry. -/
theorem Ok.stackNotRtMem (hx : x.Ok) {p : BitVec 64} (hp : scratchRet x.m0 x.n p) :
    ¬ RtMem x.σ0 x.T x.lines x.m0.dmem p := fun h ↦ by
  rcases h with h | h | ⟨i, hi, h⟩
  · exact hx.stackNotOwn hp h
  · have := hx.stackMapped hp
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · exact hx.scratchOff i hi p (.inr h) hp

omit [Kraken.Labels] in
/-- A byte of the callees' stack, at a call from the frame's base, is below the frame. -/
theorem calleeStack {d : MachineData} (hrsp : rspOf d = x.fb) {p : BitVec 64}
    (h : scratch d (x.S + 56) p) : InRange x.lo (x.S + 56) p := by
  unfold scratch at h
  rwa [hrsp] at h

/-- A byte of the callees' stack or the return address, at a call from the frame's base, is one of
the claim's stack. -/
theorem Ok.calleeRet (hx : x.Ok) {d : MachineData} (hrsp : rspOf d = x.fb) {p : BitVec 64}
    (h : scratchRet d (x.S + 56) p) : scratchRet x.m0 x.n p := by
  unfold scratchRet at h
  rw [hrsp] at h
  exact hx.calleeIn p h

/-- **The callees' stack at a call from the frame's base**: outer memory and the claim's stack. -/
theorem Ok.calleeS (hx : x.Ok) {d : MachineData} (hrsp : rspOf d = x.fb) {p : BitVec 64}
    (h : scratch d x.S p) : x.Out p ∧ scratchRet x.m0 x.n p := by
  have hS : x.S + 56 ≤ (rspOf d).toNat := by rw [hrsp]; exact hx.fbS
  refine ⟨hx.outLo p (calleeStack hrsp (scratch_mono_le hS (by omega) h)), hx.calleeRet hrsp ?_⟩
  refine scratchRet_mono hS (S' := x.S) (by omega) ?_
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

/-- **The runtime's precondition at a call from the frame's base**, for `S + 56` bytes of stack
(`register`'s `56` and its callee's `S`), from the runtime at `σ`, which owns only what it owned at
the entry, what was not data memory or the scratches' lines then. -/
theorem Ok.rtPreCall (hx : x.Ok) {σ : RtState} {d : MachineData} (hrt : RtAt x.rt σ d.dmem)
    (hown : ∀ p, σ.own p → x.σ0.own p ∨ (x.m0.dmem.get? p).isNone ∨
      ∃ i < x.T, InRange (lineBlock (x.lines i)).1 (lineBlock (x.lines i)).2 p)
    (hk : Kept x.m0.dmem d.dmem) (hrsp : rspOf d = x.fb) : RtPre x.rt (x.S + 56) σ d := by
  refine ⟨⟨by rw [hrsp]; exact hx.fbS, by rw [hrsp]; exact hx.fbTop, ?_⟩, hrt.1, hrt.2.1,
    fun p hp ho ↦ ?_, hrt.2.2, fun l hl i hi hp ↦ hx.gotOffStack hl hi (hx.calleeRet hrsp hp)⟩
  · rw [hrsp]
    intro i hi
    exact hk _ (hx.stackMapped (hx.calleeIn _ (inRange_self hi)))
  · have hr := hx.calleeRet hrsp hp
    rcases hown p ho with h | h | ⟨i, hi, h⟩
    · exact hx.stackNotOwn hr h
    · have := hx.stackMapped hr
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact hx.scratchOff i hi p (.inr h) hr

end ScrCtx

end

end ProverX64V3Clmul.Ntt
