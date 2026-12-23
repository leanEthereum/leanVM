module

public import ProverX64V3Clmul.Ntt.Transpose.Contract
public import ProverX64V3Clmul.Ntt.Scratch.Regrow
public import ProverX64V3Clmul.Ntt.Transpose.Stops
public import ProverAsm.Witness.X64.Tramp.Run.Facts
public import ProverAsm.Witness.X64.Tramp.Glue

/-!
# `transpose_lane_major`'s task closure: a call and its entry

`Ctx` bundles a call of the closure: the entry state `m0`, the runtime `rt` at `σ0`, the callees'
stack `S`, the workers' scratches (`T`, `tbs`, `off`, `lines`) and the captures `c`. `Ok` is the
closure's precondition (`TlmPre`) on it. The frame is the 176 bytes below the entry's RSP and the
return address (`fb`, 184 bytes, region `0` of every cut); below it the `56 + S` bytes the callees
use (`register`'s frame and their stack).

**The outer memory** `Out`: those bytes below the frame, the runtime's memory at the entry, and the
lines of the dispatcher's scratch (worker `0`'s), which the closure grows and fills. No region of a
cut but a born one (a line, a word of the lines) has a byte there.

`entry_at`: the entry is at the cut `entry`.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne inRange_one byteOf_eq)

@[expose] public section

/-- **A call of the closure.** -/
structure Ctx where
  m0 : MachineData
  rt : Runtime
  S : Nat
  σ0 : RtState
  T : Nat
  tbs : Nat → BitVec 64
  off : Nat
  lines : Nat → BitVec 64 × Nat
  c : TCapture
  /-- The tile being run: ghost `30`'s value from the head to the tile's end. -/
  t : Nat := 0

namespace Ctx

variable (x : Ctx)

/-- The stack the call uses. -/
def n : Nat := tlmStack x.S

/-- RSP at the entry. -/
def rsp0 : BitVec 64 := rspOf x.m0

/-- The frame's base: 176 bytes below the entry's RSP. -/
def fb : BitVec 64 := x.rsp0 - 176#64

/-- The call's stack's lowest byte. -/
def lo : BitVec 64 := x.rsp0 - BitVec.ofNat 64 x.n

/-- The word at RDI, which holds the closure's address. -/
def a : BitVec 64 := reg x.m0 .rdi

/-- The dispatcher's `SCRATCH` cell. -/
def cell : BitVec 64 := scratchCell (x.tbs 0) x.off

/-- **The outer memory**: the bytes below the frame the callees use, the runtime's memory at the
entry, the dispatcher's lines. -/
def Out (p : BitVec 64) : Prop :=
  InRange x.lo (x.n - 176) p ∨ x.σ0.own p ∨ InRange (lineBlock (x.lines 0)).1 (lineBlock (x.lines 0)).2 p

/-- **The call's scratch context** (`ScrCtx`): the dispatcher's scratch (worker `0`), the frame's base
`fb`, the outer memory `Out`. -/
def scr : ScrCtx :=
  { m0 := x.m0, rt := x.rt, S := x.S, n := x.n, σ0 := x.σ0, T := x.T, tbs := x.tbs, off := x.off,
    lines := x.lines, w := 0, fb := x.fb, Out := x.Out }

end Ctx

/-- **The closure's precondition** on a call. -/
def Ok [Kraken.Labels] (x : Ctx) : Prop :=
  TlmPre x.rt x.S x.σ0 x.T x.tbs x.off x.lines x.c x.m0

end


public theorem memcpy_mem : "memcpy" ∈ runtimeSyms := by decide
public theorem memset_mem : "memset" ∈ runtimeSyms := by decide

/-- The closure's reads do not wrap around. -/
public theorem TCaptureAt.noWrap {d : DataMem} {a : BitVec 64} {c : TCapture} (h : TCaptureAt d a c) :
    ∀ r ∈ c.reads a, NoWrap r.1 r.2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The outer stack is on the call's stack. -/
public theorem outLow {x : Ctx} {p : BitVec 64} (h : InRange x.lo (x.n - 176) p) :
    scratchRet x.m0 x.n p := by
  unfold scratchRet InRange at *
  rw [show rspOf x.m0 - BitVec.ofNat 64 x.n = x.lo from rfl]
  omega

public section
variable [Kraken.Labels] {x : Ctx}

public theorem Ok.rtPre (hx : Ok x) : RtPre x.rt x.n x.σ0 x.m0 := hx.2.1

public theorem Ok.stack (hx : Ok x) : StackOk x.m0 x.n := hx.rtPre.1

public theorem Ok.capture (hx : Ok x) : TCaptureAt x.m0.dmem x.a x.c := hx.2.2.2.2.2.1

public theorem Ok.regions (hx : Ok x) : ∀ r ∈ tlmRegions x.c x.a, ∀ p, InRange r.1 r.2 p →
    ¬ scratchRet x.m0 x.n p ∧ ¬ x.σ0.own p ∧ GotApart p 1 ∧
      ∀ i < x.T, ¬ InScratch (scratchCell (x.tbs i) x.off) (x.lines i) p :=
  hx.2.2.2.2.2.2.2.2.2.2.2.2.1

public theorem Ok.tlsT (hx : Ok x) : 0 < x.T := hx.2.2.1

/-- Every worker's scratch is off the call's stack. -/
public theorem Ok.scratchOff (hx : Ok x) : ∀ i < x.T, ∀ p,
    InScratch (scratchCell (x.tbs i) x.off) (x.lines i) p → ¬ scratchRet x.m0 x.n p :=
  hx.2.2.2.2.2.2.2.2.2.2.2.2.2.1

public theorem Ok.linesOff (hx : Ok x) : ∀ p, InScratch x.cell (x.lines 0) p →
    ¬ scratchRet x.m0 x.n p ∧ GotApart p 1 :=
  fun p h ↦ ⟨hx.scratchOff 0 hx.tlsT p h, hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p h⟩


/-- The word at RDI is a range of `tlmRegions`. -/
public theorem a_mem : (x.a, 8) ∈ tlmRegions x.c x.a := by simp [tlmRegions, TCapture.reads]

public theorem Ok.n_toNat (hx : Ok x) : x.n ≤ x.rsp0.toNat ∧ x.rsp0.toNat + 8 ≤ 2 ^ 64 ∧ 176 ≤ x.n := by
  have h := hx.stack
  exact ⟨h.1, h.2.1, by simp only [Ctx.n, tlmStack, tlmFrame]; omega⟩

/-- **Byte `i` of the frame**: on the call's stack, above the outer stack. -/
public theorem Ok.frameByte (hx : Ok x) {i : Nat} (hi : i < 184) :
    (x.fb + BitVec.ofNat 64 i).toNat = x.rsp0.toNat - 176 + i ∧
      scratchRet x.m0 x.n (x.fb + BitVec.ofNat 64 i) ∧
      ¬ InRange x.lo (x.n - 176) (x.fb + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3⟩ := hx.n_toNat
  have e : (x.fb + BitVec.ofNat 64 i).toNat = x.rsp0.toNat - 176 + i := by
    simp only [Ctx.fb]
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have elo : x.lo.toNat = x.rsp0.toNat - x.n := by
    simp only [Ctx.lo]
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨e, ?_, ?_⟩
  · show ((x.fb + BitVec.ofNat 64 i) - (rspOf x.m0 - BitVec.ofNat 64 x.n)).toNat < x.n + 8
    rw [show rspOf x.m0 - BitVec.ofNat 64 x.n = x.lo from rfl, BitVec.toNat_sub, e, elo]
    omega
  · unfold InRange
    rw [BitVec.toNat_sub, e, elo]
    omega

/-- The frame's bytes are data memory at the entry. -/
public theorem Ok.frameMapped (hx : Ok x) : Mapped x.m0.dmem x.fb 184 := by
  intro i hi
  obtain ⟨h1, h2, h3⟩ := hx.n_toNat
  have hs := hx.stack.2.2 (x.n - 176 + i) (by omega)
  rwa [show rspOf x.m0 - BitVec.ofNat 64 x.n + BitVec.ofNat 64 (x.n - 176 + i) =
      x.fb + BitVec.ofNat 64 i by
    apply BitVec.eq_of_toNat_eq
    rw [(hx.frameByte hi).1, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    simp only [Ctx.rsp0] at *
    omega] at hs

/-- A byte of the call's stack is not the runtime's. -/
public theorem Ok.stackNotOwn (hx : Ok x) {p : BitVec 64} (hp : scratchRet x.m0 x.n p) : ¬ x.σ0.own p :=
  hx.rtPre.2.2.2.1 p hp

/-- A GOT slot's byte is not on the call's stack. -/
public theorem Ok.gotOffStack (hx : Ok x) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    ¬ scratchRet x.m0 x.n (gotAddr l + BitVec.ofNat 64 i) :=
  hx.rtPre.2.2.2.2.2 l hl i hi

/-- **The runtime's GOT slots** at the entry. -/
public theorem Ok.got (hx : Ok x) : GotSlots x.σ0 x.m0.dmem := hx.rtPre.2.2.2.2.1

/-- **Byte `i` of the word at RDI**: off the call's stack, the runtime, the GOT slots and the
scratches. -/
public theorem Ok.aByte (hx : Ok x) {i : Nat} (hi : i < 8) :
    ¬ scratchRet x.m0 x.n (x.a + BitVec.ofNat 64 i) ∧ ¬ x.σ0.own (x.a + BitVec.ofNat 64 i) ∧
      GotApart (x.a + BitVec.ofNat 64 i) 1 ∧
      ∀ j < x.T, ¬ InScratch (scratchCell (x.tbs j) x.off) (x.lines j) (x.a + BitVec.ofNat 64 i) :=
  hx.regions _ a_mem _ (inRange_self hi)

omit [Kraken.Labels] in
/-- A byte off the call's stack, the runtime and the dispatcher's lines is not outer memory. -/
public theorem not_out {p : BitVec 64} (h1 : ¬ scratchRet x.m0 x.n p) (h2 : ¬ x.σ0.own p)
    (h3 : ¬ InScratch x.cell (x.lines 0) p) : ¬ x.Out p := by
  rintro (h | h | h)
  · exact h1 (outLow h)
  · exact h2 h
  · exact h3 (.inr h)

/-- The callees' stack is the call's stack below the frame. -/
public theorem Ok.fb_sub (hx : Ok x) : x.fb - BitVec.ofNat 64 (x.S + 56) = x.lo := by
  obtain ⟨n1, n2, n3⟩ := hx.n_toNat
  have hfb := (hx.frameByte (i := 0) (by decide)).1
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hfb
  apply BitVec.eq_of_toNat_eq
  simp only [Ctx.lo]
  rw [BitVec.toNat_sub, BitVec.toNat_sub, hfb, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Ctx.n, tlmStack, tlmFrame, Ctx.rsp0] at *
  omega

/-- **The call's scratch facts** (`ScrCtx.Ok`). -/
public theorem Ok.scr (hx : Ok x) : x.scr.Ok := by
  obtain ⟨n1, n2, n3⟩ := hx.n_toNat
  have hfb := (hx.frameByte (i := 0) (by decide)).1
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at hfb
  have hlo : x.scr.lo = x.lo := hx.fb_sub
  have hn : x.n - 176 = x.S + 56 := by simp only [Ctx.n, tlmStack, tlmFrame]; omega
  refine ⟨hx.rtPre, hx.2.2.2.1, hx.tlsT, hx.scratchOff, fun p h ↦ (hx.linesOff p h).2, ?_, ?_,
    fun p hp ↦ ?_, fun p hp ↦ show x.Out p from .inl ?_, fun p h ↦ show x.Out p from .inr (.inl h),
    fun p h ↦ show x.Out p from .inr (.inr h)⟩
  · show x.S + 56 ≤ x.fb.toNat
    simp only [Ctx.n, tlmStack, tlmFrame, Ctx.rsp0] at *; omega
  · show x.fb.toNat + 8 ≤ 2 ^ 64
    simp only [Ctx.rsp0] at *; omega
  · rw [hlo] at hp
    change InRange x.lo (x.S + 56 + 8) p at hp
    show InRange (rspOf x.m0 - BitVec.ofNat 64 x.n) (x.n + 8) p
    unfold InRange at hp ⊢
    rw [show rspOf x.m0 - BitVec.ofNat 64 x.n = x.lo from rfl]
    omega
  · rw [hlo] at hp
    rw [hn]
    exact hp

end

public section
variable [Host] {k : Nat} {x : Ctx}

/-- The entry's regions: the frame, the word at RDI, the GOT slots of `memcpy` and `memset`. -/
theorem entry_regions {g : Nat → BitVec 64} {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.envAt k g d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 184) ∨ (r = 1 ∧ b = g 5 ∧ n = 8) ∨ (r = 2 ∧ b = g 18 ∧ n = 8) ∨
      (r = 3 ∧ b = g 19 ∧ n = 8) := by
  have h' : (entry.rs[r]?).map (fun p ↦ (g p.1, p.2)) = some (b, n) := by
    rw [← Cut.regions_get]; exact h
  rw [show entry.rs = [(17, 184), (5, 8), (18, 8), (19, 8)] from rfl] at h'
  match r, h' with
  | 0, h' => simp at h'; exact .inl ⟨rfl, h'.1.symm, h'.2.symm⟩
  | 1, h' => simp at h'; exact .inr (.inl ⟨rfl, h'.1.symm, h'.2.symm⟩)
  | 2, h' => simp at h'; exact .inr (.inr (.inl ⟨rfl, h'.1.symm, h'.2.symm⟩))
  | 3, h' => simp at h'; exact .inr (.inr (.inr ⟨rfl, h'.1.symm, h'.2.symm⟩))
  | r + 4, h' => simp at h'

/-- The entry's ghosts. -/
abbrev g0 (x : Ctx) : Nat → BitVec 64 := entryG x.m0 176 (gotLabs ["memcpy", "memset"])

theorem g0_17 : g0 x 17 = x.fb := by
  show entryG _ _ _ 17 = _
  rw [entryG_low (by decide)]; rfl

theorem g0_5 : g0 x 5 = x.a := by
  show entryG _ _ _ 5 = _
  rw [entryG_low (by decide)]; rfl

theorem g0_18 : g0 x 18 = gotAddr "memcpy" := by
  show entryG _ _ _ 18 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

theorem g0_19 : g0 x 19 = gotAddr "memset" := by
  show entryG _ _ _ 19 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

/-- A GOT slot's byte is no byte of the word at RDI. -/
theorem Ok.gotOffA (hx : Ok x) {l : Label} (hl : l ∈ runtimeSyms) {i j : Nat} (hi : i < 8)
    (hj : j < 8) : x.a + BitVec.ofNat 64 i ≠ gotAddr l + BitVec.ofNat 64 j :=
  fun h ↦ (hx.aByte hi).2.2.1 l hl j hj (inRange_one.mpr h.symm)

theorem entry_wf (hx : Ok x) : (entry.envAt k (g0 x) x.m0).WFRo := by
  have hgot := hx.got
  obtain ⟨hn1, hn2, hn3⟩ := hx.n_toNat
  have hrd := hx.capture.noWrap
  refine ⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_, fun r r' b b' n n' hr hne h h' ↦ ?_⟩
  · rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [g0_17]
      have := (hx.frameByte (i := 0) (by decide)).1
      simp only [BitVec.add_zero] at this
      simp only [Ctx.rsp0] at *
      omega
    · rw [g0_5]; exact hrd (x.a, 8) (by simp [TCapture.reads])
    · rw [g0_18]; exact (hgot.1 _ memcpy_mem).2.1
    · rw [g0_19]; exact (hgot.1 _ memset_mem).2.1
  · show (x.m0.dmem.get? _).isSome
    rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [g0_17]; exact hx.frameMapped i hi
    · rw [g0_5, hx.capture.1 i (by simpa using hi)]; rfl
    · rw [g0_18]; exact (hgot.1 _ memcpy_mem).1.1 i hi
    · rw [g0_19]; exact (hgot.1 _ memset_mem).1.1 i hi
  · have frame : ∀ i < 184, scratchRet x.m0 x.n (g0 x 17 + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [g0_17]; exact (hx.frameByte hi).2.1
    have ro : (entry.envAt k (g0 x) x.m0).roRegions = [2, 3] := rfl
    rw [ro] at hr
    rcases entry_regions h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ <;>
      rcases entry_regions h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ <;>
      first
      | exact absurd rfl hne
      | exact absurd (by decide) hr
      | refine apart_of_ne (by decide) (by decide) fun i hi j hj e ↦ ?_
    · rw [g0_5] at e; exact (hx.aByte hj).1 (e ▸ frame i hi)
    · rw [g0_18] at e; exact hx.gotOffStack memcpy_mem hj (e ▸ frame i hi)
    · rw [g0_19] at e; exact hx.gotOffStack memset_mem hj (e ▸ frame i hi)
    · rw [g0_5] at e; exact (hx.aByte hi).1 (e.symm ▸ frame j hj)
    · rw [g0_5, g0_18] at e; exact hx.gotOffA memcpy_mem hi hj e
    · rw [g0_5, g0_19] at e; exact hx.gotOffA memset_mem hi hj e

/-- **The entry's regions are apart from the outer memory.** -/
theorem entry_out (hx : Ok x) {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.envAt k (g0 x) x.m0).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬ x.Out (b + BitVec.ofNat 64 i) := by
  have hgot := hx.got
  rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · rw [g0_17]
    have hf := hx.frameByte hi
    rintro (ho | ho | ho)
    · exact hf.2.2 ho
    · exact hx.stackNotOwn hf.2.1 ho
    · exact (hx.linesOff _ (.inr ho)).1 hf.2.1
  · rw [g0_5]
    have ha := hx.aByte hi
    exact not_out ha.1 ha.2.1 (ha.2.2.2 0 hx.tlsT)
  · rw [g0_18]
    rintro (ho | ho | ho)
    · exact hx.gotOffStack memcpy_mem hi (outLow ho)
    · exact (hgot.1 _ memcpy_mem).2.2 i hi ho
    · exact (hx.linesOff _ (.inr ho)).2 _ memcpy_mem i hi (inRange_one.mpr rfl)
  · rw [g0_19]
    rintro (ho | ho | ho)
    · exact hx.gotOffStack memset_mem hi (outLow ho)
    · exact (hgot.1 _ memset_mem).2.2 i hi ho
    · exact (hx.linesOff _ (.inr ho)).2 _ memset_mem i hi (inRange_one.mpr rfl)

/-- No heap part. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- **The entry** is at the cut `entry`. -/
public theorem entry_at (hx : Ok x) :
    At2 k x.m0 176 x.Out NoH entry (fun _ _ ↦ True) (g0 x) ⟨x.m0, Host.addrOf k⟩ :=
  At2.entry2 (entry_wf hx) (entryGot_words fun l hl i hi ↦ by
      have hl' : l ∈ runtimeSyms := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> decide
      rw [byteOf_eq]
      exact ProverAsm.Runtime.WordAt.byte (hx.got.1 l hl').1 hi)
    (fun _ _ _ h _ hi ↦ entry_out (k := k) hx h hi) trivial

end

end ProverX64V3Clmul.Ntt.Transpose
