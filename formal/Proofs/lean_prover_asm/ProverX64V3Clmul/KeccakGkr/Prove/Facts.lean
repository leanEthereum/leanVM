module

public import ProverX64V3Clmul.KeccakGkr.Prove.Contract
public import ProverX64V3Clmul.KeccakGkr.Prove.Cuts

/-!
# `Witness::prove`'s call and its entry facts (x86-64)

A call of `Witness::prove` (`Call`): the runtime, the callees' stack `S`, the runtime's state, the
pool's workers, the read bytes `Rd`, the model's arguments, the transcript, the entry state. `Entry`
is `ProvePre` for it.

Its outer memory `Out` is the runtime's and the `S - 8` bytes below the frame's region (the
frame's `2000` bytes, the `8` where a call pushes its return address and `8` more, `Cuts`): a
callee's stack.
A region the function touches is clean (`Clean`): not wrapping, data memory, none of its bytes outer
memory. `ProvePre.rsp_toNat` and the `*_clean` lemmas give the entry's regions these facts.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (PsHeap psSize InRegions)
open ProverAsm.Model.KeccakGkr (OutputClaim)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

@[expose] public section

/-- A call of `Witness::prove`. -/
structure Call where
  rt : Runtime
  S : Nat
  σ : RtState
  X : ProverX64V3Clmul.Mle.FillTab.Disp
  Sc : Nat
  lines : Nat → BitVec 64 × Nat
  Rd : BitVec 64 → Prop
  w : ProverAsm.Model.KeccakGkr.Witness.WitnessM
  committed : Array K
  output : OutputClaim
  sp : Sponge
  pf : List UInt8
  os : List (List UInt8)
  h : PsHeap
  m0 : MachineData

namespace Call

/-- The call's stack: the callees' and the frame. -/
abbrev n (c : Call) : Nat := c.S + proveFrame

/-- The frame's region's base (ghost `17`): `16` below RSP after the prologue. -/
abbrev base (c : Call) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 2008

/-- The call's stack's lowest byte. -/
abbrev lo (c : Call) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 c.n

end Call

/-- A byte of one of the entry's scratch lines. -/
def oldLine (c : Call) (p : BitVec 64) : Prop :=
  ∃ i < c.X.T, InRange (lineBlock (c.lines i)).1 (lineBlock (c.lines i)).2 p

/-- A byte of the transcript's proof block at the entry. -/
def ProofB (c : Call) (p : BitVec 64) : Prop := InRegions (c.h.proof.block 1) p

/-- What `prove`'s run may release: the runtime's bytes, the old scratch lines and the proof's old
block. -/
def RelC (c : Call) (p : BitVec 64) : Prop := c.σ.own p ∨ oldLine c p ∨ ProofB c p

/-- **The outer memory**: the runtime's, the `S - 8` bytes below the frame's region, and the bytes
the dispatches may write (`X.W` of the entry's lines, in the entry's memory). -/
def Out [Kraken.Labels] (c : Call) (a : BitVec 64) : Prop :=
  c.σ.own a ∨ InRange c.lo (c.S - 8) a ∨ c.X.W c.lines c.m0.dmem a

/-- A region the function may touch, as it was at the entry: not wrapping, data memory, none of its
bytes outer memory. -/
def Clean [Kraken.Labels] (c : Call) (b : BitVec 64) (n : Nat) : Prop :=
  NoWrap b n ∧ Mapped c.m0.dmem b n ∧ ∀ i < n, ¬Out c (b + BitVec.ofNat 64 i)

/-- **The entry's facts**: `ProvePre`. -/
abbrev Entry [Kraken.Labels] (c : Call) : Prop :=
  ProvePre c.rt c.S c.σ c.X c.Sc c.lines c.Rd c.w c.committed c.output c.sp c.pf c.os c.h
    c.m0

/-- The entry's ghosts. -/
abbrev gE [Kraken.Labels] (c : Call) : Nat → BitVec 64 := entryG c.m0 2008 (gotLabs gotS)

end

/-! ## Ranges -/

public section

theorem inRange_of_lt (b : BitVec 64) {j n : Nat} (h : j < n) :
    InRange b n (b + BitVec.ofNat 64 j) := by
  show (b + BitVec.ofNat 64 j - b).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- **Apart by bytes**: `n2` bytes none of which is one of `n` bytes are apart from them. -/
theorem apart_of_bytes {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2)
    (h : ∀ i < n2, ¬InRange b n (b2 + BitVec.ofNat 64 i)) : Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  exact h j hj (by rw [← hj']; exact inRange_of_lt _ hi)

/-- A range within a range apart from a third is apart from it. -/
theorem Apart.sub {a b c : BitVec 64} {n m k o : Nat} (h : Apart a n c k)
    (hb : a.toNat + o = b.toNat) (hm : o + m ≤ n) : Apart b m c k := by
  unfold Apart at *
  omega

theorem Apart.symm' {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at *
  omega

/-- The stack region of `ProvePre.apart`, the call's stack and its return address. -/
theorem stackRegion_eq (c : Call) :
    ProverAsm.Statement.TranscriptTier.stackRegion c.m0 c.n = (c.lo, c.n + 8) := rfl

namespace ProvePre

variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

/-- The call's stack's bounds: its lowest byte `lo`, the frame's region's base. -/
theorem rsp_toNat : c.n ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧
    c.lo.toNat = (rspOf c.m0).toNat - c.n ∧ c.base.toNat = (rspOf c.m0).toNat - 2008 ∧
    c.n = c.S + 2000 ∧ 8 ≤ c.S := by
  have h1 := he.rt.1.1
  have h2 := he.rt.1.2.1
  have hS := he.big
  have hn : c.n = c.S + 2000 := rfl
  have hP : proveFrame = 2000 := rfl
  have hr := (rspOf c.m0).isLt
  refine ⟨h1, h2, ?_, ?_, hn, hS⟩
  · show (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = _
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  · show (rspOf c.m0 - BitVec.ofNat 64 2008).toNat = _
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]

/-- A byte of the call's stack, by its address. -/
theorem stack_iff {p : BitVec 64} : scratchRet c.m0 c.n p ↔
    c.lo.toNat ≤ p.toNat ∧ p.toNat < c.lo.toNat + (c.n + 8) := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  exact inRange_iff (x := c.lo) (by omega)

/-- A byte of the frame's region is on the call's stack. -/
theorem frame_stack {i : Nat} (hi : i < 2016) :
    scratchRet c.m0 c.n (c.base + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  rw [he.stack_iff, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte on the call's stack is data memory. -/
theorem stack_mapped {p : BitVec 64} (hp : scratchRet c.m0 c.n p) : (c.m0.dmem.get? p).isSome := by
  unfold scratchRet InRange at hp
  have := he.rt.1.2.2 _ hp
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- A byte below the frame's region's base, outer memory, is on the call's stack. -/
theorem out_stack {p : BitVec 64} (h : InRange c.lo (c.S - 8) p) :
    scratchRet c.m0 c.n p ∧ p.toNat < c.base.toNat := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  rw [inRange_iff (by omega)] at h
  rw [he.stack_iff]
  omega

/-- A byte on the call's stack at or above the frame's region's base is not outer memory. -/
theorem notOut_stack {p : BitVec 64} (hp : scratchRet c.m0 c.n p)
    (hb : c.base.toNat ≤ p.toNat) : ¬Out c p := by
  rintro (h | h | h)
  · exact he.rt.2.2.2.1 p hp h
  · exact absurd (he.out_stack h).2 (by omega)
  · exact he.stackX p hp (.inl h)

theorem frame_clean : Clean c c.base 2016 := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  refine ⟨by unfold NoWrap; omega, fun i hi ↦ he.stack_mapped (he.frame_stack hi),
    fun i hi ↦ he.notOut_stack (he.frame_stack hi) ?_⟩
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte off the call's stack and not the runtime's is not outer memory. -/
theorem notOut_of {p : BitVec 64} (hp : ¬scratchRet c.m0 c.n p) (ho : ¬c.σ.own p)
    (hx : ¬c.X.Shared c.lines c.m0.dmem p) : ¬Out c p := by
  rintro (h | h | h)
  · exact ho h
  · exact hp (he.out_stack h).1
  · exact hx (.inl h)

/-- The pairwise facts of `ProvePre.apart`: the stack, the opening and the transcript. -/
theorem apart3 : NoWrap (reg c.m0 .rdi) 48 ∧ NoWrap (reg c.m0 .rdx) psSize ∧
    Apart c.lo (c.n + 8) (reg c.m0 .rdi) 48 ∧ Apart c.lo (c.n + 8) (reg c.m0 .rdx) psSize ∧
    Apart (reg c.m0 .rdi) 48 (reg c.m0 .rdx) psSize := by
  obtain ⟨hnw, hpw⟩ := he.apart
  rw [stackRegion_eq] at hnw hpw
  simp only [List.pairwise_cons, List.mem_cons] at hpw
  exact ⟨hnw (reg c.m0 .rdi, 48) (by simp), hnw (reg c.m0 .rdx, psSize) (by simp),
    hpw.1 _ (.inl rfl), hpw.1 _ (.inr (.inr (.inl rfl))), hpw.2.1 _ (.inr (.inl rfl))⟩

/-- A byte of a range apart from the call's stack is not on it. -/
theorem notStack_of_apart {b : BitVec 64} {n i : Nat} (hnw : NoWrap b n)
    (ha : Apart c.lo (c.n + 8) b n) (hi : i < n) :
    ¬scratchRet c.m0 c.n (b + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  unfold NoWrap at hnw
  unfold Apart at ha
  rw [he.stack_iff, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The frame's region is apart from the opening and the transcript. -/
theorem frame_apart : Apart c.base 2016 (reg c.m0 .rdi) 48 ∧
    Apart c.base 2016 (reg c.m0 .rdx) psSize := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  obtain ⟨-, -, a1, a2, -⟩ := he.apart3
  have e : c.lo.toNat + (c.n - 2008) = c.base.toNat := by omega
  exact ⟨Apart.sub a1 e (by omega), Apart.sub a2 e (by omega)⟩

theorem opening_clean : Clean c (reg c.m0 .rdi) 48 := by
  obtain ⟨hnw, -, a1, -, -⟩ := he.apart3
  exact ⟨hnw, he.outMap, fun i hi ↦ he.notOut_of (he.notStack_of_apart hnw a1 hi)
    (he.outOwn _ (.inl (inRange_of_lt _ hi))) (he.objX _ (.inl (inRange_of_lt _ hi)))⟩

theorem ps_clean : Clean c (reg c.m0 .rdx) psSize := by
  obtain ⟨-, hnw, -, a2, -⟩ := he.apart3
  exact ⟨hnw, he.psMap, fun i hi ↦ he.notOut_of (he.notStack_of_apart hnw a2 hi)
    (he.outOwn _ (.inr (.inr (inRange_of_lt _ hi))))
    (he.objX _ (.inr (.inr (.inl (inRange_of_lt _ hi)))))⟩

/-- The witness's and the output claim's bytes. -/
theorem obj_clean {q : BitVec 64 × Nat} (hq : q ∈ [(reg c.m0 .rsi, 88), (reg c.m0 .r9, 96)]) :
    Clean c q.1 q.2 := by
  obtain ⟨hnw, hb⟩ := he.objs q hq
  exact ⟨hnw, fun i hi ↦ (hb i hi).2, fun i hi ↦
    he.notOut_of (he.rd _ (hb i hi).1).2.1 (he.rd _ (hb i hi).1).1 (he.rdX _ (hb i hi).1).1⟩

theorem got_clean {l : Label} (hl : l ∈ runtimeSyms) : Clean c (gotAddr l) 8 := by
  obtain ⟨hw, hnw, hno⟩ := he.rt.2.2.2.2.1.1 l hl
  refine ⟨hnw, hw.1, fun i hi ↦ ?_⟩
  -- Out's third part is what the dispatch writes (`X.W`), off the `SCRATCH` cells: no GOT slot.
  rintro (h | h | h)
  · exact hno i hi h
  · exact he.rt.2.2.2.2.2 l hl i hi (he.out_stack h).1
  · exact (he.disp.own_W h).2 l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide)

end ProvePre

end

end ProverX64V3Clmul.KeccakGkr.Prove
