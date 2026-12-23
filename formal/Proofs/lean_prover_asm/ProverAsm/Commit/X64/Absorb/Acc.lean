module

public import ProverAsm.Commit.X64.Absorb.AFacts
public import ProverAsm.Commit.X64.LeafHash.Basic
public import ProverAsm.Keccak.X64.HashManyIn
public import Elf.X64.Sym.Cfg.AccStep

/-!
# `MerkleBuilder::absorb`'s accesses

What a call of `absorb` entered at `m0` writes (`absorbWr`): its stack (the frame and its callees' stacks
below it), the builder's `OnceLock` (bytes `288` to `312`, which `OnceLock::initialize` writes the first
time), the block's band of the nodes' buffer (`bandAt`: its level-`cut` nodes, the uncut tree's leaves or the
cut tree's tops), and the runtime's memory or memory that was not data memory at the entry (`calloc` of the
flags). What it reads (`absorbRd`): besides, the builder's `328` bytes, the rows, the tables of `absorbTables`,
the closure's `call_mut` slot (`claimOnceSlot`) and the GOT slots of `memcpy`, `memset` and `calloc`. Neither
holds a flag or a counter: `absorb` accesses its block's flag only by its `xchgb` (`cX_xchg`), outside these
sets, and the counters not at all.

The step lemmas of `absorb` hold under any step relation `tr` that takes every step reading only `absorbRd`
and writing only `absorbWr` (`Lift`), each callee meeting its contract under `tr` when called within them
(`OnceR`, `LeafR`, `HashManyR`, `MemcpyR`): under `step1` (`lift_step1`, the `toR` of each contract) they are
the old lemmas, under `SegStepIn` within larger sets (`lift_segIn`) the confined ones (`Absorb/In.lean`).

- `cut_in`, `entry_in`: every cut's regions are within the sets (coverage), the builder read-only;
- `At2.callSR`: `At2.callS` under any step relation.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak ProverAsm.Keccak.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- The block's rows. -/
abbrev blockRows (st : Builder) (xs : List K) : Nat := 8 * xs.length / st.leaves.rowBytes

/-- **The block's band of the nodes' buffer**: its nodes at level `cut`, the buffer's first level, from
`first >>> cut`, `rows >>> cut` of them (the uncut tree's leaves, the cut tree's tops). -/
abbrev bandAt (st : Builder) (np : BitVec 64) (first : Nat) (xs : List K) : BitVec 64 → Prop :=
  InRange (np + BitVec.ofNat 64 (32 * (first >>> st.cut))) (32 * (blockRows st xs >>> st.cut))

/-- **What `absorb` writes**: its stack, the builder's `OnceLock`, the block's band of the nodes, the runtime's
memory and what was not data memory at the entry. -/
def absorbWr (σ0 : RtState) (S : Nat) (m0 : MachineData) (st : Builder) (np : BitVec 64) (first : Nat)
    (xs : List K) (q : BitVec 64) : Prop :=
  scratchRet m0 S q ∨ InRange (off (reg m0 .rdi) 288) 24 q ∨ bandAt st np first xs q ∨ σ0.own q ∨
    Unm m0 q

/-- **What `absorb` writes up to the claim's initialization** (`entry`, `c4`, `c8`, whose cuts hold the
builder writable for `OnceLock::initialize`): `absorbWr` and the builder. -/
def absorbWr0 (σ0 : RtState) (S : Nat) (m0 : MachineData) (st : Builder) (np : BitVec 64) (first : Nat)
    (xs : List K) (q : BitVec 64) : Prop :=
  absorbWr σ0 S m0 st np first xs q ∨ InRange (reg m0 .rdi) builderBytes q

/-- The GOT slots `absorb` and its callees read. -/
abbrev absorbGotRd : List Label := ["memcpy", "memset", "calloc"]

/-- **What `absorb` reads**: what it writes, the builder, the rows, the tables, the closure's slot and the GOT
slots. -/
def absorbRd [Kraken.Labels] (σ0 : RtState) (S : Nat) (m0 : MachineData) (st : Builder) (np : BitVec 64)
    (first : Nat) (xs : List K) (q : BitVec 64) : Prop :=
  absorbWr σ0 S m0 st np first xs q ∨ InRange (reg m0 .rdi) builderBytes q ∨
    InRange (reg m0 .rdx) (8 * xs.length) q ∨ (∃ t ∈ tableRegions absorbTables, InRange t.1 t.2 q) ∨
    InRange claimOnceSlot.1 8 q ∨ ∃ l ∈ absorbGotRd, InRange (gotAddr l) 8 q

section
variable [Host] {σ0 : RtState} {S : Nat} {m0 : MachineData} {st : Builder} {np : BitVec 64} {first : Nat}
  {xs : List K}

/-- A step relation `tr` that takes every step reading only `absorbRd` and writing only `absorbWr`. -/
abbrev Lift (σ0 : RtState) (S : Nat) (m0 : MachineData) (st : Builder) (np : BitVec 64) (first : Nat)
    (xs : List K) (tr : MachineState → (MachineState → Prop) → Prop) : Prop :=
  ∀ s P, step1Acc (absorbRd σ0 S m0 st np first xs) (absorbWr σ0 S m0 st np first xs) Host.exe s P → tr s P

/-- A step relation `tr` that takes every step reading only `absorbRd` and writing only `absorbWr0`. -/
abbrev Lift0 (σ0 : RtState) (S : Nat) (m0 : MachineData) (st : Builder) (np : BitVec 64) (first : Nat)
    (xs : List K) (tr : MachineState → (MachineState → Prop) → Prop) : Prop :=
  ∀ s P, step1Acc (absorbRd σ0 S m0 st np first xs) (absorbWr0 σ0 S m0 st np first xs) Host.exe s P → tr s P

/-- A step within `absorbWr` is one within `absorbWr0`. -/
theorem Lift0.lift {tr : MachineState → (MachineState → Prop) → Prop} (h : Lift0 σ0 S m0 st np first xs tr) :
    Lift σ0 S m0 st np first xs tr :=
  fun s P hs ↦ h s P (Kraken.Effects.AllAcc.mono (fun _ hq ↦ hq) (fun _ hq ↦ .inl hq) hs)

/-- `step1` takes every step within `absorb`'s accesses. -/
theorem lift_step1 : Lift σ0 S m0 st np first xs (step1 Host.exe) := fun _ _ h ↦ Kraken.Effects.AllAcc.all h

theorem lift0_step1 : Lift0 σ0 S m0 st np first xs (step1 Host.exe) := fun _ _ h ↦ Kraken.Effects.AllAcc.all h

/-- `SegStepIn` within sets holding `absorb`'s accesses up to the claim's initialization takes every step
within them. -/
theorem lift0_segIn {rt : Runtime} {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, absorbRd σ0 S m0 st np first xs q → Rd q)
    (hWr : ∀ q, absorbWr0 σ0 S m0 st np first xs q → Wr q) : Lift0 σ0 S m0 st np first xs (SegStepIn Host.exe rt Rd Wr) :=
  fun _ _ h ↦ .inl (.inl (step1Acc_iff.mp (Kraken.Effects.AllAcc.mono hRd hWr h)))

/-- `SegStepIn` within sets holding `absorb`'s accesses takes every step within them. -/
theorem lift_segIn {rt : Runtime} {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, absorbRd σ0 S m0 st np first xs q → Rd q)
    (hWr : ∀ q, absorbWr σ0 S m0 st np first xs q → Wr q) : Lift σ0 S m0 st np first xs (SegStepIn Host.exe rt Rd Wr) :=
  fun _ _ h ↦ .inl (.inl (step1Acc_iff.mp (Kraken.Effects.AllAcc.mono hRd hWr h)))

/-- A step of `SegStepIn` within `Rd` and `Wr` is one within any larger sets. -/
theorem segStepIn_mono {rt : Runtime} {Rd Wr Rd' Wr' : BitVec 64 → Prop} (hRd : ∀ q, Rd q → Rd' q)
    (hWr : ∀ q, Wr q → Wr' q) {exe : Executable} {s : MachineState} {post : MachineState → Prop}
    (h : SegStepIn exe rt Rd Wr s post) : SegStepIn exe rt Rd' Wr' s post := by
  rcases h with h | ⟨S, σ, f, Rc, Wc, Q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  · exact .inl (step0In_mono hRd hWr h)
  · exact .inr ⟨S, σ, f, Rc, Wc, Q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun q hq ↦ hRd q (h11 q hq),
      fun q hq ↦ hWr q (h12 q hq), h13, h14⟩

/-! ## The callees' contracts under a step relation -/

/-- **`OnceLock::initialize`'s contract under `tr`**, called on no flags with the runtime at `σ0`, within
`absorb`'s accesses: its writes (the runtime's memory, memory that is not data memory, its stack, the
`OnceLock`) and its reads besides (the flags' count, the closure's slot, `calloc`'s GOT slot). -/
def OnceR (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData) (st : Builder) (np : BitVec 64)
    (first : Nat) (xs : List K) (tr : MachineState → (MachineState → Prop) → Prop) (Sr : Nat) : Prop :=
  ∀ n m, OnceInitPre rt Sr σ0 n none m →
    (∀ q, σ0.own q ∨ (m.dmem.get? q).isNone ∨ scratchRet m Sr q ∨ InRange (reg m .rdi) 24 q →
      absorbWr σ0 S m0 st np first xs q) →
    (∀ q, InRange (reg m .rsi) 8 q ∨ InRange claimOnceSlot.1 8 q ∨ InRange (gotAddr "calloc") 8 q →
      absorbRd σ0 S m0 st np first xs q) →
    Eventually tr (fun s ↦ RetOf (OnceInitPost rt Sr σ0 n none) m s ∨ AtStop s)
      ⟨m, Kraken.label! onceInitLabel⟩

/-- **`LeafHasher::hash`'s contract under `tr`**, called within `absorb`'s accesses. -/
def LeafR (σ0 : RtState) (S : Nat) (m0 : MachineData) (st : Builder) (np : BitVec 64) (first : Nat)
    (xs : List K) (tr : MachineState → (MachineState → Prop) → Prop) (Sl : Nat) : Prop :=
  SpecR tr (Kraken.label! leafHashSym)
    (fun m ↦ LeafHashPre Sl m ∧ (∀ q, LeafHash.leafHashRd Sl m q → absorbRd σ0 S m0 st np first xs q) ∧
      ∀ q, LeafHash.leafHashWr Sl m q → absorbWr σ0 S m0 st np first xs q)
    (LeafHashPost Sl)

/-- **`hash_many_from_state_uninit`'s contract under `tr`**, called within `absorb`'s accesses. -/
def HashManyR (σ0 : RtState) (S : Nat) (m0 : MachineData) (st : Builder) (np : BitVec 64) (first : Nat)
    (xs : List K) (tr : MachineState → (MachineState → Prop) → Prop) (Sh : Nat) : Prop :=
  SpecR tr (Kraken.label! hashManySym)
    (fun m ↦ HashManyPre Sh m ∧ (∀ q, hashManyRd Sh m q → absorbRd σ0 S m0 st np first xs q) ∧
      ∀ q, hashManyWr Sh m q → absorbWr σ0 S m0 st np first xs q)
    (HashManyPost Sh)

/-- **`memcpy`'s contract under `tr`**, called within `absorb`'s accesses. -/
def MemcpyR (σ0 : RtState) (S : Nat) (m0 : MachineData) (st : Builder) (np : BitVec 64) (first : Nat)
    (xs : List K) (tr : MachineState → (MachineState → Prop) → Prop) (Sm : Nat) : Prop :=
  SpecR tr (Kraken.label! "memcpy")
    (fun m ↦ MemcpyPre m ∧ StackOk m Sm ∧ m.df = false ∧
      (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q ∨ scratchRet m Sm q → absorbRd σ0 S m0 st np first xs q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m Sm q → absorbWr σ0 S m0 st np first xs q)
    (fun m m' ↦ UpToScratch Sm MemcpyPost m m' ∧ m'.df = false)

variable {rt : Runtime}

theorem _root_.ProverAsm.Contract.Commit.Merkle.OnceInitSpec.toR {Sr : Nat} (h : OnceInitSpec rt Sr) :
    OnceR rt σ0 S m0 st np first xs (step1 Host.exe) Sr :=
  fun n m hm _ _ ↦ h σ0 n none m hm

theorem _root_.ProverAsm.Statement.Keccak.LeafHashSpec.toR {Sl : Nat} (h : LeafHashSpec Sl) :
    LeafR σ0 S m0 st np first xs (step1 Host.exe) Sl :=
  fun m hm ↦ h m hm.1

theorem _root_.ProverAsm.Statement.Keccak.HashManySpec.toAbsorbR {Sh : Nat} (h : HashManySpec Sh) :
    HashManyR σ0 S m0 st np first xs (step1 Host.exe) Sh :=
  fun m hm ↦ h m hm.1

theorem _root_.ProverAsm.Runtime.MemcpySpec.toR {Sm : Nat} (h : MemcpySpec Sm) :
    MemcpyR σ0 S m0 st np first xs (step1 Host.exe) Sm :=
  fun m hm ↦ h m ⟨hm.1, hm.2.1, hm.2.2.1⟩

/-- `hash_many_from_state_uninit`'s confined contract under `SegStepIn` within sets holding `absorb`'s
accesses. -/
theorem _root_.ProverAsm.Keccak.X64.HashManySpecIn.toAbsorbR {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, absorbRd σ0 S m0 st np first xs q → Rd q) (hWr : ∀ q, absorbWr σ0 S m0 st np first xs q → Wr q)
    {Sh : Nat} (h : HashManySpecIn Sh) : HashManyR σ0 S m0 st np first xs (SegStepIn Host.exe rt Rd Wr) Sh :=
  fun m ⟨hm, h1, h2⟩ ↦ (h.specR (rt := rt) m ⟨hm, fun q hq ↦ hRd q (h1 q hq), fun q hq ↦ hWr q (h2 q hq)⟩).of_imp
    fun _ _ h ↦ .inl h

/-- `memcpy`, one `LeafCallIn` step, under `SegStepIn` within sets holding `absorb`'s accesses. -/
theorem memcpyR_segIn {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, absorbRd σ0 S m0 st np first xs q → Rd q)
    (hWr : ∀ q, absorbWr σ0 S m0 st np first xs q → Wr q) {Sm : Nat} :
    MemcpyR σ0 S m0 st np first xs (SegStepIn Host.exe rt Rd Wr) Sm :=
  fun m ⟨h1, h2, h3, h4, h5⟩ ↦ (memcpy_specR (rt := rt) (Rd := Rd) (Wr := Wr) m
    ⟨h1, h2, h3, fun q hq ↦ hRd q (h4 q hq), fun q hq ↦ hWr q (h5 q hq)⟩).of_imp fun _ _ h ↦ .inl h

end

/-! ## Coverage -/

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- The regions of a cut before the claim (`rs3`): the frame, the builder, `memcpy`'s slot. -/
theorem rs3_regions {X : BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtF k m0 fsz σ0 S X c P g s) (hrs : c.rs = rs3)
    (hl : c.S.labels.lookup (gotLabel "memcpy") = some 2) {d : MachineData} :
    (c.envAt k g d).regions =
      [(rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg m0 .rdi, 328), (gotAddr "memcpy", 8)] := by
  show c.rs.map (fun p => (g p.1, p.2)) = _
  rw [hrs, show rs3 = [(17, fsz + 8), (5, 328), (18, 8)] from rfl]
  simp only [List.map_cons, List.map_nil]
  rw [base17 hA, show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi,
    got_ghost hA (r := 2) (by rw [hrs]; rfl) hl]

/-- A byte of the frame is a byte of `absorb`'s stack. -/
theorem frame_scratchRet (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S) {i : Nat}
    (hi : i < fsz + 8) : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i) := by
  have hfr := frame_byte (apre_rt h) hS hi
  have := stack_facts (apre_rt h)
  exact frame_stack (apre_rt h) hS (by rw [hfr]; omega) (by rw [hfr]; omega)

/-- **Coverage**: at a cut whose regions are the frame, the builder (read-only) and `memcpy`'s GOT slot
(`rs3`), each region is within `absorb`'s accesses. -/
theorem cut_in (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S)
    {X : BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtF k m0 fsz σ0 S X A P g s) (hrs : A.rs = rs3) (hro : A.ro = [1, 2])
    (hl : A.S.labels.lookup (gotLabel "memcpy") = some 2) :
    A.In (absorbRd σ0 S m0 st np first xs) (absorbWr σ0 S m0 st np first xs) g := by
  intro r b n hb i hi
  have hreg : A.regions g =
      [(rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg m0 .rdi, 328), (gotAddr "memcpy", 8)] :=
    rs3_regions hA hrs hl (d := s.data)
  rw [hreg] at hb
  match r, hb with
  | 0, hb =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hs := frame_scratchRet h hS hi
    exact ⟨.inl (.inl hs), fun _ ↦ .inl hs⟩
  | 1, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨.inr (.inl (inRange_base_add hi)), fun h ↦ (h (by rw [hro]; decide)).elim⟩
  | 2, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨.inr (.inr (.inr (.inr (.inr ⟨"memcpy", by decide, inRange_base_add hi⟩)))),
      fun h ↦ (h (by rw [hro]; decide)).elim⟩
  | _ + 3, hb => simp at hb

/-- **Coverage up to the claim's initialization**: at a cut whose regions are the frame, the builder
(writable) and `memcpy`'s GOT slot, each region is within `absorbRd` and `absorbWr0`. -/
theorem cut_in0 (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S)
    {X : BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtF k m0 fsz σ0 S X A P g s) (hrs : A.rs = rs3) (hro : A.ro = [2])
    (hl : A.S.labels.lookup (gotLabel "memcpy") = some 2) :
    A.In (absorbRd σ0 S m0 st np first xs) (absorbWr0 σ0 S m0 st np first xs) g := by
  intro r b n hb i hi
  have hreg : A.regions g =
      [(rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg m0 .rdi, 328), (gotAddr "memcpy", 8)] :=
    rs3_regions hA hrs hl (d := s.data)
  rw [hreg] at hb
  match r, hb with
  | 0, hb =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hs := frame_scratchRet h hS hi
    exact ⟨.inl (.inl hs), fun _ ↦ .inl (.inl hs)⟩
  | 1, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨.inr (.inl (inRange_base_add hi)), fun _ ↦ .inr (inRange_base_add hi)⟩
  | 2, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨.inr (.inr (.inr (.inr (.inr ⟨"memcpy", by decide, inRange_base_add hi⟩)))),
      fun h ↦ (h (by rw [hro]; decide)).elim⟩
  | _ + 3, hb => simp at hb

end

/-! ## A call that may stop, under any step relation -/

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- **`At2.callS` under any step relation `tr`**: the callee's run under `tr` returns in its contract or
reaches `Stp`. -/
theorem _root_.NativeRustcX64.Sym.Cfg.At2.callSR {tr : MachineState → (MachineState → Prop) → Prop}
    {Stp : MachineState → Prop} (hA : At2 k m0 fsz Out H A P g st) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    {Qc : MachineData → MachineData → Prop}
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually tr (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data)
    (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {cp : List (Nat × Nat × Nat)} {Rc : BitVec 64 → Prop}
    (hok : callOk2 σ res resM A B p S lim clim cp = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) Out m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get?
        ((B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base c.1 +
          BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data Out B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat <
          q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ H g a →
        InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          H' (gC σ res resM (A.envAt k g st.data) st2.data) a ∨ Out a ∨ Unm m0 a) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually tr (fun st2 => At2 k m0 fsz Out H' B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2 ∨
      Stp st2) st1 :=
  call_leafSR hpc hspec hPc (fun _ hpc2 hsp2 hq =>
    .done _ (.inl (At2.call_result hA hm hi hok hpc2 hsp2 hq hB))) fun _ h => .done _ (.inr h)

end

end

end ProverAsm.Commit.X64.Absorb
