module

public import X86.Pilot.BSModel
public import X86.Auto.ETSDefs
public import X86.Pilot.BSWalks
public import X86.Pilot.FromIter4Defs
public import X86.Pilot.RustAlloc
public import X86.Pilot.DispatchInline
public import X86.Pilot.FromElemZ
public import X86.Pilot.GrowNNReserve
public import X86.Cfg.Tac2

/-!
# `deferred::bytecode_sums`: the cuts, the steps, the composition

The callees (`Calls`), the frame (`B m`, 232 bytes below the return address: RSP is `B m + 16` past the prologue,
the pushes at 184..232), the cuts before any call: the point's scan (`C14`: coordinates `< i` zero; `C17`: about to
read coordinate `i`), the zero point's branch (`Z154`), the nonzero point's (`N22`). The steps (`Steps`): the entry,
the scan's two walks, each branch to the return; `spec_of_steps` composes them.

`dispatch` runs the task `New_call_15` (`NC15Model`), which allocates its accumulators, so the contract is
`DispatchAlloc.ADispatchSpecI` (single-thread, from the inline entry), whose tasks must keep the registry's entries
(`RegKept`, `NC15Model.Post`'s `RK`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums_ccb8c562
open X86.Pilot.BSWalks

@[expose] public section

def eqL : Label := X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.sym
def fiL : Label := X86.Code.F.From_iter_d085f9ef.sym
def raL : Label := X86.Code.F.Rustc_rust_alloc_f38707ec.sym
def taskL : Label := X86.Code.F.New_call_28e09140.sym
def feL : Label := X86.Code.F.From_elem_454346b3.sym
def rs2L : Label := X86.Code.F.Reserve_7affa5a9.sym
def rs3L : Label := X86.Code.F.Reserve_b721962b.sym
def tmL : Label := X86.Code.F.Try_map_d5110cf3.sym

section
variable [XHostV] [AllocModel]

/-- `New_call_15`'s postcondition with the registry's effect. -/
def TaskPost (m m' : MachineData) : Prop := NC15Model.Post m m' ∧ DispatchAlloc.RegKept m m'

/-- **The callees' contracts**: `dispatch`'s for allocating families (`D` its frames' stack), the task's with the
registry's effect, the proved ones as their program theorems state them, libc's allocator succeeding. -/
structure Calls (D : Nat) : Prop where
  eq : Spec (Labels.label eqL) X86.Auto.ETS.Pre X86.Auto.ETS.Post
  fi : Spec (Labels.label fiL) FromIter4.Pre FromIter4.Post
  ra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)
  dsp : DispatchAlloc.ADispatchSpecI D
  task : Spec (Labels.label taskL) NC15Model.Pre TaskPost
  fe : Spec (Labels.label feL) FromElemZ.Pre FromElemZ.Post
  rs2 : Spec (Labels.label rs2L) (Reserve.PreNN 8 16) (Reserve.Post 8 16)
  rs3 : Spec (Labels.label rs3L) (Reserve.PreNN 8 16) (Reserve.Post 8 16)
  tm : Spec (Labels.label tmL) ReduceMap.Pre ReduceMap.Post
  mal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)
  fr : Spec (Labels.label "free") FreePre FreePost

/-! ## The frame -/

/-- The frame's base (region 0 of the walks): 232 bytes below the return address. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 232

/-- The caller's words: the six pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(184, reg m .rbx), (192, reg m .r12), (200, reg m .r13), (208, reg m .r14), (216, reg m .r15),
    (224, reg m .rbp), (232, word m.dmem (rspOf m))]

/-- **What every cut before the first call keeps**: RSP, the caller's words, nothing written outside the frame, the
arguments in R12 (`table.len()`), R13 (`out`), R15 (`table`), RCX and R8 (`point`). -/
structure Fix (m : MachineData) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 16
  cf : CallFrame m (B m) (ws m) d
  fr : SameOutside m.dmem d.dmem (InRange (B m) 232)
  r12 : d.regs.get64 .r12 = m.regs.get64 .rdx
  r13 : d.regs.get64 .r13 = m.regs.get64 .rdi
  r15 : d.regs.get64 .r15 = m.regs.get64 .rsi
  rcx : d.regs.get64 .rcx = m.regs.get64 .rcx
  r8 : d.regs.get64 .r8 = m.regs.get64 .r8

/-! ## The cuts -/

/-- The scan's head (14): coordinates `< i` zero; RDX coordinate `i`, RAX the bytes left. -/
structure C14 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 14)
  fx : Fix m st.data
  le : i ≤ pN m
  z : ∀ j < i, ZeroAt m j
  rdx : st.data.regs.get64 .rdx = pP m + BitVec.ofNat 64 (16 * i)
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (16 * (pN m - i))

/-- About to read coordinate `i` (17). -/
structure C17 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 17)
  fx : Fix m st.data
  lt : i < pN m
  z : ∀ j < i, ZeroAt m j
  rdx : st.data.regs.get64 .rdx = pP m + BitVec.ofNat 64 (16 * i)
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (16 * (pN m - i))

/-- The zero point's branch (154). -/
structure Z154 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 154)
  fx : Fix m st.data
  z : AllZero m

/-- The nonzero point's branch (22). -/
structure N22 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 22)
  fx : Fix m st.data
  nz : ¬AllZero m

/-! ## The steps -/

variable (k D : Nat)

/-- **The entry** (0 to 14): the pushes, the arguments moved. -/
def EntryOk : Prop := Placed code k → ∀ m, Pre D m → Eventually stepX (C14 k m 0) ⟨m, Host.addrOf k⟩

/-- **The scan's test** (14 to 17 or 154). -/
def ScanOk : Prop := Placed code k → ∀ m, Pre D m → ∀ i st, C14 k m i st →
  Eventually stepX (fun st' => C17 k m i st' ∨ Z154 k m st') st

/-- **The scan's read** (17 to 14 or 22). -/
def ReadOk : Prop := Placed code k → ∀ m, Pre D m → ∀ i st, C17 k m i st →
  Eventually stepX (fun st' => C14 k m (i + 1) st' ∨ N22 k m st') st

/-- **The zero point's branch** (154 to the return): `malloc`, `reserve`, the copy of the first row. -/
def ZeroOk : Prop := Placed code k → Calls D → ∀ m, Pre D m → ∀ st, Z154 k m st → Eventually stepX (Done D m) st

/-- **The nonzero point's branch** (22 to the return): `eq_table_serial`, the weights (`from_iter`, `free`), the
blocks' slots (`__rust_alloc`), `dispatch`, the accumulator (`from_elem`), the XOR of the blocks (`free`s), the
result (`__rust_alloc`, `reserve`, `try_map`), the frees. -/
def NonzeroOk : Prop := Placed code k → Calls D → ∀ m, Pre D m → ∀ st, N22 k m st → Eventually stepX (Done D m) st

/-- **The steps left**, together. -/
structure Steps : Prop where
  entry : EntryOk k D
  scan : ScanOk k D
  read : ReadOk k D
  zero : ZeroOk k D
  nonzero : NonzeroOk k D

/-! ## The composition -/

variable {k D}

/-- **The scan**: from its head, to one of the branches. -/
theorem scanLoop (hs : ScanOk k D) (hr : ReadOk k D) (hp : Placed code k) {m : MachineData} (hpre : Pre D m)
    {i : Nat} {st : MachineState} (h : C14 k m i st) :
    Eventually stepX (fun st' => Z154 k m st' ∨ N22 k m st') st :=
  Sym.loop (Q := fun st' => Z154 k m st' ∨ N22 k m st') (fun r st => ∃ i, r = pN m + 1 - i ∧ C14 k m i st)
    (fun _ st ⟨i, hr', hi⟩ => Eventually.bind (hs hp m hpre i st hi) fun st1 h1 => h1.elim
      (fun h17 => Eventually.mono (hr hp m hpre i st1 h17) fun st2 h2 => h2.elim
        (fun h14 => .inr ⟨_, by have := h17.lt; have := h14.le; omega, i + 1, rfl, h14⟩)
        fun hn => .inl (.inr hn))
      fun hz => .done _ (.inl (.inl hz)))
    ⟨i, rfl, h⟩

/-- **The contract from the steps.** -/
theorem spec_of_steps (hp : Placed code k) (hc : Calls D) (hs : Steps k D) :
    Spec (Host.addrOf k) (Pre D) (Post D) := by
  intro m hpre
  refine Eventually.bind (hs.entry hp m hpre) fun st1 h1 => ?_
  refine Eventually.bind (scanLoop hs.scan hs.read hp hpre h1) fun st2 h2 => ?_
  exact h2.elim (fun hz => hs.zero hp hc m hpre st2 hz) fun hn => hs.nonzero hp hc m hpre st2 hn

end

end

end X86.Pilot.BS
