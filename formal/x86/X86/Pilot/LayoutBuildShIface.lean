module

public import X86.Pilot.LayoutBuildTurnIface
public import X86.Code.F.New_call_16

/-!
# `cpu::layout::build`: `SharedOk`'s interface

The shared columns (block 102 to 127, directives 558 to 722), split at the memory columns' dispatch (`New_call_16`,
`CellsTask`) so that dispatch is one part, joined by `sharedOk_of`:

- `ShFreeOk` (558 to 562): `free` of the outputs when `nrows ≠ 0`;
- `ShChkOk` (562 to the `callq` at 707): the memory columns `0, 1, 2` checked distinct and below `ncol`, their
  windows' lengths the cells (`Checks.mem`), their chunk views (`(ptr, 4096, cells, nChunks cells)` at 432), the
  blocks `nb = min (nChunks cells, 128)` at 120, the closure at 264;
- `CellsOk` (707 to 708): `dispatch(nb, New_call_16, &closure)`, the memory columns written;
- `CountsOk` (708 to 722): `dispatch(len, New_call_11, &closure)` (`FillCounts`), column 3 written.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel
open X86.Code.F.Layout_build (code b102Offset b127Offset)

@[expose] public section

/-- The memory columns' chunks and the dispatch's blocks. -/
def nCe (m : MachineData) : Nat := nChunks (cells m)
def nbCe (m : MachineData) : Nat := min (nCe m) 128

section
variable [AllocModel] [XHost]

/-- The frame's words at the cells' dispatch: the closure (264: `&()`, `&nChunks`, `&nb`, `&(views, &mem, &gpow)`, 1),
the captures at 136 (the views at 432, the execution's pointer at 104, `g_powers`' vector at 368), `nb` at 120, the
chunk count at 648, each view `(ptr, 4096, cells, nChunks)` at `432 + 32 k` (its pointer, the window's, in `At707`). -/
noncomputable def LCe (m : MachineData) : List (Nat × BitVec 64) :=
  [(264, F m + BitVec.ofNat 64 15), (272, F m + BitVec.ofNat 64 648), (280, F m + BitVec.ofNat 64 120),
    (288, F m + BitVec.ofNat 64 136), (296, 1#64), (136, F m + BitVec.ofNat 64 432),
    (144, F m + BitVec.ofNat 64 104), (104, execP m), (112, F m + BitVec.ofNat 64 368),
    (120, BitVec.ofNat 64 (nbCe m)), (648, BitVec.ofNat 64 (nCe m))] ++
  (List.range 3).flatMap fun k => [(440 + 32 * k, 4096#64), (448 + 32 * k, BitVec.ofNat 64 (cells m)),
    (456 + 32 * k, BitVec.ofNat 64 (nCe m))]

/-- **After `free` of the outputs** (directive 562). -/
structure At562 (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 562)
  rsp : rspOf st.data = F m
  fw : WordsAt st.data.dmem (F m) (fws m B)
  cols : ColsP (DoneB 6) V m st.data.dmem B
  bd : BodyF D V m B st.data

/-- **At the cells' dispatch** (the `callq` at 707): RDI `nb`, RSI `New_call_16`, RDX and RBX the closure, R12 1,
R13 the views, R14 `g_powers`' vector; the frame's words `LCe`, each view's pointer its window's. -/
structure At707 (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 707)
  rsp : rspOf st.data = F m
  rdi : reg st.data .rdi = BitVec.ofNat 64 (nbCe m)
  rsi : reg st.data .rsi = (Labels.label X86.Code.F.New_call_16.sym).toBitVec
  rdx : reg st.data .rdx = F m + BitVec.ofNat 64 264
  rbx : reg st.data .rbx = F m + BitVec.ofNat 64 264
  r12 : reg st.data .r12 = 1#64
  r13 : reg st.data .r13 = F m + BitVec.ofNat 64 432
  r14 : reg st.data .r14 = F m + BitVec.ofNat 64 368
  df : st.data.df = false
  fw : WordsAt st.data.dmem (F m) (fws m B ++ LCe m)
  vp : ∀ c < 3, word st.data.dmem (F m + BitVec.ofNat 64 (432 + 32 * c)) =
    word st.data.dmem (B.Wp + BitVec.ofNat 64 (16 * c))
  cols : ColsP (DoneB 6) V m st.data.dmem B
  bd : BodyF D V m B st.data

/-- **The memory columns written** (directive 708): RBX the closure, R12 1, R13 the views, R14 `g_powers`' vector. -/
structure At708 (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 708)
  rsp : rspOf st.data = F m
  rbx : reg st.data .rbx = F m + BitVec.ofNat 64 264
  r12 : reg st.data .r12 = 1#64
  r13 : reg st.data .r13 = F m + BitVec.ofNat 64 432
  r14 : reg st.data .r14 = F m + BitVec.ofNat 64 368
  fw : WordsAt st.data.dmem (F m) (fws m B)
  cols : ColsP (fun c => c < 3 ∨ DoneB 6 c) V m st.data.dmem B
  bd : BodyF D V m B st.data

/-! ## The parts -/

variable (D : Nat) (TP : MachineData → Prop) (V : Vals) (k : Nat)

/-- **`free` of the outputs** (558 to 562). -/
def ShFreeOk : Prop := ∀ m B st, Pre D TP m → At102 D V k m B st → Eventually stepX (At562 D V k m B) st

/-- **The memory columns' checks and chunk views** (562 to 707). -/
def ShChkOk : Prop := ∀ m B st, Pre D TP m → At562 D V k m B st → Eventually stepX (At707 D V k m B) st

/-- **The cells' dispatch** (707 to 708). -/
def CellsOk : Prop := ∀ m B st, Pre D TP m → At707 D V k m B st → Eventually stepX (At708 D V k m B) st

/-- **The bytecode counters' dispatch** (708 to 722). -/
def CountsOk : Prop := ∀ m B st, Pre D TP m → At708 D V k m B st → Eventually stepX (At127 D V k m B) st

variable {D TP V k}

/-- **`SharedOk`** from its parts. -/
theorem sharedOk_of (h1 : ShFreeOk D TP V k) (h2 : ShChkOk D TP V k) (h3 : CellsOk D TP V k)
    (h4 : CountsOk D TP V k) : SharedOk D TP V k := fun m B st hpre h =>
  (h1 m B st hpre h).bind fun st h => (h2 m B st hpre h).bind fun st h => (h3 m B st hpre h).bind fun st h =>
    h4 m B st hpre h

end

end

end X86.Pilot.LayoutBuild
