module

public import X86.Pilot.LayoutBuildTurnIface
public import X86.Pilot.NC7Model
public import X86.Code.F.New_call_7

/-!
# `cpu::layout::build`: `FinOk`'s interface

`keccak::place`, the frees and the result (block 127 to the return, directives 722 to 856), split at
`run_blocks`' dispatch (`New_call_7`, which allocates each block's output) so that dispatch is one part, joined by
`finOk_of`:

- `FinPreOk` (722 to the `callq` at 780): `n_log` (`lzcnt`), the checks (`1 << n_log ≥ nrows`, `q_keccak`'s window
  `50 << n_log` long), the reduction's shape words, the blocks' inputs `(0, I, nrows)` at 432, `keep` false at 240,
  `malloc(24 held)` for the blocks' slots `T7` (or 8 when `held = 0`), the closure at 264;
- `Nc7Ok` (780 to 781): `dispatch(held, New_call_7, &closure)`, each slot `g` a `Vec` of `outLen 12 false` words, its
  block fresh, holding `run_block`'s output for block `g`;
- `FinPostOk` (781 to the return): `dispatch` of `New_call_8` (`commit_states`, `q_keccak`'s committed states), the
  slots' blocks and `T7` freed, the inputs and the windows freed, the result's words, `memcpy` of the layout, `free`
  of `g_powers`' buffer, the pops.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC7Model
open X86.Code.F.Layout_build (code b127Offset)

@[expose] public section

/-- `run_blocks`' inputs: the KECCAK rows' input lanes. -/
def inpL (V : Vals) (m : MachineData) : Lanes := rows (fun j => V.inp (j / 25) (j % 25)) (nrows m)

/-- Its blocks, its output's length (depth 12, `keep` false). -/
def nHeld (m : MachineData) : Nat := held (nrows m) (nLog (nrows m))
def oLen : Nat := outLen depth false

section
variable [AllocModel] [XHost]

/-- The frame's words at `run_blocks`' dispatch: the shape `(n_log, 12, 2)` at 392, the inputs `(0, I, nrows)` at
432, the slots' vector `(held, T7)` at 136, the closure (264: `&depth`, `&inputs`, `&keep`, `T7`). -/
def LFn (m : MachineData) (B : Bufs) (T7 : BitVec 64) : List (Nat × BitVec 64) :=
  [(392, BitVec.ofNat 64 (nLog (nrows m))), (400, 12#64), (408, 2#64), (432, 0#64), (440, B.I),
    (448, BitVec.ofNat 64 (nrows m)), (136, BitVec.ofNat 64 (nHeld m)), (144, T7), (264, F m + BitVec.ofNat 64 400),
    (272, F m + BitVec.ofNat 64 432), (280, F m + BitVec.ofNat 64 240), (288, T7)]

/-- **At `run_blocks`' dispatch** (the `callq` at 780): RDI and RBX `held`, RSI `New_call_7`, RDX and R14 the closure,
R12 `1 << n_log`, R13 and RBP `q_keccak`'s window, R15 `n_log`; `keep`'s byte 0 at 240; the slots' buffer `T7` owned,
apart from the others. -/
structure At780 (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (T7 : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 780)
  rsp : rspOf st.data = F m
  rdi : reg st.data .rdi = BitVec.ofNat 64 (nHeld m)
  rsi : reg st.data .rsi = (Labels.label X86.Code.F.New_call_7.sym).toBitVec
  rdx : reg st.data .rdx = F m + BitVec.ofNat 64 264
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nHeld m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (2 ^ nLog (nrows m))
  r13 : reg st.data .r13 = wptr m B 4
  rbp : reg st.data .rbp = BitVec.ofNat 64 (slots * steps m)
  r14 : reg st.data .r14 = F m + BitVec.ofNat 64 264
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nLog (nrows m))
  df : st.data.df = false
  fw : WordsAt st.data.dmem (F m) (fws m B ++ LFn m B T7)
  keep : st.data.dmem.get? (F m + BitVec.ofNat 64 240) = some 0
  cols : ColsP (fun c => c < 4 ∨ DoneB 6 c) V m st.data.dmem B
  bd : BodyF D V m B st.data
  t7 : Own m st.data.dmem T7 (24 * nHeld m)
  t7d : Disj (B.listF m ++ [(T7, 24 * nHeld m)])

/-- The slots' blocks. -/
def blks (sp : Nat → BitVec 64) (n : Nat) : List (BitVec 64 × Nat) := (List.range n).map fun g => (sp g, 8 * oLen)

/-- **The blocks run** (directive 781): the registers as at 780 but RDI, RSI, RDX; slot `g` `(oLen, sp g, oLen)`, its
block owned, holding `run_block`'s output for block `g`; the blocks apart from each other and the buffers. -/
structure At781 (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (T7 : BitVec 64) (sp : Nat → BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 781)
  rsp : rspOf st.data = F m
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nHeld m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (2 ^ nLog (nrows m))
  r13 : reg st.data .r13 = wptr m B 4
  rbp : reg st.data .rbp = BitVec.ofNat 64 (slots * steps m)
  r14 : reg st.data .r14 = F m + BitVec.ofNat 64 264
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nLog (nrows m))
  fw : WordsAt st.data.dmem (F m) (fws m B ++ LFn m B T7)
  keep : st.data.dmem.get? (F m + BitVec.ofNat 64 240) = some 0
  cols : ColsP (fun c => c < 4 ∨ DoneB 6 c) V m st.data.dmem B
  bd : BodyF D V m B st.data
  t7 : Own m st.data.dmem T7 (24 * nHeld m)
  sl : ∀ g < nHeld m, word st.data.dmem (T7 + BitVec.ofNat 64 (24 * g)) = BitVec.ofNat 64 oLen ∧
    word st.data.dmem (T7 + BitVec.ofNat 64 (24 * g + 8)) = sp g ∧
    word st.data.dmem (T7 + BitVec.ofNat 64 (24 * g + 16)) = BitVec.ofNat 64 oLen ∧
    ∀ j < oLen, word st.data.dmem (sp g + BitVec.ofNat 64 (8 * j)) = outWord depth (inpL V m) g false j
  so : ∀ g < nHeld m, Own m st.data.dmem (sp g) (8 * oLen)
  sd : Disj (B.listF m ++ (T7, 24 * nHeld m) :: blks sp (nHeld m))

/-! ## The parts -/

variable (D : Nat) (TP : MachineData → Prop) (V : Vals) (k : Nat)

/-- **`n_log`, the checks, the slots' buffer** (722 to 780). -/
def FinPreOk : Prop :=
  ∀ m B st, Pre D TP m → At127 D V k m B st → Eventually stepX (fun st' => ∃ T7, At780 D V k m B T7 st') st

/-- **`run_blocks`' dispatch** (780 to 781). -/
def Nc7Ok : Prop :=
  ∀ m B T7 st, Pre D TP m → At780 D V k m B T7 st → Eventually stepX (fun st' => ∃ sp, At781 D V k m B T7 sp st') st

/-- **`commit_states`, the frees, the result** (781 to the return). -/
def FinPostOk : Prop :=
  ∀ m B T7 sp st, Pre D TP m → At781 D V k m B T7 sp st → Eventually stepX (Ret D V m) st

variable {D TP V k}

/-- **`FinOk`** from its parts. -/
theorem finOk_of (h1 : FinPreOk D TP V k) (h2 : Nc7Ok D TP V k) (h3 : FinPostOk D TP V k) : FinOk D TP V k :=
  fun m B st hpre h => (h1 m B st hpre h).bind fun st ⟨T7, h⟩ => (h2 m B T7 st hpre h).bind fun st ⟨sp, h⟩ =>
    h3 m B T7 sp st hpre h

end

end

end X86.Pilot.LayoutBuild
