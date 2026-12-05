/-
  Rv64mcFaithful.ProofF.Main.Parts

  **The parts layer of `main`'s proof** (`Rv64mc.GenF.Main`, `maps/main.md`): the entry `Ent`, the state `At`, the
  continuations `From`, `Stops`, `Rets`, the run's fixed facts `Fx`, the frozen callees `Callees`, what every part
  may use `Ok`, and the heads `K…`: every state at a cut of `Main/Cut.lean` is total from its label. Label `N` of the
  template is instruction `2 N` of its body.

  **The frame.** `MainC`'s precondition asks nothing of the allocator (`main` runs `Heap::init` itself), so `main`'s
  entry has no `HeapPre` and `Layout.Frame.Ctx` (whose `hheap` is a `HeapPre` at entry) does not apply. `Fx` keeps
  `Ctx`'s other facts under the same names: the template, the image's allocator, `sp = top - 0x1a0`, the stack below
  `top`, its alignment and the windows at entry; with the link, `ALLOCATOR`'s address, the two static words `main`
  loads (the stream's and the paths' capacity bounds), the stack need and the precondition.

  **The boundary at 400.** No frozen cut sits at label 400, where the openings' loop ends (or is skipped, with no
  phase) and the leftover test runs. `X400` is the phases' cut `M3P` with every phase read (`acc.length = nph`): the
  boundary between the openings' part (P3) and the call's part (P4), not a frozen statement.

  **Obligations.** `NewFits` and `WalkFits` are the budget facts the calls at 37 and 413 need (room for
  `Bytecode::new` on the fresh heap and its drift within `newShare`; `walk`'s allowance within `decodeP`). They are
  stated here and proved in `Main/P1Budget.lean` and `Main/P4Budget.lean`, which the safety parts do not import.

  ## Main definitions

  * `Ent`, `At`, `From`, `Stops`, `Rets`, `Fx`, `Callees`, `Ok`, `X400`, `NewFits`, `WalkFits`
  * the heads `K38`, `K123`, `K173`, `K202`, `K228`, `K286`, `K400`, `K414`, `K452`, `K467`, `K524`, `K537`, `K577`

  ## Main results

  * `fx_of_pre`: `Fx` from the entry's precondition
-/

import Rv64mcFaithful.ProofF.Main.Cut
import Rv64mcFaithful.ProofF.BytecodeNew.Cut
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mc.GenF.Tmpl.Main
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.Budget Rv64mc.MainDecode
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.BytecodeNew (NewContract newP newD)
open Rv64mc.ProofF.Walk (WalkC)
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)

/-! ## The entry, the states, the continuations -/

/-- **`main`'s entry**: the program and `main`'s index, the continuation's goal `Q`, the frame it returns to, the
entry's registers and memory, the input words. -/
structure Ent where
  env : EnvH
  p : Lprog (Op Reg) Reg
  i : Nat
  Q : State rvIsa → Prop
  ret : Word
  top : Word
  rest : List Frame
  R0 : Reg → Word
  m0 : MachineState
  words : List Word

/-- `main`'s stack pointer, `Cut.spOf` of the entry's registers. -/
abbrev Ent.sp (V : Ent) : Word := spOf V.R0

/-- **The state at instruction `pc` of `main`**, with registers `r` and memory `M`. -/
abbrev At (V : Ent) (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total V.p stmtCtx (WinOk V.p) V.Q ⟨⟨V.i, pc, V.ret, V.top⟩ :: V.rest, r, M⟩

/-- **Every state at the cut `C`, with any live set, is total from `pc`.** -/
def From (V : Ent) (C : List Hole → (Reg → Word) → MachineState → Prop) (pc : Nat) : Prop :=
  ∀ lv r M, C lv r M → At V pc r M

/-- **The stop continuation** `MainC` gives: `MainStopC`. -/
def Stops (V : Ent) : Prop :=
  ∀ fr st r' m', MainStopC V.env V.words V.R0 V.m0 r' m' →
    rvIsa.accept V.p stmtCtx ⟨fr :: st, r', m'⟩ → V.Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `MainC` gives: `MainPostC`, the frame `HeapW env [] []`. -/
def Rets (V : Ent) : Prop :=
  ∀ r' m', HoldsTH.post V.env (MainPostC V.words) (HeapW V.env [] [] fun _ _ _ => False) V.ret V.top V.R0 V.m0
      r' m' →
    rvIsa.Total V.p stmtCtx (WinOk V.p) V.Q ⟨V.rest, r', m'⟩

/-- **The run's fixed facts**: the template at `V.i` and its link, the image's allocator and `ALLOCATOR`'s address
(16), the static words at `d_c8_d6dfd6bc` (the stream's capacity bound) and `d_c8_b47f51f3` (the paths'), the stack
need, the frame (`sp = top - 0x1a0`, `need` bytes of stack below `top`, `top` 16-aligned, the windows at entry), the
static data at entry, the precondition and the input bound. -/
structure Fx (V : Ent) (L : Link) (need : Nat) : Prop where
  hp : V.p[V.i]? = some (tmpl L)
  hL : L.WF V.p
  hae : V.env.alloc = AllocEnv.image
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  hd1 : (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo, 0x0555555555555555#64) ∈ V.env.data
  hd2 : (L.d_c8_b47f51f3.hi + L.d_c8_b47f51f3.lo, 0x0249249249249249#64) ∈ V.env.data
  needLe : GenF.Needs.Main ≤ need
  r0sp : V.R0 .x2 = V.top
  spN : V.sp.toNat + 0x1a0 = V.top.toNat
  stk : V.env.stackLimit.toNat + need ≤ V.top.toNat
  al : V.top.toNat % 16 = 0
  win : WindowsH V.env V.top V.m0
  static : V.env.Static V.m0
  pre : MainPreH V.words V.R0 V.m0
  len : V.words.length < maxDecodeWords

/-- **The frozen callees' contracts** (`maps/main.md` section 4), each at a stack need that fits below the frame
(`0x1a0` bytes) within `need`: `Bytecode::new` (`newContract_image`), `allocate_first_fit`, `deallocate`, `walk`
(`WalkC`), `capacity_overflow` and `halt`. -/
structure Callees (env : EnvH) (p : Lprog (Op Reg) Reg) (L : Link) (need : Nat) : Prop where
  new : ∃ n, NewContract env p L.new.idx n ∧ 0x1a0 + n ≤ need
  aff : AffSpecT env p L.allocateFirstFit.idx
  dealloc : ∃ n, DeallocSpecTC env p L.deallocate.idx n ∧ 0x1a0 + n ≤ need
  walk : ∃ n, WalkC env p L.walk.idx n ∧ 0x1a0 + n ≤ need
  capOvf : AbortsH env p L.capacityOverflow.idx 0
  halt : HaltH env p L.halt.idx

/-- **What every part may use**: the run's fixed facts, the frozen callees, the entry's `HoldsTH` precondition, the
stop and the return continuation. -/
structure Ok (V : Ent) (L : Link) (need : Nat) : Prop where
  fx : Fx V L need
  callees : Callees V.env V.p L need
  pre : HoldsTH.pre V.env need (MainPreH V.words) V.ret V.top V.R0 V.m0
  hstop : Stops V
  hk : Rets V

/-! ## The obligations the calls need (budget; proved apart) -/

/-- **Room for `Bytecode::new` on the fresh heap**, for every bytecode `main` can pass (fewer than `2^24` words), and
its drift within `newShare`'s charge (`Cut.newSpent`). -/
def NewFits : Prop :=
  ∀ ws : List Word, ws.length < maxDecodeWords →
    Room AllocEnv.image AllocEnv.image.bottom (newP ws) ∧ newD ws ≤ newSpent ws.length

/-- **`walk`'s allowance within `main`'s peak**: on a decodable input whose bytecode `Bytecode::new` prepares, what
decoding allocated (`phasesSpent` with every phase read) and `verifyBound` are within `decodeP`. -/
def WalkFits : Prop :=
  ∀ (words : List Word) (h : Head) (acc : List (List Opening)) (b : Model.BytecodeRust),
    decodeInput words = some (h.value acc) → newOf h.bytecode = some b →
    phasesSpent h acc.length acc + verifyBound ≤ decodeP words

/-! ## The boundary at 400 -/

variable (env : EnvH) (words : List Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole)
  (regs : Reg → Word) (m : MachineState)

/-- **Label 400, every phase read**: `M3P` at `acc.length = nph` (`s5` the phase count, `s11` the outer capacity,
`s0` the outer buffer, the stream at `s6`, `s8`, `s9`), the decoder at `.phase h 0 acc` with `s10` words left. -/
structure X400 (h : Head) (b : Model.BytecodeRust) (bbs bst bop : List Hole) (nph : Nat)
    (acc : List (List Opening)) : Prop where
  hd : Hd env words R0 m0 regs m h.bytecode h.publicInput b bbs
  stream : StreamAt regs m h bst
  idx : acc.length = nph ∧ regs .x21 = BitVec.ofNat 64 nph ∧ regs .x27 = BitVec.ofNat 64 nph
  outer : BufPre GenF.Layouts.Vec.byteSize PhaseAtH m (regs .x8) nph acc bop
  reader : ∃ pos, regs .x26 = BitVec.ofNat 64 (words.length - pos) ∧ pos ≤ words.length ∧
    Tracks words (.phase h 0 acc) (words.drop pos)
  heap : HeapM env live m (bbs ++ bst ++ bop) (phasesSpent h nph acc)

/-! ## The heads: every state at a cut is total (`pc = 2 label`) -/

/-- `M1`, label 38. -/
def K38 (V : Ent) : Prop := From V (fun lv r M => M1 V.env V.words V.R0 V.m0 lv r M) 76

/-- `M2`, label 123. -/
def K123 (V : Ent) : Prop :=
  ∀ bc pi b bbs bst acc k, From V (fun lv r M => M2 V.env V.words V.R0 V.m0 lv r M bc pi b bbs bst acc k) 246

/-- `M3P`, label 173. -/
def K173 (V : Ent) : Prop :=
  ∀ h b bbs bst bop nph acc, From V (fun lv r M => M3P V.env V.words V.R0 V.m0 lv r M h b bbs bst bop nph acc) 346

/-- `M3Q`, label 202. -/
def K202 (V : Ent) : Prop :=
  ∀ h b bbs bst bop bpa nph npa q,
    From V (fun lv r M => M3Q V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa nph npa q) 404

/-- `M3L`, label 228. -/
def K228 (V : Ent) : Prop :=
  ∀ h b bbs bst bop bpa bl nph npa q idx l w,
    From V (fun lv r M => M3L V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa bl nph npa q idx l w) 456

/-- `M3S`, label 286. -/
def K286 (V : Ent) : Prop :=
  ∀ h b bbs bst bop bpa bl bsb nph npa q idx leaf hs sacc,
    From V (fun lv r M => M3S V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa bl bsb nph npa q idx leaf hs sacc)
      572

/-- `X400`, label 400. -/
def K400 (V : Ent) : Prop :=
  ∀ h b bbs bst bop nph acc, From V (fun lv r M => X400 V.env V.words V.R0 V.m0 lv r M h b bbs bst bop nph acc) 800

/-- `M4`, label 414. -/
def K414 (V : Ent) : Prop :=
  ∀ bc pi pf b bbs pbs, From V (fun lv r M => M4 V.env V.words V.R0 V.m0 lv r M bc pi pf b bbs pbs) 828

/-- `M5P`, label 452, after phase `k`. -/
def K452 (V : Ent) (k : Nat) : Prop :=
  ∀ bc pi pf b bbs pbs bo later,
    From V (fun lv r M => M5P V.env V.words V.R0 V.m0 lv r M bc pi pf b bbs pbs bo k later) 904

/-- `M5Q`, label 467, after path `i` of phase `k`. -/
def K467 (V : Ent) (k i : Nat) : Prop :=
  ∀ bc pi pf b bbs pbs bo bp paths later,
    From V (fun lv r M => M5Q V.env V.words V.R0 V.m0 lv r M bc pi pf b bbs pbs bo bp k i paths later) 934

/-- `M5B`, label 524, after block `k`. -/
def K524 (V : Ent) (k : Nat) : Prop :=
  ∀ bc pi pf b o later, From V (fun lv r M => M5B V.env V.words V.R0 V.m0 lv r M bc pi pf b o k later) 1048

/-- `M5R`, label 537, after member `j` of block `k`. -/
def K537 (V : Ent) (k j : Nat) : Prop :=
  ∀ bc pi pf b o r' mems later,
    From V (fun lv r M => M5R V.env V.words V.R0 V.m0 lv r M bc pi pf b o r' k j mems later) 1074

/-- `M5V`, label 577. -/
def K577 (V : Ent) : Prop := ∀ bc pi pf b, From V (fun lv r M => M5V V.env V.words V.R0 V.m0 lv r M bc pi pf b) 1154

/-! ## The run's fixed facts from the precondition -/

/-- **`Fx` from the entry's precondition**: the frame's numbers, the stack, its alignment, the windows, the static
data and the precondition are `HoldsTH.pre`'s; the rest are the template's and the environment's. -/
theorem fx_of_pre {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64) (hn : GenF.Needs.Main ≤ need) (V : Ent)
    (hae : V.env.alloc = AllocEnv.image)
    (hd1 : (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo, 0x0555555555555555#64) ∈ V.env.data)
    (hd2 : (L.d_c8_b47f51f3.hi + L.d_c8_b47f51f3.lo, 0x0249249249249249#64) ∈ V.env.data)
    (hpi : V.p = p) (hi : V.i = i) (hlen : V.words.length < maxDecodeWords)
    (h : HoldsTH.pre V.env need (MainPreH V.words) V.ret V.top V.R0 V.m0) : Fx V L need := by
  obtain ⟨⟨⟨-, hr0⟩, hstk, hst, hpre, h16⟩, hW⟩ := h
  have hn' : 36688 ≤ need := hn
  have ht := hW.top_le
  have hsl := hW.stackLimit_ge
  have hsp : V.sp.toNat + 0x1a0 = V.top.toNat := by
    show (V.R0 .x2 - 0x1a0#64).toNat + 0x1a0 = V.top.toNat
    rw [hr0, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  exact ⟨by rw [hpi, hi]; exact hp, hpi ▸ hL, hae, hA, hd1, hd2, hn, hr0, hsp, hstk, h16, hW, hst, hpre, hlen⟩

end Rv64mc.ProofF.Main

/-- info: 'Rv64mc.ProofF.Main.fx_of_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Main.fx_of_pre
