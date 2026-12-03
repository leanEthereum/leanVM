/-
  Rv64mcFaithful.ProofF.Layout.Frame.Base

  **The frame kit shared by the layout functions' parts** (`tables`, `flushes_arith`): a function's entry `Ent` with
  its frame base `sp`, the state `At` and the stop `Stops` over it, the frame's layout `Lay` (its size `fs`, the
  scratch slots `[lo, hi)` that calls and stores may write, the frame invariant `Km` on memory, the saves and any
  slot of `sret`, and `Kr` on registers, any register of `sret`), the generic cut base `BaseG` (each function's `Base`
  is one, `Frame/Tables.lean`, `FlushesArith/Lemmas.lean`), and the run's fixed facts the lemmas read, `Ctx`. Then
  what every part shares: the frame's numbers, a window of frame slots as a run's write set, and what such a run
  keeps (`BaseG`, a `Form` or a `Flushes` at a slot outside it).

  ## Main definitions

  * `Ent`, `At`, `Stops`, `Lay`, `BaseG`, `Ctx`, `FW`

  ## Main results

  * `Ctx.fr`, `sl_toNat`, `sl_win`, `sl_nc`, `sl_al`, `fw_sl`, `fw_low`, `fw_out`, `blk_heap`, `blk_bd`, `fw_blk`
  * `base_keepW`, `base_keep`, `form_keepW`, `form_keep`, `flushes_keepW`, `flushes_keep`, `stops_mono`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Free

namespace Rv64mc.ProofF.Layout.Frame

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl)

/-! ## The entry, the layout, the base, the run's facts -/

/-- **A call's entry**: the program and the function's index, the continuation's goal `Q`, the frame it returns to,
the entry's registers and memory, the ghost live set and bound, and the frame's base `sp`. -/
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
  live : List Hole
  τ : Nat
  sp : Word

/-- **The state at instruction `pc` of the function**, with registers `r` and memory `M`. -/
abbrev At (V : Ent) (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total V.p stmtCtx (WinOk V.p) V.Q ⟨⟨V.i, pc, V.ret, V.top⟩ :: V.rest, r, M⟩

/-- **A part's stop**: `a0 = 2` without `Room` for `P` above `τ`. -/
def Stops (V : Ent) (P : Nat) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ ¬ Room V.env.alloc V.τ P →
    rvIsa.accept V.p stmtCtx ⟨fr :: st, r', m'⟩ → V.Q ⟨fr :: st, r', m'⟩

/-- **A frame's layout**: its size `fs`; the scratch slots `[lo, hi)`, the only ones a call's `Out` or a part's run
of stores may write; the frame invariant on memory `Km sp R0 M` (the saves, and `sret` where it is a slot), which
only the slots outside `[lo, hi)` determine; the one on registers `Kr R0 r` (`sret` where it is a register), which
only the callee-saved registers determine. -/
structure Lay where
  fs : Nat
  lo : Nat
  hi : Nat
  Km : Word → (Reg → Word) → MachineState → Prop
  Kr : (Reg → Word) → (Reg → Word) → Prop

/-- **What every cut says, for any frame**: `sp`, the frame invariants, the ghost heap, the memory written only where
`StepW` of the entry allows, the static data and the code. -/
structure BaseG (Λ : Lay) (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole)
    (τ D : Nat) (B : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop where
  hsp : r .x2 = sp
  km : Λ.Km sp R0 M
  kr : Λ.Kr R0 r
  heap : HeapAt env live τ D B M g lv
  frame : FrameW (StepW env live (sp + BitVec.ofNat 64 Λ.fs)) m0 M
  static : env.Static M
  code : M.code = m0.code

/-- **The run's fixed facts the lemmas read**: the function's code, the image's allocator, the frame (`sp + fs` is
the entry's stack top, `need` bytes of stack below it, aligned), the windows and the ghost allocator at entry, the
scratch slots within the frame, and the frame invariants kept by what keeps the slots and registers they read. -/
structure Ctx (Λ : Lay) (V : Ent) (need : Nat) (fd : Lfundef (Op Reg) Reg) : Prop where
  hp : V.p[V.i]? = some fd
  hae : V.env.alloc = AllocEnv.image
  top : V.sp + BitVec.ofNat 64 Λ.fs = V.top
  spN : V.sp.toNat + Λ.fs = V.top.toNat
  stk : V.env.stackLimit.toNat + need ≤ V.top.toNat
  fsn : Λ.fs ≤ need
  fs16 : Λ.fs % 16 = 0
  al : V.top.toNat % 16 = 0
  win : WindowsH V.env V.top V.m0
  hheap : HeapPre V.env.alloc V.live [] V.τ V.m0
  lohi : Λ.lo ≤ Λ.hi
  hifs : Λ.hi ≤ Λ.fs
  km : ∀ M M' : MachineState,
    (∀ o, o < Λ.fs → (o < Λ.lo ∨ Λ.hi ≤ o) → M'.getMem (sl V.sp o) = M.getMem (sl V.sp o)) →
    Λ.Km V.sp V.R0 M → Λ.Km V.sp V.R0 M'
  kr : ∀ r r' : Reg → Word, AbiRegs V.sp r r' → Λ.Kr V.R0 r → Λ.Kr V.R0 r'

variable {Λ : Lay} {V : Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg}

/-! ## The frame's numbers -/

/-- **The frame's numbers**: `sp + fs = top`, `need` bytes of stack below `top`, the frame within it, the stack
window. -/
theorem Ctx.fr (hC : Ctx Λ V need fd) : V.sp.toNat + Λ.fs = V.top.toNat ∧
    V.env.stackLimit.toNat + need ≤ V.top.toNat ∧ Λ.fs ≤ need ∧ V.top.toNat ≤ 0xc0000000 ∧
    0xa0000000 ≤ V.env.stackLimit.toNat :=
  ⟨hC.spN, hC.stk, hC.fsn, hC.win.top_le, hC.win.stackLimit_ge⟩

theorem sl_toNat (hC : Ctx Λ V need fd) {o : Nat} (ho : o < Λ.fs) : (sl V.sp o).toNat = V.sp.toNat + o := by
  have := hC.fr; exact toNat_add_ofNat (by omega)

/-- A frame slot is in the stack window. -/
theorem sl_win (hC : Ctx Λ V need fd) {o w : Nat} (ho : o + w ≤ Λ.fs) :
    inWindow (V.sp + BitVec.ofNat 64 o) w = true := by
  have hf := hC.fr
  have e : (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := toNat_add_ofNat (by omega)
  exact inWindow_iff.2 (by omega)

/-- A store into a frame slot hits no code. -/
theorem sl_nc (hC : Ctx Λ V need fd) {M : MachineState} (hc : M.code = V.m0.code) {o : Nat} (ho : o + 8 ≤ Λ.fs) :
    noCodeAt M (V.sp + BitVec.ofNat 64 o) 8 = true :=
  (hC.win.after hc).noCodeAt (sl_win hC ho) (by decide)

/-- A frame slot at an 8-aligned offset is 8-aligned. -/
theorem sl_al (hC : Ctx Λ V need fd) {o : Nat} (ho : o < Λ.fs) (h8 : o % 8 = 0) :
    (V.sp + BitVec.ofNat 64 o).toNat % 8 = 0 := by
  have := sl_toNat hC ho; have := hC.al; have := hC.fs16; have := hC.fr; unfold sl at *; omega

/-- The windows at the frame's `sp`, for a callee entered from it or a run of loads and stores. -/
theorem Ctx.winSp (hC : Ctx Λ V need fd) {M : MachineState} (hc : M.code = V.m0.code) : WindowsH V.env V.sp M :=
  (hC.win.after hc).callee (by have := hC.fr; omega)

/-! ## Windows of frame slots -/

/-- **The frame slots from `sp + lo` to `sp + hi`**, the write set of a run of stores into the frame. -/
def FW (V : Ent) (lo hi : Nat) (a : Word) : Prop := V.sp.toNat + lo ≤ a.toNat ∧ a.toNat < V.sp.toNat + hi

theorem fw_sl (hC : Ctx Λ V need fd) {lo hi o : Nat} (h1 : lo ≤ o) (h2 : o < hi) (h3 : hi ≤ Λ.fs) :
    FW V lo hi (V.sp + BitVec.ofNat 64 o) := by
  have := sl_toNat hC (o := o) (by omega); unfold sl at this; unfold FW; omega

theorem fw_low (hC : Ctx Λ V need fd) {lo hi : Nat} {M M' : MachineState} (h : FrameW (FW V lo hi) M M') {a : Word}
    (ha : a.toNat < V.env.stackLimit.toNat) : M'.getMem a = M.getMem a :=
  h a fun hw => by have := hC.fr; unfold FW at hw; omega

/-- A slot outside the window is kept. -/
theorem fw_out (hC : Ctx Λ V need fd) {lo hi o : Nat} {M M' : MachineState} (h : FrameW (FW V lo hi) M M')
    (ho : o < Λ.fs) (hw : o < lo ∨ hi ≤ o) : M'.getMem (sl V.sp o) = M.getMem (sl V.sp o) :=
  h _ fun hx => by have := sl_toNat hC ho; unfold FW at hx; omega

/-- **A block in use lies in the image's heap**, below `0x78000000`. -/
theorem blk_heap (hC : Ctx Λ V need fd) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {b : Hole} (hb : b ∈ lv) : b.addr + b.size ≤ 0x78000000 :=
  (alloc_block_bd hC.hae hA hb).2.1

/-- A block in use lies in the heap, 8-aligned, at least a header. -/
theorem blk_bd (hC : Ctx Λ V need fd) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {b : Hole} (hb : b ∈ lv) :
    0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 ∧ 16 ≤ b.size ∧ b.addr % 8 = 0 :=
  alloc_block_bd hC.hae hA hb

/-- A window of the frame misses every block in use. -/
theorem fw_blk (hC : Ctx Λ V need fd) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {lo hi : Nat} {b : Hole} (hb : b ∈ lv) (x : Word)
    (hx : x.toNat < b.addr + b.size) : ¬ FW V lo hi x := by
  have := blk_heap hC hA hb; have := hC.fr; unfold FW; omega

/-! ## What a run of stores into the frame keeps -/

/-- **`BaseG` is kept by stores into the scratch slots**, the registers' invariant given. -/
theorem base_keepW (hC : Ctx Λ V need fd) {D : Nat} {B : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    {g : LHeap} {lv : List Hole} {W : Word → Prop} (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf : FrameW W M M') (hW : ∀ x, W x → V.sp.toNat + Λ.lo ≤ x.toNat ∧ x.toNat < V.sp.toNat + Λ.hi)
    (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) (hkr : Λ.Kr V.R0 r') :
    BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r' M' g lv := by
  have hfr := hC.fr
  have hh := hC.hifs
  obtain ⟨-, hkm, -, ⟨hA, hp, hb, hhi'⟩, hF, hst, hcd⟩ := hB
  refine ⟨h2, hC.km M M' (fun o h1 h3 => hf _ fun hx => by have := hW _ hx; have := sl_toNat hC h1; omega) hkm,
    hkr, ⟨Drop.VecVecForm.allocAt_above hA fun a ha => hf a fun hx => by have := hW _ hx; omega, hp, hb, hhi'⟩,
    fun a ha => (hf a fun hw => ha (StepW.stack (by have := hW _ hw; omega)
      (by rw [hC.top]; have := hW _ hw; omega))).trans (hF a ha),
    V.env.static_frameW hst hf fun a hw => by have := V.env.layout; have := hW _ hw; omega, hc.trans hcd⟩

theorem base_keep (hC : Ctx Λ V need fd) {D : Nat} {B : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    {g : LHeap} {lv : List Hole} {lo hi : Nat} (hB : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf : FrameW (FW V lo hi) M M') (hlo : Λ.lo ≤ lo) (hhi : hi ≤ Λ.hi) (hc : M'.code = M.code)
    (h2 : r' .x2 = V.sp) (hkr : Λ.Kr V.R0 r') : BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r' M' g lv :=
  base_keepW hC hB hf (fun x hx => by unfold FW at hx; omega) hc h2 hkr

/-- **A `Form` at a slot the stores miss**, owning blocks in use, is kept. -/
theorem form_keepW (hC : Ctx Λ V need fd) {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {W : Word → Prop} {a : Nat} (hf : FrameW W M M') (ha : a + 24 ≤ Λ.fs)
    (hW : ∀ x, W x → V.sp.toNat ≤ x.toNat ∧ (x.toNat < V.sp.toNat + a ∨ V.sp.toNat + a + 24 ≤ x.toNat))
    {f : Form} {bs : List Hole} (hF : FormAtH M (sl V.sp a) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) :
    FormAtH M' (sl V.sp a) f bs := by
  refine hF.keep hf (fun o ho => ?_) fun b hb x _ hx hw => ?_
  · have : (sl V.sp a + BitVec.ofNat 64 o) = sl V.sp (a + o) := addN _ _ _
    rw [this]; intro hx
    have := sl_toNat hC (o := a + o) (by omega)
    have := hW _ hx; omega
  · have := blk_heap hC hA (hbs b hb); have := hC.fr; have := hW _ hw; omega

theorem form_keep (hC : Ctx Λ V need fd) {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {lo hi a : Nat} (hf : FrameW (FW V lo hi) M M') (ha : a + 24 ≤ Λ.fs)
    (hw : a + 24 ≤ lo ∨ hi ≤ a) {f : Form} {bs : List Hole} (hF : FormAtH M (sl V.sp a) f bs)
    (hbs : ∀ b ∈ bs, b ∈ lv) : FormAtH M' (sl V.sp a) f bs :=
  form_keepW hC hA hf ha (fun x hx => by unfold FW at hx; omega) hF hbs

/-- **A `Flushes` at a slot the stores miss**, owning blocks in use, is kept. -/
theorem flushes_keepW (hC : Ctx Λ V need fd) {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {W : Word → Prop} {a : Nat} (hf : FrameW W M M') (ha : a + 48 ≤ Λ.fs)
    (hW : ∀ x, W x → V.sp.toNat ≤ x.toNat ∧ (x.toNat < V.sp.toNat + a ∨ V.sp.toNat + a + 48 ≤ x.toNat))
    {f : Flushes} {bs : List Hole} (hF : FlushesAtH M (sl V.sp a) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) :
    FlushesAtH M' (sl V.sp a) f bs := by
  have hfr := hC.fr
  refine Tables.flushes_keepG hf (fun o ho hx => ?_) hF fun b hb x _ hx hw => ?_
  · rw [addN] at hx
    have e : (V.sp + BitVec.ofNat 64 (a + o)).toNat = V.sp.toNat + (a + o) := sl_toNat hC (by omega)
    have := hW _ hx; omega
  · have := blk_heap hC hA (hbs b hb); have := hW _ hw; omega

theorem flushes_keep (hC : Ctx Λ V need fd) {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {lo hi a : Nat} (hf : FrameW (FW V lo hi) M M') (ha : a + 48 ≤ Λ.fs)
    (hw : a + 48 ≤ lo ∨ hi ≤ a) {f : Flushes} {bs : List Hole} (hF : FlushesAtH M (sl V.sp a) f bs)
    (hbs : ∀ b ∈ bs, b ∈ lv) : FlushesAtH M' (sl V.sp a) f bs :=
  flushes_keepW hC hA hf ha (fun x hx => by unfold FW at hx; omega) hF hbs

/-- **A part's stop at a lower bound.** -/
theorem stops_mono {P P' : Nat} (h : Stops V P) (hP : P' ≤ P) : Stops V P' :=
  fun fr st r' m' ⟨h10, hr⟩ => h fr st r' m' ⟨h10, fun hroom => hr (by unfold Room at *; omega)⟩

end Rv64mc.ProofF.Layout.Frame
