/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Common

  **What every part of `verify_bus_balance` shares** (wave B2): the facts fixed from the entry on (`Vx`), the part
  statement's shape (`Run`), and the lemmas that carry a cut's frame (`Fr`) and heap (`HeapAt`) across the code's
  stores, calls, allocations and frees.

  **A part** is a theorem
  `part (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) (callees) (h : Cut .. regs m)
    (hk₁ : ∀ regs' m' .., Cut₁ .. regs' m' → Run .. pc₁ regs' m') .. : Run .. pc regs m`:
  from its entry cut (a structure of `Cut.lean`, or of the part's own module) at body index `pc` (label `N` is
  index `2 N`), the run reaches one of its exit cuts, each handed to its continuation; a stop goes to `V.hstop`.
  Callee contracts are the part's hypotheses at their `GenF.Needs` (with `0x5d0 + n ≤ need`). `Run` carries the code
  map: the cuts do not state it, and every part keeps it.

  **The frame.** `Fr`'s write set `VW` is the contract's `HeapW` (`vw_heapW`, `heapW_vw`); it misses the static data
  (`Vx.static`), so `env.Static` holds at every cut. A store into the frame below the saves (`frameW_stk`), into the
  slot (`frameW_res`) or the transcript (`frameW_ta`), or into a block new since the entry, keeps `Fr`'s frame; a
  callee's `StepW` frame is inside `VW` (`StepW.vw`, `Vx.fr_step`); `Vx.fr_keep` takes a step's writes, frame words
  and the squeeze cache's tag at once. In a part, rewrite the frame's addresses as `top + c` (`Vx.sp_eq`, `add_fold`)
  and generalize `V` (and any register holding an application such as `R0 .x12`) before running the executor.

  **The heap.** `HeapAt` across a store off a step's writes (`HeapAt.store`), a free (`HeapAt.free`), a transcript
  method's call (`Vx.heap_call`); the allocator across frames (`allocAt_store`, `allocAt_frameW`); a byte of a block
  in use, of the frame, of the slot or of the transcript is no step's write (`notStep_block`, `notStep_frame`,
  `Vx.notStep_res`, `Vx.notStep_ta`); the layouts kept (`LayoutsAt.keep`, `Vx.layouts_call`).

  ## Main definitions

  * `Vx`, `Run`, `vbbOut`, `Vx.TrW`

  ## Main results

  * `vw_heapW`, `heapW_vw`, `StepW.vw`, `Vx.static`, `Vx.lim`, `Vx.sp_eq`, `Vx.sp_toNat`, `Saved.read`, `Saved.keep`
  * `frameW_stk`, `frameW_res`, `frameW_ta`, `frameW_step`, `frameW_both`, `frameW_same`: stores that keep a frame
  * `Vx.fr_step`, `Vx.fr_keep`, `Vx.tr_keep`: `Fr` and the transcript across a step and frame writes
  * `HeapAt.call`, `stop_room`, `heapW_split`: an allocating callee's call
  * `allocAt_store`, `allocAt_frameW`, `HeapAt.store`, `HeapAt.free`, `notStep_block`, `notStep_frame`,
    `notStep_region`, `notStep_off`, `off_own`
  * `pvec_buf`, `busLayout_bufs`, `busLayout_keep`, `LayoutsAt.keep`: the layouts' buffers and their keeping
  * `Vx.res_off`, `Vx.res_win`, `Vx.ta_win`, `Vx.ta_off`, `Vx.res_proof`, `Vx.slot_lt`, `Vx.bs_apart`: where the
    slot and the transcript lie
  * `Vx.call_frame`, `Vx.fr_call`, `Vx.heap_call`, `Vx.layouts_call`: a transcript method's call (`Vx.TrW`)
  * `Vx.kept_vw`, `Vx.lay_end`, `Vx.lay_toNat`, `Vx.lay_word`, `Vx.lay_win`: the layout read through the frame
  * `Vx.OwnW`, `Vx.own_word`, `Vx.own_vw`, `Vx.fr_entry`, `Vx.heap_entry`, `Vx.tr_entry`: the cut's facts from the
    entry, after the prologue
  * `Vx.blk_word`, `Vx.blocks_pre`: a layout's blocks read through the frame, as `bus_layout` asks
  * `Vx.frame_toNat`, `Vx.fr_store`, `Vx.heap_store`, `Vx.layouts_store`, `Vx.tr_store`: a store into the frame
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Cut
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block
import Rv64mcFaithful.ProofF.Shared.Lemmas.Transcript
import Rv64mc.GenF.Tmpl.Verifier.Bus.VerifyBusBalance
import Rv64mc.TacticH.SymTH
import Rv64mcFaithful.ProofF.Bus.BusLayout.Defs
import Rv64mcFaithful.ProofF.Shared.Lemmas.MultilinearArgs

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **What the run writes, as the contract states it**: `HeapW` of the entry over `VerifyBusBalanceOut`. -/
abbrev vbbOut (env : EnvH) (live0 : List Hole) (R0 : Reg → Word) (m0 : MachineState) : Word → Prop :=
  HeapW env live0 [] VerifyBusBalanceOut R0 m0

/-- **What holds from the entry on**: the template and its allocator's address, the entry's registers (`R0`, with
`ret`, `top`), stack and windows, the contract's `Pre` and `HeapPre` at the entry's live set `live0` and top `τ0`,
and the two continuations: the return with the contract's post (`hk`), the exact stop (`hstop`). -/
structure Vx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (need : Nat) (Q : State rvIsa → Prop)
    (ret top : Word) (rest : List Frame) (l : Model.LayoutRust) (bc : Model.BytecodeRust) (t : Model.TState)
    (bs bl bbs live0 : List Hole) (τ0 : Nat) (R0 : Reg → Word) (m0 : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  hD : L.d_ALLOCATOR.addr = 0xa0002008#64
  x1 : R0 .x1 = ret
  x2 : R0 .x2 = top
  stk : env.stackLimit.toNat + need ≤ top.toNat
  need : 0x5d0 ≤ need
  al : top.toNat % 16 = 0
  win : WindowsH env top m0
  st : env.Static m0
  pre : VerifyBusBalancePre env l bc t bs bl bbs live0 [] τ0 R0 m0
  heap : HeapPre env.alloc live0 [] τ0 m0
  hk : ∀ r' m', HoldsTH.post env
      (fun regs m r' m' => HeapPost env.alloc live0 [] τ0 (vbbP l bc)
        (VerifyBusBalancePost env l bc t bs live0 [] τ0 regs m r' m') m')
      (HeapW env live0 [] VerifyBusBalanceOut) ret top R0 m0 r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩
  hstop : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room env.alloc τ0 (vbbP l bc) ∨ VerifyBusBalanceFail l bc t) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **The run from body index `pc`** (label `N` is `2 N`) with registers `regs` and memory `m`, given the code map
the entry's. -/
def Run (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (m0 : MachineState) (pc : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  m.code = m0.code → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, regs, m⟩

section

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
  {ret top : Word} {rest : List Frame} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState}
  {bs bl bbs live0 : List Hole} {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState}

/-- **`VW` is the contract's write set.** -/
theorem vw_heapW {a : Word} (h : VW env (R0 .x2) (R0 .x10) (R0 .x12) live0 a) : vbbOut env live0 R0 m0 a := by
  rcases h with h | h | ⟨h1, h2, h3⟩ | h | h
  · exact .inl h
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 b hb hm⟩))
  · exact .inr (.inl (.inl h))
  · exact .inr (.inl (.inr h))

theorem heapW_vw {a : Word} (h : vbbOut env live0 R0 m0 a) : VW env (R0 .x2) (R0 .x10) (R0 .x12) live0 a := by
  rcases h with h | (h | h) | h | ⟨h1, h2, h3⟩
  · exact .inl h
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨h1, h2, fun b hb hm => h3 ⟨b, hb, by simp, hm⟩⟩))

/-- **A callee's or a step's write set is inside `VW`**: every entry block still in use, its stack below the
function's entry `sp`. -/
theorem StepW.vw {lv : List Hole} {sp a : Word} (h : StepW env lv sp a) (hl : ∀ b ∈ live0, b ∈ lv)
    (hsp : sp.toNat ≤ (R0 .x2).toNat) : VW env (R0 .x2) (R0 .x10) (R0 .x12) live0 a := by
  rcases h with h | h | h | ⟨h1, h2, hp⟩
  · exact .inl ⟨h.1, by omega⟩
  · exact h.elim
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨h1, h2, fun b hb hm => hp ⟨b, hl b hb, by simp, hm⟩⟩))

/-- An offset from `top` folded: `(top + c) + d = top + e` where `c + d = e`. -/
theorem add_fold {a c d e : Word} (h : c + d = e) : a + c + d = a + e := by rw [BitVec.add_assoc, h]

/-- **A store made on both sides keeps a frame.** -/
theorem frameW_both {W : Word → Prop} {M M' : MachineState} (h : FrameW W M M') (x v : Word) :
    FrameW W (M.setMem x v) (M'.setMem x v) := fun a ha => by
  by_cases e : a = x
  · subst e; simp only [MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne e, MachineState.getMem_setMem_ne e, h a ha]

/-- **A store of the word already there keeps a frame**, whatever the address. -/
theorem frameW_same {W : Word → Prop} {M M' : MachineState} (h : FrameW W M M') {x v : Word} (hx : M.getMem x = v) :
    FrameW W M (M'.setMem x v) := fun a ha => by
  by_cases e : a = x
  · subst e; rw [MachineState.getMem_setMem_eq, hx]
  · rw [MachineState.getMem_setMem_ne e, h a ha]

/-- **The callee-saved area read from `top`**, as the executor names the epilogue's loads. -/
theorem Saved.read {M : MachineState} (hx2 : R0 .x2 = top) (h : Saved (spOf R0) R0 M) :
    M.getMem (top + 18446744073709551608#64) = R0 .x1 ∧ M.getMem (top + 18446744073709551600#64) = R0 .x8 ∧
    M.getMem (top + 18446744073709551592#64) = R0 .x9 ∧ M.getMem (top + 18446744073709551584#64) = R0 .x18 ∧
    M.getMem (top + 18446744073709551576#64) = R0 .x19 ∧ M.getMem (top + 18446744073709551568#64) = R0 .x20 ∧
    M.getMem (top + 18446744073709551560#64) = R0 .x21 ∧ M.getMem (top + 18446744073709551552#64) = R0 .x22 ∧
    M.getMem (top + 18446744073709551544#64) = R0 .x23 ∧ M.getMem (top + 18446744073709551536#64) = R0 .x24 ∧
    M.getMem (top + 18446744073709551528#64) = R0 .x25 ∧ M.getMem (top + 18446744073709551520#64) = R0 .x26 ∧
    M.getMem (top + 18446744073709551512#64) = R0 .x27 := by
  have e : spOf R0 = top + 18446744073709550128#64 := by
    rw [spOf, hx2, BitVec.sub_eq_add_neg]; rfl
  obtain ⟨h1, h8, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := h
  rw [e, add_fold rfl] at h1 h8 h9 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
  exact ⟨h1, h8, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩

/-- **A store outside a step's write set keeps the allocator**: off the static, and off every hole (outside the
heap, or inside a block in use). -/
theorem allocAt_store {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {lv : List Hole} {sp x v : Word}
    (hA : AllocAt env.alloc M g lv) (hx : ¬ StepW env lv sp x) : AllocAt env.alloc (M.setMem x v) g lv := by
  refine allocAt_keep' hA ((FrameW.refl (· = x) M).setMem rfl) fun a ha => ?_
  subst ha
  refine ⟨fun hs => hx (StepW.static hs.1 hs.2), fun h hh hm => ?_⟩
  have hc := hA.1.2.2.1
  obtain ⟨-, -, -, h1, h2⟩ := hc.hole h hh
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  simp only [Hole.Mem, Hole.stop] at hm h2
  refine hx (.inr (.inr (.inr ⟨by omega, by omega, fun ⟨b, hb, _, hbm⟩ => ?_⟩)))
  exact (hc.hole_live hh hb).not_mem (by simp only [Hole.Mem, Hole.stop]; omega) hbm

/-- **The allocator across writes outside a step's write set.** -/
theorem allocAt_frameW {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {lv : List Hole} {sp : Word}
    {W : Word → Prop} (hA : AllocAt env.alloc M g lv) (hf : FrameW W M M') (hW : ∀ x, W x → ¬ StepW env lv sp x) :
    AllocAt env.alloc M' g lv := by
  refine allocAt_keep' hA hf fun a ha => ?_
  have hx := hW a ha
  refine ⟨fun hs => hx (StepW.static hs.1 hs.2), fun h hh hm => ?_⟩
  have hc := hA.1.2.2.1
  obtain ⟨-, -, -, h1, h2⟩ := hc.hole h hh
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  simp only [Hole.Mem, Hole.stop] at hm h2
  refine hx (.inr (.inr (.inr ⟨by omega, by omega, fun ⟨b, hb, _, hbm⟩ => ?_⟩)))
  exact (hc.hole_live hh hb).not_mem (by simp only [Hole.Mem, Hole.stop]; omega) hbm

/-- **A byte of a block in use is outside every step's write set.** -/
theorem notStep_block {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {lv : List Hole} {sp x : Word} {b : Hole}
    (hA : AllocAt env.alloc M g lv) (hb : b ∈ lv) (h1 : b.addr ≤ x.toNat) (h2 : x.toNat < b.addr + b.size) :
    ¬ StepW env lv sp x := by
  obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
  have hl := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  rintro (h | h | h | ⟨-, -, hp⟩)
  · omega
  · exact h
  · omega
  · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **`HeapAt` across a store** outside a step's write set. -/
theorem HeapAt.store {live own : List Hole} {spent : Nat} {m : MachineState} {sp x v : Word}
    (h : HeapAt env live0 τ0 live m own spent) (hx : ¬ StepW env live sp x) :
    HeapAt env live0 τ0 live (m.setMem x v) own spent := by
  obtain ⟨τ, ⟨g, hA, ho, hhi⟩, hτ⟩ := h.budget
  exact ⟨h.perm, ⟨τ, g, allocAt_store hA hx, ho, hhi⟩, ⟨τ, ⟨g, allocAt_store hA hx, ho, hhi⟩, hτ⟩⟩

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- The function's stack pointer from `top`. -/
theorem sp_eq : spOf R0 = top + 18446744073709550128#64 := by
  rw [spOf, V.x2, BitVec.sub_eq_add_neg]; rfl

/-- The frame (`0x5d0` bytes) above the stack limit. -/
theorem lim : env.stackLimit.toNat + 0x5d0 ≤ top.toNat := by
  have := V.stk; have := V.need; omega

/-- **The slot and the transcript lie outside the static data**, as every word of `VW`. -/
theorem vw_static {a : Word} (h : VW env (R0 .x2) (R0 .x10) (R0 .x12) live0 a) :
    a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat := by
  have hl := env.layout
  have ho := env.alloc_ok.2.2.2.2
  have hst := env.stat_le_stack
  obtain ⟨-, ⟨-, ⟨-, hd, -⟩, -, -, hs, -⟩, -⟩ := V.pre
  have hsp := V.stk
  rw [← V.x2] at hsp
  have hw := V.win.top_le
  rcases h with h | h | h | h | h
  · omega
  · omega
  · omega
  · unfold DstOk at hs
    rcases hs with h0 | hs | hs
    · simp [GenF.Layouts.ResultBusResult.byteSize] at h0
    · omega
    · omega
  · unfold DstOk at hd
    rcases hd with h0 | hd | hd
    · simp [GenF.Layouts.Transcript.byteSize] at h0
    · omega
    · omega

/-- **`env.Static` at every cut**: `Fr`'s write set misses the static data. -/
theorem static {m : MachineState} (h : FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m0 m) :
    env.Static m :=
  EnvH.static_frameW V.st h fun _ ha => V.vw_static ha

end Vx

/-- **A store into the frame below the saves keeps `Fr`'s frame.** -/
theorem frameW_stk {m m' : MachineState} {a v : Word}
    (h : FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m m') (h1 : env.stackLimit.toNat ≤ a.toNat)
    (h2 : a.toNat < (R0 .x2).toNat) : FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m (m'.setMem a v) :=
  h.setMem (.inl ⟨h1, h2⟩)

/-- **A store into the slot keeps `Fr`'s frame.** -/
theorem frameW_res {m m' : MachineState} {a v : Word}
    (h : FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m m') (h1 : (R0 .x10).toNat ≤ a.toNat)
    (h2 : a.toNat < (R0 .x10).toNat + GenF.Layouts.ResultBusResult.byteSize) :
    FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m (m'.setMem a v) :=
  h.setMem (.inr (.inr (.inr (.inl ⟨h1, h2⟩))))

/-- **A store into the transcript keeps `Fr`'s frame.** -/
theorem frameW_ta {m m' : MachineState} {a v : Word}
    (h : FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m m') (h1 : (R0 .x12).toNat ≤ a.toNat)
    (h2 : a.toNat < (R0 .x12).toNat + GenF.Layouts.Transcript.byteSize) :
    FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m (m'.setMem a v) :=
  h.setMem (.inr (.inr (.inr (.inr ⟨h1, h2⟩))))

/-- **A callee's `StepW` frame keeps `Fr`'s.** -/
theorem frameW_step {m m' m'' : MachineState} {lv : List Hole} {sp : Word}
    (h : FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m m') (h' : FrameW (StepW env lv sp) m' m'')
    (hl : ∀ b ∈ live0, b ∈ lv) (hsp : sp.toNat ≤ (R0 .x2).toNat) :
    FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m m'' :=
  h.trans h' fun _ ha => StepW.vw ha hl hsp

/-- **A word of the frame is outside every later step's write set**: at or above the function's `sp`, which is above
the stack limit (so outside the heap and the allocator's static), and the step's stack below it. -/
theorem notStep_frame {lv : List Hole} {sp sp' a : Word} (hlim : env.stackLimit.toNat ≤ sp.toNat)
    (hsp : sp'.toNat ≤ sp.toNat) (h1 : sp.toNat ≤ a.toNat) : ¬ StepW env lv sp' a := by
  have hl := env.layout
  have hst := env.stat_le_stack
  rintro (h | h | h | h)
  · omega
  · exact h
  · omega
  · omega

/-- **A region the entry gives as writable and off the free heap is outside every later step's write set**, the
entry's blocks still in use: on the caller's stack (above the step's), or inside a block of the entry. -/
theorem notStep_region {lv : List Hole} {sp sp' a x : Word} {n : Nat} (hd : DstOk env sp a n)
    (ho : OffFree env live0 a n) (hl : ∀ b ∈ live0, b ∈ lv) (hlim : env.stackLimit.toNat ≤ sp.toNat)
    (hsp : sp'.toNat ≤ sp.toNat) (h1 : a.toNat ≤ x.toNat) (h2 : x.toNat < a.toNat + n) : ¬ StepW env lv sp' x := by
  have hlay := env.layout
  have hst := env.stat_le_stack
  have hao := env.alloc_ok.2.2.1
  rcases hd with h0 | hd | hd
  · omega
  · exact notStep_frame hlim hsp (by omega)
  · rcases ho with h0 | ho | ⟨b, hb, hb1, hb2⟩
    · omega
    · omega
    · rintro (h | h | h | ⟨-, -, hp⟩)
      · omega
      · exact h
      · omega
      · exact hp ⟨b, hl b hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **The callee-saved area kept** by a memory that keeps the frame's words. -/
theorem Saved.keep {sp : Word} {M M' : MachineState} (h : Saved sp R0 M) (hsp : sp.toNat + 0x5d0 < 2 ^ 64)
    (hk : ∀ a : Word, sp.toNat ≤ a.toNat → M'.getMem a = M.getMem a) : Saved sp R0 M' := by
  have e : ∀ k : Nat, k < 0x5d0 → sp.toNat ≤ (sp + BitVec.ofNat 64 k).toNat := fun k hk =>
    by rw [toNat_add_ofNat (by omega)]; omega
  obtain ⟨h1, h8, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := h
  exact ⟨(hk _ (e 0x5c8 (by omega))).trans h1, (hk _ (e 0x5c0 (by omega))).trans h8,
    (hk _ (e 0x5b8 (by omega))).trans h9, (hk _ (e 0x5b0 (by omega))).trans h18,
    (hk _ (e 0x5a8 (by omega))).trans h19, (hk _ (e 0x5a0 (by omega))).trans h20,
    (hk _ (e 0x598 (by omega))).trans h21, (hk _ (e 0x590 (by omega))).trans h22,
    (hk _ (e 0x588 (by omega))).trans h23, (hk _ (e 0x580 (by omega))).trans h24,
    (hk _ (e 0x578 (by omega))).trans h25, (hk _ (e 0x570 (by omega))).trans h26,
    (hk _ (e 0x568 (by omega))).trans h27⟩

/-- **A byte of an entry region off the free heap, below the stack limit or at or above `sp`, is outside a later
step's write set**, the entry's blocks still in use. -/
theorem notStep_off {lv : List Hole} {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g lv)
    {sp sp' a x : Word} {n : Nat} (hs : x.toNat < env.stackLimit.toNat ∨ sp.toNat ≤ x.toNat)
    (ho : OffFree env live0 a n) (hl : ∀ b ∈ live0, b ∈ lv) (hsp : sp'.toNat ≤ sp.toNat) (h1 : a.toNat ≤ x.toNat)
    (h2 : x.toNat < a.toNat + n) : ¬ StepW env lv sp' x := by
  have hao := env.alloc_ok.2.2.1
  rcases ho with h0 | ho | ⟨b, hb, hb1, hb2⟩
  · omega
  · rintro (h | h | h | h)
    · omega
    · exact h
    · omega
    · omega
  · obtain ⟨c1, c2, -⟩ := allocAt_block hA (hl b hb)
    rintro (h | h | h | ⟨-, -, hp⟩)
    · omega
    · exact h
    · omega
    · exact hp ⟨b, hl b hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **The callee-saved area kept** by a memory that keeps the frame's words from `0x568` on. -/
theorem Saved.keep' {sp : Word} {M M' : MachineState} (h : Saved sp R0 M) (hsp : sp.toNat + 0x5d0 < 2 ^ 64)
    (hk : ∀ a : Word, sp.toNat + 0x568 ≤ a.toNat → a.toNat < sp.toNat + 0x5d0 → M'.getMem a = M.getMem a) :
    Saved sp R0 M' := by
  have e : ∀ k : Nat, 0x568 ≤ k → k < 0x5d0 →
      M'.getMem (sp + BitVec.ofNat 64 k) = M.getMem (sp + BitVec.ofNat 64 k) :=
    fun k hk0 hk' => hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  obtain ⟨h1, h8, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := h
  exact ⟨(e 0x5c8 (by omega) (by omega)).trans h1, (e 0x5c0 (by omega) (by omega)).trans h8,
    (e 0x5b8 (by omega) (by omega)).trans h9, (e 0x5b0 (by omega) (by omega)).trans h18,
    (e 0x5a8 (by omega) (by omega)).trans h19, (e 0x5a0 (by omega) (by omega)).trans h20,
    (e 0x598 (by omega) (by omega)).trans h21, (e 0x590 (by omega) (by omega)).trans h22,
    (e 0x588 (by omega) (by omega)).trans h23, (e 0x580 (by omega) (by omega)).trans h24,
    (e 0x578 (by omega) (by omega)).trans h25, (e 0x570 (by omega) (by omega)).trans h26,
    (e 0x568 (by omega) (by omega)).trans h27⟩

/-- **A `Vec` of plain `sz`-byte elements owns its buffer alone**: `vBuf` of its two header words, `sz cap` bytes
a word. -/
theorem pvec_buf {α : Type} {sz : Nat} {E : MachineState → Word → α → Prop} {M : MachineState} {a : Word}
    {xs : List α} {bs : List Hole} (h : PVecAtH sz E M a xs bs) (hsz : 0 < sz) :
    bs = vBuf sz (M.getMem (a + 8#64)) (M.getMem a).toNat ∧ sz * (M.getMem a).toNat < 2 ^ 64 := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, -, -, hcl, hpl, hb, hel, he, rfl⟩ := h
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, BitVec.add_zero] at hc hp
  have ef : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun e hm => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    exact (he k (hel ▸ hk) hk).2
  rw [hc, hp, ef, List.append_nil, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]
  refine ⟨?_, by omega⟩
  rcases hb with ⟨h0, rfl⟩ | ⟨h0, b, rfl, h1, h2⟩
  · have : cap = 0 := by rcases Nat.mul_eq_zero.1 h0 with h | h <;> omega
    simp [vBuf, this]
  · have : cap ≠ 0 := by rintro rfl; simp at h0
    simp only [vBuf, this, ite_false]
    rw [← h1, ← h2]

/-- **A `BusLayout` at `sp + o` owns its two placement buffers**: its framework's at `o`, its tables' at `o + 24`
(`BusLayout`'s offsets), each `16 cap` bytes a word. -/
theorem busLayout_bufs {M : MachineState} {sp o : Word} {fl : List Nat} {bl : List BusBlock} {bs : List Hole}
    (h : BusLayoutAtH M (sp + o) fl bl bs) :
    bs = vBuf 16 (M.getMem (sp + o + 8#64)) (M.getMem (sp + o)).toNat ++
        vBuf 16 (M.getMem (sp + (o + 24#64) + 8#64)) (M.getMem (sp + (o + 24#64))).toNat ∧
      16 * (M.getMem (sp + o)).toNat < 2 ^ 64 ∧ 16 * (M.getMem (sp + (o + 24#64))).toNat < 2 ^ 64 := by
  obtain ⟨bf, bt, rfl, hf, ht, -⟩ := h
  simp only [GenF.Layouts.BusLayout.framework, GenF.Layouts.BusLayout.tables, BitVec.add_zero,
    BitVec.add_assoc] at hf ht
  obtain ⟨e1, c1⟩ := pvec_buf hf (by decide)
  obtain ⟨e2, c2⟩ := pvec_buf ht (by decide)
  exact ⟨by rw [e1, e2], c1, c2⟩

/-- **A `BusLayout` kept** by a memory that keeps its 56 bytes and its blocks. -/
theorem busLayout_keep {M M' : MachineState} {a : Word} {fl : List Nat} {bl : List BusBlock} {bs : List Hole}
    (h : BusLayoutAtH M a fl bl bs) (ha : a.toNat + 56 < 2 ^ 64)
    (hk : ∀ x : Word, ((a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 56) ∨
      ∃ b ∈ bs, b.addr ≤ x.toNat ∧ x.toNat < b.addr + b.size) → M'.getMem x = M.getMem x) :
    BusLayoutAtH M' a fl bl bs := by
  obtain ⟨bf, bt, rfl, hf, ht, hd, hdw, hc1, hc2⟩ := h
  have hF : FrameW (fun x => ¬ ((a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 56) ∨
      ∃ b ∈ bf ++ bt, b.addr ≤ x.toNat ∧ x.toNat < b.addr + b.size)) M M' := fun x hx => hk x (Classical.not_not.1 hx)
  have e : ∀ c : Nat, c < 56 → (a + BitVec.ofNat 64 c).toNat = a.toNat + c := fun c hc => toNat_add_ofNat (by omega)
  have e2 : ∀ c d : Nat, c + d < 56 → (a + BitVec.ofNat 64 c + BitVec.ofNat 64 d).toNat = a.toNat + c + d :=
    fun c d hcd => by rw [toNat_add_ofNat (by rw [e c (by omega)]; omega), e c (by omega)]
  have hr : ∀ c d : Nat, c + d < 56 → ¬ ¬ ((a.toNat ≤ (a + BitVec.ofNat 64 c + BitVec.ofNat 64 d).toNat ∧
      (a + BitVec.ofNat 64 c + BitVec.ofNat 64 d).toNat < a.toNat + 56) ∨
      ∃ b ∈ bf ++ bt, b.addr ≤ (a + BitVec.ofNat 64 c + BitVec.ofNat 64 d).toNat ∧
        (a + BitVec.ofNat 64 c + BitVec.ofNat 64 d).toNat < b.addr + b.size) :=
    fun c d hcd hn => hn (.inl ⟨by rw [e2 c d hcd]; omega, by rw [e2 c d hcd]; omega⟩)
  have hel : ∀ (p : Word) (x : Model.PlacementRust), p.toNat + GenF.Layouts.Placement.byteSize < 2 ^ 64 →
      (∀ o, o < GenF.Layouts.Placement.byteSize → ¬ (fun x => ¬ ((a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 56) ∨
        ∃ b ∈ bf ++ bt, b.addr ≤ x.toNat ∧ x.toNat < b.addr + b.size)) (p + BitVec.ofNat 64 o)) →
      PlacementAtH M p x → PlacementAtH M' p x := fun p x _ ho hx =>
    ⟨hx.1, (hF _ (ho GenF.Layouts.Placement.variables (by decide))).trans hx.2.1,
      (hF _ (ho GenF.Layouts.Placement.index (by decide))).trans hx.2.2⟩
  have c1 : GenF.Layouts.BusLayout.framework = 0 := rfl
  have c2 : GenF.Layouts.BusLayout.tables = 24 := rfl
  have c3 : GenF.Layouts.BusLayout.depth = 48 := rfl
  have c4 : GenF.Layouts.Vec.cap = 0 := rfl
  refine ⟨bf, bt, rfl, hf.keep hF ⟨hr _ _ (by decide), hr _ _ (by decide), hr _ _ (by decide)⟩
    (fun b hb x h1 h2 hn => hn (.inr ⟨b, List.mem_append_left _ hb, h1, h2⟩)) hel,
    ht.keep hF ⟨hr _ _ (by decide), hr _ _ (by decide), hr _ _ (by decide)⟩
    (fun b hb x h1 h2 hn => hn (.inr ⟨b, List.mem_append_right _ hb, h1, h2⟩)) hel, hd, ?_,
    (hk _ (.inl ⟨by rw [e2 _ _ (by decide)]; omega, by rw [e2 _ _ (by decide)]; omega⟩)).trans hc1,
    (hk _ (.inl ⟨by rw [e2 _ _ (by decide)]; omega, by rw [e2 _ _ (by decide)]; omega⟩)).trans hc2⟩
  exact (hk _ (.inl ⟨by rw [e _ (by decide)]; omega, by rw [e _ (by decide)]; omega⟩)).trans hdw

/-- **The three layouts kept** by a memory that keeps their headers (`sp + 0x218` to `sp + 0x2c0`) and blocks. -/
theorem LayoutsAt.keep {l : Model.LayoutRust} {sp : Word} {M M' : MachineState} {bL : List Hole}
    (h : LayoutsAt l sp M bL) (hsp : sp.toNat + 0x2c0 < 2 ^ 64)
    (hk : ∀ x : Word, ((sp.toNat + 0x218 ≤ x.toNat ∧ x.toNat < sp.toNat + 0x2c0) ∨
      ∃ b ∈ bL, b.addr ≤ x.toNat ∧ x.toNat < b.addr + b.size) → M'.getMem x = M.getMem x) :
    LayoutsAt l sp M' bL := by
  obtain ⟨b0, b1, b2, rfl, h0, h1, h2⟩ := h
  have e : ∀ c : Nat, c < 0x2c0 → (sp + BitVec.ofNat 64 c).toNat = sp.toNat + c := fun c hc =>
    toNat_add_ofNat (by omega)
  refine ⟨b0, b1, b2, rfl, busLayout_keep h0 (by rw [e _ (by decide)]; omega) fun x hx => hk x ?_,
    busLayout_keep h1 (by rw [e _ (by decide)]; omega) fun x hx => hk x ?_,
    busLayout_keep h2 (by rw [e _ (by decide)]; omega) fun x hx => hk x ?_⟩
  all_goals rcases hx with ⟨h1, h2⟩ | ⟨b, hb, hb'⟩
  all_goals first
    | (left; rw [e _ (by decide)] at h1 h2; constructor <;> omega)
    | (right; exact ⟨b, by simp [hb], hb'⟩)

/-- **A byte of an entry region off the free heap is in none of a cut's own blocks**: the cut's blocks and the
entry's are apart in the live set. -/
theorem off_own {live0 lv own : List Hole} {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} (hp : lv.Perm (own ++ live0))
    (hA : AllocAt env.alloc M g lv) {a x : Word} {n : Nat} (ho : OffFree env live0 a n) (h1 : a.toNat ≤ x.toNat)
    (h2 : x.toNat < a.toNat + n) : ∀ b ∈ own, ¬ (b.addr ≤ x.toNat ∧ x.toNat < b.addr + b.size) := by
  intro b hb ⟨c1, c2⟩
  have hc := hA.1.2.2.1
  have hbl : b ∈ lv := hp.symm.subset (List.mem_append_left _ hb)
  obtain ⟨-, -, -, k1, k2⟩ := hc.block b hbl
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  have hl := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  simp only [Hole.stop] at k2
  rcases ho with h0 | ⟨h3, h4⟩ | ⟨b0, hb0, d1, d2⟩
  · omega
  · omega
  · have hb0l : b0 ∈ lv := hp.symm.subset (List.mem_append_right _ hb0)
    have he : b = b0 := hc.eq_of_mem (List.mem_append_right _ hbl) (List.mem_append_right _ hb0l)
      (x := x.toNat) (by simp only [Hole.Mem, Hole.stop]; omega) (by simp only [Hole.Mem, Hole.stop]; omega)
    subst he
    have hnd := (hp.nodup_iff.1 (canon_nodup hc))
    exact (List.disjoint_of_nodup_append hnd) hb hb0

/-- **`HeapAt` after an allocating call** entered at top `τ` within the cut's budget, which returned with the
blocks `new` added (its `PostRel` of drift `D`): the cut owns them too, `D` more spent. -/
theorem HeapAt.call {live own live' new : List Hole} {spent D τ : Nat} {g' : Rv64mc.Heap.Llff.LHeap}
    {M M' : MachineState} (h : HeapAt env live0 τ0 live M own spent) (hpre : HeapPre env.alloc live [] τ M)
    (hτ : τ ≤ τ0 + spent) (hA' : AllocAt env.alloc M' g' live') (hr : PostRel live [] τ D live')
    (hl : live' = new ++ live) : HeapAt env live0 τ0 live' M' (own ++ new) (spent + D) := by
  obtain ⟨g, hA, -, hhi⟩ := hpre
  have hg : g'.list.hi ≤ τ + D := by
    have hb0 := GhostOk.bottom_le_hi hA.1 env.alloc_ok.2.1
    have e1 := hA.1.1
    have e2 := hA'.1.1
    have e3 := hA'.1.2.1
    by_cases ht : τ + D ≤ env.alloc.top
    · refine hA'.1.2.2.1.hi_le (by omega) (by omega) fun b hb => ?_
      by_cases hbl : b ∈ live
      · have := hA.1.2.2.1.stop_le_hi hbl; omega
      · exact hr.2 b hb hbl
    · have := hA'.1.2.2.1.hi_le_top; omega
  have hp : live'.Perm (own ++ new ++ live0) := by
    rw [hl, List.append_assoc]
    exact (h.perm.append_left new).trans (by
      rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_append_comm.append_right _)
  exact ⟨hp, ⟨τ + D, g', hA', by simp, hg⟩, ⟨τ + D, ⟨g', hA', by simp, hg⟩, by omega⟩⟩

/-- **A callee's stop without room** above a top within the cut's budget is the function's, its peak `P` within the
budget's rest. -/
theorem stop_room {τ spent P B : Nat} (h : ¬ Room env.alloc τ P) (hτ : τ ≤ τ0 + spent) (hB : spent + P ≤ B) :
    ¬ Room env.alloc τ0 B := by
  unfold Room at h ⊢; omega

/-- **A call's write set** is a step's or its `Out`. -/
theorem heapW_split {lv : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop} {regs : Reg → Word}
    {M : MachineState} {a : Word} (h : HeapW env lv [] Out regs M a) : StepW env lv (regs .x2) a ∨ Out regs M a := by
  rcases h with h | h | h | h
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))

/-- **`HeapAt` after a free** of the block `b` among the cut's own `b :: own`. -/
theorem HeapAt.free {live live' own : List Hole} {spent : Nat} {m m' : MachineState} {b : Hole}
    (h : HeapAt env live0 τ0 live m (b :: own) spent) (hl : live' = live.erase b)
    (hA : ∃ τ, HeapPre env.alloc live' [] τ m' ∧ τ ≤ τ0 + spent) :
    HeapAt env live0 τ0 live' m' own spent := by
  subst hl
  obtain ⟨τ, hH, hτ⟩ := hA
  refine ⟨?_, ⟨τ, hH⟩, ⟨τ, hH, hτ⟩⟩
  have := h.perm.erase b
  simpa using this

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- The function's stack pointer as a number. -/
theorem sp_toNat : (spOf R0).toNat + 0x5d0 = top.toNat := by
  rw [V.sp_eq, toNat_neg (k := 1488) rfl (by have := V.lim; omega)]; have := V.lim; omega

/-- **The slot ends below `2^64`.** -/
theorem slot_lt : (R0 .x10).toNat + GenF.Layouts.ResultBusResult.byteSize < 2 ^ 64 := by
  obtain ⟨-, ⟨-, -, -, -, hd, -⟩, -⟩ := V.pre
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  rw [V.x2] at hd
  have hwt := V.win.top_le
  rcases hd with h | h | h <;> simp only [GenF.Layouts.ResultBusResult.byteSize] at * <;> omega

/-- **The slot's words are off the function's frame**: below its `sp` (in the heap) or at or above `top`. -/
theorem res_off {x : Word} (h1 : (R0 .x10).toNat ≤ x.toNat)
    (h2 : x.toNat < (R0 .x10).toNat + GenF.Layouts.ResultBusResult.byteSize) :
    x.toNat < (spOf R0).toNat ∨ top.toNat ≤ x.toNat := by
  obtain ⟨-, ⟨-, -, -, -, hd, -⟩, -⟩ := V.pre
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hs := V.sp_toNat
  have hlim := V.lim
  rw [V.x2] at hd
  rcases hd with h | h | h <;> simp only [GenF.Layouts.ResultBusResult.byteSize] at * <;> omega

/-- **The slot's words are in a window.** -/
theorem res_win {x : Word} (h1 : (R0 .x10).toNat ≤ x.toNat)
    (h2 : x.toNat + 8 ≤ (R0 .x10).toNat + GenF.Layouts.ResultBusResult.byteSize) : inWindow x 8 = true := by
  obtain ⟨-, ⟨-, -, -, -, hd, -⟩, -⟩ := V.pre
  have hw := V.win
  have h3 := hw.stackLimit_ge
  have h4 := hw.heap_ge
  have h5 := hw.heapEnd_le
  have hlim := V.lim
  rw [V.x2] at hd
  rw [inWindow_iff]
  rcases hd with h | h | h <;> simp only [GenF.Layouts.ResultBusResult.byteSize] at * <;> omega

/-- **The transcript's words are in a window.** -/
theorem ta_win {x : Word} (h1 : (R0 .x12).toNat ≤ x.toNat)
    (h2 : x.toNat + 8 ≤ (R0 .x12).toNat + GenF.Layouts.Transcript.byteSize) : inWindow x 8 = true := by
  have hd := V.pre.2.1.2.1.2.1
  have hw := V.win
  have h3 := hw.stackLimit_ge
  have h4 := hw.heap_ge
  have h5 := hw.heapEnd_le
  have hlim := V.lim
  rw [V.x2] at hd
  rw [inWindow_iff]
  rcases hd with h | h | h <;> simp only [GenF.Layouts.Transcript.byteSize] at * <;> omega

/-- **The transcript's words are off the function's frame**: below its `sp` (in the heap) or at or above `top`. -/
theorem ta_off {x : Word} (h1 : (R0 .x12).toNat ≤ x.toNat)
    (h2 : x.toNat < (R0 .x12).toNat + GenF.Layouts.Transcript.byteSize) :
    x.toNat < (spOf R0).toNat ∨ top.toNat ≤ x.toNat := by
  have hd := V.pre.2.1.2.1.2.1
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hs := V.sp_toNat
  have hlim := V.lim
  rw [V.x2] at hd
  rcases hd with h | h | h <;> simp only [GenF.Layouts.Transcript.byteSize] at * <;> omega

/-- **The slot's words are apart from the transcript's proof word.** -/
theorem res_proof {x : Word} (h1 : (R0 .x10).toNat ≤ x.toNat)
    (h2 : x.toNat < (R0 .x10).toNat + GenF.Layouts.ResultBusResult.byteSize) :
    x ≠ R0 .x12 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof := by
  obtain ⟨-, ⟨-, ⟨-, -, -, -⟩, -, -, -, -, -, hap, -⟩, -⟩ := V.pre
  have hn := (V.pre.2.1.2.1.1).nowrap
  rintro rfl
  rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.byteSize] at hn ⊢; omega)]
    at h1 h2
  simp only [Apart, GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.byteSize,
    GenF.Layouts.ResultBusResult.byteSize] at hap h1 h2 hn
  omega

/-- **The slot's words are outside every later step's write set.** -/
theorem notStep_res {lv : List Hole} {sp' x : Word} (hl : ∀ b ∈ live0, b ∈ lv) (hsp : sp'.toNat ≤ top.toNat)
    (h1 : (R0 .x10).toNat ≤ x.toNat) (h2 : x.toNat < (R0 .x10).toNat + GenF.Layouts.ResultBusResult.byteSize) :
    ¬ StepW env lv sp' x := by
  obtain ⟨-, ⟨-, -, -, -, hd, -, ho, -⟩, -⟩ := V.pre
  exact notStep_region hd ho hl (by rw [V.x2]; have := V.lim; omega) (by rw [V.x2]; exact hsp) h1 h2

/-- **The transcript's words are outside every later step's write set.** -/
theorem notStep_ta {lv : List Hole} {sp' x : Word} (hl : ∀ b ∈ live0, b ∈ lv) (hsp : sp'.toNat ≤ top.toNat)
    (h1 : (R0 .x12).toNat ≤ x.toNat) (h2 : x.toNat < (R0 .x12).toNat + GenF.Layouts.Transcript.byteSize) :
    ¬ StepW env lv sp' x := by
  obtain ⟨-, ⟨-, ⟨-, hd, -⟩, ho, -⟩, -⟩ := V.pre
  exact notStep_region hd ho hl (by rw [V.x2]; have := V.lim; omega) (by rw [V.x2]; exact hsp) h1 h2

/-- **`Fr` across a callee's step** below the function's `sp` (its frame `StepW` of a live set holding the entry's),
the stack pointer back. -/
theorem fr_step {lv : List Hole} {sp' : Word} {regs regs' : Reg → Word} {m m' : MachineState}
    (h : Fr env live0 R0 m0 regs m) (hf : FrameW (StepW env lv sp') m m') (hl : ∀ b ∈ live0, b ∈ lv)
    (hsp : sp'.toNat ≤ (spOf R0).toNat) (hx2 : regs' .x2 = spOf R0) : Fr env live0 R0 m0 regs' m' := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  refine ⟨hx2, frameW_step h.frame hf hl (by rw [V.x2]; omega), Saved.keep h.saved (by omega) fun a ha =>
    hf a (notStep_frame (by omega) hsp ha), ?_⟩
  unfold proofAddr
  rw [hf _ (V.notStep_ta hl (by omega) ?_ ?_)]
  · exact h.proof
  all_goals have := (V.pre.2.1.2.1.1).nowrap; simp only [GenF.Layouts.Transcript.byteSize] at this
  all_goals rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)]
  all_goals simp only [GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.byteSize]; omega

/-- **`FrE` across a callee's step** below the function's `sp`, the stack pointer back. -/
theorem frE_step {lv : List Hole} {sp' : Word} {regs regs' : Reg → Word} {m m' : MachineState}
    (h : FrE env live0 R0 m0 regs m) (hf : FrameW (StepW env lv sp') m m') (hl : ∀ b ∈ live0, b ∈ lv)
    (hsp : sp'.toNat ≤ (spOf R0).toNat) (hx2 : regs' .x2 = spOf R0) : FrE env live0 R0 m0 regs' m' := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  exact ⟨hx2, frameW_step h.frame hf hl (by rw [V.x2]; omega), Saved.keep h.saved (by omega) fun a ha =>
    hf a (notStep_frame (by omega) hsp ha)⟩

/-- **`Fr` across writes** that are a later step's (`StepW` of a live set holding the entry's, below the function's
`sp`), frame words below the saves, or the transcript's first word (the squeeze cache's tag). -/
theorem fr_keep {lv : List Hole} {sp' : Word} {W : Word → Prop} {regs regs' : Reg → Word} {M M' : MachineState}
    (h : Fr env live0 R0 m0 regs M) (hf : FrameW W M M')
    (hW : ∀ x, W x → StepW env lv sp' x ∨ ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) ∨
      x = R0 .x12)
    (hl : ∀ b ∈ live0, b ∈ lv) (hsp : sp'.toNat ≤ (spOf R0).toNat) (hx2 : regs' .x2 = spOf R0) :
    Fr env live0 R0 m0 regs' M' := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hn := (V.pre.2.1.2.1.1).nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have t0 := V.ta_off (x := R0 .x12) (Nat.le_refl _) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
  refine ⟨hx2, h.frame.trans hf fun a ha => ?_, Saved.keep' h.saved (by omega) fun a h1 h2 => hf a fun hw => ?_, ?_⟩
  · rcases hW a ha with hs' | ⟨h1, h2⟩ | rfl
    · exact StepW.vw hs' hl (by rw [V.x2]; omega)
    · exact .inl ⟨by omega, by rw [V.x2]; omega⟩
    · exact .inr (.inr (.inr (.inr ⟨Nat.le_refl _, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)))
  · rcases hW a hw with hs' | ⟨h3, h4⟩ | rfl
    · exact notStep_frame (by omega) hsp (by omega) hs'
    · omega
    · omega
  · have e : (R0 .x12 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat =
        (R0 .x12).toNat + GenF.Layouts.Transcript.proof :=
      toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)
    have hp : GenF.Layouts.Transcript.proof < GenF.Layouts.Transcript.byteSize := by decide
    have hp0 : 0 < GenF.Layouts.Transcript.proof := by decide
    unfold proofAddr
    rw [hf _ fun hw => ?_]
    · exact h.proof
    rcases hW _ hw with hs' | ⟨h3, h4⟩ | he
    · exact V.notStep_ta hl (by omega) (by omega) (by omega) hs'
    · have := V.ta_off (x := R0 .x12 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof) (by omega) (by omega)
      omega
    · have := congrArg BitVec.toNat he; omega

/-- **The transcript across writes** that are a later step's or frame words, its proof's reference the entry's. -/
theorem tr_keep {lv : List Hole} {sp' : Word} {W : Word → Prop} {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap}
    {t' : Model.TState} (htr : TranscriptAtH env M (R0 .x12) t' bs)
    (hpa : proofAddr M (R0 .x12) = proofAddr m0 (R0 .x12)) (hA : AllocAt env.alloc M g lv) (hf : FrameW W M M')
    (hW : ∀ x, W x → StepW env lv sp' x ∨ ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568))
    (hl : ∀ b ∈ live0, b ∈ lv) (hsp : sp'.toNat ≤ (spOf R0).toNat) : TranscriptAtH env M' (R0 .x12) t' bs := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  refine htr.keep hf (fun x h1 h2 hw => ?_) (fun x h1 h2 hw => ?_) (fun b hb x h1 h2 hw => ?_)
  · rcases hW x hw with hs' | ⟨h3, h4⟩
    · exact V.notStep_ta hl (by omega) h1 h2 hs'
    · have := V.ta_off h1 h2; omega
  · have hal := htr.proof.aligned
    rw [hpa] at h1 h2 hal
    have ho := V.pre.2.1.2.2.2.1
    have hr := V.pre.2.1.2.1.2.2.1
    simp only [GenF.Layouts.Proof.byteSize] at h2 ho hr
    have hs2 : x.toNat < env.stackLimit.toNat ∨ top.toNat ≤ x.toNat := by
      rw [V.x2] at hr; unfold ReadOk at hr; omega
    rcases hW x hw with hs' | ⟨h3, h4⟩
    · exact notStep_off hA (sp := top) hs2 ho hl (by omega) (by omega) (by omega) hs'
    · omega
  · have hbl := hl b (V.pre.2.1.1 b hb)
    obtain ⟨c1, c2, c3⟩ := allocAt_block hA hbl
    rcases hW x hw with (⟨h5, h6⟩ | h | h | ⟨-, -, hp⟩) | ⟨h3, h4⟩
    · omega
    · exact h
    · omega
    · exact hp ⟨b, hbl, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
    · omega

/-- **The proof's blocks lie apart from the transcript**, as the transcript steps (`TranscriptAtH.clearGround`,
`sample_take`, `take_none`) ask. -/
theorem bs_apart {lv : List Hole} {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g lv)
    (hl : ∀ b ∈ live0, b ∈ lv) :
    ∀ b ∈ bs, b.addr + b.size ≤ (R0 .x12).toNat ∨ (R0 .x12).toNat + GenF.Layouts.Transcript.byteSize ≤ b.addr :=
  fun b hb => by
    have hap := V.pre.2.1.2.1.2.2.2 b hb
    obtain ⟨-, c2, -⟩ := allocAt_block hA (hl b (V.pre.2.1.1 b hb))
    have hao := env.alloc_ok.2.2.1
    have hlay := env.layout
    have hst := env.stat_le_stack
    have e : (BitVec.ofNat 64 b.addr).toNat = b.addr := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := env.stackLimit.isLt; omega)
    unfold Apart at hap
    rw [e] at hap
    exact hap

/-- The write set of a transcript method called at `sp'` (`GrindCheckC`'s): its stack and the transcript. -/
abbrev TrW (env : EnvH) (R0 : Reg → Word) (sp' : Word) : Word → Prop :=
  StackW env sp' fun a => (R0 .x12).toNat ≤ a.toNat ∧ a.toNat < (R0 .x12).toNat + GenF.Layouts.Transcript.byteSize

/-- **A transcript method's call keeps the frame's words.** -/
theorem call_frame {sp' : Word} {M M' : MachineState} (hf : FrameW (TrW env R0 sp') M M')
    (hsp : sp'.toNat ≤ (spOf R0).toNat) {x : Word} (h1 : (spOf R0).toNat ≤ x.toNat) (h2 : x.toNat < top.toNat) :
    M'.getMem x = M.getMem x :=
  hf x fun hw => by
    rcases hw with ⟨-, h⟩ | ⟨h3, h4⟩
    · omega
    · have := V.ta_off h3 h4; omega

/-- **`Fr` across a transcript method's call**, its proof's reference kept. -/
theorem fr_call {sp' : Word} {regs regs' : Reg → Word} {M M' : MachineState} (h : Fr env live0 R0 m0 regs M)
    (hf : FrameW (TrW env R0 sp') M M') (hsp : sp'.toNat ≤ (spOf R0).toNat) (hx2 : regs' .x2 = spOf R0)
    (hp : proofAddr M' (R0 .x12) = proofAddr M (R0 .x12)) : Fr env live0 R0 m0 regs' M' := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  refine ⟨hx2, h.frame.trans hf fun a ha => ?_, Saved.keep' h.saved (by omega) fun a h1 h2 =>
    V.call_frame hf hsp (by omega) (by omega), hp.trans h.proof⟩
  rcases ha with ⟨h1, h2⟩ | h3
  · exact .inl ⟨h1, by rw [V.x2]; omega⟩
  · exact .inr (.inr (.inr (.inr h3)))

/-- **`FrE` across a transcript method's call.** -/
theorem frE_call {sp' : Word} {regs regs' : Reg → Word} {M M' : MachineState} (h : FrE env live0 R0 m0 regs M)
    (hf : FrameW (TrW env R0 sp') M M') (hsp : sp'.toNat ≤ (spOf R0).toNat) (hx2 : regs' .x2 = spOf R0) :
    FrE env live0 R0 m0 regs' M' := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  refine ⟨hx2, h.frame.trans hf fun a ha => ?_, Saved.keep' h.saved (by omega) fun a h1 h2 =>
    V.call_frame hf hsp (by omega) (by omega)⟩
  rcases ha with ⟨h1, h2⟩ | h3
  · exact .inl ⟨h1, by rw [V.x2]; omega⟩
  · exact .inr (.inr (.inr (.inr h3)))

/-- **`HeapAt` across a transcript method's call**: it writes no hole and not the allocator. -/
theorem heap_call {sp' : Word} {live own : List Hole} {spent : Nat} {M M' : MachineState}
    (h : HeapAt env live0 τ0 live M own spent) (hf : FrameW (TrW env R0 sp') M M') :
    HeapAt env live0 τ0 live M' own spent := by
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => h.perm.symm.subset (List.mem_append_right _ hb)
  have hlim := V.lim
  have hW : ∀ x, TrW env R0 sp' x → ¬ StepW env live env.stackLimit x := fun x hx => by
    rcases hx with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact notStep_frame (Nat.le_refl _) (Nat.le_refl _) h1
    · exact V.notStep_ta hl (by omega) h1 h2
  obtain ⟨τ, ⟨g, hA, ho, hhi⟩, hτ⟩ := h.budget
  exact ⟨h.perm, ⟨τ, g, allocAt_frameW hA hf hW, ho, hhi⟩, ⟨τ, ⟨g, allocAt_frameW hA hf hW, ho, hhi⟩, hτ⟩⟩

/-- **The layouts across a transcript method's call.** -/
theorem layouts_call {sp' : Word} {live : List Hole} {spent : Nat} {M M' : MachineState} {bL : List Hole}
    (hh : HeapAt env live0 τ0 live M bL spent) (h : LayoutsAt l (spOf R0) M bL) (hf : FrameW (TrW env R0 sp') M M')
    (hsp : sp'.toNat ≤ (spOf R0).toNat) : LayoutsAt l (spOf R0) M' bL := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := hh.budget
  refine LayoutsAt.keep h (by omega) fun x hx => ?_
  rcases hx with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
  · exact V.call_frame hf hsp (by omega) (by omega)
  · have hbl : b ∈ live := hh.perm.symm.subset (List.mem_append_left _ hb)
    obtain ⟨c1, c2, -⟩ := allocAt_block hA hbl
    refine hf x fun hw => ?_
    rcases hw with ⟨h3, -⟩ | ⟨h3, h4⟩
    · omega
    · exact off_own hh.perm hA V.pre.2.1.2.2.1 h3 h4 b hb ⟨h1, h2⟩

/-- The frame's word at `c`. -/
theorem frame_toNat {c : Nat} (hc : c < 0x5d0) : (spOf R0 + BitVec.ofNat 64 c).toNat = (spOf R0).toNat + c := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  exact toNat_add_ofNat (by omega)

/-- **`Fr` across a store into the frame below the saves.** -/
theorem fr_store {c : Nat} (hc : c + 8 ≤ 0x568) (v : Word) {regs regs' : Reg → Word} {M : MachineState}
    (h : Fr env live0 R0 m0 regs M) (hx2 : regs' .x2 = spOf R0) :
    Fr env live0 R0 m0 regs' (M.setMem (spOf R0 + BitVec.ofNat 64 c) v) := by
  have e := V.frame_toNat (c := c) (by omega)
  refine V.fr_keep (lv := live0) (sp' := spOf R0) h ((FrameW.refl (· = spOf R0 + BitVec.ofNat 64 c) M).setMem rfl)
    (fun x hx => .inr (.inl ?_)) (fun _ hb => hb) (Nat.le_refl _) hx2
  subst hx
  omega

/-- **`HeapAt` across a store into the frame.** -/
theorem heap_store {c : Nat} (hc : c < 0x5d0) (v : Word) {live own : List Hole} {spent : Nat} {M : MachineState}
    (h : HeapAt env live0 τ0 live M own spent) :
    HeapAt env live0 τ0 live (M.setMem (spOf R0 + BitVec.ofNat 64 c) v) own spent := by
  have e := V.frame_toNat (c := c) hc
  have hs := V.sp_toNat
  have hlim := V.lim
  exact h.store (notStep_frame (sp := spOf R0) (sp' := spOf R0) (by omega) (Nat.le_refl _) (by omega))

/-- **The layouts across a store into the frame** off their headers, their blocks among the cut's. -/
theorem layouts_store {c : Nat} (hc : c + 8 ≤ 0x218 ∨ (0x2c0 ≤ c ∧ c < 0x5d0)) (v : Word) {live own bL : List Hole}
    {spent : Nat} {M : MachineState} (hh : HeapAt env live0 τ0 live M own spent) (hb : ∀ b ∈ bL, b ∈ own)
    (h : LayoutsAt l (spOf R0) M bL) : LayoutsAt l (spOf R0) (M.setMem (spOf R0 + BitVec.ofNat 64 c) v) bL := by
  have e := V.frame_toNat (c := c) (by omega)
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := hh.budget
  refine LayoutsAt.keep h (by omega) fun x hx => MachineState.getMem_setMem_ne fun hx' => ?_
  subst hx'
  rcases hx with ⟨h1, h2⟩ | ⟨b, hb', h1, h2⟩
  · omega
  · obtain ⟨c1, c2, -⟩ := allocAt_block hA (hh.perm.symm.subset (List.mem_append_left _ (hb b hb')))
    omega

/-- **The transcript across a store into the frame below the saves.** -/
theorem tr_store {c : Nat} (hc : c + 8 ≤ 0x568) (v : Word) {live own : List Hole} {spent : Nat} {M : MachineState}
    {t' : Model.TState} (hh : HeapAt env live0 τ0 live M own spent) (htr : TranscriptAtH env M (R0 .x12) t' bs)
    (hpa : proofAddr M (R0 .x12) = proofAddr m0 (R0 .x12)) :
    TranscriptAtH env (M.setMem (spOf R0 + BitVec.ofNat 64 c) v) (R0 .x12) t' bs := by
  have e := V.frame_toNat (c := c) (by omega)
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := hh.budget
  refine V.tr_keep (sp' := spOf R0) htr hpa hA ((FrameW.refl (· = spOf R0 + BitVec.ofNat 64 c) M).setMem rfl)
    (fun x hx => .inr ?_) (fun b hb => hh.perm.symm.subset (List.mem_append_right _ hb)) (Nat.le_refl _)
  subst hx
  omega

omit V in
/-- **A region the entry reads is outside `VW`**: kept by the function (`KeptH` at the entry) and apart from the slot
and the transcript. -/
theorem kept_vw {a x : Word} {n : Nat} (hk : KeptH env live0 [] (R0 .x2) a n)
    (h1 : Apart a n (R0 .x10) GenF.Layouts.ResultBusResult.byteSize)
    (h2 : Apart a n (R0 .x12) GenF.Layouts.Transcript.byteSize) (hx1 : a.toNat ≤ x.toNat)
    (hx2 : x.toNat < a.toNat + n) :
    ¬ VW env (R0 .x2) (R0 .x10) (R0 .x12) live0 x := by
  intro hv
  refine hk x hx1 hx2 ?_
  unfold Apart at h1 h2
  rcases hv with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h.1, h.2.1, fun ⟨b, hb, _, hm⟩ => h.2.2 b hb hm⟩))
  · omega
  · omega

/-- The layout's bytes lie below `2^64`, in a window. -/
theorem lay_end : (R0 .x11).toNat + GenF.Layouts.Layout.byteSize ≤ 0xc0000000 := by
  obtain ⟨-, -, -, ⟨-, h | ⟨b, hb, h1, h2⟩⟩, -⟩ := V.pre
  · exact h.2
  · obtain ⟨g, hA, -⟩ := V.heap
    obtain ⟨-, c2, -⟩ := allocAt_block hA hb
    have := V.win.heapEnd_le
    omega

/-- The layout's word at `c`. -/
theorem lay_toNat {c : Nat} (hc : c ≤ GenF.Layouts.Layout.byteSize) :
    (R0 .x11 + BitVec.ofNat 64 c).toNat = (R0 .x11).toNat + c := by
  have := V.lay_end
  exact toNat_add_ofNat (by omega)

/-- **The layout's word at `c` is the entry's** in a memory that keeps `Fr`'s frame. -/
theorem lay_word {M : MachineState} (h : FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m0 M) {c : Nat}
    (hc : c + 8 ≤ GenF.Layouts.Layout.byteSize) :
    M.getMem (R0 .x11 + BitVec.ofNat 64 c) = m0.getMem (R0 .x11 + BitVec.ofNat 64 c) := by
  obtain ⟨-, -, -, -, hk, -, -, -, -, -, -, -, -, -, -, ha1, ha2, -⟩ := V.pre
  have e := V.lay_toNat (c := c) (by omega)
  exact h _ (kept_vw hk ha1 ha2 (by omega) (by simp only [GenF.Layouts.Layout.byteSize] at hc ⊢; omega))

/-- **The layout's word at `c`** is in a window and aligned. -/
theorem lay_win {c : Nat} (hc : c + 8 ≤ GenF.Layouts.Layout.byteSize) (h8 : c % 8 = 0) :
    inWindow (R0 .x11 + BitVec.ofNat 64 c) 8 = true ∧ (R0 .x11 + BitVec.ofNat 64 c).toNat % 8 = 0 := by
  obtain ⟨-, -, -, ⟨hal, h | ⟨b, hb, h1, h2⟩⟩, -⟩ := V.pre
  all_goals have e := V.lay_toNat (c := c) (by omega)
  all_goals simp only [GenF.Layouts.Layout.byteSize] at hc ⊢
  · have hst := env.stat_le_stack
    have hge := V.win.alloc_ge
    have hlim := V.lim
    rw [V.x2] at h
    simp only [GenF.Layouts.Layout.byteSize] at h
    exact ⟨inWindow_iff.2 (.inr ⟨by omega, by omega⟩), by omega⟩
  · obtain ⟨g, hA, -⟩ := V.heap
    obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
    have := V.win.heapEnd_le
    have := V.win.heap_ge
    simp only [GenF.Layouts.Layout.byteSize] at h1 h2
    exact ⟨inWindow_iff.2 (.inl ⟨by omega, by omega⟩), by omega⟩

/-- **The function's own frame**, `[sp, top)`: what the prologue writes. -/
abbrev OwnW (R0 : Reg → Word) (top : Word) : Word → Prop :=
  fun a => (spOf R0).toNat ≤ a.toNat ∧ a.toNat < top.toNat

/-- **A word of the function's own frame**, `top` less at most `0x5d0`. -/
theorem own_word {c : Word} (hc : 2 ^ 64 - 0x5d0 ≤ c.toNat) : OwnW R0 top (top + c) := by
  have hsp := V.sp_toNat
  have hlim := V.lim
  have e := toNat_neg (t := top) (c := c) (k := 2 ^ 64 - c.toNat) (by have := c.isLt; omega) (by omega)
  exact ⟨by rw [e]; omega, by rw [e]; omega⟩

/-- **The function's own frame is inside `VW`.** -/
theorem own_vw {M : MachineState} (hf : FrameW (OwnW R0 top) m0 M) :
    FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m0 M := by
  have hsp := V.sp_toNat
  have hlim := V.lim
  exact fun a ha => hf a fun ⟨h1, h2⟩ => ha (.inl ⟨by omega, by rw [V.x2]; omega⟩)

/-- **`Fr` from the entry**, after writes into the function's own frame that leave the saves. -/
theorem fr_entry {regs : Reg → Word} {M : MachineState} (hf : FrameW (OwnW R0 top) m0 M) (hs : Saved (spOf R0) R0 M)
    (hx2 : regs .x2 = spOf R0) : Fr env live0 R0 m0 regs M := by
  have hsp := V.sp_toNat
  have hlim := V.lim
  refine ⟨hx2, V.own_vw hf, hs, ?_⟩
  have hn := (V.pre.2.1.2.1.1).nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have e : (R0 .x12 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat =
      (R0 .x12).toNat + GenF.Layouts.Transcript.proof :=
    toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)
  have hp : GenF.Layouts.Transcript.proof < GenF.Layouts.Transcript.byteSize := by decide
  unfold proofAddr
  refine hf _ fun ⟨h1, h2⟩ => ?_
  have := V.ta_off (x := R0 .x12 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof) (by omega) (by omega)
  omega

/-- **`HeapAt` from the entry**, nothing owned, after writes into the function's own frame. -/
theorem heap_entry {M : MachineState} (hf : FrameW (OwnW R0 top) m0 M) : HeapAt env live0 τ0 live0 M [] 0 := by
  have hsp := V.sp_toNat
  have hlim := V.lim
  obtain ⟨g, hA, ho, hhi⟩ := V.heap
  have hA' : AllocAt env.alloc M g live0 :=
    allocAt_frameW (sp := spOf R0) hA hf fun x ⟨h1, _⟩ => notStep_frame (by omega) (Nat.le_refl _) h1
  exact ⟨List.Perm.refl _, ⟨τ0, g, hA', ho, hhi⟩, ⟨τ0, ⟨g, hA', ho, hhi⟩, by omega⟩⟩

/-- **The transcript from the entry**, after writes into the function's own frame. -/
theorem tr_entry {M : MachineState} (hf : FrameW (OwnW R0 top) m0 M) : TranscriptAtH env M (R0 .x12) t bs := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have htr := V.pre.2.1.2.1.1
  obtain ⟨g, hA, -, -⟩ := V.heap
  refine htr.keep hf (fun x h1 h2 ⟨h3, h4⟩ => ?_) (fun x h1 h2 ⟨h3, h4⟩ => ?_) (fun b hb x h1 h2 ⟨h3, h4⟩ => ?_)
  · have := V.ta_off h1 h2; omega
  · have hal := htr.proof.aligned
    have hr := V.pre.2.1.2.1.2.2.1
    simp only [GenF.Layouts.Proof.byteSize] at h2 hr
    rw [V.x2] at hr; unfold ReadOk at hr; omega
  · obtain ⟨c1, c2, -⟩ := allocAt_block hA (V.pre.2.1.1 b hb)
    omega

/-- **A word of a layout's block is the entry's** in a memory that keeps `Fr`'s frame. -/
theorem blk_word {M : MachineState} (h : FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m0 M) {b : Hole}
    (hb : b ∈ bl) {x : Word} (h1 : b.addr ≤ x.toNat) (h2 : x.toNat < b.addr + b.size) : M.getMem x = m0.getMem x := by
  obtain ⟨-, -, -, -, -, hbl, -, -, -, -, -, -, -, -, -, -, -, -, -, hap⟩ := V.pre
  obtain ⟨g, hA, -⟩ := V.heap
  obtain ⟨c1, c2, -⟩ := allocAt_block hA (hbl b hb).1
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have := V.win.heapEnd_le
  obtain ⟨ha1, ha2⟩ := hap b (List.mem_append_left _ hb)
  have e : (BitVec.ofNat 64 b.addr).toNat = b.addr := by rw [BitVec.toNat_ofNat]; omega
  unfold Apart at ha1 ha2
  rw [e] at ha1 ha2
  refine h x fun hv => ?_
  rcases hv with ⟨h3, -⟩ | ⟨h3, h4⟩ | ⟨-, -, h3⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · omega
  · omega
  · exact h3 b (hbl b hb).1 ⟨h1, h2⟩
  · omega
  · omega

/-- **A layout's `Vec<BusBlock>` as `bus_layout` reads it**: its blocks' sizes from the pointer word
(`BlocksLogRowsAt`) in a memory that keeps `Fr`'s frame, kept by and readable to a call from any `sp'`, the byte
count's bound, and the length word. -/
theorem blocks_pre {a : Word} {xs : List BusBlock} {bp live : List Hole} {M : MachineState} {sp' : Word}
    (hv : VecAtH GenF.Layouts.BusBlock.byteSize BusBlockAtH m0 a xs bp) (hbp : ∀ b ∈ bp, b ∈ bl)
    (hM : FrameW (VW env (R0 .x2) (R0 .x10) (R0 .x12) live0) m0 M) (hl : ∀ b ∈ live0, b ∈ live) :
    BusLayout.BlocksLogRowsAt M (m0.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)) xs ∧
      KeptH env live [] sp' (m0.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
        (GenF.Layouts.BusBlock.byteSize * xs.length) ∧
      (xs = [] ∨ ReadOk env sp' (m0.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
        (GenF.Layouts.BusBlock.byteSize * xs.length)) ∧
      GenF.Layouts.Placement.byteSize * (3 + xs.length) ≤ 2 ^ 63 - 1 ∧
      m0.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 xs.length := by
  obtain ⟨cap, ptr, buf, ebs, -, hptr, hlen, hle, -, hend, hbuf, hebs, hel, rfl⟩ := hv
  obtain ⟨-, -, -, -, -, hbl, -⟩ := V.pre
  obtain ⟨g, hA, -⟩ := V.heap
  have hlay := env.layout
  have hw1 := V.win.heapEnd_le
  have hw2 := V.win.heap_ge
  rw [hptr]
  simp only [GenF.Layouts.BusBlock.byteSize, GenF.Layouts.Placement.byteSize] at hend hel hbuf ⊢
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · have hx : xs = [] := List.length_eq_zero_iff.1 h0
    subst hx
    exact ⟨⟨by simp; omega, .inl rfl, fun k hk => absurd hk (by simp)⟩, KeptH.zero, .inl rfl, by simp, hlen⟩
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  have hb : b ∈ bl := hbp b (by simp)
  obtain ⟨c1, c2, -⟩ := allocAt_block hA (hbl b hb).1
  have hb8 := (hbl b hb).2
  have hsz : 48 * cap ≤ b.size := hbs ▸ le_alignSize _
  have h48 : GenF.Layouts.BusBlock.byteSize = 48 := rfl
  refine ⟨⟨by rw [h48]; omega, .inr (by omega), fun k hk => ?_⟩, KeptH.of_block (hl b (hbl b hb).1) (by simp)
    (by omega) (by simp only [Hole.stop]; omega) c1 c2, .inr (.inr ⟨by
      rw [inWindow_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; left; constructor <;> omega,
      .inl (by have := env.stat_le_stack; omega)⟩), by omega, hlen⟩
  have hk' : k < ebs.length := by omega
  obtain ⟨hlr, -, -, hw, -⟩ := hel k hk hk'
  have e : ptr + BitVec.ofNat 64 (48 * k + GenF.Layouts.BusBlock.log_rows) =
      ptr + BitVec.ofNat 64 (48 * k) + BitVec.ofNat 64 GenF.Layouts.BusBlock.log_rows := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have hk48 : 48 * k + 48 ≤ 48 * cap := by omega
  refine ⟨hlr, ?_⟩
  rw [e, ← hw]
  simp only [GenF.Layouts.BusBlock.log_rows]
  refine V.blk_word hM hb ?_ ?_ <;> rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega),
    toNat_add_ofNat (by omega)] <;> omega

end Vx

end

end Rv64mc.ProofF.Bus.VerifyBusBalance
