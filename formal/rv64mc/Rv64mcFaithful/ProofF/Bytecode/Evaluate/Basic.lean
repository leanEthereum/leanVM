/-
  Rv64mcFaithful.ProofF.Bytecode.Evaluate.Basic

  **`Bytecode::evaluate`: the frame between its parts** (wave B2, `campaign/faithful/maps/bytecode_evaluate.md`).
  The frame is `0x1d0` bytes (`sp = top - 0x1d0`), the thirteen saves in its last 104. From the end of the entry
  (memory `M1`) to the exit the code writes only its frame below the saves and `clmul`'s stack, so the loops carry
  `Fr` (the memory kept outside that region since `M1`) and the frame's constants (`Masks`, `Cst`).

  ## Main definitions

  * `At`, `Fr`, `Rd`, `Masks`, `Cs`, `Cst`

  ## Main results

  * `Fr.trans`, `Fr.rd`, `Fr.stk`, `getMem_setMem_off`
-/

import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Defs
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mc.GenF.Tmpl.Verifier.Bytecode.Bytecode.Evaluate
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Bytecode.Evaluate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared

/-- The state at body index `pc` of function `i` (label `N` is at index `2 N`). -/
abbrev At (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The memory kept since `M1`**: outside the frame below the saves (`[stackLimit, top - 104)`), the static data,
the code. -/
def Fr (env : EnvH) (top : Word) (M1 M : MachineState) : Prop :=
  FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 104) M1 M ∧ env.Static M ∧
    M.code = M1.code

theorem Fr.refl (env : EnvH) (top : Word) {M : MachineState} (hs : env.Static M) : Fr env top M M :=
  ⟨FrameW.refl _ _, hs, rfl⟩

theorem Fr.trans {env : EnvH} {top : Word} {M1 M M' : MachineState} (h : Fr env top M1 M)
    (h' : Fr env top M M') : Fr env top M1 M' :=
  ⟨fun a ha => (h'.1 a ha).trans (h.1 a ha), h'.2.1, h'.2.2.trans h.2.2⟩

/-- **A word read through `Fr`**: 8-aligned, in a window, outside the frame below the saves. -/
def Rd (env : EnvH) (top a : Word) : Prop :=
  inWindow a 8 = true ∧ a.toNat % 8 = 0 ∧ ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 104)

theorem Fr.rd {env : EnvH} {top a : Word} {M1 M : MachineState} (h : Fr env top M1 M) (hr : Rd env top a) :
    M.getMem a = M1.getMem a :=
  h.1 a hr.2.2

/-- A store to a frame slot keeps `Fr`. -/
theorem Fr.stk {env : EnvH} {top a v : Word} {M1 M : MachineState} (h : Fr env top M1 M)
    (h1 : env.stackLimit.toNat ≤ a.toNat) (h2 : a.toNat < top.toNat - 104) : Fr env top M1 (M.setMem a v) := by
  have hl := env.layout
  refine ⟨fun b hb => ?_, EnvH.static_setMem_stack h.2.1 h1, by simp only [MachineState.code_setMem]; exact h.2.2⟩
  have hb' : ¬ (env.stackLimit.toNat ≤ b.toNat ∧ b.toNat < top.toNat - 104) := hb
  rw [MachineState.getMem_setMem_ne fun e => hb' (by subst e; exact ⟨h1, h2⟩)]
  exact h.1 b hb

/-- A store to `t + d` keeps the word at `t + c`, `c ≠ d`. -/
theorem getMem_setMem_off {M : MachineState} {t c d v : Word} (h : c ≠ d) :
    (M.setMem (t + d) v).getMem (t + c) = M.getMem (t + c) :=
  MachineState.getMem_setMem_ne fun he => h ((BitVec.add_right_inj t).1 he)

/-- **The masks of the inlined products**, in the frame (`sp = top - 0x1d0`): the class masks at `0x118`, `0x120`,
`0x0e8`, `0x0f0`, the reversal masks at `0x130`, `0x128`, `0x078`, `0x070`, `0x068`. -/
def Masks (top : Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551432#64) = 0x1111111111111111#64 ∧
  M.getMem (top + 18446744073709551440#64) = 0x2222222222222222#64 ∧
  M.getMem (top + 18446744073709551384#64) = 0x4444444444444444#64 ∧
  M.getMem (top + 18446744073709551392#64) = 0x8888888888888888#64 ∧
  M.getMem (top + 18446744073709551456#64) = 0xff000000#64 ∧
  M.getMem (top + 18446744073709551448#64) = 0xff00#64 ∧
  M.getMem (top + 18446744073709551272#64) = 0x0f0f0f0f#64 ∧
  M.getMem (top + 18446744073709551264#64) = 0x33333333#64 ∧
  M.getMem (top + 18446744073709551256#64) = 0x55555555#64

/-- **The frame's other constants after the entry**: the result slot's address, the low table's capacity, pointer
and length, the high table's capacity and pointer, the blocks' pointer and the zip's length `n`. -/
structure Cs where
  res : Word
  lcap : Word
  lptr : Word
  llen : Word
  hcap : Word
  hptr : Word
  bptr : Word
  nn : Word

/-- **The constants' slots**: `0x010` the slot, `0x008`, `0x060`, `0x058` the low table, `0x000`, `0x028` the high
table, `0x020` the blocks, `0x018` `n`; and the masks. -/
def Cst (top : Word) (c : Cs) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551168#64) = c.res ∧ M.getMem (top + 18446744073709551160#64) = c.lcap ∧
  M.getMem (top + 18446744073709551248#64) = c.lptr ∧ M.getMem (top + 18446744073709551240#64) = c.llen ∧
  M.getMem (top + 18446744073709551152#64) = c.hcap ∧ M.getMem (top + 18446744073709551192#64) = c.hptr ∧
  M.getMem (top + 18446744073709551184#64) = c.bptr ∧ M.getMem (top + 18446744073709551176#64) = c.nn ∧
  Masks top M

/-- **The frame words the loops keep across a part**, as offsets from `top`: `Cst`'s slots, the accumulator
(`0x048`, `0x050`), the block index (`0x040`), the weight (`0x038`, `0x030`), the members' count and pointer (`0x088`,
`0x080`). -/
def keepOffs : List Word :=
  [18446744073709551168#64, 18446744073709551160#64, 18446744073709551248#64, 18446744073709551240#64,
    18446744073709551152#64, 18446744073709551192#64, 18446744073709551184#64, 18446744073709551176#64,
    18446744073709551432#64, 18446744073709551440#64, 18446744073709551384#64, 18446744073709551392#64,
    18446744073709551456#64, 18446744073709551448#64, 18446744073709551272#64, 18446744073709551264#64,
    18446744073709551256#64, 18446744073709551224#64, 18446744073709551232#64, 18446744073709551216#64,
    18446744073709551208#64, 18446744073709551200#64, 18446744073709551288#64, 18446744073709551280#64]

/-- **`keepOffs`' words kept** from `M` to `M'`. -/
def Keep (top : Word) (M M' : MachineState) : Prop :=
  ∀ o ∈ keepOffs, M'.getMem (top + o) = M.getMem (top + o)

theorem Keep.refl (top : Word) (M : MachineState) : Keep top M M := fun _ _ => rfl

theorem Keep.trans {top : Word} {M M' M'' : MachineState} (h : Keep top M M') (h' : Keep top M' M'') :
    Keep top M M'' := fun o ho => (h' o ho).trans (h o ho)

theorem Keep.cst {top : Word} {c : Cs} {M M' : MachineState} (h : Keep top M M') (hc : Cst top c M) :
    Cst top c M' := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := hc
  simp only [Keep, keepOffs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, -⟩ := h
  exact ⟨k1.trans c1, k2.trans c2, k3.trans c3, k4.trans c4, k5.trans c5, k6.trans c6, k7.trans c7, k8.trans c8,
    k9.trans d1, k10.trans d2, k11.trans d3, k12.trans d4, k13.trans d5, k14.trans d6, k15.trans d7, k16.trans d8,
    k17.trans d9⟩

end Rv64mc.ProofF.Bytecode.Evaluate
