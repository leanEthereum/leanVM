/-
  Rv64mcFaithful.ProofF.RingSwitch.Help

  What `ring_switch`'s parts share and the executor lacks on `HoldsTH`: a store's `noCodeAt` from the entry's
  `WindowsH` (`rv_symT`'s closer reads today's `Windows` by name) and the closing macro over it, and the frame
  invariant the parts carry (`Kept`). The allocator's steps are `Heap/Step.lean`'s.

  ## Main results

  * `noCodeAt_of_windowsH`
  * `Kept`, `saved_frame`, `slot_toNat`, `tr_keep`, `above_input`, `stackW_heapW`
  * `rs_nocode h`: a goal `noCodeAt M x n = true` from the entry's `h : WindowsH env top m`
-/

import Rv64mcFaithful.ProofF.RingSwitch.Defs
import Rv64mc.Tactic.SymT
import Rv64mc.CoreH.Tactic
import Rv64mcFaithful.ProofF.Heap.Step

namespace Rv64mc.ProofF.RingSwitch

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap

/-- A store in a window hits no code, in a memory whose code map is the entry's. -/
theorem noCodeAt_of_windowsH {env : EnvH} {top : Word} {m M : MachineState} (hw : WindowsH env top m)
    (hc : M.code = m.code) {x : Word} {n : Nat} (hx : inWindow x n = true) (hn : 0 < n) :
    RiscvZkvm.Rv64.noCodeAt M x n = true := by
  simpa only [RiscvZkvm.Rv64.noCodeAt, hc] using hw.noCodeAt hx hn

/-! ## What the parts keep -/

/-- A store at another offset from the same base. -/
theorem getMem_setMem_off {M : MachineState} {t c d v : Word} (h : c ≠ d) :
    (M.setMem (t + d) v).getMem (t + c) = M.getMem (t + c) :=
  MachineState.getMem_setMem_ne fun he => h ((BitVec.add_right_inj t).1 he)

/-- The saved registers' slots, `top - 8` (`ra`) down to `top - 104` (`s11`). -/
abbrev slotOffs : List Word :=
  [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
    18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
    18446744073709551544#64, 18446744073709551536#64, 18446744073709551528#64, 18446744073709551520#64,
    18446744073709551512#64]

/-- The values the slots hold: the return address and the entry's `s0` to `s11`. -/
abbrev slotVals (ret : Word) (regs : Reg → Word) : List Word :=
  [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24, regs .x25,
    regs .x26, regs .x27]

/-- **What every part keeps since the entry**: the slots, the frame over the contract's write set, the static data,
the code map, the transcript. -/
def Kept (env : EnvH) (Tr : Word → MachineState → Prop) (live own : List Hole) (ret top : Word) (regs : Reg → Word)
    (m M : MachineState) : Prop :=
  Rv64mc.Proof.Runtime.SavedT.Saved top slotOffs (slotVals ret regs) M ∧
    FrameW (HeapW env live own RsOut regs m) m M ∧ env.Static M ∧ M.code = m.code ∧ Tr (regs .x14) M

/-- The stack below `top` and the transcript are in the contract's write set. -/
theorem stackW_heapW {env : EnvH} {live own : List Hole} {regs : Reg → Word} {m : MachineState} {top : Word}
    (ht : regs .x2 = top) {a : Word} (h : StackW env top (TrOut (regs .x14)) a) :
    HeapW env live own RsOut regs m a := by
  rcases h with h | h
  · exact HeapW.stack h.1 (ht ▸ h.2)
  · exact HeapW.out (Or.inr h)

/-- A write set on the stack and the transcript misses the allocator's static and the heap. -/
theorem stackW_apart {env : EnvH} {top T a : Word} (hT : env.stackLimit.toNat ≤ T.toNat)
    (h : StackW env top (TrOut T) a) :
    ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
      ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) := by
  have := env.stat_le_stack
  have := env.layout
  rcases h with h | h <;> unfold TrOut at * <;> omega

/-- A write set on the stack and the transcript misses the static data. -/
theorem stackW_static {env : EnvH} {top T a : Word} (hT : env.stackLimit.toNat ≤ T.toNat)
    (h : StackW env top (TrOut T) a) : a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat := by
  have := env.layout
  rcases h with h | h <;> unfold TrOut at * <;> omega

/-- **The transcript kept by a frame** missing its words past the pending challenge, the input below the heap. -/
theorem tr_keep {env : EnvH} {Tr : Word → MachineState → Prop} (hTL : TrLocal env Tr) {T : Word} {W : Word → Prop}
    {m M : MachineState} (hT : Tr T m) (hf : FrameW W m M)
    (hW : ∀ a, W a → (a.toNat < T.toNat + 24 ∨ T.toNat + trSize ≤ a.toNat) ∧ (env.alloc.bottom ≤ a.toNat ∨
      (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize))) :
    Tr T M :=
  hTL T m M hT fun a h => hf a fun hw => by have := hW a hw; omega

/-- A word on the stack, or of the heap or the allocator's static, is past the input. -/
theorem above_input {env : EnvH} {a : Word} (h : env.stackLimit.toNat ≤ a.toNat ∨
    (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) ∨
    (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize)) :
    env.alloc.bottom ≤ a.toNat ∨ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) := by
  have := env.stat_le_stack
  have := env.alloc_ok.2.1
  have := env.layout
  omega

/-- **The slots kept by a frame missing them.** -/
theorem saved_frame {top : Word} {W : Word → Prop} {X M : MachineState} :
    ∀ {cs vs : List Word}, Rv64mc.Proof.Runtime.SavedT.Saved top cs vs X → FrameW W X M →
      (∀ c ∈ cs, ¬ W (top + c)) → Rv64mc.Proof.Runtime.SavedT.Saved top cs vs M
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, _, _ => trivial
  | c :: cs, v :: vs, ⟨h, ht⟩, hf, hw => ⟨by rw [hf _ (hw c (by simp)), h],
      saved_frame ht hf fun c' hc' => hw c' (by simp [hc'])⟩

/-- The slots lie in the 104 bytes below `top`. -/
theorem slot_toNat {top c : Word} (ht : 104 ≤ top.toNat) (hc : c ∈ slotOffs) :
    top.toNat - 104 ≤ (top + c).toNat ∧ (top + c).toNat + 8 ≤ top.toNat := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rw [BitVec.toNat_add]
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [BitVec.toNat_ofNat] <;> omega

end Rv64mc.ProofF.RingSwitch

/-- **`rs_nocode h`**: `noCodeAt M x n = true` from the entry's `h : WindowsH env top m`, the code map through the
stores by `simp` (after a call, from its code fact in the context), the window by `rv_closeT`. -/
macro "rs_nocode " h:term : tactic => `(tactic|
  (refine Rv64mc.ProofF.RingSwitch.noCodeAt_of_windowsH $h ?_ ?_ (by decide)
   · try simp only [RiscvZkvm.Rv64.MachineState.code_setMem, RiscvZkvm.Rv64.MachineState.code_setByte]
     try first | rfl | assumption | exact Eq.trans ‹_› ‹_›
   · rv_closeT))

