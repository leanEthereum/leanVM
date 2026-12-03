/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.Concat

  **What the `concat`s share** (`[&[Form]]::concat`, `[&[E]]::concat`, `[Vec<E>; 2]::concat`): their 96-byte frame
  (`ra`, `s0` to `s6` saved below the entry `sp`), and what a step of a run that writes only where `StepW` of the
  entry's blocks in use says keeps: the caller's stack, the blocks in use, an input range readable and `OffFree`.

  ## Main definitions

  * `Concat.Saved`, `Concat.memP`: the saved registers in the frame, the prologue's eight stores

  ## Main results

  * `flatten_take_succ`, `shl4_eq`: a prefix of a list of lists grown by one, `n << 4` as a word
  * `Concat.live_bound`: a block in use inside the heap, ending below the allocator's top bound
  * `Concat.not_stepW_above`, `Concat.not_stepW_live`, `Concat.not_stepW_in`: words `StepW` does not write
  * `Concat.saved_keep`, `Concat.memP_ok`: the saved registers kept, the prologue's frame
-/

import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mc.Tactic.Heap

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap

theorem flatten_take_succ {α : Type} {ss : List (List α)} {k : Nat} (hk : k < ss.length) :
    (ss.take (k + 1)).flatten = (ss.take k).flatten ++ ss[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.flatten_append, List.flatten_singleton]

/-- **`n << 4` is `16 n`** as a word. -/
theorem shl4_eq (n : Nat) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

namespace Concat

/-- **The saved registers** in the frame: `ra` at `top - 8`, `s0`, `s1`, `s2` to `s6` below it. -/
def Saved (top ret : Word) (R0 : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = R0 .x8 ∧
    M.getMem (top + 18446744073709551592#64) = R0 .x9 ∧ M.getMem (top + 18446744073709551584#64) = R0 .x18 ∧
    M.getMem (top + 18446744073709551576#64) = R0 .x19 ∧ M.getMem (top + 18446744073709551568#64) = R0 .x20 ∧
    M.getMem (top + 18446744073709551560#64) = R0 .x21 ∧ M.getMem (top + 18446744073709551552#64) = R0 .x22

/-- **The memory after the prologue**: `ra`, `s0`, `s1`, `s2` to `s6` stored below `top`. -/
abbrev memP (m : MachineState) (top ret : Word) (R0 : Reg → Word) : MachineState :=
  (((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (R0 .x8)).setMem
    (top + 18446744073709551592#64) (R0 .x9)).setMem (top + 18446744073709551584#64) (R0 .x18)).setMem
    (top + 18446744073709551576#64) (R0 .x19)).setMem (top + 18446744073709551568#64) (R0 .x20)).setMem
    (top + 18446744073709551560#64) (R0 .x21)).setMem (top + 18446744073709551552#64) (R0 .x22)

variable {env : EnvH} {top ret : Word} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole}

/-- **A block in use**: inside the heap, ending below the allocator's top bound `τ`, nonempty. -/
theorem live_bound {ae : AllocEnv} {m : MachineState} {h : LHeap} {τ : Nat} (hA : AllocAt ae m h live)
    (hτ : h.list.hi ≤ τ) {b : Hole} (hb : b ∈ live) :
    ae.bottom ≤ b.addr ∧ b.stop ≤ ae.top ∧ b.stop ≤ τ ∧ 0 < b.size := by
  have hk := hA.1.2.2.1.block b hb
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  have := hA.1.2.2.1.stop_le_hi hb
  have : 0 < minSize := by decide
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **The caller's stack at and above the entry `sp` is not written.** -/
theorem not_stepW_above (hstk : env.stackLimit.toNat ≤ top.toNat) {a : Word} (h : top.toNat ≤ a.toNat) :
    ¬ StepW env live top a := by
  have := env.stat_le_stack
  have := env.layout
  rintro (h' | h' | h' | h')
  · omega
  · exact h'
  · omega
  · omega

/-- **A word inside a block in use is not written**, whatever the step's `sp`. -/
theorem not_stepW_live {m : MachineState} {h : LHeap} (hA : AllocAt env.alloc m h live) {sp a : Word} {b : Hole}
    (hb : b ∈ live) (hm : b.Mem a.toNat) : ¬ StepW env live sp a := by
  have f2 := env.alloc_ok.2.2.1
  have := env.layout
  obtain ⟨b1, b2, -, -⟩ := live_bound hA le_rfl hb
  simp only [Hole.Mem, Hole.stop] at hm b2
  rintro (h' | h' | h' | ⟨-, -, hp⟩)
  · omega
  · exact h'
  · omega
  · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **An input range is not written**: readable (below the stack limit or at and above `sp`) and `OffFree`. -/
theorem not_stepW_in {m : MachineState} {h : LHeap} (hA : AllocAt env.alloc m h live) {a y : Word} {n : Nat}
    (hs : a.toNat + n ≤ env.stackLimit.toNat ∨ top.toNat ≤ a.toNat) (ho : OffFree env live a n)
    (h1 : a.toNat ≤ y.toNat) (h2 : y.toNat < a.toNat + n) : ¬ StepW env live top y := by
  rcases ho with ho | ⟨ho1, ho2⟩ | ⟨b, hb, hb1, hb2⟩
  · omega
  · rintro (h' | h' | h' | ⟨h', h'', -⟩)
    · omega
    · exact h'
    · omega
    · omega
  · exact not_stepW_live hA hb (by simp only [Hole.Mem, Hole.stop]; omega)

/-- **The saved registers kept** by a memory equal on the frame's top 64 bytes. -/
theorem saved_keep {M M' : MachineState} (hst : 96 ≤ top.toNat) (hsv : Saved top ret R0 M)
    (hk : ∀ a : Word, top.toNat - 64 ≤ a.toNat → a.toNat < top.toNat → M'.getMem a = M.getMem a) :
    Saved top ret R0 M' := by
  have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_neg rfl (by omega)
  have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_neg rfl (by omega)
  have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_neg rfl (by omega)
  have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_neg rfl (by omega)
  have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_neg rfl (by omega)
  have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_neg rfl (by omega)
  have e56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 := toNat_neg rfl (by omega)
  have e64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := toNat_neg rfl (by omega)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hsv
  exact ⟨(hk _ (by omega) (by omega)).trans s1, (hk _ (by omega) (by omega)).trans s2,
    (hk _ (by omega) (by omega)).trans s3, (hk _ (by omega) (by omega)).trans s4,
    (hk _ (by omega) (by omega)).trans s5, (hk _ (by omega) (by omega)).trans s6,
    (hk _ (by omega) (by omega)).trans s7, (hk _ (by omega) (by omega)).trans s8⟩

/-- **The prologue's memory**: written only in the frame, the saved registers in place. -/
theorem memP_ok (hstk : env.stackLimit.toNat + 96 ≤ top.toNat) :
    FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m0 (memP m0 top ret R0) ∧
      Saved top ret R0 (memP m0 top ret R0) := by
  have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_neg rfl (by omega)
  have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_neg rfl (by omega)
  have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_neg rfl (by omega)
  have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_neg rfl (by omega)
  have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_neg rfl (by omega)
  have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_neg rfl (by omega)
  have e56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 := toNat_neg rfl (by omega)
  have e64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := toNat_neg rfl (by omega)
  refine ⟨(((((((((FrameW.refl _ _).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
    ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
    ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩), ?_⟩
  unfold memP Saved
  simp (disch := (apply Tactic.ne_of_toNat; simp only [e8, e16, e24, e32, e40, e48, e56, e64]; omega)) only
    [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, and_self]

end Concat

end Rv64mc.ProofF.Shared
