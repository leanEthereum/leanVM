/-
  Rv64mc.Proof.Bytecode.EvaluateT

  `<Bytecode>::evaluate(&self, point) -> Result<E, VerifierError>` is total (`total`, of `specT`), safety only: from
  the result's slot and the bytecode owned, in windows and 8-byte aligned, the bytecode's blocks a vector of `24`-byte
  headers (`VecT`) each satisfying `ESumBlocksT.BlocksW` (the shape `ESumBlocksT` asks: each block's elements owned,
  in a window, aligned, each element's `u16`s `U16sW`), and the point `EqKernelT.SliceT`, it returns, writing at most
  the slot besides its stack and what it allocates, or the run ends with `a0 = 2` where `eq_kernel` or the sum does.
  The value is not stated.

  The code checks `point.len() < 64` and `self.len == 1 << point.len()` (else `Err`), builds `low_weights` and
  `high_weights` with `eq_kernel` (the first `min(len, 14)` coordinates, then the rest) in its frame, then the sum's
  zip iterator (the blocks, `high_weights`, index `0`, the shorter length, a reference to `&low_weights`) in eight frame
  stores, and calls the sum (`ESumBlocksT`). Cut after the second `eq_kernel` (`at66`: `mid_ok` carries `Mem`, both
  results' `VecT` and every owned word across the two calls; `tail`: the iterator's stores, read back by the `ch_*`
  lemmas, the sum and the return, `post_ok`).

  ## Main definitions

  * `PreT`, `specT`, `Mem`, `TInv`

  ## Main results

  * `blocksW_keep`, `ch_keep`, `ch_next`, `mem_chain`, `post_ok`, `mid_ok`, `tail`, `at66`, `total`
-/

import Rv64mc.Proof.Field.ESumBlocksT
import Rv64mc.Proof.Multilinear.EqKernelT
import Rv64mc.Gen.Tmpl.Verifier.Bytecode.Bytecode.Evaluate

namespace Rv64mc.Proof.Bytecode.EvaluateT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Field.ESumBlocksT (BlocksW)
open Rv64mc.Proof.Field.ESumBlockT (U16sW)
open Rv64mc.Gen.Verifier.Bytecode.Bytecode.Evaluate (Link tmpl)

/-- `U16sW` of a memory agreeing on the elements' words. -/
theorem u16sW_keep {env : Env} {m M : MachineState} {q : Word} {n : Nat} (hq : q.toNat + 32 * n < 2 ^ 64)
    (hk : ∀ b : Word, q.toNat ≤ b.toNat → b.toNat + 8 ≤ q.toNat + 32 * n → M.getMem b = m.getMem b)
    (h : U16sW env m q n) : U16sW env M q n :=
  Field.ESumBlocksT.u16sW_keep hq hk h

/-- **`BlocksW` kept** by a memory agreeing on every word below `NEXT` at `m` or at or above `top`, `NEXT` no lower,
    for a stack pointer no higher. -/
theorem blocksW_keep {env : Env} {m M : MachineState} {top top' a : Word} {i n : Nat}
    (h : BlocksW env m top a i n) (hoa : env.Owned m top a (24 * n))
    (hk : ∀ b : Word, b.toNat + 8 ≤ (env.next m).toNat ∨ top.toNat ≤ b.toNat → M.getMem b = m.getMem b)
    (hn : (env.next m).toNat ≤ (env.next M).toNat) (ht : top'.toNat ≤ top.toNat) : BlocksW env M top' a i n := by
  intro j hij hjn
  have hl := hoa.2
  have e : ∀ c : Nat, c < 24 → (a + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 c).toNat = a.toNat + 24 * j + c :=
    fun c hc => by rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have k8 : M.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64) = m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64) :=
    hk _ (by have := e 8 (by omega); rcases hoa.1 with h' | h' <;> omega)
  have k16 : M.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64) = m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64) :=
    hk _ (by have := e 16 (by omega); rcases hoa.1 with h' | h' <;> omega)
  obtain ⟨hw, hu⟩ := h j hij hjn
  rw [k8, k16]
  refine ⟨hw.imp_right fun ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, ⟨h3.1.imp (fun h' => by omega) (fun h' => by omega), h3.2⟩⟩, ?_⟩
  rcases hw with h0 | ⟨h1, -, h3⟩
  · intro k hk; rw [h0] at hk; omega
  · have := h1.lt
    refine u16sW_keep (by omega) (fun b hb1 hb2 => hk b ?_) hu
    rcases h3.1 with h' | h' <;> omega

/-- The total precondition: the result's slot (`a0`, `24` bytes) and the bytecode (`a1`, `32` bytes) in windows,
    8-byte aligned and the caller's; the blocks (`a1`'s `Vec`) a vector of `24`-byte headers (`VecT`), each block
    `BlocksW` from `0`; the point (`a2`, `a3`) `EqKernelT.SliceT`. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  InWin env (regs .x10) 24 ∧ (regs .x10).toNat % 8 = 0 ∧ env.Owned m (regs .x2) (regs .x10) 24 ∧
    InWin env (regs .x11) 32 ∧ (regs .x11).toNat % 8 = 0 ∧ env.Owned m (regs .x2) (regs .x11) 32 ∧
    VecT env m (regs .x11) 24 ∧ BlocksW env m (regs .x2) (vecPtr m (regs .x11)) 0 (vecLen m (regs .x11)).toNat ∧
    Multilinear.EqKernelT.SliceT env (regs .x12) (regs .x13).toNat

/-- **The total contract of `Bytecode::evaluate`**: it returns, writing at most the result's slot besides its stack
    and what it allocates, or ends the run with `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (fun _ _ _ _ => True) (Spec.Whir.SretOut 24) (Stop := AbortStop)

/-- A read of the word just stored. -/
theorem rd_eq {m : MachineState} {a b v : Word} (h : b = a) : (m.setMem a v).getMem b = v := by
  rw [h]; exact MachineState.getMem_setMem_eq

/-- A read past a store to another word. -/
theorem rd_ne {m : MachineState} {a b v : Word} (h : b ≠ a) : (m.setMem a v).getMem b = m.getMem b :=
  MachineState.getMem_setMem_ne h

/-- The memory after the iterator's eight frame stores, from `top - 112` (the reference to `&low_weights`) to
    `top - 56`. -/
abbrev chain (M : MachineState) (top v0 v1 v2 v3 v4 v5 v6 v7 : Word) : MachineState :=
  ((((((((M.setMem (top + 18446744073709551504#64) v0).setMem (top + 18446744073709551512#64) v1).setMem
    (top + 18446744073709551520#64) v2).setMem (top + 18446744073709551528#64) v3).setMem
    (top + 18446744073709551536#64) v4).setMem (top + 18446744073709551544#64) v5).setMem
    (top + 18446744073709551552#64) v6).setMem (top + 18446744073709551560#64) v7)

section Chain

variable {M : MachineState} {top v0 v1 v2 v3 v4 v5 v6 v7 : Word}

/-- A read of the frame word `top + d` past a store to the frame word `top + c`, `c ≠ d`. -/
theorem rd_top {m : MachineState} {top c d v : Word} (h : c ≠ d) :
    (m.setMem (top + c) v).getMem (top + d) = m.getMem (top + d) :=
  MachineState.getMem_setMem_ne fun e => h (by bv_omega)

set_option hygiene false in
/-- A read through the eight frame stores. -/
local macro "ch_rd" : tactic => `(tactic| (simp (config := {decide := true}) only [BitVec.add_assoc,
  BitVec.reduceAdd, rd_top, MachineState.getMem_setMem_eq]))

/-- A word below the iterator's stores or at or above `top - 48` is kept by them. -/
theorem ch_keep {x : Word} (h160 : 160 ≤ top.toNat)
    (hx : x.toNat + 8 ≤ top.toNat - 112 ∨ top.toNat - 48 ≤ x.toNat) :
    (chain M top v0 v1 v2 v3 v4 v5 v6 v7).getMem x = M.getMem x := by
  have ne : ∀ o : Word, ∀ k, o.toNat + k = 2 ^ 64 → 56 ≤ k → k ≤ 112 → x ≠ top + o :=
    fun o k ho h1 h2 =>
    Tactic.ne_of_toNat (by rw [BitVec.toNat_add]; omega)
  rw [rd_ne (ne _ 56 rfl (by omega) (by omega)), rd_ne (ne _ 64 rfl (by omega) (by omega)),
    rd_ne (ne _ 72 rfl (by omega) (by omega)), rd_ne (ne _ 80 rfl (by omega) (by omega)),
    rd_ne (ne _ 88 rfl (by omega) (by omega)), rd_ne (ne _ 96 rfl (by omega) (by omega)),
    rd_ne (ne _ 104 rfl (by omega) (by omega)), rd_ne (ne _ 112 rfl (by omega) (by omega))]

/-- `NEXT` is kept by the eight frame stores. -/
theorem ch_next {env : Env} (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) :
    env.next (chain M top v0 v1 v2 v3 v4 v5 v6 v7) = env.next M := by
  have := env.layout
  exact ch_keep (by omega) (.inl (by omega))

theorem ch_0 : (chain M top v0 v1 v2 v3 v4 v5 v6 v7).getMem (top + 18446744073709551512#64) = v1 := by ch_rd
theorem ch_8 : (chain M top v0 v1 v2 v3 v4 v5 v6 v7).getMem (top + 18446744073709551512#64 + 8#64) = v2 := by ch_rd
theorem ch_16 : (chain M top v0 v1 v2 v3 v4 v5 v6 v7).getMem (top + 18446744073709551512#64 + 16#64) = v3 := by ch_rd
theorem ch_32 : (chain M top v0 v1 v2 v3 v4 v5 v6 v7).getMem (top + 18446744073709551512#64 + 32#64) = v5 := by ch_rd
theorem ch_40 : (chain M top v0 v1 v2 v3 v4 v5 v6 v7).getMem (top + 18446744073709551512#64 + 40#64) = v6 := by ch_rd
theorem ch_48 : (chain M top v0 v1 v2 v3 v4 v5 v6 v7).getMem (top + 18446744073709551512#64 + 48#64) = v7 := by ch_rd
theorem ch_c : (chain M top v0 v1 v2 v3 v4 v5 v6 v7).getMem (top + 18446744073709551504#64) = v0 := by ch_rd

end Chain

/-- What every part keeps of memory: `SavedT.MemOk` with the six saved registers' slots, from `top - 8` (the return
    address) down to `top - 48` (`s4`). -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (Spec.Whir.SretOut 24 regs m)
    [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
      18446744073709551576#64, 18446744073709551568#64]
    [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M

/-- A vector's buffer as numbers: unless empty, from the heap window's start, below `NEXT`, 8-byte aligned. -/
theorem buf_num {env : Env} {M : MachineState} {a : Word} {s : Nat} (h : VecT env M a s) :
    (vecLen M a).toNat = 0 ∨ (0x10000000 ≤ (vecPtr M a).toNat ∧
      (vecPtr M a).toNat + s * (vecLen M a).toNat ≤ (env.next M).toNat ∧ (vecPtr M a).toNat % 8 = 0) := by
  obtain ⟨hb, hle, -⟩ := Layout.FormReprT.vecT_buf h
  rcases hb with h0 | ⟨h1, h2, h3⟩
  · exact .inl h0
  · unfold Env.Live at h2
    exact .inr ⟨h1, by rw [Nat.mul_comm]; exact h2, h3⟩

/-- The state after the second `eq_kernel` (instruction 33): the stack pointer, the slot in `s2`, the bytecode in `s3`,
    the stack pointer in `s4`, `s5` to `s11` as at the entry, `Mem`. -/
def TInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709551456#64 ∧ R .x18 = regs .x10 ∧ R .x19 = regs .x11 ∧
    R .x20 = top + 18446744073709551456#64 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧
    R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧ Mem env ret top regs m M

/-- The saved slots lie in the `48` bytes below `top`. -/
theorem slots : Runtime.SavedT.SlotsIn 48
    [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
      18446744073709551576#64, 18446744073709551568#64] := Runtime.SavedT.slots_le

/-- **`Mem` across the eight frame stores** below the saved slots. -/
theorem mem_chain {env : Env} {ret top v0 v1 v2 v3 v4 v5 v6 v7 : Word} {regs : Reg → Word} {m M : MachineState}
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hM : Mem env ret top regs m M) :
    Mem env ret top regs m (chain M top v0 v1 v2 v3 v4 v5 v6 v7) := by
  have e : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 160 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => by
    rw [BitVec.toNat_add]; omega
  have h1 := (hM.slot (F := 160) (a := top + 18446744073709551504#64) (v := v0) slots hlim
    (by rw [e _ 112 rfl (by omega)]; omega) (by rw [e _ 112 rfl (by omega)]; omega)).1
  have h2 := (h1.slot (F := 160) (a := top + 18446744073709551512#64) (v := v1) slots hlim
    (by rw [e _ 104 rfl (by omega)]; omega) (by rw [e _ 104 rfl (by omega)]; omega)).1
  have h3 := (h2.slot (F := 160) (a := top + 18446744073709551520#64) (v := v2) slots hlim
    (by rw [e _ 96 rfl (by omega)]; omega) (by rw [e _ 96 rfl (by omega)]; omega)).1
  have h4 := (h3.slot (F := 160) (a := top + 18446744073709551528#64) (v := v3) slots hlim
    (by rw [e _ 88 rfl (by omega)]; omega) (by rw [e _ 88 rfl (by omega)]; omega)).1
  have h5 := (h4.slot (F := 160) (a := top + 18446744073709551536#64) (v := v4) slots hlim
    (by rw [e _ 80 rfl (by omega)]; omega) (by rw [e _ 80 rfl (by omega)]; omega)).1
  have h6 := (h5.slot (F := 160) (a := top + 18446744073709551544#64) (v := v5) slots hlim
    (by rw [e _ 72 rfl (by omega)]; omega) (by rw [e _ 72 rfl (by omega)]; omega)).1
  have h7 := (h6.slot (F := 160) (a := top + 18446744073709551552#64) (v := v6) slots hlim
    (by rw [e _ 64 rfl (by omega)]; omega) (by rw [e _ 64 rfl (by omega)]; omega)).1
  exact (h7.slot (F := 160) (a := top + 18446744073709551560#64) (v := v7) slots hlim
    (by rw [e _ 56 rfl (by omega)]; omega) (by rw [e _ 56 rfl (by omega)]; omega)).1

/-- **The return**: `Mem` across the frame stores and the sum, then `Ok`'s three words stored into the slot. -/
theorem post_ok {env : Env} {ret top v0 v1 v2 v3 v4 v5 v6 v7 a b : Word} {regs R : Reg → Word}
    {m M m1 : MachineState} (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hM : Mem env ret top regs m M)
    (hwS : InWin env (regs .x10) 24)
    (hf : env.Frame (top + 18446744073709551456#64) (fun _ => False) (chain M top v0 v1 v2 v3 v4 v5 v6 v7) m1)
    (hk : ∀ x : Word, top + 18446744073709551456#64 ≤ x →
      m1.getMem x = (chain M top v0 v1 v2 v3 v4 v5 v6 v7).getMem x)
    (hc : m1.code = (chain M top v0 v1 v2 v3 v4 v5 v6 v7).code) (hs : env.Static m1)
    (habi : AbiRegs top regs R) :
    Holds.post env (fun _ _ _ _ => True) (Spec.Whir.SretOut 24) ret top regs m R
      (((m1.setMem (regs .x10) 0#64).setMem (regs .x10 + 8#64) a).setMem (regs .x10 + 16#64) b) := by
  have hlay := env.layout
  have e456 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨hF, -, hst, -⟩ := (Runtime.SavedT.MemOk.call_below (mem_chain hlim hM) slots (by omega) hlim e456 hf hk
    hc hs).1
  have hl := hwS.lt
  have o : ∀ k : Nat, k < 24 → Spec.Whir.SretOut 24 regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
    ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
  have ns : ∀ k : Nat, k < 24 → (regs .x10 + BitVec.ofNat 64 k).toNat < env.staticLo.toNat ∨
      env.staticHi.toNat ≤ (regs .x10 + BitVec.ofNat 64 k).toNat := fun k hk => by
    rw [toNat_add_ofNat (by omega)]; unfold InWin at hwS; omega
  refine ⟨habi, ?_, ?_, trivial⟩
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF (by simpa using o 0 (by omega))
      (hwS.ne_next (Nat.le_refl _) (by omega))) (o 8 (by omega)) (hwS.ne_next_add (o := 8) (by omega)))
      (o 16 (by omega)) (hwS.ne_next_add (o := 16) (by omega))
  · exact Tactic.static_store (Tactic.static_store (Tactic.static_store hst (by simpa using ns 0 (by omega)))
      (ns 8 (by omega))) (ns 16 (by omega))

/-- **Across both `eq_kernel`s** (from the stack pointer `top - 160`, each writing at most its result's header in the
    frame, `top - 160` then `top - 136`): `Mem` kept, both results' headers `VecT` in `m2`, and every word below
    `NEXT` at `m` or at or above `top` read as in the memory `P` after the prologue. -/
theorem mid_ok {env : Env} {ret top : Word} {regs : Reg → Word} {m P m1 m2 : MachineState}
    {out1 out2 : Word → Prop} (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hP : Mem env ret top regs m P)
    (hf1 : env.Frame (top + 18446744073709551456#64) out1 P m1)
    (ho1 : ∀ a, out1 a → InRange (top + 18446744073709551456#64) 24 a)
    (hk1 : ∀ a : Word, top + 18446744073709551456#64 ≤ a → ¬ out1 a → m1.getMem a = P.getMem a)
    (hk1' : ∀ a : Word, a.toNat < (env.next P).toNat ∨ (top + 18446744073709551456#64).toNat ≤ a.toNat →
      ¬ out1 a → m1.getMem a = P.getMem a)
    (hc1 : m1.code = P.code) (hs1 : env.Static m1) (hv1 : VecT env m1 (top + 18446744073709551456#64) 16)
    (hf2 : env.Frame (top + 18446744073709551456#64) out2 m1 m2)
    (ho2 : ∀ a, out2 a → InRange (top + 18446744073709551480#64) 24 a)
    (hk2 : ∀ a : Word, top + 18446744073709551456#64 ≤ a → ¬ out2 a → m2.getMem a = m1.getMem a)
    (hk2' : ∀ a : Word, a.toNat < (env.next m1).toNat ∨ (top + 18446744073709551456#64).toNat ≤ a.toNat →
      ¬ out2 a → m2.getMem a = m1.getMem a)
    (hc2 : m2.code = m1.code) (hs2 : env.Static m2) (hv2 : VecT env m2 (top + 18446744073709551480#64) 16) :
    Mem env ret top regs m m2 ∧ VecT env m2 (top + 18446744073709551456#64) 16 ∧
      VecT env m2 (top + 18446744073709551480#64) 16 ∧
      ∀ b : Word, b.toNat + 8 ≤ (env.next m).toNat ∨ top.toNat ≤ b.toNat → m2.getMem b = P.getMem b := by
  have hlay := env.layout
  have e456 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e480 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hnP := hP.next_le
  obtain ⟨hM1, rd1⟩ := hP.call_at slots (by omega) hlim e456 hf1
    (fun a ha => by have := ho1 a ha; unfold InRange at this; omega) hk1 hc1 hs1
  obtain ⟨hM2, rd2⟩ := hM1.call_at slots (by omega) hlim e456 hf2
    (fun a ha => by have := ho2 a ha; unfold InRange at this; omega) hk2 hc2 hs2
  have hl1 := Layout.FormReprT.vecT_lt hv1
  refine ⟨hM2, Layout.FormReprT.vecT_keep hv1 hf2.1 fun b h1 h2 => rd2 b (by omega) fun h => ?_, hv2,
    fun b hb => ?_⟩
  · have := ho2 b h; unfold InRange at this; omega
  · have hn1 := hf1.1
    have hnx := hP.1.2.1
    rw [hk2' b (by rcases hb with h | h <;> omega) (fun h => by have := ho2 b h; unfold InRange at this; omega),
      hk1' b (by rcases hb with h | h <;> omega) (fun h => by have := ho1 b h; unfold InRange at this; omega)]

/-- The prologue's six stores (`top - 8` to `top - 48`) keep every word below `NEXT` or at or above `top`. -/
theorem pro_keep {env : Env} {m : MachineState} {top a0 a1 a2 a3 a4 a5 b : Word}
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hb : b.toNat + 8 ≤ (env.next m).toNat ∨ top.toNat ≤ b.toNat) :
    ((((((m.setMem (top + 18446744073709551608#64) a0).setMem (top + 18446744073709551600#64) a1).setMem
      (top + 18446744073709551592#64) a2).setMem (top + 18446744073709551584#64) a3).setMem
      (top + 18446744073709551576#64) a4).setMem (top + 18446744073709551568#64) a5).getMem b = m.getMem b := by
  have hlay := env.layout
  have ne : ∀ o : Word, ∀ k, o.toNat + k = 2 ^ 64 → 8 ≤ k → k ≤ 48 → b ≠ top + o := fun o k ho h1 h2 =>
    Tactic.ne_of_toNat (by rw [BitVec.toNat_add]; omega)
  rw [rd_ne (ne _ 48 rfl (by omega) (by omega)), rd_ne (ne _ 40 rfl (by omega) (by omega)),
    rd_ne (ne _ 32 rfl (by omega) (by omega)), rd_ne (ne _ 24 rfl (by omega) (by omega)),
    rd_ne (ne _ 16 rfl (by omega) (by omega)), rd_ne (ne _ 8 rfl (by omega) (by omega))]

/-- `BlocksW` of no blocks. -/
theorem blocksW_zero {env : Env} {m : MachineState} {top a : Word} {i : Nat} : BlocksW env m top a i 0 :=
  fun _ _ h => absurd h (Nat.not_lt_zero _)

set_option hygiene false in
/-- `tail`'s goals after the zip's (`BlocksW` kept by the frame stores, the `low_weights` header's facts and its
    `TabW`), for a zip of length `len` at most the blocks' `L`. -/
local macro "tail_rest" : tactic => `(tactic| (
  · rcases hB with h0 | ⟨b1, b2, b3⟩
    · exact fun j _ hj => absurd hj (by omega)
    have hoa : env.Owned M top (M.getMem (regs .x11 + 8#64)) (24 * (M.getMem (regs .x11 + 16#64)).toNat) :=
      ⟨.inl (by omega), by omega⟩
    refine fun j _ hj => blocksW_keep (hBl trivial) hoa ?_ ?_ ?_ j (Nat.zero_le _) ?_
    · intro b hb; exact ch_keep (by omega) (by rcases hb with h | h <;> omega)
    · rw [ch_next hlim]
    · omega
    · omega
  · omega
  · exact .inr ⟨by omega, by omega⟩
  · exact .inr (Nat.le_refl _)
  · omega
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ch_keep (x := top + 18446744073709551472#64) (by omega) (.inl (by omega)),
      ch_keep (x := top + 18446744073709551464#64) (by omega) (.inl (by omega))]
    rcases hLw with h0 | ⟨d1, d2, d3⟩
    · exact .inl h0
    · exact .inr ⟨.inl ⟨d1, by omega⟩, d3⟩))

-- One run of the executor over the iterator's eight frame stores and the sum's call, both branches of the zip's
-- length and their closings in one declaration, exceed the default budget.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **After the second `eq_kernel`** (instruction 33): the sum's iterator built in the frame, the sum (`ESumBlocksT`),
    `Ok` of it stored into the slot, the return. -/
theorem tail (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 160 + needS ≤ need)
    (hsum : Field.ESumBlocksT.SumSafeT env p L.sumMapZipIterVecTKVecU16H3bc86957.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (Spec.Whir.SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    (hwB : InWin env (regs .x11) 32) (haB : (regs .x11).toNat % 8 = 0) (hoB : env.Owned m top (regs .x11) 32)
    {R : Reg → Word} {M : MachineState} (hI : TInv env ret top regs m R M)
    (hLo : VecT env M (top + 18446744073709551456#64) 16) (hHi : VecT env M (top + 18446744073709551480#64) 16)
    (hS : VecT env M (regs .x11) 24) (hBl : BlocksW env M top (vecPtr M (regs .x11)) 0 (vecLen M (regs .x11)).toNat) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  replace hLo := fun (_ : True) => hLo
  replace hHi := fun (_ : True) => hHi
  replace hS := fun (_ : True) => hS
  replace hBl := fun (_ : True) => hBl
  obtain ⟨-, -, -, -, k21, k22, k23, k24, k25, k26, k27, hM⟩ := id hI
  rv_introT hI
  rv_symT hp with [hL, hlim] using [hsum]
  all_goals try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try simp only [ch_0, ch_48, ch_c]
  all_goals
    have hlay := env.layout
    have hhe := hW.heapEnd_le
    have hnM := hM.1.2.1
    have hnm := hM.1.1
    have e456 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hB := buf_num (hS trivial)
    have hH := buf_num (hHi trivial)
    have hLw := buf_num (hLo trivial)
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq] at hB hH hLw
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hH hLw
    have hle : ∀ x : Word, (x <<< 4).toNat ≤ x.toNat * 16 := fun x => by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_le _ _
    have e472 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e464 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have htl := hW.top_le
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq] at hBl
  -- the blocks shorter: the zip's length is theirs
  · simp only [Env.Owned, ch_next hlim]
    rcases hB with h0 | ⟨b1, b2, b3⟩
    · exact .inl (BitVec.eq_of_toNat_eq (by simpa using h0))
    · have := BitVec.lt_def.1 hc
      rcases hH with h0 | ⟨c1, c2, c3⟩
      · omega
      exact .inr ⟨.inl ⟨b1, by omega⟩, b3, ⟨.inl (by omega), by omega⟩, .inl ⟨c1, by omega⟩, c3,
        ⟨.inl (by omega), by omega⟩⟩
  all_goals try have hlt := BitVec.lt_def.1 hc
  tail_rest
  · obtain ⟨-, -, -, s1, s2, s3, s4, s5, s6, -⟩ := id hM
    exact post_ok hlim hM hwS hret1_14 keep1_1 hret1_16 hret1_15
      (by simp only [AbiRegs, Tactic.rf]
          exact ⟨trivial, s2, s3, s4, s5, s6, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  -- the weights shorter: the zip's length is theirs
  · simp only [Env.Owned, ch_next hlim]
    by_cases hz : (M.getMem (top + 18446744073709551496#64)).toNat = 0
    · exact .inl (BitVec.eq_of_toNat_eq (by simpa using hz))
    · have := BitVec.le_def.1 hc
      rcases hH with h0 | ⟨c1, c2, c3⟩
      · omega
      rcases hB with h0 | ⟨b1, b2, b3⟩
      · omega
      exact .inr ⟨.inl ⟨b1, by omega⟩, b3, ⟨.inl (by omega), by omega⟩, .inl ⟨c1, by omega⟩, c3,
        ⟨.inl (by omega), by omega⟩⟩
  all_goals have hlt := BitVec.le_def.1 hc
  tail_rest
  · obtain ⟨-, -, -, s1, s2, s3, s4, s5, s6, -⟩ := id hM
    exact post_ok hlim hM hwS hret2_14 keep2_1 hret2_16 hret2_15
      (by simp only [AbiRegs, Tactic.rf]
          exact ⟨trivial, s2, s3, s4, s5, s6, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)

/-- **From the second `eq_kernel`'s return**: `mid_ok`'s facts, the bytecode's `VecT` and `BlocksW` carried from the
    entry, then `tail`. -/
theorem at66 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 160 + needS ≤ need)
    (hsum : Field.ESumBlocksT.SumSafeT env p L.sumMapZipIterVecTKVecU16H3bc86957.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (Spec.Whir.SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    (hwB : InWin env (regs .x11) 32) (haB : (regs .x11).toNat % 8 = 0) (hoB : env.Owned m top (regs .x11) 32)
    (hV : VecT env m (regs .x11) 24) (hBl : BlocksW env m top (vecPtr m (regs .x11)) 0 (vecLen m (regs .x11)).toNat)
    {P m1 m2 : MachineState} {out1 out2 : Word → Prop} {R : Reg → Word}
    (hP : Mem env ret top regs m P)
    (hPm : ∀ b : Word, b.toNat + 8 ≤ (env.next m).toNat ∨ top.toNat ≤ b.toNat → P.getMem b = m.getMem b)
    (hf1 : env.Frame (top + 18446744073709551456#64) out1 P m1)
    (ho1 : ∀ a, out1 a → InRange (top + 18446744073709551456#64) 24 a)
    (hk1 : ∀ a : Word, top + 18446744073709551456#64 ≤ a → ¬ out1 a → m1.getMem a = P.getMem a)
    (hk1' : ∀ a : Word, a.toNat < (env.next P).toNat ∨ (top + 18446744073709551456#64).toNat ≤ a.toNat →
      ¬ out1 a → m1.getMem a = P.getMem a)
    (hc1 : m1.code = P.code) (hs1 : env.Static m1) (hv1 : VecT env m1 (top + 18446744073709551456#64) 16)
    (hf2 : env.Frame (top + 18446744073709551456#64) out2 m1 m2)
    (ho2 : ∀ a, out2 a → InRange (top + 18446744073709551480#64) 24 a)
    (hk2 : ∀ a : Word, top + 18446744073709551456#64 ≤ a → ¬ out2 a → m2.getMem a = m1.getMem a)
    (hk2' : ∀ a : Word, a.toNat < (env.next m1).toNat ∨ (top + 18446744073709551456#64).toNat ≤ a.toNat →
      ¬ out2 a → m2.getMem a = m1.getMem a)
    (hc2 : m2.code = m1.code) (hs2 : env.Static m2) (hv2 : VecT env m2 (top + 18446744073709551480#64) 16)
    (hR : ∀ M, Mem env ret top regs m M → TInv env ret top regs m R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, m2⟩ := by
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  obtain ⟨hM2, hLo, hHi, hK⟩ := mid_ok hlim hP hf1 ho1 hk1 hk1' hc1 hs1 hv1 hf2 ho2 hk2 hk2' hc2 hs2 hv2
  have hK' : ∀ b : Word, b.toNat + 8 ≤ (env.next m).toNat ∨ top.toNat ≤ b.toNat → m2.getMem b = m.getMem b :=
    fun b hb => (hK b hb).trans (hPm b hb)
  have hn2 : (env.next m).toNat ≤ (env.next m2).toNat := hM2.next_le
  have hl := hwB.lt
  have k8 := hK' (regs .x11 + 8#64) (by rw [toNat_add_ofNat (by omega)]; rcases hoB.1 with h | h <;> omega)
  have k16 := hK' (regs .x11 + 16#64) (by rw [toNat_add_ofNat (by omega)]; rcases hoB.1 with h | h <;> omega)
  have hS : VecT env m2 (regs .x11) 24 := Layout.FormReprT.vecT_keep hV hn2 fun b h1 h2 =>
    hK' b (by rcases hoB.1 with h | h <;> omega)
  have hB2 : BlocksW env m2 top (vecPtr m2 (regs .x11)) 0 (vecLen m2 (regs .x11)).toNat := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq, k8, k16, ← Runtime.VecHdrT.vecPtr_eq,
      ← Runtime.VecHdrT.vecLen_eq]
    obtain ⟨hb, hle, -⟩ := Layout.FormReprT.vecT_buf hV
    rcases hb with h0 | ⟨b1, b2, b3⟩
    · rw [h0]; exact blocksW_zero
    · unfold Env.Live at b2
      exact blocksW_keep hBl ⟨.inl (by omega), by omega⟩ hK' hn2 (Nat.le_refl _)
  exact tail env p i L hp hL hnS hsum hstop hk hstk hal hW hwS haS hoS hwB haB hoB (hR _ hM2) hLo hHi hS hB2

set_option rv_sym.heap true in
/-- **`Bytecode::evaluate` is total.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needS : Nat} (hnK : 160 + needK ≤ need) (hnS : 160 + needS ≤ need)
    (hek : Multilinear.EqKernelT.specT env p L.eqKernel.idx needK)
    (hsum : Field.ESumBlocksT.SumSafeT env p L.sumMapZipIterVecTKVecU16H3bc86957.idx needS) :
    specT env p i need := by
  rv_autoT hp stop [2] with [hL]
  replace hpre_14 := fun (_ : True) => hpre_14
  replace hpre_15 := fun (_ : True) => hpre_15
  replace hpre_17 := fun (_ : True) => hpre_17
  replace hpre_20 := fun (_ : True) => hpre_20
  replace hpre_21 := fun (_ : True) => hpre_21
  rv_symT hp stop [66] with [hL] using [hek, hsum]
  -- the point shorter than `14`: all of it low
  · exact hpre_21 trivial
  · exact .inl (by simp)
  · refine at66 env p i L hp hL hnS hsum hstop hk hpre_3 hpre_22 hpre_23 hpre_6 hpre_7 ⟨hpre_2 ▸ hpre_8, hpre_9⟩
      hpre_10 hpre_11 ⟨hpre_2 ▸ hpre_12, hpre_13⟩
      ⟨hpre_14 trivial, ⟨hpre_15 trivial, hpre_16, hpre_17 trivial, hpre_18⟩, hpre_19⟩
      (hpre_2 ▸ hpre_20 trivial)
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT)
      (fun b hb => pro_keep (by omega) hpre_5 hb) hret1_14 (fun a ha => by
        simpa only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
      keep1_1 keep1_2 hret1_24 hret1_15 ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
      hret2_14 (fun a ha => by
        simpa only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
      keep2_1 keep2_2 hret2_24 hret2_15 ⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩
      fun M hM => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩
  -- the point at least `14` long: `14` low, the rest high
  · have := BitVec.le_def.1 hc
    rcases hpre_21 trivial with h0 | ⟨hw, ha⟩
    · simp at this; omega
    · exact .inr ⟨by unfold InWin at hw ⊢; omega, ha⟩
  · have := BitVec.le_def.1 hc
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rcases hpre_21 trivial with h0 | ⟨hw, ha⟩
    · simp at this; omega
    · have hl := hw.lt
      simp only [BitVec.toNat_ofNat] at this
      have e1 : (regs .x12 + 224#64).toNat = (regs .x12).toNat + 224 := toNat_add_ofNat (by omega)
      have e2 : (regs .x13 + 18446744073709551602#64).toNat = (regs .x13).toNat - 14 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      unfold Multilinear.EqKernelT.SliceT
      rw [e1, e2]
      exact .inr ⟨by unfold InWin at hw ⊢; omega, by omega⟩
  · refine at66 env p i L hp hL hnS hsum hstop hk hpre_3 hpre_22 hpre_23 hpre_6 hpre_7 ⟨hpre_2 ▸ hpre_8, hpre_9⟩
      hpre_10 hpre_11 ⟨hpre_2 ▸ hpre_12, hpre_13⟩
      ⟨hpre_14 trivial, ⟨hpre_15 trivial, hpre_16, hpre_17 trivial, hpre_18⟩, hpre_19⟩
      (hpre_2 ▸ hpre_20 trivial)
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT)
      (fun b hb => pro_keep (by omega) hpre_5 hb) hret3_14 (fun a ha => by
        simpa only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
      keep3_1 keep3_2 hret3_24 hret3_15 ⟨hret3_16, ⟨hret3_17, hret3_18, hret3_19, hret3_20⟩, hret3_21⟩
      hret4_14 (fun a ha => by
        simpa only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ha)
      keep4_1 keep4_2 hret4_24 hret4_15 ⟨hret4_16, ⟨hret4_17, hret4_18, hret4_19, hret4_20⟩, hret4_21⟩
      fun M hM => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩

end Rv64mc.Proof.Bytecode.EvaluateT

/-- info: 'Rv64mc.Proof.Bytecode.EvaluateT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.EvaluateT.total
