/-
  Rv64mc.Proof.Layout.FlushesDerefTailT

  The parts of `flushes_deref` (function 190) after `alloc` (label 103 on): `col` into the block `B` and four `col`s
  into the frame (`p103`), their copy into `B` and `bytecode` and `prod` (`p128`), `memory_cols` and `prod` (`p167`),
  `memory` over the two sums and `prod` (`p181`), `memory_cols`, the copy to `sret` and the return (`p193`). Each part
  is a lemma whose continuation is the next part; the parts carry `FlushesDerefBaseT`'s invariants.

  ## Main definitions

  * `cpb`

  ## Main results

  * `cpb_ok`, `p103`, `p128`, `p167`, `p181`, `p193`
-/

import Rv64mc.Proof.Layout.FlushesDerefBaseT
import Rv64mc.Gen.Tmpl.Verifier.Layout.FlushesDeref

namespace Rv64mc.Proof.Layout.FlushesDerefTailT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.FlushesSetT (Above Above.mono MCPre MCPost BCPre BCPost bne bst)
open Rv64mc.Proof.Layout.FlushesArithPartsT (MPre MPostF)
open Rv64mc.Proof.Layout.FlushesDerefBaseT (PreT PostT OutT cs Hi Sums self_nat fstep pstep fin_ok mc_pre mem_pre)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Gen.Verifier.Layout.FlushesDeref (Link tmpl)

variable {env : Env}

/-- The five `Form`s' words copied into the block `B` after its first (instructions 128 to 151) and its header
    `(5, B, 5)` at `top - 216` (152 to 154). -/
def cpb (M : MachineState) (B top v : Word) : MachineState :=
  ((((((((((((((M.setMem (B + 24#64) (M.getMem (top + 18446744073709551352#64))).setMem
    (B + 32#64) (M.getMem (top + 18446744073709551360#64))).setMem
    (B + 40#64) (M.getMem (top + 18446744073709551368#64))).setMem
    (B + 48#64) (M.getMem (top + 18446744073709551376#64))).setMem
    (B + 56#64) (M.getMem (top + 18446744073709551384#64))).setMem
    (B + 64#64) (M.getMem (top + 18446744073709551392#64))).setMem
    (B + 72#64) (M.getMem (top + 18446744073709551400#64))).setMem
    (B + 80#64) (M.getMem (top + 18446744073709551408#64))).setMem
    (B + 88#64) (M.getMem (top + 18446744073709551416#64))).setMem
    (B + 96#64) (M.getMem (top + 18446744073709551424#64))).setMem
    (B + 104#64) (M.getMem (top + 18446744073709551432#64))).setMem
    (B + 112#64) (M.getMem (top + 18446744073709551440#64))).setMem
    (top + 18446744073709551400#64) v).setMem
    (top + 18446744073709551408#64) B).setMem
    (top + 18446744073709551416#64) v

/-- The frame's words from `top - 264` to `top - 176` as numbers. -/
theorem fnat {top : Word} (h : 480 ≤ top.toNat) :
    (top + 18446744073709551352#64).toNat = top.toNat - 264 ∧ (top + 18446744073709551360#64).toNat = top.toNat - 256 ∧
    (top + 18446744073709551368#64).toNat = top.toNat - 248 ∧ (top + 18446744073709551376#64).toNat = top.toNat - 240 ∧
    (top + 18446744073709551384#64).toNat = top.toNat - 232 ∧ (top + 18446744073709551392#64).toNat = top.toNat - 224 ∧
    (top + 18446744073709551400#64).toNat = top.toNat - 216 ∧ (top + 18446744073709551408#64).toNat = top.toNat - 208 ∧
    (top + 18446744073709551416#64).toNat = top.toNat - 200 ∧ (top + 18446744073709551424#64).toNat = top.toNat - 192 ∧
    (top + 18446744073709551432#64).toNat = top.toNat - 184 ∧ (top + 18446744073709551440#64).toNat = top.toNat - 176 :=
  ⟨top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega)⟩

/-- The copy keeps every word outside `[B + 24, B + 120)` and `[top - 216, top - 192)`. -/
theorem cpb_keep {M : MachineState} {B top v x : Word} (hB : B.toNat + 120 < 2 ^ 64) (ht : 480 ≤ top.toNat)
    (hx : ¬ ((B.toNat + 24 ≤ x.toNat ∧ x.toNat < B.toNat + 120) ∨
      (top.toNat - 216 ≤ x.toNat ∧ x.toNat < top.toNat - 192))) : (cpb M B top v).getMem x = M.getMem x := by
  obtain ⟨-, -, -, -, -, -, t216, t208, t200, -⟩ := fnat ht
  have nB : ∀ k : Nat, 24 ≤ k → k + 8 ≤ 120 → x.toNat ≠ (B + BitVec.ofNat 64 k).toNat := fun k h1 h2 => by
    rw [toNat_add_ofNat (by omega)]; omega
  have n0 : x.toNat ≠ (top + 18446744073709551416#64).toNat := by omega
  have n1 : x.toNat ≠ (top + 18446744073709551408#64).toNat := by omega
  have n2 : x.toNat ≠ (top + 18446744073709551400#64).toNat := by omega
  unfold cpb
  rw [get_ne n0, get_ne n1, get_ne n2, get_ne (nB 112 (by omega) (by omega)), get_ne (nB 104 (by omega) (by omega)),
    get_ne (nB 96 (by omega) (by omega)), get_ne (nB 88 (by omega) (by omega)), get_ne (nB 80 (by omega) (by omega)),
    get_ne (nB 72 (by omega) (by omega)), get_ne (nB 64 (by omega) (by omega)), get_ne (nB 56 (by omega) (by omega)),
    get_ne (nB 48 (by omega) (by omega)), get_ne (nB 40 (by omega) (by omega)), get_ne (nB 32 (by omega) (by omega)),
    get_ne (nB 24 (by omega) (by omega))]

set_option hygiene false in
/-- Reads a word of `cpb` through the stores after it. -/
local macro "cpb_rd" : tactic => `(tactic| (
  unfold cpb
  repeat (first
    | rewrite [get_ne (bst hBE (by omega) (by omega))]
    | rewrite [get_ne (Ne.symm (bst hBE (by omega) (by omega)))]
    | rewrite [get_ne (bne hB120 (by omega) (by omega) (by omega))]
    | rewrite [MachineState.getMem_setMem_eq]
    | rewrite [get_ne (by omega)])
  try rfl))

/-- Three words of the copy in the block. -/
theorem cpbA {M : MachineState} {B top v : Word} (hBE : B.toNat + 120 ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000) :
    (cpb M B top v).getMem (B + 24#64) = M.getMem (top + 18446744073709551352#64) ∧
      (cpb M B top v).getMem (B + 32#64) = M.getMem (top + 18446744073709551360#64) ∧
      (cpb M B top v).getMem (B + 40#64) = M.getMem (top + 18446744073709551368#64) := by
  have hB120 : B.toNat + 120 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  obtain ⟨-, -, -, -, -, -, t216, t208, t200, -⟩ := fnat (top := top) (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> cpb_rd

/-- Three words of the copy in the block. -/
theorem cpbB {M : MachineState} {B top v : Word} (hBE : B.toNat + 120 ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000) :
    (cpb M B top v).getMem (B + 48#64) = M.getMem (top + 18446744073709551376#64) ∧
      (cpb M B top v).getMem (B + 56#64) = M.getMem (top + 18446744073709551384#64) ∧
      (cpb M B top v).getMem (B + 64#64) = M.getMem (top + 18446744073709551392#64) := by
  have hB120 : B.toNat + 120 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  obtain ⟨-, -, -, -, -, -, t216, t208, t200, -⟩ := fnat (top := top) (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> cpb_rd

/-- Three words of the copy in the block. -/
theorem cpbC {M : MachineState} {B top v : Word} (hBE : B.toNat + 120 ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000) :
    (cpb M B top v).getMem (B + 72#64) = M.getMem (top + 18446744073709551400#64) ∧
      (cpb M B top v).getMem (B + 80#64) = M.getMem (top + 18446744073709551408#64) ∧
      (cpb M B top v).getMem (B + 88#64) = M.getMem (top + 18446744073709551416#64) := by
  have hB120 : B.toNat + 120 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  obtain ⟨-, -, -, -, -, -, t216, t208, t200, -⟩ := fnat (top := top) (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> cpb_rd

/-- Three words of the copy in the block. -/
theorem cpbD {M : MachineState} {B top v : Word} (hBE : B.toNat + 120 ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000) :
    (cpb M B top v).getMem (B + 96#64) = M.getMem (top + 18446744073709551424#64) ∧
      (cpb M B top v).getMem (B + 104#64) = M.getMem (top + 18446744073709551432#64) ∧
      (cpb M B top v).getMem (B + 112#64) = M.getMem (top + 18446744073709551440#64) := by
  have hB120 : B.toNat + 120 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  obtain ⟨-, -, -, -, -, -, t216, t208, t200, -⟩ := fnat (top := top) (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> cpb_rd

/-- The header `(5, B, 5)` at `top - 216`. -/
theorem cpbH {M : MachineState} {B top v : Word} (hBE : B.toNat + 120 ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000) :
    (cpb M B top v).getMem (top + 18446744073709551400#64) = v ∧
      (cpb M B top v).getMem (top + 18446744073709551408#64) = B ∧
      (cpb M B top v).getMem (top + 18446744073709551416#64) = v := by
  have hB120 : B.toNat + 120 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  obtain ⟨-, -, -, -, -, -, t216, t208, t200, -⟩ := fnat (top := top) (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> cpb_rd

/-- **After the copy**: the saved words, `FInv`, the sums and `NEXT` kept, and `bytecode`'s precondition: `self`, and
    the five `Form`s a `Vec<Form>` whose header is at `top - 216`. -/
theorem cpb_ok {m m0 M : MachineState} {top ret B v : Word} {regs : Reg → Word} {N : Nat}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 480 ≤ top.toNat)
    (hm0 : (env.next m).toNat ≤ (env.next m0).toNat) (hv : v = 5#64)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M)
    (hF : FInv env m0 (top + 18446744073709551184#64) N M) (hS : Sums env top (env.next m0).toNat M)
    (b1 : N ≤ B.toNat) (b2 : B.toNat % 8 = 0) (b3 : B.toNat + 120 ≤ (env.next M).toNat)
    (f0 : FormT env M B) (f1 : FormT env M (top + 18446744073709551352#64))
    (f2 : FormT env M (top + 18446744073709551376#64)) (f3 : FormT env M (top + 18446744073709551400#64))
    (f4 : FormT env M (top + 18446744073709551424#64)) (a0 : Above M B (B.toNat + 120))
    (a1 : Above M (top + 18446744073709551352#64) (B.toNat + 120))
    (a2 : Above M (top + 18446744073709551376#64) (B.toNat + 120))
    (a3 : Above M (top + 18446744073709551400#64) (B.toNat + 120))
    (a4 : Above M (top + 18446744073709551424#64) (B.toNat + 120)) :
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m (cpb M B top v) ∧
      FInv env m0 (top + 18446744073709551184#64) N (cpb M B top v) ∧
      Sums env top (env.next m0).toNat (cpb M B top v) ∧
      ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551136#64 → R' .x10 = top + 18446744073709551184#64 →
        R' .x13 = top + 18446744073709551400#64 → BCPre env R' (cpb M B top v) := by
  have hlay := env.layout
  have htl := hW.top_le
  have hx := hM.1.2.1
  have hn0 := hM.1.1
  have hFN := hF.2.2
  have hWM : Windows env top M := hW.after hM.2.1 hn0
  have hge := hWM.next_ge
  have hgm := hW.next_ge
  have hBE : B.toNat + 120 ≤ env.heapEnd.toNat := by omega
  have hB120 : B.toNat + 120 < 2 ^ 64 := by omega
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  obtain ⟨t264, t256, t248, t240, t232, t224, t216, t208, t200, t192, t184, t176⟩ := fnat (top := top) (by omega)
  have kp : ∀ x : Word, ¬ ((B.toNat + 24 ≤ x.toNat ∧ x.toNat < B.toNat + 120) ∨
      (top.toNat - 216 ≤ x.toNat ∧ x.toNat < top.toNat - 192)) → (cpb M B top v).getMem x = M.getMem x :=
    fun x hx' => cpb_keep hB120 (by omega) hx'
  have hn : env.next (cpb M B top v) = env.next M := kp _ (by omega)
  have hc : (cpb M B top v).code = M.code := by unfold cpb; simp only [MachineState.code_setMem]
  have M' := FlushesBuildT.memOk_of_agree (F := 480) (K := 48) hM (Runtime.SavedT.slots_le) hlim (by omega) hn hc
    fun x hx' => kp x (by omega)
  have F' := hF.keep (M' := cpb M B top v) (.inr ⟨by omega, by omega⟩) (by omega) (by rw [hn])
    (fun x l1 l2 => kp x (by omega)) (fun x l1 l2 => kp x (by omega))
  refine ⟨M', F', hS.keep (by omega) (by rw [hn]) fun x hx' => kp x (by rcases hx' with h | h <;> omega),
    fun R' r2 r10 r13 => ?_⟩
  unfold BCPre BytecodeT.PreT
  rw [r2, r10, r13]
  refine ⟨F'.flushesT ⟨by omega, by omega⟩, by omega, F'.1, ⟨by omega, by omega⟩, ?_⟩
  obtain ⟨hca, hpa, hc5, hp5, hl5⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 (cpb M B top v)
  obtain ⟨w0, w8, w16⟩ := cpbH (M := M) (v := v) hBE hlim htl
  rw [show top + 18446744073709551408#64 = top + (18446744073709551400#64 + 8#64) from rfl] at w8
  rw [show top + 18446744073709551416#64 = top + (18446744073709551400#64 + 16#64) from rfl] at w16
  rw [w0] at hc5
  rw [w8] at hp5
  rw [w16] at hl5
  replace hc5 := hc5.trans hv
  replace hl5 := hl5.trans hv
  rw [show top + (18446744073709551400#64 + 8#64) = top + 18446744073709551408#64 from rfl] at hpa
  have hd : ∀ (s : Word) (k : Nat), FormT env M s → Above M s (B.toNat + 120) → 24 ≤ k → k ≤ 96 → k % 8 = 0 →
      (cpb M B top v).getMem (B + BitVec.ofNat 64 k) = M.getMem s →
      (cpb M B top v).getMem (B + BitVec.ofNat 64 k + 8#64) = M.getMem (s + 8#64) →
      (cpb M B top v).getMem (B + BitVec.ofNat 64 k + 16#64) = M.getMem (s + 16#64) →
      FormT env (cpb M B top v) (B + BitVec.ofNat 64 k) := fun s k hf ha k1 k2 k8 h0 h8 h16 => by
    have hfoot := hf.foot
    refine (StateDerivedT.FormT.move hf (by rw [hn]) (.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega,
      by rw [toNat_add_ofNat (by omega)]; omega⟩) (by rw [toNat_add_ofNat (by omega)]; omega) h0 h8 h16
      fun x l1 l2 => kp x ?_).1
    unfold Above at ha
    rcases ha with h | h <;> rcases hfoot with h' | ⟨-, h', -⟩ <;> omega
  refine ⟨⟨.inr ⟨by omega, by simp only [Layouts.Vec.byteSize]; omega⟩,
    ⟨.inr ⟨by omega, by simp only [Layouts.RawVecInner.byteSize]; omega⟩, by omega, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [hca, hpa, w0, show top + 18446744073709551408#64 = top + (18446744073709551400#64 + 8#64) from rfl, w8]
    exact .inr ⟨by omega, by unfold Env.Live; rw [hn, hv]; simp only [BitVec.toNat_ofNat]; omega, b2⟩
  · rw [hca, w0, hv]; decide
  · rw [hl5, hc5]
  rw [hp5, hl5]
  intro i hi
  simp only [BitVec.toNat_ofNat] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · rw [show B + BitVec.ofNat 64 (24 * 0) = B from BitVec.add_zero B]
    have hfoot := f0.foot
    exact FormReprT.FormT.keep f0 (by rw [hn]) (fun x l1 l2 => kp x (by omega)) fun x l1 l2 => kp x (by
      unfold Above at a0; rcases a0 with h | h <;> rcases hfoot with h' | ⟨-, h', -⟩ <;> omega)
  · obtain ⟨u0, u8, u16⟩ := cpbA (M := M) hBE hlim htl
    refine hd _ 24 f1 a1 (by omega) (by omega) (by omega) u0 ?_ ?_
    · rw [show B + BitVec.ofNat 64 24 + 8#64 = B + 32#64 from by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551352#64 + 8#64 = top + 18446744073709551360#64 from by rw [BitVec.add_assoc]; rfl]
      exact u8
    · rw [show B + BitVec.ofNat 64 24 + 16#64 = B + 40#64 from by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551352#64 + 16#64 = top + 18446744073709551368#64 from by rw [BitVec.add_assoc]; rfl]
      exact u16
  · obtain ⟨u0, u8, u16⟩ := cpbB (M := M) hBE hlim htl
    refine hd _ 48 f2 a2 (by omega) (by omega) (by omega) u0 ?_ ?_
    · rw [show B + BitVec.ofNat 64 48 + 8#64 = B + 56#64 from by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551376#64 + 8#64 = top + 18446744073709551384#64 from by rw [BitVec.add_assoc]; rfl]
      exact u8
    · rw [show B + BitVec.ofNat 64 48 + 16#64 = B + 64#64 from by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551376#64 + 16#64 = top + 18446744073709551392#64 from by rw [BitVec.add_assoc]; rfl]
      exact u16
  · obtain ⟨u0, u8, u16⟩ := cpbC (M := M) hBE hlim htl
    refine hd _ 72 f3 a3 (by omega) (by omega) (by omega) u0 ?_ ?_
    · rw [show B + BitVec.ofNat 64 72 + 8#64 = B + 80#64 from by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551400#64 + 8#64 = top + 18446744073709551408#64 from by rw [BitVec.add_assoc]; rfl]
      exact u8
    · rw [show B + BitVec.ofNat 64 72 + 16#64 = B + 88#64 from by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551400#64 + 16#64 = top + 18446744073709551416#64 from by rw [BitVec.add_assoc]; rfl]
      exact u16
  · obtain ⟨u0, u8, u16⟩ := cpbD (M := M) hBE hlim htl
    refine hd _ 96 f4 a4 (by omega) (by omega) (by omega) u0 ?_ ?_
    · rw [show B + BitVec.ofNat 64 96 + 8#64 = B + 104#64 from by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551424#64 + 8#64 = top + 18446744073709551432#64 from by rw [BitVec.add_assoc]; rfl]
      exact u8
    · rw [show B + BitVec.ofNat 64 96 + 16#64 = B + 112#64 from by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551424#64 + 16#64 = top + 18446744073709551440#64 from by rw [BitVec.add_assoc]; rfl]
      exact u16


set_option rv_sym.heap true in
/-- **From label 193** (pc 387): `memory_cols` over the two static columns, the copy to `sret`, the return. -/
theorem p193 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 480 + needM ≤ need)
    (hmc : HoldsT env p L.memoryCols.idx needM (MCPre env) (MCPost env) PairT.OutT AbortStop)
    (hcw : inWindow (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo) 16 = true)
    (hca : (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo).toNat % 8 = 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M N m0, (env.next m).toNat ≤ (env.next m0).toNat → R .x2 = top + 18446744073709551136#64 →
      R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      FInv env m0 (top + 18446744073709551184#64) N M → Sums env top (env.next m0).toNat M →
      FormT env M (top + 18446744073709551424#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 387, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N m0 hm0 r2 r8 hH hM hF hS hD
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  obtain ⟨k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M :=
    fun _ => hM
  replace hF : True → FInv env m0 (top + 18446744073709551184#64) N M := fun _ => hF
  replace hS : True → Sums env top (env.next m0).toNat M := fun _ => hS
  replace hD : True → FormT env M (top + 18446744073709551424#64) := fun _ => hD
  rv_introT r2
  rv_symT hp with [hL, hnM] using [hmc]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact mc_pre (w := 2#64) hWM h16 hlim (hF trivial) (hD trivial) (by decide) (by simpa using hcw) hca rfl rfl rfl rfl
      rfl
  all_goals
    have hP : FlushesFormT env m1 (top + 18446744073709551184#64) ∧
        PairFootT.Grows env M m1 (top + 18446744073709551184#64) := by
      unfold MCPost MemoryColsFootT.PostF at hret1_16; exact ⟨hret1_16.1.1, hret1_16.2⟩
    obtain ⟨M1, F1, -⟩ := fstep hW hlim hm0 (hM trivial) (hF trivial) (hS trivial) hret1_14 rfl hret1_17 hret1_15
      hP.1 hP.2
    obtain ⟨-, -, -, t1, t2, t3, t4, t5, t6, -⟩ := id M1
  · exact t1
  · obtain ⟨hPo, hFr, hSt⟩ := fin_ok hW hlim hpre h2 hm0 M1 F1
    rw [r8]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hFr, hSt, hPo _⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact t2
    · rw [Tactic.rf_get_x9]; exact t3
    · rw [Tactic.rf_get_x18]; exact t4
    · rw [Tactic.rf_get_x19]; exact t5
    · rw [Tactic.rf_get_x20]; exact t6
    · rw [Tactic.rf_get_x21]; exact k21
    · rw [Tactic.rf_get_x22]; exact k22
    · rw [Tactic.rf_get_x23]; exact k23
    · rw [Tactic.rf_get_x24]; exact k24
    · rw [Tactic.rf_get_x25]; exact k25
    · rw [Tactic.rf_get_x26]; exact k26
    · rw [Tactic.rf_get_x27]; exact k27
  · simp only [MachineState.code_setMem]; rw [hret1_17]; exact (hM trivial).2.1

/-- The continuation's hypotheses at a part's start: registers, the saved words, `FInv`, the sums. -/
def At (env : Env) (top ret : Word) (regs : Reg → Word) (m m0 : MachineState) (N : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  (env.next m).toNat ≤ (env.next m0).toNat ∧ R .x2 = top + 18446744073709551136#64 ∧ R .x8 = regs .x10 ∧
    Hi regs R ∧ MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M ∧
    FInv env m0 (top + 18446744073709551184#64) N M ∧ Sums env top (env.next m0).toNat M

set_option rv_sym.heap true in
/-- **From label 181** (pc 363): `memory` over the two sums, `prod` into `top - 192`, then `p193`. -/
theorem p181 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needP : Nat} (hnM : 480 + needM ≤ need) (hnP : 480 + needP ≤ need)
    (hmem : HoldsT env p L.memory.idx needM (MPre env) (MPostF env) PairT.OutT AbortStop)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h193 : ∀ R M N m0, (env.next m).toNat ≤ (env.next m0).toNat → R .x2 = top + 18446744073709551136#64 →
      R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      FInv env m0 (top + 18446744073709551184#64) N M → Sums env top (env.next m0).toNat M →
      FormT env M (top + 18446744073709551424#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 387, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N m0, At env top ret regs m m0 N R M → FormT env M (top + 18446744073709551424#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 363, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N m0 ⟨hm0, r2, r8, hH, hM, hF, hS⟩ hD
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M :=
    fun _ => hM
  replace hF : True → FInv env m0 (top + 18446744073709551184#64) N M := fun _ => hF
  replace hS : True → Sums env top (env.next m0).toNat M := fun _ => hS
  replace hD : True → FormT env M (top + 18446744073709551424#64) := fun _ => hD
  rv_introT r2
  rv_symT hp stop [387] with [hL, hnM, hnP] using [hmem, hprod]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact mem_pre hWM h16 hlim (hF trivial) (hS trivial) (hD trivial) rfl rfl rfl rfl
  · have hP : FlushesFormT env m1 (top + 18446744073709551184#64) ∧
        PairFootT.Grows env M m1 (top + 18446744073709551184#64) := by
      unfold MPostF MemoryFootT.PostF at hret1_16; exact ⟨hret1_16.1.1, hret1_16.2⟩
    obtain ⟨M2, F2, S2⟩ := fstep hW hlim hm0 (hM trivial) (hF trivial) (hS trivial) hret1_14 rfl hret1_17 hret1_15
      hP.1 hP.2
    have q192 := top_sub (top := top) (c := 18446744073709551424#64) (k := 192) rfl (by omega)
    obtain ⟨M3, F3, S3, D3, -, -⟩ := pstep (d := top + 18446744073709551424#64) hW h16 hlim hm0 M2 F2 S2
      (.inl ⟨by omega, by omega⟩) (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
    exact h193 _ _ _ _ hm0 rfl r8 hH M3 F3 S3 D3

set_option rv_sym.heap true in
/-- **From label 167** (pc 335): `memory_cols` over one static column, `prod` into `top - 192`, then `p181`. -/
theorem p167 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needP : Nat} (hnM : 480 + needM ≤ need) (hnP : 480 + needP ≤ need)
    (hmc : HoldsT env p L.memoryCols.idx needM (MCPre env) (MCPost env) PairT.OutT AbortStop)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hcw : inWindow (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo) 8 = true)
    (hca : (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo).toNat % 8 = 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h181 : ∀ R M N m0, At env top ret regs m m0 N R M → FormT env M (top + 18446744073709551424#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 363, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N m0, At env top ret regs m m0 N R M → FormT env M (top + 18446744073709551424#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 335, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N m0 ⟨hm0, r2, r8, hH, hM, hF, hS⟩ hD
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M :=
    fun _ => hM
  replace hF : True → FInv env m0 (top + 18446744073709551184#64) N M := fun _ => hF
  replace hS : True → Sums env top (env.next m0).toNat M := fun _ => hS
  replace hD : True → FormT env M (top + 18446744073709551424#64) := fun _ => hD
  rv_introT r2
  rv_symT hp stop [363] with [hL, hnM, hnP] using [hmc, hprod]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact mc_pre (w := 1#64) hWM h16 hlim (hF trivial) (hD trivial) (by decide) (by simpa using hcw) hca rfl rfl rfl rfl
      rfl
  · have hP : FlushesFormT env m1 (top + 18446744073709551184#64) ∧
        PairFootT.Grows env M m1 (top + 18446744073709551184#64) := by
      unfold MCPost MemoryColsFootT.PostF at hret1_16; exact ⟨hret1_16.1.1, hret1_16.2⟩
    obtain ⟨M2, F2, S2⟩ := fstep hW hlim hm0 (hM trivial) (hF trivial) (hS trivial) hret1_14 rfl hret1_17 hret1_15
      hP.1 hP.2
    have q192 := top_sub (top := top) (c := 18446744073709551424#64) (k := 192) rfl (by omega)
    obtain ⟨M3, F3, S3, D3, -, -⟩ := pstep (d := top + 18446744073709551424#64) hW h16 hlim hm0 M2 F2 S2
      (.inl ⟨by omega, by omega⟩) (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
    exact h181 _ _ _ _ ⟨hm0, rfl, r8, hH, M3, F3, S3⟩ D3

set_option rv_sym.heap true in
/-- **From label 128** (pc 257): the five `Form`s copied into the block, `bytecode`, `prod` into `top - 192`, then
    `p167`. -/
theorem p128 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needP : Nat} (hnB : 480 + needB ≤ need) (hnP : 480 + needP ≤ need)
    (hbc : HoldsT env p L.bytecode.idx needB (BCPre env) (BCPost env) PairT.OutT AbortStop)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h167 : ∀ R M N m0, At env top ret regs m m0 N R M → FormT env M (top + 18446744073709551424#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 335, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N m0, At env top ret regs m m0 N R M → R .x18 = 5#64 →
      N ≤ (R .x9).toNat → (R .x9).toNat % 8 = 0 → (R .x9).toNat + 120 ≤ (env.next M).toNat →
      FormT env M (R .x9) → FormT env M (top + 18446744073709551352#64) →
      FormT env M (top + 18446744073709551376#64) → FormT env M (top + 18446744073709551400#64) →
      FormT env M (top + 18446744073709551424#64) →
      Above M (R .x9) ((R .x9).toNat + 120) → Above M (top + 18446744073709551352#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551376#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551400#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551424#64) ((R .x9).toNat + 120) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 257, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N m0 ⟨hm0, r2, r8, hH, hM, hF, hS⟩ r18 b1 b2 b3 f0 f1 f2 f3 f4 a0 a1 a2 a3 a4
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have hx9 : 0x10000000 ≤ (R .x9).toNat ∧ (R .x9).toNat + 120 ≤ 0x78000000 := by
    have := hWM.next_ge; have := hWM.heapEnd_le; have := hF.2.2.1; have := hM.1.2.1
    have := hW.next_ge; omega
  obtain ⟨hx9a, hx9b⟩ := hx9
  obtain ⟨M1, F1, S1, BC⟩ := cpb_ok hW h16 hlim hm0 r18 hM hF hS b1 b2 b3 f0 f1 f2 f3 f4 a0 a1 a2 a3 a4
  replace M1 := fun (_ : True) => M1
  replace F1 := fun (_ : True) => F1
  replace S1 := fun (_ : True) => S1
  replace BC := fun (_ : True) => BC
  replace hM := fun (_ : True) => hM
  clear hF hS f0 f1 f2 f3 f4 a0 a1 a2 a3 a4
  rv_introT r2
  rv_symT hp stop [335] with [hL, hnB, hnP] using [hbc, hprod]
  · exact (M1 trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact BC trivial _ rfl rfl rfl
  · have hP : FlushesFormT env m1 (top + 18446744073709551184#64) ∧
        PairFootT.Grows env (cpb M (R .x9) top (R .x18)) m1 (top + 18446744073709551184#64) := by
      unfold BCPost BytecodeT.PostT at hret1_16; exact ⟨hret1_16.1.1, hret1_16.2⟩
    obtain ⟨M2, F2, S2⟩ := fstep hW hlim hm0 (M1 trivial) (F1 trivial) (S1 trivial) hret1_14 rfl hret1_17 hret1_15
      hP.1 hP.2
    have q192 := top_sub (top := top) (c := 18446744073709551424#64) (k := 192) rfl (by omega)
    obtain ⟨M3, F3, S3, D3, -, -⟩ := pstep (d := top + 18446744073709551424#64) hW h16 hlim hm0 M2 F2 S2
      (.inl ⟨by omega, by omega⟩) (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
    exact h167 _ _ _ _ ⟨hm0, rfl, r8, hH, M3, F3, S3⟩ D3

set_option rv_sym.heap true in
/-- **From label 103** (pc 207): `col` into the block `B`, then four `col`s into `top - 264` to `top - 192`, then
    `p128`. -/
theorem p103 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 480 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h128 : ∀ R M N m0, At env top ret regs m m0 N R M → R .x18 = 5#64 →
      N ≤ (R .x9).toNat → (R .x9).toNat % 8 = 0 → (R .x9).toNat + 120 ≤ (env.next M).toNat →
      FormT env M (R .x9) → FormT env M (top + 18446744073709551352#64) →
      FormT env M (top + 18446744073709551376#64) → FormT env M (top + 18446744073709551400#64) →
      FormT env M (top + 18446744073709551424#64) →
      Above M (R .x9) ((R .x9).toNat + 120) → Above M (top + 18446744073709551352#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551376#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551400#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551424#64) ((R .x9).toNat + 120) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 257, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N m0, At env top ret regs m m0 N R M → R .x18 = 5#64 →
      N ≤ (R .x10).toNat → (R .x10).toNat % 8 = 0 → (R .x10).toNat + 120 = (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 207, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N m0 ⟨hm0, r2, r8, hH, hM, hF, hS⟩ r18 b1 b2 b3
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M :=
    fun _ => hM
  replace hF : True → FInv env m0 (top + 18446744073709551184#64) N M := fun _ => hF
  replace hS : True → Sums env top (env.next m0).toNat M := fun _ => hS
  have hx10 : 0x10000000 ≤ (R .x10).toNat ∧ (R .x10).toNat + 120 ≤ 0x78000000 := by
    have := hWM.heapEnd_le; have := (hF trivial).2.2.1; have := (hM trivial).1.2.1; have := hW.next_ge; omega
  obtain ⟨hx10a, hx10b⟩ := hx10
  have hx10c : (R .x10).toNat + 120 ≤ env.heapEnd.toNat := by have := (hM trivial).1.2.1; omega
  replace b3 : True → (R .x10).toNat + 120 = (env.next M).toNat := fun _ => b3
  rv_introT r2
  rv_symT hp stop [257] with [hL, hnC] using [hcol]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · have := b3 trivial; simp only [Layouts.Form.byteSize]; omega
  have t264 := top_sub (top := top) (c := 18446744073709551352#64) (k := 264) rfl (by omega)
  have t240 := top_sub (top := top) (c := 18446744073709551376#64) (k := 240) rfl (by omega)
  have t216 := top_sub (top := top) (c := 18446744073709551400#64) (k := 216) rfl (by omega)
  have t192 := top_sub (top := top) (c := 18446744073709551424#64) (k := 192) rfl (by omega)
  have b3 := b3 trivial
  have n1 := hret1_14.1
  have n2 := hret2_14.1
  have n3 := hret3_14.1
  have n4 := hret4_14.1
  have n5 := hret5_14.1
  obtain ⟨M1, F1, S1, G0, A0, -⟩ := pstep (d := R .x10) hW h16 hlim hm0 (hM trivial) (hF trivial) (hS trivial)
    (.inr ⟨b1, by omega⟩) b2 hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19
  obtain ⟨M2, F2, S2, G1, A1, K2⟩ := pstep (d := top + 18446744073709551352#64) hW h16 hlim hm0 M1 F1 S1
    (.inl ⟨by omega, by omega⟩) (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
  obtain ⟨G0, A0⟩ := K2 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨M3, F3, S3, G2, A2, K3⟩ := pstep (d := top + 18446744073709551376#64) hW h16 hlim hm0 M2 F2 S2
    (.inl ⟨by omega, by omega⟩) (by omega) hret3_14 rfl hret3_16 ⟨hret3_17, hret3_18⟩ hret3_15 hret3_19
  obtain ⟨G0, A0⟩ := K3 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K3 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨M4, F4, S4, G3, A3, K4⟩ := pstep (d := top + 18446744073709551400#64) hW h16 hlim hm0 M3 F3 S3
    (.inl ⟨by omega, by omega⟩) (by omega) hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩ hret4_15 hret4_19
  obtain ⟨G0, A0⟩ := K4 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K4 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨G2, A2⟩ := K4 _ _ (by omega) G2 A2 (by omega) (.inl (by omega))
  obtain ⟨M5, F5, S5, G4, A4, K5⟩ := pstep (d := top + 18446744073709551424#64) hW h16 hlim hm0 M4 F4 S4
    (.inl ⟨by omega, by omega⟩) (by omega) hret5_14 rfl hret5_16 ⟨hret5_17, hret5_18⟩ hret5_15 hret5_19
  obtain ⟨G0, A0⟩ := K5 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K5 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨G2, A2⟩ := K5 _ _ (by omega) G2 A2 (by omega) (.inl (by omega))
  obtain ⟨G3, A3⟩ := K5 _ _ (by omega) G3 A3 (by omega) (.inl (by omega))
  refine h128 _ _ _ _ ⟨hm0, rfl, r8, hH, M5, F5, S5⟩ r18 ?_ ?_ ?_ G0 G1 G2 G3 G4 ?_ ?_ ?_ ?_ ?_
  all_goals rw [Tactic.rf_get_x9]
  exacts [b1, b2, by omega, A0.mono (by omega), A1.mono (by omega), A2.mono (by omega), A3.mono (by omega),
    A4.mono (by omega)]

end Rv64mc.Proof.Layout.FlushesDerefTailT
