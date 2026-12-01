/-
  Rv64mc.Proof.Runtime.ConcatVecEB

  `<[Vec<E>] as Concat<E>>::concat` over two vectors never aborts on a heap holding its budget (`SpecB`):
  `ConcatVecET`'s total contract with no stopping set, under `PreB`, `ConcatVecET.PreT` and `Fits env cvBudget`,
  `cvBudget = 144 n + 544` for `n` the two lengths' sum. The budget pays for the block (`alloc`, `16 n + 7`), the
  first `spec_extend`'s `reserve` at capacity `n` and length `0` (`SpecExtendB.seBudget`, at most
  `(3 n + 8) 16 + 7`), and the second's at the capacity the first left, which `SpecExtendB.CapB` bounds by
  `2 n + 8` (at most `(5 n + 24) 16 + 7`). `Fits` bounds `16 n` far below `2^63`, so the capacity-overflow
  `handle_error` is not reached. The cut invariants (`Inv72B`, `Inv90B`) are `ConcatVecET`'s with `NEXT` bounded
  since the entry (each callee's heap use, `HoldsT.within`'s postcondition) and, after the first extend, the
  capacity. The proof is `ConcatVecET.total`'s.

  ## Main definitions

  * `cvBudget`, `PreB`, `SpecB`, `Inv72B`, `Inv90B`

  ## Main results

  * `total`, `preB_lower`
-/

import Rv64mc.Proof.Runtime.ConcatVecET
import Rv64mc.Proof.Runtime.SpecExtendB
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Multilinear.SelectorPointB

namespace Rv64mc.Proof.Runtime.ConcatVecEB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Layout.FormReprT (vecT_buf vecT_lt)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.SpecExtendB (seBudget SpecExtendPreB CapB PostB)
open Rv64mc.Proof.Runtime.ConcatVecET (PreT PostT Slots Saved Inv72 Inv90 hdr hdr_reads hdr_next fin saved saved_ok)
open Rv64mc.Gen.Alloc.Slice.SliceVecE.AsConcatE.Concat (Link tmpl)

/-- The two lengths' sum. -/
abbrev nn (m : MachineState) (regs : Reg → Word) : Nat :=
  (m.getMem (regs .x11 + 16#64)).toNat + (m.getMem (regs .x11 + 40#64)).toNat

/-- The block, the first extend's budget and the second's at a capacity at most `2 n + 8`. -/
def cvBudget (regs : Reg → Word) (m : MachineState) : Nat :=
  144 * ((vecLen m (regs .x11)).toNat + (vecLen m (regs .x11 + 24#64)).toNat) + 544

/-- The precondition with no abort: `ConcatVecET.PreT` and `Fits` of `cvBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env cvBudget regs m

/-- **`<[Vec<E>] as Concat<E>>::concat` with no abort** over two vectors. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) SretVecOut

/-- `spec_extend` with no abort and its heap use, the shape `SpecExtendB.within` gives. -/
abbrev SeW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SpecExtendPreB env)
    (fun regs m r' m' => PostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + seBudget regs m)
    SpecExtendT.OutT

theorem cvBudget_eq (regs : Reg → Word) (m : MachineState) : cvBudget regs m = 144 * nn m regs + 544 := by
  have l1 : vecLen m (regs .x11 + 24#64) = m.getMem (regs .x11 + 40#64) := by
    rw [vecLen_eq, BitVec.add_assoc]; rfl
  unfold cvBudget nn
  rw [l1, vecLen_eq]

/-- `Inv90`, `NEXT` within the block's and the first extend's budgets, the capacity at most `2 n + 8`. -/
def Inv90B (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (R : Reg → Word) (M : MachineState) :
    Prop :=
  Inv90 env m top ret regs R M ∧ (env.next M).toNat ≤ (env.next m).toNat + 64 * nn m regs + 142 ∧
    (vecCap M (top + 18446744073709551536#64)).toNat ≤ 2 * nn m regs + 8

set_option rv_sym.heap true in
/-- **From instruction 90**: the second `spec_extend`, then the return. -/
theorem tail2B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 80 + needS ≤ need) (hse : SeW env p L.specExtend.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m) (hfit : Fits env cvBudget regs m) :
    ∀ R M, Inv90B env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨⟨hR2, hR8, hR9, hR18, hV, hlen, hcap, hsv, hsl, hF, hS, hc⟩, hnB, hcB⟩ := hI
  have hlay := env.layout
  obtain ⟨hsret, hwin0, hal0, hown1, hal1, hV0, hV1⟩ := id hpre
  have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hnm := hF.1
  have hnM := hF.2.1
  have kM := SpecExtendT.keep_of_frame hF (by omega)
  have ha1 : (regs .x11).toNat + 48 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x11).toNat := by
    rw [← h2]; exact hown1.1
  have ha1' := hown1.2
  have e32 : (regs .x11 + 32#64).toNat = (regs .x11).toNat + 32 := toNat_add_ofNat (by omega)
  have e24 : (regs .x11 + 24#64).toNat = (regs .x11).toNat + 24 := toNat_add_ofNat (by omega)
  have p1 : M.getMem (regs .x11 + 32#64) = m.getMem (regs .x11 + 32#64) := kM _ (by omega)
  have l1 : vecLen m (regs .x11 + 24#64) = m.getMem (regs .x11 + 40#64) := by
    rw [vecLen_eq, BitVec.add_assoc]; rfl
  have l1p : vecPtr m (regs .x11 + 24#64) = m.getMem (regs .x11 + 32#64) := by
    rw [vecPtr_eq, BitVec.add_assoc]; rfl
  obtain ⟨hb1, -, -⟩ := vecT_buf hV1
  rw [l1, l1p] at hb1
  have s1 : (m.getMem (regs .x11 + 40#64)).toNat = 0 ∨ (0x10000000 ≤ (m.getMem (regs .x11 + 32#64)).toNat ∧
      (m.getMem (regs .x11 + 32#64)).toNat + (m.getMem (regs .x11 + 40#64)).toNat * 16 ≤ (env.next m).toNat ∧
      (m.getMem (regs .x11 + 32#64)).toNat % 8 = 0) := hb1.imp id fun ⟨h1, h3, h4⟩ => ⟨h1, h3, h4⟩
  have w1 := hV1.1
  unfold InWin at w1
  simp only [Layouts.Vec.byteSize, e24] at w1
  have w32 : inWindow (regs .x11 + 32#64) 8 = true := by rw [inWindow_iff, e32]; omega
  have q1 : (m.getMem (regs .x11 + 32#64) + m.getMem (regs .x11 + 40#64) <<< 4).toNat =
      (m.getMem (regs .x11 + 32#64)).toNat + 16 * (m.getMem (regs .x11 + 40#64)).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have := (m.getMem (regs .x11 + 32#64)).isLt
    rcases s1 with h | ⟨-, h, -⟩
    · rw [h]; omega
    · omega
  clear hb1 hV0 hV1 hown1
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR18 hsv)))
  have hle := hV.2.2
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := CloneT.toNat_add_neg (k := 80) rfl (by omega)
  have hha := SpecExtendT.HdrApart.of_stack hV.2.1 hnM (by rw [e80]; omega)
  have hs16M : top + 18446744073709551536#64 + 16#64 = top + 18446744073709551552#64 := by
    rw [BitVec.add_assoc]; rfl
  have hlM : (M.getMem (top + 18446744073709551552#64)).toNat = (m.getMem (regs .x11 + 16#64)).toNat := by
    rw [← hs16M]; exact hlen
  rv_introT hR
  rv_symT hp stop [102] with [hL] using [hse]
  · exact hle
  · exact hha
  · rw [q1]
    rcases s1 with h | ⟨h1, h3, h4⟩
    · exact .inl (by omega)
    · have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 :=
        CloneT.toNat_add_neg (k := 80) rfl (by omega)
      refine .inr ⟨by rw [inWindow_iff]; omega, by unfold OffStack; rw [e80]; omega, .inl (by omega), ?_⟩
      have hp8 : vecPtr M (top + 18446744073709551536#64) = M.getMem (top + 18446744073709551544#64) := by
        rw [vecPtr_eq, BitVec.add_assoc]; rfl
      rw [vecCap_eq, hp8] at hcap
      exact hcap.imp_right fun h => .inl (by omega)
  · -- `reserve`'s bound: the capacity at most `2 n + 8`, the length the first's
    rw [q1, vecCap_eq] at *
    rw [hlM]
    have hf := hfit
    unfold Fits at hf
    rw [cvBudget_eq] at hf
    simp only [nn] at hnB hcB hf
    omega
  · -- `Fits` of the second extend's budget
    simp only [seBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, vecLen_eq, hs16M, q1]
    rw [vecCap_eq]
    rw [hlM]
    have hf := hfit
    unfold Fits at hf
    rw [cvBudget_eq] at hf
    simp only [nn] at hnB hcB hf
    rw [vecCap_eq] at hcB
    omega
  · have e8' : (top + 18446744073709551536#64).toNat + 24 ≤ top.toNat - 56 := by rw [e80]; omega
    have hcap' : (vecCap M (top + 18446744073709551536#64)).toNat = 0 ∨
        (env.next m).toNat ≤ (vecPtr M (top + 18446744073709551536#64)).toNat := hcap
    have hbM := (vecT_buf hV).1
    obtain ⟨-, ⟨-, -, hbM', -⟩, -⟩ := hV
    rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hbM'
    have hnotOut : ∀ r' : Reg → Word, r' .x10 = top + 18446744073709551536#64 → ∀ b : Word,
        top.toNat - 56 ≤ b.toNat → b.toNat < top.toNat → ¬ SpecExtendT.OutT r' M b := fun r' hr b h1 h3 ho => by
      unfold SpecExtendT.OutT at ho
      rw [hr] at ho
      rcases ho with ho | ho
      · unfold InRange at ho; simp only [Layouts.Vec.byteSize] at ho; omega
      · unfold InRange at ho
        rcases hbM' with h0 | ⟨-, h5, -⟩
        · rw [h0] at ho; omega
        · unfold Env.Live at h5; omega
    have hmay : ∀ r' : Reg → Word, r' .x10 = top + 18446744073709551536#64 → ∀ b : Word,
        SpecExtendT.OutT r' M b → env.MayWrite top Tactic.F m m1 b := fun r' hr b ho => by
      unfold SpecExtendT.OutT at ho
      rw [hr] at ho
      rcases ho with ho | ho
      · unfold InRange at ho; simp only [Layouts.Vec.byteSize] at ho; exact .inl ⟨by omega, by omega⟩
      · unfold InRange at ho
        have := hret1_14.1
        rcases hbM' with h0 | ⟨-, h5, -⟩
        · rw [h0] at ho; omega
        · unfold Env.Live at h5
          rcases hcap' with h6 | h6
          · rw [h6] at ho; omega
          · exact .inr (.inl ⟨by omega, by omega⟩)
    have hF1 : env.Frame top Tactic.F m m1 := hF.trans hret1_14 (by rw [e80]; omega) (hmay _ rfl)
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hsl
    have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 56 →
        m1.getMem (top + c) = M.getMem (top + c) := fun c k hc h0 hk' => by
      have e := CloneT.toNat_add_neg (t := top) hc (by omega)
      exact keep1_1 _ (by rw [BitVec.le_def, e, e80]; omega) (hnotOut _ rfl _ (by rw [e]; omega) (by rw [e]; omega))
    have hsl1 : Slots m1 top ret regs := ⟨(g _ 8 rfl (by omega) (by omega)).trans t1,
      (g _ 16 rfl (by omega) (by omega)).trans t2, (g _ 24 rfl (by omega) (by omega)).trans t3,
      (g _ 32 rfl (by omega) (by omega)).trans t4, (g _ 40 rfl (by omega) (by omega)).trans t5,
      (g _ 48 rfl (by omega) (by omega)).trans t6, (g _ 56 rfl (by omega) (by omega)).trans t7⟩
    have hV1 : VecT env m1 (top + 18446744073709551536#64) 16 :=
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
    have hlen1 : (vecLen m1 (top + 18446744073709551536#64)).toNat =
        (vecLen m (regs .x11)).toNat + (vecLen m (regs .x11 + 24#64)).toNat := by
      rw [hret1_22, hlen, q1, l1]
      show _ = (m.getMem (regs .x11 + 16#64)).toNat + _
      omega
    have hb1 := (vecT_buf hV1).1
    have hl1 := hV1.2.2
    have hfr1 : (vecLen m1 (top + 18446744073709551536#64)).toNat = 0 ∨
        env.Fresh m m1 (vecPtr m1 (top + 18446744073709551536#64))
          ((vecLen m1 (top + 18446744073709551536#64)).toNat * 16) := by
      obtain ⟨-, ⟨-, -, hb2, -⟩, -⟩ := hV1
      rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb2
      rcases hb2 with h0 | ⟨-, h5, -⟩
      · exact .inl (by omega)
      · unfold Env.Live at h5
        rcases hret1_23 with ⟨hc1, hp1⟩ | ⟨h7, h8⟩
        · rw [hc1] at h5 hl1; rw [hp1] at h5 ⊢
          rcases hcap' with h6 | h6
          · exact .inl (by omega)
          · exact .inr ⟨h6, by omega⟩
        · exact .inr ⟨by have := hF.1; omega, by omega⟩
    exact fin hp hL hk hW h2 hpre hlim _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl1 hF1 hret1_15
      (hret1_26.trans hc) hV1 hlen1 hfr1


/-- `Inv72` and `NEXT` within the block's budget. -/
def Inv72B (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (R : Reg → Word) (M : MachineState) :
    Prop :=
  Inv72 env m top ret regs R M ∧ (env.next M).toNat ≤ (env.next m).toNat + 16 * nn m regs + 7

set_option rv_sym.heap true in
/-- **From instruction 72**: the header built, the first `spec_extend`, then the rest. -/
theorem tailB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 80 + needS ≤ need) (hse : SeW env p L.specExtend.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m) (hfit : Fits env cvBudget regs m) :
    ∀ R M, Inv72B env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 72, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨⟨hR2, hR8, hR9, hR18, hR19, h20, hB, hsv, hsl, hF, hS, hc⟩, hnB⟩ := hI
  have hlay := env.layout
  have ht2 := tail2B hp hL hnS hse hk hneed hW h16 h2 hpre hfit
  obtain ⟨hsret, hwin0, hal0, hown1, hal1, hV0, hV1⟩ := hpre
  have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hnm := hF.1
  have hnM := hF.2.1
  have kM := SpecExtendT.keep_of_frame hF (by omega)
  obtain ⟨hb0, hl0, hc0⟩ := vecT_buf hV0
  obtain ⟨hb1, hl1, hc1⟩ := vecT_buf hV1
  have ha1 : (regs .x11).toNat + 48 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x11).toNat := by
    rw [← h2]; exact hown1.1
  have ha1' := hown1.2
  have e8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
  have e32 : (regs .x11 + 32#64).toNat = (regs .x11).toNat + 32 := toNat_add_ofNat (by omega)
  have e24 : (regs .x11 + 24#64).toNat = (regs .x11).toNat + 24 := toNat_add_ofNat (by omega)
  have p0 : M.getMem (regs .x11 + 8#64) = vecPtr m (regs .x11) := kM _ (by omega)
  have l1 : vecLen m (regs .x11 + 24#64) = m.getMem (regs .x11 + 40#64) := by
    rw [vecLen_eq, BitVec.add_assoc]; rfl
  have l1p : vecPtr m (regs .x11 + 24#64) = m.getMem (regs .x11 + 32#64) := by
    rw [vecPtr_eq, BitVec.add_assoc]; rfl
  have p1 : M.getMem (regs .x11 + 32#64) = m.getMem (regs .x11 + 32#64) := kM _ (by omega)
  rw [l1, l1p] at hb1
  -- the two sources' numbers
  have s0 : (m.getMem (regs .x11 + 16#64)).toNat = 0 ∨ (0x10000000 ≤ (m.getMem (regs .x11 + 8#64)).toNat ∧
      (m.getMem (regs .x11 + 8#64)).toNat + (m.getMem (regs .x11 + 16#64)).toNat * 16 ≤ (env.next m).toNat ∧
      (m.getMem (regs .x11 + 8#64)).toNat % 8 = 0) := hb0.imp id fun ⟨h1, h3, h4⟩ => ⟨h1, h3, h4⟩
  have s1 : (m.getMem (regs .x11 + 40#64)).toNat = 0 ∨ (0x10000000 ≤ (m.getMem (regs .x11 + 32#64)).toNat ∧
      (m.getMem (regs .x11 + 32#64)).toNat + (m.getMem (regs .x11 + 40#64)).toNat * 16 ≤ (env.next m).toNat ∧
      (m.getMem (regs .x11 + 32#64)).toNat % 8 = 0) := hb1.imp id fun ⟨h1, h3, h4⟩ => ⟨h1, h3, h4⟩
  have n0 : (m.getMem (regs .x11 + 16#64)).toNat * 16 ≤ 0x78000000 := by rcases s0 with h | ⟨-, h, -⟩ <;> omega
  have n1 : (m.getMem (regs .x11 + 40#64)).toNat * 16 ≤ 0x78000000 := by rcases s1 with h | ⟨-, h, -⟩ <;> omega
  have w0 := hV0.1
  have w1 := hV1.1
  unfold InWin at w0 w1
  simp only [Layouts.Vec.byteSize, e24] at w0 w1
  have w8 : inWindow (regs .x11 + 8#64) 8 = true := by rw [inWindow_iff, e8]; omega
  have w32 : inWindow (regs .x11 + 32#64) 8 = true := by rw [inWindow_iff, e32]; omega
  have q0' : (m.getMem (regs .x11 + 8#64) + m.getMem (regs .x11 + 16#64) <<< 4).toNat =
      (m.getMem (regs .x11 + 8#64)).toNat + 16 * (m.getMem (regs .x11 + 16#64)).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have := (m.getMem (regs .x11 + 8#64)).isLt
    rcases s0 with h | ⟨-, h, -⟩
    · rw [h]; omega
    · omega
  have q0 : (m.getMem (regs .x11 + 8#64) + vecLen m (regs .x11) <<< 4).toNat =
      (m.getMem (regs .x11 + 8#64)).toNat + 16 * (vecLen m (regs .x11)).toNat := q0'
  have hn16 : (R .x20).toNat * 16 < 2 ^ 63 := by omega
  have hBn : (R .x20).toNat = 0 ∨ (0x10000000 ≤ (R .x10).toNat ∧ (R .x10).toNat + (R .x20).toNat * 16 ≤
      (env.next M).toNat ∧ (R .x10).toNat % 8 = 0) := by
    rcases hB with h | ⟨⟨h1, h3⟩, h4⟩
    · exact .inl h
    · have := hW.next_ge; exact .inr ⟨by omega, by omega, h4⟩
  clear hb0 hb1 hV0 hV1 hown1
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR18 (And.intro hR19 hsv))))
  rv_introT hR
  obtain ⟨r0, r8, r16⟩ := hdr_reads (M := M) (n := R .x20) (B := R .x10) (top := top) (by omega)
  have hnx := hdr_next (env := env) (M := M) (n := R .x20) (B := R .x10) hlim
  rv_symT hp stop [90] with [hL] using [hse]
  · show BufT env (hdr M top (R .x20) (R .x10))
      ((hdr M top (R .x20) (R .x10)).getMem (rvCapAt (top + 18446744073709551536#64)))
      ((hdr M top (R .x20) (R .x10)).getMem (rvPtrAt (top + 18446744073709551536#64))) 16
    rw [r0, r8]
    exact hBn.imp_right fun ⟨h1, h3, h4⟩ => ⟨h1, by unfold Env.Live; rw [hnx]; omega, h4⟩
  · show ((hdr M top (R .x20) (R .x10)).getMem (rvCapAt (top + 18446744073709551536#64))).toNat * 16 < 2 ^ 63
    rw [r0]; exact hn16
  · rw [q0']
    rcases s0 with h | ⟨h1, h3, h4⟩
    · exact .inl (by omega)
    · refine .inr ⟨by rw [inWindow_iff]; omega,
        by unfold OffStack; rw [CloneT.toNat_add_neg (k := 80) rfl (by omega)]; omega,
        .inl (by omega), ?_⟩
      exact hB.imp_right fun ⟨⟨h5, _⟩, _⟩ => .inl (by omega)
  · -- `Fits` of the first extend's budget: capacity `n`, length `0`
    simp only [seBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    simp only [hdr] at r0 r16
    rw [rvCapAt_eq] at r0
    rw [r16, vecCap_eq, r0, q0']
    have hf := hfit
    unfold Fits at hf
    rw [cvBudget_eq] at hf
    simp only [nn] at hnB hf
    simp only [BitVec.toNat_ofNat]
    omega
  · have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := CloneT.toNat_add_neg (k := 80) rfl (by omega)
    rw [rvCapAt_eq] at r0
    rw [rvPtrAt_eq] at r8
    have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := CloneT.toNat_add_neg (k := 72) rfl (by omega)
    have e64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := CloneT.toNat_add_neg (k := 64) rfl (by omega)
    have hFc : env.Frame top Tactic.F m (hdr M top (R .x20) (R .x10)) :=
      Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot hF (by omega) (by omega)) (by omega) (by omega))
        (by omega) (by omega)
    have hbufc : (R .x20).toNat = 0 ∨ ((env.next m).toNat ≤ (R .x10).toNat ∧
        (R .x10).toNat + (R .x20).toNat * 16 ≤ (env.next M).toNat) :=
      hB.imp_right fun ⟨⟨h5, h6⟩, _⟩ => ⟨h5, by omega⟩
    have hmay : ∀ r' : Reg → Word, r' .x10 = top + 18446744073709551536#64 → ∀ b : Word,
        SpecExtendT.OutT r' (hdr M top (R .x20) (R .x10)) b → env.MayWrite top Tactic.F m m1 b := fun r' hr b ho => by
      unfold SpecExtendT.OutT at ho
      rw [hr, vecPtr_eq, vecCap_eq, r0, r8] at ho
      have := hret1_14.1
      rw [hnx] at this
      rcases ho with ho | ho
      · unfold InRange at ho; simp only [Layouts.Vec.byteSize] at ho; exact .inl ⟨by omega, by omega⟩
      · unfold InRange at ho
        rcases hbufc with h6 | h6
        · rw [h6] at ho; omega
        · exact .inr (.inl ⟨by omega, by omega⟩)
    have hF1 : env.Frame top Tactic.F m m1 := hFc.trans hret1_14 (by rw [e80]; omega) (hmay _ rfl)
    have hnotOut : ∀ r' : Reg → Word, r' .x10 = top + 18446744073709551536#64 → ∀ b : Word,
        top.toNat - 56 ≤ b.toNat → b.toNat < top.toNat → ¬ SpecExtendT.OutT r' (hdr M top (R .x20) (R .x10)) b :=
      fun r' hr b h1 h3 ho => by
        unfold SpecExtendT.OutT at ho
        rw [hr, vecPtr_eq, vecCap_eq, r0, r8] at ho
        rcases ho with ho | ho
        · unfold InRange at ho; simp only [Layouts.Vec.byteSize] at ho; omega
        · unfold InRange at ho
          rcases hbufc with h6 | h6
          · rw [h6] at ho; omega
          · omega
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hsl
    have gM : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 56 →
        (hdr M top (R .x20) (R .x10)).getMem (top + c) = M.getMem (top + c) := fun c k hc h0 hk' => by
      have e := CloneT.toNat_add_neg (t := top) hc (by omega)
      have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
      simp only [hdr]
      rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by omega))]
    have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 56 →
        m1.getMem (top + c) = M.getMem (top + c) := fun c k hc h0 hk' => by
      have e := CloneT.toNat_add_neg (t := top) hc (by omega)
      rw [← gM c k hc h0 hk']
      exact keep1_1 _ (by rw [BitVec.le_def, e, e80]; omega) (hnotOut _ rfl _ (by rw [e]; omega) (by rw [e]; omega))
    have hsl1 : Slots m1 top ret regs := ⟨(g _ 8 rfl (by omega) (by omega)).trans t1,
      (g _ 16 rfl (by omega) (by omega)).trans t2, (g _ 24 rfl (by omega) (by omega)).trans t3,
      (g _ 32 rfl (by omega) (by omega)).trans t4, (g _ 40 rfl (by omega) (by omega)).trans t5,
      (g _ 48 rfl (by omega) (by omega)).trans t6, (g _ 56 rfl (by omega) (by omega)).trans t7⟩
    have hV1 : VecT env m1 (top + 18446744073709551536#64) 16 :=
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
    have hlen1 : (vecLen m1 (top + 18446744073709551536#64)).toNat = (m.getMem (regs .x11 + 16#64)).toNat := by
      rw [hret1_22, r16, q0']
      show 0 + _ = _
      omega
    have hcap1 : (vecCap m1 (top + 18446744073709551536#64)).toNat = 0 ∨
        (env.next m).toNat ≤ (vecPtr m1 (top + 18446744073709551536#64)).toNat := by
      rcases hret1_23 with ⟨hc1, hp1⟩ | ⟨h7, -⟩
      · rw [hc1, hp1, vecPtr_eq, vecCap_eq, r0, r8]
        exact hbufc.imp_right And.left
      · exact .inr (by rw [hnx] at h7; omega)
    have hf := hfit
    unfold Fits at hf
    rw [cvBudget_eq] at hf
    simp only [nn] at hnB hf
    simp only [hdr] at r0 r16
    have hnB1 := hret1_25
    simp only [seBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hnB1
    rw [r16, vecCap_eq, r0, q0'] at hnB1
    have hcB1 := hret1_24
    simp only [vecCap_eq] at hcB1
    rw [r16, r0, q0'] at hcB1
    simp only [BitVec.toNat_ofNat] at hnB1 hcB1
    exact ht2 _ _ ⟨⟨rfl, rfl, rfl, rfl, hV1, hlen1, hcap1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hsl1, hF1, hret1_15,
      hret1_26.trans (by simp only [MachineState.code_setMem]; exact hc)⟩, by simp only [nn]; omega,
      by rw [vecCap_eq]; simp only [nn]; omega⟩


/-- The prologue's saves keep `NEXT`. -/
theorem saved_next {env : Env} {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (hlim : env.stackLimit.toNat + 80 ≤ top.toNat) : env.next (saved m top ret regs) = env.next m := by
  have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 80 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => CloneT.toNat_add_neg hc (by omega)
  simp only [saved]
  rw [Env.next_setMem_stack (by rw [g _ 56 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 48 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 40 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 32 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 24 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 16 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 8 rfl (by omega)]; omega)]

set_option rv_sym.heap true in
/-- **`<[Vec<E>] as Concat<E>>::concat` never aborts under `Fits` of `cvBudget`.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needS needH : Nat} (hnA : 80 + needA ≤ need) (hnS : 80 + needS ≤ need) (hnH : 80 + needH ≤ need)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hse : SeW env p L.specExtend.idx needS) (hhe : Aborts env p L.handleError.idx needH) : SpecB env p i need := by
  rv_autoT hp stop [72] with [hL] using [hal, hhe]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
    obtain ⟨hsl0, hF0, hS0, hc0⟩ := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    simp only [saved] at hsl0 hF0 hS0 hc0
    have hpre : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, ⟨hpre_10, hpre_11⟩, hpre_12,
      ⟨hpre_13, ⟨hpre_14, hpre_15, hpre_16, hpre_17⟩, hpre_18⟩,
      ⟨hpre_19, ⟨hpre_20, hpre_21, hpre_22, hpre_23⟩, hpre_24⟩⟩
    have ht := tailB hp hL hnS hse hk hpre_3 hpre_27 hpre_26 hpre_2 hpre hpre_25
    have hW1 := hpre_27.heapEnd_le
    have hsn := saved_next (m := m) (ret := ret) (regs := regs) hlim
    have hf := hpre_25
    rw [cvBudget_eq] at hf
    simp only [nn] at hf
    have hl1 : vecLen m (regs .x11 + 24#64) = m.getMem (regs .x11 + 40#64) := by
      rw [vecLen_eq, BitVec.add_assoc]; rfl
    obtain ⟨hb0, hle0, -⟩ := vecT_buf (env := env) (m := m) (a := regs .x11) (s := 16)
      ⟨hpre_13, ⟨hpre_14, hpre_15, hpre_16, hpre_17⟩, hpre_18⟩
    obtain ⟨hb1, hle1, -⟩ := vecT_buf (env := env) (m := m) (a := regs .x11 + 24#64) (s := 16)
      ⟨hpre_19, ⟨hpre_20, hpre_21, hpre_22, hpre_23⟩, hpre_24⟩
    rw [hl1] at hb1
    have n0 : (m.getMem (regs .x11 + 16#64)).toNat * 16 ≤ 0x78000000 := by
      rcases hb0 with h | ⟨-, h, -⟩
      · show (vecLen m (regs .x11)).toNat * 16 ≤ _; rw [h]; omega
      · unfold Env.Live at h; show (vecLen m (regs .x11)).toNat * 16 ≤ _; omega
    have n1 : (m.getMem (regs .x11 + 40#64)).toNat * 16 ≤ 0x78000000 := by
      rcases hb1 with h | ⟨-, h, -⟩
      · rw [h]; omega
      · unfold Env.Live at h; omega
    have hsum : (m.getMem (regs .x11 + 40#64) + m.getMem (regs .x11 + 16#64)).toNat =
        (m.getMem (regs .x11 + 40#64)).toNat + (m.getMem (regs .x11 + 16#64)).toNat := by
      rw [BitVec.toNat_add]; omega
    have hsh : ((m.getMem (regs .x11 + 40#64) + m.getMem (regs .x11 + 16#64)) <<< 4).toNat =
        16 * ((m.getMem (regs .x11 + 40#64)).toNat + (m.getMem (regs .x11 + 16#64)).toNat) := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hsum]; omega
  · -- no elements: the empty vector
    have h0 : (m.getMem (regs .x11 + 40#64)).toNat + (m.getMem (regs .x11 + 16#64)).toNat = 0 := by
      have := congrArg BitVec.toNat hc; rw [hsh] at this; simp only [BitVec.toNat_ofNat] at this; omega
    exact ht _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, by simp only [Tactic.rf, BitVec.toNat_ofNat]; omega, .inl rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hsl0, hF0, hS0, hc0⟩, by simp only [saved] at hsn; rw [hsn]; omega⟩
  · rw [hsh]; omega
  · -- `alloc`'s `Fits`: the block of `n` elements
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    simp only [saved] at hsn
    rw [hsh]
    omega
  · -- the block `alloc` returned
    have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := CloneT.toNat_add_neg (k := 80) rfl (by omega)
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hsl0
    have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 56 →
        m1.getMem (top + c) = (((((((m.setMem (top + 18446744073709551608#64) ret).setMem
          (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
          (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem
          (top + 18446744073709551568#64) (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).getMem
          (top + c) := fun c k hc' h0 hk' => by
      have e := CloneT.toNat_add_neg (t := top) hc' (by omega)
      exact keep1_1 _ (by rw [BitVec.le_def, e, e80]; omega)
    rw [hsh] at hret1_18
    have hn1 := hret1_19
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hn1
    simp only [saved] at hsn
    rw [hsh] at hn1
    exact ht _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, by simp only [Tactic.rf]; omega,
      .inr ⟨⟨hret1_16, by simp only [Tactic.rf]; rw [hsum]; omega⟩, hret1_17⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨(g _ 8 rfl (by omega) (by omega)).trans t1, (g _ 16 rfl (by omega) (by omega)).trans t2,
        (g _ 24 rfl (by omega) (by omega)).trans t3, (g _ 32 rfl (by omega) (by omega)).trans t4,
        (g _ 40 rfl (by omega) (by omega)).trans t5, (g _ 48 rfl (by omega) (by omega)).trans t6,
        (g _ 56 rfl (by omega) (by omega)).trans t7⟩,
      hF0.trans hret1_14 (by rw [e80]; omega) (fun b hb => hb.elim), hret1_15, hret1_20.trans hc0⟩,
      by simp only [nn]; omega⟩
  · -- `handle_error`: the total length's bytes fit an `isize`
    exact hc (Multilinear.SelectorPointB.no_ovf (by rw [hsum]; omega))

/-- `PreB` at the heap end `NEXT + cvBudget`: the slot and the two headers are the caller's (`Owned`), so
    `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hE' : (env.next m).toNat + cvBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hsr, hw, ha, ho, ha1, hv0, hv1⟩, hf⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  unfold Fits at hf
  have hle : (env.next m).toNat ≤ hE.toNat := by omega
  have hp0 : Runtime.WinB.Placed env m (regs .x11) Layouts.Vec.byteSize := by
    rcases ho.1 with h | h
    · exact .inl (by simp only [Layouts.Vec.byteSize]; omega)
    · exact .inr (by omega)
  have hp1 : Runtime.WinB.Placed env m (regs .x11 + 24#64) Layouts.Vec.byteSize := by
    have e24 : (regs .x11 + 24#64).toNat = (regs .x11).toNat + 24 := toNat_add_ofNat (by have := ho.2; omega)
    rcases ho.1 with h | h
    · exact .inl (by simp only [Layouts.Vec.byteSize]; omega)
    · exact .inr (by omega)
  refine ⟨⟨hsr, Multilinear.OwnSliceB.inWin_lower hw hsr hlim hn hle, ha, ho, ha1,
    Runtime.WinB.VecT.lower hv0 hp0 hn hle, Runtime.WinB.VecT.lower hv1 hp1 hn hle⟩, ?_⟩
  show (env.next m).toNat + cvBudget regs m ≤ _
  rw [Env.lowerHeap_heapEnd (by omega)]
  omega

end Rv64mc.Proof.Runtime.ConcatVecEB

/-- info: 'Rv64mc.Proof.Runtime.ConcatVecEB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.ConcatVecEB.total
