/-
  Rv64mc.Proof.Layout.AddScaledInsB

  `add_scaled`'s insertion (`AddScaledF.insF`) with no abort: the monomial's clone, the product and `grow_one`
  through their no-abort contracts with their heap use (`CloneBF`, `MulW`, `GrowW`), under a bound on the heap the
  insertion may use, `8 len + 7` for the clone and `G` for `grow_one` (at least `(3 n + 9) 40 + 7`, `n` the
  terms, the capacity when the buffer is full): with `NEXT + 8 len + 7 + G ≤ N1 ≤ HEAP_END` at its start, the
  move it continues to starts with `NEXT ≤ N1`. The proof is `insF`'s.

  ## Main definitions

  * `CloneBF`, `MulW`, `GrowW`

  ## Main results

  * `insB`, `cloneBF_of`, `cloneBF_lower`
-/

import Rv64mc.Proof.Layout.AddScaledF
import Rv64mc.Proof.Runtime.CloneB
import Rv64mc.Proof.Runtime.GrowOneB
import Rv64mc.Core.HoldsTOfHolds
import Rv64mc.Core.HoldsOfHoldsTStop
import Rv64mc.Proof.Runtime.RaiseB

namespace Rv64mc.Proof.Layout.AddScaledInsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Layout.PairT (KeptOrFresh)
open Rv64mc.Proof.Layout.AddScaledSearchT (SKeep inWin_word sh40 sh40' termT)
open Rv64mc.Proof.Layout.AddScaledT
open Rv64mc.Proof.Layout.AddScaledVals
open Rv64mc.Proof.Layout.AddScaledF
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.CloneUsizeF (ClonePreF ClonePostF CloneSpecF)
open Rv64mc.Proof.Runtime.CloneB (cloneBudget)
open Rv64mc.Proof.Runtime.GrowOneB (GrowOnePreB GrowOnePostB growOneBudget)
open Rv64mc.Gen.Verifier.Layout.Form.AddScaled (Link tmpl)
open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

/-- `<Vec<usize> as Clone>::clone` with no abort, its functional postcondition and its heap use. -/
def CloneBF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsT env p i need (fun regs m => ClonePreF env ws regs m ∧ Fits env (cloneBudget 8) regs m)
    (fun regs m r' m' => ClonePostF env ws regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + cloneBudget 8 regs m) SretVecOut

/-- `E::mul` keeping `NEXT`. -/
def MulW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun _ _ => True)
    (fun regs m r' m' => Rv64mc.Spec.Field.EMul.Post regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- `RawVec<(Vec<usize>, E)>::grow_one` with no abort and its heap use. -/
def GrowW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (GrowOnePreB env 8 40)
    (fun regs m r' m' => GrowOnePostB env 40 regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + growOneBudget 40 regs m) GrowOut

variable {env : Env}

/-- **`CloneBF` from the no-abort contract with its heap use and the functional total one.** -/
theorem cloneBF_of {p : Lprog (Op Reg) Reg} {i need : Nat}
    (hw : HoldsT env p i need (Runtime.CloneB.ClonePreB env 8)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 8 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + cloneBudget 8 regs m) SretVecOut)
    (hf : CloneSpecF env p i need) : CloneBF env p i need := fun ws =>
  (HoldsT.of_holds hw (hf ws).holds_abort).mono
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨⟨h1, h2⟩, h3⟩, hal⟩, hW⟩ =>
      ⟨⟨he, hs, hst, hn, ⟨⟨h1, h3⟩, ⟨⟨h1, h2⟩, he.2 ▸ hW⟩⟩, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨_, hb⟩, hq⟩, hc⟩ => ⟨⟨ha, hf, hs, ⟨hq, hb⟩⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- **`CloneBF` at a lower heap end**, from the no-abort contract with its heap use there and the functional total
    one at `e₀` (which `clone`'s `alloc` gives only at the image's heap end), through `HoldsT.of_holds_lower`. -/
theorem cloneBF_lower {e₀ : Env} {h : Word} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (he : e₀.heapEnd.toNat ≤ 0x78000000)
    (hw : HoldsT (e₀.lowerHeap h) p i need (Runtime.CloneB.ClonePreB (e₀.lowerHeap h) 8)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT (e₀.lowerHeap h) 8 regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + cloneBudget 8 regs m) SretVecOut)
    (hf : CloneSpecF e₀ p i need) : CloneBF (e₀.lowerHeap h) p i need := fun ws =>
  (HoldsT.of_holds_lower (Pre := fun regs m => ClonePreF (e₀.lowerHeap h) ws regs m ∧
      Fits (e₀.lowerHeap h) (cloneBudget 8) regs m)
    (Isa.TContract.mono hw (fun _ _ _ _ ⟨⟨he', hs, hst, hn, ⟨⟨h1, _⟩, h3⟩, hal⟩, hW⟩ =>
        ⟨⟨he', hs, hst, hn, ⟨h1, h3⟩, hal⟩, hW⟩)
      (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h)
    (hf ws).holds_abort
    fun _ _ ⟨⟨⟨hsr, hwin, hal, hbuf⟩, hsrc⟩, _⟩ hW => ⟨⟨⟨hsr, hwin.raise, hal, hbuf⟩, hsrc⟩, hW.raise he⟩).mono
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf', hs, ⟨hc, hb⟩, ⟨_, hd⟩⟩, hco⟩ => ⟨⟨ha, hf', hs, ⟨⟨hc, hd⟩, hb⟩⟩, hco⟩)
    fun _ _ _ _ _ _ _ h => h

set_option rv_sym.heap true in
/-- **The insertion with no abort**, from instruction 87 (pc 174): `insF` with its callees' no-abort contracts, the
    move after it starting with `NEXT ≤ N1`. -/
theorem insB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needE needG : Nat} (hnC : 144 + needC ≤ need) (hnE : 144 + needE ≤ need)
    (hnG : 144 + needG ≤ need) (hcl : CloneBF env p L.clone.idx needC)
    (hmul : MulW env p L.mul.idx needE) (hgo : GrowW env p L.growOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) {X22 X26 : Word}
    {f : Form} {os : List (List Nat × E)} {wt : E} {lo lo2 hi2 : Word} {t : Nat} {acc : List (List Nat × E)}
    {mo : List Nat} {co : E} {G N1 : Nat} (hN1 : N1 ≤ env.heapEnd.toNat) (hG63 : G < 2 ^ 62)
    (h208 : ∀ (R : Reg → Word) (M : MachineState) (n w : Word),
      R .x2 = top + 18446744073709551472#64 → R .x18 = regs .x10 → R .x23 = 1#64 → R .x25 = n →
      R .x27 = w → R .x21 = w <<< 3 → R .x8 = w <<< 5 → R .x22 = X22 → R .x26 = X26 → w.toNat ≤ n.toNat →
      MemOk env m top ret regs M → KeptOrFresh env m M (regs .x10) → FormT env M (regs .x10) →
      M.getMem (regs .x10 + 16#64) = n → n.toNat < (M.getMem (regs .x10)).toNat →
      VecT env M (top + 18446744073709551488#64) 8 →
      SelfV env lo (regs .x10) M acc → lo.toNat ≤ (env.next M).toNat →
      CloneV env lo (regs .x10) M (top + 18446744073709551488#64) mo →
      R .x19 = (Model.limbs (wt * co)).1 → R .x20 = (Model.limbs (wt * co)).2 → acc.length = n.toNat →
      acc.insertIdx w.toNat (mo, wt * co) = (os.take (t + 1)).foldl (AddScaledF.step wt) f.terms → WtOk M top wt →
      (env.next M).toNat ≤ N1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 208, ret, top⟩ :: rest, R, M⟩) :
    ∀ (R : Reg → Word) (M : MachineState) (o n w : Word),
      R .x2 = top + 18446744073709551472#64 → R .x18 = regs .x10 → R .x19 = o → R .x23 = 1#64 → R .x25 = n →
      R .x27 = w → R .x21 = w <<< 3 → R .x8 = w <<< 5 → R .x22 = X22 → R .x26 = X26 → R .x12 = M.getMem (o + 16#64) →
      w.toNat ≤ n.toNat → MemOk env m top ret regs M → KeptOrFresh env m M (regs .x10) → FormT env M (regs .x10) →
      M.getMem (regs .x10 + 16#64) = n → VecT env M o 8 → InWin env o 40 →
      SelfV env lo (regs .x10) M acc → lo.toNat ≤ (env.next M).toNat → TermIn lo2 hi2 M o (mo, co) →
      hi2.toNat ≤ (env.next M).toNat → (∀ i ∈ mo, i < 2 ^ 64) → acc.length = n.toNat →
      acc.insertIdx w.toNat (mo, wt * co) = (os.take (t + 1)).foldl (AddScaledF.step wt) f.terms → WtOk M top wt →
      o.toNat + 40 ≤ (env.next M).toNat → (env.next M).toNat + (8 * mo.length + 7) + G ≤ N1 →
      (3 * n.toNat + 9) * 40 + 7 ≤ G →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩ := by
  intro R M o n w k2 k18 k19 k23 k25 k27 k21 k8 k22 k26 k12 hw hM hkf hF hn ho hoW hSV hloN hO hhi2 hbd hal hacc hwt
    hoN hbud hG
  have hR := And.intro k2 (And.intro k18 (And.intro k19 (And.intro k23 (And.intro k25 (And.intro k27 (And.intro k21
    (And.intro k8 (And.intro k22 (And.intro k26 k12)))))))))
  clear k2 k18 k19 k23 k25 k27 k21 k8 k22 k26 k12
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, -⟩ := id hA
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hcM : M.code = m.code := hM.2.2.2
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  have hS : env.Static M := hM.2.2.1
  have hbo := (vecT_buf ho).1
  rw [vecLen_eq, vecPtr_eq] at hbo
  have hlo := vecT_lt ho
  have hlt := vecT_lt hF.1
  have wo8 : inWindow (o + 8#64) 8 = true := inWin_word ho.1 (by decide) hW1 this
  have wo16 : inWindow (o + 16#64) 8 = true := inWin_word ho.1 (by decide) hW1 this
  have wo24 : inWindow (o + 24#64) 8 = true := inWin_word hoW (by decide) hW1 this
  have wo32 : inWindow (o + 32#64) 8 = true := inWin_word hoW (by decide) hW1 this
  have wa0 : inWindow (regs .x10) 8 = true := by simpa using inWin_word (k := 0) hF.1.1 (by decide) hW1 this
  have hao := ho.2.1.2.1
  have haa := hF.1.2.1.2.1
  have hM' : True → MemOk env m top ret regs M := fun _ => hM
  have hkf' : True → KeptOrFresh env m M (regs .x10) := fun _ => hkf
  have hF' : True → FormT env M (regs .x10) := fun _ => hF
  have ho' : True → VecT env M o 8 := fun _ => ho
  have hA' : True → Args env m top regs := fun _ => hA
  have hSV' : True → SelfV env lo (regs .x10) M acc := fun _ => hSV
  have hO' : True → TermIn lo2 hi2 M o (mo, co) := fun _ => hO
  have hwt' : True → WtOk M top wt := fun _ => hwt
  have hacc' : True → acc.insertIdx w.toNat (mo, wt * co) = (os.take (t + 1)).foldl (AddScaledF.step wt) f.terms :=
    fun _ => hacc
  have hlw : (M.getMem (o + 16#64)).toNat = mo.length := by
    obtain ⟨q, cap, hv, -, -⟩ := hO
    have := hv.cap_lt
    have := hv.len_le
    have h : M.getMem (o + 16#64) = BitVec.ofNat 64 mo.length := hv.len_eq
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  clear hM hkf hF ho hA hSV hO hwt hacc
  rv_introT hR
  rv_symT hp stop [208] with [hL] using [hcl (mo.map (BitVec.ofNat 64)), hmul, hgo]
  · -- `clone`'s source: `other`'s monomial
    obtain ⟨q, cap, hv, hb, -⟩ := hO' trivial
    have hmn := termIn_mono (hO' trivial)
    dsimp only at hmn
    have hq : M.getMem (o + 8#64) = q := hv.ptr_eq
    have hcl' : cap < 2 ^ 63 := hv.cap_lt
    have hll : mo.length ≤ cap := hv.len_le
    have e128 := CloneFormsT.es (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
    refine Runtime.CloneUsizeF.src_intro ?_ ?_ ?_
    · show WordsAt M (M.getMem (o + 8#64)) _
      rw [hq]; exact hv.elems
    · show (M.getMem (o + 16#64)).toNat = _
      have := hv.len_eq; unfold vecLen at this; dsimp only at this
      rw [this, List.length_map, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · show _ ∨ (M.getMem (o + 8#64)).toNat + _ ≤ (top + 18446744073709551488#64).toNat ∨ _
      rw [List.length_map, e128]
      rcases hmn.2 with h | h
      · exact .inl h
      · right; left; omega
  · -- `clone`'s heap
    show (env.next M).toNat + ((M.getMem (o + 16#64)).toNat * 8 + 7) ≤ _
    omega
  · exact wa0
  all_goals
    obtain ⟨hm2, n2, hkf2, hF2, g0, g8, g16, hC2⟩ := after_cm hstk (hA' trivial) (hM' trivial) (hkf' trivial)
      (hF' trivial) hret1_14 (fun b hb => hb) hret1_15 hret1_26
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩ hret2_14 hret2_15 hret2_19
    have hRV2 := hF2.1.2.1
    have hl2 := hF2.1.2.2
    rw [vecLen_eq, vecCap_eq, g16, hn, g0] at hl2
  · -- room: no growth
    have hne : n.toNat ≠ (M.getMem (regs .x10)).toNat := fun h => hc (BitVec.eq_of_toNat_eq (by rw [h, g0]))
    obtain ⟨-, -, -, hx2, -, hown, -⟩ := hA' trivial
    rw [hx2] at hown
    have hd := Runtime.CloneUsizeF.dst_elim hret1_24
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hd
    have hk1 : ∀ x : Word, (x.toNat < (env.next M).toNat ∨ (top + 18446744073709551472#64).toNat ≤ x.toNat) →
        ¬ InRange (top + 18446744073709551488#64) 24 x → m1.getMem x = M.getMem x := fun x h1 h2 => by
      refine keep1_2 x h1 ?_
      simpa [SretVecOut, Tactic.rf, Lprog.updReg_apply] using h2
    obtain ⟨hcv2, hsv2, hprod, hwt2, hlo2⟩ := after_cm_vals hstk hnm hown.1 (vecT_lt (hF' trivial).1)
      (hSV' trivial) hloN (hO' trivial) hbd (hwt' trivial) hk1 hret1_14.1
      hret1_14.2.1 hret1_22 hret1_23 hd keep2_2 hret2_14.1
    exact h208 _ _ n w rfl rfl rfl rfl rfl rfl rfl rfl rfl hw hm2 hkf2 hF2 (g16.trans hn) (by rw [g0]; omega) hC2
      hsv2 hlo2 hcv2 (by simp only [Tactic.rf]; rw [hprod]) (by simp only [Tactic.rf]; rw [hprod]) hal
      (hacc' trivial) hwt2 (by
        have h1 : (env.next m1).toNat ≤ (env.next M).toNat + ((M.getMem (o + 16#64)).toNat * 8 + 7) := hret1_25
        omega)
  · obtain ⟨-, -, -, hx2, -, hown, -⟩ := hA' trivial
    rw [hx2] at hown
    have e144 := CloneFormsT.es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
    simp only [Layouts.RawVecInner.byteSize]
    rcases hown.1 with h | h <;> omega
  · exact hRV2.2.2.1.live
  · exact hRV2.2.2.2
  · exact hRV2.1
  · exact hRV2.2.2.1
  · exact hRV2.2.2.2
  · -- `grow_one`'s size: the buffer full, its capacity the terms
    show (3 * (m2.getMem (rvCapAt (regs .x10))).toNat + 9) * 40 < 2 ^ 63
    rw [rvCapAt_eq, ← hc]; omega
  · -- `grow_one`'s heap
    show (env.next m2).toNat + ((3 * (m2.getMem (rvCapAt (regs .x10))).toNat + 9) * 40 + 7) ≤ _
    have h1 : (env.next m1).toNat ≤ (env.next M).toNat + ((M.getMem (o + 16#64)).toNat * 8 + 7) := hret1_25
    rw [rvCapAt_eq, ← hc]; omega
  · -- full: after `grow_one`
    have h3 : (env.next m3).toNat ≤
        (env.next m2).toNat + ((3 * (m2.getMem (rvCapAt (regs .x10))).toNat + 9) * 40 + 7) := hret3_24
    rw [rvCapAt_eq] at hret3_16 hret3_17 hret3_18 h3
    obtain ⟨hm3, hkf3, hF3, g16', hlt3, hC3⟩ := after_grow hstk (hA' trivial) hm2 hF2 (g16.trans hn)
      hc hC2 hret3_14 (fun b hb => by
        rcases hb with h | h
        · exact .inl (by rw [h, rvCapAt_eq]; rfl)
        · exact .inr h) hret3_15 hret3_25 hret3_16 hret3_17 hret3_18
      ⟨hret3_19, hret3_20, hret3_21, hret3_22⟩
    obtain ⟨-, -, -, hx2, -, hown, -⟩ := hA' trivial
    rw [hx2] at hown
    have hd := Runtime.CloneUsizeF.dst_elim hret1_24
    simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hd
    have hk1 : ∀ x : Word, (x.toNat < (env.next M).toNat ∨ (top + 18446744073709551472#64).toNat ≤ x.toNat) →
        ¬ InRange (top + 18446744073709551488#64) 24 x → m1.getMem x = M.getMem x := fun x h1 h2 => by
      refine keep1_2 x h1 ?_
      simpa [SretVecOut, Tactic.rf, Lprog.updReg_apply] using h2
    obtain ⟨hcv2, hsv2, hprod, hwt2, hlo2⟩ := after_cm_vals hstk hnm hown.1 (vecT_lt (hF' trivial).1)
      (hSV' trivial) hloN (hO' trivial) hbd (hwt' trivial) hk1 hret1_14.1
      hret1_14.2.1 hret1_22 hret1_23 hd keep2_2 hret2_14.1
    have hfoot : (m2.getMem (regs .x10)).toNat = 0 ∨ (m2.getMem (regs .x10 + 8#64)).toNat % 8 = 0 := by
      rcases buf_foot hF2.1 with h | ⟨-, -, h⟩
      · exact .inl h
      · exact .inr h
    obtain ⟨hsv3, hcv3, hwt3, hlo3⟩ := grow_vals hstk hm2.2.1.2.1 hm2.2.1.1 hown.1 (vecT_lt (hF' trivial).1)
      hsv2 hlo2 hcv2 hwt2 (by rw [hal, hc]) hret3_14 (fun b hb => by
        rcases hb with h | h
        · exact .inl (by rw [h, rvCapAt_eq]; rfl)
        · exact .inr h) hret3_16 hret3_17 hret3_18 ⟨hret3_19, hret3_20, hret3_21, hret3_22⟩ hfoot
    exact h208 _ _ n w rfl rfl rfl rfl rfl rfl rfl rfl rfl hw hm3 hkf3 hF3 g16' hlt3 hC3
      hsv3 hlo3 hcv3 (by simp only [Tactic.rf]; rw [hprod]) (by simp only [Tactic.rf]; rw [hprod]) hal
      (hacc' trivial) hwt3 (by
        have h1 : (env.next m1).toNat ≤ (env.next M).toNat + ((M.getMem (o + 16#64)).toNat * 8 + 7) := hret1_25
        rw [← hc] at h3; omega)

end Rv64mc.Proof.Layout.AddScaledInsB
