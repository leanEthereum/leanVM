/-
  Rv64mc.Proof.WalkT.S8

  `walk`'s part `S8` (`s8`, template labels 661 to 664): from `I661`, `extend_desugared` (64) of the stack claims
  (`sp + 0x458`) by the column claims' iterator (`sp + 0x2c0`), to `I665`. The call goes through `sealed`, which
  restates `ExtendDesugaredWT.specW` at this one site: its precondition `PreW` from `I661` (`preW_at`), its
  postcondition reduced to what `I665` needs (`CallPost`), and its `Out` shrunk to the stack claims' header (`Hdr`):
  the vector's buffer at the call has capacity and length `1`, so `Ex` keeps every word of it. `I665`'s `K`, `LayS`
  and `W3` are then `G.keep` from the state at `I661`, which is also `I665`'s `M0`.

  ## Main definitions

  * `CallPre`, `CallPost`

  ## Main results

  * `scl_of`, `preW_at`, `elems_at`, `sealed`, `s8`
-/

import Rv64mc.Proof.WalkT.KeepG
import Rv64mc.Proof.Runtime.ExtendDesugaredWT
import Rv64mc.Proof.WalkT.Exit

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt vecT_buf)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Runtime.ExtendDesugaredWT (PreW Elems specW add0)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- `extend_desugared`'s arguments at the one call, sealed so that the executor leaves it as one goal: the stack
    pointer, the stack claims at `sp + 0x458`, the iterator at `sp + 0x2c0`, the memory `M1`. -/
@[irreducible] def CallPre (top : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551464#64 ∧ r .x11 = top + 18446744073709551056#64 ∧ M' = M1

/-- What `I665` needs of `extend_desugared`'s return from `M1`: the stack claims `VecT`, their buffer allocated since
    `M1` when it has room, each claim's weight `WeightT`. -/
@[irreducible] def CallPost (env : Env) (top : Word) (M1 : MachineState) (_regs : Reg → Word) (_m : MachineState)
    (_r' : Reg → Word) (M' : MachineState) : Prop :=
  VecT env M' (top + 18446744073709551464#64) 80 ∧
    ((vecLen M' (top + 18446744073709551464#64)).toNat < (vecCap M' (top + 18446744073709551464#64)).toNat →
      (env.next M1).toNat ≤ (vecPtr M' (top + 18446744073709551464#64)).toNat) ∧
    Elems env M' (sp top) (top + 18446744073709551464#64)

/-- **`Scl` of a vector** whose elements are weights. -/
theorem scl_of {M : MachineState} {s a : Word} (hV : VecT env M a 80) (hE : Elems env M s a) :
    Scl env M s (vecCap M a) (vecPtr M a) (vecLen M a) := by
  obtain ⟨-, ⟨-, -, hb, hc⟩, hl⟩ := hV
  rw [Runtime.GrowOne.rvCapAt_eq, ← Runtime.VecHdrT.vecCap_eq] at hb hc
  exact ⟨hb, hl, hc, hE⟩

/-- A frame word `top + c`, `c = 2^64 - k`, as a number. -/
theorem fw {top : Word} {c : Word} {k : Nat} (hk : k ≤ top.toNat) (hc : c.toNat = 2 ^ 64 - k) :
    (top + c).toNat = top.toNat - k := by
  rw [BitVec.toNat_add, hc]; have := top.isLt; omega

/-- The stack claims' buffer at `I661`: one element, below `NEXT`. -/
theorem one_lt {M : MachineState} {a : Word} (hV : VecT env M a 80) (hcap : vecCap M a = 1#64) :
    (vecPtr M a).toNat + 80 ≤ (env.next M).toNat := by
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hV
  rw [Runtime.GrowOne.rvCapAt_eq, ← Runtime.VecHdrT.vecCap_eq, hcap] at hb
  rcases hb with h | ⟨-, h, -⟩
  · simp at h
  · unfold Env.Live at h
    rw [Runtime.GrowOne.rvPtrAt_eq] at h
    simpa [Runtime.VecHdrT.vecPtr_eq] using h

/-- **`PreW` at the call** from `I661`'s memory: the stack claims, the iterator's words, the claims' points, the
    `Layout`'s placements. -/
theorem preW_at {ret top : Word} {regs R r : Reg → Word} {m M : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hI : I661 env ret top regs m R M) (e2 : r .x2 = sp top) (e10 : r .x10 = top + 18446744073709551464#64)
    (e11 : r .x11 = top + 18446744073709551056#64) : PreW env r M := by
  have hlay := env.layout
  obtain ⟨⟨-, -, hB, -⟩, ⟨⟨lm, hLay⟩, -⟩, -, ⟨hV, hcap, -, -⟩, c, q, n, ⟨hCb, hnc, -, hCv⟩, hq0, hq1, hq2, hAw⟩ := hI
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have esp : (sp top).toNat = top.toNat - 1264 := fw (by omega) rfl
  have e458 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := fw (by omega) rfl
  have e2c0 : (top + 18446744073709551056#64).toNat = top.toNat - 560 := fw (by omega) rfl
  have e200 : (top + 18446744073709550864#64).toNat = top.toNat - 752 := fw (by omega) rfl
  have a8 : top + 18446744073709551056#64 + 8#64 = top + 18446744073709551064#64 := by
    rw [BitVec.add_assoc]; rfl
  have a16 : top + 18446744073709551056#64 + 16#64 = top + 18446744073709551072#64 := by
    rw [BitVec.add_assoc]; rfl
  have hqn : n.toNat = 0 ∨ (0x10000000 ≤ q.toNat ∧ q.toNat + 48 * n.toNat ≤ (env.next M).toNat ∧
      q.toNat % 8 = 0) := by
    rcases hCb with h | ⟨h1, h2, h3⟩
    · exact .inl (by omega)
    · unfold Env.Live at h2; exact .inr ⟨h1, by omega, h3⟩
  have hqe : (q + BitVec.ofNat 64 (48 * n.toNat)).toNat = q.toNat + 48 * n.toNat := by
    rcases hqn with h | ⟨-, h, -⟩
    · rw [h]; simp
    · exact toNat_add_ofNat (by omega)
  have hpb := one_lt hV hcap
  have hpl := hLay.2.2.2.2.1
  have hplb := (vecT_buf hpl).1
  unfold PreW
  rw [e2, e10, e11, a8, a16, hq0, hq1, hq2]
  refine ⟨hV, by rw [esp, e458]; omega, .inr ⟨by rw [e2c0]; omega, by rw [e2c0]; omega⟩, by rw [e2c0]; omega,
    ⟨.inr (by rw [esp, e2c0]; omega), by rw [e2c0]; omega⟩, by rw [hqe]; omega, by rw [hqe]; omega, ?_, ?_,
    .inr ⟨by rw [e200]; omega, by rw [e200]; omega⟩, by rw [e200]; omega,
    ⟨.inr (by rw [esp, e200]; omega), by rw [e200]; omega⟩,
    ⟨.inl (by rw [e200, e458]; omega),
      .inr (by rw [e200, hcap]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)⟩, ?_⟩
  · rcases hqn with h | ⟨h1, h2, h3⟩
    · left; rw [h]; simp
    · right
      rw [hqe, Nat.add_sub_cancel_left]
      exact ⟨.inl ⟨h1, by omega⟩, h3, ⟨.inl (by omega), by omega⟩, hAw⟩
  · intro j hj
    rw [hqe, Nat.add_sub_cancel_left] at hj
    have hv := hCv j (by omega)
    have hb := (vecT_buf hv).1
    exact OwnSlice.of_bufT hb (Nat.le_refl _) hnx
  · have e112 : top + 18446744073709550864#64 + 112#64 = top + 18446744073709550864#64 + 96#64 + 16#64 := by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have e104 : top + 18446744073709550864#64 + 104#64 = top + 18446744073709550864#64 + 96#64 + 8#64 := by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [e112, e104]
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq] at hplb
    rcases hplb with h | ⟨h1, h2, h3⟩
    · exact .inl h
    · unfold Env.Live at h2
      exact .inr ⟨.inl ⟨h1, by omega⟩, h3, ⟨.inl (by omega), by omega⟩⟩

/-- `I661`'s one claim: every element of the stack claims a weight. -/
theorem elems_at {ret top : Word} {regs R : Reg → Word} {m M : MachineState} (hI : I661 env ret top regs m R M) :
    Elems env M (sp top) (top + 18446744073709551464#64) := by
  obtain ⟨-, -, -, ⟨-, -, hlen, hwt⟩, -⟩ := hI
  intro j hj
  rw [hlen] at hj
  have : j = 0 := by simp at hj; omega
  subst this
  rw [Nat.mul_zero, add0]
  exact hwt

/-- **`extend_desugared`'s contract at the one call**, from `I661`'s memory `M1`: `CallPre` to `CallPost`, writing
    only the stack claims' header. -/
theorem sealed {p : Lprog (Op Reg) Reg} {j needE : Nat} {ret top : Word} {regs R : Reg → Word} {m M1 : MachineState}
    (hext : specW env p j needE) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hI : I661 env ret top regs m R M1) :
    HoldsT env p j needE (CallPre top M1) (CallPost env top M1) (fun _ _ b => Hdr top b) (Stop := AbortStop) := by
  refine Isa.TContract.mono hext (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hp hq => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold CallPre at hcp
    obtain ⟨e2, e10, e11, eM⟩ := hcp
    subst eM
    exact preW_at hlim htop hal hI e2 e10 e11
  · obtain ⟨⟨⟨-, he2⟩, -, -, -, hcp, -⟩, -⟩ := hp
    unfold CallPre at hcp
    obtain ⟨e2, e10, -, eM⟩ := hcp
    subst M'
    obtain ⟨⟨hab, hfr, hst, ⟨hV', hbuf⟩, hl, hk, hel⟩, hc⟩ := hq
    have hE0 := elems_at hI
    obtain ⟨-, -, -, ⟨hV, hcap, hlen, -⟩, -⟩ := hI
    have hpb := one_lt hV hcap
    rw [e2, e10] at hel
    rw [e10] at hl hk hV' hbuf
    rw [hlen] at hl hk
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.mul_one] at hl hk
    have et : top' = sp top := he2.symm.trans e2
    subst et
    refine ⟨⟨hab, ⟨hfr.1, hfr.2.1, fun a ha => ?_⟩, hst, ?_⟩, hc⟩
    · by_cases hin : (vecPtr M1 (top + 18446744073709551464#64)).toNat ≤ a.toNat ∧
          a.toNat < (vecPtr M1 (top + 18446744073709551464#64)).toNat + 80
      · exact hk a hin.1 hin.2
      · refine hfr.2.2 a fun hw => ha ?_
        rcases hw with hw | hw | hw | hw
        · exact .inl hw
        · exact .inr (.inl hw)
        · exact .inr (.inr (.inl hw))
        · unfold Runtime.ExtendDesugaredT.Out at hw
          rw [e10] at hw
          rcases hw with hw | hw
          · exact .inr (.inr (.inr hw))
          · rw [hcap] at hw; unfold InRange at hw; simp at hw; omega
    · unfold CallPost
      refine ⟨hV', fun hlt => ?_, hel hE0⟩
      rcases hbuf with ⟨-, hc'⟩ | h
      · have hl' := hl
        rw [Runtime.VecHdrT.vecLen_eq] at hl'
        rw [hc', hcap] at hlt; simp at hlt; omega
      · exact h

/-- **`S8`**: `extend_desugared` of the stack claims, to `I665` with `M0` the state at `I661`. -/
theorem s8 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE : Nat} (hnE : 1264 + needE ≤ need)
    (hext : specW env p L.extendDesugaredFilterMapH564fde45.idx needE) : S8 env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g665 : Goes env p i Q ret top rest regs m 1330 I665 := houts (1330, I665) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hs := sealed hext hlim htop hal hI
  have hG : G env ret top regs m M := ⟨hI.1.2.2.1, hI.1.2.2.2, hI.2.1, hI.2.2.1⟩
  obtain ⟨⟨hR, h8, hB, -⟩, -⟩ := hI
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  replace hG := fun (_ : True) => hG
  replace hC := fun (_ : True) => hC
  clear hR houts hB
  rv_introT hR'
  rv_symT hp stop [1330] with [hL, hlim] using [hs]
  · unfold CallPre; exact ⟨rfl, rfl, rfl, rfl⟩
  · have hG1 := G.keep hlim (hC trivial) (hG trivial) hret1_14 hret1_17 hret1_15
    unfold CallPost at hret1_16
    obtain ⟨hV', hfr', hel⟩ := hret1_16
    obtain ⟨hB1, hP1, hL1, hW31⟩ := hG1
    exact g665 _ _ ⟨⟨rfl, h8, hB1, hP1⟩, hL1, hW31, hV', scl_of hV' hel, M, hG trivial, hret1_14, hfr'⟩

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.s8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.s8
