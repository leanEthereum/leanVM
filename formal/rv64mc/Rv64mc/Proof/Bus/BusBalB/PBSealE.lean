/-
  Rv64mc.Proof.Bus.BusBalB.PBSealE

  `Bytecode::evaluate` (instruction 352) sealed at its call with no abort: `BusBalT.ev_sealed`'s pre- and
  postcondition, the point of at most `34` elements and the room for `kEv` (both `eq_kernel`s' charges there), the
  blocks' positions `PosW` at the call (`posW_at`). `CtxB.pos` states them at the entry's stack top, where the
  positions' buffers could lie among what the function writes; but every buffer the positions are read from is a
  vector's (`LayoutT`'s `BlocksT`), allocated below the entry's `NEXT`, so the words are kept (`keep_low`) and the
  ownership carries to the call's lower stack top.

  ## Main definitions

  * `EvW`, `kEv`, `EvPreB`, `EvPostB`

  ## Main results

  * `evBudget_le`, `posW_at`, `evB_sealed`
-/

import Rv64mc.Proof.Bus.BusBalB.PBSeal
import Rv64mc.Proof.Bytecode.EvaluateB

namespace Rv64mc.Proof.Bus.BusBalB.PB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.BusBalT

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- `Bytecode::evaluate` with no abort (`BoolB1d2.bytecodeEvaluateW`). -/
abbrev EvW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Bytecode.EvaluateB.PreB env)
    (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + Bytecode.EvaluateB.evBudget regs m)
    (Spec.Whir.SretOut 24)

/-- `Bytecode::evaluate`'s charge: both `eq_kernel`s at a point of `34` elements. -/
def kEv : Nat := 71227008

/-- **`Bytecode::evaluate`'s charge** at a point of at most `34` elements. -/
theorem evBudget_le {r : Reg → Word} {M : MachineState} (h : (r .x13).toNat ≤ 34) :
    Bytecode.EvaluateB.evBudget r M ≤ kEv := by
  unfold Bytecode.EvaluateB.evBudget Field.ScaledNewB.scaledBudget kEv
  generalize (r .x13).toNat = k at h ⊢
  rcases Nat.le_total k 14 with hk | hk
  · rw [Nat.min_eq_left hk, Nat.sub_self]
    have : 2 ^ k ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hk
    simp only [pow_zero]
    omega
  · rw [Nat.min_eq_right hk]
    have : 2 ^ (k - 14) ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [show (2 : Nat) ^ 14 = 16384 from rfl] at *
    rw [show (2 : Nat) ^ 20 = 1048576 from rfl] at this
    omega

/-- **The bytecode's blocks' positions at a later memory** `BaseM` reaches, for a stack top no higher: their words
    lie in vectors' buffers below the entry's `NEXT`. -/
theorem posW_at (hC : Ctx env top regs m) (hCB : CtxB env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) {M : MachineState} (hB : BaseM env ret top regs m M)
    {top' : Word} (ht : top'.toNat ≤ top.toNat) :
    Field.ESumBlocksB.PosW env M top' (vecPtr m (bcA regs m)) 0 (vecLen m (bcA regs m)).toNat
      (min (m.getMem (bcA regs m + 24#64)).toNat (2 ^ 14)) := by
  have hn0 := hB.1.1.1
  have hnM := hB.1.1.2.1
  have hnl := (env.next m).isLt
  have hk : ∀ b : Word, b.toNat < (env.next m).toNat → M.getMem b = m.getMem b := fun b hb =>
    keep_low hC (by omega) hB hb
  obtain ⟨-, -, -, vb, bb⟩ := hC.lay.2.2.2.2.2.2.2
  have hpos := hCB.pos
  simp only [bcA] at hpos ⊢
  intro j hij hjn
  obtain ⟨hp, ho⟩ := hpos j hij hjn
  have hbuf : (vecPtr m (m.getMem (regs .x11 + 144#64))).toNat +
      24 * (vecLen m (m.getMem (regs .x11 + 144#64))).toNat ≤ (env.next m).toNat := by
    rcases (Layout.FormReprT.vecT_buf vb).1 with h0 | ⟨-, h2, -⟩
    · omega
    · unfold Env.Live at h2; omega
  have e : ∀ c : Nat, c < 24 →
      (vecPtr m (m.getMem (regs .x11 + 144#64)) + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 c).toNat =
        (vecPtr m (m.getMem (regs .x11 + 144#64))).toNat + 24 * j + c := fun c hc => by
    rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have k8 := hk (vecPtr m (m.getMem (regs .x11 + 144#64)) + BitVec.ofNat 64 (24 * j) + 8#64)
    (by have := e 8 (by omega); omega)
  have k16 := hk (vecPtr m (m.getMem (regs .x11 + 144#64)) + BitVec.ofNat 64 (24 * j) + 16#64)
    (by have := e 16 (by omega); omega)
  rw [k8, k16]
  obtain ⟨hmv, hmt⟩ := bb j hjn
  rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq] at hmt
  have hqb : (m.getMem (vecPtr m (m.getMem (regs .x11 + 144#64)) + BitVec.ofNat 64 (24 * j) + 16#64)).toNat = 0 ∨
      (m.getMem (vecPtr m (m.getMem (regs .x11 + 144#64)) + BitVec.ofNat 64 (24 * j) + 8#64)).toNat +
        32 * (m.getMem (vecPtr m (m.getMem (regs .x11 + 144#64)) + BitVec.ofNat 64 (24 * j) + 16#64)).toNat ≤
            (env.next m).toNat := by
    have hb := (Layout.FormReprT.vecT_buf hmv).1
    rw [Runtime.VecHdrT.vecLen_eq (a := vecPtr m (m.getMem (regs .x11 + 144#64)) + BitVec.ofNat 64 (24 * j)),
      Runtime.VecHdrT.vecPtr_eq (a := vecPtr m (m.getMem (regs .x11 + 144#64)) + BitVec.ofNat 64 (24 * j))] at hb
    rcases hb with h0 | ⟨-, h2, -⟩
    · exact .inl h0
    · unfold Env.Live at h2; exact .inr (by omega)
  generalize m.getMem (vecPtr m (m.getMem (regs .x11 + 144#64)) + BitVec.ofNat 64 (24 * j) + 8#64) = q at *
  generalize m.getMem (vecPtr m (m.getMem (regs .x11 + 144#64)) + BitVec.ofNat 64 (24 * j) + 16#64) = l at *
  have ee : ∀ e c : Nat, e < l.toNat → c < 32 →
      (q + BitVec.ofNat 64 (32 * e) + BitVec.ofNat 64 c).toNat = q.toNat + 32 * e + c := fun e c he hc => by
    rcases hqb with h0 | h0
    · omega
    rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have w16 : ∀ e, e < l.toNat →
      M.getMem (q + BitVec.ofNat 64 (32 * e) + 16#64) = m.getMem (q + BitVec.ofNat 64 (32 * e) + 16#64) :=
    fun e he => hk _ (by have := ee e 16 he (by omega); rcases hqb with h0 | h0 <;> omega)
  have w24 : ∀ e, e < l.toNat →
      M.getMem (q + BitVec.ofNat 64 (32 * e) + 24#64) = m.getMem (q + BitVec.ofNat 64 (32 * e) + 24#64) :=
    fun e he => hk _ (by have := ee e 24 he (by omega); rcases hqb with h0 | h0 <;> omega)
  refine ⟨fun e he t ht' => ?_, fun e he => ?_⟩
  · rw [w24 e he] at ht'
    rw [w16 e he]
    obtain ⟨hbf, -, hlc, -⟩ := hmt e he
    have hlt := (ho e he).2
    have ea : (m.getMem (q + BitVec.ofNat 64 (32 * e) + 16#64) + BitVec.ofNat 64 (2 * t)).toNat =
        (m.getMem (q + BitVec.ofNat 64 (32 * e) + 16#64)).toNat + 2 * t := toNat_add_ofNat (by omega)
    have hal8 := toNat_alignToDword (m.getMem (q + BitVec.ofNat 64 (32 * e) + 16#64) + BitVec.ofNat 64 (2 * t))
    rw [ea] at hal8
    rcases hbf with h0 | ⟨-, h2, -⟩
    · omega
    unfold Env.Live at h2
    rw [MachineState.getHalfword, hk _ (by omega), ← MachineState.getHalfword]
    exact hp e he t ht'
  · rw [w16 e he, w24 e he]
    have h := ho e he
    exact ⟨h.1.imp (fun h' => by omega) (fun h' => by omega), h.2⟩

/-- `Bytecode::evaluate`'s arguments with no abort, sealed: `EvPre`, the point of at most `34` elements, the room
    for `kEv`. -/
@[irreducible] def EvPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  EvPre env ret top regs m r M' ∧ (r .x13).toNat ≤ 34 ∧ (env.next M').toNat + kEv ≤ env.heapEnd.toNat

/-- After `Bytecode::evaluate` with no abort, sealed: `EvPost`, the sponge's tag word kept, `NEXT` within `kEv`. -/
@[irreducible] def EvPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  EvPost env ret top regs m r M' r' m' ∧ m'.getMem (regs .x12) = M'.getMem (regs .x12) ∧
    (env.next m').toNat ≤ (env.next M').toNat + kEv

/-- **`Bytecode::evaluate`'s no-abort contract at its call**, from `EvPreB` to `EvPostB`. -/
theorem evB_sealed {p : Lprog (Op Reg) Reg} {j needE : Nat} (hev : EvW env p j needE) (hC : Ctx env top regs m)
    (hCB : CtxB env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needE (EvPreB env ret top regs m) (EvPostB env ret top regs m) (Spec.Whir.SretOut 24) := by
  have hO := hC.tO
  have hbc := hCB.bc
  refine Isa.TContract.mono hev (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold EvPreB at hcp
    obtain ⟨hcp, h13, hfit⟩ := hcp
    unfold EvPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, e11, hs, hB⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have hnx := hB.1.1.2.1
    have hn0 := hB.1.1.1
    have hnm : (env.next m).toNat ≤ env.heapEnd.toNat := by omega
    obtain ⟨wb, ab, ob, vb, bb⟩ := hC.lay.2.2.2.2.2.2.2
    have hk : ∀ x : Word, (m.getMem (regs .x11 + 144#64)).toNat ≤ x.toNat →
        x.toNat < (m.getMem (regs .x11 + 144#64)).toNat + 32 → M'.getMem x = m.getMem x := fun x h1 h2 =>
      keep_bc hC hbc (by omega) hB h1 h2
    have vb' := Layout.FormReprT.vecT_keep vb hn0 fun x h1 h2 => hk x h1 (by omega)
    have hlt := Layout.FormReprT.vecT_lt vb
    have eP : vecPtr M' (m.getMem (regs .x11 + 144#64)) = vecPtr m (m.getMem (regs .x11 + 144#64)) := by
      rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
      exact hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
    have eL : vecLen M' (m.getMem (regs .x11 + 144#64)) = vecLen m (m.getMem (regs .x11 + 144#64)) := by
      rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
      exact hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
    have e24 : M'.getMem (m.getMem (regs .x11 + 144#64) + 24#64) = m.getMem (m.getMem (regs .x11 + 144#64) + 24#64) :=
      hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
    have hT : Bytecode.EvaluateT.PreT env r M' := by
      unfold Bytecode.EvaluateT.PreT
      rw [e2, e11, eP, eL]
      refine ⟨hwS, al, hoS, wb, ab, ⟨ob.1.imp (fun h => by omega) (fun h => by omega), ob.2⟩, vb', ?_,
        ekSlice_of hs hnx⟩
      rcases Nat.eq_zero_or_pos (vecLen m (m.getMem (regs .x11 + 144#64))).toNat with h0 | h0
      · rw [h0]; exact Bytecode.EvaluateT.blocksW_zero
      · have hbf := Layout.FormReprT.vecT_buf vb
        rcases hbf.1 with hz | ⟨-, hL, -⟩
        · omega
        · unfold Env.Live at hL
          refine Bytecode.EvaluateT.blocksW_keep (top := 0xc0000000#64)
            (Bytecode.BlocksReprT.blocksW_of bb hnm) ⟨.inl (by omega), by omega⟩ (fun x hx => ?_) hn0
            (by simp only [BitVec.toNat_ofNat]; omega)
          rcases hx with hx | hx
          · exact keep_low hC (by omega) hB (by omega)
          · exact keep_high (by omega) hB (by simp only [BitVec.toNat_ofNat] at hx; omega) fun ho => by
              have := out_ge hC (by omega) ho; simp only [BitVec.toNat_ofNat] at hx; omega
    refine ⟨hT, ?_, by unfold Fits; have := evBudget_le (M := M') h13; omega, slOk_placed hs⟩
    rw [e11, eP, eL, e24, e2]
    exact posW_at hC hCB hlim hB (by omega)
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold EvPreB at hcp
    obtain ⟨hcp, h13, -⟩ := hcp
    unfold EvPre at hcp
    obtain ⟨e2, hS, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold EvPostB EvPost
    refine ⟨slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => h, tag_of hC hlim hf ?_,
      by have := evBudget_le (M := M') h13; omega⟩
    unfold Spec.Whir.SretOut; exact slot_ne hC hS

end Rv64mc.Proof.Bus.BusBalB.PB
