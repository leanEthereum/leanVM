/-
  Rv64mc.Proof.Bus.BusBalW.Block.P9

  What chaining one block's parts with values needs. The memory: a call writing nothing of the caller's (`KC`) and
  `Low` since the block's start as `KO` (`kc_low`, `ko_of_low`, `ko_of_kc`), and from `KO` and `BKeep` since the
  block's start the facts `BLInvH` carries at the current memory (`vlowp_ko`, `evec_ko`, `bkeep_of`). The values:
  side `k`'s block `j` (`blk_model`), its owner's table (`tab_model`), the coordinates' bound (`mono_model`), the
  side's weights' count and `beta` (`sval_k`), the point's length (`ptl_k`), an `E` of a buffer (`elist_get`).

  ## Main results

  * `kc_low`, `ko_of_low`, `ko_of_kc`, `bkeep_of`, `vlowp_ko`, `evec_ko`, `dmem_pieces`
  * `blocks_eq`, `blk_model`, `tab_model`, `mono_model`, `sval_k`, `ptl_k`, `elist_get`
-/

import Rv64mc.Proof.Bus.BusBalW.Block.P8
import Rv64mc.Proof.Bus.BusBalB.PCLay

namespace Rv64mc.Proof.Bus.BusBalW.Block

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Runtime.VecHdrT (vecPtr_eq vecLen_eq vecCap_eq)
open LeanVM.Parameters (E)
open LeanVM.Protocol.Verifier (Form BusBlock)
open Rv64mc.Spec.Bus (EVecAt)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`KC` gives `Low`** at `NEXT` before. -/
theorem kc_low {M X : MachineState} (h : KC env top M X) : Low env (env.next M).toNat top M X := by
  intro c hc
  rcases hc with hc | hc | hc | hc | ⟨h1, h2, h3⟩
  · exact h.2.1 c (.inl hc)
  · exact h.2.1 c (.inr hc.1)
  · exact h.2.1 c (.inr (by omega))
  · exact h.2.1 c (.inr (by omega))
  · exact h.2.2 c h1 h2 h3

/-- **`Low` at `NEXT` before is `KO`**, the forms' pieces `FSep` before. -/
theorem ko_of_low {W : Word} {M X : MachineState} (hL : Low env (env.next M).toNat top M X)
    (hN : (env.next M).toNat ≤ (env.next X).toNat)
    (hF : FSep env W M (vecPtr M (FH top)) (vecLen M (FH top)).toNat)
    (hBF : BusFormsT env M (vecPtr M (FH top)) (vecLen M (FH top)).toNat) (hlim : 1152 ≤ top.toNat) :
    KO env top M X := by
  have htop := top.isLt
  have eP : vecPtr X (FH top) = vecPtr M (FH top) := by
    rw [vecPtr_eq, vecPtr_eq]
    exact hL _ (.inr (.inr (.inl ⟨by simp only [FH]; tn, by simp only [FH]; tn⟩)))
  have eL : vecLen X (FH top) = vecLen M (FH top) := by
    rw [vecLen_eq, vecLen_eq]
    exact hL _ (.inr (.inr (.inl ⟨by simp only [FH]; tn, by simp only [FH]; tn⟩)))
  have hiff := (fsep_congr hF hBF hN fun c hc => hL c (.inl (hF.1 c hc).2)).2.2
  refine ⟨hN, fun c hc _ => hL c (.inl hc), fun c hc => ?_, fun b hb => .inl ?_,
    fun c h1 h2 h3 => hL c (.inr (.inr (.inr (.inr ⟨h1, h2, h3⟩))))⟩
  · rcases hc with hc | hc
    · exact hL c (.inr (.inr (.inl ⟨hc.1, by omega⟩)))
    · exact hL c (.inr (.inr (.inr (.inl hc))))
  · rw [eP, eL] at hb
    exact (hiff b).1 hb

/-- **`KC` is `KO`**, the forms' pieces `FSep` before. -/
theorem ko_of_kc {W : Word} {M X : MachineState} (h : KC env top M X)
    (hF : FSep env W M (vecPtr M (FH top)) (vecLen M (FH top)).toNat)
    (hBF : BusFormsT env M (vecPtr M (FH top)) (vecLen M (FH top)).toNat) (hlim : 1152 ≤ top.toNat) :
    KO env top M X :=
  ko_of_low (kc_low h) h.1 hF hBF hlim

/-- **`BKeep` between two memories** each kept from `M1`. -/
theorem bkeep_of {M1 M X : MachineState} (h1 : BKeep top M1 M) (h2 : BKeep top M1 X) : BKeep top M X :=
  ⟨fun x a b => (h2.1 x a b).trans (h1.1 x a b).symm, fun x a b => (h2.2.1 x a b).trans (h1.2.1 x a b).symm,
    fun x a b => (h2.2.2.1 x a b).trans (h1.2.2.1 x a b).symm,
    fun x a b => (h2.2.2.2 x a b).trans (h1.2.2.2 x a b).symm⟩

/-- **`VLowP` kept by `KO` and `BKeep`.** -/
theorem vlowp_ko {a : Arg} {W : Word} {M X : MachineState} {v : V1} {bcp : List E} {ps : List SideP}
    {tc : Model.TState} (hV : Side.VLowP env a regs top W M v bcp ps tc) (hK : KO env top M X)
    (hB : BKeep top M X) (hlim : 1152 ≤ top.toNat) : Side.VLowP env a regs top W X v bcp ps tc := by
  obtain ⟨hL, hWn, hp, ht⟩ := hV
  have htop := top.isLt
  have ec : vecCap X (top + 18446744073709551104#64) = vecCap M (top + 18446744073709551104#64) := by
    rw [vecCap_eq, vecCap_eq]; exact hK.2.2.1 _ (.inl ⟨by tn, by tn⟩)
  have ep : vecPtr X (top + 18446744073709551104#64) = vecPtr M (top + 18446744073709551104#64) := by
    rw [vecPtr_eq, vecPtr_eq]; exact hK.2.2.1 _ (.inl ⟨by tn, by tn⟩)
  refine ⟨hL.mono hK.1 (fun c hc => hK.2.1 c (by omega) fun h => by have := hp c h; omega) hB
    (fun c hc => hK.2.2.1 c (.inr hc)), by have := hK.1; omega, fun b hb => ?_, by rw [ec, ep]; exact ht⟩
  rcases hK.2.2.2.1 b hb with h | h
  · exact hp b h
  · omega

/-- **The totals kept by `KO`**, their buffer apart from the forms' pieces before (`TotOk`). -/
theorem evec_ko {W' : Word} {k : Nat} {M X : MachineState} {xs : List E}
    (hT : EVecAt env M (top + 18446744073709551104#64) xs)
    (hTO : TotOk env top W' M (vecPtr M (FH top)) (vecLen M (FH top)).toNat k) (hK : KO env top M X)
    (hlim : 1152 ≤ top.toNat) : EVecAt env X (top + 18446744073709551104#64) xs := by
  obtain ⟨ptr, cap, hv, hl⟩ := hT
  have htop := top.isLt
  have ep := hv.ptr_eq
  have ec := hv.cap_eq
  have hle := hv.len_le
  have hcl := hv.cap_lt
  have hq := hv.elems.1
  unfold Env.Live at hl
  simp only [List.length_map, Layouts.E.byteSize] at hl hle hq
  refine ⟨ptr, cap, hv.keep (by simp only [Layouts.Vec.byteSize]; tn) (fun b hb => hK.2.2.1 b (.inl ?_))
    fun he => he.keep fun b hb => ?_, by
      unfold Env.Live; simp only [List.length_map, Layouts.E.byteSize]; have := hK.1; omega⟩
  · unfold InRange at hb; simp only [Layouts.Vec.byteSize] at hb; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hb
    omega
  · simp only [List.length_map, Layouts.E.byteSize] at hb
    unfold InRange at hb
    refine hK.2.1 b (by omega) fun hp => ?_
    rcases hTO.2.2.2 with h0 | ⟨-, h1⟩
    · rw [ec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0; omega
    · refine h1 b ?_ hp
      rw [ec, ep, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      unfold InRange; omega

/-- **`DMem`'s parts the block loop reads**: `BKeep` from the side's start, the forms' pieces, the totals. -/
theorem dmem_pieces {k : Nat} {M1 M : MachineState} {t1 t2 t3 : Word} (h : DMem env ret top regs m k M1 t1 t2 t3 M) :
    BKeep top M1 M ∧ ∃ W' : Word, FSep env W' M (vecPtr M (FH top)) (vecLen M (FH top)).toNat ∧
      BusFormsT env M (vecPtr M (FH top)) (vecLen M (FH top)).toNat ∧
      TotOk env top W' M (vecPtr M (FH top)) (vecLen M (FH top)).toNat k := by
  obtain ⟨-, -, hK, -, -, -, -, M0, -, -, -, -, hF, hBF, hT⟩ := h
  exact ⟨hK, _, hF, hBF, hT⟩

/-! ### The Model's values -/

open Rv64mc.Proof.Bus.BusBalB.PC (sideBl)

/-- **Side `k`'s blocks** are the `Layout`'s. -/
theorem blocks_eq (a : Arg) (x : Fix) {k : Nat} (hk : k < 3) : (x.s a k).blocks = sideBl a.l k := by
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-- **Block `j` of side `k`** at its address (`BB`), from the entry's `Layout` and `LInv k` at the side's start. -/
theorem blk_model {a : Arg} {k j : Nat} {M1 : MachineState} {R1 : Reg → Word} (hk : k < 3)
    (hPre : PreA env a regs m) (hI : LInv env ret top regs m k R1 M1) (hj : j < (sideBl a.l k).length) :
    Spec.Bus.BusBlockAt env m (BB top k M1 j) (sideBl a.l k)[j] := by
  obtain ⟨-, s24, -⟩ := (linv_lframe hI).2.2.2.2.1 k hk
  obtain ⟨-, -, hblk⟩ := Rv64mc.Proof.Bus.BusBalB.PC.blk_at_model hPre.1.1.2.1 hk
  have e24 : RW top k 24 M1 = m.getMem (regs .x11 + BitVec.ofNat 64 (32 + 24 * k)) := s24
  have hb := hblk j hj
  rw [← e24] at hb
  exact hb

/-- **The table `o`** of the entry's `Layout`, `o` below the tables' count. -/
theorem tab_model {a : Arg} {o : Nat} (hPre : PreA env a regs m)
    (ho : o < (m.getMem (regs .x11 + 16#64)).toNat) :
    Spec.Bus.TableAt env m (m.getMem (regs .x11 + 8#64) + BitVec.ofNat 64 (80 * o)) (a.l.tables.getD o default) := by
  obtain ⟨ptr, cap, hv, -⟩ := hPre.1.1.2.1.tables
  simp only [Layouts.Layout.tables, BitVec.add_zero] at hv
  have ep : m.getMem (regs .x11 + 8#64) = ptr := hv.ptr_eq
  have el : m.getMem (regs .x11 + 16#64) = BitVec.ofNat 64 a.l.tables.length := hv.len_eq
  have hle := hv.len_le
  have hcl := hv.cap_lt
  rw [el, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ho
  rw [ep, List.getD_eq_getElem _ _ ho]
  exact hv.elems o ho

/-- **The coordinates' monomial indices below `2^64`**, from `BcBound`. -/
theorem mono_model {a : Arg} (x : Fix) {k : Nat} (hk : k < 3) (hB : BcBound a.l a.bc) {b : BusBlock}
    (hb : b ∈ (x.s a k).blocks) : ∀ f ∈ b.coordinates, MonoOk f := by
  rw [blocks_eq a x hk] at hb
  match k, hk with
  | 0, _ => exact fun f hf => hB.2.1 b hb f hf
  | 1, _ => exact fun f hf => hB.2.2.1 b hb f hf
  | 2, _ => exact fun f hf => hB.2.2.2 b hb f hf

/-- **Side `k`'s weights' count and `beta`** read at the side's start (`SVals`). -/
theorem sval_k {a : Arg} {M1 : MachineState} {x : Fix} {k : Nat} (hk : k < 3)
    (hS : SVals env a top M1 x.v x.bcp (sidePs a.l x.v.weights x.v.beta x.pushF x.pullF)) :
    (RW top k 56 M1).toNat = (x.s a k).weights.length ∧
      Model.ofLimbsW (RW top k 64 M1, RW top k 72 M1) = (x.s a k).beta := by
  have hk' : k < (sidePs a.l x.v.weights x.v.beta x.pushF x.pullF).length := by rw [sidePs_length]; exact hk
  obtain ⟨-, ⟨e56, hE⟩, e64, e72, -⟩ := hS.2.1 k hk'
  have eg : x.s a k = (sidePs a.l x.v.weights x.v.beta x.pushF x.pullF)[k] := List.getD_eq_getElem _ _ hk'
  have hq := hE.1
  simp only [List.length_map, Layouts.E.byteSize] at hq
  rw [eg]
  refine ⟨by rw [e56, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt (by omega)], ?_⟩
  rw [e64, e72]
  exact Model.ofLimbsW_limbs _

/-- **The point's length** at the side's start (`PtV`). -/
theorem ptl_k {a : Arg} {M1 : MachineState} {v : V1} {bcp : List E} {ps : List SideP}
    (hS : SVals env a top M1 v bcp ps) : (M1.getMem (top + 18446744073709550696#64)).toNat = v.point.length := by
  obtain ⟨⟨el, hE⟩, -, -⟩ := hS.1
  have hq := hE.1
  simp only [List.length_map, Layouts.E.byteSize] at hq
  rw [el, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt (by omega)]

/-- **The `E` `j` of a buffer** by its two words. -/
theorem elist_get {M : MachineState} {q : Word} {xs : List E} (h : EListAt M q (xs.map Model.limbs)) {j : Nat}
    (hj : j < xs.length) :
    M.getMem (q + BitVec.ofNat 64 (16 * j)) = (Model.limbs xs[j]).1 ∧
      M.getMem (q + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs xs[j]).2 := by
  have he := h.2 j (by simpa using hj)
  simp only [List.getElem_map, EAt, Layouts.E.byteSize, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero] at he
  exact he

end Rv64mc.Proof.Bus.BusBalW.Block

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Block.evec_ko' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Block.evec_ko
