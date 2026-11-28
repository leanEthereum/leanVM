/-
  Rv64mc.Proof.Bus.BusBalT.Bs2a

  The bytecode's share's second part's first half (instructions 298 to 318) of `verify_bus_balance`: `next_scalar`
  (the share's value, saved at `sp + 0x90`, `sp + 0x98`), the two slices `(point, log_bytecode)` and
  `(challenges, 4)` at `sp + 0x2c8`, and `concat` of them into the bytecode point at `sp + 0x240`; or `next_scalar`'s
  error (`err_ok` at 298). `concat` is called through `cat_sealed`.

  ## Main definitions

  * `CatPre`, `CatPost`, `BS2Inv`

  ## Main results

  * `sliceT_of_slOk`, `heap_keep`, `cat_sealed`, `bs2a_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.Bs1
import Rv64mc.Proof.Runtime.ConcatSliceET

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **A slice with some capacity's `VecOk` is one `concat` takes.** -/
theorem sliceT_of_slOk {q l sp : Word} (h : SlOk env M q l) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hE : env.heapEnd.toNat ≤ 0x78000000) : Runtime.ConcatSliceET.SliceT env M sp q l := by
  obtain ⟨c, hb, hl, -⟩ := h
  have := env.layout
  rcases hb with h0 | ⟨h1, h2, -⟩
  · exact .inl (by omega)
  · unfold Env.Live at h2
    exact .inr ⟨inWindow_iff.2 (.inl ⟨h1, by omega⟩), .inl (by omega), .inl (by omega)⟩

/-- `SlOk` with a shorter length. -/
theorem SlOk.le {q l l' : Word} (h : SlOk env M q l) (hl : l'.toNat ≤ l.toNat) : SlOk env M q l' := by
  obtain ⟨c, hb, h1, h2⟩ := h
  exact ⟨c, hb, by omega, h2⟩

/-- `SlOk` kept as `NEXT` grows. -/
theorem SlOk.mono {X : MachineState} {q l : Word} (h : SlOk env M q l)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : SlOk env X q l :=
  let ⟨c, hc⟩ := h; ⟨c, hc.mono hn⟩

/-- **The heap below `NEXT` kept by a call**: below `NEXT` at the entry by `BaseM` on both sides, from there by
    `HKeep`. -/
theorem heap_keep (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat) {X Y : MachineState}
    (hX : BaseM env ret top regs m X) (hY : BaseM env ret top regs m Y) (hH : HKeep env m X Y) :
    ∀ b : Word, b.toNat < (env.next X).toNat → Y.getMem b = X.getMem b := fun b hb => by
  by_cases h : b.toNat < (env.next m).toNat
  · rw [keep_low hC hlim hY h, keep_low hC hlim hX h]
  · exact hH b (by omega) hb

/-- `concat`'s arguments, sealed: the stack pointer, the result's slot (`a0`) 24 bytes of the frame, the slices'
    array (`a1`) 32 bytes of the frame holding two slices each with some capacity's `VecOk`, `BaseM`. -/
@[irreducible] def CatPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ FSlot top (r .x10) 24 ∧ FSlot top (r .x11) 32 ∧ r .x12 = 2#64 ∧
    SlOk env M' (M'.getMem (r .x11)) (M'.getMem (r .x11 + 8#64)) ∧
    SlOk env M' (M'.getMem (r .x11 + 16#64)) (M'.getMem (r .x11 + 24#64)) ∧ BaseM env ret top regs m M'

/-- After `concat`, sealed: `BaseM`, the frame but the slot and the function's heap kept, the slot a vector of
    `E`s. -/
@[irreducible] def CatPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (r .x10).toNat ((r .x10).toNat + 24) M' m' ∧ HKeep env m M' m' ∧
    VecT env m' (r .x10) 16

/-- **`concat`'s contract at its call**, from `CatPre` to `CatPost`. -/
theorem cat_sealed {p : Lprog (Op Reg) Reg} {j needC : Nat} (hcat : Runtime.ConcatSliceET.SpecT env p j needC)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needC (CatPre env ret top regs m) (CatPost env ret top regs m) SretVecOut
      (Stop := AbortStop) := by
  refine Isa.TContract.mono hcat (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CatPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, ⟨s1, s2, sal⟩, e12, h0, h1, hB⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    obtain ⟨hwA, hoA, -, -⟩ := frs hO hB hlim htop (a := r .x11) (n := 32) s1 (by omega)
    have hnx := hB.1.1.2.1
    have hE := hW'.heapEnd_le
    unfold Runtime.ConcatSliceET.PreT SretPre
    rw [e2, e12]
    simp only [show (2#64).toNat = 2 from rfl]
    refine ⟨hoS, hwS, al, by decide, hoA, hwA, sal, fun k hk => ?_⟩
    have a8 : r .x11 + BitVec.ofNat 64 (16 * 0 + 8) = r .x11 + 8#64 := rfl
    have a16 : r .x11 + BitVec.ofNat 64 (16 * 1) = r .x11 + 16#64 := rfl
    have a24 : r .x11 + BitVec.ofNat 64 (16 * 1 + 8) = r .x11 + 24#64 := rfl
    have a0 : r .x11 + BitVec.ofNat 64 (16 * 0) = r .x11 := BitVec.add_zero _
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, a0, a8]
      exact sliceT_of_slOk h0 hnx hE
    · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, a16, a24]
      exact sliceT_of_slOk h1 hnx hE
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold CatPre at hcp
    obtain ⟨e2, hS, -, -, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold CatPost
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => by
        unfold SretVecOut at h; simpa only [Layouts.Vec.byteSize] using h
    exact ⟨b, k1, k2, hP.1⟩

/-- The frame offsets `bs2a_ok` keeps across its calls and stores. -/
theorem fr_ar {t x : Nat} (ht : 1152 ≤ t) (h1 : t - 992 ≤ x) (h2 : x < t - 576) :
    t - 1152 ≤ x ∧ x < t ∧ x < t - 440 ∧ x ≠ t - 1008 ∧ x ≠ t - 1000 ∧ x ≠ t - 432 ∧ x ≠ t - 424 ∧
      x ≠ t - 416 := by
  omega

/-- After `concat` (instruction 318): `BS1Inv`, and the bytecode point at `sp + 0x240` a vector of `E`s. -/
def BS2Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  BS1Inv env ret top regs m R M ∧ VecT env M (top + 18446744073709551040#64) 16

set_option rv_sym.heap true in
/-- **The share's value and the bytecode point**: `BS2Inv`, or `next_scalar`'s error (298). -/
theorem bs2a_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needC : Nat} (hnN : 1152 + needN ≤ need) (hnC : 1152 + needC ≤ need)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needN)
    (hcat : Runtime.ConcatSliceET.SpecT env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (herr : ∀ R M, XInv env ret top regs m 298 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 298, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, BS2Inv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 636, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BS1Inv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 596, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h22, h23, h18, h24, h26, h27, h20, h21, h25, h9, hB, hCm, hCl, hSl⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hns' := ns_sealed (ret := ret) hns hC.tO hlim hW.top_le
  have hcat' := cat_sealed (ret := ret) hcat hC.tO hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x9 = 4#64 := ⟨h2, h8, h22, h23, h9⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hCm (And.intro hCl hSl)))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20
    (And.intro h21 h25))))))
  clear hB h2 h8 h22 h23 hC h18 h24 h26 h27 h20 h21 h25 h9 hCm hCl hSl
  rv_introT hR
  rv_symT hp stop [636, 298] with [hL, hlim] using [hns', hcat']
  · unfold SlPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    exact ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, hX.down.1⟩
  · unfold SlPost at hret1_16
    refine herr _ _ ?_
    exact ⟨rfl, rfl, hret1_16.1, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · unfold SlPost at hret1_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret1_16
    obtain ⟨hB1, hK1, -⟩ := hret1_16
    have hO := hCX.down.tO
    have eS : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    rw [eS] at hK1
    obtain ⟨-, ⟨-, -, -, ⟨hv, -, hb⟩, -, -⟩, -, hSl⟩ := hX.down
    have e1 : m1.getMem (top + 18446744073709550704#64) = M.getMem (top + 18446744073709550704#64) :=
      hK1 _ (by tn) (by tn) (.inl (by tn))
    have n1 := hret1_14.1
    unfold CatPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
      ite_false]
    refine ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial,
      ?_, ?_, ?_⟩
    · rdf
      rw [e1, hY.down.1]
      exact (SlOk.le ⟨_, hv⟩ hb).mono (by nxf; exact n1)
    · rdf
      exact hSl.mono (by nxf; exact n1)
    · exact bs_slot hO hlim (c := 18446744073709551200#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709551192#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709551184#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709551176#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709550616#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709550608#64) (by decide) (by decide) hB1)))))
  · unfold SlPost at hret1_16
    unfold CatPost at hret2_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret1_16 hret2_16
    obtain ⟨hB1, hK1, hH1⟩ := hret1_16
    obtain ⟨hB2, hK2, hH2, hV2⟩ := hret2_16
    obtain ⟨hB, hCm, hCl, hSl⟩ := hX.down
    obtain ⟨y18, y24, y26, y27, y20, y21, y25⟩ := hY.down
    have hO := hCX.down.tO
    have hlay := env.layout
    have eS : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    have eT : (top + 18446744073709551040#64).toNat = top.toNat - 576 := by tn
    have f0 : (top + 18446744073709550608#64).toNat = top.toNat - 1008 := by tn
    have f1 : (top + 18446744073709550616#64).toNat = top.toNat - 1000 := by tn
    have f3 : (top + 18446744073709551184#64).toNat = top.toNat - 432 := by tn
    have f4 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
    have f5 : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
    rw [eS] at hK1
    rw [eT] at hK2
    have hB1' : BaseM env ret top regs m ((((((m1.setMem (top + 18446744073709550608#64)
        (m1.getMem (top + 18446744073709551184#64))).setMem (top + 18446744073709550616#64)
        (m1.getMem (top + 18446744073709551192#64))).setMem (top + 18446744073709551176#64)
        (m1.getMem (top + 18446744073709550704#64))).setMem (top + 18446744073709551184#64) (R Reg.x18)).setMem
        (top + 18446744073709551192#64) (R Reg.x19)).setMem (top + 18446744073709551200#64) 4#64) :=
      bs_slot hO hlim (c := 18446744073709551200#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709551192#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709551184#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709551176#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709550616#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709550608#64) (by decide) (by decide) hB1)))))
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    simp (disch := decide) only [next_slot hlim] at n2
    have nF : (env.next M).toNat ≤ (env.next m2).toNat := by omega
    have kF : ∀ a b, top.toNat - 992 ≤ a → b ≤ top.toNat - 576 → FR a b M m2 := by
      intro a b ha hb x h1 h2
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := fr_ar (by omega) (Nat.le_trans ha h1) (Nat.lt_of_lt_of_le h2 hb)
      rw [hK2 x c1 c2 (.inl (Nat.lt_of_lt_of_le h2 hb)), GkrT.rd_set (by rw [f5]; exact c8),
        GkrT.rd_set (by rw [f4]; exact c7), GkrT.rd_set (by rw [f3]; exact c6), GkrT.rd_set (by rw [eS]; exact c3.ne),
        GkrT.rd_set (by rw [f1]; exact c5), GkrT.rd_set (by rw [f0]; exact c4), hK1 x c1 c2 (.inl c3)]
    have hlo : ∀ b : Word, b.toNat < (env.next M).toNat → m2.getMem b = M.getMem b := fun b hb => by
      have := hB.1.1.2.1
      rw [heap_keep hCX.down (by omega) hB1' hB2 hH2 b (by nxf; omega), GkrT.rd_set (by rw [f5]; omega),
        GkrT.rd_set (by rw [f4]; omega), GkrT.rd_set (by rw [f3]; omega), GkrT.rd_set (by rw [eS]; omega),
        GkrT.rd_set (by rw [f1]; omega), GkrT.rd_set (by rw [f0]; omega), heap_keep hCX.down (by omega) hB hB1 hH1 b hb]
    exact hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, y18, y24, y26, y27, y20, y21, y25, rfl, hB2,
      cmem_keep hCm hlim (kF _ _ (by omega) (by omega)) (kF _ _ (by omega) (by omega))
        (kF _ _ (by omega) (by omega)) nF,
      claimsC_keep hCl nF (fun b h3 h4 => kF (top.toNat - 648) (top.toNat - 624) (by omega) (by omega) b
        (by revert h3; tn) (by revert h4; tn)) hlo, hSl.mono nF⟩, hV2⟩

end Rv64mc.Proof.Bus.BusBalT
