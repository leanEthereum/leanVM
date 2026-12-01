/-
  Rv64mc.Proof.Bus.GkrBV.Values

  The values' first part of `verify_gkr_grand_products` with the values' length (`GkrBV`), `GkrB.Values`' `va_okB`
  with three children (`k = 3`). The shunt's `next` over the children now states its residual (`SeW`'s `ResOkE`):
  where it returns `None` with the cursor not at the end, the residual (at `sp + 0xf8`) is not `usize::MAX`
  (`seV_sealed`). The first call starts at the first of three children, so its `None` takes the residual check to the
  error path, and the path with no values to instruction 378 is unreachable.

  ## Main definitions

  * `SePostV`

  ## Main results

  * `seV_sealed`, `va_okB`
-/

import Rv64mc.Proof.Bus.GkrB.ValuesLoop
import Rv64mc.Proof.Bus.GkrBV.Fin

namespace Rv64mc.Proof.Bus.GkrBV

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM VecOk FKeep FKeepP HKeep Blk ChOk GInv TInv VInv GcPre TrhPost SaPre SaPost
  SePre SePost SeOut frs tr_low tr_out base_post base_frame base_none fkeep_of fkeepP_of hkeep_of vecOk_of sliceE_of
  bs_slot bq_base bq_slot bq_fresh bq_fresh0 next_slot next_q next_q0 rd_set rd_qf rd_qf0 rd_fq rd_fq0 rd_q0 rd_0q
  rd_lo hk_lo chOk_hk sh4 sh43 kp_above fk_se fk00 fk_sa BQ)
open Rv64mc.Proof.Bus.GkrB
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- After the shunt's `next` with no abort, sealed: `SePost`, within `bSe`, the tag kept, and where the slot is
    `None` with the cursor not at the end, the residual (at `sp + 0xf8`) not `usize::MAX`. -/
@[irreducible] def SePostV (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S H q : Word)
    (k j : Nat) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  SePost env ret top regs m S H q k j r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + bSe ∧
    m'.getMem (regs .x12) = M'.getMem (regs .x12) ∧
    (m'.getMem S = 0#64 → j ≠ k → m'.getMem (top + 18446744073709551448#64) ≠ 18446744073709551615#64)

/-- **The shunt's `next` over the children with no abort at a call**, from `SePreV` to `SePostV`, for a slot `S`
    and a shunt `H` of the frame apart from each other and from the residual. -/
theorem seV_sealed {p : Lprog (Op Reg) Reg} {i needE : Nat} (hse : SeW env p i needE)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hge : 0x10000000 ≤ (env.next m).toNat)
    {S H : Word} (kS kH : Nat) (eS : S.toNat = top.toNat - 416 + kS) (eH : H.toNat = top.toNat - 416 + kH)
    (hkS : kS + 24 + 104 ≤ 416) (hkH : kH + 32 + 104 ≤ 416) (aS : kS % 8 = 0) (aH : kH % 8 = 0)
    (apSH : kS + 24 ≤ kH ∨ kH + 8 ≤ kS) (apRH : kH + 8 ≤ 248 ∨ 264 ≤ kH) (q : Word) (k j : Nat) :
    HoldsT env p i needE (SePreV env ret top regs m S H q k j) (SePostV env ret top regs m S H q k j)
      Multilinear.ShuntEvalT.OutT := by
  have eR : (top + 18446744073709551448#64).toNat = top.toNat - 168 := by tn
  have eY : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have h8 : (H + 8#64).toNat = H.toNat + 8 := toNat_add_ofNat (by omega)
  have h16 : (H + 16#64).toNat = H.toNat + 16 := toNat_add_ofNat (by omega)
  have h24 : (H + 24#64).toNat = H.toNat + 24 := toNat_add_ofNat (by omega)
  have eP8 : top + 18446744073709551424#64 + 8#64 = top + 18446744073709551432#64 := by rw [BitVec.add_assoc]; rfl
  have eP16 : top + 18446744073709551424#64 + 16#64 = top + 18446744073709551440#64 := by
    rw [BitVec.add_assoc]; rfl
  refine Isa.TContract.mono hse (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold SePreV SePre at hcp
    obtain ⟨⟨e2, e10, e11, hc0, hc8, hc16, hc24, hV, hBl, hCh, hjk, hk3, hB⟩, hCL, hpt, hfit⟩ := hcp
    have hsh := sh_le e11 hc0 hc8 hc16 hjk hCL hpt
    have hnx := hB.1.1.2.1
    obtain ⟨hwH, hoH, -, -⟩ := frs hO hB hlim htop (a := H) (n := 32) (by omega) (by omega)
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := S) (n := 24) (by omega) (by omega)
    obtain ⟨hwR, hoR, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551448#64) (n := 16)
      (by omega) (by omega)
    obtain ⟨hwY, hoY, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551424#64) (n := 24)
      (by omega) (by omega)
    have hV' : VecOk env M' (M'.getMem (top + 18446744073709551424#64))
        (M'.getMem (top + 18446744073709551424#64 + 8#64)) (M'.getMem (top + 18446744073709551424#64 + 16#64)) := by
      rw [eP8, eP16]; exact hV
    have hq8 : ∀ o, o < 24 → q + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o = q + BitVec.ofNat 64 (24 * j + o) :=
      fun o _ => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold Multilinear.ShuntEvalB.PreB
    refine ⟨?_, by unfold Fits; omega, ?_, ?_⟩
    · unfold Multilinear.ShuntEvalT.PreT Multilinear.ShuntEvalT.Obj
      rw [e2, e10, e11, hc0, hc8, hc16, hc24]
      refine ⟨⟨hwS, by omega, hoS⟩, ⟨hwH, by omega, hoH⟩, by omega, by rw [eR]; omega, ?_,
        ⟨hwY, by omega, hoY⟩, sliceE_of hV' hnx, ⟨hwR, by omega, hoR⟩⟩
      by_cases hj : j = k
      · exact .inl (by rw [hj])
      · right
        have hB' := hBl.resolve_left (by omega)
        have e0 : (q + BitVec.ofNat 64 (24 * j)).toNat = q.toNat + 24 * j := by
          have := hB'.2.1; rw [toNat_add_ofNat (by omega)]
        have hv := hCh j (by omega)
        refine ⟨⟨.inl ⟨by have := hB'.1; omega, by have := hB'.2.1; omega⟩, by have := hB'.2.2; omega,
          .inl (by have := hB'.2.1; omega), by have := hB'.2.1; omega⟩, ?_⟩
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
          hq8 8 (by omega), hq8 16 (by omega)]
        exact sliceE_of hv hnx
    · rw [e11, hc16]; exact placedV_of hV'
    · rw [e11, hc0, hc8]
      by_cases hj : j = k
      · exact .inl (by rw [hj])
      · right
        have hv := hCh j (by omega)
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
          hq8 8 (by omega), hq8 16 (by omega)]
        exact placedV_of hv
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold SePreV SePre at hcp
    obtain ⟨⟨e2, e10, e11, hc0, hc8, hc16, hc24, -, hBl, -, hjk, hk3, hB⟩, hCL, hpt, -⟩ := hcp
    have hsh := sh_le e11 hc0 hc8 hc16 hjk hCL hpt
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold SePostV SePost
    obtain ⟨⟨⟨hA1, hA2⟩, hRE⟩, hn⟩ := hP
    simp only [e10, e11, hc0, hc8] at hA1 hA2
    unfold ResOkE at hRE
    simp only [e10, e11, hc0, hc8, hc24] at hRE
    have ho : ∀ a, Multilinear.ShuntEvalT.OutT r M' a → SeOut top S H a.toNat := fun a h => by
      unfold Multilinear.ShuntEvalT.OutT at h
      rw [e10, e11, hc24] at h
      rcases h with h | h | h
      · unfold InRange at h; exact .inl h
      · rw [h]; exact .inr (.inl rfl)
      · unfold InRange at h; rw [eR] at h; exact .inr (.inr ⟨h.1, by omega⟩)
    have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
    have hout : ∀ a, Multilinear.ShuntEvalT.OutT r M' a → top.toNat - 416 ≤ a.toNat ∧ a.toNat + 104 < top.toNat :=
      fun a h => by have := ho a h; unfold SeOut at this; omega
    have hbf := base_frame hB hlim hf hc hst hout fun a ha ho =>
      hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho
    have hlay := env.layout
    have hnm := hB.1.1.1
    have hnx := hB.1.1.2.1
    have hw := (tr_low hO hB).1
    have hne : j ≠ k → q + BitVec.ofNat 64 (24 * j) ≠ q + BitVec.ofNat 64 (24 * k) := fun h he => by
      have hB' := hBl.resolve_left (by omega)
      have := congrArg BitVec.toNat he
      rw [toNat_add_ofNat (by have := hB'.2.1; omega), toNat_add_ofNat (by have := hB'.2.1; omega)] at this
      omega
    refine ⟨⟨hbf.1, fkeepP_of hO hB hlim hf fun a h => .inl (ho a h),
      hkeep_of hO hB hlim hf fun a h => .inl (hout a h).1, fun h => hA1 (by rw [h]), fun h => ?_⟩, by omega,
      hbf.2 _ (by rcases hw with h | h <;> omega) fun h => by have := hout _ h; rcases hw with h | h <;> omega,
      fun h0 h1 => hRE h0 (hne h1)⟩
    rw [hA2 (hne h), BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * j + 24 = 24 * (j + 1) by omega]


set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

set_option hygiene false in
/-- Frame reads in `va_okB` back to its entry memory, through the shunt's `next` (`f4`), the stores, `samples`
    (`f3`), `grind_check` (`f2`) and `grinding_bits` (`keep1_1`). -/
local macro "frd" : tactic => `(tactic| ((try simp (disch := decide) only [fk_se f4 hlim]) <;> rdf <;>
  try simp (disch := decide) only [fk_sa f3 hlim, fk00 f2 hlim, kp_above keep1_1 hlim]))

set_option hygiene false in
/-- The tag through stores into the frame. -/
local macro "tgf" : tactic => `(tactic| simp (disch := decide) only [tag_slot hC.tO b3 hlim])

set_option rv_sym.heap true in
/-- **The values' first part with no abort** (instruction 287), three children: the grind of `0` bits, the
    samples, the shunt over `multilinear_eval` set up and its first `next`, to the values' loop (351) with the first,
    or an error's stores; the path with no values (to 378) is refuted by the residual (`SePostV`). -/
theorem va_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG needS needE needA : Nat} (hnB : 416 + needB ≤ need)
    (hnG : 416 + needG ≤ need) (hnS : 416 + needS ≤ need) (hnE : 416 + needE ≤ need) (hnA : 416 + needA ≤ need)
    (hgb : GbW env p L.grindingBits.idx needB) (hgc : GcW env p L.grindCheck.idx needG)
    (hsa : SmW env p L.samples.idx needS)
    (hse : SeW env p L.genericShuntMapIterVecEVH6bb279b2_AsIterator_Next.idx needE)
    (hal : AlW env p L.alloc.idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word) (N0 : Nat) (k : Nat)
    (hk : k = 3)
    (hV : ∀ q R M, VInvB env ret top regs m N0 layer k q 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 702, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GInvB env ret top regs m N0 layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, hl0, h18, h19, h23, h24, hk3, hB, h30, h68, hVc, hBl, hCh⟩, hLX, hx25, hCL⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hgc' := gcV_sealed (ret := ret) hgc hlim hC hCB
  have hsa' := saV_sealed (ret := ret) layer hsa hC.tO hlim hW.top_le h16
  have hse' := seV_sealed (ret := ret) hse hC.tO hlim hW.top_le h16 hW.next_ge (S := top + 18446744073709551336#64)
    (H := top + 18446744073709551384#64) 136 184 (by tn) (by tn) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (R .x20) k 0
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x23 = BitVec.ofNat 64 k ∧ R .x24 = BitVec.ofNat 64 k <<< 4 :=
    ⟨h2, h8, h9, h18, h19, h23, h24⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have e4 := sh4 hk3
  have hfit := lx_fit hLX hl0
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hVc (And.intro hBl (And.intro hCh
    (And.intro hLX (And.intro hCL hfit))))))))
  clear hB h2 h8 h9 h18 h19 h23 h24 h30 h68 hVc hBl hCh hLX hCL hfit
  rv_introT hR
  rv_symT hp stop [840, 870, 756, 702] with [hL, hlim] using [hgb, hgc', hsa', hse', hal]
  all_goals obtain ⟨b1, k1⟩ := base_none hX.down.1 hlim hret1_14 hret1_18 hret1_15 keep1_1
  · unfold GcPreV GcPre
    obtain ⟨hB, -, h68, -⟩ := hX.down
    refine ⟨⟨rfl, rfl, b1⟩, ?_, ?_⟩
    · show BitVec.ofNat 64 (Model.grindingBitsRust (0#64 ++ _)) <<< 32 >>> 32 = 0#64
      rw [gb_small (num_le (by rw [h68]; exact step_le2))]
      rfl
    · rw [k1 _ (vtag_in hC.tO hB)]; exact hX.down.2.2.2.2.2.2.1.2.1
  · unfold GcPostV TrhPost at hret2_16
    exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 840 (by omega) _ _ ⟨rfl, rfl, hret2_16.1.1⟩
  · unfold GcPostV TrhPost at hret2_16
    obtain ⟨-, -, h68, -, -, -, hLX, -, hfit⟩ := hX.down
    unfold SaPreV SaPre
    exact ⟨⟨rfl, rfl, rfl, hret2_16.1.1⟩, h68, fit_saV (by have := hret2_16.2.2; have := hLX.1; omega) hfit⟩
  all_goals
    unfold GcPostV TrhPost at hret2_16
    obtain ⟨⟨b2, f2, kh2⟩, tg2, n2⟩ := hret2_16
    unfold SaPostV SaPost at hret3_16
    obtain ⟨⟨b3, f3, kh3, vy⟩, n3, tg3, sl3⟩ := hret3_16
    obtain ⟨-, h30, h68, hVc, hBl, hCh, hLX, hCL, hfit⟩ := hX.down
    have hq1 := chOk_hk (fun a _ h2 => keep1_2 a (.inl h2)) hret1_14.1 hk3 hBl hCh
    have hq2 := chOk_hk kh2 hret2_14.1 hk3 hq1.1 hq1.2
    have hq3 := chOk_hk kh3 hret3_14.1 hk3 hq2.1 hq2.2
    have hl1 := vchLen_hk (fun a _ h2 => keep1_2 a (.inl h2)) hk3 hBl hCL
    have hl2 := vchLen_hk kh2 hk3 hq1.1 hl1
    have hl3 := vchLen_hk kh3 hk3 hq2.1 hl2
    have hn3 : (env.next M).toNat ≤ (env.next m3).toNat := by
      have := hret1_14.1; have := hret2_14.1; have := hret3_14.1; omega
    have hm2 : (env.next m2).toNat ≤ N0 + c4 (dN regs) := by have := hLX.1; omega
    have hL4 := hLX.2.2.2
    have hs38 := hLX.2.2.1
  · unfold SePreV SePre
    refine ⟨⟨rfl, rfl, rfl, by rdf; simp, by rdf; rw [sh43], by rdf, by rdf, ?_, ?_, ?_, Nat.zero_le _, hk3,
      by bmf; exact b3⟩, ?_, ?_, ?_⟩
    · rdf; exact vy.mono (by nxf; exact le_refl _)
    · exact (chOk_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1)
        (by nxf; exact le_refl _) hk3 hq3.1 hq3.2).1
    · exact (chOk_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1)
        (by nxf; exact le_refl _) hk3 hq3.1 hq3.2).2
    · exact vchLen_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1) hk3 hq3.1
        hl3
    · rdf; rw [sl3]; exact step_le2
    · nxf; exact fit_se0 (sa_nextV hm2 n3) hfit
  all_goals
    unfold SePostV SePost at hret4_16
    obtain ⟨⟨b4, f4, kh4, hnone, hsome⟩, n4, tg4, hres⟩ := hret4_16
    simp (disch := decide) only [next_slot hlim] at n4
    have hn4 : (env.next M).toNat ≤ (env.next m4).toNat := by
      have := hret4_14.1; simp (disch := decide) only [next_slot hlim] at this; omega
  · exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 870 (by omega) _ _ ⟨rfl, rfl, b4⟩
  · exfalso
    exact hres hc_2 (by rw [hk]; decide) hc
  · simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat]
    have := fit_alV (sa_nextV hm2 n3) n4 hfit
    omega
  · exact absurd (congrArg BitVec.toNat hc) (by simp only [BitVec.toNat_ofNat]; omega)
  · have hk0 : k ≠ 0 := fun h => hc_2 (hnone (by omega))
    have hcur := hsome (by omega)
    obtain ⟨b5, k5⟩ := base_none b4 hlim hret5_14 hret5_20 hret5_15 keep5_1
    simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat] at hret5_19
    have hQ : (r5 .x10).toNat + 64 ≤ env.heapEnd.toNat := by
      have := hret5_14.2.1; simp only [BitVec.toNat_ofNat] at hret5_18; omega
    have hQw : (r5 .x10).toNat + 64 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
    simp only [BitVec.toNat_ofNat] at hret5_18
    have hq0 : (env.next m).toNat ≤ (r5 .x10).toNat := by omega
    have hq : BQ env ret top regs m (r5 .x10) 64 m5 := ⟨b5, by omega, by omega⟩
    have hq4 := chOk_hk kh4 hret4_14.1 hk3
      ((chOk_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1)
        (by nxf; exact le_refl _) hk3 hq3.1 hq3.2).1)
      ((chOk_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1)
        (by nxf; exact le_refl _) hk3 hq3.1 hq3.2).2)
    have hl4 := vchLen_hk kh4 hk3
      ((chOk_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1)
        (by nxf; exact le_refl _) hk3 hq3.1 hq3.2).1)
      (vchLen_hk (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1) hk3 hq3.1 hl3)
    have hB4 := hq4.1.resolve_left hk0
    have hn5 : (env.next m4).toNat ≤ (env.next m5).toNat := hret5_14.1
    refine hV (R .x20) _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, by omega, hk3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ⟨show _ ≤ (r5 .x10).toNat by omega, ?_, hret5_17⟩,
      show _ ≤ (r5 .x10).toNat by have := hB4.2.1; omega⟩, ⟨?_, ?_, ?_, hL4⟩, hx25, ?_, ?_⟩
    · refine bq_base (q := r5 .x10) (n := 64) ?_
      iterate 7 refine bq_slot hC.tO hlim (by decide) (by decide) ?_
      refine bq_fresh hC.tO hlim 8 (by decide) ?_
      refine bq_fresh0 hC.tO hlim (by decide) ?_
      exact hq
    · rdq; rw [kp_above keep5_1 hlim (by decide)]; frd; exact h30
    · rdq; rw [kp_above keep5_1 hlim (by decide)]; frd; exact h68
    · rdq; simp (disch := decide) only [kp_above keep5_1 hlim]; frd
      exact hVc.mono (by nxq; omega)
    · rdq; simp (disch := decide) only [kp_above keep5_1 hlim]; frd
      exact vy.mono (by nxq; have := hret4_14.1; simp (disch := decide) only [next_slot hlim] at this; omega)
    · rdq; exact hcur
    · rdq; frd; rw [sh43]
    · rdq; frd
    · rdq; frd
    · refine (chOk_hk (fun a h1 h2 => ?_) (by nxq; omega) hk3 hq4.1 hq4.2).1.resolve_left hk0
      have ha : a.toNat < env.heapEnd.toNat := by omega
      simp (disch := decide) only [rd_lo ha hlim]
      rw [rd_set (by rw [toNat_add_ofNat (by omega)]; omega), rd_set (by omega)]
      exact keep5_2 a (.inl h2)
    · refine (chOk_hk (fun a h1 h2 => ?_) (by nxq; omega) hk3 hq4.1 hq4.2).2
      have ha : a.toNat < env.heapEnd.toNat := by omega
      simp (disch := decide) only [rd_lo ha hlim]
      rw [rd_set (by rw [toNat_add_ofNat (by omega)]; omega), rd_set (by omega)]
      exact keep5_2 a (.inl h2)
    · rdq
    · rdq; rfl
    · rdq; rfl
    · show (r5 .x10).toNat + 64 ≤ _
      nxq; omega
    · nxq; exact al_nextV (sa_nextV hm2 n3) n4 hret5_19
    · simp (disch := first | decide | omega) only [tag_slot hC.tO b3 hlim, vtag_q hC.tO b3 hlim hq0 hQ,
        vtag_q0 hC.tO b3 hlim hq0 hQ]
      rw [k5 _ (vtag_in hC.tO b4), tg4]; tgf; exact tg3
    · rdq; rw [kp_above keep5_1 hlim (by decide)]; frd; exact hs38
    · rdq; rw [kp_above keep5_1 hlim (by decide)]; frd; rw [sl3]
    · refine vchLen_hk (fun a h1 h2 => ?_) hk3 hq4.1 hl4
      have ha : a.toNat < env.heapEnd.toNat := by omega
      simp (disch := decide) only [rd_lo ha hlim]
      rw [rd_set (by rw [toNat_add_ofNat (by omega)]; omega), rd_set (by omega)]
      exact keep5_2 a (.inl h2)

end Rv64mc.Proof.Bus.GkrBV

/-- info: 'Rv64mc.Proof.Bus.GkrBV.va_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrBV.va_okB
