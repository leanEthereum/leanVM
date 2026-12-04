/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA14

  **Part A14 of `verify_stacked_opening`** (labels 1194 to 1300): the claim's reduction
  `c + lambda ood + lambda^2 batched`, the next level's fold and rate read, `ℓ + 1` stored, to the next level's head.
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA5

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)
open Rv64mc.Spec.Field

/-- **`lvParts_keep` with the level's slot `0xe8` rewritten** (label 1291): the locals at the next level `ℓ'`. -/
theorem lvParts_e8 {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {ℓ' : Nat} {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {t' : Model.TState} {r r' : Reg → Word}
    {M M' : MachineState} {bV bS bR bF bA bG : List Hole} {g : LHeap} {lv : List Hole}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hAt : AllocAt X.env.alloc M g lv) (hsub : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ X.live, b ∈ lv)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al gl root bA bG) (hT : Tr X M t')
    (hk : FrameW (StepW X.env lv (X.regs .x2)) M M')
    (hsl : ∀ o ∈ lvSlots, o ≠ 0xe8 → M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (he8 : M'.getMem (X.at_ 0xe8) = BitVec.ofNat 64 ℓ')
    (h2 : r' .x2 = X.sp) (hc : M'.code = M.code) :
    VFr X cfg sc r' M' bV bS bR bF ∧ LcAt X M' ℓ' al gl root bA bG ∧ Tr X M' t' := by
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hsub b (by simp [hb])
  have ag : ∀ b, b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ X.live → Agree M M' (b.addr / 8 * 8) (b.addr + b.size) :=
    fun b hb => blk_agree hAt hlo' hk (hsub b hb)
  have sl : ∀ o, (o ∈ lvSlots ∧ o ≠ 0xe8) → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h => hsl o h.1 h.2
  have hd : ∀ o k, (o + k ∈ lvSlots ∧ o + k ≠ 0xe8) →
      M'.getMem (X.at_ o + BitVec.ofNat 64 k) = M.getMem (X.at_ o + BitVec.ofNat 64 k) :=
    fun o k h => by rw [X.at_add]; exact sl _ h
  obtain ⟨hTP, hbsl, hOT, hOP, -, h11a, -, hD11, hO11, -⟩ := hP
  obtain ⟨⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, hS, hC⟩, ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩,
    ⟨hvb, hvlt, hvel⟩, ⟨hsv, s1, s2, s3⟩, ⟨hcR, hcF, hcq, c1, c2, c3, c4⟩⟩ := hV
  obtain ⟨-, hlA, hlAc, hlG, hlGc, hlD⟩ := hLc
  obtain ⟨hT1, hq⟩ := hT
  refine ⟨⟨⟨h2, (sl _ (by decide)).trans f1, (sl _ (by decide)).trans f2, (sl _ (by decide)).trans f3,
    (sl _ (by decide)).trans f4, (sl _ (by decide)).trans f5, (sl _ (by decide)).trans f6,
    (sl _ (by decide)).trans f7, (sl _ (by decide)).trans f8, (sl _ (by decide)).trans f9,
    (sl _ (by decide)).trans f10, (sl _ (by decide)).trans f11, (sl _ (by decide)).trans f12,
    (sl _ (by decide)).trans f13, ?_, ?_, hc.trans hC⟩,
    ⟨⟨(sl _ (by decide)).trans a1, (sl _ (by decide)).trans a2, (sl _ (by decide)).trans a3,
      (sl _ (by decide)).trans a4⟩, (sl _ (by decide)).trans a5, (sl _ (by decide)).trans a6⟩, ?_,
    ⟨EVecAtH.agree hsv (hd _ _ (by decide)) (hd _ _ (by decide)) (hd _ _ (by decide))
      (fun b hb => ag b (by simp [hb])), (sl _ (by decide)).trans s1, (sl _ (by decide)).trans s2,
      (sl _ (by decide)).trans s3⟩, ⟨?_, ?_, by rw [sl 0x98 (by decide)]; exact hcq, (sl _ (by decide)).trans c1,
      (sl _ (by decide)).trans c2,
      (sl _ (by decide)).trans c3, (sl _ (by decide)).trans c4⟩⟩,
    ⟨he8, EVecAtH.agree hlA (hd _ _ (by decide)) (hd _ _ (by decide))
      (hd _ _ (by decide)) (fun b hb => ag b (by simp [hb])), (hd _ _ (by decide)).trans hlAc, ?_,
      (hd _ _ (by decide)).trans hlGc, ?_⟩, ?_⟩
  · refine hFW.trans hk fun a ha => ?_
    unfold StepW MayWriteH at ha
    unfold Ctx.Wr HeapW MayWriteH
    rcases ha with h | h | h | ⟨h1, h2, h3⟩
    · exact .inl h
    · exact h.elim
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 ⟨b, hlv b hb, List.not_mem_nil, hm⟩⟩))
  · refine X.env.static_frameW hS hk fun a ha => ?_
    unfold StepW MayWriteH at ha
    rcases ha with h | h | h | ⟨h1, h2, -⟩
    · omega
    · exact h.elim
    · omega
    · omega
  · unfold ValsAt
    rw [sl 0x108 (by decide)]
    refine ⟨hvb, hvlt, elist_agree (by simpa [Ctx.n] using hvb) (fun b hb => ag b (by simp [hb])) hvel⟩
  · refine SlotsVecH.agree hcR (by decide) (sl _ (by decide)) (sl _ (by decide)) (fun o h => by cases h)
      (fun b hb => ag b (by simp [hb])) fun p x h1 h2 he => ⟨he.1, ?_⟩
    exact (h2 p (by omega) (by omega)).trans he.2
  · refine SlotsVecH.agree hcF (by decide) (sl _ (by decide)) (sl _ (by decide))
      (fun o h => by cases h; exact sl _ (by decide)) (fun b hb => ag b (by simp [hb])) fun p x h1 h2 he => ⟨he.1, ?_⟩
    exact (h2 p (by omega) (by omega)).trans he.2
  · exact VecAtH.agree hlG (by decide) (hd _ _ (by decide)) (hd _ _ (by decide)) (hd _ _ (by decide))
      (fun b hb => ag b (by simp [hb])) fun p x eb h1 h2 h3 he => GluedClaimAtH.agree h1 h2 h3 he
  · -- the root, on the caller's stack or in a block in use
    refine ⟨hlD.1, BytesAt.keep hlD.2 fun k hk' => getByte_congr (hk _ (region_nW hAt hlo' hlv (k := 32)
      (by decide) h11a hD11 hO11 ?_ ?_))⟩ <;>
    · have hk32 : k < 32 := by simpa [hlD.1] using hk'
      have hn := hlD.2.1
      rw [hlD.1] at hn
      simp only [Layouts.Digest.byteSize] at hn
      rw [toNat_alignToDword, toNat_add_ofNat (by omega)]
      omega
  · -- the transcript, its `Proof` and the proof's blocks
    have hTa := hT1.aligned
    have hTn := hT1.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hTn
    have hTnW : ∀ x : Word, (X.regs .x10).toNat ≤ x.toNat →
        x.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize → ¬ StepW X.env lv (X.regs .x2) x :=
      fun x h1 h2 => region_nW hAt hlo' hlv (by decide) hTa hTP.2.1 hOT h1 h2
    have hpq : proofAddr M' (X.regs .x10) = proofAddr M (X.regs .x10) := by
      unfold proofAddr
      refine hk _ (hTnW _ ?_ ?_) <;> rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)] <;>
        simp only [GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.byteSize] <;> omega
    refine ⟨TranscriptAtH.keep hT1 hk hTnW (fun x h1 h2 => ?_) (fun b hb x h1 h2 => ?_), hpq.trans hq⟩
    · rw [hq] at h1 h2
      exact proof_nW hAt hlo' hlv hae (by decide) hTP.2.2.1 hOP h1 h2
    · have hbl := hlv b (hbsl b hb)
      have h8 := (hAt.1.2.2.1.block b hbl).2.1
      exact nW_of hAt hlo' (.inr (.inl ⟨b, hbl, by simp only [Hole.Mem, Hole.stop]; omega⟩))

/-- A count in a word, shifted left by `k`. -/
theorem shl_nat {n : Nat} (k : Nat) (h : 2 ^ k * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (2 ^ k * n) := by
  have hn : n < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_left n (Nat.two_pow_pos k)) h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq,
    Nat.mul_comm n, Nat.mod_eq_of_lt h]

/-- **A config list's element `k`** (`folds`, `log_inv_rates`): its word in the heap, aligned, read. -/
theorem cfg_elem {X : Ctx} {M : MachineState} {g : LHeap} {lv : List Hole} {c pS : Nat} {l : Option Nat}
    {xs : List Nat} {bs : List Hole} {k : Nat} {a : Word} (h : SlotsVecH 8 UsizeAt X M c pS l xs bs)
    (hA : AllocAt X.env.alloc M g lv) (hbl : ∀ b ∈ bs, b ∈ lv) (hb0 : 268435456 ≤ X.env.alloc.bottom)
    (ht0 : X.env.alloc.top ≤ 2013265920) (hk : k < xs.length)
    (ha : a = M.getMem (X.at_ pS) + BitVec.ofNat 64 k <<< 3) :
    inWindow a 8 = true ∧ a.toNat % 8 = 0 ∧ M.getMem a = BitVec.ofNat 64 xs[k] ∧ xs[k] < 2 ^ 64 := by
  obtain ⟨cap, -, -, hle, hcl, hpl, hbuf, hel⟩ := h
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  have hb : b ∈ lv := hbl b (List.mem_singleton_self _)
  obtain ⟨-, h8, -, hbot, hstop⟩ := hA.1.2.2.1.mem (List.mem_append_right _ hb)
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  have hal := le_alignSize (8 * cap)
  simp only [Hole.stop] at hstop
  have ea : a = M.getMem (X.at_ pS) + BitVec.ofNat 64 (8 * k) := by
    rw [ha, shl_nat 3 (by omega)]
    rfl
  have hat : a.toNat = (M.getMem (X.at_ pS)).toNat + 8 * k := by rw [ea, toNat_add_ofNat (by omega)]
  refine ⟨?_, by omega, by rw [ea]; exact (hel k hk).2, (hel k hk).1⟩
  unfold inWindow
  have h1 : 0x10000000 ≤ a.toNat := by omega
  have h2 : a.toNat + 8 ≤ 0x78000000 := by omega
  simp [h1, h2]

/-- **The claim after the glue's limbs**: `c`, `lambda ood` and `lambda^2 batched` added limb by limb. -/
theorem claim_limbs (c : E) (R : Reads) (b : E) : Model.limbs (claim' c R b) =
    Model.eAdd (Model.eAdd (Model.limbs c) (Model.eMul (Model.limbs R.lambda) (Model.limbs R.oodValue)))
      (Model.eMul (Model.limbs (R.lambda * R.lambda)) (Model.limbs b)) := by
  simp only [claim', ← Model.eAdd_eq, ← Model.eMul_eq]

set_option hygiene false in
/-- **The reduced claim's limb** (labels 1194 to 1294): the products' words read back, both products reduced and
added to the claim. -/
local macro "a14_alg" : tactic => `(tactic| (
  try simp only [Ctx.at_] at c1 c2 p0l p0h p1h pml pmh q0l q0h
  set_option linter.unusedSimpArgs false in
  simp only [Tactic.rf_get_x22, Tactic.rf_get_x20, p0l, p0h, p1l, p1h, pml, pmh, q0l, q0h, q1l, q1h, qml, qmh, c1,
    c2]
  simp only [show ∀ x : BitVec 128, (x >>> 64).setWidth 64 = hi128 x from fun _ => rfl]
  simp only [show ∀ x : BitVec 128, x.setWidth 64 = lo128 x from fun _ => rfl]
  rw [claim_limbs, eMul_eq_halves (Model.limbs R.lambda), eMul_eq_halves (Model.limbs (R.lambda * R.lambda))]
  simp only [Model.eAdd]
  field_norm
  generalize Model.clmul (Model.limbs R.lambda).1 _ = P0
  generalize Model.clmul (Model.limbs R.lambda).2 _ = P1
  generalize Model.clmul ((Model.limbs R.lambda).1 ^^^ (Model.limbs R.lambda).2) _ = PM
  generalize Model.clmul (Model.limbs (R.lambda * R.lambda)).1 _ = Q0
  generalize Model.clmul (Model.limbs (R.lambda * R.lambda)).2 _ = Q1
  generalize Model.clmul ((Model.limbs (R.lambda * R.lambda)).1 ^^^ (Model.limbs (R.lambda * R.lambda)).2) _ = QM
  ac_rfl))

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
theorem a14_r (X : Ctx) Q ret top rest cfg sc ℓ s c al R b (hH : Hyp env p i L n need X Q ret top)
    (k : ∀ t' r M, C2At X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩ t' r M →
      AtV p i Q ret top rest 294 r M)
    (t' : Model.TState) (r : Reg → Word) (M : MachineState) (hC : C10aAt X cfg sc ℓ s c al R b t' r M) :
    AtV p i Q ret top rest 2388 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  obtain ⟨hLv, hℓ, hCf, ⟨c1, c2⟩, ho, hla, h11, h21, h25, h9, h19, h23, h1a0, ⟨⟨q0l, q0h⟩, ⟨q1l, q1h⟩, ⟨qml, qmh⟩⟩,
    ⟨⟨p0l, p0h⟩, ⟨p1l, p1h⟩, ⟨pml, pmh⟩⟩, hal, hgl, hRs, hPRs⟩ := hC
  have hV := hLv.2.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hFr := hV.1
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  simp only [Pl.get] at q0l q0h q1l q1h qml qmh p0l p0h p1l p1h pml pmh
  have hR := And.intro h2 (And.intro h23 (And.intro q1l (And.intro q1h (And.intro qml (And.intro qmh p1l)))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [294, 3188, 2618] with [hL]
  all_goals have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  all_goals have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  all_goals have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  all_goals obtain ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩, hT⟩ := hLv
  all_goals have hL1 : ℓ + 1 < cfg.folds.length := by have := hOk.2.2.2; omega
  all_goals have hOk' : LvOk X cfg (ℓ + 1) := ⟨hOk.1, hOk.2.1, hOk.2.2.1, hL1⟩
  all_goals have hfm := foldOf_mem hOk'
  all_goals have hfs := foldsSum_le hOk
  all_goals obtain ⟨cf78, cf80, cfc0⟩ := hCf
  all_goals obtain ⟨hcR, hcF, -, cf88, -, -, -⟩ := hVF.2.2.2.2
  all_goals simp only [Ctx.at_] at cf78 cf80 cfc0 cf88
  all_goals have hbl : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ [], b ∈ lv := fun b hb =>
              hperm.mem_iff.2 (List.mem_append_left _ hb)
  all_goals have eF := cfg_elem (k := ℓ + 1) (a := M.getMem (X.at_ 0xb8) + BitVec.ofNat 64 (ℓ + 1) <<< 3) hcF hA
              (fun b hb => hbl b (by simp [hb])) hwf.2.2.2.2.1 hwf.2.2.2.2.2.2.1 hL1 rfl
  all_goals have eR := cfg_elem (k := ℓ + 1) (a := M.getMem (X.at_ 0xd8) + BitVec.ofNat 64 (ℓ + 1) <<< 3) hcR hA
              (fun b hb => hbl b (by simp [hb])) hwf.2.2.2.2.1 hwf.2.2.2.2.2.2.1 (by rw [hOk.2.1]; exact hL1) rfl
  all_goals simp only [Ctx.at_] at eF eR
  all_goals simp only [cfc0]
  · exfalso
    rw [cfc0, cf88, hOk.2.1, Nat.min_self] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  · exact eF.1
  · exact eF.2.1
  · exact eR.1
  · exact eR.2.1
  all_goals have hfe : cfg.folds[ℓ + 1] = foldOf cfg (ℓ + 1) := by
              simp [foldOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL1]
  · exfalso
    rw [cfc0, eF.2.2.1, hfe, cf78] at hc
    obtain ⟨h1, h6⟩ := hfm
    generalize foldOf cfg (ℓ + 1) = f at hc h1 h6
    interval_cases f <;> simp [BinOp.eval, BitVec.ult] at hc
  · have hre : cfg.logInvRates[ℓ + 1]'(by rw [hOk.2.1]; exact hL1) = rateOf cfg (ℓ + 1) := by
      rw [rateOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hOk.2.1]; exact hL1),
        Option.getD_some]
    have hsl0 : ∀ o, o + 8 ≤ 0x380 → o ≠ 0xe8 →
        (M.setMem (X.at_ 0xe8) (BitVec.ofNat 64 (ℓ + 1))).getMem (X.at_ o) = M.getMem (X.at_ o) :=
      fun o ho hne => MachineState.getMem_setMem_ne fun he => by
        have := congrArg BitVec.toNat he
        rw [Ctx.at_toNat hlo hhi2 (by omega), Ctx.at_toNat hlo hhi2 (by omega)] at this
        omega
    have hk : FrameW (StepW X.env lv (X.regs .x2)) M (M.setMem (X.at_ 0xe8) (BitVec.ofNat 64 (ℓ + 1))) :=
      fun a ha => MachineState.getMem_setMem_ne fun he => ha (.inl (by
        have := congrArg BitVec.toNat he
        rw [Ctx.at_toNat hlo hhi2 (by omega)] at this
        omega))
    have hsub : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ X.live, b ∈ lv := fun b hb => hperm.mem_iff.2 (by
      rcases List.mem_append.1 hb with hb | hb
      exacts [List.mem_append_left _ (List.mem_append_left _ hb), List.mem_append_right _ hb])
    have hkey : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 := by decide
    have he8 : (M.setMem (X.at_ 0xe8) (BitVec.ofNat 64 (ℓ + 1))).getMem (X.at_ 0xe8) = BitVec.ofNat 64 (ℓ + 1) :=
      MachineState.getMem_setMem_eq
    have hpre : prefixP X.logN cfg X.cs (ℓ + 1) = prefixP X.logN cfg X.cs ℓ + levelP X.logN cfg X.cs ℓ := by
      simp only [prefixP, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      omega
    have hat0 : (X.sp + 232#64).toNat = (X.regs .x2).toNat - 0x380 + 0xe8 :=
      Ctx.at_toNat hlo hhi2 (o := 0xe8) (by omega)
    have hx2n := congrArg BitVec.toNat hx2
    have hE8 := fun (r' : Reg → Word) (h2' : r' .x2 = X.sp) => lvParts_e8 (r' := r') (ℓ' := ℓ + 1) hlo F.hae hP hA
      hsub hVF hLc hT hk (fun o ho hne => hsl0 o (hkey o ho) hne) he8 h2' MachineState.code_setMem
    refine k t' _ _ ?_
    refine ⟨⟨hOk', fun g hg => ⟨(hGF g hg).1, fun ml qs qw he =>
        ((hGF g hg).2 ml qs qw he).imp fun k hk => ⟨by omega, hk.2⟩⟩, bV, bS, bR, bF, bA, bG,
      (hE8 _ (Tactic.rf_get_x2 ..)).1,
      (hE8 r h2).2.1,
      ⟨g, lv, Auto.allocAt_setMem hA (Auto.keepA_out hA.1 ⟨by omega, by omega⟩), hperm, hfr, by
        rw [hpre]; simp only [Nat.add_zero] at hhi ⊢; omega⟩,
      (hE8 r h2).2.2⟩,
      .inr ⟨(hsl0 0x78 (by decide) (by decide)).trans (by simpa only [Ctx.at_] using cf78),
        (hsl0 0x80 (by decide) (by decide)).trans (by simpa only [Ctx.at_] using cf80),
        (hsl0 0xc0 (by decide) (by decide)).trans (by simpa only [Ctx.at_] using cfc0)⟩,
      ⟨by simp [Tactic.rf_get_x23], by simp [Tactic.rf_get_x24],
        by simp only [Tactic.rf_get_x25]; simpa only [Ctx.at_] using hVF.2.1.2.1⟩, ⟨?_, ?_⟩,
      by rw [Tactic.rf_get_x27, eF.2.2.1, hfe], by rw [Tactic.rf_get_x16, eR.2.2.1, hre],
      by rw [Tactic.rf_get_x10]; exact (BitVec.ofNat_add (ℓ + 1) 1).symm,
      by rw [Tactic.rf_get_x13, eF.2.2.1, hfe, shl_nat 5 (by omega)]; rfl,
      by rw [Tactic.rf_get_x14, cf80, hOk.2.2.1], by rw [Tactic.rf_get_x9, cf78], ?_,
      by simp only [glued', List.length_append, List.length_singleton, hgl]; omega, hRs, hPRs⟩
    · a14_alg
    · a14_alg
    · rw [hal]
      simp only [aBefore, foldOf, List.getD_eq_getElem?_getD, List.take_add_one, List.sum_append,
        List.getElem?_eq_getElem hOk.2.2.2, Option.toList_some, List.sum_singleton, Option.getD_some]

theorem a14_proof : A14Goal env p i L n need := by
  intro X Q ret top rest cfg sc ℓ s c al R b hH k t' r M hC
  exact a14_r X Q ret top rest cfg sc ℓ s c al R b hH k t' r M hC

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a14_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.a14_proof
