import Rv64mcFaithful.ProofF.Whir.StackedOpening.LemmasF
import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA18

/-!
# A19: the residual, the verdict and the final level's drops (labels 1929 to 2053)

`a19_proof` proves `A19Goal`: from C16 the run (`a19_run`) sets up `multilinear_eval(folded[..2^μ], tail)` (the
bounds check to 2110 refuted by `Term`'s `|folded| = 2^μ + f`), calls it (its `Err` at 1941 dead: the lengths are
`2^μ` and `μ`, `mle_some`), multiplies the weight by the residual and compares it with the claim (the verdict word
`Ok` or `20`, `verdict_res`), then goes on at label 1999 to `D1` or `D2` through PA18's `tail1999_ok`. The call's
stop without room is `vsoP`'s (`a19_room`: `finalP` holds `multilinearEvalEP`).

## Main results

* `a19_proof`: `A19Goal`.
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH MultilinearEvalEPre multilinearEvalEP)
open LeanVM.Protocol.Verifier (FoldRound)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

/-- C16's budget: `c15P` and every earlier level's `Subspace::new` and `at`s. -/
abbrev c16P (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) : Nat :=
  c15P X cfg ℓ al + ((prevOf X.logN cfg ℓ).map fun p => subspaceP p.1 p.2).sum

/-! ## The budget -/

/-- **The terminal budget with `multilinear_eval`'s peak is within `vsoP`** (`finalP`'s last term). -/
theorem a19_budget {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ na ng : Nat} {al : List E} (hOk : LvOk X cfg ℓ)
    (hℓ : ℓ = cfg.folds.length - 1) (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) (hna : na ≤ cfg.folds.sum)
    (hng : ng ≤ 2 * (cfg.folds.length - 1)) :
    c16P X cfg ℓ al + grownP na ng + multilinearEvalEP (2 ^ ((X.logN - al.length) % 64)) (X.logN - al.length) ≤
      vsoP X.logN X.rate X.cs := by
  have hgr := grownP_le hna hng
  obtain ⟨hd, hr, -, hl⟩ := hOk
  have hp := prefix_levels (logN := X.logN) (cs := X.cs) hr ℓ hl
  have hge : c16P X cfg ℓ al + multilinearEvalEP (2 ^ ((X.logN - al.length) % 64)) (X.logN - al.length) ≤
      prefixP X.logN cfg X.cs ℓ +
        levelsP X.logN cfg X.cs ((pairsOf cfg).drop ℓ) ℓ (aBefore cfg ℓ) (prevOf X.logN cfg ℓ) := by
    rw [drop_pairs hr hl]
    simp only [levelsP, eq_true hℓ, ↓reduceIte, c16P, c15P, freadsP, hal, finalP]
    omega
  simp only [vsoP, prefixP, baseP, hd, pairsOf] at hp hge ⊢
  linarith

/-- **`multilinear_eval`'s stop without room is the call's**: the bound passed is C16's and the growth. -/
theorem a19_room {X : Ctx} {cfg : Model.WhirConfigRust} {ℓ : Nat} {al : List E} {gl : List Model.GluedClaimRust}
    {m t : Nat} (hOk : LvOk X cfg ℓ) (hℓ : ℓ = cfg.folds.length - 1)
    (hal : al.length = aBefore cfg ℓ + foldOf cfg ℓ) (hgl : gl.length = 2 * ℓ)
    (hm : m = 2 ^ ((X.logN - al.length) % 64)) (ht : t = X.logN - al.length)
    (h : ¬ Room X.env.alloc (X.τ + (c16P X cfg ℓ al + grownP al.length gl.length)) (multilinearEvalEP m t)) :
    ¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) := by
  subst hm ht
  have hb := a19_budget (na := al.length) (ng := gl.length) hOk hℓ hal
    (by rw [hal]; have := aBefore_le_sum cfg (ℓ + 1); rw [aBefore_succ hOk.2.2.2] at this; omega) (by omega)
  unfold Room at h ⊢
  omega

/-! ## The Model -/

/-- **`multilinear_eval` returns `Ok`** on `folded[..2^μ]` and `tail` with C16's lengths. -/
theorem mle_some {mu f : Nat} {folded tail : List E} (hfl : folded.length = 2 ^ (mu % 64) + f)
    (htl : tail.length = mu) (hmu : mu < 64) :
    ∃ v, Model.multilinearEvalRust (folded.take (2 ^ (mu % 64))) tail = some v := by
  subst htl
  rw [Nat.mod_eq_of_lt hmu] at hfl ⊢
  refine ⟨_, Model.multilinearEvalRust_eq _ _ ⟨hmu, ?_⟩⟩
  rw [List.length_take]
  omega

/-- **The residual's run**: `require (weight * residual = claim)` once `multilinear_eval` is `some`. -/
theorem residual_run {mu : Nat} {folded tail : List E} {c w v : E} {t : Model.TState}
    (h : Model.multilinearEvalRust (folded.take (2 ^ (mu % 64))) tail = some v) :
    (residualRest mu folded tail c w).run t = if w * v = c then some ((), t) else none := by
  simp only [residualRest, h]
  rfl

theorem limbs_inj {x y : E} (h : Model.limbs x = Model.limbs y) : x = y := by
  rw [← Model.ofLimbsW_limbs x, h, Model.ofLimbsW_limbs]

/-- **The verdict word** (labels 1986 to 1993): `Ok`'s tag where both limbs agree, else `20`. -/
theorem verdict_word (a b x y : Word) :
    (BinOp.ult.eval 0#64 (a ^^^ x ||| b ^^^ y) + 18446744073709551615#64 ||| 20#64) =
      if a = x ∧ b = y then BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag else 20#64 := by
  have e : ∀ z : Word, BinOp.ult.eval 0#64 z = if z = 0#64 then 0#64 else 1#64 := fun z => by
    simp only [BinOp.eval, BitVec.ult_eq_decide]
    by_cases h : z = 0#64
    · simp [h]
    · have : z.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simp [h']))
      simp [h]; omega
  rw [e]
  by_cases h : a = x ∧ b = y
  · obtain ⟨rfl, rfl⟩ := h
    simp only [BitVec.xor_self, BitVec.or_self, ↓reduceIte, and_self]
    decide
  · have h0 : (a ^^^ x ||| b ^^^ y) ≠ 0#64 := by
      intro h0; apply h; simp only [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff] at h0; exact h0
    rw [ite_eq_right h0, ite_eq_right h]
    decide

/-- **The verdict word is the result** (`Res`): `Ok` with the transcript where `weight * residual = claim`, `20`
where the Model is `none`; no panic. -/
theorem verdict_res {X : Ctx} {M : MachineState} {t' : Model.TState} {w v c' : E}
    (hRun : X.run = if w * v = c' then some ((), t') else none) (hTr : Tr X M t')
    (hNF : ¬ vsoFail X.t X.d X.cs X.regs) :
    Res X (if (Model.limbs (w * v)).1 = (Model.limbs c').1 ∧ (Model.limbs (w * v)).2 = (Model.limbs c').2
      then BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag else 20#64) M := by
  have hiff : ((Model.limbs (w * v)).1 = (Model.limbs c').1 ∧ (Model.limbs (w * v)).2 = (Model.limbs c').2) ↔
      w * v = c' := ⟨fun h => limbs_inj (Prod.ext h.1 h.2), fun h => h ▸ ⟨rfl, rfl⟩⟩
  by_cases h : w * v = c'
  · rw [ite_eq_left (hiff.2 h)]
    rw [ite_eq_left h] at hRun
    exact ⟨fun _ => ⟨t', hRun, hTr⟩, fun h' => absurd rfl h', fun h' => absurd rfl h'⟩
  · rw [ite_eq_right (fun h' => h (hiff.1 h'))]
    rw [ite_eq_right h] at hRun
    exact ⟨fun h' => absurd h' (by decide), fun _ => hRun, fun _ => hNF⟩

/-! ## The state across the calls -/

/-- **The terminal state after `multilinear_eval`** at any budget: its `Result` slot at `sp + 0x2c0` the only frame
slot it writes, the allocator back at `lv` within the bound passed (`eval_keep`'s shape). -/
theorem mle_keep {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {δ : Nat}
    {tail : List E} {c' : E} {t' : Model.TState} {g h' : LHeap} {lv : List Hole} {r regs r' : Reg → Word}
    {M m1 : MachineState} (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hT : TermG X cfg sc ℓ s al rs sub F tail c' δ t' g lv r M)
    (h2r : regs .x2 = X.sp) (h10 : regs .x10 = X.sp + 704#64)
    (hk : ∀ a, ¬ HeapW X.env lv [] (SlotOut GenF.Layouts.ResultE.byteSize) regs M a → m1.getMem a = M.getMem a)
    (hA : AllocAt X.env.alloc m1 h' lv)
    (hpr : PostRel lv [] (X.τ + (δ + grownP al.length s.glued.length)) 0 lv)
    (hc : m1.code = M.code) (h2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e9 : r' .x9 = r .x9)
    (e18 : r' .x18 = r .x18) (e22 : r' .x22 = r .x22) (e24 : r' .x24 = r .x24) (e27 : r' .x27 = r .x27) :
    TermG X cfg sc ℓ s al rs sub F tail c' δ t' h' lv r' m1 ∧
      ∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ 0x2c0 ∨ 0x2d8 ≤ o) → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hsl : ∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ 0x2c0 ∨ 0x2d8 ≤ o) → m1.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho hs => hk _ fun hw => by
      have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
      have e7 : (X.sp + 704#64).toNat = X.sp.toNat + 704 := toNat_add_ofNat (by omega)
      unfold HeapW MayWriteH SlotOut at hw
      rw [h2r, h10] at hw
      simp only [GenF.Layouts.ResultE.byteSize] at hw
      rcases hw with h | h | h | ⟨h1, h3, -⟩ <;> omega
  obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hAt, -, -, hhg, -⟩, -⟩ := id hT
  have hh := hi_post hAt.1 hhg hA.1 hpr hok.2.1
  exact ⟨termG_keep hP hlo hae hT (fun a ha => hk a fun hw => ha (evalW_step hlo hhi h2r h10 hw)) hA
    (by omega) hsl h2 e8 e9 e18 e22 e24 e27 hc, hsl⟩

/-! ## The run -/

set_option rv_sym.heap true in
/-- **From C16 to label 1999**: `multilinear_eval`, `weight * residual`, the verdict word in `x12`. -/
theorem a19_run {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals} {al : List E}
    {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {tail : List E} {c' w : E}
    {t' : Model.TState} {g : LHeap} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hH : Hyp env p i L n need X Q ret top)
    (kT : ∀ r M, T1999 X r M → AtV p i Q ret top rest 3998 r M)
    (hT : TermG X cfg sc ℓ s al rs sub F tail c' (c16P X cfg ℓ al) t' g lv r M)
    (e19 : r .x19 = (Model.limbs w).1) (e20 : r .x20 = (Model.limbs w).2)
    (hRest : Rest X (residualRest (X.logN - al.length) F.folded tail c' w) t')
    (hPRest : PRest X (fun _ => False) t') :
    AtV p i Q ret top rest 3858 r M := by
  obtain ⟨hXe, Fx, hE, hS⟩ := hH
  subst hXe
  obtain ⟨-, -, hℓ, ⟨bRd, bSub, bFo, bQ, bPt, bTl, qc, tc, bV, bS, bR, bF, bA, bG, hOk, -, hV, -, hAt, hperm,
    -, hhi, -, -, -, ⟨hFo, e8⟩, -, -, -, -, hTl⟩, r9, r18, w68, hfl, htl, ⟨w1c8, w1d8⟩, -, w1e0, -, -, -, hal,
    hgl⟩ := id hT
  have hFr := hV.1
  have hp := Fx.hp
  have hL := Fx.hL
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have h2 : r .x2 = X.sp := hFr.1
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hwin : 0x10000000 ≤ X.env.alloc.bottom ∧ X.env.alloc.top ≤ 0x78000000 := ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.2.1⟩
  have hWM : WindowsH X.env top M := hW.after hcode
  have hsum := foldsSum_le hOk
  have hab : al.length ≤ X.logN := by
    have := aBefore_le_sum cfg (ℓ + 1); rw [aBefore_succ hOk.2.2.2] at this; omega
  have hmu : X.logN - al.length < 64 := by omega
  have hsub : ∀ b ∈ bFo ++ bTl, b ∈ lv := fun b hb => hperm.symm.subset (by
    rcases List.mem_append.1 hb with hb | hb <;> simp [hb])
  obtain ⟨sF, kF, aF⟩ := eslice_take_of_body (sp := X.sp) hFo hAt (fun b hb => hsub b (by simp [hb])) hwin
    (k := 2 ^ ((X.logN - al.length) % 64)) (by omega)
  obtain ⟨sT, kT', aT⟩ := eslice_take_of_body (sp := X.sp) hTl hAt (fun b hb => hsub b (by simp [hb])) hwin
    (k := tail.length) le_rfl
  rw [List.take_length] at sT kT' aT
  simp only [Ctx.at_] at aT
  have hMle := Fx.hMle (F.folded.take (2 ^ ((X.logN - al.length) % 64))) tail lv []
    (X.τ + (c16P X cfg ℓ al + grownP al.length s.glued.length))
  have hMul := Fx.hMul
  have hPB := Fx.hPB
  have hmp : 2 ^ ((X.logN - al.length) % 64) < 2 ^ 64 :=
    Nat.pow_lt_pow_right (by norm_num) (Nat.mod_lt _ (by norm_num))
  have hflen : F.folded.length < 2 ^ 64 := by obtain ⟨h1, h2, -⟩ := hFo; omega
  have hl := X.env.layout
  have w1e0' : M.getMem (X.sp + 480#64) = BitVec.ofNat 64 (2 ^ ((X.logN - al.length) % 64)) := w1e0
  have w68' : M.getMem (X.sp + 104#64) = BitVec.ofNat 64 tail.length := w68
  have e704 : (X.sp + 704#64).toNat = X.sp.toNat + 704 := toNat_add_ofNat (by omega)
  have hR := And.intro h2 (And.intro e8 (And.intro r9 (And.intro r18 (And.intro e19 e20))))
  have stash := Stash.mk (And.intro kT <| And.intro hE <| And.intro hS <| And.intro hT <| And.intro hRest <|
    And.intro hPRest <| And.intro hℓ <| And.intro hOk <| And.intro hV <| And.intro hAt <| And.intro hperm <|
    And.intro hhi <| And.intro hFo <| And.intro hTl <| And.intro w68 <| And.intro hfl <| And.intro htl <|
    And.intro w1e0 <| And.intro hal <| And.intro hgl <| And.intro hFr <| And.intro hP <| And.intro hlo <|
    And.intro hhi2 <| And.intro hWM <| And.intro hsum <| And.intro hab <| And.intro hmu <|
    And.intro hsub <| And.intro sF <| And.intro kF <| And.intro aF <| And.intro sT <| And.intro kT' <|
    And.intro aT <| And.intro hmp <| And.intro hflen <| And.intro w1e0' <| And.intro w68' <| And.intro w1c8 <| w1d8)
  clear kT hE hS hT hRest hPRest hℓ hOk hV hAt hperm hhi hFo hTl w68 hfl htl w1e0 hal hgl hFr hP hlo hhi2
    hWM hsum hab hmu hsub sF kF aF sT kT' aT hmp hflen w1e0' w68' w1c8 w1d8
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3998] with [hL] using [hMle, hMul, hPB]
  all_goals obtain ⟨kT, hE, hS, hT, hRest, hPRest, hℓ, hOk, hV, hAt, hperm, hhi, hFo, hTl, w68, hfl, htl, w1e0,
    hal, hgl, hFr, hP, hlo, hhi2, hWM, hsum, hab, hmu, hsub, sF, kF, aF, sT, kT', aT, hmp, hflen, w1e0', w68',
    w1c8, w1d8⟩ := stash.out
  · rw [w1e0', BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmp,
      Nat.mod_eq_of_lt hflen] at hc
    omega
  · exact hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · left; rw [e704]; simp only [GenF.Layouts.ResultE.byteSize]; omega
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [w1e0']; exact sF.1
  · exact sF.2.1.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact sF.2.1.2
  · exact sF.2.2
  · exact kF
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact w68'
  · exact sT.2.1.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact sT.2.1.2
  · exact sT.2.2
  · exact kT'
  · rcases aF with h | h
    · exact .inl h
    · exact .inr (.inr (by rw [e704]; omega))
  · rcases aT with h | h
    · exact .inl h
    · exact .inr (.inr (by rw [e704]; omega))
  · exact ⟨g, hAt, by simp, hhi⟩
  · intro fr st r' m' ⟨h10, hr⟩ ha
    exact hS fr st r' m' ⟨h10, .inl (a19_room hOk hℓ hal hgl (by rw [List.length_take]; omega) htl hr)⟩ ha
  · -- `Ok`: the verdict, to label 1999
    obtain ⟨h', live', hA1, hpr, rfl, hev⟩ := hret2_16
    obtain ⟨v, hv⟩ := mle_some hfl htl hmu
    unfold Rv64mc.ProofF.Shared.Contracts.MultilinearEvalEPost at hev
    rw [hv] at hev
    have hv1 : m2.getMem (X.sp + 712#64) = (Model.limbs v).1 := by
      have := hev.1.2.1
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, GenF.Layouts.ResultE.Ok.f0, BitVec.add_assoc,
        BitVec.reduceAdd] at this
      exact this
    have hv2 : m2.getMem (X.sp + 720#64) = (Model.limbs v).2 := by
      have := hev.1.2.2
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, GenF.Layouts.ResultE.Ok.f0, BitVec.add_assoc]
        at this
      exact this
    obtain ⟨hT1, sl1⟩ := mle_keep hP hlo hhi2 Fx.hae hT (by rfl) (by rfl) hret2_14 hA1 hpr hret2_17 hret2_1
      (hret2_2.trans e8.symm) (hret2_3.trans r9.symm) (hret2_4.trans r18.symm) hret2_8 hret2_10 hret2_13
    have hK2 := mul_keep (r' := r2) hP hlo hhi2 Fx.hae hT1 hret3_14 hret3_18 hret2_1 rfl rfl rfl rfl rfl rfl
    have sl2 := hK2.2
    obtain ⟨-, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTr2, -⟩, -⟩ := hK2.1
    refine kT _ _ ⟨cfg, sc, ℓ, s, al, rs, sub, F, tail, c', _, t', term_of (mul_keep hP hlo hhi2 Fx.hae hT1 hret3_14
      hret3_18 (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x8 ..).trans hret2_2.symm)
      ((Tactic.rf_get_x9 ..).trans hret2_3.symm) ((Tactic.rf_get_x18 ..).trans hret2_4.symm)
      ((Tactic.rf_get_x22 ..).trans hret2_8.symm) ((Tactic.rf_get_x24 ..).trans hret2_10.symm)
      ((Tactic.rf_get_x27 ..).trans hret2_13.symm)).1 le_rfl, ?_, ?_, ?_⟩
    · rw [Tactic.rf_get_x12, show X.sp + 456#64 = X.at_ 0x1c8 from rfl, show X.sp + 472#64 = X.at_ 0x1d8 from rfl,
        sl2 0x1c8 (by omega), sl2 0x1d8 (by omega), sl1 0x1c8 (by omega) (by omega), sl1 0x1d8 (by omega) (by omega),
        w1c8, w1d8, hv1, hv2, Prod.mk.eta, Prod.mk.eta, Model.eMul_eq, verdict_word]
      exact verdict_res (hRest.trans (residual_run hv)) hTr2 fun hf => hPRest.1 hf
    · exact (Tactic.rf_get_x23 ..).trans ((sl2 0x120 (by omega)).trans ((sl1 0x120 (by omega) (by omega)).trans
        hV.2.1.2.2))
    · exact (Tactic.rf_get_x21 ..).trans ((sl1 0xc8 (by omega) (by omega)).symm.trans (sl2 0xc8 (by omega)).symm)
  · -- `Err`: dead, `multilinear_eval` is `Ok`
    obtain ⟨-, -, -, -, -, hev⟩ := hret2_16
    obtain ⟨v, hv⟩ := mle_some hfl htl hmu
    unfold Rv64mc.ProofF.Shared.Contracts.MultilinearEvalEPost at hev
    rw [hv] at hev
    have h0 := hev.1.1
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at h0
    exact (hc h0).elim

/-! ## A19 -/

theorem a19_proof : A19Goal env p i L n need := by
  intro X Q ret top rest cfg sc ℓ s al rs sub F tail c' w hH k1 k2 t' r M hC
  obtain ⟨hT0, ⟨e19, e20⟩, hRest, hPRest⟩ := hC
  obtain ⟨g, lv, hT⟩ := termG_of hT0
  exact a19_run hH (fun r M h => tail1999_ok hH k1 k2 h) hT e19 e20 hRest hPRest

end Rv64mc.ProofF.Whir.StackedOpening

/--
info: 'Rv64mc.ProofF.Whir.StackedOpening.a19_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.a19_proof
