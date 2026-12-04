/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PCheck

  **Part J of `verify_keccak`** (labels 1174 to 1195): `dot(&row, &slices)` and `E::mul` by `multilinear_eval`'s
  value (both write only their stack, `In.keepS`), then the inputs' check: equal limbs join the `Ok` side at 1096
  (`kFinish_check`), unequal ones go to the `Err` at 902 with `x12 = 8` (`mnone_check`, the Model's `none`).

  `dot`'s stop is unreachable (the row and the slices have 64 elements each); no stop reads the budget.

  ## Main results

  * `EVecW.keep`, `Tl.keep`, `In.keepS`: the cuts' facts kept by a callee writing below `sp`
  * `kFinish_check`, `mnone_check`: the rest's value on a checked transcript, the check passed or failed
  * `e902_of`, `ESliceH.of_evecW`, `row_slice`, `in_calls`: the `Err` entry from `In`, the two slices, `In` and
    the slots kept by both calls
  * `check_proof`: `CheckGoal`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PSkip
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PErrT
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PFrame
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

/-! ## The cuts' facts kept by a callee's frame -/

/-- The stack below `sp` is a step's write set. -/
theorem below_dw (X : Ctx) {lv : List Hole} :
    ∀ a, StackW X.env X.sp (fun _ => False) a → Drops.DW X lv a :=
  fun _ h => .inl (h.elim (fun h => StepW.stack h.1 h.2) False.elim)

/-- **A `Vec<E>`'s elements kept**, its block in use. -/
theorem EVecW.keep {X : Ctx} (DG : Drops.Geo X) {g : LHeap} {lv : List Hole} (hg : GhostOk X.env.alloc g lv)
    {cap ptr len : Word} {es : List E} {b : List Hole} (hb : ∀ c ∈ b, c ∈ lv) {W : Word → Prop}
    {M M' : MachineState} (hk : FrameW W M M') (hW : ∀ a, W a → Drops.DW X lv a)
    (h : EVecW M cap ptr len es b) : EVecW M' cap ptr len es b := by
  obtain ⟨hl, hle, hlt, hB, hES⟩ := h
  refine ⟨hl, hle, hlt, hB, elist_frame hES hk fun w h1 h2 hw => ?_⟩
  simp only [List.length_map] at h2
  rcases hB with ⟨h0, -⟩ | ⟨-, c, rfl, hca, hcs⟩
  · omega
  have := le_alignSize (16 * cap.toNat)
  exact DG.notD_blk hg (hb c (by simp)) w (by omega) (by omega) (hW w hw)

/-- **`Tl` kept** by a change in a step's write set below the saved registers. -/
theorem Tl.keep {X : Ctx} (G : Geo X) (DG : Drops.Geo X) {V : Vals} {bS bL bF bC : List Hole} {g : LHeap}
    {lv : List Hole} (hg : GhostOk X.env.alloc g lv) (hb : ∀ c ∈ bC ++ bF ++ bL ++ bS, c ∈ lv)
    {W : Word → Prop} {r r' : Reg → Word} {M M' : MachineState} (h : Tl X V bS bL bF bC r M)
    (hk : FrameW W M M') (hc : M'.code = M.code) (hW : ∀ a, W a → Drops.DW X lv a)
    (hWf : ∀ a, W a → X.Wr a ∧ (a.toNat < X.sp.toNat + 0x9e8 ∨ X.top.toNat ≤ a.toNat) ∧
      (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat))
    (h2 : r' .x2 = X.sp) (h9 : r' .x9 = r .x9) (h20 : r' .x20 = r .x20) (h23 : r' .x23 = r .x23)
    (h27 : r' .x27 = r .x27) : Tl X V bS bL bF bC r' M' := by
  obtain ⟨hFr, hSr, hSB, hL, hF, h70, h100, hC, hSz, e20, e9, e23, e27⟩ := h
  have sl : ∀ o, o < 0xa50 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => DG.slot hk ho hW
  refine ⟨Fr.keep_gen G hFr hk hWf hc h2, ⟨(sl _ (by norm_num)).trans hSr.1, (sl _ (by norm_num)).trans hSr.2⟩,
    DG.segB hk hSB hW, DG.evec hg (fun c hc => hb c (by simp [hc])) hk (by norm_num) hL hW,
    DG.claim hg (fun c hc => hb c (by simp [hc])) hk (by norm_num) hF hW,
    by rw [sl _ (by norm_num), sl _ (by norm_num)]; exact h70, (sl _ (by norm_num)).trans h100,
    DG.claim hg (fun c hc => hb c (by simp [hc])) hk (by norm_num) hC hW, hSz,
    by rw [h20, e20, sl _ (by norm_num)], by rw [h9, e9, sl _ (by norm_num)], h23.trans e23,
    by rw [h27, e27, sl _ (by norm_num)]⟩

/-- **`In` kept** by a callee writing only below `sp`. -/
theorem In.keepS {X : Ctx} (G : Geo X) (DG : Drops.Geo X) {V : Vals} {bs : List Hole} {δ : Nat}
    {t10 : Model.TState} {r : Reg → Word} {M M' : MachineState} (h : In X V bs δ t10 r M)
    (hk : FrameW (StackW X.env X.sp (fun _ => False)) M M') (hc : M'.code = M.code) : In X V bs δ t10 r M' := by
  obtain ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hTl, rfl, hH, hR, hT, hO, h40, h38, hLow, hIs, hRow, hSl, h10⟩ := h
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, -⟩ := hH
  have hg := hat.1
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hW := below_dw X (lv := bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live)
  have hWf : ∀ a, StackW X.env X.sp (fun _ => False) a → X.Wr a ∧
      (a.toNat < X.sp.toNat + 0x9e8 ∨ X.top.toNat ≤ a.toNat) ∧
      (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat) := fun a h =>
    stepW_fr G (h.elim (fun h => StepW.stack h.1 h.2) False.elim)
  have mem : ∀ c ∈ bC ++ bF ++ bL ++ bS, c ∈ bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live := by
    intro c hc
    simp only [List.mem_append] at hc ⊢
    rcases hc with ((h | h) | h) | h <;> simp only [h, true_or, or_true]
  have h2 : r .x2 = X.sp := hTl.1.2.1
  have hSt : X.env.Static M := hTl.1.2.2.2.2.1
  have hTl' : Tl X V bS bL bF bC r M' := Tl.keep G DG hg mem hTl hk hc hW hWf h2 rfl rfl rfl rfl
  have sl : ∀ o, o < 0xa50 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => DG.slot hk ho hW
  have ev : ∀ {cap ptr len : Word} {es : List E} {b : List Hole},
      (∀ c ∈ b, c ∈ bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ++ X.live) → EVecW M cap ptr len es b →
      EVecW M' cap ptr len es b := fun hb h => EVecW.keep DG hg hb hk hW h
  refine ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hTl', rfl,
    ⟨⟨g, allocAt_frame hat hk fun a h => ?_, hhi⟩, hnd, hbs, live_keep G hTl'.1.2.2.2.1⟩, hR,
    tr_keep G hT hk fun a h => ?_, ?_, (sl _ (by norm_num)).trans h40, (sl _ (by norm_num)).trans h38, ?_, ?_,
    elist_frame hRow hk fun w h1 h2 hw => ?_, ?_, (sl _ (by norm_num)).trans h10⟩
  · rcases h with ⟨h1, h2⟩ | h
    · exact keepA_out hat.1 ⟨by omega, by omega⟩
    · exact h.elim
  · rcases h with ⟨h1, h2⟩ | h
    · exact ⟨h1, by omega⟩
    · exact h.elim
  · rw [sl _ (by norm_num), sl _ (by norm_num), sl _ (by norm_num)]
    exact ev (fun c hc => by simp [hc]) hO
  · rw [sl _ (by norm_num)]
    exact ev (fun c hc => by simp [hc]) hLow
  · rw [sl _ (by norm_num)]
    exact ev (fun c hc => by simp [hc]) hIs
  · have := G.at (o := 0x1c0) (by norm_num)
    rcases hw with ⟨-, h⟩ | h
    · omega
    · exact h
  · rw [sl _ (by norm_num), sl _ (by norm_num)]
    exact ev (fun c hc => by simp [hc]) hSl

/-! ## The Model's side of the check -/

/-- `Model.limbs` is injective. -/
theorem limbs_inj' {x y : E} (h : Model.limbs x = Model.limbs y) : x = y := by
  rw [← Model.ofLimbsW_limbs x, h, Model.ofLimbsW_limbs]

/-- An empty check passes. -/
theorem whenChecked_require' {t : Model.TState} (hc : t.checked) :
    (Model.TM.whenChecked (pure ())).run t = some ((), t) := by
  simp [Model.TM.whenChecked, Model.TM.checked, StateT.run, bind, StateT.bind, hc]
  rfl

/-- **The check passed** on a checked transcript: the rest is `some` of the openings. -/
theorem kFinish_check {shape : Model.KeccakShape} {claim : KeccakClaim} {outs : Option (List E × E)}
    {low : List E} {is : List E × List E × E} {slices : List E} {t : Model.TState} (hc : t.checked) {a d : E}
    (ha : Model.multilinearEvalRust claim.mu low = some a) (hd : Model.dotRust is.2.1 slices = some d)
    (he : a * d = is.2.2) :
    (kFinish shape claim outs low is slices).run t =
      some (⟨outs, (low ++ claim.point.take shape.packBits ++ is.1, slices)⟩, t) := by
  refine kFinish_run ?_
  have e : (Model.TM.require (a * d = is.2.2) : Model.TM Unit) = pure () := by
    funext t; simp [Model.TM.require, he]; rfl
  simp only [ha, hd, Model.TM.ofOption, pure_bind, e]
  exact whenChecked_require' hc

/-- **The check failed** on a checked transcript: the Model's `none`, without a panic. -/
theorem mnone_check {X : Ctx} {V : Vals} {t10 : Model.TState} (hK : ContF X V t10) (hc : t10.checked) {a d : E}
    (ha : Model.multilinearEvalRust V.cl.mu V.low = some a) (hd : Model.dotRust V.is.2.1 V.sl = some d)
    (he : a * d ≠ V.is.2.2) : MNone X := by
  refine ⟨hK.1.trans ?_, fun h => hK.2.1 h⟩
  have e : (Model.TM.require (a * d = V.is.2.2) : Model.TM Unit) = Model.TM.fail := by
    funext t; simp [Model.TM.require, he]; rfl
  unfold kFinish
  simp only [ha, hd, Model.TM.ofOption, pure_bind, e]
  simp [Model.TM.whenChecked, Model.TM.checked, Model.TM.fail, StateT.run, bind, StateT.bind, hc]

/-! ## The `Err` entry and the slices -/

/-- A `Vec<E>`'s words, as a drop reads them. -/
theorem evecW_eb {M : MachineState} {cap ptr len : Word} {es : List E} {b : List Hole}
    (h : EVecW M cap ptr len es b) : EB ptr cap b :=
  ⟨by have := h.2.2.1; omega, h.2.2.2.1⟩

/-- **The inputs' `Err` entry** (902) from `In`, with `x12 = 8`. -/
theorem e902_of {X : Ctx} {V : Vals} {bs : List Hole} {δ : Nat} {t10 : Model.TState} {r : Reg → Word}
    {M : MachineState} (h : In X V bs δ t10 r M) (hδ : δ ≤ vkP X.ls) (hMN : MNone X) (h25 : r .x25 = X.res)
    (h12 : r .x12 = 8#64) (h26 : r .x26 = holesA) : E902 X r M := by
  obtain ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hTl, rfl, hH, -, -, hO, -, -, hLow, hIs, -, hSl, -⟩ := h
  obtain ⟨hFr, hSr, hSB, hL, hF, h70, h100, hC, -, e20, e9, e23, -⟩ := hTl
  exact ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, ⟨hFr, hMN, hSr.1, e23⟩, hH.mono hδ,
    ⟨⟨_, hC⟩, ⟨⟨_, hF⟩, h70, h100⟩, ⟨_, hL⟩, hSB⟩, evecW_eb hSl, evecW_eb hIs, evecW_eb hLow, evecW_eb hO,
    e20, e9, h25, .inl h12, h26⟩

/-- **A `Vec<E>` whose buffer is a block in the image's heap is a slice** for any callee. -/
theorem ESliceH.of_evecW {env : EnvH} {sp : Word} {M : MachineState} {cap ptr len : Word} {es : List E}
    {b : List Hole} (h : EVecW M cap ptr len es b) (hae : env.alloc = AllocEnv.image)
    (hb : ∀ c ∈ b, env.alloc.bottom ≤ c.addr ∧ c.addr + c.size ≤ env.alloc.top ∧ c.addr % 8 = 0) :
    ESliceH env sp ptr len es M := by
  obtain ⟨hl, hle, hlt, hB, hES⟩ := h
  refine ⟨hl, hES, ?_⟩
  rcases Nat.eq_zero_or_pos es.length with h0 | hpos
  · exact .inl (List.length_eq_zero_iff.1 h0)
  refine .inr ?_
  rcases hB with ⟨h0, -⟩ | ⟨-, c, rfl, hca, hcs⟩
  · omega
  obtain ⟨hb1, hb2, hb3⟩ := hb c (List.mem_singleton_self c)
  have hsz := le_alignSize (16 * cap.toNat)
  rw [← hcs] at hsz
  have hlay := env.layout
  rw [hae] at hb1 hb2 hlay
  simp only [AllocEnv.image] at hb1 hb2 hlay
  simp only [GenF.Layouts.E.byteSize]
  exact ⟨by rw [← hca]; exact hb3, inWindow_iff.2 (.inl ⟨by omega, by omega⟩), .inl (by omega)⟩

/-- **The row at `sp + 0x1c0`** (64 elements) is a slice for a callee below the frame. -/
theorem row_slice {X : Ctx} (G : Geo X) (hW : WindowsH X.env X.top X.m) {M : MachineState} {xs : List E}
    (h : ES M (X.at_ 0x1c0) xs) (hl : xs.length = 64) : ESliceH X.env X.sp (X.at_ 0x1c0) 64#64 xs M := by
  have hsp := G.sp
  have hlo := G.lo
  have hhi := G.hi
  have hal := G.al
  have hsl := hW.stackLimit_ge
  have t := G.at (o := 0x1c0) (by omega)
  refine ⟨by rw [hl], h, .inr ⟨by omega, inWindow_iff.2 (.inr ⟨?_, ?_⟩), .inr (by omega)⟩⟩
  · omega
  · simp only [GenF.Layouts.E.byteSize, hl]; omega

/-- The product's limbs, `E::mul`'s result on `atLow`'s and `dot`'s limbs. -/
theorem prod_limbs {a d : E} {x10 x11 : Word} (h10 : x10 = (Model.limbs d).1) (h11 : x11 = (Model.limbs d).2) :
    Model.eMul ((Model.limbs a).1, (Model.limbs a).2) (x10, x11) = Model.limbs (a * d) := by
  subst h10 h11
  exact Model.eMul_eq a d

/-- **`In` and the slots the check reads, kept by `dot` and `E::mul`.** -/
theorem in_calls {X : Ctx} (G : Geo X) (DG : Drops.Geo X) {V : Vals} {bs : List Hole} {δ : Nat}
    {t10 : Model.TState} {r : Reg → Word} {M m1 m2 : MachineState} (h : In X V bs δ t10 r M)
    (hk1 : FrameW (StackW X.env X.sp (fun _ => False)) M m1) (hc1 : m1.code = M.code)
    (hk2 : FrameW (StackW X.env X.sp (fun _ => False)) m1 m2) (hc2 : m2.code = m1.code) :
    In X V bs δ t10 r m2 ∧ m2.getMem (X.sp + 16#64) = M.getMem (X.at_ 16) ∧
      m2.getMem (X.sp + 8#64) = M.getMem (X.at_ 8) ∧ m2.getMem (X.sp + 96#64) = X.res := by
  have s : ∀ o, o < 0xa50 → m2.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    (DG.slot hk2 ho (below_dw X (lv := []))).trans (DG.slot hk1 ho (below_dw X (lv := [])))
  obtain ⟨_, _, _, _, _, _, _, _, hTl, -⟩ := id h
  exact ⟨(h.keepS G DG hk1 hc1).keepS G DG hk2 hc2, s _ (by norm_num), s _ (by norm_num),
    (s _ (by norm_num)).trans hTl.2.1.1⟩

/-! ## Part J -/

set_option rv_sym.heap true in
/-- **J**: `dot`, `E::mul`, the inputs' check; to the `Ok` join or the `Err` at 902. -/
theorem check_proof : CheckGoal env p i L n need := by
  intro X Q ret rest V t10 r M he F hE hst hC k96 k02
  obtain ⟨⟨bs, hIn⟩, hck, hK, h8m, ⟨a, ha, h25, h22⟩, h26⟩ := hC
  have G := Geo.of he F hE
  obtain ⟨bS, bL, bF, bC, bO, bLow, bIs, bSl, hTl, hbs, hH, hRN, -, -, -, -, -, -, hRow, hSl, h10m⟩ := id hIn
  have hEnt : Ent X := hTl.1.1
  have DG := Drops.Geo.of he F hEnt
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  have hd := Ctx.depth12 hEnt
  obtain ⟨t9, hRI, -⟩ := id hRN
  have hl1 := (RunI.is_length hd hRI).2
  have hl2 := RunN.sl_length hRN
  obtain ⟨d, hdot⟩ : ∃ d, Model.dotRust V.is.2.1 V.sl = some d := ⟨_, Model.dotRust_eq (by rw [hl1, hl2])⟩
  have htop : 0xa50 ≤ X.top.toNat := top_ge F
  have hp := F.hp
  have hL := F.hL
  have hDt := F.hDt
  have hM := F.hM
  have hwin : WindowsH X.env X.top X.m := F.win
  have hcode : M.code = X.m.code := hTl.1.2.2.2.2.2
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hroom := F.room n.dot (by simp [Needs.all])
  have hroom2 := F.room n.mul (by simp [Needs.all])
  have hal : X.top.toNat % 16 = 0 := F.al
  obtain ⟨⟨g, hat, -⟩, -⟩ := id hH
  have hsl1 := row_slice G hwin hRow hl1
  have hsl2 : ESliceH X.env X.sp (M.getMem (X.at_ 0x20)) (M.getMem (X.at_ 0x18)) V.sl M :=
    ESliceH.of_evecW hSl hae fun c hc => allocAt_block hat (by rw [hbs] at *; simp [hc])
  have h2 : r .x2 = X.sp := hTl.1.2.1
  have hSt : X.env.Static M := hTl.1.2.2.2.2.1
  have hR := And.intro h2 (And.intro h25 (And.intro h22 h26))
  replace hIn : True → In X V bs (vkS1174 X.ls) t10 r M := fun _ => hIn
  replace hsl1 : True → _ := fun _ => hsl1
  replace hsl2 : True → _ := fun _ => hsl2
  replace hK : True → ContF X V t10 := fun _ => hK
  replace G : True → Geo X := fun _ => G
  replace DG : True → Drops.Geo X := fun _ => DG
  clear hTl hH hRN hRI hRow hSl hat hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2192, 1804] with [hL] using [hDt V.is.2.1 V.sl, hM]
  any_goals (first
    | (rw [inWindow_iff, fr_toNat htop (by norm_num)]; omega)
    | (rw [fr_toNat htop (by norm_num)]; omega))
  · rw [sp_toNat htop]; omega
  · exact (hsl1 trivial).1
  · exact (hsl1 trivial).2.1.1
  · exact (hsl1 trivial).2.1.2
  · exact (hsl1 trivial).2.2
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact (hsl2 trivial).1
  · exact (hsl2 trivial).2.1.1
  · exact (hsl2 trivial).2.1.2
  · exact (hsl2 trivial).2.2
  · exact (by rw [sp_toNat htop]; omega : X.sp.toNat % 16 = 0)
  · exact hWM.callee (top' := X.sp) (by rw [sp_toNat htop]; omega)
  · intro fr st r' m' hs _
    exact absurd (hdot.symm.trans hs.2) (by simp)
  · rw [sp_toNat htop]; omega
  · exact (by rw [sp_toNat htop]; omega : X.sp.toNat % 16 = 0)
  · exact (hwin.after (hret1_17.trans hcode)).callee (top' := X.sp) (by rw [sp_toNat htop]; omega)
  all_goals
    obtain ⟨hI2, s16, s8, s96⟩ := in_calls (G trivial) (DG trivial) (hIn trivial) hret1_14 hret1_17 hret2_14
      hret2_18
    obtain ⟨v, hv, h10, h11⟩ := hret1_16
    rw [hdot, Option.some.injEq] at hv
    subst hv
    have hpd := prod_limbs (a := a) h10 h11
  -- `x10` differs from the value's low limb: the `Err`
  · rw [hpd, s16, h10m] at hc
    refine k02 _ _ (e902_of (hI2.regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (vkS_le 25 X.ls)
      (mnone_check (hK trivial) hck ha hdot fun he => hc (by rw [he])) ?_ ?_ ?_)
    · exact (Tactic.rf_get_x2 ..).trans h2.symm
    · exact Tactic.rf_get_x8 ..
    · exact Tactic.rf_get_x9 ..
    · exact Tactic.rf_get_x18 ..
    · exact Tactic.rf_get_x19 ..
    · exact Tactic.rf_get_x20 ..
    · exact Tactic.rf_get_x21 ..
    · exact Tactic.rf_get_x23 ..
    · exact Tactic.rf_get_x24 ..
    · exact Tactic.rf_get_x27 ..
    · exact (Tactic.rf_get_x25 ..).trans s96
    · exact Tactic.rf_get_x12 ..
    · exact Tactic.rf_get_x26 ..
  -- both limbs equal: the `Ok` join
  · rw [hpd, s16, h10m] at hc_1
    rw [hpd, s8, h8m] at hc
    have hOk := ok_of_cont (hK trivial) (kFinish_check hck ha hdot (limbs_inj' (Prod.ext hc_1 hc)))
    refine k96 _ _ ⟨⟨bs, hI2.regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩, hOk.1, hOk.2, ?_, ?_⟩
    · exact (Tactic.rf_get_x2 ..).trans h2.symm
    · exact Tactic.rf_get_x8 ..
    · exact Tactic.rf_get_x9 ..
    · exact Tactic.rf_get_x18 ..
    · exact Tactic.rf_get_x19 ..
    · exact Tactic.rf_get_x20 ..
    · exact Tactic.rf_get_x21 ..
    · exact Tactic.rf_get_x23 ..
    · exact Tactic.rf_get_x24 ..
    · exact Tactic.rf_get_x27 ..
    · exact (Tactic.rf_get_x25 ..).trans s96
    · exact Tactic.rf_get_x26 ..
  -- the high limbs differ: the `Err`
  · rw [hpd, s8, h8m] at hc
    refine k02 _ _ (e902_of (hI2.regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (vkS_le 25 X.ls)
      (mnone_check (hK trivial) hck ha hdot fun he => hc (by rw [he])) ?_ ?_ ?_)
    · exact (Tactic.rf_get_x2 ..).trans h2.symm
    · exact Tactic.rf_get_x8 ..
    · exact Tactic.rf_get_x9 ..
    · exact Tactic.rf_get_x18 ..
    · exact Tactic.rf_get_x19 ..
    · exact Tactic.rf_get_x20 ..
    · exact Tactic.rf_get_x21 ..
    · exact Tactic.rf_get_x23 ..
    · exact Tactic.rf_get_x24 ..
    · exact Tactic.rf_get_x27 ..
    · exact (Tactic.rf_get_x25 ..).trans s96
    · exact Tactic.rf_get_x12 ..
    · exact Tactic.rf_get_x26 ..


end Rv64mc.ProofF.Keccak.VerifyKeccak

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.check_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.check_proof
