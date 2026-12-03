/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PCheck

  **Part J of `verify_keccak`** (labels 1174 to 1195): `dot(&row, &slices)` and `E::mul` by `multilinear_eval`'s
  value (both write only their stack, `In.keepS`), then the inputs' check: equal limbs join the `Ok` side at 1096
  (`kFinish_check`), unequal ones go to the `Err` at 902 with `x12 = 8` (`mnone_check`, the Model's `none`).

  `dot`'s stop is unreachable (the row and the slices have 64 elements each); no stop reads the budget.

  ## Main results

  * `EVecW.keep`, `Tl.keep`, `In.keepS`: the cuts' facts kept by a callee writing below `sp`

  Not yet here (work paused): `kFinish_check`, `mnone_check` and `check_proof` (`CheckGoal`).
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PSkip
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PErrT
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PFrame
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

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

end Rv64mc.ProofF.Keccak.VerifyKeccak
