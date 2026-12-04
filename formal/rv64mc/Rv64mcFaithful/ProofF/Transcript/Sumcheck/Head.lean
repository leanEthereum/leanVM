/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.Head

  **`sumcheck`'s round head** (labels 72 to 74): equality `k`'s tag loaded and stored at `0x70`, then the dispatch:
  `1` (a `Some`) on to label 75 (`HdS`), `0` (a `None`) to label 218 (`HdN`). Also what the round's parts 2 and 3
  share: the equalities' words as the code reads them (`eq_word`), and a round's cut through stores to the frame's
  local words (`cut_loc`).

  ## Main definitions

  * `Hd`: round `k`'s head with its tag at `0x70`; `HdS`, `HdN`: its two arms

  ## Main results

  * `eq_word`, `eq_tag`, `cut_loc`, `head_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Latch

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open LeanVM.Parameters (E)

variable {X : Ctx} {need : Nat}

/-- **Equality `k`'s words** at offsets `o ≤ 16`: as numbers, in a window, 8-aligned. -/
theorem eq_word {r : Reg → Word} {M : MachineState} (F : Fr X r M) {k : Nat} (hk : k < X.n) {o : Nat} (ho : o ≤ 16)
    (h8o : o % 8 = 0) :
    (X.eqAt k + BitVec.ofNat 64 o).toNat = (X.regs .x15).toNat + 24 * k + o ∧
      inWindow (X.eqAt k + BitVec.ofNat 64 o) 8 = true ∧ (X.eqAt k + BitVec.ofNat 64 o).toNat % 8 = 0 := by
  have hP := F.1
  have hw := (eqs_win hP).resolve_left (by omega)
  obtain ⟨-, -, -, -, -, -, ⟨hR, -⟩, hal, -⟩ := hP
  have hne : X.eqs ≠ [] := fun h => by unfold Ctx.n at hk; rw [h] at hk; simp at hk
  have h8 := hal.resolve_left hne
  simp only [GenF.Layouts.OptionE.byteSize] at hR
  rcases hR with h | ⟨h, -⟩
  · unfold Ctx.n at hk; omega
  have e : (X.eqAt k + BitVec.ofNat 64 o).toNat = (X.regs .x15).toNat + 24 * k + o := by
    unfold Ctx.eqAt
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have h15 : (X.regs .x15).toNat / 8 * 8 = (X.regs .x15).toNat := by omega
  rw [h15, inWindow_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  unfold Ctx.n at hk
  refine ⟨e, ?_, ?_⟩
  · rw [inWindow_iff, e]
    rcases h with h | h <;> [left; right] <;> constructor <;> omega
  · rw [e]; omega

/-- **Equality `k`'s tag word** (`0` or `1`, `OptEAtH`), its limbs for a `Some`. -/
theorem eq_tag {M : MachineState} (hE : Eqs X M) {k : Nat} (hk : k < X.n) :
    M.getMem (X.eqAt k) = BitVec.ofNat 64 (X.tag k) ∧
      ∀ f, X.e k = some f → M.getMem (X.eqAt k + 8#64) = (Model.limbs f).1 ∧
        M.getMem (X.eqAt k + 16#64) = (Model.limbs f).2 := by
  have h := hE k hk
  rw [← e_eq hk] at h
  unfold Ctx.tag
  cases he : X.e k with
  | none =>
    rw [he] at h
    refine ⟨by simpa [OptEAtH, GenF.Layouts.OptionE.tagOffset, GenF.Layouts.OptionE.None.tag] using h,
      fun f hf => ?_⟩
    cases hf
  | some f =>
    rw [he] at h
    simp only [Option.map, OptEAtH, EAtH] at h
    obtain ⟨h0, h1, h2⟩ := h
    refine ⟨by simpa [GenF.Layouts.OptionE.tagOffset, GenF.Layouts.OptionE.Some.tag] using h0, fun f' hf => ?_⟩
    cases hf
    simp only [GenF.Layouts.OptionE.Some.f0, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_assoc,
      BitVec.reduceAdd] at h1 h2
    exact ⟨h1, h2⟩

/-- **A round's cut through stores to the frame's local words** missing the fixed words and the point's slots. -/
theorem cut_loc (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {k : Nat} {pt : List E} {c : E}
    {tk : Model.TState} {Q : Word} {r r' : Reg → Word} {M M' : MachineState} (hLp : Loop X k pt c tk Q r M)
    (hH : Hp X Q M) (T : Tr X tk M) (hf : FrameW (Loc X) M M') (hc : M'.code = M.code) (hR : Rg X k r')
    (r2 : r' .x2 = X.sp)
    (hs : ∀ o, o < 0x150 → o ∈ [0x0, 0x8, 0x10, 0x18, 0x20, 0x28, 0x30, 0x38, 0x58, 0x60, 0x68, 0x88, 0x90] →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o)) :
    Loop X k pt c tk Q r' M' ∧ Hp X Q M' ∧ Tr X tk M' := by
  obtain ⟨F, hE, hX, -, hk, hAc, ⟨p60, p90, p88, hlen, hel, hin, hnl⟩⟩ := hLp
  obtain ⟨g, hA, hhi⟩ := hH
  obtain ⟨x0, x8, x10, x18, x20, x28, x30, x38, x58, x68⟩ := hX
  refine ⟨⟨Fr.loc O F hf hc r2, eqs_keep F.1 (fun y h1 h2 => hf y fun h =>
      eqsU_lv F hA.1 (fun b hb => List.mem_cons_of_mem _ hb) y h1 h2 (loc_wrU O F h)) hE,
    ⟨(hs _ (by decide) (by simp)).trans x0, (hs _ (by decide) (by simp)).trans x8,
      (hs _ (by decide) (by simp)).trans x10, (hs _ (by decide) (by simp)).trans x18,
      (hs _ (by decide) (by simp)).trans x20, (hs _ (by decide) (by simp)).trans x28,
      (hs _ (by decide) (by simp)).trans x30, (hs _ (by decide) (by simp)).trans x38,
      (hs _ (by decide) (by simp)).trans x58, (hs _ (by decide) (by simp)).trans x68⟩, hR, hk, hAc,
    ⟨(hs _ (by decide) (by simp)).trans p60, (hs _ (by decide) (by simp)).trans p90,
      (hs _ (by decide) (by simp)).trans p88, hlen, fun j hj => ?_, hin, hnl⟩⟩,
    ⟨g, allocAt_loc O hA hf, hhi⟩, Tr.loc O C T hf⟩
  have hin' := hin
  unfold InHeapB Ctx.pb at hin'
  simp only [GenF.Layouts.E.byteSize] at hin'
  have := le_alignSize (16 * X.n)
  have := O.sp_toNat; have := O.room'
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have ej : ∀ o, o ≤ 8 → (Q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o).toNat = Q.toNat + 16 * j + o :=
    fun o ho => by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have he := hel j hj
  unfold EAtH at he ⊢
  simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1] at he ⊢
  refine ⟨(hf _ fun h => ?_).trans he.1, (hf _ fun h => ?_).trans he.2⟩ <;> unfold Loc at h
  · rw [ej 0 (by omega)] at h; omega
  · rw [ej 8 (by omega)] at h; omega

/-- **Round `k`'s head with its tag at `0x70`** (label 75 or 218): `Rd k`, the tag in `s0` and at `0x70`. -/
def Hd (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q, Loop X k pt c tk Q r M ∧ Hp X Q M ∧ Tr X tk M ∧
    M.getMem (X.at_ 0x78) = (Model.limbs c).1 ∧ M.getMem (X.at_ 0x80) = (Model.limbs c).2 ∧
    M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k) ∧ r .x8 = BitVec.ofNat 64 (X.tag k)

/-- The `Some` arm (label 75): equality `k` is `f`. -/
def HdS (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ f, X.e k = some f ∧ Hd X k r M

/-- The `None` arm (label 218). -/
def HdN (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  X.e k = none ∧ Hd X k r M

theorem tag_ne_one {k : Nat} (h : X.e k = none) : BitVec.ofNat 64 (X.tag k) ≠ 1#64 := by
  unfold Ctx.tag; rw [h]; decide

/-- **`Hd` after the tag's store** at `0x70`. -/
theorem hd_of (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {k : Nat} {pt : List E} {c : E}
    {tk : Model.TState} {Q : Word} {r r' : Reg → Word} {M : MachineState} (hLp : Loop X k pt c tk Q r M)
    (hH : Hp X Q M) (T : Tr X tk M) (h78 : M.getMem (X.at_ 0x78) = (Model.limbs c).1)
    (h80 : M.getMem (X.at_ 0x80) = (Model.limbs c).2) (hR : Rg X k r') (r2 : r' .x2 = X.sp)
    (r8 : r' .x8 = BitVec.ofNat 64 (X.tag k)) :
    Hd X k r' (M.setMem (X.at_ 0x70) (BitVec.ofNat 64 (X.tag k))) := by
  obtain ⟨hL1, hH1, T1⟩ := cut_loc O C hLp hH T ((FrameW.refl _ M).setMem (loc_at O (o := 0x70) (by decide)))
    (by simp only [MachineState.code_setMem]) hR r2
    (fun o ho hm => MachineState.getMem_setMem_ne (at_ne O ho (by decide) (by simp at hm; omega)))
  exact ⟨pt, c, tk, Q, hL1, hH1, T1,
    (MachineState.getMem_setMem_ne (at_ne O (by decide) (by decide) (by decide))).trans h78,
    (MachineState.getMem_setMem_ne (at_ne O (by decide) (by decide) (by decide))).trans h80,
    MachineState.getMem_setMem_eq .., r8⟩

set_option rv_sym.heap true in
/-- **The round's head** (labels 72 to 74): the tag stored, to `HdS` or `HdN`. -/
theorem head_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {k : Nat} {Q : State rvIsa → Prop}
    {rest : List Frame} (hS : ∀ R M, HdS X k R M → At X p i Q rest 150 R M)
    (hN : ∀ R M, HdN X k R M → At X p i Q rest 436 R M)
    {R : Reg → Word} {M : MachineState} (h : Rd X k R M) : At X p i Q rest 144 R M := by
  obtain ⟨pt, c, tk, Qp, hLp, hH, T, h78, h80⟩ := h
  have F := hLp.1
  have hk := hLp.2.2.2.2.1
  obtain ⟨r18, r19, r20, r21, r22, r24, r26, r27⟩ := id hLp.2.2.2.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  obtain ⟨-, hw0, ha0⟩ := eq_word F hk (o := 0) (by omega) rfl
  simp only [BitVec.add_zero] at hw0 ha0
  obtain ⟨ht, -⟩ := eq_tag hLp.2.1 hk
  unfold At
  rv_introT hx2
  rv_symTH hp stop [150, 436]
  · rw [r26]; exact hw0
  all_goals
    rw [r26, ht] at hc ⊢
    rw [at_lit X (o := 0x70) (k := 18446744073709551392) rfl]
  · -- not `1`: a `None`
    apply hN
    refine ⟨?_, hd_of O C hLp hH T h78 h80 ⟨r18, r19, r20, r21, r22, r24, (by rfl), r27⟩ (by rfl) (by rfl)⟩
    cases he : X.e k with
    | none => rfl
    | some f => exact absurd (by rw [r20]; unfold Ctx.tag; rw [he]; rfl) hc
  · obtain ⟨f, hf⟩ : ∃ f, X.e k = some f := by
      cases he : X.e k with
      | none => exact absurd (by rw [r20] at hc; exact hc) (tag_ne_one he)
      | some f => exact ⟨f, rfl⟩
    apply hS
    exact ⟨f, hf, hd_of O C hLp hH T h78 h80 ⟨r18, r19, r20, r21, r22, r24, (by rfl), r27⟩ (by rfl) (by rfl)⟩

end Rv64mc.ProofF.Transcript.Sumcheck
