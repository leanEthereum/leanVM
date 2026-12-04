/-
  Rv64mcFaithful.ProofF.Whir.NovelEval.P7

  **P7** (labels 444 to 481): term `i` of the dot product, `p * b` as `E * K` by two `clmul` and their reductions
  (`hi >> 63` left out by the code, zero by `hi128_clmul_shr63`), added to the sum; to term `i + 1`, or after the last
  to the sum done.

  ## Main results

  * `p7_proof`
-/

import Rv64mcFaithful.ProofF.Whir.NovelEval.Lemmas
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mc.Model.Extra.Transcript

namespace Rv64mc.ProofF.Whir.NovelEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Heap Rv64mc.Spec.Field
open Rv64mc.ProofF.Auto (keepA_out allocAt_frame)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.NovelEval.Link} {n need : Nat}

/-- A slot of the frame is outside a `clmul`'s write set. -/
theorem not_stackW_at {X : Ctx} (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat) {o : Nat}
    (ho : o < 0x1c0) :
    ¬ StackW X.env X.sp (fun _ => False) (X.at_ o) := by
  have e := fr_toNat (X := X) (by omega) ho
  have e0 := sp_toNat (X := X) (by omega)
  rintro (h | h)
  · simp only [Ctx.at_] at h; omega
  · exact h

/-- **The sum's frame kept** by calls writing only their stack below `sp`. -/
theorem sf_stack {X : Ctx} {need : Nat} {ret top : Word} {k : Nat} {bB : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} (hE : Entry X need ret top) (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat)
    (h : SF X k bB r M) (hf : FrameW (StackW X.env X.sp fun _ => False) M M') (hS : X.env.Static M')
    (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) : SF X k bB r' M' := by
  obtain ⟨hFr, hAr, hSl, hD, hcle, h120, hKB, hHp⟩ := h
  have e0 := sp_toNat (X := X) (by omega)
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hF : FrameW X.Wr M M' := hf.mono fun a h => by
    rcases h with h | h
    · exact .inl ⟨h.1, by omega⟩
    · exact h.elim
  have hk : ∀ o, o < 0x1c0 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hf _ (not_stackW_at hsl ho)
  obtain ⟨g, lv, hA, hp, hf', hhi⟩ := hHp
  have hbH := kbuf_heap hKB hA (fun b hb => hp.mem_iff.2 (List.mem_append_left _ hb))
    (by have := pow_le_capK k; have := Nat.one_le_two_pow (n := k); omega)
  refine ⟨fr_keep hFr hF (fun o _ ho => hk o ho) hS hc h2, ar_keep hE hAr hF, ?_, hD, hcle,
    (hk _ (by omega)).trans h120, ?_, g, lv, allocAt_frame hA hf fun a ha => ?_, hp, hf', hhi⟩
  · obtain ⟨s8, s20, s28⟩ := hSl
    exact ⟨(hk _ (by omega)).trans s8, (hk _ (by omega)).trans s20, (hk _ (by omega)).trans s28⟩
  · rw [hk _ (by omega)]
    exact kbuf_keep hKB fun a h1 h2 => hf _ (by rintro (h | h); exacts [by omega, h])
  · rcases ha with ha | ha
    · exact keepA_out hA.1 ⟨by omega, by omega⟩
    · exact ha.elim

/-- **The sum after one more term**. -/
theorem dotK_succ (X : Ctx) (k i : Nat) (hc : i < X.cs.length) (hb : i < 2 ^ k) :
    dotK X k (i + 1) = dotK X k i + Model.mulKE (X.cs[i]'hc) ((basK X.wk k)[i]'(by rw [basK_length]; exact hb)) := by
  have hl : i < (X.cs.zip (basK X.wk k)).length := by
    simp only [List.length_zip, basK_length]; exact Nat.lt_min.2 ⟨hc, hb⟩
  simp only [dotK, Model.sumRust_eq, LeanVM.Protocol.Verifier.sumE, List.take_add_one, List.getElem?_eq_getElem hl,
    Option.toList_some, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil, List.getElem_zip]

/-- The term's product limb by limb. -/
theorem dotK_limbs (X : Ctx) (k i : Nat) (hc : i < X.cs.length) (hb : i < 2 ^ k) :
    (Model.limbs (dotK X k (i + 1))).1 = (Model.limbs (dotK X k i)).1 ^^^
        Model.baseMul (Model.limbs (X.cs[i]'hc)).1 ((basK X.wk k)[i]'(by rw [basK_length]; exact hb)).toBitVec ∧
      (Model.limbs (dotK X k (i + 1))).2 = (Model.limbs (dotK X k i)).2 ^^^
        Model.baseMul (Model.limbs (X.cs[i]'hc)).2 ((basK X.wk k)[i]'(by rw [basK_length]; exact hb)).toBitVec := by
  rw [dotK_succ X k i hc hb, ← Model.eAdd_eq, Model.mulKE, Model.limbs_ofLimbsW]
  exact ⟨rfl, rfl⟩

/-- The code's spill of a product's high word (`hi >> 63` left out). -/
def spl (h : Word) : Word := h >>> 60 ^^^ h >>> 61 ^^^ h

/-- `reduce` of a carry-less product as the code computes it. -/
theorem red_code (a b : Word) : Model.baseMul a b = lo128 (Model.clmul a b) ^^^ spl (hi128 (Model.clmul a b)) ^^^
    spl (hi128 (Model.clmul a b)) <<< 1 ^^^ spl (hi128 (Model.clmul a b)) <<< 3 ^^^
      spl (hi128 (Model.clmul a b)) <<< 4 := by
  have e : hi128 (Model.clmul a b) ^^^ (hi128 (Model.clmul a b) >>> 61 ^^^ hi128 (Model.clmul a b) >>> 60) =
      spl (hi128 (Model.clmul a b)) := by simp only [spl]; ac_rfl
  simp only [Model.baseMul, reduce_eq_reduce64, reduce64, hi128_clmul_shr63, BitVec.zero_xor, e]

set_option rv_sym.heap true in
theorem p7_proof : P7Goal env p i L n need := by
  intro X Q ret top rest k i' bB ⟨hXe, F, hE, hS⟩ k6 k7 r M hN
  obtain ⟨hSF, hi, h21, h20, h23, h24, h25⟩ := hN
  obtain ⟨hFr, hAr, -, -, hcle, -, hKB, hHp⟩ := id hSF
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h2 := hFr.1
  have hp := F.hp
  have hL := F.hL
  have hx2 := hE.x2
  have hwin : WindowsH X.env top X.m := hE.win
  have hwin2 : WindowsH X.env (X.regs .x2) X.m := by rw [hx2]; exact hwin
  have htop : 0x1c0 ≤ (X.regs .x2).toNat := hx2 ▸ top_ge F
  have hroom := F.room
  have hal := F.al
  rw [← hXe, ← hx2] at hroom
  rw [← hx2] at hal
  have hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat := by omega
  have hwf := hwin2.winFacts
  unfold WinFacts at hwf
  -- the basis in the heap, the coefficients in a window
  have hpk := pow_le_capK k
  obtain ⟨g, lv, hA, hsub, -⟩ := hHp.own
  obtain ⟨hb1, hb2, hb3⟩ := kbuf_heap hKB hA hsub (by have := Nat.one_le_two_pow (n := k); omega)
  have hcnt := count_lt hE
  have hcw : (X.regs .x10).toNat % 8 = 0 ∧ inWindow (X.regs .x10) (GenF.Layouts.E.byteSize * X.cs.length) = true := by
    rcases hE.pre.1.2.2 with h | ⟨h1, h2, -⟩
    · exact absurd hi (by simp [Ctx.count, h])
    · exact ⟨h1, h2⟩
  rw [inWindow_iff, eb16] at hcw
  have hik : i' < 2 ^ k := by omega
  have tb : (M.getMem (X.at_ 248) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * i')).toNat =
      (M.getMem (X.at_ 248)).toNat + 8 * i' := by rw [kb8, add_toNat (by omega)]
  have ta1 : (X.regs .x10 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * i' + 8)).toNat =
      (X.regs .x10).toNat + 16 * i' + 8 := by rw [eb16, add_toNat (by omega)]; omega
  have ta0 : (X.regs .x10 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * i' + 8) + 18446744073709551608#64).toNat =
      (X.regs .x10).toNat + 16 * i' := by
    rw [BitVec.toNat_add, ta1]; simp only [BitVec.toNat_ofNat]; omega
  -- the term's words
  have hi' : i' < X.cs.length := hi
  obtain ⟨e0, e1⟩ := hAr.1.2 i' (by simp only [List.length_map]; exact hi)
  simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, List.getElem_map] at e0 e1
  have hm0 : M.getMem (X.regs .x10 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * i' + 8) + 18446744073709551608#64) =
      (Model.limbs (X.cs[i']'hi')).1 := by
    have ea : X.regs .x10 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * i' + 8) + 18446744073709551608#64 =
        X.regs .x10 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * i') + 0#64 := by
      rw [BitVec.add_zero]; apply BitVec.eq_of_toNat_eq; rw [ta0, eb16, add_toNat (by omega)]
    rw [ea]; exact e0
  have hm1 : M.getMem (X.regs .x10 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * i' + 8)) =
      (Model.limbs (X.cs[i']'hi')).2 := by
    have ea : X.regs .x10 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * i' + 8) =
        X.regs .x10 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * i') + 8#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [ta1, add_toNat (by rw [eb16, add_toNat (by omega)]; omega), eb16, add_toNat (by omega)]
    rw [ea]; exact e1
  have hmb : M.getMem (M.getMem (X.at_ 248) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * i')) =
      ((basK X.wk k)[i']'(by rw [basK_length]; exact hik)).toBitVec := by
    rw [hKB.2.2.2 i' (by rw [basW_length]; exact hik) hik]
    simp only [basW, List.getElem_map]
  have hv := dotK_limbs X k i' hi' hik
  rw [← hm0, ← hmb] at hv
  rw [← hm1] at hv
  unfold AtV at k6 k7 ⊢
  have hR := And.intro h2 (And.intro h21 (And.intro h20 (And.intro h23 (And.intro h24 h25))))
  rv_introT hR
  rv_symTH hp stop [888, 964] with [hL] using [hXe ▸ F.hC, hXe ▸ F.hC]
  · rw [tb]; omega
  · rw [sp_toNat htop]; omega
  · exact hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [Tactic.rf_get_x2, sp_toNat htop]; omega
  · exact (hwin2.after hcode).callee (by rw [Tactic.rf_get_x2, sp_toNat htop]; omega)
  · rw [sp_toNat htop]; omega
  · rw [Tactic.rf_get_x2, sp_toNat htop]; omega
  · exact (hwin2.after (hret1_18.trans hcode)).callee (by rw [Tactic.rf_get_x2, sp_toNat htop]; omega)
  all_goals have hf : FrameW (StackW X.env X.sp fun _ => False) M m2 := FrameW.trans hret1_14 hret2_14 fun _ h => h
  all_goals have hsf := sf_stack hE hsl hSF hf hret2_15 (hret2_18.trans hret1_18) (r' := Tactic.rf (r2 .x0) (r2 .x1)
    X.sp (r2 .x3) (r2 .x4) (r2 .x5) (r2 .x6) (r2 .x7) (r2 .x8) (r2 .x9) (r2 .x10) (r2 .x11) (r2 .x12) (r2 .x13)
    (r2 .x14) (r2 .x15) (r2 .x16) (r2 .x17) (r2 .x18) (r2 .x19) (r2 .x20) (r2 .x21) (r2 .x22) (r2 .x23) (r2 .x24)
    (r2 .x25) (r2 .x26) (r2 .x27) (r2 .x28) (r2 .x29) (r2 .x30) (r2 .x31)) rfl
  all_goals have h248 : m2.getMem (X.at_ 248) = M.getMem (X.at_ 248) := hf _ (not_stackW_at hsl (by omega))
  · -- term `i' + 1`
    have hne : i' + 1 ≠ X.count := fun h => hc (by
      rw [← h]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, kb8]; omega)
    refine k6 _ _ ⟨hsf, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Tactic.rf_get_x21, hv.1, red_code, spl]; ac_rfl
    · rw [Tactic.rf_get_x20, hv.2, red_code, spl]; ac_rfl
    · rw [Tactic.rf_get_x23]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, eb16]; omega
    · rw [Tactic.rf_get_x24, h248]
    · rw [Tactic.rf_get_x25, h248]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, kb8]; omega
  · -- the sum done
    have heq : i' + 1 = X.count := by
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, kb8] at this; omega
    refine k7 _ _ ⟨hsf, ?_, ?_⟩
    · rw [Tactic.rf_get_x21, ← heq, hv.1, red_code, spl]; ac_rfl
    · rw [Tactic.rf_get_x20, ← heq, hv.2, red_code, spl]; ac_rfl

end Rv64mc.ProofF.Whir.NovelEval

/-- info: 'Rv64mc.ProofF.Whir.NovelEval.p7_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.NovelEval.p7_proof
