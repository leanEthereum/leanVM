/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmFin

  **`table_sumcheck`'s terminal loop, end of a table** (labels 1337 to 1369, 1191 to 1234): from `TV k` (label 1337)
  through `tm_mul` (the weight times the summand plus the values' `dot`), `tm_free` (the values' buffer freed, when
  there is one) and `tm_red` (the reduction into the terminal) to `TM (k + 1)` at label 1235, or to label 1408 after
  the last table.

  ## Main results

  * `limbs_term`, `tm_fin`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmVals

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared.Contracts (ClmulC)
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **The terminal's step in limbs**: `a + w · (s + v)` as the code computes it, the sum's limbs `v`'s first. -/
theorem limbs_term (a w s v : E) : Model.limbs (a + w * (s + v)) =
    ((Model.limbs a).1 ^^^ (Model.eMul (Model.limbs w) ((Model.limbs v).1 ^^^ (Model.limbs s).1,
      (Model.limbs v).2 ^^^ (Model.limbs s).2)).1,
     (Model.limbs a).2 ^^^ (Model.eMul (Model.limbs w) ((Model.limbs v).1 ^^^ (Model.limbs s).1,
      (Model.limbs v).2 ^^^ (Model.limbs s).2)).2) := by
  have h1 : ((Model.limbs v).1 ^^^ (Model.limbs s).1, (Model.limbs v).2 ^^^ (Model.limbs s).2) =
      Model.limbs (s + v) := by
    rw [← Model.eAdd_eq, Model.eAdd, BitVec.xor_comm (Model.limbs v).1, BitVec.xor_comm (Model.limbs v).2]
  rw [h1, Model.eMul_eq, ← Model.eAdd_eq, Model.eAdd]

/-- **Labels 1337 to 1369 and 1191 to 1234**: from `TV k` through the product, the values' free and the reduction to
`TM (k + 1)` at label 1235, or to label 1408 after the last table with the terminal `tacc c (k + 1)`. -/
theorem tm_fin (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_9.addr = 0xa0002008#64) {nDe nCl : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nDe)
    (hCl : ClmulC env p L.clmul.idx nCl)
    (hroomDe : env.stackLimit.toNat + 0x240 + nDe ≤ top.toNat)
    (hroomCl : env.stackLimit.toNat + 0x240 + nCl ≤ top.toNat)
    {Out : Word → Prop} {live : List Hole} {regs : Reg → Word} {m : MachineState} {c : Tf}
    (hc : TmH env top Out live c) (hx2 : regs .x2 = top) {k : Nat} (hk : k < c.X.length) {v : E}
    (hv : Model.dotRust c.fps (vals c k hk) = some v) {r : Reg → Word} {M : MachineState}
    (hT : TV env Out live top ret regs m c k hk v r M)
    (hnext : ∀ r' M', k + 1 < c.X.length → TM env Out live top ret regs m c (k + 1) r' M' →
      At p i Q ret top rest 2470 r' M')
    (hdone : ∀ r' M', k + 1 = c.X.length → r' .x2 = top + 18446744073709551040#64 →
      r' .x16 = (Model.limbs (tacc c (k + 1)).1).1 → r' .x15 = (Model.limbs (tacc c (k + 1)).1).2 →
      r' .x21 = c.A30 → Mx env Out live c.lv0 (ttau c (k + 1)) top ret regs m M' → Kt env top Out c M' →
      At p i Q ret top rest 2816 r' M') :
    At p i Q ret top rest 2674 r M := by
  obtain ⟨r2, r24, r27, r18, r25, r26, r10, r11, r9, r19, hM0, hM1, hK, s0, s1, s2⟩ := hT
  have hlay := env.layout
  have hr := hc.room
  have hz := hc.z58
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have t424 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
  have t432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
  have t440 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have hWS : WindowsH env top M ∧ env.Static M := by
    rcases Nat.eq_zero_or_pos c.X[k].1.2.length with h | h
    · exact ⟨(hM0 h).2.2.2.2.1, (hM0 h).2.2.2.1⟩
    · exact ⟨(hM1 h).2.2.2.2.2.1, (hM1 h).2.2.2.2.1⟩
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWS.1
  have hcn := (hc.rd M hK hWS.2).fm k hk
  have hc64 : c.X[k].1.2.length < 2 ^ 64 := by omega
  -- the Model's step
  have hvd : v = dot c.fps (vals c k hk) := Model.dotRust_some hv
  have hacc := tacc_succ c hk
  have hlt : Model.limbs (tacc c (k + 1)).1 =
      ((Model.limbs (tacc c k).1).1 ^^^ (Model.eMul (Model.limbs c.X[k].2) ((Model.limbs v).1 ^^^
        (Model.limbs (summ c k hk)).1, (Model.limbs v).2 ^^^ (Model.limbs (summ c k hk)).2)).1,
       (Model.limbs (tacc c k).1).2 ^^^ (Model.eMul (Model.limbs c.X[k].2) ((Model.limbs v).1 ^^^
        (Model.limbs (summ c k hk)).1, (Model.limbs v).2 ^^^ (Model.limbs (summ c k hk)).2)).2) := by
    rw [hacc, hvd]
    exact limbs_term (tacc c k).1 c.X[k].2 (summ c k hk) (dot c.fps (vals c k hk))
  have hcur : (tacc c (k + 1)).2 = (tacc c k).2 + c.X[k].1.1.1.nConstraints := by rw [hacc]; rfl
  refine tm_mul hp hL hCl hWS.1 hroomCl hc.h16 hWS.2 (w := Model.limbs c.X[k].2) (f := Model.limbs v)
    (c := Model.limbs (summ c k hk)) r2 r10 r11 r27 r18 r25 r26 ?_
  intro r4 M4 g2 g22 g27 g18 g21 g25 g26 g24 g9 g19 g20 hup hfr hst4 hcode4
  have hup' : ∀ y : Word, top.toNat - 576 ≤ y.toNat → M4.getMem y = M.getMem y := fun y hy =>
    hup y (by rw [BitVec.le_def, t040]; exact hy)
  have hkeep4 : ∀ y : Word, ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 104) →
      M4.getMem y = M.getMem y := fun y hy => hfr y fun ⟨h1, h2⟩ => hy ⟨h1, by omega⟩
  have hK4 : Kt env top Out c M4 := hK.trans fun y hy => hfr y fun h => hy (.inl (.inl (.inl h)))
  -- the reduction, from memory `M5` kept by the loop
  have hred : ∀ (r5 : Reg → Word) (M5 : MachineState), Mx env Out live c.lv0 (ttau c (k + 1)) top ret regs m M5 →
      Kt env top Out c M5 → (∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat →
        ¬ (top.toNat - 168 ≤ y.toNat ∧ y.toNat < top.toNat - 144) → M5.getMem y = M4.getMem y) →
      r5 .x2 = top + 18446744073709551040#64 → r5 .x22 = r4 .x22 → r5 .x27 = r4 .x27 → r5 .x18 = r4 .x18 →
      r5 .x21 = r4 .x21 → r5 .x25 = r4 .x25 → r5 .x26 = r4 .x26 → r5 .x24 = r4 .x24 →
      At p i Q ret top rest 2382 r5 M5 := by
    intro r5 M5 hMx5 hK5 hf5 h2 h22 h27 h18 h21 h25 h26 h24
    have R5 := hc.rd M5 hK5 hMx5.2.2.2.1
    refine tm_red hp hMx5.2.2.2.2.1 (by omega) hc.h16 (w := Model.limbs c.X[k].2)
      (s := ((Model.limbs v).1 ^^^ (Model.limbs (summ c k hk)).1, (Model.limbs v).2 ^^^ (Model.limbs (summ c k hk)).2))
      (t := Model.limbs (tacc c k).1) (by omega) hk h2 (by rw [h22, g22]) (by rw [h27, g27]) (by rw [h18, g18])
      (by rw [h21, g21]) (by rw [h25, g25]) (by rw [h26, g26]) (by rw [h24, g24, r24])
      (by rw [hf5 _ (by omega) (by omega) (by omega), hup' _ (by omega), s1])
      (by rw [hf5 _ (by omega) (by omega) (by omega), hup' _ (by omega), s2])
      (by rw [hf5 _ (by omega) (by omega) (by omega), hup' _ (by omega), s0]) R5.mA R5.mZ ?_
    intro r' x2 x24 x16 x15 x10 x21
    refine ⟨fun hlt' => hnext r' M5 hlt' ⟨x2, x24, by rw [x10, hcur], by rw [x16, hlt], by rw [x15, hlt], hMx5,
      hK5⟩, fun heq => hdone r' M5 heq x2 (by rw [x16, hlt]) (by rw [x15, hlt]) x21 hMx5 hK5⟩
  refine ⟨fun h9 => ?_, fun h9 => ?_⟩
  · -- no form: no buffer to free
    have hc0 : c.X[k].1.2.length = 0 := by
      rw [r9] at h9
      have := congrArg BitVec.toNat h9
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64] at this
      exact this
    refine hred r4 M4 ?_ hK4 (fun _ _ _ _ => rfl) g2 rfl rfl rfl rfl rfl rfl rfl
    rw [ttau_succ c hk]
    exact (hM0 hc0).keep hx2 (by omega) hkeep4 hst4 hcode4
  · -- the values' buffer freed
    have hcp : 0 < c.X[k].1.2.length := by
      rcases Nat.eq_zero_or_pos c.X[k].1.2.length with h | h
      · rw [r9, h] at h9; exact absurd rfl h9
      · exact h
    obtain ⟨hvb, hMx1⟩ := hM1 hcp
    have hMx4 := hMx1.keep hx2 (by omega) hkeep4 hst4 hcode4
    have e19 : (r4 .x19).toNat = 16 * c.X[k].1.2.length := by
      rw [g19, r19, ofNat_shl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Nat.reducePow]; omega)]
      simp only [Nat.reducePow]; omega
    obtain ⟨i1, -⟩ := imgFacts hae
    have hA9 : L.d_ALLOCATOR_9.hi + L.d_ALLOCATOR_9.lo = 0xa0002008#64 := hL.d_ALLOCATOR_9.trans hDA
    have eA : (L.d_ALLOCATOR_9.hi + L.d_ALLOCATOR_9.lo).toNat = env.alloc.heap := by rw [hA9, i1]; rfl
    have hs0 : 0 < env.alloc.statSize := by
      have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
    refine tm_free hp hL hae hDA hDe hroomDe hc.h16 hMx4 hx2 (fun b hb => List.mem_cons_of_mem _ (hc.hl0 b hb))
      (fun y hy => (hc.hOs y hy).1) g2 (by rw [e19, g20]; exact List.mem_cons_self ..)
      (by rw [e19, g20]; exact fun h => hvb (hc.hl0 _ h)) ?_
    intro r5 M5 x2 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 hMx5 hk5
    rw [e19, g20, List.erase_cons_head] at hMx5 hk5
    have hK5 : ∀ y : Word, ¬ YT env top c.lv0 y → M5.getMem y = M4.getMem y := fun y hy =>
      hk5 y (fun e => hy (.inl (.inr (.inr (.inl (by rw [e, eA]; omega)))))) fun h => hy (.inl h)
    refine hred r5 M5 ?_ (hK4.trans fun y hy => hK5 y fun h => hy (.inl h)) (fun y h1 h2 _ =>
      hk5 y (fun e => by rw [e, eA] at h1; omega) (frame_nStep hWS.1 hr h1 h2)) x2 x22 x27 x18 x21 x25 x26 x24
    rw [ttau_succ c hk]
    exact hMx5

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tm_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tm_fin

end Rv64mc.ProofF.Bus.TableSumcheck
