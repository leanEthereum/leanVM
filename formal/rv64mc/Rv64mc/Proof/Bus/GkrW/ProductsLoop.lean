/-
  Rv64mc.Proof.Bus.GkrW.ProductsLoop

  The products' loop of `verify_gkr_grand_products` with values (`GkrT.ProductsLoop`'s parts, instructions 254 to
  287): child `c`'s product (`E::mul` folded from `1` over its elements, `fold_loopF`) stored at `pp + 16 c`
  (`st_okF`), the loop over the three children (`pl_loopF`), then `poly_eval` over the products at the combiner,
  compared with the claim (`pe_okF`): equal, to the values' part (`GInvF`), else to the mismatch's stores (`XInvF`,
  the mirror's `require` failing).

  ## Main results

  * `st_okF`, `fold_loopF`, `pl_loopF`, `pe_okF`
-/

import Rv64mc.Proof.Bus.GkrW.PDefs

namespace Rv64mc.Proof.Bus.GkrW.Pr

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Bus.GkrT (BaseM Ctx QInv PeInv FlInv GInv XInv PMem VecOk pmem_st pmem_none cur_lo cur_next
  end_eq kp_above)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option rv_sym.heap true in
/-- **A product stored with values** (instruction 247), the `j`-th: child `j`'s product at `pp + 16 j`, then the
    loop's head with `j + 1` (254) or, after the last, `poly_eval` (273). -/
theorem st_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (layer : Word) (v : PV)
    (pp : Word) (j : Nat)
    (ih : ∀ R M, QInvF env ret top regs m t layer v pp (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 508, ret, top⟩ :: rest, R, M⟩)
    (hPe : ∀ R M, PeInvF env ret top regs m t layer v R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 546, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, QInvF env ret top regs m t layer v pp j R M → (∃ ch, v.cs[j]? = some ch ∧
      R .x10 = (Model.limbs (ch.foldl (· * ·) 1)).1 ∧ R .x11 = (Model.limbs (ch.foldl (· * ·) 1)).2) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 494, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, hl0, h18, h19, h20, h23, h25, h26, h27, hjk, hk3, hP, hqp, hpn, hpa⟩, hV, hp0, hEL⟩ hch
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x20 = v.q ∧ R .x23 = BitVec.ofNat 64 3 ∧ R .x25 = pp ∧
    R .x26 = BitVec.ofNat 64 j ∧ R .x27 = BitVec.ofNat 64 j := ⟨h2, h8, h9, h18, h19, h20, h23, h25, h26, h27⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hq0 : 268435456 ≤ v.q.toNat := by
    have := hW.next_ge; have := (hP.2.2.2.2.2.1.resolve_left (by omega)).1; omega
  have hhe := hW.heapEnd_le
  have e1 : (pp + BitVec.ofNat 64 j <<< 4).toNat = pp.toNat + 16 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have e2 : (pp + BitVec.ofNat 64 j <<< 4 + 8#64).toNat = pp.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega), e1]
  have hX := PLift.up hP
  have hY := PLift.up (And.intro hV (And.intro hEL hch))
  clear hP hV hEL hch h2 h8 h9 h18 h19 h20 h23 h25 h26 h27
  rv_introT hR
  rv_symT hp stop [508, 546] with [hlim]
  all_goals
    obtain ⟨p1, n1⟩ := pmem_st (v := R .x10) hC.tO hlim hX.down (by omega) hk3 (by rw [e1]; omega) (by rw [e1]; omega)
    obtain ⟨p2, n2⟩ := pmem_st (v := R .x11) hC.tO hlim p1 (by omega) hk3 (by rw [e2]; omega)
      (by rw [e2, n1]; omega)
    have ej : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]
    obtain ⟨hV, hEL, ch, hch, e10, e11⟩ := hY.down
    have hV2 := vm_heap (vm_heap hV hlim (a := pp + BitVec.ofNat 64 j <<< 4) (w := R .x10) (by rw [e1]; omega)
      (by rw [e1]; omega)) hlim (a := pp + BitVec.ofNat 64 j <<< 4 + 8#64) (w := R .x11) (by rw [e2]; omega)
      (by rw [e2]; omega)
    have hlt : (v.cs.take j).length = j := by
      rw [List.length_take, hV.1.2.2.1]; omega
    have hEL2 := elist_push (a := pp + BitVec.ofNat 64 j <<< 4) (w0 := R .x10) (w1 := R .x11) hEL
      (by rw [e1]; simp only [prods, List.length_map, hlt]) (by simp only [prods, List.length_map, hlt]; omega)
    rw [show ((prods (v.cs.take j)).map Model.limbs ++ [(R .x10, R .x11)]) =
      (prods (v.cs.take (j + 1))).map Model.limbs by rw [prods_take_succ _ hch, e10, e11]] at hEL2
  · have hk : j + 1 = 3 := by
      have := congrArg BitVec.toNat (ej.symm.trans hc)
      simp only [BitVec.toNat_ofNat] at this; omega
    have hq1 := (hX.down.2.2.2.2.2.1.resolve_left (by omega)).1
    rw [hk, List.take_of_length_le (by rw [hV.1.2.2.1])] at hEL2
    exact hPe _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, by show BitVec.ofNat 64 j + 1#64 = _; rw [ej, hk], hk3,
      p2, .inr ⟨show _ ≤ pp.toNat by omega, show pp.toNat + _ ≤ _ by rw [n2, n1]; exact hpn, hpa⟩⟩, hV2, hp0, hEL2⟩
  · refine ih _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, rfl, ej, ej, ?_, hk3, p2, hqp, by rw [n2, n1]; exact hpn,
      hpa⟩, hV2, hp0, hEL2⟩
    by_contra h
    exact hc (by rw [ej, show j + 1 = 3 by omega])

/-- **Element `j` of a child read back**, as the fold's two loads address it. -/
theorem elem_rd {env : Env} {M0 M : MachineState} {b : Word} {ch : List E} {j : Nat}
    (hE : EListAt M0 b (ch.map Model.limbs)) (hk : HK env M0 M) (hb : b.toNat + 16 * ch.length ≤ (env.next M0).toNat)
    (hj : j < ch.length) :
    M.getMem (b + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64) = (Model.limbs ch[j]).1 ∧
      M.getMem (b + BitVec.ofNat 64 (16 * j + 8)) = (Model.limbs ch[j]).2 := by
  have hw : b.toNat + 16 * ch.length < 2 ^ 64 := by have := (env.next M0).isLt; omega
  have hE' := hE.2 j (by rw [List.length_map]; exact hj)
  have h1 : M0.getMem (b + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 0) = (Model.limbs ch[j]).1 := by
    have := hE'.1; simp only [List.getElem_map] at this; exact this
  have h2 : M0.getMem (b + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8) = (Model.limbs ch[j]).2 := by
    have := hE'.2; simp only [List.getElem_map] at this; exact this
  have ej : (b + BitVec.ofNat 64 (16 * j)).toNat = b.toNat + 16 * j := toNat_add_ofNat (by omega)
  have a1 : b + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64 =
      b + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 0 :=
    BitVec.eq_of_toNat_eq (by rw [cur_lo b j (by omega), toNat_add_ofNat (by omega), ej]; rfl)
  have a2 : b + BitVec.ofNat 64 (16 * j + 8) = b + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), ej]; omega)
  rw [a1, a2, hk (b + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 0)
    (by rw [toNat_add_ofNat (by omega), ej]; omega), hk (b + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8)
    (by rw [toNat_add_ofNat (by omega), ej]; omega)]
  exact ⟨h1, h2⟩

/-- `E::mul` on two elements' limbs. -/
theorem acc_step {x10 x11 y1 y2 : Word} {A z : E} (e10 : x10 = (Model.limbs A).1) (e11 : x11 = (Model.limbs A).2)
    (r1 : y1 = (Model.limbs z).1) (r2 : y2 = (Model.limbs z).2) :
    Model.eMul (x10, x11) (y1, y2) = Model.limbs (A * z) := by
  subst e10 e11 r1 r2
  rw [Prod.mk.eta, Prod.mk.eta, Model.eMul_eq]

set_option rv_sym.heap true in
/-- **The fold over child `c` with values** (instruction 266): `E::mul` of the accumulator by element `j` of `ch`,
    then the next element or, after the last, the product's store (247). The measure is `|ch| - j`. -/
theorem fold_loopF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 416 + needM ≤ need) (hem : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (layer : Word) (v : PV) (pp : Word) (c : Nat) (ch : List E) (b : Word)
    (hst : ∀ R M, QInvF env ret top regs m t layer v pp c R M → R .x10 = (Model.limbs (ch.foldl (· * ·) 1)).1 →
      R .x11 = (Model.limbs (ch.foldl (· * ·) 1)).2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 494, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ j, j + d = ch.length ∧ FlInvF env ret top regs m t layer v pp c ch b j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 532, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, ⟨hI, h24, h21, hjn, hb0, hbe, hba⟩, hV, hp0, hEL, hch, hEc,
    hbn, e10, e11⟩ ih => ?_
  obtain ⟨h2, h8, h9, hl0, h18, h19, h20, h23, h25, h26, h27, hik, hk3, hP, hqp, hpn, hpa⟩ := hI
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x20 = v.q ∧ R .x23 = BitVec.ofNat 64 3 ∧ R .x25 = pp ∧
    R .x26 = BitVec.ofNat 64 c ∧ R .x27 = BitVec.ofNat 64 c ∧ R .x24 = b + BitVec.ofNat 64 (16 * j + 8) ∧
    R .x21 = b + BitVec.ofNat 64 (16 * ch.length + 8) := ⟨h2, h8, h9, h18, h19, h20, h23, h25, h26, h27, h24, h21⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hhe := hW.heapEnd_le
  have e1 := cur_lo b j (by omega)
  have e2 : (b + BitVec.ofNat 64 (16 * j + 8)).toNat = b.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have hs00 := hP.1.1.2.2.1
  have hn0 := hP.1.1.1.1
  have hX := PLift.up hP
  have hY := PLift.up (And.intro hV (And.intro hp0 (And.intro hEL (And.intro hch (And.intro hEc (And.intro hbn
    (And.intro e10 e11)))))))
  clear hP hV hp0 hEL hch hEc hbn e10 e11 h2 h8 h9 h18 h19 h20 h23 h25 h26 h27 h24 h21
  rv_introT hR
  rv_symT hp stop [532, 494] with [hL, hlim] using [hem]
  all_goals
    have hP' := pmem_none hlim hk3 hX.down hret1_14 hret1_18 hret1_15 keep1_1
    have hn1 := hret1_14.1
    obtain ⟨hV, hp0, hEL, hch, hEc, hbn, e10, e11⟩ := hY.down
    have hV' := vm_call (R' := R) hV hlim hnM hret1_14 keep1_1 rfl
    have hl3 := hV.1.2.2.1
    have hEL' := EListAt.keepL hEL (.inr (by
      unfold Env.Live; simp only [prods, List.length_map, List.length_take, Layouts.E.byteSize]; omega))
      (hk_frame hret1_14 hnM fun _ h => h.elim)
    obtain ⟨r1, r2⟩ := elem_rd hEc hV.2.1.2.1 hbn hjn
    have hacc := acc_step e10 e11 r1 r2
    rw [← foldl_take_succ ch hjn] at hacc
  · have hj : j + 1 < ch.length := by
      by_contra h
      exact hc (by rw [cur_next, show j + 1 = ch.length by omega])
    refine ih (d - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hik,
      hk3, hP', hqp, by omega, hpa⟩, cur_next b j, rfl, hj, hb0, hbe, hba⟩, hV', hp0, hEL', hch, hEc, hbn,
      congrArg Prod.fst hacc, congrArg Prod.snd hacc⟩
  · have hj : j + 1 = ch.length := by
      by_contra h
      exact h (by
        have := congrArg BitVec.toNat (cur_next b j ▸ hc)
        rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
        omega)
    rw [hj, List.take_of_length_le (Nat.le_refl _)] at hacc
    exact hst _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hik, hk3, hP', hqp, by omega, hpa⟩, hV',
      hp0, hEL'⟩ (congrArg Prod.fst hacc) (congrArg Prod.snd hacc)

/-- The empty product's limbs. -/
theorem one_l (ch : List E) : Model.limbs ((ch.take 0).foldl (· * ·) 1) = (1#64, 0#64) := by
  rw [List.take_zero, List.foldl_nil, Model.limbs_one]; rfl

/-- **Child `c`'s header read back**: its length word, its elements at its pointer in `M0`'s heap. -/
theorem child_rd {env : Env} {top : Word} {t : Model.TState} {regs : Reg → Word} {layer : Word} {v : PV}
    {M : MachineState} {c : Nat} (hv : PVal env t regs layer v) (hk : KV env top v.M0 M) (hc : c < v.cs.length) :
    M.getMem (v.q + BitVec.ofNat 64 (24 * c + 16)) = BitVec.ofNat 64 (v.cs[c]).length ∧
      EListAt v.M0 (M.getMem (v.q + BitVec.ofNat 64 (24 * c + 8))) ((v.cs[c]).map Model.limbs) ∧
      (M.getMem (v.q + BitVec.ofNat 64 (24 * c + 8))).toNat + 16 * (v.cs[c]).length ≤ (env.next v.M0).toNat := by
  obtain ⟨-, -, hl3, hq, hnx, hes, -⟩ := hv
  obtain ⟨⟨hl, hE⟩, hlive⟩ := hes c hc
  have hw : v.q.toNat + 96 < 2 ^ 64 := by have := (env.next v.M0).isLt; omega
  have e8 : v.q + BitVec.ofNat 64 (24 * c) + 8#64 = v.q + BitVec.ofNat 64 (24 * c + 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e16 : v.q + BitVec.ofNat 64 (24 * c) + 16#64 = v.q + BitVec.ofNat 64 (24 * c + 16) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e8] at hE hlive
  rw [e16] at hl
  have k8 : M.getMem (v.q + BitVec.ofNat 64 (24 * c + 8)) = v.M0.getMem (v.q + BitVec.ofNat 64 (24 * c + 8)) :=
    hk.2.1 _ (by rw [toNat_add_ofNat (by omega)]; omega)
  have k16 : M.getMem (v.q + BitVec.ofNat 64 (24 * c + 16)) = v.M0.getMem (v.q + BitVec.ofNat 64 (24 * c + 16)) :=
    hk.2.1 _ (by rw [toNat_add_ofNat (by omega)]; omega)
  rw [k8, k16, hl, List.length_map]
  unfold Env.Live at hlive
  exact ⟨rfl, hE, hlive⟩

set_option rv_sym.heap true in
/-- **The products' loop with values** (instruction 254), `c` of the three products stored: child `c`'s length,
    then its product (`fold_loopF`, or `1` when empty) stored (`st_okF`), back to the head with `c + 1` or, after the
    last, `poly_eval` (273). The measure is `3 - c`. -/
theorem pl_loopF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 416 + needM ≤ need) (hem : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (layer : Word) (v : PV) (pp : Word)
    (hPe : ∀ R M, PeInvF env ret top regs m t layer v R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 546, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ c, c + d = 3 ∧ QInvF env ret top regs m t layer v pp c R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 508, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨c, hcd, hI, hV, hp0, hEL⟩ ih => ?_
  obtain ⟨h2, h8, h9, hl0, h18, h19, h20, h23, h25, h26, h27, hik, hk3, hP, hqp, hpn, hpa⟩ := hI
  have hl3 := hV.1.2.2.1
  have hcl : c < v.cs.length := by omega
  have hch : v.cs[c]? = some (v.cs[c]'hcl) := List.getElem?_eq_getElem hcl
  have hst := st_okF env p i L hp hstk (by omega) h16 hW hC layer v pp c
    (fun R M h => ih (d - 1) R M (by omega) ⟨c + 1, by omega, h⟩) hPe
  have hfl := fun b => fold_loopF env p i L hp hL hnM hem hstk h16 hW layer v pp c (v.cs[c]'hcl) b
    (fun R M h e10 e11 => hst R M h ⟨_, hch, e10, e11⟩)
  obtain ⟨hlen, hEc, hbn⟩ := child_rd hV.1 hV.2.1 hcl
  have hlt : (v.cs[c]'hcl).length < 2 ^ 64 := by have := (env.next v.M0).isLt; omega
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x20 = v.q ∧ R .x23 = BitVec.ofNat 64 3 ∧ R .x25 = pp ∧
    R .x26 = BitVec.ofNat 64 c ∧ R .x27 = BitVec.ofNat 64 c := ⟨h2, h8, h9, h18, h19, h20, h23, h25, h26, h27⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hhe := hW.heapEnd_le
  have hBl := hP.2.2.2.2.2.1.resolve_left (by omega)
  have hq0 : 268435456 ≤ v.q.toNat := by have := hW.next_ge; have := hBl.1; omega
  have hq1 := hBl.2.1
  have e24 : BitVec.ofNat 64 c <<< 4 + BitVec.ofNat 64 c <<< 3 = BitVec.ofNat 64 (24 * c) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have b16 : v.q + (BitVec.ofNat 64 c <<< 4 + BitVec.ofNat 64 c <<< 3) + 16#64 =
      v.q + BitVec.ofNat 64 (24 * c + 16) := by
    rw [e24, BitVec.add_assoc, ← BitVec.ofNat_add]
  have b8 : v.q + (BitVec.ofNat 64 c <<< 4 + BitVec.ofNat 64 c <<< 3) + 8#64 =
      v.q + BitVec.ofNat 64 (24 * c + 8) := by
    rw [e24, BitVec.add_assoc, ← BitVec.ofNat_add]
  have a16 : (v.q + (BitVec.ofNat 64 c <<< 4 + BitVec.ofNat 64 c <<< 3) + 16#64).toNat =
      v.q.toNat + (24 * c + 16) := by
    rw [b16, toNat_add_ofNat (by omega)]
  have a8 : (v.q + (BitVec.ofNat 64 c <<< 4 + BitVec.ofNat 64 c <<< 3) + 8#64).toNat = v.q.toNat + (24 * c + 8) := by
    rw [b8, toNat_add_ofNat (by omega)]
  have hX := PLift.up hP
  have hY := PLift.up (And.intro hV (And.intro hp0 (And.intro hEL (And.intro hEc hbn))))
  clear hP hV hp0 hEL hEc hbn h2 h8 h9 h18 h19 h20 h23 h25 h26 h27
  rv_introT hR
  rv_symT hp stop [532, 494] with [hlim]
  · rv_symT hp stop [494] with [hlim]
    obtain ⟨hV, hp0, hEL, -, -⟩ := hY.down
    have hz : (v.cs[c]'hcl).length = 0 := by
      rw [b16, hlen] at hc
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
      exact this
    have e1 := one_l (v.cs[c]'hcl)
    rw [List.take_of_length_le (by omega)] at e1
    exact hst _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hik, hk3, hX.down, hqp, hpn, hpa⟩, hV, hp0,
      hEL⟩ ⟨_, hch, by rw [e1]; rfl, by rw [e1]; rfl⟩
  · rw [b16] at hc
    rw [b8, b16]
    obtain ⟨hV, hp0, hEL, hEc, hbn⟩ := hY.down
    obtain ⟨hb, hlc, hcap⟩ := hX.down.2.2.2.2.2.2 c hik
    rcases hb with hb | ⟨hb0, hbl, hba⟩
    · exact absurd hc (by intro h; apply h; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)
    unfold Env.Live at hbl
    have hln : (M.getMem (v.q + BitVec.ofNat 64 (24 * c + 16))).toNat = (v.cs[c]'hcl).length := by
      rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hn0 : (v.cs[c]'hcl).length ≠ 0 := fun h => hc (by rw [hlen, h])
    have e1 := one_l (v.cs[c]'hcl)
    refine hfl _ (v.cs[c]'hcl).length _ _ ⟨0, by omega, ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hik,
      hk3, hX.down, hqp, hpn, hpa⟩, rfl, (end_eq _ _).trans (by rw [hln]), by omega, hb0, ?_, hba⟩, hV, hp0, hEL,
      hch, hEc, hbn,      by rw [e1]; rfl, by rw [e1]; rfl⟩
    have := Nat.mul_le_mul_right 16 hlc
    omega

set_option rv_sym.heap true in
/-- **`poly_eval` over the products and the comparison with values** (instruction 273): the products' value at the
    combiner against the claim, equal to the values' part (287), else to the mismatch's stores (441). -/
theorem pe_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 416 + needP ≤ need)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hE : Ent env t top regs m) (layer : Word) (v : PV)
    (hx : ∀ R M, XInvF env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 882, ret, top⟩ :: rest, R, M⟩)
    (hG : ∀ R M, GInvF env ret top regs m t layer R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PeInvF env ret top regs m t layer v R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 546, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, hl0, h18, h19, h20, h23, h26, hk3, hP, hpp⟩, hV, hp0, hEL⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hpe' := Transcript.SumcheckW.peW hpe (prods v.cs) v.cb
  have h22 := hV.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x20 = v.q ∧ R .x23 = BitVec.ofNat 64 3 ∧ R .x26 = BitVec.ofNat 64 3 ∧
    R .x22 = (Model.limbs v.cb).2 := ⟨h2, h8, h9, h18, h19, h20, h23, h26, h22⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hs00 := hP.1.1.2.2.1
  have hn0 := hP.1.1.1.1
  have hX := PLift.up hP
  have hY := PLift.up (And.intro hV (And.intro hp0 (And.intro hEL hpp)))
  clear hP hV hp0 hEL hpp h2 h8 h9 h18 h19 h20 h23 h26 h22
  rv_introT hR
  rv_symT hp stop [882, 574] with [hL, hlim] using [hpe']
  · obtain ⟨-, -, -, hpp⟩ := hY.down
    rcases hpp with h | ⟨q1, q2, q3⟩
    · exact absurd h (by decide)
    have := hW.next_ge
    have := (env.next M).isLt
    exact .inr ⟨⟨.inl (by simp only [show (3#64 : Word).toNat = 3 from rfl]; omega),
      by simp only [show (3#64 : Word).toNat = 3 from rfl]; omega⟩,
      .inl ⟨by omega, by simp only [show (3#64 : Word).toNat = 3 from rfl]; omega⟩, q3⟩
  · obtain ⟨hV, -, hEL, -⟩ := hY.down
    rw [Transcript.SumcheckW.peS]
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact ⟨⟨by simp only [prods, List.length_map, hV.1.2.2.1], hEL⟩, hV.2.2.2.1, trivial⟩
  all_goals
    obtain ⟨hV, -, -, -⟩ := hY.down
    rw [Transcript.SumcheckW.peQ] at hret1_16
    obtain ⟨q10, q11⟩ := hret1_16
    have hV1 := vm_call (R' := R) hV hlim hnM hret1_14 keep1_1 rfl
    obtain ⟨b, h30, h68, hVo, h8, hBl, hCh⟩ := pmem_none hlim hk3 hX.down hret1_14 hret1_17 hret1_15 keep1_1
    have s48 := hV.2.2.2.2.2.1
    have s40 := hV.2.2.2.2.2.2.1
  · exact hx _ _ (xinvF_of ⟨rfl, rfl, b⟩ hV.1 hV.2.2.2.2.2.2.2.2.2.2
      fun he => hc (by rw [s48, he, q10]))
  · exact hx _ _ (xinvF_of ⟨rfl, rfl, b⟩ hV.1 hV.2.2.2.2.2.2.2.2.2.2
      fun he => hc (by rw [s40, he, q11]))
  · have hcl : v.cl = Model.polyEvalRust (prods v.cs) v.cb :=
      limbs_inj (by rw [← s48, hc_1, q10]) (by rw [← s40, hc, q11])
    refine hG _ _ (ginvF_of hE hlim ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, ?_, hk3, b, h30, h68, ?_, hBl, hCh⟩ hV.1
      hV1.2.1 hV1.2.2.1 ?_ rfl hV1.2.2.2.2.2.2.2.2.1 (by show M.getMem _ = _; exact hV.2.2.2.2.2.2.2.2.2.1)
      fun _ => hcl)
    · show M.getMem _ = _
      rw [← kp_above keep1_1 hlim (by decide)]; exact h8
    · show VecOk env m1 _ _ (M.getMem (top + 18446744073709551224#64))
      rw [← kp_above keep1_1 hlim (by decide)]; exact hVo
    · unfold cntR; exact hV.2.2.2.2.2.2.2.1.symm

end Rv64mc.Proof.Bus.GkrW.Pr

/-- info: 'Rv64mc.Proof.Bus.GkrW.Pr.pl_loopF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrW.Pr.pl_loopF

/-- info: 'Rv64mc.Proof.Bus.GkrW.Pr.pe_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrW.Pr.pe_okF
