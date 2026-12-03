/-
  Rv64mcFaithful.ProofF.Whir.FoldRow.Body

  **One pass of `fold_row`'s inner loop** (labels 282 to 918, about 630 instructions, no call): the pair
  `values[2 j]`, `values[2 j + 1]` read, `values[2 j + 1] + affine * values[2 j]` computed by three inlined
  carry-less products (integer `mul` on masked nibble planes, the high halves by bit reversal) and Karatsuba over
  `E`, stored over element `j`. The executor runs in stretches; between them the registers holding a product's
  half, an operand's reversal or a reversed product are named by their Model values (`total_upd`), so that no term
  grows past one product. The stored limbs close by `eMul_eq_halves`, `field_norm` and `ac_rfl`.

  ## Main results

  * `body`
-/

import Rv64mcFaithful.ProofF.Whir.FoldRow.Values

namespace Rv64mc.ProofF.Whir.FoldRow

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Field
open Rv64mc.Proof.Whir.FoldRowW (part part_length)
open Rv64mc.GenF.Verifier.Whir.FoldRow (Link tmpl)

set_option rv_sym.heap true in
/-- **The inner loop's test** (label 918): to the next pair's head, or to the exit. -/
theorem tail {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top rend P rc : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {n0 : Nat} {xs : List E} {aff : E}
    (hPt : P.toNat + 16 * xs.length + 16 < 2 ^ 64) {j : Nat}
    (hnext : ∀ R M, InI env top ret rend P rc regs m n0 xs aff (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 564, ret, top⟩ :: rest, R, M⟩)
    (hexit : ∀ R M, InX env top ret rend P rc regs m n0 xs aff R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1838, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (h2 : R .x2 = top + 0xfffffffffffffe00#64)
    (h10 : R .x10 = P + BitVec.ofNat 64 (16 + 32 * (xs.length / 2)))
    (h11 : R .x11 = P + BitVec.ofNat 64 (16 + 32 * (j + 1)))
    (h12 : R .x12 = P + BitVec.ofNat 64 (8 + 16 * (j + 1))) (hm : Masks R) (hj : j < xs.length / 2)
    (hB : BufE M P (part xs aff (j + 1)))
    (hF : FrameAt M top (inL top ret rend P rc regs (xs.length / 2) (Model.limbs aff))) (hcode : M.code = m.code)
    (hS : env.Static M) (hFW : FrameW (BW env top P n0) m M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1836, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨m18, m23, m25, m19, m20, m22, m26⟩ := hm
  have e1 : (P + BitVec.ofNat 64 (16 + 32 * (j + 1))).toNat = P.toNat + (16 + 32 * (j + 1)) :=
    toNat_add_ofNat (by omega)
  have e2 : (P + BitVec.ofNat 64 (16 + 32 * (xs.length / 2))).toNat = P.toNat + (16 + 32 * (xs.length / 2)) :=
    toNat_add_ofNat (by omega)
  have hR := And.intro h2 (And.intro h10 (And.intro h11 (And.intro h12 (And.intro m18 (And.intro m23
    (And.intro m25 (And.intro m19 (And.intro m20 (And.intro m22 m26)))))))))
  rv_introT hR
  rv_symTH hp stop [564, 1838]
  · refine hnext _ _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, hB, hF, hcode, hS, hFW⟩
    by_contra hn
    exact hc (BitVec.eq_of_toNat_eq (by rw [e1, e2]; omega))
  · have hcc := congrArg BitVec.toNat hc
    rw [e1, e2] at hcc
    refine hexit _ _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, hF, hcode, hS, hFW⟩
    rw [show xs.length / 2 = j + 1 by omega]
    exact hB

-- one executor run of 260 instructions with eight namings, and the frame's 54 slots read back
set_option maxHeartbeats 1200000 in
set_option rv_sym.heap true in
theorem body2 {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top rend P rc : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {n0 : Nat} {xs : List E} {aff : E} (hlim : env.stackLimit.toNat + 0x200 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : WindowsH env top m) (hP8 : P.toNat % 8 = 0)
    (hPb : env.alloc.bottom ≤ P.toNat) (hn0 : xs.length ≤ n0) (hPt : P.toNat + 16 * n0 ≤ env.alloc.top)
    {j : Nat}
    (hnext : ∀ R M, InI env top ret rend P rc regs m n0 xs aff (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 564, ret, top⟩ :: rest, R, M⟩)
    (hexit : ∀ R M, InX env top ret rend P rc regs m n0 xs aff R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1838, ret, top⟩ :: rest, R, M⟩)
    {a0 a1 v0 v1 w0 w1 c d z0 z1 : Word} {R : Reg → Word} {M : MachineState} (hj : j < xs.length / 2)
    (hB : BufE M P (part xs aff j)) (hA : Model.limbs aff = (a0, a1))
    (hV : Model.limbs ((part xs aff j).getD (2 * j) 0) = (v0, v1))
    (hWw : Model.limbs ((part xs aff j).getD (2 * j + 1) 0) = (w0, w1))
    (hc : P + BitVec.ofNat 64 (16 + 32 * j) = c) (hd : P + BitVec.ofNat 64 (8 + 16 * j) = d)
    (hF : FrameAt M top (inL top ret rend P rc regs (xs.length / 2) (a0, a1))) (hcode : M.code = m.code)
    (hS : env.Static M) (hFW : FrameW (BW env top P n0) m M)
    (h2 : R .x2 = top + 0xfffffffffffffe00#64) (h8 : R .x8 = v0 ^^^ v1)
    (h10 : R .x10 = cls0v a1 v1 &&& 0x1111111111111111#64 ||| cls1v a1 v1 &&& 0x2222222222222222#64)
    (h11 : R .x11 = bswap (Model.clmulLow a1.reverse v1.reverse) &&& 0x0f0f0f0f0f0f0f0f#64)
    (h12 : R .x12 = bswap (Model.clmulLow a1.reverse v1.reverse) >>> 4)
    (h14 : R .x14 = cls2v a1 v1 &&& 0x4444444444444444#64) (h26 : R .x26 = 0x000000000000ff00#64)
    (h28 : R .x28 = cls3v a1 v1 &&& 0x8888888888888888#64) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1310, ret, top⟩ :: rest, R, wr M (scr top c d w0 w1 z0
      (lo128 (Model.clmul a0 v0)) (Model.clmulLow a0.reverse v0.reverse).reverse z1
      (cls3v a1 v1 &&& 0x8888888888888888#64))⟩ := by
  obtain ⟨X, hmem⟩ := hF
  have hsl := hW.stackLimit_ge
  have hht := hW.heapEnd_le
  have hpl := part_length xs aff j
  have hPl : P.toNat + 16 * xs.length < 2 ^ 64 := by omega
  have hcN : c.toNat = P.toNat + (16 + 32 * j) := by rw [← hc]; exact toNat_add_ofNat (by omega)
  have hdN : d.toNat = P.toNat + (8 + 16 * j) := by rw [← hd]; exact toNat_add_ofNat (by omega)
  have ed8 : (d + 0xfffffffffffffff8#64).toNat = d.toNat - 8 := toNat_neg rfl (by omega)
  have pk : ∀ k, k ≤ xs.length → (P + BitVec.ofNat 64 (16 * k)).toNat = P.toNat + 16 * k := fun k hk =>
    toNat_add_ofNat (by omega)
  have pk8 : ∀ k, k < xs.length → (P + BitVec.ofNat 64 (16 * k) + 8#64).toNat = P.toNat + 16 * k + 8 := fun k hk =>
    by rw [toNat_add_ofNat (by rw [pk k (by omega)]; omega), pk k (by omega)]
  have et48 : (top + 0xffffffffffffff48#64).toNat = top.toNat - 0xb8 := toNat_neg rfl (by omega)
  have et40 : (top + 0xffffffffffffff40#64).toNat = top.toNat - 0xc0 := toNat_neg rfl (by omega)
  have et38 : (top + 0xffffffffffffff38#64).toNat = top.toNat - 0xc8 := toNat_neg rfl (by omega)
  have et30 : (top + 0xffffffffffffff30#64).toNat = top.toNat - 0xd0 := toNat_neg rfl (by omega)
  have et28 : (top + 0xffffffffffffff28#64).toNat = top.toNat - 0xd8 := toNat_neg rfl (by omega)
  have et20 : (top + 0xffffffffffffff20#64).toNat = top.toNat - 0xe0 := toNat_neg rfl (by omega)
  have et18 : (top + 0xffffffffffffff18#64).toNat = top.toNat - 0xe8 := toNat_neg rfl (by omega)
  have et10 : (top + 0xffffffffffffff10#64).toNat = top.toNat - 0xf0 := toNat_neg rfl (by omega)
  simp only [inL, saves, base, affL, List.cons_append, List.nil_append, wr] at hmem
  have hdne0 : ∀ a : Word, top + 0xfffffffffffffe00#64 ≤ a → a ≠ d + 0xfffffffffffffff8#64 := fun a ha h => by
    rw [BitVec.le_def, toNat_neg (k := 0x200) rfl (by omega)] at ha; subst h; omega
  have hdne1 : ∀ a : Word, top + 0xfffffffffffffe00#64 ≤ a → a ≠ d := fun a ha h => by
    rw [BitVec.le_def, toNat_neg (k := 0x200) rfl (by omega)] at ha; subst h; omega
  simp only [scr, wr]
  have hR := And.intro h2 (And.intro h8 (And.intro h10 (And.intro h11 (And.intro h12 (And.intro h14
    (And.intro h26 h28))))))
  rv_introT hR
  rv_symTH hp stop [1366] with [hlim]
  refine total_upd .x10 (v := lo128 (Model.clmul (a1) (v1))) ?_ ?_
  · rv_mem
    rw [Model.clmul, lo128_join]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3, cls0v, cls1v, cls2v, cls3v]
    ac_rfl
  rv_symTH hp stop [1488] with [hlim]
  refine total_upd .x17 (v := (v0 ^^^ v1).reverse) ?_ ?_
  · rv_mem
    rw [← reverse_net]
    simp only [swapBits, bswap]
  rv_symTH hp stop [1638] with [hlim]
  refine total_upd .x12 (v := Model.clmulLow (a0 ^^^ a1).reverse (v0 ^^^ v1).reverse) ?_ ?_
  · rv_mem
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [1684] with [hlim]
  refine total_upd .x15 (v := hi128 (Model.clmul a0 v0)) ?_ ?_
  · rv_mem
    rw [Model.clmul, hi128_join]
  rv_symTH hp stop [1696] with [hlim]
  refine total_upd .x14 (v := (Model.clmulLow a1.reverse v1.reverse).reverse) ?_ ?_
  · rv_mem
    rw [← reverse_net (Model.clmulLow _ _)]
    simp only [swapBits, bswap]
  refine total_upd .x17 (v := (Model.clmulLow a1.reverse v1.reverse).reverse &&& 0xaaaaaaaaaaaaaaaa#64) ?_ ?_
  · rv_mem
    rw [← reverse_net (Model.clmulLow _ _)]
    simp only [swapBits, bswap]
    rw [swap1_hi]
  rv_symTH hp stop [1710] with [hlim]
  refine total_upd .x10 (v := lo128 (Model.clmul (a0 ^^^ a1) (v0 ^^^ v1))) ?_ ?_
  · rv_mem
    rw [Model.clmul, lo128_join]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [1724] with [hlim]
  refine total_upd .x13 (v := hi128 (Model.clmul a1 v1)) ?_ ?_
  · rv_mem
    rw [Model.clmul, hi128_join]
  rv_symTH hp stop [1740] with [hlim]
  refine total_upd .x11 (v := hi128 (Model.clmul (a0 ^^^ a1) (v0 ^^^ v1))) ?_ ?_
  · rv_mem
    rw [Model.clmul, hi128_join, ← reverse_net (Model.clmulLow _ _)]
    simp only [swapBits, bswap]
  rv_symTH hp stop [1836] with [hlim]
  have hdd : d + 0xfffffffffffffff8#64 = P + BitVec.ofNat 64 (16 * j) :=
    BitVec.eq_of_toNat_eq (by rw [ed8, pk _ (by omega)]; omega)
  have hd8 : d = P + BitVec.ofNat 64 (16 * j) + 8#64 :=
    BitVec.eq_of_toNat_eq (by rw [pk8 _ (by omega)]; omega)
  have hc32 : (c + 32#64).toNat = c.toNat + 32 := toNat_add_ofNat (by omega)
  have hd16 : (d + 16#64).toNat = d.toNat + 16 := toNat_add_ofNat (by omega)
  refine tail hp (by omega) hnext hexit ?x2 ?x10 ?x11 ?x12 ⟨?m1, ?m2, ?m3, ?m4, ?m5, ?m6, ?m7⟩ hj ?buf ?fr
    ?code ?st ?fw
  case x11 =>
    rv_mem
    exact BitVec.eq_of_toNat_eq (by rw [hc32, toNat_add_ofNat (by omega)]; omega)
  case x12 =>
    rv_mem
    exact BitVec.eq_of_toNat_eq (by rw [hd16, toNat_add_ofNat (by omega)]; omega)
  case buf =>
    refine bufE_step hB (by omega) (fun t ht htj => ⟨?_, ?_⟩) ?_ ?_
    · have := pk t (by omega)
      simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne]
    · have := pk8 t (by omega)
      simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne]
    · rw [← hdd, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq,
        hV, hWw, hA]
      exact c0_eq a0 a1 v0 v1 w0
    · rw [← hd8, MachineState.getMem_setMem_eq, hV, hWw, hA]
      exact c1_eq a0 a1 v0 v1 w1
  case fr =>
    refine FrameAt.of ?_
    rw [hA]
    simp only [inL, saves, base, affL, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (rv_mem; rfl)
  case code => simp only [MachineState.code_setMem]; exact hcode
  case st => rv_staticTH
  case fw => rv_frameTH
  all_goals (rv_mem; rfl)


-- one executor run of 370 instructions with fifteen namings
set_option maxHeartbeats 1050000 in
set_option rv_sym.heap true in
theorem body {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top rend P rc : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {n0 : Nat} {xs : List E} {aff : E} (hlim : env.stackLimit.toNat + 0x200 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : WindowsH env top m) (hP8 : P.toNat % 8 = 0)
    (hPb : env.alloc.bottom ≤ P.toNat) (hn0 : xs.length ≤ n0) (hPt : P.toNat + 16 * n0 ≤ env.alloc.top)
    {j : Nat}
    (hnext : ∀ R M, InI env top ret rend P rc regs m n0 xs aff (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 564, ret, top⟩ :: rest, R, M⟩)
    (hexit : ∀ R M, InX env top ret rend P rc regs m n0 xs aff R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1838, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hI : InI env top ret rend P rc regs m n0 xs aff j R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 564, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨h2, h11, h12, ⟨m18, m23, m25, m19, m20, m22, m26⟩, hj, hB, ⟨X, hmem⟩, hcode, hS, hFW⟩ := hI
  have hsl := hW.stackLimit_ge
  have hht := hW.heapEnd_le
  have hpl := part_length xs aff j
  have hPl : P.toNat + 16 * xs.length < 2 ^ 64 := by omega
  -- the pair's four words
  obtain ⟨e0, e1⟩ := hB (2 * j) (by omega)
  obtain ⟨e2, e3⟩ := hB (2 * j + 1) (by omega)
  simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero] at e0 e1 e2 e3
  generalize hV : Model.limbs (part xs aff j)[2 * j] = V at e0 e1
  generalize hWw : Model.limbs (part xs aff j)[2 * j + 1] = W at e2 e3
  obtain ⟨v0, v1⟩ := V
  obtain ⟨w0, w1⟩ := W
  have hcN : (P + BitVec.ofNat 64 (16 + 32 * j)).toNat = P.toNat + (16 + 32 * j) := toNat_add_ofNat (by omega)
  have hdN : (P + BitVec.ofNat 64 (8 + 16 * j)).toNat = P.toNat + (8 + 16 * j) := toNat_add_ofNat (by omega)
  generalize hc : P + BitVec.ofNat 64 (16 + 32 * j) = c at h11 hcN
  generalize hd : P + BitVec.ofNat 64 (8 + 16 * j) = d at h12 hdN
  have ec0 : (c + 0xfffffffffffffff0#64).toNat = c.toNat - 16 := toNat_neg rfl (by omega)
  have ec1 : (c + 0xfffffffffffffff8#64).toNat = c.toNat - 8 := toNat_neg rfl (by omega)
  have ec3 : (c + 8#64).toNat = c.toNat + 8 := toNat_add_ofNat (by omega)
  have ed8 : (d + 0xfffffffffffffff8#64).toNat = d.toNat - 8 := toNat_neg rfl (by omega)
  have et48 : (top + 0xffffffffffffff48#64).toNat = top.toNat - 0xb8 := toNat_neg rfl (by omega)
  have et40 : (top + 0xffffffffffffff40#64).toNat = top.toNat - 0xc0 := toNat_neg rfl (by omega)
  have et38 : (top + 0xffffffffffffff38#64).toNat = top.toNat - 0xc8 := toNat_neg rfl (by omega)
  have et30 : (top + 0xffffffffffffff30#64).toNat = top.toNat - 0xd0 := toNat_neg rfl (by omega)
  have et28 : (top + 0xffffffffffffff28#64).toNat = top.toNat - 0xd8 := toNat_neg rfl (by omega)
  have et20 : (top + 0xffffffffffffff20#64).toNat = top.toNat - 0xe0 := toNat_neg rfl (by omega)
  have et18 : (top + 0xffffffffffffff18#64).toNat = top.toNat - 0xe8 := toNat_neg rfl (by omega)
  have et10 : (top + 0xffffffffffffff10#64).toNat = top.toNat - 0xf0 := toNat_neg rfl (by omega)
  have pk : ∀ k, k ≤ xs.length → (P + BitVec.ofNat 64 (16 * k)).toNat = P.toNat + 16 * k := fun k hk =>
    toNat_add_ofNat (by omega)
  have pk8 : ∀ k, k < xs.length → (P + BitVec.ofNat 64 (16 * k) + 8#64).toNat = P.toNat + 16 * k + 8 := fun k hk =>
    by rw [toNat_add_ofNat (by rw [pk k (by omega)]; omega), pk k (by omega)]
  have a0e : c + 0xfffffffffffffff0#64 = P + BitVec.ofNat 64 (16 * (2 * j)) :=
    BitVec.eq_of_toNat_eq (by rw [ec0, pk _ (by omega)]; omega)
  have a1e : c + 0xfffffffffffffff8#64 = P + BitVec.ofNat 64 (16 * (2 * j)) + 8#64 :=
    BitVec.eq_of_toNat_eq (by rw [ec1, pk8 _ (by omega)]; omega)
  have a2e : c = P + BitVec.ofNat 64 (16 * (2 * j + 1)) :=
    BitVec.eq_of_toNat_eq (by rw [pk _ (by omega)]; omega)
  have a3e : c + 8#64 = P + BitVec.ofNat 64 (16 * (2 * j + 1)) + 8#64 :=
    BitVec.eq_of_toNat_eq (by rw [ec3, pk8 _ (by omega)]; omega)
  have hv0 : M.getMem (c + 0xfffffffffffffff0#64) = v0 := by rw [a0e]; exact e0
  have hv1 : M.getMem (c + 0xfffffffffffffff8#64) = v1 := by rw [a1e]; exact e1
  have hv2 : M.getMem c = w0 := by rw [a2e]; exact e2
  have hv3 : M.getMem (c + 8#64) = w1 := by rw [a3e]; exact e3
  -- the combiner's limbs
  generalize hA : Model.limbs aff = A at hmem
  obtain ⟨a0, a1⟩ := A
  have hF0 : FrameAt M top (inL top ret rend P rc regs (xs.length / 2) (a0, a1)) := ⟨X, hmem⟩
  simp only [inL, saves, base, affL, List.cons_append, List.nil_append, wr] at hmem
  -- the buffer's stores are off the frame
  have hdne0 : ∀ a : Word, top + 0xfffffffffffffe00#64 ≤ a → a ≠ d + 0xfffffffffffffff8#64 := fun a ha h => by
    rw [BitVec.le_def, toNat_neg (k := 0x200) rfl (by omega)] at ha; subst h; omega
  have hdne1 : ∀ a : Word, top + 0xfffffffffffffe00#64 ≤ a → a ≠ d := fun a ha h => by
    rw [BitVec.le_def, toNat_neg (k := 0x200) rfl (by omega)] at ha; subst h; omega
  have hR := And.intro h2 (And.intro h11 (And.intro h12 (And.intro m18 (And.intro m23 (And.intro m25
    (And.intro m19 (And.intro m20 (And.intro m22 m26))))))))
  rv_introT hR
  rv_symTH hp stop [578] with [hlim]
  refine total_upd .x19 (v := v0) ?_ ?_
  · rv_mem
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact hv0
  refine total_upd .x6 (v := v1) ?_ ?_
  · rv_mem
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact hv1
  refine total_upd .x10 (v := w0) ?_ ?_
  · rv_mem
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact hv2
  rv_symTH hp stop [582] with [hlim]
  refine total_upd .x10 (v := w1) ?_ ?_
  · rv_mem
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact hv3
  rv_symTH hp stop [738] with [hlim]
  refine total_upd .x13 (v := (v0).reverse) ?_ ?_
  · rv_mem
    rw [← reverse_net]
    simp only [swapBits, bswap]
  rv_symTH hp stop [846] with [hlim]
  refine total_upd .x11 (v := Model.clmulLow (a0).reverse (v0).reverse) ?_ ?_
  · rv_mem
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [1000] with [hlim]
  refine total_upd .x12 (v := lo128 (Model.clmul (a0) (v0))) ?_ ?_
  · rv_mem
    rw [Model.clmul, lo128_join]
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [1004] with [hlim]
  refine total_upd .x13 (v := (Model.clmulLow a0.reverse v0.reverse).reverse) ?_ ?_
  · rv_mem
    rw [← reverse_net (Model.clmulLow _ _)]
    simp only [swapBits, bswap]
  rv_symTH hp stop [1126] with [hlim]
  refine total_upd .x13 (v := (v1).reverse) ?_ ?_
  · rv_mem
    rw [← reverse_net]
    simp only [swapBits, bswap]
  rv_symTH hp stop [1236] with [hlim]
  refine total_upd .x11 (v := Model.clmulLow (a1).reverse (v1).reverse) ?_ ?_
  · rv_mem
    simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3]
    ac_rfl
  rv_symTH hp stop [1300] with [hlim]
  refine total_upd .x28 (v := cls3v a1 v1 &&& 0x8888888888888888#64) ?_ ?_
  · rv_mem
    simp only [cls3v]
    ac_rfl
  rv_symTH hp stop [1310] with [hlim]
  refine total_upd .x8 (v := v0 ^^^ v1) ?_ ?_
  · rv_mem
    exact BitVec.xor_comm _ _
  refine total_upd .x10 (v := cls0v a1 v1 &&& 0x1111111111111111#64 ||| cls1v a1 v1 &&& 0x2222222222222222#64)
    ?_ ?_
  · rv_mem
    simp only [cls0v, cls1v]
    ac_rfl
  refine total_upd .x11 (v := bswap (Model.clmulLow a1.reverse v1.reverse) &&& 0x0f0f0f0f0f0f0f0f#64) ?_ ?_
  · rv_mem
    simp only [bswap]
  refine total_upd .x12 (v := bswap (Model.clmulLow a1.reverse v1.reverse) >>> 4) ?_ ?_
  · rv_mem
    simp only [bswap]
  refine total_upd .x14 (v := cls2v a1 v1 &&& 0x4444444444444444#64) ?_ ?_
  · rv_mem
    simp only [cls2v]
    ac_rfl
  have hV' : Model.limbs ((part xs aff j).getD (2 * j) 0) = (v0, v1) := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hV
  have hW' : Model.limbs ((part xs aff j).getD (2 * j + 1) 0) = (w0, w1) := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hWw
  exact body2 hp hlim hal hW hP8 hPb hn0 hPt hnext hexit hj hB hA hV' hW' hc hd hF0 hcode hS hFW
    (by rv_mem; rfl) (by rv_mem; rfl) (by rv_mem; rfl) (by rv_mem; rfl) (by rv_mem; rfl)
    (by rv_mem; rfl) (by rv_mem; rfl) (by rv_mem; rfl)

end Rv64mc.ProofF.Whir.FoldRow
