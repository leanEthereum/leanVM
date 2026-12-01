/-
  Rv64mc.Proof.Bus.GkrT.ProductsLoop

  The products' loop in `verify_gkr_grand_products` (instructions 254 to 287): for each child `c < k`, the product
  of its elements (`E::mul` folded from `1`, `fold_loop`, measure `n - j`) stored at `pp + 16 c` (`st_ok`), the
  loop's measure `k - c` (`pl_loop`); then `poly_eval` over the products and the comparison with the claim
  (`pe_ok`), to the values' part (`GInv`) or the mismatch's stores. `prod_ok` assembles the products' part from
  instruction 202 with `pr_ok`.

  ## Main definitions

  * `FlInv`: the fold's head

  ## Main results

  * `pmem_st`, `pmem_none`, `cur_lo`, `cur_next`, `end_eq`
  * `st_ok`, `fold_loop`, `pl_loop`, `pe_ok`, `prod_ok`
-/

import Rv64mc.Proof.Bus.GkrT.ProductsOk

namespace Rv64mc.Proof.Bus.GkrT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **`PMem` across a store into the products' buffer**, above the children's. -/
theorem pmem_st {layer q a v : Word} {k : Nat} (hO : OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hP : PMem env ret top regs m layer k q M) (hk : 0 < k)
    (hk3 : k ≤ 3)
    (ha1 : q.toNat + 96 ≤ a.toNat) (ha2 : a.toNat + 8 ≤ (env.next M).toNat) :
    PMem env ret top regs m layer k q (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  obtain ⟨hB, h30, h68, hV, h8, hBl, hCh⟩ := hP
  have hBl' := hBl.resolve_left (by omega)
  have hnM := hB.1.1.2.1
  have := env.layout
  obtain ⟨b, n1⟩ := base_fresh hO hB hlim (a := a) (v := v) (by have := hBl'.1; omega) ha2
  have r : ∀ c : Word, 18446744073709551200 ≤ c.toNat → (M.setMem a v).getMem (top + c) = M.getMem (top + c) :=
    fun c hc => rd_set (by have := c.isLt; rw [BitVec.toNat_add]; omega)
  refine ⟨⟨b, by rw [r _ (by decide)]; exact h30, by rw [r _ (by decide)]; exact h68, ?_,
    by rw [r _ (by decide)]; exact h8, .inr (by unfold Blk; rw [n1]; exact hBl'), ?_⟩, n1⟩
  · rw [r _ (by decide), r _ (by decide), r _ (by decide)]; exact hV.mono (by rw [n1])
  · refine hCh.keep (fun j hj o ho _ => rd_set ?_) (by rw [n1])
    rw [toNat_add_ofNat (by have := hBl'.2.1; omega)]
    have := hBl'.2.1
    omega

set_option rv_sym.heap true in
/-- **A product stored** (instruction 247), the `i`-th: at `pp + 16 i`, then the loop's head with `i + 1` (254) or,
    after the last, `poly_eval` (273). -/
theorem st_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (layer : Word) (k : Nat)
    (q pp : Word) (j : Nat)
    (ih : ∀ R M, QInv env ret top regs m layer k q pp (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 508, ret, top⟩ :: rest, R, M⟩)
    (hPe : ∀ q R M, PeInv env ret top regs m layer k q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 546, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, QInv env ret top regs m layer k q pp j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 494, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h9, hl0, h18, h19, h20, h23, h25, h26, h27, hjk, hk3, hP, hqp, hpn, hpa⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x20 = q ∧ R .x23 = BitVec.ofNat 64 k ∧ R .x25 = pp ∧
    R .x26 = BitVec.ofNat 64 j ∧ R .x27 = BitVec.ofNat 64 j := ⟨h2, h8, h9, h18, h19, h20, h23, h25, h26, h27⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hq0 : 268435456 ≤ q.toNat := by
    have := hW.next_ge; have := (hP.2.2.2.2.2.1.resolve_left (by omega)).1; omega
  have hhe := hW.heapEnd_le
  have e1 : (pp + BitVec.ofNat 64 j <<< 4).toNat = pp.toNat + 16 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have e2 : (pp + BitVec.ofNat 64 j <<< 4 + 8#64).toNat = pp.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega), e1]
  have hX := PLift.up hP
  clear hP h2 h8 h9 h18 h19 h20 h23 h25 h26 h27
  rv_introT hR
  rv_symT hp stop [508, 546] with [hlim]
  all_goals
    obtain ⟨p1, n1⟩ := pmem_st (v := R .x10) hC.tO hlim hX.down (by omega) hk3 (by rw [e1]; omega) (by rw [e1]; omega)
    obtain ⟨p2, n2⟩ := pmem_st (v := R .x11) hC.tO hlim p1 (by omega) hk3 (by rw [e2]; omega)
      (by rw [e2, n1]; omega)
    have ej : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]
  · have hk : j + 1 = k := by
      have := congrArg BitVec.toNat (ej.symm.trans hc)
      simp only [BitVec.toNat_ofNat] at this; omega
    have hq1 := (hX.down.2.2.2.2.2.1.resolve_left (by omega)).1
    exact hPe _ _ _ ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, by show BitVec.ofNat 64 j + 1#64 = _; rw [ej, hk], hk3,
      p2, .inr ⟨show _ ≤ pp.toNat by omega, show pp.toNat + _ ≤ _ by rw [n2, n1]; exact hpn, hpa⟩⟩
  · refine ih _ _ ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, rfl, ej, ej, ?_, hk3, p2, hqp, by rw [n2, n1]; exact hpn,
      hpa⟩
    by_contra h
    exact hc (by rw [ej, show j + 1 = k by omega])

/-- The fold's cursor less `8`, as a number. -/
theorem cur_lo (b : Word) (j : Nat) (h : b.toNat + 16 * j + 8 < 2 ^ 64) :
    (b + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64).toNat = b.toNat + 16 * j := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
  simp only [BitVec.reduceAdd, BitVec.add_zero]
  rw [toNat_add_ofNat (by omega)]

/-- The fold's cursor advanced. -/
theorem cur_next (b : Word) (j : Nat) :
    b + BitVec.ofNat 64 (16 * j + 8) + 16#64 = b + BitVec.ofNat 64 (16 * (j + 1) + 8) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * j + 8 + 16 = 16 * (j + 1) + 8 by omega]

/-- **`PMem` across a call writing nothing of the caller's.** -/
theorem pmem_none {layer q : Word} {k : Nat} {X : MachineState} (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hk3 : k ≤ 3) (hP : PMem env ret top regs m layer k q M)
    (hf : env.Frame (top + 18446744073709551200#64) (fun _ => False) M X) (hc : X.code = M.code)
    (hs : env.Static X) (hk : ∀ a : Word, top + 18446744073709551200#64 ≤ a → X.getMem a = M.getMem a) :
    PMem env ret top regs m layer k q X := by
  obtain ⟨hB, h30, h68, hV, h8, hBl, hCh⟩ := hP
  obtain ⟨b, kk⟩ := base_none hB hlim hf hc hs hk
  have hq := chOk_hk (fun a _ h2 => kk a (.inl h2)) hf.1 hk3 hBl hCh
  refine ⟨b, ?_, ?_, ?_, ?_, hq.1, hq.2⟩
  · rw [kp_above hk hlim (by decide)]; exact h30
  · rw [kp_above hk hlim (by decide)]; exact h68
  · rw [kp_above hk hlim (by decide), kp_above hk hlim (by decide), kp_above hk hlim (by decide)]
    exact hV.mono hf.1
  · rw [kp_above hk hlim (by decide)]; exact h8

/-- The fold's end, `b + 8 + (l << 4)`. -/
theorem end_eq (b l : Word) :
    b + 8#64 + l <<< 4 = b + BitVec.ofNat 64 (16 * l.toNat + 8) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The fold's head (instruction 266), `j` of the child's `n` elements multiplied: `QInv`, the cursor `x24` at
    `b + 16 j + 8` and the end `x21` at `b + 16 n + 8`, the child's buffer `b` in the heap's window. -/
def FlInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (layer : Word) (k : Nat)
    (q pp : Word) (c : Nat) (b : Word) (n j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  QInv env ret top regs m layer k q pp c R M ∧ R .x24 = b + BitVec.ofNat 64 (16 * j + 8) ∧
    R .x21 = b + BitVec.ofNat 64 (16 * n + 8) ∧ j < n ∧ 0x10000000 ≤ b.toNat ∧
    b.toNat + 16 * n ≤ env.heapEnd.toNat ∧ b.toNat % 8 = 0

set_option rv_sym.heap true in
/-- **The fold over child `i`** (instruction 266): `E::mul` of the accumulator by the element at `b + 16 j`, then
    the next element or, after the last, the product's store (247). The measure is `n - j`. -/
theorem fold_loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 416 + needM ≤ need) (hem : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (layer : Word) (k : Nat) (q pp : Word) (c : Nat) (b : Word) (n : Nat)
    (hst : ∀ R M, QInv env ret top regs m layer k q pp c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 494, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ j, j + d = n ∧ FlInv env ret top regs m layer k q pp c b n j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 532, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, hI, h24, h21, hjn, hb0, hbe, hba⟩ ih => ?_
  obtain ⟨h2, h8, h9, hl0, h18, h19, h20, h23, h25, h26, h27, hik, hk3, hP, hqp, hpn, hpa⟩ := hI
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x20 = q ∧ R .x23 = BitVec.ofNat 64 k ∧ R .x25 = pp ∧
    R .x26 = BitVec.ofNat 64 c ∧ R .x27 = BitVec.ofNat 64 c ∧ R .x24 = b + BitVec.ofNat 64 (16 * j + 8) ∧
    R .x21 = b + BitVec.ofNat 64 (16 * n + 8) := ⟨h2, h8, h9, h18, h19, h20, h23, h25, h26, h27, h24, h21⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hhe := hW.heapEnd_le
  have e1 := cur_lo b j (by omega)
  have e2 : (b + BitVec.ofNat 64 (16 * j + 8)).toNat = b.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have hs00 := hP.1.1.2.2.1
  have hn0 := hP.1.1.1.1
  have hX := PLift.up hP
  clear hP h2 h8 h9 h18 h19 h20 h23 h25 h26 h27 h24 h21
  rv_introT hR
  rv_symT hp stop [532, 494] with [hL, hlim] using [hem]
  all_goals
    have hP' := pmem_none hlim hk3 hX.down hret1_14 hret1_18 hret1_15 keep1_1
    have hn1 := hret1_14.1
  · have hj : j + 1 < n := by
      by_contra h
      exact hc (by rw [cur_next, show j + 1 = n by omega])
    refine ih (d - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hik,
      hk3, hP', hqp, by omega, hpa⟩, cur_next b j, rfl, hj, hb0, hbe, hba⟩
  · exact hst _ _ ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hik, hk3, hP', hqp, by omega, hpa⟩

set_option rv_sym.heap true in
/-- **The products' loop** (instruction 254), `c` of `k` products stored: child `c`'s length, then its product
    (`fold_loop`, or `1` when empty) stored (`st_ok`), back to the head with `c + 1` or, after the last, `poly_eval`
    (273). The measure is `k - c`. -/
theorem pl_loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 416 + needM ≤ need) (hem : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (layer : Word) (k : Nat) (q pp : Word)
    (hPe : ∀ q R M, PeInv env ret top regs m layer k q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 546, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ c, c + d = k ∧ QInv env ret top regs m layer k q pp c R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 508, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨c, hcd, hI⟩ ih => ?_
  obtain ⟨h2, h8, h9, hl0, h18, h19, h20, h23, h25, h26, h27, hik, hk3, hP, hqp, hpn, hpa⟩ := hI
  have hst := st_ok env p i L hp hstk (by omega) h16 hW hC layer k q pp c
    (fun R M h => ih (d - 1) R M (by omega) ⟨c + 1, by omega, h⟩) hPe
  have hfl := fun b n => fold_loop env p i L hp hL hnM hem hstk h16 hW layer k q pp c b n hst
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x20 = q ∧ R .x23 = BitVec.ofNat 64 k ∧ R .x25 = pp ∧
    R .x26 = BitVec.ofNat 64 c ∧ R .x27 = BitVec.ofNat 64 c := ⟨h2, h8, h9, h18, h19, h20, h23, h25, h26, h27⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hhe := hW.heapEnd_le
  have hBl := hP.2.2.2.2.2.1.resolve_left (by omega)
  have hq0 : 268435456 ≤ q.toNat := by have := hW.next_ge; have := hBl.1; omega
  have hq1 := hBl.2.1
  have e24 : BitVec.ofNat 64 c <<< 4 + BitVec.ofNat 64 c <<< 3 = BitVec.ofNat 64 (24 * c) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have b16 : q + (BitVec.ofNat 64 c <<< 4 + BitVec.ofNat 64 c <<< 3) + 16#64 = q + BitVec.ofNat 64 (24 * c + 16) := by
    rw [e24, BitVec.add_assoc, ← BitVec.ofNat_add]
  have b8 : q + (BitVec.ofNat 64 c <<< 4 + BitVec.ofNat 64 c <<< 3) + 8#64 = q + BitVec.ofNat 64 (24 * c + 8) := by
    rw [e24, BitVec.add_assoc, ← BitVec.ofNat_add]
  have a16 : (q + (BitVec.ofNat 64 c <<< 4 + BitVec.ofNat 64 c <<< 3) + 16#64).toNat = q.toNat + (24 * c + 16) := by
    rw [b16, toNat_add_ofNat (by omega)]
  have a8 : (q + (BitVec.ofNat 64 c <<< 4 + BitVec.ofNat 64 c <<< 3) + 8#64).toNat = q.toNat + (24 * c + 8) := by
    rw [b8, toNat_add_ofNat (by omega)]
  have hX := PLift.up hP
  clear hP h2 h8 h9 h18 h19 h20 h23 h25 h26 h27
  rv_introT hR
  rv_symT hp stop [532, 494] with [hlim]
  · rv_symT hp stop [494] with [hlim]
    exact hst _ _ ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hik, hk3, hX.down, hqp, hpn, hpa⟩
  · rw [b16] at hc
    rw [b8, b16]
    obtain ⟨hb, hlc, hcap⟩ := hX.down.2.2.2.2.2.2 c hik
    rcases hb with hb | ⟨hb0, hbl, hba⟩
    · exact absurd hc (by intro h; apply h; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)
    unfold Env.Live at hbl
    have hn0 : (M.getMem (q + BitVec.ofNat 64 (24 * c + 16))).toNat ≠ 0 := fun h =>
      hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    refine hfl _ _ (M.getMem (q + BitVec.ofNat 64 (24 * c + 16))).toNat _ _ ⟨0, by omega, ⟨rfl, rfl, rfl, hl0, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, hik, hk3, hX.down, hqp,
      hpn, hpa⟩, rfl, end_eq _ _, by omega, hb0, ?_, hba⟩
    have := Nat.mul_le_mul_right 16 hlc
    omega

set_option rv_sym.heap true in
/-- **`poly_eval` over the products and the comparison** (instruction 273): to the claim's mismatch (441) or the
    values' part (287). -/
theorem pe_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 416 + needP ≤ need)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word) (k : Nat) (q : Word)
    (hG : ∀ R M, GInv env ret top regs m layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PeInv env ret top regs m layer k q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 546, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h9, hl0, h18, h19, h20, h23, h26, hk3, hP, hpp⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hpe' := Multilinear.PolyEvalSafeT.polySafe hpe
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x20 = q ∧ R .x23 = BitVec.ofNat 64 k ∧ R .x26 = BitVec.ofNat 64 k :=
    ⟨h2, h8, h9, h18, h19, h20, h23, h26⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hs00 := hP.1.1.2.2.1
  have hn0 := hP.1.1.1.1
  have hk64 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  have hX := PLift.up hP
  clear hP h2 h8 h9 h18 h19 h20 h23 h26
  rv_introT hR
  rv_symT hp stop [882, 574] with [hL, hlim] using [hpe']
  all_goals obtain ⟨b, h30, h68, hV, h8, hBl, hCh⟩ := pmem_none hlim hk3 hX.down hret1_14 hret1_16 hret1_15 keep1_1
  · exact err_ok env p i L hp hstk (by omega) hW h16 hC hfin 882 (by omega) _ _ ⟨rfl, rfl, b⟩
  · exact err_ok env p i L hp hstk (by omega) hW h16 hC hfin 882 (by omega) _ _ ⟨rfl, rfl, b⟩
  · refine hG _ _ ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, ?_, hk3, b, h30, h68, ?_, hBl, hCh⟩
    · show M.getMem _ = _
      rw [← kp_above keep1_1 hlim (by decide)]; exact h8
    · show VecOk env m1 _ _ (M.getMem (top + 18446744073709551224#64))
      rw [← kp_above keep1_1 hlim (by decide)]; exact hV

/-- **The products' part** (instructions 202 to 287): from the children collected to the values' part, or an
    error's stores. -/
theorem prod_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR needM needP : Nat} (hnA : 416 + needA ≤ need)
    (hnH : 416 + needH ≤ need) (hnR : 416 + needR ≤ need) (hnM : 416 + needM ≤ need) (hnP : 416 + needP ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hem : Field.EMulT.specT env p L.mul.idx needM)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word) (k : Nat)
    (hG : ∀ R M, GInv env ret top regs m layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, DInv env ret top regs m layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩ :=
  have hPe := fun q => pe_ok env p i L hp hL hnP hpe hstk h16 hW hC hfin layer k q hG
  pr_ok env p i L hp hL hnA hnH hnR hal hhe hrs hstop hstk h16 hW hC hfin layer k hG
    (fun q pp R M h => pl_loop env p i L hp hL hnM hem hstk h16 hW hC layer k q pp hPe k R M ⟨0, by omega, h⟩) hPe

end Rv64mc.Proof.Bus.GkrT
