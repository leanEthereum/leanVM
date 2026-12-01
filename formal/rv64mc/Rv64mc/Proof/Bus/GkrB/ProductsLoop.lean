/-
  Rv64mc.Proof.Bus.GkrB.ProductsLoop

  The products' loop in `verify_gkr_grand_products` with no abort (instructions 254 to 287): `GkrT.ProductsLoop`'s
  parts with `PX` carried. The products' stores land in their own buffer, above the children's (`px_st`); `E::mul`
  and `poly_eval` write nothing of the caller's and keep `NEXT` (`px_call`). After `poly_eval` the challenges' length
  comes back from `sp + 0x18` into `x25`, as `GInvB` reads it. `prod_okB` assembles the products' part from
  instruction 202 with `pr_okB`.

  ## Main definitions

  * `FlInvB`: `FlInv` with `PX`

  ## Main results

  * `px_st`, `px_call`
  * `st_okB`, `fold_loopB`, `pl_loopB`, `pe_okB`, `prod_okB`
-/

import Rv64mc.Proof.Bus.GkrB.Products

namespace Rv64mc.Proof.Bus.GkrB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **`PX` across a store into the products' buffer**, above the children's. -/
theorem px_st {N0 c : Nat} {layer q a v : Word} {k : Nat} (hO : OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hP : PMem env ret top regs m layer k q M) (hk : 0 < k)
    (hk3 : k ≤ 3) (ha1 : q.toNat + 96 ≤ a.toNat) (ha2 : a.toNat + 8 ≤ (env.next M).toNat)
    (h : PX env top regs N0 layer k q c M) : PX env top regs N0 layer k q c (M.setMem a v) := by
  have hBl := hP.2.2.2.2.2.1.resolve_left (by omega)
  have hB := hP.1
  have hlay := env.layout
  have hnM := hB.1.1.2.1
  have hT := (tr_low hO hB).1
  have hn0 := hBl.1
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h
  have hfr : ∀ b : Word, 18446744073709551200 ≤ b.toNat → (M.setMem a v).getMem (top + b) = M.getMem (top + b) :=
    fun b hb => rd_set (by have := b.isLt; rw [BitVec.toNat_add]; omega)
  refine ⟨⟨by rw [next_set (.inl (by omega))]; exact h1, ?_, by rw [hfr _ (by decide)]; exact h3, h4⟩,
    by rw [hfr _ (by decide)]; exact h5, h6.keep fun j hj => rd_set ?_⟩
  · rw [rd_set (by rcases hT with h | h <;> omega)]; exact h2
  · have := (env.next M).isLt
    rw [toNat_add_ofNat (by omega)]
    omega

/-- **`PX` across a call writing nothing of the caller's**, `NEXT` kept. -/
theorem px_call {N0 c : Nat} {layer q : Word} {k : Nat} {X : MachineState} (hO : OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hk3 : k ≤ 3) (hP : PMem env ret top regs m layer k q M)
    (hf : env.Frame (top + 18446744073709551200#64) (fun _ => False) M X) (hc : X.code = M.code)
    (hs : env.Static X) (hk : ∀ a : Word, top + 18446744073709551200#64 ≤ a → X.getMem a = M.getMem a)
    (hn : (env.next X).toNat ≤ (env.next M).toNat + 0) (h : PX env top regs N0 layer k q c M) :
    PX env top regs N0 layer k q c X :=
  px_none hO hP.1 hlim hk3 hP.2.2.2.2.2.1 h hn (base_none hP.1 hlim hf hc hs hk).2

set_option rv_sym.heap true in
/-- **A product stored with no abort** (instruction 247), the `j`-th: at `pp + 16 j`, then the loop's head with
    `j + 1` (254) or, after the last, `poly_eval` (273). -/
theorem st_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (layer : Word) (N0 : Nat) (k : Nat)
    (q pp : Word) (j : Nat)
    (ih : ∀ R M, QInvB env ret top regs m N0 layer k q pp (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 508, ret, top⟩ :: rest, R, M⟩)
    (hPe : ∀ q R M, PeInvB env ret top regs m N0 layer k q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 546, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, QInvB env ret top regs m N0 layer k q pp j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 494, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, hl0, h18, h19, h20, h23, h25, h26, h27, hjk, hk3, hP, hqp, hpn, hpa⟩, hPX⟩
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
  have hX := PLift.up (And.intro hP hPX)
  clear hP hPX h2 h8 h9 h18 h19 h20 h23 h25 h26 h27
  rv_introT hR
  rv_symT hp stop [508, 546] with [hlim]
  all_goals
    obtain ⟨p1, n1⟩ := pmem_st (v := R .x10) hC.tO hlim hX.down.1 (by omega) hk3 (by rw [e1]; omega)
      (by rw [e1]; omega)
    obtain ⟨p2, n2⟩ := pmem_st (v := R .x11) hC.tO hlim p1 (by omega) hk3 (by rw [e2]; omega)
      (by rw [e2, n1]; omega)
    have x1 := px_st (v := R .x10) hC.tO hlim hX.down.1 (by omega) hk3 (by rw [e1]; omega) (by rw [e1]; omega)
      hX.down.2
    have x2 := px_st (v := R .x11) hC.tO hlim p1 (by omega) hk3 (by rw [e2]; omega) (by rw [e2, n1]; omega) x1
    have ej : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]
  · have hk : j + 1 = k := by
      have := congrArg BitVec.toNat (ej.symm.trans hc)
      simp only [BitVec.toNat_ofNat] at this; omega
    have hq1 := (hX.down.1.2.2.2.2.2.1.resolve_left (by omega)).1
    exact hPe _ _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, by show BitVec.ofNat 64 j + 1#64 = _; rw [ej, hk], hk3,
      p2, .inr ⟨show _ ≤ pp.toNat by omega, show pp.toNat + _ ≤ _ by rw [n2, n1]; exact hpn, hpa⟩⟩, x2⟩
  · refine ih _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, rfl, ej, ej, ?_, hk3, p2, hqp, by rw [n2, n1]; exact hpn,
      hpa⟩, x2⟩
    by_contra h
    exact hc (by rw [ej, show j + 1 = k by omega])

/-- `FlInv` with `PX` within `c4`. -/
def FlInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N0 : Nat) (layer : Word) (k : Nat)
    (q pp : Word) (c : Nat) (b : Word) (n j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  FlInv env ret top regs m layer k q pp c b n j R M ∧ PX env top regs N0 layer k q (c4 (dN regs)) M

set_option rv_sym.heap true in
/-- **The fold over child `c` with no abort** (instruction 266): `E::mul` of the accumulator by the element at
    `b + 16 j`, then the next element or, after the last, the product's store (247). The measure is `n - j`. -/
theorem fold_loopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 416 + needM ≤ need) (hem : MuW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (layer : Word) (N0 : Nat) (k : Nat) (q pp : Word) (c : Nat) (b : Word) (n : Nat)
    (hst : ∀ R M, QInvB env ret top regs m N0 layer k q pp c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 494, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ j, j + d = n ∧ FlInvB env ret top regs m N0 layer k q pp c b n j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 532, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨j, hjd, ⟨hI, h24, h21, hjn, hb0, hbe, hba⟩, hPX⟩ ih => ?_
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
  have hX := PLift.up (And.intro hP hPX)
  clear hP hPX h2 h8 h9 h18 h19 h20 h23 h25 h26 h27 h24 h21
  rv_introT hR
  rv_symT hp stop [532, 494] with [hL, hlim] using [hem]
  all_goals
    have hP' := pmem_none hlim hk3 hX.down.1 hret1_14 hret1_19 hret1_15 keep1_1
    have hx' := px_call hC.tO hlim hk3 hX.down.1 hret1_14 hret1_19 hret1_15 keep1_1 hret1_18 hX.down.2
    have hn1 := hret1_14.1
  · have hj : j + 1 < n := by
      by_contra h
      exact hc (by rw [cur_next, show j + 1 = n by omega])
    refine ih (d - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hik,
      hk3, hP', hqp, by omega, hpa⟩, cur_next b j, rfl, hj, hb0, hbe, hba⟩, hx'⟩
  · exact hst _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hik, hk3, hP', hqp, by omega, hpa⟩, hx'⟩

set_option rv_sym.heap true in
/-- **The products' loop with no abort** (instruction 254), `c` of `k` products stored: child `c`'s length, then
    its product (`fold_loopB`, or `1` when empty) stored (`st_okB`), back to the head with `c + 1` or, after the
    last, `poly_eval` (273). The measure is `k - c`. -/
theorem pl_loopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 416 + needM ≤ need) (hem : MuW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (layer : Word) (N0 : Nat) (k : Nat) (q pp : Word)
    (hPe : ∀ q R M, PeInvB env ret top regs m N0 layer k q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 546, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ c, c + d = k ∧ QInvB env ret top regs m N0 layer k q pp c R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 508, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) _ fun d R M ⟨c, hcd, hI, hPX⟩ ih => ?_
  obtain ⟨h2, h8, h9, hl0, h18, h19, h20, h23, h25, h26, h27, hik, hk3, hP, hqp, hpn, hpa⟩ := hI
  have hst := st_okB env p i L hp hstk (by omega) h16 hW hC layer N0 k q pp c
    (fun R M h => ih (d - 1) R M (by omega) ⟨c + 1, by omega, h⟩) hPe
  have hfl := fun b n => fold_loopB env p i L hp hL hnM hem hstk h16 hW hC layer N0 k q pp c b n hst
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
  have hX := PLift.up (And.intro hP hPX)
  clear hP hPX h2 h8 h9 h18 h19 h20 h23 h25 h26 h27
  rv_introT hR
  rv_symT hp stop [532, 494] with [hlim]
  · rv_symT hp stop [494] with [hlim]
    exact hst _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hik, hk3, hX.down.1, hqp, hpn, hpa⟩,
      hX.down.2⟩
  · rw [b16] at hc
    rw [b8, b16]
    obtain ⟨hb, hlc, hcap⟩ := hX.down.1.2.2.2.2.2.2 c hik
    rcases hb with hb | ⟨hb0, hbl, hba⟩
    · exact absurd hc (by intro h; apply h; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)
    unfold Env.Live at hbl
    have hn0 : (M.getMem (q + BitVec.ofNat 64 (24 * c + 16))).toNat ≠ 0 := fun h =>
      hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    refine hfl _ _ (M.getMem (q + BitVec.ofNat 64 (24 * c + 16))).toNat _ _ ⟨0, by omega, ⟨⟨rfl, rfl, rfl, hl0, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, hik, hk3, hX.down.1, hqp,
      hpn, hpa⟩, rfl, end_eq _ _, by omega, hb0, ?_, hba⟩, hX.down.2⟩
    have := Nat.mul_le_mul_right 16 hlc
    omega

set_option rv_sym.heap true in
/-- **`poly_eval` over the products and the comparison with no abort** (instruction 273): to the claim's mismatch
    (441) or the values' part (287), the challenges' length back in `x25`. -/
theorem pe_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 416 + needP ≤ need) (hpe : PeW env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word) (N0 : Nat) (k : Nat)
    (q : Word)
    (hG : ∀ R M, GInvB env ret top regs m N0 layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PeInvB env ret top regs m N0 layer k q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 546, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, hl0, h18, h19, h20, h23, h26, hk3, hP, hpp⟩, hPX⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x20 = q ∧ R .x23 = BitVec.ofNat 64 k ∧ R .x26 = BitVec.ofNat 64 k :=
    ⟨h2, h8, h9, h18, h19, h20, h23, h26⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hs00 := hP.1.1.2.2.1
  have hn0 := hP.1.1.1.1
  have hk64 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  have hX := PLift.up (And.intro hP hPX)
  clear hP hPX h2 h8 h9 h18 h19 h20 h23 h26
  rv_introT hR
  rv_symT hp stop [882, 574] with [hL, hlim] using [hpe]
  all_goals
    have hx' := px_call hC.tO hlim hk3 hX.down.1 hret1_14 hret1_17 hret1_15 keep1_1 hret1_16 hX.down.2
    obtain ⟨b, h30, h68, hV, h8, hBl, hCh⟩ := pmem_none hlim hk3 hX.down.1 hret1_14 hret1_17 hret1_15 keep1_1
  · exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 882 (by omega) _ _ ⟨rfl, rfl, b⟩
  · exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 882 (by omega) _ _ ⟨rfl, rfl, b⟩
  · refine hG _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, ?_, hk3, b, h30, h68, ?_, hBl, hCh⟩, hx'.1, hX.down.2.2.1,
      hx'.2.2⟩
    · show M.getMem _ = _
      rw [← kp_above keep1_1 hlim (by decide)]; exact h8
    · show VecOk env m1 _ _ (M.getMem (top + 18446744073709551224#64))
      rw [← kp_above keep1_1 hlim (by decide)]; exact hV

/-- **The products' part with no abort** (instructions 202 to 287): from the children collected to the values'
    part, or an error's stores. -/
theorem prod_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR needM needP : Nat} (hnA : 416 + needA ≤ need) (hnR : 416 + needR ≤ need)
    (hnM : 416 + needM ≤ need) (hnP : 416 + needP ≤ need) (hal : AlW env p L.alloc.idx needA)
    (hrs : RsW env p L.reserve.idx needR) (hem : MuW env p L.mul.idx needM) (hpe : PeW env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (_hCB : CtxB env regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word) (N0 : Nat) (k : Nat)
    (hG : ∀ R M, GInvB env ret top regs m N0 layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, DInvB env ret top regs m N0 layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩ :=
  have hPe := fun q => pe_okB env p i L hp hL hnP hpe hstk h16 hW hC hfin layer N0 k q hG
  pr_okB env p i L hp hL hnA hnR hal hrs hstk h16 hW hC hfin layer N0 k hG
    (fun q pp R M h => pl_loopB env p i L hp hL hnM hem hstk h16 hW hC layer N0 k q pp hPe k R M ⟨0, by omega, h⟩) hPe

/-- info: 'Rv64mc.Proof.Bus.GkrB.prod_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prod_okB

end Rv64mc.Proof.Bus.GkrB
