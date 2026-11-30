/-
  Rv64mc.Proof.Bus.GkrB.Products

  The children's products in `verify_gkr_grand_products` with no abort, their setup (instructions 202 to 254 or
  273): `GkrT.ProductsOk.pr_ok` with no `handle_error`. The capacity check of `k << 4` bytes is refuted by `k ≤ 3`,
  `alloc(16 k)` (at most `55` bytes) by `AllocPost` never null, and `reserve(k)` on the header `(k, buffer, 0)` grows
  nothing, within `279` bytes (`rs_sealedB`). Every invariant carries `PX`: `LX` (within `c3` before `alloc`, `c4`
  after `reserve`), the challenges' length at `sp + 0x18` (where the setup stores `x25`) and the children's lengths.

  ## Main definitions

  * `RsPreB`, `RsPostB`: `reserve`'s sealed contract with no abort
  * `PX`: what the products carry besides `GkrT.PMem`; `QInvB`, `PeInvB`: `QInv`, `PeInv` with `PX`

  ## Main results

  * `rs_sealedB`, `ChLen.keep`, `chLen_slot`, `chLen_hk`, `px_none`, `px_slot`
  * `pr_okB`
-/

import Rv64mc.Proof.Bus.GkrB.Fin

namespace Rv64mc.Proof.Bus.GkrB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `HKeep` across stores into the frame. -/
local macro "hks" : tactic => `(tactic| exact hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hnM)

set_option hygiene false in
/-- `HKeep` across stores into the frame after `alloc`. -/
local macro "hks'" : tactic =>
  `(tactic| exact hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret2_14.2.1)

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-! ### `reserve` -/

/-- `reserve`'s arguments with no abort, sealed: `RsPre` and the heap holding `279` bytes. -/
@[irreducible] def RsPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  RsPre env ret top regs m k r M' ∧ (env.next M').toNat + 279 ≤ env.heapEnd.toNat

/-- After `reserve` with no abort, sealed: `RsPost`, its heap use within `279`, the tag kept. -/
@[irreducible] def RsPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  RsPost env ret top regs m r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + 279 ∧
    m'.getMem (regs .x12) = M'.getMem (regs .x12)

/-- `reserve`'s budget on the header `(k, buffer, 0)` with the additional `k ≤ 3`. -/
private theorem rs_budget {k : Nat} (hk : k ≤ 3) : (2 * k + 0 + k + 8) * 16 + 7 ≤ 279 := by omega

/-- **`reserve`'s second contract at its call**, from `RsPreB` to `RsPostB`. -/
theorem rs_sealedB {p : Lprog (Op Reg) Reg} {j needR : Nat} (hrs : RsW env p j needR)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (k : Nat) :
    HoldsT env p j needR (RsPreB env ret top regs m k) (RsPostB env ret top regs m) GrowOut := by
  have hsl : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
  have ec : rvCapAt (top + 18446744073709551336#64) = top + 18446744073709551336#64 := by
    simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
  have ep : rvPtrAt (top + 18446744073709551336#64) = top + 18446744073709551344#64 := by
    simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; rfl
  have el : top + 18446744073709551336#64 + 16#64 = top + 18446744073709551352#64 := by
    rw [BitVec.add_assoc]; rfl
  have ep8 : top + 18446744073709551336#64 + 8#64 = top + 18446744073709551344#64 := by
    rw [BitVec.add_assoc]; rfl
  refine Isa.TContract.mono hrs (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold RsPreB at hcp
    obtain ⟨hcp, hF⟩ := hcp
    unfold RsPre at hcp
    obtain ⟨e2, e10, e11, h0, h16, hb, hk, hB⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551336#64) (n := 24) (by omega)
      (by omega)
    have hc3 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    have h24 : Layouts.Vec.byteSize = 24 := rfl
    have h16' : Layouts.RawVecInner.byteSize = 16 := rfl
    have hk64 : k % 18446744073709551616 = k := Nat.mod_eq_of_lt (by omega)
    have own16 : env.Owned M' (top + 18446744073709551200#64) (top + 18446744073709551336#64) 16 :=
      ⟨ho.1.imp (fun h => by omega) id, by have := ho.2; omega⟩
    have hvt := vecT_of hw (by rw [hsl]; omega) h0 (by rw [ep8]) (by rw [el, h16])
      (⟨hb, by simp, by rw [hc3]; omega⟩ : VecOk env M' _ _ _)
    unfold Runtime.ReserveB.ReservePreB ReservePre GrowPre
    rw [e2, e10, ec, ep, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el, h0, h16]
    refine ⟨⟨ho, ⟨own16, by decide, by decide, by decide, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
    · rcases hb with hb | hb
      · exact .inl hb
      · exact .inr hb.2.1
    · rw [hc3]; omega
    · simp
    · exact hvt
    · rw [e11, hc3]; simp only [BitVec.toNat_ofNat]; omega
    · unfold Fits Runtime.ReserveB.reserveBudget
      rw [e10, e11, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el, h0, h16, hc3]
      simp only [BitVec.toNat_ofNat]
      have := rs_budget hk
      omega
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold RsPreB at hcp
    obtain ⟨hcp, -⟩ := hcp
    unfold RsPre at hcp
    obtain ⟨e2, e10, e11, h0, h16, -, hk, hB⟩ := hcp
    have e2' : top' = top + 18446744073709551200#64 := he.2.symm.trans e2
    subst e2'
    obtain ⟨⟨⟨-, hkp, -⟩, -, -⟩, hnb⟩ := hP
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold RsPostB RsPost
    rw [e10, e11, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el, h0, h16] at hkp
    have hc3 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    obtain ⟨k1, k2⟩ := hkp (by rw [hc3]; simp)
    simp only [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecPtr_eq, ep8] at k1 k2
    have ho : ∀ a, GrowOut r M' a → top.toNat - 280 ≤ a.toNat ∧ a.toNat < top.toNat - 264 := fun a h => by
      unfold GrowOut at h
      rw [e10, ec, ep] at h
      rcases h with h | h <;> rw [h]
      · rw [hsl]; omega
      · have : (top + 18446744073709551344#64).toNat = top.toNat - 272 := by tn
        rw [this]; omega
    have hsk : ∀ a, (a.toNat < (env.next M').toNat ∨ top.toNat - 416 ≤ a.toNat) → ¬ GrowOut r M' a →
        m'.getMem a = M'.getMem a := fun a h1 h2 => by
      have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
      rcases h1 with h1 | h1
      · exact hf.getMem_below_next hB.1.1.2.1 h1 h2
      · exact hf.getMem_above (by omega) (by omega) h2
    refine ⟨⟨base_post hB hlim hf hc hst (fun a h => .inl ⟨(ho a h).1.trans' (by omega), by have := ho a h; omega⟩)
      (sponge_keep hB hlim (fun a h1 h2 => ?_) fun a h => ⟨(ho a h).1.trans' (by omega), by have := ho a h; omega⟩),
      fkeep_of (lo := top.toNat - 280) (hi := top.toNat - 264) hO hB hlim hf (fun a h => .inl (ho a h)),
      hkeep_of hO hB hlim hf (fun a h => .inl ((ho a h).1.trans' (by omega))), ?_, ?_⟩, ?_, ?_⟩
    · rcases h1 with h1 | h1
      · exact hf.getMem_below_next hB.1.1.2.1 h1 h2
      · exact hf.getMem_above (by tn) h1 h2
    · rw [k1, h0]
    · exact k2
    · simp only [Runtime.ReserveB.reserveBudget, e10, e11, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq,
        el, h0, h16, hc3, BitVec.toNat_ofNat] at hnb
      have := rs_budget hk
      omega
    · have hT := (tr_low hO hB).1
      have hlT := hB.2.1.2.1.lt
      simp only [Layouts.Transcript.byteSize] at hlT
      refine hsk _ ?_ fun h => ?_
      · rcases hT with h | h
        · have := hB.1.1.2.1; have := hB.1.1.1; omega
        · omega
      · have := ho _ h
        have := env.layout
        have := hB.1.1.2.1
        have := hB.1.1.1
        rcases hT with h' | h' <;> omega

/-! ### What the products carry -/

/-- **What the products carry besides `PMem`**: `LX` within `c`, the challenges' length at `sp + 0x18`, the
    children's lengths. -/
def PX (env : Env) (top : Word) (regs : Reg → Word) (N0 : Nat) (layer : Word) (k : Nat) (q : Word) (c : Nat)
    (M : MachineState) : Prop :=
  LX env top regs N0 layer c M ∧ (M.getMem (top + 18446744073709551224#64)).toNat + layer.toNat = dN regs ∧
    ChLen M q k

/-- `ChLen` kept by a memory agreeing on the lengths' words. -/
theorem ChLen.keep {X : MachineState} {q : Word} {k : Nat} (h : ChLen M q k)
    (hk : ∀ j, j < k → X.getMem (q + BitVec.ofNat 64 (24 * j + 16)) = M.getMem (q + BitVec.ofNat 64 (24 * j + 16))) :
    ChLen X q k := fun j hj => by rw [hk j hj]; exact h j hj

/-- `ChLen` across a store into the frame. -/
theorem chLen_slot {q c v : Word} {k : Nat} (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hc1 : 18446744073709551200 ≤ c.toNat) (hk3 : k ≤ 3)
    (hq : k = 0 ∨ Blk env m M q 96) (h : ChLen M q k) : ChLen (M.setMem (top + c) v) q k := by
  rcases hq with rfl | hq
  · exact fun j hj => absurd hj (by omega)
  · exact h.keep fun j hj => rd_fq (n := 96) (by have := hq.2.1; omega) hlim (by omega) hc1

/-- `ChLen` kept by a memory keeping the function's heap (`HKeep`). -/
theorem chLen_hk {X : MachineState} {q : Word} {k : Nat} (hH : HKeep env m M X) (hk3 : k ≤ 3)
    (hq : k = 0 ∨ Blk env m M q 96) (h : ChLen M q k) : ChLen X q k := by
  rcases hq with rfl | hq
  · exact fun j hj => absurd hj (by omega)
  · have hw : q.toNat + 96 < 2 ^ 64 := by have := (env.next M).isLt; have := hq.2.1; omega
    refine h.keep fun j hj => hH _ ?_ ?_
    · rw [toNat_add_ofNat (by omega)]; have := hq.1; omega
    · rw [toNat_add_ofNat (by omega)]; have := hq.2.1; omega

/-- **`PX` across a call writing nothing of the caller's** (`base_none`'s reads), `NEXT` no higher. -/
theorem px_none {N0 c : Nat} {layer q : Word} {k : Nat} {X : MachineState} (hO : OwnedT env m top (regs .x12))
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hk3 : k ≤ 3)
    (hq : k = 0 ∨ Blk env m M q 96) (h : PX env top regs N0 layer k q c M)
    (hn : (env.next X).toNat ≤ (env.next M).toNat)
    (rd : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 416 ≤ a.toNat) → X.getMem a = M.getMem a) :
    PX env top regs N0 layer k q c X := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h
  have hT := (tr_low hO hB).1
  have hnM := hB.1.1.1
  refine ⟨⟨by omega, ?_, ?_, h4⟩, ?_, chLen_hk (fun a h1 h2 => rd a (.inl h2)) hk3 hq h6⟩
  · rw [rd _ (by rcases hT with h | h <;> omega)]; exact h2
  · rw [rd _ (.inr (by tn))]; exact h3
  · rw [rd _ (.inr (by tn))]; exact h5

/-- **`LX` across a store into the frame** but at the combiner's bits. -/
theorem lx_slot {N0 c : Nat} {layer a v : Word} (hO : OwnedT env m top (regs .x12))
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (ha1 : 18446744073709551200 ≤ a.toNat) (ha2 : a.toNat ≤ 18446744073709551504) (ha3 : a ≠ 18446744073709551256#64)
    (h : LX env top regs N0 layer c M) : LX env top regs N0 layer c (M.setMem (top + a) v) :=
  ⟨by rw [next_slot hlim ha1]; exact h.1, by rw [tag_slot hO hB hlim ha1 ha2]; exact h.2.1,
    by rw [MachineState.getMem_setMem_ne fun e => ha3 ((BitVec.add_right_inj top).1 e).symm]; exact h.2.2.1, h.2.2.2⟩

/-- **`PX` across a store into the frame** but at the combiner's bits and the challenges' length. -/
theorem px_slot {N0 c : Nat} {layer q a v : Word} {k : Nat} (hO : OwnedT env m top (regs .x12))
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hk3 : k ≤ 3)
    (hq : k = 0 ∨ Blk env m M q 96) (ha1 : 18446744073709551200 ≤ a.toNat) (ha2 : a.toNat ≤ 18446744073709551504)
    (ha3 : a ≠ 18446744073709551256#64) (ha4 : a ≠ 18446744073709551224#64) (h : PX env top regs N0 layer k q c M) :
    PX env top regs N0 layer k q c (M.setMem (top + a) v) := by
  obtain ⟨h1, h5, h6⟩ := h
  refine ⟨lx_slot hO hB hlim ha1 ha2 ha3 h1,
    by rw [MachineState.getMem_setMem_ne fun e => ha4 ((BitVec.add_right_inj top).1 e).symm]; exact h5,
    chLen_slot hlim hB.1.1.2.1 ha1 hk3 hq h6⟩

/-- `QInv` with `PX` within `c4`. -/
def QInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N0 : Nat) (layer : Word) (k : Nat)
    (q pp : Word) (i : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  QInv env ret top regs m layer k q pp i R M ∧ PX env top regs N0 layer k q (c4 (dN regs)) M

/-- `PeInv` with `PX` within `c4`. -/
def PeInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N0 : Nat) (layer : Word) (k : Nat)
    (q : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  PeInv env ret top regs m layer k q R M ∧ PX env top regs N0 layer k q (c4 (dN regs)) M

/-! ### The setup -/

/-- The products' allocations fit after the children's bound. -/
private theorem c34 (d : Nat) : c3 d + 334 ≤ pL d := by
  obtain ⟨-, -, -, h3, -, -, -, -, h9⟩ := c_vals d
  omega

/-- The heap holds the products' `alloc` and `reserve` from `DInvB`'s `LX`. -/
private theorem fit_c3 {N0 : Nat} {layer : Word} (h : LX env top regs N0 layer (c3 (dN regs)) M)
    (hl : layer ≠ 0#64) : (env.next M).toNat + 334 ≤ env.heapEnd.toNat := by
  have h1 := lx_fit h hl
  have h2 := h.1
  have h3 := c34 (dN regs)
  omega

/-- `NEXT` within `c4` after `alloc` and `reserve`, from within `c3`. -/
private theorem next_c4 {N0 c n0 n1 n2 a : Nat} (h0 : n0 ≤ N0 + c) (h1 : n1 ≤ n0 + a) (ha : a ≤ 55)
    (h2 : n2 ≤ n1 + 279) : n2 ≤ N0 + (c + 55 + 279) := by
  have := Nat.le_trans h2 (Nat.add_le_add_right (Nat.le_trans h1 (Nat.add_le_add h0 ha)) 279)
  rwa [Nat.add_assoc N0, Nat.add_assoc N0] at this

/-- The capacity check of `k << 4` bytes passes for `k ≤ 3`. -/
private theorem cap_ok {k : Nat} (hk : k ≤ 3) :
    (BinOp.ult.eval (0#64) (BitVec.ofNat 64 k >>> 60) |||
      BinOp.ult.eval (9223372036854775800#64) (BitVec.ofNat 64 k <<< 4)) = 0#64 := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals decide

set_option rv_sym.heap true in
/-- **The checks and the products' setup with no abort**: from the children collected (instruction 202) to an
    error's stores (425, 428), the replay's skip (287), the products' loop (254) or `poly_eval` with no children
    (273). -/
theorem pr_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR : Nat} (hnA : 416 + needA ≤ need) (hnR : 416 + needR ≤ need)
    (hal : AlW env p L.alloc.idx needA) (hrs : RsW env p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word) (N0 : Nat) (k : Nat)
    (hG : ∀ R M, GInvB env ret top regs m N0 layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩)
    (hQ : ∀ q pp R M, QInvB env ret top regs m N0 layer k q pp 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 508, ret, top⟩ :: rest, R, M⟩)
    (hPe : ∀ q R M, PeInvB env ret top regs m N0 layer k q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 546, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, DInvB env ret top regs m N0 layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, hl0, h18, h19, h23, hk3, ⟨hB, h30, h68, hV⟩, hBl, hCh⟩, hX0, h25, hCL⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hrs' := rs_sealedB (ret := ret) hrs hC.tO hlim hW.top_le h16 k
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x23 = BitVec.ofNat 64 k := ⟨h2, h8, h9, h18, h19, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hwT := hB.2.1.2.1
  have e4 := sh4 hk3
  have hfr := fit_c3 hX0 hl0
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hV (And.intro hBl (And.intro hCh
    (And.intro hX0 (And.intro h25 hCL))))))))
  clear hB h2 h8 h9 h18 h19 h23 h30 h68 hV hBl hCh hX0 h25 hCL
  rv_introT hR
  rv_symT hp stop [850, 856, 574, 508, 546, 832] with [hL, hlim] using [hal, hrs']
  · exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 850 (by omega) _ _ ⟨rfl, rfl, hX.down.1⟩
  · exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 856 (by omega) _ _ ⟨rfl, rfl, hX.down.1⟩
  · obtain ⟨hB, h30, h68, hV, hBl, hCh, hX0, h25, hCL⟩ := hX.down
    have hBl' := hBl.imp_right fun h => h.2
    have hc := chOk_slot (c := 18446744073709551288#64) (v := R .x21) hlim hnM (by decide) hk3 hBl' hCh
    refine hG _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, hk3, ?_, ?_, ?_, ?_, hc.1, hc.2⟩,
      lx_mono (lx_slot hC.tO hB hlim (by decide) (by decide) (by decide) hX0) (by simp only [c4]; omega), h25,
      chLen_slot hlim hnM (by decide) hk3 hBl' hCL⟩
    · bmf; exact hB
    · rdf; exact h30
    · rdf; exact h68
    · rdf; exact hV.mono (by rw [next_slot hlim (by decide)])
  · exfalso
    obtain ⟨-, h30, -⟩ := hX.down
    rw [h30] at hc
    exact hc (cap_ok hk3)
  · obtain rfl := k0_of hk3 hc
    unfold RsPreB RsPre
    refine ⟨⟨rfl, rfl, rfl, by rdf, by rdf, .inl (by simp), hk3, ?_⟩, by nxf; omega⟩
    bmf; exact hX.down.1
  · obtain rfl := k0_of hk3 hc_5
    obtain ⟨hB, h30, h68, hV, hBl, hCh, hX0, h25, hCL⟩ := hX.down
    unfold RsPostB RsPost at hret1_16
    obtain ⟨⟨b2, f2, k2, -, -⟩, hn2, ht2⟩ := hret1_16
    have hn1 := hret1_14.1
    simp (disch := decide) only [next_slot hlim] at hn1 hn2
    refine hPe _ _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, ?_, hk3,
      pmem_rs hlim b2 f2 k2 hret1_14.1 hk3 (by rdf; exact h30) (by rdf; exact h68)
        (by rdf; exact hV.mono (by nxf; omega)) (by rdf) (by hks) (by nxf; omega) (hBl.imp_right fun h => h.2) hCh,
      .inl rfl⟩, ⟨next_c4 hX0.1 (Nat.le_refl _) (Nat.zero_le 55) hn2, ?_, ?_, hX0.2.2.2⟩, ?_,
      fun j hj => absurd hj (by omega)⟩
    · show MachineState.getMem m1 (top + 18446744073709551352#64) = _
      rw [f2.hi (by tn) (by tn) (by tn)]; rdf
    · rw [ht2]; simp (disch := decide) only [tag_slot hC.tO hB hlim]; exact hX0.2.1
    · rw [f2.lo (by tn) (by tn) (by omega)]; rdf; exact hX0.2.2.1
    · rw [f2.lo (by tn) (by tn) (by omega)]; rdf; exact h25
  · exfalso; exact hc (by rw [k0_of hk3 hc_5])
  · show (env.next _).toNat + Runtime.AllocB.allocBudget _ _ ≤ env.heapEnd.toNat
    simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e4]
    omega
  · exfalso
    rw [hc] at hret2_16
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hret2_16
    omega
  · obtain ⟨hB, -, -, -, -, -⟩ := hX.down
    obtain ⟨b3, -⟩ := base_none (ret := ret) (regs := regs) (m := m) (by bmf; exact hB) hlim hret2_14 hret2_20
      hret2_15 keep2_1
    have hk64 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    have g16 := hret2_16
    have g18 := hret2_18
    have g19 := hret2_19
    rw [e4] at g18
    simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e4] at g19
    unfold RsPreB RsPre
    refine ⟨⟨rfl, rfl, rfl, by rdf, by rdf, ?_, hk3, by bmf; exact b3⟩, by nxf; omega⟩
    rdf
    refine .inr ⟨by omega, ?_, hret2_17⟩
    unfold Env.Live; nxf; rw [hk64]; omega
  · exfalso; exact hc_5 (by rw [k0_of' hk3 hc]; rfl)
  · obtain ⟨hB, h30, h68, hV, hBl, hCh, hX0, h25, hCL⟩ := hX.down
    have hk1 : k ≠ 0 := fun h => hc (by rw [h])
    obtain ⟨b3, k3⟩ := base_none (ret := ret) (regs := regs) (m := m) (by bmf; exact hB) hlim hret2_14 hret2_20
      hret2_15 keep2_1
    unfold RsPostB RsPost at hret4_16
    obtain ⟨⟨b5, f5, k5, -, e5⟩, hn5', ht5⟩ := hret4_16
    have g16 := hret2_16
    have g18 := hret2_18
    have g19 := hret2_19
    rw [e4] at g18
    simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e4] at g19
    have n5 := hret4_14.1
    simp (disch := decide) only [next_slot hlim] at n5 hn5'
    have n3 := hret2_14.1
    simp (disch := decide) only [next_slot hlim] at n3
    have hBl' := (hBl.resolve_left hk1).2
    have hH3 : HKeep env m M m2 := fun a h1 h2 => by
      have ha : a.toNat < env.heapEnd.toNat := by omega
      rw [k3 a (.inl (by nxf; exact h2))]
      simp (disch := decide) only [rd_lo ha hlim]
    have hq3 := chOk_hk hH3 n3 hk3 (.inr hBl') hCh
    have hl3 := chLen_hk hH3 hk3 (.inr hBl') hCL
    refine hQ (M.getMem (top + 18446744073709551432#64)) (r2 .x10) _ _ ⟨⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl,
      ?_, ?_, rfl, by omega, hk3, pmem_rs hlim b5 f5 k5 hret4_14.1 hk3 ?_ ?_ ?_ (by rdf) (by hks') (by nxf; omega) hq3.1
        hq3.2, by have := hBl'.2.1; omega, by omega, hret2_17⟩,
      ⟨next_c4 hX0.1 g19 (by omega) hn5', ?_, ?_, hX0.2.2.2⟩, ?_,
      chLen_hk k5 hk3 (chOk_hk (by hks') (by nxf; omega) hk3 hq3.1 hq3.2).1 (chLen_hk (by hks') hk3 hq3.1 hl3)⟩
    · show MachineState.getMem m4 (top + 18446744073709551344#64) = _
      rw [e5]; rdf
    · show MachineState.getMem m4 (top + 18446744073709551352#64) = _
      rw [f5.hi (by tn) (by tn) (by tn)]; rdf
    · rdf; rw [kp_above keep2_1 hlim (by decide)]; rdf; exact h30
    · rdf; rw [kp_above keep2_1 hlim (by decide)]; rdf; exact h68
    · rdf; simp (disch := decide) only [kp_above keep2_1 hlim]; rdf; exact hV.mono (by nxf; omega)
    · rw [ht5]; simp (disch := decide) only [tag_slot hC.tO hB hlim]
      have hT := (tr_low hC.tO hB).1
      have hlT := hB.2.1.2.1.lt
      simp only [Layouts.Transcript.byteSize] at hlT
      rw [k3 _ (by rcases hT with h | h <;> (nxf; omega))]
      simp (disch := decide) only [tag_slot hC.tO hB hlim]; exact hX0.2.1
    · rw [f5.lo (by tn) (by tn) (by omega)]; rdf; rw [kp_above keep2_1 hlim (by decide)]; rdf; exact hX0.2.2.1
    · rw [f5.lo (by tn) (by tn) (by omega)]; rdf; rw [kp_above keep2_1 hlim (by decide)]; rdf; exact h25

end Rv64mc.Proof.Bus.GkrB
