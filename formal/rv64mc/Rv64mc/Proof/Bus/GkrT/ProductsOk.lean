/-
  Rv64mc.Proof.Bus.GkrT.ProductsOk

  The products' setup in `verify_gkr_grand_products` (instructions 202 to 254 or 273): the residual's and the
  collection's niche checks (to an error's stores), then the replay's skip (unless `checked`, to 287), or
  `alloc(16 k)` (none for `k = 0`), the header `(k, buffer, 0)` at `sp + 0x88` and `reserve(k)` (`rs_sealed`, no
  growth), to the products' loop (`QInv`, instruction 254) or, with no children, `poly_eval` (`PeInv`, 273).

  ## Main definitions

  * `PMem`: what the products keep of memory; `QInv`: the products' loop head; `PeInv`: before `poly_eval`

  ## Main results

  * `sh4`, `k0_of`, `k0_of'`, `rd_lo`, `hk_lo`, `chOk_slot`, `chOk_hk`, `pmem_rs`
  * `pr_ok`
-/

import Rv64mc.Proof.Bus.GkrT.Products

namespace Rv64mc.Proof.Bus.GkrT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `HKeep` across stores into the frame. -/
local macro "hks" : tactic => `(tactic| exact hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hnM)

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

/-- What the products keep of memory: `BaseM`, the allocation bound at `sp + 0x30`, the step at `sp + 0x68`, the
    challenges a vector's words (`sp + 0x60`, `sp + 0x58`, `sp + 0x18`), `k << 4` at `sp + 0x8`, the children's
    buffer `Blk` unless none, `ChOk`. -/
def PMem (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (layer : Word) (k : Nat) (q : Word)
    (M : MachineState) : Prop :=
  BaseM env ret top regs m M ∧ M.getMem (top + 18446744073709551248#64) = 9223372036854775800#64 ∧
    M.getMem (top + 18446744073709551304#64) = 2#64 - (layer &&& 1#64) ∧
    VecOk env M (M.getMem (top + 18446744073709551296#64)) (M.getMem (top + 18446744073709551288#64))
      (M.getMem (top + 18446744073709551224#64)) ∧
    M.getMem (top + 18446744073709551208#64) = BitVec.ofNat 64 k <<< 4 ∧ (k = 0 ∨ Blk env m M q 96) ∧
    ChOk env M q k

/-- The products' loop head (instruction 254), `i` of `k` products stored: the registers (the children `x20 = q`,
    `x23 = k`, the products' buffer `x25 = pp`, `x26 = x27 = i`), `PMem`, the products' buffer of `16 k` bytes
    allocated after the children's, aligned. -/
def QInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (layer : Word) (k : Nat) (q pp : Word)
    (i : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ layer ≠ 0#64 ∧
    R .x18 = regs .x12 ∧ R .x19 = 18446744073709551615#64 ∧ R .x20 = q ∧ R .x23 = BitVec.ofNat 64 k ∧
    R .x25 = pp ∧ R .x26 = BitVec.ofNat 64 i ∧ R .x27 = BitVec.ofNat 64 i ∧ i < k ∧ k ≤ 3 ∧
    PMem env ret top regs m layer k q M ∧ q.toNat + 96 ≤ pp.toNat ∧ pp.toNat + 16 * k ≤ (env.next M).toNat ∧
    pp.toNat % 8 = 0

/-- Before `poly_eval` over the products (instruction 273): the registers (`x20 = q`, `x23 = k`, the products'
    length `x26 = k`), `PMem`, the products' buffer `x25` of `16 k` bytes allocated by the function, unless none. -/
def PeInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (layer : Word) (k : Nat) (q : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ layer ≠ 0#64 ∧
    R .x18 = regs .x12 ∧ R .x19 = 18446744073709551615#64 ∧ R .x20 = q ∧ R .x23 = BitVec.ofNat 64 k ∧
    R .x26 = BitVec.ofNat 64 k ∧ k ≤ 3 ∧ PMem env ret top regs m layer k q M ∧
    (k = 0 ∨ (env.next m).toNat ≤ (R .x25).toNat ∧ (R .x25).toNat + 16 * k ≤ (env.next M).toNat ∧
      (R .x25).toNat % 8 = 0)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- `k << 4` for at most three children. -/
theorem sh4 {k : Nat} (hk : k ≤ 3) : (BitVec.ofNat 64 k <<< 4).toNat = 16 * k := by
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- `ChOk` and `Blk` across a store into the frame. -/
theorem chOk_slot {q c v : Word} {k : Nat} (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hc1 : 18446744073709551200 ≤ c.toNat) (hk3 : k ≤ 3)
    (hq : k = 0 ∨ Blk env m M q 96) (h : ChOk env M q k) :
    (k = 0 ∨ Blk env m (M.setMem (top + c) v) q 96) ∧ ChOk env (M.setMem (top + c) v) q k := by
  have hn := next_slot (X := M) (v := v) hlim hc1
  rcases hq with rfl | hq
  · exact ⟨.inl rfl, fun j hj => absurd hj (by omega)⟩
  · refine ⟨.inr (by unfold Blk; rw [hn]; exact hq), h.keep (fun j hj o ho _ => ?_) (by rw [hn])⟩
    exact rd_fq (n := 96) (by have := hq.2.1; omega) hlim (by omega) hc1

/-- `k = 0` from `k << 4 = 0`. -/
theorem k0_of {k : Nat} (hk : k ≤ 3) (h : BitVec.ofNat 64 k <<< 4 = 0#64) : k = 0 := by
  have := congrArg BitVec.toNat h
  rw [sh4 hk] at this
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
  omega

/-- `k = 0` from its word. -/
theorem k0_of' {k : Nat} (hk : k ≤ 3) (h : BitVec.ofNat 64 k = 0#64) : k = 0 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
  omega

/-- A read below the heap's end through a store into the frame. -/
theorem rd_lo {X : MachineState} {a c v : Word} (ha : a.toNat < env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hc1 : 18446744073709551200 ≤ c.toNat) :
    (X.setMem (top + c) v).getMem a = X.getMem a := by
  have := env.layout
  have := c.isLt
  refine rd_set ?_
  rw [BitVec.toNat_add]
  omega

/-- `HKeep` from a memory agreeing below the heap's end. -/
theorem hk_lo {X Y : MachineState} (h : ∀ a : Word, a.toNat < env.heapEnd.toNat → Y.getMem a = X.getMem a)
    (hnx : (env.next X).toNat ≤ env.heapEnd.toNat) : HKeep env m X Y := fun a _ h2 => h a (by omega)

/-- `ChOk` and `Blk` kept by a memory keeping the function's heap (`HKeep`). -/
theorem chOk_hk {X : MachineState} {q : Word} {k : Nat} (hH : HKeep env m M X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hk3 : k ≤ 3) (hq : k = 0 ∨ Blk env m M q 96)
    (h : ChOk env M q k) : (k = 0 ∨ Blk env m X q 96) ∧ ChOk env X q k := by
  rcases hq with rfl | hq
  · exact ⟨.inl rfl, fun j hj => absurd hj (by omega)⟩
  · have hw : q.toNat + 96 < 2 ^ 64 := by have := (env.next M).isLt; have := hq.2.1; omega
    refine ⟨.inr ⟨hq.1, by have := hq.2.1; omega, hq.2.2⟩, h.keep (fun j hj o ho _ => hH _ ?_ ?_) hn⟩
    · rw [toNat_add_ofNat (by omega)]; have := hq.1; omega
    · rw [toNat_add_ofNat (by omega)]; have := hq.2.1; omega

/-- **`PMem` after `reserve`**, from the facts before it. -/
theorem pmem_rs {M' m2 : MachineState} {layer q : Word} {k : Nat} (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hb : BaseM env ret top regs m m2) (hf : FKeep top (top.toNat - 280) (top.toNat - 264) M' m2)
    (hh : HKeep env m M' m2) (hn : (env.next M').toNat ≤ (env.next m2).toNat) (hk3 : k ≤ 3)
    (h30 : M'.getMem (top + 18446744073709551248#64) = 9223372036854775800#64)
    (h68 : M'.getMem (top + 18446744073709551304#64) = 2#64 - (layer &&& 1#64))
    (hV : VecOk env M' (M'.getMem (top + 18446744073709551296#64)) (M'.getMem (top + 18446744073709551288#64))
      (M'.getMem (top + 18446744073709551224#64)))
    (h8 : M'.getMem (top + 18446744073709551208#64) = BitVec.ofNat 64 k <<< 4) {M0 : MachineState}
    (h0 : HKeep env m M0 M') (hn0 : (env.next M0).toNat ≤ (env.next M').toNat) (hq : k = 0 ∨ Blk env m M0 q 96)
    (hc : ChOk env M0 q k) : PMem env ret top regs m layer k q m2 := by
  have hk' := chOk_hk h0 hn0 hk3 hq hc
  have hk := chOk_hk hh hn hk3 hk'.1 hk'.2
  have r : ∀ c : Word, 18446744073709551200 ≤ c.toNat → c.toNat ≤ 18446744073709551328 →
      m2.getMem (top + c) = M'.getMem (top + c) := fun c h1 h2 => by
    have := c.isLt
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
    exact hf.lo (by omega) (by omega) (by omega)
  refine ⟨hb, ?_, ?_, ?_, ?_, hk.1, hk.2⟩
  · rw [r _ (by decide) (by decide)]; exact h30
  · rw [r _ (by decide) (by decide)]; exact h68
  · rw [r _ (by decide) (by decide), r _ (by decide) (by decide), r _ (by decide) (by decide)]; exact hV.mono hn
  · rw [r _ (by decide) (by decide)]; exact h8

set_option rv_sym.heap true in
/-- **The checks and the products' setup**: from the children collected (instruction 202) to an error's stores
    (425, 428), the replay's skip (287), the products' loop (254) or `poly_eval` with no children (273). -/
theorem pr_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR : Nat} (hnA : 416 + needA ≤ need) (hnH : 416 + needH ≤ need)
    (hnR : 416 + needR ≤ need) (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) (layer : Word) (k : Nat)
    (hG : ∀ R M, GInv env ret top regs m layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 574, ret, top⟩ :: rest, R, M⟩)
    (hQ : ∀ q pp R M, QInv env ret top regs m layer k q pp 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 508, ret, top⟩ :: rest, R, M⟩)
    (hPe : ∀ q R M, PeInv env ret top regs m layer k q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 546, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, DInv env ret top regs m layer k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h9, hl0, h18, h19, h23, hk3, ⟨hB, h30, h68, hV⟩, hBl, hCh⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hrs' := rs_sealed (ret := ret) hrs hC.tO hlim hW.top_le h16 k
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = layer ∧ R .x18 = regs .x12 ∧
    R .x19 = 18446744073709551615#64 ∧ R .x23 = BitVec.ofNat 64 k := ⟨h2, h8, h9, h18, h19, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs00 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hwT := hB.2.1.2.1
  have e4 := sh4 hk3
  have hX := PLift.up (And.intro hB (And.intro h30 (And.intro h68 (And.intro hV (And.intro hBl hCh)))))
  clear hB h2 h8 h9 h18 h19 h23 h30 h68 hV hBl hCh
  rv_introT hR
  rv_symT hp stop [850, 856, 574, 508, 546] with [hL, hlim] using [hac, hhe, hrs']
  · exact err_ok env p i L hp hstk (by omega) hW h16 hC hfin 850 (by omega) _ _ ⟨rfl, rfl, hX.down.1⟩
  · exact err_ok env p i L hp hstk (by omega) hW h16 hC hfin 856 (by omega) _ _ ⟨rfl, rfl, hX.down.1⟩
  · obtain ⟨hB, h30, h68, hV, hBl, hCh⟩ := hX.down
    have hBl' := hBl.imp_right fun h => h.2
    have hc := chOk_slot (c := 18446744073709551288#64) (v := R .x21) hlim hnM (by decide) hk3 hBl' hCh
    refine hG _ _ ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, hk3, ?_, ?_, ?_, ?_, hc.1, hc.2⟩
    · bmf; exact hB
    · rdf; exact h30
    · rdf; exact h68
    · rdf; exact hV.mono (by rw [next_slot hlim (by decide)])
  · obtain rfl := k0_of hk3 hc
    unfold RsPre
    refine ⟨rfl, rfl, rfl, by rdf, by rdf, .inl (by simp), hk3, ?_⟩
    bmf; exact hX.down.1
  · obtain rfl := k0_of hk3 hc_5
    obtain ⟨hB, h30, h68, hV, hBl, hCh⟩ := hX.down
    unfold RsPost at hret2_16
    obtain ⟨b2, f2, k2, -, -⟩ := hret2_16
    have hn2 := hret2_14.1
    simp (disch := decide) only [next_slot hlim] at hn2
    refine hPe _ _ _ ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, ?_, hk3,
      pmem_rs hlim b2 f2 k2 hret2_14.1 hk3 (by rdf; exact h30) (by rdf; exact h68)
        (by rdf; exact hV.mono (by nxf; omega)) (by rdf) (by hks) (by nxf; omega) (hBl.imp_right fun h => h.2) hCh,
      .inl rfl⟩
    show MachineState.getMem m2 (top + 18446744073709551352#64) = _
    rw [f2.hi (by tn) (by tn) (by tn)]; rdf
  · exfalso; exact hc (by rw [k0_of hk3 hc_5])
  · obtain ⟨hB, -, -, -, -, -⟩ := hX.down
    obtain ⟨b3, -⟩ := base_none (ret := ret) (regs := regs) (m := m) (by bmf; exact hB) hlim hret3_14 hret3_19
      hret3_15 keep3_1
    have hk64 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    have g16 := hret3_16
    have g18 := hret3_18
    rw [e4] at g18
    unfold RsPre
    refine ⟨rfl, rfl, rfl, by rdf, by rdf, ?_, hk3, by bmf; exact b3⟩
    rdf
    refine .inr ⟨by omega, ?_, hret3_17⟩
    unfold Env.Live; nxf; rw [hk64]; omega
  · exfalso; exact hc_5 (by rw [k0_of' hk3 hc]; rfl)
  · obtain ⟨hB, h30, h68, hV, hBl, hCh⟩ := hX.down
    have hk1 : k ≠ 0 := fun h => hc (by rw [h])
    obtain ⟨b3, k3⟩ := base_none (ret := ret) (regs := regs) (m := m) (by bmf; exact hB) hlim hret3_14 hret3_19
      hret3_15 keep3_1
    unfold RsPost at hret5_16
    obtain ⟨b5, f5, k5, -, e5⟩ := hret5_16
    have g16 := hret3_16
    have g18 := hret3_18
    rw [e4] at g18
    have n5 := hret5_14.1
    simp (disch := decide) only [next_slot hlim] at n5
    have n3 := hret3_14.1
    simp (disch := decide) only [next_slot hlim] at n3
    have hBl' := (hBl.resolve_left hk1).2
    have hH3 : HKeep env m M m3 := fun a h1 h2 => by
      have ha : a.toNat < env.heapEnd.toNat := by omega
      rw [k3 a (.inl (by nxf; exact h2))]
      simp (disch := decide) only [rd_lo ha hlim]
    have hq3 := chOk_hk hH3 n3 hk3 (.inr hBl') hCh
    refine hQ (M.getMem (top + 18446744073709551432#64)) (r3 .x10) _ _ ⟨rfl, rfl, rfl, hl0, rfl, rfl, rfl, rfl, ?_,
      ?_, rfl, by omega, hk3, pmem_rs hlim b5 f5 k5 hret5_14.1 hk3 ?_ ?_ ?_ (by rdf)
        (hk_lo (fun a ha => by simp (disch := decide) only [rd_lo ha hlim]) hret3_14.2.1) (by nxf; omega) hq3.1
        hq3.2, by have := hBl'.2.1; omega, by omega, hret3_17⟩
    · show MachineState.getMem m5 (top + 18446744073709551344#64) = _
      rw [e5]; rdf
    · show MachineState.getMem m5 (top + 18446744073709551352#64) = _
      rw [f5.hi (by tn) (by tn) (by tn)]; rdf
    · rdf; rw [kp_above keep3_1 hlim (by decide)]; rdf; exact h30
    · rdf; rw [kp_above keep3_1 hlim (by decide)]; rdf; exact h68
    · rdf; simp (disch := decide) only [kp_above keep3_1 hlim]; rdf; exact hV.mono (by nxf; omega)

end Rv64mc.Proof.Bus.GkrT
