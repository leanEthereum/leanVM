/-
  Rv64mc.Proof.Bus.BusBalT.Fw1

  The framework and forms part's first half (instructions 364 to 409) of `verify_bus_balance`: the captures of the
  `framework` closure stored at `sp + 0x258`, `gpow` twice, `closure#2` into `sp + 0x2d8` (side 0's fingerprints)
  and `sp + 0x328` (side 1's), the weights' pointer and length copied to `sp + 0xb0`, `sp + 0xa8`; then `F1Inv`.
  Every call through its sealed contract (`FwBase`).

  What the framework part keeps of the frame from `BInv` on lies in `[sp + 0xa0, sp + 0xa8)` and
  `[sp + 0xd8, sp + 0x258)` (`KR`), which no store and no call of the part writes; the heap below `NEXT` (`HK`) is
  kept by every call (`heap_keep`) and every store (the frame lies above the heap).

  ## Main definitions

  * `KR`, `HK`, `F1Inv`

  ## Main results

  * `KR.setT`, `KR.fk`, `HK.setT`, `kr_mem`, `fw1_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.FwBase

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X Y : MachineState}

/-- **What the framework part keeps of the frame**: `[sp + 0xa0, sp + 0xa8)` (the values' length) and
    `[sp + 0xd8, sp + 0x258)` (the point, `BL3`, the weights, `memory`, the claims, the bytecode point). -/
def KR (top : Word) (M X : MachineState) : Prop :=
  FR (top.toNat - 992) (top.toNat - 984) M X ∧ FR (top.toNat - 936) (top.toNat - 552) M X

theorem KR.refl : KR top M M := ⟨FR.refl, FR.refl⟩

theorem KR.trans (h1 : KR top M X) (h2 : KR top X Y) : KR top M Y := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- `KR` across a store into the frame at `top + c` outside it, by `decide` on the offset. -/
theorem KR.setT {c v : Word} (h : KR top M X) (ht : 1152 ≤ top.toNat) (hc : 18446744073709550464 ≤ c.toNat)
    (hd1 : c.toNat + 8 + 992 ≤ 2 ^ 64 ∨ 2 ^ 64 ≤ c.toNat + 984)
    (hd2 : c.toNat + 8 + 936 ≤ 2 ^ 64 ∨ 2 ^ 64 ≤ c.toNat + 552) : KR top M (X.setMem (top + c) v) :=
  ⟨FR.setT h.1 ht hc hd1, FR.setT h.2 ht hc hd2⟩

/-- Offsets `KR.fk` reads. -/
theorem ar_kr {t lo hi : Nat} (ht : 1152 ≤ t) (hd : t - 552 ≤ lo ∨ hi ≤ t - 992) :
    t - 1152 ≤ t - 992 ∧ t - 984 ≤ t ∧ (t - 984 ≤ lo ∨ hi ≤ t - 992) ∧ t - 1152 ≤ t - 936 ∧ t - 552 ≤ t ∧
      (t - 552 ≤ lo ∨ hi ≤ t - 936) := by
  omega

/-- `KR` across a call writing a frame slot at or above `sp + 0x258`, or none. -/
theorem KR.fk {lo hi : Nat} (h : KR top M X) (hk : FKeep top lo hi X Y) (ht : 1152 ≤ top.toNat)
    (hd : top.toNat - 552 ≤ lo ∨ hi ≤ top.toNat - 992) : KR top M Y :=
  have a := ar_kr ht hd
  ⟨FR.fk h.1 hk a.1 a.2.1 a.2.2.1, FR.fk h.2 hk a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2⟩

/-- **The heap below `NEXT` agrees** between `M` and `X`. -/
def HK (env : Env) (M X : MachineState) : Prop := ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b

theorem HK.trans (h1 : HK env M X) (h2 : HK env X Y) (hn : (env.next M).toNat ≤ (env.next X).toNat) :
    HK env M Y := fun b hb => (h2 b (by omega)).trans (h1 b hb)

/-- `HK` across a store into the frame. -/
theorem HK.setT {c v : Word} (h : HK env M X) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hc : 18446744073709550464 ≤ c.toNat) :
    HK env M (X.setMem (top + c) v) := fun b hb => by
  have hl := env.layout
  have := c.isLt
  rw [GkrT.rd_set (by rw [BitVec.toNat_add]; omega)]
  exact h b hb

/-- Offsets `kr_mem` reads. -/
theorem ar_km {t : Nat} (ht : 1152 ≤ t) :
    (∀ x : Nat, x < t - 904 → x < t - 552) ∧ (∀ x : Nat, t - 864 ≤ x → t - 936 ≤ x) ∧
      (∀ x : Nat, x < t - 648 → x < t - 552) ∧ (∀ x : Nat, t - 648 ≤ x → t - 936 ≤ x) ∧
      (∀ x : Nat, x < t - 648 + 24 → x < t - 552) ∧ t - 936 ≤ t - 576 ∧ t - 576 + 24 ≤ t - 552 :=
  ⟨fun _ h => Nat.lt_of_lt_of_le h (Nat.sub_le_sub_left (by decide) t),
    fun _ h => Nat.le_trans (Nat.sub_le_sub_left (by decide) t) h,
    fun _ h => Nat.lt_of_lt_of_le h (Nat.sub_le_sub_left (by decide) t),
    fun _ h => Nat.le_trans (Nat.sub_le_sub_left (by decide) t) h,
    fun _ h => Nat.lt_of_lt_of_le h (by omega), by omega, by omega⟩

/-- **`BInv`'s memory facts kept** by `KR` and `HK`, `NEXT` no lower. -/
theorem kr_mem (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) {a : Word} (hK : KR top M X) (hH : HK env M X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hCm : CMem env top m M a)
    (hCl : ClaimsC env m M (top + 18446744073709550968#64)) (hV : VecT env M (top + 18446744073709551040#64) 16) :
    CMem env top m X a ∧ ClaimsC env m X (top + 18446744073709550968#64) ∧
      VecT env X (top + 18446744073709551040#64) 16 := by
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  obtain ⟨k1, k2⟩ := hK
  have eC : (top + 18446744073709550968#64).toNat = top.toNat - 648 := by tn
  have eT : (top + 18446744073709551040#64).toNat = top.toNat - 576 := by tn
  have a := ar_km ht
  refine ⟨cmem_keep hCm hlim k1 (fun x h1 h2 => k2 x h1 (a.1 _ h2))
      (fun x h1 h2 => k2 x (a.2.1 _ h1) (a.2.2.1 _ h2)) hn,
    claimsC_keep hCl hn (fun b h1 h2 => k2 b (a.2.2.2.1 _ (eC ▸ h1)) (a.2.2.2.2.1 _ (eC ▸ h2))) hH,
    k2.vecT hV hn (by rw [eT]; exact a.2.2.2.2.2.1) (by rw [eT]; exact a.2.2.2.2.2.2)⟩

/-- At `closure#2`'s second return (instruction 409): the stack pointer, the result `x8`, the sides' array `x9`, the
    `Layout` `x23`, the blocks' words (`x24`, `x26`, `x27`, `x20`, `x21`, `x25`); `BaseM`, `CMem`, the claims, the
    bytecode point; sides 0 and 1's fingerprints at `sp + 0x2d8`, `sp + 0x328`; the weights' pointer and length
    copied at `sp + 0xb0`, `sp + 0xa8`. -/
def F1Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x9 = top + 18446744073709551192#64 ∧
    R .x23 = regs .x11 ∧ R .x24 = m.getMem (regs .x11 + 32#64) ∧ R .x26 = m.getMem (regs .x11 + 40#64) ∧
    R .x27 = m.getMem (regs .x11 + 56#64) ∧ R .x20 = m.getMem (regs .x11 + 64#64) ∧
    R .x21 = m.getMem (regs .x11 + 80#64) ∧ R .x25 = m.getMem (regs .x11 + 88#64) ∧
    BaseM env ret top regs m M ∧ CMem env top m M (regs .x11) ∧ ClaimsC env m M (top + 18446744073709550968#64) ∧
    VecT env M (top + 18446744073709551040#64) 16 ∧ VecT env M (top + 18446744073709551192#64) 16 ∧
    VecT env M (top + 18446744073709551272#64) 16 ∧
    M.getMem (top + 18446744073709550640#64) = M.getMem (top + 18446744073709550928#64) ∧
    M.getMem (top + 18446744073709550632#64) = M.getMem (top + 18446744073709550936#64)

set_option hygiene false in
/-- `KR` through a chain of stores into the frame outside it. -/
local macro "krs" : tactic => `(tactic|
  repeat (first | exact KR.refl | refine KR.setT ?_ ht (by decide) (by decide) (by decide)))

set_option hygiene false in
/-- `HK` through a chain of stores into the frame. -/
local macro "hks" : tactic => `(tactic|
  repeat (first | exact fun _ _ => rfl | refine HK.setT ?_ hlim hnM (by decide)))

/-- The memory after the captures' five stores (instructions 368 to 375). -/
abbrev S5 (top : Word) (M : MachineState) : MachineState :=
  ((((M.setMem (top + 18446744073709551064#64) (top + 18446744073709550920#64)).setMem
    (top + 18446744073709551072#64) (top + 18446744073709550992#64)).setMem
    (top + 18446744073709551080#64) (top + 18446744073709550944#64)).setMem
    (top + 18446744073709551088#64) (top + 18446744073709551008#64)).setMem
    (top + 18446744073709551096#64) (top + 18446744073709551024#64)

/-- The memory after the weights' two copies (instructions 396, 398) over `X`. -/
abbrev S2 (top : Word) (M X : MachineState) : MachineState :=
  (X.setMem (top + 18446744073709550640#64) (M.getMem (top + 18446744073709550928#64))).setMem
    (top + 18446744073709550632#64) (M.getMem (top + 18446744073709550936#64))

set_option hygiene false in
/-- What `fw1_ok`'s goals after the second `gpow` share: `KR` and `HK` from `M` to its memory `m2`. -/
local macro "fw1_chain" : tactic => `(tactic| (
  unfold DtPost at hret1_16 hret2_16
  obtain ⟨hB1, hK1, hH1⟩ := hret1_16
  obtain ⟨hB2, hK2, hH2⟩ := hret2_16
  obtain ⟨hB, hCm, hCl, hV⟩ := hX.down
  have hCx := hCX.down
  have n1 := hret1_14.1
  have n2 := hret2_14.1
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  have k2 : ∀ c : Word, 18446744073709550464 ≤ c.toNat → m2.getMem (top + c) = m1.getMem (top + c) := fun c hc =>
    keep2_1 _ (Tactic.le_of_toNat (by rw [hsp]; have := c.isLt; rw [BitVec.toNat_add]; omega))
  have k1 := fun (c : Word) (hc : 18446744073709550464 ≤ c.toNat) =>
    keep1_1 (top + c) (Tactic.le_of_toNat (by rw [hsp]; have := c.isLt; rw [BitVec.toNat_add]; omega))
  have hB5 : BaseM env ret top regs m (S5 top M) := bs_slot hCx.tO hlim (c := 18446744073709551096#64)
    (by decide) (by decide)
    (bs_slot hCx.tO hlim (c := 18446744073709551088#64) (by decide) (by decide)
    (bs_slot hCx.tO hlim (c := 18446744073709551080#64) (by decide) (by decide)
    (bs_slot hCx.tO hlim (c := 18446744073709551072#64) (by decide) (by decide)
    (bs_slot hCx.tO hlim (c := 18446744073709551064#64) (by decide) (by decide) hB))))
  have hS5 : KR top M (S5 top M) := by unfold S5; krs
  have hH5 : HK env M (S5 top M) := by unfold S5; hks
  simp (disch := decide) only [next_slot hlim] at n1
  have hK : KR top M m2 := (hS5.fk hK1 ht (.inr (Nat.zero_le _))).fk hK2 ht (.inr (Nat.zero_le _))
  have hH : HK env M m2 := (hH5.trans (heap_keep hCx (by omega) hB5 hB1 hH1) (by nxf; omega)).trans
    (heap_keep hCx (by omega) hB1 hB2 hH2) (by omega)))

set_option hygiene false in
/-- After the first `closure#2`: its post. -/
local macro "fw1_c3" : tactic => `(tactic| (
  unfold FcPost at hret3_16
  simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret3_16
  obtain ⟨hB3, hK3, hH3, hV3⟩ := hret3_16
  have eS3 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
  rw [eS3] at hK3
  have n3 := hret3_14.1))

set_option rv_sym.heap true in
/-- **The framework closures**: from `BInv` (instruction 364) to `F1Inv` (409). -/
theorem fw1_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG needF : Nat} (hnG : 1152 + needG ≤ need) (hnF : 1152 + needF ≤ need)
    (hgp : Layout.GpowT.specT env p L.gpow.idx needG) (hfc : FrameworkT.specT env p L.closure2.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hnext : ∀ R M, F1Inv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 818, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 728, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h22, h23, h18, h24, h26, h27, h20, h21, h25, hB, hL3, hWv, hWl, hPt, hVa, hMe, hCl, hV⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hgp' := gp_sealed (ret := ret) hgp hC.tO hlim
  have hfc' := fc_sealed (ret := ret) hfc hC.tO hlim hW.top_le h16
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = regs .x11 := ⟨h2, h8, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro (And.intro hL3 (And.intro hWv (And.intro hWl (And.intro hPt
    (And.intro hVa hMe))))) (And.intro hCl hV)))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20 (And.intro h21 h25)))))
  clear hB h2 h8 h22 h23 hC hL3 h24 h26 h27 h20 h21 h25 hWv hWl hPt hVa hMe hCl hV
  rv_introT hR
  rv_symT hp stop [818] with [hL, hlim] using [hgp', hfc']
  · unfold GpPre
    simp only [updReg, Tactic.rf_get_x2, reduceCtorEq, ite_false]
    obtain ⟨hB, -⟩ := hX.down
    have hO := hCX.down.tO
    exact ⟨trivial, bs_slot hO hlim (c := 18446744073709551096#64) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551088#64) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551080#64) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551072#64) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551064#64) (by decide) (by decide) hB))))⟩
  · unfold DtPost at hret1_16
    unfold GpPre
    simp only [updReg, Tactic.rf_get_x2, reduceCtorEq, ite_false]
    exact ⟨trivial, hret1_16.1⟩
  · fw1_chain
    obtain ⟨⟨-, hW2, -, -, -, hM2⟩, -, -⟩ := kr_mem hlim hK hH (by omega) hCm hCl hV
    unfold FcPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    refine ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, ?_, ?_, ?_, ?_, ?_, hW2, hM2, hB2⟩ <;>
    · rw [k2 _ (by decide), k1 _ (by decide)]; rdf
  · fw1_chain
    fw1_c3
    have hK' : KR top M (S2 top M m3) := by
      exact KR.setT (KR.setT (hK.fk hK3 ht (.inl (Nat.sub_le_sub_left (by decide) _))) ht (by decide) (by decide)
        (by decide)) ht (by decide) (by decide) (by decide)
    have hH' : HK env M (S2 top M m3) :=
      HK.setT (HK.setT (hH.trans (heap_keep hCx (by omega) hB2 hB3 hH3) (by omega)) hlim hnM (by decide)) hlim hnM
        (by decide)
    have n3' : (env.next M).toNat ≤ (env.next (S2 top M m3)).toNat := by nxf; omega
    obtain ⟨⟨-, hW2, -, -, -, hM2⟩, -, -⟩ := kr_mem hlim hK' hH' n3' hCm hCl hV
    have k3 : ∀ c : Word, 18446744073709550464 ≤ c.toNat → c.toNat + 432 ≤ 2 ^ 64 →
        m3.getMem (top + c) = m2.getMem (top + c) := fun c h1 h2 => by
      have := c.isLt
      have e : (top + c).toNat = top.toNat + c.toNat - 2 ^ 64 := by rw [BitVec.toNat_add]; omega
      exact hK3 _ (by rw [e]; omega) (by rw [e]; omega) (.inl (by rw [e]; omega))
    unfold FcPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    refine ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, ?_, ?_, ?_, ?_, ?_, hW2, hM2, ?_⟩
    rotate_left 5
    · exact bs_slot hCx.tO hlim (c := 18446744073709550632#64) (by decide) (by decide)
        (bs_slot hCx.tO hlim (c := 18446744073709550640#64) (by decide) (by decide) hB3)
    all_goals
      rdf
      rw [k3 _ (by decide) (by decide), k2 _ (by decide), k1 _ (by decide)]
      rdf
  · fw1_chain
    fw1_c3
    unfold FcPost at hret4_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret4_16
    obtain ⟨hB4, hK4, hH4, hV4⟩ := hret4_16
    have eS4 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by tn
    rw [eS4] at hK4
    have n4 := hret4_14.1
    simp (disch := decide) only [next_slot hlim] at n4
    have hB3' : BaseM env ret top regs m (S2 top M m3) := bs_slot hCx.tO hlim (c := 18446744073709550632#64)
      (by decide) (by decide)
      (bs_slot hCx.tO hlim (c := 18446744073709550640#64) (by decide) (by decide) hB3)
    have hK' : KR top M m4 := by
      exact (KR.setT (KR.setT (hK.fk hK3 ht (.inl (Nat.sub_le_sub_left (by decide) _))) ht (by decide)
        (by decide) (by decide)) ht (by decide) (by decide) (by decide)).fk hK4 ht
        (.inl (Nat.sub_le_sub_left (by decide) _))
    have hH' : HK env M m4 :=
      (HK.setT (HK.setT (hH.trans (heap_keep hCx (by omega) hB2 hB3 hH3) (by omega)) hlim hnM (by decide)) hlim hnM
        (by decide)).trans (heap_keep hCx (by omega) hB3' hB4 hH4) (by nxf; omega)
    obtain ⟨hCm', hCl', hV'⟩ := kr_mem hlim hK' hH' (by omega) hCm hCl hV
    have hF : FR (top.toNat - 424) (top.toNat - 400) m3 m4 := by
      refine (FR.setT (FR.setT FR.refl ht (by decide) (by decide)) ht (by decide) (by decide)).fk hK4
        (Nat.sub_le_sub_left (by decide) _) (Nat.sub_le _ _) (.inl (Nat.sub_le_sub_left (by decide) _))
    have eV : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
    obtain ⟨y24, y26, y27, y20, y21, y25⟩ := hY.down
    refine hnext _ _ ⟨rfl, rfl, rfl, rfl, y24, y26, y27, y20, y21, y25, hB4, hCm', hCl', hV',
      hF.vecT hV3 (by omega) (by rw [eV]) (by rw [eV]; omega), hV4, ?_, ?_⟩
    · rw [hK4 _ (by tn) (by tn) (.inl (by tn)), (hK'.2 _ (by tn) (by tn))]; rdf
    · rw [hK4 _ (by tn) (by tn) (.inl (by tn)), (hK'.2 _ (by tn) (by tn))]; rdf

end Rv64mc.Proof.Bus.BusBalT
