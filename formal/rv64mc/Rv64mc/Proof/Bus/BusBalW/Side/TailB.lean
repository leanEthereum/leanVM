/-
  Rv64mc.Proof.Bus.BusBalW.Side.TailB

  The side loop's tail with values, its middle (template labels 819 to 827): the `k`-th tree value loaded into `x20`,
  `x9` (`BusBalT.eb_ok`'s run, the value read from `SVals` at the current memory through `TV` and `Agr`), and
  `grow_one` on full totals (`BusBalT.ec_ok`'s run, the totals' elements copied by `Grown`, the new buffer fresh, so
  at or above `W`).

  ## Main definitions

  * `EVal`, `EGInvG`, `EPInvG`

  ## Main results

  * `tv_val`, `tot_grown`, `tb_ok`, `tc_ok`
-/

import Rv64mc.Proof.Bus.BusBalW.Side.TailA
import Rv64mc.Proof.Runtime.GrownWords
import Rv64mc.Proof.Transcript.NextScalarsP.Loop

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- The tail's values from label 819 on: `TV`, `Agr`, the totals at `M` (their buffer, unless it has none, at or
    above `W`), `known + acc` in `x22`, `x21`, the selectors' sum in `x19`, `x18`, the `k`-th tree value in `x20`,
    `x9`. -/
def EVal (env : Env) (a : Arg) (regs : Reg → Word) (top : Word) (k : Nat) (M1 : MachineState) (x : TA)
    (MT : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  TV env a regs top k M1 MT x ∧ Agr env top x.W MT M ∧ EVecAt env M (top + 18446744073709551104#64) x.totals ∧
    ((vecCap M (top + 18446744073709551104#64)).toNat = 0 ∨
      x.W.toNat ≤ (vecPtr M (top + 18446744073709551104#64)).toNat) ∧
    R .x22 = (Model.limbs (x.known + (x.acc a k).2)).1 ∧ R .x21 = (Model.limbs (x.known + (x.acc a k).2)).2 ∧
    R .x19 = (Model.limbs x.sel).1 ∧ R .x18 = (Model.limbs x.sel).2 ∧
    R .x20 = (Model.limbs (x.v.treeValues.getD k 0)).1 ∧ R .x9 = (Model.limbs (x.v.treeValues.getD k 0)).2

/-- At label 822 with values. -/
def EGInvG (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (M1 : MachineState) (t1 t2 t3 : Word) (x : TA) (MT : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  EGInv env ret top regs m k M1 t1 t2 t3 R M ∧ EVal env a regs top k M1 x MT R M

/-- At label 827 with values. -/
def EPInvG (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (M1 : MachineState) (t1 t2 t3 : Word) (x : TA) (MT : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  EPInv env ret top regs m k M1 t1 t2 t3 R M ∧ EVal env a regs top k M1 x MT R M

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **The `k`-th tree value** at the current memory, through `TV` and `Agr`: its two words at the values' pointer
    plus `16 k`. -/
theorem tv_val {a : Arg} {k : Nat} {M1 MT M : MachineState} {x : TA} (hV : TV env a regs top k M1 MT x)
    (hA : Agr env top x.W MT M)
    (hp : M.getMem (top + 18446744073709550688#64) = M1.getMem (top + 18446744073709550688#64))
    (hl : M.getMem (top + 18446744073709550624#64) = M1.getMem (top + 18446744073709550624#64))
    (hk : k < (M1.getMem (top + 18446744073709550624#64)).toNat) (hSt : env.Static M) :
    M.getMem (M1.getMem (top + 18446744073709550688#64) + BitVec.ofNat 64 k <<< 4) =
        (Model.limbs (x.v.treeValues.getD k 0)).1 ∧
      M.getMem (M1.getMem (top + 18446744073709550688#64) + BitVec.ofNat 64 k <<< 4 + 8#64) =
        (Model.limbs (x.v.treeValues.getD k 0)).2 := by
  obtain ⟨-, hS⟩ := hV.2.2.1.1 M hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hSt
  obtain ⟨-, -, hlen, hE⟩ := hS.1
  rw [hp, hl] at *
  have hlk : k < x.v.treeValues.length := by
    have := hE.1; rw [hlen, BitVec.toNat_ofNat, List.length_map] at hk; simp only [List.length_map] at this; omega
  have h16 : BitVec.ofNat 64 k <<< 4 = BitVec.ofNat 64 (Layouts.E.byteSize * k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Layouts.E.byteSize]; omega
  have e := hE.2 k (by rw [List.length_map]; exact hlk)
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, List.getElem_map, BitVec.add_zero] at e
  rw [h16, List.getD_eq_getElem _ _ hlk]
  exact e

set_option rv_sym.heap true in
/-- **The `k`-th tree value and the totals' capacity test with values** (labels 819 to 822 or 827). -/
theorem tb_ok (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 1152 ≤ top.toNat) (hW : Windows env top m) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 : Word) (x : TA) (MT : MachineState)
    (hgrow : ∀ R M, EGInvG env a ret top regs m k M1 t1 t2 t3 x MT R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1644, ret, top⟩ :: rest, R, M⟩)
    (hpush : ∀ R M, EPInvG env a ret top regs m k M1 t1 t2 t3 x MT R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1654, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, VInvG env a ret top regs m k M1 t1 t2 t3 x MT R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1638, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, hk3, h10, h11, hkl, hD, hS, hX⟩, hTV, hAg, hTot, hTW, h22, h21, h19, h18⟩
  have hlim := hstk
  have hval := tv_val hTV hAg (hD.2.2.1.2.1 _ (by tn) (by tn)) (hD.2.2.1.1 _ (by tn) (by tn)) hkl hD.1.1.2.2.1
  obtain ⟨hv1, hv2, hv8⟩ := val_at hW hD hkl
  generalize M1.getMem (top + 18446744073709550688#64) + BitVec.ofNat 64 k <<< 4 = v at h10 hv1 hv2 hv8 hval
  have hB := hD.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x10 = v ∧ R .x11 = M.getMem (top + 18446744073709551104#64) ∧
      R .x22 = (Model.limbs (x.known + (x.acc a k).2)).1 ∧ R .x21 = (Model.limbs (x.known + (x.acc a k).2)).2 ∧
      R .x19 = (Model.limbs x.sel).1 ∧ R .x18 = (Model.limbs x.sel).2 := ⟨h2, h8, h23, h10, h11, h22, h21, h19, h18⟩
  have hX' : XOk env top m (k + 1) M1 M := ⟨hX.1, hX.2.1, hkl⟩
  have hY := PLift.up (And.intro hD (And.intro hS hX'))
  have hVl := PLift.up (And.intro hTV (And.intro hAg (And.intro hTot (And.intro hTW hval))))
  clear h2 h8 h23 h10 h11 hB hD hS hX hX' h22 h21 h19 h18 hTV hAg hTot hTW hval
  rv_introT hR
  rv_symT hp stop [1644, 1654] with [hlim, hv1, hv2, hv8]
  · obtain ⟨hD, hS, hX⟩ := hY.down
    obtain ⟨hTV, hAg, hTot, hTW, hval⟩ := hVl.down
    obtain ⟨M0, -, -, -, -, -, -, hT⟩ := hD.2.2.2.2.2.2.2
    have hlc := hT.1.2.2
    rw [hT.2.1, Runtime.VecHdrT.vecCap_eq] at hlc
    have ek : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    have hne : (M.getMem (top + 18446744073709551104#64)).toNat ≠ k := fun h =>
      hc (BitVec.eq_of_toNat_eq (by rw [ek]; exact h.symm))
    exact hpush _ _ ⟨⟨rfl, rfl, rfl, hk3, by rw [Runtime.VecHdrT.vecCap_eq]; omega, hD, hS, hX⟩, hTV, hAg, hTot, hTW,
      rfl, rfl, rfl, rfl, hval.1, hval.2⟩
  · obtain ⟨hD, hS, hX⟩ := hY.down
    obtain ⟨hTV, hAg, hTot, hTW, hval⟩ := hVl.down
    exact hgrow _ _ ⟨⟨rfl, rfl, rfl, hk3, hc.symm, hD, hS, hX⟩, hTV, hAg, hTot, hTW, rfl, rfl, rfl, rfl, hval.1,
      hval.2⟩

/-- **The totals after `grow_one` on full ones**: the header's length kept, the elements copied to the new buffer. -/
theorem tot_grown {M X : MachineState} {h : Word} {xs : List E} (hE : EVecAt env M h xs)
    (hg : Grown env M X h (xs.length + 1) 16) (hRM : RawVecT env M h 16) (hRX : RawVecT env X h 16)
    (hfull : (M.getMem (rvCapAt h)).toNat = xs.length) (h16 : X.getMem (h + 16#64) = M.getMem (h + 16#64)) :
    EVecAt env X h xs := by
  obtain ⟨ptr, cap, hv, hl⟩ := hE
  obtain ⟨hneed, ⟨hf1, hf2⟩, -⟩ := id hg
  have hc' := hRX.2.2.2
  have hnx := (env.next X).isLt
  have hnM := (env.next M).isLt
  have hpM : M.getMem (rvPtrAt h) = ptr := by rw [rvPtrAt_eq, ← vecPtr_eq]; exact hv.ptr_eq
  refine ⟨X.getMem (rvPtrAt h), (X.getMem (rvCapAt h)).toNat, ⟨by rw [vecPtr_eq, rvPtrAt_eq],
    by rw [vecCap_eq, rvCapAt_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq],
    by rw [vecLen_eq, h16, ← vecLen_eq]; exact hv.len_eq, by simp only [List.length_map]; omega, by omega, ?_⟩,
    by unfold Env.Live; simp only [List.length_map, Layouts.E.byteSize]; omega⟩
  rcases Nat.eq_zero_or_pos xs.length with h0 | h0
  · rw [List.eq_nil_of_length_eq_zero h0]
    exact ⟨by simp only [List.map_nil, List.length_nil]; omega, fun k hk => by simp at hk⟩
  · have hq : (M.getMem (rvPtrAt h)).toNat % 8 = 0 := by
      rcases hRM.2.2.1 with h1 | ⟨-, -, h3⟩
      · omega
      · exact h3
    have hq' : (X.getMem (rvPtrAt h)).toNat % 8 = 0 := by
      rcases hRX.2.2.1 with h1 | ⟨-, -, h3⟩
      · omega
      · exact h3
    have hb : (M.getMem (rvPtrAt h)).toNat + (M.getMem (rvCapAt h)).toNat * 16 < 2 ^ 64 := by
      rcases hRM.2.2.1 with h1 | ⟨-, h2, -⟩
      · omega
      · unfold Env.Live at h2; omega
    have he := hv.elems
    rw [← hpM] at he
    exact Rv64mc.Proof.Transcript.NextScalarsP.elist_grown hg hq hq' (by simp only [List.length_map]; omega) hb
      (by omega) he

set_option rv_sym.heap true in
/-- **`grow_one` on the full totals with values** (labels 822 to 827). -/
theorem tc_ok (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nG : Nat} (hnG : 1152 + nG ≤ need)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 16 p L.rawVecE_GrowOne.idx nG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 : Word) (x : TA) (MT : MachineState)
    (hpush : ∀ R M, EPInvG env a ret top regs m k M1 t1 t2 t3 x MT R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1654, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EGInvG env a ret top regs m k M1 t1 t2 t3 x MT R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1644, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, hk3, hfull, hD, hS, hX⟩, hTV, hAg, hTot, _, h22, h21, h19, h18, h20, h9⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hgo' := ge_sealed (ret := ret) hgo hC.tO hlim hW.top_le
  have hB := hD.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x22 = (Model.limbs (x.known + (x.acc a k).2)).1 ∧ R .x21 = (Model.limbs (x.known + (x.acc a k).2)).2 ∧
      R .x19 = (Model.limbs x.sel).1 ∧ R .x18 = (Model.limbs x.sel).2 ∧
      R .x20 = (Model.limbs (x.v.treeValues.getD k 0)).1 ∧ R .x9 = (Model.limbs (x.v.treeValues.getD k 0)).2 :=
    ⟨h2, h8, h23, h22, h21, h19, h18, h20, h9⟩
  have hY := PLift.up (And.intro hD (And.intro hS (And.intro hfull hX)))
  have hVl := PLift.up (And.intro hTV (And.intro hAg hTot))
  clear h2 h8 h23 hB hD hS hfull hX h22 h21 h19 h18 h20 h9 hTV hAg hTot
  rv_introT hR
  rv_symT hp stop [1654] with [hL, hlim, h16] using [hgo']
  · obtain ⟨hD, -, -, -⟩ := hY.down
    unfold GePre
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, reduceCtorEq, ite_false]
    obtain ⟨M0, -, -, -, -, -, -, hT⟩ := hD.2.2.2.2.2.2.2
    exact ⟨trivial, trivial, hT.1, hD.1⟩
  · obtain ⟨hD, hS, hfull, hX⟩ := hY.down
    obtain ⟨hTV, hAg, hTot⟩ := hVl.down
    have hGP := hret1_16
    obtain ⟨d, x', hk, fr⟩ := dmem_grow hC.tO hlim hD hfull hk3 hGP rfl hX
    unfold GePost at hGP
    obtain ⟨hBX, hNX, kk, hG, hRX⟩ := hGP
    obtain ⟨M0, -, -, -, -, -, -, hT⟩ := hD.2.2.2.2.2.2.2
    have hlay := env.layout
    have eT : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
    have e68 : (top + 18446744073709550568#64).toNat = top.toNat - 1048 := by tn
    have hN := next_slot (X := m1) (v := m1.getMem (top + 18446744073709551112#64)) hlim
      (c := 18446744073709550568#64) (by decide)
    set Y := m1.setMem (top + 18446744073709550568#64) (m1.getMem (top + 18446744073709551112#64)) with hYd
    have rY : ∀ c : Word, c.toNat ≠ top.toNat - 1048 → Y.getMem c = m1.getMem c := fun c h =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
    have kY : ∀ c : Word, (c.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ c.toNat) →
        c.toNat ≠ top.toNat - 512 → c.toNat ≠ top.toNat - 504 → c.toNat ≠ top.toNat - 1048 →
        Y.getMem c = M.getMem c := fun c h1 h2 h3 h4 =>
      (rY c h4).trans (kk c h1 (fun h => h2 (by rw [h, eT])) fun h => h3 (by rw [h]; tn))
    have fr' : ∀ {lo hi : Nat}, top.toNat - 1152 ≤ lo → (hi ≤ top.toNat - 1048 ∨ top.toNat - 1040 ≤ lo) →
        (hi ≤ top.toNat - 512 ∨ top.toNat - 496 ≤ lo) → FR lo hi M Y := fun ha hb hb' c h1 h2 =>
      kY c (.inr (by omega)) (by omega) (by omega) (by omega)
    have hkF : BKeep top M Y := ⟨fr' (by omega) (.inr (by omega)) (.inl (by omega)),
      fr' (by omega) (.inr (by omega)) (.inl (by omega)), fr' (by omega) (.inr (by omega)) (.inl (by omega)),
      fr' (by omega) (.inr (by omega)) (.inr (by omega))⟩
    have hlo : ∀ c : Word, c.toNat < (env.next M).toNat → Y.getMem c = M.getMem c := fun c hc =>
      kY c (.inl hc) (by omega) (by omega) (by omega)
    have hhi : ∀ c : Word, top.toNat ≤ c.toNat → Y.getMem c = M.getMem c := fun c hc =>
      kY c (.inr (by omega)) (by omega) (by omega) (by omega)
    have hNY : (env.next M).toNat ≤ (env.next Y).toNat := by rw [hYd, hN]; exact hNX
    have hAg' := Agr.step hTV hAg hNY hlo hkF hhi
    -- the totals
    have hlen := hTV.1.2.2.1
    have hfc : (M.getMem (rvCapAt (top + 18446744073709551104#64))).toNat = x.totals.length := by
      rw [rvCapAt_eq, hfull, hlen, BitVec.toNat_ofNat]; omega
    have e16 : (top + 18446744073709551104#64 + 16#64).toNat = top.toNat - 496 := by
      rw [toNat_add_ofNat (by tn)]; tn
    have e1112 : (top + 18446744073709551112#64).toNat = top.toNat - 504 := by tn
    have h16' : m1.getMem (top + 18446744073709551104#64 + 16#64) =
        M.getMem (top + 18446744073709551104#64 + 16#64) :=
      kk _ (.inr (by rw [e16]; omega)) (Tactic.ne_of_toNat (by rw [e16, eT]; omega))
        (Tactic.ne_of_toNat (by rw [e16, e1112]; omega))
    rw [hfull, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ← hlen] at hG
    have hTg := tot_grown hTot hG hT.1.2.1 hRX hfc h16'
    have hTot' : EVecAt env Y (top + 18446744073709551104#64) x.totals := by
      have hnx1 : (env.next m1).toNat ≤ env.stackLimit.toNat := by
        have := hBX.1.1.2.1; omega
      refine LiveVecAt.keep' ⟨by rw [hYd, hN], fun c hc => rY c (by omega)⟩ hTg
        (by simp only [Layouts.Vec.byteSize]; omega) (fun c hc => ?_) fun ptr hl he =>
          keepEList ⟨by rw [hYd, hN], fun c hc => rY c (by omega)⟩ he hl
      unfold InRange at hc; simp only [Layouts.Vec.byteSize] at hc
      exact rY c (by omega)
    have hTW : (vecCap Y (top + 18446744073709551104#64)).toNat = 0 ∨
        x.W.toNat ≤ (vecPtr Y (top + 18446744073709551104#64)).toNat := by
      right
      rw [vecPtr_eq, rY _ (by rw [toNat_add_ofNat (by omega)]; omega)]
      have := hG.2.1.1
      rw [rvPtrAt_eq] at this
      have := hTV.2.2.1.2.1
      have := hAg.1
      omega
    exact hpush _ _ ⟨⟨rfl, rfl, rfl, hk3, hk, d, slT_keep (by omega) fr hS, x'⟩, hTV, hAg', hTot', hTW, rfl, rfl,
      rfl, rfl, rfl, rfl⟩

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.tb_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.tb_ok

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.tc_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.tc_ok
