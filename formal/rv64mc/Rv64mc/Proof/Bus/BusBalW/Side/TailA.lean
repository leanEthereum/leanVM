/-
  Rv64mc.Proof.Bus.BusBalW.Side.TailA

  The side loop's tail with values, its first part (template labels 794 to 819): `BusBalT.ea_ok`'s run (the chain's
  stores, `E::sum`, the values' bounds check) with the chain's sum in `x19`, `x18` (`SumAnyFT` over the first two
  tables, which `TlInvH` holds), `known + acc` kept in `x22`, `x21`, the totals and `Agr` kept, to `VInvG`.

  ## Main definitions

  * `VInvG`

  ## Main results

  * `itAt_tab`, `ta_ok`
-/

import Rv64mc.Proof.Bus.BusBalW.Side.TV
import Rv64mc.Proof.Bus.BusBalW.Side.SumAny

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Field.SumChainW (ItAt)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- Reads at `top + c` through stores at `top + d` (`d ≠ c` by `decide`), the address kept as written. -/
local macro "rds" : tactic => `(tactic|
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off])

/-- The selectors' sum. -/
abbrev TA.sel (x : TA) : E := (x.fwSel ++ x.tabSel).foldl (· + ·) 0

/-- At label 819 with values: `VInv`; `TV` at the tail's start `MT`, `Agr`, the totals at `M` (their buffer, unless
    it has none, at or above `W`); `known + acc` in
    `x22`, `x21`, the selectors' sum in `x19`, `x18`. -/
def VInvG (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (M1 : MachineState) (t1 t2 t3 : Word) (x : TA) (MT : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  VInv env ret top regs m k M1 t1 t2 t3 R M ∧ TV env a regs top k M1 MT x ∧ Agr env top x.W MT M ∧
    EVecAt env M (top + 18446744073709551104#64) x.totals ∧
    ((vecCap M (top + 18446744073709551104#64)).toNat = 0 ∨
      x.W.toNat ≤ (vecPtr M (top + 18446744073709551104#64)).toNat) ∧
    R .x22 = (Model.limbs (x.known + (x.acc a k).2)).1 ∧ R .x21 = (Model.limbs (x.known + (x.acc a k).2)).2 ∧
    R .x19 = (Model.limbs x.sel).1 ∧ R .x18 = (Model.limbs x.sel).2

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

theorem mapM_len {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {ws : List β}, l.mapM f = some ws → ws.length = l.length
  | [], ws, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | a :: l, ws, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases h1 : f a with
    | none => rw [h1] at h; cases h
    | some b =>
      cases h2 : l.mapM f with
      | none => rw [h1, h2] at h; cases h
      | some bs =>
        rw [h1, h2] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        simp [mapM_len h2]

/-- **A table holding its selectors is `E::sum`'s iterator**, its pointer nonzero unless it holds none. -/
theorem itAt_tab {M : MachineState} {t w : Word} {xs : List E} (ht : xs = [] ∨ t ≠ 0#64)
    (he : EListAt M t (xs.map Model.limbs)) (hw : w.toNat = xs.length) :
    ItAt M t t (t + w <<< 4) (xs.map Model.limbs) := by
  have hs : (w <<< 4) = BitVec.ofNat 64 (16 * (xs.map Model.limbs).length) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, List.length_map, ← hw]
    omega
  by_cases h0 : t = 0#64
  · obtain rfl := ht.resolve_right fun h => h h0
    left; exact ⟨h0, rfl⟩
  · right; exact ⟨h0, he, by rw [hs]⟩

/-- A table by place: empty, or its pointer nonzero and its words below `NEXT`. -/
theorem tab_nz {M1 M : MachineState} {t : Word} {n : Nat} {xs : List E} (h : TabOk env M1 M t n)
    (h1 : 0x10000000 ≤ (env.next M1).toNat) (hn : n = xs.length) :
    (xs = [] ∨ t ≠ 0#64) ∧ ∀ b, InRange t (16 * xs.length) b → b.toNat < (env.next M).toNat := by
  rcases h with h0 | ⟨ha, hb, -⟩
  · have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨.inl rfl, fun b hb => by unfold InRange at hb; omega⟩
  · exact ⟨.inr fun h => by rw [h] at ha; simp at ha; omega, fun b hb => by unfold InRange at hb; omega⟩

/-- A word at or above `top`, read through the chain's stores. -/
theorem st8_high {X : MachineState} {a b c d e f g h x : Word} (hlim : 1152 ≤ top.toNat)
    (hx : top.toNat ≤ x.toNat) : (St8 top X a b c d e f g h).getMem x = X.getMem x := by
  have hne : ∀ c : Word, 18446744073709551440 ≤ c.toNat → x ≠ top + c := fun c hc e => by
    have := c.isLt; rw [e, BitVec.toNat_add] at hx; omega
  rw [MachineState.getMem_setMem_ne (hne 18446744073709551496#64 (by decide)),
    MachineState.getMem_setMem_ne (hne 18446744073709551488#64 (by decide)),
    MachineState.getMem_setMem_ne (hne 18446744073709551480#64 (by decide)),
    MachineState.getMem_setMem_ne (hne 18446744073709551472#64 (by decide)),
    MachineState.getMem_setMem_ne (hne 18446744073709551464#64 (by decide)),
    MachineState.getMem_setMem_ne (hne 18446744073709551456#64 (by decide)),
    MachineState.getMem_setMem_ne (hne 18446744073709551448#64 (by decide)),
    MachineState.getMem_setMem_ne (hne 18446744073709551440#64 (by decide))]

set_option rv_sym.heap true in
/-- **The chain's sum and the values' bounds check with values** (labels 794 to 819). -/
theorem ta_ok (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nU nB : Nat} (hnU : 1152 + nU ≤ need) (hnB : 1152 + nB ≤ need)
    (hsum : SumAnyFT env p L.sumChainIntoIterEIntoIterE.idx nU)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 : Word)
    (hnext : ∀ x MT R M, VInvG env a ret top regs m k M1 t1 t2 t3 x MT R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1638, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TlInvH env a ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨hTl, ⟨v, bcp, pushF, pullF, forms, totals, tc, fwSel, tabSel, known⟩, W, ⟨hLV, hSS⟩,
    ⟨⟨hE1, -⟩, ⟨hE2, -⟩, -, -, hF, hFS⟩, h22, h21, hVP, hTot, hPW, hTE⟩
  simp only [Block.Fix.acc, List.take_length] at hF hFS h22 h21
  change SideSel v.point ((sidePs a.l v.weights v.beta pushF pullF).getD k default) fwSel tabSel known at hSS
  have hX := xok_of hTl
  obtain ⟨h2, h8, h23, hk3, h10, h11, h13, h9, hD, hS⟩ := hTl
  let x : TA := ⟨v, bcp, pushF, pullF, forms, totals, tc, fwSel, tabSel, known, W⟩
  have hTV : TV env a regs top k M1 M x := by
    obtain ⟨M0, -, -, -, -, hP⟩ := hD.2.2.2.2.2.2.2
    exact ⟨hLV, hSS, hVP, hF, ⟨_, hP⟩, hFS, hPW, hD.2.2.1, hTE.2, hD.2.2.2.1⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hhs : env.heapEnd.toNat ≤ env.stackLimit.toNat := by have := env.layout; omega
  have htop := hW.top_le
  have hB := hD.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  -- the selectors' counts, from `SVals` at the side's start
  have hn1 : (vecLen M1 (BLA top k)).toNat = fwSel.length := by
    obtain ⟨⟨-, hSd, -⟩, -⟩ := hLV.2.2.2
    rw [(hSd k (by rw [sidePs_length]; exact hk3)).2.2.2.2.2.2.1]
    rw [mapM_len hSS.1, List.getD_eq_getElem _ _ (by rw [sidePs_length]; exact hk3)]
  have hn2 : (M1.getMem (BLA top k + 40#64)).toNat = tabSel.length := by
    obtain ⟨⟨-, hSd, -⟩, -⟩ := hLV.2.2.2
    rw [(hSd k (by rw [sidePs_length]; exact hk3)).2.2.2.2.2.2.2]
    rw [mapM_len hSS.2.1, List.getD_eq_getElem _ _ (by rw [sidePs_length]; exact hk3)]
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x9 = M1.getMem (top + 18446744073709550624#64) ∧ R .x10 = M1.getMem (BLA top k + 40#64) ∧
      R .x11 = vecLen M1 (BLA top k) ∧ R .x22 = (Model.limbs (known + (x.acc a k).2)).1 ∧
      R .x21 = (Model.limbs (known + (x.acc a k).2)).2 := ⟨h2, h8, h23, h9, h10, h11, h22, h21⟩
  have hsum' := hsum (fwSel.map Model.limbs) (tabSel.map Model.limbs)
  have hY := PLift.up (And.intro hD hS)
  have hXl := PLift.up hX
  have hVl := PLift.up (And.intro hTV (And.intro hTot (And.intro hE1 hE2)))
  clear h2 h8 h23 h9 h10 h11 h13 hB hD hS hX h22 h21 hLV hSS hE1 hE2 hVP hTot hF hFS hPW hTE hTV
  rv_introT hR
  rv_symT hp stop [1638] with [hL, hlim] using [hsum', hpb]
  · obtain ⟨hD, hS⟩ := hY.down
    have hge := dmem_ge hW hD
    rw [hS.1]
    exact iter_tab hD.2.2.2.2.1 hge (by have := hW.heapEnd_le; have := hD.1.1.1.2.1; omega)
  · obtain ⟨hD, hS⟩ := hY.down
    have hge := dmem_ge hW hD
    rw [hS.2.2.2.2.2.1]
    exact iter_tab hD.2.2.2.2.2.1 hge (by have := hW.heapEnd_le; have := hD.1.1.1.2.1; omega)
  · obtain ⟨hD, hS⟩ := hY.down
    obtain ⟨-, -, hE1, -⟩ := hVl.down
    have hnx := hD.1.1.1.2.1
    obtain ⟨hz, hlo⟩ := tab_nz hD.2.2.2.2.1 (dmem_ge hW hD) hn1
    rw [hS.1]
    refine itAt_tab hz (hE1.keep fun b hb => st8_low ?_) hn1
    simp only [Layouts.E.byteSize, List.length_map] at hb
    have := hlo b hb
    omega
  · obtain ⟨hD, hS⟩ := hY.down
    obtain ⟨-, -, -, hE2⟩ := hVl.down
    have hnx := hD.1.1.1.2.1
    obtain ⟨hz, hlo⟩ := tab_nz hD.2.2.2.2.2.1 (dmem_ge hW hD) hn2
    rw [hS.2.2.2.2.2.1]
    refine itAt_tab hz (hE2.keep fun b hb => st8_low ?_) hn2
    simp only [Layouts.E.byteSize, List.length_map] at hb
    have := hlo b hb
    omega
  · obtain ⟨hD, hS⟩ := hY.down
    obtain ⟨hTV, hTot, -, -⟩ := hVl.down
    obtain ⟨d0, f0⟩ := dmem_st8 (a := M.getMem (top + 18446744073709550552#64))
      (b := M.getMem (top + 18446744073709550552#64)) (c := R .x13)
      (d := M.getMem (top + 18446744073709550552#64) + vecLen M1 (BLA top k) <<< 4)
      (e := M.getMem (top + 18446744073709550616#64)) (f := M.getMem (top + 18446744073709550616#64))
      (g := M.getMem (top + 18446744073709550504#64))
      (h := M.getMem (top + 18446744073709550616#64) + M1.getMem (BLA top k + 40#64) <<< 4) hC.tO hlim hD
    obtain ⟨d1, kk⟩ := dmem_none hC.tO hlim d0 hret1_14 hret1_18 hret1_15 keep1_1
    have hlay := env.layout
    have m1M : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) →
        a.toNat < top.toNat - 176 → m1.getMem a = M.getMem a := by
      intro a h1 h2
      rw [kk a (by rw [next_st8 hlim]; exact h1)]
      exact st8_low h2
    have hNm : (env.next M).toNat ≤ (env.next m1).toNat := by rw [← next_st8 hlim]; exact hret1_14.1
    have hlo : ∀ a : Word, a.toNat < (env.next M).toNat → m1.getMem a = M.getMem a := fun a ha =>
      m1M a (.inl ha) (lt176 ha hnM hhs hlim)
    have hX1 : XOk env top m k M1 m1 := by
      have hfr : FR (top.toNat - 648) (top.toNat - 624) M m1 := by
        intro a h1 h2
        have := ar648 h1 h2 (by omega)
        exact m1M a (.inr this.1) this.2
      refine xok_keep hXl.down hNm hlo hfr hn0 (.inl ⟨?_, ?_⟩)
      · exact m1M _ (.inr (by tn)) (by tn)
      · exact m1M _ (.inr (by rw [toNat_add_ofNat (by tn)]; tn)) (by rw [toNat_add_ofNat (by tn)]; tn)
    have fr1 : FRD top M m1 := f0.trans (frd_call keep1_1 (by omega))
    have r1104 : m1.getMem (top + 18446744073709551104#64) = M.getMem (top + 18446744073709551104#64) := by
      rw [keep1_1 _ (Tactic.le_of_toNat (by tn))]; rds
    have g88 := hD.2.2.1.2.1 (top + 18446744073709550688#64) (by tn) (by tn)
    have hkl := hXl.down.2.2
    have ek : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    have hne : k ≠ (M1.getMem (top + 18446744073709550624#64)).toNat := fun h =>
      hc (BitVec.eq_of_toNat_eq (by rw [ek]; exact h))
    have fr : ∀ {lo hi : Nat}, top.toNat - 1152 ≤ lo → hi ≤ top.toNat - 176 → FR lo hi M m1 :=
      fun h1 h2 x hx1 hx2 => m1M x (.inr (by omega)) (by omega)
    have hk1 : BKeep top M m1 := ⟨fr (by omega) (by omega), fr (by omega) (by omega), fr (by omega) (by omega),
      fr (by omega) (by omega)⟩
    have hhi : ∀ c : Word, top.toNat ≤ c.toNat → m1.getMem c = M.getMem c := fun c hc =>
      (kk c (.inr (by omega))).trans (st8_high (by omega) hc)
    have hAg := Agr.step hTV Agr.refl hNm hlo hk1 hhi
    have eT : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
    have hTot' : EVecAt env m1 (top + 18446744073709551104#64) totals :=
      LiveVecAt.keep' ⟨hNm, hlo⟩ hTot (by simp only [Layouts.Vec.byteSize]; omega)
        (fun b hb => by
          unfold InRange at hb; simp only [Layouts.Vec.byteSize] at hb
          exact m1M b (.inr (by omega)) (by omega))
        fun ptr hl he => keepEList ⟨hNm, hlo⟩ he hl
    have hTW : (vecCap m1 (top + 18446744073709551104#64)).toNat = 0 ∨
        W.toNat ≤ (vecPtr m1 (top + 18446744073709551104#64)).toNat := by
      rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecPtr_eq, m1M _ (.inr (by tn)) (by tn),
        m1M _ (.inr (by rw [toNat_add_ofNat (by tn)]; tn)) (by rw [toNat_add_ofNat (by tn)]; tn),
        ← Runtime.VecHdrT.vecCap_eq, ← Runtime.VecHdrT.vecPtr_eq]
      exact hTV.2.2.1.2.2.2
    refine hnext x M _ _ ⟨⟨rfl, rfl, rfl, hk3, ?_, r1104.symm, by omega, d1, slT_keep (by omega) fr1 hS, hX1⟩,
      hTV, hAg, hTot', hTW, rfl, rfl, congrArg Prod.fst (sum_limbs fwSel tabSel),
      congrArg Prod.snd (sum_limbs fwSel tabSel)⟩
    show M.getMem (top + 18446744073709550688#64) + M.getMem (top + 18446744073709550712#64) = _
    rw [g88, hS.2.2.2.2.2.2.2]

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.ta_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.ta_ok
