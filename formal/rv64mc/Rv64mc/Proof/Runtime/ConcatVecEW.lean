/-
  Rv64mc.Proof.Runtime.ConcatVecEW

  `<[Vec<E>] as Concat<E>>::concat` over two vectors concatenates them (`FnT`): from `ConcatVecET.PreT` and
  `ConcatVec.Pre` (the vectors' elements), it ends with `ConcatVecET.PostT` and `ConcatVec.Post` (a fresh `Vec` of
  `xs ++ ys`), writing at most the result's slot, or the run ends with `a0 = 2`; and so its windowed partial contract
  (`specW`, by `holds_abort_code`).

  `ConcatVecET`'s cuts are kept (`tailW` at instruction 72, `tail2W` at 90, `finW` at 102), each invariant its first
  conjunct; the header's buffer holds the elements appended so far (`Inv90W`), each `spec_extend` through its
  functional total contract (`SpecExtendW.FnT`, its values `vals_vec`), and the return writes the header into the
  slot (`finW`, over `RingCoefficientsW.post_of`).

  ## Main definitions

  * `PreF`, `PostW`, `FnT`, `specW`, `Inv90W`, `ExtraS`

  ## Main results

  * `vals_vec`, `finW`, `tail2W`, `tailW`, `total_raw`, `total`, `ofT`
-/

import Rv64mc.Proof.Runtime.ConcatVecET
import Rv64mc.Proof.Runtime.ConcatSliceEW
import Rv64mc.Spec.Runtime.ConcatVec

namespace Rv64mc.Proof.Runtime.ConcatVecEW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Layout.FormReprT (vecT_buf vecT_lt)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.ConcatVecET
open Rv64mc.Gen.Alloc.Slice.SliceVecE.AsConcatE.Concat (Link tmpl)

/-- The precondition: `ConcatVecET.PreT` and `ConcatVec.Pre`. -/
def PreF (env : Env) (xs ys : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ ConcatVec.Pre xs ys regs m

/-- The postcondition: `ConcatVecET.PostT` and `ConcatVec.Post`. -/
def PostW (env : Env) (xs ys : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ ConcatVec.Post env xs ys regs m r' m'

/-- **`concat`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs ys, HoldsT env p i need (PreF env xs ys) (PostW env xs ys) SretVecOut (Stop := AbortStop)

/-- **`concat`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs ys, HoldsW env p i need (PreF env xs ys) (PostW env xs ys) SretVecOut

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun xs ys => (h xs ys).holds_abort_code

/-- **`spec_extend`'s values at a call** appending vector `a`'s elements `zs` to the header at `top - 80`: the
    header's buffer holding `old`, the source `zs` read through the frame, aligned and allocated before the entry
    unless empty. -/
theorem vals_vec {env : Env} {m M : MachineState} {top a : Word} {R : Reg → Word} {old : List (Word × Word)}
    {zs : List E} (he : EListAt M (vecPtr M (top + 18446744073709551536#64)) old)
    (hlen : (vecLen M (top + 18446744073709551536#64)).toNat = old.length)
    (hz : EListAt m (vecPtr m a) (zs.map Model.limbs)) (hzl : (vecLen m a).toNat = zs.length)
    (hb : BufT env m (vecLen m a) (vecPtr m a) 16) (hF : env.Frame top Tactic.F m M)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 80 ≤ top.toNat)
    (r10 : R .x10 = top + 18446744073709551536#64)
    (r11 : R .x11 = vecPtr m a) (r12 : (R .x12).toNat = (R .x11).toNat + 16 * zs.length) :
    SpecExtendW.Vals env old (zs.map Model.limbs) R M := by
  have hlay := env.layout
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := CloneT.toNat_add_neg (k := 80) rfl (by omega)
  unfold BufT at hb
  rw [hzl] at hb
  rcases hb with h0 | ⟨-, hlv, hal⟩
  · have hz0 : zs = [] := List.eq_nil_of_length_eq_zero h0
    subst hz0
    refine ⟨by rw [r10]; exact he, by rw [r10, hlen], by rw [r11]; exact EBufW.nil (BitVec.isLt _),
      by rw [r12]; simp, .inl rfl⟩
  · unfold Env.Live at hlv
    have hz' : EListAt M (vecPtr m a) (zs.map Model.limbs) :=
      hz.keep (hF.keeps_live hnx (by unfold Env.Live; simp only [List.length_map, Layouts.E.byteSize]; omega)
        fun _ _ h => h)
    refine ⟨by rw [r10]; exact he, by rw [r10, hlen], by rw [r11]; exact hz', by rw [r12]; simp,
      .inr ⟨by rw [r11]; exact hal, ⟨.inl (by rw [r11]; simp only [List.length_map]; have := hF.1; omega),
        by rw [r11]; simp only [List.length_map]; omega⟩, by rw [r11, r10, e80]; simp only [List.length_map]; omega⟩⟩

/-- The header's pointer word, `8` past it. -/
theorem p8 (top : Word) : top + 18446744073709551536#64 + 8#64 = top + 18446744073709551544#64 := by
  rw [BitVec.add_assoc]; rfl

/-- The header's length word, `16` past it. -/
theorem p16 (top : Word) : top + 18446744073709551536#64 + 16#64 = top + 18446744073709551552#64 := by
  rw [BitVec.add_assoc]; rfl

set_option rv_sym.heap true in
/-- **The return with values**, from instruction 102: the header copied to `sret`, a fresh `Vec` of both vectors'
    elements. -/
theorem finW {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {xs ys : List E}
    (hk : ∀ r' m', HoldsT.post env (PostW env xs ys) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (h2 : regs .x2 = top) (hpre : PreT env regs m)
    (hlim : env.stackLimit.toNat + 80 ≤ top.toNat) :
    ∀ R M, (R .x2 = top + 18446744073709551536#64 ∧ R .x8 = regs .x10 ∧ Saved regs R) → Slots M top ret regs →
      env.Frame top Tactic.F m M → env.Static M → M.code = m.code → VecT env M (top + 18446744073709551536#64) 16 →
      (vecLen M (top + 18446744073709551536#64)).toNat =
        (vecLen m (regs .x11)).toNat + (vecLen m (regs .x11 + 24#64)).toNat →
      ((vecLen M (top + 18446744073709551536#64)).toNat = 0 ∨ env.Fresh m M (vecPtr M (top + 18446744073709551536#64))
        ((vecLen M (top + 18446744073709551536#64)).toNat * 16)) →
      ((vecCap M (top + 18446744073709551536#64)).toNat = 0 ∨
        (env.next m).toNat ≤ (vecPtr M (top + 18446744073709551536#64)).toNat) →
      EListAt M (vecPtr M (top + 18446744073709551536#64)) ((xs ++ ys).map Model.limbs) →
      (xs ++ ys).length = (vecLen M (top + 18446744073709551536#64)).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hsl hF hS hc hV hlen hfr hcap he hl
  have hlay := env.layout
  have := hW.nextAddr_ge
  obtain ⟨hPost, hF', hS'⟩ := fin_post (r := fun _ => 0#64) h2 hpre hW (p8 top) (p16 top) hF hS hV hlen hfr
  obtain ⟨hsret, hwin, hal, -⟩ := hpre
  have hown' : env.Owned m top (regs .x10) 24 := by rw [← h2]; exact hsret
  have hb := hV.2.1.2.2.1
  have hc' := hV.2.1.2.2.2
  have hn := hV.2.2
  rw [rvCapAt_eq, rvPtrAt_eq, p8] at hb
  rw [rvCapAt_eq] at hc'
  rw [vecCap_eq] at hcap hn
  rw [vecLen_eq, p16] at hn hl
  rw [vecPtr_eq, p8] at hcap he
  have hVal := Whir.RingCoefficientsW.post_of hwin hown' (by omega) hb hc' hn
    (hcap.imp (fun h => BitVec.eq_of_toNat_eq h) id) hF.2.1 he hl
  have hX : True → _ := fun _ => hVal
  clear hVal he hb hc' hn hcap hl
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hsl
  obtain ⟨-, -, -, -, -, -⟩ := hR.2.2
  have hwin' := hwin
  unfold InWin at hwin'
  have := hsret.2
  have hW1 := hW.heapEnd_le
  have w0 : inWindow (regs .x10) 8 = true := by rw [inWindow_iff]; omega
  have w8 : inWindow (regs .x10 + 8#64) 8 = true := by rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega
  have w16 : inWindow (regs .x10 + 16#64) 8 = true := by rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega
  rv_introT hR
  rv_symT hp with [_hL]
  exact ⟨⟨rfl, t2, t3, t4, t5, t6, t7, rfl, rfl, rfl, rfl, rfl, rfl⟩, hF', hS', hPost, hX trivial⟩

/-- After the first `spec_extend` with values: `Inv90`, the header's buffer holding the first vector's elements. -/
def Inv90W (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (xs : List E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Inv90 env m top ret regs R M ∧ EListAt M (vecPtr M (top + 18446744073709551536#64)) (xs.map Model.limbs)

set_option rv_sym.heap true in
/-- **From instruction 90, with values**: the second `spec_extend`, then the return. -/
theorem tail2W {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 80 + needS ≤ need) (hse : SpecExtendW.FnT env p L.specExtend.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {xs ys : List E}
    (hk : ∀ r' m', HoldsT.post env (PostW env xs ys) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m) (hpv : ConcatVec.Pre xs ys regs m) :
    ∀ R M, Inv90W env m top ret regs xs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨hI, he⟩
  obtain ⟨hR2, hR8, hR9, hR18, hV, hlen, hcap, hsv, hsl, hF, hS, hc⟩ := hI
  have hlay := env.layout
  obtain ⟨hsret, hwin0, hal0, hown1, hal1, hV0, hV1⟩ := id hpre
  have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hnm := hF.1
  have hnM := hF.2.1
  have kM := SpecExtendT.keep_of_frame hF (by omega)
  have ha1 : (regs .x11).toNat + 48 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x11).toNat := by
    rw [← h2]; exact hown1.1
  have ha1' := hown1.2
  have e32 : (regs .x11 + 32#64).toNat = (regs .x11).toNat + 32 := toNat_add_ofNat (by omega)
  have e24 : (regs .x11 + 24#64).toNat = (regs .x11).toNat + 24 := toNat_add_ofNat (by omega)
  have p1 : M.getMem (regs .x11 + 32#64) = m.getMem (regs .x11 + 32#64) := kM _ (by omega)
  have l1 : vecLen m (regs .x11 + 24#64) = m.getMem (regs .x11 + 40#64) := by
    rw [vecLen_eq, BitVec.add_assoc]; rfl
  have l1p : vecPtr m (regs .x11 + 24#64) = m.getMem (regs .x11 + 32#64) := by
    rw [vecPtr_eq, BitVec.add_assoc]; rfl
  obtain ⟨hb1, -, -⟩ := vecT_buf hV1
  have hb1' := hb1
  rw [l1, l1p] at hb1
  have s1 : (m.getMem (regs .x11 + 40#64)).toNat = 0 ∨ (0x10000000 ≤ (m.getMem (regs .x11 + 32#64)).toNat ∧
      (m.getMem (regs .x11 + 32#64)).toNat + (m.getMem (regs .x11 + 40#64)).toNat * 16 ≤ (env.next m).toNat ∧
      (m.getMem (regs .x11 + 32#64)).toNat % 8 = 0) := hb1.imp id fun ⟨h1, h3, h4⟩ => ⟨h1, h3, h4⟩
  have w1 := hV1.1
  unfold InWin at w1
  simp only [Layouts.Vec.byteSize, e24] at w1
  have w32 : inWindow (regs .x11 + 32#64) 8 = true := by rw [inWindow_iff, e32]; omega
  have q1 : (m.getMem (regs .x11 + 32#64) + m.getMem (regs .x11 + 40#64) <<< 4).toNat =
      (m.getMem (regs .x11 + 32#64)).toNat + 16 * (m.getMem (regs .x11 + 40#64)).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have := (m.getMem (regs .x11 + 32#64)).isLt
    rcases s1 with h | ⟨-, h, -⟩
    · rw [h]; omega
    · omega
  have hX : True → _ := fun _ => And.intro he (And.intro hb1' (And.intro p1 (And.intro l1 l1p)))
  clear hb1 hV0 hV1 hown1 he hb1' p1
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR18 hsv)))
  have hle := hV.2.2
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := CloneT.toNat_add_neg (k := 80) rfl (by omega)
  have hha := SpecExtendT.HdrApart.of_stack hV.2.1 hnM (by rw [e80]; omega)
  rv_introT hR
  rv_symT hp stop [102] with [hL] using [ConcatSliceEW.seW hse (xs.map Model.limbs) (ys.map Model.limbs)]
  · exact hle
  · exact hha
  · rw [q1]
    rcases s1 with h | ⟨h1, h3, h4⟩
    · exact .inl (by omega)
    · have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := CloneT.toNat_add_neg (k := 80) rfl (by omega)
      refine .inr ⟨by rw [inWindow_iff]; omega, by unfold OffStack; rw [e80]; omega, .inl (by omega), ?_⟩
      have hp8 : vecPtr M (top + 18446744073709551536#64) = M.getMem (top + 18446744073709551544#64) := by
        rw [vecPtr_eq, BitVec.add_assoc]; rfl
      rw [vecCap_eq, hp8] at hcap
      exact hcap.imp_right fun h => .inl (by omega)
  · obtain ⟨he, hb1, p1, l1, l1p⟩ := hX trivial
    rw [SpecExtendW.valsS]
    refine vals_vec he ?_ hpv.2.1 hpv.2.2 hb1 hF (by omega) hlim rfl ?_ ?_
    · rw [hlen, List.length_map, ← hpv.1.2, vecLen_eq]
    · exact l1p.symm
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      rw [q1, ← l1, hpv.2.2]
  · have e8' : (top + 18446744073709551536#64).toNat + 24 ≤ top.toNat - 56 := by rw [e80]; omega
    have hcap' : (vecCap M (top + 18446744073709551536#64)).toNat = 0 ∨
        (env.next m).toNat ≤ (vecPtr M (top + 18446744073709551536#64)).toNat := hcap
    have hbM := (vecT_buf hV).1
    obtain ⟨-, ⟨-, -, hbM', -⟩, -⟩ := hV
    rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hbM'
    have hnotOut : ∀ r' : Reg → Word, r' .x10 = top + 18446744073709551536#64 → ∀ b : Word,
        top.toNat - 56 ≤ b.toNat → b.toNat < top.toNat → ¬ SpecExtendT.OutT r' M b := fun r' hr b h1 h3 ho => by
      unfold SpecExtendT.OutT at ho
      rw [hr] at ho
      rcases ho with ho | ho
      · unfold InRange at ho; simp only [Layouts.Vec.byteSize] at ho; omega
      · unfold InRange at ho
        rcases hbM' with h0 | ⟨-, h5, -⟩
        · rw [h0] at ho; omega
        · unfold Env.Live at h5; omega
    have hmay : ∀ r' : Reg → Word, r' .x10 = top + 18446744073709551536#64 → ∀ b : Word,
        SpecExtendT.OutT r' M b → env.MayWrite top Tactic.F m m1 b := fun r' hr b ho => by
      unfold SpecExtendT.OutT at ho
      rw [hr] at ho
      rcases ho with ho | ho
      · unfold InRange at ho; simp only [Layouts.Vec.byteSize] at ho; exact .inl ⟨by omega, by omega⟩
      · unfold InRange at ho
        have := hret1_14.1
        rcases hbM' with h0 | ⟨-, h5, -⟩
        · rw [h0] at ho; omega
        · unfold Env.Live at h5
          rcases hcap' with h6 | h6
          · rw [h6] at ho; omega
          · exact .inr (.inl ⟨by omega, by omega⟩)
    have hF1 : env.Frame top Tactic.F m m1 := hF.trans hret1_14 (by rw [e80]; omega) (hmay _ rfl)
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hsl
    have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 56 →
        m1.getMem (top + c) = M.getMem (top + c) := fun c k hc h0 hk' => by
      have e := CloneT.toNat_add_neg (t := top) hc (by omega)
      exact keep1_1 _ (by rw [BitVec.le_def, e, e80]; omega) (hnotOut _ rfl _ (by rw [e]; omega) (by rw [e]; omega))
    have hsl1 : Slots m1 top ret regs := ⟨(g _ 8 rfl (by omega) (by omega)).trans t1,
      (g _ 16 rfl (by omega) (by omega)).trans t2, (g _ 24 rfl (by omega) (by omega)).trans t3,
      (g _ 32 rfl (by omega) (by omega)).trans t4, (g _ 40 rfl (by omega) (by omega)).trans t5,
      (g _ 48 rfl (by omega) (by omega)).trans t6, (g _ 56 rfl (by omega) (by omega)).trans t7⟩
    have hV1 : VecT env m1 (top + 18446744073709551536#64) 16 :=
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
    have hlen1 : (vecLen m1 (top + 18446744073709551536#64)).toNat =
        (vecLen m (regs .x11)).toNat + (vecLen m (regs .x11 + 24#64)).toNat := by
      rw [hret1_22, hlen, q1, l1]
      show _ = (m.getMem (regs .x11 + 16#64)).toNat + _
      omega
    have hb1 := (vecT_buf hV1).1
    have hl1 := hV1.2.2
    have hfr1 : (vecLen m1 (top + 18446744073709551536#64)).toNat = 0 ∨
        env.Fresh m m1 (vecPtr m1 (top + 18446744073709551536#64))
          ((vecLen m1 (top + 18446744073709551536#64)).toNat * 16) := by
      obtain ⟨-, ⟨-, -, hb2, -⟩, -⟩ := hV1
      rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb2
      rcases hb2 with h0 | ⟨-, h5, -⟩
      · exact .inl (by omega)
      · unfold Env.Live at h5
        rcases hret1_23 with ⟨hc1, hp1⟩ | ⟨h7, h8⟩
        · rw [hc1] at h5 hl1; rw [hp1] at h5 ⊢
          rcases hcap' with h6 | h6
          · exact .inl (by omega)
          · exact .inr ⟨h6, by omega⟩
        · exact .inr ⟨by have := hF.1; omega, by omega⟩
    obtain ⟨he, -, -, -, -⟩ := hX trivial
    have hq := hret1_24
    rw [SpecExtendW.valQS] at hq
    unfold SpecExtendW.ValQ at hq
    rw [← List.map_append] at hq
    have hcap2 : (vecCap m1 (top + 18446744073709551536#64)).toNat = 0 ∨
        (env.next m).toNat ≤ (vecPtr m1 (top + 18446744073709551536#64)).toNat := by
      rcases hret1_23 with ⟨hc1, hp1⟩ | ⟨h7, -⟩
      · rw [hc1, hp1]; exact hcap'
      · exact .inr (by omega)
    exact finW hp hL hk hW h2 hpre hlim _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl1 hF1 hret1_15
      (hret1_25.trans hc) hV1 hlen1 hfr1 hcap2 hq (by
        rw [hlen1, List.length_append, ← hpv.1.2, ← hpv.2.2])

set_option rv_sym.heap true in
/-- **From instruction 72, with values**: the header built over no elements, the first `spec_extend`, then the
    rest. -/
theorem tailW {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 80 + needS ≤ need) (hse : SpecExtendW.FnT env p L.specExtend.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {xs ys : List E}
    (hk : ∀ r' m', HoldsT.post env (PostW env xs ys) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m) (hpv : ConcatVec.Pre xs ys regs m) :
    ∀ R M, Inv72 env m top ret regs R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 72, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨hR2, hR8, hR9, hR18, hR19, h20, hB, hsv, hsl, hF, hS, hc⟩ := hI
  have hlay := env.layout
  have ht2 := tail2W hp hL hnS hse hk hstop hneed hW h16 h2 hpre hpv
  obtain ⟨hsret, hwin0, hal0, hown1, hal1, hV0, hV1⟩ := hpre
  have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hnm := hF.1
  have hnM := hF.2.1
  have kM := SpecExtendT.keep_of_frame hF (by omega)
  obtain ⟨hb0, hl0, hc0⟩ := vecT_buf hV0
  have hb0' := hb0
  obtain ⟨hb1, hl1, hc1⟩ := vecT_buf hV1
  have ha1 : (regs .x11).toNat + 48 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x11).toNat := by
    rw [← h2]; exact hown1.1
  have ha1' := hown1.2
  have e8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
  have e32 : (regs .x11 + 32#64).toNat = (regs .x11).toNat + 32 := toNat_add_ofNat (by omega)
  have e24 : (regs .x11 + 24#64).toNat = (regs .x11).toNat + 24 := toNat_add_ofNat (by omega)
  have p0 : M.getMem (regs .x11 + 8#64) = vecPtr m (regs .x11) := kM _ (by omega)
  have l1 : vecLen m (regs .x11 + 24#64) = m.getMem (regs .x11 + 40#64) := by
    rw [vecLen_eq, BitVec.add_assoc]; rfl
  have l1p : vecPtr m (regs .x11 + 24#64) = m.getMem (regs .x11 + 32#64) := by
    rw [vecPtr_eq, BitVec.add_assoc]; rfl
  have p1 : M.getMem (regs .x11 + 32#64) = m.getMem (regs .x11 + 32#64) := kM _ (by omega)
  rw [l1, l1p] at hb1
  -- the two sources' numbers
  have s0 : (m.getMem (regs .x11 + 16#64)).toNat = 0 ∨ (0x10000000 ≤ (m.getMem (regs .x11 + 8#64)).toNat ∧
      (m.getMem (regs .x11 + 8#64)).toNat + (m.getMem (regs .x11 + 16#64)).toNat * 16 ≤ (env.next m).toNat ∧
      (m.getMem (regs .x11 + 8#64)).toNat % 8 = 0) := hb0.imp id fun ⟨h1, h3, h4⟩ => ⟨h1, h3, h4⟩
  have s1 : (m.getMem (regs .x11 + 40#64)).toNat = 0 ∨ (0x10000000 ≤ (m.getMem (regs .x11 + 32#64)).toNat ∧
      (m.getMem (regs .x11 + 32#64)).toNat + (m.getMem (regs .x11 + 40#64)).toNat * 16 ≤ (env.next m).toNat ∧
      (m.getMem (regs .x11 + 32#64)).toNat % 8 = 0) := hb1.imp id fun ⟨h1, h3, h4⟩ => ⟨h1, h3, h4⟩
  have n0 : (m.getMem (regs .x11 + 16#64)).toNat * 16 ≤ 0x78000000 := by rcases s0 with h | ⟨-, h, -⟩ <;> omega
  have n1 : (m.getMem (regs .x11 + 40#64)).toNat * 16 ≤ 0x78000000 := by rcases s1 with h | ⟨-, h, -⟩ <;> omega
  have w0 := hV0.1
  have w1 := hV1.1
  unfold InWin at w0 w1
  simp only [Layouts.Vec.byteSize, e24] at w0 w1
  have w8 : inWindow (regs .x11 + 8#64) 8 = true := by rw [inWindow_iff, e8]; omega
  have w32 : inWindow (regs .x11 + 32#64) 8 = true := by rw [inWindow_iff, e32]; omega
  have q0' : (m.getMem (regs .x11 + 8#64) + m.getMem (regs .x11 + 16#64) <<< 4).toNat =
      (m.getMem (regs .x11 + 8#64)).toNat + 16 * (m.getMem (regs .x11 + 16#64)).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have := (m.getMem (regs .x11 + 8#64)).isLt
    rcases s0 with h | ⟨-, h, -⟩
    · rw [h]; omega
    · omega
  have q0 : (m.getMem (regs .x11 + 8#64) + vecLen m (regs .x11) <<< 4).toNat =
      (m.getMem (regs .x11 + 8#64)).toNat + 16 * (vecLen m (regs .x11)).toNat := q0'
  have hn16 : (R .x20).toNat * 16 < 2 ^ 63 := by omega
  have hBn : (R .x20).toNat = 0 ∨ (0x10000000 ≤ (R .x10).toNat ∧ (R .x10).toNat + (R .x20).toNat * 16 ≤
      (env.next M).toNat ∧ (R .x10).toNat % 8 = 0) := by
    rcases hB with h | ⟨⟨h1, h3⟩, h4⟩
    · exact .inl h
    · have := hW.next_ge; exact .inr ⟨by omega, by omega, h4⟩
  have hX : True → _ := fun _ => And.intro hb0' p0
  clear hb0 hb1 hV0 hV1 hown1 hb0' p0
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR18 (And.intro hR19 hsv))))
  rv_introT hR
  obtain ⟨r0, r8, r16⟩ := hdr_reads (M := M) (n := R .x20) (B := R .x10) (top := top) (by omega)
  have hnx := hdr_next (env := env) (M := M) (n := R .x20) (B := R .x10) hlim
  have e80' : (top + 18446744073709551536#64).toNat = top.toNat - 80 := CloneT.toNat_add_neg (k := 80) rfl (by omega)
  have e72' : (top + 18446744073709551544#64).toNat = top.toNat - 72 := CloneT.toNat_add_neg (k := 72) rfl (by omega)
  have e64' : (top + 18446744073709551552#64).toNat = top.toNat - 64 := CloneT.toNat_add_neg (k := 64) rfl (by omega)
  have hFc' : env.Frame top Tactic.F m (hdr M top (R .x20) (R .x10)) :=
    Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot hF (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega)
  rv_symT hp stop [90] with [hL] using [ConcatSliceEW.seW hse [] (xs.map Model.limbs)]
  · show BufT env (hdr M top (R .x20) (R .x10))
      ((hdr M top (R .x20) (R .x10)).getMem (rvCapAt (top + 18446744073709551536#64)))
      ((hdr M top (R .x20) (R .x10)).getMem (rvPtrAt (top + 18446744073709551536#64))) 16
    rw [r0, r8]
    exact hBn.imp_right fun ⟨h1, h3, h4⟩ => ⟨h1, by unfold Env.Live; rw [hnx]; omega, h4⟩
  · show ((hdr M top (R .x20) (R .x10)).getMem (rvCapAt (top + 18446744073709551536#64))).toNat * 16 < 2 ^ 63
    rw [r0]; exact hn16
  · rw [q0']
    rcases s0 with h | ⟨h1, h3, h4⟩
    · exact .inl (by omega)
    · refine .inr ⟨by rw [inWindow_iff]; omega,
        by unfold OffStack; rw [CloneT.toNat_add_neg (k := 80) rfl (by omega)]; omega,
        .inl (by omega), ?_⟩
      exact hB.imp_right fun ⟨⟨h5, _⟩, _⟩ => .inl (by omega)
  · obtain ⟨hb0, p0⟩ := hX trivial
    rw [SpecExtendW.valsS]
    refine vals_vec (EBufW.nil (BitVec.isLt _)) ?_ hpv.1.1 hpv.1.2 hb0 hFc' (by omega) hlim rfl ?_ ?_
    · rw [r16]; rfl
    · exact (vecPtr_eq (m := m) (a := regs .x11)).symm
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      rw [q0', ← hpv.1.2, vecLen_eq]
  · have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := CloneT.toNat_add_neg (k := 80) rfl (by omega)
    rw [rvCapAt_eq] at r0
    rw [rvPtrAt_eq] at r8
    have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := CloneT.toNat_add_neg (k := 72) rfl (by omega)
    have e64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := CloneT.toNat_add_neg (k := 64) rfl (by omega)
    have hFc : env.Frame top Tactic.F m (hdr M top (R .x20) (R .x10)) :=
      Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot hF (by omega) (by omega)) (by omega) (by omega))
        (by omega) (by omega)
    have hbufc : (R .x20).toNat = 0 ∨ ((env.next m).toNat ≤ (R .x10).toNat ∧
        (R .x10).toNat + (R .x20).toNat * 16 ≤ (env.next M).toNat) :=
      hB.imp_right fun ⟨⟨h5, h6⟩, _⟩ => ⟨h5, by omega⟩
    have hmay : ∀ r' : Reg → Word, r' .x10 = top + 18446744073709551536#64 → ∀ b : Word,
        SpecExtendT.OutT r' (hdr M top (R .x20) (R .x10)) b → env.MayWrite top Tactic.F m m1 b := fun r' hr b ho => by
      unfold SpecExtendT.OutT at ho
      rw [hr, vecPtr_eq, vecCap_eq, r0, r8] at ho
      have := hret1_14.1
      rw [hnx] at this
      rcases ho with ho | ho
      · unfold InRange at ho; simp only [Layouts.Vec.byteSize] at ho; exact .inl ⟨by omega, by omega⟩
      · unfold InRange at ho
        rcases hbufc with h6 | h6
        · rw [h6] at ho; omega
        · exact .inr (.inl ⟨by omega, by omega⟩)
    have hF1 : env.Frame top Tactic.F m m1 := hFc.trans hret1_14 (by rw [e80]; omega) (hmay _ rfl)
    have hnotOut : ∀ r' : Reg → Word, r' .x10 = top + 18446744073709551536#64 → ∀ b : Word,
        top.toNat - 56 ≤ b.toNat → b.toNat < top.toNat → ¬ SpecExtendT.OutT r' (hdr M top (R .x20) (R .x10)) b :=
      fun r' hr b h1 h3 ho => by
        unfold SpecExtendT.OutT at ho
        rw [hr, vecPtr_eq, vecCap_eq, r0, r8] at ho
        rcases ho with ho | ho
        · unfold InRange at ho; simp only [Layouts.Vec.byteSize] at ho; omega
        · unfold InRange at ho
          rcases hbufc with h6 | h6
          · rw [h6] at ho; omega
          · omega
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hsl
    have gM : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 56 →
        (hdr M top (R .x20) (R .x10)).getMem (top + c) = M.getMem (top + c) := fun c k hc h0 hk' => by
      have e := CloneT.toNat_add_neg (t := top) hc (by omega)
      have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
      simp only [hdr]
      rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by omega))]
    have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 56 →
        m1.getMem (top + c) = M.getMem (top + c) := fun c k hc h0 hk' => by
      have e := CloneT.toNat_add_neg (t := top) hc (by omega)
      rw [← gM c k hc h0 hk']
      exact keep1_1 _ (by rw [BitVec.le_def, e, e80]; omega) (hnotOut _ rfl _ (by rw [e]; omega) (by rw [e]; omega))
    have hsl1 : Slots m1 top ret regs := ⟨(g _ 8 rfl (by omega) (by omega)).trans t1,
      (g _ 16 rfl (by omega) (by omega)).trans t2, (g _ 24 rfl (by omega) (by omega)).trans t3,
      (g _ 32 rfl (by omega) (by omega)).trans t4, (g _ 40 rfl (by omega) (by omega)).trans t5,
      (g _ 48 rfl (by omega) (by omega)).trans t6, (g _ 56 rfl (by omega) (by omega)).trans t7⟩
    have hV1 : VecT env m1 (top + 18446744073709551536#64) 16 :=
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
    have hlen1 : (vecLen m1 (top + 18446744073709551536#64)).toNat = (m.getMem (regs .x11 + 16#64)).toNat := by
      rw [hret1_22, r16, q0']
      show 0 + _ = _
      omega
    have hcap1 : (vecCap m1 (top + 18446744073709551536#64)).toNat = 0 ∨
        (env.next m).toNat ≤ (vecPtr m1 (top + 18446744073709551536#64)).toNat := by
      rcases hret1_23 with ⟨hc1, hp1⟩ | ⟨h7, -⟩
      · rw [hc1, hp1, vecPtr_eq, vecCap_eq, r0, r8]
        exact hbufc.imp_right And.left
      · exact .inr (by rw [hnx] at h7; omega)
    have hq := hret1_24
    rw [SpecExtendW.valQS] at hq
    unfold SpecExtendW.ValQ at hq
    rw [List.nil_append] at hq
    exact ht2 _ _ ⟨⟨rfl, rfl, rfl, rfl, hV1, hlen1, hcap1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hsl1, hF1, hret1_15,
      hret1_25.trans (by simp only [MachineState.code_setMem]; exact hc)⟩, hq⟩

/-- `ConcatVec.Pre`, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def ExtraS (xs ys : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  ConcatVec.Pre xs ys regs m

theorem extraS {xs ys : List E} {regs : Reg → Word} {m : MachineState} :
    ExtraS xs ys regs m ↔ ConcatVec.Pre xs ys regs m := by
  unfold ExtraS; rfl

set_option rv_sym.heap true in
/-- The steps, over `PreT` and `ExtraS`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needS needH : Nat} (hnA : 80 + needA ≤ need) (hnS : 80 + needS ≤ need)
    (hnH : 80 + needH ≤ need) (hal : AllocSpecT env p L.alloc.idx needA)
    (hse : SpecExtendW.FnT env p L.specExtend.idx needS) (hhe : Aborts env p L.handleError.idx needH)
    (xs ys : List E) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraS xs ys regs m) (PostW env xs ys) SretVecOut
      (Stop := AbortStop) := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [72] with [hL] using [hal', hhe]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
    obtain ⟨hsl0, hF0, hS0, hc0⟩ := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    simp only [saved] at hsl0 hF0 hS0 hc0
    have hpre : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, ⟨hpre_10, hpre_11⟩, hpre_12,
      ⟨hpre_13, ⟨hpre_14, hpre_15, hpre_16, hpre_17⟩, hpre_18⟩,
      ⟨hpre_19, ⟨hpre_20, hpre_21, hpre_22, hpre_23⟩, hpre_24⟩⟩
    have ht := tailW hp hL hnS hse hk hstop hpre_3 hpre_27 hpre_26 hpre_2 hpre
      (extraS.mp hpre_25)
    have hW1 := hpre_27.heapEnd_le
    have hl1 : vecLen m (regs .x11 + 24#64) = m.getMem (regs .x11 + 40#64) := by
      rw [vecLen_eq, BitVec.add_assoc]; rfl
    obtain ⟨hb0, hle0, -⟩ := vecT_buf (env := env) (m := m) (a := regs .x11) (s := 16)
      ⟨hpre_13, ⟨hpre_14, hpre_15, hpre_16, hpre_17⟩, hpre_18⟩
    obtain ⟨hb1, hle1, -⟩ := vecT_buf (env := env) (m := m) (a := regs .x11 + 24#64) (s := 16)
      ⟨hpre_19, ⟨hpre_20, hpre_21, hpre_22, hpre_23⟩, hpre_24⟩
    rw [hl1] at hb1
    have n0 : (m.getMem (regs .x11 + 16#64)).toNat * 16 ≤ 0x78000000 := by
      rcases hb0 with h | ⟨-, h, -⟩
      · show (vecLen m (regs .x11)).toNat * 16 ≤ _; rw [h]; omega
      · unfold Env.Live at h; show (vecLen m (regs .x11)).toNat * 16 ≤ _; omega
    have n1 : (m.getMem (regs .x11 + 40#64)).toNat * 16 ≤ 0x78000000 := by
      rcases hb1 with h | ⟨-, h, -⟩
      · rw [h]; omega
      · unfold Env.Live at h; omega
    have hsum : (m.getMem (regs .x11 + 40#64) + m.getMem (regs .x11 + 16#64)).toNat =
        (m.getMem (regs .x11 + 40#64)).toNat + (m.getMem (regs .x11 + 16#64)).toNat := by
      rw [BitVec.toNat_add]; omega
    have hsh : ((m.getMem (regs .x11 + 40#64) + m.getMem (regs .x11 + 16#64)) <<< 4).toNat =
        16 * ((m.getMem (regs .x11 + 40#64)).toNat + (m.getMem (regs .x11 + 16#64)).toNat) := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hsum]; omega
  · -- no elements: the empty vector
    have h0 : (m.getMem (regs .x11 + 40#64)).toNat + (m.getMem (regs .x11 + 16#64)).toNat = 0 := by
      have := congrArg BitVec.toNat hc; rw [hsh] at this; simp only [BitVec.toNat_ofNat] at this; omega
    exact ht _ _ ⟨rfl, rfl, rfl, rfl, rfl, by simp only [Tactic.rf, BitVec.toNat_ofNat]; omega, .inl rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hsl0, hF0, hS0, hc0⟩
  · rw [hsh]; omega
  · -- the block `alloc` returned
    have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := CloneT.toNat_add_neg (k := 80) rfl (by omega)
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hsl0
    have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 56 →
        m1.getMem (top + c) = (((((((m.setMem (top + 18446744073709551608#64) ret).setMem
          (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
          (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem
          (top + 18446744073709551568#64) (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).getMem
          (top + c) := fun c k hc' h0 hk' => by
      have e := CloneT.toNat_add_neg (t := top) hc' (by omega)
      exact keep1_1 _ (by rw [BitVec.le_def, e, e80]; omega)
    rw [hsh] at hret1_18
    exact ht _ _ ⟨rfl, rfl, rfl, rfl, rfl, by simp only [Tactic.rf]; omega,
      .inr ⟨⟨hret1_16, by simp only [Tactic.rf]; rw [hsum]; omega⟩, hret1_17⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨(g _ 8 rfl (by omega) (by omega)).trans t1, (g _ 16 rfl (by omega) (by omega)).trans t2,
        (g _ 24 rfl (by omega) (by omega)).trans t3, (g _ 32 rfl (by omega) (by omega)).trans t4,
        (g _ 40 rfl (by omega) (by omega)).trans t5, (g _ 48 rfl (by omega) (by omega)).trans t6,
        (g _ 56 rfl (by omega) (by omega)).trans t7⟩,
      hF0.trans hret1_14 (by rw [e80]; omega) (fun b hb => hb.elim), hret1_15, hret1_19.trans hc0⟩

/-- **`concat` concatenates its two vectors** into a fresh vector, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needS needH : Nat} (hnA : 80 + needA ≤ need) (hnS : 80 + needS ≤ need) (hnH : 80 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hse : SpecExtendW.FnT env p L.specExtend.idx needS)
    (hhe : Aborts env p L.handleError.idx needH) : FnT env p i need := fun xs ys =>
  Isa.TContract.mono (total_raw env p i L hp hL hnA hnS hnH hal hse hhe xs ys)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, extraS.mpr hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Runtime.ConcatVecEW

/-- info: 'Rv64mc.Proof.Runtime.ConcatVecEW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.ConcatVecEW.total
