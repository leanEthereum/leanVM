/-
  Rv64mc.Proof.Runtime.ConcatSliceEW

  `<[&[E]] as Concat<E>>::concat` concatenates its slices (`FnT`): from `ConcatSliceET.PreT` and `ConcatSlice.Pre`
  (each slice's elements, aligned and a caller's object unless empty), it ends with `ConcatSliceET.PostT` and
  `ConcatSlice.Post` (a fresh `Vec` of `xss.flatten`), writing at most the result's slot, or the run ends with
  `a0 = 2`; and so its windowed partial contract (`specW`, by `holds_abort_code`).

  `ConcatSliceET`'s first loop, size check and `alloc` are reused as they stand (`loop1`, `at32`); from the header's
  construction on (`at82W`), the second loop carries the header's buffer holding the first `j` slices (`L2W`, `MidW`),
  each `spec_extend` through its functional total contract (`SpecExtendW.FnT`, sealed values `ValsS`, `ValQS`), and
  the return writes the header into the slot (`finW`, over `RingCoefficientsW.post_of`).

  ## Main definitions

  * `PreF`, `PostW`, `FnT`, `specW`, `L2W`, `MidW`, `ExtraS`

  ## Main results

  * `finW`, `backW`, `loop2W`, `at82W`, `total_raw`, `total`, `ofT`
-/

import Rv64mc.Proof.Runtime.ConcatSliceEW.Model
import Rv64mc.Proof.Whir.RingCoefficientsW.Fin
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Runtime.ConcatSliceEW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.ConcatSliceET
open Rv64mc.Gen.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat (Link tmpl)

/-- The precondition: `ConcatSliceET.PreT` and `ConcatSlice.Pre`. -/
def PreF (env : Env) (xss : List (List E)) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ ConcatSlice.Pre env xss regs m

/-- The postcondition: `ConcatSliceET.PostT` and `ConcatSlice.Post`. -/
def PostW (env : Env) (xss : List (List E)) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ ConcatSlice.Post env xss regs m r' m'

/-- **`concat`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xss, HoldsT env p i need (PreF env xss) (PostW env xss) SretVecOut (Stop := AbortStop)

/-- **`concat`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xss, HoldsW env p i need (PreF env xss) (PostW env xss) SretVecOut

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun xss => (h xss).holds_abort_code

theorem p8 (top : Word) : top + 18446744073709551544#64 + 8#64 = top + 18446744073709551552#64 := by
  rw [BitVec.add_assoc]; rfl

theorem p16 (top : Word) : top + 18446744073709551544#64 + 16#64 = top + 18446744073709551560#64 := by
  rw [BitVec.add_assoc]; rfl

set_option rv_sym.heap true in
/-- **The return with values**, from instruction 112: the header copied to `sret`, a fresh `Vec` of the slices'
    elements. -/
theorem finW {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {xss : List (List E)}
    (hk : ∀ r' m', HoldsT.post env (PostW env xss) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (h2 : regs .x2 = top) (hpre : PreT env regs m)
    (hlim : env.stackLimit.toNat + 80 ≤ top.toNat) (h16 : top.toNat % 16 = 0) :
    ∀ R M, (R .x2 = top + 18446744073709551536#64 ∧ R .x8 = regs .x10 ∧ Saved regs R) → Slots M top ret regs →
      env.Frame top Tactic.F m M → env.Static M → M.code = m.code → VecT env M (top + 18446744073709551544#64) 16 →
      (vecLen M (top + 18446744073709551544#64)).toNat = lenSum m (regs .x11) (regs .x12).toNat →
      ((vecLen M (top + 18446744073709551544#64)).toNat = 0 ∨ env.Fresh m M (vecPtr M (top + 18446744073709551544#64))
        ((vecLen M (top + 18446744073709551544#64)).toNat * 16)) →
      ((vecCap M (top + 18446744073709551544#64)).toNat = 0 ∨
        (env.next m).toNat ≤ (vecPtr M (top + 18446744073709551544#64)).toNat) →
      EListAt M (vecPtr M (top + 18446744073709551544#64)) (xss.flatten.map Model.limbs) →
      xss.flatten.length = (vecLen M (top + 18446744073709551544#64)).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 112, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hsl hF hS hcd hV hlen hfr hcap he hl
  have hlay := env.layout
  have := hW.nextAddr_ge
  obtain ⟨hsret, hwin, hal, -⟩ := hpre
  obtain ⟨hPost, hF', hS'⟩ := fin_post (r := fun _ => 0#64) h2 hsret hwin hal hW hF hS hV hlen hfr
  have hown' : env.Owned m top (regs .x10) 24 := by rw [← h2]; exact hsret
  have hb := hV.2.1.2.2.1
  have hc := hV.2.1.2.2.2
  have hn := hV.2.2
  rw [rvCapAt_eq, rvPtrAt_eq, p8] at hb
  rw [rvCapAt_eq] at hc
  rw [vecCap_eq] at hcap hn
  rw [vecLen_eq, p16] at hn hl
  rw [vecPtr_eq, p8] at hcap he
  have hVal := Whir.RingCoefficientsW.post_of hwin hown' (by omega) hb hc hn
    (hcap.imp (fun h => BitVec.eq_of_toNat_eq h) id) hF.2.1 he hl
  have hX : True → _ := fun _ => hVal
  clear hVal he hb hc hn hcap hl
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hsl
  obtain ⟨-, -, -, -, -, -, -⟩ := hR.2.2
  have hwin' := hwin
  unfold InWin at hwin'
  have := hsret.2
  have hW1 := hW.heapEnd_le
  have w0 : inWindow (regs .x10) 8 = true := by rw [inWindow_iff]; omega
  have w8 : inWindow (regs .x10 + 8#64) 8 = true := by rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega
  have w16 : inWindow (regs .x10 + 16#64) 8 = true := by rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega
  rv_introT hR
  rv_symT hp with [_hL]
  exact ⟨⟨rfl, t2, t3, t4, t5, t6, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hF', hS', hPost, hX trivial⟩

/-- The second loop's head with values: `L2`, the header's buffer holding the slices before the cursor. -/
def L2W (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (xss : List (List E)) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L2 env m top ret regs k R M ∧
    EListAt M (vecPtr M (top + 18446744073709551544#64)) (pre xss ((regs .x12).toNat - 1 - k))

/-- After a slice's `spec_extend` with values: `Mid`, the header's buffer holding the slices before the cursor. -/
def MidW (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (xss : List (List E)) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Mid env m top ret regs k R M ∧
    EListAt M (vecPtr M (top + 18446744073709551544#64)) (pre xss ((regs .x12).toNat - k))

set_option rv_sym.heap true in
/-- **After a slice's `spec_extend`, with values**: back to the loop's head, or the return after the last slice. -/
theorem backW {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {xss : List (List E)} (hxl : xss.length = (regs .x12).toNat)
    (hfin : ∀ R M, (R .x2 = top + 18446744073709551536#64 ∧ R .x8 = regs .x10 ∧ Saved regs R) →
      Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      VecT env M (top + 18446744073709551544#64) 16 →
      (vecLen M (top + 18446744073709551544#64)).toNat = lenSum m (regs .x11) (regs .x12).toNat →
      ((vecLen M (top + 18446744073709551544#64)).toNat = 0 ∨ env.Fresh m M
        (vecPtr M (top + 18446744073709551544#64)) ((vecLen M (top + 18446744073709551544#64)).toNat * 16)) →
      ((vecCap M (top + 18446744073709551544#64)).toNat = 0 ∨
        (env.next m).toNat ≤ (vecPtr M (top + 18446744073709551544#64)).toNat) →
      EListAt M (vecPtr M (top + 18446744073709551544#64)) (xss.flatten.map Model.limbs) →
      xss.flatten.length = (vecLen M (top + 18446744073709551544#64)).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 112, ret, top⟩ :: rest, R, M⟩)
    (hls : lenSum m (regs .x11) (regs .x12).toNat = (pre xss (regs .x12).toNat).length) :
    ∀ k, k < (regs .x12).toNat →
      (∀ k' R M, k' < k → L2W env m top ret regs xss k' R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩) →
      ∀ R M, MidW env m top ret regs xss k R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩ := by
  intro k hkn ih R M ⟨hI, he⟩
  obtain ⟨hR2, hR8, hsv, h9, h19, hV, hlen, hcap, hsl, hF, hS, hcd⟩ := hI
  have hX : True → _ := fun _ => he
  clear he
  have hR := And.intro hR2 (And.intro hR8 hsv)
  rv_introT hR
  rv_symT hp stop [90, 112] with [_hL]
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h9, h19]; subst h0; omega))
    clear hc
    have he := hX trivial
    rw [show (regs .x12).toNat - k = (regs .x12).toNat - 1 - (k - 1) by omega] at he
    exact ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by omega,
      by simp only [Tactic.rf]; rw [h9]; omega, h19, hV, by rw [hlen]; congr 1; omega, hcap, hsl, hF, hS, hcd⟩, he⟩
  · have hk0 : k = 0 := by
      have := congrArg BitVec.toNat hc; rw [h9, h19] at this; omega
    clear hc
    subst hk0
    rw [Nat.sub_zero] at hlen
    have he := hX trivial
    rw [Nat.sub_zero, pre_full hxl] at he
    have hfr : (vecLen M (top + 18446744073709551544#64)).toNat = 0 ∨ env.Fresh m M
        (vecPtr M (top + 18446744073709551544#64)) ((vecLen M (top + 18446744073709551544#64)).toNat * 16) := by
      have hl := hV.2.2
      obtain ⟨-, ⟨-, -, hb2, -⟩, -⟩ := id hV
      rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb2
      rcases hb2 with h0 | ⟨-, h5, -⟩
      · exact .inl (by omega)
      · unfold Env.Live at h5
        rcases hcap with h6 | h6
        · exact .inl (by omega)
        · exact .inr ⟨h6, by omega⟩
    refine hfin _ _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ hsl hF hS hcd hV hlen hfr hcap he ?_
    rw [hlen, hls, pre_full hxl, List.length_map]

/-- `spec_extend`'s functional contract, its values sealed for the executor. -/
theorem seW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecExtendW.FnT env p i need)
    (old xs : List (Word × Word)) :
    HoldsT env p i need (fun regs m => SpecExtendT.PreT env regs m ∧ SpecExtendW.ValsS env old xs regs m)
      (fun regs m r' m' => SpecExtendT.PostT env regs m r' m' ∧ SpecExtendW.ValQS old xs regs m r' m')
      SpecExtendT.OutT (Stop := AbortStop) := by
  unfold SpecExtendW.ValsS SpecExtendW.ValQS; exact h old xs

set_option rv_sym.heap true in
/-- **The second loop with values**, from its head: each slice's `spec_extend` appends it, then the return. -/
theorem loop2W {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 80 + needS ≤ need) (hse : SpecExtendW.FnT env p L.specExtend.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {xss : List (List E)}
    (hk : ∀ r' m', HoldsT.post env (PostW env xss) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m) (hpv : ConcatSlice.Pre env xss regs m) :
    ∀ k R M, L2W env m top ret regs xss k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩ := by
  have hxl := hpv.1
  have hls := lenSum_pre hpv.2 (regs .x12).toNat (by omega)
  have hback := backW hp hL hxl (finW hp hL hk hW h2 hpre (by omega) h16) hls
  refine Total.loop (I := rvIsa) (L2W env m top ret regs xss) fun k R M ⟨hI, he⟩ ih => ?_
  obtain ⟨hR2, hR8, hsv, hkn, h11, h19, hV, hlen, hcap, hsl, hF, hS, hc⟩ := hI
  have hlay := env.layout
  obtain ⟨hsret, hwin0, hal0, hn0, hown1, hwin1, hal1, hsrc⟩ := hpre
  have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hnm := hF.1
  have hnM := hF.2.1
  have kM := SpecExtendT.keep_of_frame hF (by omega)
  have hw1 := hwin1
  unfold InWin at hw1
  have ha1 : (regs .x11).toNat + 16 * (regs .x12).toNat ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x11).toNat := by
    rw [← h2]; exact hown1.1
  have hj : (regs .x12).toNat - 1 - k < (regs .x12).toNat := by omega
  have hj' : (regs .x12).toNat - 1 - k < xss.length := by omega
  have e0 : R .x11 = regs .x11 + BitVec.ofNat 64 (16 * ((regs .x12).toNat - 1 - k)) :=
    BitVec.eq_of_toNat_eq (by rw [h11, toNat_add_ofNat (by omega)])
  have e8 : R .x11 + 8#64 = regs .x11 + BitVec.ofNat 64 (16 * ((regs .x12).toNat - 1 - k) + 8) :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), h11, toNat_add_ofNat (by omega)]; omega)
  have hs : SliceT env m (regs .x2) (m.getMem (R .x11)) (m.getMem (R .x11 + 8#64)) := by
    rw [e8, e0]; exact hsrc _ hj
  have es0 : sptr m (regs .x11) ((regs .x12).toNat - 1 - k) = m.getMem (R .x11) := by rw [e0]
  have es8 : slen m (regs .x11) ((regs .x12).toNat - 1 - k) = m.getMem (R .x11 + 8#64) := by rw [e8]
  have hX : True → _ := fun _ => And.intro es0 (And.intro es8 (And.intro he hlen))
  clear e0 e8 es0 es8 he
  have hs'' := hs
  unfold SliceT OffStack at hs''
  rw [h2] at hs''
  have q1 : (m.getMem (R .x11) + m.getMem (R .x11 + 8#64) <<< 4).toNat =
      (m.getMem (R .x11)).toNat + 16 * (m.getMem (R .x11 + 8#64)).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have := (m.getMem (R .x11)).isLt
    rcases hs'' with h | ⟨h, -, -⟩
    · rw [h]; omega
    · rw [inWindow_iff] at h; omega
  clear hs''
  have hle := hV.2.2
  have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 :=
    CloneT.toNat_add_neg (k := 72) rfl (by omega)
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 :=
    CloneT.toNat_add_neg (k := 80) rfl (by omega)
  have hha := SpecExtendT.HdrApart.of_stack hV.2.1 hnM (by rw [e72]; omega)
  have hR := And.intro hR2 (And.intro hR8 hsv)
  rv_introT hR
  rv_symT hp stop [108] with [hL] using [seW hse (pre xss ((regs .x12).toNat - 1 - k))
    (xss[(regs .x12).toNat - 1 - k].map Model.limbs)]
  · exact hle
  · exact hha
  · have hbM := hV.2.1.2.2.1
    rw [rvCapAt_eq, rvPtrAt_eq, p8] at hbM
    rw [vecCap_eq, vecPtr_eq, p8] at hcap
    rw [q1, Nat.add_sub_cancel_left]
    unfold SliceT OffStack at hs
    rw [h2] at hs
    rcases hs with h | ⟨h1, h3, h4⟩
    · exact .inl (by omega)
    · refine .inr ⟨h1, by unfold OffStack; rw [e80]; omega, h4.imp (fun h => by omega) id, ?_⟩
      rcases hbM with h0 | ⟨-, h5, -⟩
      · exact .inl h0
      · unfold Env.Live at h5
        exact hcap.imp_right fun h6 => h4.imp (fun h => by omega) fun h => by omega
  · obtain ⟨es0, es8, he, hlen'⟩ := hX trivial
    rw [SpecExtendW.valsS]
    exact vals_at hpv h2 hF (by omega) hlim hj' he hlen' rfl rfl (by rw [es0]; rfl) (by rw [es8]; exact q1)
  · obtain ⟨hF1, hsl1, hcap1⟩ := after_call hlim hF hsl hV hcap hret1_14 keep1_1 hret1_23 rfl
    have hV1 : VecT env m1 (top + 18446744073709551544#64) 16 :=
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
    have hc1 : m1.code = m.code := hret1_25.trans hc
    have hS1 := hret1_15
    have h22 := hret1_22
    have hq := hret1_24
    clear keep1_1 keep1_2 hret1_14 hret1_16 hret1_17 hret1_18 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23 hret1_24
      hret1_25 hret1_15 hV hcap hha hle hs kM hF hS hc hsl hw1 ha1 hsrc hown1 hwin1 hsret hwin0
    obtain ⟨-, es8, -, hlen⟩ := hX trivial
    rw [SpecExtendW.valQS] at hq
    unfold SpecExtendW.ValQ at hq
    rw [← pre_succ hj', show (regs .x12).toNat - 1 - k + 1 = (regs .x12).toNat - k by omega] at hq
    have hlen1 : (vecLen m1 (top + 18446744073709551544#64)).toNat = lenSum m (regs .x11) ((regs .x12).toNat - k) := by
      have e1 : (regs .x12).toNat - k = (regs .x12).toNat - 1 - k + 1 := by omega
      rw [h22, hlen, q1, e1]
      simp only [lenSum]
      rw [es8]
      omega
    have x16 : (R .x11 + 16#64).toNat = (regs .x11).toNat + 16 * ((regs .x12).toNat - k) := by
      rw [toNat_add_ofNat (by omega), h11]; omega
    exact hback k hkn ih _ _ ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, x16, h19, hV1, hlen1, hcap1, hsl1,
      hF1, hS1, hc1⟩, hq⟩

set_option rv_sym.heap true in
/-- **From instruction 82, with values**: the header built over no elements, then the second loop. -/
theorem at82W {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 80 + needS ≤ need) (hse : SpecExtendW.FnT env p L.specExtend.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {xss : List (List E)}
    (hk : ∀ r' m', HoldsT.post env (PostW env xss) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m) (hpv : ConcatSlice.Pre env xss regs m) :
    ∀ R M, Inv82 env m top ret regs R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 82, ret, top⟩ :: rest, R, M⟩ := by
  have hl2 := loop2W hp hL hnS hse hk hstop hneed hW h16 h2 hpre hpv
  have hlt := lenSum_lt hpre hW.heapEnd_le (regs .x12).toNat le_rfl
  have hW1 := hW.heapEnd_le
  obtain ⟨-, -, -, hn0, -, hwin1, -, -⟩ := hpre
  intro R M hI
  obtain ⟨hR2, hR8, hsv, hR11, hR19, h18, hB, hsl, hF, hS, hc⟩ := hI
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
  have hn : 16 * (regs .x12).toNat ≤ 0xc0000000 := by unfold InWin at hwin1; omega
  have hw1 := hwin1
  unfold InWin at hw1
  obtain ⟨hV, hlen, hcap, hsl1, hF1, hS1⟩ := hdr_ok (ret := ret) (regs := regs) hlim h16 hW hsl hF hS
    (by omega) hB
  have hc1 : (hdr M top (R .x18) (R .x10)).code = m.code := by simp only [hdr, MachineState.code_setMem]; exact hc
  have h19 : (regs .x11 + regs .x12 <<< 4).toNat = (regs .x11).toNat + 16 * (regs .x12).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  clear hB hsl hF hS hw1
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR11 (And.intro hR19 hsv)))
  rv_introT hR
  rv_symT hp stop [90] with [hL]
  have e0 : (regs .x12).toNat - 1 - ((regs .x12).toNat - 1) = 0 := by omega
  refine hl2 ((regs .x12).toNat - 1) _ _ ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by omega, ?_, h19, hV, ?_,
    hcap, hsl1, hF1, hS1, hc1⟩, ?_⟩
  · show (regs .x11).toNat = _
    rw [e0]; rfl
  · rw [hlen, e0]; rfl
  · rw [e0, pre_zero]; exact EBufW.nil (BitVec.isLt _)

/-- `ConcatSlice.Pre`, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def ExtraS (env : Env) (xss : List (List E)) (regs : Reg → Word) (m : MachineState) : Prop :=
  ConcatSlice.Pre env xss regs m

theorem extraS {env : Env} {xss : List (List E)} {regs : Reg → Word} {m : MachineState} :
    ExtraS env xss regs m ↔ ConcatSlice.Pre env xss regs m := by
  unfold ExtraS; rfl

set_option rv_sym.heap true in
/-- The steps, over `PreT` and `ExtraS`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needS needH : Nat} (hnA : 80 + needA ≤ need) (hnS : 80 + needS ≤ need)
    (hnH : 80 + needH ≤ need) (hal : AllocSpecT env p L.alloc.idx needA)
    (hse : SpecExtendW.FnT env p L.specExtend.idx needS) (hhe : Aborts env p L.handleError.idx needH)
    (xss : List (List E)) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraS env xss regs m) (PostW env xss) SretVecOut
      (Stop := AbortStop) := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp with [hL] using [hal', hhe]
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
  have hpre : PreT env regs m :=
    ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10, ⟨hpre_11, hpre_12⟩, hpre_13, hpre_14, hpre_15⟩
  have hpv := extraS.mp hpre_16
  have h82 := at82W hp hL hnS hse hk hstop hpre_3 hpre_18 hpre_17 hpre_2 hpre hpv
  have h32 := at32 hp hL hal' hhe hstop (by omega) (by omega) hpre_18 hpre_17 hpre h82
  obtain ⟨hsl0, hF0, hS0, hc0⟩ := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
  simp only [saved] at hsl0 hF0 hS0 hc0
  have hW1 := hpre_18.heapEnd_le
  have e0 : (regs .x12).toNat - 1 - ((regs .x12).toNat - 1) = 0 := by omega
  refine loop1 hp hL hpre_18 hlim hpre_2 hpre h32 ((regs .x12).toNat - 1) _ _
    ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by omega, ?_, ?_, ?_, hsl0, hF0, hS0, hc0⟩
  · show (regs .x11 + 8#64).toNat = _
    rw [toNat_add_ofNat (by omega), e0]
  · show (regs .x11 + 8#64 + regs .x12 <<< 4).toNat = _
    rw [BitVec.toNat_add, toNat_add_ofNat (by omega), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  · show (0#64).toNat = _
    rw [e0]; rfl

/-- **`concat` concatenates its slices** into a fresh vector, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needS needH : Nat} (hnA : 80 + needA ≤ need) (hnS : 80 + needS ≤ need) (hnH : 80 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hse : SpecExtendW.FnT env p L.specExtend.idx needS)
    (hhe : Aborts env p L.handleError.idx needH) : FnT env p i need := fun xss =>
  Isa.TContract.mono (total_raw env p i L hp hL hnA hnS hnH hal hse hhe xss)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, extraS.mpr hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Runtime.ConcatSliceEW

/-- info: 'Rv64mc.Proof.Runtime.ConcatSliceEW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.ConcatSliceEW.total
