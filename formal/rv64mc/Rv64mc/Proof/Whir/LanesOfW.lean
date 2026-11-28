/-
  Rv64mc.Proof.Whir.LanesOfW

  `verify_whir`'s closure `lanes_of` computes `Model.lanesOfRust` (`FnT`): from `LanesOfT.PreT` and `LanesOf.Pre`
  (the row's words a live slice), it ends with `LanesOfT.PostT` and `LanesOf.Post` (a fresh `Vec<E>` of the lanes),
  writing at most the slot, or the run ends with `a0 = 2`; and so its windowed partial contract (`specW`, by
  `holds_abort_code`). Above level `0` it tail-calls `ext_row` through its functional total contract
  (`ExtRowW.FnT`, the row's slice sealed as `ExtS`); at level `0`, `LanesOfT`'s parts re-run with the words and the
  buffer carried: the copy loop pushes the words from the last as `E`s with high word `0` (`lv_succ`), the words live
  since the entry, the buffer fresh.

  ## Main definitions

  * `lv`, `PreF`, `PostW`, `FnT`, `specW`, `LInvW`, `FinInvW`, `RInvW`, `ExtS`, `ExtQ`, `ExtraS`

  ## Main results

  * `lv_succ`, `lanes_zero`, `fin_okW`, `loopW`, `res_okW`, `total_raw`, `total`, `ofT`
-/

import Rv64mc.Proof.Whir.LanesOfT
import Rv64mc.Proof.Whir.ExtRowW
import Rv64mc.Proof.Whir.RingCoefficientsW.Fin
import Rv64mc.Spec.Whir.LanesOf

namespace Rv64mc.Proof.Whir.LanesOfW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Whir.VecWordT (vecT_stores)
open Rv64mc.Proof.Whir.ExtRowT (SliceW Hdr Keep shl4 hdr_words)
open Rv64mc.Proof.Whir.LanesOfT (PreT PostT LInv FinInv RInv)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0 (Link tmpl)

/-- The first `t` words from the last, each an `E`'s limbs with high word `0`. -/
def lv (ws : List Word) (t : Nat) : List (Word × Word) := (ws.reverse.take t).map fun w => (w, 0#64)

theorem lv_succ {ws : List Word} {t : Nat} (h : t < ws.length) :
    lv ws (t + 1) = lv ws t ++ [(ws[ws.length - 1 - t], 0#64)] := by
  rw [lv, lv, List.take_succ_eq_append_getElem (by simpa using h), List.map_append, List.getElem_reverse]; rfl

theorem length_lv {ws : List Word} {t : Nat} (h : t ≤ ws.length) : (lv ws t).length = t := by
  simp [lv, List.length_take, Nat.min_eq_left h]

/-- Level `0`'s lanes on limbs: every word, from the last, with high word `0`. -/
theorem lanes_zero (ws : List Word) : (Model.lanesOfRust 0 ws).map Model.limbs = lv ws ws.length := by
  simp only [Model.lanesOfRust, ↓reduceIte]
  rw [lv, List.take_of_length_le (by simp), List.map_map]
  refine List.map_congr_left fun w _ => ?_
  simp only [Function.comp_apply, Model.limbs_ofK, BF64.toBitVec_ofBitVec]

/-- The precondition: `LanesOfT.PreT` and `LanesOf.Pre`. -/
def PreF (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ LanesOf.Pre env ws regs m

/-- The postcondition: `LanesOfT.PostT` and `LanesOf.Post`. -/
def PostW (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ LanesOf.Post env ws regs m r' m'

/-- **`lanes_of`' functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsT env p i need (PreF env ws) (PostW env ws) (SretOut Layouts.Vec.byteSize) (Stop := AbortStop)

/-- **`lanes_of`' windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsW env p i need (PreF env ws) (PostW env ws) (SretOut Layouts.Vec.byteSize)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun ws => (h ws).holds_abort_code

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The exit with values: `FinInv`, the buffer holding level `0`'s lanes. -/
def FinInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word) (n : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  FinInv env ret top regs m n R M ∧
    EListAt M (M.getMem (top + 18446744073709551560#64)) ((Model.lanesOfRust 0 ws).map Model.limbs) ∧
    ws.length = n

set_option rv_sym.heap true in
/-- **The exit with values**: the vector's header copied into the slot, the epilogue, the return. -/
theorem fin_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {ws : List Word}
    (hk : ∀ r' m', HoldsT.post env (PostW env ws) (SretOut Layouts.Vec.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 64 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0)
    (hoS : env.Owned m top (regs .x10) 24) (h11 : regs .x11 = 0#64) {n : Nat} :
    ∀ R M, FinInvW env ret top regs m ws n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hinv, he, hel⟩
  obtain ⟨-, -, -, hnl, hn64, -, hF, -, -, -, hb, hcap, hncap, hfr, -⟩ := id hinv
  have hlS := hwS.lt
  have hn' : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  have hlen : (Model.lanesOfRust 0 ws).length = (BitVec.ofNat 64 n).toNat := by
    simp only [Model.lanesOfRust, ↓reduceIte, List.length_map, List.length_reverse]; rw [hn', hel]
  have hpost := RingCoefficientsW.post_of hwS hoS (by have := hW.top_le; omega) hb hcap (by rw [hn']; exact hncap)
    hfr hF.2.1 he hlen
  have hX : True → _ := fun _ => hpost
  clear hpost he
  rv_introT hinv
  have hlc : (BitVec.ofNat 64 n).toNat ≤ (M.getMem (top + 18446744073709551552#64)).toNat := by rw [hn']; exact hncap
  rv_symT hp with [(by omega : env.stackLimit.toNat + 64 ≤ top.toNat)]
  · have o : ∀ k : Nat, k < 24 → SretOut Layouts.Vec.byteSize regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      ⟨by rw [toNat_add_ofNat (by omega)]; omega,
        by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega⟩
    exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF (by simpa using o 0 (by omega))
      (hwS.ne_next (Nat.le_refl _) (by omega))) (o 8 (by omega)) (hwS.ne_next_add (o := 8) (by omega)))
      (o 16 (by omega)) (hwS.ne_next_add (o := 16) (by omega))
  · exact (vecT_stores hwS haS hb hcap hlc).1.2.1.2.2.1
  · exact (vecT_stores hwS haS hb hcap hlc).1.2.1.2.2.2
  · simp only [h11, ↓reduceIte]; rw [hn', hnl]
  · simp only [h11, BitVec.toNat_ofNat, Nat.zero_mod]
    exact hX trivial

/-- The copy loop's head with values: `LInv`, the words `ws` kept, the buffer holding the first `n - k` lanes. -/
def LInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word) (n k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInv env ret top regs m n k R M ∧ ws.length = (regs .x13).toNat ∧ WordsAt M (regs .x12) ws ∧
    EListAt M (M.getMem (top + 18446744073709551560#64)) (lv ws (n - k))

set_option rv_sym.heap true in
/-- **The copy loop with values**: word `k - 1` pushed as an `E` with high word `0`. -/
theorem loopW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 64 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {ws : List Word} {n : Nat}
    (hfin : ∀ R M, FinInvW env ret top regs m ws n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInvW env ret top regs m ws n k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 122, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvW env ret top regs m ws n) fun k R M hIW ih => ?_
  obtain ⟨hI, hwl, hws, he⟩ := hIW
  obtain ⟨-, -, -, h11, h13, h12, hk1, hkn, hnl, hK, hH, wl, ww, wa⟩ := id hI
  have hlay := env.layout
  have hnM := hH.1.2.1
  have hnm := hH.1.1
  have hcap0 : (M.getMem (top + 18446744073709551552#64)).toNat ≠ 0 := by have := hH.2.2.2.2.2.2.1; omega
  obtain ⟨hp0, hpl, hpa⟩ := hH.2.2.2.2.1.resolve_left hcap0
  have hfr := hH.2.2.2.2.2.2.2.1.resolve_left fun e => hcap0 (by rw [e]; rfl)
  unfold Env.Live at hpl wl
  have hncap := hH.2.2.2.2.2.2.1
  have hw := ww.lt
  have hr8 : 8 ≤ (regs .x12).toNat := by unfold InWin at ww; omega
  have e11 : (R .x11 + 18446744073709551608#64).toNat = (R .x11).toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e12 : (R .x12 + 18446744073709551608#64).toNat = (R .x12).toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- the word read and pushed, hidden from the executor's `omega` calls
  have hv : M.getMem (R .x11) = ws[ws.length - 1 - (n - k)]'(by omega) := by
    rw [Runtime.WBufW.get hws (k := ws.length - 1 - (n - k)) (by omega) (by omega)]
  have hlen := length_lv (ws := ws) (t := n - k) (by omega)
  have hC : ∀ v : Word, v = ws[ws.length - 1 - (n - k)]'(by omega) →
      WordsAt ((M.setMem (R .x12 + 18446744073709551608#64) v).setMem (R .x12) 0#64) (regs .x12) ws ∧
        EListAt ((M.setMem (R .x12 + 18446744073709551608#64) v).setMem (R .x12) 0#64)
          (M.getMem (top + 18446744073709551560#64)) (lv ws (n - k + 1)) := by
    intro v hv'
    refine ⟨(hws.keep (Keeps.setMem fun hc => by unfold InRange at hc; rw [e12] at hc; omega)).keep
      (Keeps.setMem fun hc => by unfold InRange at hc; omega), ?_⟩
    rw [lv_succ (by omega), ← hv']
    exact Runtime.EBufW.push he (v, 0#64) (by rw [e12, hlen]; omega) (by rw [hlen]; omega) (by rw [hlen]; omega)
  have hX : True → _ := fun _ => And.intro hC hv
  clear hC hv hws he
  rv_introT hI
  clear hI_28 hI_31
  rv_symT hp stop [122, 134] with [(by omega : env.stackLimit.toNat + 64 ≤ top.toNat)]
  all_goals
    have hP := fun v w => ExtRowT.Hdr.push2 (b := R .x12) (v := v) (w := w) hH (by omega) (by omega) (by omega)
      (by omega)
    obtain ⟨hC, hv⟩ := hX trivial
  -- back to the head
  · have er : (regs .x12 + 18446744073709551608#64).toNat = (regs .x12).toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hk2 : 2 ≤ k := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by rw [e11, er]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, ?_, by rv_closeT, ?_, by omega,
      by omega, hnl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, (hP _ _).1, wl, ww, wa⟩, hwl, (hC _ hv).1, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [e11]; omega
    · rw [(hP _ _).2, toNat_add_ofNat (by omega)]; omega
    · rw [(hP _ _).2, show n - (k - 1) = n - k + 1 by omega]; exact (hC _ hv).2
  -- the last word: the exit
  · have er : (regs .x12 + 18446744073709551608#64).toNat = (regs .x12).toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hk : k = 1 := by
      have := congrArg BitVec.toNat hc; rw [e11, er] at this; omega
    refine hfin _ _ ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, hnl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      (hP _ _).1⟩, ?_, by omega⟩
    · unfold InWin at ww; omega
    · have h2 := (hC _ hv).2
      rw [(hP _ _).2, lanes_zero]
      rw [show n - k + 1 = ws.length by omega] at h2
      exact h2

/-- Before `reserve`'s call with values: `RInv`, the words `ws` live since the entry. -/
def RInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (ws : List Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  RInv env ret top regs m R M ∧ ws.length = (regs .x13).toNat ∧ WordsAt M (regs .x12) ws ∧
    env.Live m (regs .x12) (8 * ws.length)

set_option rv_sym.heap true in
/-- **`reserve(len)` with values**, then the copy loop, or the exit when `row` is empty. -/
theorem res_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 64 + needR ≤ need)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {ws : List Word}
    (hloop : ∀ k R M, LInvW env ret top regs m ws (regs .x13).toNat k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 122, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, FinInvW env ret top regs m ws (regs .x13).toNat R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, RInvW env ret top regs m ws R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hinv, hwl, hws, hlv⟩
  obtain ⟨-, -, -, -, -, -, hK, hH, hS, h59⟩ := id hinv
  have hV := hH.vecT (by omega) hW.top_le hal
  have hX : True → _ := fun _ => And.intro hws hlv
  clear hws hlv
  rv_introT hinv
  rv_symT hp stop [122, 134] with [hL, (by omega : env.stackLimit.toNat + 64 ≤ top.toNat)] using [hres]
  all_goals
    have hlay := env.layout
    have hsp : (top + 18446744073709551552#64).toNat = top.toNat - 64 := by tn
    have hH1 := hH.reserve (by rw [hsp]; omega) (by rw [hsp]; omega)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hret1_14 hret1_25 hret1_15
      ⟨hret1_16, hret1_17, hret1_18⟩
    have hz : m1.getMem (top + 18446744073709551568#64) = 0#64 := hH1.2.2.2.2.2.2.2.2
    obtain ⟨hws, hlv⟩ := hX trivial
    have hnM := hH.1.2.1
    have hnm := hH.1.1
    unfold Env.Live at hlv
    have hws1 : WordsAt m1 (regs .x12) ws := Runtime.WBufW.frame hws hret1_14 hnM (by rw [hsp]; omega)
      ⟨.inl (by omega), hws.1⟩ fun b hb hg => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr_words top).1,
          (hdr_words top).2.1] at hg
        unfold InRange at hb
        rcases hg with rfl | rfl
        · omega
        · rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hb; omega
  -- `row` empty: the exit
  · have hn0 : (regs .x13).toNat = 0 := by rw [hc]; rfl
    refine hfin _ _ ⟨⟨by rv_closeT, by rv_closeT, ?_, rfl, h59, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hH1⟩, ?_,
      by omega⟩
    · simp only [Tactic.rf, hz, hc]; rfl
    · rw [List.eq_nil_of_length_eq_zero (by omega : ws.length = 0)]
      exact Runtime.EBufW.nil (BitVec.isLt _)
  -- the copy loop
  · have hn0 : (regs .x13).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    obtain ⟨wl, ww, wa⟩ := hS.resolve_left hn0
    have hw := ww.lt
    have hw2 : (regs .x12).toNat + 8 * (regs .x13).toNat ≤ 0xc0000000 := by
      unfold InWin at ww; rcases ww with h | h <;> omega
    have s3 : (regs .x13 <<< 3).toNat = 8 * (regs .x13).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have s8 : (regs .x13 <<< 3 + 18446744073709551608#64).toNat = 8 * (regs .x13).toNat - 8 := by
      rw [BitVec.toNat_add, s3, BitVec.toNat_ofNat]; omega
    refine hloop _ _ _ ⟨⟨by rv_closeT, by rv_closeT, ?_, ?_, rfl, ?_, by omega, Nat.le_refl _, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hH1, wl, ww, wa⟩, hwl, hws1, ?_⟩
    on_goal 4 => rw [Nat.sub_self]; exact Runtime.EBufW.nil (BitVec.isLt _)
    all_goals simp only [Tactic.rf, hz]
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ushiftRight, s8, Nat.shiftRight_eq_div_pow]
      simp only [BitVec.toNat_ofNat]
      omega
    · rw [BitVec.toNat_add, s8]; omega
    · have hcap1 := hH1.2.2.2.2.2.2.1
      obtain ⟨-, hql, -⟩ := hH1.2.2.2.2.1.resolve_left (by omega)
      have hnx1 := hH1.1.2.1
      unfold Env.Live at hql
      rw [show (0#64 : Word) <<< 4 = 0#64 from rfl, BitVec.zero_add, toNat_add_ofNat (by omega)]

/-- `ext_row`'s slice, sealed for the executor. -/
@[irreducible] def ExtS (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  ExtRow.Pre env ws regs m

/-- `ext_row`'s value, sealed for the executor. -/
@[irreducible] def ExtQ (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ExtRow.Post env ws regs m r' m'

theorem extW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : ExtRowW.FnT env p i need) (ws : List Word) :
    HoldsT env p i need (fun regs m => ExtRowT.PreT env regs m ∧ ExtS env ws regs m)
      (fun regs m r' m' => ExtRowT.PostT env regs m r' m' ∧ ExtQ env ws regs m r' m') (SretOut Layouts.Vec.byteSize)
      (Stop := AbortStop) := by
  unfold ExtS ExtQ; exact h ws

/-- `LanesOf.Pre`, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def ExtraS (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  LanesOf.Pre env ws regs m

theorem extraS {env : Env} {ws : List Word} {regs : Reg → Word} {m : MachineState} :
    ExtraS env ws regs m ↔ LanesOf.Pre env ws regs m := by
  unfold ExtraS; rfl

set_option rv_sym.heap true in
/-- The steps, over `PreT` and `ExtraS`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE needR needA needH : Nat} (hnE : needE ≤ need) (hnR : 64 + needR ≤ need)
    (hnA : 64 + needA ≤ need) (hnH : 64 + needH ≤ need) (hext : ExtRowW.FnT env p L.extRow.idx needE)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) (ws : List Word) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraS env ws regs m) (PostW env ws)
      (SretOut Layouts.Vec.byteSize) (Stop := AbortStop) := by
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 64 ≤ top.toNat)]
  obtain ⟨hown, ⟨hl, hws⟩, hlv⟩ := extraS.mp hpre_11
  have hwl : ws.length = (regs .x13).toNat := by rw [hl, BitVec.toNat_ofNat]; have := hws.1; omega
  simp only [Layouts.K.byteSize] at hlv
  have hX : True → _ := fun _ => And.intro hws (And.intro hlv (And.intro hown hl))
  clear hws hlv hl hown hpre_11
  have hres_ok := fun (h11 : regs .x11 = 0#64) =>
    have hfin := fin_okW env p i L hp hk hpre_3 (by omega) hpre_12 hpre_13 hpre_6 hpre_7 (hpre_2 ▸ ⟨hpre_8, hpre_9⟩)
      h11 (n := (regs .x13).toNat) (ws := ws)
    res_okW env p i L hp hL hnR hres hstop hpre_3 hpre_12 hpre_13
      (loopW env p i L hp hpre_3 (by omega) hpre_12 hpre_13 hfin) hfin
  rv_symT hp stop [92] with [hL, (by omega : env.stackLimit.toNat + 64 ≤ top.toNat)] using [extW hext ws, hac, hhe]
  all_goals try
    have h59 : (regs .x13).toNat < 2 ^ 59 := by
      have := congrArg BitVec.toNat hc_2
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
  all_goals
    obtain ⟨hws, hlv, hown, hl⟩ := hX trivial
    have hb : (regs .x12).toNat + 8 * ws.length ≤ env.heapEnd.toNat := by unfold Env.Live at hlv; omega
  -- `row` empty: the header `(0, 8, 0)`
  · refine hres_ok hc_1 _ _ ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpre_10, h59⟩, hwl, ?_, hlv⟩
    all_goals rv_closeT
    exact .inl rfl
  · rw [shl4 (by omega)]; omega
  -- the header `(len, ptr, 0)`, `ptr` from `alloc`
  · refine hres_ok hc_1 _ _ ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpre_10, h59⟩, hwl, ?_, hlv⟩
    all_goals rv_closeT
    all_goals first
      | exact .inr hret1_16
      | (refine .inr ⟨by have := hpre_13.next_ge; omega, ?_, hret1_17⟩
         unfold Env.Live
         repeat (rw [Env.next_setMem_stack]; rotate_left; tn)
         rw [shl4 (by omega)] at hret1_18; omega)
  -- `ext_row`'s slice
  · unfold ExtS
    refine ⟨?_, ⟨hl, ?_⟩, ?_⟩
    · simp (disch := tn) only [Env.Owned, Env.next_setMem_stack]
      have := hown; unfold Env.Owned at this; rw [hpre_2] at this; exact this
    · repeat refine ExtRowW.ws_stk ?_ hb (by tn)
      exact hws
    · simp (disch := tn) only [Env.Live, Env.next_setMem_stack, Tactic.rf]
      unfold Env.Live at hlv; simpa [Layouts.K.byteSize] using hlv
  -- `ext_row`'s result
  · have := hret4_21
    simp only [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap, BitVec.add_zero] at this
    exact this
  · simp only [hc, ↓reduceIte]; exact hret4_22
  · simpa only [vecCap, vecPtr, Layouts.Vec.cap, Layouts.Vec.ptr, BitVec.add_zero] using hret4_23
  · have hq := hret4_24
    unfold ExtQ ExtRow.Post at hq
    obtain ⟨ptr, cap, hv, hfr⟩ := hq
    have hlev : (regs .x11).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    refine ⟨ptr, cap, ?_, ?_⟩
    · simp only [Model.lanesOfRust, hlev, ↓reduceIte]; exact hv
    · simp (disch := tn) only [Env.Fresh, Env.next_setMem_stack] at hfr
      exact hfr

/-- **`lanes_of` computes `Model.lanesOfRust`** into a fresh vector, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE needR needA needH : Nat} (hnE : needE ≤ need) (hnR : 64 + needR ≤ need) (hnA : 64 + needA ≤ need)
    (hnH : 64 + needH ≤ need) (hext : ExtRowW.FnT env p L.extRow.idx needE)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) : FnT env p i need := fun ws =>
  Isa.TContract.mono (total_raw env p i L hp hL hnE hnR hnA hnH hext hres hal hhe ws)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, extraS.mpr hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.LanesOfW

/-- info: 'Rv64mc.Proof.Whir.LanesOfW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.LanesOfW.total
