/-
  Rv64mc.Proof.Whir.SubspaceRootsB.Parts

  `subspace_roots`' parts with no abort: `SubspaceRootsT`'s, with `memmove`, the field leaves and `grow_one` through
  their contracts with their heap use, each part carrying `NEXT`'s bound past the entry's in `roots`' length `l`
  (`NxR`: `A + 100 l^2`; `NxP`: `A + 100 (l + 1)^2` once `roots` has room for its next element). `grow_one` is called
  only on a full `roots`, so its budget is `24 l + 79`, below the bound's growth; `roots` ends with `log_n + 1`
  elements, so the whole stays below `srTotal A`.

  ## Main definitions

  * `rlen`, `NxR`, `NxP`, `srTotal`, `GrowB`, `MoveB`, `ZeroB`

  ## Main results

  * `fit_grow`, `nx_grow`, `pushB`, `remB`, `innerB`, `outerB`, `fillB`
-/

import Rv64mc.Proof.Whir.SubspaceRootsT
import Rv64mc.Proof.Runtime.GrowOneB
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Whir.SubspaceRootsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.GrowOneB (GrowOnePreB GrowOnePostB growOneBudget)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Whir.VecWordT (vecT_stores shl3 ovf)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.SubspaceRootsT
open Rv64mc.Gen.Verifier.Whir.SubspaceRoots (Link tmpl)

/-- `roots`' length, at `top - 136`. -/
def rlen (top : Word) (M : MachineState) : Nat := (M.getMem (top + 18446744073709551480#64)).toNat

/-- `NEXT` at most `A + 100 l^2` past the entry's, `l` `roots`' length. -/
def NxR (env : Env) (m : MachineState) (top : Word) (A : Nat) (M : MachineState) : Prop :=
  (env.next M).toNat ≤ (env.next m).toNat + A + 100 * (rlen top M * rlen top M)

/-- `NEXT` at most `A + 100 (l + 1)^2` past the entry's, once `roots` has room. -/
def NxP (env : Env) (m : MachineState) (top : Word) (A : Nat) (M : MachineState) : Prop :=
  (env.next M).toNat ≤ (env.next m).toNat + A + 100 * ((rlen top M + 1) * (rlen top M + 1))

/-- The whole: `A` and `roots`' `log_n + 1` elements. -/
def srTotal (A : Nat) (regs : Reg → Word) : Nat := A + 100 * (((regs .x11).toNat + 1) * ((regs .x11).toNat + 1))

/-- `RawVec<K>::grow_one` with no abort, and its heap use. -/
def GrowB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (GrowOnePreB env 8 8)
    (fun regs m r' m' => GrowOnePostB env 8 regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + growOneBudget 8 regs m) GrowOut

/-- `memmove` with its heap use (`NEXT` kept), the destination `Placed`. -/
def MoveB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need
    (fun regs m => CopyPreT true env regs m ∧ ((regs .x12).toNat = 0 ∨ Placed env m (regs .x10) (regs .x12).toNat))
    (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut

/-- A field leaf with its heap use (`NEXT` kept). -/
def ZeroB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat)
    (Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop) : Prop :=
  HoldsT env p i need (fun _ _ => True) (fun regs m r' m' => Post regs m r' m' ∧ (env.next m').toNat ≤
    (env.next m).toNat + 0)

theorem sq_succ (l : Nat) : (l + 1) * (l + 1) = l * l + 2 * l + 1 := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega

/-- `grow_one` of `roots` at length `l ≤ log_n` fits. -/
theorem fit_grow {N N0 H A l n : Nat} (hl : l ≤ n) (hN : N ≤ N0 + A + 100 * (l * l))
    (hf : N0 + (A + 100 * ((n + 1) * (n + 1))) ≤ H) : N + ((3 * l + 9) * 8 + 7) ≤ H := by
  have e := sq_succ l
  have hm : (l + 1) * (l + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- After `grow_one` of `roots` at length `l`. -/
theorem nx_grow {N N0 N' A l : Nat} (hN : N ≤ N0 + A + 100 * (l * l)) (h' : N' ≤ N + ((3 * l + 9) * 8 + 7)) :
    N' ≤ N0 + A + 100 * ((l + 1) * (l + 1)) := by
  have e := sq_succ l
  omega

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A length of at least `1` that a branch says is `0`. -/
local macro "zlen" h:ident : tactic =>
  `(tactic| (have h0 := congrArg BitVec.toNat $h; rw [BitVec.toNat_ofNat] at h0; omega))

set_option rv_sym.heap true in
/-- **The push with no abort** (instruction 84): `push`, `NxP` becoming `NxR` with `roots` one longer. -/
theorem pushB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 192 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {lp : Word} {k : Nat}
    (hfin : ∀ R M, FinInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 278, ret, top⟩ :: rest, R, M⟩)
    {A : Nat}
    (hloop : ∀ R M, 2 ≤ k → OInv env ret top regs m lp (k - 1) R M → NxR env m top A M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PInv env ret top regs m lp k R M → NxP env m top A M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 168, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hN
  unfold NxP at hN
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, h26, h27, h8, hlk, hk1, hlt, h448, h432, h424, hn63, hLay, hM, hB⟩ := id hI
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := id hB
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  have hA : (M.getMem (top + 18446744073709551472#64) + R .x8).toNat =
      (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551480#64)).toNat := by
    rw [BitVec.toNat_add, h8]; omega
  have hw : (M.getMem (top + 18446744073709551480#64) + 1#64).toNat =
      (M.getMem (top + 18446744073709551480#64)).toNat + 1 := toNat_add_ofNat (by omega)
  rv_introT hI
  rv_symT hp stop [184, 278] with [hlim]
  all_goals
    obtain ⟨hM2, hB2, hnx, rdh⟩ := push_ok (v := R .x9) hlim hM hB hlt hA hw
  · refine hfin _ _ ⟨rfl, ?_, ?_, hM2, hB2⟩
    · rw [MachineState.getMem_setMem_ne (ne_off (by decide)), rdh 18446744073709551424#64 (by tn)]
      exact h424
    · have h48 := congrArg BitVec.toNat hc
      rw [MachineState.getMem_setMem_eq, hw]; omega
  · have hk2 : 2 ≤ k := by
      refine Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq ?_)
      omega
    refine hloop _ _ hk2 ⟨rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, hn63,
      hLay.mono (by rw [hnx]), hM2, hB2⟩ ?_
    all_goals try simp only [Tactic.rf]
    · rw [MachineState.getMem_setMem_ne (ne_off (by decide)), rdh 18446744073709551472#64 (by tn)]
    · rw [MachineState.getMem_setMem_eq]
    · rw [BitVec.toNat_add, h26, BitVec.toNat_ofNat]; omega
    · rw [BitVec.toNat_add, h27, BitVec.toNat_ofNat]; omega
    · omega
    · rw [MachineState.getMem_setMem_eq, hw]; omega
    · rw [MachineState.getMem_setMem_ne (ne_off (by decide)), rdh 18446744073709551432#64 (by tn)]
      exact h432
    · rw [MachineState.getMem_setMem_ne (ne_off (by decide)), rdh 18446744073709551424#64 (by tn)]
      exact h424
    · unfold NxR rlen; rw [hnx, MachineState.getMem_setMem_eq, hw]; exact hN

set_option rv_sym.heap true in
/-- **A pass's end with no abort** (instruction 120): `rem`, `grow_one` under `Fits` when `roots` is full. -/
theorem remB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needG : Nat} (hnM : 192 + needM ≤ need) (hnG : 192 + needG ≤ need)
    (hmm : MoveB env p L.memmove.idx needM) (hgo : GrowB env p L.growOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {lp : Word} {k A : Nat} (hfit : (env.next m).toNat + srTotal A regs ≤ env.heapEnd.toNat)
    (hpush : ∀ R M, PInv env ret top regs m lp k R M → NxP env m top A M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 168, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, RInv env ret top regs m lp k R M → NxR env m top A M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 240, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hN
  unfold NxR rlen at hN
  have hlay := env.layout
  obtain ⟨-, -, -, -, h26, h27, h8, hlk, hk1, h456, h448, h440, h432, h424, hn63, hLay, hM, hB⟩ := id hI
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := id hB
  obtain ⟨hl1, hl2, hl3, hl4⟩ := id hLay
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  have hhe := hW.heapEnd_le
  have hn8 : (M.getMem (top + 18446744073709551440#64) + 18446744073709551608#64).toNat = 8 * k - 8 := by
    rw [BitVec.toNat_add, h440, BitVec.toNat_ofNat]; omega
  have e8 : (lp + 8#64).toNat = lp.toNat + 8 := toNat_add_ofNat (by omega)
  rv_introT hI
  rv_symT hp stop [168] with [hL, hlim] using [hmm, hgo]
  -- `memmove`'s precondition: the layer's words after the first, down one word
  · intro h; exact absurd h (by decide)
  · rw [hn8, h432]
    refine .inr ⟨.inl ⟨hl2, by omega⟩, .inl (by omega), ?_, .inl (by rw [e8]; omega)⟩
    rw [inWindow_iff, e8]; exact .inl ⟨by omega, by omega⟩
  all_goals
    obtain ⟨hM1, hB1, hL1, rd1⟩ := mv_ok (n := (regs .x11).toNat) hlim hM hB hLay hret1_14 (fun a ha => by
      simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
      rw [toNat_alignToDword, hn8] at ha
      omega) keep1_1 hret1_20 hret1_15
    have r480 : m1.getMem (top + 18446744073709551480#64) = M.getMem (top + 18446744073709551480#64) :=
      rd1 _ (by tn)
    have r464 : m1.getMem (top + 18446744073709551464#64) = M.getMem (top + 18446744073709551464#64) :=
      rd1 _ (by tn)
    have hfit' : (env.next m).toNat + srTotal A regs ≤ env.heapEnd.toNat := hfit
    unfold srTotal at hfit'
    have hsq := Nat.le_mul_self ((regs .x11).toNat + 1)
    have hhe' := hW.heapEnd_le
  -- room
  · have r : ∀ c : Word, ∀ q, c.toNat + q = 2 ^ 64 → q ≤ 192 → m1.getMem (top + c) = M.getMem (top + c) :=
      fun c q hc' hq => rd1 c (by rw [BitVec.toNat_add]; omega)
    refine hpush _ _ ⟨rfl, rfl, ?_, rfl, ?_, h26, h27, ?_, ?_, hk1, ?_, ?_, ?_, ?_, hn63, hL1, hM1, hB1⟩ ?_
    all_goals try simp only [Tactic.rf]
    · rw [r 18446744073709551472#64 144 rfl (by omega)]; exact h456
    · rw [r 18446744073709551480#64 136 rfl (by omega)]
    · rw [r 18446744073709551480#64 136 rfl (by omega)]; exact h8
    · rw [r 18446744073709551480#64 136 rfl (by omega)]; exact hlk
    · rw [r 18446744073709551480#64 136 rfl (by omega), r 18446744073709551464#64 152 rfl (by omega)]
      exact Nat.lt_of_le_of_ne hb2 fun h => hc (BitVec.eq_of_toNat_eq h)
    · rw [r 18446744073709551448#64 168 rfl (by omega)]; exact h448
    · rw [r 18446744073709551432#64 184 rfl (by omega)]; exact h432
    · rw [r 18446744073709551424#64 192 rfl (by omega)]; exact h424
    · unfold NxP rlen
      rw [r480]
      have := sq_succ (M.getMem (top + 18446744073709551480#64)).toNat
      omega
  -- full: `grow_one`'s precondition
  all_goals try simp only [(hdr top).1, (hdr top).2]
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hB1
    exact .inr (by unfold Env.Live; omega)
  · exact hB1.2.2.1
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hB1
    exact .inr ⟨c5, by unfold Env.Live; omega, c7⟩
  · exact hB1.2.2.1
  · rw [r464, ← hc]; omega
  · unfold growOneBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr top).1]
    rw [r464, ← hc]
    exact fit_grow (n := (regs .x11).toNat) (by omega) (by omega) hfit'
  -- grown
  · obtain ⟨hM2, hB2, hlt2, hn12, rd2⟩ := grow_ok hlim hM1 hB1 rfl hret2_14 keep2_1 hret2_25 hret2_15 hret2_16
      hret2_17 hret2_21 hret2_22
    have r : ∀ c : Word, ∀ q, c.toNat + q = 2 ^ 64 → q ≤ 192 → q ≠ 152 → q ≠ 144 →
        m2.getMem (top + c) = M.getMem (top + c) := fun c q hc' hq h1 h2 => by
      have e : (top + c).toNat = top.toNat - q := by rw [BitVec.toNat_add]; omega
      rw [rd2 c (by omega) (by omega) (by omega), rd1 c (by omega)]
    simp only [growOneBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, (hdr top).1] at hret2_24
    rw [r464, ← hc] at hret2_24
    refine hpush _ _ ⟨rfl, rfl, rfl, rfl, ?_, h26, h27, ?_, ?_, hk1, hlt2, ?_, ?_, ?_, hn63, hL1.mono hn12, hM2,
      hB2⟩ ?_
    all_goals try simp only [Tactic.rf]
    · rw [r 18446744073709551480#64 136 rfl (by omega) (by omega) (by omega)]
    · rw [r 18446744073709551480#64 136 rfl (by omega) (by omega) (by omega)]; exact h8
    · rw [r 18446744073709551480#64 136 rfl (by omega) (by omega) (by omega)]; exact hlk
    · rw [r 18446744073709551448#64 168 rfl (by omega) (by omega) (by omega)]; exact h448
    · rw [r 18446744073709551432#64 184 rfl (by omega) (by omega) (by omega)]; exact h432
    · rw [r 18446744073709551424#64 192 rfl (by omega) (by omega) (by omega)]; exact h424
    · unfold NxP rlen
      rw [r 18446744073709551480#64 136 rfl (by omega) (by omega) (by omega)]
      exact nx_grow (Nat.le_trans hret1_19 (by omega)) hret2_24

set_option rv_sym.heap true in
/-- **The layer's loop with no abort**, from its head: `inner`, the field leaves keeping `NEXT`. -/
theorem innerB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needS needR : Nat} (hnB : 192 + needB ≤ need) (hnS : 192 + needS ≤ need)
    (hnR : 192 + needR ≤ need) (hbm : ZeroB env p L.baseMul.idx needB Spec.Field.BaseMul.Post)
    (hsp : ZeroB env p L.spread.idx needS Spec.Field.Spread.Post)
    (hrd : ZeroB env p L.reduce.idx needR Spec.Field.Reduce.Post)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {lp : Word} {k A : Nat}
    (hrem : ∀ R M, RInv env ret top regs m lp k R M → NxR env m top A M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 240, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, IInv env ret top regs m lp k j R M ∧ NxR env m top A M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 208, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun j R M => IInv env ret top regs m lp k j R M ∧ NxR env m top A M)
    fun j R M hI ih => ?_
  obtain ⟨hI, hN⟩ := hI
  unfold NxR rlen at hN
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, h26, h27, h8, hlk, hk1, h456, h448, h440, h432, h424, hn63, hLay, hM, hB⟩, h9, h19, hj1,
    hjk⟩ := id hI
  obtain ⟨hl1, hl2, hl3, hl4⟩ := id hLay
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  rv_introT hI
  rv_symT hp stop [208, 240] with [hL, hlim] using [hbm, hsp, hrd]
  all_goals
    obtain ⟨hM1, hB1, hL1, rd1⟩ := call_ok hlim hM hB hLay hret1_14 keep1_1 hret1_19 hret1_15
    obtain ⟨hM2, hB2, hL2, rd2⟩ := call_ok hlim hM1 hB1 hL1 hret2_14 keep2_1 hret2_18 hret2_15
    obtain ⟨hM3, hB3, hL3, rd3⟩ := call_ok hlim hM2 hB2 hL2 hret3_14 keep3_1 hret3_18 hret3_15
    have hkn : k ≤ (regs .x11).toNat := by have := hB.1; omega
    have hL3' := hL3.2.2.1
    have hM4 := fun v => hM3.fresh (a := R .x9) (v := v) hlim (by omega) (by omega)
    have rd4 : ∀ v, ∀ c : Word, ∀ q, c.toNat + q = 2 ^ 64 → q ≤ 192 →
        (m3.setMem (R .x9) v).getMem (top + c) = M.getMem (top + c) := fun v c q hc' hq => by
      have e : (top + c).toNat = top.toNat - q := by rw [BitVec.toNat_add]; omega
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := hM3.1.2.1; omega)), rd3 c (by omega),
        rd2 c (by omega), rd1 c (by omega)]
    have hB4 := fun v => hB3.keep (X := m3.setMem (R .x9) v) (by rw [(hM4 v).2]) (by omega) fun a h1 h2 =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := hM3.1.2.1; omega))
    have hL4 := fun v => hL3.mono (X := m3.setMem (R .x9) v) (by rw [(hM4 v).2])
    have hN4 : ∀ v, NxR env m top A (m3.setMem (R .x9) v) := fun v => by
      unfold NxR rlen
      rw [(hM4 v).2, rd4 v 18446744073709551480#64 136 rfl (by omega)]
      omega
  -- back to the head
  · have hj2 : 2 ≤ j := by
      refine Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [toNat_add_ofNat (by omega)]; omega
    refine ih (j - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, ?_, h26, h27, ?_, ?_, hk1, ?_, ?_, ?_, ?_, ?_, hn63, hL4 _,
      (hM4 _).1, hB4 _⟩, ?_, h19, by omega, by omega⟩, hN4 _⟩
    all_goals try simp only [Tactic.rf]
    · rw [rd4 _ 18446744073709551480#64 136 rfl (by omega)]
    · rw [rd4 _ 18446744073709551480#64 136 rfl (by omega)]; exact h8
    · rw [rd4 _ 18446744073709551480#64 136 rfl (by omega)]; exact hlk
    · rw [rd4 _ 18446744073709551456#64 160 rfl (by omega), rd4 _ 18446744073709551472#64 144 rfl (by omega)]
      exact h456
    · rw [rd4 _ 18446744073709551448#64 168 rfl (by omega)]; exact h448
    · rw [rd4 _ 18446744073709551440#64 176 rfl (by omega)]; exact h440
    · rw [rd4 _ 18446744073709551432#64 184 rfl (by omega)]; exact h432
    · rw [rd4 _ 18446744073709551424#64 192 rfl (by omega)]; exact h424
    · rw [toNat_add_ofNat (by omega)]; omega
  -- the layer's last word: on to `rem`
  · refine hrem _ _ ⟨rfl, rfl, rfl, ?_, h26, h27, ?_, ?_, hk1, ?_, ?_, ?_, ?_, ?_, hn63, hL4 _, (hM4 _).1, hB4 _⟩
      (hN4 _)
    all_goals try simp only [Tactic.rf]
    · rw [rd4 _ 18446744073709551480#64 136 rfl (by omega)]
    · rw [rd4 _ 18446744073709551480#64 136 rfl (by omega)]; exact h8
    · rw [rd4 _ 18446744073709551480#64 136 rfl (by omega)]; exact hlk
    · rw [rd4 _ 18446744073709551456#64 160 rfl (by omega), rd4 _ 18446744073709551472#64 144 rfl (by omega)]
      exact h456
    · rw [rd4 _ 18446744073709551448#64 168 rfl (by omega)]; exact h448
    · rw [rd4 _ 18446744073709551440#64 176 rfl (by omega)]; exact h440
    · rw [rd4 _ 18446744073709551432#64 184 rfl (by omega)]; exact h432
    · rw [rd4 _ 18446744073709551424#64 192 rfl (by omega)]; exact h424

set_option rv_sym.heap true in
/-- **The passes with no abort**, from their head: `outer`, `NxR` carried. -/
theorem outerB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 192 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {lp : Word} {A : Nat}
    (hin : ∀ k, (∀ R M, 2 ≤ k → OInv env ret top regs m lp (k - 1) R M → NxR env m top A M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩) →
      ∀ j R M, IInv env ret top regs m lp k j R M ∧ NxR env m top A M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 208, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, OInv env ret top regs m lp k R M ∧ NxR env m top A M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => OInv env ret top regs m lp k R M ∧ NxR env m top A M)
    fun k R M hI ih => ?_
  obtain ⟨hI, hN⟩ := hI
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, h26, h27, h12, hlk, hk1, h432, h424, hn63, hLay, hM, hB⟩ := id hI
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := id hB
  obtain ⟨hl1, hl2, hl3, hl4⟩ := id hLay
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  have hs3 : (M.getMem (top + 18446744073709551480#64) <<< 3).toNat =
      8 * (M.getMem (top + 18446744073709551480#64)).toNat := shl3 (by omega)
  have hA : (M.getMem (top + 18446744073709551472#64) + M.getMem (top + 18446744073709551480#64) <<< 3 +
      18446744073709551608#64).toNat = (M.getMem (top + 18446744073709551472#64)).toNat +
        8 * (M.getMem (top + 18446744073709551480#64)).toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hs3, BitVec.toNat_ofNat]; omega
  rv_introT hI
  rv_symT hp stop [208, 326] with [hlim]
  -- `remove(0)` of an empty layer: never
  · exfalso; zlen hc
  · obtain ⟨hM1, hB1, hn1, rd⟩ := slots3 (v1 := M.getMem (top + 18446744073709551472#64)) (v2 := R .x12 + 1#64)
      (v3 := R .x26 <<< 3) hlim hM hB
    have hkn : k ≤ (regs .x11).toNat := by omega
    refine hin k (fun R' M' h2 h' hn' => ih (k - 1) R' M' (by omega) ⟨h', hn'⟩) k _ _ ⟨⟨⟨rfl, rfl, rfl, ?_, h26, h27,
      ?_, ?_, hk1, ?_, ?_, ?_, ?_, ?_, hn63, hLay.mono (by rw [hn1]), hM1, hB1⟩, ?_, ?_, hk1, Nat.le_refl _⟩, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [rd _ (by decide) (by decide) (by decide)]
    · rw [rd _ (by decide) (by decide) (by decide)]; exact hs3
    · rw [rd _ (by decide) (by decide) (by decide)]; exact hlk
    · rw [rd 18446744073709551472#64 (by decide) (by decide) (by decide),
        MachineState.getMem_setMem_ne (ne_off (by decide)), MachineState.getMem_setMem_ne (ne_off (by decide)),
        MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (ne_off (by decide)), MachineState.getMem_setMem_eq,
        toNat_add_ofNat (by omega)]
      omega
    · rw [MachineState.getMem_setMem_eq, shl3 (by omega), h26]
    · rw [rd _ (by decide) (by decide) (by decide)]; exact h432
    · rw [rd _ (by decide) (by decide) (by decide)]; exact h424
    · rw [BitVec.toNat_add, h27]; omega
    · unfold NxR rlen at hN ⊢
      rw [hn1, rd _ (by decide) (by decide) (by decide)]
      exact hN

set_option rv_sym.heap true in
/-- **The fill loop with no abort**, from its head: `fill`, `NxR` carried. -/
theorem fillB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 192 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {lp : Word} {A : Nat}
    (hout : ∀ R M, OInv env ret top regs m lp (regs .x11).toNat R M → NxR env m top A M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, FInv env ret top regs m lp j R M ∧ NxR env m top A M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun j R M => FInv env ret top regs m lp j R M ∧ NxR env m top A M)
    fun j R M hI ih => ?_
  obtain ⟨hI, hN⟩ := hI
  unfold NxR rlen at hN
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, h12, h12a, hj1, h11, h26, h480, h424, hn63, hLay, hM, hB⟩ := id hI
  obtain ⟨hl1, hl2, hl3, hl4⟩ := id hLay
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  have hs26 : (R .x26 <<< 3).toNat = 8 * (R .x26).toNat := shl3 (by omega)
  have hA26 : (lp + R .x26 <<< 3).toNat = lp.toNat + 8 * (R .x26).toNat := by
    rw [BitVec.toNat_add, hs26]; omega
  rv_introT hI
  rv_symT hp stop [134, 184] with [hlim]
  all_goals
    obtain ⟨hM1, hB1, hn1, rd1⟩ := heap_ok hlim hM hB (a := R .x11) (by omega) (by omega)
      (1#64 <<< (R .x12 &&& 63#64).toNat)
  -- back to the head
  · have hj2 : 2 ≤ j := by
      refine Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [toNat_add_ofNat (by omega)]; omega
    refine ih (j - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, ?_, rfl, ?_, ?_, by omega, ?_, h26, ?_, ?_, hn63,
      hLay.mono (by rw [hn1]), hM1, hB1⟩, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [rd1 18446744073709551472#64 (by tn)]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]; omega
    · rw [rd1 18446744073709551480#64 (by tn)]; exact h480
    · rw [rd1 18446744073709551424#64 (by tn)]; exact h424
    · unfold NxR rlen
      rw [hn1, rd1 18446744073709551480#64 (by tn)]
      exact hN
  -- the last word `1 << log_n`: on to the passes' head
  · have hn12 := congrArg BitVec.toNat hc
    rw [toNat_add_ofNat (by omega)] at hn12
    obtain ⟨hM2, hB2, hn2, rd2⟩ := heap_ok hlim hM1 hB1 (a := lp + R .x26 <<< 3) (by rw [hA26]; omega)
      (by rw [hA26, hn1]; omega) (1#64 <<< (regs .x11 &&& 63#64).toNat)
    obtain ⟨hM3, hn3⟩ := hM2.slot (a := top + 18446744073709551432#64) (v := lp + 8#64) hlim (by tn) (by tn)
    have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by tn
    have hB3 := hB2.keep (X := ((MachineState.setMem M (R .x11) (1#64 <<< (R .x12 &&& 63#64).toNat)).setMem
      (lp + R .x26 <<< 3) (1#64 <<< (regs .x11 &&& 63#64).toNat)).setMem (top + 18446744073709551432#64) (lp + 8#64))
      (by rw [hn3]) (by omega) fun a h1 h2 => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
    refine hout _ _ ⟨rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, hn63,
      hLay.mono (by rw [hn3, hn2, hn1]), hM3, hB3⟩ ?_
    all_goals try simp only [Tactic.rf]
    · rw [MachineState.getMem_setMem_ne (ne_off (by decide)), rd2 18446744073709551472#64 (by tn),
        rd1 18446744073709551472#64 (by tn)]
    · rw [MachineState.getMem_setMem_ne (ne_off (by decide)), rd2 18446744073709551480#64 (by tn),
        rd1 18446744073709551480#64 (by tn), h480]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by rw [hs26]; omega), hs26]; omega
    · simp
    · rw [MachineState.getMem_setMem_ne (ne_off (by decide)), rd2 18446744073709551480#64 (by tn),
        rd1 18446744073709551480#64 (by tn), h480]
      simp only [BitVec.toNat_ofNat]
      omega
    · rw [MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (ne_off (by decide)), rd2 18446744073709551424#64 (by tn),
        rd1 18446744073709551424#64 (by tn), h424]
    · unfold NxR rlen
      rw [hn3, hn2, hn1, MachineState.getMem_setMem_ne (ne_off (by decide)), rd2 18446744073709551480#64 (by tn),
        rd1 18446744073709551480#64 (by tn)]
      exact hN

end Rv64mc.Proof.Whir.SubspaceRootsB
