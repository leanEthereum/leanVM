/-
  Rv64mc.Proof.Multilinear.MultilinearEvalEW.Copy

  `multilinear_eval::<E>`'s copy loop and the step after it, with values: `MultilinearEvalET`'s `copy_ok` and
  `after_ok` again, each invariant the first conjunct of its `…W`, which adds the heap kept from the entry and the
  table's entries copied so far into the buffer (`elist_snoc2`, the table read from the entry's memory).

  ## Main definitions

  * `CInvW`, `AInvW`

  ## Main results

  * `copy_okW`, `after_okW`
-/

import Rv64mc.Proof.Multilinear.MultilinearEvalEW.Outer

namespace Rv64mc.Proof.Multilinear.MultilinearEvalEW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Spec.Transcript (HeapKept)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Multilinear.MultilinearEvalET
open Rv64mc.Gen.Verifier.Multilinear.MultilinearEvalE (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- After the copy with values: `AInv`, the heap kept from the entry, the table in the buffer. -/
def AInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (N : Nat) (mle : List E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  AInv env ret top regs m q N R M ∧ HeapKept env m M ∧ EListAt M q (mle.map Model.limbs)

/-- The copy loop's head with values, `t` of the `N` entries left: `CInv`, the heap kept from the entry, the first
    `N - t` entries in the buffer. -/
def CInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (N : Nat) (mle : List E)
    (t : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  CInv env ret top regs m q N t R M ∧ HeapKept env m M ∧ EListAt M q ((mle.take (N - t)).map Model.limbs)

set_option rv_sym.heap true in
/-- **After the copy, with values**: the final read (no point) or the point loop's body from the first
    coordinate. -/
theorem after_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needM needP : Nat} (hnN : 160 + needN ≤ need) (hnM : 160 + needM ≤ need)
    (hnP : 160 + needP ≤ need) (hnew : ScalerNewT.specT env p L.new.idx needN)
    (hmul : ScalerMulT.mulSpecT env p L.mul.idx needM) (hpanic : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {mle pt : List E} (hsz : pt.length < 64 ∧ mle.length = 2 ^ pt.length)
    (hpt : EListAt m (regs .x13) (pt.map Model.limbs)) (hptl : env.Live m (regs .x13) (Layouts.E.byteSize * pt.length))
    (hptn : (regs .x14).toNat = pt.length)
    (hk : ∀ r' m', HoldsT.post env (PostS mle pt) (SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    (hpts : SliceE env (regs .x13) (regs .x14)) {q : Word} {N : Nat} (hB : Buf env m q N) (hN : mle.length = N) :
    ∀ R M, AInvW env ret top regs m q N mle R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 106, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨hI, hHK, hE⟩
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, h18, hM, hnx⟩ := id hI
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hpack : PLift (Mem env ret top regs m M) := ⟨hM⟩
  have hR : R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x13 ∧ R .x19 = regs .x14 ∧
    R .x13 = q := ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1⟩
  have hcode := hM.2.1
  have hX : True → _ := fun _ => And.intro hHK hE
  clear hI hM hHK hE
  rv_introT hR
  rv_symT hp stop [130, 216] with [hL, hlim]
  all_goals
    have hM := hpack.down
    obtain ⟨hHK, hE⟩ := hX trivial
    have e72 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by tn
    have e64 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
    have e80 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
    have hM1 := (hM.slot (F := 160) (a := top + 18446744073709551472#64) (v := regs .x10) slots hlim (by omega)
      (by omega)).1
    have hM2 := (hM1.slot (F := 160) (a := top + 18446744073709551464#64) (v := q) slots hlim (by omega)
      (by omega)).1
    have r72 : ((M.setMem (top + 18446744073709551472#64) (regs .x10)).setMem (top + 18446744073709551464#64)
        q).getMem (top + 18446744073709551472#64) = regs .x10 := by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    have hs1 : ∀ (X : MachineState) (a v : Word), env.stackLimit.toNat ≤ a.toNat → HeapKept env m X →
        HeapKept env m (X.setMem a v) := fun X a v ha h =>
      Rv64mc.Proof.Transcript.heapKept_store h le_rfl ha (by have := hM.1.1; have := hM.1.2.1; omega)
    have hs2 : ∀ (X : MachineState) (a v : Word), env.stackLimit.toNat ≤ a.toNat → EListAt X q (mle.map Model.limbs) →
        EListAt (X.setMem a v) q (mle.map Model.limbs) := fun X a v ha h =>
      h.keep (Keeps.setMem fun hr => by
        unfold InRange at hr; simp only [List.length_map, Layouts.E.byteSize] at hr
        have := hM.1.2.1; omega)
  -- no point: the final read
  · have hp0 : pt.length = 0 := by rw [← hptn]; exact congrArg BitVec.toNat hc
    refine fin_okW env p i L hp hL hnP hpanic hsz hk hstop hstk hal hW hwS haS hoS hB _ _
      ⟨⟨rfl, by simp only [Tactic.rf]; omega, MachineState.getMem_setMem_eq, r72, hM2⟩,
        hs1 _ _ _ (by omega) (hs1 _ _ _ (by omega) hHK), ?_, ?_⟩
    · rw [hp0, show curT mle pt 0 = mle from rfl]
      exact hs2 _ _ _ (by omega) (hs2 _ _ _ (by omega) hE)
    · simp only [Tactic.rf]; rw [hp0, show curT mle pt 0 = mle from rfl, h18, hN]
  -- the point loop's body from the first coordinate
  · obtain ⟨hwp, hap⟩ := hpts.resolve_left fun h => hc (BitVec.eq_of_toNat_eq h)
    have := hwp.lt
    rw [hptn] at hwp
    have hM3 := (hM2.slot (F := 160) (a := top + 18446744073709551480#64) (v := q + 8#64) slots hlim (by omega)
      (by omega))
    refine body_okW env p i L hp hL hnN hnM hnP hnew hmul hpanic hstop hstk hal hW hB hsz.2 hpt hptl
      (outer_okW env p i L hp hL hnN hnM hnP hnew hmul hpanic hsz hpt hptl hk hstop hstk hal hW hwS haS hoS hB
        pt.length) _ _
      ⟨⟨rfl, by simp only [Tactic.rf]; omega, ⟨?_, ?_, hwp, hap⟩, rfl, ⟨?_, ?_, MachineState.getMem_setMem_eq⟩,
        hM3.1, ?_⟩, ?_, le_rfl, hs1 _ _ _ (by omega) (hs1 _ _ _ (by omega) (hs1 _ _ _ (by omega) hHK)), ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    · have : (regs .x14).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
      omega
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), r72]
    · rw [hM3.2, (hM1.slot (F := 160) (a := top + 18446744073709551464#64) (v := q) slots hlim (by omega)
        (by omega)).2, (hM.slot (F := 160) (a := top + 18446744073709551472#64) (v := regs .x10) slots hlim
        (by omega) (by omega)).2]
      exact hnx
    · rw [Nat.sub_self]; omega
    · rw [Nat.sub_self, show curT mle pt 0 = mle from rfl]
      exact hs2 _ _ _ (by omega) (hs2 _ _ _ (by omega) (hs2 _ _ _ (by omega) hE))
    · rw [Nat.sub_self, show curT mle pt 0 = mle from rfl, h18, hN]

set_option rv_sym.heap true in
/-- **The copy loop with values**, from its head: an entry read from the table and appended to the buffer, then back
    to the head (one fewer) or past the loop. -/
theorem copy_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {q : Word} {N : Nat} {mle : List E} (hB : Buf env m q N)
    (hwa : InWin env (regs .x11) (16 * N)) (haa : (regs .x11).toNat % 8 = 0)
    (hmle : EListAt m (regs .x11) (mle.map Model.limbs)) (hmll : env.Live m (regs .x11) (Layouts.E.byteSize * N))
    (hN : mle.length = N)
    (hafter : ∀ R M, AInvW env ret top regs m q N mle R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 106, ret, top⟩ :: rest, R, M⟩) :
    ∀ t R M, CInvW env ret top regs m q N mle t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (CInvW env ret top regs m q N mle) fun t R M ⟨hI, hHK, hE⟩ ih => ?_
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, h18, h20, h21, h10, ht1, htN, hM, hnx⟩ := id hI
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hpack : PLift (Mem env ret top regs m M) := ⟨hM⟩
  have hR : R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x13 ∧ R .x19 = regs .x14 ∧
    R .x13 = q := ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1⟩
  have hcode := hM.2.1
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hwl := hwa.lt
  have hwq := hB.2.1.lt
  have hfq := hB.1
  have hmM := Rv64mc.Spec.Transcript.keepEList hHK hmle (by simpa [hN] using hmll)
  have hml := hmle.1
  simp only [List.length_map, Layouts.E.byteSize, hN] at hml
  have g := elist_get hmM (i := N - t) (x := R .x20 + 18446744073709551608#64) (y := R .x20) (by omega)
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega)
  have hX : True → _ := fun _ => And.intro g (And.intro hHK hE)
  clear hI hM g hHK hE hmM
  rv_introT hR
  rv_symT hp stop [92, 106] with [hlim]
  all_goals
    have hM := hpack.down
    obtain ⟨g, hHK, hE⟩ := hX trivial
    have hst2 := fun v w => store2 (b := R .x10) (v := v) (w := w) hM hlim hB hnx (by omega) (by omega)
    have e20 : (R .x20 + 16#64).toNat = (R .x20).toNat + 16 := toNat_add_ofNat (by omega)
    have e10 : (R .x10 + 16#64).toNat = (R .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have e8 : (R .x10 + 18446744073709551608#64).toNat = (R .x10).toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hl : (mle.take (N - t)).length = N - t := by rw [List.length_take]; omega
    have hE2 := elist_snoc2 hE (v := mle.getD (N - t) 0) (b := R .x10) (by rw [hl]; omega) (by rw [hl]; omega)
    rw [← g.1, ← g.2] at hE2
    have htk : mle.take (N - t) ++ [mle.getD (N - t) 0] = mle.take (N - t + 1) := by
      rw [List.getD_eq_getElem _ _ (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    rw [htk] at hE2
    have hhk : ∀ v w, HeapKept env m ((M.setMem (R .x10 + 18446744073709551608#64) v).setMem (R .x10) w) :=
      fun v w => hk_fresh (hk_fresh hHK (by omega) (by omega)) (by omega) (by omega)
  -- back to the head, one entry fewer
  · have ht2 : t ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq (by omega))
    exact ih (t - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, h18, by simp only [Tactic.rf]; omega, h21,
      by simp only [Tactic.rf]; omega, by omega, by omega, (hst2 _ _).1, by rw [(hst2 _ _).2.1]; exact hnx⟩, hhk _ _,
      by rw [show N - (t - 1) = N - t + 1 by omega]; exact hE2⟩
  -- the last entry: past the loop
  · have ht1' : t = 1 := by
      have := congrArg BitVec.toNat hc; rw [e20] at this; omega
    subst ht1'
    rw [show N - 1 + 1 = N by omega, ← hN, List.take_length] at hE2
    exact hafter _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, h18, (hst2 _ _).1, by rw [(hst2 _ _).2.1]; exact hnx⟩, hhk _ _, hE2⟩

end Rv64mc.Proof.Multilinear.MultilinearEvalEW
