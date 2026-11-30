/-
  Rv64mc.Proof.Bus.ShuntScalarsW.Tail

  The shunt's run from `next_scalars`' return (instruction 70) to its own (`ShuntScalarsT.tail_ok`, `fin_ok`) with
  `Fun`: on `Err` the error into the residual (its first word `next_scalars`' payload) and `None`, the Model's run
  failing; on `Ok` the vector's header copied into the slot, fresh since the entry, the transcript the Model's.

  ## Main definitions

  * `TF`

  ## Main results

  * `finF`, `tailF`
-/

import Rv64mc.Proof.Bus.ShuntScalarsW.Call

namespace Rv64mc.Proof.Bus.ShuntScalarsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.ShuntScalarsT (PreT PostT OutT PostK Mem KeepR FInv TInv Ctx slots)
open Rv64mc.Gen.Core.Iter.Adapters.GenericShuntMapRangeUsizH358d5da0.AsIterator.Next (Link tmpl)

set_option rv_sym.heap true in
/-- **The epilogue and the return**, `Fun` carried. -/
theorem finF (env : Env) (t : Model.TState) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link)
    (hp : p[i]? = some (tmpl L)) {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKF env t) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 112 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) :
    ∀ R M, FInv env ret top regs m R M → Fun env t regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hFun
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  obtain ⟨-, hKR, hM, hS, hA⟩ := id hI
  have hR : R .x2 = top + 18446744073709551504#64 ∧ KeepR regs R ∧ Mem env ret top regs m M := ⟨hI.1, hKR, hM⟩
  have hpk : PLift (Fun env t regs m M) := ⟨hFun⟩
  clear hFun
  rv_introT hR
  rv_symT hp with [hlim]
  obtain ⟨hF, -, hst, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, -⟩ := hM
  refine ⟨?_, hF, hst, ⟨hS, hA⟩, hpk.down⟩
  simp only [AbiRegs, Tactic.rf]
  exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, trivial, trivial⟩

/-- What the run keeps after `next_scalars` for `Fun`: its functional postcondition from the call's memory `M1`,
    `NEXT` no lower at `M1` than at the entry, the residual's first word and the proof's address kept. -/
def TF (env : Env) (t : Model.TState) (top : Word) (regs : Reg → Word) (m M1 M : MachineState) : Prop :=
  NsQ env t top (m.getMem (regs .x11)) (cntW m (regs .x11)) M1 M ∧ (env.next m).toNat ≤ (env.next M1).toNat ∧
    M.getMem (m.getMem (regs .x11 + 32#64)) = m.getMem (m.getMem (regs .x11 + 32#64)) ∧
    M.getMem (m.getMem (regs .x11) + 328#64) = m.getMem (m.getMem (regs .x11) + 328#64)

set_option rv_sym.heap true in
/-- **After `next_scalars`**, with `Fun`. -/
theorem tailF (env : Env) (t : Model.TState) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link)
    (hp : p[i]? = some (tmpl L)) {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKF env t) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 112 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hCF : CtxF env t top regs m) :
    ∀ R M M1, TInv env ret top regs m R M → TF env t top regs m M1 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 70, ret, top⟩ :: rest, R, M⟩ := by
  intro R M M1 hI hTF
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, hM, hS, hV, h16, hse⟩ := id hI
  have hst := hM.2.2.1
  have hnxM := hM.1.2.1
  have hnm := hM.1.1
  have hcode := hM.2.1
  have hR : R .x2 = top + 18446744073709551504#64 ∧ KeepR regs R ∧ R .x8 = regs .x10 ∧
      R .x19 = m.getMem (regs .x11 + 32#64) ∧ R .x24 = 18446744073709551615#64 ∧
      R .x25 = 18446744073709551614#64 := ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1⟩
  have hwS := hC.oS.1
  have haS := hC.oS.2.1
  have hwR := hC.oR.1
  have haR := hC.oR.2.1
  have hpack : PLift (Mem env ret top regs m M) := ⟨hM⟩
  have hpF : PLift (TF env t top regs m M1 M) := ⟨hTF⟩
  clear hI hM hTF
  rv_introT hR
  rv_symT hp stop [98, 52] with [hlim]
  all_goals
    have hM := hpack.down
    have hlS := hwS.lt
    have hlR := hwR.lt
    have hlT := hC.tT.2.1.lt
    have hlA := hC.oA.1.lt
    have hST := hC.oS.2.2.2.1
    have hRT := hC.oR.2.2.2.1
    have hSA := hC.apSA
    have hRA := hC.apRA
    have hoS := hC.oS.2.2.1
    have hoR := hC.oR.2.2.1
    unfold Apart at hST hRT hSA hRA
    simp only [Layouts.Transcript.byteSize] at hST hRT hlT
    have hnx' := hM.1.2.1
    have e16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
    have e320 : (m.getMem (regs .x11) + 320#64).toNat = (m.getMem (regs .x11)).toNat + 320 :=
      toNat_add_ofNat (by omega)
    have eR8 := toNat_add_ofNat (a := m.getMem (regs .x11 + 32#64)) (k := 8) (by omega)
    have eS8 := toNat_add_ofNat (a := regs .x10) (k := 8) (by omega)
    have eS16 := toNat_add_ofNat (a := regs .x10) (k := 16) (by omega)
    have sl : ∀ (b : Word) (n : Nat) (o : Nat), env.Owned m top b n → o + 8 ≤ n → b.toNat + n < 2 ^ 64 →
        (b + BitVec.ofNat 64 o).toNat + 8 ≤ top.toNat - 88 ∨ top.toNat ≤ (b + BitVec.ofNat 64 o).toNat :=
      fun b n o ho h1 h2 => by rw [toNat_add_ofNat (by omega)]; have := hM.1.1; rcases ho.1 with h | h <;> omega
    obtain ⟨hnq, hn1, hr0, hp328⟩ := hpF.down
    have hSR := hCF.aSR
    have htS := hCF.tS
    have htR := hCF.tR
    unfold Apart at hSR
  -- the error into the residual, then `None`
  · have hM1 := ShuntScalarsT.Mem.out hM (a := m.getMem (regs .x11 + 32#64))
      (v := M.getMem (top + 18446744073709551512#64))
      (by omega) (hwR.sub (Nat.le_refl _) (by omega)) (by simpa using sl _ 16 0 hoR (by omega) (by omega))
      (.inr (.inr (.inr (.inr ⟨Nat.le_refl _, by omega⟩))))
    have hM2 := ShuntScalarsT.Mem.out hM1 (a := m.getMem (regs .x11 + 32#64) + 8#64)
      (v := M.getMem (top + 18446744073709551520#64)) (by omega)
      (hwR.sub (by omega) (by omega)) (sl _ 16 8 hoR (by omega) (by omega))
      (.inr (.inr (.inr (.inr ⟨by omega, by omega⟩))))
    have hM3 := ShuntScalarsT.Mem.out hM2 (a := regs .x10) (v := 18446744073709551615#64) (by omega)
      (hwS.sub (Nat.le_refl _) (by omega)) (by simpa using sl _ 24 0 hoS (by omega) (by omega))
      (.inl ⟨Nat.le_refl _, by omega⟩)
    refine finF env t p i L hp hk hstk hn hal hW _ _ ⟨rfl, ⟨rfl, rfl⟩, hM3, ?_, ?_, ?_, ?_⟩ ?_
    · refine spongeT_of_get hS ?_ ?_ <;>
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    · intro _; exact MachineState.getMem_setMem_eq
    · intro _
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), h16]
    · intro h; exact absurd MachineState.getMem_setMem_eq h
    · refine fun_intro (fun _ => ?_) (fun h => absurd hse h)
      unfold Step
      rcases hr : (Model.TM.nextScalars (cntW m (regs .x11)).toNat).run t with _ | ⟨xs, t'⟩
      · refine ⟨MachineState.getMem_setMem_eq, ?_⟩
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
        exact (nsQ_none hnq hr).2
      · exact absurd hc (fresh_cap (nsQ_some hnq hr).1)
  -- the back edge: never taken
  · exfalso
    have hv := (hV hc_1).2.1.2.2.2
    have e : rvCapAt (top + 18446744073709551504#64) = top + 18446744073709551504#64 := by
      simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
    rw [e, hc] at hv
    simp at hv
  -- `Some` of the vector
  · obtain ⟨-, ⟨-, -, hbuf, hcap⟩, hle⟩ := hV hc_1
    have ec : rvCapAt (top + 18446744073709551504#64) = top + 18446744073709551504#64 := by
      simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
    have ep : rvPtrAt (top + 18446744073709551504#64) = top + 18446744073709551512#64 := by
      simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; rfl
    have el : top + 18446744073709551504#64 + 16#64 = top + 18446744073709551520#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ec, ep] at hbuf
    rw [ec] at hcap
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el] at hle
    have hM1 := ShuntScalarsT.Mem.out hM (a := regs .x10) (v := M.getMem (top + 18446744073709551504#64))
      (by omega) (hwS.sub (Nat.le_refl _) (by omega)) (by simpa using sl _ 24 0 hoS (by omega) (by omega))
      (.inl ⟨Nat.le_refl _, by omega⟩)
    have hM2 := ShuntScalarsT.Mem.out hM1 (a := regs .x10 + 8#64) (v := M.getMem (top + 18446744073709551512#64))
      (by omega) (hwS.sub (by omega) (by omega)) (sl _ 24 8 hoS (by omega) (by omega)) (.inl ⟨by omega, by omega⟩)
    have hM3 := ShuntScalarsT.Mem.out hM2 (a := regs .x10 + 16#64)
      (v := M.getMem (top + 18446744073709551520#64)) (by omega)
      (hwS.sub (by omega) (by omega)) (sl _ 24 16 hoS (by omega) (by omega)) (.inl ⟨by omega, by omega⟩)
    refine finF env t p i L hp hk hstk hn hal hW _ _ ⟨rfl, ⟨rfl, rfl⟩, hM3, ?_, ?_, ?_, ?_⟩ ?_
    · refine spongeT_of_get hS ?_ ?_ <;>
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    · intro h; exact absurd hse h
    · intro _
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), h16]
    · intro _
      exact Transcript.NextScalarsT.vecT_stores hwS haS hbuf hcap hle
    · refine fun_intro (fun _ => ?_) (fun h => absurd hse h)
      unfold Step
      rcases hr : (Model.TM.nextScalars (cntW m (regs .x11)).toNat).run t with _ | ⟨xs, t'⟩
      · exact absurd (nsQ_none hnq hr).1 hc_1
      obtain ⟨⟨ptr, cap, hv, hcf⟩, hTM⟩ := nsQ_some hnq hr
      have hne8 : regs .x10 ≠ regs .x10 + 8#64 := Tactic.ne_of_toNat (by omega)
      have hne16 : regs .x10 ≠ regs .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
      have hne816 : regs .x10 + 8#64 ≠ regs .x10 + 16#64 := Tactic.ne_of_toNat (by omega)
      have n0 : regs .x10 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
      have n8 : regs .x10 + 8#64 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
      have n16 : regs .x10 + 16#64 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
      have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
      have hpe := hv.ptr_eq
      have hce := hv.cap_eq
      have hle' := hv.len_eq
      simp only [vecPtr, Layouts.Vec.ptr, vecCap, Layouts.Vec.cap, vecLen, Layouts.Vec.len,
        BitVec.add_zero] at hpe hce hle'
      have e8 : top + 18446744073709551504#64 + 8#64 = top + 18446744073709551512#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [e8] at hpe
      rw [el] at hle'
      have hlimS : env.stackLimit.toNat ≤ top.toNat := by omega
      refine ⟨⟨ptr, cap, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, hv.elems.keep fun b hb => ?_⟩, ?_⟩, ?_, ?_⟩
      · simp only [vecPtr, Layouts.Vec.ptr]
        rw [MachineState.getMem_setMem_ne hne816, MachineState.getMem_setMem_eq, hpe]
      · simp only [vecCap, Layouts.Vec.cap, BitVec.add_zero]
        rw [MachineState.getMem_setMem_ne hne16, MachineState.getMem_setMem_ne hne8,
          MachineState.getMem_setMem_eq, hce]
      · simp only [vecLen, Layouts.Vec.len]
        rw [MachineState.getMem_setMem_eq, hle']
      · unfold InRange at hb
        simp only [List.length_map, Layouts.E.byteSize] at hb
        have hlc := hv.len_le
        simp only [List.length_map] at hlc
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)] <;>
        rcases hcf with hcf | hcf
        all_goals first
          | omega
          | (unfold Env.Fresh at hcf; simp only [Layouts.E.byteSize] at hcf; omega)
      · rcases hcf with hcf | hcf
        · exact Or.inl hcf
        · refine Or.inr ⟨Nat.le_trans hn1 hcf.1, ?_⟩
          rw [Tactic.next_setMem n16, Tactic.next_setMem n8, Tactic.next_setMem n0]
          exact hcf.2
      · have hfT := hCF.fT
        obtain ⟨hTt, hTl⟩ := hfT
        simp only [Layouts.Transcript.byteSize] at hTl
        have hP := hC.oS.2.2.2.2
        unfold Apart at hP
        simp only [Layouts.Proof.byteSize] at hP
        have hnT : ∀ b : Word, b.toNat < (regs .x10).toNat + 24 → (regs .x10).toNat ≤ b.toNat →
            ¬ InRange (m.getMem (regs .x11)) Layouts.Transcript.byteSize b := fun b h1 h2 h => by
          unfold InRange at h; simp only [Layouts.Transcript.byteSize] at h; omega
        have hnP : ∀ b : Word, b.toNat < (regs .x10).toNat + 24 → (regs .x10).toNat ≤ b.toNat →
            ¬ InRange (M.getMem (m.getMem (regs .x11) + BitVec.ofNat 64 Layouts.Transcript.proof))
              Layouts.Proof.byteSize b :=
          fun b h1 h2 h => by
            simp only [Layouts.Transcript.proof] at h
            rw [hp328] at h; unfold InRange at h
            simp only [Layouts.Proof.byteSize] at h; omega
        refine hTM.keep (by simpa using hTl) ?_ ?_ (Transcript.heapKept_store (Transcript.heapKept_store
          (Transcript.heapKept_store Transcript.heapKept_refl hlimS htS hnM) hlimS (by omega) hnM) hlimS (by omega) hnM)
        · exact Transcript.keeps_store (Transcript.keeps_store (Transcript.keeps_store Transcript.keeps_refl
            (hnT _ (by omega) (by omega))) (hnT _ (by omega) (by omega))) (hnT _ (by omega) (by omega))
        · exact Transcript.keeps_store (Transcript.keeps_store (Transcript.keeps_store Transcript.keeps_refl
            (hnP _ (by omega) (by omega))) (hnP _ (by omega) (by omega))) (hnP _ (by omega) (by omega))
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hr0]

end Rv64mc.Proof.Bus.ShuntScalarsW
