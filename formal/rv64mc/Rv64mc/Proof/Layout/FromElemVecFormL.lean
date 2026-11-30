/-
  Rv64mc.Proof.Layout.FromElemVecFormL

  A third total contract of `<Vec<Form> as SpecFromElem>::from_elem` (`vec![v; n]`, function 160), beside
  `FromElemVecFormFreshT.SpecT`, with the same precondition: its postcondition (`PostF`) adds `CopyLen` (every element
  as long as the argument) and the result's buffer live (`Env.Live`: fresh, or the dangling pointer `8` of an empty
  vector, below `NEXT`). It is `verify_bus_balance`'s `Mid.FvL`.

  The proof is `FromElemVecFormFreshT.total`'s with `FromElemVecFormBL`'s loop invariant (`LenV`, the lengths of the
  clones stored so far) and no heap budget: `afterBL` and `moveL` serve as they are, the empty vector's return
  (`finF`, `exitF`) gives the dangling pointer's liveness from `Windows.next_ge`.

  ## Main definitions

  * `PostF`, `SpecL`

  ## Main results

  * `exitF`, `finF`, `loopL`, `total`
-/

import Rv64mc.Proof.Layout.FromElemVecFormBL

namespace Rv64mc.Proof.Layout.FromElemVecFormL

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.DropT (DropSpecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FromElemVecFormT (PreT EmptyFormsT Res MemOk Blk DoneV JRegs XRegs Kept LInv buf_word
  call_ok)
open Rv64mc.Proof.Layout.FromElemVecFormFreshT (LocT fin_post)
open Rv64mc.Proof.Layout.FromElemVecFormBL (LenV CopyLen PostL fin_len afterBL moveL)
open Rv64mc.Gen.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal (Link tmpl)

/-- The third total postcondition: the second's, `CopyLen` and the result's buffer live. -/
def PostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  FromElemVecFormFreshT.PostT env regs m r' m' ∧ CopyLen regs m m' ∧
    env.Live m' (vecPtr m' (regs .x10)) ((regs .x12).toNat * 24)

/-- **The third total contract of `<Vec<Form> as SpecFromElem>::from_elem`**: `FromElemVecFormT.PreT` to
    `PostF`. -/
def SpecL (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostF env) SretVecOut AbortStop

variable {env : Env}

/-- **A nonempty result's buffer is live**: `PostL` gives `PostF`, its buffer fresh. -/
theorem postF_of_pos {regs : Reg → Word} {m : MachineState} {r' : Reg → Word} {m' : MachineState}
    (hn : 0 < (regs .x12).toNat) (h : PostL env regs m r' m') : PostF env regs m r' m' := by
  refine ⟨h.1, h.2, ?_⟩
  rcases h.1.1.2.2.1 with h0 | hF
  · omega
  · exact hF.live

set_option rv_sym.heap true in
/-- **The return**, from instruction 120 (`FromElemVecFormBL.exitL` with `PostF`). -/
theorem exitF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (R : Reg → Word) (M : MachineState) (hR : R .x2 = top + 18446744073709551520#64) (hK : Kept regs R)
    (hM : MemOk env m top ret regs (SretVecOut regs m) M) (hPost : ∀ r, PostF env regs m r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 120, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩, hF, hS, hc⟩ := hM
  obtain ⟨k24, k25, k26, k27⟩ := hK
  rv_introT hR
  rv_symT hp with [_hL]
  exact ⟨⟨rfl, t2, t3, t4, t5, t6, t7, t8, t9, k24, k25, k26, k27⟩, hF, hS, hPost _⟩

set_option rv_sym.heap true in
/-- **The result's header**, from instruction 114 (`FromElemVecFormBL.finL` with `PostF`): an empty result's
    pointer is `8`, below `NEXT`. -/
theorem finF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ c P R M, XRegs top c P regs R → MemOk env m top ret regs Tactic.F M →
      Res env (EmptyFormsT m (regs .x11)) m M (regs .x12) c P →
      LocT env m M P (regs .x12).toNat (vecPtr m (regs .x11)) →
      LenV M P (regs .x12).toNat (vecLen m (regs .x11)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ := by
  intro c P R M ⟨r2, r8, r9, r10, r18, hK⟩ hM hD hLo hLn
  obtain ⟨hMf, hPost⟩ := fin_post hlim hW hpre h2 hM hD hLo
  have hCl := fin_len hlim hW hpre h2 hM hD hLn
  have hLv : ∀ r, PostF env regs m r
      (((M.setMem (regs .x10) c).setMem (regs .x10 + 8#64) P).setMem (regs .x10 + 16#64) (regs .x12)) := by
    intro r
    rcases Nat.eq_zero_or_pos (regs .x12).toNat with h0 | hn
    · refine ⟨hPost r, hCl, ?_⟩
      have h24 : (regs .x10).toNat + 24 < 2 ^ 64 := hpre.1.2
      have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
      have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
      have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
      have hP8 : P = 8#64 := by
        rcases hD with ⟨-, -, hP⟩ | ⟨-, hn', -⟩
        · exact hP
        · omega
      have hge := hW.next_ge
      have hf := hMf.2.1.1
      unfold Env.Live
      rw [vecPtr_eq, MachineState.getMem_setMem_ne (ne (regs .x10 + 8#64) (regs .x10 + 16#64) (by omega)),
        MachineState.getMem_setMem_eq, h0]
      rw [hP8] at hf ⊢
      simp only [BitVec.toNat_ofNat] at hf ⊢
      omega
    · exact postF_of_pos hn ⟨hPost r, hCl⟩
  have hcM : M.code = m.code := hM.2.2.2
  have hex := exitF hp hL hk hlim hW h16
  obtain ⟨hown, htop, hwin, hal, -⟩ := hpre
  have h24 : (regs .x10).toNat + 24 < 2 ^ 64 := hown.2
  have hW1 := hW.heapEnd_le
  have hW2 := hW.top_le
  have hlay := env.layout
  have hW3 := hW.nextAddr_ge
  have w0 : inWindow (regs .x10) 8 = true := (hwin.dword (x := regs .x10) (o := 0) hW hal rfl (by omega) rfl).1
  have w8 := hwin.dword_add (x := regs .x10) (o := 0) (k := 8) hW hal rfl (by omega) rfl
  have w16 := hwin.dword_add (x := regs .x10) (o := 0) (k := 16) hW hal rfl (by omega) rfl
  have hR := And.intro r2 (And.intro r8 (And.intro r9 (And.intro r10 r18)))
  clear hD hLo hLn hPost hCl
  rv_introT hR
  rv_symT hp stop [120] with [hL]
  exact hex _ _ rfl hK hMf hLv

set_option rv_sym.heap true in
/-- **The loop**, from its head (`FromElemVecFormFreshT.loop` with the copies' lengths, `FromElemVecFormBL.LenV`). -/
theorem loopL {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 96 + needC ≤ need)
    (hcl : CloneFormsFreshT.SpecT env p L.clone.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostL env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) {D : Word} :
    ∀ k R M, LInv env m top ret regs D k R M → LenV M D ((regs .x12).toNat - 2 - k) (vecLen m (regs .x11)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 60, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  have hmove := moveL hp hL hk hlim hW h16 hpre h2
  suffices h : ∀ k R M, (LInv env m top ret regs D k R M ∧
      LenV M D ((regs .x12).toNat - 2 - k) (vecLen m (regs .x11))) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 60, ret, top⟩ :: rest, R, M⟩ from
    fun k R M h1 h2 => h k R M ⟨h1, h2⟩
  refine Total.loop (I := rvIsa) _ fun k R M hI ih => ?_
  obtain ⟨⟨⟨r2, r8, r9, r18, r19, hK⟩, r20, r21, h22, j, hjk, h23, hM, hB, hdone⟩, hlen⟩ := hI
  rw [show (regs .x12).toNat - 2 - k = j by omega] at hlen
  have haft := afterBL hp hL hlim hW h16 (D := D) (k := k) (j := j) (N := 2 ^ 64)
    (fun hk0 R' M' h _ hl => ih (k - 1) R' M' (by omega)
      ⟨h, by rw [show (regs .x12).toNat - 2 - (k - 1) = j + 1 by omega]; exact hl⟩) hmove
  have hlay := env.layout
  have hge := hW.next_ge
  have hW1 := hW.heapEnd_le
  have hnm := hM.2.1.1
  have hnM := hM.2.1.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := by omega
  obtain ⟨-, -, -, -, hown1, hV, hn24⟩ := id hpre
  rw [h2] at hown1
  have hcM : M.code = m.code := hM.2.2.2
  have hSM : env.Static M := hM.2.2.1
  have hBt : BufT env M (m.getMem (regs .x11 + 16#64)) (m.getMem (regs .x11 + 8#64)) 24 :=
    (vecT_buf hV.1).1.mono hnm
  have hFt : FormsT env M (m.getMem (regs .x11 + 8#64)) (m.getMem (regs .x11 + 16#64)).toNat := by
    refine FormsT.keep_below hV.2 ?_ hnm fun b hb => hM.2.1.getMem_below_next hnx hb id
    rcases (vecT_buf hV.1).1 with h0 | ⟨-, h3, -⟩
    · exact .inl h0
    · unfold Env.Live at h3; exact .inr (by rw [Nat.mul_comm]; exact h3)
  have e96 := CloneFormsT.es (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have hEsrc : EmptyFormsT m (regs .x11) → ∀ k, k < (vecLen m (regs .x11)).toNat →
      vecLen M (vecPtr m (regs .x11) + BitVec.ofNat 64 (24 * k)) = 0#64 := fun hE k hk => by
    have hw := buf_word hV.1 hk
    have hF := hV.2 k hk
    have hle := (vecT_buf hF.1).2.1
    rw [hE k hk] at hle
    rw [vecLen_eq, hM.2.1.getMem_below_next hnx (by rw [toNat_add_ofNat (by omega)]; omega) id, ← vecLen_eq]
    exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat] at hle ⊢; omega)
  have hdone' : True → DoneV env (EmptyFormsT m (regs .x11)) M D (regs .x12).toNat j (env.next M).toNat :=
    fun _ => hdone
  have hM' : True → MemOk env m top ret regs Tactic.F M := fun _ => hM
  have hB' : True → Blk env m D (regs .x12).toNat M := fun _ => hB
  have hlen' : True → LenV M D j (vecLen m (regs .x11)) := fun _ => hlen
  have hR := And.intro r2 (And.intro r8 (And.intro r9 (And.intro r18 (And.intro r19 (And.intro r20 r21)))))
  clear hdone hV hM hB ih hlen
  rv_introT hR
  rv_symT hp stop [70] with [hL] using [hcl]
  all_goals try exact hFt
  exact haft _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, hK⟩ rfl rfl h22 hjk h23 (hM' trivial) (hB' trivial) (hdone' trivial)
    (hlen' trivial) hret1_14 hret1_15 hret1_27 (fun b hb => by
      have h' : InRange (top + 18446744073709551520#64) 24 b := hb
      unfold InRange at h'; rw [e96] at h'; omega)
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩ (by rw [hret1_22]; exact hret1_23)
    (by rw [hret1_22]; exact hret1_24) (by rw [hret1_22]; exact hret1_25)
    (fun hE k hk => by rw [hret1_22] at hk; rw [(hret1_26 k hk).1]; exact hEsrc hE k hk)
    (by rw [hret1_22]; rfl) (Nat.le_of_lt (BitVec.isLt _))

set_option rv_sym.heap true in
/-- **`<Vec<Form> as SpecFromElem>::from_elem` is total with the third contract**, with 96 bytes of stack beyond
    its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needC needD needH : Nat} (hnA : 96 + needA ≤ need) (hnC : 96 + needC ≤ need)
    (hnD : 96 + needD ≤ need) (hnH : 96 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hcl : CloneFormsFreshT.SpecT env p L.clone.idx needC)
    (hdr : DropSpecT env p L.dropGlueVecForm.idx needD) (hhe : Aborts env p L.handleError.idx needH) :
    SpecL env p i need := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [60, 86, 114] with [hL] using [hal', hdr, hhe]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    have hpre : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10, ⟨hpre_11, hpre_12⟩,
      ⟨⟨hpre_13, ⟨hpre_14, hpre_15, hpre_16, hpre_17⟩, hpre_18⟩, hpre_19⟩, hpre_20⟩
    have s24 : (regs .x12 <<< 4 + regs .x12 <<< 3).toNat = 24 * (regs .x12).toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      omega
  · -- no elements: the element dropped, the empty vector
    have hM1 := call_ok hlim hpre_5 hret1_14 hret1_15 hret1_16 keep1_1
    have hn0 : (regs .x12).toNat = 0 := by rw [hc]; rfl
    exact finF hp hL hk hlim hpre_22 hpre_21 hpre hpre_2 0#64 8#64 _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hM1 (.inl ⟨by rw [hc]; rfl, rfl, rfl⟩)
      (fun i hi => by omega) fun i hi => by omega
  · rw [s24]; omega
  · -- one element: the move
    have hM2 := call_ok hlim hpre_5 hret2_14 hret2_15 hret2_19 keep2_1
    have hn1 : (regs .x12).toNat = 1 := by rw [hc]; rfl
    rw [s24] at hret2_18
    exact moveL hp hL (fun r' m' h => hk r' m' ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, postF_of_pos (by omega) h.1.2.2.2⟩,
      h.2⟩) hlim hpre_22 hpre_21 hpre hpre_2 (r2 .x10) 0 _ m2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by simp only [Tactic.rf]; omega) (by omega) hM2 ⟨hret2_16, by omega, hret2_17⟩
      ⟨fun _ h => absurd h (by omega), fun _ _ _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩
      fun _ h => absurd h (by omega)
  · -- into the loop
    have hM2 := call_ok hlim hpre_5 hret2_14 hret2_15 hret2_19 keep2_1
    have hn0 : (regs .x12).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq h)
    have hn1 : (regs .x12).toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [s24] at hret2_18
    refine loopL hp hL hnC hcl (fun r' m' h => hk r' m' ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1,
      postF_of_pos (by omega) h.1.2.2.2⟩, h.2⟩) hstop hpre_3 hpre_22 hpre_21 hpre hpre_2 (D := r2 .x10)
      ((regs .x12).toNat - 2) _ _
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, 0, by omega, by simp only [Tactic.rf]; omega,
        hM2, ⟨hret2_16, by omega, hret2_17⟩,
        ⟨fun _ h => absurd h (by omega), fun _ _ _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩⟩
      fun _ h => absurd h (by omega)
    simp only [Tactic.rf]
    rw [BitVec.toNat_add, BitVec.toNat_add, s24]
    simp only [BitVec.toNat_ofNat]
    omega

end Rv64mc.Proof.Layout.FromElemVecFormL

/-- info: 'Rv64mc.Proof.Layout.FromElemVecFormL.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FromElemVecFormL.total
