/-
  Rv64mc.Proof.Layout.FromElemVecFormFreshT

  A second total contract of `<Vec<Form> as SpecFromElem>::from_elem` (`vec![v; n]`), beside
  `FromElemVecFormT.SpecT`, with the same precondition: its postcondition adds where the elements' buffers lie
  (`LocT`): each, unless empty, at or above `NEXT` at the call (a clone's, allocated by `clone` after the result's
  block) or the argument's buffer (the moved element's). `verify_bus_balance` needs it to place its forms above a
  snapshot taken before `from_elem::<Form>`, which allocated the argument's buffer.

  The proof is `FromElemVecFormT.total`'s, reusing its memory lemmas: the clones' places come from the stored clones'
  footprint (`DoneV`, `FootV`: between the result's block's end and `NEXT`, the block above `NEXT` at the call), the
  moved element's from its header, copied from the argument's.

  ## Main definitions

  * `LocT`, `PostT`, `SpecT`

  ## Main results

  * `total`, `SpecT.toSpecT`
-/

import Rv64mc.Proof.Layout.FromElemVecFormT

namespace Rv64mc.Proof.Layout.FromElemVecFormFreshT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.DropT (DropSpecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FromElemVecFormT (PreT VecFormT EmptyFormsT Res MemOk Blk DoneV JRegs XRegs Kept LInv
  hdr_keep buf_word fin_mem move_mem call_ok after)
open Rv64mc.Gen.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal (Link tmpl)

/-- **Where the `n` `Vec<Form>`s at `P` keep their `Form`s' headers**: each, unless empty, at or above `NEXT` in
    `m`, or at `a`. -/
def LocT (env : Env) (m M : MachineState) (P : Word) (n : Nat) (a : Word) : Prop :=
  ∀ i, i < n → (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat = 0 ∨
    (env.next m).toNat ≤ (vecPtr M (P + BitVec.ofNat 64 (24 * i))).toNat ∨
    vecPtr M (P + BitVec.ofNat 64 (24 * i)) = a

/-- The second total postcondition: the first's, and each element's buffer, unless empty, at or above `NEXT` at
    the call or the argument's (`LocT`). -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  FromElemVecFormT.PostT env regs m r' m' ∧
    LocT env m m' (vecPtr m' (regs .x10)) (regs .x12).toNat (vecPtr m (regs .x11))

/-- **The second total contract of `<Vec<Form> as SpecFromElem>::from_elem`**: `FromElemVecFormT.PreT` to
    `PostT`. -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) SretVecOut AbortStop

/-- **The second contract gives the first.** -/
theorem SpecT.toSpecT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecT env p i need) :
    FromElemVecFormT.SpecT env p i need :=
  Isa.TContract.mono h (fun _ _ _ _ hp => hp) (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hp⟩, hc⟩ => ⟨⟨ha, hf, hs, hp.1⟩, hc⟩)
    fun _ _ _ _ _ _ _ hst => hst

/-- **`LocT` is kept** by a memory agreeing below `NEXT`, where the headers lie. -/
theorem LocT.keep_below {env : Env} {m M M' : MachineState} {P a : Word} {n : Nat} (h : LocT env m M P n a)
    (hP : P.toNat + 24 * n ≤ (env.next M).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → M'.getMem b = M.getMem b) : LocT env m M' P n a := by
  intro i hi
  have hnx := (env.next M).isLt
  have e : (P + BitVec.ofNat 64 (24 * i)).toNat = P.toNat + 24 * i := toNat_add_ofNat (by omega)
  obtain ⟨ep, el⟩ := hdr_keep (M := M) (M' := M') (a := P + BitVec.ofNat 64 (24 * i)) (by rw [e]; omega)
    fun b _ c2 => hk b (by rw [e] at c2; omega)
  rw [ep, el]
  exact h i hi

/-- **The result's three stores** keep `LocT` and give the second postcondition. -/
theorem fin_post {env : Env} {m M : MachineState} {top ret c P : Word} {regs : Reg → Word}
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hW : Windows env top m) (hpre : PreT env regs m)
    (h2 : regs .x2 = top) (hM : MemOk env m top ret regs Tactic.F M)
    (hD : Res env (EmptyFormsT m (regs .x11)) m M (regs .x12) c P)
    (hL : LocT env m M P (regs .x12).toNat (vecPtr m (regs .x11))) :
    MemOk env m top ret regs (SretVecOut regs m)
        (((M.setMem (regs .x10) c).setMem (regs .x10 + 8#64) P).setMem (regs .x10 + 16#64) (regs .x12)) ∧
      ∀ r, PostT env regs m r
        (((M.setMem (regs .x10) c).setMem (regs .x10 + 8#64) P).setMem (regs .x10 + 16#64) (regs .x12)) := by
  obtain ⟨hMf, hPost⟩ := fin_mem hlim hW hpre h2 hM hD
  refine ⟨hMf, fun r => ⟨hPost r, ?_⟩⟩
  obtain ⟨hown, htop, -, -, -, -, -⟩ := hpre
  rw [h2] at htop
  have hlay := env.layout
  have hW1 := hW.heapEnd_le
  have h24 : (regs .x10).toNat + 24 < 2 ^ 64 := hown.2
  have hnM := hM.2.1.2.1
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have r8 : (((M.setMem (regs .x10) c).setMem (regs .x10 + 8#64) P).setMem (regs .x10 + 16#64)
      (regs .x12)).getMem (regs .x10 + 8#64) = P := by
    rw [MachineState.getMem_setMem_ne (ne (regs .x10 + 8#64) (regs .x10 + 16#64) (by omega)),
      MachineState.getMem_setMem_eq]
  rw [vecPtr_eq, r8]
  rcases hD with ⟨h0, -⟩ | ⟨-, -, -, hP, -⟩
  · intro i hi; omega
  refine hL.keep_below hP fun b hb => ?_
  rw [MachineState.getMem_setMem_ne (ne b _ (by omega)), MachineState.getMem_setMem_ne (ne b _ (by omega)),
    MachineState.getMem_setMem_ne (ne b _ (by omega))]

/-- **The move gives `LocT`**: the clones' buffers lie above the result's block, itself above `NEXT` at the call;
    the moved element's is the argument's. -/
theorem move_loc {env : Env} {m M : MachineState} {top ret A D : Word} {regs : Reg → Word} {H : Nat}
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hW : Windows env top m) (hpre : PreT env regs m)
    (h2 : regs .x2 = top) (hM : MemOk env m top ret regs Tactic.F M) (hB : Blk env m D (regs .x12).toNat M)
    (hn : 0 < (regs .x12).toNat) (hA : A.toNat = D.toNat + 24 * ((regs .x12).toNat - 1))
    (hdone : DoneV env (EmptyFormsT m (regs .x11)) M D (regs .x12).toNat ((regs .x12).toNat - 1) H) :
    LocT env m (((M.setMem A (M.getMem (regs .x11))).setMem (A + 8#64) (M.getMem (regs .x11 + 8#64))).setMem
      (A + 16#64) (M.getMem (regs .x11 + 16#64))) D (regs .x12).toNat (vecPtr m (regs .x11)) := by
  obtain ⟨-, -, -, -, hown1, -, -⟩ := hpre
  rw [h2] at hown1
  obtain ⟨b1, b2, -⟩ := hB
  have hlay := env.layout
  have hge := hW.next_ge
  have hW1 := hW.heapEnd_le
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := by omega
  have e8 : (A + 8#64).toNat = A.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (A + 16#64).toNat = A.toNat + 16 := toNat_add_ofNat (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  have hk : ∀ b : Word, (b.toNat < A.toNat ∨ A.toNat + 24 ≤ b.toNat) →
      (((M.setMem A (M.getMem (regs .x11))).setMem (A + 8#64) (M.getMem (regs .x11 + 8#64))).setMem
        (A + 16#64) (M.getMem (regs .x11 + 16#64))).getMem b = M.getMem b := fun b hb => by
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega))]
  have h24 : (regs .x11).toNat + 24 < 2 ^ 64 := hown1.2
  have hel : ∀ b : Word, (regs .x11).toNat ≤ b.toNat → b.toNat < (regs .x11).toNat + 24 →
      M.getMem b = m.getMem b := fun b c1 c2 =>
    Runtime.ReserveT.getMem_owned hM.2.1 hown1 hnx (by omega) ⟨c1, c2⟩ id
  have x8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
  have r8 : (((M.setMem A (M.getMem (regs .x11))).setMem (A + 8#64) (M.getMem (regs .x11 + 8#64))).setMem
      (A + 16#64) (M.getMem (regs .x11 + 16#64))).getMem (A + 8#64) = m.getMem (regs .x11 + 8#64) := by
    rw [MachineState.getMem_setMem_ne (ne (A + 8#64) (A + 16#64) (by omega)), MachineState.getMem_setMem_eq,
      hel _ (by omega) (by omega)]
  have hold := DoneV.keep (M' := (((M.setMem A (M.getMem (regs .x11))).setMem (A + 8#64)
    (M.getMem (regs .x11 + 8#64))).setMem (A + 16#64) (M.getMem (regs .x11 + 16#64)))) hdone (by omega) (by omega)
    (by rw [Tactic.next_setMem (fun e => by rw [e] at e16; omega), Tactic.next_setMem (fun e => by
      rw [e] at e8; omega), Tactic.next_setMem (fun e => by rw [e] at hA; omega)]) fun b hb => hk b (by omega)
  intro i hi
  rcases Nat.lt_or_ge i ((regs .x12).toNat - 1) with hi' | hi'
  · rcases (hold.1 i hi').2.1 with h0 | ⟨f1, -⟩
    · exact .inl h0
    · exact .inr (.inl (by omega))
  · have : D + BitVec.ofNat 64 (24 * i) = A := BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega)
    rw [this, vecPtr_eq, vecPtr_eq, r8]
    exact .inr (.inr rfl)

set_option rv_sym.heap true in
/-- **The return**, from instruction 120 (`FromElemVecFormT.exit` with the second postcondition). -/
theorem exit {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (R : Reg → Word) (M : MachineState) (hR : R .x2 = top + 18446744073709551520#64) (hK : Kept regs R)
    (hM : MemOk env m top ret regs (SretVecOut regs m) M) (hPost : ∀ r, PostT env regs m r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 120, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩, hF, hS, hc⟩ := hM
  obtain ⟨k24, k25, k26, k27⟩ := hK
  rv_introT hR
  rv_symT hp with [_hL]
  exact ⟨⟨rfl, t2, t3, t4, t5, t6, t7, t8, t9, k24, k25, k26, k27⟩, hF, hS, hPost _⟩

set_option rv_sym.heap true in
/-- **The result's header**, from instruction 114 (`FromElemVecFormT.fin` with `LocT`). -/
theorem fin {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ c P R M, XRegs top c P regs R → MemOk env m top ret regs Tactic.F M →
      Res env (EmptyFormsT m (regs .x11)) m M (regs .x12) c P →
      LocT env m M P (regs .x12).toNat (vecPtr m (regs .x11)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ := by
  intro c P R M ⟨r2, r8, r9, r10, r18, hK⟩ hM hD hLo
  obtain ⟨hMf, hPost⟩ := fin_post hlim hW hpre h2 hM hD hLo
  have hcM : M.code = m.code := hM.2.2.2
  have hex := exit hp hL hk hlim hW h16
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
  clear hD hLo
  rv_introT hR
  rv_symT hp stop [120] with [hL]
  exact hex _ _ rfl hK hMf hPost

set_option rv_sym.heap true in
/-- **The move**, from instruction 86 (`FromElemVecFormT.move` with the second postcondition). -/
theorem move {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ D H R M, JRegs top D regs R → (R .x23).toNat = D.toNat + 24 * ((regs .x12).toNat - 1) →
      0 < (regs .x12).toNat → MemOk env m top ret regs Tactic.F M → Blk env m D (regs .x12).toNat M →
      DoneV env (EmptyFormsT m (regs .x11)) M D (regs .x12).toNat ((regs .x12).toNat - 1) H →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 86, ret, top⟩ :: rest, R, M⟩ := by
  intro D H R M ⟨r2, r8, r9, r18, r19, hK⟩ h23 hn hM hB hdone
  have hfin := fin hp hL hk hlim hW h16 hpre h2
  obtain ⟨hM3, hres⟩ := move_mem hlim hW hpre h2 hM hB hn h23 hdone
  have hlo := move_loc hlim hW hpre h2 hM hB hn h23 hdone
  have hcM : M.code = m.code := hM.2.2.2
  obtain ⟨-, -, -, -, hown1, hV, -⟩ := hpre
  obtain ⟨b1, b2, b3⟩ := hB
  have h24 : (regs .x11).toNat + 24 < 2 ^ 64 := hown1.2
  have hv := hV.1
  have hlay := env.layout
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnM := hM.2.1.2.1
  have hlo' : True → _ := fun _ => hlo
  have hres' : True → _ := fun _ => hres
  clear hdone hV hlo hres
  have hR := And.intro r2 (And.intro r8 (And.intro r9 (And.intro r18 r19)))
  rv_introT hR
  rv_symT hp stop [114] with [hL]
  exact hfin _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, hK⟩ hM3 (hres' trivial) (hlo' trivial)

set_option rv_sym.heap true in
/-- **The loop**, from its head (`FromElemVecFormT.loop` with the second postcondition). -/
theorem loop {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 96 + needC ≤ need)
    (hcl : CloneFormsFreshT.SpecT env p L.clone.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) {D : Word} :
    ∀ k R M, LInv env m top ret regs D k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 60, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  have hmove := move hp hL hk hlim hW h16 hpre h2
  refine Total.loop (I := rvIsa) (LInv env m top ret regs D) fun k R M hI ih => ?_
  obtain ⟨⟨r2, r8, r9, r18, r19, hK⟩, r20, r21, h22, j, hjk, h23, hM, hB, hdone⟩ := hI
  have haft := after hp hL hlim hW h16 (D := D) (k := k) (j := j)
    (fun hk0 R' M' h => ih (k - 1) R' M' (by omega) h) hmove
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
  have hR := And.intro r2 (And.intro r8 (And.intro r9 (And.intro r18 (And.intro r19 (And.intro r20 r21)))))
  clear hdone hV hM hB
  rv_introT hR
  rv_symT hp stop [70] with [hL] using [hcl]
  all_goals try exact hFt
  exact haft _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, hK⟩ rfl rfl h22 hjk h23 (hM' trivial) (hB' trivial) (hdone' trivial)
    hret1_14 hret1_15 hret1_27 (fun b hb => by
      have h' : InRange (top + 18446744073709551520#64) 24 b := hb
      unfold InRange at h'; rw [e96] at h'; omega)
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩ (by rw [hret1_22]; exact hret1_23)
    (by rw [hret1_22]; exact hret1_24) (by rw [hret1_22]; exact hret1_25)
    fun hE k hk => by rw [hret1_22] at hk; rw [(hret1_26 k hk).1]; exact hEsrc hE k hk

set_option rv_sym.heap true in
/-- **`<Vec<Form> as SpecFromElem>::from_elem` is total with the second contract**, with 96 bytes of stack beyond
    its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needC needD needH : Nat} (hnA : 96 + needA ≤ need) (hnC : 96 + needC ≤ need)
    (hnD : 96 + needD ≤ need) (hnH : 96 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hcl : CloneFormsFreshT.SpecT env p L.clone.idx needC)
    (hdr : DropSpecT env p L.dropGlueVecForm.idx needD) (hhe : Aborts env p L.handleError.idx needH) :
    SpecT env p i need := by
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
    exact fin hp hL hk hlim hpre_22 hpre_21 hpre hpre_2 0#64 8#64 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hM1
      (.inl ⟨by rw [hc]; rfl, rfl, rfl⟩) fun i hi => by omega
  · rw [s24]; omega
  · -- one element: the move
    have hM2 := call_ok hlim hpre_5 hret2_14 hret2_15 hret2_19 keep2_1
    have hn1 : (regs .x12).toNat = 1 := by rw [hc]; rfl
    rw [s24] at hret2_18
    exact move hp hL hk hlim hpre_22 hpre_21 hpre hpre_2 (r2 .x10) 0 _ m2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by simp only [Tactic.rf]; omega) (by omega) hM2 ⟨hret2_16, by omega, hret2_17⟩
      ⟨fun _ h => absurd h (by omega), fun _ _ _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩
  · -- into the loop
    have hM2 := call_ok hlim hpre_5 hret2_14 hret2_15 hret2_19 keep2_1
    have hn0 : (regs .x12).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq h)
    have hn1 : (regs .x12).toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [s24] at hret2_18
    refine loop hp hL hnC hcl hk hstop hpre_3 hpre_22 hpre_21 hpre hpre_2 (D := r2 .x10) ((regs .x12).toNat - 2) _ _
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, 0, by omega, by simp only [Tactic.rf]; omega,
        hM2, ⟨hret2_16, by omega, hret2_17⟩,
        ⟨fun _ h => absurd h (by omega), fun _ _ _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩⟩
    simp only [Tactic.rf]
    rw [BitVec.toNat_add, BitVec.toNat_add, s24]
    simp only [BitVec.toNat_ofNat]
    omega

end Rv64mc.Proof.Layout.FromElemVecFormFreshT

/-- info: 'Rv64mc.Proof.Layout.FromElemVecFormFreshT.total' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FromElemVecFormFreshT.total
