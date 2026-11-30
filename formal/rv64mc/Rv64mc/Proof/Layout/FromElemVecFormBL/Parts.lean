/-
  Rv64mc.Proof.Layout.FromElemVecFormBL.Parts

  The lengths of `<Vec<Form> as SpecFromElem>::from_elem`'s (160) copies, for `FromElemVecFormBL`: each element of
  the result as long as the argument (`CopyLen`). The copies made so far carry it as `LenV`: a clone's length is its
  source's (`CloneT.ClonePostT`), and the moved element's header is the argument's. `step_len`, `move_len` and
  `fin_len` keep it through the stores of a clone's header, of the moved element and of the result's header;
  `exitL`, `finL` and `moveL` are `FromElemVecFormFreshT`'s `exit`, `fin` and `move` with `CopyLen` in the
  postcondition (`PostL`).

  ## Main definitions

  * `LenV`, `CopyLen`, `PostL`

  ## Main results

  * `LenV.keep`, `step_len`, `move_len`, `fin_len`, `exitL`, `finL`, `moveL`
-/

import Rv64mc.Proof.Layout.FromElemVecFormB

namespace Rv64mc.Proof.Layout.FromElemVecFormBL

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FromElemVecFormT (PreT EmptyFormsT Res MemOk Blk DoneV JRegs XRegs Kept hdr_keep
  fin_mem move_mem)
open Rv64mc.Proof.Layout.FromElemVecFormFreshT (PostT LocT fin_post move_loc)
open Rv64mc.Gen.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal (Link tmpl)

/-- **The first `j` `Vec<Form>`s from `D` each `L` long.** -/
def LenV (M : MachineState) (D : Word) (j : Nat) (L : Word) : Prop :=
  ∀ i, i < j → vecLen M (D + BitVec.ofNat 64 (24 * i)) = L

/-- **Each element of the result as long as the argument** (`BusBalB.PB.CopyLen`). -/
def CopyLen (regs : Reg → Word) (m : MachineState) (m' : MachineState) : Prop :=
  ∀ i, i < (regs .x12).toNat →
    vecLen m' (vecPtr m' (regs .x10) + BitVec.ofNat 64 (24 * i)) = vecLen m (regs .x11)

/-- The postcondition with the copies' lengths. -/
def PostL (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ CopyLen regs m m'

variable {env : Env}

/-- **`LenV` is kept** by a memory agreeing on the headers. -/
theorem LenV.keep {M M' : MachineState} {D L : Word} {j : Nat} (h : LenV M D j L) (hD : D.toNat + 24 * j < 2 ^ 64)
    (hk : ∀ b : Word, D.toNat ≤ b.toNat → b.toNat < D.toNat + 24 * j → M'.getMem b = M.getMem b) :
    LenV M' D j L := fun i hi => by
  have e : (D + BitVec.ofNat 64 (24 * i)).toNat = D.toNat + 24 * i := toNat_add_ofNat (by omega)
  rw [(hdr_keep (by rw [e]; omega) fun b c1 c2 => hk b (by rw [e] at c1; omega) (by rw [e] at c2; omega)).2]
  exact h i hi

/-- **A clone's header stored at slot `j`** (`FromElemVecFormT.step_mem`'s memory): the slots before kept, the new
    one the clone's length. -/
theorem step_len {m M M1 : MachineState} {top ret A D L : Word} {regs : Reg → Word} {out : Word → Prop} {n j : Nat}
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hM : MemOk env m top ret regs Tactic.F M)
    (hB : Blk env m D n M) (hj : j < n) (hA : A.toNat = D.toNat + 24 * j) (hlen : LenV M D j L)
    (hF1 : env.Frame (top + 18446744073709551520#64) out M M1)
    (hout : ∀ b, out b → top.toNat - 96 ≤ b.toNat ∧ b.toNat < top.toNat - 72)
    (hcl : vecLen M1 (top + 18446744073709551520#64) = L) :
    LenV (((M1.setMem A (M1.getMem (top + 18446744073709551520#64))).setMem (A + 8#64)
      (M1.getMem (top + 18446744073709551528#64))).setMem (A + 16#64) (M1.getMem (top + 18446744073709551536#64)))
      D (j + 1) L := by
  have hlay := env.layout
  obtain ⟨-, b2, -⟩ := hB
  have hnM := hM.2.1.2.1
  have e96 := CloneFormsT.es (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have hk1 : ∀ a : Word, a.toNat < (env.next M).toNat → M1.getMem a = M.getMem a := fun a h1 =>
    hF1.2.2 a fun hw => by
      rcases hw with hw | hw | hw | hw
      · omega
      · omega
      · rw [hw] at h1; omega
      · have := hout a hw; omega
  have e8 : (A + 8#64).toNat = A.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (A + 16#64).toNat = A.toNat + 16 := toNat_add_ofNat (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
  · refine LenV.keep hlen (by omega) (fun b c1 c2 => ?_) i hi
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega)), hk1 b (by omega)]
  · have hAi : D + BitVec.ofNat 64 (24 * i) = A := BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega)
    have a16 : top + 18446744073709551520#64 + 16#64 = top + 18446744073709551536#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hAi, vecLen_eq, MachineState.getMem_setMem_eq, ← a16, ← vecLen_eq, hcl]

/-- **The element moved to the last slot** (`FromElemVecFormT.move_mem`'s memory): all `n` slots the argument's
    length. -/
theorem move_len {m M : MachineState} {top ret A D : Word} {regs : Reg → Word}
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hW : Windows env top m) (hpre : PreT env regs m)
    (h2 : regs .x2 = top)
    (hM : MemOk env m top ret regs Tactic.F M) (hB : Blk env m D (regs .x12).toNat M) (hn : 0 < (regs .x12).toNat)
    (hA : A.toNat = D.toNat + 24 * ((regs .x12).toNat - 1))
    (hlen : LenV M D ((regs .x12).toNat - 1) (vecLen m (regs .x11))) :
    LenV (((M.setMem A (M.getMem (regs .x11))).setMem (A + 8#64) (M.getMem (regs .x11 + 8#64))).setMem
      (A + 16#64) (M.getMem (regs .x11 + 16#64))) D (regs .x12).toNat (vecLen m (regs .x11)) := by
  obtain ⟨-, -, -, -, hown1, -, -⟩ := hpre
  rw [h2] at hown1
  obtain ⟨b1, b2, -⟩ := hB
  have hlay := env.layout
  have hge := hW.next_ge
  have hW1 := hW.heapEnd_le
  have hnM := hM.2.1.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := by omega
  have e8 : (A + 8#64).toNat = A.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (A + 16#64).toNat = A.toNat + 16 := toNat_add_ofNat (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  have h24 : (regs .x11).toNat + 24 < 2 ^ 64 := hown1.2
  have x16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
  have hel : M.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64) :=
    Runtime.ReserveT.getMem_owned hM.2.1 hown1 hnx (by omega) ⟨by omega, by omega⟩ id
  intro i hi
  rcases Nat.lt_or_ge i ((regs .x12).toNat - 1) with hi' | hi'
  · refine LenV.keep hlen (by omega) (fun b c1 c2 => ?_) i hi'
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega))]
  · have : D + BitVec.ofNat 64 (24 * i) = A := BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega)
    rw [this, vecLen_eq, MachineState.getMem_setMem_eq, hel, ← vecLen_eq]

/-- **The result's three stores** give `CopyLen` from `LenV` of its block. -/
theorem fin_len {m M : MachineState} {top ret c P : Word} {regs : Reg → Word}
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hW : Windows env top m) (hpre : PreT env regs m)
    (h2 : regs .x2 = top) (hM : MemOk env m top ret regs Tactic.F M)
    (hD : Res env (EmptyFormsT m (regs .x11)) m M (regs .x12) c P)
    (hlen : LenV M P (regs .x12).toNat (vecLen m (regs .x11))) :
    CopyLen regs m
      (((M.setMem (regs .x10) c).setMem (regs .x10 + 8#64) P).setMem (regs .x10 + 16#64) (regs .x12)) := by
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
  unfold CopyLen
  rw [vecPtr_eq, r8]
  rcases hD with ⟨h0, -⟩ | ⟨-, -, -, hP, -⟩
  · intro i hi; omega
  exact hlen.keep (by omega) fun b _ hb => by
    rw [MachineState.getMem_setMem_ne (ne b _ (by omega)), MachineState.getMem_setMem_ne (ne b _ (by omega)),
      MachineState.getMem_setMem_ne (ne b _ (by omega))]

set_option rv_sym.heap true in
/-- **The return**, from instruction 120 (`FromElemVecFormFreshT.exit` with `PostL`). -/
theorem exitL {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostL env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (R : Reg → Word) (M : MachineState) (hR : R .x2 = top + 18446744073709551520#64) (hK : Kept regs R)
    (hM : MemOk env m top ret regs (SretVecOut regs m) M) (hPost : ∀ r, PostL env regs m r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 120, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩, hF, hS, hc⟩ := hM
  obtain ⟨k24, k25, k26, k27⟩ := hK
  rv_introT hR
  rv_symT hp with [_hL]
  exact ⟨⟨rfl, t2, t3, t4, t5, t6, t7, t8, t9, k24, k25, k26, k27⟩, hF, hS, hPost _⟩

set_option rv_sym.heap true in
/-- **The result's header**, from instruction 114 (`FromElemVecFormFreshT.fin` with `LenV` of the block). -/
theorem finL {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostL env) SretVecOut ret top regs m r' m' →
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
  have hcM : M.code = m.code := hM.2.2.2
  have hex := exitL hp hL hk hlim hW h16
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
  clear hD hLo hLn
  rv_introT hR
  rv_symT hp stop [120] with [hL]
  exact hex _ _ rfl hK hMf fun r => ⟨hPost r, hCl⟩

set_option rv_sym.heap true in
/-- **The move**, from instruction 86 (`FromElemVecFormFreshT.move` with `LenV` of the copies). -/
theorem moveL {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostL env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ D H R M, JRegs top D regs R → (R .x23).toNat = D.toNat + 24 * ((regs .x12).toNat - 1) →
      0 < (regs .x12).toNat → MemOk env m top ret regs Tactic.F M → Blk env m D (regs .x12).toNat M →
      DoneV env (EmptyFormsT m (regs .x11)) M D (regs .x12).toNat ((regs .x12).toNat - 1) H →
      LenV M D ((regs .x12).toNat - 1) (vecLen m (regs .x11)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 86, ret, top⟩ :: rest, R, M⟩ := by
  intro D H R M ⟨r2, r8, r9, r18, r19, hK⟩ h23 hn hM hB hdone hlen
  have hfin := finL hp hL hk hlim hW h16 hpre h2
  obtain ⟨hM3, hres⟩ := move_mem hlim hW hpre h2 hM hB hn h23 hdone
  have hlo := move_loc hlim hW hpre h2 hM hB hn h23 hdone
  have hln := move_len hlim hW hpre h2 hM hB hn h23 hlen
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
  have hln' : True → _ := fun _ => hln
  clear hdone hV hlo hres hln hlen
  have hR := And.intro r2 (And.intro r8 (And.intro r9 (And.intro r18 r19)))
  rv_introT hR
  rv_symT hp stop [114] with [hL]
  exact hfin _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, hK⟩ hM3 (hres' trivial) (hlo' trivial) (hln' trivial)

end Rv64mc.Proof.Layout.FromElemVecFormBL
