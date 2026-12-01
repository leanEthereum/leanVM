/-
  Rv64mc.Proof.Layout.ExtendTrustedKeepT

  A second total contract of `Vec<BusBlock>::extend_trusted` over `build_layout`'s closure, beside
  `ExtendTrustedT.SpecT`, with the same precondition and frame. Its postcondition adds `Kept`: the old `BusBlock`s'
  coordinates' three words (each `BusBlock`'s first 24 bytes, a `Vec<Form>` header), read in the buffer after the
  call, are those at entry, whether `reserve` kept the buffer or moved its bytes into a fresh one. With the frame
  (the old blocks' `Form` headers and terms' blocks lie below `NEXT` at entry and apart from the buffer and header,
  so they are kept), a caller knows where each old block's coordinates point after a growing call: `old_foot`.

  The proof replays `ExtendTrustedT.total` with one more invariant, `KW`: the old `BusBlock`s' words at the buffer
  after `reserve` (`P1`) are the entry's. `reserve` gives it (`after_reserve_kw`, its kept or grown bytes), each
  clone keeps it (it writes its slot and fresh blocks only), each `BusBlock`'s six stores keep it (they go to slot
  `len + j`, past the old blocks) and so does the final length store (into the header).

  ## Main definitions

  * `KW`, `Kept`, `PostKT`, `SpecT`, `LInvK`

  ## Main results

  * `spec_of`: this contract gives `ExtendTrustedT.SpecT`
  * `old_foot`: an old block's footprint after the call lies in its footprint at entry
  * `total`
-/

import Rv64mc.Proof.Layout.ExtendTrustedT

namespace Rv64mc.Proof.Layout.ExtendTrustedKeepT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.ReserveT (ReserveSpecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Layout.CloneFormsT (es)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.PairT (Apart KeptOrFresh)
open Rv64mc.Proof.Layout.ExtendTrustedT (cnt InFoot FootApart BlocksT bufHi PreT PostT OutT MemOk Args Buf MInv
  LRegs LInv XRegs saved saved_get saved_ok slots_keep exit_post blk_mem call_mem word_of_grown cnt_toNat
  after_reserve VecFormT.foot_lt VecFormT.buf_lt InFoot.of_eq)
open Rv64mc.Gen.Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77 (Link tmpl)

/-- **The old `BusBlock`s' coordinates' words in `M` at `P`** are those in `m` at the vector `a`'s buffer: for each
    of the `len` blocks at entry, the three words of its first 24 bytes. -/
def KW (m : MachineState) (a P : Word) (M : MachineState) : Prop :=
  ∀ i, i < (vecLen m a).toNat →
    M.getMem (P + BitVec.ofNat 64 (48 * i)) = m.getMem (vecPtr m a + BitVec.ofNat 64 (48 * i)) ∧
    M.getMem (P + BitVec.ofNat 64 (48 * i) + 8#64) = m.getMem (vecPtr m a + BitVec.ofNat 64 (48 * i) + 8#64) ∧
    M.getMem (P + BitVec.ofNat 64 (48 * i) + 16#64) = m.getMem (vecPtr m a + BitVec.ofNat 64 (48 * i) + 16#64)

/-- **The old `BusBlock`s' coordinates kept**: in the buffer after the call, `m'`'s, the entry's words. -/
def Kept (m m' : MachineState) (a : Word) : Prop := KW m a (vecPtr m' a) m'

/-- The postcondition: `ExtendTrustedT.PostT` and the old `BusBlock`s' coordinates kept. -/
def PostKT (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ Kept m m' (regs .x10)

/-- **The second total contract of `Vec<BusBlock>::extend_trusted`**: `ExtendTrustedT.SpecT`'s with `Kept`. -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostKT env) OutT AbortStop

/-- **This contract gives the first.** -/
theorem spec_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecT env p i need) :
    ExtendTrustedT.SpecT env p i need :=
  Isa.TContract.mono h (fun _ _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ ⟨⟨h1, h2, h3, h4⟩, h5⟩ => ⟨⟨h1, h2, h3, h4.1⟩, h5⟩) fun _ _ _ _ _ _ _ hs => hs

/-- **An old `BusBlock`'s footprint after the call** lies in its footprint at entry, given the call's frame and
    `Kept`: the coordinates' pointer and length are the entry's, and the `Form` headers they point to, below `NEXT`
    at entry and apart from the buffer and the header, are kept. -/
theorem old_foot {env : Env} {regs : Reg → Word} {m m' : MachineState} (hpre : PreT env regs m)
    (hsp : (env.next m).toNat ≤ (regs .x2).toNat) (hF : env.Frame (regs .x2) (OutT regs m) m m')
    (hK : Kept m m' (regs .x10)) {i : Nat} (hi : i < (vecLen m (regs .x10)).toNat) (x : Word)
    (hx : InFoot m' (vecPtr m' (regs .x10) + BitVec.ofNat 64 (48 * i)) x) :
    InFoot m (vecPtr m (regs .x10) + BitVec.ofNat 64 (48 * i)) x := by
  have hlay := env.layout
  obtain ⟨-, ⟨hs1, -⟩, hblk, -⟩ := hpre
  obtain ⟨hv, hap⟩ := hblk i hi
  obtain ⟨-, k8, k16⟩ := hK i hi
  have hn := hF.2.1
  have hn0 := hF.1
  refine InFoot.of_eq (by rw [vecPtr_eq, vecPtr_eq]; exact k8) (by rw [vecLen_eq, vecLen_eq]; exact k16)
    (fun y h1 h2 => ?_) (VecFormT.buf_lt hv) hx
  have hy : InFoot m (vecPtr m (regs .x10) + BitVec.ofNat 64 (48 * i)) y := .inl ⟨h1, h2⟩
  have hlt := VecFormT.foot_lt hv hy
  have hab := hap y hy
  refine hF.2.2 y fun hw => ?_
  rcases hw with ⟨hw, -⟩ | ⟨hw, -⟩ | hw | hw | ⟨hw1, hw2⟩
  · omega
  · omega
  · rw [hw] at hlt; omega
  · unfold InRange at hw; simp only [Layouts.Vec.byteSize] at hw; omega
  · omega

/-! ## The invariant's new part -/

/-- **`KW` is kept** by a memory agreeing on the old `BusBlock`s' bytes at `P`. -/
theorem KW.keep {m M M' : MachineState} {a P : Word} (h : KW m a P M)
    (hP : P.toNat + 48 * (vecLen m a).toNat < 2 ^ 64)
    (hk : ∀ b : Word, P.toNat ≤ b.toNat → b.toNat < P.toNat + 48 * (vecLen m a).toNat →
      M'.getMem b = M.getMem b) :
    KW m a P M' := by
  intro i hi
  obtain ⟨h0, h8, h16⟩ := h i hi
  have e : (P + BitVec.ofNat 64 (48 * i)).toNat = P.toNat + 48 * i := toNat_add_ofNat (by omega)
  have e8 : (P + BitVec.ofNat 64 (48 * i) + 8#64).toNat = P.toNat + 48 * i + 8 := by
    rw [toNat_add_ofNat (by omega), e]
  have e16 : (P + BitVec.ofNat 64 (48 * i) + 16#64).toNat = P.toNat + 48 * i + 16 := by
    rw [toNat_add_ofNat (by omega), e]
  exact ⟨(hk _ (by omega) (by omega)).trans h0, (hk _ (by omega) (by omega)).trans h8,
    (hk _ (by omega) (by omega)).trans h16⟩

/-- The old `BusBlock`s lie below `N1` in the buffer after `reserve`, unless there are none. -/
theorem Buf.old {env : Env} {m : MachineState} {regs : Reg → Word} {P1 C1 : Word} {N1 : Nat}
    (hB : Buf env m regs P1 C1 N1) :
    (vecLen m (regs .x10)).toNat = 0 ∨
      (0x10000000 ≤ P1.toNat ∧ P1.toNat + 48 * (vecLen m (regs .x10)).toNat ≤ N1) := by
  obtain ⟨h1, h2, -⟩ := hB
  rcases h1 with h0 | ⟨h3, h4, -⟩
  · exact .inl (by omega)
  · exact .inr ⟨h3, by omega⟩

/-- **`KW` kept by a memory agreeing below `NEXT`**, with the old `BusBlock`s below `N1 ≤ NEXT`. -/
theorem KW.keep_low {env : Env} {m M M' : MachineState} {regs : Reg → Word} {P1 C1 : Word} {N1 : Nat}
    (h : KW m (regs .x10) P1 M) (hB : Buf env m regs P1 C1 N1) (hN : N1 ≤ (env.next M).toNat)
    (hk : ∀ b : Word, 0x10000000 ≤ b.toNat → b.toNat < (env.next M).toNat → M'.getMem b = M.getMem b) :
    KW m (regs .x10) P1 M' := by
  rcases Buf.old hB with h0 | ⟨h1, h2⟩
  · exact fun i hi => absurd hi (by omega)
  · have := (env.next M).isLt
    exact h.keep (by omega) fun b hb1 hb2 => hk b (by omega) (by omega)

/-- **`KW` kept by a `BusBlock`'s six stores** at `A`, past the old ones. -/
theorem KW.six {m M : MachineState} {a P A v0 v1 v2 v3 v4 v5 : Word} (h : KW m a P M)
    (hP : P.toNat + 48 * (vecLen m a).toNat ≤ A.toNat) (hA : A.toNat + 48 < 2 ^ 64) :
    KW m a P ((((((M.setMem A v0).setMem (A + 8#64) v1).setMem (A + 16#64) v2).setMem (A + 24#64) v3).setMem
      (A + 32#64) v4).setMem (A + 40#64) v5) := by
  refine h.keep (by omega) fun b h1 h2 => ?_
  have ne : ∀ c : Word, c.toNat < 48 → b ≠ A + c := fun c hc e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at this
    omega
  have ne0 : b ≠ A := fun e => by rw [e] at h2; omega
  rw [MachineState.getMem_setMem_ne (ne 40#64 (by decide)), MachineState.getMem_setMem_ne (ne 32#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 24#64 (by decide)), MachineState.getMem_setMem_ne (ne 16#64 (by decide)),
    MachineState.getMem_setMem_ne (ne 8#64 (by decide)), MachineState.getMem_setMem_ne ne0]

/-- **`Kept` after the final length store**, from `KW` at the buffer the header holds. -/
theorem kept_exit {env : Env} {m M : MachineState} {top ret P1 C1 v : Word} {regs : Reg → Word} {N1 j : Nat}
    (hA : Args env m top regs) (hB : Buf env m regs P1 C1 N1) (hM : MInv env m top ret regs P1 C1 N1 j M)
    (hK : KW m (regs .x10) P1 M) : Kept m (M.setMem (regs .x10 + 16#64) v) (regs .x10) := by
  have hlay := env.layout
  obtain ⟨hhd1, hhd2⟩ := hA.hdr
  obtain ⟨⟨-, hF, -, -⟩, -, c8, hN1, -⟩ := hM
  have hnM := hF.2.1
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hW := hA.2.1
  have := hW.heapEnd_le
  have hstk := hA.1
  have ne : regs .x10 + 8#64 ≠ regs .x10 + 16#64 := fun e => by have := congrArg BitVec.toNat e; omega
  have r8 : vecPtr (M.setMem (regs .x10 + 16#64) v) (regs .x10) = P1 := by
    rw [vecPtr_eq, MachineState.getMem_setMem_ne ne, c8]
  unfold Kept
  rw [r8]
  exact hK.keep_low hB hN1 fun b _ hb => MachineState.getMem_setMem_ne fun e => by rw [e, e16] at hb; omega

/-! ## The return -/

set_option rv_sym.heap true in
/-- **The return**, from instruction 118, as `ExtendTrustedT.exit` with `KW`. -/
theorem exit {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : Args env m top regs) {P1 C1 : Word} {N1 : Nat}
    (hB : Buf env m regs P1 C1 N1) :
    ∀ R M, XRegs top regs R → (R .x19).toNat = (vecLen m (regs .x10)).toNat + cnt regs m →
      MInv env m top ret regs P1 C1 N1 (cnt regs m) M → KW m (regs .x10) P1 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR h19 hM hK
  have hlay := env.layout
  obtain ⟨hPost, hF', hS', hBlk, hHi, hFr⟩ := exit_post (r := fun _ => 0#64) hA hB h19 hM
  have hKp : ∀ v, Kept m (M.setMem (regs .x10 + 16#64) v) (regs .x10) := fun v => kept_exit hA hB hM hK
  obtain ⟨-, hroom, -, -, hkf⟩ := id hB
  obtain ⟨hstk, hW, h16, -⟩ := id hA
  obtain ⟨hhd1, hhd2⟩ := hA.hdr
  obtain ⟨⟨hsl, -, -, hc0⟩, c0, c8, -⟩ := hM
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩ := hsl
  have := hW.nextAddr_ge
  have w16 : inWindow (regs .x10 + 16#64) 8 = true := by
    rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega
  clear hK
  rv_introT hR
  rv_symT hp with [_hL]
  all_goals first
    | (rw [c8, c0]; rw [vecCap_eq] at hkf; exact hkf)
    | (rw [c8, hHi, h19]; exact hBlk)
    | (rw [c8]; exact hFr)
    | exact hKp _

/-! ## The loop -/

/-- The loop's head with `KW`. -/
def LInvK (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (P1 C1 : Word) (N1 k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInv env m top ret regs P1 C1 N1 k R M ∧ KW m (regs .x10) P1 M

set_option rv_sym.heap true in
/-- **After the clone** (instruction 92), as `ExtendTrustedT.body` with `KW`. -/
theorem body {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : Args env m top regs) {P1 C1 : Word} {N1 j k : Nat}
    (hB : Buf env m regs P1 C1 N1)
    (h78 : 0 < k → ∀ R M, LInvK env m top ret regs P1 C1 N1 (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LRegs top regs m R → j + k + 1 = cnt regs m →
      (R .x22).toNat = (m.getMem (regs .x11)).toNat + 16 + 24 * j →
      (R .x23).toNat = P1.toNat + 48 * ((vecLen m (regs .x10)).toNat + j) → MInv env m top ret regs P1 C1 N1 j M →
      KW m (regs .x10) P1 M →
      VecFormT env M (top + 18446744073709551480#64) →
      ExtendTrustedT.FootIn M (top + 18446744073709551480#64) N1 (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hjk h22 h23 hM hK hS hSf
  have hlay := env.layout
  have hex := exit hp hL hk hA hB
  obtain ⟨hstk, hW, h16, -⟩ := id hA
  have := hW.nextAddr_ge
  have h144 : 144 ≤ top.toNat := by omega
  obtain ⟨hP1, hP2, hP8⟩ := hB.pos (by omega)
  have hroom := hB.2.1
  have hAw : R .x23 = P1 + BitVec.ofNat 64 (48 * ((vecLen m (regs .x10)).toNat + j)) :=
    BitVec.eq_of_toNat_eq (by rw [h23, toNat_add_ofNat (by omega)])
  have e136 := es (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
  have hs8 : top + 18446744073709551480#64 + 8#64 = top + 18446744073709551488#64 := by rw [BitVec.add_assoc]; rfl
  have hs16 : top + 18446744073709551480#64 + 16#64 = top + 18446744073709551496#64 := by
    rw [BitVec.add_assoc]; rfl
  have hcM : M.code = m.code := hM.1.2.2.2
  have hnM := hM.1.2.1.2.1
  have hN1 := hM.2.2.2.1
  have hsl := hA.src_lt (by omega)
  have e22 : (R .x22 + 24#64).toNat = (m.getMem (regs .x11)).toNat + 16 + 24 * (j + 1) := by
    rw [toNat_add_ofNat (by omega)]; omega
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR18, hR19, hR26, hR27⟩ := id hR
  have hAe : (R .x23).toNat + 48 ≤ env.heapEnd.toNat := by omega
  have hA0 : 0x10000000 ≤ (R .x23).toNat := by omega
  have w8 : (R .x23 + 8#64).toNat = (R .x23).toNat + 8 := toNat_add_ofNat (by omega)
  have w16 : (R .x23 + 16#64).toNat = (R .x23).toNat + 16 := toNat_add_ofNat (by omega)
  have w24 : (R .x23 + 24#64).toNat = (R .x23).toNat + 24 := toNat_add_ofNat (by omega)
  have w32 : (R .x23 + 32#64).toNat = (R .x23).toNat + 32 := toNat_add_ofNat (by omega)
  have w40 : (R .x23 + 40#64).toNat = (R .x23).toNat + 40 := toNat_add_ofNat (by omega)
  have hK6 : ∀ v0 v1 v2 v3 v4 v5 : Word, KW m (regs .x10) P1
      ((((((M.setMem (R .x23) v0).setMem (R .x23 + 8#64) v1).setMem (R .x23 + 16#64) v2).setMem (R .x23 + 24#64)
        v3).setMem (R .x23 + 32#64) v4).setMem (R .x23 + 40#64) v5) := fun _ _ _ _ _ _ =>
    KW.six hK (by omega) (by have := env.heapEnd.isLt; omega)
  clear hK
  rv_introT hR
  obtain ⟨hM6, -⟩ := blk_mem (u := R .x24) (w := R .x25)
    (z := M.getMem (m.getMem (regs .x11 + 32#64) + 72#64)) hA h144 hB (by omega) hM hS hSf hAw
  rw [hs8, hs16] at hM6
  rv_symT hp stop [78, 118] with [hL]
  · have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [e22, hR18]; omega)) hc
      · exact h
    clear hc
    exact h78 hk0 _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, hR18, hR19, rfl, rfl⟩, j + 1, by omega, e22,
      by show (R .x23 + 48#64).toNat = _; rw [toNat_add_ofNat (by omega), h23]; omega, hM6⟩, hK6 _ _ _ _ _ _⟩
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [e22, hR18] at this; omega
    clear hc
    have hj1 : j + 1 = cnt regs m := by omega
    rw [hj1] at hM6
    exact hex _ _ ⟨rfl, rfl, rfl, rfl⟩ hR19 hM6 (hK6 _ _ _ _ _ _)

set_option rv_sym.heap true in
/-- **The loop**, from its head (instruction 78) to the return, as `ExtendTrustedT.loop` with `KW`. -/
theorem loop {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 144 + needC ≤ need) (hcl : CloneFormsFreshT.SpecT env p L.clone.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) {P1 C1 : Word} {N1 : Nat}
    (hB : Buf env m regs P1 C1 N1) :
    ∀ k R M, LInvK env m top ret regs P1 C1 N1 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvK env m top ret regs P1 C1 N1) fun k R M hI ih => ?_
  have hlay := env.layout
  have h78 : 0 < k → ∀ R M, LInvK env m top ret regs P1 C1 N1 (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := fun hk0 R' M' h => ih (k - 1) R' M'
    (by omega) h
  obtain ⟨⟨hR, j, hjk, h22, h23, hM⟩, hK⟩ := hI
  obtain ⟨hstk, hW, h16, -, -, -, -, -, -, -, -, -, -, -, w20, a20, w21, a21, w9, a9⟩ := id hA
  have := hW.nextAddr_ge
  have h144 : 144 ≤ top.toNat := by omega
  have hsl := hA.src_lt (by omega)
  have hbd := body hp hL hk hA hB h78 (j := j)
  obtain ⟨hs, es'⟩ := hA.srcM (j := j) (by omega) hM.1.2.1
  have e16 : R .x22 = m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j) + 16#64 :=
    BitVec.eq_of_toNat_eq (by rw [h22, toNat_add_ofNat (by omega), es']; omega)
  have e8 : R .x22 + 18446744073709551608#64 = m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j) + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, h22, toNat_add_ofNat (by omega), es']
    simp only [BitVec.toNat_ofNat]
    omega
  have hBt : BufT env M (M.getMem (R .x22)) (M.getMem (R .x22 + 18446744073709551608#64)) 24 := by
    rw [e8, e16]; exact (vecT_buf hs.1).1
  have hFt : FormsT env M (M.getMem (R .x22 + 18446744073709551608#64)) (M.getMem (R .x22)).toNat := by
    rw [e8, e16]; exact hs.2
  have hcM : M.code = m.code := hM.1.2.2.2
  have hSt : env.Static M := hM.1.2.2.1
  have hnM := hM.1.2.1.2.1
  have hsw := hs.1.1
  have hsa : (m.getMem (regs .x11) + BitVec.ofNat 64 (24 * j)).toNat % 8 = 0 := hs.1.2.1.2.1
  unfold InWin at hsw
  simp only [Layouts.Vec.byteSize] at hsw
  have hW1 := hW.heapEnd_le
  have ws8 : inWindow (R .x22 + 18446744073709551608#64) 8 = true ∧
      (R .x22 + 18446744073709551608#64).toNat % 8 = 0 := by
    rw [e8, inWindow_iff, toNat_add_ofNat (by omega)]; omega
  have ws16 : inWindow (R .x22) 8 = true ∧ (R .x22).toNat % 8 = 0 := by
    rw [e16, inWindow_iff, toNat_add_ofNat (by omega)]; omega
  obtain ⟨ws8a, ws8b⟩ := ws8
  obtain ⟨ws16a, ws16b⟩ := ws16
  clear hsw hsa
  have hR' := hR
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR18, hR19, hR26, hR27⟩ := hR'
  clear hs
  rv_introT hR
  have hN1 := hM.2.2.2.1
  rv_symT hp stop [92] with [hL] using [hcl]
  · exact ws8a
  · exact ws16a
  · exact hFt
  have e136 := es (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
  have hK1 := hK.keep_low hB hN1 fun b hb1 hb2 => keep1_2 b (.inl hb2) fun hb => by
    obtain ⟨h1, -⟩ := hb
    change (top + 18446744073709551480#64).toNat ≤ b.toNat at h1
    omega
  obtain ⟨hM1, hn1⟩ := call_mem hA h144 hB (by omega) hM hret1_14 hret1_15 hret1_27 (fun b hb => by
    obtain ⟨h1, h2⟩ := hb
    change (top + 18446744073709551480#64).toNat ≤ b.toNat at h1
    change b.toNat < (top + 18446744073709551480#64).toNat + 24 at h2
    omega) keep1_2
  have hv : VecFormT env m1 (top + 18446744073709551480#64) :=
    ⟨⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, by rw [hret1_22]; exact hret1_24⟩
  have hfoot : ExtendTrustedT.FootIn m1 (top + 18446744073709551480#64) N1 (env.next m1).toNat := by
    intro x hx
    rcases hx with ⟨h1, h2⟩ | ⟨i', hi', h1, h2⟩
    · rw [hret1_22] at h2
      rcases hret1_23 with h0 | ⟨h3, h4⟩
      · omega
      · omega
    · rw [hret1_22] at hi'
      have := hret1_25 i' hi'; omega
  exact hbd _ _ ⟨rfl, rfl, rfl, rfl, rfl, hR18, hR19, rfl, rfl⟩ hjk h22 h23 hM1 hK1 hv hfoot

/-! ## The entry -/

/-- **After `reserve`**, `KW` at the buffer it leaves: the entry's buffer, whose old `BusBlock`s lie below `NEXT` and
    are kept, or a fresh one holding the old block's bytes (`Grown`). Hypotheses as `ExtendTrustedT.after_reserve`'s. -/
theorem after_reserve_kw {env : Env} {m m1 : MachineState} {top ret : Word} {regs : Reg → Word} {out : Word → Prop}
    (hA : Args env m top regs) (h144 : 144 ≤ top.toNat)
    (hF1 : env.Frame (top + 18446744073709551472#64) out (saved m top ret regs) m1)
    (hout : ∀ b, out b → b = rvCapAt (regs .x10) ∨ b = rvPtrAt (regs .x10))
    (hV1 : VecT env m1 (regs .x10) 48)
    (hkeep : cnt regs m ≤ (vecCap (saved m top ret regs) (regs .x10)).toNat -
        (vecLen (saved m top ret regs) (regs .x10)).toNat →
      vecCap m1 (regs .x10) = vecCap (saved m top ret regs) (regs .x10) ∧
        vecPtr m1 (regs .x10) = vecPtr (saved m top ret regs) (regs .x10))
    (hgrow : ¬ cnt regs m ≤ (vecCap (saved m top ret regs) (regs .x10)).toNat -
        (vecLen (saved m top ret regs) (regs .x10)).toNat →
      Grown env (saved m top ret regs) m1 (regs .x10)
        ((vecLen (saved m top ret regs) (regs .x10)).toNat + cnt regs m) 48) :
    KW m (regs .x10) (m1.getMem (regs .x10 + 8#64)) m1 := by
  have hlay := env.layout
  obtain ⟨hstk, hW, -, h2, hV, -⟩ := id hA
  obtain ⟨hhd1, hhd2⟩ := hA.hdr
  have e144 := es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have hW1 := hW.heapEnd_le
  have := hW.nextAddr_ge
  have ea8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have ea16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hsN : env.next (saved m top ret regs) = env.next m := by
    show (saved m top ret regs).getMem env.nextAddr = m.getMem env.nextAddr
    exact saved_get h144 (.inl (by omega))
  have hn1 := hF1.1
  rw [hsN] at hn1
  have hn2 := hF1.2.1
  have kLow : ∀ a : Word, a.toNat < (env.next m).toNat → m1.getMem a = m.getMem a := fun a ha => by
    have e1 : m1.getMem a = (saved m top ret regs).getMem a := hF1.2.2 a fun hw => by
      rcases hw with hw | hw | hw | hw
      · have := hw.2; rw [e144] at this; omega
      · rw [hsN] at hw; omega
      · rw [hw] at ha; omega
      · rcases hout a hw with rfl | rfl
        · rw [rvCapAt_eq] at ha; omega
        · rw [rvPtrAt_eq, ea8] at ha; omega
    rw [e1]
    exact saved_get h144 (.inl (by omega))
  have sv : ∀ b : Word, top.toNat ≤ b.toNat → (saved m top ret regs).getMem b = m.getMem b := fun b hb =>
    saved_get h144 (.inr hb)
  have hcap0 : vecCap (saved m top ret regs) (regs .x10) = vecCap m (regs .x10) := by
    rw [vecCap_eq, vecCap_eq, sv _ (by omega)]
  have hptr0 : vecPtr (saved m top ret regs) (regs .x10) = vecPtr m (regs .x10) := by
    rw [vecPtr_eq, vecPtr_eq, sv _ (by omega)]
  have hlen0 : vecLen (saved m top ret regs) (regs .x10) = vecLen m (regs .x10) := by
    rw [vecLen_eq, vecLen_eq, sv _ (by omega)]
  rw [hcap0, hlen0] at hkeep hgrow
  rw [hptr0] at hkeep
  obtain ⟨-, ⟨-, -, hB1, hB2⟩, -⟩ := hV1
  rw [rvCapAt_eq, rvPtrAt_eq] at hB1
  rw [rvCapAt_eq] at hB2
  have hbuf := hA.buf
  have hroom0 : (vecLen m (regs .x10)).toNat ≤ (vecCap m (regs .x10)).toNat := hV.2.2
  by_cases hr : cnt regs m ≤ (vecCap m (regs .x10)).toNat - (vecLen m (regs .x10)).toNat
  · obtain ⟨-, hp⟩ := hkeep hr
    rw [vecPtr_eq] at hp
    rw [hp]
    have hrefl : KW m (regs .x10) (vecPtr m (regs .x10)) m := fun _ _ => ⟨rfl, rfl, rfl⟩
    rcases hbuf with h0 | ⟨h1, h3⟩
    · exact fun i hi => absurd hi (by omega)
    · exact hrefl.keep (by have := (env.next m).isLt; omega) fun b _ hb2 => kLow b (by omega)
  · obtain ⟨g1, g2, g3⟩ := hgrow hr
    rw [rvPtrAt_eq, rvCapAt_eq, sv _ (by omega), sv _ (by omega)] at g3
    rw [rvPtrAt_eq, rvCapAt_eq] at g2
    rw [rvCapAt_eq] at g1
    unfold Env.Fresh at g2
    rw [hsN] at g2
    intro i hi
    have hC : 0 < (vecCap m (regs .x10)).toNat := by omega
    obtain ⟨hP1, hP2⟩ := hbuf.resolve_left (by omega)
    have hP8 : (vecPtr m (regs .x10)).toNat % 8 = 0 := by
      rcases (vecT_buf hV).1 with h0 | ⟨-, -, h3⟩
      · omega
      · exact h3
    obtain ⟨hQ1, hQ2, hQ8⟩ := hB1.resolve_left (by omega)
    unfold Env.Live at hQ2
    rw [vecCap_eq] at hP2 hC
    rw [vecPtr_eq] at hP1 hP2 hP8 ⊢
    have hlen : i < (m.getMem (regs .x10)).toNat := by rw [vecCap_eq] at hroom0; omega
    have wd : ∀ o, o + 8 ≤ 48 * (i + 1) → o % 8 = 0 → m1.getMem (m1.getMem (regs .x10 + 8#64) +
        BitVec.ofNat 64 o) = m.getMem (m.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 o) := fun o ho ho8 => by
      rw [word_of_grown (C := (m.getMem (regs .x10)).toNat) g3 hP8 hQ8 (by omega) (by omega) (by omega) ho8]
      exact saved_get h144 (.inl (by rw [toNat_add_ofNat (by omega)]; omega))
    have a8 : ∀ q : Word, q + BitVec.ofNat 64 (48 * i) + 8#64 = q + BitVec.ofNat 64 (48 * i + 8) := fun q => by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have a16 : ∀ q : Word, q + BitVec.ofNat 64 (48 * i) + 16#64 = q + BitVec.ofNat 64 (48 * i + 16) := fun q => by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    exact ⟨wd _ (by omega) (by omega), by rw [a8, a8]; exact wd _ (by omega) (by omega),
      by rw [a16, a16]; exact wd _ (by omega) (by omega)⟩

-- The entry steps `reserve`'s call with the thirty conjuncts of `PreT` in every goal's context: twice the default.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **`Vec<BusBlock>::extend_trusted` is total with `Kept`**, with 144 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needC : Nat} (hnR : 144 + needR ≤ need) (hnC : 144 + needC ≤ need)
    (hres : ReserveSpecT env 8 48 p L.reserve.idx needR) (hcl : CloneFormsFreshT.SpecT env p L.clone.idx needC) :
    SpecT env p i need := by
  rv_autoT hp stop [78, 118] with [hL] using [hres]
  all_goals
    have hlay := env.layout
    have h144 : 144 ≤ top.toNat := by have := hpre_30.nextAddr_ge; omega
  -- `reserve`'s precondition, read through the prologue's stores
  all_goals try
    have hx8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have hcap0 : (saved m top ret regs).getMem (regs .x10) = m.getMem (regs .x10) :=
      saved_get h144 (.inr (by rw [← hpre_2]; exact hpre_12))
    have hptr0 : (saved m top ret regs).getMem (regs .x10 + 8#64) = m.getMem (regs .x10 + 8#64) :=
      saved_get h144 (.inr (by rw [← hpre_2, hx8]; omega))
    have hSn : (saved m top ret regs).getMem env.nextAddr = m.getMem env.nextAddr :=
      saved_get h144 (.inl (by omega))
    simp only [saved] at hcap0 hptr0 hSn
    simp only [rvCapAt_eq, rvPtrAt_eq, hcap0, hptr0, Env.Live, Env.next, hSn] at hpre_9 hpre_10 hpre_11 ⊢
    first
    | exact hpre_9
    | exact hpre_10
    | exact hpre_9.imp id fun h => h.2.1
    | (rwa [vecLen_eq, vecCap_eq] at hpre_11)
  all_goals
    have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
    have hA : Args env m top regs := ⟨hlim, hpre_30, hpre_29, hpre_2,
      ⟨hpre_6, ⟨hpre_7, hpre_8, hpre_9, hpre_10⟩, hpre_11⟩, ⟨hpre_12, hpre_13⟩, hpre_14, ⟨hpre_15, hpre_16⟩, hpre_17,
      hpre_18, hpre_19, hpre_20, hpre_21, hpre_22, hpre_23, hpre_24, hpre_25, hpre_26, hpre_27, hpre_28⟩
  -- after `reserve`
  all_goals
    have hn : ((m.getMem (regs .x11 + 8#64) - m.getMem (regs .x11)) >>> 3 * 12297829382473034411#64).toNat =
        cnt regs m := cnt_toNat hpre_19 hpre_20
    rw [hn] at hret1_17 hret1_18
    have hKW := after_reserve_kw hA h144 hret1_14 (fun b hb => hb)
      ⟨hret1_19, ⟨hret1_20, hret1_21, hret1_22, hret1_23⟩, hret1_24⟩ hret1_17 hret1_18
    obtain ⟨hMI, hBuf, kTop, l1⟩ := after_reserve hA h144 hpre_5 hpre_4 hret1_14 hret1_15 hret1_25 (fun b hb => hb)
      ⟨hret1_19, ⟨hret1_20, hret1_21, hret1_22, hret1_23⟩, hret1_24⟩ hret1_16 hret1_17 hret1_18
    have ha16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
    have ha24 : (regs .x11 + 24#64).toNat = (regs .x11).toNat + 24 := toNat_add_ofNat (by omega)
    have ha32 : (regs .x11 + 32#64).toNat = (regs .x11).toNat + 32 := toNat_add_ofNat (by omega)
    have kI : ∀ o : Nat, o < 40 → ∀ b : Word, b.toNat = (regs .x11).toNat + o → m1.getMem b = m.getMem b :=
      fun o ho b hb => kTop b (by rw [← hpre_2] at *; omega) fun h => by
        unfold InRange at h; rcases hpre_18 with h' | h' <;> omega
  · -- `begin = end`: no `BusBlock`s
    have hn0 : cnt regs m = 0 := by unfold cnt; rw [hc]; simp
    exact exit hp hL hk hA hBuf _ _ ⟨rfl, rfl, rfl, rfl⟩ (by simp only [Tactic.rf]; rw [l1, hn0, Nat.add_zero])
      (hn0 ▸ hMI) hKW
  · -- into the loop
    have hn0 : 0 < cnt regs m := by
      have : (m.getMem (regs .x11 + 8#64)).toNat ≠ (m.getMem (regs .x11)).toNat := by
        intro h; apply hc; exact BitVec.eq_of_toNat_eq h
      unfold cnt; omega
    have hsl := hA.src_lt hn0
    obtain ⟨hQ1, hQ2, hQ8⟩ := hBuf.pos hn0
    have hroom := hBuf.2.1
    have hN1 := hMI.2.2.2.1
    have hnM := hMI.1.2.1.2.1
    have hdiv : (m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat = 24 * cnt regs m := by
      unfold cnt; omega
    exact loop hp hL hnC hcl hk hstop hpre_3 hA hBuf (cnt regs m - 1) _ _
      ⟨⟨⟨rfl, rfl, kI 32 (by omega) _ ha32, kI 16 (by omega) _ ha16, kI 24 (by omega) _ ha24, by
        simp only [Tactic.rf]
        rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (BitVec.le_def.2 hpre_19), toNat_add_ofNat (by omega), hdiv]
        omega, by
        simp only [Tactic.rf]
        rw [BitVec.toNat_add, l1, hn]
        have := (vecLen m (regs .x10)).isLt
        omega, rfl, rfl⟩, 0, by omega, by simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)], by
        simp only [Tactic.rf]
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          Nat.shiftLeft_eq, l1]
        have := (vecLen m (regs .x10)).isLt
        omega, hMI⟩, hKW⟩

end Rv64mc.Proof.Layout.ExtendTrustedKeepT

/-- info: 'Rv64mc.Proof.Layout.ExtendTrustedKeepT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.ExtendTrustedKeepT.total
