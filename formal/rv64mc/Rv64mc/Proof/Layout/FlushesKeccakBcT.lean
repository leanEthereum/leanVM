/-
  Rv64mc.Proof.Layout.FlushesKeccakBcT

  `flushes_keccak` (function 187) from the length's store after its pushes to its outer loop's head: `bytecode` over
  the pushed `Vec<Form>` (`bc_pre`, `bc_post`: `KInv.step` from `StateDerivedT.PostT`'s `KeptOrFresh`, the spare-slot
  writes fresh by `KInv.slot`), two `keccak_cell_lanes` into the frame (`FK.call`), the array of the two passes'
  words and the static table's address (`arr`, `arr_ok`), giving `OMem` at the head (`pBC`, continuing with `OCont`).
  `FK` (the saved words and the `Flushes`) is kept by frame stores outside `self` (`FK.store`) and by calls writing only
  the frame above `self` (`FK.call`).

  ## Main definitions

  * `FK`, `OMem`, `arr`, `OCont`

  ## Main results

  * `bc_pre`, `bc_post`, `FK.store`, `FK.call`, `arr_ok`, `cell_out`, `pBC`
-/

import Rv64mc.Proof.Layout.FlushesKeccakMidT
import Rv64mc.Proof.Layout.KeccakCellLanesT

namespace Rv64mc.Proof.Layout.FlushesKeccakBcT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FlushesSetT (Above)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesSetT (BCPre BCPost)
open Rv64mc.Proof.Layout.FlushesKeccakBaseT
open Rv64mc.Proof.Layout.FlushesKeccakPushT
open Rv64mc.Gen.Verifier.Layout.FlushesKeccak (Link tmpl)

variable {env : Env}

/-- **`bytecode`'s precondition** after the twelve pushes and the length's store. -/
theorem bc_pre {m M : MachineState} {top ret B : Word} {regs R' : Reg → Word} {N : Nat} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hP : PMem env top ret regs m B N 12 M) (r2 : R' .x2 = top + 18446744073709550368#64)
    (r10 : R' .x10 = top + 18446744073709550416#64) (r13 : R' .x13 = top + 18446744073709551488#64) :
    BCPre env R' (M.setMem (top + 18446744073709551504#64) 12#64) := by
  have hlay := env.layout
  have htl := hW.top_le
  have hge := hW.next_ge
  obtain ⟨-, -, -, t128, t120, t112, -, t1200, t1248⟩ := pnat (top := top) (by omega)
  obtain ⟨hM, -, hK, hNB, hmB, hB8, hBn, w0, w8, w16, hF⟩ := hP
  have hx := hM.1.2.1
  set M' := M.setMem (top + 18446744073709551504#64) 12#64 with hM'
  have kq : ∀ x : Word, x.toNat ≠ top.toNat - 112 → M'.getMem x = M.getMem x := fun x hx' => get_ne (by omega)
  have hn' : env.next M' = env.next M := kq _ (by omega)
  have hK' := hK.keep (M' := M') (.inr ⟨by omega, by omega⟩) (by omega) (by rw [hn'])
    (fun x l1 l2 => kq x (by omega)) (fun x l1 => kq x (by omega))
  obtain ⟨c0, c8, v0, v8, v16⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64 M'
  have e8 : (18446744073709551488#64 : Word) + 8#64 = 18446744073709551496#64 := rfl
  have e16 : (18446744073709551488#64 : Word) + 16#64 = 18446744073709551504#64 := rfl
  rw [e8] at c8 v8
  rw [e16] at v16
  have g0 : M'.getMem (top + 18446744073709551488#64) = 12#64 := by rw [kq _ (by omega)]; exact w0
  have g8 : M'.getMem (top + 18446744073709551496#64) = B := by rw [kq _ (by omega)]; exact w8
  have g16 : M'.getMem (top + 18446744073709551504#64) = 12#64 := MachineState.getMem_setMem_eq ..
  have hbuf : BufT env M' 12#64 B 24 :=
    .inr ⟨by omega, by unfold Env.Live; rw [hn']; simp only [BitVec.toNat_ofNat]; omega, hB8⟩
  unfold BCPre BytecodeT.PreT
  rw [r2, r10, r13]
  refine ⟨hK'.flushesT ⟨by omega, by omega⟩, by omega, hK'.1, ⟨by omega, by omega⟩,
    ⟨.inr ⟨by omega, by simp only [Layouts.Vec.byteSize]; omega⟩,
      ⟨.inr ⟨by omega, by simp only [Layouts.RawVecInner.byteSize]; omega⟩, by omega,
        by rw [c0, c8, g0, g8]; exact hbuf, by rw [c0, g0]; decide⟩, by rw [v0, v16, g0, g16]⟩, ?_⟩
  rw [v8, v16, g8, g16]
  intro j hj
  replace hj : j < 12 := by simpa using hj
  obtain ⟨Fj, Aj⟩ := hF j hj
  have hb := Fj.foot
  have hlt := FormReprT.vecT_lt Fj.1
  have ej : (B + BitVec.ofNat 64 (24 * j)).toNat = B.toNat + 24 * j := toNat_add_ofNat (by omega)
  exact FormT.keep Fj (by rw [hn']) (fun x l1 l2 => kq x (by omega)) fun x l1 l2 => kq x (by
    rcases hb with h | ⟨-, h, -⟩ <;> omega)

/-- **After `bytecode`**: the saved words, `sret`, and `KInv` with the bound at `NEXT`. -/
theorem bc_post {m M m1 : MachineState} {top ret B : Word} {regs R' r1 : Reg → Word} {N : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hP : PMem env top ret regs m B N 12 M) (r10 : R' .x10 = top + 18446744073709550416#64)
    (hf : env.Frame (top + 18446744073709550368#64) (PairT.OutT R' (M.setMem (top + 18446744073709551504#64) 12#64))
      (M.setMem (top + 18446744073709551504#64) 12#64) m1)
    (hst : env.Static m1) (hpost : BCPost env R' (M.setMem (top + 18446744073709551504#64) 12#64) r1 m1)
    (hc : m1.code = (M.setMem (top + 18446744073709551504#64) 12#64).code) :
    MemOk env top Tactic.F cs (vs ret regs) m m1 ∧ m1.getMem (top + 18446744073709550384#64) = regs .x10 ∧
      KInv env m (top + 18446744073709550416#64) (env.next m1).toNat m1 := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, t128, t120, t112, t1232, t1200, t1248⟩ := pnat (top := top) (by omega)
  obtain ⟨hM, hsr, hK, hNB, hmB, hB8, hBn, -⟩ := hP
  set M' := M.setMem (top + 18446744073709551504#64) 12#64 with hM'
  have hx := hM.1.2.1
  have kq : ∀ x : Word, x.toNat ≠ top.toNat - 112 → M'.getMem x = M.getMem x := fun x hx' => get_ne (by omega)
  have hn' : env.next M' = env.next M := kq _ (by omega)
  obtain ⟨M1, -⟩ := hM.slot (K := 104) (F := 1248) (a := top + 18446744073709551504#64) (v := 12#64)
    Runtime.SavedT.slots_le hlim (by omega) (by omega)
  have hK' := hK.keep (M' := M') (.inr ⟨by omega, by omega⟩) (by omega) (by rw [hn'])
    (fun x l1 l2 => kq x (by omega)) (fun x l1 => kq x (by omega))
  have n1 := hf.1
  have x1 := hf.2.1
  rw [hn'] at n1
  have ho : ∀ x : Word, PairT.OutT R' M' x → (top.toNat - 1200 ≤ x.toNat ∧ x.toNat < top.toNat - 1152) ∨
      ((env.next m).toNat ≤ x.toNat ∧ x.toNat < (env.next M).toNat) := fun x hx' => by
    unfold PairT.OutT at hx'
    rw [r10] at hx'
    rcases hx' with hx' | hx'
    · unfold InRange at hx'; omega
    · have := hK'.slot hx'; rw [hn'] at this; exact .inr this
  have kp : ∀ x : Word, (top.toNat - 1248 ≤ x.toNat ∨ x.toNat < (env.next m).toNat) →
      (x.toNat < top.toNat - 1200 ∨ top.toNat - 1152 ≤ x.toNat) → m1.getMem x = M'.getMem x := fun x l1 l2 =>
    fkeep hf (by rcases l1 with h | h <;> omega) (by rw [hn']; rcases l1 with h | h <;> omega)
      (fun h => by rw [h] at l1; omega) fun h => by rcases ho x h with h' | h' <;> omega
  unfold BCPost BytecodeT.PostT StateDerivedT.PostT at hpost
  rw [r10] at hpost
  obtain ⟨⟨hF1, -, -, k1, k2⟩, -⟩ := hpost
  refine ⟨M1.call (K := 104) (Runtime.SavedT.slots_le) (by omega) (by omega) hf hc hst (fun x hx' => ?_)
    (fun x l1 l2 => kp x (.inl (by omega)) (.inr (by omega))), ?_, hK'.step (by rw [hn']; omega) hF1 k1 k2⟩
  · rcases ho x hx' with h | h
    · exact Tactic.mw_stack ⟨by omega, by omega⟩
    · exact Tactic.mw_fresh ⟨h.1, by omega⟩
  · rw [kp _ (.inl (by omega)) (.inl (by omega)), kq _ (by omega)]; exact hsr

/-- The saved words and the `Flushes`, with some bound. -/
def FK (env : Env) (top ret : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  MemOk env top Tactic.F cs (vs ret regs) m M ∧ ∃ N, KInv env m (top + 18446744073709550416#64) N M

/-- **A store into the frame**, outside `self` and the saved words, keeps `FK`. -/
theorem FK.store {m M : MachineState} {top ret a v : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (h : FK env top ret regs m M)
    (h1 : top.toNat - 1248 ≤ a.toNat) (h2 : a.toNat + 104 + 8 ≤ top.toNat)
    (h3 : a.toNat + 8 ≤ top.toNat - 1200 ∨ top.toNat - 1152 ≤ a.toNat) :
    FK env top ret regs m (M.setMem a v) := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, -, -, t1200, -⟩ := pnat (top := top) (by omega)
  obtain ⟨hM, N, hK⟩ := h
  have hx := hM.1.2.1
  obtain ⟨M1, n1⟩ := hM.slot (K := 104) (F := 1248) Runtime.SavedT.slots_le hlim h1 (by omega)
  refine ⟨M1, N, hK.keep (.inr ⟨by omega, by omega⟩) (by omega) (by rw [n1]) (fun x l1 l2 => get_ne (by omega))
    (fun x l1 => get_ne (by have := hK.2.2.1; omega))⟩

/-- **A call writing only the frame from `top - 1152` up to the saved words** (and fresh memory) keeps `FK` and
    the frame's words below `top - 1152`. -/
theorem FK.call {m M M' : MachineState} {top ret : Word} {regs : Reg → Word} {out : Word → Prop}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h : FK env top ret regs m M) (hf : env.Frame (top + 18446744073709550368#64) out M M')
    (ho : ∀ x, out x → top.toNat - 1152 ≤ x.toNat ∧ x.toNat < top.toNat - 104) (hst : env.Static M')
    (hc : M'.code = M.code) :
    FK env top ret regs m M' ∧ (∀ x : Word, top.toNat - 1248 ≤ x.toNat → x.toNat < top.toNat - 1152 →
      M'.getMem x = M.getMem x) := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, -, -, t1200, t1248⟩ := pnat (top := top) (by omega)
  obtain ⟨hM, N, hK⟩ := h
  have hx := hM.1.2.1
  have n1 := hf.1
  have x1 := hf.2.1
  have kp : ∀ x : Word, (top.toNat - 1248 ≤ x.toNat ∨ x.toNat < (env.next M).toNat) →
      (x.toNat < top.toNat - 1152 ∨ top.toNat - 104 ≤ x.toNat) → M'.getMem x = M.getMem x := fun x l1 l2 =>
    fkeep hf (by rcases l1 with h | h <;> omega) (by rcases l1 with h | h <;> omega)
      (fun h => by rw [h] at l1; omega) fun h => by have := ho x h; omega
  refine ⟨⟨hM.call (K := 104) (Runtime.SavedT.slots_le) (by omega) (by omega) hf hc hst
    (fun x hx' => by have := ho x hx'; exact Tactic.mw_stack ⟨by omega, by omega⟩)
    (fun x l1 l2 => kp x (.inl (by omega)) (.inr (by omega))), N,
    hK.keep (.inr ⟨by omega, by omega⟩) (by omega) n1 (fun x l1 l2 => kp x (.inl (by omega)) (.inl (by omega)))
      (fun x l1 => kp x (.inr (by have := hK.2.2.1; omega)) (.inl (by have := hK.2.2.1; omega)))⟩,
    fun x l1 l2 => kp x (.inl l1) (.inl l2)⟩

/-- **At the outer loop's head** (label 219): `FK`, `sret` saved, the static table's address `D` at `top - 1224`. -/
def OMem (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (D : Word) (M : MachineState) : Prop :=
  FK env top ret regs m M ∧ M.getMem (top + 18446744073709550384#64) = regs .x10 ∧
    M.getMem (top + 18446744073709550392#64) = D

/-- The array of the two passes' five words at `top - 320` and `D` at `top - 1224` (instructions 198 to 212). -/
def arr (M : MachineState) (top x18 x19 D : Word) : MachineState :=
  (((((((((M.setMem (top + 18446744073709551312#64) 0#64).setMem (top + 18446744073709551320#64) 15#64).setMem
    (top + 18446744073709551328#64) x18).setMem (top + 18446744073709551336#64) 1#64).setMem
    (top + 18446744073709551344#64) 14#64).setMem (top + 18446744073709551352#64) 1#64).setMem
    (top + 18446744073709551360#64) 40#64).setMem (top + 18446744073709551368#64) x19).setMem
    (top + 18446744073709551376#64) 0#64).setMem (top + 18446744073709550392#64) D

/-- The array's stores give `OMem`. -/
theorem arr_ok {m M : MachineState} {top ret x18 x19 D : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (h : FK env top ret regs m M)
    (hsr : M.getMem (top + 18446744073709550384#64) = regs .x10) :
    OMem env top ret regs m D (arr M top x18 x19 D) := by
  have hlay := env.layout
  have htl := hW.top_le
  have q : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 1248 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => top_sub hc (by omega)
  have a0 := q 18446744073709551312#64 304 rfl (by omega)
  have a1 := q 18446744073709551320#64 296 rfl (by omega)
  have a2 := q 18446744073709551328#64 288 rfl (by omega)
  have a3 := q 18446744073709551336#64 280 rfl (by omega)
  have a4 := q 18446744073709551344#64 272 rfl (by omega)
  have a5 := q 18446744073709551352#64 264 rfl (by omega)
  have a6 := q 18446744073709551360#64 256 rfl (by omega)
  have a7 := q 18446744073709551368#64 248 rfl (by omega)
  have a8 := q 18446744073709551376#64 240 rfl (by omega)
  have a9 := q 18446744073709550392#64 1224 rfl (by omega)
  have a10 := q 18446744073709550384#64 1232 rfl (by omega)
  refine ⟨?_, ?_, by unfold arr; rw [MachineState.getMem_setMem_eq]⟩
  · unfold arr
    repeat refine FK.store hW hlim h16 ?_ (by omega) (by omega) (by omega)
    exact h
  · unfold arr; (repeat rw [get_ne (by omega)]); exact hsr

/-- `keccak_cell_lanes`' writes, for an aligned `sret`. -/
theorem cell_out {R : Reg → Word} {M : MachineState} {a x : Word} (hr : R .x10 = a) (ha : a.toNat % 8 = 0)
    (hx : KeccakCellLanesT.CellOut R M x) : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 416 := by
  unfold KeccakCellLanesT.CellOut DwordsOf InRange at hx
  rw [toNat_alignToDword, hr] at hx
  simp only [KeccakCellLanesT.cellBytes] at hx
  omega

/-- The continuation at the outer loop's head (instruction 439), first pass: `x10 = x13 = 0`, `x22 = 13`,
    `x27 = top - 200`, `OMem`. -/
def OCont (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (D : Word) : Prop :=
  ∀ R M, R .x2 = top + 18446744073709550368#64 → R .x10 = 0#64 → R .x13 = 0#64 → R .x22 = 13#64 →
    R .x27 = top + 18446744073709551416#64 → OMem env top ret regs m D M →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 439, ret, top⟩ :: rest, R, M⟩

set_option rv_sym.heap true in
/-- **From the length's store** (label 179, pc 359): `bytecode`, the two `keccak_cell_lanes`, the array, to the outer
    loop's head. -/
theorem pBC {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB : Nat} (hnB : 1248 + needB ≤ need)
    (hbc : HoldsT env p L.bytecode.idx needB (BCPre env) (BCPost env) PairT.OutT AbortStop)
    (hcl : KeccakCellLanesT.CellLanesSafeT env p L.keccakCellLanes.idx 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {B : Word} {N : Nat} (hk : OCont env p i Q ret top rest regs m (L.d_c32_b0e6f25f.hi + L.d_c32_b0e6f25f.lo)) :
    PCont env p i Q ret top rest regs m B N 12 12#64 359 (fun R => R .x22 = 13#64) := by
  intro R M r2 r9 r8 r22 hP
  have hlim : env.stackLimit.toNat + 1248 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hP.1.2.1 hP.1.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, t112, -, -, -⟩ := pnat (top := top) (by omega)
  have hS1 : env.Static (M.setMem (top + 18446744073709551504#64) 12#64) :=
    Tactic.static_store hP.1.2.2.1 (by omega)
  replace hP : True → PMem env top ret regs m B N 12 M := fun _ => hP
  rv_introT r2
  rv_symT hp stop [439] with [hL, hnB] using [hbc, hcl]
  · rw [r8]; exact hS1
  · exact (hP trivial).1.1.2.1
  · rw [r8]; exact bc_pre hW hlim h16 (hP trivial) rfl rfl rfl
  rw [r8] at hret1_14 hret1_16 hret1_17
  obtain ⟨M1, S1, K1⟩ := bc_post hW hlim h16 (hP trivial) rfl hret1_14 hret1_15 hret1_16 hret1_17
  have e1 := top_sub (top := top) (c := 18446744073709550464#64) (k := 1152) rfl (by omega)
  have e2 := top_sub (top := top) (c := 18446744073709550880#64) (k := 736) rfl (by omega)
  obtain ⟨F2, k2⟩ := FK.call hW hlim h16 ⟨M1, _, K1⟩ hret2_14
    (fun x hx => by have := cell_out (a := top + 18446744073709550464#64) rfl (by omega) hx; omega) hret2_15 hret2_16
  obtain ⟨F3, k3⟩ := FK.call hW hlim h16 F2 hret3_14
    (fun x hx => by have := cell_out (a := top + 18446744073709550880#64) rfl (by omega) hx; omega) hret3_15 hret3_16
  have s3 : m3.getMem (top + 18446744073709550384#64) = regs .x10 := by
    have e3 := top_sub (top := top) (c := 18446744073709550384#64) (k := 1232) rfl (by omega)
    rw [k3 _ (by omega) (by omega), k2 _ (by omega) (by omega)]
    exact S1
  exact hk _ _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x10]) (by rw [Tactic.rf_get_x13])
    (by rw [Tactic.rf_get_x22, r22]) (by rw [Tactic.rf_get_x27]) (arr_ok hW hlim h16 F3 s3)

end Rv64mc.Proof.Layout.FlushesKeccakBcT
