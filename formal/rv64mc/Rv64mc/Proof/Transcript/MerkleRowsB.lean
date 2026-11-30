/-
  Rv64mc.Proof.Transcript.MerkleRowsB

  `Transcript::merkle` with no abort and the result's shape (`specR`): `MerkleB.specB`'s contract with `RowsOk` added
  to its postcondition, unless the slot holds `Err`, the leaves' vector has as many rows as queries (`a5`) and each
  row's length word is `leaf_words` (`a6`). Both come from the entry: the shape's check leaves the opening's paths
  `Shaped` and the queries' count the opening's (`MerkleB.loop1`'s continuation), facts of the entry's memory that
  the positions' and roots' checks need not carry. The collection (`collR`), the leaves' copy (`loop4R`), the exit
  (`finR`) and the error (`errR`) are `MerkleB.coll_ok`, `MerkleT.loop4`, `fin_ok` and `err_ok` with the rows' facts
  (`FInvR`) carried to the slot's stores; the other parts are `MerkleB`'s.

  ## Main definitions

  * `RowsOk`, `specR`, `FInvR`

  ## Main results

  * `shaped_at`, `errR`, `finR`, `loop4R`, `collR`, `keptR`, `totalR`, `totalRP`, `withinR`
-/

import Rv64mc.Proof.Transcript.MerkleB

namespace Rv64mc.Proof.Transcript.MerkleRowsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (PreT PostT PostK Ctx OffOut BaseR BaseM EInv Base OpenT DInv L4Inv FInv
  SliceKT keepLow add_ofNat_add cap_ok frame_widen offOut_out baseM_call baseM_fresh2 copy_step slices_of sliceKT_of
  shl56)
open Rv64mc.Proof.Transcript.MerkleB (merkleBudget PreB PreBP Shaped DInvB pathCharge cap_pass)
open Rv64mc.Proof.Transcript.NextScalarsT (vecT_stores)
open Rv64mc.Gen.Verifier.Transcript.Transcript.Merkle (Link tmpl)

/-- Unless the slot holds `Err`, the result's rows: as many as the queries (`a5`), each of `leaf_words` (`a6`) words
    (the length word of row `j`'s slice, at `16 j + 8` of the buffer). -/
def RowsOk (regs : Reg → Word) (m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
    m'.getMem (regs .x10 + 16#64) = regs .x15 ∧ ∀ j < (regs .x15).toNat,
      m'.getMem (m'.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 (16 * j) + 8#64) = regs .x16

/-- **`Transcript::merkle` with no abort and its rows' shape**: `MerkleB.specB` with `RowsOk` in the
    postcondition. -/
def specR (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (fun r m r' m' => PostT env r m r' m' ∧ RowsOk r m') Merkle.Out

/-- The exit's stores (instruction 288): `MerkleT.FInv`, the length the queries' count, each row of `leaf_words`. -/
def FInvR (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  FInv env ret top regs m R M ∧ R .x15 = regs .x15 ∧
    ∀ j < (R .x15).toNat, M.getMem (R .x12 + BitVec.ofNat 64 (16 * j + 8)) = regs .x16

/-- A `Shaped` path's leaf length, at the copy's offset. -/
theorem shaped_at {m : MachineState} {o w : Word} {n j : Nat} (h : Shaped m o w n) (hj : j < n) :
    m.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * j + 16)) = w := by
  rw [← add_ofNat_add]; exact h j hj

set_option hygiene false in
/-- `BaseR` and the slot's register at a stop, the memory's `BaseM` given. -/
local macro "base_regs" hm:term : term =>
  `(⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
    by rv_closeT⟩, $hm, by rv_closeT⟩)

set_option rv_sym.heap true in
/-- On an error: `MerkleT.err_ok`, `RowsOk` holding of `Err`. -/
theorem errR (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun r m r' m' => PostK env r m r' m' ∧ RowsOk r m') Merkle.Out ret top regs m
      r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 80 ≤ need) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, EInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  have hF := frame_widen hinv.2.1.1 offOut_out
  rv_introT hinv
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  rv_symT hp with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  rv_symT hp with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  have hlS := hwS.lt
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have hget : ((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) (R .x11)).getMem (regs .x10)
      = 18446744073709551615#64 := by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)), MachineState.getMem_setMem_eq]
  refine ⟨?abi, ?fr, ?st, ?pk, ?ro⟩
  case abi => exact ⟨rfl, hinv_13, hinv_14, hinv_15, hinv_16, hinv_17, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  case st =>
    have hlay := env.layout
    rcases hoS.1 with h | h
    · exact Tactic.static_store (Tactic.static_store hinv_11 (Or.inl (by omega))) (Or.inl (by rw [e8]; omega))
    · exact Tactic.static_store (Tactic.static_store hinv_11 (Or.inr (by omega))) (Or.inr (by rw [e8]; omega))
  case fr =>
    have o0 : Merkle.Out regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultVecE.byteSize]; omega⟩
    have o8 : Merkle.Out regs m (regs .x10 + 8#64) := Or.inl (by
      simp only [InRange, Layouts.ResultVecE.byteSize]; rw [e8]; omega)
    exact Tactic.frame_out (Tactic.frame_out hF o0 (hwS.ne_next (Nat.le_refl _) (by omega)))
      o8 (hwS.ne_next_add (o := 8) (by omega))
  case pk => intro h; exact absurd hget h
  case ro => intro h; exact absurd hget h

set_option rv_sym.heap true in
/-- From the exit: `MerkleT.fin_ok`, the rows' facts read through the slot's stores. -/
theorem finR (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun r m r' m' => PostK env r m r' m' ∧ RowsOk r m') Merkle.Out ret top regs m
      r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 80 ≤ need) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, FInvR env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  obtain ⟨hinv, hq15, hrow⟩ := hinv
  have hF := frame_widen hinv.1.2.1.1 offOut_out
  obtain ⟨-, hbuf, hcap, hlen, hfr, hsl⟩ := id hinv
  rv_introT hinv
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  rv_symT hp with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  rv_symT hp with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  all_goals
    have hlS := hwS.lt
    have hlay := env.layout
    have := hW.heapEnd_le
    have := hW.nextAddr_ge
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  · have o0 : Merkle.Out regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultVecE.byteSize]; omega⟩
    have o8 : Merkle.Out regs m (regs .x10 + 8#64) := Or.inl (by
      simp only [InRange, Layouts.ResultVecE.byteSize]; rw [e8]; omega)
    have o16 : Merkle.Out regs m (regs .x10 + 16#64) := Or.inl (by
      simp only [InRange, Layouts.ResultVecE.byteSize]; rw [e16]; omega)
    exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF o0 (hwS.ne_next (Nat.le_refl _) (by omega)))
      o8 (hwS.ne_next_add (o := 8) (by omega))) o16 (hwS.ne_next_add (o := 16) (by omega))
  · intro _
    refine ⟨vecT_stores hwS haS hbuf hcap hlen, fun k hk => ?_⟩
    have hfr' := hfr.resolve_left (by omega)
    obtain ⟨-, hbl, -⟩ := hbuf.resolve_left (by omega)
    unfold Env.Live at hbl
    have hnM := hF.2.1
    have hoS' := hoS
    unfold Env.Owned at hoS'
    have es : (R .x12 + BitVec.ofNat 64 (16 * k)).toNat = (R .x12).toNat + 16 * k := toNat_add_ofNat (by omega)
    have es8 : (R .x12 + BitVec.ofNat 64 (16 * k) + 8#64).toNat = (R .x12).toNat + 16 * k + 8 := by
      rw [toNat_add_ofNat (by omega), es]
    have hn : env.next (((M.setMem (regs .x10) (R .x13)).setMem (regs .x10 + 8#64) (R .x12)).setMem
        (regs .x10 + 16#64) (R .x15)) = env.next M := by
      rw [Tactic.next_setMem (hwS.ne_next_add (o := 16) (by omega)),
        Tactic.next_setMem (hwS.ne_next_add (o := 8) (by omega)), Tactic.next_setMem (hwS.ne_next (Nat.le_refl _)
        (by omega))]
    refine sliceKT_of (hsl k hk) ?_ ?_ (by rw [hn])
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16, es]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8, es]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [es]; omega))]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16, es8]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8, es8]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [es8]; omega))]
  · intro _
    refine ⟨hq15, fun j hj => ?_⟩
    rw [← hq15] at hj
    have hfr' := hfr.resolve_left (by omega)
    obtain ⟨-, hbl, -⟩ := hbuf.resolve_left (by omega)
    unfold Env.Live at hbl
    have hnM := hF.2.1
    have hoS' := hoS
    unfold Env.Owned at hoS'
    have es8 : (R .x12 + BitVec.ofNat 64 (16 * j + 8)).toNat = (R .x12).toNat + 16 * j + 8 :=
      toNat_add_ofNat (by omega)
    have hp8 : (((M.setMem (regs .x10) (R .x13)).setMem (regs .x10 + 8#64) (R .x12)).setMem (regs .x10 + 16#64)
        (R .x15)).getMem (regs .x10 + 8#64) = R .x12 := by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8, e16]; omega)), MachineState.getMem_setMem_eq]
    rw [hp8,
      show R .x12 + BitVec.ofNat 64 (16 * j) + 8#64 = R .x12 + BitVec.ofNat 64 (16 * j + 8) from add_ofNat_add _ _ _,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16, es8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8, es8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [es8]; omega))]
    exact hrow j hj

set_option rv_sym.heap true in
/-- **The leaves' copy**: `MerkleT.loop4`, each row's length the path's leaf's, `leaf_words` (`Shaped`). -/
theorem loop4R (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {o : Word} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 80 ≤ need)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hO : OpenT env m o) (hC : Ctx env top regs m)
    (hS : Shaped m o (regs .x16) (m.getMem (o + 16#64)).toNat) (hq : regs .x15 = m.getMem (o + 16#64))
    (hF : ∀ R M, FInvR env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, L4Inv env ret top regs m o k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 274, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (L4Inv env ret top regs m o) fun k R M hI ih => ?_
  have hBM := hI.1.2.1
  have hTl := hC.tT.2.1.lt
  have hTs := hC.tS
  have := hW.heapEnd_le
  have := hW.next_ge
  have := hW.nextAddr_ge
  have := env.layout
  obtain ⟨-, -, hx15, hk1, hkn, hfr, hfr2, hba, -, -, -, hcp⟩ := id hI
  obtain ⟨hPa, hPl, hPw', hPs⟩ := hO.ps.resolve_left (by omega)
  unfold Env.Live at hPl
  have hPlt := hPw'.lt
  have hnM := hBM.1.2.1
  have hbw : InWin env (R .x12) (16 * (m.getMem (o + 16#64)).toNat) := Or.inl ⟨by omega, by omega⟩
  have hx11 : (m.getMem (o + 8#64) + BitVec.ofNat 64 (16 + 56 * ((m.getMem (o + 16#64)).toNat - k))).toNat =
      (m.getMem (o + 8#64)).toNat + 16 + 56 * ((m.getMem (o + 16#64)).toNat - k) := by
    rw [toNat_add_ofNat (by omega)]; omega
  have hx14 : (R .x12 + BitVec.ofNat 64 (8 + 16 * ((m.getMem (o + 16#64)).toNat - k))).toNat =
      (R .x12).toNat + 8 + 16 * ((m.getMem (o + 16#64)).toNat - k) := by
    rw [toNat_add_ofNat (by omega)]; omega
  have w1 := hPw'.dword hW hPa (o := 56 * ((m.getMem (o + 16#64)).toNat - k) + 8)
    (x := m.getMem (o + 8#64) + BitVec.ofNat 64 (16 + 56 * ((m.getMem (o + 16#64)).toNat - k)) +
      18446744073709551608#64) (by rw [BitVec.toNat_add, hx11]; simp; omega) (by omega) (by omega)
  have w2 := hPw'.dword hW hPa (o := 56 * ((m.getMem (o + 16#64)).toNat - k) + 16)
    (x := m.getMem (o + 8#64) + BitVec.ofNat 64 (16 + 56 * ((m.getMem (o + 16#64)).toNat - k)))
    (by rw [hx11]; omega) (by omega) (by omega)
  have w3 := hbw.dword hW hba (o := 16 * ((m.getMem (o + 16#64)).toNat - k))
    (x := R .x12 + BitVec.ofNat 64 (8 + 16 * ((m.getMem (o + 16#64)).toNat - k)) + 18446744073709551608#64)
    (by rw [BitVec.toNat_add, hx14]; simp; omega) (by omega) (by omega)
  have w4 := hbw.dword hW hba (o := 16 * ((m.getMem (o + 16#64)).toNat - k) + 8)
    (x := R .x12 + BitVec.ofNat 64 (8 + 16 * ((m.getMem (o + 16#64)).toNat - k))) (by rw [hx14]; omega)
    (by omega) (by omega)
  rv_introT hI
  rv_symT hp stop [274, 288] with [(by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  all_goals
    have ea1 : (R .x12 + BitVec.ofNat 64 (8 + 16 * ((m.getMem (o + 16#64)).toNat - k)) +
        18446744073709551608#64).toNat = (R .x12).toNat + 16 * ((m.getMem (o + 16#64)).toNat - k) := by
      rw [BitVec.toNat_add, hx14]; simp; omega
    have hB2 := baseM_fresh2 (v1 := M.getMem (m.getMem (o + 8#64) +
        BitVec.ofNat 64 (16 + 56 * ((m.getMem (o + 16#64)).toNat - k)) + 18446744073709551608#64))
      (v2 := M.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (16 + 56 * ((m.getMem (o + 16#64)).toNat - k))))
      hBM hW (by omega) (by rw [ea1]; omega) (by rw [ea1]; omega) (by rw [hx14]; omega) (by rw [hx14]; omega)
    have hn2 := hB2.1.1
    have hcp2 := copy_step (M := M) (buf := R .x12) (j := (m.getMem (o + 16#64)).toNat - k)
      (A := fun j => m.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * j + 8)))
      (B := fun j => m.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * j + 16)))
      (v1 := M.getMem (m.getMem (o + 8#64) +
        BitVec.ofNat 64 (16 + 56 * ((m.getMem (o + 16#64)).toNat - k)) + 18446744073709551608#64))
      (v2 := M.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (16 + 56 * ((m.getMem (o + 16#64)).toNat - k))))
      (by omega) hcp
      (by
        have e : m.getMem (o + 8#64) + BitVec.ofNat 64 (16 + 56 * ((m.getMem (o + 16#64)).toNat - k)) +
            18446744073709551608#64 =
            m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * ((m.getMem (o + 16#64)).toNat - k) + 8) :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, hx11, toNat_add_ofNat (by omega)]; simp; omega)
        rw [e]
        exact keepLow hBM.1 hnx hTs hTl hW (by omega) (by rw [toNat_add_ofNat (by omega)]; omega))
      (by
        have e : m.getMem (o + 8#64) + BitVec.ofNat 64 (16 + 56 * ((m.getMem (o + 16#64)).toNat - k)) =
            m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * ((m.getMem (o + 16#64)).toNat - k) + 16) :=
          BitVec.eq_of_toNat_eq (by rw [hx11, toNat_add_ofNat (by omega)]; omega)
        rw [e]
        exact keepLow hBM.1 hnx hTs hTl hW (by omega) (by rw [toNat_add_ofNat (by omega)]; omega))
    have hnn : env.next ((M.setMem (R .x12 + BitVec.ofNat 64 (8 + 16 * ((m.getMem (o + 16#64)).toNat - k)) +
        18446744073709551608#64) (M.getMem (m.getMem (o + 8#64) +
        BitVec.ofNat 64 (16 + 56 * ((m.getMem (o + 16#64)).toNat - k)) + 18446744073709551608#64))).setMem
        (R .x12 + BitVec.ofNat 64 (8 + 16 * ((m.getMem (o + 16#64)).toNat - k)))
        (M.getMem (m.getMem (o + 8#64) + BitVec.ofNat 64 (16 + 56 * ((m.getMem (o + 16#64)).toNat - k))))) =
        env.next M := by
      rw [Tactic.next_setMem (Tactic.ne_of_toNat (by rw [hx14]; omega)),
        Tactic.next_setMem (Tactic.ne_of_toNat (by rw [ea1]; omega))]
  -- the next path
  · have hk2 : 2 ≤ k := by
      by_contra h
      apply hc
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hx14, hI_26]
      simp
      omega
    refine ih (k - 1) _ _ (by omega) ⟨base_regs hB2, by rv_closeT, by rv_closeT, by omega, by omega, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    all_goals simp only [Tactic.rf]
    · exact hI_23
    · rw [hnn]; omega
    · exact hI_25
    · exact hI_26
    · rw [add_ofNat_add, show 8 + 16 * ((m.getMem (o + 16#64)).toNat - k) + 16 =
        8 + 16 * ((m.getMem (o + 16#64)).toNat - (k - 1)) by omega]
    · rw [add_ofNat_add, show 16 + 56 * ((m.getMem (o + 16#64)).toNat - k) + 56 =
        16 + 56 * ((m.getMem (o + 16#64)).toNat - (k - 1)) by omega]
    · intro j hj; exact hcp2 j (by omega)
  -- every leaf copied
  · have hk1' : k = 1 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, hx14, hI_26] at this
      simp at this
      omega
    subst hk1'
    refine hF _ _ ⟨⟨base_regs hB2, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals simp only [Tactic.rf]
    · exact .inr ⟨by omega, by unfold Env.Live; rw [hnn]; omega, hI_25⟩
    · omega
    · exact Nat.le_refl _
    · exact .inr hI_23
    · exact slices_of hPs (fun j hj => hcp2 j (by omega)) hn2
    · exact hq.symm
    · intro j hj; exact (hcp2 j (by omega)).2.trans (shaped_at hS hj)

set_option rv_sym.heap true in
/-- The leaves' collection: `MerkleB.coll_ok`, no paths giving no rows. -/
theorem collR (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH : Nat} (hnA : 80 + needA ≤ need) (hnH : 80 + needH ≤ need)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {o : Word} (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hO : OpenT env m o)
    (hq : regs .x15 = m.getMem (o + 16#64)) (hfit : Fits env merkleBudget regs m)
    (hL4 : ∀ R M, L4Inv env ret top regs m o (m.getMem (o + 16#64)).toNat R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 274, ret, top⟩ :: rest, R, M⟩)
    (hF : ∀ R M, FInvR env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, DInvB env ret top regs m o R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 204, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨hI, hheap⟩ := hI
  have hBM := hI.1.2.1
  rv_introT hI
  have hnM := hBM.1.1
  have hb56 := hO.b56
  have hfit' := hfit
  unfold Fits merkleBudget at hfit'
  rw [hq] at hfit'
  unfold pathCharge at hheap
  rv_symT hp stop [274, 288] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)] using [hac, hhe]
  -- no paths: the empty vector
  · refine hF _ _ ⟨⟨base_regs hBM, Or.inl rfl, by simp only [Tactic.rf]; simp, by simp only [Tactic.rf]; simp [hc],
      Or.inl (by simp only [Tactic.rf]; simp [hc]), fun j hj => absurd hj (by simp only [Tactic.rf]; simp [hc])⟩,
      ?_, fun j hj => absurd hj (by simp only [Tactic.rf]; simp [hc])⟩
    simp only [Tactic.rf]; exact hq.symm
  · exact absurd (cap_ok hc_1).1 (by rw [hc_2]; have := (BitVec.toNat_ne_iff_ne).2 hc; simp at this ⊢; omega)
  · have := (cap_ok hc_1).2; rw [(cap_ok hc_1).1]; omega
  -- `alloc`'s budget: the roots' charges and the block within `merkleBudget`
  · simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [(cap_ok hc_1).1]
    omega
  · exact absurd (by rw [hc]; rfl) hc_2
  -- the buffer allocated: on to the copy
  · obtain ⟨e16, hle⟩ := cap_ok hc_1
    have hB1 := baseM_call hBM (by omega) hret1_14 (fun b h => h.elim) hret1_20 hret1_15
    have hn1 : 1 ≤ (m.getMem (o + 16#64)).toNat := Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq h)
    have hnx1 := hret1_14.2.1
    rw [e16] at hret1_18
    refine hL4 _ _ ⟨base_regs hB1, by rv_closeT, by rv_closeT, hn1, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_,
      fun j hj => absurd hj (by omega)⟩
    · simp only [Tactic.rf]; omega
    · simp only [Tactic.rf]; omega
    · simp only [Tactic.rf]; exact hret1_17
    · have := hW.heapEnd_le
      simp only [Tactic.rf]; rw [BitVec.toNat_add, BitVec.toNat_add, e16]; simp; omega
    · simp only [Tactic.rf, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    · simp only [Tactic.rf, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  -- `alloc`'s null: below `NEXT`, not returned
  · exfalso
    have := hW.next_ge
    have h0 := congrArg BitVec.toNat hc
    rw [show (0#64 : Word).toNat = 0 from rfl] at h0
    omega
  -- the capacity's check fails: not for an opening's paths
  · exact absurd (cap_pass hb56) hc

set_option rv_sym.heap true in
/-- **`Transcript::merkle` returns `MerkleT.PostK` and `RowsOk`** with no abort: `MerkleB.kept`, the entry's `Shaped`
    and queries' count passed to the collection and the copy. -/
theorem keptR (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataRef.InData env (MerkleT.tables L)) {need needR needC needA needH : Nat} (hnR : 80 + needR ≤ need)
    (hnC : 80 + needC ≤ need) (hnA : 80 + needA ≤ need) (hnH : 80 + needH ≤ need)
    (hro : HoldsT env p L.root.idx needR (Merkle.RootB.PreBP env)
      (fun r m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + Merkle.RootB.rootBudget r m)
      (fun regs _ => Spec.Hash.DigestOut (regs .x10)))
    (hmc : HoldsT env p L.memcmp.idx needC (Runtime.MemcmpB.PreBP env)
      (fun r m r' m' => CmpPost r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH) :
    HoldsT env p i need (PreB env) (fun r m r' m' => PostK env r m r' m' ∧ RowsOk r m') Merkle.Out := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸
    ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13, hpre_14⟩,
    ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, hpre_21, hpre_22, ⟨hpre_23, hpre_24⟩, hpre_25, hpre_26,
    hpre_27, hpre_28⟩
  clear hpre_7 hpre_8 hpre_9 hpre_11 hpre_14 hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hpre_26 hpre_27
    hpre_28
  obtain ⟨hca, hcw, -⟩ : _ ∧ inWindow (L.d_c8_14ca7de5.hi + L.d_c8_14ca7de5.lo) 8 = true ∧ _ :=
    Hash.KeccakFT.table_range (ws := Gen.Verifier.Transcript.Transcript.Merkle.d_c8_14ca7de5_words)
    hpre_32 hpre_4 (hdata _ (List.mem_cons_self ..)) (by decide) (by decide)
  obtain ⟨-, hbw, -⟩ : _ ∧ inWindow (L.d_c64_b1d69b10.hi + L.d_c64_b1d69b10.lo) 64 = true ∧ _ :=
    Hash.KeccakFT.table_range
    (ws := Gen.Verifier.Transcript.Transcript.Merkle.d_c64_b1d69b10_words) hpre_32 hpre_4
    (hdata _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by decide) (by decide)
  have hT := hC.tT
  have hTw := hT.2.1
  have hQ := hT.2.2.2
  have herr := errR env p i L hp hk hpre_3 (by omega) hpre_5 hpre_31 hpre_32 hC
  rv_symT hp stop [32, 132] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  · exact herr _ _ ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      by rv_closeT⟩, ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      by rv_closeT, by rv_closeT⟩, by rv_closeT⟩
  · have hoff := BitVec.lt_def.1 hc
    rcases hC.oP with h0 | ⟨hPa, hPl, hPw, hPs⟩
    · exact absurd hoff (by omega)
    have hPlt := hPw.lt
    have hy := MerkleT.shl24 (x := m.getMem (regs .x11 + 344#64)) (by omega)
    have hxo : (m.getMem (m.getMem (regs .x11 + 328#64) + 32#64) + (m.getMem (regs .x11 + 344#64) <<< 4 +
        m.getMem (regs .x11 + 344#64) <<< 3)).toNat = (m.getMem (m.getMem (regs .x11 + 328#64) + 32#64)).toNat +
        24 * (m.getMem (regs .x11 + 344#64)).toNat := by
      rw [BitVec.toNat_add, hy]; omega
    clear hc
    have hO := MerkleT.openT_of hPa hPl hPw hPs hoff hy
    rv_symT hp stop [82, 132] with [hL, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
    · exact hcw
    · exact MerkleT.byte_in hbw _
    have hfin := finR env p i L hp hk hpre_3 (by omega) hpre_5 hpre_31 hpre_32 hC
    have h4 := fun hS hq => loop4R env p i L hp hpre_3 (by omega) hpre_5 hpre_31 hpre_32 hO hC hS hq hfin
    have hD := fun hS hq =>
      collR env p i L hp hL hnA hnH hac hhe hpre_3 hpre_31 hpre_32 hO hq hpre_30 (h4 hS hq _) hfin
    have h2 := fun hS hq => MerkleB.loop2 env p i L hp hpre_3 (by omega) hpre_31 hpre_32 hO hC.wQ herr
      (MerkleB.mid_ok env p i L hp hpre_3 (by omega) hpre_31 hpre_32 hO hC
        (MerkleB.loop3 env p i L hp hL hnR hnC hro hmc hpre_3 hpre_5 hpre_31 hpre_32 hO hC hS hq hpre_29 hpre_30 herr
          (hD hS hq) _) (hD hS hq))
    · refine MerkleB.loop1 env p i L hp hpre_3 (by omega) hpre_5 hpre_32 hO hC herr (fun hS hq => h2 hS hq _) _ _ _
        ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, Nat.le_refl _⟩, fun j hj => absurd hj (by omega), ?nx⟩
      case nx =>
        have hlay := env.layout
        rw [Tactic.next_setMem (hTw.ne_next_add (o := 344) (by decide))]
        repeat (rw [Tactic.next_setMem]; rotate_left; exact Tactic.ne_of_toNat (by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
      all_goals try rv_closeT
      · exact Tactic.frame_out (by rv_closeT) rfl (hTw.ne_next_add (o := 344) (by decide))
      · exact shl56 hO.b56
      · simp only [Nat.sub_self, Nat.mul_zero]; exact (BitVec.add_zero _).symm
  · exact herr _ _ ⟨⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      by rv_closeT⟩, ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT,
      by rv_closeT, by rv_closeT⟩, by rv_closeT⟩

/-- **`Transcript::merkle` never aborts and gives its rows' shape**, from `keptR` and `Merkle.Out`'s frame, as
    `MerkleB.total`. -/
theorem totalR (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataRef.InData env (MerkleT.tables L)) {need needR needC needA needH : Nat} (hnR : 80 + needR ≤ need)
    (hnC : 80 + needC ≤ need) (hnA : 80 + needA ≤ need) (hnH : 80 + needH ≤ need)
    (hro : HoldsT env p L.root.idx needR (Merkle.RootB.PreBP env)
      (fun r m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + Merkle.RootB.rootBudget r m)
      (fun regs _ => Spec.Hash.DigestOut (regs .x10)))
    (hmc : HoldsT env p L.memcmp.idx needC (Runtime.MemcmpB.PreBP env)
      (fun r m r' m' => CmpPost r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH) : specR env p i need :=
  Isa.TContract.mono (keptR env p i L hp hL hdata hnR hnC hnA hnH hro hmc hac hhe) (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, ⟨hP, _⟩, _⟩, _⟩ ⟨⟨ha, hf, hst', hV, hR⟩, hc⟩ => by
      have hT := hP.1.frame (he.2 ▸ hP.2.1) hf hn (by omega) (MerkleT.out_miss hP).1 (MerkleT.out_miss hP).2
      exact ⟨⟨ha, hf, hst', ⟨hT.1, he.2 ▸ hT.2.1, hT.2.2, hV⟩, hR⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

variable {env : Env}

/-- **`totalR` from `MerkleB.PreBP`**, its precondition strengthened. -/
theorem totalRP {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specR env p i need) :
    HoldsT env p i need (PreBP env) (fun r m r' m' => PostT env r m r' m' ∧ RowsOk r m') Merkle.Out :=
  Isa.TContract.mono h (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, _⟩, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-- **The heap use of `specR`**: `MerkleB.merkleBudget`, from `specR` at every lower heap end (`HoldsT.within`). -/
theorem withinR {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specR env p i need)
    (hl : ∀ hE : Word, specR (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreBP env)
      (fun r m r' m' => (PostT env r m r' m' ∧ RowsOk r m') ∧
        (env.next m').toNat ≤ (env.next m).toNat + merkleBudget r m) Merkle.Out :=
  HoldsT.within (Pre := PreBP) (totalRP h) (fun hE => totalRP (hl hE)) fun _ _ _ _ _ h hE => MerkleB.preBP_lower h hE

end Rv64mc.Proof.Transcript.MerkleRowsB

/-- info: 'Rv64mc.Proof.Transcript.MerkleRowsB.totalR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.MerkleRowsB.totalR
