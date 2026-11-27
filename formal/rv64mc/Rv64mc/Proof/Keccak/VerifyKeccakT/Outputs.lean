/-
  Rv64mc.Proof.Keccak.VerifyKeccakT.Outputs

  `verify_keccak`'s parts after the layers: the segments' dispatch (`p326`, `p370`: one segment goes to the inputs'
  `sumcheck` with no committed outputs, more to the outputs' part), the committed outputs (`o371`: `open` and
  `next_scalar`; `o415`: the check; `o428`: the outputs' point by `concat`; `outs` composes them), the error stores
  into the result (`errA`, `errD`, `e404`) and the frame facts kept across calls and stores
  (`vec_fk`, `claim_fk`, `f2_fk`, `k415_fk`, `k415_set`).

  ## Main definitions

  * `E404`, `K415`

  ## Main results

  * `p326`, `p370`, `o371`, `o415`, `o428`, `outs`, `e404`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakT.Inv
import Rv64mc.Gen.Tmpl.Verifier.Keccak.VerifyKeccak
import Rv64mc.Proof.Multilinear.StackPointT

namespace Rv64mc.Proof.Keccak.VerifyKeccakT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **An `Err`'s three words stored into the result at `a`**, the tag first: `BaseM` kept, `ResOk` vacuous. -/
theorem errA {a : Word} (ha : a = regs .x10) (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (u v : Word) :
    BaseM env ret top regs m (((M.setMem a 18446744073709551615#64).setMem (a + 8#64) u).setMem (a + 16#64) v) ∧
      ResOk env (((M.setMem a 18446744073709551615#64).setMem (a + 8#64) u).setMem (a + 16#64) v)
        (regs .x10) := by
  subst ha
  have hl := hC.wS.lt
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  obtain ⟨b1, -⟩ := base_res (a := regs .x10) (v := 18446744073709551615#64) hB hC hlim (Nat.le_refl _) (by omega)
  obtain ⟨b2, -⟩ := base_res (a := regs .x10 + 8#64) (v := u) b1 hC hlim (by omega) (by omega)
  obtain ⟨b3, -⟩ := base_res (a := regs .x10 + 16#64) (v := v) b2 hC hlim (by omega) (by omega)
  refine ⟨b3, fun h => absurd ?_ h⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]

/-- `top + c + k` as `top + (c + k)`. -/
theorem add_off {c : Word} {k : Nat} :
    top + c + BitVec.ofNat 64 k = top + BitVec.ofNat 64 (c.toNat + k) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- **A frame vector's `VecT` across a call** keeping its header (`FK`) with `NEXT` not lowered. -/
theorem vec_fk {s c : Word} {n : Nat} {X : MachineState} (h : VecT env M (top + c) 16) (hk : FK top s n M X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hs : 18446744073709549072 ≤ s.toNat) (hc : 18446744073709549072 ≤ c.toNat)
    (hc2 : c.toNat + 24 ≤ 18446744073709551512) (hd : c.toNat + 24 ≤ s.toNat ∨ s.toNat + n ≤ c.toNat) :
    VecT env X (top + c) 16 := by
  have h8 : (BitVec.ofNat 64 (c.toNat + 8)).toNat = c.toNat + 8 := by rw [BitVec.toNat_ofNat]; omega
  have h16 : (BitVec.ofNat 64 (c.toNat + 16)).toNat = c.toNat + 16 := by rw [BitVec.toNat_ofNat]; omega
  refine VerifyLayerT.vec_keep3 h hn (fk_rd hk hlim hs hc (by omega)) ?_ ?_
  · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, add_off]
    exact fk_rd hk hlim hs (by omega) (by omega)
  · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, add_off]
    exact fk_rd hk hlim hs (by omega) (by omega)

/-- **A frame claim's `ClaimT` across a call** keeping its headers (`FK`) with `NEXT` not lowered. -/
theorem claim_fk {s c : Word} {n : Nat} {X : MachineState} (h : VerifyLayerT.ClaimT env M (top + c))
    (hk : FK top s n M X) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hs : 18446744073709549072 ≤ s.toNat)
    (hc : 18446744073709549072 ≤ c.toNat) (hc2 : c.toNat + 88 ≤ 18446744073709551512)
    (hd : c.toNat + 88 ≤ s.toNat ∨ s.toNat + n ≤ c.toNat) : VerifyLayerT.ClaimT env X (top + c) := by
  obtain ⟨hw, ha, h0, h24, h48⟩ := h
  refine ⟨hw, ha, vec_fk h0 hk hn hlim hs hc (by omega) (by omega), ?_, ?_⟩
  · rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, add_off] at h24 ⊢
    exact vec_fk h24 hk hn hlim hs (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)
      (by rw [BitVec.toNat_ofNat]; omega)
  · rw [show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, add_off] at h48 ⊢
    exact vec_fk h48 hk hn hlim hs (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)
      (by rw [BitVec.toNat_ofNat]; omega)

/-- **`F2` across a call** keeping the frame below `sp + 0x48` (`FK`). -/
theorem f2_fk {s : Word} {n : Nat} {X : MachineState} (h : F2 top regs M) (hk : FK top s n M X)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hs : 18446744073709549144 ≤ s.toNat) : F2 top regs X := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fk_rd hk hlim (by omega) (by decide) (by simp only [BitVec.toNat_ofNat]; omega)]; exact a
  · rw [fk_rd hk hlim (by omega) (by decide) (by simp only [BitVec.toNat_ofNat]; omega)]; exact b
  · rw [fk_rd hk hlim (by omega) (by decide) (by simp only [BitVec.toNat_ofNat]; omega)]; exact c
  · rw [fk_rd hk hlim (by omega) (by decide) (by simp only [BitVec.toNat_ofNat]; omega)]; exact d

/-- **A word of the result** at offset `k`, in a window and 8-byte aligned. -/
theorem res_dw (hC : Ctx env top regs m) (hW : Windows env top m) {k : Nat} (hk : k + 8 ≤ 88)
    (h8 : k % 8 = 0) :
    inWindow (regs .x10 + BitVec.ofNat 64 k) 8 = true ∧ (regs .x10 + BitVec.ofNat 64 k).toNat % 8 = 0 :=
  hC.wS.dword_add hW hC.aS (o := 0) (by omega) (by omega) (by omega)

/-- **The result's first word** in a window and 8-byte aligned. -/
theorem res_dw0 (hC : Ctx env top regs m) (hW : Windows env top m) :
    inWindow (regs .x10) 8 = true ∧ (regs .x10).toNat % 8 = 0 :=
  hC.wS.dword hW hC.aS (o := 0) (by omega) (by omega) (by omega)

/-- **The result's words are not the frame's**: the result is below `NEXT` at the entry or at or above `top`. -/
theorem res_ne (hC : Ctx env top regs m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) {k : Nat} (hk : k < 88) {c : Word}
    (hc : 18446744073709549072 ≤ c.toNat) :
    (regs .x10 + BitVec.ofNat 64 k).toNat ≠ (top + c).toNat := by
  have hlay := env.layout
  have hl := hC.wS.lt
  have := c.isLt
  have e : (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := toNat_add_ofNat (by omega)
  have e2 : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  rw [e, e2]
  rcases hC.oS.1 with h | h <;> omega

/-- **An `Err`'s two last stores into the result at `a`**: the payload at `a + k` (`k` of `8`, `16`), then the
    tag. -/
theorem errD {a : Word} (ha : a = regs .x10) (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) {k : Nat} (hk : k = 8 ∨ k = 16) (u : Word) :
    BaseM env ret top regs m ((M.setMem (a + BitVec.ofNat 64 k) u).setMem a 18446744073709551615#64) ∧
      ResOk env ((M.setMem (a + BitVec.ofNat 64 k) u).setMem a 18446744073709551615#64) (regs .x10) := by
  subst ha
  have hl := hC.wS.lt
  have e : (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := toNat_add_ofNat (by omega)
  obtain ⟨b1, -⟩ := base_res (a := regs .x10 + BitVec.ofNat 64 k) (v := u) hB hC hlim (by omega) (by omega)
  obtain ⟨b3, -⟩ := base_res (a := regs .x10) (v := 18446744073709551615#64) b1 hC hlim (Nat.le_refl _) (by omega)
  exact ⟨b3, fun h => absurd MachineState.getMem_setMem_eq h⟩

/-- An error's last stores (label 404): the stack pointer, the payload's offset `8` or `16` in `a4`, the result at
    `sp + 0x40`, `BaseM`. -/
def E404 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ (R .x14 = 8#64 ∨ R .x14 = 16#64) ∧
    M.getMem (top + 18446744073709549136#64) = regs .x10 ∧ BaseM env ret top regs m M

set_option rv_sym.heap true in
/-- **An error's last stores** (label 404): the payload at the result's `+ 8` or `+ 16`, then the tag. -/
theorem e404 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, E404 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 808, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h14, hA, hB⟩
  have hc0 := hB.1.2.1
  have hX := PLift.up hB
  have hY := PLift.up h14
  clear hB h14
  rv_introT h2
  rv_symT hp stop [130] with [hlim, h16]
  all_goals rcases hY.down with h14 | h14 <;> rw [h14] <;> first
      | (rw [hA]; first
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).2
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).2)
      | exact hfin _ _ ⟨rfl, errD hA hX.down hC hlim (by decide) _⟩

set_option rv_sym.heap true in
/-- **The segments' dispatch after the layers' loop** (label 326): one segment (`depth > 12`) to the inputs'
    `sumcheck` (label 441) with no committed outputs (`-1` in `s0`), more to the outputs' `open` (label 371). -/
theorem p326 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (h371 : ∀ R M, I326 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 742, ret, top⟩ :: rest, R, M⟩)
    (h441 : ∀ R M, I441 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 882, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I326 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 652, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hc0 := hI.2.2.2.2.2.2.2.2.2.2.1.2.1
  have h2 := hI.1
  have hX := PLift.up hI
  clear hI
  rv_introT h2
  rv_symT hp stop [742, 882]
  · obtain ⟨-, a19, a20, a27, a4, aF, -, aC, a23, a22, aB⟩ := hX.down
    exact h441 _ _ ⟨rfl, a19, a20, a27, a4, aF, aC, a23, a22, .inl rfl, aB⟩
  all_goals exact h371 _ _ ⟨rfl, hX.down.2⟩

set_option rv_sym.heap true in
/-- **One layer** (label 370, reached from label 289): twenty-four segments, to the outputs' `open` (label 371). -/
theorem p370 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (h371 : ∀ R M, I326 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 742, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I326 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 740, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hc0 := hI.2.2.2.2.2.2.2.2.2.2.1.2.1
  have h2 := hI.1
  have hX := PLift.up hI
  clear hI
  rv_introT h2
  rv_symT hp stop [742]
  exact h371 _ _ ⟨rfl, hX.down.2⟩

/-- After the outputs' `open` and `next_scalar` (label 415): as `I326` without the first claim, the slot's
    challenges (`s2`, `s0`) `SlOk`. -/
def K415 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧ R .x27 = regs .x11 ∧
    4 ≤ (regs .x15).toNat ∧ F2 top regs M ∧ VerifyLayerT.ClaimT env M (top + 18446744073709549312#64) ∧
    R .x23 = M.getMem (top + 18446744073709549320#64) ∧ R .x22 = M.getMem (top + 18446744073709549328#64) ∧
    SlOk env M (R .x18) (R .x8) ∧ BaseM env ret top regs m M

set_option rv_sym.heap true in
/-- **The outputs' `open` and `next_scalar`** (label 371 to 415), or an error's stores. -/
theorem o371 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needO needS : Nat} (hnO : 2544 + needO ≤ need) (hnS : 2544 + needS ≤ need)
    (hop : OpenT.specT env p L.«open».idx needO) (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, K415 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I326 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 742, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h19, h20, h27, h4, hF, hC1, hC2, h23, h22, hB⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hop' := op_sealed (ret := ret) hop hC.tO hlim hW.top_le h16 (s := 18446744073709550448#64)
    (c := 18446744073709549224#64) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hns' := ns_sealed (ret := ret) hns hC.tO hlim hW.top_le h16 (s := 18446744073709550448#64) (by decide)
    (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 := ⟨h2, h27⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hC1 (And.intro hC2 (And.intro hF (And.intro h23 h22)))))
  clear hB h2 h27 hC1 hC2 hF h23 h22
  rv_introT hR
  rv_symT hp stop [830, 130, 808] with [hL, hlim, h16] using [hop', hns']
  · unfold OpPre; exact ⟨rfl, rfl, rfl, rfl, hX.down.2.1, hX.down.1⟩
  all_goals unfold OpPost at hret1_16
  all_goals have hA1 : MachineState.getMem m1 (top + 18446744073709549136#64) = regs .x10 :=
    (f2_fk hX.down.2.2.2.1 hret1_16.2.1 hlim (by decide)).1
  iterate 6 (rw [hA1]; first
          | exact (res_dw0 hC hW).1 | exact (res_dw0 hC hW).2
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).2
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 16) (by decide) (by decide)).2)
  · exact hfin _ _ ⟨rfl, errA hA1 hret1_16.1 hC hlim _ _⟩
  · unfold TrPre; exact ⟨rfl, rfl, rfl, hret1_16.1⟩
  all_goals unfold NsPost at hret2_16
  all_goals have hA2 : MachineState.getMem m2 (top + 18446744073709549136#64) = regs .x10 :=
    (f2_fk (f2_fk hX.down.2.2.2.1 hret1_16.2.1 hlim (by decide)) hret2_16.2 hlim (by decide)).1
  all_goals first
    | (rw [hA2]; first
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).1
          | exact (res_dw hC hW (k := 8) (by decide) (by decide)).2)
    | (have hn0 : (env.next m).toNat ≤ env.heapEnd.toNat := by
          have := hX.down.1.1.1.1; have := hX.down.1.1.1.2.1; omega
       have hne := res_ne hC hn0 hlim (k := 8) (by decide) (c := 18446744073709549136#64) (by decide)
       obtain ⟨b, -⟩ := base_res (a := regs .x10 + BitVec.ofNat 64 8) (v := MachineState.getMem m2
         (top + 18446744073709550456#64)) hret2_16.1 hC hlim
         (by rw [toNat_add_ofNat (by have := hC.wS.lt; omega)]; omega)
         (by rw [toNat_add_ofNat (by have := hC.wS.lt; omega)]; omega)
       rw [hA2]
       refine e404 env p i L hp hlim h16 hW hC hfin _ _ ⟨rfl, .inr rfl, ?_, b⟩
       rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (Ne.symm hne)), hA2])
    | (have hn1 := hret1_14.1
       have hn2 := hret2_14.1
       have k1 := hret1_16.2.1
       have k2 := hret2_16.2
       have hv := vecOk_of (hret1_16.2.2 hc_1)
       simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
       obtain ⟨-, hC1, hC2, hF, h23, h22⟩ := hX.down
       refine hk _ _ ⟨rfl, h19, h20, rfl, h4, f2_fk (f2_fk hF k1 hlim (by decide)) k2 hlim (by decide),
         claim_fk (claim_fk hC2 k1 hn1 hlim (by decide) (by decide) (by decide) (by decide)) k2 hn2 hlim
           (by decide) (by decide) (by decide) (by decide), ?_, ?_, ⟨_, hv.mono hn2⟩, hret2_16.1⟩
       · rw [fk_rd (c := 18446744073709549320#64) k2 hlim (by decide) (by decide) (by decide),
           fk_rd (c := 18446744073709549320#64) k1 hlim (by decide) (by decide) (by decide)]
         exact h23
       · rw [fk_rd (c := 18446744073709549328#64) k2 hlim (by decide) (by decide) (by decide),
           fk_rd (c := 18446744073709549328#64) k1 hlim (by decide) (by decide) (by decide)]
         exact h22)

/-- **`FK` of a store into the frame** at `top + d`, for its word. -/
theorem fk_set {d v : Word} {X : MachineState} (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hd : 18446744073709549072 ≤ d.toNat) : FK top d 8 X (X.setMem (top + d) v) := by
  intro a h1 h2 h3
  have := d.isLt
  have e : (top + d).toNat = top.toNat + d.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- **`FK` of a call writing nothing of the frame**, any slot, empty. -/
theorem fk_none {s : Word} {X : MachineState} (h : ∀ a : Word, top.toNat - 2544 ≤ a.toNat → X.getMem a = M.getMem a) :
    FK top s 0 M X := fun a h1 _ _ => h a h1

/-- `K415`'s frame facts across `FK` with `NEXT` not lowered, for a slot from `sp + 0x48` apart from the claim at
    `sp + 0xf0`. -/
theorem k415_fk {s : Word} {n : Nat} {X : MachineState} (hk : FK top s n M X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hs : 18446744073709549144 ≤ s.toNat)
    (hd : s.toNat + n ≤ 18446744073709549312 ∨ 18446744073709549400 ≤ s.toNat) {x23 x22 : Word}
    (h : F2 top regs M ∧ VerifyLayerT.ClaimT env M (top + 18446744073709549312#64) ∧
      x23 = M.getMem (top + 18446744073709549320#64) ∧ x22 = M.getMem (top + 18446744073709549328#64)) :
    F2 top regs X ∧ VerifyLayerT.ClaimT env X (top + 18446744073709549312#64) ∧
      x23 = X.getMem (top + 18446744073709549320#64) ∧ x22 = X.getMem (top + 18446744073709549328#64) := by
  obtain ⟨hF, hC2, h23, h22⟩ := h
  refine ⟨f2_fk hF hk hlim hs, claim_fk hC2 hk hn hlim (by omega) (by decide) (by decide)
    (by simp only [BitVec.toNat_ofNat]; omega), ?_, ?_⟩
  · rw [fk_rd (c := 18446744073709549320#64) hk hlim (by omega) (by decide)
      (by simp only [BitVec.toNat_ofNat]; omega)]; exact h23
  · rw [fk_rd (c := 18446744073709549328#64) hk hlim (by omega) (by decide)
      (by simp only [BitVec.toNat_ofNat]; omega)]; exact h22

/-- `K415`'s frame facts across a store into the frame at `top + d`, from `sp + 0x48` apart from the claim. -/
theorem k415_set {d v : Word} (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hs : 18446744073709549144 ≤ d.toNat) (hd : d.toNat + 8 ≤ 18446744073709549312 ∨ 18446744073709549400 ≤ d.toNat)
    {x23 x22 : Word}
    (h : F2 top regs M ∧ VerifyLayerT.ClaimT env M (top + 18446744073709549312#64) ∧
      x23 = M.getMem (top + 18446744073709549320#64) ∧ x22 = M.getMem (top + 18446744073709549328#64)) :
    let X := M.setMem (top + d) v
    F2 top regs X ∧ VerifyLayerT.ClaimT env X (top + 18446744073709549312#64) ∧
      x23 = X.getMem (top + 18446744073709549320#64) ∧ x22 = X.getMem (top + 18446744073709549328#64) :=
  k415_fk (fk_set hlim (by omega)) (by rw [next_slot hlim (by omega)]) hlim hs hd h

set_option rv_sym.heap true in
/-- **The outputs' check** (label 415): when the transcript checks, `weights[0] * word` against the value (a
    mismatch to the error's stores, label 404); then label 428. -/
theorem o415 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 2544 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, K415 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 856, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, K415 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h19, h20, h27, h4, hF, hC2, h23, h22, hS, hB⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 := ⟨h2, h27⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwT := hB.2.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hC2 (And.intro h23 (And.intro h22 hS)))))
  clear hB h2 h27 hC2 hF h23 h22 hS
  rv_introT hR
  rv_symT hp stop [856, 808] with [hL, hlim, h16] using [hmul]
  · obtain ⟨b, hF, hC2, h23, h22, hS⟩ := hX.down
    exact hk _ _ ⟨rfl, h19, h20, rfl, h4, hF, hC2, h23, h22, hS, b⟩
  all_goals
    obtain ⟨b, hF, hC2, h23, h22, ⟨c, hS⟩⟩ := hX.down
    obtain ⟨b1, kk⟩ := base_none b hlim hret1_14 hret1_18 hret1_15 keep1_1
    have hn1 := hret1_14.1
    obtain ⟨hF', hC2', h23', h22'⟩ := k415_fk (s := 18446744073709550448#64)
      (fk_none fun a h => kk a (.inr h)) hn1 hlim (by decide) (by decide) ⟨hF, hC2, h23, h22⟩
  · exact e404 env p i L hp hlim h16 hW hC hfin _ _ ⟨rfl, .inl rfl, hF'.1, b1⟩
  · exact e404 env p i L hp hlim h16 hW hC hfin _ _ ⟨rfl, .inl rfl, hF'.1, b1⟩
  · exact hk _ _ ⟨rfl, h19, h20, rfl, h4, hF', hC2', h23', h22', ⟨c, hS.mono hn1⟩, b1⟩

set_option rv_sym.heap true in
/-- **The outputs' point** (label 428): `[instance, &slot].concat()` into `sp + 0x148`, to the inputs' `sumcheck`
    (label 441). -/
theorem o428 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 2544 + needC ≤ need)
    (hcc : Runtime.ConcatSliceET.SpecT env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hk : ∀ R M, I441 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 882, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, K415 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 856, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h19, h20, h27, h4, hF, hC2, h23, h22, hS, hB⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hcc' := cc_sealed (ret := ret) hcc hC.tO hlim hW.top_le h16 (s := 18446744073709549400#64)
    (a := 18446744073709550448#64) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧ R .x19 = regs .x15 := ⟨h2, h27, h19⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hc := k415_set (v := R .x8) (d := 18446744073709550472#64) hlim (by decide) (by decide)
    (k415_set (v := R .x18) (d := 18446744073709550464#64) hlim (by decide) (by decide)
    (k415_set (v := regs .x15) (d := 18446744073709550456#64) hlim (by decide) (by decide)
    (k415_set (v := M.getMem (top + 18446744073709549104#64)) (d := 18446744073709550448#64) hlim (by decide)
      (by decide)
    (k415_set (v := R .x13) (d := 18446744073709549144#64) hlim (by decide) (by decide) ⟨hF, hC2, h23, h22⟩))))
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hC2 (And.intro h23 (And.intro h22 (And.intro hS
    hc))))))
  clear hB h2 h27 h19 hC2 hF h23 h22 hS hc
  rv_introT hR
  rv_symT hp stop [882] with [hL, hlim, h16] using [hcc']
  all_goals obtain ⟨b, hF, hC2, h23, h22, ⟨c, hb, hl, -⟩, hc⟩ := hX.down
  · unfold CcPre
    refine ⟨rfl, rfl, rfl, by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; decide,
      by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; decide, fun k hk => ?_,
      bs_slot hC.tO hlim (by decide) (by decide)
      (bs_slot hC.tO hlim (by decide) (by decide) (bs_slot hC.tO hlim (by decide) (by decide)
      (bs_slot hC.tO hlim (by decide) (by decide) (bs_slot hC.tO hlim (by decide) (by decide) b))))⟩
    have hn : (env.next M).toNat ≤ (env.next ((((((M.setMem (top + 18446744073709549144#64) (R .x13)).setMem
        (top + 18446744073709550448#64) (M.getMem (top + 18446744073709549104#64))).setMem
        (top + 18446744073709550456#64) (regs .x15)).setMem (top + 18446744073709550464#64) (R .x18)).setMem
        (top + 18446744073709550472#64) (R .x8)))).toNat := by nxf; exact Nat.le_refl _
    have hsp : (top + 18446744073709549072#64).toNat ≤ top.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := top.isLt; omega
    obtain _ | _ | k := k
    · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, Nat.reduceMul, Nat.reduceAdd]
      rdf
      rw [hF.2.2.1] at hn ⊢
      exact Multilinear.StackPointT.sliceT_of_own hC.sI hW.nextAddr_ge hW.heapEnd_le (by omega) hsp
        (by omega) (Nat.le_trans hn0 hn)
    · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, Nat.reduceMul, Nat.reduceAdd]
      rdf
      exact Multilinear.StackPointT.sliceT_of_own (m := M) (top := top)
        (Multilinear.OwnSliceT.OwnSlice.of_bufT hb hl hnM) hW.nextAddr_ge hW.heapEnd_le hnM hsp (by omega) hn
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.toNat_ofNat] at hk
      omega
  · unfold VPost at hret1_16
    obtain ⟨b1, k1, hv⟩ := hret1_16
    obtain ⟨hF', hC2', h23', h22'⟩ := k415_fk k1 hret1_14.1 hlim (by decide) (by decide) hc
    have hv' := vecOk_of hv
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv'
    exact hk _ _ ⟨rfl, rfl, h20, hF.2.1, h4, hF', hC2', h23', h22', .inr hv', b1⟩

/-- **The committed outputs** (label 371 to 441): `open`, `next_scalar`, the check, the outputs' point. -/
theorem outs (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needO needS needM needC : Nat} (hnO : 2544 + needO ≤ need) (hnS : 2544 + needS ≤ need)
    (hnM : 2544 + needM ≤ need) (hnC : 2544 + needC ≤ need)
    (hop : OpenT.specT env p L.«open».idx needO) (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needS)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hcc : Runtime.ConcatSliceET.SpecT env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, I441 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 882, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I326 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 742, ret, top⟩ :: rest, R, M⟩ :=
  o371 env p i L hp hL hnO hnS hop hns hstop hstk h16 hW hC hfin
    (o415 env p i L hp hL hnM hmul hstk h16 hW hC hfin (o428 env p i L hp hL hnC hcc hstop hstk h16 hW hC hk))

end Rv64mc.Proof.Keccak.VerifyKeccakT
