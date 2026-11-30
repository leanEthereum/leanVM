/-
  Rv64mc.Proof.Keccak.OpenW.Head2

  The parts of `keccak::open`'s functional proof (`Proof/Keccak/OpenW`) from the slot's challenges to the row's
  `memset`: `OpenT.Head`'s parts re-run with values. The point's suffix length check (`p126W`); the segments'
  `eq_kernel` over `claim.point[pack_bits..]` (`p136W`, through `eq_kernel`'s functional contract: `pack_bits` did
  not wrap, as it is at most the point's length), the final claim's words into the frame; the slots' `eq_kernel`
  over the slot's challenges (`p158W`), whose header is copied to `sp + 0x20` (`a_muW_copy`); the row's `memset`
  (`p172W`, through its total and first contracts combined), which leaves the row zero (`a_row_zero`).

  ## Main definitions

  * `S136W`, `S158W`, `S172W`

  ## Main results

  * `a_st_hi`, `a_eqk_len`, `a_muW_copy`, `a_row_zero`, `p126W`, `p136W`, `p158W`, `p172W`
-/

import Rv64mc.Proof.Keccak.OpenW.Head
import Rv64mc.Proof.Multilinear.EqKernelW
import Rv64mc.Proof.Transcript.Bytes
import Rv64mc.Spec.Runtime.MemsetOwned

namespace Rv64mc.Proof.Keccak.OpenW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Proof.Keccak.OpenT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW muW_keep)
open Rv64mc.Gen.Verifier.Keccak.Open (Link tmpl)

/-- A callee's result slot (`SretVecOut`, `SretOut`) as an `InRange` of its address. -/
local macro "sout " h:ident : tactic =>
  `(tactic| (simp only [SretVecOut, Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
    Layouts.Vec.byteSize] at $h:ident; exact $h:ident))

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of the executor's register file read. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-- **A store into the frame keeps the heap and everything from `top` on.** -/
theorem a_st_hi {env : Env} {M : MachineState} {top a v : Word} (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (h1 : top.toNat - 1296 ≤ a.toNat) (h2 : a.toNat < top.toNat) :
    ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat → (M.setMem a v).getMem b = M.getMem b := by
  have hlay := env.layout
  intro b hb
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- **A store into the frame keeps `NEXT`.** -/
theorem a_st_next {env : Env} {M : MachineState} {top a v : Word} (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat)
    (h1 : top.toNat - 1296 ≤ a.toNat) : env.next (M.setMem a v) = env.next M := by
  have hlay := env.layout
  exact Tactic.next_setMem (Tactic.ne_of_toNat (by omega))

/-- **Values across two frame stores**: the transcript, a vector of `E`s at a frame word outside the stores. -/
theorem a_tr_st2 {env : Env} {M : MachineState} {top a b v w : Word} {T : Word} {tk : Model.TState}
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (ha : top.toNat - 1296 ≤ a.toNat ∧ a.toNat < top.toNat) (hb : top.toNat - 1296 ≤ b.toNat ∧ b.toNat < top.toNat)
    (ht : TranscriptAt env M T tk) (hT : top.toNat ≤ T.toNat) (hTl : T.toNat + Layouts.Transcript.byteSize < 2 ^ 64)
    (hq : ProofSafe env M top T) : TranscriptAt env ((M.setMem a v).setMem b w) T tk := by
  have n1 : env.next (M.setMem a v) = env.next M := a_st_next hlim ha.1
  refine tr_hi ht hTl hT hq (by rw [a_st_next hlim hb.1, n1]) fun x hx => ?_
  rw [a_st_hi hlim (by rw [n1]; exact hnx) hb.1 hb.2 x (by rw [n1]; exact hx), a_st_hi hlim hnx ha.1 ha.2 x hx]

theorem a_foldl_len {α β : Type} (f : List α → β → List α) (hf : ∀ x b, (f x b).length = x.length)
    (l : List β) (x : List α) : (l.foldl f x).length = x.length := by
  induction l generalizing x with
  | nil => rfl
  | cons b bs ih => rw [List.foldl_cons, ih, hf]

/-- **`eq_kernel`'s length**: `1 << (len % 64)`. -/
theorem a_eqk_len (pt : List E) : (Model.eqKernelRust pt).length = 2 ^ (pt.length % 64) := by
  have hs : ∀ (sc : Model.Scaler) (half : ℕ) (out : List E) (j : ℕ),
      (Model.eqKernelStep sc half out j).length = out.length := by
    intro sc half out j; simp [Model.eqKernelStep]
  have hp : ∀ (out : List E) (rk : E × ℕ), (Model.eqKernelPass rk.1 rk.2 out).length = out.length :=
    fun out rk => a_foldl_len _ (fun x j => hs _ _ x j) _ _
  rw [Model.eqKernelRust, a_foldl_len _ hp, List.length_set, List.length_replicate]

/-- **A vector of `E`s at `a` copied to `b`**: the three header words equal. -/
theorem a_muW_copy {env : Env} {M : MachineState} {a b : Word} {xs : List E} (h : MuW env M a xs)
    (h0 : M.getMem b = M.getMem a) (h8 : M.getMem (b + 8#64) = M.getMem (a + 8#64))
    (h16 : M.getMem (b + 16#64) = M.getMem (a + 16#64)) : MuW env M b xs := by
  obtain ⟨ptr, cap, hv, hl⟩ := h
  refine ⟨ptr, cap, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, hv.elems⟩, hl⟩
  · rw [Runtime.VecHdrT.vecPtr_eq, h8, ← Runtime.VecHdrT.vecPtr_eq]; exact hv.ptr_eq
  · rw [Runtime.VecHdrT.vecCap_eq, h0, ← Runtime.VecHdrT.vecCap_eq]; exact hv.cap_eq
  · rw [Runtime.VecHdrT.vecLen_eq, h16, ← Runtime.VecHdrT.vecLen_eq]; exact hv.len_eq

/-- Before the point's pointer is read (instruction 68): `S136`, the transcript at `t'`, `first`, the slot's
    challenges at `sp + 0xa8` and their capacity at `sp + 0x20`, the registers holding their pointer and length,
    the final claim at `sp + 0xc0`. -/
def S136W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (slot : List E) (v' : E)
    (t' : Model.TState) (R : Reg → Word) (M : MachineState) : Prop :=
  S136 env ret top regs m R M ∧ TranscriptAt env M (regs .x11) t' ∧ FstW top regs M ∧
    MuW env M (top + 18446744073709550488#64) slot ∧ EAt M (top + 18446744073709550512#64) (Model.limbs v') ∧
    slot.length = sbOf regs ∧ M.getMem (top + 18446744073709550352#64) = M.getMem (top + 18446744073709550488#64) ∧
    R .x19 = M.getMem (top + 18446744073709550496#64) ∧ R .x18 = M.getMem (top + 18446744073709550504#64)

set_option rv_sym.heap true in
/-- **The point's length against `pack_bits`, with values** (instructions 63 to 67), the slot's capacity and the
    result into the frame. -/
theorem p126W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 1296 + needF ≤ need)
    (hsf : Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {slot : List E} {v' : E} {t' : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, S136W env ret top regs m slot v' t' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S126W env ret top regs m slot v' t' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hv, hB, hK⟩, hTt, hF, hmu, hev, hsl, h12, h19, h18⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have htop : 1296 ≤ top.toNat := by omega
  have h40 := claim_rdc hB hC (by omega) (c := 40#64) (by decide)
  obtain ⟨w40, a40⟩ := claim_dw hC hW (c := 40#64) (by decide) (by decide)
  rw [h12, h19, h18] at hv
  have hR' := And.intro hR (And.intro h12 (And.intro h19 h18))
  rv_introT hR'
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hK (And.intro hTt (And.intro hF (And.intro hmu
    hev))))))
  clear hB hv hK hTt hF hmu hev
  rv_symT hp stop [136] with [hL, hlim] using [hsf]
  obtain ⟨hB, hv, hK, hTt, hF, hmu, hev⟩ := hX.down
  have hk : ∀ c : Word, c ≠ 18446744073709550352#64 → c ≠ 18446744073709550376#64 →
      ((M.setMem (top + 18446744073709550352#64) (M.getMem (top + 18446744073709550488#64))).setMem
        (top + 18446744073709550376#64) (regs .x10)).getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    rw [Transcript.getMem_setMem_off h2, Transcript.getMem_setMem_off h1]
  have e352 : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have e376 : (top + 18446744073709550376#64).toNat = top.toNat - 1240 := by tn
  have e488 : (top + 18446744073709550488#64).toNat = top.toNat - 1128 := by tn
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl⟩, h40, rfl, hc, ?_,
    base_slot' (a := top + 18446744073709550376#64) (v := regs .x10)
      (base_slot' (a := top + 18446744073709550352#64) (v := M.getMem (top + 18446744073709550488#64)) hB hC.tO hlim
        hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn), Eq.trans (hk _ (by decide) (by decide)) hK, ?_⟩,
    a_tr_st2 hlim hnM ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hTt hT hC.tO.1.2
      (VerifyLayerW.proofSafe_of_owned hB.2.2.1),
    Eq.trans (hk _ (by decide) (by decide)) hF, ?_, ?_, hsl, ?_, ?_, ?_⟩
  · have hn2 : (env.next M).toNat ≤ (env.next ((M.setMem (top + 18446744073709550352#64)
        (M.getMem (top + 18446744073709550488#64))).setMem (top + 18446744073709550376#64) (regs .x10))).toNat := by
      simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _
    rw [Transcript.getMem_setMem_off (by decide), MachineState.getMem_setMem_eq]
    simp only [Tactic.rf]
    exact ⟨hv.1.mono hn2, hv.2⟩
  · simp (disch := decide) only [OpenT.SW, MachineState.getMem_setMem_eq]
  · refine muW_hi hmu (by omega) (by rw [a_st_next hlim (by omega), a_st_next hlim (by omega)]) (fun b hb => ?_)
      fun b h1 h2 => ?_
    · rw [a_st_hi hlim (by rw [a_st_next hlim (by omega)]; exact hnM) (by omega) (by omega) b
        (.inl (by rw [a_st_next hlim (by omega)]; exact hb)), a_st_hi hlim hnM (by omega) (by omega) b (.inl hb)]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  · simp only [EAt, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at hev ⊢
    rw [hk _ (by decide) (by decide), hk _ (by decide) (by decide)]; exact hev
  · rw [Transcript.getMem_setMem_off (by decide), MachineState.getMem_setMem_eq, hk _ (by decide) (by decide)]
  · rw [hk _ (by decide) (by decide)]; rfl
  · rw [hk _ (by decide) (by decide)]; rfl

/-- `eq_kernel`'s first contract's precondition (`PreR`), sealed. -/
@[irreducible] def a_EkS (env : Env) (pt : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  Spec.Multilinear.EqKernel.PreR env pt regs m
/-- `eq_kernel`'s first contract's postcondition, sealed. -/
@[irreducible] def a_EkQ (env : Env) (pt : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Spec.Multilinear.EqKernel.Post env pt regs m r' m'

theorem a_ekS {env : Env} {pt : List E} {regs : Reg → Word} {m : MachineState} :
    a_EkS env pt regs m ↔ Spec.Multilinear.EqKernel.PreR env pt regs m := by unfold a_EkS; rfl
theorem a_ekQ {env : Env} {pt : List E} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} : a_EkQ env pt regs m r' m' ↔ Spec.Multilinear.EqKernel.Post env pt regs m r' m' := by
  unfold a_EkQ; rfl

theorem a_ekW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : Multilinear.EqKernelW.FnT env p i need)
    (pt : List E) :
    HoldsT env p i need (fun regs m => Multilinear.EqKernelT.PreT env regs m ∧ a_EkS env pt regs m)
      (fun regs m r' m' => Multilinear.EqKernelT.PostT env regs m r' m' ∧ a_EkQ env pt regs m r' m')
      (Spec.Whir.SretOut Layouts.Vec.byteSize) (Stop := AbortStop) := by
  unfold a_EkS a_EkQ; exact h pt

/-- **`eq_kernel`'s result allocated**: its `Vec` fresh unless its capacity is `0`, which its length (a power of
    two) rules out. -/
theorem a_fresh_muW {env : Env} {M M' : MachineState} {a : Word} {pt : List E}
    (h : Spec.Multilinear.FreshVecE env M M' a (Model.eqKernelRust pt)) : MuW env M' a (Model.eqKernelRust pt) := by
  obtain ⟨ptr, cap, hv, hfr⟩ := h
  have hpos : 0 < (Model.eqKernelRust pt).length := by rw [a_eqk_len]; exact Nat.pos_of_ne_zero (by positivity)
  have hle := hv.len_le
  simp only [List.length_map] at hle
  refine ⟨ptr, cap, hv, ?_⟩
  rcases hfr with h0 | hf
  · omega
  · unfold Env.Fresh at hf; unfold Env.Live; simp only [Layouts.E.byteSize, List.length_map] at hf ⊢; omega

/-- After the segments' `eq_kernel` (instruction 79): `S158`, `S136W`'s values, the final claim at `sp + 0x18`,
    `sp + 0x10`, the segments' `eq` at `sp + 0x78`. -/
def S158W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c : KeccakClaim) (slot : List E)
    (v' : E) (t' : Model.TState) (R : Reg → Word) (M : MachineState) : Prop :=
  S158 env ret top regs m R M ∧ TranscriptAt env M (regs .x11) t' ∧ FstW top regs M ∧
    MuW env M (top + 18446744073709550488#64) slot ∧ slot.length = sbOf regs ∧
    M.getMem (top + 18446744073709550352#64) = M.getMem (top + 18446744073709550488#64) ∧
    R .x19 = M.getMem (top + 18446744073709550496#64) ∧ R .x18 = M.getMem (top + 18446744073709550504#64) ∧
    M.getMem (top + 18446744073709550344#64) = (Model.limbs v').1 ∧
    M.getMem (top + 18446744073709550336#64) = (Model.limbs v').2 ∧
    MuW env M (top + 18446744073709550440#64) (segsOf regs c)

set_option rv_sym.heap true in
/-- **The segments' `eq_kernel` with values** over `claim.point[pack_bits..]` into `sp + 0x78` (instructions 68 to
    78) through `EqKernelW.FnT`, the final claim into the frame. -/
theorem p136W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 1296 + needE ≤ need)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {c : KeccakClaim} {slot : List E} {v' : E} {t' : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCA : ClaimAt env m (regs .x14) c) (hS : top.toNat ≤ (regs .x10).toNat)
    (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, S158W env ret top regs m c slot v' t' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 158, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S136W env ret top regs m slot v' t' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h11, h10, hle, hv, hB, hK, hS'⟩, hTt, hF, hmu, hev, hsl, h352, h19, h18⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have htop : 1296 ≤ top.toNat := by omega
  have h32 := claim_rdc hB hC (by omega) (c := 32#64) (by decide)
  obtain ⟨w32, a32⟩ := claim_dw hC hW (c := 32#64) (by decide) (by decide)
  have hpt := vec_slice hC.cC.2.2.2.1 hnx
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt
  have hsl' := suffix_slice (q := m.getMem (regs .x14 + 32#64)) (l := m.getMem (regs .x14 + 40#64)) (k := R .x10)
    (hpt.imp_right fun h => h.2) (by rw [← h11]; exact BitVec.le_def.1 hle)
  rw [← h32, ← h11] at hsl'
  -- the point, its length `L`, and `pack_bits` from `log_steps - 4`
  have hCM := claimAt_keep hCA hB hC (by omega) hS hT
  obtain ⟨ptr, cap, hvp, hlp⟩ := hCM.2.1
  have hlen0 := hCA.2.1
  obtain ⟨ptr0, cap0, hvp0, -⟩ := hlen0
  have hpL := hvp0.len_eq
  have hcl := hvp.cap_lt
  have hll := hvp.len_le
  have hpE := hvp.elems
  have hpP := hvp.ptr_eq
  simp only [List.length_map] at hpL hll hpE
  simp only [vecLen, vecPtr, Layouts.Vec.len, Layouts.Vec.ptr, Layouts.KeccakClaim.point, BitVec.add_assoc,
    BitVec.reduceAdd] at hpL hpP
  have hptw := hpE.1
  simp only [List.length_map, Layouts.E.byteSize] at hptw
  have hLl : env.Live M ptr (16 * c.point.length) := by
    simpa only [List.length_map, Layouts.E.byteSize] using hlp
  have h11' : (R .x11).toNat = c.point.length := by
    rw [h11, hpL, BitVec.toNat_ofNat]; omega
  have hx10 : (R .x10).toNat = (regs .x12).toNat - 4 ∧ (regs .x12).toNat - 4 ≤ c.point.length := by
    have hle' := BitVec.le_def.1 hle
    rw [h11'] at hle'
    rw [h10] at hle' ⊢
    rw [BitVec.toNat_add] at hle' ⊢
    simp only [BitVec.toNat_ofNat] at hle' ⊢
    have := (regs .x12).isLt
    constructor <;> omega
  have hsh : R .x10 <<< 4 = BitVec.ofNat 64 (16 * ((regs .x12).toNat - 4)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, hx10.1]
    omega
  have hsub : (R .x11 - R .x10).toNat = c.point.length - ((regs .x12).toNat - 4) := by
    rw [BitVec.toNat_sub_of_le hle, h11', hx10.1]
  have hEk : ∀ (r : Reg → Word) (M2 : MachineState), r .x2 = top + 18446744073709550320#64 →
      r .x10 = top + 18446744073709550440#64 → r .x11 = M.getMem (regs .x14 + 32#64) + R .x10 <<< 4 →
      r .x12 = R .x11 - R .x10 → (env.next M2).toNat = (env.next M).toNat →
      (∀ b : Word, b.toNat < (env.next M).toNat → M2.getMem b = M.getMem b) →
      a_EkS env (c.point.drop (Spec.Keccak.Open.shapeOf regs).packBits) r M2 := fun r M2 r2 r10 r11 r12 hn2 hk2 => by
    have e2 : (top + 18446744073709550320#64).toNat = top.toNat - 1296 := by tn
    have e10 : (top + 18446744073709550440#64).toNat = top.toNat - 1176 := by tn
    have hpb := hx10.2
    have eq0 : r .x11 = ptr + BitVec.ofNat 64 (16 * ((regs .x12).toNat - 4)) := by rw [r11, hpP, hsh]
    have ex : (ptr + BitVec.ofNat 64 (16 * ((regs .x12).toNat - 4))).toNat =
        ptr.toNat + 16 * ((regs .x12).toNat - 4) := toNat_add_ofNat (by omega)
    rw [a_ekS]
    refine ⟨⟨⟨.inr ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩ <;> try simp only [Layouts.Vec.byteSize]
    · rw [r2, r10, e2, e10]; omega
    · rw [r10, e10]; omega
    · apply BitVec.eq_of_toNat_eq
      rw [r12, hsub, List.length_map, List.length_drop, BitVec.toNat_ofNat]
      simp only [Model.KeccakShape.packBits]
      omega
    · rw [eq0, List.map_drop]
      refine (Multilinear.OwnSliceT.EListAt.drop hpE _).keep fun b hb => hk2 b ?_
      unfold InRange at hb
      simp only [List.length_drop, List.length_map, Layouts.E.byteSize] at hb
      unfold Env.Live at hLl
      omega
    · rw [eq0]; unfold Env.Live at hLl ⊢
      rw [ex, hn2]
      simp only [Layouts.E.byteSize, List.length_drop, Model.KeccakShape.packBits]
      omega
    · rw [r2, r10, e2, e10]; omega
    · rw [r10, e10]; omega
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hK (And.intro hS' hsl'))))
  clear hB hv hK hS' hpt hsl' h32
  rv_symT hp stop [158] with [hL, hlim] using [a_ekW hek (c.point.drop (Spec.Keccak.Open.shapeOf regs).packBits)]
  all_goals obtain ⟨hB, hv, hK, hS', hsl'⟩ := hX.down
  · exact hsl'
  · have n2 := a_st_next (env := env) (M := M.setMem (top + 18446744073709550344#64)
      (M.getMem (top + 18446744073709550512#64))) (a := top + 18446744073709550336#64)
      (v := M.getMem (top + 18446744073709550520#64)) hlim (by tn)
    have n1 := a_st_next (env := env) (M := M) (a := top + 18446744073709550344#64)
      (v := M.getMem (top + 18446744073709550512#64)) hlim (by tn)
    refine hEk _ _ (by rg) (by rg) (by rg) (by rg) (by rw [n2, n1]) fun b hb => ?_
    rw [a_st_hi hlim (by rw [n1]; exact hnM) (by tn) (by tn) b (.inl (by rw [n1]; exact hb)),
      a_st_hi hlim hnM (by tn) (by tn) b (.inl hb)]
  have b2 := base_slot' (a := top + 18446744073709550336#64) (v := M.getMem (top + 18446744073709550520#64))
    (base_slot' (a := top + 18446744073709550344#64) (v := M.getMem (top + 18446744073709550512#64)) hB hC.tO hlim
      hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn)
  have hsr : ∀ a, Spec.Whir.SretOut Layouts.Vec.byteSize (updReg (Tactic.rf (R .x0) L.s2.hi
      (top + 18446744073709550320#64) (R .x3) (R .x4) (R .x5) (R .x6) (R .x7) (regs .x14) (R .x9)
      (top + 18446744073709550440#64) (M.getMem (regs .x14 + 32#64) + R .x10 <<< 4) (R .x11 - R .x10)
      (M.getMem (regs .x14 + 32#64)) (R .x10 <<< 4) (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21)
      (R .x22) (regs .x11) (R .x24) (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1
      (L.base + 316#64)) ((M.setMem (top + 18446744073709550344#64) (M.getMem (top + 18446744073709550512#64))).setMem
        (top + 18446744073709550336#64) (M.getMem (top + 18446744073709550520#64))) a →
      top.toNat - 1176 ≤ a.toNat ∧ a.toNat < top.toNat - 1176 + 24 := fun a h =>
    sret24 (k := 1176) (c := 18446744073709550440#64) (by rg) (by decide) htop (by decide) h
  obtain ⟨hB1, rd⟩ := base_call b2 hC hlim hret1_14 hret1_25 hret1_15 (fun a ha => .inl (slot_in (k := 1176)
    (c := 18446744073709550440#64) (n := 24) (by decide) (by decide) (by decide) htop (by sout ha)).2)
    keep1_1 (sponge_keep b2 hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (slot_in (k := 1176)
      (c := 18446744073709550440#64) (n := 24) (by decide) (by decide) (by decide) htop (by sout ha)).2)
  have rd' : ∀ a : Word, top.toNat - 1296 ≤ a.toNat → (a.toNat < top.toNat - 1176 ∨ top.toNat - 1176 + 24 ≤ a.toNat)
      → m1.getMem a = ((M.setMem (top + 18446744073709550344#64) (M.getMem (top + 18446744073709550512#64))).setMem
        (top + 18446744073709550336#64) (M.getMem (top + 18446744073709550520#64))).getMem a := fun a h1 h2 =>
    rd a h1 fun h => by have := hsr a h; omega
  have k20 := keepW (k := 1264) (c := 18446744073709550352#64) (by decide) (by decide) htop rd' (by omega)
  have k68 := keepW (k := 1192) (c := 18446744073709550424#64) (by decide) (by decide) htop rd' (by omega)
  have k38 := keepW (k := 1240) (c := 18446744073709550376#64) (by decide) (by decide) htop rd' (by omega)
  have k60 := keepW (k := 1200) (c := 18446744073709550416#64) (by decide) (by decide) htop rd' (by omega)
  have k18 := keepW (k := 1272) (c := 18446744073709550344#64) (by decide) (by decide) htop rd' (by omega)
  have k10 := keepW (k := 1280) (c := 18446744073709550336#64) (by decide) (by decide) htop rd' (by omega)
  have kA8 := keepW (k := 1128) (c := 18446744073709550488#64) (by decide) (by decide) htop rd' (by omega)
  have kB0 := keepW (k := 1120) (c := 18446744073709550496#64) (by decide) (by decide) htop rd' (by omega)
  have kB8 := keepW (k := 1112) (c := 18446744073709550504#64) (by decide) (by decide) htop rd' (by omega)
  simp (disch := decide) only [Transcript.getMem_setMem_off] at k20 k68 k38 k60
  simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq] at k18 k10 kA8 kB0 kB8
  have n2 : env.next ((M.setMem (top + 18446744073709550344#64) (M.getMem (top + 18446744073709550512#64))).setMem
      (top + 18446744073709550336#64) (M.getMem (top + 18446744073709550520#64))) = env.next M := by
    rw [a_st_next hlim (by tn), a_st_next hlim (by tn)]
  have hk2 : ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat →
      ((M.setMem (top + 18446744073709550344#64) (M.getMem (top + 18446744073709550512#64))).setMem
        (top + 18446744073709550336#64) (M.getMem (top + 18446744073709550520#64))).getMem b = M.getMem b :=
    fun b hb => by
      rw [a_st_hi hlim (by rw [a_st_next hlim (by tn)]; exact hnM) (by tn) (by tn) b
          (by rw [a_st_next hlim (by tn)]; exact hb), a_st_hi hlim hnM (by tn) (by tn) b hb]
  have hsp : (top + 18446744073709550320#64).toNat ≤ top.toNat := by tn
  have hkc := keep_hi hret1_14 (by rw [n2]; exact hnM) hsp hlim fun a ha =>
    have h := hsr a ha
    ⟨by omega, by omega⟩
  have hkm : ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat → m1.getMem b = M.getMem b :=
    fun b hb => (hkc b (by rw [n2]; exact hb)).trans (hk2 b hb)
  have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by have := hret1_14.1; rw [n2] at this; exact this
  have hq := hret1_24
  rw [a_ekQ] at hq
  simp only [Spec.Multilinear.EqKernel.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq
  have e488 : (top + 18446744073709550488#64).toNat = top.toNat - 1128 := by tn
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at hev
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl⟩, ?_, hB1, k68.trans hK, k38.trans hS',
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩,
    tr_hi hTt hC.tO.1.2 hT (VerifyLayerW.proofSafe_of_owned hB.2.2.1) hn1 hkm, k60.trans hF,
    muW_hi hmu (by omega) hn1 (fun b hb => hkm b (.inl hb)) (fun b h1 h2 => ?_), hsl, ?_, ?_, ?_, ?_, ?_,
    a_fresh_muW hq⟩
  · rw [k20]
    exact ⟨hv.1.mono hn1, hv.2⟩
  · have e344 : (top + 18446744073709550344#64).toNat = top.toNat - 1272 := by tn
    have e336 : (top + 18446744073709550336#64).toNat = top.toNat - 1280 := by tn
    rw [rd' b (by omega) (.inr (by omega)), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e336]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e344]; omega))]
  · rw [k20, kA8]; exact h352
  · rw [kB0]; exact h19
  · rw [kB8]; exact h18
  · rw [k18]; exact hev.1
  · rw [k10]; exact hev.2

/-- After the slots' `eq_kernel` (instruction 86): `S172`, `VS`, the segments' `eq` at `sp + 0x78`, the slots' at
    `sp + 0x90`. -/
def S172W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c : KeccakClaim) (slot : List E)
    (v' : E) (t' : Model.TState) (R : Reg → Word) (M : MachineState) : Prop :=
  S172 env ret top regs m R M ∧ VS env top regs slot v' t' M ∧
    MuW env M (top + 18446744073709550440#64) (segsOf regs c) ∧
    MuW env M (top + 18446744073709550464#64) (Model.eqKernelRust slot)

set_option rv_sym.heap true in
/-- **The slots' `eq_kernel` with values** (instructions 79 to 85) through `EqKernelW.FnT`, the slot's pointer and
    length into the frame beside its capacity: the slot's challenges at `sp + 0x20`. -/
theorem p158W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 1296 + needE ≤ need)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {c : KeccakClaim} {slot : List E} {v' : E} {t' : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, S172W env ret top regs m c slot v' t' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 172, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S158W env ret top regs m c slot v' t' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 158, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hv, hB, hK, hS, hG⟩, hTt, hF, hmu, hsl, h352, h19, h18, h344, h336, hseg⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have htop : 1296 ≤ top.toNat := by omega
  have hslT : Multilinear.EqKernelT.SliceT env (R .x19) (R .x18).toNat :=
    Keccak.TryFromFnT.SliceT.of_buf hv.1 hnM hv.2.2
  obtain ⟨ptr, cap, hvs, hls⟩ := id hmu
  have hsP := hvs.ptr_eq
  have hsL := hvs.len_eq
  have hsE := hvs.elems
  simp only [vecLen, vecPtr, Layouts.Vec.len, Layouts.Vec.ptr, BitVec.add_assoc, BitVec.reduceAdd] at hsP hsL
  rw [← h19] at hsP
  rw [← h18] at hsL
  have hptw := hsE.1
  simp only [List.length_map, Layouts.E.byteSize] at hptw hls
  have hEk : ∀ (r : Reg → Word) (M2 : MachineState), r .x2 = top + 18446744073709550320#64 →
      r .x10 = top + 18446744073709550464#64 → r .x11 = R .x19 → r .x12 = R .x18 →
      (env.next M2).toNat = (env.next M).toNat →
      (∀ b : Word, b.toNat < (env.next M).toNat → M2.getMem b = M.getMem b) →
      a_EkS env slot r M2 := fun r M2 r2 r10 r11 r12 hn2 hk2 => by
    have e2 : (top + 18446744073709550320#64).toNat = top.toNat - 1296 := by tn
    have e10 : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    rw [a_ekS]
    refine ⟨⟨⟨.inr ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩ <;> try simp only [Layouts.Vec.byteSize]
    · rw [r2, r10, e2, e10]; omega
    · rw [r10, e10]; omega
    · rw [r12, hsL, List.length_map]
    · rw [r11, hsP]
      refine hsE.keep fun b hb => hk2 b ?_
      unfold InRange at hb
      simp only [List.length_map, Layouts.E.byteSize] at hb
      unfold Env.Live at hls
      omega
    · rw [r11, hsP]; unfold Env.Live at hls ⊢; rw [hn2]; simp only [Layouts.E.byteSize]; omega
    · rw [r2, r10, e2, e10]; omega
    · rw [r10, e10]; omega
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hK (And.intro hS (And.intro hG hslT)))))
  clear hB hv hK hS hG hslT
  rv_symT hp stop [172] with [hL, hlim] using [a_ekW hek slot]
  all_goals obtain ⟨hB, hv, hK, hS, hG, hslT⟩ := hX.down
  · exact hslT
  · have n1 := a_st_next (env := env) (M := M) (a := top + 18446744073709550360#64) (v := R .x19) hlim (by tn)
    have n2 := a_st_next (env := env) (M := M.setMem (top + 18446744073709550360#64) (R .x19))
      (a := top + 18446744073709550368#64) (v := R .x18) hlim (by tn)
    refine hEk _ _ (by rg) (by rg) (by rg) (by rg) (by rw [n2, n1]) fun b hb => ?_
    rw [a_st_hi hlim (by rw [n1]; exact hnM) (by tn) (by tn) b (.inl (by rw [n1]; exact hb)),
      a_st_hi hlim hnM (by tn) (by tn) b (.inl hb)]
  have b2 := base_slot' (a := top + 18446744073709550368#64) (v := R .x18)
    (base_slot' (a := top + 18446744073709550360#64) (v := R .x19) hB hC.tO hlim hnx (by tn) (by tn))
    hC.tO hlim hnx (by tn) (by tn)
  have hk : ∀ c : Word, c ≠ 18446744073709550360#64 → c ≠ 18446744073709550368#64 →
      ((M.setMem (top + 18446744073709550360#64) (R .x19)).setMem (top + 18446744073709550368#64)
        (R .x18)).getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    rw [Transcript.getMem_setMem_off h2, Transcript.getMem_setMem_off h1]
  have hn2 : (env.next M).toNat ≤ (env.next ((M.setMem (top + 18446744073709550360#64) (R .x19)).setMem
      (top + 18446744073709550368#64) (R .x18))).toNat := by
    simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _
  have hSl : VecT env ((M.setMem (top + 18446744073709550360#64) (R .x19)).setMem (top + 18446744073709550368#64)
      (R .x18)) (top + 18446744073709550352#64) 16 := by
    refine vecT_hdr (Or.inr ⟨by tn, by have := hW.top_le; tn⟩) (by tn) ?_
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq]
    exact ⟨hv.1.mono hn2, hv.2⟩
  have hG2 := vec_keep3 hG hn2 (hk _ (by decide) (by decide))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide))
  obtain ⟨hB1, rd⟩ := base_call b2 hC hlim hret1_14 hret1_25 hret1_15 (fun a ha => .inl (slot_in (k := 1152)
    (c := 18446744073709550464#64) (n := 24) (by decide) (by decide) (by decide) htop (by sout ha)).2)
    keep1_1 (sponge_keep b2 hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (slot_in (k := 1152)
      (c := 18446744073709550464#64) (n := 24) (by decide) (by decide) (by decide) htop (by sout ha)).2)
  have rd' : ∀ a : Word, top.toNat - 1296 ≤ a.toNat → (a.toNat < top.toNat - 1152 ∨ top.toNat - 1152 + 24 ≤ a.toNat)
      → m1.getMem a = ((M.setMem (top + 18446744073709550360#64) (R .x19)).setMem (top + 18446744073709550368#64)
        (R .x18)).getMem a := fun a h1 h2 =>
    rd a h1 fun h => by
      have := (sret24 (k := 1152) (c := 18446744073709550464#64) (by simp only [Lprog.updReg_apply, Tactic.rf,
        reduceCtorEq, ↓reduceIte]) (by decide) htop (by decide) h)
      omega
  have hn1 := hret1_14.1
  have k68 := keepW (k := 1192) (c := 18446744073709550424#64) (by decide) (by decide) htop rd' (by omega)
  have k38 := keepW (k := 1240) (c := 18446744073709550376#64) (by decide) (by decide) htop rd' (by omega)
  have k60 := keepW (k := 1200) (c := 18446744073709550416#64) (by decide) (by decide) htop rd' (by omega)
  have k18 := keepW (k := 1272) (c := 18446744073709550344#64) (by decide) (by decide) htop rd' (by omega)
  have k10 := keepW (k := 1280) (c := 18446744073709550336#64) (by decide) (by decide) htop rd' (by omega)
  have k20 := keepW (k := 1264) (c := 18446744073709550352#64) (by decide) (by decide) htop rd' (by omega)
  have k28 := keepW (k := 1256) (c := 18446744073709550360#64) (by decide) (by decide) htop rd' (by omega)
  have k30 := keepW (k := 1248) (c := 18446744073709550368#64) (by decide) (by decide) htop rd' (by omega)
  have kA8 := keepW (k := 1128) (c := 18446744073709550488#64) (by decide) (by decide) htop rd' (by omega)
  have kB0 := keepW (k := 1120) (c := 18446744073709550496#64) (by decide) (by decide) htop rd' (by omega)
  have kB8 := keepW (k := 1112) (c := 18446744073709550504#64) (by decide) (by decide) htop rd' (by omega)
  rw [hk _ (by decide) (by decide)] at k68 k38 k60 k18 k10 k20 kA8 kB0 kB8
  simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq] at k28 k30
  have n2 : env.next ((M.setMem (top + 18446744073709550360#64) (R .x19)).setMem (top + 18446744073709550368#64)
      (R .x18)) = env.next M := by
    rw [a_st_next hlim (by tn), a_st_next hlim (by tn)]
  have hk2 : ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat →
      ((M.setMem (top + 18446744073709550360#64) (R .x19)).setMem (top + 18446744073709550368#64)
        (R .x18)).getMem b = M.getMem b :=
    fun b hb => by
      rw [a_st_hi hlim (by rw [a_st_next hlim (by tn)]; exact hnM) (by tn) (by tn) b
          (by rw [a_st_next hlim (by tn)]; exact hb), a_st_hi hlim hnM (by tn) (by tn) b hb]
  have hsp : (top + 18446744073709550320#64).toNat ≤ top.toNat := by tn
  have hkc := keep_hi hret1_14 (by rw [n2]; exact hnM) hsp hlim fun a ha =>
    have h := sret24 (k := 1152) (c := 18446744073709550464#64) (by rg) (by decide) htop (by decide) ha
    ⟨by omega, by omega⟩
  have hkm : ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat → m1.getMem b = M.getMem b :=
    fun b hb => (hkc b (by rw [n2]; exact hb)).trans (hk2 b hb)
  have hn1' : (env.next M).toNat ≤ (env.next m1).toNat := by rw [← n2]; exact hn1
  have hq := hret1_24
  rw [a_ekQ] at hq
  simp only [Spec.Multilinear.EqKernel.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq
  have e488 : (top + 18446744073709550488#64).toNat = top.toNat - 1128 := by tn
  have e440 : (top + 18446744073709550440#64).toNat = top.toNat - 1176 := by tn
  have e360 : (top + 18446744073709550360#64).toNat = top.toNat - 1256 := by tn
  have e368 : (top + 18446744073709550368#64).toNat = top.toNat - 1248 := by tn
  have hfr : ∀ b : Word, top.toNat - 1296 ≤ b.toNat → (b.toNat < top.toNat - 1256 ∨ top.toNat - 1240 ≤ b.toNat) →
      (b.toNat < top.toNat - 1152 ∨ top.toNat - 1128 ≤ b.toNat) → m1.getMem b = M.getMem b := fun b h1 h2 h3 => by
    have q1 : b ≠ top + 18446744073709550368#64 := Tactic.ne_of_toNat (by rw [e368]; omega)
    have q2 : b ≠ top + 18446744073709550360#64 := Tactic.ne_of_toNat (by rw [e360]; omega)
    have h3' : b.toNat < top.toNat - 1152 ∨ top.toNat - 1152 + 24 ≤ b.toNat := by
      clear * - h3 htop; omega
    have r1 := rd' b h1 h3'
    rw [MachineState.getMem_setMem_ne q1, MachineState.getMem_setMem_ne q2] at r1
    exact r1
  have hmu1 : MuW env m1 (top + 18446744073709550488#64) slot :=
    muW_hi hmu (by omega) hn1' (fun b hb => hkm b (.inl hb)) fun b h1 h2 => hfr b (by omega) (by omega) (by omega)
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl⟩, hB1, k68.trans hK, k38.trans hS,
    keepV (k := 1264) hSl (by decide) (by decide) htop hn1 rd' (by omega),
    keepV (k := 1176) hG2 (by decide) (by decide) htop hn1 rd' (by omega),
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩,
    ⟨tr_hi hTt hC.tO.1.2 hT (VerifyLayerW.proofSafe_of_owned hB.2.2.1) hn1' hkm, ?_, k18.trans h344,
      k10.trans h336, k60.trans hF⟩,
    muW_hi hseg (by omega) hn1' (fun b hb => hkm b (.inl hb)) (fun b h1 h2 => hfr b (by omega) (by omega)
      (by omega)), a_fresh_muW hq⟩
  refine a_muW_copy hmu1 (k20.trans (h352.trans kA8.symm)) ?_ ?_
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [k28, kB0, h19]
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [k30, kB8, h18]

/-- `memset`'s first contract's precondition, sealed. -/
@[irreducible] def a_MsS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  SetPre regs m ∧ ((regs .x12).toNat = 0 ∨ env.Owned m (regs .x2) (regs .x10) (regs .x12).toNat)
/-- `memset`'s first contract's postcondition, sealed. -/
@[irreducible] def a_MsQ (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  SetPost regs m r' m'

theorem a_msS {env : Env} {regs : Reg → Word} {m : MachineState} :
    a_MsS env regs m ↔
      SetPre regs m ∧ ((regs .x12).toNat = 0 ∨ env.Owned m (regs .x2) (regs .x10) (regs .x12).toNat) := by
  unfold a_MsS; rfl
theorem a_msQ {regs : Reg → Word} {m : MachineState} {r' : Reg → Word} {m' : MachineState} :
    a_MsQ regs m r' m' ↔ SetPost regs m r' m' := by unfold a_MsQ; rfl

/-- `memset`'s total and first contracts combined, the first's halves sealed. -/
theorem a_msW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : Runtime.MemsetT.MemsetSafeT env p i need)
    (h' : MemsetSpecO env p i need) :
    HoldsT env p i need (fun regs m => Runtime.MemsetT.MemsetPreT env regs m ∧ a_MsS env regs m)
      (fun regs m r' m' => Runtime.MemsetT.MemsetPostT regs m r' m' ∧ a_MsQ regs m r' m') CopyOut := by
  unfold a_MsS a_MsQ; exact HoldsT.of_holds_out h h'

/-- **The row zero** after `memset(sp + 0xa8, 0, 1024)`. -/
theorem a_row_zero {M M' : MachineState} {top : Word} {R R' : Reg → Word} (htop : 1296 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (r10 : R .x10 = top + 18446744073709550488#64) (r11 : R .x11 = 0#64)
    (r12 : R .x12 = 1024#64) (h : SetPost R M R' M') : RowAt top M' (List.replicate 64 0) := by
  obtain ⟨-, hb, -⟩ := h
  rw [r10, r11, r12] at hb
  have ea := fr (top := top) (c := 18446744073709550488#64) (k := 1128) (by decide) (by omega)
  have htl := top.isLt
  refine ⟨⟨by simp only [List.length_map, List.length_replicate, Layouts.E.byteSize]; omega, fun k hk => ?_⟩,
    List.length_replicate⟩
  simp only [List.length_map, List.length_replicate] at hk
  simp only [List.getElem_map, List.getElem_replicate, Model.limbs_zero, Model.eZero, EAt, Layouts.E.byteSize,
    Layouts.E.c0, Layouts.E.c1]
  have z : ∀ j, j < 2 → (M'.getMem (top + 18446744073709550488#64 + BitVec.ofNat 64 (16 * k) +
      BitVec.ofNat 64 (8 * j))) = 0#64 := fun j hj => by
    have ej : (top + 18446744073709550488#64 + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 (8 * j)).toNat =
        top.toNat - 1128 + 16 * k + 8 * j := by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega), ea]; omega), toNat_add_ofNat (by omega), ea]
    refine Proof.Transcript.getMem_of_zero_bytes (by rw [ej]; omega) fun q hq => ?_
    have e : top + 18446744073709550488#64 + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 (8 * j) +
        BitVec.ofNat 64 q = top + 18446744073709550488#64 + BitVec.ofNat 64 (16 * k + 8 * j + q) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, Nat.add_assoc]
    rw [e, hb _ (by rw [show (1024#64 : Word).toNat = 1024 from rfl]; omega)]
    rfl
  exact ⟨by simpa using z 0 (by decide), by simpa using z 1 (by decide)⟩

set_option rv_sym.heap true in
/-- **The row's `memset` with values** (instructions 86 to 90) through its total and first contracts combined: the
    row zero, the values kept. -/
theorem p172W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 1296 + needS ≤ need)
    (hms : Runtime.MemsetT.MemsetSafeT env p L.memset.idx needS)
    (hmsP : MemsetSpecO env p L.memset.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {c : KeccakClaim} {slot : List E} {v' : E} {t' : Model.TState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, S182W env ret top regs m c slot v' t' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 182, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S172W env ret top regs m c slot v' t' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 172, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hK, hS, h1, h2, h3⟩, ⟨hTt, hsl, h344, h336, hF⟩, hseg, hZ⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have htop : 1296 ≤ top.toNat := by omega
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS (And.intro h1 (And.intro h2 h3)))))
  clear hB hK hS h1 h2 h3
  rv_symT hp stop [182] with [hL, hlim] using [a_msW hms hmsP]
  · have e2 : (top + 18446744073709550320#64).toNat = top.toNat - 1296 := by tn
    have e10 : (top + 18446744073709550488#64).toNat = top.toNat - 1128 := by tn
    rw [a_msS]
    simp only [SetPre, NoWrap, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Env.Owned,
      show (1024#64 : Word).toNat = 1024 from rfl, e2, e10]
    omega
  obtain ⟨hB, hK, hS, h1, h2, h3⟩ := hX.down
  have hro : ∀ a, CopyOut (updReg (Tactic.rf (R .x0) L.s4.hi (top + 18446744073709550320#64) (R .x3) (R .x4)
      (R .x5) (R .x6) (R .x7) (regs .x14) (R .x9) (top + 18446744073709550488#64) (0#64) (1024#64) (R .x13)
      (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (regs .x11) (R .x24)
      (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 364#64)) M a →
      top.toNat - 1128 ≤ a.toNat ∧ a.toNat < top.toNat - 104 := fun a h =>
    row_out (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) htop hal h
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_18 hret1_15 (fun a ha => .inl
    (in_frame (hro a ha) (by decide))) keep1_1
    (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (in_frame (hro a ha) (by decide)))
  have rd' : ∀ a : Word, top.toNat - 1296 ≤ a.toNat → (a.toNat < top.toNat - 1128 ∨ top.toNat - 104 ≤ a.toNat) →
      m1.getMem a = M.getMem a := fun a h1 h2 => rd a h1 fun h => not_in h2 (hro a h)
  have hn1 := hret1_14.1
  have hsp : (top + 18446744073709550320#64).toNat ≤ top.toNat := by tn
  have hkc := keep_hi hret1_14 hnM hsp hlim fun a ha =>
    have h := hro a ha
    ⟨by clear * - h; omega, by clear * - h; omega⟩
  have hq := a_msQ.1 hret1_17
  have e352 : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have e440 : (top + 18446744073709550440#64).toNat = top.toNat - 1176 := by tn
  have e464 : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl⟩, hB1,
    (keepW (k := 1192) (c := 18446744073709550424#64) (by decide) (by decide) htop rd' (by omega)).trans hK,
    (keepW (k := 1240) (c := 18446744073709550376#64) (by decide) (by decide) htop rd' (by omega)).trans hS,
    keepV (k := 1264) h1 (by decide) (by decide) htop hn1 rd' (by omega),
    keepV (k := 1176) h2 (by decide) (by decide) htop hn1 rd' (by omega),
    keepV (k := 1152) h3 (by decide) (by decide) htop hn1 rd' (by omega)⟩,
    ⟨tr_hi hTt hC.tO.1.2 hT (VerifyLayerW.proofSafe_of_owned hB.2.2.1) hn1 hkc,
      muW_hi hsl (by omega) hn1 (fun b hb => hkc b (.inl hb)) (fun b h1 h2 => rd' b (by omega) (.inl (by omega))),
      (keepW (k := 1272) (c := 18446744073709550344#64) (by decide) (by decide) htop rd' (by omega)).trans h344,
      (keepW (k := 1280) (c := 18446744073709550336#64) (by decide) (by decide) htop rd' (by omega)).trans h336,
      (keepW (k := 1200) (c := 18446744073709550416#64) (by decide) (by decide) htop rd' (by omega)).trans hF⟩,
    muW_hi hseg (by omega) hn1 (fun b hb => hkc b (.inl hb)) (fun b h1 h2 => rd' b (by omega) (.inl (by omega))),
    muW_hi hZ (by omega) hn1 (fun b hb => hkc b (.inl hb)) (fun b h1 h2 => rd' b (by omega) (.inl (by omega))),
    a_row_zero htop hal (by rg) (by rg) (by rg) hq⟩

end Rv64mc.Proof.Keccak.OpenW

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_st_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_st_hi

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_st_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_st_next

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_tr_st2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_tr_st2

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_foldl_len' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_foldl_len

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_eqk_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_eqk_len

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_muW_copy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_muW_copy

/-- info: 'Rv64mc.Proof.Keccak.OpenW.p126W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.p126W

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_ekS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_ekS

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_ekQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_ekQ

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_ekW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_ekW

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_fresh_muW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_fresh_muW

/-- info: 'Rv64mc.Proof.Keccak.OpenW.p136W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.p136W

/-- info: 'Rv64mc.Proof.Keccak.OpenW.p158W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.p158W

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_msS' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_msS

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_msQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_msQ

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_msW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_msW

/-- info: 'Rv64mc.Proof.Keccak.OpenW.a_row_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.a_row_zero

/-- info: 'Rv64mc.Proof.Keccak.OpenW.p172W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.p172W
