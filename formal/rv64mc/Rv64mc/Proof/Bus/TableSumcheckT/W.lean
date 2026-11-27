/-
  Rv64mc.Proof.Bus.TableSumcheckT.W

  `weights` in `table_sumcheck` (instructions 142 to 202): `vec![ONE; tables.len()]` into `sp + 0xb8` (`w0_ok`),
  then for each of the point's `N` variables (`l3`, by `Total.loop` with the variables left) the product into every
  weight of a height (`l4`, by `Total.loop` with the heights left), to instruction 203 (`S203`). The bounds checks
  abort (`panic_bounds_check`) unless the variable is below the equality point's length and the heights are at most
  the tables, so every weight written lies in the weights' fresh buffer.

  ## Main definitions

  * `WW`, `S203`, `L3`, `L4`

  ## Main results

  * `w0_ok`, `l4`, `l3`
-/

import Rv64mc.Proof.Bus.TableSumcheckT.Point
import Rv64mc.Proof.Runtime.FromElemT
import Rv64mc.Proof.Field.KInvT

namespace Rv64mc.Proof.Bus.TableSumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The frame's words of the weights: `tables.len()` (`sp + 0x50`), the weights' pointer `W` and length
    (`sp + 0xc0`, `sp + 0xc8`). -/
def WW (top : Word) (regs : Reg → Word) (W : Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551360#64) = regs .x12 ∧ M.getMem (top + 18446744073709551472#64) = W ∧
    M.getMem (top + 18446744073709551480#64) = regs .x12

/-- Instruction 203: the stack pointer; `BaseM`, `FW`, `WW`, the point and the weights (`PointOk`, `tables.len()`
    of them). -/
def S203 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551280#64 ∧ BaseM env ret top regs m M ∧ FW top regs P N M ∧ WW top regs W M ∧
    PointOk env m M P N ∧ PointOk env m M W (regs .x12)

/-- The weights' outer loop head (instruction 166), at the variable `v < N` (at most the equality point's length):
    the variable `x8`, the point's cursor `x24` and end `x18`, the weights' length `x21`, the heights' last index
    `x23`; `S203`'s memory facts and `W + 8` at `sp + 0x68`. -/
def L3 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W : Word) (v : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551280#64 ∧ R .x21 = regs .x12 ∧
    R .x23 = (regs .x14 <<< 3 + 18446744073709551608#64) >>> 3) ∧
  (R .x8).toNat = v ∧ (R .x24).toNat = P.toNat + 16 * v ∧ (R .x18).toNat = P.toNat + 16 * N.toNat ∧
    v < N.toNat ∧ v ≤ (m.getMem top).toNat ∧ BaseM env ret top regs m M ∧ FW top regs P N M ∧
    WW top regs W M ∧
    M.getMem (top + 18446744073709551384#64) = W + 8#64 ∧ PointOk env m M P N ∧ PointOk env m M W (regs .x12)

/-- A vector of `n` `E`s of a buffer fresh since `M'` (unless empty), as a `PointOk`. -/
theorem pok_of_vec {env : Env} {m M' X : MachineState} {a n : Word} (hV : VecT env X a 16) (hl : vecLen X a = n)
    (hf : n.toNat = 0 ∨ env.Fresh M' X (vecPtr X a) (n.toNat * 16))
    (hn : (env.next m).toNat ≤ (env.next M').toNat) (hnx : (env.next X).toNat ≤ env.heapEnd.toNat) :
    PointOk env m X (vecPtr X a) n := by
  obtain ⟨hb, -, -⟩ := Layout.FormReprT.vecT_buf hV
  rw [hl] at hb
  rcases hb with h0 | ⟨h1, h2, h3⟩
  · exact .inl h0
  rcases hf with h0 | ⟨f1, f2⟩
  · exact .inl h0
  unfold Env.Live at h2
  exact .inr ⟨.inl ⟨h1, by omega⟩, h3, by omega, by omega⟩

/-- `FW` across a store at a frame word `top + c` that is none of its words. -/
theorem FW.store {top : Word} {regs : Reg → Word} {P N c v : Word} {M : MachineState} (h : FW top regs P N M)
    (hc : c ∉ [18446744073709551392#64, 18446744073709551368#64, 18446744073709551408#64, 18446744073709551400#64,
      18446744073709551416#64, 18446744073709551352#64, 18446744073709551336#64, 18446744073709551328#64,
      18446744073709551304#64, 18446744073709551296#64, 18446744073709551320#64, 18446744073709551312#64,
      18446744073709551344#64, 18446744073709551376#64]) :
    FW top regs P N (M.setMem (top + c) v) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  simp only [FW, Transcript.getMem_setMem_off (Ne.symm c1), Transcript.getMem_setMem_off (Ne.symm c2),
    Transcript.getMem_setMem_off (Ne.symm c3), Transcript.getMem_setMem_off (Ne.symm c4),
    Transcript.getMem_setMem_off (Ne.symm c5), Transcript.getMem_setMem_off (Ne.symm c6),
    Transcript.getMem_setMem_off (Ne.symm c7), Transcript.getMem_setMem_off (Ne.symm c8),
    Transcript.getMem_setMem_off (Ne.symm c9), Transcript.getMem_setMem_off (Ne.symm c10),
    Transcript.getMem_setMem_off (Ne.symm c11), Transcript.getMem_setMem_off (Ne.symm c12),
    Transcript.getMem_setMem_off (Ne.symm c13), Transcript.getMem_setMem_off (Ne.symm c14)]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

set_option rv_sym.heap true in
theorem w0_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 336 + needF ≤ need)
    (hfe : Runtime.FromElemT.FromElemSpecT env p L.e_AsSpecFromElem_FromElemGlobal.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {P N : Word}
    (hloop : ∀ W R M, L3 env ret top regs m P N W 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 332, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ W R M, S203 env ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S142 env ret top regs m P N R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hF, hPt⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  rv_introT hR
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF hPt))
  clear hB hF hPt
  rv_symT hp stop [332, 406] with [hL, hlim] using [hfe]
  all_goals
    obtain ⟨hB, hF, hPt⟩ := hX.down
    obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709551360#64) (v := regs .x12) hC hB hlim (by tn) (by tn)
    have F1 := hF.store (c := 18446744073709551360#64) (v := regs .x12) (by decide)
    obtain ⟨hB1, rd1⟩ := base_callF hC b1 hlim hret1_14 hret1_24 hret1_15 (fun a ha => by
      simp only [SretVecOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.Vec.byteSize] at ha
      rw [show (top + 18446744073709551464#64).toNat = top.toNat - 152 by tn] at ha
      exact .inl ⟨by omega, by omega⟩) keep1_1 hx2
    have nso : ∀ a : Word, top.toNat - 336 ≤ a.toNat →
        (a.toNat + 8 ≤ top.toNat - 152 ∨ top.toNat - 128 ≤ a.toNat) →
        m1.getMem a = (M.setMem (top + 18446744073709551360#64) (regs .x12)).getMem a := fun a h1 h2 =>
      rd1 a h1 fun ha => by
        simp only [SretVecOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          Layouts.Vec.byteSize] at ha
        rw [show (top + 18446744073709551464#64).toNat = top.toNat - 152 by tn] at ha
        omega
    have F2 : FW top regs P N m1 := F1.keep (by omega) fun a h1 h2 => nso a h1 (by omega)
    have hV : VecT env m1 (top + 18446744073709551464#64) 16 :=
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
    have hW1 := pok_of_vec hV hret1_22 hret1_23 (hn0.trans_eq (congrArg _ n1).symm) hret1_14.2.1
    rw [Runtime.VecHdrT.vecPtr_eq] at hW1
    rw [Runtime.VecHdrT.vecLen_eq] at hret1_22
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hW1 hret1_22
    have W1 : WW top regs (m1.getMem (top + 18446744073709551472#64)) m1 := by
      refine ⟨?_, rfl, hret1_22⟩
      rw [nso _ (by tn) (by left; tn), MachineState.getMem_setMem_eq]
    have hP1 : PointOk env m m1 P N := hPt.mono (by have := hret1_14.1; rw [n1] at this; omega)
  · obtain ⟨f70, f58, f80, f78, f88, f48, f38, f30, f18, f10, f28, f20, f40, f60⟩ := F2
    rw [hF.2.2.2.2.2.2.2.2.2.2.2.2.2] at hc
    exact hok _ _ _
      ⟨rfl, hB1, ⟨f70, f58, f80, f78, f88, f48, f38, f30, f18, f10, f28, f20, f40, f60⟩, W1, hP1, hW1⟩
  · obtain ⟨b2, n2⟩ := base_slot (a := top + 18446744073709551384#64)
      (v := m1.getMem (top + 18446744073709551472#64) + 8#64) hC hB1 hlim (by tn) (by tn)
    have F3 := F2.store (c := 18446744073709551384#64) (v := m1.getMem (top + 18446744073709551472#64) + 8#64)
      (by decide)
    have hN : N.toNat ≠ 0 := fun h => hc (by rw [hF.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact BitVec.eq_of_toNat_eq h)
    obtain h0 | ⟨hPw, hPa, hPl, hPh⟩ := hP1
    · exact absurd h0 hN
    have hlP := hPw.lt
    obtain ⟨f70, f58, f80, f78, f88, f48, f38, f30, f18, f10, f28, f20, f40, f60⟩ := F2
    obtain ⟨w1, w2, w3⟩ := W1
    refine hloop (m1.getMem (top + 18446744073709551472#64)) _ _
      ⟨⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, by omega, by omega, b2, F3, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    · exact w3
    · rw [hF.2.2.1]
    · rfl
    · rw [hF.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega
    · rw [hF.2.2.2.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2.2.2.2, BitVec.toNat_add, BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      omega
    · exact ⟨by rw [Transcript.getMem_setMem_off (by decide)]; exact w1,
        by rw [Transcript.getMem_setMem_off (by decide)], by rw [Transcript.getMem_setMem_off (by decide)]; exact w3⟩
    · exact MachineState.getMem_setMem_eq
    · exact .inr ⟨hPw, hPa, hPl, by rw [n2]; exact hPh⟩
    · exact hW1.mono (by rw [n2])

/-- The weights' inner loop head (instruction 197), at the height `j` (below the heights' length) of the variable
    `v` (below the equality point's length): `L3`, the bytes left `x22`, the weight's cursor `x25`, the height's
    `x19`. -/
def L4 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W : Word) (v j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L3 env ret top regs m P N W v R M ∧ v < (m.getMem top).toNat ∧
    (R .x22).toNat = 8 * ((regs .x14).toNat - j) ∧
    ((regs .x12).toNat = 0 ∨ (R .x25).toNat = W.toNat + 8 + 16 * j) ∧
    (R .x19).toNat = (regs .x13).toNat + 8 * j ∧ j < (regs .x14).toNat

/-- The heights' last index, as the code computes it from their bytes. -/
theorem last_eq {n : Word} (h1 : n.toNat ≠ 0) (h2 : 8 * n.toNat < 2 ^ 64) :
    ((n <<< 3 + 18446744073709551608#64) >>> 3).toNat = n.toNat - 1 := by
  have hs : (n <<< 3).toNat = 8 * n.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, hs, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- **One weight's pass** (instructions 191 to 194): `E::mul`, which writes nothing, then the product into the
    weight `j`, below the weights' length: every fact `L3` keeps of memory, kept. -/
theorem wstep {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {P N W a b v w : Word}
    {j : Nat} (hC : Ctx env top regs m) (hx2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hB : BaseM env ret top regs m M) (hF : FW top regs P N M) (hWW : WW top regs W M)
    (h68 : M.getMem (top + 18446744073709551384#64) = W + 8#64) (hPt : PointOk env m M P N)
    (hWt : PointOk env m M W (regs .x12))
    (hf : env.Frame (top + 18446744073709551280#64) (fun _ => False) M X) (hc : X.code = M.code)
    (hs : env.Static X) (hk : ∀ a : Word, top + 18446744073709551280#64 ≤ a → X.getMem a = M.getMem a)
    (ha : a.toNat = W.toNat + 16 * j) (hb : b.toNat = a.toNat + 8) (hj : j < (regs .x12).toNat) :
    BaseM env ret top regs m ((X.setMem a v).setMem b w) ∧ FW top regs P N ((X.setMem a v).setMem b w) ∧
      WW top regs W ((X.setMem a v).setMem b w) ∧
      ((X.setMem a v).setMem b w).getMem (top + 18446744073709551384#64) = W + 8#64 ∧
      PointOk env m ((X.setMem a v).setMem b w) P N ∧ PointOk env m ((X.setMem a v).setMem b w) W (regs .x12) := by
  have hl := env.layout
  obtain ⟨hB1, rd1⟩ := base_callF hC hB hlim hf hc hs (fun _ h => h.elim) (fun a h _ => hk a h) hx2
  have hnX := hf.1
  have hnX' := hf.2.1
  rcases hWt with h0 | ⟨hWw, hWa, hW1, hW2⟩
  · omega
  have F1 := hF.keep (X := X) (by omega) fun a h1 _ => rd1 a h1 id
  obtain ⟨b2, F2, n2⟩ := store2 (v := v) (w := w) hC hB1 F1 hlim (a := a) (b := b) (by omega) hb (by omega)
  have fr : ∀ c : Word, top.toNat - 336 ≤ (top + c).toNat →
      ((X.setMem a v).setMem b w).getMem (top + c) = M.getMem (top + c) := fun c h => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), rd1 _ h id]
  obtain ⟨w1, w2, w3⟩ := hWW
  refine ⟨b2, F2, ⟨(fr _ (by tn)).trans w1, (fr _ (by tn)).trans w2, (fr _ (by tn)).trans w3⟩,
    (fr _ (by tn)).trans h68, hPt.mono (by rw [n2]; omega), .inr ⟨hWw, hWa, hW1, by rw [n2]; omega⟩⟩

set_option hygiene false in
/-- The weights' inner loop's two paths after `E::mul`: back to the head or on to instruction 163. -/
local macro "wclose" r:ident hf:ident hc:ident hs:ident hk:ident : tactic => `(tactic| (
      obtain ⟨hB, hF, hWW, h68, hPt, hWt⟩ := hX.down
      have hjx : j < (regs .x12).toNat := by
        have := last_eq (n := regs .x14) (by omega) (by omega)
        rw [BitVec.lt_def] at hc_1; omega
      have h25 := h25.resolve_left (by omega)
      have hWb : W.toNat + 16 * (regs .x12).toNat ≤ 0x78000000 := by
        rcases hWt with h0 | ⟨-, -, -, h⟩
        · omega
        · omega
      have e8 : (R .x25 + 18446744073709551608#64).toNat = W.toNat + 16 * j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      obtain ⟨b2, F2, W2, h682, P2, W2'⟩ := wstep (v := $r .x10) (w := $r .x11)
        (a := R .x25 + 18446744073709551608#64) (b := R .x25) hC hx2 hlim hB hF hWW h68 hPt hWt
        $hf $hc $hs $hk e8 (by omega) hjx
      first
        | (refine hok _ _ ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, hvN, hvE, b2, F2, W2, h682, P2, W2'⟩, hvE'⟩
           all_goals simp only [Tactic.rf]
           · exact h8
           · exact h24
           · exact h18)
        | (have e22 : (R .x22 + 18446744073709551608#64).toNat = 8 * ((regs .x14).toNat - (j + 1)) := by
             rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
           have hj1 : j + 1 < (regs .x14).toNat := by
             refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
             rw [e22]; simp only [BitVec.toNat_ofNat]; omega
           refine ih (k - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, hvN, hvE, b2, F2, W2,
             h682, P2, W2'⟩, hvE', ?_, ?_, ?_, hj1⟩
           all_goals simp only [Tactic.rf]
           · exact h8
           · exact h24
           · exact h18
           · exact e22
           · right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
           · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))

set_option rv_sym.heap true in
/-- **The weights' inner loop**, from its head: the weight of height `j` times the variable's factor (`E::mul`), back
    to the head or on to instruction 163. -/
theorem l4 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needP : Nat} (hnM : 336 + needM ≤ need) (hnP : 336 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hpanic : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {P N W : Word} {v : Nat}
    (hok : ∀ R M, L3 env ret top regs m P N W v R M ∧ v < (m.getMem top).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ j, k = (regs .x14).toNat - j ∧ L4 env ret top regs m P N W v j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 394, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ j, k = (regs .x14).toNat - j ∧ L4 env ret top regs m P N W v j R M)
    fun k R M ⟨j, hk, hI⟩ ih => ?_
  obtain ⟨⟨hR, h8, h24, h18, hvN, hvE, hB, hF, hWW, h68, hPt, hWt⟩, hvE', h22, h25, h19, hj⟩ := hI
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hmul' := Field.KInvT.dropPost hmul
  obtain h0 | ⟨hHw, hHa⟩ := hC.log
  · exact absurd (congrArg BitVec.toNat h0) (by simp only [BitVec.toNat_ofNat]; omega)
  have hlH := hHw.lt
  have hend := hW.heapEnd_le
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWW (And.intro h68 (And.intro hPt hWt)))))
  clear hB hF hWW h68 hPt hWt
  rv_introT hR
  rv_symT hp stop [394, 326] through [366] with [hL, hlim] using [hmul', hpanic]
  all_goals try (
    obtain ⟨-, -, -, -, -, hWt⟩ := hX.down
    have hjx : j < (regs .x12).toNat := by
      have := last_eq (n := regs .x14) (by omega) (by omega)
      rw [BitVec.lt_def] at hc_1; omega
    rcases hWt with h0 | ⟨hWw, hWa, hW1, hW2⟩
    · omega
    have hlW := hWw.lt
    unfold InWin at hWw
    first
      | (rw [inWindow_iff, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | (rw [inWindow_iff]; omega)
      | omega)
  · wclose r2 hret2_14 hret2_16 hret2_15 keep2_1
  · wclose r2 hret2_14 hret2_16 hret2_15 keep2_1
  · wclose r3 hret3_14 hret3_16 hret3_15 keep3_1
  · wclose r3 hret3_14 hret3_16 hret3_15 keep3_1

set_option rv_sym.heap true in
/-- **The next variable** (instructions 163 to 165): back to the outer loop's head, or after the last on to
    instruction 203. -/
theorem nx_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) {P N W : Word} {v : Nat}
    (hnext : ∀ R M, L3 env ret top regs m P N W (v + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 332, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, S203 env ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, L3 env ret top regs m P N W v R M ∧ v < (m.getMem top).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h8, h24, h18, hvN, hvE, hB, hF, hWW, h68, hPt, hWt⟩, hvE'⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWW (And.intro h68 (And.intro hPt hWt)))))
  have hc0 := hB.1.2.1
  clear hB hF hWW h68 hPt hWt
  rv_introT hR
  rv_symT hp stop [332, 406] with [hlim]
  all_goals
    obtain ⟨hB, hF, hWW, h68, hPt, hWt⟩ := hX.down
    have hPb : P.toNat + 16 * N.toNat < 2 ^ 64 := by
      rcases hPt with h0 | ⟨h, -⟩
      · omega
      · exact h.lt
    have e24 : (R .x24 + 16#64).toNat = P.toNat + 16 * (v + 1) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · exact hok _ _ ⟨rfl, hB, hF, hWW, hPt, hWt⟩
  · have hv1 : v + 1 < N.toNat :=
      Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq (by rw [e24, h18, h]))
    refine hnext _ _ ⟨⟨?_, ?_, ?_⟩, ?_, ?_, h18, hv1, by omega, hB, hF, hWW, h68, hPt, hWt⟩
    all_goals simp only [Tactic.rf]
    · rw [BitVec.toNat_add, h8, BitVec.toNat_ofNat]; omega
    · exact e24

/- The executor's window side goals at the equality point's loads (instructions 173 and 176) fail (they need the
   variable below the point's length, which the comparison at 167 gives only as a bit-vector disequality) and are
   closed after it; its failed attempts cost more than the default heartbeats. -/
set_option maxHeartbeats 1000000 in
set_option rv_sym.heap true in
/-- **The weights' outer loop**, from its head: the variable checked against the equality point's length, then its
    heights (`l4`) and the next variable (`nx_ok`), or on to instruction 203. -/
theorem l3 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needP : Nat} (hnM : 336 + needM ≤ need) (hnP : 336 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hpanic : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {P N W : Word}
    (hok : ∀ R M, S203 env ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ v, k = N.toNat - v ∧ L3 env ret top regs m P N W v R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 332, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ v, k = N.toNat - v ∧ L3 env ret top regs m P N W v R M)
    fun k R M ⟨v, hk, hI⟩ ih => ?_
  obtain ⟨hR, h8, h24, h18, hvN, hvE, hB, hF, hWW, h68, hPt, hWt⟩ := hI
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hend := hW.heapEnd_le
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWW (And.intro h68 (And.intro hPt hWt)))))
  clear hB hF hWW h68 hPt hWt
  rv_introT hR
  rv_symT hp stop [326, 394] with [hL, hlim] using [hpanic]
  all_goals try (
    obtain ⟨hB, hF, -, -, hPt, -⟩ := hX.down
    obtain ⟨a0, -, -, -⟩ := keep_args4 hC (by omega) hx2 hB
    have hvl : v < (m.getMem top).toNat :=
      Nat.lt_of_le_of_ne hvE fun h => hc_1 (BitVec.eq_of_toNat_eq (by rw [h8, a0, h]))
    try rw [hF.1]
    rcases hC.eq with h0 | ⟨hEw, hEa⟩
    · rw [h0] at hvl; simp at hvl
    rcases hPt with h0 | ⟨hPw, hPa, hP1, hP2⟩
    · omega
    have := hW.nextAddr_ge
    have hlE := hEw.lt
    have hlP := hPw.lt
    have hs : (R .x8 <<< 4).toNat = 16 * v := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    unfold InWin at hEw hPw
    first
      | (rw [inWindow_iff]; simp only [BitVec.toNat_add, hs, BitVec.toNat_ofNat]; omega)
      | (simp only [BitVec.toNat_add, hs, BitVec.toNat_ofNat]; omega)
      | (rw [inWindow_iff]; omega)
      | omega)
  all_goals
    obtain ⟨hB, hF, hWW, h68, hPt, hWt⟩ := hX.down
    obtain ⟨a0, -, -, -⟩ := keep_args4 hC (by omega) hx2 hB
    have hvl : v < (m.getMem top).toNat :=
      Nat.lt_of_le_of_ne hvE fun h => hc_1 (BitVec.eq_of_toNat_eq (by rw [h8, a0, h]))
    have h163 := nx_ok env p i L hp (by omega) (by omega) h16 (v := v)
      (fun R M h => ih (k - 1) R M (by have := h.2.2.2.2.1; omega) ⟨v + 1, by have := h.2.2.2.2.1; omega, h⟩) hok
  · refine h163 _ _ ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, h18, hvN, hvE, hB, hF, hWW, h68, hPt, hWt⟩, hvl⟩
    all_goals simp only [Tactic.rf]
    · exact h8
    · exact h24
  · have hn : (regs .x14).toNat ≠ 0 := fun h => hc (by rw [hF.2.2.2.2.1]; exact BitVec.eq_of_toNat_eq h)
    have h25 : (regs .x12).toNat = 0 ∨
        (M.getMem (top + 18446744073709551384#64)).toNat = W.toNat + 8 + 16 * 0 := by
      rcases hWt with h0 | ⟨h, -⟩
      · exact .inl h0
      · have := h.lt; unfold InWin at h
        right; rw [h68, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine l4 env p i L hp hL hnM hnP hmul hpanic hstop hstk h16 hW hC hx2 h163 _ _ _ ⟨0, rfl,
      ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, h18, hvN, hvE, hB, hF, hWW, h68, hPt, hWt⟩, hvl, ?_, ?_, ?_, by omega⟩⟩
    all_goals simp only [Tactic.rf]
    · exact h8
    · exact h24
    · have := (hC.log.resolve_left fun h => hn (by rw [h]; rfl)).1.lt
      rw [hF.2.2.1, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    · exact h25
    · rw [hF.2.2.2.1]; omega

end Rv64mc.Proof.Bus.TableSumcheckT
