/-
  Rv64mc.Proof.Layout.SpecExtendFormB

  `<Vec<Form> as SpecExtend<&Form, slice::Iter<Form>>>::spec_extend` (202) never aborts where the heap at entry holds
  `seBudget fs`: its functional contract (`SpecExtendFormF.SpecF`) with no stopping set, under `Fits`. The budget is
  `reserve`'s charge (`rsvB`, `ReserveB.reserveBudget` at the call, read at entry) and the clones of the source's
  `Form`s, from their Model values (`formsB`): per `Form` its terms' block `40 len + 7` (`alloc`'s `allocBudget`) and
  per term its monomial's clone `8 len + 7` (`CloneB.cloneBudget 8`).

  The proof is `SpecExtendFormF`'s, each callee by its no-abort contract with its heap use: `reserve` by
  `ReserveSpecBW`, `alloc` by `StateDerivedB.AllocW`, the monomial's clone by `AddScaledInsB.CloneBF`. The length check
  against `isize::MAX / 40` passes (`FormT`'s buffer bound). The parts that do not allocate (`joinB`, `backB`,
  `afterB`) keep `NEXT`, so they pass a bound `NEXT ≤ N` to their continuations; the loops carry the room for what is
  left (`OInvB`: the `Form`s not yet cloned; `IInvB`: the monomials not yet cloned and the `Form`s after).

  ## Main definitions

  * `monoB`, `monosB`, `formB`, `formsB`, `rsvB`, `seBudget`, `PreB`, `SpecB`, `OInvB`, `IInvB`

  ## Main results

  * `joinB`, `backB`, `afterB`, `innerB`, `outerB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.SpecExtendFormF
import Rv64mc.Proof.Layout.AddScaledInsB
import Rv64mc.Proof.Layout.StateDerivedB
import Rv64mc.Proof.Runtime.ReserveB

namespace Rv64mc.Proof.Layout.SpecExtendFormB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.ReserveB (ReserveSpecBW reserveBudget)
open Rv64mc.Proof.Runtime.CloneB (cloneBudget)
open Rv64mc.Proof.Layout.AddScaledInsB (CloneBF)
open Rv64mc.Proof.Layout.StateDerivedB (AllocW)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.CloneFormsT (Slots MemOk es slots_keep vecT_copy new_form TermsT.keep saved data_ok)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn)
open Rv64mc.Proof.Layout.SpecExtendFormT
open Rv64mc.Proof.Layout.SpecExtendFormVals
open Rv64mc.Proof.Layout.SpecExtendFormF
open Rv64mc.Gen.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (Link tmpl d_c8_51ab739d_words)
open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

/-! ## The budget -/

/-- A monomial's clone: `8 len + 7`. -/
def monoB (x : List Nat × E) : Nat := 8 * x.1.length + 7

/-- The monomials' clones of a list of terms. -/
def monosB (ts : List (List Nat × E)) : Nat := (ts.map monoB).sum

/-- A `Form`'s clone: its terms' block and its monomials. -/
def formB (f : Form) : Nat := 40 * f.terms.length + 7 + monosB f.terms

/-- The clones of a list of `Form`s. -/
def formsB (fs : List Form) : Nat := (fs.map formB).sum

/-- `reserve`'s charge at the call (`reserveBudget 24` of the header and the count `cnt`), read at entry. -/
def rsvB (regs : Reg → Word) (m : MachineState) : Nat :=
  (2 * (vecCap m (regs .x10)).toNat + (vecLen m (regs .x10)).toNat + cnt regs + 8) * 24 + 7

/-- **The heap `spec_extend` may use**: `reserve`'s charge and the source's clones. -/
def seBudget (fs : List Form) (regs : Reg → Word) (m : MachineState) : Nat := rsvB regs m + formsB fs

theorem monosB_drop {ts : List (List Nat × E)} {t : Nat} (ht : t < ts.length) :
    monosB (ts.drop t) = monoB ts[t] + monosB (ts.drop (t + 1)) := by
  rw [List.drop_eq_getElem_cons ht]; simp only [monosB, List.map_cons, List.sum_cons]

theorem formsB_drop {fs : List Form} {j : Nat} (hj : j < fs.length) :
    formsB (fs.drop j) = formB fs[j] + formsB (fs.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hj]; simp only [formsB, List.map_cons, List.sum_cons]

/-! ## The contract -/

/-- **The precondition with no abort**: `PreF`, and the heap at entry holding `seBudget fs`. -/
def PreB (env : Env) (fs : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreF env fs regs m ∧ Fits env (seBudget fs) regs m

/-- **`Vec<Form>::spec_extend` from a slice with no abort**, cloning its source. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fs, HoldsT env p i need (PreB env fs) (PostF env fs) OutT

/-- `Fits` of `seBudget fs`, sealed for the executor. -/
@[irreducible] def FitsS (env : Env) (fs : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  Fits env (seBudget fs) regs m

/-- `PreB` with its `Fits` sealed. -/
def PreBS (env : Env) (fs : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreF env fs regs m ∧ FitsS env fs regs m

theorem preBS_eq {env : Env} {fs : List Form} : PreBS env fs = PreB env fs := by
  unfold PreBS PreB FitsS; rfl

variable {env : Env}

/-! ## The parts that keep `NEXT` -/

set_option rv_sym.heap true in
/-- **The join** (`joinF`), its continuation at the outer head given `NEXT ≤ N`. -/
theorem joinB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {fs : List Form} {lo hi : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : ArgsF env fs lo hi m top regs) {Hw : Word} {j k N : Nat}
    {f : Form} (hf : fs[j]? = some f)
    (h66 : 0 < k → ∀ R M, OInvF env fs m top ret regs (k - 1) R M → (env.next M).toNat ≤ N →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, JRegs top regs m R → (R .x22).toNat = j → (R .x21).toNat = (vecLen m (regs .x10)).toNat + j →
      j + k + 1 = cnt regs → (R .x25).toNat * 40 < 2 ^ 63 → (R .x25).toNat = f.terms.length →
      ((R .x10).toNat = 0 ∧ (R .x25).toNat = 0 ∨ R .x10 = R .x25 ∧ Hw.toNat ≤ (R .x23).toNat ∧
        (R .x23).toNat + 40 * (R .x25).toNat ≤ (env.next M).toNat ∧ (R .x23).toNat % 8 = 0 ∧
        TermsT env M (R .x23) (R .x25).toNat ∧
        TermsF f (R .x23 + BitVec.ofNat 64 (40 * (R .x25).toNat)) (env.next M) (R .x23) (R .x25).toNat M) →
      (env.next m).toNat ≤ Hw.toNat → Hw.toNat ≤ (env.next M).toNat →
      DoneT env M (vecPtr m (regs .x10)) (vecLen m (regs .x10)).toNat j (env.next m).toNat Hw.toNat →
      DF env fs m regs Hw j M → MemOk env m top ret regs (SlotOut regs m) M → (env.next M).toNat ≤ N →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 186, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR h22 h21 hjk hL40 hlen hnew hmH hH hdone hd hM hN
  have hlay := env.layout
  have hex := exitF hp hL hk hA
  obtain ⟨hstk, hW, h16, -⟩ := id hA.1
  have := hW.nextAddr_ge
  have h176 : 176 ≤ top.toNat := by omega
  obtain ⟨b1, b2, b3, b4⟩ := hA.1.buf (by omega)
  have hnM := hM.2.1.2.1
  have eS : (R .x21 <<< 4 + R .x21 <<< 3).toNat = 24 * ((vecLen m (regs .x10)).toNat + j) := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, h21]
    omega
  have eA : (vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3)).toNat =
      (vecPtr m (regs .x10)).toNat + 24 * ((vecLen m (regs .x10)).toNat + j) := by
    rw [BitVec.toNat_add, eS]; omega
  have hAw : vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3) =
      vecPtr m (regs .x10) + BitVec.ofNat 64 (24 * ((vecLen m (regs .x10)).toNat + j)) :=
    BitVec.eq_of_toNat_eq (by rw [eA, toNat_add_ofNat (by omega)])
  obtain ⟨m3, n3, d3⟩ := join_mem (A := vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3)) (c := R .x10)
    (Q := R .x23) (L := R .x25) hA.1 h176 hM hAw (by omega) hmH hH hdone hL40
    (hnew.imp id fun ⟨a, b, c, d, e, _⟩ => ⟨a, b, c, d, e⟩)
  have hv3 := join_vals (fs := fs) (A := vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3)) (c := R .x10)
    (Q := R .x23) (L := R .x25) hA.1 hM hAw (by omega) hmH hH hd hf hlen hL40
    (hnew.imp id fun ⟨a, b, c, _, _, f⟩ => ⟨a, b, c, f⟩)
  rw [← n3] at hv3 hN
  have hv3' : True → DF env fs m regs (env.next (((M.setMem (vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3))
      (R .x10)).setMem (vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3) + 8#64) (R .x23)).setMem
      (vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3) + 16#64) (R .x25))) (j + 1)
      (((M.setMem (vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3))
      (R .x10)).setMem (vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3) + 8#64) (R .x23)).setMem
      (vecPtr m (regs .x10) + (R .x21 <<< 4 + R .x21 <<< 3) + 16#64) (R .x25)) := fun _ => hv3
  clear hv3 hd hnew
  have e22 : (R .x22 + 1#64).toNat = j + 1 := by rw [toNat_add_ofNat (by omega)]; omega
  have e21 : (R .x21 + 1#64).toNat = (vecLen m (regs .x10)).toNat + (j + 1) := by
    rw [toNat_add_ofNat (by omega)]; omega
  have h18 := hR.2.2.2.1
  have hcM : M.code = m.code := hM.2.2.2
  rv_introT hR
  rv_symT hp stop [66, 206] with [hL]
  · have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [e22, h18]; omega)) hc
      · exact h
    clear hc
    exact h66 hk0 _ _ ⟨⟨rfl, rfl, rfl, h18, rfl, rfl⟩, j + 1, by omega, e22, e21, d3, m3, hv3' trivial⟩ hN
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [e22, h18] at this; omega
    clear hc
    have hj1 : j + 1 = cnt regs := by omega
    have hv := hv3' trivial
    rw [hj1] at d3 e21 hv
    exact hex _ _ ⟨rfl, rfl⟩ e21 m3 d3 hv

set_option rv_sym.heap true in
/-- **The inner loop's back edge** (`backF`), its continuations given `NEXT ≤ N`. -/
theorem backB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {fs : List Form} {lo hi : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : ArgsF env fs lo hi m top regs) {a T Hw : Word}
    {j k t q N : Nat} {f : Form} (hf : fs[j]? = some f) (hfl : (vecLen m a).toNat = f.terms.length)
    (hjk : j + k + 1 = cnt regs) (hmH : (env.next m).toNat ≤ Hw.toNat) (hFL40 : (vecLen m a).toNat * 40 < 2 ^ 63)
    (h66 : 0 < k → ∀ R M, OInvF env fs m top ret regs (k - 1) R M → (env.next M).toNat ≤ N →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩)
    (h124 : ∀ R M, IInvF env fs m top ret regs Hw j a T f q R M → (env.next M).toNat ≤ N →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x24 = R .x26 → TInvF env fs m top ret regs Hw j a T f t q R M → (env.next M).toNat ≤ N →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 168, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h24 hI hN
  have hJ := joinB hp hL hk hA hf h66 (Hw := Hw) (j := j) (k := k)
  obtain ⟨⟨hR, h22, h21, h25, h23, h20, h27, s160, s152, hHT, hT2, hT8, hdone, hM, htq, h26, h19, hterms⟩, hTF,
    hd⟩ := hI
  obtain ⟨hstk, hW, h16, -⟩ := hA.1
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hTF' : True → TermsF f (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) T t M := fun _ => hTF
  have hd' : True → DF env fs m regs Hw j M := fun _ => hd
  clear hTF hd
  have hR' := And.intro hR h24
  rv_introT hR'
  rv_symT hp stop [124, 186] with [hL]
  · have hq0 : q ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h26, h27]; omega))
    clear hc
    exact h124 _ _ ⟨t, ⟨⟨rfl, rfl, rfl, hR.2.2.2⟩, h22, h21, h25, h23, h20, h27, s160, s152, hHT, hT2, hT8, hdone, hM,
      htq, h26, h19, hterms⟩, hTF' trivial, hd' trivial⟩ hN
  · have hq0 : q = 0 := by have := congrArg BitVec.toNat hc; rw [h26, h27] at this; omega
    clear hc
    have hft : t = (vecLen m a).toNat := by omega
    refine hJ _ _ ⟨rfl, rfl, rfl, hR.2.2.2, ?_, ?_⟩ h22 h21 hjk ?_ ?_ (.inr ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩) hmH (by omega)
      hdone (hd' trivial) hM hN
    · simp only [Tactic.rf]; exact s152
    · simp only [Tactic.rf]; exact s160
    · simp only [Tactic.rf]; rw [h25]; exact hFL40
    · simp only [Tactic.rf]; rw [h25]; exact hfl
    · simp only [Tactic.rf]; rw [h23]; exact hHT
    · simp only [Tactic.rf]; rw [h23, h25]; exact hT2
    · simp only [Tactic.rf]; rw [h23]; exact hT8
    · simp only [Tactic.rf]; rw [h23, h25, ← hft]; exact hterms
    · simp only [Tactic.rf]; rw [h23, h25, ← hft]; rw [← hft] at hTF'; exact hTF' trivial

set_option rv_sym.heap true in
/-- **After the monomial's clone** (`afterF`), its continuations given `NEXT ≤ N`. -/
theorem afterB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {fs : List Form} {lo hi : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : ArgsF env fs lo hi m top regs) {a T Hw : Word}
    {j k t q N : Nat} {f : Form} {x : List Nat × E} (hf : fs[j]? = some f)
    (hfl : (vecLen m a).toNat = f.terms.length) (hx : f.terms[t]? = some x)
    (hsrc : TermIn lo hi m (vecPtr m a + BitVec.ofNat 64 (40 * t)) x) (hs1 : lo.toNat ≤ (vecPtr m a).toNat + 40 * t)
    (hs2 : (vecPtr m a).toNat + 40 * t + 40 ≤ hi.toNat)
    (hjk : j + k + 1 = cnt regs) (hmH : (env.next m).toNat ≤ Hw.toNat) (hFL40 : (vecLen m a).toNat * 40 < 2 ^ 63)
    (hP1 : 0x10000000 ≤ (vecPtr m a).toNat)
    (hP2 : (vecPtr m a).toNat + 40 * (vecLen m a).toNat ≤ (env.next m).toNat) (hP8 : (vecPtr m a).toNat % 8 = 0)
    (h66 : 0 < k → ∀ R M, OInvF env fs m top ret regs (k - 1) R M → (env.next M).toNat ≤ N →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩)
    (h124 : ∀ R M, IInvF env fs m top ret regs Hw j a T f (q - 1) R M → (env.next M).toNat ≤ N →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (KRegs top regs R ∧ R .x24 = R .x26 + 40#64) → (R .x22).toNat = j →
      (R .x21).toNat = (vecLen m (regs .x10)).toNat + j → R .x25 = vecLen m a → R .x23 = T →
      (R .x20).toNat = 40 * q → (R .x27).toNat = (vecPtr m a).toNat + 40 * (vecLen m a).toNat →
      (R .x26).toNat = (vecPtr m a).toNat + 40 * t → (R .x19).toNat = T.toNat + 40 * t → t + q = (vecLen m a).toNat →
      0 < q → M.getMem (top + 18446744073709551456#64) = 0x0333333333333333#64 →
      M.getMem (top + 18446744073709551464#64) = vecPtr m (regs .x10) →
      Hw.toNat ≤ T.toNat → T.toNat + 40 * (vecLen m a).toNat ≤ (env.next M).toNat → T.toNat % 8 = 0 →
      DoneT env M (vecPtr m (regs .x10)) (vecLen m (regs .x10)).toNat j (env.next m).toNat Hw.toNat →
      MemOk env m top ret regs (SlotOut regs m) M → TermsT env M T t → VecT env M (top + 18446744073709551472#64) 8 →
      TermsF f (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) T t M → DF env fs m regs Hw j M →
      CloneAt M (top + 18446744073709551472#64) (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) x.1 →
      (env.next M).toNat ≤ N →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR h22 h21 h25 h23 h20 h27 h26 h19 htq hq s160 s152 hHT hT2 hT8 hdone hM hterms hV hTF hd hC hN
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, -⟩ := id hA.1
  have := hW.nextAddr_ge
  have h176 : 176 ≤ top.toNat := by omega
  obtain ⟨b1, b2, b3, b4⟩ := hA.1.buf (by omega)
  have hge := hW.next_ge
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  have hcM : M.code = m.code := hM.2.2.2
  have hW1 := hW.heapEnd_le
  have hTm : (env.next m).toNat ≤ T.toNat := by omega
  have hx26 : R .x26 = vecPtr m a + BitVec.ofNat 64 (40 * t) :=
    BitVec.eq_of_toNat_eq (by rw [h26, toNat_add_ofNat (by omega)])
  rw [← hx26] at hsrc
  obtain ⟨-, -, -, he0, he1, -⟩ := src_of (S := top) hsrc (by omega) (by omega) (hA.keep hM)
    (by have := hA.2.2.2.1; omega)
  obtain ⟨m7, n7, s160', s152', ht7, hd7⟩ := term_mem (A := R .x19) (u1 := M.getMem (R .x26 + 24#64))
    (u2 := M.getMem (R .x26 + 32#64)) (e0 := M.getMem (R .x26 + 24#64)) (e1 := M.getMem (R .x26 + 32#64)) hstk h176
    hM hV h19 (by omega : t < (vecLen m a).toNat) hTm hHT hT2 hT8 hterms hdone (by omega) hge
  have hval : True → TermsF f (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) T t M ∧
      DF env fs m regs Hw j M ∧
      CloneAt M (top + 18446744073709551472#64) (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) x.1 ∧
      M.getMem (R .x26 + 24#64) = (Model.limbs x.2).1 ∧ M.getMem (R .x26 + 32#64) = (Model.limbs x.2).2 :=
    fun _ => ⟨hTF, hd, hC, he0, he1⟩
  have w24 : (R .x26 + 24#64).toNat = (R .x26).toNat + 24 := toNat_add_ofNat (by omega)
  have w32 : (R .x26 + 32#64).toNat = (R .x26).toNat + 32 := toNat_add_ofNat (by omega)
  have v8 : (R .x19 + 8#64).toNat = (R .x19).toNat + 8 := toNat_add_ofNat (by omega)
  have v16 : (R .x19 + 16#64).toNat = (R .x19).toNat + 16 := toNat_add_ofNat (by omega)
  have v24 : (R .x19 + 24#64).toNat = (R .x19).toNat + 24 := toNat_add_ofNat (by omega)
  have v32 : (R .x19 + 32#64).toNat = (R .x19).toNat + 32 := toNat_add_ofNat (by omega)
  have e19 : (R .x19 + 40#64).toNat = T.toNat + 40 * (t + 1) := by rw [toNat_add_ofNat (by omega)]; omega
  have e26 : (R .x26 + 40#64).toNat = (vecPtr m a).toNat + 40 * (t + 1) := by
    rw [toNat_add_ofNat (by omega)]; omega
  have e20 : (R .x20 + 18446744073709551576#64).toNat = 40 * (q - 1) := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hback := backB hp hL hk hA hf hfl (t := t + 1) (q := q - 1) hjk hmH hFL40 h66 h124
  have h18 := hR.1.2.2.2
  rw [← n7] at hN
  clear hV hdone hterms hTF hd hC hsrc he0 he1 hx26 hA h66 h124 hk hf hfl hs1 hs2
  rv_introT hR
  rv_symT hp stop [168] with [hL]
  obtain ⟨hTF, hd, hC, he0, he1⟩ := hval trivial
  obtain ⟨hv1, hv2⟩ := term_vals (fs := fs) (A := R .x19) (u1 := M.getMem (R .x26 + 24#64))
    (u2 := M.getMem (R .x26 + 32#64)) (e0 := M.getMem (R .x26 + 24#64)) (e1 := M.getMem (R .x26 + 32#64)) hstk
    hM h19 (by omega : t < (vecLen m a).toNat) hTm hHT hT2 (by omega) hTF hd hC hx he0 he1
  rw [← n7] at hv1
  exact hback _ _ rfl ⟨⟨⟨rfl, rfl, rfl, h18⟩, h22, h21, h25, h23, e20, h27, s160'.trans s160, s152'.trans s152, hHT,
    by rw [n7]; exact hT2, hT8, hd7, m7, by omega, e26, e19, ht7⟩, hv1, hv2⟩ hN

/-! ## The inner loop -/

/-- **The inner loop's head with no abort**: `IInvF` with `t` terms done, the heap holding the monomials' clones
    left and `rb` besides. -/
def IInvB (env : Env) (fs : List Form) (m : MachineState) (top ret : Word) (regs : Reg → Word) (Hw : Word) (j : Nat)
    (a T : Word) (f : Form) (rb q : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ t, TInvF env fs m top ret regs Hw j a T f t q R M ∧
    (env.next M).toNat + monosB (f.terms.drop t) + rb ≤ env.heapEnd.toNat

/-- The room for the clone of term `t`, from the room for the terms from `t`. -/
theorem mono_room {ts : List (List Nat × E)} {t : Nat} (ht : t < ts.length) {N L rb H : Nat}
    (hB : N + monosB (ts.drop t) + rb ≤ H) (hL : L = ts[t].1.length) :
    N + (L * 8 + 7) + monosB (ts.drop (t + 1)) + rb ≤ H := by
  rw [monosB_drop ht] at hB; unfold monoB at hB; subst hL; omega

set_option rv_sym.heap true in
/-- **The inner loop with no abort** (`innerF`): each monomial cloned by `CloneBF` within the room `IInvB`
    carries. -/
theorem innerB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 160 + needC ≤ need) (hcl : CloneBF env p L.clone.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fs : List Form} {lo hi : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : ArgsF env fs lo hi m top regs) {a T Hw : Word}
    {j k rb : Nat} {f : Form} (hf : fs[j]? = some f) (hjk : j + k + 1 = cnt regs)
    (hmH : (env.next m).toNat ≤ Hw.toNat)
    (hFa : FormT env m a) (hFi : FormIn lo hi m a f)
    (hag : ∀ b : Word, (vecPtr m a).toNat ≤ b.toNat → b.toNat < (vecPtr m a).toNat + 40 * (vecLen m a).toNat →
      ¬ SlotOut regs m b)
    (h66 : 0 < k → ∀ R M, OInvF env fs m top ret regs (k - 1) R M → (env.next M).toNat + rb ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩) :
    ∀ q R M, IInvB env fs m top ret regs Hw j a T f rb q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (IInvB env fs m top ret regs Hw j a T f rb) fun q R M hI ih => ?_
  have hlay := env.layout
  have hFL40 : (vecLen m a).toNat * 40 < 2 ^ 63 := by
    have := (vecT_buf hFa.1).2; have := Nat.mul_le_mul_right 40 this.1; omega
  obtain ⟨hfl, -, hparts⟩ := formIn_parts hFi
  obtain ⟨hstk, hW, h16, -⟩ := id hA.1
  obtain ⟨t, ⟨⟨hR, h22, h21, h25, h23, h20, h27, s160, s152, hHT, hT2, hT8, hdone, hM, htq, h26, h19, hterms⟩, hTF,
    hd⟩, hB⟩ := id hI
  clear hI
  have := hW.nextAddr_ge
  have h18 := hR.2.2.2
  rcases Nat.eq_zero_or_pos q with hq | hq
  · -- no term left: to the join
    clear hFa
    have hJ := joinB hp hL hk hA hf (N := (env.next M).toNat) (fun hk0 R' M' hO hN => h66 hk0 R' M' hO (by omega))
      (Hw := Hw) (j := j) (k := k)
    have hx : R .x20 = 0#64 := BitVec.eq_of_toNat_eq (by rw [h20, hq]; rfl)
    have hft : t = (vecLen m a).toNat := by omega
    rw [← hft] at hTF
    have hTF' : True → TermsF f (T + BitVec.ofNat 64 (40 * t)) (env.next M) T t M := fun _ => hTF
    have hd' : True → DF env fs m regs Hw j M := fun _ => hd
    clear hTF hd hparts hA ih h66 hk hB
    have hR' := And.intro hR hx
    rv_introT hR'
    rv_symT hp stop [186] with [hL]
    refine hJ _ _ ⟨rfl, rfl, rfl, h18, ?_, ?_⟩ h22 h21 hjk ?_ ?_ (.inr ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩) hmH (by omega) hdone
      (hd' trivial) hM (le_refl _)
    · simp only [Tactic.rf]; exact s152
    · simp only [Tactic.rf]; exact s160
    · simp only [Tactic.rf]; rw [h25]; exact hFL40
    · simp only [Tactic.rf]; rw [h25]; exact hfl
    · simp only [Tactic.rf]; rw [h23]; exact hHT
    · simp only [Tactic.rf]; rw [h23, h25]; exact hT2
    · simp only [Tactic.rf]; rw [h23]; exact hT8
    · simp only [Tactic.rf]; rw [h23, h25, ← hft]; exact hterms
    · simp only [Tactic.rf]; rw [h23, h25, ← hft]; exact hTF' trivial
  · have hFL : 0 < (vecLen m a).toNat := by omega
    obtain ⟨hP1, hP2, hP8⟩ := hFa.foot.resolve_left (by omega)
    have ht : t < f.terms.length := by omega
    obtain ⟨hsrc, es0, hs1, hs2⟩ := hparts t ht
    have hx : f.terms[t]? = some f.terms[t] := List.getElem?_eq_getElem ht
    have hroom := mono_room ht hB rfl
    have hafter := fun (N : Nat) (hNb : N + monosB (f.terms.drop (t + 1)) + rb ≤ env.heapEnd.toNat) =>
      afterB hp hL hk hA hf hfl hx hsrc hs1 hs2 (T := T) (q := q) (N := N) hjk hmH hFL40 hP1 hP2 hP8
        (fun hk0 R' M' hO hN => h66 hk0 R' M' hO (by omega)) fun R' M' hI' hN => by
          obtain ⟨t', hT'⟩ := hI'
          have htq' : t' + (q - 1) = (vecLen m a).toNat := hT'.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have e : t' = t + 1 := by omega
          exact ih (q - 1) R' M' (by omega) ⟨t', hT', by rw [e]; omega⟩
    have hx26 : R .x26 = vecPtr m a + BitVec.ofNat 64 (40 * t) :=
      BitVec.eq_of_toNat_eq (by rw [h26, toNat_add_ofNat (by omega)])
    have hnm := hM.2.1.1
    have hnM := hM.2.1.2.1
    have hW1 := hW.heapEnd_le
    have hSt : env.Static M := hM.2.2.1
    have hcM : M.code = m.code := hM.2.2.2
    have h176 : 176 ≤ top.toNat := by omega
    obtain ⟨b1, b2, b3, b4⟩ := hA.1.buf (by omega)
    have w8 : (R .x26 + 8#64).toNat = (R .x26).toNat + 8 := toNat_add_ofNat (by omega)
    have w16 : (R .x26 + 16#64).toNat = (R .x26).toNat + 16 := toNat_add_ofNat (by omega)
    have ag : ∀ b : Word, (vecPtr m a).toNat ≤ b.toNat → b.toNat < (vecPtr m a).toNat + 40 * (vecLen m a).toNat →
        M.getMem b = m.getMem b := fun b h1 h2 =>
      keepF hM.2.1 (by omega) (.inl (by omega)) (hag b h1 h2)
    have hBt : BufT env M (M.getMem (R .x26 + 16#64)) (M.getMem (R .x26 + 8#64)) 8 := by
      have hv := (vecT_buf (hFa.2 t (by omega))).1
      rw [← hx26, vecLen_eq, vecPtr_eq] at hv
      rw [ag _ (by omega) (by omega), ag _ (by omega) (by omega)]
      exact hv.mono hnm
    have e144 := es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
    rw [← hx26] at hsrc
    have hS := src_of (S := top + 18446744073709551472#64) hsrc (by omega) (by omega) (hA.keep hM)
      (by rw [e144]; have := hA.2.2.2.1; omega)
    have hS' : True → WordsAt M (M.getMem (R .x26 + 8#64)) (f.terms[t].1.map (BitVec.ofNat 64)) ∧
        (M.getMem (R .x26 + 16#64)).toNat = (f.terms[t].1.map (BitVec.ofNat 64)).length ∧
        ((f.terms[t].1.map (BitVec.ofNat 64)).length = 0 ∨
          (M.getMem (R .x26 + 8#64)).toNat + 8 * (f.terms[t].1.map (BitVec.ofNat 64)).length ≤
            (top + 18446744073709551472#64).toNat ∨
          (top + 18446744073709551472#64).toNat + 24 ≤ (M.getMem (R .x26 + 8#64)).toNat) ∧
        f.terms[t].1.length < 2 ^ 63 := fun _ => ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.2.2⟩
    have hTF' : True → TermsF f (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) T t M := fun _ => hTF
    have hd' : True → DF env fs m regs Hw j M := fun _ => hd
    have hL16 : (M.getMem (R .x26 + 16#64)).toNat = f.terms[t].1.length := by rw [hS.2.1, List.length_map]
    rw [← hL16] at hroom
    clear hFa ag hag hS hsrc hTF hd hparts hA ih h66 hk hx26 hs1 hs2 es0 hB
    rv_introT hR
    rv_symT hp stop [138, 186] with [hL] using [hcl (f.terms[t].1.map (BitVec.ofNat 64))]
    · exact absurd (congrArg BitVec.toNat hc) (by rw [h20]; simp only [BitVec.toNat_ofNat]; omega)
    · obtain ⟨g1, g2, g3, -⟩ := hS' trivial
      exact Runtime.CloneUsizeF.src_intro g1 g2 g3
    · simp only [cloneBudget, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte, Tactic.rf]; omega
    · -- after the clone
      obtain ⟨-, g2, -, hlt⟩ := hS' trivial
      have e160 := es (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
      have e152 := es (top := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
      obtain ⟨hM1, hn1, hk1⟩ := call_keep hstk h176 hM hret1_14 hret1_15 hret1_26 (fun b hb => by
        obtain ⟨h1, h2⟩ := hb
        change (top + 18446744073709551472#64).toNat ≤ b.toNat at h1
        change b.toNat < (top + 18446744073709551472#64).toNat + 24 at h2
        omega) keep1_2
      have hd1 := Runtime.CloneUsizeF.dst_elim hret1_24
      simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hd1
      have eL : (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)).toNat = T.toNat + 40 * (vecLen m a).toNat :=
        toNat_add_ofNat (by omega)
      have hC1 : CloneAt m1 (top + 18446744073709551472#64) (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat))
          (env.next m1) f.terms[t].1 := by
        refine cloneAt_of hd1.1 hd1.2 hret1_22 (by rw [g2, List.length_map]) hlt (hret1_23.imp id fun h => ?_)
        unfold Env.Fresh at h
        exact ⟨by omega, h.2⟩
      have hb1 := hret1_25
      simp only [cloneBudget, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte, Tactic.rf] at hb1
      refine hafter (env.next m1).toNat (by omega) _ _ ⟨⟨rfl, rfl, rfl, h18⟩, rfl⟩ h22 h21 h25 h23 h20 h27 h26 h19 htq
        hq ?_ ?_ hHT (by omega) hT8 ?_ hM1 ?_ ?_ ?_ ?_ hC1 (le_refl _)
      · rw [hk1 _ (.inr (by omega)) (.inl (by omega))]; exact s160
      · rw [hk1 _ (.inr (by omega)) (.inl (by omega))]; exact s152
      · exact DoneT.keep hdone (by omega) hn1 fun b hb => hk1 b (.inl (by omega)) (.inl (by omega))
      · exact TermsT.keep hterms (by omega) hn1 fun b h1 h2 => hk1 b (.inl (by omega)) (.inl (by omega))
      · exact ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
      · exact termsF_keep (hTF' trivial) (by omega) (fun b h1 h2 => hk1 b (.inl (by omega)) (.inl (by omega)))
          (fun b h1 h2 => hk1 b (.inl (by omega)) (.inl (by omega))) hn1
      · exact doneF_keep (hd' trivial) (by omega) (fun b h1 h2 => hk1 b (.inl (by omega)) (.inl (by omega)))
          (fun b h1 h2 => hk1 b (.inl (by omega)) (.inl (by omega)))

/-! ## The outer loop -/

/-- **The outer loop's head with no abort**: `OInvF` with `k + 1` `Form`s left, the heap holding their clones. -/
def OInvB (env : Env) (fs : List Form) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  OInvF env fs m top ret regs k R M ∧
    (env.next M).toNat + formsB (fs.drop (cnt regs - (k + 1))) ≤ env.heapEnd.toNat

set_option rv_sym.heap true in
/-- **The outer loop with no abort** (`outerF`): each terms' block allocated by `AllocW`, each `Form`'s monomials
    by `innerB`, within the room `OInvB` carries. -/
theorem outerB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needC needH : Nat} (hnA : 160 + needA ≤ need) (hnC : 160 + needC ≤ need)
    (hnH : 160 + needH ≤ need) (hal : AllocW env p L.alloc.idx needA) (hcl : CloneBF env p L.clone.idx needC)
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fs : List Form} {lo hi : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : ArgsF env fs lo hi m top regs) :
    ∀ k R M, OInvB env fs m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvB env fs m top ret regs) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨hR, j, hjk, h22, h21, hdone, hM, hd⟩, hB⟩ := hI
  have h66 : 0 < k → ∀ R M, OInvF env fs m top ret regs (k - 1) R M →
      (env.next M).toNat + formsB (fs.drop (j + 1)) ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩ := fun hk0 R' M' h hb => ih (k - 1) R' M'
    (by omega) ⟨h, by rwa [show cnt regs - (k - 1 + 1) = j + 1 by omega]⟩
  obtain ⟨hstk, hW, h16, -⟩ := id hA.1
  obtain ⟨hFa, ea, hbel, hhdr, hag⟩ := hA.1.src (j := j) (by omega)
  obtain ⟨f, hf, hFi⟩ := hA.src (j := j) (by omega)
  have hjl : j < fs.length := by have := hA.2.1; omega
  have hfj : fs[j] = f := by rw [List.getElem?_eq_getElem hjl] at hf; exact Option.some.inj hf
  rw [show cnt regs - (k + 1) = j by omega, formsB_drop hjl, hfj] at hB
  unfold formB at hB
  have hfl := (formIn_parts hFi).1
  obtain ⟨b1, b2, b3, b4⟩ := hA.1.buf (by omega)
  have := hW.nextAddr_ge
  have h176 : 176 ≤ top.toNat := by omega
  have eS : (R .x22 <<< 4 + R .x22 <<< 3).toNat = 24 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, h22]
    omega
  have ha : regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) = regs .x11 + BitVec.ofNat 64 (24 * j) := by
    rw [BitVec.eq_of_toNat_eq (x := R .x22 <<< 4 + R .x22 <<< 3) (y := BitVec.ofNat 64 (24 * j)) (by
      rw [eS, BitVec.toNat_ofNat]; omega)]
  have hFL40 : (vecLen m (regs .x11 + BitVec.ofNat 64 (24 * j))).toNat * 40 < 2 ^ 63 := by
    have := (vecT_buf hFa.1).2; have := Nat.mul_le_mul_right 40 this.1; omega
  have hlt := vecT_lt hFa.1
  have hnm := hM.2.1.1
  have hnM := hM.2.1.2.1
  have hW1 := hW.heapEnd_le
  have hSt : env.Static M := hM.2.2.1
  have hcM : M.code = m.code := hM.2.2.2
  have w8 : (regs .x11 + BitVec.ofNat 64 (24 * j) + 8#64).toNat = (regs .x11).toNat + 24 * j + 8 := by
    rw [toNat_add_ofNat (by omega), ea]
  have w16 : (regs .x11 + BitVec.ofNat 64 (24 * j) + 16#64).toNat = (regs .x11).toNat + 24 * j + 16 := by
    rw [toNat_add_ofNat (by omega), ea]
  have ag8 : M.getMem (regs .x11 + BitVec.ofNat 64 (24 * j) + 8#64) =
      vecPtr m (regs .x11 + BitVec.ofNat 64 (24 * j)) :=
    keepF hM.2.1 (by omega) (by rw [w8]; omega) (hhdr _ (by omega) (by omega))
  have ag16 : M.getMem (regs .x11 + BitVec.ofNat 64 (24 * j) + 16#64) =
      vecLen m (regs .x11 + BitVec.ofNat 64 (24 * j)) :=
    keepF hM.2.1 (by omega) (by rw [w16]; omega) (hhdr _ (by omega) (by omega))
  have hin := fun T => innerB hp hL hnC hcl hk hneed hA (a := regs .x11 + BitVec.ofNat 64 (24 * j)) (T := T)
    (Hw := env.next M) hf hjk hnm hFa hFi hag h66
  have hJ := fun (N : Nat) (hNb : N + formsB (fs.drop (j + 1)) ≤ env.heapEnd.toNat) =>
    joinB hp hL hk hA hf (N := N) (fun hk0 R' M' hO hN => h66 hk0 R' M' hO (by omega)) (Hw := env.next M) (j := j)
      (k := k)
  rw [← ha] at ag8 ag16 hFL40 hfl
  have hFLn : (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat * 40 < 2 ^ 63 := by
    rw [ag16]; exact hFL40
  have hFLl : True → (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat = f.terms.length :=
    fun _ => by rw [ag16]; exact hfl
  have s40 : (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64) <<< 5 +
      M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64) <<< 3).toNat =
      40 * (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  have sh : M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64) <<< 3 >>> 3 =
      M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have e160 := es (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
  have h18 := hR.2.2.2.1
  have hd' : True → DF env fs m regs (env.next M) j M := fun _ => hd
  clear hd hFi hfl hA ih h66 hk
  rv_introT hR
  rv_symT hp stop [124, 186] with [hL] using [hal, hhe]
  all_goals try (simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
                 rw [s40, hFLl trivial]; omega)
  -- the length check's failure: not reached, `40 len < 2^63`
  all_goals try (intro _ _ _ _ _ _
                 rw [BitVec.lt_def] at hc; simp only [BitVec.toNat_ofNat] at hc; omega)
  -- `alloc` returning null: not reached, its result is at least `NEXT`
  all_goals try (exfalso; rw [hc] at hret2_16; have := hW.next_ge; simp only [BitVec.toNat_ofNat] at hret2_16; omega)
  · -- no terms, no block
    have hF0 : (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat = 0 := by
      have := congrArg BitVec.toNat hc; rw [s40] at this; simp only [BitVec.toNat_ofNat] at this; omega
    clear hc
    exact hJ (env.next M).toNat (by omega) _ _ ⟨rfl, rfl, rfl, h18, rfl, rfl⟩ h22 h21 hjk hFLn (hFLl trivial)
      (.inl ⟨rfl, hF0⟩) hnm (Nat.le_refl _) hdone (hd' trivial) hM (le_refl _)
  · -- after `alloc`, no terms
    have hF0 : (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat = 0 := by rw [hc]; rfl
    clear hc
    obtain ⟨hM2, hn2, hk2⟩ := call_keep hstk h176 hM hret2_14 hret2_15 hret2_20 (fun b hb => hb.elim)
      (fun a h _ => keep2_2 a h)
    have hb2 := hret2_19
    simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hb2
    rw [s40, hFLl trivial] at hb2
    exact hJ (env.next m2).toNat (by omega) _ _ ⟨rfl, rfl, rfl, h18, rfl, rfl⟩ h22 h21 hjk hFLn (hFLl trivial)
      (.inl ⟨rfl, hF0⟩) hnm hn2
      (DoneT.keep hdone (by omega) hn2 fun b hb => hk2 b (.inl (by omega)) (.inl (by omega)))
      (doneF_keep (hd' trivial) (by omega) (fun b h1 h2 => hk2 b (.inl (by omega)) (.inl (by omega)))
        fun b h1 h2 => hk2 b (.inl (by omega)) (.inl (by omega))) hM2 (le_refl _)
  · -- `min(n, n - 1)` is `n`: not reached
    have hF1 : (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat ≠ 0 :=
      fun h => hc_4 (BitVec.eq_of_toNat_eq h)
    rw [sh, BitVec.lt_def, BitVec.toNat_add] at hc
    simp only [BitVec.toNat_ofNat] at hc
    omega
  · -- into the inner loop
    have hF1 : (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat ≠ 0 :=
      fun h => hc_4 (BitVec.eq_of_toNat_eq h)
    clear hc
    have hLa : (vecLen m (regs .x11 + BitVec.ofNat 64 (24 * j))).toNat ≠ 0 := by
      have := ag16; rw [ha] at this; rw [← this, ← ha]; exact hF1
    obtain ⟨-, hP2, -⟩ := hFa.foot.resolve_left hLa
    rw [← ha, ← ag8, ← ag16] at hP2
    have e1 : (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64) + 18446744073709551615#64).toNat =
        (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat - 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have e27 : (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 8#64) +
        ((M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64) + 18446744073709551615#64) <<< 5 +
        (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64) + 18446744073709551615#64) <<< 3) +
        40#64).toNat =
        (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 8#64)).toNat +
          40 * (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq, e1]
      simp only [BitVec.toNat_ofNat]
      have : 2 ^ 5 * ((M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat - 1) +
        2 ^ 3 * ((M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat - 1) + 40 =
        40 * (M.getMem (regs .x11 + (R .x22 <<< 4 + R .x22 <<< 3) + 16#64)).toNat := by omega
      omega
    obtain ⟨hM2, hn2, hk2⟩ := call_keep hstk h176 hM hret2_14 hret2_15 hret2_20 (fun b hb => hb.elim)
      (fun a h _ => keep2_2 a h)
    have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
    have e152 := es (top := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
    obtain ⟨m3, n3, k3⟩ := frame_store (a := top + 18446744073709551456#64) (v := 230584300921369395#64) hstk h176
      hM2 (by omega) (by omega)
    obtain ⟨m4, n4, k4⟩ := frame_store (a := top + 18446744073709551464#64) (v := vecPtr m (regs .x10)) hstk h176
      m3 (by omega) (by omega)
    have hN : env.next ((m2.setMem (top + 18446744073709551456#64) 230584300921369395#64).setMem
        (top + 18446744073709551464#64) (vecPtr m (regs .x10))) = env.next m2 := by rw [n4, n3]
    rw [s40] at hret2_18
    have hb2 := hret2_19
    simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hb2
    rw [s40, hFLl trivial] at hb2
    refine hin (r2 .x10) (vecLen m (regs .x11 + BitVec.ofNat 64 (24 * j))).toNat _ _ ⟨0, ⟨⟨⟨rfl, rfl, rfl, h18⟩,
      h22, h21, by rw [← ha]; exact ag16, rfl, by rw [← ha, ← ag16]; exact s40, ?_, ?_, MachineState.getMem_setMem_eq,
      hret2_16, by rw [hN, ← ha, ← ag16]; omega, hret2_17, ?_, m4, by omega, ?_, by simp only [Tactic.rf]; omega,
      fun t ht => absurd ht (Nat.not_lt_zero _)⟩, fun s _ hs0 => absurd hs0 (Nat.not_lt_zero _), ?_⟩,
      by rw [hN, List.drop_zero]; omega⟩
    · simp only [Tactic.rf]; rw [← ha, ← ag8, ← ag16]; exact e27
    · rw [k4 _ (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
    · refine DoneT.keep hdone (by omega) (by rw [hN]; exact hn2) fun b hb => ?_
      rw [k4 _ (ne _ _ (by omega)), k3 _ (ne _ _ (by omega))]
      exact hk2 b (.inl (by omega)) (.inl (by omega))
    · simp only [Tactic.rf]; rw [← ha, ← ag8]; omega
    · refine doneF_keep (hd' trivial) (by omega) (fun b h1 h2 => ?_) fun b h1 h2 => ?_ <;>
        rw [k4 _ (ne _ _ (by omega)), k3 _ (ne _ _ (by omega))] <;>
        exact hk2 b (.inl (by omega)) (.inl (by omega))

/-! ## The entry -/

/-- `reserve`'s size bound, from `FitsS`. -/
theorem rsv_lt {fs : List Form} {regs : Reg → Word} {m : MachineState} {x : Word} (hF : FitsS env fs regs m)
    (hW1 : env.heapEnd.toNat ≤ 0x78000000) (hx : x.toNat = cnt regs) :
    (2 * (m.getMem (regs .x10)).toNat + (m.getMem (regs .x10 + 16#64)).toNat + x.toNat + 8) * 24 < 2 ^ 63 := by
  unfold FitsS Fits seBudget rsvB at hF
  rw [vecCap_eq, vecLen_eq] at hF
  omega

/-- `reserve`'s `Fits`, from `FitsS`: its header read through the prologue's stores. -/
theorem rsv_fits {fs : List Form} {regs R : Reg → Word} {m M : MachineState} (hF : FitsS env fs regs m)
    (h10 : R .x10 = regs .x10) (h11 : (R .x11).toNat = cnt regs) (hcap : M.getMem (regs .x10) = m.getMem (regs .x10))
    (hlen : M.getMem (regs .x10 + 16#64) = m.getMem (regs .x10 + 16#64)) :
    (env.next m).toNat + reserveBudget 24 R M ≤ env.heapEnd.toNat := by
  unfold FitsS Fits seBudget rsvB at hF
  have e : reserveBudget 24 R M = (2 * (m.getMem (regs .x10)).toNat + (m.getMem (regs .x10 + 16#64)).toNat +
      cnt regs + 8) * 24 + 7 := by
    unfold reserveBudget; rw [vecCap_eq, vecLen_eq, h10, hlen, hcap, h11]
  rw [vecCap_eq, vecLen_eq] at hF
  omega

/-- The room for the clones after `reserve`, from `FitsS` and `reserve`'s heap use. -/
theorem rsv_next {fs : List Form} {regs R : Reg → Word} {m M m1 : MachineState} (hF : FitsS env fs regs m)
    (hb : (env.next m1).toNat ≤ (env.next m).toNat + reserveBudget 24 R M)
    (h10 : R .x10 = regs .x10) (h11 : (R .x11).toNat = cnt regs) (hcap : M.getMem (regs .x10) = m.getMem (regs .x10))
    (hlen : M.getMem (regs .x10 + 16#64) = m.getMem (regs .x10 + 16#64)) :
    (env.next m1).toNat + formsB fs ≤ env.heapEnd.toNat := by
  unfold FitsS Fits seBudget rsvB at hF
  have e : reserveBudget 24 R M = (2 * (m.getMem (regs .x10)).toNat + (m.getMem (regs .x10 + 16#64)).toNat +
      cnt regs + 8) * 24 + 7 := by
    unfold reserveBudget; rw [vecCap_eq, vecLen_eq, h10, hlen, hcap, h11]
  rw [vecCap_eq, vecLen_eq] at hF
  omega

set_option rv_sym.heap true in
/-- **`Vec<Form>::spec_extend` from a slice never aborts** where the heap holds `seBudget fs`, and clones its
    source. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c8_51ab739d, d_c8_51ab739d_words)])
    {need needR needA needC needH : Nat} (hnR : 160 + needR ≤ need) (hnA : 160 + needA ≤ need)
    (hnC : 160 + needC ≤ need) (hnH : 160 + needH ≤ need)
    (hres : ReserveSpecBW env 8 24 p L.reserve.idx needR) (hal : AllocW env p L.alloc.idx needA)
    (hcl : CloneBF env p L.clone.idx needC) (hhe : Aborts env p L.handleError.idx needH) :
    SpecB env p i need := by
  intro fs
  suffices h : HoldsT env p i need (PreBS env fs) (PostF env fs) OutT by rwa [preBS_eq] at h
  have hw1 := hd.words (List.mem_cons_self ..)
  rv_autoT hp stop [66, 206] with [hL, hw1] using [hres]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
    have h176 : 176 ≤ top.toNat := by have := hpre_25.nextAddr_ge; omega
    have hA : Args env m top regs := ⟨hlim, hpre_25, hpre_24, hpre_2, ⟨hpre_6, ⟨hpre_7, hpre_8, hpre_9, hpre_10⟩,
      hpre_11⟩, ⟨hpre_12, hpre_13⟩, hpre_14, hpre_15, hpre_16, hpre_17, hpre_18, hpre_19, hpre_20, hpre_21⟩
    have hx8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have hx16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hcap0 : (saved m top ret regs).getMem (regs .x10) = m.getMem (regs .x10) :=
      saved_get h176 (.inr (by rw [← hpre_2]; exact hpre_12))
    have hptr0 : (saved m top ret regs).getMem (regs .x10 + 8#64) = m.getMem (regs .x10 + 8#64) :=
      saved_get h176 (.inr (by rw [← hpre_2, hx8]; omega))
    have hlen0 : (saved m top ret regs).getMem (regs .x10 + 16#64) = m.getMem (regs .x10 + 16#64) :=
      saved_get h176 (.inr (by rw [← hpre_2, hx16]; omega))
    have hSn : (saved m top ret regs).getMem env.nextAddr = m.getMem env.nextAddr :=
      saved_get h176 (.inl (by omega))
    simp only [saved] at hcap0 hptr0 hlen0 hSn
    obtain ⟨lo, hi, hsrc⟩ := srcEx_elim hpre_22
    have hAF : ArgsF env fs lo hi m top regs := ⟨hA, hsrc⟩
    have hn : ((regs .x12 - regs .x11) >>> 3 * 12297829382473034411#64).toNat = cnt regs := cnt_toNat hpre_16 hpre_17
  -- `reserve`'s precondition, read through the prologue's stores
  all_goals try
    simp only [rvCapAt_eq, rvPtrAt_eq, hcap0, hptr0, Env.Live, Env.next, hSn] at hpre_9 hpre_10 hpre_11 ⊢
    first
    | exact hpre_9
    | exact hpre_10
    | exact hpre_9.imp id fun h => h.2.1
    | (rwa [vecLen_eq, vecCap_eq] at hpre_11)
  all_goals try exact (data_ok hpre_25 hd (List.mem_cons_self ..) (by decide)).1
  all_goals try exact (data_ok hpre_25 hd (List.mem_cons_self ..) (by decide)).2
  -- `reserve`'s size bound and `Fits`, from `seBudget`'s `rsvB`
  all_goals try exact rsv_lt hpre_23 hpre_25.heapEnd_le hn
  all_goals try (refine rsv_fits hpre_23 ?_ ?_ hcap0 hlen0 <;>
                 simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]; exact hn)
  -- after `reserve`
  all_goals
    have hb1 := rsv_next hpre_23 hret1_26 (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte])
      (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]; exact hn) hcap0 hlen0
    clear hret1_26 hret1_25
    have h18 := hpre_18
    rw [vecCap_eq, vecLen_eq] at h18
    have hroom := hret1_17 (by
      rw [hn, vecCap_eq, vecLen_eq, hcap0, hlen0]
      omega)
    have hcap : m1.getMem (regs .x10) = (saved m top ret regs).getMem (regs .x10) := by
      have := hroom.1; rwa [vecCap_eq, vecCap_eq] at this
    have hptr : m1.getMem (regs .x10 + 8#64) = (saved m top ret regs).getMem (regs .x10 + 8#64) := hroom.2
    obtain ⟨hM1, hk1⟩ := after_reserve hA h176 hpre_5 hpre_4 hret1_14 hret1_15 hret1_27 (fun b hb => hb) hcap hptr
    have hl1 : m1.getMem (regs .x10 + 16#64) = vecLen m (regs .x10) := hk1 _ (.inr (by rw [hx16, ← hpre_2]; omega))
    have hp1 : m1.getMem (regs .x10 + 8#64) = vecPtr m (regs .x10) := hk1 _ (.inr (by rw [hx8, ← hpre_2]; omega))
  · -- `a1 = a2`: no `Form`s
    have hn0 : cnt regs = 0 := by unfold cnt; rw [hc]; simp
    exact exitF hp hL hk hAF _ _ ⟨rfl, rfl⟩ (by simp only [Tactic.rf]; rw [hl1, hn0]; rfl) hM1
      (fun _ h => absurd h (by omega)) fun _ _ h => absurd h (by omega)
  · -- into the outer loop
    have hn0 : 0 < cnt regs := by
      have : (regs .x12).toNat ≠ (regs .x11).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
      unfold cnt; omega
    exact outerB hp hL hnA hnC hnH hal hcl hhe hk hpre_3 hAF (cnt regs - 1) _ _
      ⟨⟨⟨rfl, rfl, rfl, hn, hp1, rfl⟩, 0, by omega, rfl, by simp only [Tactic.rf]; rw [hl1]; rfl,
        fun _ h => absurd h (by omega), hM1, fun _ _ h => absurd h (by omega)⟩, by
          rw [show cnt regs - (cnt regs - 1 + 1) = 0 by omega, List.drop_zero]; omega⟩

/-! ## The heap use -/

section Lower

variable {H : Word}

/-- The source's `Form`s at a lower heap end: their headers below `NEXT`, or at or above the heap's end, so on the
    stack (`InWin`). -/
theorem srcFormsT_lower {regs : Reg → Word} {m : MachineState} (h : FormsT env m (regs .x11) (cnt regs))
    (h1 : (regs .x11).toNat ≤ (regs .x12).toNat) (h2 : ((regs .x12).toNat - (regs .x11).toNat) % 24 = 0)
    (hloc : cnt regs = 0 ∨ (regs .x11).toNat + 24 * cnt regs ≤ (env.next m).toNat ∨
      env.heapEnd.toNat ≤ (regs .x11).toNat)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ H.toNat) :
    FormsT (env.lowerHeap H) m (regs .x11) (cnt regs) := fun i hi => by
  have := (regs .x12).isLt
  have hc : (regs .x11).toNat + 24 * cnt regs = (regs .x12).toNat := by unfold cnt; omega
  have ea : (regs .x11 + BitVec.ofNat 64 (24 * i)).toNat = (regs .x11).toNat + 24 * i := toNat_add_ofNat (by omega)
  have hF := h i hi
  refine AddScaledLowerB.formT_lower hF ?_ hn hle
  rcases hloc with h0 | h3 | h3
  · omega
  · exact .inl (by rw [ea]; omega)
  · have hw := hF.1.1
    unfold InWin at hw
    rw [ea] at hw
    simp only [Layouts.Vec.byteSize] at hw
    exact .inr (by omega)

/-- **`PreB` at the heap end `NEXT + seBudget fs`**: the header on the stack, the elements in its buffer below
    `NEXT`, the source's headers below `NEXT` or on the stack. -/
theorem preB_lower {fs : List Form} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env fs) ret top regs m) (hle : (env.next m).toNat + seBudget fs regs m = hE.toNat) :
    PreB (env.lowerHeap hE) fs regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨⟨hV, hSO, hF, hTA, h1, h2, h3, h8, hFs, hTA2⟩, hsrc⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hso := hSO.1
  rw [ht] at hso
  refine ⟨⟨⟨Runtime.WinB.VecT.lower hV (.inr (by omega)) hn hge, hSO,
    StateDerivedB.formsT_lower hF (StateDerivedB.elems_below hV) hn hge, hTA, h1, h2, h3, ?_,
    srcFormsT_lower hFs h1 h2 ?_ hn hge, hTA2⟩, ?_⟩, ?_⟩
  · refine h8.imp id fun ⟨a, b, c⟩ => ⟨a, b.imp id fun h => ?_, c⟩
    have := env.lowerHeap_heapEnd_le hE
    omega
  · exact h8.imp id fun ⟨_, b, _⟩ => b
  · unfold SrcEx at hsrc ⊢; exact hsrc
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`spec_extend`'s heap use**: `NEXT` at most `seBudget fs` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) (fs : List Form) :
    HoldsT env p i need (PreB env fs)
      (fun regs m r' m' => PostF env fs regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + seBudget fs regs m)
      OutT :=
  HoldsT.within (Pre := fun e => PreB e fs) (h fs) (fun hE => hl hE fs) fun _ _ _ _ _ h hE => preB_lower h hE

end Lower

end Rv64mc.Proof.Layout.SpecExtendFormB

/-- info: 'Rv64mc.Proof.Layout.SpecExtendFormB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.SpecExtendFormB.total

/-- info: 'Rv64mc.Proof.Layout.SpecExtendFormB.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.SpecExtendFormB.within
