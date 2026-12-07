/-
  Rv64mc.Proof.Transcript.Duplex.Mid

  `Sponge::duplex`'s middle (labels 16 to 49): the count of waiting scalars read, `slice_index_fail` past four (which
  `SpongeAt`'s `Inv` excludes), and on each of the five counts the waiting scalars' lanes written over the buffer, to
  label 50 with `Laned` (`mid`).

  ## Main results

  * `pend_words`: a waiting scalar's three words, as `Model.pendingWords` gives them
  * `slot_ne`: an address apart from the frame is not a frame slot
  * `mid`
-/

import Rv64mc.Proof.Transcript.Duplex.Defs

namespace Rv64mc.Proof.Transcript.Duplex

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.Proof.Transcript (add_ofNat_lit)
open Rv64mc.Gen.Verifier.Transcript.Sponge.Duplex (Link tmpl)

/-- **Waiting scalar `j`'s words**, at the offsets the code reads them: lanes `0`, `1` and `3` of its
`pendingWords`. -/
theorem pend_words {M : MachineState} {a : Word} {r : Model.SpongeRust} (hs : SpongeAt M a r) {j : Nat}
    (hj : j < r.nPending) :
    M.getMem (a + BitVec.ofNat 64 (224 + 24 * j)) =
        (Model.pendingWords ((r.pending.take r.nPending).getD j (0, 0#64))).getD 0 0 ∧
      M.getMem (a + BitVec.ofNat 64 (232 + 24 * j)) =
        (Model.pendingWords ((r.pending.take r.nPending).getD j (0, 0#64))).getD 1 0 ∧
      M.getMem (a + BitVec.ofNat 64 (240 + 24 * j)) =
        (Model.pendingWords ((r.pending.take r.nPending).getD j (0, 0#64))).getD 3 0 := by
  have hjl : j < (r.pending.take r.nPending).length := by
    have := hs.inv.2.2; simp only [List.length_take, hs.inv.2.1]; omega
  obtain ⟨⟨e0, e1⟩, e2⟩ := hs.pending j hjl
  simp only [Spec.Transcript.pendingSlot, Spec.Transcript.pendingTag, Gen.Layouts.Sponge.pending,
    Gen.Layouts.Sponge.n_pending, Gen.Layouts.E.c0, Gen.Layouts.E.c1, Gen.Layouts.E.byteSize, add_ofNat_lit] at e0 e1 e2
  rw [List.getD_eq_getElem _ _ hjl]
  simp only [Model.pendingWords, List.getD_cons_zero, List.getD_cons_succ]
  refine ⟨?_, ?_, ?_⟩
  · rw [← e0]; congr 3
  · rw [← e1]; congr 3; omega
  · rw [← e2]; congr 3; omega

/-- Lane `2` of a waiting scalar's words is zero. -/
theorem pendingWords_getD_two (q : LeanVM.Parameters.E × BitVec 64) : (Model.pendingWords q).getD 2 0 = 0#64 := rfl

/-- **An address at or above `t`, or below `S`, is not a slot** of a `224`-byte frame below `t` above `S`. -/
theorem slot_ne {S : Nat} {t c b : Word} (h : S + 224 ≤ t.toNat) (hc : Tactic.slotOk 224 c = true)
    (hb : t.toNat ≤ b.toNat ∨ b.toNat < S) : b ≠ t + c :=
  Tactic.ne_of_toNat (by have := Tactic.slot_ge h hc; have := Tactic.slot_lt h hc; omega)

/-- **The buffer's lanes with 0 waiting scalars**: `duplexLanes r`. -/
theorem lanes0 {M : MachineState} {top a : Word} {r : Model.SpongeRust} (hs : SpongeAt M a r) (hn : r.nPending = 0)
    (hl : ∀ k < 25, M.getMem (top + 18446744073709551392#64 + BitVec.ofNat 64 (8 * k)) =
      if k < 16 then 0#64 else r.state.getD k 0) :
    ∀ k < 25, MachineState.getMem M
      (top + 18446744073709551392#64 + BitVec.ofNat 64 (8 * k)) = (Model.duplexLanes r).getD k 0 := by
  intro k hk
  have hb := hl k hk
  rw [Model.duplexLanes_getD r hs.inv k, hn]
  interval_cases k <;> simp only [Nat.reduceMul, Nat.reduceLT, ↓reduceIte] at hb ⊢ <;> exact hb

/-- **The buffer's lanes with 1 waiting scalar**: `duplexLanes r`. -/
theorem lanes1 {M : MachineState} {top a : Word} {r : Model.SpongeRust} (hs : SpongeAt M a r) (hn : r.nPending = 1)
    (hl : ∀ k < 25, M.getMem (top + 18446744073709551392#64 + BitVec.ofNat 64 (8 * k)) =
      if k < 16 then 0#64 else r.state.getD k 0) :
    ∀ k < 25, MachineState.getMem (((M.setMem (top + 18446744073709551392#64)
        (M.getMem (a + 224#64))).setMem (top + 18446744073709551400#64)
        (M.getMem (a + 232#64))).setMem (top + 18446744073709551416#64)
        (M.getMem (a + 240#64)))
      (top + 18446744073709551392#64 + BitVec.ofNat 64 (8 * k)) = (Model.duplexLanes r).getD k 0 := by
  intro k hk
  have hb := hl k hk
  rw [Model.duplexLanes_getD r hs.inv k, hn]
  obtain ⟨p00, p01, p03⟩ := pend_words hs (j := 0) (by omega)
  simp only [hn, Nat.reduceMul, Nat.reduceAdd] at p00 p01 p03
  interval_cases k <;> simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul,
    Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, ↓reduceIte, Proof.Transcript.getMem_setMem_off,
    MachineState.getMem_setMem_eq, pendingWords_getD_two,
    p00, p01, p03] at hb ⊢ <;> exact hb

/-- **The buffer's lanes with 2 waiting scalars**: `duplexLanes r`. -/
theorem lanes2 {M : MachineState} {top a : Word} {r : Model.SpongeRust} (hs : SpongeAt M a r) (hn : r.nPending = 2)
    (hl : ∀ k < 25, M.getMem (top + 18446744073709551392#64 + BitVec.ofNat 64 (8 * k)) =
      if k < 16 then 0#64 else r.state.getD k 0) :
    ∀ k < 25, MachineState.getMem ((((((M.setMem (top + 18446744073709551392#64)
        (M.getMem (a + 224#64))).setMem (top + 18446744073709551400#64)
        (M.getMem (a + 232#64))).setMem (top + 18446744073709551416#64)
        (M.getMem (a + 240#64))).setMem (top + 18446744073709551424#64)
        (M.getMem (a + 248#64))).setMem (top + 18446744073709551432#64)
        (M.getMem (a + 256#64))).setMem (top + 18446744073709551448#64)
        (M.getMem (a + 264#64)))
      (top + 18446744073709551392#64 + BitVec.ofNat 64 (8 * k)) = (Model.duplexLanes r).getD k 0 := by
  intro k hk
  have hb := hl k hk
  rw [Model.duplexLanes_getD r hs.inv k, hn]
  obtain ⟨p00, p01, p03⟩ := pend_words hs (j := 0) (by omega)
  obtain ⟨p10, p11, p13⟩ := pend_words hs (j := 1) (by omega)
  simp only [hn, Nat.reduceMul, Nat.reduceAdd] at p00 p01 p03 p10 p11 p13
  interval_cases k <;> simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul,
    Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, ↓reduceIte, Proof.Transcript.getMem_setMem_off,
    MachineState.getMem_setMem_eq, pendingWords_getD_two,
    p00, p01, p03, p10, p11, p13] at hb ⊢ <;> exact hb

/-- **The buffer's lanes with 3 waiting scalars**: `duplexLanes r`. -/
theorem lanes3 {M : MachineState} {top a : Word} {r : Model.SpongeRust} (hs : SpongeAt M a r) (hn : r.nPending = 3)
    (hl : ∀ k < 25, M.getMem (top + 18446744073709551392#64 + BitVec.ofNat 64 (8 * k)) =
      if k < 16 then 0#64 else r.state.getD k 0) :
    ∀ k < 25, MachineState.getMem (((((((((M.setMem (top + 18446744073709551392#64)
        (M.getMem (a + 224#64))).setMem (top + 18446744073709551400#64)
        (M.getMem (a + 232#64))).setMem (top + 18446744073709551416#64)
        (M.getMem (a + 240#64))).setMem (top + 18446744073709551424#64)
        (M.getMem (a + 248#64))).setMem (top + 18446744073709551432#64)
        (M.getMem (a + 256#64))).setMem (top + 18446744073709551448#64)
        (M.getMem (a + 264#64))).setMem (top + 18446744073709551456#64)
        (M.getMem (a + 272#64))).setMem (top + 18446744073709551464#64)
        (M.getMem (a + 280#64))).setMem (top + 18446744073709551480#64)
        (M.getMem (a + 288#64)))
      (top + 18446744073709551392#64 + BitVec.ofNat 64 (8 * k)) = (Model.duplexLanes r).getD k 0 := by
  intro k hk
  have hb := hl k hk
  rw [Model.duplexLanes_getD r hs.inv k, hn]
  obtain ⟨p00, p01, p03⟩ := pend_words hs (j := 0) (by omega)
  obtain ⟨p10, p11, p13⟩ := pend_words hs (j := 1) (by omega)
  obtain ⟨p20, p21, p23⟩ := pend_words hs (j := 2) (by omega)
  simp only [hn, Nat.reduceMul, Nat.reduceAdd] at p00 p01 p03 p10 p11 p13 p20 p21 p23
  interval_cases k <;> simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul,
    Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, ↓reduceIte, Proof.Transcript.getMem_setMem_off,
    MachineState.getMem_setMem_eq, pendingWords_getD_two,
    p00, p01, p03, p10, p11, p13, p20, p21, p23] at hb ⊢ <;> exact hb

/-- **The buffer's lanes with 4 waiting scalars**: `duplexLanes r`. -/
theorem lanes4 {M : MachineState} {top a : Word} {r : Model.SpongeRust} (hs : SpongeAt M a r) (hn : r.nPending = 4)
    (hl : ∀ k < 25, M.getMem (top + 18446744073709551392#64 + BitVec.ofNat 64 (8 * k)) =
      if k < 16 then 0#64 else r.state.getD k 0) :
    ∀ k < 25, MachineState.getMem ((((((((((((M.setMem (top + 18446744073709551392#64)
        (M.getMem (a + 224#64))).setMem (top + 18446744073709551400#64)
        (M.getMem (a + 232#64))).setMem (top + 18446744073709551416#64)
        (M.getMem (a + 240#64))).setMem (top + 18446744073709551424#64)
        (M.getMem (a + 248#64))).setMem (top + 18446744073709551432#64)
        (M.getMem (a + 256#64))).setMem (top + 18446744073709551448#64)
        (M.getMem (a + 264#64))).setMem (top + 18446744073709551456#64)
        (M.getMem (a + 272#64))).setMem (top + 18446744073709551464#64)
        (M.getMem (a + 280#64))).setMem (top + 18446744073709551480#64)
        (M.getMem (a + 288#64))).setMem (top + 18446744073709551488#64)
        (M.getMem (a + 296#64))).setMem (top + 18446744073709551496#64)
        (M.getMem (a + 304#64))).setMem (top + 18446744073709551512#64)
        (M.getMem (a + 312#64)))
      (top + 18446744073709551392#64 + BitVec.ofNat 64 (8 * k)) = (Model.duplexLanes r).getD k 0 := by
  intro k hk
  have hb := hl k hk
  rw [Model.duplexLanes_getD r hs.inv k, hn]
  obtain ⟨p00, p01, p03⟩ := pend_words hs (j := 0) (by omega)
  obtain ⟨p10, p11, p13⟩ := pend_words hs (j := 1) (by omega)
  obtain ⟨p20, p21, p23⟩ := pend_words hs (j := 2) (by omega)
  obtain ⟨p30, p31, p33⟩ := pend_words hs (j := 3) (by omega)
  simp only [hn, Nat.reduceMul, Nat.reduceAdd] at p00 p01 p03 p10 p11 p13 p20 p21 p23 p30 p31 p33
  interval_cases k <;> simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul,
    Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, ↓reduceIte, Proof.Transcript.getMem_setMem_off,
    MachineState.getMem_setMem_eq, pendingWords_getD_two,
    p00, p01, p03, p10, p11, p13, p20, p21, p23, p30, p31, p33] at hb ⊢ <;> exact hb

set_option maxHeartbeats 400000 in -- one executor run: 34 instructions, six paths, the frame closed on five
set_option rv_sym.heap true in
/-- **The waiting scalars' lanes** (labels 16 to 49): from `Filled` to label 50 with `Laned`. -/
theorem mid {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needF : Nat} (hsif : AbortsH env p L.sliceIndexFail.idx needF) {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {r : Model.SpongeRust}
    (C : Ctx env top (regs .x10) m) (hroom : env.stackLimit.toNat + (224 + needF) ≤ top.toNat)
    (hk : ∀ R M, Laned env ret top regs m r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hI : Filled env ret top regs m r R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 32, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨⟨s1, s8, s9, hF, hst, hcode⟩, r2, r8, r9, hS, hs, hl⟩ := hI
  have hW := C.win
  have hal := C.al
  have haal := C.aal
  have hsep := C.sep
  have hhi := C.hi
  have hdw := C.dw
  have hn4 := hs.inv.2.2
  have hv : (M.getMem (regs .x10 + 320#64)).toNat = r.nPending := by
    have := hs.nPending
    simp only [Gen.Layouts.Sponge.n_pending] at this
    rw [this, BitVec.toNat_ofNat]
    omega
  have hR : R .x2 = top + 18446744073709551392#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x10 + 24#64 :=
    ⟨r2, r8, r9⟩
  rv_introT hR
  rv_symTH hp stop [100] with [hL] using [hsif]
  · intro _ _ _ _ _ _
    rw [BitVec.le_def, hv] at hc
    simp only [BitVec.toNat_ofNat] at hc
    omega
  all_goals
    have h224 : env.stackLimit.toNat + 224 ≤ top.toNat := by omega
    have hb : ∀ b : Word, InRange (regs .x10) Gen.Layouts.Sponge.byteSize b →
        top.toNat ≤ b.toNat ∨ b.toNat < env.stackLimit.toNat := fun b hb => by
      unfold InRange at hb; simp only [Gen.Layouts.Sponge.byteSize] at hb; omega
    refine hk _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, hS, ?_, ?_⟩
    · simp (disch := decide) only [Proof.Transcript.getMem_setMem_off, s1]
    · simp (disch := decide) only [Proof.Transcript.getMem_setMem_off, s8]
    · simp (disch := decide) only [Proof.Transcript.getMem_setMem_off, s9]
    · intro b hb
      have hb' : top.toNat ≤ b.toNat ∨ b.toNat < env.stackLimit.toNat := by
        simp only [StackW, not_or, not_and, not_lt] at hb; omega
      simp (disch := exact slot_ne h224 rfl hb') only [MachineState.getMem_setMem_ne, hF b hb]
    · rv_staticTH
    · simp only [MachineState.code_setMem, hcode]
    · first
        | exact hs
        | exact hs.keep (by simp only [Gen.Layouts.Sponge.byteSize]; omega) fun b hb' => by
            simp (disch := exact slot_ne h224 rfl (hb b hb')) only [MachineState.getMem_setMem_ne]
  · exact lanes0 hs (by rw [← hv, hc]; rfl) hl
  · exact lanes1 hs (by rw [← hv, hc]; rfl) hl
  · exact lanes2 hs (by rw [← hv, hc]; rfl) hl
  · exact lanes3 hs (by rw [← hv, hc]; rfl) hl
  · refine lanes4 hs ?_ hl
    have e : ∀ c : Nat, c < 4 → M.getMem (regs .x10 + 320#64) ≠ BitVec.ofNat 64 c → r.nPending ≠ c :=
      fun c hc4 hne h => hne (BitVec.eq_of_toNat_eq (by rw [hv, h, BitVec.toNat_ofNat]; omega))
    have := e 0 (by omega) hc_2
    have := e 1 (by omega) hc_3
    have := e 2 (by omega) hc_4
    have := e 3 (by omega) hc
    omega

end Rv64mc.Proof.Transcript.Duplex
