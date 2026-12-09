/-
  LeanVM.Guest.Emit.Cpl.Call

  A call's emitted code runs: its arguments stored into the callee's frame, its return registers
  written, the jump to the callee, the callee's run back to its site, its returns loaded.
-/

module

import LeanVM.Guest.Emit.Cpl.Frame
public import LeanVM.Guest.Emit.Cpl.Plumbs
import LeanVM.Guest.Emit.Cpl.Atom
import LeanVM.Parameters.Field

/-!
# Calls

`seg_derefsFrom`: stores through a callee frame pointer cell; `seg_jumpTo`: a `JUMP`, then a run from
where it goes back to the next offset; `seg_emitCall`: a call (`emitCall`, without a tail call's
register copies), its callee's run given, or its condition `0` (an untaken `callIf`).
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.B2C LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Emit.CplK

@[expose] public section

theorem derefsFrom_pc (nfp : ℕ) : ∀ (o : ℕ) (cs : List ℕ) (st : St), (derefsFrom nfp o cs st).pc = st.pc + cs.length
  | _, [], _ => rfl
  | o, c :: cs, st => by
      show (derefsFrom nfp (Nat.succ o) cs (put (.deref nfp o c .cell) st)).pc = _
      rw [derefsFrom_pc nfp _ cs, put_pc, List.length_cons]; omega

section

variable {κ : ℕ} {X : Ctx} {L : MemoryImage κ} {fp : ℕ} {E : List EInstr} {code : List OffsetInstruction}
  {fin : St} {P : Registers K → Prop}

theorem noJump_deref' {x y z : ℕ} {m : DerefMode} : ∀ a b c, EInstr.deref x y z m ≠ .jump a b c := by
  intro _ _ _ h; cases h

/-- A `DEREF` of mode `cell` through a pointer cell holding `g^kfp`. -/
theorem holds_derefCell {st : St} {nfp kfp o c : ℕ} {w : Parameters.E} (hn : L.read (addressOfIndex fp * addressOfIndex nfp) =
    some (ofK (addressOfIndex kfp))) (hc : L.read (addressOfIndex fp * addressOfIndex c) = some w)
    (hk : L.read (addressOfIndex kfp * addressOfIndex o) = some w) :
    EHolds X L st.pc (addressOfIndex fp) (.deref nfp o c .cell) :=
  ⟨_, w, hn, inK_ofK _, hc, by rw [limb_ofK0]; exact hk⟩

/-- **Stores through a callee frame pointer cell** `nfp` holding `g^kfp`. -/
theorem seg_derefsFrom (hc : CodeOk X E code) (hfin : Sfx E fin) {nfp kfp : ℕ}
    (hn : L.read (addressOfIndex fp * addressOfIndex nfp) = some (ofK (addressOfIndex kfp))) :
    ∀ (o : ℕ) (cs : List ℕ) (st : St), (∀ k (hk : k < cs.length), ∃ w, L.read (addressOfIndex fp *
      addressOfIndex cs[k]) = some w ∧ L.read (addressOfIndex kfp * addressOfIndex (o + k)) = some w) →
      Grows (derefsFrom nfp o cs st) fin → Seg X L fp P st (derefsFrom nfp o cs st) 0
  | _, [], st, _, _ => Seg.refl st
  | o, c :: cs, st, hw, hg => by
      show Seg X L fp P st (derefsFrom nfp (Nat.succ o) cs (put (.deref nfp o c .cell) st)) 0
      have hg' : Grows (derefsFrom nfp (Nat.succ o) cs (put (.deref nfp o c .cell) st)) fin := hg
      obtain ⟨w, h1, h2⟩ := hw 0 (by simp)
      refine seg_trans0 (grows_put _ _) (adv_derefsFrom _ _ _ _).gr
        (seg_put hc (Sfx.of_grows ((adv_derefsFrom _ _ _ _).gr.trans hg') hfin) noJump_deref' fun _ ↦
          holds_derefCell hn h1 (by simpa using h2))
        (seg_derefsFrom hc hfin hn (Nat.succ o) cs _ (fun k hk ↦ ?_) hg')
      obtain ⟨w, h1, h2⟩ := hw (k + 1) (by simp; omega)
      exact ⟨w, by simpa using h1, by rw [show Nat.succ o + k = o + (k + 1) by omega]; exact h2⟩

/-- The run of a `JUMP`: to where it goes. -/
theorem run_jump (hc : CodeOk X E code) {oc od of : ℕ} {st : St} (hs : Sfx E (put (.jump oc od of) st)) {r : Registers K}
    (hJ : JumpsTo L (X.entry + st.pc) (addressOfIndex fp) oc od of r) (hP : P (reg X fp st.pc)) :
    RunT guestProgram L P [] (reg X fp st.pc) r (fun op ↦ spanC st (put (.jump oc od of) st) op) := by
  obtain ⟨hE, -⟩ := Sfx.of_put hs
  have h := runT_emittedJump (L := L) hc.lock hc.fetch hE hJ hP
  unfold reg
  convert h using 1
  funext op
  rw [spanC_put]

/-- **A `JUMP`, then back to the next offset**: a segment counting the run from where it goes. -/
theorem seg_jumpTo (hc : CodeOk X E code) {oc od of : ℕ} {st : St} (hs : Sfx E (put (.jump oc od of) st))
    {k : Opcode → ℕ} {D : List (Registers K → Prop)} (h : ScOk X L fp st.sc → ∃ r,
      JumpsTo L (X.entry + st.pc) (addressOfIndex fp) oc od of r ∧ RunT guestProgram L P D r (reg X fp (st.pc + 1)) k) :
    Seg X L fp P st (put (.jump oc od of) st) k D := by
  intro hsc ho
  obtain ⟨r, hJ, hR⟩ := h hsc
  refine ⟨?_, hsc.put _⟩
  rw [put_pc]
  exact (run_jump hc hs hJ (ho st.pc le_rfl (by rw [put_pc]; omega))).trans hR

theorem jumpsTo_fall {pc oc od of : ℕ} {fp' : K} {d f : Parameters.E} (h0 : L.read (fp' * addressOfIndex oc) = some 0)
    (hd : L.read (fp' * addressOfIndex od) = some d) (hf : L.read (fp' * addressOfIndex of) = some f)
    (hdK : IsInK d) (hfK : IsInK f) : JumpsTo L pc fp' oc od of ⟨addressOfIndex (pc + 1), fp'⟩ :=
  ⟨0, d, f, h0, hd, hf, by rw [← ofK_zero]; exact inK_ofK 0, hdK, hfK, by simp⟩

theorem jumpsTo_go {pc oc od of : ℕ} {fp' : K} {c : Parameters.E} {d f : K} (hc0 : c ≠ 0) (hcK : IsInK c)
    (h0 : L.read (fp' * addressOfIndex oc) = some c)
    (hd : L.read (fp' * addressOfIndex od) = some (ofK d)) (hf : L.read (fp' * addressOfIndex of) = some (ofK f)) :
    JumpsTo L pc fp' oc od of ⟨d, f⟩ :=
  ⟨c, ofK d, ofK f, h0, hd, hf, hcK, inK_ofK _, inK_ofK _, by simp [hc0]⟩

/-- **A call's code runs** (`emitCall` without a tail call's register copies): the callee frame
pointer cell holds `g^kfp`, the entry cell the callee's entry `g^e`, the arguments are stored, the
loop callee's own pointer and the return registers written into its frame; on a condition `c0 ≠ 0`
the callee runs back to the call's return offset and the returns are loaded, on `0` the call falls
through. -/
theorem seg_emitCall (hc : CodeOk X E code) (hfin : Sfx E fin) (hnf : NoFail fin) {form : ℕ} {f : FnId}
    {nfp en oc : ℕ} {A R : List ℕ} {st : St} (hg : Grows (emitCall form f nfp en oc A R st) fin)
    (h2 : Nat.beq (Nat.land form 2) 2 = false) {kfp e : ℕ}
    (hn : L.read (addressOfIndex fp * addressOfIndex nfp) = some (ofK (addressOfIndex kfp)))
    (hent : immVal X (.entry f) = ofK (addressOfIndex e))
    (he : L.read (addressOfIndex fp * addressOfIndex en) = some (immVal X (.entry f)))
    (hA : ∀ k (hk : k < A.length), ∃ w, L.read (addressOfIndex fp * addressOfIndex A[k]) = some w ∧
      L.read (addressOfIndex kfp * addressOfIndex (2 + k)) = some w)
    (hself : Nat.beq (Nat.land form 1) 1 = true →
      L.read (addressOfIndex kfp * addressOfIndex (Nat.add 2 A.length)) = some (ofK (addressOfIndex kfp)))
    (h1 : L.read (addressOfIndex kfp * addressOfIndex 1) = some (ofK (addressOfIndex fp)))
    (h0 : L.read (addressOfIndex kfp * addressOfIndex 0) =
      some (ofK (addressOfIndex (X.entry + ((emitCall form f nfp en oc A R st).pc - R.length)))))
    (hd0 : ∃ v, L.read (addressOfIndex fp * addressOfIndex 0) = some v)
    {c0 : Parameters.E} (hoc : L.read (addressOfIndex fp * addressOfIndex oc) = some c0) (hK : IsInK c0)
    {k : Opcode → ℕ} {Dc : List (Registers K → Prop)}
    (hrun : c0 ≠ 0 → RunT guestProgram L P Dc ⟨addressOfIndex e, addressOfIndex kfp⟩
      (reg X fp ((emitCall form f nfp en oc A R st).pc - R.length)) k)
    (hR : c0 ≠ 0 → ∀ k (hk : k < R.length), ∃ w, L.read (addressOfIndex fp * addressOfIndex R[k]) = some w ∧
      L.read (addressOfIndex kfp * addressOfIndex (Nat.add 2 A.length + k)) = some w)
    (hR0 : c0 = 0 → R = []) :
    Seg X L fp P st (emitCall form f nfp en oc A R st) (if c0 = 0 then 0 else k) (if c0 = 0 then [] else Dc) := by
  obtain ⟨v0, hv0⟩ := hd0
  unfold emitCall at hg h0 hrun ⊢
  simp only [h2, Bool.cond_false] at hg h0 hrun ⊢
  set N0 := need (has oc) 51 st with hN0
  set P0 := put (.set en (.entry f)) N0 with hP0
  set D0 := derefsFrom nfp 2 A (freshW nfp P0) with hD0
  set S1 := (bif Nat.beq (Nat.land form 1) 1 then put (.deref nfp (Nat.add 2 A.length) nfp .cell) D0 else D0) with hS1
  set S2 := put (.deref nfp 1 0 .fp) S1 with hS2
  set S3 := put (.deref nfp 0 0 .pc) S2 with hS3
  set S4 := put (.jump oc en nfp) S3 with hS4
  set S5 := derefsFrom nfp (Nat.add 2 A.length) R S4 with hS5
  have a45 : Adv S4 S5 := adv_derefsFrom _ _ _ _
  have a34 : Adv S3 S4 := adv_put _ _
  have a23 : Adv S2 S3 := adv_put _ _
  have a12 : Adv S1 S2 := adv_put _ _
  have aD1 : Adv D0 S1 := by rw [hS1]; cases Nat.beq (Nat.land form 1) 1 <;> first | exact Adv.refl _ | exact adv_put _ _
  have aPD : Adv P0 D0 := (adv_freshW _ _).trans (adv_derefsFrom _ _ _ _)
  have aNP : Adv N0 P0 := adv_put _ _
  have g4 : Grows S4 fin := a45.gr.trans hg
  have g3 : Grows S3 fin := a34.gr.trans g4
  have g2 : Grows S2 fin := a23.gr.trans g3
  have g1 : Grows S1 fin := a12.gr.trans g2
  have gD : Grows D0 fin := aD1.gr.trans g1
  have gP : Grows P0 fin := aPD.gr.trans gD
  have gN : Grows N0 fin := aNP.gr.trans gP
  -- the stores, up to `S1`
  have sN : Seg X L fp P st N0 0 := seg_need gN hnf
  have sP : Seg X L fp P N0 P0 0 := seg_put hc (Sfx.of_grows gP hfin) noJump_set fun _ ↦ he
  have sF : Seg X L fp P P0 (freshW nfp P0) 0 := Seg.keeps (keeps_freshW _ _) fun h ↦ by rw [freshW_sc]; exact h
  have sD : Seg X L fp P (freshW nfp P0) D0 0 := seg_derefsFrom hc hfin hn 2 A _ hA gD
  have sD1 : Seg X L fp P D0 S1 0 := by
    rw [hS1] at g1 ⊢
    cases hb : Nat.beq (Nat.land form 1) 1 <;> simp only [hb, Bool.cond_true, Bool.cond_false] at g1 ⊢
    · exact Seg.refl _
    · exact seg_put hc (Sfx.of_grows g1 hfin) noJump_deref' fun _ ↦
        ⟨_, _, hn, inK_ofK _, hn, by rw [limb_ofK0]; exact hself hb⟩
  have s01 : Seg X L fp P st S1 0 :=
    seg_trans0 (adv_need _ _ _).gr (aNP.trans (aPD.trans aD1)).gr sN <|
      seg_trans0 aNP.gr (aPD.trans aD1).gr sP <|
        seg_trans0 (adv_freshW _ _).gr ((adv_derefsFrom _ _ _ _).trans aD1).gr sF <|
          seg_trans0 (adv_derefsFrom _ _ _ _).gr aD1.gr sD sD1
  -- the return registers
  have s12 : Seg X L fp P S1 S2 0 :=
    seg_put hc (Sfx.of_grows g2 hfin) noJump_deref' fun _ ↦ ⟨_, _, hn, inK_ofK _, hv0, by
      rw [limb_ofK0, derefSource]; exact h1⟩
  have hpc : S5.pc - R.length = S1.pc + 3 := by
    rw [hS5, derefsFrom_pc, hS4, hS3, hS2, put_pc, put_pc, put_pc]; omega
  rw [hpc] at h0 hrun
  have s23 : Seg X L fp P S2 S3 0 :=
    seg_put hc (Sfx.of_grows g3 hfin) noJump_deref' fun _ ↦ ⟨_, _, hn, inK_ofK _, hv0, by
      rw [limb_ofK0, derefSource_pc, hS2, put_pc, h0]; congr 3⟩
  have s03 : Seg X L fp P st S3 0 :=
    seg_trans0 ((adv_need _ _ _).trans (aNP.trans (aPD.trans aD1))).gr (a12.trans a23).gr s01
      (seg_trans0 a12.gr a23.gr s12 s23)
  have hd : L.read (addressOfIndex fp * addressOfIndex en) = some (ofK (addressOfIndex e)) := hent ▸ he
  have h3pc : S3.pc + 1 = S1.pc + 3 := by rw [hS3, hS2, put_pc, put_pc]
  by_cases h0c : c0 = 0
  · subst h0c
    have hR' := hR0 rfl
    subst hR'
    have s34 : Seg X L fp P S3 S4 0 := seg_jumpTo hc (Sfx.of_grows g4 hfin) fun _ ↦
      ⟨_, jumpsTo_fall hoc hd hn (inK_ofK _) (inK_ofK _), RunT.refl _⟩
    simp only [ite_true]
    exact seg_trans0 ((adv_need _ _ _).trans (aNP.trans (aPD.trans (aD1.trans (a12.trans a23))))).gr a34.gr s03 s34
  · have s34 : Seg X L fp P S3 S4 k Dc := seg_jumpTo hc (Sfx.of_grows g4 hfin) fun _ ↦
      ⟨_, jumpsTo_go h0c hK hoc hd hn, by rw [h3pc]; exact hrun h0c⟩
    have s45 : Seg X L fp P S4 S5 0 := seg_derefsFrom hc hfin hn _ R _ (hR h0c) hg
    simp only [h0c, ite_false]
    exact (((Seg.trans ((adv_need _ _ _).trans (aNP.trans (aPD.trans (aD1.trans (a12.trans a23))))).gr a34.gr s03
      s34).trans
      ((((adv_need _ _ _).trans (aNP.trans (aPD.trans (aD1.trans (a12.trans a23))))).trans a34).gr) a45.gr s45).mono
      (by funext op; simp)).congrD (by simp)


/-- **A dispatch's code runs** (`emitDispatch`): the arguments stored, the callee's return registers
written (its return pc the join `tJ`'s, held by `jn`), the slot read of the selector's table entry into
`en`, the jump to the callee, which runs back to the join, the returns loaded. -/
theorem seg_emitDispatch (hc : CodeOk X E code) (hfin : Sfx E fin) (hnf : NoFail fin) {xc first nfp jn en one tJ : ℕ}
    {fs' : List FnId} {A R : List ℕ} {st : St} (hg : Grows (emitDispatch xc fs' first nfp jn en one tJ A R st) fin)
    {kfp kk e : ℕ}
    (hn : L.read (addressOfIndex fp * addressOfIndex nfp) = some (ofK (addressOfIndex kfp)))
    (hA : ∀ k (hk : k < A.length), ∃ w, L.read (addressOfIndex fp * addressOfIndex A[k]) = some w ∧
      L.read (addressOfIndex kfp * addressOfIndex (2 + k)) = some w)
    (h1 : L.read (addressOfIndex kfp * addressOfIndex 1) = some (ofK (addressOfIndex fp)))
    (hjn : L.read (addressOfIndex fp * addressOfIndex jn) = some (immVal X (.pc tJ)))
    (h0 : L.read (addressOfIndex kfp * addressOfIndex 0) = some (immVal X (.pc tJ)))
    (hd0 : ∃ v, L.read (addressOfIndex fp * addressOfIndex 0) = some v)
    (hx : L.read (addressOfIndex fp * addressOfIndex xc) = some (ofK (addressOfIndex kk)))
    (hen : L.read (addressOfIndex fp * addressOfIndex en) = some (ofK (addressOfIndex e)))
    (hslot : L.read (addressOfIndex kk * addressOfIndex (X.tblBase + first)) = some (ofK (addressOfIndex e)))
    {k : Opcode → ℕ} {Dc : List (Registers K → Prop)}
    (hrun : RunT guestProgram L P Dc ⟨addressOfIndex e, addressOfIndex kfp⟩ (reg X fp tJ) k)
    (hR : ∀ k (hk : k < R.length), ∃ w, L.read (addressOfIndex fp * addressOfIndex R[k]) = some w ∧
      L.read (addressOfIndex kfp * addressOfIndex (Nat.add 2 A.length + k)) = some w) :
    Seg X L fp P st (emitDispatch xc fs' first nfp jn en one tJ A R st) k Dc := by
  obtain ⟨v0, hv0⟩ := hd0
  unfold emitDispatch at hg ⊢
  dsimp only at hg ⊢
  set N0 := need (holds st.sc one 1) 70 st with hN0
  set D0 := derefsFrom nfp 2 A (freshW nfp N0) with hD0
  set S1 := put (.deref nfp 1 0 .fp) D0 with hS1
  set S2 := put (.set jn (.pc tJ)) S1 with hS2
  set S3 := put (.deref nfp 0 jn .cell) S2 with hS3
  set S4 := put (.slot xc first en) S3 with hS4
  set S5 := put (.jump one en nfp) S4 with hS5
  set S6 := need (Nat.beq S5.pc tJ) 71 S5 with hS6
  set S7 := { S6 with tbl := entriesObl first fs' S6.tbl } with hS7
  set S8 := derefsFrom nfp (Nat.add 2 A.length) R S7 with hS8
  have aN : Adv N0 D0 := (adv_freshW _ _).trans (adv_derefsFrom _ _ _ _)
  have a01 : Adv st S1 := ((adv_need _ _ _).trans aN).trans (adv_put _ _)
  have a14 : Adv S1 S4 := ((adv_put _ _).trans (adv_put _ _)).trans (adv_put _ _)
  have a46 : Adv S4 S6 := (adv_put _ _).trans (adv_need _ _ _)
  have a68 : Adv S6 S8 := (adv_withTblE first fs' (Adv.refl S6)).trans (adv_derefsFrom _ _ _ _)
  have g6 : Grows S6 fin := a68.gr.trans hg
  have g5 : Grows S5 fin := (adv_need _ _ _).gr.trans g6
  have g4 : Grows S4 fin := (adv_put _ _).gr.trans g5
  have g3 : Grows S3 fin := (adv_put _ _).gr.trans g4
  have g2 : Grows S2 fin := (adv_put _ _).gr.trans g3
  have g1 : Grows S1 fin := (adv_put _ _).gr.trans g2
  have gD : Grows D0 fin := (adv_put _ _).gr.trans g1
  have gN : Grows N0 fin := aN.gr.trans gD
  have hone := need_true gN hnf
  have hpc : S5.pc = tJ := by
    have := need_true g6 hnf; exact Nat.eq_of_beq_eq_true this
  have s0D : Seg X L fp P st D0 0 :=
    seg_trans0 (adv_need _ _ _).gr aN.gr (seg_need gN hnf) <|
      seg_trans0 (adv_freshW _ _).gr (adv_derefsFrom _ _ _ _).gr
        (Seg.keeps (keeps_freshW _ _) fun h ↦ by rw [freshW_sc]; exact h)
        (seg_derefsFrom hc hfin hn 2 A _ hA gD)
  have sD4 : Seg X L fp P D0 S4 0 :=
    seg_trans0 (adv_put _ _).gr a14.gr
      (seg_put hc (Sfx.of_grows g1 hfin) noJump_deref' fun _ ↦ ⟨_, _, hn, inK_ofK _, hv0, by
        rw [limb_ofK0, derefSource]; exact h1⟩) <|
      seg_trans0 (adv_put _ _).gr ((adv_put _ _).trans (adv_put _ _)).gr
        (seg_put hc (Sfx.of_grows g2 hfin) noJump_set fun _ ↦ hjn) <|
      seg_trans0 (adv_put _ _).gr (adv_put _ _).gr
        (seg_put hc (Sfx.of_grows g3 hfin) noJump_deref' fun _ ↦ ⟨_, _, hn, inK_ofK _, hjn, by
          rw [limb_ofK0]; exact h0⟩)
        (seg_put hc (Sfx.of_grows g4 hfin) (by intro _ _ _ h; cases h) fun _ ↦
          ⟨_, _, hx, inK_ofK _, hen, by rw [limb_ofK0]; exact hslot⟩)
  intro hsc0 hown
  have s45 : Seg X L fp P S4 S5 k Dc := seg_jumpTo hc (Sfx.of_grows g5 hfin) fun _ ↦ by
    have h1' := holds_sound hsc0 hone
    rw [imm_one, ← ofK_one, ← rd_add'] at h1'
    refine ⟨_, jumpsTo_go (by rw [ofK_one]; exact one_ne_zero) (inK_ofK 1) h1' hen hn, ?_⟩
    have : S4.pc + 1 = tJ := by rw [← hpc]; exact (put_pc _ _).symm
    rw [this]; exact hrun
  have s56 : Seg X L fp P S5 S6 0 := seg_need g6 hnf
  have s67 : Seg X L fp P S6 S7 0 := Seg.keeps ⟨rfl, rfl⟩ id
  have s78 : Seg X L fp P S7 S8 0 := seg_derefsFrom hc hfin hn _ R _ hR hg
  have a0D : Adv st D0 := (adv_need _ _ _).trans aN
  have aD4 : Adv D0 S4 := (adv_put _ _).trans a14
  have a45 : Adv S4 S5 := adv_put _ _
  have a56 : Adv S5 S6 := adv_need _ _ _
  have a67 : Adv S6 S7 := adv_withTblE first fs' (Adv.refl S6)
  have a78 : Adv S7 S8 := adv_derefsFrom _ _ _ _
  have := Seg.trans (a0D.trans (aD4.trans (a45.trans (a56.trans a67)))).gr a78.gr
    (Seg.trans (a0D.trans (aD4.trans (a45.trans a56))).gr a67.gr
      (Seg.trans (a0D.trans (aD4.trans a45)).gr a56.gr
        (Seg.trans (a0D.trans aD4).gr a45.gr (Seg.trans a0D.gr aD4.gr s0D sD4) s45) s56) s67) s78
  exact ((this.mono (by funext op; simp)).congrD (by simp)) hsc0 hown


/-- **A loop tail's stores into the next frame**, but those already there. -/
theorem seg_storesNext (hc : CodeOk X E code) (hfin : Sfx E fin) {nfp kfp fs' : ℕ}
    (hn : L.read (addressOfIndex fp * addressOfIndex nfp) = some (ofK (addressOfIndex kfp))) :
    ∀ (o : ℕ) (cs : List ℕ) (st : St), (∀ k (hk : k < cs.length), ∃ w, L.read (addressOfIndex fp *
      addressOfIndex cs[k]) = some w ∧ L.read (addressOfIndex kfp * addressOfIndex (o + k)) = some w) →
      Grows (storesNext nfp fs' o cs st) fin → Seg X L fp P st (storesNext nfp fs' o cs st) 0
  | _, [], st, _, _ => Seg.refl st
  | o, c :: cs, st, hw, hg => by
      show Seg X L fp P st (storesNext nfp fs' (Nat.succ o) cs
        (bif Nat.beq c (Nat.add fs' o) then st else put (.deref nfp o c .cell) st)) 0
      have hg' : Grows (storesNext nfp fs' (Nat.succ o) cs
        (bif Nat.beq c (Nat.add fs' o) then st else put (.deref nfp o c .cell) st)) fin := hg
      have hw' : ∀ k (hk : k < cs.length), ∃ w, L.read (addressOfIndex fp * addressOfIndex cs[k]) = some w ∧
          L.read (addressOfIndex kfp * addressOfIndex (Nat.succ o + k)) = some w := fun k hk ↦ by
        obtain ⟨w, h1, h2⟩ := hw (k + 1) (by simp; omega)
        exact ⟨w, by simpa using h1, by rw [show Nat.succ o + k = o + (k + 1) by omega]; exact h2⟩
      cases hb : Nat.beq c (Nat.add fs' o) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at hg' ⊢
      · obtain ⟨w, h1, h2⟩ := hw 0 (by simp)
        exact seg_trans0 (grows_put _ _) (adv_storesNext _ _ _ _ _).gr
          (seg_put hc (Sfx.of_grows ((adv_storesNext _ _ _ _ _).gr.trans hg') hfin) noJump_deref' fun _ ↦
            holds_derefCell hn h1 (by simpa using h2))
          (seg_storesNext hc hfin hn (Nat.succ o) cs _ hw' hg')
      · exact seg_storesNext hc hfin hn (Nat.succ o) cs _ hw' hg'

theorem gp_mul' (a b : ℕ) : ofK (addressOfIndex a) * ofK (addressOfIndex b) = ofK (addressOfIndex (a + b)) := by
  rw [← ofK_mul, gmul]

/-- **A loop tail's code up to its jump runs** (`emitTail`): the next frame `kfp = fp·g^fs'` computed
into `nfp`, the `mid` plumbing, the entry, the arguments and the next frame's own pointer stored, and
the function's return registers copied into the next frame. -/
theorem seg_emitTail (hc : CodeOk X E code) (hfin : Sfx E fin) (hnf : NoFail fin) (hm : X.main = true → fp = 0)
    {q : Q} (hS : StatOk q L fp) (hhd : ∃ v, L.read (addressOfIndex (fp + 0)) = some v)
    {fs' : ℕ} {f : FnId} {mid : List Plumb} {scale nfp en fpc oc : ℕ} {A : List ℕ} {st : St}
    (hg : Grows (emitTail X fs' f mid scale nfp en fpc oc A st) fin) (hmid : plumbsOk X q mid = true)
    (hscale : L.read (addressOfIndex fp * addressOfIndex scale) = some (immVal X (.gp fs')))
    (hn : L.read (addressOfIndex fp * addressOfIndex nfp) = some (ofK (addressOfIndex (fp + fs'))))
    (he : L.read (addressOfIndex fp * addressOfIndex en) = some (immVal X (.entry f)))
    (hA : ∀ k (hk : k < A.length), ∃ w, L.read (addressOfIndex fp * addressOfIndex A[k]) = some w ∧
      L.read (addressOfIndex (fp + fs') * addressOfIndex (2 + k)) = some w)
    (hself : L.read (addressOfIndex (fp + fs') * addressOfIndex (Nat.add 2 A.length)) =
      some (ofK (addressOfIndex (fp + fs'))))
    (h1 : ∃ w, L.read (addressOfIndex fp * addressOfIndex 1) = some w ∧
      L.read (addressOfIndex (fp + fs') * addressOfIndex 1) = some w)
    (h0 : ∃ w, L.read (addressOfIndex fp * addressOfIndex 0) = some w ∧
      L.read (addressOfIndex (fp + fs') * addressOfIndex 0) = some w) :
    ∃ T, emitTail X fs' f mid scale nfp en fpc oc A st = put (.jump oc en nfp) T ∧ Seg X L fp P st T 0 ∧
      Adv st T ∧ (fpOk X st.sc fpc && has oc) = true := by
  unfold emitTail at hg ⊢
  refine ⟨_, rfl, ?_⟩
  set N0 := need (fpOk X st.sc fpc && has oc) 60 st with hN0
  set T1 := put (.set scale (.gp fs')) N0 with hT1
  set T2 := put (.mul fpc scale nfp) T1 with hT2
  set T3 := plumbs X mid T2 with hT3
  set T4 := put (.set en (.entry f)) T3 with hT4
  set T5 := storesNext nfp fs' 2 A T4 with hT5
  set T6 := (bif Nat.beq nfp (Nat.add fs' (Nat.add 2 A.length)) then T5 else
    put (.deref nfp (Nat.add 2 A.length) nfp .cell) T5) with hT6
  set T7 := put (.deref nfp 1 1 .cell) T6 with hT7
  set T8 := put (.deref nfp 0 0 .cell) T7 with hT8
  have a01 : Adv N0 T1 := adv_put _ _
  have a12 : Adv T1 T2 := adv_put _ _
  have a23 : Adv T2 T3 := adv_plumbs _ _ _
  have a34 : Adv T3 T4 := adv_put _ _
  have a45 : Adv T4 T5 := adv_storesNext _ _ _ _ _
  have a56 : Adv T5 T6 := by rw [hT6]; cases Nat.beq nfp (Nat.add fs' (Nat.add 2 A.length)) <;>
    first | exact Adv.refl _ | exact adv_put _ _
  have a67 : Adv T6 T7 := adv_put _ _
  have a78 : Adv T7 T8 := adv_put _ _
  have g8 : Grows T8 fin := (adv_put _ _).gr.trans hg
  have g7 : Grows T7 fin := a78.gr.trans g8
  have g6 : Grows T6 fin := a67.gr.trans g7
  have g5 : Grows T5 fin := a56.gr.trans g6
  have g4 : Grows T4 fin := a45.gr.trans g5
  have g3 : Grows T3 fin := a34.gr.trans g4
  have g2 : Grows T2 fin := a23.gr.trans g3
  have g1 : Grows T1 fin := a12.gr.trans g2
  have g0 : Grows N0 fin := a01.gr.trans g1
  have hok := need_true g0 hnf
  refine ⟨?_, (adv_need _ _ _).trans (a01.trans (a12.trans (a23.trans (a34.trans (a45.trans (a56.trans (a67.trans
    a78))))))), hok⟩
  intro hsc0 hown
  have hfpc := fpOk_sound hsc0 hm ((Bool.and_eq_true _ _).mp hok).1
  rw [← rd_add'] at hfpc
  obtain ⟨w1, h1a, h1b⟩ := h1
  obtain ⟨w0, h0a, h0b⟩ := h0
  have s0 : Seg X L fp P st N0 0 := seg_need g0 hnf
  have s1 : Seg X L fp P N0 T1 0 := seg_put hc (Sfx.of_grows g1 hfin) noJump_set fun _ ↦ hscale
  have s2 : Seg X L fp P T1 T2 0 := seg_put hc (Sfx.of_grows g2 hfin) (by intro _ _ _ h; cases h) fun _ ↦
    ⟨_, _, hfpc, hscale, by rw [hn]; simp only [immVal]; rw [gp_mul']⟩
  have s3 : Seg X L fp P T2 T3 0 := seg_plumbs hc hfin hnf hS hhd hmid g3
  have s4 : Seg X L fp P T3 T4 0 := seg_put hc (Sfx.of_grows g4 hfin) noJump_set fun _ ↦ he
  have s5 : Seg X L fp P T4 T5 0 := seg_storesNext hc hfin hn 2 A _ hA g5
  have s6 : Seg X L fp P T5 T6 0 := by
    rw [hT6] at g6 ⊢
    cases hb : Nat.beq nfp (Nat.add fs' (Nat.add 2 A.length)) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at g6 ⊢
    · exact seg_put hc (Sfx.of_grows g6 hfin) noJump_deref' fun _ ↦ holds_derefCell hn hn hself
    · exact Seg.refl _
  have s7 : Seg X L fp P T6 T7 0 := seg_put hc (Sfx.of_grows g7 hfin) noJump_deref' fun _ ↦ holds_derefCell hn h1a h1b
  have s8 : Seg X L fp P T7 T8 0 := seg_put hc (Sfx.of_grows g8 hfin) noJump_deref' fun _ ↦ holds_derefCell hn h0a h0b
  exact (seg_trans0 (adv_need _ _ _).gr (a01.trans (a12.trans (a23.trans (a34.trans (a45.trans (a56.trans (a67.trans
    a78))))))).gr s0 <| seg_trans0 a01.gr (a12.trans (a23.trans (a34.trans (a45.trans (a56.trans (a67.trans
    a78)))))).gr s1 <| seg_trans0 a12.gr (a23.trans (a34.trans (a45.trans (a56.trans (a67.trans a78))))).gr s2 <|
    seg_trans0 a23.gr (a34.trans (a45.trans (a56.trans (a67.trans a78)))).gr s3 <|
    seg_trans0 a34.gr (a45.trans (a56.trans (a67.trans a78))).gr s4 <|
    seg_trans0 a45.gr (a56.trans (a67.trans a78)).gr s5 <| seg_trans0 a56.gr (a67.trans a78).gr s6 <|
    seg_trans0 a67.gr a78.gr s7 s8) hsc0 hown

end

end
end LeanVM.Guest.Emit
