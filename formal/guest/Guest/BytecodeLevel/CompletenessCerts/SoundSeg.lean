/-
  Guest.BytecodeLevel.CompletenessCerts.SoundSeg

  What the segments' check says of each segment: its offsets have rules and lie in its block, its
  counts are its code's, its exit is the jump its record names, and the control statements are
  each the exit of one segment.
-/

module

public import Guest.BytecodeLevel.CompletenessCerts.Seg
public import Guest.BytecodeLevel.CompletenessCerts.SoundPc

/-!
# The segments' check, static

`segOk` streams the code, the lanes and the segments together (`segRun`), the walk's state
(`SgSt`) the current segment, its counts and `SET`s so far and the control statements' cursor.
Along the stream the state is that of the code before the offset (`Inv`): the current segment not
entered yet, or entered with its offsets so far checked (`SegBody`), counted (`accOf`) and their
`SET`s listed (`evOf`); every earlier segment checked (`SegChk`); and every control statement
record before the cursor a chained `match`'s or the exit of an earlier segment (`UsedBy`).

So `segOk` (`segOk_sound`), or its ranges (`segRange_step`, `segRange_last`), give `SegFacts`:
every segment checked, and every control statement record that ends a segment (not a chained
`match`'s, nonzero) the exit of one segment, the segments' stops increasing (`stop_lt`).
-/

namespace LeanVM.Guest.BytecodeLevel.CompletenessCerts

open LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Packed

@[expose] public section

/-- Offset `i`'s lane. -/
noncomputable def lnOf (D : CD) (i : ℕ) : ℕ := Chunks.lane D.T.pcs 64 64 i

/-- The code `[a, i)`. -/
def slice (F : List OffsetInstruction) (a i : ℕ) : List OffsetInstruction := (F.drop a).take (i - a)

/-- The `SET`s of the code `[a, i)`, the latest first (`evAdd`'s). -/
def evOf (F : List OffsetInstruction) (a i : ℕ) : List (ℕ × ℕ) := (slice F a i).foldl evAdd []

/-- The counts of the code `[a, i)`, packed (`opOne`'s). -/
def accOf (F : List OffsetInstruction) (a i : ℕ) : ℕ := (slice F a i).foldl (fun s ins ↦ s + opOne ins) 0

/-- **The offsets `[a, e)` of a segment of block `b`**: each has a rule, its lane's block `b`, and is
no `JUMP` but one whose condition cell holds `0`. -/
def SegBody (D : CD) (F : List OffsetInstruction) (a e b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < e → ∃ ins, F[i]? = some ins ∧ bits (lnOf D i) 16 6 ≠ 0 ∧ bits (lnOf D i) 0 16 = b ∧
    (isJ ins = true → zc D (evOf F a i) ins = true)

/-- **Segment `x` leaves by the `JUMP` at its stop**, checked against the control statement record
`r` (`used`: the exit is `r`'s). -/
def ExitChk (D : CD) (P : PowTree) (fs : ℕ) (F : List OffsetInstruction) (x r : ℕ) (used : Bool) : Prop :=
  ∃ oc od of, F[sStop x]? = some (.jump oc od of) ∧ bits (lnOf D (sStop x)) 16 6 ≠ 0 ∧
    bits (lnOf D (sStop x)) 0 16 = sBlk x ∧ accOf F (sStart x) (sStop x) + 2 ^ 80 = bits x 80 120 ∧
    exitOk D P fs (evOf F (sStart x) (sStop x)) x r oc od of = some used

/-- **Segment `x` falls** into its stop, its target. -/
def FallChk (F : List OffsetInstruction) (x : ℕ) : Prop :=
  sExit x = Local.exFall ∧ sTgt x = sStop x ∧ accOf F (sStart x) (sStop x) = bits x 80 120

/-- **What `segOk` checks of segment `si`**: its offsets, and its fall (the next segment starting at
its stop) or its exit by a `JUMP` (the next segment starting past it). -/
def SegChk (D : CD) (P : PowTree) (fs : ℕ) (F : List OffsetInstruction) (si : ℕ) : Prop :=
  sStart (segR D si) ≤ sStop (segR D si) ∧
  SegBody D F (sStart (segR D si)) (sStop (segR D si)) (sBlk (segR D si)) ∧
  ((FallChk F (segR D si) ∧ (si + 1 < D.T.nseg → sStart (segR D (si + 1)) = sStop (segR D si))) ∨
   ((∃ r used, ExitChk D P fs F (segR D si) r used ∧ (used = true → ∃ c, r = gv Local.ctlW D.T.ctls c)) ∧
     (si + 1 < D.T.nseg → sStop (segR D si) < sStart (segR D (si + 1)))))

/-- **Segment `si` is left by the `JUMP` of control statement `c`.** -/
def UsedBy (D : CD) (P : PowTree) (fs : ℕ) (F : List OffsetInstruction) (si c : ℕ) : Prop :=
  ExitChk D P fs F (segR D si) (gv Local.ctlW D.T.ctls c) true

/-- **The walk's state before offset `pc`.** -/
structure Inv (D : CD) (P : PowTree) (fs : ℕ) (F : List OffsetInstruction) (pc : ℕ) (st : SgSt) : Prop where
  x : st.x = segR D st.si
  cur : st.si < D.T.nseg → (pc ≤ sStart st.x ∧ st.acc = 0 ∧ st.ev = []) ∨
    (sStart st.x ≤ pc ∧ pc ≤ sStop st.x ∧ SegBody D F (sStart st.x) pc (sBlk st.x) ∧
      st.acc = accOf F (sStart st.x) pc ∧ st.ev = evOf F (sStart st.x) pc)
  done : ∀ si < st.si, si < D.T.nseg → SegChk D P fs F si
  ctl : ∀ c < st.ci, cKind (gv Local.ctlW D.T.ctls c) = ctlChained ∨
    ∃ si < st.si, si < D.T.nseg ∧ UsedBy D P fs F si c

/-- **What the segments' check gives**: every segment checked, every control statement record but
a chained `match`'s the exit of a segment. -/
structure SegFacts (D : CD) (P : PowTree) (fs : ℕ) (F : List OffsetInstruction) : Prop where
  seg : ∀ si < D.T.nseg, SegChk D P fs F si
  ctl : ∀ c, gv Local.ctlW D.T.ctls c ≠ 0 → cKind (gv Local.ctlW D.T.ctls c) ≠ ctlChained →
    ∃ si < D.T.nseg, UsedBy D P fs F si c


/-! ## Small lemmas -/

theorem listSeq'_eq {α β : Type} (l : List α) (k : List α → β) : listSeq' l k = k l := by cases l <;> rfl

theorem boolSeq_eq {β : Type} (b : Bool) (k : Bool → β) : boolSeq b k = k b := by cases b <;> rfl

theorem slice_self (F : List OffsetInstruction) (a : ℕ) : slice F a a = [] := by simp [slice]

theorem slice_succ {F : List OffsetInstruction} {a i : ℕ} {ins : OffsetInstruction} (ha : a ≤ i)
    (h : F[i]? = some ins) : slice F a (i + 1) = slice F a i ++ [ins] := by
  unfold slice
  rw [show i + 1 - a = (i - a) + 1 by omega, List.take_add_one, List.getElem?_drop,
    show a + (i - a) = i by omega, h]
  rfl

theorem accOf_self (F : List OffsetInstruction) (a : ℕ) : accOf F a a = 0 := by simp [accOf, slice_self]

theorem evOf_self (F : List OffsetInstruction) (a : ℕ) : evOf F a a = [] := by simp [evOf, slice_self]

theorem accOf_succ {F : List OffsetInstruction} {a i : ℕ} {ins : OffsetInstruction} (ha : a ≤ i)
    (h : F[i]? = some ins) : accOf F a (i + 1) = accOf F a i + opOne ins := by
  rw [accOf, slice_succ ha h, List.foldl_append]; rfl

theorem evOf_succ {F : List OffsetInstruction} {a i : ℕ} {ins : OffsetInstruction} (ha : a ≤ i)
    (h : F[i]? = some ins) : evOf F a (i + 1) = evAdd (evOf F a i) ins := by
  rw [evOf, slice_succ ha h, List.foldl_append]; rfl

theorem segBody_self (D : CD) (F : List OffsetInstruction) (a b : ℕ) : SegBody D F a a b :=
  fun _ h1 h2 ↦ absurd h2 (by omega)

theorem segBody_succ {D : CD} {F : List OffsetInstruction} {a i b : ℕ} {ins : OffsetInstruction}
    (hB : SegBody D F a i b) (ha : a ≤ i) (h : F[i]? = some ins) (ht : bits (lnOf D i) 16 6 ≠ 0)
    (hb : bits (lnOf D i) 0 16 = b) (hz : isJ ins = true → zc D (evOf F a i) ins = true) :
    SegBody D F a (i + 1) b := by
  intro k h1 h2
  rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
  · exact hB k h1 h2
  · exact ⟨ins, h, ht, hb, hz⟩

theorem cond_some {α : Type} {b : Bool} {A B : Option α} {u : α} (h : (bif b then A else B) = some u) :
    (b = true ∧ A = some u) ∨ (b = false ∧ B = some u) := by
  cases b
  · exact .inr ⟨rfl, h⟩
  · exact .inl ⟨rfl, h⟩

theorem cond_sn {α : Type} {b : Bool} {v u : α} (h : (bif b then some v else none) = some u) : b = true ∧ v = u := by
  cases b
  · cases h
  · exact ⟨rfl, Option.some.inj h⟩

theorem not_lt_of_blt {a b : ℕ} (h : Nat.blt a b = false) : ¬ a < b := fun h' ↦ by
  rw [Nat.blt_eq.mpr h'] at h; cases h

theorem and_f {a b : Bool} (h : (a && b) = false) : a = false ∨ b = false := by
  cases a <;> cases b <;> simp_all

theorem or_f {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b <;> simp_all

theorem not_f {a : Bool} (h : (!a) = false) : a = true := by cases a <;> simp_all

/-! ## The control statements' cursor -/

section Ctl

variable {D : CD}

theorem ctlNext_zero (ci : ℕ) : ctlNext D 0 ci = (ci, 0) := rfl

theorem ctlNext_succ (n ci : ℕ) : ctlNext D (n + 1) ci =
    bif Nat.beq (cKind (gv Local.ctlW D.T.ctls ci)) ctlChained then ctlNext D n (ci + 1)
    else (ci, gv Local.ctlW D.T.ctls ci) := rfl

/-- `ctlNext` skips chained records only, and gives the record it stops at, or none. -/
theorem ctlNext_spec : ∀ (n ci : ℕ), ci ≤ (ctlNext D n ci).1 ∧
    (∀ c, ci ≤ c → c < (ctlNext D n ci).1 → cKind (gv Local.ctlW D.T.ctls c) = ctlChained) ∧
    ((ctlNext D n ci).2 = 0 ∨ (ctlNext D n ci).2 = gv Local.ctlW D.T.ctls (ctlNext D n ci).1)
  | 0, ci => ⟨le_rfl, fun c h1 h2 ↦ absurd h2 (by rw [ctlNext_zero]; omega), .inl rfl⟩
  | n + 1, ci => by
    rw [ctlNext_succ]
    cases hc : Nat.beq (cKind (gv Local.ctlW D.T.ctls ci)) ctlChained
    · exact ⟨le_rfl, fun c h1 h2 ↦ absurd h2 (by simp only [Bool.cond_false]; omega), .inr rfl⟩
    · simp only [Bool.cond_true]
      obtain ⟨h1, h2, h3⟩ := ctlNext_spec n (ci + 1)
      refine ⟨by omega, fun c hc1 hc2 ↦ ?_, h3⟩
      rcases Nat.eq_or_lt_of_le hc1 with rfl | hc1
      · exact beq_t hc
      · exact h2 c hc1 hc2

end Ctl

/-! ## `ptBelow` -/

section PtBelow

theorem slot_shr_zero {w m k k0 : ℕ} (h : Nat.shiftRight m (64 + w * k0) = 0) (hk : k0 ≤ k) :
    PMap.slot w m k = 0 := by
  have : Nat.shiftRight m (64 + w * k) = 0 := by
    rw [shr] at h ⊢
    have hle : 2 ^ (64 + w * k0) ≤ 2 ^ (64 + w * k) :=
      Nat.pow_le_pow_right (by norm_num) (by have := Nat.mul_le_mul_left w hk; omega)
    exact Nat.div_eq_of_lt (lt_of_lt_of_le ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp h) hle)
  show Nat.mod _ _ = 0
  rw [show Nat.add 64 (Nat.mul w k) = 64 + w * k from rfl, this]; rfl

/-- `ptBelow`'s walk from a subtree whose keys are `r + s·k`. -/
theorem ptB_sound {w n : ℕ} : ∀ (t : PTree) (r s : ℕ), 0 < s →
    PTree.rec (motive := fun _ ↦ ℕ → ℕ → Bool)
      (fun m r s ↦ Nat.beq (Nat.shiftRight m (Nat.add 64 (Nat.mul w (Nat.div (Nat.sub (Nat.add n s) (Nat.add r 1)) s)))) 0)
      (fun _ _ gl gr r s ↦ gl r (Nat.mul 2 s) && gr (Nat.add r s) (Nat.mul 2 s)) t r s = true →
    ∀ k, n ≤ r + s * k → PTree.get w t k = none
  | .leaf m, r, s, hs, h, k, hk => by
    rw [PTree.get_leaf]
    have h0 := beq_t h
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h0
    have hk0 : (n + s - (r + 1)) / s ≤ k := by
      rcases Nat.lt_or_ge (n + s) (r + 1) with h1 | h1
      · rw [show n + s - (r + 1) = 0 by omega, Nat.zero_div]; exact Nat.zero_le _
      · apply Nat.le_of_lt_succ
        rw [Nat.div_lt_iff_lt_mul hs]
        have := Nat.mul_comm s k
        rw [Nat.succ_mul]; omega
    have := slot_shr_zero h0 hk0
    simp [PMap.get, this]
  | .node l r', r, s, hs, h, k, hk => by
    simp only [Bool.and_eq_true] at h
    rw [PTree.get_node]
    have hk2 : k >>> 1 = k / 2 := by simp [Nat.shiftRight_one]
    have e : s * k = 2 * s * (k / 2) + s * (k % 2) := by
      conv_lhs => rw [← Nat.div_add_mod k 2]
      ring
    split_ifs with he
    · refine ptB_sound l r (Nat.mul 2 s) (by show 0 < 2 * s; omega) h.1 _ ?_
      rw [hk2]; show n ≤ r + 2 * s * (k / 2)
      rw [he, Nat.mul_zero, Nat.add_zero] at e; omega
    · refine ptB_sound r' (Nat.add r s) (Nat.mul 2 s) (by show 0 < 2 * s; omega) h.2 _ ?_
      rw [hk2]; show n ≤ r + s + 2 * s * (k / 2)
      rw [show k % 2 = 1 by omega, Nat.mul_one] at e; omega

/-- **No key of a tree `ptBelow` passes at or past its bound.** -/
theorem ptBelow_sound {w : ℕ} {t : PTree} {n : ℕ} (h : ptBelow w t n = true) {k : ℕ} (hk : n ≤ k) :
    gv w t k = 0 := by
  rw [gv_eq, ptB_sound (n := n) t 0 1 (by norm_num) h k (by omega)]; rfl

end PtBelow

/-! ## The exit's check -/

section Exit

variable {D : CD} {P : PowTree} {fs : ℕ} {ev : List (ℕ × ℕ)} {x r oc od of : ℕ} {used : Bool}

/-- **What `exitOk` checks**, kind by kind. -/
theorem exitOk_some (h : exitOk D P fs ev x r oc od of = some used) :
    (sExit x = Local.exGoto ∧ used = false ∧ nz D ev oc = true ∧ gw D P ev od (D.entry + sTgt x) = true ∧
      fpc D ev of = true) ∨
    (sExit x = Local.exBr ∧ used = true ∧ bits r 20 20 = sStop x ∧ cKind r = ctlIte ∧ oc = cSel r ∧
      gw D P ev od (D.entry + sTgt x) = true ∧ fpc D ev of = true) ∨
    (sExit x = Local.exCall ∧ used = true ∧ bits r 20 20 = sStop x ∧
      ((cKind r = ctlCall ∧ nz D ev oc = true) ∨ (cKind r = ctlCallIf ∧ oc = cSel r)) ∧
      gw D P ev od (cTgt r) = true ∧ of = cQ r) ∨
    (sExit x = Local.exTCall ∧ used = true ∧ bits r 20 20 = sStop x ∧ cKind r = ctlDispatch ∧
      nz D ev oc = true ∧ od = cTgt r ∧ of = cQ r) ∨
    (sExit x = Local.exTbl ∧ used = true ∧ sUsed x ≠ 0 ∧ bits r 20 20 = sStop x ∧ cKind r = ctlMatch ∧
      nz D ev oc = true ∧ od = cTgt r ∧ fpc D ev of = true) ∨
    (sExit x = Local.exTbl ∧ used = false ∧ sUsed x = 0 ∧ gv wChain D.chain (sBlk x) ≠ 0 ∧ nz D ev oc = true ∧
      od = bits (gv wChain D.chain (sBlk x)) 0 16 ∧ fpc D ev of = true) ∨
    (sExit x = Local.exRet ∧ used = true ∧ bits r 20 20 = sStop x ∧ cKind r = ctlRet ∧ D.main = false ∧
      nz D ev oc = true ∧ od = 0 ∧ of = 1) ∨
    (sExit x = Local.exFinal ∧ used = true ∧ bits r 20 20 = sStop x ∧ cKind r = ctlRet ∧ D.main = true ∧
      nz D ev oc = true ∧ gw D P ev od 524287 = true ∧ kOf D ev of = 2) ∨
    (sExit x = Local.exTail ∧ used = true ∧ bits r 20 20 = sStop x ∧ cKind r = ctlTail ∧ oc = cSel r ∧
      gw D P ev od D.entry = true ∧ fs ≤ of ∧ nxC D (of - fs) = 3) := by
  unfold exitOk at h
  simp only [natSeq_eq, boolSeq_eq] at h
  rcases cond_some h with ⟨hk, h⟩ | ⟨-, h⟩
  · obtain ⟨hb, rfl⟩ := cond_sn h
    simp only [Bool.and_eq_true, and_assoc] at hb
    exact .inl ⟨beq_t hk, rfl, hb.1, hb.2.1, hb.2.2⟩
  rcases cond_some h with ⟨hk, h⟩ | ⟨-, h⟩
  · obtain ⟨hb, rfl⟩ := cond_sn h
    simp only [Bool.and_eq_true, and_assoc] at hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := hb
    exact .inr <| .inl ⟨beq_t hk, rfl, beq_t h1, beq_t h2, beq_t h3, h4, h5⟩
  rcases cond_some h with ⟨hk, h⟩ | ⟨-, h⟩
  · obtain ⟨hb, rfl⟩ := cond_sn h
    simp only [Bool.and_eq_true, Bool.or_eq_true, and_assoc] at hb
    obtain ⟨h1, h2, h3, h4⟩ := hb
    refine .inr <| .inr <| .inl ⟨beq_t hk, rfl, beq_t h1, ?_, h3, beq_t h4⟩
    rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
    · exact .inl ⟨beq_t h2, h2'⟩
    · exact .inr ⟨beq_t h2, beq_t h2'⟩
  rcases cond_some h with ⟨hk, h⟩ | ⟨-, h⟩
  · obtain ⟨hb, rfl⟩ := cond_sn h
    simp only [Bool.and_eq_true, and_assoc] at hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := hb
    exact .inr <| .inr <| .inr <| .inl ⟨beq_t hk, rfl, beq_t h1, beq_t h2, h3, beq_t h4, beq_t h5⟩
  rcases cond_some h with ⟨hk, h⟩ | ⟨-, h⟩
  · rcases cond_some h with ⟨hu, h⟩ | ⟨hu, h⟩
    · obtain ⟨hb, rfl⟩ := cond_sn h
      simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hb
      exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨beq_t hk, rfl, beq_t hu, beq_f hb.1, hb.2.1,
        beq_t hb.2.2.1, hb.2.2.2⟩
    · obtain ⟨hb, rfl⟩ := cond_sn h
      simp only [Bool.and_eq_true, and_assoc] at hb
      obtain ⟨h1, h2, h3, h4, h5⟩ := hb
      exact .inr <| .inr <| .inr <| .inr <| .inl ⟨beq_t hk, rfl, beq_f hu, beq_t h1, beq_t h2, h3, beq_t h4, h5⟩
  rcases cond_some h with ⟨hk, h⟩ | ⟨-, h⟩
  · obtain ⟨hb, rfl⟩ := cond_sn h
    simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hb
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb
    exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨beq_t hk, rfl, beq_t h1, beq_t h2, h3,
      h4, beq_t h5, beq_t h6⟩
  rcases cond_some h with ⟨hk, h⟩ | ⟨-, h⟩
  · obtain ⟨hb, rfl⟩ := cond_sn h
    simp only [Bool.and_eq_true, and_assoc] at hb
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb
    exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨beq_t hk, rfl, beq_t h1,
      beq_t h2, h3, h4, h5, beq_t h6⟩
  rcases cond_some h with ⟨hk, h⟩ | ⟨-, h⟩
  · obtain ⟨hb, rfl⟩ := cond_sn h
    simp only [Bool.and_eq_true, Nat.ble_eq, and_assoc] at hb
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb
    exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr ⟨beq_t hk, rfl, beq_t h1,
      beq_t h2, beq_t h3, h4, h5, beq_t h6⟩
  · cases h

/-- An exit that is its record's is at the record's anchor, and the record is not empty. -/
theorem exitOk_used (h : exitOk D P fs ev x r oc od of = some true) : bits r 20 20 = sStop x ∧ r ≠ 0 := by
  have hne : ∀ k, cKind r = k → k ≠ 0 → r ≠ 0 := fun k hk h0 hr ↦ by
    rw [hr] at hk; exact h0 (by rw [← hk]; rfl)
  rcases exitOk_some h with ⟨-, h2, -⟩ | ⟨-, -, ha, hk, -⟩ | ⟨-, -, ha, hk, -⟩ | ⟨-, -, ha, hk, -⟩ |
    ⟨-, -, -, ha, hk, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, ha, hk, -⟩ | ⟨-, -, ha, hk, -⟩ | ⟨-, -, ha, hk, -⟩
  · cases h2
  · exact ⟨ha, hne _ hk (by decide)⟩
  · refine ⟨ha, ?_⟩
    rcases hk with ⟨hk, -⟩ | ⟨hk, -⟩
    · exact hne _ hk (by decide)
    · exact hne _ hk (by decide)
  · exact ⟨ha, hne _ hk (by decide)⟩
  · exact ⟨ha, hne _ hk (by decide)⟩
  · cases h2
  · exact ⟨ha, hne _ hk (by decide)⟩
  · exact ⟨ha, hne _ hk (by decide)⟩
  · exact ⟨ha, hne _ hk (by decide)⟩

end Exit

/-! ## The walk -/

section Walk

variable {D : CD} {P : PowTree} {fs : ℕ} {F : List OffsetInstruction}

theorem nextSeg_spec {st : SgSt} {p acc lb ci : ℕ} {st' : SgSt} (h : nextSeg D st p acc lb ci = some st') :
    bits st.x 80 120 = acc ∧ st' = ⟨st.si + 1, segR D (st.si + 1), 0, [], ci, 0⟩ ∧
      (st.si + 1 < D.T.nseg → p ≤ sStart (segR D (st.si + 1))) := by
  unfold nextSeg at h
  rcases cond_some h with ⟨hb, h⟩ | ⟨-, h⟩
  · simp only [natSeq_eq] at h
    obtain ⟨hb', rfl⟩ := cond_sn h
    simp only [Bool.and_eq_true] at hb
    simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq] at hb'
    refine ⟨beq_t hb.1, rfl, fun hs ↦ ?_⟩
    rcases hb' with hb' | hb'
    · exact absurd hs (not_lt_of_blt hb')
    · exact hb'
  · cases h

/-- Entered or not, the current segment's offsets before `pc` are checked, counted and listed. -/
theorem Inv.at {pc : ℕ} {st : SgSt} (hI : Inv D P fs F pc st) (hs : st.si < D.T.nseg) (ha : sStart st.x ≤ pc) :
    SegBody D F (sStart st.x) pc (sBlk st.x) ∧ st.acc = accOf F (sStart st.x) pc ∧
      st.ev = evOf F (sStart st.x) pc := by
  rcases hI.cur hs with ⟨h1, h2, h3⟩ | ⟨-, -, h1, h2, h3⟩
  · obtain rfl : pc = sStart st.x := by omega
    exact ⟨segBody_self _ _ _ _, by rw [h2, accOf_self], by rw [h3, evOf_self]⟩
  · exact ⟨h1, h2, h3⟩

/-- A new segment after `si`, not entered, from offset `pc`. -/
theorem Inv.next {pc pc' : ℕ} {st : SgSt} {ci : ℕ} (hI : Inv D P fs F pc' st)
    (hc : SegChk D P fs F st.si) (hp : st.si + 1 < D.T.nseg → pc ≤ sStart (segR D (st.si + 1)))
    (hci : ∀ c < ci, cKind (gv Local.ctlW D.T.ctls c) = ctlChained ∨
      ∃ si < st.si + 1, si < D.T.nseg ∧ UsedBy D P fs F si c) :
    Inv D P fs F pc ⟨st.si + 1, segR D (st.si + 1), 0, [], ci, 0⟩ where
  x := rfl
  cur h := .inl ⟨hp h, rfl, rfl⟩
  done si h1 h2 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1 | rfl
    · exact hI.done si h1 h2
    · exact hc
  ctl := hci

theorem Inv.ctl_mono {pc : ℕ} {st : SgSt} (hI : Inv D P fs F pc st) : ∀ c < st.ci,
    cKind (gv Local.ctlW D.T.ctls c) = ctlChained ∨ ∃ si < st.si + 1, si < D.T.nseg ∧ UsedBy D P fs F si c :=
  fun c hc ↦ (hI.ctl c hc).imp_right fun ⟨si, h1, h2⟩ ↦ ⟨si, by omega, h2⟩

theorem falls_succ (pc n : ℕ) (st : SgSt) : falls D pc (n + 1) st =
    bif Nat.blt st.si D.T.nseg && Nat.beq (sExit st.x) Local.exFall && Nat.beq (sStop st.x) pc then
      (bif Nat.beq (sTgt st.x) pc && Nat.ble (sStart st.x) pc then
        Local.bindO (nextSeg D st pc st.acc st.lb st.ci) fun st' ↦
          bif Nat.blt st'.si D.T.nseg && !Nat.beq (sStart st'.x) pc then none else falls D pc n st'
       else none)
    else some st := rfl

/-- **The falls at `pc`** complete their segments. -/
theorem falls_inv : ∀ (n : ℕ) {pc : ℕ} {st st' : SgSt}, Inv D P fs F pc st → falls D pc n st = some st' →
    Inv D P fs F pc st'
  | 0, _, _, _, hI, h => by cases h; exact hI
  | n + 1, pc, st, st', hI, h => by
    rw [falls_succ] at h
    rcases cond_some h with ⟨hb, h⟩ | ⟨-, h⟩
    · rcases cond_some h with ⟨hb2, h⟩ | ⟨-, h⟩
      · obtain ⟨s2, hn, h⟩ := Local.bindO_eq_some h
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hb hb2
        obtain ⟨⟨hs, hx⟩, hp⟩ := hb
        obtain ⟨ht, ha⟩ := hb2
        obtain ⟨hacc, rfl, -⟩ := nextSeg_spec hn
        have hp' := beq_t hp
        obtain ⟨hB, hA, hE⟩ := hI.at hs ha
        rcases cond_some h with ⟨-, h⟩ | ⟨hb3, h⟩
        · cases h
        have hnx : st.si + 1 < D.T.nseg → sStart (segR D (st.si + 1)) = pc := fun h' ↦ by
          rcases and_f hb3 with hb3 | hb3
          · exact absurd h' (not_lt_of_blt hb3)
          · exact beq_t (not_f hb3)
        refine falls_inv n (Inv.next hI ?_ (fun h' ↦ (hnx h').ge) hI.ctl_mono) h
        unfold SegChk
        rw [← hI.x]
        refine ⟨by omega, by rw [hp']; exact hB, .inl ⟨⟨beq_t hx, by rw [beq_t ht, hp'], ?_⟩,
          fun h' ↦ by rw [hnx h', hp']⟩⟩
        rw [hp', hacc, hA]
      · cases h
    · cases h; exact hI

theorem opOne_jump (oc od of : ℕ) : opOne (.jump oc od of) = 2 ^ 80 := rfl

/-- **One offset**: the state after it. -/
theorem segStep_inv {pc : ℕ} {ins : OffsetInstruction} {st st' : SgSt} (hF : F[pc]? = some ins)
    (hI : Inv D P fs F pc st) (h : segStep D P fs pc ins (lnOf D pc) st = some st') :
    Inv D P fs F (pc + 1) st' := by
  unfold segStep at h
  obtain ⟨s1, hf, h⟩ := Local.bindO_eq_some h
  have hI1 := falls_inv 4 hI hf
  clear hI hf
  rcases cond_some h with ⟨hb, h⟩ | ⟨hb, h⟩
  · -- before the segment, or past the last
    have := Option.some.inj h
    subst this
    refine ⟨hI1.x, fun hs ↦ ?_, hI1.done, hI1.ctl⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hb
    have hlt : pc < sStart s1.x := by
      rcases hb with hb | hb
      · exact absurd hs (not_lt_of_blt hb)
      · exact Nat.blt_eq.mp hb
    rcases hI1.cur hs with ⟨-, h2, h3⟩ | ⟨h1, -⟩
    · exact .inl ⟨hlt, h2, h3⟩
    · omega
  obtain ⟨hs, ha⟩ := or_f hb
  have hs : s1.si < D.T.nseg := Nat.blt_eq.mp (not_f hs)
  have ha : sStart s1.x ≤ pc := Nat.le_of_not_lt (not_lt_of_blt ha)
  simp only [natSeq_eq] at h
  rcases cond_some h with ⟨-, h⟩ | ⟨hb, h⟩
  · cases h
  obtain ⟨hb, hblk⟩ := or_f hb
  obtain ⟨ht, hstop⟩ := or_f hb
  have ht' : bits (lnOf D pc) 16 6 ≠ 0 := beq_f ht
  have hblk' := beq_t (not_f hblk)
  have hstop' : pc ≤ sStop s1.x := Nat.le_of_not_lt (not_lt_of_blt hstop)
  obtain ⟨hB, hA, hE⟩ := hI1.at hs ha
  rcases cond_some h with ⟨hlt, h⟩ | ⟨hlt, h⟩
  · -- inside the segment
    rcases cond_some h with ⟨-, h⟩ | ⟨hz, h⟩
    · cases h
    simp only [listSeq'_eq] at h
    cases h
    refine ⟨hI1.x, fun _ ↦ .inr ⟨?_, Nat.blt_eq.mp hlt, ?_, ?_, ?_⟩, hI1.done, hI1.ctl⟩
    · dsimp only; omega
    · refine segBody_succ hB ha hF ht' hblk' fun hj ↦ ?_
      rcases and_f hz with hz | hz
      · rw [hj] at hz; cases hz
      · rw [← hE]; exact not_f hz
    · show Nat.add s1.acc (opOne ins) = _
      rw [accOf_succ ha hF, hA]; rfl
    · show evAdd s1.ev ins = _
      rw [evOf_succ ha hF, hE]
  · -- the exit
    have hpe : pc = sStop s1.x := by have := not_lt_of_blt hlt; omega
    cases ins with
    | xor => exact absurd h (by simp)
    | mul => exact absurd h (by simp)
    | set => exact absurd h (by simp)
    | deref => exact absurd h (by simp)
    | keccak => exact absurd h (by simp)
    | jump oc od of =>
      rcases hcn : ctlNext D 256 s1.ci with ⟨c1, c2⟩
      simp only at h
      rw [hcn] at h
      cases he : exitOk D P fs s1.ev s1.x c2 oc od of with
      | none => rw [he] at h; cases h
      | some used =>
        rw [he] at h
        obtain ⟨hacc, rfl, hp⟩ := nextSeg_spec h
        have hex : ExitChk D P fs F s1.x c2 used := by
          refine ⟨oc, od, of, by rw [← hpe]; exact hF, by rw [← hpe]; exact ht', by rw [← hpe]; exact hblk', ?_,
            by rw [← hpe, ← hE]; exact he⟩
          rw [← hpe, ← hA, hacc, opOne_jump]; rfl
        obtain ⟨hc0, hc1, hc2⟩ := ctlNext_spec (D := D) 256 s1.ci
        rw [hcn] at hc0 hc1 hc2
        simp only at hc0 hc1 hc2
        have hchk : SegChk D P fs F s1.si := by
          unfold SegChk
          rw [← hI1.x]
          refine ⟨by omega, by rw [← hpe]; exact hB, .inr ⟨⟨c2, used, hex, fun hu ↦ ?_⟩, fun h' ↦ ?_⟩⟩
          · subst hu
            exact ⟨c1, hc2.resolve_left (exitOk_used he).2⟩
          · have := hp h'; simp only [Nat.add_eq] at this; omega
        refine Inv.next hI1 hchk (fun h' ↦ by have := hp h'; simp only [Nat.add_eq] at this; omega) fun c hc ↦ ?_
        cases used with
        | false => exact hI1.ctl_mono c hc
        | true =>
          simp only [Bool.cond_true, Nat.add_eq] at hc
          rcases Nat.lt_or_ge c s1.ci with h1 | h1
          · exact hI1.ctl_mono c h1
          rcases Nat.lt_or_ge c c1 with h2 | h2
          · exact .inl (hc1 c h1 h2)
          obtain rfl : c = c1 := by omega
          refine .inr ⟨s1.si, by omega, hs, ?_⟩
          rw [UsedBy, ← hI1.x, ← hc2.resolve_left (exitOk_used he).2]
          exact hex

end Walk

/-! ## The stream -/

section Stream

variable {D : CD} {P : PowTree} {fs : ℕ} {F : List OffsetInstruction}

theorem segRun_cons_eq (out : ℕ → SgSt → Bool) (ins : OffsetInstruction) (code : List OffsetInstruction)
    (pc cur k : ℕ) (cs : List ℕ) (st : SgSt) : segRun D P fs out (ins :: code) pc cur k cs st =
      bif Nat.beq k 0 then
        List.rec (motive := fun _ ↦ Bool) false
          (fun c cs' _ ↦
            Option.rec (motive := fun _ ↦ Bool) false
              (fun st ↦ segRun D P fs out code (Nat.add pc 1) (Nat.shiftRight c 64) 63 cs' st)
              (segStep D P fs pc ins (Nat.land c 18446744073709551615) st)) cs
      else
        Option.rec (motive := fun _ ↦ Bool) false
          (fun st ↦ segRun D P fs out code (Nat.add pc 1) (Nat.shiftRight cur 64) (Nat.sub k 1) cs st)
          (segStep D P fs pc ins (Nat.land cur 18446744073709551615) st) := rfl

theorem orec_true {α : Type} {f : α → Bool} {o : Option α} (h : Option.rec (motive := fun _ ↦ Bool) false f o = true) :
    ∃ a, o = some a ∧ f a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

/-- **One offset of the stream**: its lane is the offset's, and the rest goes on from the next
offset's chunk state. -/
theorem segRun_cons {out : ℕ → SgSt → Bool} {ins : OffsetInstruction} {code : List OffsetInstruction}
    {pc cur k : ℕ} {cs : List ℕ} {st : SgSt} (h : segRun D P fs out (ins :: code) pc cur k cs st = true)
    (hc : ChunkAt D.T.pcs pc cur k cs) :
    ∃ st', segStep D P fs pc ins (lnOf D pc) st = some st' ∧
      ∃ cur' k' cs', ChunkAt D.T.pcs (pc + 1) cur' k' cs' ∧ segRun D P fs out code (pc + 1) cur' k' cs' st' = true := by
  rw [segRun_cons_eq] at h
  rcases hc with ⟨hj, rfl, hcs⟩ | ⟨hj, rfl, rfl, hcs⟩
  · rw [Nat.beq_refl, Bool.cond_true] at h
    cases hcs' : cs with
    | nil => rw [hcs'] at h; cases h
    | cons c t =>
      rw [hcs'] at h
      dsimp only at h
      obtain ⟨hc1, ht⟩ := drop_cons (hcs ▸ hcs')
      have hl : Nat.land c 18446744073709551615 = lnOf D pc := by
        rw [lnOf, lane_chunk, hj, Nat.mul_zero, shr, Nat.pow_zero, Nat.div_one, hc1, ← mask64]
      rw [hl] at h
      obtain ⟨st', hs, h⟩ := orec_true h
      refine ⟨st', hs, _, _, _, ?_, h⟩
      right
      have h1 : (pc + 1) % 64 = 1 := by omega
      have h2 : (pc + 1) / 64 = pc / 64 := by omega
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [h1, h2, hc1]
      · rw [h2, ht]
  · have hk : Nat.beq (64 - pc % 64) 0 = false := Local.Layout.beq_f (by omega)
    rw [hk, Bool.cond_false] at h
    simp only [Nat.sub_eq, Nat.add_eq] at h
    have hl : Nat.land (Nat.shiftRight (D.T.pcs.getD (pc / 64) 0) (64 * (pc % 64))) 18446744073709551615 =
        lnOf D pc := by rw [lnOf, lane_chunk, ← mask64]
    rw [hl] at h
    obtain ⟨st', hs, h⟩ := orec_true h
    refine ⟨st', hs, _, _, _, ?_, h⟩
    by_cases h63 : pc % 64 = 63
    · left
      refine ⟨by omega, by rw [h63], ?_⟩
      rw [hcs, show (pc + 1) / 64 = pc / 64 + 1 by omega]
    · right
      have h1 : (pc + 1) % 64 = pc % 64 + 1 := by omega
      have h2 : (pc + 1) / 64 = pc / 64 := by omega
      refine ⟨by omega, by rw [h1]; omega, ?_, ?_⟩
      · rw [h1, h2, shr, shr, shr, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_succ]
      · rw [h2, hcs]

theorem prefix_cons {ins : OffsetInstruction} {code : List OffsetInstruction} {pc : ℕ}
    (h : (ins :: code) <+: F.drop pc) : F[pc]? = some ins ∧ code <+: F.drop (pc + 1) := by
  cases hd : F.drop pc with
  | nil => rw [hd] at h; exact absurd (List.IsPrefix.length_le h) (by simp)
  | cons b t =>
    rw [hd, List.cons_prefix_cons] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨?_, ?_⟩
    · have : (F.drop pc)[0]? = some ins := by rw [hd]; rfl
      rwa [List.getElem?_drop, Nat.add_zero] at this
    · rw [← List.drop_drop, hd]; exact h

/-- **The stream checks**: from a chunk state and a walk's state that hold, its end's state holds
and passes `out`. -/
theorem segRun_sound {out : ℕ → SgSt → Bool} : ∀ (code : List OffsetInstruction) (pc cur k : ℕ) (cs : List ℕ)
    (st : SgSt), segRun D P fs out code pc cur k cs st = true → ChunkAt D.T.pcs pc cur k cs →
    code <+: F.drop pc → Inv D P fs F pc st →
    ∃ st', Inv D P fs F (pc + code.length) st' ∧ out (pc + code.length) st' = true
  | [], pc, _, _, _, st, h, _, _, hI => ⟨st, hI, h⟩
  | ins :: code, pc, cur, k, cs, st, h, hc, hp, hI => by
    obtain ⟨st1, hs, cur', k', cs', hc', h'⟩ := segRun_cons h hc
    obtain ⟨hF, hp'⟩ := prefix_cons hp
    obtain ⟨st', h1, h2⟩ := segRun_sound code (pc + 1) cur' k' cs' st1 h' hc' hp' (segStep_inv hF hI hs)
    rw [show pc + 1 + code.length = pc + (ins :: code).length by simp; omega] at h1 h2
    exact ⟨st', h1, h2⟩

/-- **The walk's end gives the segments' facts.** -/
theorem segFacts_of_end {pc : ℕ} {st : SgSt} (hI : Inv D P fs F pc st) (h : segEnd D pc st = true) :
    SegFacts D P fs F := by
  unfold segEnd at h
  obtain ⟨st', hf, h⟩ := orec_true h
  have hI' := falls_inv 4 hI hf
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hn, hb⟩ := h
  have hn := not_lt_of_blt hn
  refine ⟨fun si hs ↦ hI'.done si (by omega) hs, fun c h0 hk ↦ ?_⟩
  rcases Nat.lt_or_ge c st'.ci with hc | hc
  · rcases hI'.ctl c hc with h1 | ⟨si, -, h2, h3⟩
    · exact absurd h1 hk
    · exact ⟨si, h2, h3⟩
  · exact absurd (ptBelow_sound hb hc) h0

theorem inv_init : Inv D P fs F 0 ⟨0, segR D 0, 0, [], 0, 0⟩ where
  x := rfl
  cur _ := .inl ⟨Nat.zero_le _, rfl, rfl⟩
  done _ h := absurd h (Nat.not_lt_zero _)
  ctl _ h := absurd h (Nat.not_lt_zero _)

/-- **The whole function's segments' check.** -/
theorem segOk_sound {f : CompiledFunction} (h : segOk D P fs f = true) : SegFacts D P fs f.chunks.flatten := by
  obtain ⟨st, hI, he⟩ := segRun_sound (F := f.chunks.flatten) _ 0 0 0 _ _ h (.inl ⟨rfl, rfl, by simp⟩)
    (by simp) inv_init
  exact segFacts_of_end hI he

/-- A range's run, from a state at a multiple of `64` that holds. -/
theorem segRange_run {f : CompiledFunction} {a n si acc ci lb : ℕ} {ev : List (ℕ × ℕ)} {out : ℕ → SgSt → Bool}
    (hf : f.WellChunked) (ha : a % 64 = 0) (hI : Inv D P fs f.chunks.flatten a ⟨si, segR D si, acc, ev, ci, lb⟩)
    (h : segRange D P fs f a n si acc ci lb ev out = true) :
    ∃ st', Inv D P fs f.chunks.flatten (a + ((f.chunks.flatten.drop a).take n).length) st' ∧
      out (a + ((f.chunks.flatten.drop a).take n).length) st' = true := by
  unfold segRange at h
  rw [codeRange_eq hf] at h
  exact segRun_sound _ a 0 0 _ _ h (.inl ⟨ha, rfl, rfl⟩) (List.take_prefix _ _) hI

/-- **A range's check, not the last**: the next range's starting state holds. -/
theorem segRange_step {f : CompiledFunction} {a n si acc ci lb si' acc' ci' lb' : ℕ} {ev ev' : List (ℕ × ℕ)}
    (hf : f.WellChunked) (ha : a % 64 = 0) (hn : a + n ≤ f.chunks.flatten.length)
    (hI : Inv D P fs f.chunks.flatten a ⟨si, segR D si, acc, ev, ci, lb⟩)
    (h : segRange D P fs f a n si acc ci lb ev (segAt si' acc' ci' lb' ev') = true) :
    Inv D P fs f.chunks.flatten (a + n) ⟨si', segR D si', acc', ev', ci', lb'⟩ := by
  obtain ⟨st', h1, h2⟩ := segRange_run hf ha hI h
  have hl : ((f.chunks.flatten.drop a).take n).length = n := by
    rw [List.length_take, List.length_drop]; omega
  rw [hl] at h1 h2
  simp only [segAt, Bool.and_eq_true, beq_iff_eq] at h2
  obtain ⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩ := h2
  have hx := h1.x
  obtain ⟨si1, x1, acc1, ev1, ci1, lb1⟩ := st'
  simp only at h3 h4 h5 h6 h7 hx
  obtain rfl := beq_t h3
  obtain rfl := beq_t h4
  obtain rfl := beq_t h5
  obtain rfl := beq_t h6
  subst h7 hx
  exact h1

/-- **The last range's check gives the segments' facts.** -/
theorem segRange_last {f : CompiledFunction} {a n si acc ci lb : ℕ} {ev : List (ℕ × ℕ)} (hf : f.WellChunked)
    (ha : a % 64 = 0)
    (hI : Inv D P fs f.chunks.flatten a ⟨si, segR D si, acc, ev, ci, lb⟩)
    (h : segRange D P fs f a n si acc ci lb ev (segEnd D) = true) : SegFacts D P fs f.chunks.flatten := by
  obtain ⟨st', h1, h2⟩ := segRange_run hf ha hI h
  exact segFacts_of_end h1 h2

/-- Consecutive ranges `(a, n, si, acc, ci, lb, ev)` (`segRange`'s), each at a multiple of `64`,
each ending in the next one's start (`segAt`), the last in `segEnd`. -/
def RangesOk (D : CD) (P : PowTree) (fs : ℕ) (f : CompiledFunction) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) → Prop
  | [] => False
  | [c] => c.1 % 64 = 0 ∧
      segRange D P fs f c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2 (segEnd D) = true
  | c :: c' :: cs => c.1 % 64 = 0 ∧ c'.1 = c.1 + c.2.1 ∧ c'.1 ≤ f.chunks.flatten.length ∧
      segRange D P fs f c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2
        (segAt c'.2.2.1 c'.2.2.2.1 c'.2.2.2.2.1 c'.2.2.2.2.2.1 c'.2.2.2.2.2.2) = true ∧ RangesOk D P fs f (c' :: cs)

/-- **Consecutive ranges' checks give the segments' facts**, from a starting state that holds
(`inv_init` for the first range at `0`, from the walk's start). -/
theorem segFacts_of_ranges {f : CompiledFunction} (hf : f.WellChunked) :
    ∀ (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ))) (c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)),
    Inv D P fs f.chunks.flatten c.1 ⟨c.2.2.1, segR D c.2.2.1, c.2.2.2.1, c.2.2.2.2.2.2, c.2.2.2.2.1, c.2.2.2.2.2.1⟩ →
    RangesOk D P fs f (c :: cs) → SegFacts D P fs f.chunks.flatten
  | [], _, hI, ⟨ha, h⟩ => segRange_last hf ha hI h
  | c' :: cs, c, hI, ⟨ha, he, hn, h, hr⟩ => by
    have := segRange_step hf ha (by omega) hI h
    rw [← he] at this
    exact segFacts_of_ranges hf cs c' this hr

end Stream

/-! ## The segments in order, and the control statements' exits -/

section Order

variable {D : CD} {P : PowTree} {fs : ℕ} {F : List OffsetInstruction}

/-- An exit checked by `exitOk` is no fall. -/
theorem exitChk_kind {x r : ℕ} {used : Bool} (h : ExitChk D P fs F x r used) : sExit x ≠ Local.exFall := by
  obtain ⟨_, _, _, -, -, -, -, he⟩ := h
  rcases exitOk_some he with ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ |
    ⟨hk, -⟩ <;> rw [hk] <;> decide

/-- A segment that is no fall is left by its `JUMP`, past which the next segment starts. -/
theorem SegFacts.exit (hS : SegFacts D P fs F) {si : ℕ} (hs : si < D.T.nseg) (hx : sExit (segR D si) ≠ Local.exFall) :
    (∃ r used, ExitChk D P fs F (segR D si) r used ∧ (used = true → ∃ c, r = gv Local.ctlW D.T.ctls c)) ∧
      (si + 1 < D.T.nseg → sStop (segR D si) < sStart (segR D (si + 1))) := by
  rcases (hS.seg si hs).2.2 with ⟨⟨hf, -⟩, -⟩ | h
  · exact absurd hf hx
  · exact h

/-- The segments' starts and stops are in order. -/
theorem SegFacts.stop_le (hS : SegFacts D P fs F) {si : ℕ} : ∀ {sj : ℕ}, si < sj → sj < D.T.nseg →
    sStop (segR D si) ≤ sStart (segR D sj) ∧
      (sExit (segR D si) ≠ Local.exFall → sStop (segR D si) < sStart (segR D sj))
  | sj + 1, h1, h2 => by
    have hj : sj < D.T.nseg := by omega
    have hn : sStop (segR D sj) ≤ sStart (segR D (sj + 1)) ∧
        (sExit (segR D sj) ≠ Local.exFall → sStop (segR D sj) < sStart (segR D (sj + 1))) := by
      rcases (hS.seg sj hj).2.2 with ⟨⟨hf, -⟩, h⟩ | ⟨-, h⟩
      · exact ⟨(h h2).ge, fun h' ↦ absurd hf h'⟩
      · exact ⟨(h h2).le, fun _ ↦ h h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1 | rfl
    · obtain ⟨h3, h4⟩ := SegFacts.stop_le hS h1 hj
      have h5 := (hS.seg sj hj).1
      exact ⟨by omega, fun h' ↦ by have := h4 h'; omega⟩
    · exact hn

/-- **A control statement record that ends a segment is the exit of the segment at its anchor**:
of any segment that is no fall and stops at the record's anchor. -/
theorem SegFacts.usedBy (hS : SegFacts D P fs F) {si c : ℕ} (hs : si < D.T.nseg)
    (hx : sExit (segR D si) ≠ Local.exFall) (h0 : gv Local.ctlW D.T.ctls c ≠ 0)
    (hk : cKind (gv Local.ctlW D.T.ctls c) ≠ ctlChained) (ha : bits (gv Local.ctlW D.T.ctls c) 20 20 = sStop (segR D si)) :
    UsedBy D P fs F si c := by
  obtain ⟨sj, hj, hu⟩ := hS.ctl c h0 hk
  have hx' := exitChk_kind hu
  obtain ⟨_, _, _, -, -, -, -, he⟩ := id hu
  have hsj := (exitOk_used he).1
  rcases Nat.lt_trichotomy si sj with h | rfl | h
  · have := (hS.stop_le h hj).2 hx
    have := (hS.seg sj hj).1
    omega
  · exact hu
  · have := (hS.stop_le h hs).2 hx'
    have := (hS.seg si hs).1
    omega

end Order

end

end LeanVM.Guest.BytecodeLevel.CompletenessCerts
