/-
  LeanVM.Guest.CoreMode.HeapLocCall

  What the lean heap walk expects along a statement's items: the signature lists it takes from, a guarantee run's
  row that holds after a call, a conditional call's guard as the sum of two cells.
-/

module

public import LeanVM.Guest.CoreMode.HeapLocSig
import LeanVM.Guest.CoreMode.HeapLocDef
public import LeanVM.Guest.CoreMode.HeapLocStep
import LeanVM.Parameters.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Along a statement's items

The items of a position (`Path`) take entries of the statement's signature lists in order (`path_cur`, `CurSub`).
What they expect next (`Ex`) is sound (`ExSem`): a guarantee run's row (`.rdef`, kind 21) is a run the call writes,
once the factors of a product base (`.fac`) give its word. At a conditional call, the guard's sum (kind 25) is kept
in the counters (`SumOk`). Elsewhere no guarantee run's row is expected.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq_eq)

@[expose] public noncomputable section

/-! ## Signature lists -/

/-- **`cu`'s lists are entries of `cu0`'s.** -/
structure CurSub (cu cu0 : Cur) : Prop where
  pa : ∀ y ∈ cu.pa, y ∈ cu0.pa
  ra : ∀ y ∈ cu.ra, y ∈ cu0.ra
  pb : ∀ y ∈ cu.pb, y ∈ cu0.pb
  rb : ∀ y ∈ cu.rb, y ∈ cu0.rb
  mb : ∀ y ∈ cu.mb, y ∈ cu0.mb
  pp : ∀ y ∈ cu.pp, y ∈ cu0.pp
  qa : ∀ y ∈ cu.qa, y ∈ cu0.qa
  fb : ∀ y ∈ cu.fb, y ∈ cu0.fb
  qb : ∀ y ∈ cu.qb, y ∈ cu0.qb

theorem CurSub.refl (cu : Cur) : CurSub cu cu := ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h,
  fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h⟩

theorem CurSub.trans {a b c : Cur} (h1 : CurSub a b) (h2 : CurSub b c) : CurSub a c :=
  ⟨fun y h ↦ h2.pa y (h1.pa y h), fun y h ↦ h2.ra y (h1.ra y h), fun y h ↦ h2.pb y (h1.pb y h),
    fun y h ↦ h2.rb y (h1.rb y h), fun y h ↦ h2.mb y (h1.mb y h), fun y h ↦ h2.pp y (h1.pp y h),
    fun y h ↦ h2.qa y (h1.qa y h), fun y h ↦ h2.fb y (h1.fb y h), fun y h ↦ h2.qb y (h1.qb y h)⟩

theorem nil_sub {α : Type} {l : List α} : ∀ y ∈ ([] : List α), y ∈ l := fun _ h ↦ by cases h

theorem tail_sub {α : Type} {l t : List α} {a : α} (h : l = a :: t) : ∀ y ∈ t, y ∈ l :=
  fun _ hy ↦ h ▸ List.mem_cons_of_mem _ hy

/-! Setting one list to entries of its own keeps the lists entries of the old. -/

theorem Cur.sub_setPa {cu : Cur} {l : List CCell} (h : ∀ y ∈ l, y ∈ cu.pa) : CurSub (cu.setPa l) cu := by
  rw [Cur.setPa_eq]; exact ⟨h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h,
    fun _ h ↦ h, fun _ h ↦ h⟩
theorem Cur.sub_setRa {cu : Cur} {l : List CRun} (h : ∀ y ∈ l, y ∈ cu.ra) : CurSub (cu.setRa l) cu := by
  rw [Cur.setRa_eq]; exact ⟨fun _ h ↦ h, h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h,
    fun _ h ↦ h, fun _ h ↦ h⟩
theorem Cur.sub_setPb {cu : Cur} {l : List CCell} {i : ℕ} (h : ∀ y ∈ l, y ∈ cu.pb) : CurSub (cu.setPb l i) cu := by
  rw [Cur.setPb_eq]; exact ⟨fun _ h ↦ h, fun _ h ↦ h, h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h,
    fun _ h ↦ h, fun _ h ↦ h⟩
theorem Cur.sub_setRb {cu : Cur} {l : List CRun} {i : ℕ} (h : ∀ y ∈ l, y ∈ cu.rb) : CurSub (cu.setRb l i) cu := by
  rw [Cur.setRb_eq]; exact ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h,
    fun _ h ↦ h, fun _ h ↦ h⟩
theorem Cur.sub_setMb {cu : Cur} {l : List (ℕ × CCell)} {i : ℕ} (h : ∀ y ∈ l, y ∈ cu.mb) :
    CurSub (cu.setMb l i) cu := by
  rw [Cur.setMb_eq]; exact ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, h, fun _ h ↦ h, fun _ h ↦ h,
    fun _ h ↦ h, fun _ h ↦ h⟩
theorem Cur.sub_setPp {cu : Cur} {l : List (CCell × List ℕ)} (h : ∀ y ∈ l, y ∈ cu.pp) : CurSub (cu.setPp l) cu := by
  rw [Cur.setPp_eq]; exact ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, h, fun _ h ↦ h,
    fun _ h ↦ h, fun _ h ↦ h⟩
theorem Cur.sub_setQa {cu : Cur} {l : List (CRun × List ℕ)} (h : ∀ y ∈ l, y ∈ cu.qa) : CurSub (cu.setQa l) cu := by
  rw [Cur.setQa_eq]; exact ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, h,
    fun _ h ↦ h, fun _ h ↦ h⟩
theorem Cur.sub_setFb {cu : Cur} {l : List (CCell × List ℕ)} {i : ℕ} (h : ∀ y ∈ l, y ∈ cu.fb) :
    CurSub (cu.setFb l i) cu := by
  rw [Cur.setFb_eq]; exact ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h,
    fun _ h ↦ h, h, fun _ h ↦ h⟩
theorem Cur.sub_setQb {cu : Cur} {l : List (CRun × List ℕ)} {i : ℕ} (h : ∀ y ∈ l, y ∈ cu.qb) :
    CurSub (cu.setQb l i) cu := by
  rw [Cur.setQb_eq]; exact ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h,
    fun _ h ↦ h, fun _ h ↦ h, h⟩

theorem preV_cur {sl : ℕ → Option (ℕ × ℕ)} {cn : Cn} {cu : Cur} {x k : ℕ} {cn' : Cn} {cu' : Cur} {e : Ex}
    (h : PreV sl cn cu x k cn' cu' e) : CurSub cu' cu := by
  cases h with
  | pt hpa => exact Cur.sub_setPa (tail_sub hpa)
  | run _ hra => exact Cur.sub_setRa (tail_sub hra)
  | pf _ _ hpp => exact Cur.sub_setPp (tail_sub hpp)
  | q _ _ _ hqa => exact Cur.sub_setQa (tail_sub hqa)
  | kill => exact (Cur.sub_setQa nil_sub).trans ((Cur.sub_setPp nil_sub).trans ((Cur.sub_setRa nil_sub).trans
      (Cur.sub_setPa nil_sub)))

theorem loopRetV_cur {m ip : ℕ} {ei : CIdx} {cn : Cn} {cu : Cur} {x k : ℕ} {cn' : Cn} {cu' : Cur} {e : Ex}
    (h : LoopRetV m ip ei cn cu x k cn' cu' e) : CurSub cu' cu := by
  cases h with
  | pt hpa => exact Cur.sub_setPa (tail_sub hpa)
  | run _ hra => exact Cur.sub_setRa (tail_sub hra)
  | acc _ hra => exact Cur.sub_setRa (tail_sub hra)
  | pf _ _ hpp => exact Cur.sub_setPp (tail_sub hpp)
  | q _ _ _ hqa => exact Cur.sub_setQa (tail_sub hqa)
  | accQ _ _ _ hqa => exact Cur.sub_setQa (tail_sub hqa)

/-- **An item takes entries of the lists.** -/
theorem one_cur {g : G} {q : ℕ} {s : Option Stmt} {c : Ctx} {pp fs : List Fr} {cn : Cn} {cu : Cur} {ex : Ex} {x : ℕ}
    {cn' : Cn} {cu' : Cur} {ex' : Ex}
    (h : one g q (guardAt s) (siOf g q c s) c pp fs cn cu ex x = some (cn', cu', ex')) : CurSub cu' cu := by
  cases one_view h with
  | stmt _ _ _ _ h =>
    cases stmtItem_view h with
    | call _ h =>
      cases h with
      | pre h => exact preV_cur h
      | post _ _ hs => exact Cur.sub_setPb (skipTo_mem hs).2
      | postR _ _ _ hs => exact Cur.sub_setRb (skipTo_mem hs).2
      | postQ _ _ _ hs => exact Cur.sub_setQb (skipTo_mem hs).2
      | postP _ _ hs => exact Cur.sub_setFb (skipTo_mem hs).2
      | eqd => exact .refl _
      | retM _ _ hs => exact Cur.sub_setMb (skipTo_mem hs).2
      | deadW => exact .refl _
      | deadR => exact .refl _
      | drun => exact .refl _
    | callIf _ h =>
      cases h with
      | pre h => exact preV_cur h
      | sum => exact .refl _
      | run _ _ _ _ _ hs => exact Cur.sub_setRb (skipTo_mem hs).2
      | runQ _ _ _ _ _ hs => exact Cur.sub_setQb (skipTo_mem hs).2
    | ret _ _ h =>
      cases h with
      | fas => exact .refl _
      | pre h => exact preV_cur h
      | retM _ hmb => exact Cur.sub_setMb (tail_sub hmb)
      | pb _ _ hpb => exact Cur.sub_setPb (tail_sub hpb)
      | rb _ _ _ hrb => exact Cur.sub_setRb (tail_sub hrb)
      | eq => exact .refl _
    | loopRet _ _ h => exact loopRetV_cur h
    | _ => exact .refl _
  | _ => exact .refl _

/-- **A statement's items take entries of its lists.** -/
theorem path_cur {g : G} {q : ℕ} {s : Option Stmt} {c : Ctx} {pp fs : List Fr} {cn0 : Cn} {cu0 : Cur} {ex0 : Ex}
    {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} (h : Path g q s c pp fs cn0 cu0 ex0 L cn cu ex) : CurSub cu cu0 := by
  induction h with
  | refl => exact .refl _
  | tail _ ho ih => exact (one_cur ho).trans ih

/-! ## Expectations -/

/-- **What an expectation promises**: a guarantee run's row satisfies `P`, a guarantee pointer run's row (the run,
its offsets' count) `Pq`, once a product base's factors give its word. -/
def ExSem (T : Tabs) (σ : Val) (P : PRun → Prop) (Pq : PRun → ℕ → Prop) : Ex → Prop
  | .rdef c0 S lo hi => P ⟨dec T c0, S, dec T lo, dec T hi⟩
  | .qdef c0 S lo hi k => Pq ⟨dec T c0, S, dec T lo, dec T hi⟩ k
  | .fac l acc fin nx => (dec T fin).valW (vw σ) = (dec T acc).valW (vw σ) * facW σ l → ExSem T σ P Pq nx
  | .cells _ nx | .mem _ _ nx | .witR _ _ _ _ nx | .pts _ _ _ nx | .runs _ _ _ _ _ _ nx => ExSem T σ P Pq nx
  | _ => True

variable {T : Tabs} {S : Sem} {q : ℕ}

theorem exSem_srcEx {σ : Val} {P : PRun → Prop} {Pq : PRun → ℕ → Prop} (r lv : ℕ) (l : List (ℕ × ℕ × Bool)) :
    ExSem T σ P Pq (srcEx r lv l) := by
  unfold srcEx; split <;> trivial

theorem exSem_sigCellX_of {σ : Val} {P : PRun → Prop} {Pq : PRun → ℕ → Prop} {sl : ℕ → Option (ℕ × ℕ)} {cc : CCell}
    {lv v off c : ℕ} {nx e : Ex} (hs : sigCellX sl cc lv v off c nx = some e) (hnx : ExSem T σ P Pq nx) :
    ExSem T σ P Pq e := by
  rcases sigCellX_cases hs with ⟨-, -, fl, -, -, rfl⟩ | ⟨-, -, rfl⟩
  exacts [fun _ ↦ hnx, hnx]

theorem exSem_sigRun_of {σ : Val} {P : PRun → Prop} {Pq : PRun → ℕ → Prop} {sl : ℕ → Option (ℕ × ℕ)} {s' : CRun}
    {x : ℕ} {nx e : Ex} (hs : sigRun sl s' x nx = some e) (hnx : ExSem T σ P Pq nx) : ExSem T σ P Pq e := by
  unfold sigRun at hs
  exact exSem_sigCellX_of (kif_none hs).2 hnx

/-- An expectation after a signature cell, from the cell's word. -/
theorem exSem_sigCellX (h0 : B0 T) (hE : GoodE T S q) {sl : ℕ → Option (ℕ × ℕ)} {w : ℕ → E}
    (hsl : SlotOk S.σ sl w) {P : PRun → Prop} {Pq : PRun → ℕ → Prop} {cc : CCell} {lv r v off c : ℕ} {nx e : Ex}
    (hs : sigCellX sl cc lv v off c nx = some e) (hc : CellChk T q lv r v off c = true)
    (hnx : (dec T c).valW (vw S.σ) = cc.valW w → ExSem T S.σ P Pq nx) : ExSem T S.σ P Pq e := by
  rcases sigCellX_cases hs with ⟨-, -, fl, -, -, rfl⟩ | ⟨h2, -, rfl⟩
  · exact fun hf ↦ hnx (sigCellX_valW h0 hE hsl hs hc fun _ fl' he ↦ by cases he; exact hf)
  · exact hnx (sigCellX_valW h0 hE hsl hs hc fun h ↦ absurd h h2)

theorem def_run {x p r1 c : ℕ} (h : defItem T x 19 p r1 c = true) :
    dRun T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

/-- **A signature index at a site** (`sigIdx`): the side its item checks is the index at the slots' words. -/
theorem sigIdx_valW (h0 : B0 T) (hE : GoodE T S q) {sl : ℕ → Option (ℕ × ℕ)} {w : ℕ → E} (hsl : SlotOk S.σ sl w)
    {i : CIdx} {r v o J : ℕ} (hi : sigIdx sl i r v o = true) (hs : sideO T q r v o J = true) :
    (dec T J).valW (vw S.σ) = (idxC i).valW w := by
  cases i with
  | num n =>
    simp only [sigIdx, Bool.and_eq_true] at hi
    rcases sideO_valW h0 hE hs with ⟨-, -, hd⟩ | ⟨hr, -⟩
    · rw [hd, ← beq_t hi.2]; rfl
    · exact absurd (beq_t hi.1) hr
  | val b =>
    simp only [sigIdx, Bool.and_eq_true, Bool.not_eq_true'] at hi
    obtain ⟨hr, hi⟩ := hi
    split at hi
    · rename_i w' so hb
      simp only [Bool.and_eq_true] at hi
      rcases sideO_valW h0 hE hs with ⟨hr', -⟩ | ⟨-, hd⟩
      · rw [hr', Nat.beq_refl] at hr; cases hr
      · rw [hd, beq_t hi.1, beq_t hi.2, idxC, valW_baseC, hsl b w' so hb]
    · cases hi
  | mono cc =>
    simp only [sigIdx, Bool.and_eq_true, Bool.not_eq_true'] at hi
    obtain ⟨hr, hi⟩ := hi
    split at hi
    · rename_i b hcb
      split at hi
      · rename_i w' so hb
        simp only [Bool.and_eq_true] at hi
        rcases sideO_valW h0 hE hs with ⟨hr', -⟩ | ⟨-, hd⟩
        · rw [hr', Nat.beq_refl] at hr; cases hr
        · rw [hd, beq_t hi.1, beq_t hi.2, idxC, CCell.valW, hcb, prodW, prodW, hsl b w' so hb, pow_one, mul_one,
            Nat.add_comm, addressOfIndex, addressOfIndex, addressOfIndex, pow_add, ofK_mul, mul_assoc]
      · cases hi
    · cases hi

/-- **An expectation after a signature run** (`sigRun`, kind 19), from the run's base and bounds at the slots. -/
theorem exSem_sigRun (h0 : B0 T) (hE : GoodE T S q) {sl : ℕ → Option (ℕ × ℕ)} {w : ℕ → E} (hsl : SlotOk S.σ sl w)
    {P : PRun → Prop} {Pq : PRun → ℕ → Prop} {s' : CRun} {x : ℕ} {nx e : Ex} (hs : sigRun sl s' x nx = some e)
    (hd : dRun T x q (fld x 89 1048576) (fld x 25 18446744073709551616) (fld x 109 1048576) (fld x 129 1048576)
      (fld x 233 18446744073709551616) = true)
    (hnx : (dec T (fld x 25 18446744073709551616)).valW (vw S.σ) = s'.base.valW w →
      (dec T (fld x 169 18446744073709551616)).valW (vw S.σ) = (idxC s'.lo).valW w →
      (dec T (fld x 233 18446744073709551616)).valW (vw S.σ) = (idxC s'.hi).valW w → ExSem T S.σ P Pq nx) :
    ExSem T S.σ P Pq e := by
  unfold sigRun at hs
  obtain ⟨hidx, hs⟩ := kif_none hs
  simp only [sigIdxK_eq, Bool.and_eq_true] at hidx
  unfold dRun at hd
  simp only [natSeq_eq, Bool.and_eq_true, Bool.or_eq_true] at hd
  obtain ⟨⟨hb, hlo⟩, hhi⟩ := hd
  refine exSem_sigCellX h0 hE hsl (r := fld x 89 1048576) hs ?_ fun hv ↦
    hnx hv (sigIdx_valW h0 hE hsl hidx.1 hlo) (sigIdx_valW h0 hE hsl hidx.2 hhi)
  unfold CellChk
  cases hodd : Nat.beq (Nat.mod (fld x 301 16) 2) 1
  · rcases hb with hb | hb
    · rw [hodd] at hb; cases hb
    · show (Nat.beq 0 2 || ptrIs T q _ _ _ _) = true
      rw [hb, Bool.or_true]
  · rfl

/-- **A run a call guarantees** (`postR`), instantiated at its slots, is written where its guarantees are. -/
theorem run_of_post {rd : Reader} {σ : Val} {W : K → Prop} {G : HSig} {ws : List E}
    (hW : ∀ x, PostSet rd G ws x → W x) {s' : CRun} (hs' : s' ∈ G.postR) {R : PRun} (hS : R.stride = s'.stride)
    (hb : R.base.valW (vw σ) = s'.base.valW (slotW ws)) (hl : R.lo.valW (vw σ) = (idxC s'.lo).valW (slotW ws))
    (hh : R.hi.valW (vw σ) = (idxC s'.hi).valW (slotW ws)) : (HFact.run R).Holds rd W σ :=
  fun x hx ↦ hW x (.inl (.inr ⟨s', hs', by rw [CRun.Set, ← hS]; exact (runSet_congr hb hl hh).mp hx⟩))

/-! ## Along the items -/

/-- **An item keeps what is expected sound**, a statement's own item by `hstmt`. -/
theorem exSem_cellsEx {σ : Val} {P : PRun → Prop} {Pq : PRun → ℕ → Prop} {l : List CCell} {nx : Ex}
    (h : ExSem T σ P Pq nx) : ExSem T σ P Pq (cellsEx l nx) := by
  unfold cellsEx; split <;> exact h

theorem exSem_witAt {σ : Val} {P : PRun → Prop} {Pq : PRun → ℕ → Prop} {g : G} {fs : List Fr} {x cw : ℕ}
    {nx e : Ex} (h : witAt g fs x cw nx = some e) (hn : ExSem g.T σ P Pq nx) : ExSem g.T σ P Pq e := by
  rcases witAt_cases h with ⟨-, rfl⟩ | ⟨-, -, l, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ |
    ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
  exacts [hn, exSem_cellsEx hn, hn, hn, hn, hn, hn]

theorem exSem_pts {σ : Val} {P : PRun → Prop} {Pq : PRun → ℕ → Prop} {c S n : ℕ} {nx e : Ex}
    (h : ptsNext c S n nx = some e) (hn : ExSem T σ P Pq nx) : ExSem T σ P Pq e := by
  unfold ptsNext at h
  rcases kif_or h with ⟨-, h⟩ | ⟨-, h⟩
  · cases h; exact hn
  · obtain ⟨-, h⟩ := kif_some h; cases h; exact hn

theorem exSem_ptsEx {σ : Val} {P : PRun → Prop} {Pq : PRun → ℕ → Prop} {c S lo hi : ℕ} {nx e : Ex}
    (h : ptsEx c S lo hi nx = some e) (hn : ExSem T σ P Pq nx) : ExSem T σ P Pq e := by
  unfold ptsEx at h
  rcases kif_or h with ⟨-, h⟩ | ⟨-, h⟩
  · cases h; exact hn
  · rw [natSeq_eq] at h; obtain ⟨-, h⟩ := kif_some h; cases h; exact hn

theorem exSem_runsNext {σ : Val} {P : PRun → Prop} {Pq : PRun → ℕ → Prop} {c S lo hi d n : ℕ} {nx e : Ex}
    (h : runsNext c S lo hi d n nx = some e) (hn : ExSem T σ P Pq nx) : ExSem T σ P Pq e := by
  unfold runsNext at h
  rcases kif_or h with ⟨-, h⟩ | ⟨-, h⟩
  · cases h; exact hn
  · obtain ⟨-, h⟩ := kif_some h; cases h; exact hn

theorem exSem_witRV {σ : Val} {P : PRun → Prop} {Pq : PRun → ℕ → Prop} {g : G} {q : ℕ} {fs : List Fr}
    {x c0 S lo hi : ℕ} {nx e : Ex} (h : WitRV g q fs x c0 S lo hi nx e) (hn : ExSem g.T σ P Pq nx) :
    ExSem g.T σ P Pq e := by
  cases h with
  | pts _ _ _ _ _ he => exact exSem_ptsEx he hn
  | _ => exact hn

theorem exSem_pfuEx {σ : Val} {P : PRun → Prop} {Pq : PRun → ℕ → Prop} (x : ℕ) {nx : Ex}
    (hn : ExSem T σ P Pq nx) : ExSem T σ P Pq (pfuEx x nx) := by
  unfold pfuEx
  cases Nat.beq (fld x 301 16) 1
  · cases Nat.beq (fld x 301 16) 2
    exacts [hn, hn]
  · exact hn

theorem exSem_ptsP {σ : Val} {P : PRun → Prop} {Pq : PRun → ℕ → Prop} {c S n k : ℕ} {e : Ex}
    (h : ptsPNext c S n k = some e) : ExSem T σ P Pq e := by
  unfold ptsPNext at h
  rcases kif_or h with ⟨-, h⟩ | ⟨-, h⟩
  · cases h; trivial
  · obtain ⟨-, h⟩ := kif_some h; cases h; trivial

theorem exSem_ptsPEx {σ : Val} {P : PRun → Prop} {Pq : PRun → ℕ → Prop} {c S lo hi k : ℕ} {e : Ex}
    (h : ptsPEx c S lo hi k = some e) : ExSem T σ P Pq e := by
  unfold ptsPEx at h
  rcases kif_or h with ⟨-, h⟩ | ⟨-, h⟩
  · cases h; trivial
  · rw [natSeq_eq] at h; obtain ⟨-, h⟩ := kif_some h; cases h; trivial

theorem exSem_one {g : G} (hp : prodsOk g.T = true) (hE : GoodE g.T S q) {so : Option Stmt} {c : Ctx}
    {pp fs : List Fr} {cn : Cn} {cu : Cur} {ex : Ex} {x : ℕ} {cn' : Cn} {cu' : Cur} {ex' : Ex} {P : PRun → Prop}
    {Pq : PRun → ℕ → Prop} (ho : one g q (guardAt so) (siOf g q c so) c pp fs cn cu ex x = some (cn', cu', ex'))
    (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q) (hex : ExSem g.T S.σ P Pq ex)
    (hstmt : ∀ s cn'' cu'' ex'', so = some s → stmtItem g q s c cn cu x (x % 32) = some (cn'', cu'', ex'') →
      ExSem g.T S.σ P Pq ex'') : ExSem g.T S.σ P Pq ex' := by
  cases one_view ho with
  | facEnd hk hY hX hZ hJ hfin =>
    have := fac_valW (q := q) hp hE (hxq ▸ item_k hIx hk (by omega))
    rw [hY, hX, hZ, hJ, hfin] at this
    exact hex (by rw [this]; simp only [facW, mul_one])
  | facMid _ hk hY hX hZ hJ =>
    have := fac_valW (q := q) hp hE (hxq ▸ item_k hIx hk (by omega))
    rw [hY, hX, hZ, hJ] at this
    exact fun hf ↦ hex (by rw [hf, this]; simp only [facW]; ring)
  | src => exact exSem_srcEx ..
  | joinW => exact exSem_srcEx ..
  | joinR => exact exSem_srcEx ..
  | stmt _ _ _ hs h => exact hstmt _ _ _ _ hs h
  | wit he => exact exSem_witAt he trivial
  | pts hn he => exact exSem_witAt he (exSem_pts hn hex)
  | runs hn hw => exact exSem_witRV hw (exSem_runsNext hn hex)
  | ptsP _ _ _ he => exact exSem_pfuEx x (exSem_ptsP he)
  | ptsQ _ _ _ _ _ he => exact exSem_ptsPEx he
  | witR hw => exact exSem_witRV hw hex
  | mem => exact hex
  | cells => exact exSem_cellsEx hex
  | _ => trivial

/-- A needed point, run, pointer fact or pointer run's item expects a witness or nothing. -/
theorem preV_ex {σ : Val} {P : PRun → Prop} {Pq : PRun → ℕ → Prop} {sl : ℕ → Option (ℕ × ℕ)} {cn : Cn} {cu : Cur}
    {x k : ℕ} {cn' : Cn} {cu' : Cur} {e : Ex} (h : PreV sl cn cu x k cn' cu' e) : ExSem T σ P Pq e := by
  cases h with
  | pt _ _ _ _ he => exact exSem_sigCellX_of he trivial
  | run _ _ _ _ he => exact exSem_sigRun_of he trivial
  | pf _ _ _ _ _ he => exact exSem_sigCellX_of he (exSem_pfuEx x trivial)
  | q _ _ _ _ _ _ he => exact exSem_sigRun_of he trivial
  | kill => trivial

theorem loopRetV_ex {σ : Val} {P : PRun → Prop} {Pq : PRun → ℕ → Prop} {m ip : ℕ} {ei : CIdx} {cn : Cn} {cu : Cur}
    {x k : ℕ} {cn' : Cn} {cu' : Cur} {e : Ex} (h : LoopRetV m ip ei cn cu x k cn' cu' e) : ExSem T σ P Pq e := by
  cases h with
  | pt _ _ _ _ _ he => exact exSem_sigCellX_of he trivial
  | run _ _ _ _ _ he => exact exSem_sigRun_of he trivial
  | acc _ _ _ _ _ _ _ _ he => exact exSem_sigCellX_of he trivial
  | pf _ _ _ _ _ _ he => exact exSem_sigCellX_of he (exSem_pfuEx x trivial)
  | q _ _ _ _ _ _ _ he => exact exSem_sigRun_of he trivial
  | accQ _ _ _ _ _ _ _ _ _ _ he => exact exSem_sigCellX_of he (exSem_pfuEx x trivial)

/-- **Away from calls nothing names a guarantee run**: what a statement other than a call expects is sound for
any `P`. -/
theorem path_noCall {g : G} (hp : prodsOk g.T = true) (hE : GoodE g.T S q) {s : Stmt}
    (hs : ∀ f args rets, s ≠ .call f args rets) (hs' : ∀ cv f args, s ≠ .callIf cv f args) {c : Ctx}
    {pp fs : List Fr} {cn0 : Cn} {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {P : PRun → Prop} {Pq : PRun → ℕ → Prop}
    (h : Path g q (some s) c pp fs cn0 (curOf g s) .none L cn cu ex)
    (hI : ∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) : ExSem g.T S.σ P Pq ex := by
  induction h with
  | refl => trivial
  | @tail L cn cu ex x cn' cu' ex' _ ho ih =>
    have hx := hI x (List.mem_append_right _ (List.mem_singleton_self _))
    refine exSem_one hp hE ho hx.1 hx.2 (ih fun y hy ↦ hI y (List.mem_append_left _ hy)) ?_
    intro s'' cn'' cu'' ex'' hss h
    cases hss
    cases stmtItem_view h with
    | load => cases Nat.beq (fld x 169 18446744073709551616) 1 <;> trivial
    | loadW => cases Nat.beq (fld x 169 18446744073709551616) 1 <;> trivial
    | call h1 => exact absurd h1 (hs _ _ _)
    | callIf h1 => exact absurd h1 (hs' _ _ _)
    | ret _ _ h =>
      cases h with
      | fas => trivial
      | pre h => exact preV_ex h
      | retM _ _ _ _ _ he => exact exSem_sigCellX_of he trivial
      | pb _ _ _ _ _ _ he => exact exSem_sigCellX_of he trivial
      | rb _ _ _ _ _ _ he => exact exSem_sigRun_of he trivial
      | eq _ _ _ _ _ _ _ _ _ he => exact exSem_sigCellX_of he trivial
    | loopRet _ _ h => exact loopRetV_ex h
    | _ => trivial

/-- **At a call**, what its items expect is sound, given that each run the callee guarantees, at the call's slots,
satisfies `P`, and each pointer run, with its offsets' count, `Pq`. -/
theorem path_call {g : G} (h0 : B0 g.T) (hp : prodsOk g.T = true) (hE : GoodE g.T S q) {f : FnId}
    {args rets : List V} {w : ℕ → E} (hsl : SlotOk S.σ (callSlot args rets (g.sigOf f).retM) w) {P : PRun → Prop}
    {Pq : PRun → ℕ → Prop}
    (hP : ∀ s' ∈ (g.sigOf f).postR, ∀ R : PRun, R.stride = s'.stride → R.base.valW (vw S.σ) = s'.base.valW w →
      R.lo.valW (vw S.σ) = (idxC s'.lo).valW w → R.hi.valW (vw S.σ) = (idxC s'.hi).valW w → P R)
    (hPq : ∀ s' offs, (s', offs) ∈ (g.sigOf f).postPR → ∀ R : PRun, R.stride = s'.stride →
      R.base.valW (vw S.σ) = s'.base.valW w → R.lo.valW (vw S.σ) = (idxC s'.lo).valW w →
      R.hi.valW (vw S.σ) = (idxC s'.hi).valW w → Pq R (rngGot offs)) {c : Ctx}
    {pp fs : List Fr} {cn0 : Cn} {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex}
    (h : Path g q (some (.call f args rets)) c pp fs cn0 (curOf g (.call f args rets)) .none L cn cu ex)
    (hI : ∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) : ExSem g.T S.σ P Pq ex := by
  induction h with
  | refl => trivial
  | @tail L cn cu ex x cn' cu' ex' hpa ho ih =>
    have hx := hI x (List.mem_append_right _ (List.mem_singleton_self _))
    refine exSem_one hp hE ho hx.1 hx.2 (ih fun y hy ↦ hI y (List.mem_append_left _ hy)) ?_
    intro s'' cn'' cu'' ex'' hss h
    have hv := stmtItem_view h
    clear h
    cases hss
    cases hv with
    | call h1 hc =>
      cases h1
      cases hc with
      | pre h => exact preV_ex h
      | post _ _ _ _ _ _ _ he => exact exSem_sigCellX_of he trivial
      | postP _ _ _ _ _ _ he => exact exSem_sigCellX_of he trivial
      | eqd _ _ _ _ _ _ _ _ he => exact exSem_sigCellX_of he trivial
      | retM _ _ _ _ _ _ _ he => exact exSem_sigCellX_of he trivial
      | deadW => trivial
      | deadR => trivial
      | drun => trivial
      | @postR s' _ _ _ hk _ hsk he =>
        have hs' : s' ∈ (g.sigOf f).postR := (path_cur hpa).rb _ (skipTo_mem hsk).1
        exact exSem_sigRun h0 hE hsl he (hx.2 ▸ def_run (item_k hx.1 hk (by omega))) fun hb hl hh ↦
          hP s' hs' _ rfl hb hl hh
      | @postQ s' offs _ _ _ hk _ hsk _ he =>
        have hs' : (s', offs) ∈ (g.sigOf f).postPR := (path_cur hpa).qb _ (skipTo_mem hsk).1
        exact exSem_sigRun h0 hE hsl he (hx.2 ▸ def_run (item_k hx.1 hk (by omega))) fun hb hl hh ↦
          hPq s' offs hs' _ rfl hb hl hh
    | load h1 => cases h1
    | loadW h1 => cases h1
    | loadE h1 => cases h1
    | log2 h1 => cases h1
    | mul h1 => cases h1
    | copy h1 => rcases h1 with h1 | h1 <;> cases h1
    | const h1 => cases h1
    | add h1 => cases h1
    | hint h1 => cases h1
    | callIf h1 => cases h1
    | ret h1 => cases h1
    | loopRet h1 => cases h1

/-! ## Conditional calls -/

/-- **A conditional call's guard as a sum** (kind 25, kept in the counters' `s`): `1 + J + X·2^64`, the guard's
word the sum of the cells `J` and `X`. -/
def SumOk (T : Tabs) (σ : Val) (cv : V) (cn : Cn) : Prop :=
  cn.s ≠ 0 → ∃ J X, J < 18446744073709551616 ∧ X < 18446744073709551616 ∧ cn.s = 1 + J + X * 18446744073709551616 ∧
    σ cv = (dec T J).valW (vw σ) + (dec T X).valW (vw σ)

theorem sumOk_congr {σ : Val} {cv : V} {cn cn' : Cn} (he : cn'.s = cn.s) (h : SumOk T σ cv cn) : SumOk T σ cv cn' := by
  unfold SumOk at *; rw [he]; exact h

theorem fld_lt (x o m : ℕ) (hm : 0 < m) : fld x o m < m := Nat.mod_lt _ hm

theorem def_sum {x p r1 c : ℕ} (h : defItem T x 25 p r1 c = true) :
    dSum T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

/-- **An item at a conditional call keeps its guard's sum.** -/
theorem one_sumOk {g : G} (hG : GoodAt g.T S q) {cv : V} {f : FnId} {args : List V} {c : Ctx} {pp fs : List Fr}
    {cn : Cn} {cu : Cur} {ex : Ex} {x : ℕ} {cn' : Cn} {cu' : Cur} {ex' : Ex}
    (ho : one g q (guardAt (some (.callIf cv f args))) (siOf g q c (some (.callIf cv f args))) c pp fs cn cu ex x =
      some (cn', cu', ex'))
    (hIx : item g.T x = true) (hxq : fld x 5 1048576 = q) (h : SumOk g.T S.σ cv cn) : SumOk g.T S.σ cv cn' := by
  cases one_view ho with
  | rdef => exact sumOk_congr (by cases cn; rfl) h
  | qdef => exact sumOk_congr (by cases cn; rfl) h
  | fact => exact sumOk_congr (by cases cn; rfl) h
  | base => exact sumOk_congr (by cases cn; rfl) h
  | joinW => exact sumOk_congr (by cases cn; rfl) h
  | joinR => exact sumOk_congr (by cases cn; rfl) h
  | stmt _ _ _ hs h' =>
    have hv := stmtItem_view h'
    clear h'
    cases hs
    cases hv with
    | callIf h1 hc =>
      cases h1
      cases hc with
      | pre hp => rw [preV_cn hp]; exact h
      | run => exact h
      | runQ => exact h
      | sum _ hk _ hcv =>
        intro _
        refine ⟨_, _, fld_lt _ _ _ (by norm_num), fld_lt _ _ _ (by norm_num), by cases cn; rfl, ?_⟩
        have hd := def_sum (item_k hIx hk (by omega))
        simp only [dSum, Bool.and_eq_true, nmod, ndiv] at hd
        obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hd
        subst hxq
        have hA : S.σ (V.n (lane g.T.A (2 * fld x 89 1048576) % 2097152)) =
            vw S.σ (lane g.T.A (2 * fld x 89 1048576) / 2097152 % 2097152) +
              vw S.σ (lane g.T.A (2 * fld x 89 1048576) / 4398046511104) := by
          have := hG.A _ (blt_t h1) h3
          unfold Sem.Hd sumOf at this
          rwa [HFact.Holds, valW_baseC, valW_baseC] at this
        rw [vIs_eq hcv, ← beq_t h2, hA, beq_t h2, hG.env h4, hG.env h6, beq_t h5, beq_t h7]
    | load h1 => cases h1
    | loadW h1 => cases h1
    | loadE h1 => cases h1
    | log2 h1 => cases h1
    | mul h1 => cases h1
    | copy h1 => rcases h1 with h1 | h1 <;> cases h1
    | const h1 => cases h1
    | add h1 => cases h1
    | hint h1 => cases h1
    | call h1 => cases h1
    | ret h1 => cases h1
    | loopRet h1 => cases h1
  | _ => exact h

/-- **At a conditional call**, its guard's sum is kept, and what its items expect is sound, given that each run
the callee guarantees, at the call's slots, with the guard the sum of its bounds, satisfies `P`, and each pointer run,
with its offsets' count, `Pq`. -/
theorem path_callIf {g : G} (h0 : B0 g.T) (hp : prodsOk g.T = true) (hG : GoodAt g.T S q) {cv : V} {f : FnId}
    {args : List V} {w : ℕ → E} (hsl : SlotOk S.σ (argSlot args) w) {P : PRun → Prop} {Pq : PRun → ℕ → Prop}
    (hP : ∀ s' ∈ (g.sigOf f).postR, ∀ R : PRun, R.stride = s'.stride → R.base.valW (vw S.σ) = s'.base.valW w →
      R.lo.valW (vw S.σ) = (idxC s'.lo).valW w → R.hi.valW (vw S.σ) = (idxC s'.hi).valW w →
      S.σ cv = R.lo.valW (vw S.σ) + R.hi.valW (vw S.σ) → P R)
    (hPq : ∀ s' offs, (s', offs) ∈ (g.sigOf f).postPR → ∀ R : PRun, R.stride = s'.stride →
      R.base.valW (vw S.σ) = s'.base.valW w → R.lo.valW (vw S.σ) = (idxC s'.lo).valW w →
      R.hi.valW (vw S.σ) = (idxC s'.hi).valW w → S.σ cv = R.lo.valW (vw S.σ) + R.hi.valW (vw S.σ) →
      Pq R (rngGot offs)) {c : Ctx}
    {pp fs : List Fr} {cn0 : Cn} (hs0 : cn0.s = 0) {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex}
    (h : Path g q (some (.callIf cv f args)) c pp fs cn0 (curOf g (.callIf cv f args)) .none L cn cu ex)
    (hI : ∀ y ∈ L, item g.T y = true ∧ fld y 5 1048576 = q) : SumOk g.T S.σ cv cn ∧ ExSem g.T S.σ P Pq ex := by
  induction h with
  | refl => exact ⟨fun h ↦ absurd hs0 h, trivial⟩
  | @tail L cn cu ex x cn' cu' ex' hpa ho ih =>
    have hx := hI x (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨hS, hex⟩ := ih fun y hy ↦ hI y (List.mem_append_left _ hy)
    refine ⟨one_sumOk hG ho hx.1 hx.2 hS, exSem_one hp hG.E ho hx.1 hx.2 hex ?_⟩
    intro s'' cn'' cu'' ex'' hss h
    have hv := stmtItem_view h
    clear h
    cases hss
    cases hv with
    | callIf h1 hc =>
      cases h1
      cases hc with
      | pre h => exact preV_ex h
      | sum => trivial
      | @run s' _ _ _ hk _ hs0' hJX hsk he =>
        have hs' : s' ∈ (g.sigOf f).postR := (path_cur hpa).rb _ (skipTo_mem hsk).1
        obtain ⟨J, X, hJ, hX, hsJ, hsum⟩ := hS hs0'
        have hlo := fld_lt x 169 18446744073709551616 (by norm_num)
        have hhi := fld_lt x 233 18446744073709551616 (by norm_num)
        refine exSem_sigRun h0 hG.E hsl he (hx.2 ▸ def_run (item_k hx.1 hk (by omega))) fun hb hl hh ↦
          hP s' hs' _ rfl hb hl hh ?_
        rw [hsum]
        rcases hJX with e | e
        · obtain ⟨rfl, rfl⟩ : J = fld x 169 18446744073709551616 ∧ X = fld x 233 18446744073709551616 := by omega
          rfl
        · obtain ⟨rfl, rfl⟩ : J = fld x 233 18446744073709551616 ∧ X = fld x 169 18446744073709551616 := by omega
          exact add_comm _ _
      | @runQ s' offs _ _ _ hk _ hs0' hJX hsk he =>
        have hs' : (s', offs) ∈ (g.sigOf f).postPR := (path_cur hpa).qb _ (skipTo_mem hsk).1
        obtain ⟨J, X, hJ, hX, hsJ, hsum⟩ := hS hs0'
        have hlo := fld_lt x 169 18446744073709551616 (by norm_num)
        have hhi := fld_lt x 233 18446744073709551616 (by norm_num)
        refine exSem_sigRun h0 hG.E hsl he (hx.2 ▸ def_run (item_k hx.1 hk (by omega))) fun hb hl hh ↦
          hPq s' offs hs' _ rfl hb hl hh ?_
        rw [hsum]
        rcases hJX with e | e
        · obtain ⟨rfl, rfl⟩ : J = fld x 169 18446744073709551616 ∧ X = fld x 233 18446744073709551616 := by omega
          rfl
        · obtain ⟨rfl, rfl⟩ : J = fld x 233 18446744073709551616 ∧ X = fld x 169 18446744073709551616 := by omega
          exact add_comm _ _
    | load h1 => cases h1
    | loadW h1 => cases h1
    | loadE h1 => cases h1
    | log2 h1 => cases h1
    | mul h1 => cases h1
    | copy h1 => rcases h1 with h1 | h1 <;> cases h1
    | const h1 => cases h1
    | add h1 => cases h1
    | hint h1 => cases h1
    | call h1 => cases h1
    | ret h1 => cases h1
    | loopRet h1 => cases h1

end

end LeanVM.Guest.CoreMode.HLoc
