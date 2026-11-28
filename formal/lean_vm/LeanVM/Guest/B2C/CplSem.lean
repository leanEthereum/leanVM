/-
  LeanVM.Guest.B2C.CplSem

  What the completeness walk's facts rest on: the books it files from the path's atoms hold on
  the frame, and the context's fixed cells and header hold.
-/

module

public import LeanVM.Guest.B2C.CplSpec
public import LeanVM.Guest.B2C.CplJust
public import LeanVM.Guest.B2C.CplInv
public import LeanVM.Guest.B2C.CplPath
import Mathlib.Data.List.GetD
import LeanVM.Guest.StmtsAppend

/-!
# The facts of a path

`fileB_ok`: on a frame holding what the honest memory puts there (`FrameHolds`), each atom of the
path holds on its cells (`locC_holds`, `CellsHold.lean`), so every book the walk files holds.
`cxOk`: the context of a window holds.
-/

namespace LeanVM.Guest.B2C

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec
open LeanVM.Guest.Check LeanVM.Guest.Memory

@[expose] public section

/-! ## The atoms of a path hold -/

section Frame

variable {κ : ℕ} {L : MemoryImage κ} {j fp : ℕ} {σ : Val} {es : List Ev} {vs : List V}
  {kfps : List ℕ} {hdr : E × E} {loc : CLoc}

/-- **Every book the walk files from the path's atoms holds.** -/
theorem fileB_ok (hF : FrameHolds L j fp σ es vs kfps hdr) (hl : LocOk j loc)
    (hev : ∀ e ∈ es, e.Holds L.read σ) :
    ∀ (ss : List Stmt) (B : BookC), BookOk L fp B → (∀ a, Stmt.atom a ∈ ss → Ev.atom a ∈ es) →
      BookOk L fp (fileB loc (fsN j) (nxOf j) ss B)
  | [], B, hB, _ => hB
  | .atom a :: ss, B, hB, ha => by
    simp only [fileB, LAtom.seq_eq]
    cases hin : inFrame (fsN j) (cellsC (locC loc a)) || nxtAtom loc (fsN j) (nxOf j) a
    · simp only [Bool.cond_false]
      exact fileB_ok hF hl hev ss B hB fun b hb ↦ ha b (List.mem_cons_of_mem _ hb)
    · simp only [Bool.cond_true, Trie.seq_eq]
      exact fileB_ok hF hl hev ss _
        (hB.file (locC_holds hF hl hev (ha a List.mem_cons_self) (Bool.or_eq_true _ _ |>.mp hin)))
        fun b hb ↦ ha b (List.mem_cons_of_mem _ hb)
  | .ite .. :: ss, B, hB, ha => fileB_ok hF hl hev ss B hB fun b hb ↦ ha b (List.mem_cons_of_mem _ hb)
  | .match_ .. :: ss, B, hB, ha => fileB_ok hF hl hev ss B hB fun b hb ↦ ha b (List.mem_cons_of_mem _ hb)
  | .call .. :: ss, B, hB, ha => fileB_ok hF hl hev ss B hB fun b hb ↦ ha b (List.mem_cons_of_mem _ hb)
  | .callIf .. :: ss, B, hB, ha => fileB_ok hF hl hev ss B hB fun b hb ↦ ha b (List.mem_cons_of_mem _ hb)
  | .dispatch .. :: ss, B, hB, ha => fileB_ok hF hl hev ss B hB fun b hb ↦ ha b (List.mem_cons_of_mem _ hb)
  | .ret _ :: ss, B, hB, ha => fileB_ok hF hl hev ss B hB fun b hb ↦ ha b (List.mem_cons_of_mem _ hb)

/-! ## The context -/

theorem statT_get {n o : ℕ} {p : PC} : ∀ (ps : List (ℕ × PC)) (t : Trie PC),
    getF (statT n ps t) o = some p → ((o, p) ∈ ps ∧ 2 ≤ o ∧ o < n) ∨ getF t o = some p
  | [], _, h => Or.inr h
  | q :: ps, t, h => by
    simp only [statT] at h
    cases hb : (Nat.ble 2 q.1 && Nat.blt q.1 n)
    · rw [hb, Bool.cond_false] at h
      rcases statT_get ps t h with ⟨hm, h2⟩ | h'
      · exact Or.inl ⟨List.mem_cons_of_mem _ hm, h2⟩
      · exact Or.inr h'
    · rw [hb, Bool.cond_true, Trie.seq_eq] at h
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hb
      rcases statT_get ps _ h with ⟨hm, h2⟩ | h'
      · exact Or.inl ⟨List.mem_cons_of_mem _ hm, h2⟩
      · rw [getF_eq, setF_eq] at h'
        rcases Trie.get_set h' with ⟨rfl, rfl⟩ | h''
        · exact Or.inl ⟨List.mem_cons_self, hb⟩
        · exact Or.inr (by rwa [getF_eq])

/-- **A window's context holds** on an instance's frame. -/
theorem cxOk (hF : FrameHolds L j fp σ es vs kfps hdr) (hpows : (certOf j).facts.pows.Ok)
    (idx : Trie Exec.Seg) (loc : CLoc) (nv : ℕ) (stop : Option (ℕ × ℕ)) :
    CXOk L fp (cxOf j idx loc (statT (fsN j) (plumbOf j).stat .nil) nv stop) := by
  refine ⟨fun o p h ↦ ?_, fun o ho ↦ ?_, hpows⟩
  · rcases statT_get _ _ h with ⟨hm, h2, h3⟩ | h'
    · have := hF.stat _ hm h2 h3
      rw [gpow_addC] at this
      exact this
    · simp [getF_eq] at h'
  · have hK : (cxOf j idx loc (statT (fsN j) (plumbOf j).stat .nil) nv stop).main = false →
        IsInK hdr.1 ∧ IsInK hdr.2 := fun hm ↦ hF.hdrK (by
      intro h1
      simp [cxOf, cxOfD, h1] at hm)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ho with rfl | rfl
    · refine ⟨hdr.1, ?_, fun hm ↦ (hK hm).1⟩
      have := hF.hdr0
      rw [gpow_addC] at this
      exact this
    · refine ⟨hdr.2, ?_, fun hm ↦ (hK hm).2⟩
      have := hF.hdr1
      rw [gpow_addC] at this
      exact this

end Frame

end
end LeanVM.Guest.B2C
