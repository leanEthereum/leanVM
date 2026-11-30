module

public import X86.Pilot.ExecScalarsRestMove

/-!
# `cpu::execute::execute_scalars`: the blocks the end frees and the blocks it returns

In `blocks` (`ExecScalarsDec`), the five blocks the end frees (the links' slots, `chains`, `edges`, `next`, the hints
table, in `blocks`' order) and the `GPow`'s (`fgL`) are pairwise apart (`RR`: distinct and apart when nonempty), and
apart from those the `Execution` takes (`ob0`: the page array, the pages, `unwritten_reads`, the six rows, the
bytecode counts).
-/

namespace X86.Pilot.ExecScalarsRest

open X86 X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ExecPages X86.Pilot.ExecScalarsModel
open X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsLoop X86.Pilot.ExecScalarsKeep

@[expose] public section

/-- Two blocks, when nonempty, distinct and apart. -/
def RR (a b : BitVec 64 × Nat) : Prop := a.2 ≠ 0 → b.2 ≠ 0 → a.1 ≠ b.1 ∧ Apart a.1 a.2 b.1 b.2

theorem RR.symm {a b : BitVec 64 × Nat} (h : RR a b) : RR b a := fun hb ha =>
  ⟨fun e => (h ha hb).1 e.symm, (h ha hb).2.symm⟩

theorem rr_of {a b : BitVec 64 × Nat} (h : a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2) : RR a b := fun ha hb =>
  ⟨fun e => by have := h ha hb; unfold Apart at this; rw [e] at this; omega, h ha hb⟩

/-- In a pairwise list, an element and any other. -/
theorem pw_at {α : Type} {R : α → α → Prop} (hs : ∀ {x y}, R x y → R y x) {l1 l2 : List α} {a : α}
    (h : List.Pairwise R (l1 ++ a :: l2)) {b : α} (hb : b ∈ l1 ++ l2) : R a b := by
  rw [List.pairwise_append] at h
  obtain ⟨-, h2, h3⟩ := h
  rcases List.mem_append.mp hb with hb | hb
  · exact hs (h3 b hb a List.mem_cons_self)
  · exact (List.pairwise_cons.mp h2).1 b hb

variable {S : Sem} (GR : GRep S) (d : DataMem) (F tp : BitVec 64) (n : Nat)

/-- The hints table. -/
def tB : BitVec 64 × Nat := (tp, 16 * n)
/-- `next`. -/
def nB : BitVec 64 × Nat := vblk d (at' F 912) 8
/-- The links' slots. -/
def lB : BitVec 64 × Nat := (GPowX.mP d (at' (at' F 272) 24), 24 * GPowX.mN d (at' (at' F 272) 24))
/-- `chains`. -/
def cB : BitVec 64 × Nat := vblk d (at' (at' F 272) 56) 8
/-- `edges`. -/
def eB : BitVec 64 × Nat := vblk d (at' (at' F 272) 80) 8

/-- The blocks freed: the five in `blocks`' order, then the `GPow`'s. -/
def fgL : List (BitVec 64 × Nat) := lB d F :: cB d F :: eB d F :: nB d F :: tB tp n :: GR.blk d (at' F 640)

/-- The pages. -/
def pgL : List (BitVec 64 × Nat) := (List.range (lenAt d (at' F 272))).map fun j => (pptr d (at' F 272) j, 1572864)
/-- The rows. -/
def rwL : List (BitVec 64 × Nat) := (List.range 6).map fun t => vblk d (at' F (736 + 24 * t)) 4

/-- The blocks the `Execution` takes, as the frame has them. -/
def ob0 : List (BitVec 64 × Nat) :=
  vblk d (at' F 272) 24 :: pgL d F ++ vblk d (at' (at' F 272) 104) 4 :: rwL d F ++ [vblk d (at' F 880) 4]

theorem blocks_eq : blocksT GR d F tp n = pgL d F ++ (vblk d (at' F 272) 24 :: lB d F :: cB d F :: eB d F ::
    vblk d (at' (at' F 272) 104) 4 :: nB d F :: vblk d (at' F 880) 4 :: tB tp n :: (rwL d F ++ GR.blk d (at' F
      640))) := by
  simp only [blocksT, memBlocks, othBlocksT, pgL, rwL, lB, cB, eB, nB, tB, List.append_assoc, List.cons_append,
    List.nil_append]

theorem fg_sub : List.Sublist (fgL GR d F tp n) (blocksT GR d F tp n) := by
  rw [blocks_eq]
  exact (((((((((List.sublist_append_right (rwL d F) _).cons_cons _).cons _).cons_cons _).cons _).cons_cons
    _).cons_cons _).cons_cons
    _).cons _).trans (List.sublist_append_right _ _)

theorem rr_pw (h : apartL (blocksT GR d F tp n)) : List.Pairwise RR (fgL GR d F tp n) :=
  (h.sublist (fg_sub GR d F tp n)).imp fun h' => rr_of h'

/-- Each block freed apart from each block the `Execution` takes. -/
theorem rr_ob (h : apartL (blocksT GR d F tp n)) : ∀ x ∈ fgL GR d F tp n, ∀ c ∈ ob0 d F, RR x c := by
  have h' : List.Pairwise RR (blocksT GR d F tp n) := h.imp fun h' => rr_of h'
  have hs : ∀ {x y}, RR x y → RR y x := fun h => h.symm
  intro x hx c hc
  simp only [fgL, List.mem_cons] at hx
  simp only [ob0, List.mem_append, List.mem_cons] at hc
  rw [blocks_eq] at h'
  generalize pgL d F = P at h' hc
  generalize vblk d (at' F 272) 24 = A at h' hc
  generalize vblk d (at' (at' F 272) 104) 4 = U at h' hc
  generalize vblk d (at' F 880) 4 = Bc at h' hc
  generalize rwL d F = Rw at h' hc
  generalize GR.blk d (at' F 640) = G at h' hx
  generalize lB d F = l at h' hx
  generalize cB d F = cc at h' hx
  generalize eB d F = e at h' hx
  generalize nB d F = nn at h' hx
  generalize tB tp n = t at h' hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | hx
  · rw [show P ++ A :: x :: cc :: e :: U :: nn :: Bc :: t :: (Rw ++ G) =
      (P ++ [A]) ++ x :: (cc :: e :: U :: nn :: Bc :: t :: (Rw ++ G)) by simp] at h'
    refine pw_at hs h' ?_
    rcases hc with ((rfl | hc) | rfl | hc) | rfl | hc <;> first | (simp at hc; done) | simp [hc] | simp
  · rw [show P ++ A :: l :: x :: e :: U :: nn :: Bc :: t :: (Rw ++ G) =
      (P ++ [A, l]) ++ x :: (e :: U :: nn :: Bc :: t :: (Rw ++ G)) by simp] at h'
    refine pw_at hs h' ?_
    rcases hc with ((rfl | hc) | rfl | hc) | rfl | hc <;> first | (simp at hc; done) | simp [hc] | simp
  · rw [show P ++ A :: l :: cc :: x :: U :: nn :: Bc :: t :: (Rw ++ G) =
      (P ++ [A, l, cc]) ++ x :: (U :: nn :: Bc :: t :: (Rw ++ G)) by simp] at h'
    refine pw_at hs h' ?_
    rcases hc with ((rfl | hc) | rfl | hc) | rfl | hc <;> first | (simp at hc; done) | simp [hc] | simp
  · rw [show P ++ A :: l :: cc :: e :: U :: x :: Bc :: t :: (Rw ++ G) =
      (P ++ [A, l, cc, e, U]) ++ x :: (Bc :: t :: (Rw ++ G)) by simp] at h'
    refine pw_at hs h' ?_
    rcases hc with ((rfl | hc) | rfl | hc) | rfl | hc <;> first | (simp at hc; done) | simp [hc] | simp
  · rw [show P ++ A :: l :: cc :: e :: U :: nn :: Bc :: x :: (Rw ++ G) =
      (P ++ [A, l, cc, e, U, nn, Bc]) ++ x :: (Rw ++ G) by simp] at h'
    refine pw_at hs h' ?_
    rcases hc with ((rfl | hc) | rfl | hc) | rfl | hc <;> first | (simp at hc; done) | simp [hc] | simp
  · rw [show P ++ A :: l :: cc :: e :: U :: nn :: Bc :: t :: (Rw ++ G) =
      (P ++ A :: l :: cc :: e :: U :: nn :: Bc :: t :: Rw) ++ G by simp] at h'
    rw [List.pairwise_append] at h'
    refine hs (h'.2.2 c ?_ x hx)
    rcases hc with ((rfl | hc) | rfl | hc) | rfl | hc <;> first | (simp at hc; done) | simp [hc] | simp

end

end X86.Pilot.ExecScalarsRest
