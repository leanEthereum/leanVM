module

public import X86.Pilot.ExecScalarsModel

/-!
# `cpu::execute::execute_scalars`: one direction of `Mem::link`, step by step

`link1 m x y` as the binary runs it: `lkA` (`Mem::at(x)` and the state byte), `lkB` (`get_or_insert(x, n)`, the
index `lkI`), `lkC` (a new chain pushed), `lkD` (the edge pushed), `lkE` (the chain's head or its last edge's next),
`lkF` (the chain's tail). `link1_eq` splits `link1` into them; `ok_*`: what `link1Ok` says of them.
-/

namespace X86.Pilot.ExecScalarsLink

open X86.Pilot.ExecScalarsModel

@[expose] public section

/-- `Mem::at(x)`, then `Linked` if `Unwritten`. -/
def lkA (m : MemW) (x : Nat) : MemW :=
  if ((m.ensure x).cell x).st = 0 then (m.ensure x).setCell x { (m.ensure x).cell x with st := 1 } else m.ensure x

/-- `get_or_insert(x, n)`'s value. -/
def lkI (m : MemW) (x : Nat) : Nat := (mgoi m.links (BitVec.ofNat 64 x) m.nch).1

/-- `get_or_insert(x, n)`'s map. -/
def lkB (m : MemW) (x : Nat) : MemW := { m with links := (mgoi m.links (BitVec.ofNat 64 x) m.nch).2 }

/-- A new chain at index `i = n`. -/
def lkC (m : MemW) (i : Nat) : MemW :=
  if i = m.nch then { m with chains := upd m.chains m.nch (noEdge, noEdge), nch := m.nch + 1 } else m

/-- The edge to `y` pushed. -/
def lkD (m : MemW) (y : Nat) : MemW := { m with edges := upd m.edges m.ned (y, noEdge), ned := m.ned + 1 }

/-- Chain `i`'s head `e` if it has no edge, else its last edge's next. -/
def lkE (m : MemW) (i e : Nat) : MemW :=
  if (m.chains i).2 = noEdge then { m with chains := upd m.chains i (e, (m.chains i).2) }
  else { m with edges := upd m.edges (m.chains i).2 ((m.edges (m.chains i).2).1, e) }

/-- Chain `i`'s tail `e`. -/
def lkF (m : MemW) (i e : Nat) : MemW := { m with chains := upd m.chains i ((m.chains i).1, e) }

theorem link1_eq (m : MemW) (x y : Nat) : m.link1 x y =
    lkF (lkE (lkD (lkC (lkB (lkA m x) x) (lkI (lkA m x) x)) y) (lkI (lkA m x) x)
      (lkC (lkB (lkA m x) x) (lkI (lkA m x) x)).ned) (lkI (lkA m x) x)
      (lkC (lkB (lkA m x) x) (lkI (lkA m x) x)).ned := by
  unfold MemW.link1 lkF lkE lkD lkC lkB lkA lkI
  by_cases h : ((m.ensure x).cell x).st = 0 <;> simp only [h, ↓reduceIte] <;> rfl

/-! ## What `lkA` keeps -/

theorem lkA_nch (m : MemW) (x : Nat) : (lkA m x).nch = m.nch := by
  unfold lkA; split <;> rfl
theorem lkA_ned (m : MemW) (x : Nat) : (lkA m x).ned = m.ned := by
  unfold lkA; split <;> rfl
theorem lkA_links (m : MemW) (x : Nat) : (lkA m x).links = m.links := by
  unfold lkA; split <;> rfl
theorem lkA_chains (m : MemW) (x : Nat) : (lkA m x).chains = m.chains := by
  unfold lkA; split <;> rfl
theorem lkA_edges (m : MemW) (x : Nat) : (lkA m x).edges = m.edges := by
  unfold lkA; split <;> rfl

theorem lkI_A (m : MemW) (x : Nat) : lkI (lkA m x) x = lkI m x := by
  unfold lkI; rw [lkA_links, lkA_nch]

/-! ## What `link1Ok` gives -/

section
variable {m : MemW} {x : Nat} (h : m.link1Ok x)
include h

theorem ok_nch : m.nch + 1 < 2 ^ 32 := h.1
theorem ok_ned : m.ned + 1 < 2 ^ 32 := h.2.1
theorem ok_len : m.links.2.2 < 2 ^ 37 := h.2.2.1
theorem ok_l0 : m.links.2.1 = 0 → m.links.2.2 = 0 := h.2.2.2.1
theorem ok_i : lkI m x ≤ m.nch := h.2.2.2.2.1

/-- The index below the chains after `lkC`. -/
theorem ok_iC : lkI m x < (lkC (lkB (lkA m x) x) (lkI (lkA m x) x)).nch := by
  have hi := ok_i h
  rw [lkI_A]
  unfold lkC lkB
  by_cases e : lkI m x = (lkA m x).nch
  · simp only [e, ↓reduceIte]
    omega
  · simp only [e, ↓reduceIte]
    rw [lkA_nch] at e ⊢
    omega

/-- The chain's last edge after `lkD`: none, or below the edge just pushed. -/
theorem ok_last {y : Nat} : let mC := lkC (lkB (lkA m x) x) (lkI (lkA m x) x)
    ((lkD mC y).chains (lkI m x)).2 = noEdge ∨ ((lkD mC y).chains (lkI m x)).2 < mC.ned := by
  intro mC
  have hl := h.2.2.2.2.2
  show (mC.chains (lkI m x)).2 = noEdge ∨ (mC.chains (lkI m x)).2 < mC.ned
  have hi := ok_i h
  simp only [mC]
  rw [lkI_A]
  unfold lkC lkB
  by_cases e : lkI m x = (lkA m x).nch
  · left
    simp [e, upd]
  · simp only [e, ↓reduceIte]
    rw [lkA_nch] at e
    rw [lkA_chains, lkA_ned]
    have hlt : lkI m x < m.nch := by omega
    exact hl hlt

end

theorem lkC_ned (m : MemW) (i : Nat) : (lkC m i).ned = m.ned := by unfold lkC; split <;> rfl

theorem lkA_ne {m : MemW} {x : Nat} (h : ((m.ensure x).cell x).st ≠ 0) : lkA m x = m.ensure x := by
  unfold lkA; simp only [h, ↓reduceIte]

theorem lkA_eq {m : MemW} {x : Nat} (h : ((m.ensure x).cell x).st = 0) :
    lkA m x = { m.ensure x with cell := upd (m.ensure x).cell x { (m.ensure x).cell x with st := 1 } } := by
  unfold lkA; simp only [h, ↓reduceIte]; rfl

end

end X86.Pilot.ExecScalarsLink
