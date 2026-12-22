module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Ret

/-!
# `dying_next`'s cuts as a table

`node j` the cut, `fact j` its facts, `μ` the measure each step decreases: a block per phase, in
the order the run takes them (the lazy root's descent, the front edge, the climb, the descent to the
next leaf edge; at the end the lazy root's descent, the climb that frees the path, the result), and
within a block the steps left: a descent's height left (`desc`), a climb's node's place on the path
(`2^64` minus it).

`Next j g st`: from cut `j`, the run returns (`Done`) or reaches a cut of smaller measure.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (Node)

/-- The tree, its height and the entries consumed, of a front that is not taken. -/
def treeOf : Front → Node × Nat × Nat
  | .taken => (.mk 0 [] [], 0, 0)
  | .root n h => (n, h, 0)
  | .edge n h k => (n, h, k)

theorem treeOf_sit {fr : Front} {n : Node} {h k : Nat} (hs : Sit fr n h k) : treeOf fr = (n, h, k) := by
  rcases hs with rfl | ⟨rfl, rfl⟩ <;> rfl

/-- A node's place on the front's path. -/
def pathIdx (fr : Front) (a : BitVec 64) : Nat :=
  ((path (treeOf fr).1 (treeOf fr).2.2).map Step.addr).idxOf a

/-- The cuts after the entry. -/
def node (j : Nat) : Cut2 :=
  if j < 3 then [ed, rt, rd].getD j ed
  else if j < 11 then rx (j - 3)
  else if j < 15 then [cl, cc, ca, nr].getD (j - 11) cl
  else if j < 23 then nx (j - 15)
  else if j < 29 then [z, zl, za, zc, zf, zd].getD (j - 23) z
  else zx (j - 29)

/-- A descent's measure: `16` per step left, then the place in the loop by 8. -/
def desc (left ph : Nat) : Nat := 16 * left + ph

/-- One block of the measure. -/
def blk : Nat := 2 ^ 200

/-- **The measure.** -/
def μ (fr : Front) (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  if j = 0 then 6 * blk
  else if j = 1 then 5 * blk
  else if j = 2 then 7 * blk + desc ((g 24).toNat - (g 21).toNat) 9
  else if j < 11 then 7 * blk + desc ((g 22).toNat - (j - 3)) (8 - (j - 3))
  else if j = 11 then 4 * blk + 4 * (2 ^ 64 - (g 21).toNat)
  else if j = 12 then 4 * blk + 4 * (2 ^ 64 - (g 21).toNat) + 2
  else if j = 13 then 4 * blk + 4 * (2 ^ 64 - (g 21).toNat) + 1
  else if j = 14 then 3 * blk + desc ((g 21).toNat - (g 27).toNat) 9
  else if j < 23 then 3 * blk + desc ((g 29).toNat - (j - 15)) (8 - (j - 15))
  else if j = 23 then blk + 4 * (2 ^ 64 - pathIdx fr (g 19)) + 3
  else if j = 24 then blk + 4 * (2 ^ 64 - pathIdx fr (g 19)) + 2
  else if j = 25 then blk + 4 * (2 ^ 64 - pathIdx fr (g 25)) + 3
  else if j = 26 then blk + 4 * (2 ^ 64 - pathIdx fr (g 19)) + 1
  else if j = 27 then 0
  else if j = 28 then 2 * blk + desc ((g 24).toNat - (g 21).toNat) 9
  else 2 * blk + desc ((g 22).toNat - (j - 29)) (8 - (j - 29))

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (fr : Front)

/-- The cuts' facts. -/
def fact (j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  if j < 3 then [PEd rt σ0 m0 fr, PRt rt σ0 m0 fr, PRd rt σ0 m0 fr].getD j (PEd rt σ0 m0 fr)
  else if j < 11 then PRx rt σ0 m0 fr (j - 3)
  else if j < 15 then
    [PCl rt σ0 m0 fr, PCc rt σ0 m0 fr, PCa rt σ0 m0 fr, PNr rt σ0 m0 fr].getD (j - 11) (PCl rt σ0 m0 fr)
  else if j < 23 then PNx rt σ0 m0 fr (j - 15)
  else if j < 29 then
    [PZ rt σ0 m0 fr, PZl rt σ0 m0 fr, PZa rt σ0 m0 fr, PZc rt σ0 m0 fr, PZf rt σ0 m0 fr,
      PZd rt σ0 m0 fr].getD (j - 23) (PZ rt σ0 m0 fr)
  else PZx rt σ0 m0 fr (j - 29)

end

/-- **From cut `j`**, the run returns or reaches a cut of smaller measure. -/
def Next [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (fr : Front) (m0 : MachineData)
    (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun st' => Done rt S σ0 fr m0 st' ∨ ∃ j' g',
    At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (node j') (fact rt σ0 m0 fr j') g' st' ∧
      μ fr j' g' st'.data < μ fr j g st.data) st

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
