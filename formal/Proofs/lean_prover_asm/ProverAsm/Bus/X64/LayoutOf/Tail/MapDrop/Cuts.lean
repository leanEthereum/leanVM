module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Kit
public import Bridge.ProverX64V3Clmul.Code.Verifier.MapBTreeMap
public meta import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.MapBTreeMap
import ProverAsm.Heavy

/-!
# The drop of the map: its cuts and their checks

The tree's shape is fixed, so the function's run is fixed too: it reads the 108 places in order and frees each leaf
after its last place, then the root. The regions: 0 the frame of 48 bytes, 1 the map, 2 the GOT slot of `free`, 3 the
root, then the leaves that are not free. Ghost 50 is the root, ghost `60 + j` leaf `j`.

- `A0`: the entry; `A1`: at the first place; `Q j`: at the call of `free` for leaf `j`; `R j`: after it; `T`: the root
  is left.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.MapDrop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.LayoutOf.Fn
open ProverX64V3Clmul.Verifier.MapBTreeMap

set_option Elab.async false

@[expose] public section

abbrev J := jumpTable code

def e0 : Cut2 := startC 48 [(.rdi, 24)] ["free"] 0 [1]

/-- The leaves from `a` on. -/
def leaves (a : Nat) : List Nat := (List.range 10).drop a

/-- The regions of the root and of the leaves from `a` on. -/
def opens (a : Nat) : List (Nat × Nat) := (50, 288) :: (leaves a).map fun j ↦ (60 + j, 192)

/-- The words of the tree that the function reads, the leaves from `a` on open. -/
def treeWs (a : Nat) : List Write := [⟨3, 0, 8, .lit 0⟩, ⟨3, 186, 2, .lit 9⟩] ++
  (leaves a).flatMap fun j ↦ [⟨3, 192 + 8 * j, 8, .ptr (4 + (j - a)) 0⟩, ⟨4 + (j - a), 0, 8, .ptr 3 0⟩,
    ⟨4 + (j - a), 184, 2, .lit j⟩, ⟨4 + (j - a), 186, 2, .lit (leafLen j)⟩]

/-- The map's words, with the root's address `v`. -/
def mapWs (v : Sym) : List Write := [⟨1, 0, 8, v⟩, ⟨1, 8, 8, .lit 1⟩, ⟨1, 16, 8, .lit 108⟩]

/-- The entry, the map's words known. -/
def e1 : Cut2 := { e0 with words := e0.words ++ mapWs (.var 50) }

/-- The nodes open. -/
def e2 : Cut2 := { e0 with
  rs := e0.rs ++ opens 0
  words := e0.words ++ mapWs (.ptr 3 0)
  born := (List.range 11).map (3 + ·)
  dirty := [(0, 0, 48)] }

/-- The tree's words known. -/
def A0 : Cut2 := { e2 with words := e2.words ++ treeWs 0 }

/-- The registers' places in the frame. -/
def saves : List Write := [⟨0, 40, 8, .var 15⟩, ⟨0, 32, 8, .var 14⟩, ⟨0, 24, 8, .var 13⟩, ⟨0, 16, 8, .var 12⟩,
  ⟨0, 8, 8, .var 1⟩]

/-- A cut after the pushes, the leaves from `a` on open. -/
def nd (i ret a : Nat) (regs : List (Reg64 × Sym)) : Cut2 where
  i := i
  rs := e0.rs ++ opens a
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 7)] ++ regs
  words := e0.words ++ saves ++ treeWs a
  labels := e0.labels
  ro := e0.ro
  born := (List.range (11 - a)).map (3 + ·)
  dirty := [(0, 0, 48)]
  ret := ret

/-- At the first place of leaf 0. -/
def A1 : Cut2 := nd 30 0 0 [(.rdi, .ptr 4 0), (.r12, .lit 0), (.r13, .lit 0), (.r14, .lit 108), (.r15, .label "free")]

/-- The places that remain after leaf `j`. -/
def left (j : Nat) : Nat := if j < 8 then 97 - 12 * j else 6

/-- What the function keeps while it frees leaf `j`. -/
def keep (j : Nat) : List (Reg64 × Sym) :=
  if j < 9 then [(.rbx, .ptr 3 0), (.r12, .lit j), (.r13, .lit 1), (.r14, .lit (left j)), (.r15, .label "free")]
  else [(.r14, .ptr 3 0), (.r15, .label "free")]

/-- The call of `free` for leaf `j`, and its return. -/
def at0 (j : Nat) : Nat := if j < 9 then 85 else 180

def Q (j : Nat) : Cut2 := nd (at0 j) (at0 j + 1) (j + 1) ((.rdi, .var (60 + j)) :: keep j)

def R (j : Nat) : Cut2 := nd (at0 j + 1) 0 (j + 1) (keep j)

/-- The root closed, before the pops. -/
def T : Cut2 := { e0 with
  i := 189
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 7), (.r14, .var 50)]
  words := e0.words ++ saves
  dirty := [(0, 0, 48)] }

/-- Where the code goes for a null node; to 34 it goes also at the start of the run. -/
def nulls : List Nat := [135, 186, 201]

/-- A condition that says that a node, region `q`, is null. -/
def nullC (n : Nat) : SBool × Bool → Bool
  | (.cmp .eq .W64 (.bin .and .W64 (.ptr q 0) (.ptr q' 0)) (.lit 0), true) => decide (q = q' ∧ 3 ≤ q ∧ q < n)
  | _ => false

/-- The ghost `c.1` of the region `c.2` that a cut closes. -/
def shut (c : Option (Nat × Nat)) : List (Nat × Sym) := c.toList.map fun p ↦ (p.1, .ptr p.2 0)

/-- The check of a leaf from `A` at the cut `B`, which closes the region `c`: or it is for a null node. -/
def cutS (A B : Cut2) (c : Option (Nat × Nat)) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => lf.conds.any (nullC A.rs.length) || (decide (i = B.i) &&
      c.toList.all (fun p ↦ decide (A.rs[p.2]?.map (·.1) = some p.1)) &&
      edgeOk2 (shut c) A B B.rs.length lf.S [(0, 0, 48)] && edgeCk 48 3 [] A B (shut c) B.rs.length [(0, 0, 48)])
  | _ => false

/-- The check of a walk from `A` to the cut `B`, which stops also at `ns`. -/
def toCut (ns : List Nat) (A B : Cut2) (c : Option (Nat × Nat)) : Bool :=
  match run code J (B.i :: ns) A.i A.S with
  | some lv => lv.all (cutS A B c)
  | none => false

/-- The check of a walk from `A` to the call of `free` on ghost `v`, which returns to `B`. -/
def toFree (A B : Cut2) (v : Nat) : Bool :=
  match run code J [] A.i A.S with
  | some [⟨_, Sy, .call l i⟩] => decide (l = "free" ∧ i = B.i ∧ A.ret = B.i ∧ Sy.reg .rdi = some (.var v)) &&
      callOk2 [] [] [] A B B.rs.length Sy [(0, 0, 48)] [] [] && callCk 48 3 [] A B [] [] [] Sy [(0, 0, 48)] []
  | _ => false

theorem ckO : (edgeOk2 [] e1 e2 3 e1.S [] && edgeCk 48 3 [] e1 e2 [] 3 []) = true := by decide +kernel

theorem ck0 : toCut nulls A0 A1 none = true := by decide +kernel

theorem ckA : toCut (34 :: nulls) A1 (Q 0) (some (60, 4)) = true := by decide +kernel

theorem ckR : ((List.range 9).all fun j ↦ toCut (34 :: nulls) (R j) (Q (j + 1)) (some (61 + j, 4))) = true := by
  decide +kernel

theorem ckQ : ((List.range 10).all fun j ↦ toFree (Q j) (R j) (60 + j)) = true := by decide +kernel

theorem ckT : toCut nulls (R 9) T (some (50, 3)) = true := by decide +kernel

/-- The check of the pops and the tail call. -/
def toTail : Bool :=
  match run code J [] T.i T.S with
  | some [⟨_, Sy, .out l⟩] => decide (l = "free" ∧ Sy.reg .rdi = some (.var 50)) && tailCk 48 3 [] T Sy [(0, 0, 48)]
  | _ => false

theorem ckE : toTail = true := by decide +kernel

theorem free0 : ((50 :: (List.range 10).map (60 + ·)).all fun j ↦ stFree (some j) e0.S) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Tail.MapDrop
