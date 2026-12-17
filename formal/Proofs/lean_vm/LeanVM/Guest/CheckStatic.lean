/-
  LeanVM.Guest.CheckStatic

  A window's static checks: the parts of `checkWin` that do not run its code.
-/

module

public import LeanVM.Guest.Check
public import LeanVM.Guest.B2C.KernelList
import Mathlib.Util.CompileInductive

/-!
# The windows' static checks

What the completeness and frame proofs read off a function's windows' checks is static: each
window's cells consecutive (`Cert.contOk`), its insertions (`Cert.insOk`), and at the first window
the parameters at cells `2, 3, …` (`runAt`). `StaticOk` is that part of every window's `checkWin`,
decided on its own (`staticFast`) without running the windows' code; `CheckStaticSound` proves
`staticFast` sound (`staticOk_of_fast`).
-/

namespace LeanVM.Guest.Check

open LeanVM.Core LeanVM.Guest.Exec

@[expose] public section

/-- Window `i`'s static checks: its cells follow the window before's, its insertions, and at the
first window the parameters at the cells from `2`. -/
noncomputable def winStatic (cf : Core.Fn) (C : Cert) (i : ℕ) : Bool :=
  C.contOk i && C.insOk (listElementOrDefault C.ins i []) &&
    (bif i == 0 then (C.locAt i).seq fun loc ↦ runAt loc 2 cf.params else true)

/-- Every window of a function passes its static checks. -/
def StaticOk (cf : Core.Fn) (C : Cert) : Prop := ∀ i ≤ C.cuts.length, winStatic cf C i = true

/-! ## The static checks in one pass

Window by window, `winStatic` reads `los`, `cells` and `ins` by index, each insertion's window by
index, and builds window `0`'s cells' trie for its parameters. `staticFast` walks `los` and `cells` in
step once (`contL`); when some window takes insertions, it stores each window's start and cells by its
index (`winT`), where an insertion reads its window, each window's insertions in order reading on from the cell the
one before read (`insL`, a cursor: the certificates list them by window and value); and it reads the parameters'
cells off window `0`'s list (`parW`). -/

/-- A list's length, by its recursor. -/
def lenS {α : Type} (l : List α) : ℕ := List.rec (motive := fun _ ↦ ℕ) 0 (fun _ _ r ↦ Nat.succ r) l

/-- The windows' starts `los` from `e` on: each the one before plus its window's cells (`[]` past
`cells`' end), walked in step. -/
def contL (los : List ℕ) : List (List ℕ) → ℕ → Bool :=
  List.rec (motive := fun _ ↦ List (List ℕ) → ℕ → Bool) (fun _ _ ↦ true)
    (fun lo _ r cells e ↦ Nat.beq lo e &&
      List.rec (motive := fun _ ↦ Bool) (r [] lo)
        (fun cs cells' _ ↦ natSeq (Nat.add lo (lenS cs)) fun e' ↦ r cells' e') cells) los

/-- Each window's start and cells (`[]` past `cells`' end) stored by its index from `i` into `t`. -/
noncomputable def winT (los : List ℕ) : List (List ℕ) → ℕ → Trie (ℕ × List ℕ) → Trie (ℕ × List ℕ) :=
  List.rec (motive := fun _ ↦ List (List ℕ) → ℕ → Trie (ℕ × List ℕ) → Trie (ℕ × List ℕ)) (fun _ _ t ↦ t)
    (fun lo _ r cells i t ↦ natSeq (Nat.succ i) fun i' ↦
      List.rec (motive := fun _ ↦ Trie (ℕ × List ℕ)) ((setF (lo, []) indexDepth t i).seq fun t ↦ r [] i' t)
        (fun cs cells' _ ↦ (setF (lo, cs) indexDepth t i).seq fun t ↦ r cells' i' t) cells) los

/-- Entry `n` of a list, by the recursors. -/
def nthO (l : List ℕ) : ℕ → Option ℕ :=
  List.rec (motive := fun _ ↦ ℕ → Option ℕ) (fun _ ↦ none)
    (fun a _ r n ↦ bif Nat.beq n 0 then some a else natSeq (Nat.sub n 1) r) l

/-- Insertion `p` against the windows' trie `W` of a function of `n` cuts (`insOk`'s test). -/
noncomputable def insW (W : Trie (ℕ × List ℕ)) (n : ℕ) (p : ℕ × ℕ × ℕ) : Bool :=
  Nat.ble p.2.2 n && Option.rec (motive := fun _ ↦ Bool) false
    (fun e ↦ Nat.ble e.1 p.1 && Option.rec (motive := fun _ ↦ Bool) false (fun c ↦ Nat.beq c p.2.1)
      (nthO e.2 (Nat.sub p.1 e.1))) (getF W p.2.2)

/-- `l.drop n`, read as `nthO` reads `l[n]?`. -/
def dropO (l : List ℕ) : ℕ → List ℕ :=
  List.rec (motive := fun _ ↦ ℕ → List ℕ) (fun _ ↦ [])
    (fun a t r n ↦ bif Nat.beq n 0 then a :: t else natSeq (Nat.sub n 1) r) l

/-- A cursor in window `w`'s cells, from `lo`: the offset `k` reached and the cells `cs` from it. -/
abbrev Cur := ℕ × ℕ × ℕ × List ℕ

/-- The cursor at offset `k` of window `w` from `lo`, its cells `cs` from there, if the first is `c`. -/
def atCell (c w lo k : ℕ) (cs : List ℕ) : Option Cur :=
  List.rec (motive := fun _ ↦ Option Cur) none (fun c' _ _ ↦ bif Nat.beq c' c then some (w, lo, k, cs) else none) cs

/-- **Insertion `p` from the cursor `q`**: `insW`'s test, the cell read on from the cursor when `p` is in its window
at or past its offset, else from the start of `p`'s window; the cursor at `p`'s cell. -/
noncomputable def insCur (W : Trie (ℕ × List ℕ)) (n : ℕ) (p : ℕ × ℕ × ℕ) (q : Cur) : Option Cur :=
  bif Nat.ble p.2.2 n then
    (bif Nat.beq p.2.2 q.1 && Nat.ble (Nat.add q.2.1 q.2.2.1) p.1 then
      atCell p.2.1 q.1 q.2.1 (Nat.sub p.1 q.2.1) (dropO q.2.2.2 (Nat.sub (Nat.sub p.1 q.2.1) q.2.2.1))
    else Option.rec (motive := fun _ ↦ Option Cur) none
      (fun e ↦ bif Nat.ble e.1 p.1 then atCell p.2.1 p.2.2 e.1 (Nat.sub p.1 e.1) (dropO e.2 (Nat.sub p.1 e.1))
        else none) (getF W p.2.2))
  else none

/-- A window's insertions in order, each from the cursor the one before leaves. -/
noncomputable def insL (W : Trie (ℕ × List ℕ)) (n : ℕ) (ps : List (ℕ × ℕ × ℕ)) (q : Cur) : Bool :=
  List.rec (motive := fun _ ↦ Cur → Bool) (fun _ ↦ true)
    (fun p _ r q ↦ Option.rec (motive := fun _ ↦ Bool) false r (insCur W n p q)) ps q

/-- Every window's insertions against its cells, when there are any. -/
noncomputable def insAll (C : Cert) (n : ℕ) : Bool :=
  bif ListK.allK C.ins (fun ps ↦ ps.isEmpty) then true
  else (winT C.los C.cells 0 .nil).seq fun W ↦
    ListK.allK C.ins (fun ps ↦ insL W n ps (Nat.succ n, 0, 0, []))

/-- The values `vs` at cells `base, base + 1, …` in window `0`'s own cells `cs` from value `lo`, none
of them among its insertions `ps` (`runAt` on `Cert.locAt 0`, without building its trie). -/
noncomputable def parW (cs : List ℕ) (lo : ℕ) (ps : List (ℕ × ℕ × ℕ)) : List Core.V → ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true)
    (fun v _ r base ↦ ListK.allK ps (fun p ↦ !Nat.beq p.1 v.idx) && Nat.ble lo v.idx &&
      cs[v.idx - lo]? == some base && r (Nat.succ base))

/-- Window `0`'s cells and insertions fit the tries' keys, and the parameters are at cells `2, 3, …`. -/
noncomputable def paramsFast (cf : Core.Fn) (C : Cert) : Bool :=
  Nat.blt (Nat.add (listElementOrDefault C.los 0 0) (lenS (listElementOrDefault C.cells 0 []))) (2 ^ indexDepth) &&
    ListK.allK (listElementOrDefault C.ins 0 [])
      (fun p ↦ Nat.blt (Nat.succ p.1) (2 ^ indexDepth)) &&
    parW (listElementOrDefault C.cells 0 []) (listElementOrDefault C.los 0 0) (listElementOrDefault C.ins 0 []) cf.params 2

/-- **Every window's static checks in one pass**: a start and cells for each window, the starts
consecutive, every insertion of every window against its window's cells, the parameters at window `0`. -/
noncomputable def staticFast (cf : Core.Fn) (C : Cert) : Bool :=
  natSeq (lenS C.cuts) fun n ↦
  Nat.ble (Nat.succ n) (lenS C.los) && contL C.los C.cells 0 &&
    insAll C n && paramsFast cf C

end

end LeanVM.Guest.Check
