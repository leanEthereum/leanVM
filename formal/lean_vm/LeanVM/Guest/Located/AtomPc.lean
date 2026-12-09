/-
  LeanVM.Guest.Located.AtomPc

  A table of positions checked to be `pcAt` of its paths, by windows of its functions' top-level statements.
-/

module

public import LeanVM.Guest.Located.AtomPath
public import LeanVM.Guest.CoreMode.SliceK

/-!
# Checking positions against `pcAt`, by windows

`pcAt f p` counts the `KECCAK` atoms before `p` and finds that many `KECCAK`s into the code. A table
of positions is checked against it by **windows**: a window is a run of a function's top-level
statements, from `t` to `t'`, with the code between two cuts of its chunks (`Bridge.slice`), from
offset `o` to `o'`, and the `KECCAK` atoms `m` before it, to `m'` after it (`WinH`). A window's check
(`winHead`) reads only its statements and its code: its `KECCAK` atoms are its code's `KECCAK`s, the
offsets dealt out to its statements, arms and atoms in pre-order (`recL`) are the literal `R`. Its
entries' check (`entryChk`) reads each entry's offset off `R`.

The tables of positions and paths are read in parts of `C` entries, a run of entries by its slice
(`cutAt`, `slice_cutAt`). Their entries are tagged by window in runs (lengths and tags, in order).
`winAt w` checks window `w` and its runs' entries. The windows of each function follow each other
from its start (`chainOk`), so each starts where it says (`HdrOk`). `table_at`: each entry of a
table whose windows pass and cover it is its path's `pcAt`, a `KECCAK` atom.

The checks the kernel evaluates are written on the recursors (`*K`, equal to the structural forms).
-/

namespace LeanVM.Guest.Located

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.Bridge (PCut restL slice sliceOk slice_rest)
open LeanVM.Guest.CoreMode (dropK takeK lenK sliceK sliceOkK dropK_eq takeK_eq lenK_eq sliceK_eq sliceOkK_eq)
open LeanVM.Guest.Exec (natSeq natSeq_eq)

@[expose] public section

/-- `l[n]?` on the recursor, for the kernel. -/
noncomputable def nthK {α : Type} (l : List α) : ℕ → Option α :=
  List.rec (motive := fun _ ↦ ℕ → Option α) (fun _ ↦ none)
    (fun a _ r n ↦ Nat.casesOn (motive := fun _ ↦ Option α) n (some a) r) l

/-- `k l`, `l` evaluated to its head first. -/
noncomputable def lseq {α β : Type} (l : List α) (k : List α → β) : β :=
  List.casesOn (motive := fun _ ↦ β) l (k []) fun a as ↦ k (a :: as)

/-! ## Dealing out the code's `KECCAK` offsets -/

/-- The offsets of the code's `KECCAK` instructions, in order, counted from `i`. -/
def kposFrom : List OffsetInstruction → ℕ → List ℕ
  | [], _ => []
  | ins :: is, i => bif isKeccakI ins then i :: kposFrom is (i + 1) else kposFrom is (i + 1)

/-- The offset of a `KECCAK` atom, the next of `ks`; `0` for another statement. -/
def kAt (s : Stmt) (ks : List ℕ) : ℕ :=
  match s with
  | .atom (.keccak ..) => ks.headD 0
  | _ => 0

/-- A block's statements' `KECCAK` offsets, dealt out from `ks`. -/
def recB : List Stmt → List ℕ → List ℕ
  | [], _ => []
  | s :: ss, ks => kAt s ks :: recB ss (ks.drop (nKS s))

/-- The arms' `KECCAK` offsets, by arm and atom. -/
def recA : List (List Stmt) → List ℕ → List (List ℕ)
  | [], _ => []
  | a :: as, ks => recB a ks :: recA as (ks.drop (nKL a))

/-- A statement's `KECCAK` offsets, by arm and atom (one arm of one atom for a statement that is no `match`). -/
def recS (s : Stmt) (ks : List ℕ) : List (List ℕ) :=
  match s with
  | .match_ _ arms => recA arms ks
  | s => [[kAt s ks]]

/-- A block's `KECCAK` offsets, by statement, arm and atom, dealt out from `ks` in pre-order. -/
def recL : List Stmt → List ℕ → List (List (List ℕ))
  | [], _ => []
  | s :: ss, ks => recS s ks :: recL ss (ks.drop (nKS s))

/-- The `KECCAK` offset of the atom at `p`, read off the dealt-out offsets. -/
noncomputable def recAt (rec : List (List (List ℕ))) (p : AtomPath) : ℕ :=
  (nthK ((nthK ((nthK rec p.t).getD []) p.a).getD []) p.i).getD 0

/-- `atomAtL` on the recursor. -/
noncomputable def atomAtK (body : List Stmt) (p : AtomPath) : Option Atom :=
  match nthK body p.t with
  | some (.atom x) => bif Nat.beq p.a 0 && Nat.beq p.i 0 then some x else none
  | some (.match_ _ arms) =>
    match nthK arms p.a with
    | some arm =>
      match nthK arm p.i with
      | some (.atom x) => some x
      | _ => none
    | none => none
  | _ => none

/-- Whether the atom at `p` is a `KECCAK`. -/
noncomputable def isKeccakAt (body : List Stmt) (p : AtomPath) : Bool :=
  match atomAtK body p with
  | some (.keccak ..) => true
  | _ => false

/-! ## On the recursors -/

/-- `nKS` on the recursor. -/
noncomputable def nKSK : Stmt → ℕ :=
  Stmt.rec (motive_1 := fun _ ↦ ℕ) (motive_2 := fun _ ↦ ℕ) (motive_3 := fun _ ↦ ℕ)
    (fun a ↦ nKAtom a) (fun _ _ _ hz hn ↦ Nat.add hz hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
    (fun _ _ _ _ ↦ 0) (fun _ ↦ 0) 0 (fun _ _ hs hss ↦ Nat.add hs hss) 0 (fun _ _ ha has ↦ Nat.add ha has)

/-- `nKL` on the recursor. -/
noncomputable def nKLK : List Stmt → ℕ :=
  Stmt.rec_1 (motive_1 := fun _ ↦ ℕ) (motive_2 := fun _ ↦ ℕ) (motive_3 := fun _ ↦ ℕ)
    (fun a ↦ nKAtom a) (fun _ _ _ hz hn ↦ Nat.add hz hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
    (fun _ _ _ _ ↦ 0) (fun _ ↦ 0) 0 (fun _ _ hs hss ↦ Nat.add hs hss) 0 (fun _ _ ha has ↦ Nat.add ha has)

/-- `nKA` on the recursor. -/
noncomputable def nKAK : List (List Stmt) → ℕ :=
  Stmt.rec_2 (motive_1 := fun _ ↦ ℕ) (motive_2 := fun _ ↦ ℕ) (motive_3 := fun _ ↦ ℕ)
    (fun a ↦ nKAtom a) (fun _ _ _ hz hn ↦ Nat.add hz hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
    (fun _ _ _ _ ↦ 0) (fun _ ↦ 0) 0 (fun _ _ hs hss ↦ Nat.add hs hss) 0 (fun _ _ ha has ↦ Nat.add ha has)

/-- `kAt` on the recursors. -/
noncomputable def kAtK (s : Stmt) (ks : List ℕ) : ℕ :=
  Stmt.casesOn (motive_1 := fun _ ↦ ℕ) s
    (fun a ↦ Atom.casesOn (motive := fun _ ↦ ℕ) a (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ _ _ _ ↦ List.casesOn (motive := fun _ ↦ ℕ) ks 0 fun k _ ↦ k) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0))
    (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ ↦ 0)

/-- `recB` on the recursors. -/
noncomputable def recBK (ss : List Stmt) : List ℕ → List ℕ :=
  List.rec (motive := fun _ ↦ List ℕ → List ℕ) (fun _ ↦ [])
    (fun s _ r ks ↦ kAtK s ks :: lseq (dropK ks (nKSK s)) r) ss

/-- `recA` on the recursors. -/
noncomputable def recAK (as : List (List Stmt)) : List ℕ → List (List ℕ) :=
  List.rec (motive := fun _ ↦ List ℕ → List (List ℕ)) (fun _ ↦ [])
    (fun a _ r ks ↦ recBK a ks :: lseq (dropK ks (nKLK a)) r) as

/-- `recS` on the recursors. -/
noncomputable def recSK (s : Stmt) (ks : List ℕ) : List (List ℕ) :=
  Stmt.casesOn (motive_1 := fun _ ↦ List (List ℕ)) s (fun _ ↦ [[kAtK s ks]]) (fun _ _ _ ↦ [[0]])
    (fun _ arms ↦ recAK arms ks) (fun _ _ _ ↦ [[0]]) (fun _ _ _ ↦ [[0]]) (fun _ _ _ _ ↦ [[0]]) (fun _ ↦ [[0]])

/-- `recL` on the recursors. -/
noncomputable def recLK (ss : List Stmt) : List ℕ → List (List (List ℕ)) :=
  List.rec (motive := fun _ ↦ List ℕ → List (List (List ℕ))) (fun _ ↦ [])
    (fun s _ r ks ↦ recSK s ks :: lseq (dropK ks (nKSK s)) r) ss

/-- `kposFrom` on the recursor. -/
noncomputable def kposFromK (l : List OffsetInstruction) : ℕ → List ℕ :=
  List.rec (motive := fun _ ↦ ℕ → List ℕ) (fun _ ↦ [])
    (fun ins _ r i ↦ natSeq i fun i ↦ cond (isKeccakI ins) (i :: r (Nat.succ i)) (r (Nat.succ i))) l

/-! ## Windows -/

/-- **A function as its windows read it**: its index, body, code chunks and entry. -/
structure FnW where
  f : FnId
  body : List Stmt
  chunks : List (List OffsetInstruction)
  entry : ℕ
  deriving Inhabited

/-- **A window's start**: its first top-level statement `t`, the `KECCAK` atoms `m` before it, the cut
`c` of the code's chunks and the offset `o` its code starts at. -/
structure WinH where
  t : ℕ
  m : ℕ
  c : PCut
  o : ℕ
  deriving DecidableEq, Inhabited

/-- A function's first window's start. -/
def WinH.start : WinH := ⟨0, 0, (0, 0), 0⟩

/-- **A window of a table**: its function (an index into the table's functions), its start, its end
and its `KECCAK` offsets dealt out. -/
abbrev Win := ℕ × WinH × WinH × List (List (List ℕ))

/-- A table's path: function, statement, arm, atom. -/
abbrev Path4 := ℕ × ℕ × ℕ × ℕ

/-- **A window checked**: its cuts in order, its code `o' - o` long with `m' - m` `KECCAK`s, its
statements with as many `KECCAK` atoms, their offsets dealt out `R`. -/
noncomputable def winHead (F : FnW) (h h' : WinH) (R : List (List (List ℕ))) : Bool :=
  sliceOkK F.chunks h.c h'.c && Nat.ble h.t h'.t &&
    Nat.beq (lenK (sliceK F.chunks h.c h'.c) h.o) h'.o &&
    Nat.beq (lenK (kposFromK (sliceK F.chunks h.c h'.c) h.o) h.m) h'.m &&
    Nat.beq (Nat.add (nKLK (takeK (dropK F.body h.t) (h'.t - h.t))) h.m) h'.m &&
    recLK (takeK (dropK F.body h.t) (h'.t - h.t)) (kposFromK (sliceK F.chunks h.c h'.c) h.o) == R

/-- **An entry checked in a window**: its path a `KECCAK` atom of the window, its position the
function's entry plus the offset dealt out to it. An entry without a path is not checked. -/
noncomputable def entryChk (F : FnW) (h h' : WinH) (R : List (List (List ℕ))) (pc : ℕ) (q : Option Path4) : Bool :=
  Option.casesOn (motive := fun _ ↦ Bool) q true fun q ↦
    Nat.beq q.1 F.f && Nat.ble h.t q.2.1 && Nat.blt q.2.1 h'.t &&
      isKeccakAt F.body ⟨q.2.1, q.2.2.1, q.2.2.2⟩ && Nat.beq pc (F.entry + recAt R ⟨q.2.1 - h.t, q.2.2.1, q.2.2.2⟩)

/-- `chk` holds of the first `n` entries. -/
def chkN (chk : ℕ → Option Path4 → Bool) : ℕ → List ℕ → List (Option Path4) → Bool
  | 0, _, _ => true
  | n + 1, pc :: pcs, q :: ps => chk pc q && chkN chk n pcs ps
  | _ + 1, _, _ => false

/-- `chkN` on the recursors. -/
noncomputable def chkNK (chk : ℕ → Option Path4 → Bool) (n : ℕ) : List ℕ → List (Option Path4) → Bool :=
  Nat.rec (motive := fun _ ↦ List ℕ → List (Option Path4) → Bool) (fun _ _ ↦ true)
    (fun _ r pcs ps ↦ List.casesOn (motive := fun _ ↦ Bool) pcs false fun pc pcs ↦
      List.casesOn (motive := fun _ ↦ Bool) ps false fun q ps ↦ chk pc q && r pcs ps) n

/-- Entry `s` of a table in parts of `C` entries: its part and offset. -/
def cutAt (C s : ℕ) : PCut := (s / C, s % C)

/-- **Each part has `C` entries**, the last at most `C`. -/
noncomputable def partsOk {α : Type} (C : ℕ) : List (List α) → Bool
  | [] => true
  | [c] => Nat.ble (lenK c 0) C
  | c :: cs => Nat.beq (lenK c 0) C && partsOk C cs

/-- **`chk` holds of a run's entries**: the `n` entries of the tables in parts `Lp`, `Lq` from entry `s`, read by
their slices. -/
noncomputable def runChk (chk : ℕ → Option Path4 → Bool) (C : ℕ) (Lp : List (List ℕ)) (Lq : List (List (Option Path4)))
    (n s : ℕ) : Bool :=
  sliceOkK Lp (cutAt C s) (cutAt C (s + n)) && sliceOkK Lq (cutAt C s) (cutAt C (s + n)) &&
    Nat.beq (lenK (sliceK Lp (cutAt C s) (cutAt C (s + n))) 0) n &&
    Nat.beq (lenK (sliceK Lq (cutAt C s) (cutAt C (s + n))) 0) n &&
    chkNK chk n (sliceK Lp (cutAt C s) (cutAt C (s + n))) (sliceK Lq (cutAt C s) (cutAt C (s + n)))

/-- **`chk` holds of the entries of the runs tagged `w`**, the first from entry `s`; a run is its length and tag. -/
noncomputable def runsOk (chk : ℕ → Option Path4 → Bool) (w C : ℕ) (Lp : List (List ℕ))
    (Lq : List (List (Option Path4))) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (n, v) :: rs, s => (!Nat.beq v w || runChk chk C Lp Lq n s) && runsOk chk w C Lp Lq rs (s + n)

/-- `runsOk` on the recursor. -/
noncomputable def runsOkK (chk : ℕ → Option Path4 → Bool) (w C : ℕ) (Lp : List (List ℕ))
    (Lq : List (List (Option Path4))) (rs : List (ℕ × ℕ)) : ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true)
    (fun r _ k s ↦ Prod.casesOn (motive := fun _ ↦ Bool) r fun n v ↦
      (!Nat.beq v w || runChk chk C Lp Lq n s) && k (Nat.add s n)) rs

/-- **Window `w` and its entries checked**, the tables in parts of `C` entries. -/
noncomputable def winOk (F : FnW) (h h' : WinH) (R : List (List (List ℕ))) (w : ℕ) (runs : List (ℕ × ℕ)) (C : ℕ)
    (Lp : List (List ℕ)) (Lq : List (List (Option Path4))) : Bool :=
  winHead F h h' R && runsOkK (entryChk F h h' R) w C Lp Lq runs 0

/-- **Window `w` of a table checked**, against its function. -/
noncomputable def winAt (fs : List FnW) (ws : List Win) (runs : List (ℕ × ℕ)) (C : ℕ) (Lp : List (List ℕ))
    (Lq : List (List (Option Path4))) (w : ℕ) : Bool :=
  match ws[w]? with
  | some (k, h, h', R) => winOk (fs.getD k default) h h' R w runs C Lp Lq
  | none => true

/-- **Each function's windows follow each other** from its start: a window starts at the start or
where the window before it, of the same function, ends. -/
def chainOk : Option (ℕ × WinH) → List Win → Bool
  | _, [] => true
  | prev, (k, h, h', _) :: ws => (h == WinH.start || prev == some (k, h)) && chainOk (some (k, h')) ws

/-- The tag of the run entry `i` is in. -/
def tagAt : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | (n, v) :: rs, i => if i < n then some v else tagAt rs (i - n)

/-- The runs' entries. -/
def runsLen : List (ℕ × ℕ) → ℕ
  | [] => 0
  | r :: rs => r.1 + runsLen rs

/-- **A table's windows cover it**: they follow each other, each of a function of the table's, each
run tagged by a window, the runs as long as the table, the tables in parts of `C` entries. -/
noncomputable def coverOk (fs : List FnW) (ws : List Win) (runs : List (ℕ × ℕ)) (C : ℕ) (Lp : List (List ℕ))
    (Lq : List (List (Option Path4))) : Bool :=
  chainOk none ws && ws.all (fun W ↦ Nat.blt W.1 fs.length) && runs.all (fun r ↦ Nat.blt r.2 ws.length) &&
    Nat.blt 0 C && partsOk C Lp && partsOk C Lq && Nat.ble (lenK (flatR Lq) 0) (runsLen runs)

/-- **`F` is function `F.f`** of the program. -/
def FnLink (F : FnW) : Prop :=
  (coreOf F.f).body = F.body ∧ (fnOf F.f).chunks = F.chunks ∧ (fnOf F.f).entryPc = F.entry

/-- **A window's start is where it says**: `m` `KECCAK` atoms before statement `t`, as many
`KECCAK`s before offset `o` of the code, which the cut `c` starts at. -/
def HdrOk (F : FnW) (h : WinH) : Prop :=
  nKL (F.body.take h.t) = h.m ∧ restL F.chunks h.c = F.chunks.flatten.drop h.o ∧
    nKI (F.chunks.flatten.take h.o) = h.m ∧ h.o ≤ F.chunks.flatten.length

/-! ## The recursors' forms -/

theorem nthK_eq {α : Type} : ∀ (l : List α) (n : ℕ), nthK l n = l[n]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => nthK_eq l n

theorem lseq_eq {α β : Type} (l : List α) (k : List α → β) : lseq l k = k l := by cases l <;> rfl

theorem nKSK_eq : ∀ s : Stmt, nKSK s = nKS s :=
  Stmt.rec (motive_1 := fun s ↦ nKSK s = nKS s) (motive_2 := fun ss ↦ nKLK ss = nKL ss)
    (motive_3 := fun as ↦ nKAK as = nKA as)
    (fun a ↦ by show nKAtom a = _; rw [nKS])
    (fun _ z n hz hn ↦ by show Nat.add (nKLK z) (nKLK n) = _; rw [hz, hn, nKS]; rfl)
    (fun _ arms ha ↦ by show nKAK arms = _; rw [ha, nKS])
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl) (fun _ ↦ rfl)
    rfl
    (fun s ss hs hss ↦ by show Nat.add (nKSK s) (nKLK ss) = _; rw [hs, hss, nKL]; rfl)
    rfl
    (fun a as ha has ↦ by show Nat.add (nKLK a) (nKAK as) = _; rw [ha, has, nKA]; rfl)

theorem nKLK_eq : ∀ ss : List Stmt, nKLK ss = nKL ss
  | [] => rfl
  | s :: ss => by
    show Nat.add (nKSK s) (nKLK ss) = _
    rw [nKSK_eq, nKLK_eq ss, nKL]; rfl

theorem kAtK_eq (s : Stmt) (ks : List ℕ) : kAtK s ks = kAt s ks := by
  rcases s with a | _ | _ | _ | _ | _ | _ <;> try rfl
  cases a <;> try rfl
  cases ks <;> rfl

theorem recBK_eq : ∀ (ss : List Stmt) (ks : List ℕ), recBK ss ks = recB ss ks
  | [], _ => rfl
  | s :: ss, ks => by
    show kAtK s ks :: lseq (dropK ks (nKSK s)) (recBK ss) = _
    rw [lseq_eq, recBK_eq ss, kAtK_eq, dropK_eq, nKSK_eq, recB]

theorem recAK_eq : ∀ (as : List (List Stmt)) (ks : List ℕ), recAK as ks = recA as ks
  | [], _ => rfl
  | a :: as, ks => by
    show recBK a ks :: lseq (dropK ks (nKLK a)) (recAK as) = _
    rw [lseq_eq, recAK_eq as, recBK_eq, dropK_eq, nKLK_eq, recA]

theorem recSK_eq (s : Stmt) (ks : List ℕ) : recSK s ks = recS s ks := by
  rcases s with a | _ | _ | _ | _ | _ | _
  · show [[kAtK _ ks]] = _
    rw [kAtK_eq]; rfl
  · rfl
  · exact recAK_eq _ ks
  all_goals rfl

theorem recLK_eq : ∀ (ss : List Stmt) (ks : List ℕ), recLK ss ks = recL ss ks
  | [], _ => rfl
  | s :: ss, ks => by
    show recSK s ks :: lseq (dropK ks (nKSK s)) (recLK ss) = _
    rw [lseq_eq, recLK_eq ss, recSK_eq, dropK_eq, nKSK_eq, recL]

theorem kposFromK_eq : ∀ (l : List OffsetInstruction) (i : ℕ), kposFromK l i = kposFrom l i
  | [], _ => rfl
  | ins :: is, i => by
    show natSeq i (fun i ↦ cond (isKeccakI ins) (i :: kposFromK is (Nat.succ i)) (kposFromK is (Nat.succ i))) = _
    rw [natSeq_eq, kposFromK_eq is, kposFrom]

theorem chkNK_eq (chk : ℕ → Option Path4 → Bool) :
    ∀ (n : ℕ) (pcs : List ℕ) (ps : List (Option Path4)), chkNK chk n pcs ps = chkN chk n pcs ps
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, _ :: _, [] => rfl
  | n + 1, _ :: pcs, _ :: ps => by
    show (_ && chkNK chk n pcs ps) = _
    rw [chkNK_eq chk n pcs ps, chkN]

theorem runsOkK_eq (chk : ℕ → Option Path4 → Bool) (w C : ℕ) (Lp : List (List ℕ))
    (Lq : List (List (Option Path4))) :
    ∀ (rs : List (ℕ × ℕ)) (s : ℕ), runsOkK chk w C Lp Lq rs s = runsOk chk w C Lp Lq rs s
  | [], _ => rfl
  | (n, v) :: rs, s => by
    show ((!Nat.beq v w || runChk chk C Lp Lq n s) && runsOkK chk w C Lp Lq rs (Nat.add s n)) = _
    rw [runsOkK_eq chk w C Lp Lq rs, runsOk]
    rfl

/-! ## Soundness -/

theorem atomAtK_eq (body : List Stmt) (p : AtomPath) : atomAtK body p = atomAtL body p := by
  simp only [atomAtK, atomAtL, nthK_eq]
  rfl

theorem keccakPos_eq_getD : ∀ (code : List OffsetInstruction) (m i : ℕ),
    keccakPos code m + i = (kposFrom code i).getD m (code.length + i)
  | [], m, i => by simp [keccakPos, kposFrom]
  | ins :: is, m, i => by
    cases hk : isKeccakI ins
    · simp only [keccakPos, kposFrom, hk, Bool.cond_false, List.length_cons]
      rw [show is.length + 1 + i = is.length + (i + 1) by omega, ← keccakPos_eq_getD is m (i + 1)]
      omega
    · cases m with
      | zero => simp [keccakPos, kposFrom, hk]
      | succ m =>
        simp only [keccakPos, kposFrom, hk, Bool.cond_true, List.length_cons, List.getD_cons_succ]
        rw [show is.length + 1 + i = is.length + (i + 1) by omega, ← keccakPos_eq_getD is m (i + 1)]
        omega

theorem length_kposFrom : ∀ (code : List OffsetInstruction) (i : ℕ), (kposFrom code i).length = nKI code
  | [], _ => rfl
  | ins :: is, i => by
    rw [nKI_cons]
    cases hk : isKeccakI ins <;>
      simp only [kposFrom, hk, Bool.cond_true, Bool.cond_false, List.length_cons, length_kposFrom is (i + 1)] <;> omega

theorem nKI_append (a b : List OffsetInstruction) : nKI (a ++ b) = nKI a + nKI b := by
  simp [nKI, List.filter_append]

/-- **Past a prefix of `m` `KECCAK`s, the `m + s`-th is the rest's `s`-th.** -/
theorem keccakPos_append_left : ∀ (A B : List OffsetInstruction) (s : ℕ),
    keccakPos (A ++ B) (nKI A + s) = A.length + keccakPos B s
  | [], _, s => by simp [nKI]
  | ins :: A, B, s => by
    rw [nKI_cons, List.cons_append]
    cases hk : isKeccakI ins
    · simp only [Bool.cond_false, Nat.zero_add]
      simp only [keccakPos, hk, Bool.cond_false, List.length_cons]
      rw [keccakPos_append_left A B s]; omega
    · simp only [Bool.cond_true]
      rw [show 1 + nKI A + s = (nKI A + s) + 1 by omega]
      simp only [keccakPos, hk, Bool.cond_true, List.length_cons]
      rw [keccakPos_append_left A B s]; omega

/-- **A `KECCAK` of a prefix is found there.** -/
theorem keccakPos_append_lt : ∀ (A B : List OffsetInstruction) (s : ℕ), s < nKI A →
    keccakPos (A ++ B) s = keccakPos A s
  | [], _, _, h => by simp [nKI] at h
  | ins :: A, B, s, h => by
    rw [nKI_cons] at h
    rw [List.cons_append]
    cases hk : isKeccakI ins
    · simp only [hk, Bool.cond_false, Nat.zero_add] at h
      simp only [keccakPos, hk, Bool.cond_false]
      rw [keccakPos_append_lt A B s h]
    · simp only [hk, Bool.cond_true] at h
      cases s with
      | zero => simp [keccakPos, hk]
      | succ s =>
        simp only [keccakPos, hk, Bool.cond_true]
        rw [keccakPos_append_lt A B s (by omega)]

theorem headD_drop (ks : List ℕ) (n : ℕ) : (ks.drop n).headD 0 = ks.getD n 0 := by
  rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

theorem recB_get : ∀ (arm : List Stmt) (ks : List ℕ) (i : ℕ) (msgs : List V) (tok : V) (outs : List V) (imm : ℕ)
    (flags : KeccakFlags), arm[i]? = some (.atom (.keccak msgs tok outs imm flags)) →
    nthK (recB arm ks) i = some (ks.getD (nKL (arm.take i)) 0)
  | [], _, _, _, _, _, _, _, h => by simp at h
  | b :: arm, ks, 0, _, _, _, _, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [recB, nthK_eq, List.getElem?_cons_zero, kAt, List.take_zero, nKL, List.headD_eq_head?_getD,
      List.getD_eq_getElem?_getD, List.head?_eq_getElem?]
  | b :: arm, ks, i + 1, msgs, tok, outs, imm, flags, h => by
    simp only [List.getElem?_cons_succ] at h
    show nthK (recB arm (ks.drop (nKS b))) i = _
    rw [recB_get arm _ i msgs tok outs imm flags h, List.take_succ_cons, nKL, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem recA_get : ∀ (arms : List (List Stmt)) (ks : List ℕ) (a : ℕ) (arm : List Stmt), arms[a]? = some arm →
    nthK (recA arms ks) a = some (recB arm (ks.drop (nKA (arms.take a))))
  | [], _, _, _, h => by simp at h
  | b :: arms, ks, 0, arm, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [recA, nKA, nthK_eq]
  | b :: arms, ks, a + 1, arm, h => by
    simp only [List.getElem?_cons_succ] at h
    show nthK (recA arms (ks.drop (nKL b))) a = _
    rw [recA_get arms _ a arm h, List.take_succ_cons, nKA, List.drop_drop]

theorem recL_get : ∀ (body : List Stmt) (ks : List ℕ) (t : ℕ) (s : Stmt), body[t]? = some s →
    nthK (recL body ks) t = some (recS s (ks.drop (nKL (body.take t))))
  | [], _, _, _, h => by simp at h
  | b :: body, ks, 0, s, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [recL, nKL, nthK_eq]
  | b :: body, ks, t + 1, s, h => by
    simp only [List.getElem?_cons_succ] at h
    show nthK (recL body (ks.drop (nKS b))) t = _
    rw [recL_get body _ t s h, List.take_succ_cons, nKL, List.drop_drop]

theorem nKL_take_lt : ∀ (ss : List Stmt) (i : ℕ) (x : Atom), ss[i]? = some (.atom x) → nKAtom x = 1 →
    nKL (ss.take i) < nKL ss
  | [], _, _, h, _ => by simp at h
  | s :: ss, 0, x, h, hx => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.take_zero, nKL, nKS, hx]
    omega
  | s :: ss, i + 1, x, h, hx => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, nKL]
    have := nKL_take_lt ss i x h hx
    omega

theorem nKL_take_le_of : ∀ (ss : List Stmt) (t : ℕ) (s : Stmt), ss[t]? = some s →
    nKL (ss.take t) + nKS s ≤ nKL ss
  | [], _, _, h => by simp at h
  | b :: ss, 0, s, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [nKL]
  | b :: ss, t + 1, s, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, nKL]
    have := nKL_take_le_of ss t s h
    omega

theorem nKA_take_le_of : ∀ (arms : List (List Stmt)) (a : ℕ) (arm : List Stmt), arms[a]? = some arm →
    nKA (arms.take a) + nKL arm ≤ nKA arms
  | [], _, _, h => by simp at h
  | b :: arms, 0, arm, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [nKA]
  | b :: arms, a + 1, arm, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, nKA]
    have := nKA_take_le_of arms a arm h
    omega

theorem isKeccakAt_some {body : List Stmt} {p : AtomPath} (h : isKeccakAt body p = true) :
    ∃ msgs tok outs imm flags, atomAtL body p = some (.keccak msgs tok outs imm flags) := by
  unfold isKeccakAt at h
  rw [atomAtK_eq] at h
  split at h
  · rename_i msgs tok outs imm flags hx
    exact ⟨msgs, tok, outs, imm, flags, hx⟩
  · cases h

/-- **The dealt-out offset of a `KECCAK` atom is the code's `keccakSerial`-th**, below the code's count. -/
theorem recAt_eq {body : List Stmt} {ks : List ℕ} (hl : nKL body ≤ ks.length) {p : AtomPath}
    {msgs : List V} {tok : V} {outs : List V} {imm : ℕ} {flags : KeccakFlags}
    (hx : atomAtL body p = some (.keccak msgs tok outs imm flags)) :
    recAt (recL body ks) p = ks.getD (keccakSerial body p) 0 ∧ keccakSerial body p < ks.length := by
  unfold atomAtL at hx
  unfold recAt keccakSerial
  rcases hb : body[p.t]? with _ | s
  · rw [hb] at hx; cases hx
  rw [hb] at hx
  have hle := nKL_take_le_of body p.t s hb
  rw [recL_get body ks p.t s hb]
  cases s with
  | atom x =>
    dsimp only at hx ⊢
    cases hc : (Nat.beq p.a 0 && Nat.beq p.i 0) <;> rw [hc] at hx <;>
      simp only [Bool.cond_true, Bool.cond_false] at hx
    · cases hx
    obtain rfl := Option.some.inj hx
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨ha, hi⟩ := hc
    simp only [nKS, nKAtom] at hle
    simp only [recS, kAt, ha, hi, nthK_eq, List.getElem?_cons_zero, Option.getD_some, headD_drop, Nat.add_zero]
    exact ⟨trivial, by omega⟩
  | match_ y arms =>
    dsimp only at hx ⊢
    rcases ha : arms[p.a]? with _ | arm
    · rw [ha] at hx; cases hx
    rw [ha] at hx
    dsimp only at hx
    rcases hi : arm[p.i]? with _ | z
    · rw [hi] at hx; cases hx
    rw [hi] at hx
    cases z with
    | atom x =>
      dsimp only at hx
      obtain rfl := Option.some.inj hx
      have h2 := nKA_take_le_of arms p.a arm ha
      have h3 := nKL_take_lt arm p.i _ hi rfl
      simp only [nKS] at hle
      have hgetD : arms.getD p.a [] = arm := by rw [List.getD_eq_getElem?_getD, ha]; rfl
      simp only [recS, hgetD]
      rw [Option.getD_some, recA_get arms _ p.a arm ha, Option.getD_some, recB_get arm _ p.i _ _ _ _ _ hi,
        Option.getD_some, List.drop_drop, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_drop]
      refine ⟨?_, ?_⟩
      · congr 2
        exact Nat.add_assoc _ _ _
      · show nKL (body.take p.t) + (nKA (arms.take p.a) + nKL (arm.take p.i)) < ks.length
        omega
    | _ => cases hx
  | _ => cases hx

/-- An atom's lookup depends only on its statement. -/
theorem atomAtL_congr {body body' : List Stmt} {p p' : AtomPath} (h : body[p.t]? = body'[p'.t]?) (ha : p.a = p'.a)
    (hi : p.i = p'.i) : atomAtL body p = atomAtL body' p' := by
  unfold atomAtL
  rw [h, ha, hi]

/-! ### Runs -/

theorem chkN_at {chk : ℕ → Option Path4 → Bool} :
    ∀ {n : ℕ} {pcs : List ℕ} {ps : List (Option Path4)}, chkN chk n pcs ps = true →
      ∀ {i : ℕ}, i < n → chk (pcs.getD i 0) (ps.getD i none) = true
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _, h, _, _ => by simp [chkN] at h
  | _ + 1, _ :: _, [], h, _, _ => by simp [chkN] at h
  | n + 1, pc :: pcs, q :: ps, h, i, hi => by
    simp only [chkN, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      simp only [List.getD_cons_succ]
      exact chkN_at h.2 (by omega)

/-- **A cut of parts of `C` entries is the table from its entry.** -/
theorem restL_cutAt {α : Type} {C : ℕ} (hC : 0 < C) :
    ∀ (L : List (List α)) (s : ℕ), partsOk C L = true → restL L (cutAt C s) = L.flatten.drop s
  | [], s, _ => by simp [restL]
  | c :: L, s, hp => by
    by_cases hs : s < C
    · simp [restL, cutAt, Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs]
    have hdiv : s / C = (s - C) / C + 1 := Nat.div_eq_sub_div hC (by omega)
    have hmod : s % C = (s - C) % C := Nat.mod_eq_sub_mod (by omega)
    cases L with
    | nil =>
      have hc : c.length ≤ C := by simpa [partsOk, lenK_eq] using hp
      simp [restL, cutAt, hdiv, List.drop_eq_nil_of_le (show c.length ≤ s by omega)]
    | cons d L =>
      simp only [partsOk, Bool.and_eq_true, Nat.beq_eq, lenK_eq, Nat.add_zero] at hp
      have ih := restL_cutAt hC (d :: L) (s - C) hp.2
      simp only [restL, cutAt] at ih ⊢
      have e : (c :: d :: L).flatten.drop s = (d :: L).flatten.drop (s - C) := by
        rw [List.flatten_cons, List.drop_append, List.drop_eq_nil_of_le (show c.length ≤ s by omega),
          List.nil_append, hp.1]
      rw [hdiv, hmod, List.drop_succ_cons, ih, e]

/-- **A slice from a cut, `n` long, is the table's `n` entries from there.** -/
theorem slice_cutAt {α : Type} {C : ℕ} (hC : 0 < C) {L : List (List α)} (hp : partsOk C L = true) {s : ℕ} {b : PCut}
    {n : ℕ} (hs : sliceOk L (cutAt C s) b = true) (hn : (slice L (cutAt C s) b).length = n) :
    slice L (cutAt C s) b = (L.flatten.drop s).take n := by
  rw [← restL_cutAt hC L s hp, ← slice_rest hs, ← hn, List.take_left]

theorem runChk_at {chk : ℕ → Option Path4 → Bool} {C : ℕ} (hC : 0 < C) {Lp : List (List ℕ)}
    {Lq : List (List (Option Path4))} (hp : partsOk C Lp = true) (hq : partsOk C Lq = true) {n s : ℕ}
    (h : runChk chk C Lp Lq n s = true) {i : ℕ} (hi : i < n) :
    chk (Lp.flatten.getD (s + i) 0) (Lq.flatten.getD (s + i) none) = true := by
  simp only [runChk, Bool.and_eq_true, Nat.beq_eq, sliceOkK_eq, sliceK_eq, lenK_eq, Nat.add_zero, chkNK_eq] at h
  obtain ⟨⟨⟨⟨hsp, hsq⟩, hlp⟩, hlq⟩, hc⟩ := h
  rw [slice_cutAt hC hp hsp hlp, slice_cutAt hC hq hsq hlq] at hc
  have := chkN_at hc hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop] at this ⊢
  exact this

theorem runsOk_at {chk : ℕ → Option Path4 → Bool} {w C : ℕ} (hC : 0 < C) {Lp : List (List ℕ)}
    {Lq : List (List (Option Path4))} (hp : partsOk C Lp = true) (hq : partsOk C Lq = true) :
    ∀ {rs : List (ℕ × ℕ)} {s : ℕ}, runsOk chk w C Lp Lq rs s = true →
      ∀ {i : ℕ}, tagAt rs i = some w → chk (Lp.flatten.getD (s + i) 0) (Lq.flatten.getD (s + i) none) = true
  | [], _, _, _, h => by simp [tagAt] at h
  | (n, v) :: rs, s, h, i, ht => by
    simp only [runsOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    simp only [tagAt] at ht
    split at ht
    · rename_i hi
      obtain rfl := Option.some.inj ht
      rcases h.1 with hne | hc
      · rw [Nat.beq_refl] at hne; cases hne
      · exact runChk_at hC hp hq hc hi
    · rename_i hi
      have := runsOk_at hC hp hq h.2 ht
      rwa [show s + n + (i - n) = s + i by omega] at this

theorem tagAt_some : ∀ {rs : List (ℕ × ℕ)} {i : ℕ}, i < runsLen rs → ∃ v, tagAt rs i = some v ∧ ∃ n, (n, v) ∈ rs
  | [], _, h => by simp [runsLen] at h
  | (n, v) :: rs, i, h => by
    simp only [tagAt]
    split
    · exact ⟨v, rfl, n, List.mem_cons_self⟩
    · rename_i hi
      simp only [runsLen] at h
      obtain ⟨v', hv, n', hm⟩ := tagAt_some (rs := rs) (i := i - n) (by omega)
      exact ⟨v', hv, n', List.mem_cons_of_mem _ hm⟩

theorem partsOk_of_cover {fs : List FnW} {ws : List Win} {runs : List (ℕ × ℕ)} {C : ℕ} {Lp : List (List ℕ)}
    {Lq : List (List (Option Path4))} (h : coverOk fs ws runs C Lp Lq = true) :
    partsOk C Lp = true ∧ partsOk C Lq = true := by
  simp only [coverOk, Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.1.2⟩

/-! ### A window -/

theorem hdrOk_start (F : FnW) : HdrOk F WinH.start := by
  simp [HdrOk, WinH.start, restL, nKL, nKI]

/-- The structural form of a passing window's check. -/
theorem winHead_spec {F : FnW} {h h' : WinH} {R : List (List (List ℕ))} (hw : winHead F h h' R = true) :
    sliceOk F.chunks h.c h'.c = true ∧ h.t ≤ h'.t ∧ (slice F.chunks h.c h'.c).length + h.o = h'.o ∧
      nKI (slice F.chunks h.c h'.c) + h.m = h'.m ∧ nKL ((F.body.drop h.t).take (h'.t - h.t)) + h.m = h'.m ∧
      recL ((F.body.drop h.t).take (h'.t - h.t)) (kposFrom (slice F.chunks h.c h'.c) h.o) = R := by
  simp only [winHead, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, beq_iff_eq, sliceOkK_eq, sliceK_eq, lenK_eq,
    kposFromK_eq, takeK_eq, dropK_eq, nKLK_eq, recLK_eq, length_kposFrom] at hw
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hw
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **A passing window ends where it says**, from a start where it says. -/
theorem hdrOk_next {F : FnW} {h h' : WinH} {R : List (List (List ℕ))} (hw : winHead F h h' R = true)
    (hh : HdrOk F h) : HdrOk F h' := by
  obtain ⟨hs, htt, hlen, hnk, hnl, -⟩ := winHead_spec hw
  obtain ⟨hm, hr, hk, ho⟩ := hh
  have hsr := slice_rest hs
  rw [hr] at hsr
  have hL := congrArg List.length hsr
  rw [List.length_append, List.length_drop] at hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show h'.t = h.t + (h'.t - h.t) by omega, List.take_add, nKL_append, hm]
    omega
  · have e := congrArg (List.drop (slice F.chunks h.c h'.c).length) hsr
    rw [List.drop_left, List.drop_drop] at e
    rw [e]
    congr 1
    omega
  · rw [← hlen, Nat.add_comm, List.take_add, ← hsr, List.take_left, nKI_append, hk]
    omega
  · omega

/-- **An entry of a passing window is its path's `pcAt`.** -/
theorem entry_pcAt {F : FnW} {h h' : WinH} {R : List (List (List ℕ))} (hw : winHead F h h' R = true)
    (hh : HdrOk F h) (hl : FnLink F) {pc f t a j : ℕ} (he : entryChk F h h' R pc (some (f, t, a, j)) = true) :
    f = F.f ∧ (∃ msgs tok outs imm flags, atomAt f ⟨t, a, j⟩ = some (.keccak msgs tok outs imm flags)) ∧
      pc = pcAt f ⟨t, a, j⟩ := by
  obtain ⟨hs, htt, hlen, hnk, hnl, hR⟩ := winHead_spec hw
  obtain ⟨hm, hr, hk, ho⟩ := hh
  obtain ⟨hcore, hchunks, hentry⟩ := hl
  simp only [entryChk, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at he
  obtain ⟨⟨⟨⟨hf, ht0⟩, ht1⟩, hkk⟩, hpc⟩ := he
  subst hf
  obtain ⟨msgs, tok, outs, imm, flags, hx⟩ := isKeccakAt_some hkk
  refine ⟨rfl, ⟨msgs, tok, outs, imm, flags, by rw [atomAt, hcore]; exact hx⟩, ?_⟩
  generalize hss : (F.body.drop h.t).take (h'.t - h.t) = ss at hnl hR
  generalize hsl : slice F.chunks h.c h'.c = sl at hlen hnk hR
  have hsr := slice_rest hs
  rw [hr, hsl] at hsr
  have hget : F.body[t]? = ss[t - h.t]? := by
    rw [← hss, List.getElem?_take_of_lt (by omega), List.getElem?_drop, show h.t + (t - h.t) = t by omega]
  have hx' : atomAtL ss ⟨t - h.t, a, j⟩ = some (.keccak msgs tok outs imm flags) := by
    rw [← atomAtL_congr (p := ⟨t, a, j⟩) (p' := ⟨t - h.t, a, j⟩) hget rfl rfl]; exact hx
  have hks : (kposFrom sl h.o).length = nKI sl := length_kposFrom _ _
  obtain ⟨hra, hlt⟩ := recAt_eq (ks := kposFrom sl h.o) (by omega) hx'
  rw [hR] at hra
  generalize hs' : keccakSerial ss ⟨t - h.t, a, j⟩ = s at hra hlt
  -- the serial in the body: the window's start count plus the serial in the window
  have htake : F.body.take t = F.body.take h.t ++ ss.take (t - h.t) := by
    rw [← hss, List.take_take, Nat.min_eq_left (show t - h.t ≤ h'.t - h.t by omega), ← List.take_add,
      Nat.add_sub_cancel' ht0]
  have hser : keccakSerial F.body ⟨t, a, j⟩ = h.m + s := by
    rw [← hs']
    unfold keccakSerial
    dsimp only
    rw [hget, htake, nKL_append, hm, Nat.add_assoc]
  -- the code from the window's start
  have hpos : keccakPos F.chunks.flatten (h.m + s) = h.o + keccakPos sl s := by
    rw [← List.take_append_drop h.o F.chunks.flatten, ← hk]
    rw [keccakPos_append_left, List.length_take, Nat.min_eq_left ho, ← hsr,
      keccakPos_append_lt _ _ _ (by omega)]
  have hget2 := keccakPos_eq_getD sl s h.o
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hget2 hra
  rw [hpc, hra, pcAt, hcore, CompiledFunction.code, hchunks, hentry, hser, hpos]
  omega

/-! ### A table -/

theorem winAt_spec {fs : List FnW} {ws : List Win} {runs : List (ℕ × ℕ)} {C : ℕ} {Lp : List (List ℕ)}
    {Lq : List (List (Option Path4))} {w : ℕ} {W : Win} (hW : ws[w]? = some W)
    (h : winAt fs ws runs C Lp Lq w = true) :
    winHead (fs.getD W.1 default) W.2.1 W.2.2.1 W.2.2.2 = true ∧
      runsOk (entryChk (fs.getD W.1 default) W.2.1 W.2.2.1 W.2.2.2) w C Lp Lq runs 0 = true := by
  obtain ⟨k, h0, h1, R⟩ := W
  simp only [winAt, hW, winOk, Bool.and_eq_true, runsOkK_eq] at h
  exact h

/-- **Each window of a covering table starts where it says.** -/
theorem chain_hdr {fs : List FnW} {ws : List Win} (hw : ∀ W : Win, W ∈ ws → winHead (fs.getD W.1 default) W.2.1 W.2.2.1 W.2.2.2 = true) :
    ∀ (prev : Option (ℕ × WinH)), chainOk prev ws = true →
      (∀ k h, prev = some (k, h) → HdrOk (fs.getD k default) h) →
      ∀ W ∈ ws, HdrOk (fs.getD W.1 default) W.2.1 := by
  induction ws with
  | nil => intro _ _ _ W hW; cases hW
  | cons W0 ws ih =>
    obtain ⟨k, h0, h1, R⟩ := W0
    intro prev hc hp W hW
    simp only [chainOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    have h0ok : HdrOk (fs.getD k default) h0 := by
      rcases hc.1 with e | e
      · rw [e]; exact hdrOk_start _
      · exact hp k h0 e
    rcases List.mem_cons.mp hW with rfl | hW
    · exact h0ok
    · refine ih (fun W hW ↦ hw W (List.mem_cons_of_mem _ hW)) _ hc.2 ?_ W hW
      intro k' h' e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact hdrOk_next (hw _ List.mem_cons_self) h0ok

/-- **Each entry of a table whose windows pass and cover it is its path's `pcAt`**, a `KECCAK` atom of one
of the table's functions; the tables of positions and paths in parts `Lp`, `Lq`. -/
theorem table_at {fs : List FnW} {ws : List Win} {runs : List (ℕ × ℕ)} {C : ℕ} {Lp : List (List ℕ)}
    {Lq : List (List (Option Path4))} (hw : ∀ w < ws.length, winAt fs ws runs C Lp Lq w = true)
    (hc : coverOk fs ws runs C Lp Lq = true) (hfs : ∀ F ∈ fs, FnLink F) {i f t a j : ℕ}
    (hi : Lq.flatten[i]? = some (some (f, t, a, j))) :
    (∃ F ∈ fs, F.f = f) ∧ (∃ msgs tok outs imm flags, atomAt f ⟨t, a, j⟩ = some (.keccak msgs tok outs imm flags)) ∧
      Lp.flatten.getD i 0 = pcAt f ⟨t, a, j⟩ := by
  simp only [coverOk, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Nat.ble_eq, lenK_eq, flatR_eq,
    Nat.add_zero] at hc
  obtain ⟨⟨⟨⟨⟨⟨hch, hwf⟩, hrw⟩, hC⟩, hp⟩, hq⟩, hlen⟩ := hc
  have hil : i < Lq.flatten.length := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨v, hv, n, hn⟩ := tagAt_some (rs := runs) (i := i) (by omega)
  have hvl : v < ws.length := hrw _ hn
  obtain ⟨W, hW⟩ : ∃ W, ws[v]? = some W := ⟨ws[v], List.getElem?_eq_getElem hvl⟩
  obtain ⟨hhead, hruns⟩ := winAt_spec hW (hw v hvl)
  have hmem : W ∈ ws := List.mem_of_getElem? hW
  have hall : ∀ W : Win, W ∈ ws → winHead (fs.getD W.1 default) W.2.1 W.2.2.1 W.2.2.2 = true := by
    intro W' hW'
    obtain ⟨w', hw', e⟩ := List.getElem_of_mem hW'
    exact (winAt_spec (by rw [List.getElem?_eq_getElem hw', e]) (hw w' hw')).1
  have hh := chain_hdr hall none hch (by simp) W hmem
  have he := runsOk_at hC hp hq hruns hv
  rw [Nat.zero_add, List.getD_eq_getElem?_getD (l := Lq.flatten), hi, Option.getD_some] at he
  have hF : fs.getD W.1 default ∈ fs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hwf W hmem), Option.getD_some]
    exact List.getElem_mem _
  obtain ⟨hf, hat, hpc⟩ := entry_pcAt hhead hh (hfs _ hF) he
  exact ⟨⟨_, hF, hf.symm⟩, hat, hpc⟩

end

end LeanVM.Guest.Located
