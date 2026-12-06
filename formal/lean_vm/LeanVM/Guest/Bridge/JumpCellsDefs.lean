/-
  LeanVM.Guest.Bridge.JumpCellsDefs

  What the deployed guest's jump cells rest on beyond the honest frames: the shape of the alignment contexts, and a check of each function's data, decided by the kernel.
-/

module

public import LeanVM.Guest.Bridge.AlignDefs
public import LeanVM.Guest.Memory.Static
public import LeanVM.Guest.Renumber
public import LeanVM.Guest.B2C.KernelList

/-!
# The jump cells' data

`stmtsOf body`, `condsOf body`: every statement of a body, and every condition of its branches and conditional calls, nested ones included; the checks walk a body by its recursor (`blockB`, `noRetB`), which the kernel runs fast on `main_loop2`'s. `jcDataD p n C extra fn code main`, the facts of a function's data the jump cells need (`Bridge/JumpCells.lean`), decided by the kernel for every function on its own data (`Bridge/JumpCells/`, by `scripts/bridge-cert/align.py`):

- its fixed cells (`Plumb.stat`) and table jump targets (`armsOf`) in `[2, n)`, its constants below `2^64`;
- its call sites' callee frame cells and dispatch targets in `[2, n)`, no two sites of one argument and return list;
- its hint-only cells' values without a certificate cell; each branch's and conditional call's condition at a certificate cell in `[2, n)`, its number below `2^30`, each `match` selector a numbered value;
- a loop helper's body `pre ++ [callIf c f args, ret []]`, `pre` without `ret`, no site of the final call's arguments; `main` no loop helper;
- each jump's frame cell, if a next frame `fp·g^S`, `S ≠ 0`, only in a loop helper with `S = n`;
- each cell past the frame holding the next frame's address (`Plumb.nxt`) a loop helper's, not `main`'s, at `n` plus one of its self frame pointer cells (`nxtChk`).
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.B2C

@[expose] public section

mutual
/-- Every statement of a block, nested ones included. -/
def stmtsOf : List Stmt → List Stmt
  | [] => []
  | s :: ss => s :: (stmtsSub s ++ stmtsOf ss)

/-- The statements nested in a statement. -/
def stmtsSub : Stmt → List Stmt
  | .ite _ z n => stmtsOf z ++ stmtsOf n
  | .match_ _ arms => stmtsArms arms
  | _ => []

/-- The statements of arms. -/
def stmtsArms : List (List Stmt) → List Stmt
  | [] => []
  | a :: as => stmtsOf a ++ stmtsArms as
end

mutual
/-- The conditions of a block's branches and conditional calls, nested ones included. -/
def condsOf : List Stmt → List V
  | [] => []
  | s :: ss => condsSub s ++ condsOf ss

/-- A statement's conditions. -/
def condsSub : Stmt → List V
  | .ite c z n => c :: (condsOf z ++ condsOf n)
  | .match_ _ arms => condsArms arms
  | .callIf c _ _ => [c]
  | _ => []

/-- The conditions of arms. -/
def condsArms : List (List Stmt) → List V
  | [] => []
  | a :: as => condsOf a ++ condsArms as
end

/-- A cell in `[2, n)`. -/
def cellIn (n o : ℕ) : Bool := Nat.ble 2 o && Nat.blt o n

/-- No two sites of one argument and return list. -/
def sitesUniq : List Site → Bool
  | [] => true
  | s :: ss => ss.all (fun s' ↦ !(s'.args == s.args && s'.rets == s.rets)) && sitesUniq ss

/-- No `ret` in a block, nested ones included: by the recursor, for the kernel. -/
noncomputable def noRetB : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- A loop helper's shape: `pre ++ [callIf c f args, ret []]`, `pre` without `ret`, no site of the
final call's arguments. -/
noncomputable def loopChk (fn : Fn) (p : Plumb) : Bool :=
  match fn.body.reverse with
  | .ret [] :: .callIf _ _ args :: rpre =>
      noRetB rpre.reverse && p.sites.all fun s ↦ !(s.args == args.map (·.idx) && s.rets == [])
  | _ => false

/-- A jump's frame cell `q`, if a next frame `fp·g^S`, `S ≠ 0`: only in a loop helper, `S = n`. -/
def nextChk (p : Plumb) (n : ℕ) (loop : Bool) (q : ℕ) : Bool :=
  p.stat.all fun st ↦ !(st.1 == q) || match st.2 with
    | .fpg S => S == 0 || (loop && S == n)
    | _ => true

/-- A cell past the frame holding the next frame's address (`Plumb.nxt`): only a loop helper's,
not `main`'s, a self frame pointer cell of the next frame. -/
def nxtChk (n : ℕ) (C : Check.Cert) (loop main : Bool) (o : ℕ) : Bool :=
  loop && !main && C.facts.env.any fun q ↦ Nat.beq (n + q.1) o

/-- A numbered value, `V.n v.idx`. -/
def numbered (v : V) : Bool := v.path.isEmpty && Nat.beq v.tag 0

/-- A statement's conditions pass `cOk`, its `match` selectors are numbered, nested ones included:
by the recursor, for the kernel. -/
noncomputable def stmtB (cOk : V → Bool) : Stmt → Bool :=
  Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun c _ _ hz hn ↦ cOk c && hz && hn) (fun x _ ha ↦ numbered x && ha)
    (fun _ _ _ ↦ true) (fun c _ _ ↦ cOk c) (fun _ _ _ _ ↦ true) (fun _ ↦ true)
    true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- `stmtB` of a block. -/
noncomputable def blockB (cOk : V → Bool) : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun c _ _ hz hn ↦ cOk c && hz && hn) (fun x _ ha ↦ numbered x && ha)
    (fun _ _ _ ↦ true) (fun c _ _ ↦ cOk c) (fun _ _ _ _ ↦ true) (fun _ ↦ true)
    true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- `stmtB` of arms. -/
noncomputable def armsB (cOk : V → Bool) : List (List Stmt) → Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun c _ _ hz hn ↦ cOk c && hz && hn) (fun x _ ha ↦ numbered x && ha)
    (fun _ _ _ ↦ true) (fun c _ _ ↦ cOk c) (fun _ _ _ _ ↦ true) (fun _ ↦ true)
    true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- The window of value `i`: the last whose first value is at most `i`. -/
def winOf (los : List ℕ) (i : ℕ) : ℕ := (los.takeWhile (fun lo ↦ Nat.ble lo i)).length - 1

/-- The certificate cell of value `i`, read in its window of `C`. -/
noncomputable def cellW (C : Check.Cert) (i : ℕ) : Option ℕ :=
  bif Nat.ble (winOf C.los i) C.cuts.length && Nat.ble (listElementOrDefault C.los (winOf C.los i) 0) i then
    (listElementOrDefault C.cells (winOf C.los i) [])[i - listElementOrDefault C.los (winOf C.los i) 0]?
  else none

/-- A condition's certificate cell in `[2, n)`, its number below `2^30`. -/
noncomputable def condOk (C : Check.Cert) (n : ℕ) (c : V) : Bool :=
  Nat.blt c.idx (2 ^ 30) && match cellW C c.idx with
    | some x => cellIn n x
    | none => false

/-- The hint-only cells' values have no certificate cell (below `2`). -/
noncomputable def extraOk (C : Check.Cert) (extra : List (ℕ × ℕ)) : Bool :=
  extra.all fun p ↦ match cellW C p.1 with
    | some x => Nat.blt x 2
    | none => false

/-- **The facts of a function's data the jump cells need**: its `Plumb` `p`, frame size `n`,
certificate `C`, hint-only cells `extra`, core IR, code, and whether it is `main`. -/
noncomputable def jcDataD (p : Plumb) (n : ℕ) (C : Check.Cert) (extra : List (ℕ × ℕ)) (fn : Fn)
    (code : List OffsetInstruction) (main : Bool) : Bool :=
  p.stat.all (fun q ↦ cellIn n q.1 && match q.2 with
    | .k a b => Nat.blt a (2 ^ 64) && Nat.blt b (2 ^ 64)
    | .fpg _ => true) &&
  (armsOf p).all (fun a ↦ cellIn n a.1) &&
  p.sites.all (fun s ↦ cellIn n s.q && (s.tgt == 0 || cellIn n s.tgt)) &&
  sitesUniq p.sites &&
  extraOk C extra &&
  blockB (condOk C n) fn.body &&
  (!fn.loop || (!main && loopChk fn p)) &&
  (p.stat.all (fun q ↦ match q.2 with
    | .fpg S => S == 0 || (fn.loop && S == n)
    | _ => true) || code.all (fun
    | .jump _ _ q => nextChk p n fn.loop q
    | _ => true)) &&
  p.nxt.all (nxtChk n C fn.loop main)


/-! ## The kernel form -/

/-- Lists of numbers compared by `Nat.beq`. -/
def natsBeq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && natsBeq as bs
  | _, _ => false

/-- `sitesUniq`, the lists compared by `natsBeq`. -/
def sitesUniqK : List Site → Bool
  | [] => true
  | s :: ss => ss.all (fun s' ↦ !(natsBeq s'.args s.args && natsBeq s'.rets s.rets)) && sitesUniqK ss

/-- `revK`'s step, a definition the kernel unfolds in its loop rather than by a nested call. -/
def revStep {α : Type} (r : List α → List α) (a : α) (acc : List α) : List α := r (a :: acc)

/-- `l.reverse ++ acc` by the recursor (`revK_eq`). -/
def revK {α : Type} (l acc : List α) : List α :=
  List.rec (motive := fun _ ↦ List α → List α) (fun acc ↦ acc) (fun a _ r acc ↦ revStep r a acc) l acc

/-- `fn.loop` with the body reversed by the recursor (`loopK_eq`). -/
noncomputable def loopK (fn : Fn) : Bool :=
  match revK fn.body [] with
  | .ret [] :: .callIf _ g _ :: _ => g == fn.id
  | _ => false

/-- `loopChk` with the body reversed by the recursor and the call sites compared by `natsBeq`. -/
noncomputable def loopChkK (fn : Fn) (p : Plumb) : Bool :=
  match revK fn.body [] with
  | .ret [] :: .callIf _ _ args :: rpre =>
      noRetB (revK rpre []) && p.sites.all fun s ↦ !(natsBeq s.args (args.map (·.idx)) && natsBeq s.rets [])
  | _ => false

/-- The fixed cells a jump's frame cell may not be: a next frame `fp·g^S`, `S ≠ 0`, but in a loop helper `S = n`. -/
def badNext (p : Plumb) (n : ℕ) (loop : Bool) : List ℕ :=
  p.stat.filterMap fun st ↦ match st.2 with
    | .fpg S => bif S == 0 || (loop && S == n) then none else some st.1
    | _ => none

/-- **`jcDataD`'s kernel form**: the call sites compared by `natsBeq`, each jump's frame cell against the cells
`badNext` lists, computed once when read, the body reversed by the recursor (`loopK`, `loopChkK`). -/
noncomputable def jcDataK (p : Plumb) (n : ℕ) (C : Check.Cert) (extra : List (ℕ × ℕ)) (fn : Fn)
    (code : List OffsetInstruction) (main : Bool) : Bool :=
  p.stat.all (fun q ↦ cellIn n q.1 && match q.2 with
    | .k a b => Nat.blt a (2 ^ 64) && Nat.blt b (2 ^ 64)
    | .fpg _ => true) &&
  (armsOf p).all (fun a ↦ cellIn n a.1) &&
  p.sites.all (fun s ↦ cellIn n s.q && (s.tgt == 0 || cellIn n s.tgt)) &&
  sitesUniqK p.sites &&
  extraOk C extra &&
  blockB (condOk C n) fn.body &&
  (!loopK fn || (!main && loopChkK fn p)) &&
  (p.stat.all (fun q ↦ match q.2 with
    | .fpg S => S == 0 || (loopK fn && S == n)
    | _ => true) || B2C.allR (fun
    | .jump _ _ q => !((badNext p n (loopK fn)).contains q)
    | _ => true) code) &&
  p.nxt.all (nxtChk n C (loopK fn) main)

/-- `jcDataK` but the walk of the body's conditions and selectors (`blockB`), which a caller fuses with its own walk
(`jcDataK_of_rest`). -/
noncomputable def jcRestK (p : Plumb) (n : ℕ) (C : Check.Cert) (extra : List (ℕ × ℕ)) (fn : Fn)
    (code : List OffsetInstruction) (main : Bool) : Bool :=
  p.stat.all (fun q ↦ cellIn n q.1 && match q.2 with
    | .k a b => Nat.blt a (2 ^ 64) && Nat.blt b (2 ^ 64)
    | .fpg _ => true) &&
  (armsOf p).all (fun a ↦ cellIn n a.1) &&
  p.sites.all (fun s ↦ cellIn n s.q && (s.tgt == 0 || cellIn n s.tgt)) &&
  sitesUniqK p.sites &&
  extraOk C extra &&
  (!loopK fn || (!main && loopChkK fn p)) &&
  (p.stat.all (fun q ↦ match q.2 with
    | .fpg S => S == 0 || (loopK fn && S == n)
    | _ => true) || B2C.allR (fun
    | .jump _ _ q => !((badNext p n (loopK fn)).contains q)
    | _ => true) code) &&
  p.nxt.all (nxtChk n C (loopK fn) main)

end

public section

private theorem natsBeq_eq : ∀ a b : List ℕ, natsBeq a b = (a == b)
  | [], [] => rfl
  | a :: as, b :: bs => by
    simp only [natsBeq, natsBeq_eq as bs, List.cons_beq_cons]
    congr 1
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

private theorem sitesUniqK_eq : ∀ ss : List Site, sitesUniqK ss = sitesUniq ss
  | [] => rfl
  | s :: ss => by simp only [sitesUniqK, sitesUniq, natsBeq_eq, sitesUniqK_eq ss]

private theorem revK_eq {α : Type} : ∀ l acc : List α, revK l acc = l.reverse ++ acc
  | [], _ => rfl
  | a :: l, acc => by
    show revK l (a :: acc) = _
    rw [revK_eq l, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem loopChkK_eq (fn : Fn) (p : Plumb) : loopChkK fn p = loopChk fn p := by
  simp only [loopChkK, loopChk, revK_eq, List.append_nil, natsBeq_eq]

private theorem loopK_eq (fn : Fn) : loopK fn = fn.loop := by
  unfold loopK Fn.loop
  rw [revK_eq, List.append_nil]
  generalize fn.body.reverse = l
  rcases l with _ | ⟨s, _ | ⟨t, l⟩⟩ <;> rfl

private theorem nextChk_eq (p : Plumb) (n : ℕ) (loop : Bool) (q : ℕ) :
    nextChk p n loop q = !((badNext p n loop).contains q) := by
  unfold nextChk badNext
  induction p.stat with
  | nil => rfl
  | cons st l ih =>
    obtain ⟨o, w⟩ := st
    cases w with
    | fpg S =>
      cases h : (S == 0 || (loop && S == n))
      · simp only [List.all_cons, List.filterMap_cons, h, Bool.cond_false, List.contains_cons, ih, Bool.not_or]
        by_cases hoq : o = q
        · subst hoq
          simp
        · rw [beq_eq_false_iff_ne.mpr hoq, beq_eq_false_iff_ne.mpr (Ne.symm hoq)]
          simp
      · simp only [List.all_cons, List.filterMap_cons, h, Bool.cond_true, Bool.or_true, Bool.true_and, ih]
    | _ => simp only [List.all_cons, List.filterMap_cons, Bool.or_true, Bool.true_and, ih]

theorem jcDataK_of_rest {p : Plumb} {n : ℕ} {C : Check.Cert} {extra : List (ℕ × ℕ)} {fn : Fn}
    {code : List OffsetInstruction} {main : Bool} (h : jcRestK p n C extra fn code main = true)
    (hb : blockB (condOk C n) fn.body = true) : jcDataK p n C extra fn code main = true := by
  simp only [jcRestK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h7⟩, h8⟩, h9⟩ := h
  rw [jcDataK, h1, h2, h3, h4, h5, hb, h7, h8, h9]
  rfl

/-- **`jcDataD` from its kernel form.** -/
theorem jcDataD_of_K {p : Plumb} {n : ℕ} {C : Check.Cert} {extra : List (ℕ × ℕ)} {fn : Fn}
    {code : List OffsetInstruction} {main : Bool} (h : jcDataK p n C extra fn code main = true) :
    jcDataD p n C extra fn code main = true := by
  rw [← h]
  unfold jcDataD jcDataK
  rw [loopChkK_eq, loopK_eq]
  congr
  · exact (sitesUniqK_eq _).symm
  · rw [B2C.allR_eq]
    congr 1
    funext ins
    cases ins <;> simp only [nextChk_eq]

end

end LeanVM.Guest.Bridge
