/-
  LeanVM.Guest.Emit.Win

  The verified emitter's runs by windows: its output is only ever prepended to, so a function's
  run splits into windows, each emitted from a state with its output emptied.
-/

module

public import LeanVM.Guest.Emit.Check

/-!
# The emitter by windows

Only `push` writes `St.out`, and only `emit` reads it, so a run from a state whose output is `o`
is the run from the same state with its output emptied, `o` appended (`emitF_out`, `emitL_out`):
every function of the emitter commutes with `shift o`, appending `o` to the output, by the
mutual structure of `emitL`, `emitS` and `emitArms`, each `match` split on both sides.

A generator checks a long function as a chain of windows (`Wins`): blocks of top-level statements
run by the plain fold `emitF` (`emitL` without its block-end tests: no chained `match` or tail
call pending, the block's frame addresses written; so a window may cut inside a chain), each
from the previous window's state with its output emptied, its output checked against its piece of the code (`lockstep`). The intermediate
states are kernel-computed literals. `emitOk_of_wins` gives the function's `emitOk` and its jump
table obligations from the windows, the block-end tests holding at the last state.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-- The state with its output emptied. -/
def St.strip (st : St) : St := { st with out := [] }

/-- `emitL` without its block-end tests: the statements in order. -/
noncomputable def emitF (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) : List Core.Stmt → St → St
  | [], st => st
  | s :: ss, st => emitF X loc fs np ss (emitS X loc fs np s (chainOk s st))

/-- **Windows**: from `st`, the blocks `ws` run to `fin`, each window's output (from an emptied
state) the code `c`. -/
inductive Wins (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    List (List Core.Stmt) → List (List OffsetInstruction) → St → St → Prop
  | nil (st : St) : Wins X loc fs np [] [] st st
  | cons (ss : List Core.Stmt) (c : List OffsetInstruction) (st r fin : St) (ws : List (List Core.Stmt))
      (cs : List (List OffsetInstruction)) :
      emitF X loc fs np ss st = r → lockstep X c r.out.reverse = true → Wins X loc fs np ws cs r.strip fin →
      Wins X loc fs np (ss :: ws) (c :: cs) st fin

/-! ## Appending to the output commutes with the emitter -/

/-- `st` with `o` appended to its output. -/
def shift (o : List EInstr) (st : St) : St := { st with out := st.out ++ o }

section Shift

variable (o : List EInstr)

@[local simp] theorem shift_pc (st : St) : (shift o st).pc = st.pc := rfl
@[local simp] theorem shift_out (st : St) : (shift o st).out = st.out ++ o := rfl
@[local simp] theorem shift_sites (st : St) : (shift o st).sites = st.sites := rfl
@[local simp] theorem shift_sc (st : St) : (shift o st).sc = st.sc := rfl
@[local simp] theorem shift_tbl (st : St) : (shift o st).tbl = st.tbl := rfl
@[local simp] theorem shift_may (st : St) : (shift o st).may = st.may := rfl
@[local simp] theorem shift_must (st : St) : (shift o st).must = st.must := rfl
@[local simp] theorem shift_bad (st : St) : (shift o st).bad = st.bad := rfl
@[local simp] theorem shift_chain (st : St) : (shift o st).chain = st.chain := rfl
@[local simp] theorem shift_tail (st : St) : (shift o st).tail = st.tail := rfl
@[local simp] theorem shift_fas (st : St) : (shift o st).fas = st.fas := rfl
@[local simp] theorem shift_fasOut (st : St) : (shift o st).fasOut = st.fasOut := rfl

/-- Rewrites the reads of a shifted state, then splits the definition's `match`. -/
local syntax "shift_split" : tactic
local macro_rules
  | `(tactic| shift_split) =>
    `(tactic| ((try simp only [shift_pc, shift_out, shift_sites, shift_sc, shift_tbl, shift_may, shift_must,
      shift_bad, shift_chain, shift_tail, shift_fas, shift_fasOut]); first
      | (split <;> (try simp_all) <;> (try (exfalso; grind)) <;> (try shift_split))
      | simp_all))

/-- A state built with an appended output is a shifted one. -/
@[local simp] theorem mk_shift (pc : ℕ) (out : List EInstr) (sites : List Site) (sc : Scope)
    (tbl : List (ℕ × Imm)) (may must bad : ℕ) (chain : List ℕ) (tail : Bool) (fas fasOut : List ℕ) :
    (⟨pc, out ++ o, sites, sc, tbl, may, must, bad, chain, tail, fas, fasOut⟩ : St) =
      shift o ⟨pc, out, sites, sc, tbl, may, must, bad, chain, tail, fas, fasOut⟩ := rfl

@[local simp] theorem cond_shift (b : Bool) (x y : St) :
    (bif b then shift o x else shift o y) = shift o (bif b then x else y) := by
  cases b <;> rfl

@[local simp] theorem ite_shift (c : Prop) [Decidable c] (x y : St) :
    (if c then shift o x else shift o y) = shift o (if c then x else y) := by
  split <;> rfl

@[local simp] theorem push_shift (i : EInstr) (st : St) : push i (shift o st) = shift o (push i st) := rfl

@[local simp] theorem need_shift (b : Bool) (w : ℕ) (st : St) :
    need b w (shift o st) = shift o (need b w st) := by
  cases b <;> rfl

@[local simp] theorem bad1_shift (st : St) : bad1 (shift o st) = shift o (bad1 st) := rfl

@[local simp] theorem wrt_shift (c : ℕ) (st : St) : wrt c (shift o st) = shift o (wrt c st) := rfl

@[local simp] theorem freshW_shift (c : ℕ) (st : St) : freshW c (shift o st) = shift o (freshW c st) := by
  simp [freshW]

@[local simp] theorem freshL_shift : ∀ (cs : List ℕ) (st : St), freshL cs (shift o st) = shift o (freshL cs st)
  | [], _ => rfl
  | c :: cs, st => by
    show freshL cs (freshW c (shift o st)) = shift o (freshL cs (freshW c st))
    rw [freshW_shift, freshL_shift cs]

@[local simp] theorem rdC_shift (c : ℕ) (st : St) : rdC c (shift o st) = shift o (rdC c st) := by
  simp [rdC]

@[local simp] theorem rdL_shift : ∀ (cs : List ℕ) (st : St), rdL cs (shift o st) = shift o (rdL cs st)
  | [], _ => rfl
  | c :: cs, st => by
    show rdL cs (rdC c (shift o st)) = shift o (rdL cs (rdC c st))
    rw [rdC_shift, rdL_shift cs]

@[local simp] theorem wArith_shift (a b c : ℕ) (st : St) : wArith a b c (shift o st) = shift o (wArith a b c st) := by
  simp only [wArith, shift_must]
  split <;> simp

@[local simp] theorem wSet_shift (c : ℕ) (k : Imm) (st : St) : wSet c k (shift o st) = shift o (wSet c k st) := by
  simp [wSet]

@[local simp] theorem wDeref_shift (c : ℕ) (st : St) : wDeref c (shift o st) = shift o (wDeref c st) := by
  simp [wDeref]

@[local simp] theorem wDerefL_shift : ∀ (cs : List ℕ) (st : St), wDerefL cs (shift o st) = shift o (wDerefL cs st)
  | [], _ => rfl
  | c :: cs, st => by
    show wDerefL cs (wDeref c (shift o st)) = shift o (wDerefL cs (wDeref c st))
    rw [wDeref_shift, wDerefL_shift cs]

@[local simp] theorem eff_shift (i : EInstr) (st : St) : eff i (shift o st) = shift o (eff i st) := by
  unfold eff; split <;> simp

@[local simp] theorem fileLoad_shift (i : EInstr) (st : St) : fileLoad i (shift o st) = shift o (fileLoad i st) := by
  unfold fileLoad; split <;> rfl

@[local simp] theorem put_shift (i : EInstr) (st : St) : put i (shift o st) = shift o (put i st) := by
  simp [put]

@[local simp] theorem setAvail_shift (c : ℕ) (i : EInstr) (st : St) :
    setAvail c i (shift o st) = shift o (setAvail c i st) := rfl

@[local simp] theorem setConst_shift (c k0 k1 : ℕ) (st : St) :
    setConst c k0 k1 (shift o st) = shift o (setConst c k0 k1 st) := by
  simp [setConst]

@[local simp] theorem emitFa_shift (X : Ctx) (src k p : ℕ) (st : St) :
    emitFa X src k p (shift o st) = shift o (emitFa X src k p st) := by
  unfold emitFa; shift_split

@[local simp] theorem plumb1_shift (X : Ctx) (p : Plumb) (st : St) :
    plumb1 X p (shift o st) = shift o (plumb1 X p st) := by
  unfold plumb1; split <;> simp

@[local simp] theorem plumbs_shift (X : Ctx) :
    ∀ (ps : List Plumb) (st : St), plumbs X ps (shift o st) = shift o (plumbs X ps st)
  | [], _ => rfl
  | p :: ps, st => by
    show plumbs X ps (plumb1 X p (shift o st)) = shift o (plumbs X ps (plumb1 X p st))
    rw [plumb1_shift, plumbs_shift X ps]

theorem pop_shift (st : St) : pop (shift o st) = ((pop st).1, shift o (pop st).2) := by
  cases st with | mk _ _ sites => cases sites <;> rfl

@[local simp] theorem emitKeccak_shift (ins outs : List ℕ) (iO oO : Bool) (st : St) :
    emitKeccak ins outs iO oO (shift o st) = shift o (emitKeccak ins outs iO oO st) := by
  unfold emitKeccak; shift_split

@[local simp] theorem destW_shift (loc : Trie ℕ) (d : Core.Dest) (st : St) :
    destW loc d (shift o st) = shift o (destW loc d st) := by
  unfold destW; split <;> simp

@[local simp] theorem hintW_shift (loc : Trie ℕ) (h : Core.Hint) (st : St) :
    hintW loc h (shift o st) = shift o (hintW loc h st) := by
  unfold hintW; split <;> simp

@[local simp] theorem putArith_shift (d : ℕ) (i : EInstr) (st : St) :
    putArith d i (shift o st) = shift o (putArith d i st) := by
  simp [putArith]

@[local simp] theorem fileFa_shift (p fpc r0 : ℕ) (st : St) :
    fileFa p fpc r0 (shift o st) = shift o (fileFa p fpc r0 st) := by
  unfold fileFa; shift_split

@[local simp] theorem emitAtom_shift (X : Ctx) (loc : Trie ℕ) (s : Site) (a : Core.Atom) (st : St) :
    emitAtom X loc s a (shift o st) = shift o (emitAtom X loc s a st) := by
  unfold emitAtom; shift_split

@[local simp] theorem derefsFrom_shift (nfp : ℕ) :
    ∀ (k : ℕ) (cs : List ℕ) (st : St), derefsFrom nfp k cs (shift o st) = shift o (derefsFrom nfp k cs st)
  | _, [], _ => rfl
  | k, c :: cs, st => by simp only [derefsFrom, put_shift, derefsFrom_shift nfp _ cs]

@[local simp] theorem storesNext_shift (nfp fs : ℕ) :
    ∀ (k : ℕ) (cs : List ℕ) (st : St), storesNext nfp fs k cs (shift o st) = shift o (storesNext nfp fs k cs st)
  | _, [], _ => rfl
  | k, c :: cs, st => by simp only [storesNext, put_shift, cond_shift, storesNext_shift nfp fs _ cs]

@[local simp] theorem emitCall_shift (form : ℕ) (f : String) (nfp en oc : ℕ) (args rets : List ℕ) (st : St) :
    emitCall form f nfp en oc args rets (shift o st) = shift o (emitCall form f nfp en oc args rets st) := by
  simp [emitCall]

@[local simp] theorem emitTail_shift (X : Ctx) (fs : ℕ) (f : String) (mid : List Plumb) (scale nfp en fpc oc : ℕ)
    (args : List ℕ) (st : St) :
    emitTail X fs f mid scale nfp en fpc oc args (shift o st) =
      shift o (emitTail X fs f mid scale nfp en fpc oc args st) := by
  simp [emitTail]

@[local simp] theorem emitDispatch_shift (xc : ℕ) (fs : List String) (first nfp jn en one tJ : ℕ)
    (args rets : List ℕ) (st : St) :
    emitDispatch xc fs first nfp jn en one tJ args rets (shift o st) =
      shift o (emitDispatch xc fs first nfp jn en one tJ args rets st) := by
  simp [emitDispatch]

@[local simp] theorem retCopies_shift (one : ℕ) :
    ∀ (k : ℕ) (cs : List ℕ) (st : St), retCopies one k cs (shift o st) = shift o (retCopies one k cs st)
  | _, [], _ => rfl
  | k, c :: cs, st => by simp only [retCopies, put_shift, need_shift, shift_sc, cond_shift, retCopies_shift one _ cs]

@[local simp] theorem fork_shift (sc0 : Scope) (ent st : St) :
    fork sc0 ent (shift o st) = shift o (fork sc0 ent st) := rfl
@[local simp] theorem fork_shift' (sc0 : Scope) (o' : List EInstr) (ent st : St) :
    fork sc0 (shift o' ent) st = fork sc0 ent st := rfl
@[local simp] theorem join2_shift (sc0 : Scope) (other st : St) :
    join2 sc0 other (shift o st) = shift o (join2 sc0 other st) := rfl
@[local simp] theorem join2_shift' (sc0 : Scope) (o' : List EInstr) (other st : St) :
    join2 sc0 (shift o' other) st = join2 sc0 other st := rfl

@[local simp] theorem fasOk_shift (st : St) (ps : List ℕ) : fasOk (shift o st) ps = fasOk st ps := rfl
@[local simp] theorem open1_shift (st : St) : open1 (shift o st) = shift o (open1 st) := rfl
@[local simp] theorem nest_shift (outer st : St) : nest outer (shift o st) = shift o (nest outer st) := rfl
@[local simp] theorem nest_shift' (o' : List EInstr) (outer st : St) : nest (shift o' outer) st = nest outer st := rfl

@[local simp] theorem plumbsS_shift (X : Ctx) (ps : List Plumb) (st : St) :
    plumbsS X ps (shift o st) = shift o (plumbsS X ps st) := by
  simp [plumbsS]

@[local simp] theorem chainOk_shift (s : Core.Stmt) (st : St) : chainOk s (shift o st) = shift o (chainOk s st) := by
  unfold chainOk; split <;> simp

/-- Names the site a statement pops. -/
local macro "pop_split" : tactic =>
  `(tactic| (simp only [emitS, pop_shift]; generalize pop _ = p; rcases p with ⟨s, st0⟩; simp only []))

mutual
theorem emitL_shift (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (st : St), emitL X loc fs np ss (shift o st) = shift o (emitL X loc fs np ss st)
  | [], st => by simp [emitL]
  | s :: ss, st => by
    simp only [emitL, chainOk_shift, emitS_shift X loc fs np s, emitL_shift X loc fs np ss]

theorem emitS_shift (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (s : Core.Stmt) (st : St), emitS X loc fs np s (shift o st) = shift o (emitS X loc fs np s st)
  | .atom a, st => by pop_split; simp
  | .ite c z n, st => by
    have hz := emitL_shift X loc fs np z
    have hn := emitL_shift X loc fs np n
    pop_split
    shift_split
  | .match_ x arms, st => by
    have ha := emitArms_shift X loc fs np arms
    simp only [emitS, pop_shift]
    generalize pop st = p
    rcases p with ⟨s, st0⟩
    simp only [plumbsS_shift]
    generalize plumbsS X s.pre st0 = st1
    simp only [shift_chain]
    generalize st1.chain = ch
    cases Nat.beq (Nat.land s.form 2) 2
    · simp only [Bool.cond_false]
      generalize s.cells = cells
      generalize s.tgts = tgts
      rcases cells with _ | ⟨jn, _ | ⟨en, _ | ⟨fp, _ | ⟨one, cells⟩⟩⟩⟩ <;> rcases tgts with _ | ⟨tJ, tgts⟩ <;>
        simp only [] <;> shift_split
    · simp only [Bool.cond_true]
      rcases ch with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [] <;> shift_split
  | .call f args rets, st => by pop_split; shift_split
  | .callIf c f args, st => by pop_split; shift_split
  | .dispatch x fs' args rets, st => by pop_split; shift_split
  | .ret vs, st => by pop_split; shift_split

theorem emitArms_shift (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (as : List (List Core.Stmt)) (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St) (j : ℕ) (st : St),
      emitArms X loc fs np first jn one fpc nx sc0 (shift o ent) j as (shift o st) =
        shift o (emitArms X loc fs np first jn one fpc nx sc0 ent j as st)
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | a :: as, first, jn, one, fpc, nx, sc0, ent, j, st => by
    have ha := emitL_shift X loc fs np a
    have hr := emitArms_shift X loc fs np as first jn one fpc nx sc0 ent (j + 1)
    simp only [emitArms]
    shift_split
end

theorem emitF_shift (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (st : St), emitF X loc fs np ss (shift o st) = shift o (emitF X loc fs np ss st)
  | [], _ => rfl
  | s :: ss, st => by
    simp only [emitF, chainOk_shift, emitS_shift, emitF_shift X loc fs np ss]

end Shift


theorem shift_strip (st : St) : shift st.out st.strip = st := rfl

/-- **The output is only prepended to**: a block's run from `st` is its run from `st` with the
output emptied, `st`'s output appended. -/
theorem emitF_out (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (ss : List Core.Stmt) (st : St) :
    emitF X loc fs np ss st =
      { emitF X loc fs np ss st.strip with out := (emitF X loc fs np ss st.strip).out ++ st.out } := by
  show _ = shift st.out _
  rw [← emitF_shift, shift_strip]

theorem emitL_out (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (ss : List Core.Stmt) (st : St) :
    emitL X loc fs np ss st =
      { emitL X loc fs np ss st.strip with out := (emitL X loc fs np ss st.strip).out ++ st.out } := by
  show _ = shift st.out _
  rw [← emitL_shift, shift_strip]

/-- `emitL` is `emitF` and the end of a block (`emitL` of `[]`: no chained `match` or tail call
pending, the block's frame addresses written). -/
theorem emitL_eq (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (st : St), emitL X loc fs np ss st = emitL X loc fs np [] (emitF X loc fs np ss st)
  | [], _ => rfl
  | s :: ss, st => by
    simp only [emitL, emitF]
    exact emitL_eq X loc fs np ss _

theorem emitF_append (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (a b : List Core.Stmt) (st : St), emitF X loc fs np (a ++ b) st = emitF X loc fs np b (emitF X loc fs np a st)
  | [], _, _ => rfl
  | s :: a, b, st => by
    simp only [List.cons_append, emitF]
    exact emitF_append X loc fs np a b _

/-- Lockstep of concatenations, piece by piece. -/
theorem lockstep_append (X : Ctx) :
    ∀ (a : List OffsetInstruction) (c : List EInstr) (b : List OffsetInstruction) (d : List EInstr),
      lockstep X a c = true → lockstep X b d = true → lockstep X (a ++ b) (c ++ d) = true
  | [], [], _, _, _, h => h
  | i :: a, e :: c, b, d, h1, h2 => by
    simp only [List.cons_append, lockstep, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, lockstep_append X a c b d h1.2 h2⟩
  | [], _ :: _, _, _, h, _ => by simp [lockstep] at h
  | _ :: _, [], _, _, h, _ => by simp [lockstep] at h

/-- Windows from a state with an empty output: the run over their blocks reaches `fin` (output
aside), its output checked against their code. -/
theorem Wins.run {X : Ctx} {loc : Trie ℕ} {fs np : ℕ} {ws : List (List Core.Stmt)}
    {cs : List (List OffsetInstruction)} {st fin : St} (h : Wins X loc fs np ws cs st fin) (h0 : st.out = []) :
    ∃ O, emitF X loc fs np ws.flatten st = shift O fin.strip ∧ lockstep X cs.flatten O.reverse = true := by
  induction h with
  | nil st =>
    refine ⟨[], ?_, rfl⟩
    cases st
    subst h0
    rfl
  | cons ss c st r fin ws cs hr hl _ ih =>
    obtain ⟨O, hO, hL⟩ := ih rfl
    refine ⟨O ++ r.out, ?_, ?_⟩
    · rw [List.flatten_cons, emitF_append, hr, emitF_out, hO]
      simp only [shift, List.append_assoc]
    · rw [List.flatten_cons, List.reverse_append]
      exact lockstep_append X _ _ _ _ hl hL

/-- **A function checked by windows**: its code is the emitted code, and its table obligations are
the last window's. -/
theorem emitOk_of_wins {X : Ctx} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {ws : List (List Core.Stmt)} {cs : List (List OffsetInstruction)} {fin : St}
    (h : Wins X (locTrieFrom A.locs 0 .nil) A.fs cf.params.length ws cs
      (init cf.params.length X.main A.fp0 A.sites) fin)
    (hb : cf.body = ws.flatten) (hc : code = cs.flatten) (hfin : fin.chain = []) (htail : fin.tail = false)
    (hfas : fasOk fin fin.fas = true) :
    emitOk X cf A code = true ∧ (run X cf A).tbl = fin.tbl := by
  obtain ⟨O, hO, hL⟩ := h.run rfl
  have hend : ∀ X loc fs np, emitL X loc fs np [] fin.strip = fin.strip := by
    intro X loc fs np
    simp only [emitL]
    show need (fasOk fin fin.fas) 48 (need (fin.chain.isEmpty && !fin.tail) 45 fin.strip) = fin.strip
    rw [hfas, hfin, htail]
    rfl
  have hrun : run X cf A = shift O fin.strip := by
    unfold run
    rw [hb, emitL_eq, hO, emitL_shift, hend]
  refine ⟨?_, by rw [hrun]; rfl⟩
  unfold emitOk emit
  rw [hrun, hc]
  exact hL

end

end LeanVM.Guest.Emit
