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
from the previous window's state with its output emptied, its output checked against its piece
of the code (`lockstep`). The intermediate states are kernel-computed literals. `emitOk_of_wins`
gives the function's `emitOk` and its jump table obligations from the windows, the block-end tests
holding at the last state.

A window's state carries the sites not yet consumed, the rest of the function's. `WinsS` gives each
window its own sites instead: a block pops at most `nSites` sites (`emitF_drop`), so with that many
it never reads past them and sites appended stay appended (`emitF_sites`); a window that pops all of
its own hands the next one the rest. `emitOk_of_winsS` starts from `init` with no sites.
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

mutual
/-- The most sites a block's run pops: one per statement, its branches' and arms' included. -/
def nSites : List Core.Stmt → ℕ
  | [] => 0
  | s :: ss => nSitesS s + nSites ss

/-- The most sites a statement's run pops. -/
def nSitesS : Core.Stmt → ℕ
  | .ite _ z n => 1 + nSites z + nSites n
  | .match_ _ arms => 1 + nSitesA arms
  | _ => 1

/-- The most sites a `match`'s arms pop. -/
def nSitesA : List (List Core.Stmt) → ℕ
  | [] => 0
  | a :: as => nSites a + nSitesA as
end

/-- **Windows**: from `st`, the blocks `ws` run to `fin`, each window's output (from an emptied
state) the code `c`. -/
inductive Wins (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    List (List Core.Stmt) → List (List OffsetInstruction) → St → St → Prop
  | nil (st : St) : Wins X loc fs np [] [] st st
  | cons (ss : List Core.Stmt) (c : List OffsetInstruction) (st r fin : St) (ws : List (List Core.Stmt))
      (cs : List (List OffsetInstruction)) :
      emitF X loc fs np ss st = r → lockstep X c r.out.reverse = true → Wins X loc fs np ws cs r.strip fin →
      Wins X loc fs np (ss :: ws) (c :: cs) st fin

/-- **Windows bringing their own sites**: from `st`, the blocks `ws` run to `fin`, window `ss` from
the previous window's state with its output emptied and its sites `W`, which it pops exactly
(`nSites`, and none left), its output the code `c`. -/
inductive WinsS (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    List (List Core.Stmt) → List (List Site) → List (List OffsetInstruction) → St → St → Prop
  | nil (st : St) : WinsS X loc fs np [] [] [] st st
  | cons (ss : List Core.Stmt) (W : List Site) (c : List OffsetInstruction) (st r fin : St)
      (ws : List (List Core.Stmt)) (Ws : List (List Site)) (cs : List (List OffsetInstruction)) :
      emitF X loc fs np ss { st with sites := W } = r → nSites ss = W.length → r.sites = [] →
      lockstep X c r.out.reverse = true → WinsS X loc fs np ws Ws cs r.strip fin →
      WinsS X loc fs np (ss :: ws) (W :: Ws) (c :: cs) st fin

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

/-! ## Transforming the sites commutes with every helper

`sg g` transforms the sites not yet consumed; nothing but `pop` reads or writes them. -/

/-- `st` with its sites transformed by `g`. -/
def sg (g : List Site → List Site) (st : St) : St := { st with sites := g st.sites }

section Sg

variable (g : List Site → List Site)

@[local simp] theorem sg_pc (st : St) : (sg g st).pc = st.pc := rfl
@[local simp] theorem sg_out (st : St) : (sg g st).out = st.out := rfl
@[local simp] theorem sg_sites (st : St) : (sg g st).sites = g st.sites := rfl
@[local simp] theorem sg_sc (st : St) : (sg g st).sc = st.sc := rfl
@[local simp] theorem sg_tbl (st : St) : (sg g st).tbl = st.tbl := rfl
@[local simp] theorem sg_may (st : St) : (sg g st).may = st.may := rfl
@[local simp] theorem sg_must (st : St) : (sg g st).must = st.must := rfl
@[local simp] theorem sg_bad (st : St) : (sg g st).bad = st.bad := rfl
@[local simp] theorem sg_chain (st : St) : (sg g st).chain = st.chain := rfl
@[local simp] theorem sg_tail (st : St) : (sg g st).tail = st.tail := rfl
@[local simp] theorem sg_fas (st : St) : (sg g st).fas = st.fas := rfl
@[local simp] theorem sg_fasOut (st : St) : (sg g st).fasOut = st.fasOut := rfl

/-- `sg_split` for `sg`. -/
local syntax "sg_split" : tactic
local macro_rules
  | `(tactic| sg_split) =>
    `(tactic| ((try simp only [sg_pc, sg_out, sg_sites, sg_sc, sg_tbl, sg_may, sg_must,
      sg_bad, sg_chain, sg_tail, sg_fas, sg_fasOut]); first
      | (split <;> (try simp_all) <;> (try (exfalso; grind)) <;> (try sg_split))
      | simp_all))

/-- A state built with transformed sites is a transformed one. -/
@[local simp] theorem mk_sg (pc : ℕ) (out : List EInstr) (sites : List Site) (sc : Scope)
    (tbl : List (ℕ × Imm)) (may must bad : ℕ) (chain : List ℕ) (tail : Bool) (fas fasOut : List ℕ) :
    (⟨pc, out, g sites, sc, tbl, may, must, bad, chain, tail, fas, fasOut⟩ : St) =
      sg g ⟨pc, out, sites, sc, tbl, may, must, bad, chain, tail, fas, fasOut⟩ := rfl

@[local simp] theorem cond_sg (b : Bool) (x y : St) :
    (bif b then sg g x else sg g y) = sg g (bif b then x else y) := by
  cases b <;> rfl

@[local simp] theorem ite_sg (c : Prop) [Decidable c] (x y : St) :
    (if c then sg g x else sg g y) = sg g (if c then x else y) := by
  split <;> rfl

@[local simp] theorem push_sg (i : EInstr) (st : St) : push i (sg g st) = sg g (push i st) := rfl

@[local simp] theorem need_sg (b : Bool) (w : ℕ) (st : St) :
    need b w (sg g st) = sg g (need b w st) := by
  cases b <;> rfl

@[local simp] theorem bad1_sg (st : St) : bad1 (sg g st) = sg g (bad1 st) := rfl

@[local simp] theorem wrt_sg (c : ℕ) (st : St) : wrt c (sg g st) = sg g (wrt c st) := rfl

@[local simp] theorem freshW_sg (c : ℕ) (st : St) : freshW c (sg g st) = sg g (freshW c st) := by
  simp [freshW]

@[local simp] theorem freshL_sg : ∀ (cs : List ℕ) (st : St), freshL cs (sg g st) = sg g (freshL cs st)
  | [], _ => rfl
  | c :: cs, st => by
    show freshL cs (freshW c (sg g st)) = sg g (freshL cs (freshW c st))
    rw [freshW_sg, freshL_sg cs]

@[local simp] theorem rdC_sg (c : ℕ) (st : St) : rdC c (sg g st) = sg g (rdC c st) := by
  simp [rdC]

@[local simp] theorem rdL_sg : ∀ (cs : List ℕ) (st : St), rdL cs (sg g st) = sg g (rdL cs st)
  | [], _ => rfl
  | c :: cs, st => by
    show rdL cs (rdC c (sg g st)) = sg g (rdL cs (rdC c st))
    rw [rdC_sg, rdL_sg cs]

@[local simp] theorem wArith_sg (a b c : ℕ) (st : St) : wArith a b c (sg g st) = sg g (wArith a b c st) := by
  simp only [wArith, sg_must]
  split <;> simp

@[local simp] theorem wSet_sg (c : ℕ) (k : Imm) (st : St) : wSet c k (sg g st) = sg g (wSet c k st) := by
  simp [wSet]

@[local simp] theorem wDeref_sg (c : ℕ) (st : St) : wDeref c (sg g st) = sg g (wDeref c st) := by
  simp [wDeref]

@[local simp] theorem wDerefL_sg : ∀ (cs : List ℕ) (st : St), wDerefL cs (sg g st) = sg g (wDerefL cs st)
  | [], _ => rfl
  | c :: cs, st => by
    show wDerefL cs (wDeref c (sg g st)) = sg g (wDerefL cs (wDeref c st))
    rw [wDeref_sg, wDerefL_sg cs]

@[local simp] theorem eff_sg (i : EInstr) (st : St) : eff i (sg g st) = sg g (eff i st) := by
  unfold eff; split <;> simp

@[local simp] theorem fileLoad_sg (i : EInstr) (st : St) : fileLoad i (sg g st) = sg g (fileLoad i st) := by
  unfold fileLoad; split <;> rfl

@[local simp] theorem put_sg (i : EInstr) (st : St) : put i (sg g st) = sg g (put i st) := by
  simp [put]

@[local simp] theorem setAvail_sg (c : ℕ) (i : EInstr) (st : St) :
    setAvail c i (sg g st) = sg g (setAvail c i st) := rfl

@[local simp] theorem setConst_sg (c k0 k1 : ℕ) (st : St) :
    setConst c k0 k1 (sg g st) = sg g (setConst c k0 k1 st) := by
  simp [setConst]

@[local simp] theorem emitFa_sg (X : Ctx) (src k p : ℕ) (st : St) :
    emitFa X src k p (sg g st) = sg g (emitFa X src k p st) := by
  unfold emitFa; sg_split

@[local simp] theorem plumb1_sg (X : Ctx) (p : Plumb) (st : St) :
    plumb1 X p (sg g st) = sg g (plumb1 X p st) := by
  unfold plumb1; split <;> simp

@[local simp] theorem plumbs_sg (X : Ctx) :
    ∀ (ps : List Plumb) (st : St), plumbs X ps (sg g st) = sg g (plumbs X ps st)
  | [], _ => rfl
  | p :: ps, st => by
    show plumbs X ps (plumb1 X p (sg g st)) = sg g (plumbs X ps (plumb1 X p st))
    rw [plumb1_sg, plumbs_sg X ps]

@[local simp] theorem emitKeccak_sg (ins outs : List ℕ) (iO oO : Bool) (st : St) :
    emitKeccak ins outs iO oO (sg g st) = sg g (emitKeccak ins outs iO oO st) := by
  unfold emitKeccak; sg_split

@[local simp] theorem destW_sg (loc : Trie ℕ) (d : Core.Dest) (st : St) :
    destW loc d (sg g st) = sg g (destW loc d st) := by
  unfold destW; split <;> simp

@[local simp] theorem hintW_sg (loc : Trie ℕ) (h : Core.Hint) (st : St) :
    hintW loc h (sg g st) = sg g (hintW loc h st) := by
  unfold hintW; split <;> simp

@[local simp] theorem putArith_sg (d : ℕ) (i : EInstr) (st : St) :
    putArith d i (sg g st) = sg g (putArith d i st) := by
  simp [putArith]

@[local simp] theorem fileFa_sg (p fpc r0 : ℕ) (st : St) :
    fileFa p fpc r0 (sg g st) = sg g (fileFa p fpc r0 st) := by
  unfold fileFa; sg_split

@[local simp] theorem emitAtom_sg (X : Ctx) (loc : Trie ℕ) (s : Site) (a : Core.Atom) (st : St) :
    emitAtom X loc s a (sg g st) = sg g (emitAtom X loc s a st) := by
  unfold emitAtom; sg_split

@[local simp] theorem derefsFrom_sg (nfp : ℕ) :
    ∀ (k : ℕ) (cs : List ℕ) (st : St), derefsFrom nfp k cs (sg g st) = sg g (derefsFrom nfp k cs st)
  | _, [], _ => rfl
  | k, c :: cs, st => by simp only [derefsFrom, put_sg, derefsFrom_sg nfp _ cs]

@[local simp] theorem storesNext_sg (nfp fs : ℕ) :
    ∀ (k : ℕ) (cs : List ℕ) (st : St), storesNext nfp fs k cs (sg g st) = sg g (storesNext nfp fs k cs st)
  | _, [], _ => rfl
  | k, c :: cs, st => by simp only [storesNext, put_sg, cond_sg, storesNext_sg nfp fs _ cs]

@[local simp] theorem emitCall_sg (form : ℕ) (f : String) (nfp en oc : ℕ) (args rets : List ℕ) (st : St) :
    emitCall form f nfp en oc args rets (sg g st) = sg g (emitCall form f nfp en oc args rets st) := by
  simp [emitCall]

@[local simp] theorem emitTail_sg (X : Ctx) (fs : ℕ) (f : String) (mid : List Plumb) (scale nfp en fpc oc : ℕ)
    (args : List ℕ) (st : St) :
    emitTail X fs f mid scale nfp en fpc oc args (sg g st) =
      sg g (emitTail X fs f mid scale nfp en fpc oc args st) := by
  simp [emitTail]

@[local simp] theorem emitDispatch_sg (xc : ℕ) (fs : List String) (first nfp jn en one tJ : ℕ)
    (args rets : List ℕ) (st : St) :
    emitDispatch xc fs first nfp jn en one tJ args rets (sg g st) =
      sg g (emitDispatch xc fs first nfp jn en one tJ args rets st) := by
  simp [emitDispatch]

@[local simp] theorem retCopies_sg (one : ℕ) :
    ∀ (k : ℕ) (cs : List ℕ) (st : St), retCopies one k cs (sg g st) = sg g (retCopies one k cs st)
  | _, [], _ => rfl
  | k, c :: cs, st => by simp only [retCopies, put_sg, need_sg, sg_sc, cond_sg, retCopies_sg one _ cs]

@[local simp] theorem fork_sg (sc0 : Scope) (ent st : St) :
    fork sc0 ent (sg g st) = sg g (fork sc0 ent st) := rfl
@[local simp] theorem fork_sg' (sc0 : Scope) (g' : List Site → List Site) (ent st : St) :
    fork sc0 (sg g' ent) st = fork sc0 ent st := rfl
@[local simp] theorem join2_sg (sc0 : Scope) (other st : St) :
    join2 sc0 other (sg g st) = sg g (join2 sc0 other st) := rfl
@[local simp] theorem join2_sg' (sc0 : Scope) (g' : List Site → List Site) (other st : St) :
    join2 sc0 (sg g' other) st = join2 sc0 other st := rfl

@[local simp] theorem fasOk_sg (st : St) (ps : List ℕ) : fasOk (sg g st) ps = fasOk st ps := rfl
@[local simp] theorem open1_sg (st : St) : open1 (sg g st) = sg g (open1 st) := rfl
@[local simp] theorem nest_sg (outer st : St) : nest outer (sg g st) = sg g (nest outer st) := rfl
@[local simp] theorem nest_sg' (g' : List Site → List Site) (outer st : St) :
    nest (sg g' outer) st = nest outer st := rfl

@[local simp] theorem plumbsS_sg (X : Ctx) (ps : List Plumb) (st : St) :
    plumbsS X ps (sg g st) = sg g (plumbsS X ps st) := by
  simp [plumbsS]

@[local simp] theorem chainOk_sg (s : Core.Stmt) (st : St) : chainOk s (sg g st) = sg g (chainOk s st) := by
  unfold chainOk; split <;> simp

/-! ## The sites a run consumes -/

/-- What nothing but `pop` touches keeps the sites. -/
@[local simp] theorem sites_of {F : St → St} (h : ∀ g st, F (sg g st) = sg g (F st)) (st : St) :
    (F st).sites = st.sites := by
  have := congrArg St.sites (h (fun _ ↦ st.sites) st)
  exact this

theorem pop_sites (st : St) : (pop st).2.sites = st.sites.drop 1 := by
  cases st with | mk _ _ sites => cases sites <;> rfl

/-- The sites consumed from `l`, leaving those of `r`. -/
def usedOf (l : List Site) (r : St) : ℕ := l.length - r.sites.length

theorem drop_of {n : ℕ} {l : List Site} {r : St} (h : ∃ k ≤ n, r.sites = l.drop k) :
    r.sites = l.drop (min n (usedOf l r)) := by
  obtain ⟨k, hk, he⟩ := h
  unfold usedOf
  rw [he, List.length_drop]
  by_cases hl : k ≤ l.length
  · rw [show l.length - (l.length - k) = k by omega, Nat.min_eq_right hk]
  · rw [show l.length - (l.length - k) = l.length by omega, List.drop_of_length_le (by omega),
      List.drop_of_length_le (by omega)]

/-! The helpers a statement's lowering applies to its state keep the sites. -/

@[local simp] theorem need_sites (b : Bool) (w : ℕ) (st : St) : (need b w st).sites = st.sites :=
  sites_of (fun g st ↦ need_sg g b w st) st
@[local simp] theorem put_sites (i : EInstr) (st : St) : (put i st).sites = st.sites :=
  sites_of (fun g st ↦ put_sg g i st) st
@[local simp] theorem plumbs_sites (X : Ctx) (ps : List Plumb) (st : St) : (plumbs X ps st).sites = st.sites :=
  sites_of (fun g st ↦ plumbs_sg g X ps st) st
@[local simp] theorem plumbsS_sites (X : Ctx) (ps : List Plumb) (st : St) :
    (plumbsS X ps st).sites = st.sites :=
  sites_of (fun g st ↦ plumbsS_sg g X ps st) st
@[local simp] theorem emitAtom_sites (X : Ctx) (loc : Trie ℕ) (s : Site) (a : Core.Atom) (st : St) :
    (emitAtom X loc s a st).sites = st.sites :=
  sites_of (fun g st ↦ emitAtom_sg g X loc s a st) st
@[local simp] theorem emitCall_sites (form : ℕ) (f : String) (nfp en oc : ℕ) (args rets : List ℕ) (st : St) :
    (emitCall form f nfp en oc args rets st).sites = st.sites :=
  sites_of (fun g st ↦ emitCall_sg g form f nfp en oc args rets st) st
@[local simp] theorem emitTail_sites (X : Ctx) (fs : ℕ) (f : String) (mid : List Plumb)
    (scale nfp en fpc oc : ℕ) (args : List ℕ) (st : St) :
    (emitTail X fs f mid scale nfp en fpc oc args st).sites = st.sites :=
  sites_of (fun g st ↦ emitTail_sg g X fs f mid scale nfp en fpc oc args st) st
@[local simp] theorem emitDispatch_sites (xc : ℕ) (fs : List String) (first nfp jn en one tJ : ℕ)
    (args rets : List ℕ) (st : St) : (emitDispatch xc fs first nfp jn en one tJ args rets st).sites = st.sites :=
  sites_of (fun g st ↦ emitDispatch_sg g xc fs first nfp jn en one tJ args rets st) st
@[local simp] theorem retCopies_sites (one k : ℕ) (cs : List ℕ) (st : St) :
    (retCopies one k cs st).sites = st.sites :=
  sites_of (fun g st ↦ retCopies_sg g one k cs st) st
@[local simp] theorem chainOk_sites (s : Core.Stmt) (st : St) : (chainOk s st).sites = st.sites :=
  sites_of (fun g st ↦ chainOk_sg g s st) st
@[local simp] theorem fork_sites (sc0 : Scope) (ent st : St) : (fork sc0 ent st).sites = st.sites := rfl
@[local simp] theorem join2_sites (sc0 : Scope) (other st : St) : (join2 sc0 other st).sites = st.sites := rfl
@[local simp] theorem open1_sites (st : St) : (open1 st).sites = st.sites := rfl
@[local simp] theorem nest_sites (outer st : St) : (nest outer st).sites = st.sites := rfl
@[local simp] theorem push_sites (i : EInstr) (st : St) : (push i st).sites = st.sites := rfl

theorem cond_eq_ite' (b : Bool) (x y : St) : (bif b then x else y) = if b = true then x else y := by
  cases b <;> rfl

/-- Names the site a statement pops from `x`, keeping that the rest lost it. -/
local macro "pop_gen " x:ident : tactic =>
  `(tactic| (
    simp only [emitS]
    have h0 := pop_sites $x
    generalize pop $x = p at h0 ⊢
    rcases p with ⟨s, st0⟩
    simp only [] at h0 ⊢))

/-- Splits the `match`es, computes the sites left, and names how many were dropped. -/
local syntax "drop_split" : tactic
local macro_rules
  | `(tactic| drop_split) =>
    `(tactic| (
      (try simp only [need_sites, put_sites, plumbs_sites, plumbsS_sites, emitAtom_sites, emitCall_sites,
        emitTail_sites, emitDispatch_sites, retCopies_sites, chainOk_sites, fork_sites, join2_sites, open1_sites,
        nest_sites, push_sites, nSites, nSitesS, nSitesA, cond_eq_ite', List.drop_drop, *])
      first
      | (refine ⟨_, ?_, rfl⟩; omega)
      | (split <;> drop_split)))

mutual
/-- **A block pops at most `nSites` sites**, from the front. -/
theorem emitL_drop (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (x : St), ∃ k ≤ nSites ss, (emitL X loc fs np ss x).sites = x.sites.drop k
  | [], x => ⟨0, Nat.zero_le _, by simp [emitL]⟩
  | s :: ss, x => by
    have hs := fun y ↦ drop_of (emitS_drop X loc fs np s y)
    have hss := fun y ↦ drop_of (emitL_drop X loc fs np ss y)
    simp only [emitL, nSites, hss, hs, chainOk_sites, List.drop_drop]
    refine ⟨_, ?_, rfl⟩
    omega

theorem emitS_drop (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (s : Core.Stmt) (x : St), ∃ k ≤ nSitesS s, (emitS X loc fs np s x).sites = x.sites.drop k
  | .atom a, x => by pop_gen x; drop_split
  | .ite c z n, x => by
    have hz := fun y ↦ drop_of (emitL_drop X loc fs np z y)
    have hn := fun y ↦ drop_of (emitL_drop X loc fs np n y)
    pop_gen x
    drop_split
  | .match_ x' arms, x => by
    have ha := fun first jn one fpc nx sc0 ent j y ↦
      drop_of (emitArms_drop X loc fs np arms first jn one fpc nx sc0 ent j y)
    simp only [emitS]
    have h0 := pop_sites x
    generalize pop x = p at h0 ⊢
    rcases p with ⟨s, st0⟩
    simp only [] at h0 ⊢
    have h1 : (plumbsS X s.pre st0).sites = x.sites.drop 1 := by rw [plumbsS_sites, h0]
    generalize plumbsS X s.pre st0 = st1 at h1 ⊢
    cases Nat.beq (Nat.land s.form 2) 2
    · simp only [Bool.cond_false]
      generalize s.cells = cells
      generalize s.tgts = tgts
      rcases cells with _ | ⟨jn, _ | ⟨en, _ | ⟨fp, _ | ⟨one, cells⟩⟩⟩⟩ <;> rcases tgts with _ | ⟨tJ, tgts⟩ <;>
        simp only [] <;> drop_split
    · simp only [Bool.cond_true]
      generalize st1.chain = ch
      rcases ch with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [] <;> drop_split
  | .call f args rets, x => by pop_gen x; drop_split
  | .callIf c f args, x => by pop_gen x; drop_split
  | .dispatch x' fs' args rets, x => by pop_gen x; drop_split
  | .ret vs, x => by pop_gen x; drop_split

theorem emitArms_drop (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (as : List (List Core.Stmt)) (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St) (j : ℕ) (st : St),
      ∃ k ≤ nSitesA as, (emitArms X loc fs np first jn one fpc nx sc0 ent j as st).sites = st.sites.drop k
  | [], _, _, _, _, _, _, _, _, _ => ⟨0, Nat.zero_le _, rfl⟩
  | a :: as, first, jn, one, fpc, nx, sc0, ent, j, st => by
    have ha := fun y ↦ drop_of (emitL_drop X loc fs np a y)
    have hr := fun y ↦ drop_of (emitArms_drop X loc fs np as first jn one fpc nx sc0 ent (j + 1) y)
    simp only [emitArms]
    drop_split
end

/-! ## Sites appended past those a run pops -/

attribute [-simp] mk_sg

/-- A state built with appended sites is one with its sites appended. -/
@[local simp] theorem mk_app (R : List Site) (pc : ℕ) (out : List EInstr) (sites : List Site) (sc : Scope)
    (tbl : List (ℕ × Imm)) (may must bad : ℕ) (chain : List ℕ) (tail : Bool) (fas fasOut : List ℕ) :
    (⟨pc, out, sites ++ R, sc, tbl, may, must, bad, chain, tail, fas, fasOut⟩ : St) =
      sg (· ++ R) ⟨pc, out, sites, sc, tbl, may, must, bad, chain, tail, fas, fasOut⟩ := rfl

theorem pop_app (R : List Site) {x : St} (h : x.sites ≠ []) :
    pop (sg (· ++ R) x) = ((pop x).1, sg (· ++ R) (pop x).2) := by
  cases x with | mk _ _ sites => cases sites with | nil => exact absurd rfl h | cons => rfl

theorem nSitesS_pos (s : Core.Stmt) : 0 < nSitesS s := by
  cases s <;> simp [nSitesS]

/-- Splits the `match`es; a recursive call's bound by `omega`. -/
local syntax "app_split" : tactic
local macro_rules
  | `(tactic| app_split) =>
    `(tactic| (
      (try simp (disch := (simp [*]; omega)) [*])
      first
      | done
      | (exfalso; grind)
      | (split <;> app_split)))

/-- Names the site a statement pops from `x`, whose sites `h` bounds. -/
local macro "pop_app " x:ident h:ident : tactic =>
  `(tactic| (
    have hne : ($x).sites ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (nSitesS_pos _) $h)
    simp only [emitS, pop_app _ hne]
    have h0 := pop_sites $x
    generalize pop $x = p at h0 ⊢
    rcases p with ⟨s, st0⟩
    simp only [] at h0 ⊢))

mutual
/-- **Sites appended past those a block pops** stay appended. -/
theorem emitL_app (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (R : List Site) :
    ∀ (ss : List Core.Stmt) (x : St), nSites ss ≤ x.sites.length →
      emitL X loc fs np ss (sg (· ++ R) x) = sg (· ++ R) (emitL X loc fs np ss x)
  | [], x, _ => by simp [emitL]
  | s :: ss, x, h => by
    simp only [nSites] at h
    have h1 : nSitesS s ≤ (chainOk s x).sites.length := by rw [chainOk_sites]; omega
    have h2 : nSites ss ≤ (emitS X loc fs np s (chainOk s x)).sites.length := by
      rw [drop_of (emitS_drop X loc fs np s _), List.length_drop, chainOk_sites]; omega
    simp only [emitL, chainOk_sg, emitS_app X loc fs np R s _ h1, emitL_app X loc fs np R ss _ h2]

theorem emitS_app (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (R : List Site) :
    ∀ (s : Core.Stmt) (x : St), nSitesS s ≤ x.sites.length →
      emitS X loc fs np s (sg (· ++ R) x) = sg (· ++ R) (emitS X loc fs np s x)
  | .atom a, x, h => by pop_app x h; simp
  | .ite c z n, x, h => by
    have hz := emitL_app X loc fs np R z
    have hn := emitL_app X loc fs np R n
    have hzD := fun y ↦ drop_of (emitL_drop X loc fs np z y)
    pop_app x h
    simp only [nSitesS] at h
    app_split
  | .match_ x' arms, x, h => by
    have ha := emitArms_app X loc fs np R arms
    have hne : x.sites ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (nSitesS_pos _) h)
    simp only [nSitesS] at h
    simp only [emitS, pop_app _ hne]
    have h0 := pop_sites x
    generalize pop x = p at h0 ⊢
    rcases p with ⟨s, st0⟩
    simp only [] at h0 ⊢
    simp only [plumbsS_sg]
    have h1 : (plumbsS X s.pre st0).sites = x.sites.drop 1 := by rw [plumbsS_sites, h0]
    generalize plumbsS X s.pre st0 = st1 at h1 ⊢
    cases Nat.beq (Nat.land s.form 2) 2
    · simp only [Bool.cond_false]
      generalize s.cells = cells
      generalize s.tgts = tgts
      rcases cells with _ | ⟨jn, _ | ⟨en, _ | ⟨fp, _ | ⟨one, cells⟩⟩⟩⟩ <;> rcases tgts with _ | ⟨tJ, tgts⟩ <;>
        simp only [] <;> app_split
    · simp only [Bool.cond_true, sg_chain]
      generalize st1.chain = ch
      rcases ch with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp only [] <;> app_split
  | .call f args rets, x, h => by pop_app x h; app_split
  | .callIf c f args, x, h => by pop_app x h; app_split
  | .dispatch x' fs' args rets, x, h => by pop_app x h; app_split
  | .ret vs, x, h => by pop_app x h; app_split

theorem emitArms_app (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (R : List Site) :
    ∀ (as : List (List Core.Stmt)) (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St) (j : ℕ) (st : St),
      nSitesA as ≤ st.sites.length →
      emitArms X loc fs np first jn one fpc nx sc0 (sg (· ++ R) ent) j as (sg (· ++ R) st) =
        sg (· ++ R) (emitArms X loc fs np first jn one fpc nx sc0 ent j as st)
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | a :: as, first, jn, one, fpc, nx, sc0, ent, j, st, h => by
    have ha := emitL_app X loc fs np R a
    have hr := emitArms_app X loc fs np R as first jn one fpc nx sc0 ent (j + 1)
    have haD := fun y ↦ drop_of (emitL_drop X loc fs np a y)
    simp only [nSitesA] at h
    simp only [emitArms]
    app_split
end

theorem emitF_drop' (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (x : St), ∃ k ≤ nSites ss, (emitF X loc fs np ss x).sites = x.sites.drop k
  | [], x => ⟨0, Nat.zero_le _, rfl⟩
  | s :: ss, x => by
    have hs := fun y ↦ drop_of (emitS_drop X loc fs np s y)
    have hss := fun y ↦ drop_of (emitF_drop' X loc fs np ss y)
    simp only [emitF, nSites, hss, hs, chainOk_sites, List.drop_drop]
    refine ⟨_, ?_, rfl⟩
    omega

theorem emitF_app (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (R : List Site) :
    ∀ (ss : List Core.Stmt) (x : St), nSites ss ≤ x.sites.length →
      emitF X loc fs np ss (sg (· ++ R) x) = sg (· ++ R) (emitF X loc fs np ss x)
  | [], _, _ => rfl
  | s :: ss, x, h => by
    simp only [nSites] at h
    have h1 : nSitesS s ≤ (chainOk s x).sites.length := by rw [chainOk_sites]; omega
    have h2 : nSites ss ≤ (emitS X loc fs np s (chainOk s x)).sites.length := by
      rw [drop_of (emitS_drop X loc fs np s _), List.length_drop, chainOk_sites]; omega
    simp only [emitF, chainOk_sg, emitS_app X loc fs np R s _ h1, emitF_app X loc fs np R ss _ h2]

end Sg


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

/-- **A block pops at most `nSites` sites**, from the front. -/
theorem emitF_drop (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (ss : List Core.Stmt) (st : St) :
    ∃ k ≤ nSites ss, (emitF X loc fs np ss st).sites = st.sites.drop k :=
  emitF_drop' X loc fs np ss st

/-- **With enough sites, a block never reads past them**: sites appended stay appended. -/
theorem emitF_sites (X : Ctx) (loc : Trie ℕ) (fs np : ℕ) (ss : List Core.Stmt) (st : St) (rest : List Site)
    (h : nSites ss ≤ st.sites.length) :
    emitF X loc fs np ss { st with sites := st.sites ++ rest } =
      { emitF X loc fs np ss st with sites := (emitF X loc fs np ss st).sites ++ rest } :=
  emitF_app X loc fs np rest ss st h

/-- Windows bringing their own sites, from a state with an empty output: the run over their blocks
and their sites reaches `fin` (output and sites aside), its output checked against their code. -/
theorem WinsS.run {X : Ctx} {loc : Trie ℕ} {fs np : ℕ} {ws : List (List Core.Stmt)} {Ws : List (List Site)}
    {cs : List (List OffsetInstruction)} {st fin : St} (h : WinsS X loc fs np ws Ws cs st fin) (h0 : st.out = []) :
    ∃ O, emitF X loc fs np ws.flatten { st with sites := Ws.flatten } = shift O { fin.strip with sites := [] } ∧
      lockstep X cs.flatten O.reverse = true := by
  induction h with
  | nil st =>
    refine ⟨[], ?_, rfl⟩
    cases st
    subst h0
    rfl
  | cons ss W c st r fin ws Ws cs hr hn hs hl _ ih =>
    obtain ⟨O, hO, hL⟩ := ih rfl
    refine ⟨O ++ r.out, ?_, ?_⟩
    · have hsg : sg (· ++ Ws.flatten) r = shift r.out { r.strip with sites := Ws.flatten } := by
        cases r
        simp_all [sg, shift, St.strip]
      rw [List.flatten_cons, emitF_append, List.flatten_cons]
      show emitF X loc fs np ws.flatten (emitF X loc fs np ss (sg (· ++ Ws.flatten) { st with sites := W })) = _
      rw [emitF_app X loc fs np _ ss _ (by rw [hn])]
      rw [hr, hsg, emitF_shift, hO]
      simp only [shift, List.append_assoc]
    · rw [List.flatten_cons, List.reverse_append]
      exact lockstep_append X _ _ _ _ hl hL

/-- **A function checked by windows bringing their own sites**: its code is the emitted code, and
its table obligations are the last window's. -/
theorem emitOk_of_winsS {X : Ctx} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {ws : List (List Core.Stmt)} {Ws : List (List Site)} {cs : List (List OffsetInstruction)} {fin : St}
    (h : WinsS X (locTrieFrom A.locs 0 .nil) A.fs cf.params.length ws Ws cs
      (init cf.params.length X.main A.fp0 []) fin)
    (hb : cf.body = ws.flatten) (hs : A.sites = Ws.flatten) (hc : code = cs.flatten) (hfin : fin.chain = [])
    (htail : fin.tail = false) (hfas : fasOk fin fin.fas = true) :
    emitOk X cf A code = true ∧ (run X cf A).tbl = fin.tbl := by
  obtain ⟨O, hO, hL⟩ := h.run rfl
  have hend : ∀ X loc fs np,
      emitL X loc fs np [] { fin.strip with sites := [] } = { fin.strip with sites := [] } := by
    intro X loc fs np
    simp only [emitL]
    show need (fasOk fin fin.fas) 48 (need (fin.chain.isEmpty && !fin.tail) 45 _) = _
    rw [hfas, hfin, htail]
    rfl
  have hi : init cf.params.length X.main A.fp0 A.sites =
      { init cf.params.length X.main A.fp0 [] with sites := Ws.flatten } := by
    rw [hs]; rfl
  have hrun : run X cf A = shift O { fin.strip with sites := [] } := by
    unfold run
    rw [hb, emitL_eq, hi, hO, emitL_shift, hend]
  refine ⟨?_, by rw [hrun]; rfl⟩
  unfold emitOk emit
  rw [hrun, hc]
  exact hL

end

end LeanVM.Guest.Emit
