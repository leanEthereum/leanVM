/-
  LeanVM.Guest.Emit.EmitK2

  A pack's emitter check in one kernel run: `emitOkK` and the returns', arities' and entry's checks,
  the value cells' trie built once.
-/

module

import LeanVM.Guest.TrieFacts
public import LeanVM.Guest.Emit.EmitK
import Mathlib.Util.CompileInductive
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic

/-!
# The pack's check, for the kernel

`emitOkK2` decides `emitOkK`, `retOk`, `arityOk`, `entryOk` and `cutsOk` (`Emit/Check.lean`) from one run:
the walk and the entry's run of the parameters read their cells through one trie (`mkT`), each cut is
tested at the state of the body's walk where its statements end (`walkCuts`), and the returns' and
arities' checks walk the body on `Core.Stmt.rec` (`retsK`, `aritiesK`) rather than the structural
recursions' `brecOn`. Each part is proved equal to its check, or to give it (`retOkK_eq`,
`arityOk_of_K`, `entryOkT_eq`, `walkCuts_cutsOk`); `emitOkK2_spec` gives the first four, `emitOkK2_cuts`
the cuts'.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-! ## Returns -/

/-- Whether a statement is a `ret`. -/
def isRet : Core.Stmt → Bool
  | .ret _ => true
  | _ => false

/-- `lastRet` on the recursor. -/
def lastRetK (ss : List Core.Stmt) : Bool :=
  List.rec (motive := fun _ ↦ Bool) false
    (fun s ss r ↦ List.casesOn (motive := fun _ ↦ Bool) ss (isRet s) fun _ _ ↦ r) ss

theorem lastRetK_eq : ∀ ss, lastRetK ss = lastRet ss
  | [] => rfl
  | [s] => by cases s <;> rfl
  | s :: t :: ss => by
      show lastRetK (t :: ss) = _
      rw [lastRetK_eq (t :: ss)]
      simp [lastRet]

/-- `retsL n` on the recursor. -/
noncomputable def retsK (n : ℕ) : List Core.Stmt → Bool :=
  Core.Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun vs ↦ Nat.beq vs.length n) true (fun _ _ rs rss ↦ rs && rss) true
    (fun _ _ ra ras ↦ ra && ras)

/-- `retsS n` on the recursor. -/
noncomputable def retsSK (n : ℕ) : Core.Stmt → Bool :=
  Core.Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun vs ↦ Nat.beq vs.length n) true (fun _ _ rs rss ↦ rs && rss) true
    (fun _ _ ra ras ↦ ra && ras)

/-- `retsA n` on the recursor. -/
noncomputable def retsAK (n : ℕ) : List (List Core.Stmt) → Bool :=
  Core.Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun vs ↦ Nat.beq vs.length n) true (fun _ _ rs rss ↦ rs && rss) true
    (fun _ _ ra ras ↦ ra && ras)

mutual
theorem retsK_eq (n : ℕ) : ∀ ss, retsK n ss = retsL n ss
  | [] => by simp only [retsL]; rfl
  | s :: ss => by
      show (retsSK n s && retsK n ss) = _
      rw [retsSK_eq n s, retsK_eq n ss, retsL]

theorem retsSK_eq (n : ℕ) : ∀ s, retsSK n s = retsS n s
  | .atom _ => by simp only [retsS]; rfl
  | .ite _ z m => by
      show (retsK n z && retsK n m) = _
      rw [retsK_eq n z, retsK_eq n m, retsS]
  | .match_ _ arms => by
      show retsAK n arms = _
      rw [retsAK_eq n arms, retsS]
  | .call _ _ _ => by simp only [retsS]; rfl
  | .callIf _ _ _ => by simp only [retsS]; rfl
  | .dispatch _ _ _ _ => by simp only [retsS]; rfl
  | .ret _ => by simp only [retsS]; rfl

theorem retsAK_eq (n : ℕ) : ∀ as, retsAK n as = retsA n as
  | [] => by simp only [retsA]; rfl
  | a :: as => by
      show (retsK n a && retsAK n as) = _
      rw [retsK_eq n a, retsAK_eq n as, retsA]
end

/-- `retOk` on the recursors. -/
noncomputable def retOkK (cf : Core.Fn) (C : Cert) : Bool :=
  lastRetK cf.body && retsK C.nret cf.body && (Nat.blt 0 C.nret || C.post.isEmpty) &&
    (!C.facts.fpOne || Nat.beq C.nret 0)

theorem retOkK_eq (cf : Core.Fn) (C : Cert) : retOkK cf C = retOk cf C := by
  simp only [retOkK, retOk, lastRetK_eq, retsK_eq]

/-! ## Arities

A call's arity is read from the callees' signatures by index (`sigT`, a trie built once per check), not by a pass
over them at each call: the walks below take the test `p` a call runs, and `aritiesK_of` gives `aritiesL` from any
test that implies `sigIs`. -/

/-- The callees' arities by index. -/
noncomputable def sigT (ss : List Sig) : Trie (ℕ × ℕ) :=
  List.rec (motive := fun _ ↦ Trie (ℕ × ℕ)) .nil (fun s _ t ↦ setF (s.nargs, s.nret) indexDepth t s.id) ss

/-- Callee `f` takes `na` arguments and returns `nr` words, by its arities' trie `t`. -/
noncomputable def sigIsT (t : Trie (ℕ × ℕ)) (f : FnId) (na nr : ℕ) : Bool :=
  Option.casesOn (motive := fun _ ↦ Bool) (getF t f) false fun q ↦ Nat.beq q.1 na && Nat.beq q.2 nr

theorem sigT_get : ∀ {ss : List Sig} {f : FnId} {q : ℕ × ℕ}, getF (sigT ss) f = some q →
    ∃ s ∈ ss, s.id = f ∧ s.nargs = q.1 ∧ s.nret = q.2
  | [], _, _, h => by simp [sigT, getF] at h
  | s :: ss, f, q, h => by
    change getF (setF (s.nargs, s.nret) indexDepth (sigT ss) s.id) f = some q at h
    rcases getF_setF h with ⟨rfl, rfl⟩ | h
    · exact ⟨s, List.mem_cons_self, rfl, rfl, rfl⟩
    · obtain ⟨s', hm, he⟩ := sigT_get h
      exact ⟨s', List.mem_cons_of_mem _ hm, he⟩

theorem sigIs_of_T {ss : List Sig} {f : FnId} {na nr : ℕ} (h : sigIsT (sigT ss) f na nr = true) :
    sigIs ss f na nr = true := by
  unfold sigIsT at h
  cases hq : getF (sigT ss) f with
  | none => rw [hq] at h; cases h
  | some q =>
    rw [hq] at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨s, hm, hi, ha, hr⟩ := sigT_get hq
    exact List.any_eq_true.mpr ⟨s, hm, by simp [hi, ha, hr, h.1, h.2]⟩

section Arities

variable (p : FnId → ℕ → ℕ → Bool)

/-- Every callee of a dispatch passes `p`: `List.all` on the recursor. -/
def allSigK (na nr : ℕ) (fs : List FnId) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun f _ r ↦ p f na nr && r) fs

/-- `aritiesL`, each call tested by `p`, on the recursor. -/
noncomputable def aritiesK : List Core.Stmt → Bool :=
  Core.Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra)
    (fun f args rets ↦ p f args.length rets.length) (fun _ f args ↦ p f args.length 0)
    (fun _ fs args rets ↦ allSigK p args.length rets.length fs) (fun _ ↦ true) true
    (fun _ _ rs rss ↦ rs && rss) true (fun _ _ ra ras ↦ ra && ras)

/-- `aritiesS`, each call tested by `p`, on the recursor. -/
noncomputable def aritiesSK : Core.Stmt → Bool :=
  Core.Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra)
    (fun f args rets ↦ p f args.length rets.length) (fun _ f args ↦ p f args.length 0)
    (fun _ fs args rets ↦ allSigK p args.length rets.length fs) (fun _ ↦ true) true
    (fun _ _ rs rss ↦ rs && rss) true (fun _ _ ra ras ↦ ra && ras)

/-- `aritiesA`, each call tested by `p`, on the recursor. -/
noncomputable def aritiesAK : List (List Core.Stmt) → Bool :=
  Core.Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra)
    (fun f args rets ↦ p f args.length rets.length) (fun _ f args ↦ p f args.length 0)
    (fun _ fs args rets ↦ allSigK p args.length rets.length fs) (fun _ ↦ true) true
    (fun _ _ rs rss ↦ rs && rss) true (fun _ _ ra ras ↦ ra && ras)

end Arities

section ArityOf

variable {p : FnId → ℕ → ℕ → Bool} {ss : List Sig}

theorem allSigK_of (hp : ∀ f na nr, p f na nr = true → sigIs ss f na nr = true) (na nr : ℕ) :
    ∀ fs, allSigK p na nr fs = true → (fs.all fun f ↦ sigIs ss f na nr) = true
  | [], _ => rfl
  | f :: fs, h => by
      change (p f na nr && allSigK p na nr fs) = true at h
      rw [Bool.and_eq_true] at h
      rw [List.all_cons, hp _ _ _ h.1, allSigK_of hp na nr fs h.2]
      rfl

mutual
theorem aritiesK_of (hp : ∀ f na nr, p f na nr = true → sigIs ss f na nr = true) :
    ∀ b, aritiesK p b = true → aritiesL ss b = true
  | [], _ => by simp only [aritiesL]
  | s :: b, h => by
      change (aritiesSK p s && aritiesK p b) = true at h
      rw [Bool.and_eq_true] at h
      rw [aritiesL, aritiesSK_of hp s h.1, aritiesK_of hp b h.2]
      rfl

theorem aritiesSK_of (hp : ∀ f na nr, p f na nr = true → sigIs ss f na nr = true) :
    ∀ s, aritiesSK p s = true → aritiesS ss s = true
  | .atom _, _ => by simp only [aritiesS]
  | .ite _ z m, h => by
      change (aritiesK p z && aritiesK p m) = true at h
      rw [Bool.and_eq_true] at h
      rw [aritiesS, aritiesK_of hp z h.1, aritiesK_of hp m h.2]
      rfl
  | .match_ _ arms, h => by
      rw [aritiesS]
      exact aritiesAK_of hp arms h
  | .call _ _ _, h => by
      rw [aritiesS]
      exact hp _ _ _ h
  | .callIf _ _ _, h => by
      rw [aritiesS]
      exact hp _ _ _ h
  | .dispatch _ fs _ _, h => by
      rw [aritiesS]
      exact allSigK_of hp _ _ fs h
  | .ret _, _ => by simp only [aritiesS]

theorem aritiesAK_of (hp : ∀ f na nr, p f na nr = true → sigIs ss f na nr = true) :
    ∀ as, aritiesAK p as = true → aritiesA ss as = true
  | [], _ => by simp only [aritiesA]
  | a :: as, h => by
      change (aritiesK p a && aritiesAK p as) = true at h
      rw [Bool.and_eq_true] at h
      rw [aritiesA, aritiesK_of hp a h.1, aritiesAK_of hp as h.2]
      rfl
end

end ArityOf

/-- `arityOk`, each call's arity read from the callees' trie. -/
noncomputable def arityOkK (cf : Core.Fn) (ss : List Sig) : Bool := aritiesK (sigIsT (sigT ss)) cf.body

theorem arityOk_of_K {cf : Core.Fn} {ss : List Sig} (h : arityOkK cf ss = true) : arityOk cf ss = true :=
  aritiesK_of (fun _ _ _ ↦ sigIs_of_T) cf.body h

/-! ## The entry -/

/-- `runAt` over a cell function, on the recursor. -/
def runAtK (cl : Core.V → ℕ) (base : ℕ) (vs : List Core.V) : Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true) (fun v _ r b ↦ Nat.beq (cl v) b && r (Nat.succ b)) vs base

theorem runAtK_eq (loc : Trie ℕ) : ∀ (vs : List Core.V) (base : ℕ), runAtK (cellOf loc) base vs = runAt loc base vs
  | [], _ => by simp only [runAt]; rfl
  | v :: vs, base => by
      show (Nat.beq (cellOf loc v) base && runAtK (cellOf loc) (Nat.succ base) vs) = _
      rw [runAtK_eq loc vs, runAt, beq_eq_nat_beq]

/-- Every cell below `2 ^ indexDepth`, on the recursor. -/
def cellsBelowK (cs : List ℕ) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun c _ r ↦ Nat.blt (Nat.succ c) 1048576 && r) cs

theorem cellsBelowK_eq : ∀ cs, cellsBelowK cs = cs.all fun c ↦ Nat.blt (c + 1) (2 ^ indexDepth)
  | [] => rfl
  | c :: cs => by
      show (Nat.blt (Nat.succ c) 1048576 && cellsBelowK cs) = _
      rw [cellsBelowK_eq cs, List.all_cons]
      rfl

/-- `entryOk`, the parameters' cells read through the cell function `cl`. -/
noncomputable def entryOkT (cf : Core.Fn) (C : Cert) (A : Choices) (cl : Core.V → ℕ) : Bool :=
  Nat.blt C.locs.length 1048576 && cellsBelowK C.locs && runAtK cl 2 cf.params &&
    (Nat.beq A.fp0 0 || (match (Exec.envOf C.facts.env).get A.fp0 with
      | some (.fpg 0) => true
      | _ => false))

/-- `entryOkT` but the cells' bounds, which `CellsOk` gives. -/
noncomputable def entryOkR (cf : Core.Fn) (C : Cert) (A : Choices) (cl : Core.V → ℕ) : Bool :=
  runAtK cl 2 cf.params &&
    (Nat.beq A.fp0 0 || (match (Exec.envOf C.facts.env).get A.fp0 with
      | some (.fpg 0) => true
      | _ => false))

theorem entryOkT_of_R {cf : Core.Fn} {C : Cert} {A : Choices} {cl : Core.V → ℕ}
    (hn : C.locs.length < 2 ^ indexDepth) (hc : ∀ c ∈ C.locs, c + 1 < 2 ^ indexDepth)
    (h : entryOkR cf C A cl = true) : entryOkT cf C A cl = true := by
  have h1 : Nat.blt C.locs.length 1048576 = true := Nat.blt_eq.mpr (lt_of_lt_of_eq hn rfl)
  have h2 : cellsBelowK C.locs = true := by
    rw [cellsBelowK_eq, List.all_eq_true]
    exact fun c hm ↦ Nat.blt_eq.mpr (hc c hm)
  simp only [entryOkR, Bool.and_eq_true] at h
  simp only [entryOkT, h1, h2, h.1, h.2, Bool.and_self]

theorem entryOkT_eq (cf : Core.Fn) (C : Cert) (A : Choices) (h : C.locs.length < 2 ^ indexDepth) :
    entryOkT cf C A (cellOf (mkT indexDepth C.locs)) = entryOk cf C A := by
  simp only [entryOkT, entryOk, cellsBelowK_eq, cellOf_mkT h, runAtK_eq]
  rfl

/-! ## The cuts -/

/-- **The cuts at a top-level statement**: those of `cs` starting at statement `i` (`Cut.start`), each
tested on the state `st` there (`cutEnd`), and the cuts after them; `cs` in order of their start,
the first one left starting past `i`. -/
noncomputable def cutsHere (i : ℕ) (st : St) : List Check.Cut → Bool × List Check.Cut :=
  List.rec (motive := fun _ ↦ Bool × List Check.Cut) (true, [])
    (fun c cs r ↦ Bool.rec (Nat.blt i c.start, c :: cs) (cutEnd c.J st && r.1, r.2) (Nat.beq c.start i))

/-- Each cut `cutsHere` passes starts at `i` and passes its test there, or is left for later. -/
theorem cutsHere_mem {i : ℕ} {st : St} : ∀ {cs : List Check.Cut}, (cutsHere i st cs).1 = true →
    ∀ c ∈ cs, (c.start = i ∧ cutEnd c.J st = true) ∨ c ∈ (cutsHere i st cs).2
  | [], _ => fun _ hc ↦ absurd hc List.not_mem_nil
  | c :: cs, h => by
    have e : cutsHere i st (c :: cs) = Bool.rec (Nat.blt i c.start, c :: cs)
        (cutEnd c.J st && (cutsHere i st cs).1, (cutsHere i st cs).2) (Nat.beq c.start i) := rfl
    rw [e] at h ⊢
    intro d hd
    cases hb : Nat.beq c.start i with
    | false => exact Or.inr hd
    | true =>
      rw [hb] at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Or.inl ⟨Nat.eq_of_beq_eq_true hb, h.1⟩
      · exact cutsHere_mem h.2 d hd

/-- A block's end changes nothing in a state whose cut test passes. -/
theorem lNil_of_cutEnd {J : ℕ} {st : St} (h : cutEnd J st = true) : lNil st = st := by
  simp only [cutEnd, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
  simp only [lNil, need, h1, h2, h3, Bool.and_self, Bool.cond_true]

/-- **The body's walk with the cuts' tests**: `walkL`, the cuts `cs` (in order of their start) tested
at the top-level states their statements end in (`cutsHere`), from statement `i`, the verdict so far
`ok`, so that `cutsOk` needs no second walk of each cut's statements. -/
noncomputable def walkCuts (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) :
    List Core.Stmt → ℕ → List Check.Cut → Bool → St → St × Bool :=
  List.rec (motive := fun _ ↦ ℕ → List Check.Cut → Bool → St → St × Bool)
    (fun i cs ok st ↦ (lNil st, ok && (cutsHere i st cs).1 && (cutsHere i st cs).2.isEmpty))
    (fun s _ r i cs ok st ↦ bseqK (ok && (cutsHere i st cs).1) fun ok' ↦
      r (Nat.succ i) (cutsHere i st cs).2 ok' (walkS X cl fs np s (chainOk s (forceS st))))

/-- `walkCuts`' state is `walkL`'s. -/
theorem walkCuts_fst (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (i : ℕ) (cs : List Check.Cut) (ok : Bool) (st : St),
      (walkCuts X cl fs np ss i cs ok st).1 = walkL X cl fs np ss st
  | [], _, _, _, _ => rfl
  | s :: ss, i, cs, ok, st => by
    show (bseqK (ok && (cutsHere i st cs).1) fun ok' ↦ walkCuts X cl fs np ss (Nat.succ i) (cutsHere i st cs).2 ok'
      (walkS X cl fs np s (chainOk s (forceS st)))).1 = walkL X cl fs np ss (walkS X cl fs np s (chainOk s (forceS st)))
    simp only [bseqK_eq]
    exact walkCuts_fst X cl fs np ss _ _ _ _

/-- **`walkCuts`' tests are sound**: passing, each cut of `cs` starts at statement `i` or later, and
its test passes on the walk of the statements from `i` to its start. -/
theorem walkCuts_cuts (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (i : ℕ) (cs : List Check.Cut) (ok : Bool) (st : St),
      (walkCuts X cl fs np ss i cs ok st).2 = true →
        ok = true ∧ ∀ c ∈ cs, i ≤ c.start ∧ cutEnd c.J (walkL X cl fs np (ss.take (c.start - i)) st) = true
  | [], i, cs, ok, st, h => by
    change (ok && (cutsHere i st cs).1 && (cutsHere i st cs).2.isEmpty) = true at h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hok, hb⟩, he⟩ := h
    refine ⟨hok, fun c hc ↦ ?_⟩
    rcases cutsHere_mem hb c hc with ⟨hs, hce⟩ | hr
    · refine ⟨hs.ge, ?_⟩
      rw [List.take_nil]
      show cutEnd c.J (lNil st) = true
      rw [lNil_of_cutEnd hce]
      exact hce
    · rw [he] at hr
      exact absurd hr List.not_mem_nil
  | s :: ss, i, cs, ok, st, h => by
    change (bseqK (ok && (cutsHere i st cs).1) fun ok' ↦ walkCuts X cl fs np ss (Nat.succ i) (cutsHere i st cs).2 ok'
      (walkS X cl fs np s (chainOk s (forceS st)))).2 = true at h
    simp only [bseqK_eq] at h
    obtain ⟨hok, hrest⟩ := walkCuts_cuts X cl fs np ss _ _ _ _ h
    rw [Bool.and_eq_true] at hok
    refine ⟨hok.1, fun c hc ↦ ?_⟩
    rcases cutsHere_mem hok.2 c hc with ⟨hs, hce⟩ | hr
    · refine ⟨hs.ge, ?_⟩
      rw [hs, Nat.sub_self, List.take_zero]
      show cutEnd c.J (lNil st) = true
      rw [lNil_of_cutEnd hce]
      exact hce
    · obtain ⟨hle, hce⟩ := hrest c hr
      refine ⟨Nat.le_of_succ_le hle, ?_⟩
      rw [show c.start - i = (c.start - Nat.succ i) + 1 by omega, List.take_succ_cons]
      exact hce

/-- **The cuts' offsets from the walk**: `walkCuts`' tests passing on the body from the entry give
`cutsOk`. -/
theorem walkCuts_cutsOk (X : Ctx) (cf : Core.Fn) (A : Choices) (h : A.locs.length < 2 ^ indexDepth)
    (hc : (walkCuts X (cellOf (mkT indexDepth A.locs)) A.fs cf.params.length cf.body 0 X.cuts true
      (init cf.params.length X.main A.fp0 A.sites)).2 = true) : cutsOk X cf A = true := by
  rw [cellOf_mkT h] at hc
  obtain ⟨-, hall⟩ := walkCuts_cuts X _ _ _ _ _ _ _ _ hc
  refine List.all_eq_true.mpr fun c hc' ↦ ?_
  obtain ⟨-, he⟩ := hall c hc'
  rwa [Nat.sub_zero, walkL_eq] at he

/-! ## The pack's check -/

/-- **A pack's emitter check in one run**: `emitOkK`'s and the cuts' on one walk (`walkCuts`), and the
returns', arities' and entry's checks, the value cells' trie built once. -/
noncomputable def emitOkK2 (X : Ctx) (jt : Trie ℕ) (cf : Core.Fn) (A : Choices) (code : List OffsetInstruction)
    (fresh : Bool) (C : Cert) (ss : List Sig) : Bool :=
  Nat.blt A.locs.length 1048576 &&
    (fun cl : Core.V → ℕ ↦
      (fun q : St × Bool ↦ finalOk X jt code fresh q.1 && q.2)
          (walkCuts X cl A.fs cf.params.length cf.body 0 X.cuts true (init cf.params.length X.main A.fp0 A.sites)) &&
        retOkK cf C && arityOkK cf ss && entryOkT cf C A cl) (cellOf (mkT indexDepth A.locs))

/-- The walk's part of a pack's check: the cells' bound and `finalOk` of the body's walk. -/
theorem emitOkK2_final {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {fresh : Bool} {C : Cert} {ss : List Sig} (h : emitOkK2 X jt cf A code fresh C ss = true) :
    Nat.blt A.locs.length 1048576 = true ∧ finalOk X jt code fresh (walkL X (cellOf (mkT indexDepth A.locs)) A.fs
      cf.params.length cf.body (init cf.params.length X.main A.fp0 A.sites)) = true := by
  simp only [emitOkK2, Bool.and_eq_true, walkCuts_fst] at h
  exact ⟨h.1, h.2.1.1.1.1⟩

theorem emitOkK2_spec {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {fresh : Bool} {C : Cert} {ss : List Sig} (h : emitOkK2 X jt cf A code fresh C ss = true)
    (hl : A.locs = C.locs) :
    emitOkK X jt cf A code fresh = true ∧ retOk cf C = true ∧ arityOk cf ss = true ∧ entryOk cf C A = true := by
  obtain ⟨hn, hw⟩ := emitOkK2_final h
  simp only [emitOkK2, Bool.and_eq_true] at h
  obtain ⟨-, ⟨⟨⟨-, h2⟩, h3⟩, h4⟩⟩ := h
  have hl' : A.locs.length < 2 ^ indexDepth := by
    have := Nat.blt_eq.mp hn
    unfold indexDepth
    omega
  refine ⟨?_, by rwa [retOkK_eq] at h2, arityOk_of_K h3, ?_⟩
  · simp only [emitOkK, Bool.and_eq_true]
    exact ⟨hn, hw⟩
  · rw [hl] at h4 hl'
    rwa [entryOkT_eq _ _ _ hl'] at h4

/-- **The cuts' offsets from a pack's check**: `emitOkK2` tests `cutsOk` on its walk. -/
theorem emitOkK2_cuts {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {fresh : Bool} {C : Cert} {ss : List Sig} (h : emitOkK2 X jt cf A code fresh C ss = true) :
    cutsOk X cf A = true := by
  simp only [emitOkK2, Bool.and_eq_true] at h
  obtain ⟨hn, ⟨⟨⟨⟨-, h5⟩, -⟩, -⟩, -⟩⟩ := h
  have hl : A.locs.length < 2 ^ indexDepth := by
    have := Nat.blt_eq.mp hn
    unfold indexDepth
    omega
  exact walkCuts_cutsOk _ _ _ hl h5

end
end LeanVM.Guest.Emit
