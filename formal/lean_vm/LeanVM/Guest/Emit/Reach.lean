/-
  LeanVM.Guest.Emit.Reach

  The run of a function reaches each `KECCAK` atom of its path at the pc the emitter put its
  instruction at, the `m`-th `KECCAK` of its code.
-/

module

public import LeanVM.Guest.Emit.SoundGlue
public import LeanVM.Guest.Located.AtomPath
public import LeanVM.Guest.Emit.CtlSim
import LeanVM.Parameters.Field
import LeanVM.Parameters.Generator
import LeanVM.Guest.Emit.AtomSim
import LeanVM.Guest.Emit.CallSim
import LeanVM.Guest.SoundBase

/-!
# Reaching an atom

* **Counting** (`kn_emitS`, `kn_emitL`, `kn_emitArms`): every statement emits one `KECCAK` per
  `KECCAK` atom it holds and no other, unless it emits a failure (`KN`).
* **Prefixes** (`prefix_reach`): from a state the run simulates, the statements of a prefix
  each followed (`topOk`), the run reaches the state past them; a `match`'s arm taken
  (`arm_reach`) is entered at its start.
* **The atom** (`reach_of_emit`): under `RunSound`'s hypotheses, the run of function `j` from its
  entry reaches a `KECCAK` atom of its path at `pcAt j p`, where the code holds its instruction.
-/

namespace LeanVM.Guest.EmitFacts

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
  LeanVM.Guest.Local LeanVM.Guest.Emit LeanVM.Guest.Located

@[expose] public section

/-! ## Counting the emitted `KECCAK`s -/

/-- An emitted `KECCAK`. -/
def kOne : EInstr → ℕ
  | .keccak .. => 1
  | _ => 0

/-- The emitted `KECCAK`s of a list. -/
def kcE (l : List EInstr) : ℕ := (l.map kOne).sum

theorem kcE_append (a b : List EInstr) : kcE (a ++ b) = kcE a + kcE b := by
  simp [kcE, List.map_append, List.sum_append]

/-- **`st'` adds `n` `KECCAK`s to `st`'s output**, or a failure. -/
def KN (n : ℕ) (st st' : Emit.St) : Prop :=
  ∃ new, st'.out = new ++ st.out ∧ (kcE new = n ∨ ∃ w, EInstr.fail w ∈ new)

namespace KN

theorem refl (st : Emit.St) : KN 0 st st := ⟨[], rfl, .inl rfl⟩

theorem trans {a b : ℕ} {s1 s2 s3 : Emit.St} (h1 : KN a s1 s2) (h2 : KN b s2 s3) : KN (a + b) s1 s3 := by
  obtain ⟨n1, o1, c1⟩ := h1
  obtain ⟨n2, o2, c2⟩ := h2
  refine ⟨n2 ++ n1, by rw [o2, o1, List.append_assoc], ?_⟩
  rcases c1 with c1 | ⟨w, hw⟩
  · rcases c2 with c2 | ⟨w, hw⟩
    · exact .inl (by rw [kcE_append, c1, c2, Nat.add_comm])
    · exact .inr ⟨w, List.mem_append_left _ hw⟩
  · exact .inr ⟨w, List.mem_append_right _ hw⟩

theorem cast {a b : ℕ} {st st' : Emit.St} (h : KN a st st') (e : a = b) : KN b st st' := e ▸ h

theorem out {n : ℕ} {st t t' : Emit.St} (h : KN n st t) (ho : t'.out = t.out) : KN n st t' := by
  obtain ⟨new, o, c⟩ := h
  exact ⟨new, by rw [ho, o], c⟩

theorem keep {n : ℕ} {st t t' : Emit.St} (h : KN n st t) (hk : Keeps t t') : KN n st t' := h.out hk.1

theorem withSc {n : ℕ} {st t : Emit.St} (h : KN n st t) (sc : Scope) : KN n st { t with sc := sc } := h.out rfl

theorem put0 {n : ℕ} {st t : Emit.St} (h : KN n st t) (i : EInstr) (hi : kOne i = 0 := by rfl) :
    KN n st (put i t) :=
  (h.trans ⟨[i], by rw [put_out]; rfl, .inl (by simp [kcE, hi])⟩).cast (Nat.add_zero n)

theorem push0 {n : ℕ} {st t : Emit.St} (h : KN n st t) (i : EInstr) (hi : kOne i = 0 := by rfl) :
    KN n st (push i t) :=
  (h.trans ⟨[i], rfl, .inl (by simp [kcE, hi])⟩).cast (Nat.add_zero n)

/-- A failure pushed: any count. -/
theorem fail {n m : ℕ} {st t : Emit.St} (h : KN m st t) (w : ℕ) : KN n st (push (.fail w) t) := by
  obtain ⟨new, o, -⟩ := h
  exact ⟨.fail w :: new, by simp [push, o], .inr ⟨w, List.mem_cons_self⟩⟩

theorem need {n : ℕ} {st t : Emit.St} (h : KN n st t) (b : Bool) (w : ℕ) : KN n st (Emit.need b w t) := by
  cases b
  · exact h.fail w
  · exact h

theorem cond {n : ℕ} {st a b : Emit.St} {c : Bool} (ha : KN n st a) (hb : KN n st b) :
    KN n st (bif c then a else b) := by
  cases c
  · exact hb
  · exact ha

/-- With no failure after it, the count is exact. -/
theorem exact {n : ℕ} {E : Env} {st st' fin : Emit.St} (h : KN n st st') (hg : Grows st' fin) (hA : Agrees E fin) :
    ∃ new, st'.out = new ++ st.out ∧ kcE new = n := by
  obtain ⟨new, o, c⟩ := h
  refine ⟨new, o, c.resolve_right fun ⟨w, hw⟩ ↦ hA.no_fail w ?_⟩
  obtain ⟨m, hm, -⟩ := hg
  rw [hm, o]
  exact List.mem_append_right _ (List.mem_append_left _ hw)

end KN

theorem kn_keeps {st st' : Emit.St} (h : Keeps st st') : KN 0 st st' := (KN.refl st).keep h

theorem kn_setConst (u : Bool) (c k0 k1 : ℕ) (st : Emit.St) : KN 0 st (setConst u c k0 k1 st) :=
  ((KN.refl st).put0 _).keep (keeps_fileUnless _ _ _ _)

theorem kn_emitFa (X : Emit.Ctx) (src k p : ℕ) (st : Emit.St) : KN 0 st (emitFa X src k p st) := by
  unfold emitFa
  split
  · dsimp only
    exact ((((KN.refl st).need _ 19).put0 _).keep (keeps_setAvail _ _ _)).withSc _
  · exact (KN.refl st).fail 19

theorem kn_plumb1 (X : Emit.Ctx) (p : Plumb) (st : Emit.St) : KN 0 st (plumb1 X p st) := by
  cases p with
  | const c k0 k1 => exact kn_setConst false c k0 k1 st
  | gp c e => exact ((KN.refl st).put0 _).keep (keeps_setAvail _ _ _)
  | selfFp q o =>
    simp only [plumb1]
    exact ((((KN.refl st).keep (keeps_freshW q st)).put0 _).put0 _).withSc _
  | fa src k p => exact kn_emitFa X src k p st

theorem kn_plumbs (X : Emit.Ctx) : ∀ (ps : List Plumb) (st : Emit.St), KN 0 st (plumbs X ps st)
  | [], st => KN.refl st
  | p :: ps, st => ((kn_plumb1 X p st).trans (kn_plumbs X ps (plumb1 X p st))).cast rfl

theorem kn_plumbsS (X : Emit.Ctx) (ps : List Plumb) (st : Emit.St) : KN 0 st (plumbsS X ps st) :=
  (kn_plumbs X ps st).need _ _

theorem kn_derefsFrom (nfp : ℕ) : ∀ (o : ℕ) (cs : List ℕ) (st : Emit.St), KN 0 st (derefsFrom nfp o cs st)
  | _, [], st => KN.refl st
  | o, _ :: cs, st => (((KN.refl st).put0 _).trans (kn_derefsFrom nfp (o + 1) cs _)).cast rfl

theorem kn_storesNext (nfp fs : ℕ) : ∀ (o : ℕ) (as : List ℕ) (st : Emit.St), KN 0 st (storesNext nfp fs o as st)
  | _, [], st => KN.refl st
  | o, a :: as, st => by
    unfold storesNext
    cases Nat.beq a (Nat.add fs o)
    · exact (((KN.refl st).put0 _).trans (kn_storesNext nfp fs (o + 1) as _)).cast rfl
    · exact kn_storesNext nfp fs (o + 1) as _

theorem kn_retCopies (one : ℕ) : ∀ (o : ℕ) (cs : List ℕ) (st : Emit.St), KN 0 st (retCopies one o cs st)
  | _, [], st => KN.refl st
  | o, c :: cs, st => by
    unfold retCopies
    cases Nat.beq c o
    · exact ((((KN.refl st).need _ _).put0 _).trans (kn_retCopies one (o + 1) cs _)).cast rfl
    · exact kn_retCopies one (o + 1) cs _

theorem kn_emitKeccak (msgs : List ℕ) (tok : ℕ) (outs : List ℕ) (imm : ℕ)
    (f : LeanVM.Semantics.KeccakFlags) (st : Emit.St) : KN 1 st (emitKeccak msgs tok outs imm f st) := by
  unfold emitKeccak
  split
  · refine KN.cond ?_ ((KN.refl st).fail 20)
    exact ⟨[_], by rw [put_out]; rfl, .inl rfl⟩
  · exact (KN.refl st).fail 20

theorem kn_putArith (u : Bool) (d : ℕ) (i : EInstr) (hi : kOne i = 0) (st : Emit.St) : KN 0 st (putArith u d i st) :=
  KN.cond ((KN.refl st).put0 i hi) (((KN.refl st).put0 i hi).keep (keeps_fileUnless u d i _))

theorem kn_fileFa (p fpc r0 : ℕ) (st : Emit.St) : KN 0 st (fileFa p fpc r0 st) := by
  unfold fileFa
  split
  · exact (KN.refl st).need _ _
  · exact (KN.refl st).out rfl

theorem kn_emitAtom (X : Emit.Ctx) (loc : Trie ℕ) (s : Site) (a : Core.Atom) (st : Emit.St) :
    KN (nKAtom a) st (emitAtom X loc s a st) := by
  cases a with
  | const d x =>
    simp only [emitAtom]
    exact KN.cond ((KN.refl st).need _ _) (kn_setConst _ _ _ _ _)
  | add d a b =>
    simp only [emitAtom]
    exact KN.cond ((KN.refl st).need _ _) (kn_putArith _ _ _ rfl _)
  | mul d a b =>
    simp only [emitAtom]
    exact KN.cond ((KN.refl st).need _ _) (kn_putArith _ _ _ rfl _)
  | copy d s' =>
    simp only [emitAtom]
    exact KN.cond (KN.refl st) ((((KN.refl st).need _ _).put0 _).keep (keeps_copyBnd _ _ _))
  | load d p off =>
    simp only [emitAtom]
    refine KN.cond ((KN.refl st).need _ _) (KN.cond ?_ ((KN.refl st).put0 _))
    split
    · exact (KN.refl st).put0 _
    · exact (KN.refl st).fail _
  | assertEq a b => exact ((KN.refl st).need _ _).put0 _
  | assertNe x i p =>
    simp only [emitAtom]
    exact (KN.cond (((KN.refl st).put0 _).put0 _) (((KN.refl st).put0 _).push0 _)).keep (keeps_setAvail _ _ _)
  | rangeCheck x y t1 t2 k =>
    simp only [emitAtom]
    exact (((((KN.refl st).put0 _).put0 _).put0 _).keep (keeps_setAvail _ _ _)).keep (keeps_fileRange _ _ _ _)
  | assertInK => exact ((KN.refl st).need _ _).put0 _
  | keccak => exact kn_emitKeccak _ _ _ _ _ _
  | frameAddr p run =>
    simp only [emitAtom]
    split
    · exact KN.cond (kn_fileFa _ _ _ _) ((KN.refl st).fail _)
    · exact (KN.refl st).fail _
  | hint h => exact kn_keeps (keeps_hintW _ _ _)
  | touch => exact (KN.refl st).put0 _

theorem kn_emitCall (form : ℕ) (f : FnId) (nfp en oc : ℕ) (args rets : List ℕ) (st : Emit.St) :
    KN 0 st (emitCall form f nfp en oc args rets st) := by
  have hZ := ((((KN.refl st).need (has oc) 51).put0 (.set en (.entry f))).keep (keeps_freshW nfp _)).trans
    (kn_derefsFrom nfp 2 args _)
  have hY : KN 0 st ((fun st ↦ bif Nat.beq (Nat.land form 1) 1 then put (.deref nfp (Nat.add 2 args.length) nfp .cell) st
      else st) (derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st))))) :=
    KN.cond (hZ.put0 _) hZ
  have hX := KN.cond (c := Nat.beq (Nat.land form 2) 2) ((hY.put0 (.deref nfp 1 1 .cell)).put0 (.deref nfp 0 0 .cell))
    ((hY.put0 (.deref nfp 1 0 .fp)).put0 (.deref nfp 0 0 .pc))
  exact (hX.put0 (.jump oc en nfp)).trans (kn_derefsFrom nfp (Nat.add 2 args.length) rets _)

theorem kn_emitTail (X : Emit.Ctx) (fs : ℕ) (f : FnId) (mid : List Plumb) (scale nfp en fpc oc : ℕ)
    (args : List ℕ) (st : Emit.St) : KN 0 st (emitTail X fs f mid scale nfp en fpc oc args st) := by
  have hZ := (((((KN.refl st).need (fpOk X st.sc fpc && has oc) 60).put0 (.set scale (.gp fs))).put0
    (.mul fpc scale nfp)).trans (kn_plumbs X mid _) |>.put0 (.set en (.entry f))).trans
    (kn_storesNext nfp fs 2 args _)
  have hY := KN.cond (c := Nat.beq nfp (Nat.add fs (Nat.add 2 args.length))) hZ
    (hZ.put0 (.deref nfp (Nat.add 2 args.length) nfp .cell))
  exact ((hY.put0 (.deref nfp 1 1 .cell)).put0 (.deref nfp 0 0 .cell)).put0 (.jump oc en nfp)

theorem kn_emitDispatch (xc : ℕ) (fs : List FnId) (first nfp jn en one tJ : ℕ) (args rets : List ℕ)
    (st : Emit.St) : KN 0 st (emitDispatch xc fs first nfp jn en one tJ args rets st) := by
  have hZ := (((KN.refl st).need (holds st.sc one 1) 70).keep (keeps_freshW nfp _)).trans
    (kn_derefsFrom nfp 2 args _)
  have hY := ((((hZ.put0 (.deref nfp 1 0 .fp)).put0 (.set jn (.pc tJ))).put0 (.deref nfp 0 jn .cell)).put0
    (.slot xc first en)).put0 (.jump one en nfp)
  simp only [emitDispatch]
  refine KN.trans (a := 0) (b := 0) ?_ (kn_derefsFrom _ _ _ _)
  exact (hY.need _ 71).out rfl

theorem kn_chainOk (s : Core.Stmt) (st : Emit.St) : KN 0 st (Emit.chainOk s st) := by
  unfold Emit.chainOk
  split
  · exact (KN.refl st).need _ _
  · exact ((KN.refl st).out (t' := { st with tail := false }) rfl).need _ _
  · exact (KN.refl st).need _ _

theorem kn_pop {st : Emit.St} {s : Site} {st0 : Emit.St} (h : pop st = (s, st0)) : KN 0 st st0 := by
  have := keeps_pop st
  rw [h] at this
  exact kn_keeps this

mutual
theorem kn_emitL (X : Emit.Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (st : Emit.St), KN (nKL ss) st (emitL X loc fs np ss st)
  | [], st => ((KN.refl st).need _ _).need _ _
  | s :: ss, st => (((kn_chainOk s st).trans (kn_emitS X loc fs np s _)).trans (kn_emitL X loc fs np ss _)).cast
      (by simp [nKL])

theorem kn_emitS (X : Emit.Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (s : Core.Stmt) (st : Emit.St), KN (nKS s) st (emitS X loc fs np s st)
  | .atom a, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    exact (((kn_pop hp).trans (kn_plumbs X _ _)).trans (kn_emitAtom _ _ _ _ _)).cast (by simp [nKS])
  | .ite c z n, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    dsimp only
    have h1 := ((kn_pop hp).trans (kn_plumbsS X s.pre st0)).cast (Nat.add_zero 0)
    generalize plumbsS X s.pre st0 = st1 at h1 ⊢
    cases hc : s.cells with
    | nil => dsimp only; exact h1.fail _
    | cons bd cs =>
      cases cs with
      | nil => dsimp only; exact h1.fail _
      | cons fp cs =>
      cases ht : s.tgts with
      | nil => dsimp only; exact h1.fail _
      | cons tB ts =>
        dsimp only
        have h2 := ((h1.need (fpOk X st1.sc fp) 30).put0 (.set bd (.pc tB))).put0 (.jump (cellOf loc c) bd fp)
        generalize put (.jump (cellOf loc c) bd fp) (put (.set bd (.pc tB)) (need (fpOk X st1.sc fp) 30 st1)) = st2 at h2 ⊢
        have hA := ((h2.keep (keeps_open1 st2)).trans (kn_emitL X loc fs np z (open1 st2))).keep
          (keeps_nest st2 _)
        generalize nest st2 (emitL X loc fs np z (open1 st2)) = sA at hA ⊢
        cases hn : n.isEmpty with
        | true =>
          obtain rfl : n = [] := List.isEmpty_iff.mp hn
          dsimp only
          exact ((hA.need _ _).keep (keeps_join2 _ _ _)).cast (by simp [nKS, nKL])
        | false =>
          cases cs with
          | nil => dsimp only; exact hA.fail _
          | cons ed cs' =>
            cases cs' with
            | nil => dsimp only; exact hA.fail _
            | cons one cs'' =>
            cases ts with
            | nil => dsimp only; exact hA.fail _
            | cons tJ ts' =>
              dsimp only
              have hA' := ((hA.need (holds st1.sc one 1) 35).put0 (.set ed (.pc tJ))).put0 (.jump one ed fp)
              generalize put (.jump one ed fp) (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 sA)) = sA' at hA' ⊢
              have hF := (hA'.need (Nat.beq sA'.pc tB) 31).keep (keeps_fork st1.sc st2 _)
              generalize fork st1.sc st2 (need (Nat.beq sA'.pc tB) 31 sA') = sF at hF ⊢
              have hB := ((hF.keep (keeps_open1 sF)).trans (kn_emitL X loc fs np n (open1 sF))).keep
                (keeps_nest sF _)
              exact ((hB.need _ _).keep (keeps_join2 _ _ _)).cast (by simp [nKS])
  | .match_ x arms, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    dsimp only
    have h1 := ((kn_pop hp).trans (kn_plumbsS X s.pre st0)).cast (Nat.add_zero 0)
    generalize plumbsS X s.pre st0 = st1 at h1 ⊢
    have hhead : ∀ v, (bif Nat.beq (Nat.land s.form 2) 2 then
              (match st1.chain with
                | [jn, fp, one, tJ, xc, nf] =>
                    some (jn, fp, one, tJ,
                      need (selChain X st1.sc st1.pc xc arms.length s.sel) 46 (need s.pre.isEmpty 47
                        (need (Nat.beq (cellOf loc x) xc && Nat.beq s.tbl nf) 43 { st1 with chain := [] })))
                | _ => none)
            else
              (match s.cells, s.tgts with
                | jn :: en :: fp :: one :: _, tJ :: _ =>
                    some (jn, fp, one, tJ, put (.jump one en fp) (put (.slot (cellOf loc x) s.tbl en)
                      (put (.set jn (.pc tJ))
                        (need (selOk X st1.sc st1.pc (cellOf loc x) arms.length s.sel) 46
                          (need (fpOk X st1.sc fp && holds st1.sc one 1 && st1.chain.isEmpty) 40 st1)))))
                | _, _ => none)) = some v → KN 0 st v.2.2.2.2 := by
      intro v hv
      cases hf : Nat.beq (Nat.land s.form 2) 2 <;> rw [hf] at hv <;> simp only [Bool.cond_true, Bool.cond_false] at hv
      · split at hv
        · obtain rfl := Option.some.inj hv
          exact ((((h1.need _ _).need _ _).put0 _).put0 _).put0 _
        · exact absurd hv (by simp)
      · split at hv
        · obtain rfl := Option.some.inj hv
          exact (((h1.out (t' := { st1 with chain := [] }) rfl).need _ _).need _ _).need _ _
        · exact absurd hv (by simp)
    split
    · rename_i v jn fp one tJ st2 hv
      have h2 : KN 0 st st2 := hhead _ hv
      cases hb : Nat.beq (Nat.land s.form 1) 1
      · dsimp only
        refine ((h2.trans (kn_emitArms X loc fs np s.tbl jn one fp [] st1.sc st2 0 arms st2)).withSc st1.sc |>.need _ _).cast ?_
        rw [Nat.zero_add]; rfl
      · split
        · refine ((h2.trans (kn_emitArms X loc fs np s.tbl jn one fp [] st1.sc st2 0 arms st2)).withSc st1.sc |>.need _ _).cast ?_
          rw [Nat.zero_add]; rfl
        · refine ((h2.trans (kn_emitArms X loc fs np s.tbl jn one fp _ st1.sc st2 0 arms st2)).out rfl).cast ?_
          rw [Nat.zero_add]; rfl
        · exact h2.fail _
    · exact h1.fail _
  | .call f args rets, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    dsimp only
    have h1 := ((kn_pop hp).trans (kn_plumbsS X s.pre st0)).cast (Nat.add_zero 0)
    generalize plumbsS X s.pre st0 = st1 at h1 ⊢
    cases hc : s.cells with
    | nil => dsimp only; exact h1.fail _
    | cons nfp cs =>
      cases cs with
      | nil => dsimp only; exact h1.fail _
      | cons en cs' =>
        cases cs' with
        | nil => dsimp only; exact h1.fail _
        | cons one cs'' =>
          dsimp only
          exact (((h1.need _ _).trans (kn_emitCall _ _ _ _ _ _ _ _)).keep (keeps_filePost _ _ _ _)).cast rfl
  | .callIf c f args, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    dsimp only
    have h1 := ((kn_pop hp).trans (kn_plumbsS X s.pre st0)).cast (Nat.add_zero 0)
    generalize plumbsS X s.pre st0 = st1 at h1 ⊢
    cases hf : Nat.beq (Nat.land s.form 4) 4 with
    | true =>
      cases hc : s.cells with
      | nil => dsimp only; exact h1.fail _
      | cons nfp cs =>
        cases cs with
        | nil => dsimp only; exact h1.fail _
        | cons en cs' =>
          dsimp only
          exact KN.cond (((h1.need _ _).trans (kn_emitCall _ _ _ _ _ _ _ _)).out rfl)
            ((h1.need _ _).trans (kn_emitCall _ _ _ _ _ _ _ _))
    | false =>
      cases hc : s.cells with
      | nil => dsimp only; exact h1.fail _
      | cons scale cs =>
        cases cs with
        | nil => dsimp only; exact h1.fail _
        | cons nfp cs' =>
          cases cs' with
          | nil => dsimp only; exact h1.fail _
          | cons en cs'' =>
            cases cs'' with
            | nil => dsimp only; exact h1.fail _
            | cons fpc cs''' =>
              dsimp only
              exact ((h1.need _ _).trans (kn_emitTail _ _ _ _ _ _ _ _ _ _ _)).out rfl
  | .dispatch x fs' args rets, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    dsimp only
    have h1 := ((kn_pop hp).trans (kn_plumbsS X s.pre st0)).cast (Nat.add_zero 0)
    generalize plumbsS X s.pre st0 = st1 at h1 ⊢
    cases hc : s.cells with
    | nil => dsimp only; exact h1.fail _
    | cons nfp cs =>
      cases cs with
      | nil => dsimp only; exact h1.fail _
      | cons jn cs' =>
        cases cs' with
        | nil => dsimp only; exact h1.fail _
        | cons en cs'' =>
          cases cs'' with
          | nil => dsimp only; exact h1.fail _
          | cons one cs''' =>
            cases ht : s.tgts with
            | nil => dsimp only; exact h1.fail _
            | cons tJ ts => dsimp only; exact (h1.need _ _).trans (kn_emitDispatch _ _ _ _ _ _ _ _ _ _ _)
  | .ret vs, st => by
    simp only [emitS]
    generalize hp : pop st = p
    obtain ⟨s, st0⟩ := p
    dsimp only
    have h1 := ((kn_pop hp).trans (kn_plumbsS X s.pre st0)).cast (Nat.add_zero 0)
    generalize plumbsS X s.pre st0 = st1' at h1 ⊢
    have h1 := h1.need (fasOk st1' (st1'.fas ++ st1'.fasOut)) 49
    generalize need (fasOk st1' (st1'.fas ++ st1'.fasOut)) 49 st1' = st1 at h1 ⊢
    cases hm : X.main with
    | true =>
      cases hc : s.cells with
      | nil => dsimp only; exact h1.fail _
      | cons d cs =>
        cases cs with
        | nil => dsimp only; exact h1.fail _
        | cons one cs' => dsimp only; exact ((h1.need _ _).put0 _).put0 _
    | false =>
      dsimp only
      have h2 := (((h1.need (postOk X st1.sc np (cellsOf loc vs)) 84).trans
        (kn_retCopies (cell0 s) (Nat.add 2 np) (cellsOf loc vs) _)).trans (kn_plumbs X s.mid _))
      exact ((h2.need _ _).put0 _).cast rfl

theorem kn_emitArms (X : Emit.Ctx) (loc : Trie ℕ) (fs np first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope)
    (ent : Emit.St) : ∀ (j : ℕ) (arms : List (List Core.Stmt)) (st : Emit.St),
    KN (nKA arms) st (emitArms X loc fs np first jn one fpc nx sc0 ent j arms st)
  | _, [], st => KN.refl st
  | j, a :: as, st => by
    simp only [emitArms]
    have hF : KN 0 st { fork sc0 ent st with tbl := (Nat.add first j, Imm.pc st.pc) :: st.tbl } :=
      (KN.refl st).out rfl
    generalize { fork sc0 ent st with tbl := (Nat.add first j, Imm.pc st.pc) :: st.tbl } = sF at hF ⊢
    have hA := ((hF.keep (keeps_open1 sF)).trans (kn_emitL X loc fs np a (open1 sF))).keep (keeps_nest sF _)
    generalize nest sF (emitL X loc fs np a (open1 sF)) = sA at hA ⊢
    cases has : as.isEmpty
    · split
      · simp only [Bool.cond_false]
        refine ((((hA.put0 _).put0 _).trans
          (kn_emitArms X loc fs np first jn one fpc _ sc0 ent (j + 1) as _)).out rfl).cast ?_
        simp [nKA]
      · simp only [Bool.cond_false]
        refine ((hA.trans (kn_emitArms X loc fs np first jn one fpc _ sc0 ent (j + 1) as _)).out rfl).cast ?_
        simp [nKA]
      · simp only [Bool.cond_false]
        refine (((hA.put0 _).trans
          (kn_emitArms X loc fs np first jn one fpc _ sc0 ent (j + 1) as _)).out rfl).cast ?_
        simp [nKA]
    · obtain rfl : as = [] := List.isEmpty_iff.mp has
      split
      · refine ((hA.put0 _).put0 _).cast ?_; simp [nKA]
      · refine hA.cast ?_; simp [nKA]
      · simp at *
end


/-! ## Prefixes -/

/-- A block's statements walked as `emitL` walks them, without the block's end. -/
noncomputable def emitP (X : Emit.Ctx) (loc : Trie ℕ) (fs np : ℕ) : List Core.Stmt → Emit.St → Emit.St
  | [], st => st
  | s :: ss, st => emitP X loc fs np ss (emitS X loc fs np s (Emit.chainOk s st))

theorem emitL_append_P (X : Emit.Ctx) (loc : Trie ℕ) (fs np : ℕ) : ∀ (a b : List Core.Stmt) (st : Emit.St),
    emitL X loc fs np (a ++ b) st = emitL X loc fs np b (emitP X loc fs np a st)
  | [], _, _ => rfl
  | s :: a, b, st => by
    show emitL X loc fs np (a ++ b) (emitS X loc fs np s (Emit.chainOk s st)) = _
    exact emitL_append_P X loc fs np a b _

theorem grows_emitP (X : Emit.Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (st : Emit.St), Grows st (emitP X loc fs np ss st)
  | [], st => Grows.refl st
  | s :: ss, st => ((grows_chainOk s st).trans (grows_emitS X loc fs np s _)).trans (grows_emitP X loc fs np ss _)

theorem kn_emitP (X : Emit.Ctx) (loc : Trie ℕ) (fs np : ℕ) :
    ∀ (ss : List Core.Stmt) (st : Emit.St), KN (nKL ss) st (emitP X loc fs np ss st)
  | [], st => KN.refl st
  | s :: ss, st => (((kn_chainOk s st).trans (kn_emitS X loc fs np s _)).trans (kn_emitP X loc fs np ss _)).cast
      (by simp [nKL])

/-- **A prefix's claim**, its continuation the run's arrival past it. -/
theorem prefix_reach {E : Env} {Kn : Prop} (hKn : Kn) :
    ∀ (pre : List Core.Stmt), (∀ s ∈ pre, StmtSim E Kn s) → ∀ (st : Emit.St) (k : ℕ) {fin : Emit.St},
      Sim E st k → Agrees E fin → Grows (emitP E.X E.loc E.fs E.np pre st) fin → ∀ N : Prop,
        (∀ k', Sim E (emitP E.X E.loc E.fs E.np pre st) k' → N) → HoldsListQ E.Q E.CR E.rd E.σ pre N E.kret
  | [], _, _, k, _, hs, _, _, _, hN => hN k hs
  | s :: pre, hss, st, k, _, hs, hA, hg, N, hN =>
    hss s List.mem_cons_self st k hKn hs (hA.of_grows ((grows_emitP _ _ _ _ pre _).trans hg)) _ fun k' hk' ↦
      prefix_reach hKn pre (fun s' hs' ↦ hss s' (List.mem_cons_of_mem _ hs')) (E.S s st) k' hk' hA hg N hN

/-- **The run reaches the end of a prefix** with no `ret`. -/
theorem sim_prefix {E : Env} {Kn : Prop} (hKn : Kn) (hQ : E.Q = True) {pre : List Core.Stmt}
    (hss : ∀ s ∈ pre, StmtSim E Kn s) (hnr : Core.Stmt.noRetList pre = true) {st : Emit.St} {k : ℕ}
    {fin : Emit.St} (hs : Sim E st k) (hA : Agrees E fin) (hg : Grows (emitP E.X E.loc E.fs E.np pre st) fin) :
    ∃ k', Sim E (emitP E.X E.loc E.fs E.np pre st) k' := by
  have h := prefix_reach hKn pre hss st k hs hA hg (∃ k', Sim E (emitP E.X E.loc E.fs E.np pre st) k')
    fun k' hk' ↦ ⟨k', hk'⟩
  rw [hQ] at h
  exact ((Core.holdsList_noRet pre hnr _ _).mp ((holdsListQ_true pre _ _).mp h)).2

theorem noRetList_of_topOkL : ∀ (ss : List Core.Stmt), topOkL ss = true → Core.Stmt.noRetList ss = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [topOkL, List.all_cons, Bool.and_eq_true] at h
    have h1 : Core.Stmt.noRet s = true := by
      have := h.1
      unfold topOk at this
      split at this <;> simp_all
    simp only [Core.Stmt.noRetList, h1, noRetList_of_topOkL ss h.2, Bool.and_self]

theorem aritiesL_mem {ss : List Sig} : ∀ {b : List Core.Stmt}, aritiesL ss b = true → ∀ s ∈ b, aritiesS ss s = true
  | [], _, _, h => absurd h List.not_mem_nil
  | t :: b, h, s, hs => by
    simp only [aritiesL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h.1
    · exact aritiesL_mem h.2 s hs

theorem retsL_mem {n : ℕ} : ∀ {b : List Core.Stmt}, retsL n b = true → ∀ s ∈ b, retsS n s = true
  | [], _, _, h => absurd h List.not_mem_nil
  | t :: b, h, s, hs => by
    simp only [retsL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h.1
    · exact retsL_mem h.2 s hs

theorem aritiesA_mem {ss : List Sig} : ∀ {arms : List (List Core.Stmt)}, aritiesA ss arms = true →
    ∀ a ∈ arms, aritiesL ss a = true
  | [], _, _, h => absurd h List.not_mem_nil
  | t :: b, h, s, hs => by
    simp only [aritiesA, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h.1
    · exact aritiesA_mem h.2 s hs

theorem retsA_mem {n : ℕ} : ∀ {arms : List (List Core.Stmt)}, retsA n arms = true → ∀ a ∈ arms, retsL n a = true
  | [], _, _, h => absurd h List.not_mem_nil
  | t :: b, h, s, hs => by
    simp only [retsA, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h.1
    · exact retsA_mem h.2 s hs

/-- **A followed statement's claim** from its kind's lemma. -/
theorem stmtSim_of_topOk {E : Env} {Kn : Prop} {ss : List Sig} {nret : ℕ} (hB : BodyHyps E Kn ss nret) :
    ∀ (s : Core.Stmt), aritiesS ss s = true → retsS nret s = true → topOk s = true → StmtSim E Kn s
  | .atom a, _, _, ht => stmtSim_atom hB.ok ⟨fun p run h ↦ by subst h; simp [topOk] at ht, trivial⟩
  | .ite c z n, ha, hr, _ => by
    simp only [aritiesS, retsS, Bool.and_eq_true] at ha hr
    exact stmtSim_ite hB.ok (blockSim_body hB z ha.1 hr.1) (blockSim_body hB n ha.2 hr.2)
  | .match_ x arms, ha, hr, _ => stmtSim_match hB.ok hB.pre hB.mem (armsSim_body hB arms ha hr)
  | .call f args rets, ha, _, _ => stmtSim_call hB.ok (hB.callee _ _ _ ha)
  | .callIf _ _ _, _, _, ht => by simp [topOk] at ht
  | .dispatch x fs args rets, ha, _, _ => stmtSim_dispatch hB.ok hB.pre hB.mem fun j hj ↦
      hB.callee _ _ _ (List.all_eq_true.mp ha _ (List.getElem_mem hj))
  | .ret _, _, _, ht => by simp [topOk, Core.Stmt.noRet] at ht

/-- Every statement of a followed prefix has its claim. -/
theorem stmtSims_of_topOkL {E : Env} {Kn : Prop} {ss : List Sig} {nret : ℕ} (hB : BodyHyps E Kn ss nret)
    {b : List Core.Stmt} (ha : aritiesL ss b = true) (hr : retsL nret b = true) {n : ℕ}
    (ht : topOkL (b.take n) = true) : ∀ s ∈ b.take n, StmtSim E Kn s := fun s hs ↦
  stmtSim_of_topOk hB s (aritiesL_mem ha s (List.mem_of_mem_take hs)) (retsL_mem hr s (List.mem_of_mem_take hs))
    (List.all_eq_true.mp ht s hs)

/-! ## A `match`'s arm -/

/-- What follows arm `j`'s end: the next `match`'s table jump, the jump to the join, or nothing past the last. -/
noncomputable def armExit (one jn fpc : ℕ) (nx : List ℕ) (last : Bool) (sA : Emit.St) : Emit.St :=
  match nx, last with
  | en2 :: xn :: nf :: _, _ => put (.jump one en2 fpc) (put (.slot xn nf en2) sA)
  | _, true => sA
  | _, false => put (.jump one jn fpc) sA

theorem armExit_facts (one jn fpc : ℕ) (nx : List ℕ) (last : Bool) (sA : Emit.St) :
    KN 0 sA (armExit one jn fpc nx last sA) ∧ Grows sA (armExit one jn fpc nx last sA) ∧
      (armExit one jn fpc nx last sA).chain = sA.chain := by
  unfold armExit
  split
  · exact ⟨((KN.refl sA).put0 _).put0 _, ((Grows.refl sA).put _).put _, by rw [put_chain, put_chain]⟩
  · exact ⟨KN.refl sA, Grows.refl sA, rfl⟩
  · exact ⟨(KN.refl sA).put0 _, (Grows.refl sA).put _, by rw [put_chain]⟩

theorem emitArms_cons (X : Emit.Ctx) (loc : Trie ℕ) (fs np first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope)
    (ent : Emit.St) (j : ℕ) (a : List Core.Stmt) (as : List (List Core.Stmt)) (st : Emit.St) :
    emitArms X loc fs np first jn one fpc nx sc0 ent j (a :: as) st =
      bif as.isEmpty then
        armExit one jn fpc nx as.isEmpty (nest (armIn sc0 ent first j st) (emitL X loc fs np a (open1 (armIn sc0 ent first j st))))
      else
        { emitArms X loc fs np first jn one fpc nx sc0 ent (j + 1) as
            (armExit one jn fpc nx as.isEmpty (nest (armIn sc0 ent first j st)
              (emitL X loc fs np a (open1 (armIn sc0 ent first j st))))) with
          may := Nat.lor (armExit one jn fpc nx as.isEmpty (nest (armIn sc0 ent first j st)
            (emitL X loc fs np a (open1 (armIn sc0 ent first j st))))).may (emitArms X loc fs np first jn one fpc nx sc0 ent
              (j + 1) as (armExit one jn fpc nx as.isEmpty (nest (armIn sc0 ent first j st)
                (emitL X loc fs np a (open1 (armIn sc0 ent first j st)))))).may,
          must := Nat.land (armExit one jn fpc nx as.isEmpty (nest (armIn sc0 ent first j st)
            (emitL X loc fs np a (open1 (armIn sc0 ent first j st))))).must (emitArms X loc fs np first jn one fpc nx sc0 ent
              (j + 1) as (armExit one jn fpc nx as.isEmpty (nest (armIn sc0 ent first j st)
                (emitL X loc fs np a (open1 (armIn sc0 ent first j st)))))).must } := by
  rcases nx with _ | ⟨en2, _ | ⟨xn, _ | ⟨nf, r⟩⟩⟩ <;> cases as <;> rfl

/-- **Arm `e` of a `match`'s arms** from arm `j` on: the state it starts past, its `KECCAK`s those of the arms
before it, no chain pending, and its block's end before the arms' end. -/
theorem arm_reachK (E : Env) (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : Emit.St) :
    ∀ (arms : List (List Core.Stmt)) (j : ℕ) (st : Emit.St) (e : ℕ) (he : e < arms.length), st.chain = [] →
    Agrees E (emitArms E.X E.loc E.fs E.np first jn one fpc nx sc0 ent j arms st) →
    ∃ st', KN (nKA (arms.take e)) st st' ∧ Grows st st' ∧ st'.chain = [] ∧
      Grows (nest (armIn sc0 ent first (j + e) st') (E.B arms[e] (open1 (armIn sc0 ent first (j + e) st'))))
        (emitArms E.X E.loc E.fs E.np first jn one fpc nx sc0 ent j arms st)
  | [], _, _, e, he, _, _ => absurd he (Nat.not_lt_zero _)
  | a :: as, j, st, e, he, hc, hag => by
    rw [emitArms_cons] at hag ⊢
    obtain ⟨hk0, hg0, hc0⟩ := armExit_facts one jn fpc nx as.isEmpty
      (nest (armIn sc0 ent first j st) (emitL E.X E.loc E.fs E.np a (open1 (armIn sc0 ent first j st))))
    generalize hJ : armExit one jn fpc nx as.isEmpty
      (nest (armIn sc0 ent first j st) (emitL E.X E.loc E.fs E.np a (open1 (armIn sc0 ent first j st)))) = sJ
      at hk0 hg0 hc0 hag ⊢
    have hR : Grows sJ (bif as.isEmpty then sJ else { emitArms E.X E.loc E.fs E.np first jn one fpc nx sc0 ent (j + 1) as sJ with
        may := Nat.lor sJ.may (emitArms E.X E.loc E.fs E.np first jn one fpc nx sc0 ent (j + 1) as sJ).may,
        must := Nat.land sJ.must (emitArms E.X E.loc E.fs E.np first jn one fpc nx sc0 ent (j + 1) as sJ).must }) := by
      cases as.isEmpty
      · exact (grows_emitArms _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans (Keeps.grows ⟨rfl, rfl, rfl, rfl⟩)
      · exact Grows.refl _
    cases e with
    | zero =>
      refine ⟨st, (KN.refl st).cast (by simp [nKA]), Grows.refl st, hc, ?_⟩
      exact hg0.trans hR
    | succ e =>
      have hne : as.isEmpty = false := by
        cases as with
        | nil => simp at he
        | cons _ _ => rfl
      simp only [hne, Bool.cond_false] at hag hR ⊢
      have hagR := hag.of_grows (Keeps.grows (st := emitArms E.X E.loc E.fs E.np first jn one fpc nx sc0 ent (j + 1) as sJ)
        ⟨rfl, rfl, rfl, rfl⟩)
      have hgA : Grows (E.B a (open1 (armIn sc0 ent first j st))) sJ := (keeps_nest _ _).grows.trans hg0
      have hcJ : sJ.chain = [] := by
        rw [hc0]
        exact blockEnd_chain a _ _ hagR (hgA.trans (grows_emitArms _ _ _ _ _ _ _ _ _ _ _ _ _ _))
      obtain ⟨st', hk, hg', hc', hG⟩ := arm_reachK E first jn one fpc nx sc0 ent as (j + 1) sJ e
        (by simpa using he) hcJ hagR
      refine ⟨st', ?_, ?_, hc', ?_⟩
      · have hkJ : KN (nKL a) st sJ :=
          (((((KN.refl st).out (t' := armIn sc0 ent first j st) rfl).keep (keeps_open1 _)).trans
            (kn_emitL E.X E.loc E.fs E.np a _)).keep (keeps_nest _ _)).trans hk0 |>.cast (by simp)
        exact (hkJ.trans hk).cast (by simp [nKA])
      · exact (((((keeps_fork sc0 ent st).grows.trans (grows_tbl (fork sc0 ent st) _ ⟨[_], rfl⟩)
          |>.trans (keeps_open1 _).grows).trans
          (grows_emitL E.X E.loc E.fs E.np a _)).trans (keeps_nest _ _).grows).trans hg0).trans hg'
      · rw [show j + (e + 1) = j + 1 + e by omega]
        simp only [List.getElem_cons_succ]
        exact hG.trans (Keeps.grows ⟨rfl, rfl, rfl, rfl⟩)

open Ctl in
/-- **A `match` entered**: the run lands at the start of the arm its selector picks, `a`, past the
`KECCAK`s of the arms before it. -/
theorem match_reach {E : Env} {Kn : Prop} (hE : EnvOk E) (hpre : Kn → BndHolds E.L E.fp E.X.pre)
    (hmem : Kn → ∀ pc < E.code.length, MemIf E.L E.fp (memsAt E.X pc)) (hKn : Kn)
    {x : Core.V} {arms : List (List Core.Stmt)} {st : Emit.St} {k : ℕ} (hS : Sim E st k) {fin : Emit.St}
    (hAgF : Agrees E fin) (hgF : Grows (E.S (.match_ x arms) st) fin) {a : ℕ} (ha : a < arms.length)
    (hlen : arms.length < 2 ^ 32) (hσ : E.σ x = ofK (addressOfIndex a)) :
    ∃ S kL, KN (nKA (arms.take a)) st S ∧ Sim E S kL ∧ Grows (E.B arms[a] S) fin := by
  have hAg : Agrees E (E.S (.match_ x arms) st) := hAgF.of_grows hgF
  have ht0 : (!st.tail) = true := need_true hAg (grows_emitS E.X E.loc E.fs E.np (.match_ x arms) _)
  have e0 : Emit.chainOk (.match_ x arms) st = st := need_eq ht0
  generalize hF : E.S (.match_ x arms) st = F at hAg hgF
  simp only [Env.S, e0, emitS] at hF
  generalize hp : pop st = p at hF
  obtain ⟨s, st0⟩ := p
  dsimp only at hF
  have hS0 : Sim E st0 k := by have := sim_pop hS; rwa [hp] at this
  have hk0 : KN 0 st st0 := kn_pop hp
  have h1 := grows_plumbsS E.X s.pre st0
  have hc1 := chain_plumbsS E.X s.pre st0
  have hPl : st0.chain = [] → ∀ fin, Agrees E fin → Grows (plumbsS E.X s.pre st0) fin →
      ∃ k' ≤ k, Sim E (plumbsS E.X s.pre st0) k' ∧ (plumbsS E.X s.pre st0).chain = [] :=
    fun hc fin hag hg ↦ sim_plumbsS hE s.pre hS0 hc hag hg
  have hk1' : KN 0 st (plumbsS E.X s.pre st0) := (hk0.trans (kn_plumbsS _ _ _)).cast rfl
  generalize hst1 : plumbsS E.X s.pre st0 = st1 at h1 hF hc1 hPl hk1'
  have hpc1 : st1.pc = st1.out.length := h1.pc_len hS0.pc
  split at hF
  · rename_i v jn fp one tJ st2 hv
    have head : ∀ fin, Agrees E fin → Grows st2 fin →
        ∃ e < arms.length, E.σ x = ofK (addressOfIndex e) ∧ ArmsIn E st1.sc s.tbl jn one fp tJ st2 e := by
      intro fin hag hg
      cases hb2 : Nat.beq (Nat.land s.form 2) 2 <;> rw [hb2] at hv <;>
        simp only [Bool.cond_true, Bool.cond_false] at hv
      · rcases hc : s.cells with _ | ⟨jn', _ | ⟨en, _ | ⟨fp', _ | ⟨one', cs⟩⟩⟩⟩ <;>
          rcases ht : s.tgts with _ | ⟨tJ', ts⟩ <;> simp only [hc, ht, reduceCtorEq] at hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨h1, h2, h3, h4, h5⟩ := hv
        subst jn' fp' one' tJ' h5
        have g40 : Grows (need (fpOk E.X st1.sc fp && holds st1.sc one 1 && st1.chain.isEmpty) 40 st1) fin :=
          ((((Grows.refl _).need _ _).put _).put _).put _ |>.trans hg
        have h40 := need_true hag g40
        simp only [Bool.and_eq_true] at h40
        obtain ⟨⟨hfpok, honeok⟩, hce⟩ := h40
        have hc1' : st1.chain = [] := List.isEmpty_iff.mp hce
        rw [need_eq (by simp only [Bool.and_eq_true]; exact ⟨⟨hfpok, honeok⟩, hce⟩ :
          (fpOk E.X st1.sc fp && holds st1.sc one 1 && st1.chain.isEmpty) = true)] at hg ⊢
        have h46 := need_true hag ((((Grows.refl _).put _).put _).put _ |>.trans hg)
        rw [need_eq h46] at hg ⊢
        obtain ⟨k1, hk1, hS1, -⟩ := hPl (hc1 ▸ hc1') fin hag ((((Grows.refl _).put _).put _).put _ |>.trans hg)
        have hfc := hS1.scope.fpOk hE hfpok
        have hoc := hS1.scope.one honeok
        obtain ⟨i1, hw1, hok1⟩ := agrees_put hag ((((Grows.refl _).put _).put _).trans hg) hpc1
        obtain ⟨e, he, hx⟩ := hS1.scope.sel hE (hpre hKn) (hmem hKn _ (List.getElem?_eq_some_iff.mp hw1).1) h46
        obtain ⟨i2, hw2, hok2⟩ := agrees_put hag (((Grows.refl _).put _).trans hg) (pc_inv_put hpc1)
        obtain ⟨i3, hw3, hok3⟩ := agrees_put hag hg (pc_inv_put (pc_inv_put hpc1))
        rw [put_pc] at hw2
        rw [put_pc, put_pc] at hw3
        obtain ⟨ka, rfl, hjn, hsa⟩ := run_setPc hE hw1 hok1 (hS1.safe hc1')
        rw [Nat.add_assoc] at hsa
        obtain rfl := instrOk_slot hok2
        obtain ⟨kb, rfl, hO, hsb⟩ := step_plainG hE.tbl hE.fetch hw2 rfl hsa
        have hslot := hO _ hw2
        rw [show E.X.entry + (st1.pc + 1) + 1 = E.X.entry + (st1.pc + 1 + 1) by omega] at hsb
        refine ⟨e, he, wd_cellIs hx, hS1.scope, hjn, hoc, hfc, ?_, pc_inv_put (pc_inv_put (pc_inv_put hpc1)), ?_⟩
        · rw [put_chain, put_chain, put_chain]; exact hc1'
        · intro a hrd
          rw [show E.X.tblBase + (s.tbl + e) = E.X.tblBase + s.tbl + e by omega] at hrd
          obtain ⟨kc, rfl, hsc⟩ := run_jumpOne hE hw3 hok3 hoc (slot_read hslot hx hrd) hfc hsb
          exact ⟨kc, by have := hS1.le; omega, hsc⟩
      · -- entered by the previous `match`'s chain
        rcases hch : st1.chain with _ | ⟨jn', _ | ⟨fp', _ | ⟨one', _ | ⟨tJ', _ | ⟨xc, _ | ⟨nf, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
          simp only [hch, reduceCtorEq] at hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨h1, h2, h3, h4, h5⟩ := hv
        subst jn' fp' one' tJ' h5
        have h46 := need_true hag hg
        rw [need_eq h46] at hg ⊢
        have h47 := need_true hag hg
        rw [need_eq h47] at hg ⊢
        have h43 := need_true hag hg
        rw [need_eq h43] at hg ⊢
        simp only [Bool.and_eq_true, Nat.beq_eq] at h43
        obtain ⟨hxc, htb⟩ := h43
        have hpre0 : s.pre = [] := List.isEmpty_iff.mp h47
        have g1f : Grows st1 fin := (Grows.congr (Grows.refl st1) (b := { st1 with chain := [] }) rfl rfl rfl).trans hg
        rw [hpre0] at hst1
        have e54 : plumbsS E.X [] st0 = need (fasOk st0 st0.fas) 54 st0 := rfl
        have g54 : Grows (need (fasOk st0 st0.fas) 54 st0) fin := by rw [← e54, hst1]; exact g1f
        have h54 := need_true hag g54
        obtain rfl : st1 = st0 := hst1.symm.trans (e54.trans (need_eq h54))
        have hrun := hS0.run
        unfold RunAt at hrun
        rw [hch] at hrun
        obtain ⟨w, en, hs, ⟨i1, hw1, hok1⟩, ⟨i2, hw2, hok2⟩, hjn, hoc, hfc⟩ := hrun
        have hpp := hag.pred_lt_code g1f hS0.pc (List.getElem?_eq_some_iff.mp hw1).1
        obtain ⟨e, he, hx⟩ := hS0.scope.selChain hE (hpre hKn) (hmem hKn _ hpp) h46
        obtain rfl := instrOk_slot hok1
        obtain ⟨kb, rfl, hO, hsb⟩ := step_plainG hE.tbl hE.fetch hw1 rfl hs
        have hslot := hO _ hw1
        rw [Nat.add_assoc] at hsb
        refine ⟨e, he, by show wd _ _ (cellOf E.loc x) = _; rw [hxc]; exact wd_cellIs hx, hS0.scope, hjn, hoc, hfc,
          rfl, hS0.pc, ?_⟩
        intro a hrd
        rw [htb, show E.X.tblBase + (nf + e) = E.X.tblBase + nf + e by omega] at hrd
        obtain ⟨kc, rfl, hsc⟩ := run_jumpOne hE hw2 hok2 hoc (slot_read hslot hx hrd) hfc hsb
        exact ⟨kc, by have := hS0.le; omega, hsc⟩
    have hk2 : KN 0 st st2 := by
      cases hf : Nat.beq (Nat.land s.form 2) 2 <;> rw [hf] at hv <;> simp only [Bool.cond_true, Bool.cond_false] at hv
      · split at hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at hv
          obtain ⟨-, -, -, -, rfl⟩ := hv
          exact ((((hk1'.need _ _).need _ _).put0 _).put0 _).put0 _
        · exact absurd hv (by simp)
      · split at hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at hv
          obtain ⟨-, -, -, -, rfl⟩ := hv
          exact (((hk1'.out (t' := { st1 with chain := [] }) rfl).need _ _).need _ _).need _ _
        · exact absurd hv (by simp)
    have harm : ∀ nx, Agrees E (emitArms E.X E.loc E.fs E.np s.tbl jn one fp nx st1.sc st2 0 arms st2) →
        Grows (emitArms E.X E.loc E.fs E.np s.tbl jn one fp nx st1.sc st2 0 arms st2) fin →
        ∃ S kL, KN (nKA (arms.take a)) st S ∧ Sim E S kL ∧ Grows (E.B arms[a] S) fin := by
      intro nx hAE hgE
      obtain ⟨e, he, hσe, hI⟩ := head _ hAE (grows_emitArms _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      have hea : e = a := by
        have h := ofK_injective (hσe.symm.trans hσ)
        exact gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega) h
      subst hea
      obtain ⟨ste, hkn, hge, hce, hgA⟩ := arm_reachK E s.tbl jn one fp nx st1.sc st2 arms 0 st2 e he hI.chain hAE
      have hgIn : Grows (armIn st1.sc st2 s.tbl (0 + e) ste) fin :=
        ((((keeps_open1 _).grows.trans (grows_emitL E.X E.loc E.fs E.np arms[e] _)).trans
          (keeps_nest _ _).grows).trans hgA).trans hgE
      obtain ⟨kL, hSIn⟩ := hI.arm hge hce hAgF hgIn
      refine ⟨open1 (armIn st1.sc st2 s.tbl (0 + e) ste), kL, ((hk2.trans hkn).out rfl).cast (by simp), hSIn,
        ((keeps_nest _ _).grows.trans hgA).trans hgE⟩
    split at hF
    · subst hF
      exact harm [] (hAg.of_grows ((keeps_withSc _ st1.sc).grows.need _ _))
        (((keeps_withSc _ st1.sc).grows.need _ _).trans hgF)
    · subst hF
      exact harm _ (hAg.of_grows (Grows.congr (Grows.refl _) rfl rfl rfl))
        ((Grows.congr (Grows.refl _) rfl rfl rfl).trans hgF)
    · subst hF; exact absurd List.mem_cons_self (hAg.no_fail 44)
  · subst hF; exact absurd List.mem_cons_self (hAg.no_fail 42)


/-! ## The atom's instruction -/

theorem fail_absurd {E : Env} {st fin : Emit.St} {w : ℕ} (hA : Agrees E fin) (hg : Grows (push (.fail w) st) fin) :
    False := by
  obtain ⟨new, ho, -⟩ := hg
  exact hA.no_fail w (by rw [ho]; simp [push])

/-- **A `KECCAK` atom's statement**, from a state the run simulates: past its plumbing, the run at its
instruction, which the code holds. -/
theorem keccak_reach {E : Env} (hE : EnvOk E) {msgs : List Core.V} {tok : Core.V} {outs : List Core.V} {imm : ℕ}
    {flags : KeccakFlags} {J : Emit.St} {k : ℕ} (hs : Sim E J k) {fin : Emit.St} (hA : Agrees E fin)
    (hg : Grows (E.S (.atom (.keccak msgs tok outs imm flags)) J) fin) :
    ∃ P k', KN 0 J P ∧ Grows P fin ∧ P.pc = P.out.length ∧
      SafeReached guestProgram E.L (k' + 1) ⟨addressOfIndex (E.X.entry + P.pc), E.fp⟩ ∧
      ∃ m0 m1 m2 m3 m4 m5 r b8 o, cellsOf E.loc msgs = kMsgs m0 m1 m2 m3 m4 m5 r b8 ∧
        cellsOf E.loc outs = kOuts o outs.length ∧ ∃ ins, E.code[P.pc]? = some ins ∧
          instrOk E.X ins (.keccak m0 m1 m2 m3 m4 m5 r b8 (cellOf E.loc tok) o imm flags) = true := by
  have hb : (J.chain.isEmpty && !J.tail) = true :=
    need_true hA ((grows_emitS E.X E.loc E.fs E.np (.atom (.keccak msgs tok outs imm flags)) _).trans hg)
  have hc : J.chain = [] := by
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hb
    exact hb.1
  rw [S_atom hb] at hg
  have hs0 := sim_pop hs
  have hc0 : (pop J).2.chain = [] := (keeps_pop J).2.2.2.trans hc
  have hkP : KN 0 J (plumbs E.X (pop J).1.pre (pop J).2) := ((kn_keeps (keeps_pop J)).trans (kn_plumbs _ _ _)).cast rfl
  have hgP : Grows (plumbs E.X (pop J).1.pre (pop J).2) fin := (grows_emitAtom _ _ _ _ _).trans hg
  obtain ⟨k1, -, hs1, hc1⟩ := sim_plumbs hE (pop J).1.pre hs0 hc0 hA hgP
  generalize plumbs E.X (pop J).1.pre (pop J).2 = P at hg hkP hgP hs1 hc1
  simp only [emitAtom, emitKeccak] at hg
  split at hg
  · rename_i m0 m1 m2 m3 m4 m5 r m7 b8 o os hm ho
    cases hcond : (beqN (cellsOf E.loc msgs) (kMsgs m0 m1 m2 m3 m4 m5 r b8) &&
        beqN (cellsOf E.loc outs) (kOuts o (Nat.succ os.length)) && Nat.ble os.length 2 &&
        writesFit (Nat.succ os.length) flags)
    · rw [hcond, Bool.cond_false] at hg
      exact (fail_absurd hA hg).elim
    · rw [hcond, Bool.cond_true] at hg
      simp only [Bool.and_eq_true, beqN_eq, beq_iff_eq] at hcond
      obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := hcond
      obtain ⟨k', rfl, -, -⟩ := step_put hE rfl hA hg hs1.pc (hs1.safe hc1)
      obtain ⟨ins, hins, hok⟩ := agrees_put hA hg hs1.pc
      have hlen : outs.length = Nat.succ os.length := by
        have := congrArg List.length h2
        simp only [cellsOf, List.length_map] at this
        rw [this, kOuts_eq, List.length_map, List.length_range]
      refine ⟨P, k', hkP, (grows_put _ _).trans hg, hs1.pc, hs1.safe hc1, m0, m1, m2, m3, m4, m5, r, b8, o, h1,
        by rw [hlen]; exact h2, ins, hins, hok⟩
  · exact (fail_absurd hA hg).elim

theorem kOne_of_instrOk {X : Emit.Ctx} {ins : OffsetInstruction} {e : EInstr} (h : instrOk X ins e = true) :
    (bif isKeccakI ins then 1 else 0) = kOne e := by
  cases ins <;> cases e <;> simp_all [instrOk, isKeccakI, kOne]

theorem nKI_take_of (X : Emit.Ctx) : ∀ (l : List EInstr) (code : List OffsetInstruction),
    (∀ (i : ℕ) (e : EInstr), l[i]? = some e → ∃ ins, code[i]? = some ins ∧ instrOk X ins e = true) →
    nKI (code.take l.length) = kcE l
  | [], _, _ => by simp [nKI, kcE]
  | e :: l, code, h => by
    obtain ⟨c, hc, hok⟩ := h 0 e rfl
    cases code with
    | nil => simp at hc
    | cons c' cs =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      rw [List.length_cons, List.take_succ_cons, nKI_cons, kOne_of_instrOk hok,
        nKI_take_of X l cs fun i e' he' ↦ by simpa using h (i + 1) e' (by simpa using he')]
      simp [kcE]

/-- **The emitted `KECCAK` is the code's `n`-th**, `n` those emitted before it. -/
theorem keccakPos_of {E : Env} {I P fin : Emit.St} {n : ℕ} (hkn : KN n I P) (hI : I.out = []) (hg : Grows P fin)
    (hA : Agrees E fin) (hpc : P.pc = P.out.length) {ins : OffsetInstruction} (hins : E.code[P.pc]? = some ins)
    (hk : isKeccakI ins = true) : keccakPos E.code n = P.pc := by
  obtain ⟨new, ho, hc⟩ := hkn.exact hg hA
  rw [hI, List.append_nil] at ho
  have hAP := hA.of_grows hg
  have hcnt : nKI (E.code.take P.out.reverse.length) = kcE P.out.reverse := nKI_take_of E.X _ _ hAP.1
  have hrev : kcE P.out.reverse = kcE P.out := by simp [kcE, List.map_reverse, List.sum_reverse]
  have hn : kcE P.out = n := by rw [ho]; exact hc
  rw [List.length_reverse, hrev, hn] at hcnt
  exact keccakPos_eq E.code P.pc n ins hins hk (by rw [hpc]; exact hcnt)

theorem instrOk_keccak {X : Emit.Ctx} {ins : OffsetInstruction} {m0 m1 m2 m3 m4 m5 r b8 t o imm : ℕ}
    {f : KeccakFlags} (h : instrOk X ins (.keccak m0 m1 m2 m3 m4 m5 r b8 t o imm f) = true) :
    ∃ t', ins = .keccak m0 m1 m2 m3 m4 m5 r b8 t' o imm f ∧ (f.linked = true → t' = t) := by
  cases ins with
  | keccak n0 n1 n2 n3 n4 n5 r' b8' t' o' i' f' =>
    simp only [instrOk, Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ht⟩, rfl⟩, rfl⟩, hf⟩ := h
    obtain rfl := flagsEq_eq hf
    refine ⟨t', rfl, fun hl ↦ ?_⟩
    rcases ht with ht | ht
    · rw [hl] at ht; cases ht
    · exact ht
  | _ => simp [instrOk] at h

/-! ## The atom reached -/

theorem pathOkL_parts {body : List Core.Stmt} {p : AtomPath} (h : PathOkL body p = true) :
    topOkL (body.take p.t) = true ∧ ∀ x arms, body[p.t]? = some (.match_ x arms) →
      topOkL ((arms.getD p.a []).take p.i) = true ∧ arms.length < 2 ^ 32 := by
  unfold PathOkL at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, fun x arms hx ↦ ?_⟩
  have := h.2
  rw [hx] at this
  simp only [Bool.and_eq_true, Nat.blt_eq] at this
  exact this

theorem holdsList_split {body : List Core.Stmt} {t : ℕ} {s : Core.Stmt} (h : body[t]? = some s) :
    body = body.take t ++ s :: body.drop (t + 1) := by
  obtain ⟨ht, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]

/-- **The run of function `j` from its entry reaches a `KECCAK` atom of its path** at `pcAt j p`, where the
code holds its instruction on its values' cells, under `RunSound`'s hypotheses. -/
theorem reach_of_emit {j : ℕ} (hj : j < nFns) {X : Ctx} {A : Choices} (h : EmitAt j X A) {κ : ℕ}
    {L : MemoryImage κ} {R : KeccakRows} {fp : K} {k : ℕ} {Prog : Core.Program} {cert : FnId → Cert}
    {A' : FnId → K → List E → List E → Prop} (hκ : κ ≤ 32) (hT : KeccakTable guestProgram L R)
    (hfp : (certOf j).facts.fpOne = true → fp = 1)
    (hC : ∀ i, FunSpecLtReached guestProgram L k (glob.sig i).entry (Pre glob L R i) (Post Prog glob L R cert A' i))
    (hjt : JTHolds glob L) (henv : EnvHolds L fp (certOf j).facts.entryEnv) (hpre : BndHolds L fp (certOf j).pre)
    (hmem : MemPre L fp (certOf j).mem) (hsem : SemHolds glob L R fp (certOf j).sem)
    (hknown : ∀ i ≤ (certOf j).cuts.length, 0 < i → Core.Stmt.HoldsList (RL Prog L R cert A') (rdG L R)
      (valG L fp (certOf j)) ((coreOf j).body.take ((certOf j).cutAt i).start) True (fun _ ↦ True) →
        Local.CutKn glob L R fp (certOf j) i)
    (hsafe : SafeReached guestProgram L k ⟨addressOfIndex (fnOf j).entryPc, fp⟩)
    {p : AtomPath} (hpk : PathOk j p) (hp : TakenAt (valG L fp (certOf j)) j p) {msgs : List Core.V}
    {tok : Core.V} {outs : List Core.V} {imm : ℕ} {flags : KeccakFlags}
    (hat : atomAt j p = some (.keccak msgs tok outs imm flags)) :
    ∃ (k' m0 m1 m2 m3 m4 m5 run b8 tok' out : ℕ),
      (fnOf j).code[keccakPos (fnOf j).code (keccakSerial (coreOf j).body p)]? =
        some (.keccak m0 m1 m2 m3 m4 m5 run b8 tok' out imm flags) ∧
      SafeReached guestProgram L (k' + 1) ⟨addressOfIndex (pcAt j p), fp⟩ ∧
      (∀ c : Fin 9, keccakMsgOff m0 m1 m2 m3 m4 m5 run b8 c = locOf j (msgs.getD c default)) ∧
      (flags.linked = true → tok' = locOf j tok) ∧
      (∀ n < outs.length, out + n = locOf j (outs.getD n default)) := by
  obtain ⟨hX, hok, htab, hlocs, hfp1, -, hret, har, hent, hs, hg, hcut⟩ := h
  simp only [Emit.retOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff, Nat.beq_eq] at hret
  obtain ⟨⟨⟨-, hrets⟩, -⟩, -⟩ := hret
  simp only [entryOk, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at hent
  obtain ⟨⟨⟨hlen, hcells⟩, -⟩, hfp0⟩ := hent
  have hfpm : X.main = true → fp = 1 := fun hm ↦ hfp (by rw [hfp1]; exact hX.2.1 ▸ hm)
  have hinit : ∀ code kret, Sim (walkEnvC j X A L R fp k Prog cert A' code kret)
      (init (coreOf j).params.length X.main A.fp0 A.sites) k := fun code kret ↦
    sim_init le_rfl (by show SafeReached guestProgram L k ⟨addressOfIndex X.entry, fp⟩; rw [hX.1]; exact hsafe)
      fun hc ↦ by
      rcases hfp0 with h0 | h0
      · simp [has, h0] at hc
      · split at h0
        · rename_i hg
          exact henv _ _ hg
        · cases h0
  have hAgW : Agrees (walkEnv j X A L R fp k Prog cert A') (Emit.run X (coreOf j) A) := agrees_run hok htab hjt
  have hcuts := cutsBelow_of_emit hj hX hlocs hlen hcells hs hg hκ hT hfpm hC hjt hpre hmem hsem hinit hAgW har hrets
    hcut hknown
  have hB := bodyHyps_of (n := (fnOf j).code.length) (kret := fun _ ↦ True) hj hX hlocs hlen hcells hs hg hκ hT hfpm
    hC hjt hpre hmem hsem (fun _ _ ↦ ⟨fun _ _ _ _ ↦ trivial, fun _ ↦ trivial⟩) (fun _ _ _ _ _ _ ↦ trivial)
  rw [List.take_length] at hB
  have hKn := hcuts (fnOf j).code.length
  set E := walkEnvC j X A L R fp k Prog cert A' (fnOf j).code (fun _ ↦ True) with hE
  have hEX : E.X = X := rfl
  have hEcode : E.code = (fnOf j).code := rfl
  have hEQ : E.Q = True := rfl
  have hEloc : E.loc = locTrieFrom (certOf j).locs 0 .nil := by rw [← hlocs]; rfl
  have hσ : E.σ = valG L fp (certOf j) := Env.σ_eq_valG hEloc hlen
  have hcl : ∀ v, cellOf E.loc v = locOf j v := fun v ↦ by rw [hEloc, cellOf_locTrie hlen]; rfl
  have hI : Sim E (init (coreOf j).params.length E.X.main A.fp0 A.sites) k := hinit _ _
  have hAg : Agrees E (E.B (coreOf j).body (init (coreOf j).params.length E.X.main A.fp0 A.sites)) :=
    agrees_run (E := E) hok htab hjt
  set I0 := init (coreOf j).params.length E.X.main A.fp0 A.sites with hI0
  have hI0o : I0.out = [] := by rw [hI0]; unfold init; rfl
  -- the path
  obtain ⟨htop, harm⟩ := pathOkL_parts hpk
  unfold atomAt atomAtL at hat
  set body := (coreOf j).body with hbody
  have hss := stmtSims_of_topOkL hB har hrets htop
  have hnr := noRetList_of_topOkL _ htop
  have hgP : ∀ (pre post : List Core.Stmt) (st : Emit.St),
      Grows (emitP E.X E.loc E.fs E.np pre st) (E.B (pre ++ post) st) := fun pre post st ↦ by
    rw [Env.B, emitL_append_P]; exact grows_emitL _ _ _ _ _ _
  -- the common end: a `KECCAK` atom reached past the `KECCAK`s `n` before it
  have hend : ∀ (n : ℕ) (J : Emit.St) (kJ : ℕ), keccakSerial body p = n → KN n I0 J → Sim E J kJ →
      Grows (E.S (.atom (.keccak msgs tok outs imm flags)) J) (E.B body I0) → ∃ (k' m0 m1 m2 m3 m4 m5 run b8 tok' out : ℕ),
      (fnOf j).code[keccakPos (fnOf j).code (keccakSerial body p)]? =
        some (.keccak m0 m1 m2 m3 m4 m5 run b8 tok' out imm flags) ∧
      SafeReached guestProgram L (k' + 1) ⟨addressOfIndex (pcAt j p), fp⟩ ∧
      (∀ c : Fin 9, keccakMsgOff m0 m1 m2 m3 m4 m5 run b8 c = locOf j (msgs.getD c default)) ∧
      (flags.linked = true → tok' = locOf j tok) ∧
      (∀ n < outs.length, out + n = locOf j (outs.getD n default)) := by
    intro n J kJ hn hkJ hSJ hgJ
    obtain ⟨P, k', hkP, hgP, hpc, hsafeP, m0, m1, m2, m3, m4, m5, r, b8, o, hm, ho, ins, hins, hiok⟩ :=
      keccak_reach hB.ok hSJ hAg hgJ
    obtain ⟨t', rfl, ht'⟩ := instrOk_keccak hiok
    have hpos : keccakPos E.code n = P.pc :=
      keccakPos_of ((hkJ.trans hkP).cast (Nat.add_zero n)) hI0o hgP hAg hpc hins rfl
    rw [hEcode, ← hn] at hpos
    rw [hEcode] at hins
    refine ⟨k', m0, m1, m2, m3, m4, m5, r, b8, t', o, by rw [hpos]; exact hins, ?_, fun c ↦ ?_,
      fun hl ↦ by rw [ht' hl, hcl], fun i hi ↦ ?_⟩
    · have : pcAt j p = E.X.entry + P.pc := by rw [pcAt, ← hpos, hEX, hX.1]
      rw [this]
      exact hsafeP
    · have h9 := congrArg (fun l ↦ l[(c : ℕ)]?) hm
      simp only [cellsOf, List.getElem?_map, kMsgs_eq, keccakMsgs, List.getElem?_range c.isLt,
        Option.map_some] at h9
      obtain ⟨v, hv, hcv⟩ := Option.map_eq_some_iff.mp h9
      rw [List.getD_eq_getElem?_getD, hv, Option.getD_some, ← hcl, hcv]
    · have h9 := congrArg (fun l ↦ l[i]?) ho
      simp only [cellsOf, List.getElem?_map, kOuts_eq, List.getElem?_range hi, Option.map_some] at h9
      obtain ⟨v, hv, hcv⟩ := Option.map_eq_some_iff.mp h9
      rw [List.getD_eq_getElem?_getD, hv, Option.getD_some, ← hcl, hcv]
  split at hat
  · -- a top-level atom
    rename_i x hx
    cases hc : (Nat.beq p.a 0 && Nat.beq p.i 0) <;> rw [hc] at hat <;> simp only [Bool.cond_true, Bool.cond_false] at hat
    · cases hat
    obtain rfl := Option.some.inj hat
    have hsplit := holdsList_split hx
    have hgS : Grows (emitP E.X E.loc E.fs E.np (body.take p.t) I0) (E.B body I0) := by
      have := hgP (body.take p.t) (body.drop p.t) I0
      rwa [List.take_append_drop] at this
    obtain ⟨k1, hS1⟩ := sim_prefix hKn hEQ hss hnr hI hAg hgS
    refine hend (nKL (body.take p.t)) _ k1 ?_ (kn_emitP _ _ _ _ _ _) hS1 ?_
    · simp [keccakSerial, hx]
    · conv_rhs => rw [hsplit, Env.B, emitL_append_P]
      exact grows_emitL _ _ _ _ _ _
  · -- an atom of a `match`'s arm
    rename_i y arms hx
    split at hat
    · rename_i arm harmx
      split at hat
      · rename_i x hax
        obtain rfl := Option.some.inj hat
        have hsplit := holdsList_split hx
        have hgS : Grows (emitP E.X E.loc E.fs E.np (body.take p.t) I0) (E.B body I0) := by
          have := hgP (body.take p.t) (body.drop p.t) I0
          rwa [List.take_append_drop] at this
        obtain ⟨k1, hS1⟩ := sim_prefix hKn hEQ hss hnr hI hAg hgS
        have hgM : Grows (E.S (.match_ y arms) (emitP E.X E.loc E.fs E.np (body.take p.t) I0)) (E.B body I0) := by
          conv_rhs => rw [hsplit, Env.B, emitL_append_P]
          exact grows_emitL _ _ _ _ _ _
        have ha : p.a < arms.length := (List.getElem?_eq_some_iff.mp harmx).1
        have hσa : E.σ y = ofK (addressOfIndex p.a) := by
          rw [hσ]
          have := hp
          unfold TakenAt TakenAtL at this
          rw [← hbody, hx] at this
          exact this
        have hlenA : arms.length < 2 ^ 32 := (harm y arms hx).2
        obtain ⟨S2, kL, hk2, hS2, hgA⟩ := match_reach hB.ok hB.pre hB.mem hKn hS1 hAg hgM ha hlenA hσa
        have hgetA : arms[p.a] = arm := (List.getElem?_eq_some_iff.mp harmx).2
        have hgetD : arms.getD p.a [] = arm := by rw [List.getD_eq_getElem?_getD, harmx]; rfl
        rw [hgetA] at hgA
        -- the arm's statements before the atom
        have hmemS : Core.Stmt.match_ y arms ∈ body := List.mem_of_getElem? hx
        have harA := aritiesA_mem (aritiesL_mem har _ hmemS) arm (List.mem_of_getElem? harmx)
        have hrtA := retsA_mem (retsL_mem hrets _ hmemS) arm (List.mem_of_getElem? harmx)
        have htopA := (harm y arms hx).1
        rw [hgetD] at htopA
        have hssA := stmtSims_of_topOkL hB harA hrtA htopA
        have hnrA := noRetList_of_topOkL _ htopA
        have hsplitA := holdsList_split hax
        have hgSA : Grows (emitP E.X E.loc E.fs E.np (arm.take p.i) S2) (E.B body I0) := by
          have := hgP (arm.take p.i) (arm.drop p.i) S2
          rw [List.take_append_drop] at this
          exact this.trans hgA
        obtain ⟨k3, hS3⟩ := sim_prefix hKn hEQ hssA hnrA hS2 hAg hgSA
        refine hend _ _ k3 ?_ (((kn_emitP _ _ _ _ _ _).trans hk2).trans (kn_emitP _ _ _ _ _ _)) hS3 ?_
        · simp only [keccakSerial, hx, hgetD]
          rw [← hbody]
          exact (Nat.add_assoc _ _ _).symm
        · have : Grows (E.S (.atom (.keccak msgs tok outs imm flags)) (emitP E.X E.loc E.fs E.np (arm.take p.i) S2))
              (E.B arm S2) := by
            conv_rhs => rw [hsplitA, Env.B, emitL_append_P]
            exact grows_emitL _ _ _ _ _ _
          exact this.trans hgA
      · cases hat
    · cases hat
  · cases hat

end

end LeanVM.Guest.EmitFacts
