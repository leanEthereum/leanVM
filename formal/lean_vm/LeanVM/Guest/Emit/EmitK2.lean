/-
  LeanVM.Guest.Emit.EmitK2

  A pack's emitter check in one kernel run: `emitOkK` and the returns', arities' and entry's checks,
  the value cells' trie built once.
-/

module

public import LeanVM.Guest.Emit.EmitK

/-!
# The pack's check, for the kernel

`emitOkK2` decides `emitOkK`, `retOk`, `arityOk`, `entryOk` and `cutsOk` (`Emit/Check.lean`) from one run:
the walk and the entry's run of the parameters read their cells through one trie (`mkT`), and the
returns' and arities' checks walk the body on `Core.Stmt.rec` (`retsK`, `aritiesK`) rather than the
structural recursions' `brecOn`. Each part is proved equal
to its check (`retOkK_eq`, `arityOkK_eq`, `entryOkT_eq`, `cutsOkT_spec`); `emitOkK2_spec` gives the
first four, `emitOkK2_cuts` the cuts'.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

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
  lastRetK cf.body && retsK C.nret cf.body && C.post.isEmpty && (!C.facts.fpOne || Nat.beq C.nret 0)

theorem retOkK_eq (cf : Core.Fn) (C : Cert) : retOkK cf C = retOk cf C := by
  simp only [retOkK, retOk, lastRetK_eq, retsK_eq]

/-! ## Arities -/

/-- `sigIs` on the recursor. -/
def sigIsK (ss : List Sig) (f : FnId) (na nr : ℕ) : Bool :=
  List.rec (motive := fun _ ↦ Bool) false
    (fun s _ r ↦ (Nat.beq s.id f && Nat.beq s.nargs na && Nat.beq s.nret nr) || r) ss

theorem sigIsK_eq (ss : List Sig) (f : FnId) (na nr : ℕ) : sigIsK ss f na nr = sigIs ss f na nr := by
  simp only [sigIsK, sigIs]
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.any_cons, beq_eq_nat_beq] at ih ⊢
    rw [← ih]

/-- Every callee of a dispatch: `List.all` on the recursor. -/
def allSigK (ss : List Sig) (na nr : ℕ) (fs : List FnId) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun f _ r ↦ sigIsK ss f na nr && r) fs

theorem allSigK_eq (ss : List Sig) (na nr : ℕ) :
    ∀ fs, allSigK ss na nr fs = fs.all fun f ↦ sigIs ss f na nr
  | [] => rfl
  | f :: fs => by
      show (sigIsK ss f na nr && allSigK ss na nr fs) = _
      rw [sigIsK_eq, allSigK_eq ss na nr fs, List.all_cons]

/-- `aritiesL ss` on the recursor. -/
noncomputable def aritiesK (ss : List Sig) : List Core.Stmt → Bool :=
  Core.Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra)
    (fun f args rets ↦ sigIsK ss f args.length rets.length) (fun _ f args ↦ sigIsK ss f args.length 0)
    (fun _ fs args rets ↦ allSigK ss args.length rets.length fs) (fun _ ↦ true) true
    (fun _ _ rs rss ↦ rs && rss) true (fun _ _ ra ras ↦ ra && ras)

/-- `aritiesS ss` on the recursor. -/
noncomputable def aritiesSK (ss : List Sig) : Core.Stmt → Bool :=
  Core.Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra)
    (fun f args rets ↦ sigIsK ss f args.length rets.length) (fun _ f args ↦ sigIsK ss f args.length 0)
    (fun _ fs args rets ↦ allSigK ss args.length rets.length fs) (fun _ ↦ true) true
    (fun _ _ rs rss ↦ rs && rss) true (fun _ _ ra ras ↦ ra && ras)

/-- `aritiesA ss` on the recursor. -/
noncomputable def aritiesAK (ss : List Sig) : List (List Core.Stmt) → Bool :=
  Core.Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra)
    (fun f args rets ↦ sigIsK ss f args.length rets.length) (fun _ f args ↦ sigIsK ss f args.length 0)
    (fun _ fs args rets ↦ allSigK ss args.length rets.length fs) (fun _ ↦ true) true
    (fun _ _ rs rss ↦ rs && rss) true (fun _ _ ra ras ↦ ra && ras)

mutual
theorem aritiesK_eq (ss : List Sig) : ∀ b, aritiesK ss b = aritiesL ss b
  | [] => by simp only [aritiesL]; rfl
  | s :: b => by
      show (aritiesSK ss s && aritiesK ss b) = _
      rw [aritiesSK_eq ss s, aritiesK_eq ss b, aritiesL]

theorem aritiesSK_eq (ss : List Sig) : ∀ s, aritiesSK ss s = aritiesS ss s
  | .atom _ => by simp only [aritiesS]; rfl
  | .ite _ z m => by
      show (aritiesK ss z && aritiesK ss m) = _
      rw [aritiesK_eq ss z, aritiesK_eq ss m, aritiesS]
  | .match_ _ arms => by
      show aritiesAK ss arms = _
      rw [aritiesAK_eq ss arms, aritiesS]
  | .call f args rets => by
      show sigIsK ss f args.length rets.length = _
      rw [sigIsK_eq, aritiesS]
  | .callIf _ f args => by
      show sigIsK ss f args.length 0 = _
      rw [sigIsK_eq, aritiesS]
  | .dispatch _ fs args rets => by
      show allSigK ss args.length rets.length fs = _
      rw [allSigK_eq, aritiesS]
  | .ret _ => by simp only [aritiesS]; rfl

theorem aritiesAK_eq (ss : List Sig) : ∀ as, aritiesAK ss as = aritiesA ss as
  | [] => by simp only [aritiesA]; rfl
  | a :: as => by
      show (aritiesK ss a && aritiesAK ss as) = _
      rw [aritiesK_eq ss a, aritiesAK_eq ss as, aritiesA]
end

/-- `arityOk` on the recursors. -/
noncomputable def arityOkK (cf : Core.Fn) (ss : List Sig) : Bool := aritiesK ss cf.body

theorem arityOkK_eq (cf : Core.Fn) (ss : List Sig) : arityOkK cf ss = arityOk cf ss := aritiesK_eq ss cf.body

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

theorem entryOkT_eq (cf : Core.Fn) (C : Cert) (A : Choices) (h : C.locs.length < 2 ^ indexDepth) :
    entryOkT cf C A (cellOf (mkT indexDepth C.locs)) = entryOk cf C A := by
  simp only [entryOkT, entryOk, cellsBelowK_eq, cellOf_mkT h, runAtK_eq]
  rfl

/-! ## The cuts -/

/-- **The cuts' walk**: from the state `st` at statement `s0` of the body (`rest` the statements
from there), each cut's statements since the previous cut walked once, its state then tested
(`cutEnd`); the cuts in order of their start. -/
noncomputable def cutsWalk (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ) :
    List Check.Cut → ℕ → List Core.Stmt → St → Bool
  | [], _, _, _ => true
  | c :: cs, s0, rest, st =>
    Nat.ble s0 c.start && (fun st' ↦ cutEnd c.J st' && cutsWalk X cl fs np cs c.start (rest.drop (c.start - s0)) st')
      (walkL X cl fs np (rest.take (c.start - s0)) st)

/-- `cutsOk` for the kernel: the cuts' walk from the entry, cells read through `cl`. -/
noncomputable def cutsOkT (X : Ctx) (cf : Core.Fn) (A : Choices) (cl : Core.V → ℕ) : Bool :=
  cutsWalk X cl A.fs cf.params.length X.cuts 0 cf.body (init cf.params.length X.main A.fp0 A.sites)

/-- **The cuts' walk is sound**: `st` the run of the body's first `s0` statements from `st0`
(as a prefix of any longer block's), each cut's test passes on the run of its statements. -/
theorem cutsWalk_sound {X : Ctx} {loc : Trie ℕ} {fs np : ℕ} {body : List Core.Stmt} {st0 : St} :
    ∀ (cuts : List Check.Cut) (s0 : ℕ) (st : St),
      (∀ b, emitL X loc fs np (body.take s0 ++ b) st0 = emitL X loc fs np b st) →
      cutsWalk X (cellOf loc) fs np cuts s0 (body.drop s0) st = true →
      ∀ c ∈ cuts, cutEnd c.J (emitL X loc fs np (body.take c.start) st0) = true
  | [], _, _, _, _ => fun _ h ↦ absurd h List.not_mem_nil
  | c :: cs, s0, st, hst, h => by
    simp only [cutsWalk, Bool.and_eq_true, Nat.ble_eq, walkL_eq] at h
    obtain ⟨hle, hc, hcs⟩ := h
    -- the cut's prefix is the previous one's and the statements since
    have htake : body.take c.start = body.take s0 ++ (body.drop s0).take (c.start - s0) := by
      rw [← List.take_add, Nat.add_sub_cancel' hle]
    have hrun : emitL X loc fs np (body.take c.start) st0 =
        emitL X loc fs np ((body.drop s0).take (c.start - s0)) st := by
      rw [htake, hst]
    rw [List.drop_drop, Nat.add_sub_cancel' hle] at hcs
    refine List.forall_mem_cons.mpr ⟨by rw [hrun]; exact hc, cutsWalk_sound cs c.start _ (fun b ↦ ?_) hcs⟩
    rw [htake, List.append_assoc, hst, emitL_append _ _ _ hc]

/-- `cutsOkT` on the cell trie gives `cutsOk`. -/
theorem cutsOkT_spec (X : Ctx) (cf : Core.Fn) (A : Choices) (h : A.locs.length < 2 ^ indexDepth)
    (hc : cutsOkT X cf A (cellOf (mkT indexDepth A.locs)) = true) : cutsOk X cf A = true := by
  rw [cellOf_mkT h] at hc
  have hall := cutsWalk_sound (body := cf.body) (st0 := init cf.params.length X.main A.fp0 A.sites) X.cuts 0 _
    (fun b ↦ by rw [List.take_zero, List.nil_append]) hc
  exact List.all_eq_true.mpr hall

/-! ## The pack's check -/

/-- **A pack's emitter check in one run**: `emitOkK`'s, and the returns', arities' and entry's
checks, the value cells' trie built once. -/
noncomputable def emitOkK2 (X : Ctx) (jt : Trie ℕ) (cf : Core.Fn) (A : Choices) (code : List OffsetInstruction)
    (fresh : Bool) (C : Cert) (ss : List Sig) : Bool :=
  Nat.blt A.locs.length 1048576 &&
    (fun cl : Core.V → ℕ ↦
      finalOk X jt code fresh
          (walkL X cl A.fs cf.params.length cf.body (init cf.params.length X.main A.fp0 A.sites)) &&
        retOkK cf C && arityOkK cf ss && entryOkT cf C A cl && cutsOkT X cf A cl) (cellOf (mkT indexDepth A.locs))

theorem emitOkK2_spec {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {fresh : Bool} {C : Cert} {ss : List Sig} (h : emitOkK2 X jt cf A code fresh C ss = true)
    (hl : A.locs = C.locs) :
    emitOkK X jt cf A code fresh = true ∧ retOk cf C = true ∧ arityOk cf ss = true ∧ entryOk cf C A = true := by
  simp only [emitOkK2, Bool.and_eq_true] at h
  obtain ⟨hn, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h
  have hl' : A.locs.length < 2 ^ indexDepth := by
    have := Nat.blt_eq.mp hn
    unfold indexDepth
    omega
  refine ⟨?_, by rwa [retOkK_eq] at h2, by rwa [arityOkK_eq] at h3, ?_⟩
  · simp only [emitOkK, Bool.and_eq_true]
    exact ⟨hn, h1⟩
  · rw [hl] at h4 hl'
    rwa [entryOkT_eq _ _ _ hl'] at h4

/-- **The cuts' offsets from a pack's check**: `emitOkK2` tests `cutsOk` on the same run's cell
trie. -/
theorem emitOkK2_cuts {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {fresh : Bool} {C : Cert} {ss : List Sig} (h : emitOkK2 X jt cf A code fresh C ss = true) :
    cutsOk X cf A = true := by
  simp only [emitOkK2, Bool.and_eq_true] at h
  obtain ⟨hn, -, h5⟩ := h
  have hl : A.locs.length < 2 ^ indexDepth := by
    have := Nat.blt_eq.mp hn
    unfold indexDepth
    omega
  exact cutsOkT_spec _ _ _ hl h5

end
end LeanVM.Guest.Emit
