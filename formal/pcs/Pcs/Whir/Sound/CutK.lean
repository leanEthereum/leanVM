/-
  Pcs.Whir.Sound.CutK

  The opening as a syntactic cut at the final polynomial: the cut returns the ghost trace and the
  program left, and the opening, its ghost and its ghost cut are the cut followed by that program.
-/

module

public import Pcs.Whir.Sound.Cut

/-!
# The opening, cut syntactically at the final polynomial

`whirLevelsK logN laneFolds eb`: the levels up to and including reading the final polynomial,
returning the ghost trace (as `whirLevelsGF logN (finCut logN)` builds it) and the final level's
rest after the final polynomial (`finalTailRest`), the program left. `verifyStackedOpeningK` lifts
it to the stacked opening. Where the ghost final step is the cut final step followed by a map of
the cut's value that commutes with the non-final levels' traces (`whirLevelsGF_eq_K`):

* `verifyStackedOpening_eq_K`: the opening is the cut, then the program left;
* `verifyStackedOpeningG_eq_K`: the ghost opening is the cut, then the program left, returning the
  cut's trace;
* `verifyStackedOpeningCut_eq_K`: the ghost cut returns the cut's trace.
-/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  VerifierProgram

@[expose] public section

/-- **The final step, cut**: read the final polynomial; the trace's leaf, and the final level's
rest. -/
def finK (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ) (level : Whir.Level) (s : WhirState)
    (rounds : List FoldRound) : VerifierProgram (WhirTrace × VerifierProgram Unit) :=
  readScalars (2 ^ (logN - s.alphas.length) + level.fold) >>= fun folded ↦
    VerifierProgram.ret (.final rounds folded,
      finalTailRest logN laneFolds eb index level s rounds folded)

/-- **The levels, cut at the final polynomial**: the ghost trace and the final level's rest. -/
def whirLevelsK (logN laneFolds : ℕ) (eb : List E → E) :
    ℕ → List Whir.Level → WhirState → VerifierProgram (WhirTrace × VerifierProgram Unit)
  | _, [], _ => VerifierProgram.fail
  | index, [level], s => foldRounds level.fold s >>= fun r ↦
      finK logN laneFolds eb index level r.1 r.2
  | index, level :: next :: rest, s => foldRounds level.fold s >>= fun r ↦
      midTailC logN index level next (fun high s' ↦
        whirLevelsK logN laneFolds eb (index + 1) (next :: rest) s' >>= fun d ↦
          VerifierProgram.ret (.mid r.2 high d.1, d.2)) r.1 r.2

/-- `verifyWhir` cut at the final polynomial. -/
def verifyWhirK (logN logInvRate : ℕ) (target : E) (evaluateBasis : List E → E) :
    VerifierProgram (WhirTrace × VerifierProgram Unit) :=
  liftOption (Whir.ladder logN logInvRate) >>= fun config ↦
    whirLevelsK logN ((config.head?.map (·.fold)).getD 0) evaluateBasis 0 config ⟨target, [], []⟩

/-- **`verifyStackedOpening` cut at the final polynomial**: the ghost trace and the program
left. -/
def verifyStackedOpeningK (stackLog logInvRate : ℕ) (claims : List StackClaim) :
    VerifierProgram (WhirTrace × VerifierProgram Unit) :=
  (VerifierProgram.require (StackedOk claims)).bind fun _ ↦
    VerifierProgram.sampleChallenge.bind fun c ↦
      verifyWhirK stackLog logInvRate (dot (powers c claims.length) (claims.map (·.2)))
        fun point ↦ dot (powers c claims.length) (claims.map fun cl ↦ cl.1 point)

/-- **The ghost levels are the cut levels, then a map of the cut's value**, where the final step
is the cut final step then the map, and the map commutes with the non-final levels' traces. -/
theorem whirLevelsGF_eq_K (logN laneFolds : ℕ) (eb : List E → E)
    (fin : ℕ → Whir.Level → WhirState → List FoldRound → VerifierProgram WhirTrace)
    (post : WhirTrace × VerifierProgram Unit → VerifierProgram WhirTrace)
    (hfin : ∀ index level s rounds,
      fin index level s rounds = (finK logN laneFolds eb index level s rounds).bind post)
    (hmid : ∀ rounds high (d : WhirTrace × VerifierProgram Unit),
      post (.mid rounds high d.1, d.2) =
        (post d).bind fun tr ↦ VerifierProgram.ret (.mid rounds high tr)) :
    ∀ (index : ℕ) (levels : List Whir.Level) (s : WhirState),
      whirLevelsGF logN fin index levels s =
        (whirLevelsK logN laneFolds eb index levels s).bind post
  | _, [], _ => rfl
  | index, [level], s => by
    rw [whirLevelsGF, whirLevelsK]
    simp only [bind_eq, VerifierProgram.bind_assoc, hfin]
  | index, level :: next :: rest, s => by
    rw [whirLevelsGF, whirLevelsK]
    simp only [bind_eq, VerifierProgram.bind_assoc]
    refine congrArg (VerifierProgram.bind (foldRounds level.fold s)) (funext fun r ↦ ?_)
    rw [midTailC_bind]
    refine congrArg (fun k ↦ midTailC logN index level next k r.1 r.2) (funext fun high ↦
      funext fun s' ↦ ?_)
    rw [whirLevelsGF_eq_K logN laneFolds eb fin post hfin hmid (index + 1) (next :: rest) s',
      VerifierProgram.bind_assoc, VerifierProgram.bind_assoc]
    refine congrArg (VerifierProgram.bind _) (funext fun d ↦ ?_)
    rw [VerifierProgram.ret_bind, hmid]

/-- The ghost map of the cut's value: the program left, then the trace. -/
theorem ghost_mid (rounds : List FoldRound) (high : List E) (d : WhirTrace × VerifierProgram Unit) :
    (d.2.bind fun _ ↦ VerifierProgram.ret (WhirTrace.mid rounds high d.1)) =
      (d.2.bind fun _ ↦ VerifierProgram.ret d.1).bind fun tr ↦
        VerifierProgram.ret (.mid rounds high tr) := by
  rw [VerifierProgram.bind_assoc]
  rfl

/-- **The ghost levels are the cut levels, then the program left, returning the trace.** -/
theorem whirLevelsG_eq_K (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ)
    (levels : List Whir.Level) (s : WhirState) :
    whirLevelsG logN laneFolds eb index levels s =
      (whirLevelsK logN laneFolds eb index levels s).bind fun d ↦
        d.2.bind fun _ ↦ VerifierProgram.ret d.1 := by
  rw [whirLevelsG_eq]
  refine whirLevelsGF_eq_K logN laneFolds eb _ _ (fun index level s rounds ↦ ?_)
    (fun rounds high d ↦ ghost_mid rounds high d) index levels s
  simp only [finFull, finK, finalTailG, finalTailRest, bind_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

/-- **The ghost cut levels return the cut levels' trace.** -/
theorem whirLevelsGF_finCut_eq_K (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ)
    (levels : List Whir.Level) (s : WhirState) :
    whirLevelsGF logN (finCut logN) index levels s =
      (whirLevelsK logN laneFolds eb index levels s).bind fun d ↦ VerifierProgram.ret d.1 :=
  whirLevelsGF_eq_K logN laneFolds eb _ _ (fun index level s rounds ↦ by
    simp only [finCut, finK, bind_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind])
    (fun _ _ _ ↦ rfl) index levels s

/-- **The ghost opening is the cut, then the program left, returning the cut's trace.** -/
theorem verifyStackedOpeningG_eq_K (μ R : ℕ) (claims : List StackClaim) :
    verifyStackedOpeningG μ R claims =
      (verifyStackedOpeningK μ R claims).bind fun d ↦
        d.2.bind fun _ ↦ VerifierProgram.ret d.1 := by
  simp only [verifyStackedOpeningG, verifyStackedOpeningK, verifyWhirG, verifyWhirK, bind_eq,
    VerifierProgram.bind_assoc, whirLevelsG_eq_K]

/-- **The opening is the cut, then the program left.** -/
theorem verifyStackedOpening_eq_K (μ R : ℕ) (claims : List StackClaim) :
    verifyStackedOpening μ R claims =
      (verifyStackedOpeningK μ R claims).bind fun d ↦ d.2 := by
  have hu : ∀ p : VerifierProgram Unit, p.bind (fun _ ↦ VerifierProgram.ret ()) = p := fun p ↦ by
    conv_rhs => rw [← VerifierProgram.bind_ret p]
  rw [← verifyStackedOpeningG_unit, verifyStackedOpeningG_eq_K, VerifierProgram.bind_assoc]
  refine congrArg (VerifierProgram.bind _) (funext fun d ↦ ?_)
  rw [VerifierProgram.bind_assoc]
  exact hu d.2

/-- **The ghost cut returns the cut's trace.** -/
theorem verifyStackedOpeningCut_eq_K (μ R : ℕ) (claims : List StackClaim) :
    verifyStackedOpeningCut μ R claims =
      (verifyStackedOpeningK μ R claims).bind fun d ↦ VerifierProgram.ret d.1 := by
  simp only [verifyStackedOpeningCut, verifyStackedOpeningK, verifyWhirCut, verifyWhirK, bind_eq,
    VerifierProgram.bind_assoc]
  refine congrArg (VerifierProgram.bind _) (funext fun _ ↦
    congrArg (VerifierProgram.bind _) (funext fun c ↦
      congrArg (VerifierProgram.bind _) (funext fun config ↦ ?_)))
  exact whirLevelsGF_finCut_eq_K _ _ _ _ _ _

end
end LeanVM.Protocol.Whir.Sound
