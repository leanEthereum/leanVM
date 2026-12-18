module

public import LeanVM.Pcs.Params.Deployed
public import LeanVM.Pcs.Ladder
public import LeanVM.Protocol.Compile.SpecRules.Cert

/-!
# The doom certificate of leanPCS's verifier

The random-oracle engine takes a verifier program from the empty history with a doom certificate
(`CertG`). leanPCS's verifier runs `verifyWhir` on a statement: a commitment, a claim and the
commitment's out-of-domain claim. The program of the certificate reads the statement first.

* `rootReads`, `pcsProgramOn`, `pcsProgramI`: the commitment of level `0`, then the point, the
  out-of-domain point, the value and the out-of-domain value as scalars (`rootHistory`), then the
  opening, returning its trace (`verifyWhirG`). The verifier's run starts after the statement.
* `Static shape W₀ point oodPoint value oodValue`: **the static condition**: some candidate of
  the committed word `W₀` at level `0`'s threshold (`thr0`) satisfies the claim and the
  out-of-domain claim. `StaticG shape h`: the history `h` holds a root history, and whenever its
  root history is that of a word, a claim and an out-of-domain claim, they are `Static`.
* `pcsSpecOn`: the program from the empty history. After the statement the doom is "`StaticG`, or
  every candidate violates one of the two claims", which holds whatever the statement; from the
  second the opening does not return (`deployedOpeningSpec`), so an accepting return satisfies
  `StaticG`.
* `pcsCert : CertG (pcsProgramI shape) (StaticG shape)` and `pcsCert_bound`: every group's escape,
  after the grind before it, is at most `pcsEps = 2^-160`.
-/

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd VerifierProgram

@[expose] public section

variable (shape : Shape)

/-! ## The program -/

/-- The height of the tree of level `0`: `2^(n − 6 + ν_0)` leaves. -/
def rootHeight : ℕ := shape.n - laneBits + shape.logInvRate

/-- **The statement's part of the program**: the commitment of level `0`, the point, the
out-of-domain point, the value and the out-of-domain value. -/
def rootReads : VerifierProgram (List E × List E × E × E) :=
  readCommitment (rootHeight shape) (2 ^ laneBits) (2 ^ laneBits) >>= fun _ ↦
  readScalars shape.n >>= fun point ↦
  readScalars shape.n >>= fun oodPoint ↦
  readScalar >>= fun value ↦
  readScalar >>= fun oodValue ↦
  VerifierProgram.ret (point, oodPoint, value, oodValue)

/-- **The program of an opening on `levels`**: the statement, then the opening of its two claims,
accepting where the opening returns. -/
def pcsProgramOn (levels : List Level) : VerifierProgram Bool :=
  (rootReads shape).bind fun r ↦
    (verifyWhirG levels shape.n r.1 r.2.2.1 r.2.1 r.2.2.2).bind fun _ ↦ VerifierProgram.ret true

/-- **The program of an opening at a shape**, on the levels of its ladder. -/
def pcsProgramI : VerifierProgram Bool :=
  pcsProgramOn shape ((ladder shape.n shape.logInvRate).getD [])

/-- **The root history of a statement**: the commitment of the word `W₀`, then the statement's
scalars. -/
def rootHistory (W₀ : Word) (point oodPoint : List E) (value oodValue : E) : List Ev :=
  Ev.commit (rootHeight shape) (2 ^ laneBits) W₀ ::
    (point ++ oodPoint ++ [value, oodValue]).map Ev.read

/-- The length of a root history: the commitment, two points and two values. -/
def rootLen (n : ℕ) : ℕ := 2 * n + 3

theorem length_rootHistory (W₀ : Word) (point oodPoint : List E) (value oodValue : E)
    (hpoint : point.length = shape.n) (hood : oodPoint.length = shape.n) :
    (rootHistory shape W₀ point oodPoint value oodValue).length = rootLen shape.n := by
  simp only [rootHistory, rootLen, List.length_cons, List.length_map, List.length_append, hpoint,
    hood, List.length_nil]
  omega

/-- The commitment of a root history. -/
theorem commits_rootHistory (W₀ : Word) (point oodPoint : List E) (value oodValue : E) :
    commits (rootHistory shape W₀ point oodPoint value oodValue) =
      [(rootHeight shape, 2 ^ laneBits, W₀)] := by
  have h : ∀ l : List E, commits (l.map Ev.read) = [] := fun l ↦ by
    induction l with
    | nil => rfl
    | cons x l ih => exact ih
  rw [rootHistory, commits, h]

variable {shape} in
/-- **A root history names its statement**: root histories of points of equal lengths are equal
only for the same word, points and values. -/
theorem rootHistory_inj {W₀ W₀' : Word} {point oodPoint point' oodPoint' : List E}
    {value oodValue value' oodValue' : E} (hpoint : point.length = point'.length)
    (h : rootHistory shape W₀ point oodPoint value oodValue =
      rootHistory shape W₀' point' oodPoint' value' oodValue') :
    W₀ = W₀' ∧ point = point' ∧ oodPoint = oodPoint' ∧ value = value' ∧
      oodValue = oodValue' := by
  simp only [rootHistory, List.cons.injEq, Ev.commit.injEq, true_and] at h
  obtain ⟨hW, hl⟩ := h
  have hl' := List.map_injective_iff.mpr (fun _ _ h ↦ Ev.read.inj h) hl
  rw [List.append_assoc, List.append_assoc] at hl'
  obtain ⟨h1, h2⟩ := List.append_inj hl' hpoint
  have hlen := congrArg List.length h2
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  obtain ⟨h3, h4⟩ := List.append_inj h2 (by omega)
  simp only [List.cons.injEq, and_true] at h4
  exact ⟨hW, h1, h3, h4.1, h4.2⟩

/-! ## The static condition -/

/-- **The static condition** of a committed word, a claim and an out-of-domain claim: some
candidate of the word at level `0`'s threshold satisfies both claims. -/
def Static (W₀ : Word) (point oodPoint : List E) (value oodValue : E) : Prop :=
  ∃ q ∈ Candidates shape.n shape.logInvRate (thr0 shape) W₀,
    StackClaim.Holds shape.n (eqEval point, value) q ∧
      StackClaim.Holds shape.n (eqEval oodPoint, oodValue) q

/-- **The static condition of a history**: it holds a root history, and whenever its root history
is that of the word `W₀`, a claim and an out-of-domain claim, they are `Static`. -/
def StaticG (h : List Ev) : Prop :=
  rootLen shape.n ≤ h.length ∧ ∀ (W₀ : Word) (point oodPoint : List E) (value oodValue : E),
    WellShaped (2 ^ laneBits) W₀ → point.length = shape.n → oodPoint.length = shape.n →
    h.take (rootLen shape.n) = rootHistory shape W₀ point oodPoint value oodValue →
    Static shape W₀ point oodPoint value oodValue

/-- The static condition is one of the root history: later events keep it. -/
theorem staticG_append (h l : List Ev) (hs : StaticG shape h) : StaticG shape (h ++ l) :=
  ⟨by simp; have := hs.1; omega, by rw [List.take_append_of_le_length hs.1]; exact hs.2⟩

/-! ## The statement -/

/-- A scalar, the history recorded. -/
noncomputable def readTrack {εmax T : ENNReal} (I : List Ev → Prop) (hT : T ≤ εmax) :
    Spec readScalar I (fun x h ↦ ∃ h', I h' ∧ h = h' ++ [Ev.read x]) εmax 0 T :=
  Spec.readE (fun h₀ _ hI ↦ ⟨h₀, hI, rfl⟩) hT

/-- `n` scalars, the history recorded. -/
noncomputable def readNTrack {εmax : ENNReal} (I : List Ev → Prop) :
    (n : ℕ) → Spec (readScalars n) I
      (fun xs h ↦ xs.length = n ∧ ∃ h', I h' ∧ h = h' ++ xs.map Ev.read) εmax 0 0
  | 0 => (Spec.ret (Post := fun xs h ↦ xs.length = 0 ∧ ∃ h', I h' ∧ h = h' ++ xs.map Ev.read)
      (T := 0) []).mono (fun h hI ↦ ⟨rfl, h, hI, by simp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1 => (readTrack I zero_le).bind' fun x ↦
      (readNTrack (fun h ↦ ∃ h', I h' ∧ h = h' ++ [Ev.read x]) n).bind' fun xs ↦
        (Spec.ret (Post := fun xs h ↦ xs.length = n + 1 ∧
            ∃ h', I h' ∧ h = h' ++ xs.map Ev.read) (T := 0) (x :: xs)).mono
          (fun h hp ↦ by
            obtain ⟨hl, h'', ⟨h', hI, rfl⟩, rfl⟩ := hp
            exact ⟨by simp [hl], h', hI, by simp⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- After the statement: the history is the root history of a well-shaped word and the scalars
read. -/
def RootAt (r : List E × List E × E × E) (h : List Ev) : Prop :=
  ∃ W₀ : Word, WellShaped (2 ^ laneBits) W₀ ∧ r.1.length = shape.n ∧ r.2.1.length = shape.n ∧
    h = rootHistory shape W₀ r.1 r.2.1 r.2.2.1 r.2.2.2

/-- **The statement's part**: from the empty history, `rootReads` leaves the root history of a
well-shaped word and the scalars it returns; its last scalar may be followed by a group of lead
`T`. -/
noncomputable def rootReadsSpec {εmax T : ENNReal} (hT : T ≤ εmax) :
    Spec (rootReads shape) (fun h ↦ h = []) (fun r h ↦ RootAt shape r h) εmax 0 T :=
  (Spec.commitP (Pre := fun h ↦ h = [])
    (Post := fun _ h ↦ ∃ W₀ : Word, WellShaped (2 ^ laneBits) W₀ ∧
      h = [Ev.commit (rootHeight shape) (2 ^ laneBits) W₀]) _ _ _
    (fun h₀ W hp hW ↦ ⟨W, hW, by rw [hp]; rfl⟩) zero_le).bind' fun _ ↦
  (readNTrack _ shape.n).bind' fun point ↦
  (readNTrack _ shape.n).bind' fun oodPoint ↦
  (readTrack _ zero_le).bind' fun value ↦
  (readTrack _ hT).bind' fun oodValue ↦
  (Spec.ret (Post := fun r h ↦ RootAt shape r h) (T := T)
    (point, oodPoint, value, oodValue)).mono
    (fun h hp ↦ by
      obtain ⟨h4, ⟨h3, ⟨hl2, h2, ⟨hl1, h1, ⟨W₀, hW, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hp
      exact ⟨W₀, hW, hl1, hl2, by simp [rootHistory]⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The opening -/

variable {shape}

/-- **The doom after the statement**: unless the static condition holds, every candidate of the
committed word violates the claim or the out-of-domain claim. -/
theorem stackedPre_of_root (r : List E × List E × E × E) {h : List Ev} (hr : RootAt shape r h)
    (hS : ¬ StaticG shape h) :
    StackedPre shape.n shape.logInvRate (thr0 shape)
      (openingClaims r.1 r.2.2.1 r.2.1 r.2.2.2) (fun _ ↦ True) (commits h) := by
  obtain ⟨W₀, hW, h1, h2, rfl⟩ := hr
  have hlen := length_rootHistory shape W₀ r.1 r.2.1 r.2.2.1 r.2.2.2 h1 h2
  rw [commits_rootHistory]
  refine ⟨⟨rfl, W₀, rfl, hW⟩, fun q hq _ ↦ ?_⟩
  by_contra hno
  refine hS ⟨hlen.ge, fun W₀' point oodPoint value oodValue _ hp _ heq ↦ ?_⟩
  rw [List.take_of_length_le hlen.le] at heq
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := rootHistory_inj (h1.trans hp.symm) heq
  rw [wordOf_eq (i := 0) rfl] at hq
  refine ⟨q, hq, ?_, ?_⟩
  · by_contra hc
    exact hno ⟨_, by simp [openingClaims], hc⟩
  · by_contra hc
    exact hno ⟨_, by simp [openingClaims], hc⟩

open Classical in
variable (shape) in
/-- **The opening after the statement**: it returns only where the static condition holds. -/
noncomputable def bodySpec (hv : shape.Valid) {levels : List Level}
    (hc : ladder shape.n shape.logInvRate = some levels) (r : List E × List E × E × E) :
    Spec (verifyWhirG levels shape.n r.1 r.2.2.1 r.2.1 r.2.2.2) (fun h ↦ RootAt shape r h)
      (fun _ h ↦ False ∨ StaticG shape h) pcsEps (eBatch 2 (listMax0 shape)) 0 :=
  if hl : r.1.length = shape.n ∧ r.2.1.length = shape.n then
    (orInvSpec ((deployedOpeningSpec hv hc r.1 r.2.1 r.2.2.1 r.2.2.2 hl.1 hl.2 fun _ ↦ True).mono
        (Pre' := fun h ↦ RootAt shape r h ∧ ¬ StaticG shape h)
        (Post' := fun _ _ ↦ False)
        (fun _ hp ↦ stackedPre_of_root r hp.1 hp.2)
        (fun tr h hg ↦ by
          obtain ⟨q, -, hq⟩ := traceGood_cands hv (fun _ ↦ True) tr (commits h) hg
          exact hq trivial)
        le_rfl le_rfl le_rfl)
      (StaticG shape) (staticG_append shape)).mono
      (fun h hp ↦ by
        by_cases hS : StaticG shape h
        · exact Or.inr hS
        · exact Or.inl ⟨hp, hS⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hl (by
      obtain ⟨W₀, -, h1, h2, -⟩ := hp
      exact ⟨h1, h2⟩))
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

variable (shape) in
/-- **The specification of the program on the levels of a valid shape**, from the empty history:
every group at most `pcsEps` after its grind, and an accepting return satisfies the static
condition. -/
noncomputable def pcsSpecOn (hv : shape.Valid) {levels : List Level}
    (hc : ladder shape.n shape.logInvRate = some levels) :
    Spec (pcsProgramOn shape levels) (fun h ↦ h = [])
      (fun b h ↦ b = false ∨ StaticG shape h) pcsEps 0 0 :=
  (rootReadsSpec shape (eBatch_le hv)).bind fun r ↦
  (bodySpec shape hv hc r).bind fun _ ↦
  (Spec.ret (Post := fun b h ↦ b = false ∨ StaticG shape h) (T := 0) true).mono
    (fun _ hp ↦ Or.inr (hp.elim False.elim id)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- The program of a valid shape is the program on its levels. -/
theorem pcsProgramI_eq {levels : List Level}
    (hc : ladder shape.n shape.logInvRate = some levels) :
    pcsProgramOn shape levels = pcsProgramI shape := by
  rw [pcsProgramI, hc]
  rfl

variable (shape) in
/-- **The specification of the program of a valid shape** from the empty history. -/
noncomputable def pcsSpec0 (hv : shape.Valid) :
    Spec (pcsProgramI shape) (fun h ↦ h = []) (fun b h ↦ b = false ∨ StaticG shape h)
      pcsEps 0 0 :=
  Spec.congr (pcsProgramI_eq (ladder_facts hv).choose_spec.1)
    (pcsSpecOn shape hv (ladder_facts hv).choose_spec.1)

/-- A specification from the empty history, read from no history: its potential is the same. -/
theorem monoFalse_V {P : VerifierProgram Bool} {Post : Bool → List Ev → Prop} {εmax : ENNReal}
    (S : Spec P (fun h ↦ h = []) Post εmax 0 0) (h₀ l : List Ev) :
    (S.mono (Pre' := fun _ ↦ False) (fun _ h ↦ h.elim) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).V
      h₀ l = S.V h₀ l := rfl

variable (shape) in
/-- The specification of the program of a valid shape, as a certificate reads it. -/
noncomputable def pcsSpecF (hv : shape.Valid) :
    Spec (pcsProgramI shape) (fun _ ↦ False) (fun b h ↦ b = false ∨ StaticG shape h)
      pcsEps 0 0 :=
  (pcsSpec0 shape hv).mono (fun _ h ↦ h.elim) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

variable (shape) in
/-- **The doom certificate of leanPCS's verifier**: from doom, it accepts only where the static
condition holds. -/
noncomputable def pcsCert (hv : shape.Valid) : CertG (pcsProgramI shape) (StaticG shape) :=
  (pcsSpecF shape hv).toCertG

/-- **The certificate's bound**: every group's escape, after the grind before it, is at most
`pcsEps = 2^-160`. -/
theorem pcsCert_bound (hv : shape.Valid) (h : List Ev) :
    (2 : ENNReal)⁻¹ ^ grindBits h * (pcsCert shape hv).ε h ≤ pcsEps :=
  Spec.toCertG_bound (pcsSpecF shape hv) (fun _ ↦ by
    rw [pcsSpecF, monoFalse_V]
    exact ((pcsSpec0 shape hv).start_V [] rfl).trans zero_le) h

end
end LeanPcs
