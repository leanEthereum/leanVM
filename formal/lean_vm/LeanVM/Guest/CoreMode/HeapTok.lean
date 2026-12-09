module

public import LeanVM.Guest.CoreMode.HeapCSig
public import LeanVM.Prover.ExecuteMem

/-!
# Heap cells holding a token

A heap signature's entries are words or `KECCAK` tokens (`HSig.tk`), and a function's values are words or tokens
(`HCert.tv`). The heap check runs once per kind over the same code: `HSig.view κ G` keeps the entries of one kind
(`false` words, `true` tokens), `HCert.atK κ H` is the certificate of that pass (its own signature's view, the pass's
witnesses, `HCert.tok = κ`, so that its `load`s of the other kind and, in the token pass, its hints are not its events,
`HCert.kindOk`), and `sigK κ sigOf` its callees' views. The facts of the word pass are `WrittenC` at these; those of the
token pass, `TokC`, hold a token in memory (`TokK`), as the written ones are written (`WrK`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Prover.Exec (Mem maxCells)

@[expose] public section

/-- The address `y` is a cell holding a token in `m`. -/
def TokK (m : Mem) (y : K) : Prop := ∃ x, y = g ^ x ∧ x < maxCells ∧ (m.tokenOf x).isSome = true

theorem TokK.mono {m m' : Mem} (hle : m ≤ m') {y : K} (h : TokK m y) : TokK m' y := by
  obtain ⟨x, h1, h2, h3⟩ := h
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp h3
  exact ⟨x, h1, h2, by rw [hle.tok x j hj]; rfl⟩

/-- Entry `i` of the field coded `f` holds a token. -/
def HSig.isTk (G : HSig) (f i : ℕ) : Bool := G.tk.any fun p ↦ Nat.beq p.1 f && Nat.beq p.2 i

/-- The entries of `l` (the field coded `f`) of kind `κ`. -/
def HSig.kind {α : Type} (G : HSig) (κ : Bool) (f : ℕ) (l : List α) : List α :=
  (l.zipIdx.filter fun p ↦ G.isTk f p.2 == κ).map (·.1)

/-- **The signature's entries of kind `κ`**: its words (`false`: the word fields kept, `postV` naming the words'
`post` entries), or its tokens (`true`: no word field, no ghost). Without a token entry, the words' view is the
signature and the tokens' has no entry. -/
def HSig.view (κ : Bool) (G : HSig) : HSig :=
  bif κ then
    (bif G.tk.isEmpty then { term := G.term, retM := G.retM, retEq := G.retEq, gw := G.gw, nv := G.nv } else
      { pre := G.kind true 0 G.pre, preR := G.kind true 1 G.preR, preP := G.kind true 2 G.preP,
        post := G.kind true 3 G.post, postR := G.kind true 4 G.postR, postP := G.kind true 5 G.postP,
        term := G.term, retM := G.retM, retEq := G.retEq, gw := G.gw, nv := G.nv })
  else
    (bif G.tk.isEmpty then G else
      { G with pre := G.kind false 0 G.pre, preR := G.kind false 1 G.preR, preP := G.kind false 2 G.preP,
               post := G.kind false 3 G.post, postR := G.kind false 4 G.postR, postP := G.kind false 5 G.postP,
               tk := [] })

/-- **The callees' signatures of the pass of kind `κ`.** -/
def sigK (κ : Bool) (sigOf : FnId → HSig) (f : FnId) : HSig := (sigOf f).view κ

/-- An arm's witnesses of the pass of kind `κ`. -/
def HArm.atK (κ : Bool) (a : HArm) : HArm :=
  bif κ then { a with calls := a.callsT, rets := a.retsT } else a

/-- **The certificate of the pass of kind `κ`**: the own signature's view, the pass's witnesses, `tok = κ`; the token
pass with no frame run cell, word at a cell or ghost word (word facts all). -/
def HCert.atK (κ : Bool) (H : HCert) : HCert :=
  bif κ then
    { H with sig := H.sig.view true, tok := true, calls := H.callsT, rets := H.retsT, fas := [], ders := [],
             gargs := [], arms := H.arms.map (HArm.atK true) }
  else { H with sig := H.sig.view false, tok := false }

theorem sigK_self {sigOf : FnId → HSig} {f : FnId} {H : HCert} (h : sigOf f = H.sig) (κ : Bool) :
    sigK κ sigOf f = (H.atK κ).sig := by
  cases κ <;> simp [sigK, HCert.atK, h]

/-- **Written after the events `es`, in the word pass.** -/
abbrev WrittenD (sigOf : FnId → HSig) (H : HCert) (rd : Reader) (σ : Val) (ws0 : List E) (es : List Ev) (x : K) :
    Prop :=
  WrittenC (sigK false sigOf) (H.atK false) rd σ ws0 es x

/-- **Holding a token after the events `es`**: the token pass's facts, the own preconditions' token entries at the
parameters' words `ws0`, a token value's `load` that stores, an entered call's token guarantees. -/
abbrev TokC (sigOf : FnId → HSig) (H : HCert) (rd : Reader) (σ : Val) (ws0 : List E) (es : List Ev) (x : K) : Prop :=
  WrittenC (sigK true sigOf) (H.atK true) rd σ ws0 es x

theorem WrittenC.mono_es {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {σ : Val} {ws0 : List E}
    {es es' : List Ev} (hs : ∀ e ∈ es, e ∈ es') {x : K} (h : WrittenC sigOf H rd σ ws0 es x) :
    WrittenC sigOf H rd σ ws0 es' x :=
  h.imp id fun ⟨e, he, hw⟩ ↦ ⟨e, hs e he, hw⟩

theorem TokC.mono_es {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {σ : Val} {ws0 : List E} {es es' : List Ev}
    (hs : ∀ e ∈ es, e ∈ es') {x : K} (h : TokC sigOf H rd σ ws0 es x) : TokC sigOf H rd σ ws0 es' x :=
  WrittenC.mono_es hs h

/-- No token entry: the words' view is the signature. -/
theorem HSig.view_false_nil {G : HSig} (h : G.tk = []) : G.view false = G := by
  simp [HSig.view, h]

theorem HSig.view_term (κ : Bool) (G : HSig) : (G.view κ).term = G.term := by
  cases κ <;> cases h : G.tk.isEmpty <;> simp [HSig.view, h]

theorem HSig.view_retM (κ : Bool) (G : HSig) : (G.view κ).retM = G.retM := by
  cases κ <;> cases h : G.tk.isEmpty <;> simp [HSig.view, h]

theorem HSig.view_retEq (κ : Bool) (G : HSig) : (G.view κ).retEq = G.retEq := by
  cases κ <;> cases h : G.tk.isEmpty <;> simp [HSig.view, h]

theorem HSig.view_gw (κ : Bool) (G : HSig) : (G.view κ).gw = G.gw := by
  cases κ <;> cases h : G.tk.isEmpty <;> simp [HSig.view, h]

theorem HSig.view_true_postV (G : HSig) : (G.view true).postV = [] := by
  cases h : G.tk.isEmpty <;> simp [HSig.view, h]

/-- A call's callee's returned words in the word pass give them in the token pass. -/
theorem evM_tok {sigOf : FnId → HSig} {rd : Reader} {σ : Val} {e : Ev} (h : EvM (sigK false sigOf) rd σ e) :
    EvM (sigK true sigOf) rd σ e := by
  cases e with
  | call g args rets =>
    obtain ⟨h1, -, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · intro k c hk
      exact h1 k c (by simpa [sigK, HSig.view_retM] using hk)
    · intro i m hm
      simp [sigK, HSig.view_true_postV] at hm
    · intro p hp
      exact h3 p (by simpa [sigK, HSig.view_retEq] using hp)
  | _ => trivial

/-- **An atom's token**: a token value's `load`, at its cell. -/
theorem evW_atK_true {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {σ : Val} {a : Atom} {x : K}
    (h : EvW sigOf (H.atK true) rd σ (.atom a) x) :
    ∃ d p off, a = .load d p off ∧ H.isTv d = true ∧ x = cellAt σ p off := by
  obtain ⟨hk, hw⟩ := h
  cases a with
  | load d p off =>
    refine ⟨d, p, off, rfl, ?_, hw⟩
    simpa [HCert.kindOk, kindB, HCert.atK, HCert.isTv] using hk
  | hint _ => simp [HCert.kindOk, kindB, HCert.atK] at hk
  | _ => simp [Writes] at hw

/-- **An atom's write in the word pass**: a word value's `load`, at its cell, or a hint's. -/
theorem evW_atK_false {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {σ : Val} {a : Atom} {x : K}
    (h : EvW sigOf (H.atK false) rd σ (.atom a) x) :
    Writes σ a x ∧ ∀ d p off, a = .load d p off → H.isTv d = false := by
  obtain ⟨hk, hw⟩ := h
  refine ⟨hw, fun d p off ha ↦ ?_⟩
  subst ha
  simpa [HCert.kindOk, kindB, HCert.atK, HCert.isTv] using hk

end

end LeanVM.Guest.CoreMode
