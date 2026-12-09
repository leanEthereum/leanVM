/-
  LeanVM.Guest.B1.Sig.LinkAt

  A link's walk, statement by command: the `KECCAK` atoms, `match`es, `dispatch`es and calls of a
  block answer, in order, the commands of their kinds.
-/

module

public import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.CoreLemmas
import Mathlib.Data.List.Forall2

/-!
# What a link says at each statement

The link's walk (`Map.stmts`) answers each statement of a block with the commands it consumes: a
`KECCAK` atom one `Cmd.keccak` or `Cmd.hash2`, a `match` or a `dispatch` one `Cmd.match_`, a call
one `Cmd.call`, and no other statement any of these (`stmtKey`, `cmdKey`). So the key statements
and the key commands correspond in order (`stmts_link`): at a valuation `σ` from known values, a
`KECCAK` atom's words are its command's terms at the names' words `m.rho σ`, its immediate and
flags the command's; a `match`'s selector word is its command's, and its arms are answered from
values known there (`armLink`); a call's words are its command's (`KeyLink`). Pieces of a block
cut as the link's checks are (`SegsLink`, `PiecesLink`) correspond the same way.

`nthPos p l n` is the position in `l` of the `n`-th element `p` selects (`getElem?_nthPos`), so a
key statement found among a block's key statements has a place in the block.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

variable {X : Type} [DecidableEq X]

/-! ## Key statements and commands -/

/-- A statement the link answers with a key command: a `KECCAK` atom, a `match`, a `dispatch`, a
call. -/
def stmtKey : Stmt → Bool
  | .atom (.keccak ..) => true
  | .match_ .. => true
  | .dispatch .. => true
  | .call .. => true
  | _ => false

/-- A command only a key statement answers. -/
def cmdKey : Cmd X → Bool
  | .keccak .. => true
  | .hash2 .. => true
  | .match_ .. => true
  | .call .. => true
  | _ => false

/-- **What the link says of a key statement and its command**, at `σ` and the names' words
`m.rho σ`. -/
def KeyLink (m : Map X) (C : CallRel) (rd : Reader) (σ : Val) (kret : List E → Prop) :
    Stmt → Cmd X → Prop
  | .atom (.keccak msgs tok outs imm flags), .keccak tmsgs ttok touts imm' flags' =>
    imm = imm' ∧ flags = flags' ∧ msgs.map σ = tmsgs.map (Tm.eval (m.rho σ)) ∧
      σ tok = ttok.eval (m.rho σ) ∧ outs.map σ = touts.map (Tm.eval (m.rho σ))
  | .atom (.keccak ..), .hash2 .. => True
  | .match_ x arms, .match_ tc rarms =>
    σ x = tc.eval (m.rho σ) ∧ ∃ K next, m.Known σ K ∧ m.arms K arms rarms = true ∧
      Stmt.HoldsArms C rd σ x 0 arms next kret
  | .dispatch .., .match_ .. => True
  | .call f args rets, .call f' _ targs trets =>
    f = f' ∧ args.map σ = targs.map (Tm.eval (m.rho σ)) ∧ rets.map σ = trets.map (Tm.eval (m.rho σ)) ∧
      C f (args.map σ) (rets.map σ)
  | _, _ => False

/-! ## One statement -/

variable {m : Map X}

/-- An answer reads its values, which are their terms', and leaves the commands after its own. -/
theorem answer_link {σ : Val} :
    ∀ {K K' : ℕ} {ds : List V} {ts : List (Tm X)} {rs rs' : List (Cmd X)},
      m.answer K ds ts rs = some (K', rs') → m.Known σ K →
      m.Known σ K' ∧ rs' = rs ∧ ds.map σ = ts.map (Tm.eval (m.rho σ))
  | _, _, [], [], _, _, h, hK => by
    simp only [Map.answer_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hK, rfl, rfl⟩
  | _, _, d :: ds, t :: ts, _, _, h, hK => by
    simp only [Map.answer_cons, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
    obtain ⟨K1, h1, he, h2⟩ := h
    obtain ⟨hK1, e⟩ := Map.use_fwd h1 hK
    obtain ⟨hK2, hr, es⟩ := answer_link h2 hK1
    exact ⟨hK2, hr, by rw [List.map_cons, List.map_cons, e, Tm.eqb_sound he, es]⟩
  | _, _, [], _ :: _, _, _, h, _ | _, _, _ :: _, [], _, _, h, _ => by
    simp [(Map.answer_mismatch _ _ _).1, (Map.answer_mismatch _ _ _).2] at h

/-- An assignment consumes at most an `eq` command. -/
theorem assign_used {K K' : ℕ} {d : V} {t : Tm X} {rs rs' : List (Cmd X)}
    (h : m.assign K d t rs = some (K', rs')) : ∃ used, rs = used ++ rs' ∧ used.filter cmdKey = [] := by
  rw [Map.assign_def] at h
  split at h
  · cases h
    exact ⟨[], rfl, rfl⟩
  · simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    exact ⟨[_], rfl, rfl⟩
  · cases h

/-- The commands a statement consumes, and what the link says of it if it is a key statement. -/
def StmtUsed (m : Map X) (C : CallRel) (rd : Reader) (σ : Val) (kret : List E → Prop) (s : Stmt)
    (rs rs' : List (Cmd X)) : Prop :=
  ∃ used, rs = used ++ rs' ∧
    List.Forall₂ (KeyLink m C rd σ kret) ([s].filter stmtKey) (used.filter cmdKey)

theorem stmtUsed_none {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} {s : Stmt}
    {rs rs' : List (Cmd X)} (hs : stmtKey s = false) (used : List (Cmd X)) (hr : rs = used ++ rs')
    (hu : used.filter cmdKey = []) : StmtUsed m C rd σ kret s rs rs' :=
  ⟨used, hr, by rw [List.filter_singleton, hs, hu]; exact .nil⟩

theorem stmtUsed_one {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} {s : Stmt}
    {c : Cmd X} {rs' : List (Cmd X)} (hs : stmtKey s = true) (hc : cmdKey c = true)
    (h : KeyLink m C rd σ kret s c) : StmtUsed m C rd σ kret s (c :: rs') rs' :=
  ⟨[c], rfl, by rw [List.filter_singleton, hs, List.filter_singleton, hc]; exact .cons h .nil⟩

/-- **An atom the walk answers**: what it consumes, from known values. -/
theorem atom_used {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} {K K' : ℕ} {a : Atom}
    {rs rs' : List (Cmd X)} (h : m.atom K a rs = some (K', rs')) (hK : m.Known σ K) :
    StmtUsed m C rd σ kret (.atom a) rs rs' := by
  unfold Map.atom at h
  split at h
  · obtain ⟨u, hu, hf⟩ := assign_used h
    exact stmtUsed_none rfl u hu hf
  · obtain ⟨K1, -, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hu, hf⟩ := assign_used h2
    exact stmtUsed_none rfl u hu hf
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h3⟩ := h
    obtain ⟨u, hu, hf⟩ := assign_used h3
    exact stmtUsed_none rfl u hu hf
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h3⟩ := h
    obtain ⟨u, hu, hf⟩ := assign_used h3
    exact stmtUsed_none rfl u hu hf
  · split at h
    · obtain ⟨-, rfl, -⟩ := answer_link h hK
      exact stmtUsed_none rfl [_] rfl rfl
    · cases h
  · split at h
    · obtain ⟨-, rfl, -⟩ := answer_link h hK
      exact stmtUsed_none rfl [_] rfl rfl
    · cases h
  · split at h
    · obtain ⟨-, rfl, -⟩ := answer_link h hK
      exact stmtUsed_one rfl rfl trivial
    · cases h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hl, rfl⟩, rfl⟩ := hc
      obtain ⟨-, rfl, e⟩ := answer_link h hK
      rw [List.map_append, List.map_append] at e
      obtain ⟨e1, e2⟩ := List.append_inj e (by simp [hl])
      simp only [List.map_cons, List.cons.injEq] at e2
      exact stmtUsed_one rfl rfl ⟨rfl, rfl, e1, e2.1, e2.2⟩
    · cases h
  · obtain ⟨-, rfl, -⟩ := answer_link h hK
    exact stmtUsed_none rfl [_] rfl rfl
  · obtain ⟨-, rfl, -⟩ := answer_link h hK
    exact stmtUsed_none rfl [_] rfl rfl
  · obtain ⟨-, rfl, -⟩ := answer_link h hK
    exact stmtUsed_none rfl [_] rfl rfl
  · cases h
    exact stmtUsed_none rfl [] rfl rfl
  · cases h

/-- **A statement the walk answers**: what it consumes, from known values. -/
theorem stmt_used {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} :
    ∀ (s : Stmt) {K K' : ℕ} {rs rs' : List (Cmd X)} {next : Prop},
      m.stmt K s rs = some (K', rs') → m.Known σ K → s.Holds C rd σ next kret →
      StmtUsed m C rd σ kret s rs rs'
  | .atom a, _, _, _, _, _, h, hK, _ => by
    rw [Map.stmt, Map.atomK_eq] at h
    exact atom_used h hK
  | .ite c z n, _, _, _, _, _, h, _, _ => by
    rw [Map.stmt] at h
    unfold Map.branch at h
    split at h <;>
      simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, reduceCtorEq] at h
    obtain ⟨K1, -, -, h2⟩ := h
    split at h2 <;> cases h2
    exact stmtUsed_none rfl [_] rfl rfl
  | .match_ x arms, K, K', rs, rs', next, h, hK, hs => by
    rcases rs with _ | ⟨_ | _ | _ | _ | _ | _ | ⟨tc, rarms⟩ | _, rs⟩ <;> rw [Map.stmt] at h <;>
      try cases h
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨K1, h1, ⟨hc, ha⟩, rfl, rfl⟩ := h
    obtain ⟨hK1, ec⟩ := Map.use_fwd h1 hK
    rw [Stmt.Holds] at hs
    exact stmtUsed_one rfl rfl ⟨by rw [ec, Tm.eqb_sound hc], K1, next, hK1, ha, hs⟩
  | .call f args rets, K, K', rs, rs', next, h, hK, hs => by
    rw [Map.stmt] at h
    unfold Map.callK at h
    split at h
    · split at h
      · rename_i hb
        rw [Bool.and_eq_true] at hb
        obtain rfl := Nat.eq_of_beq_eq_true hb.1
        obtain ⟨-, rfl, e⟩ := answer_link h hK
        rw [appR_eq, appR_eq, List.map_append, List.map_append] at e
        obtain ⟨e1, e2⟩ := List.append_inj e (by simp [Nat.eq_of_beq_eq_true hb.2])
        rw [Stmt.Holds] at hs
        exact stmtUsed_one rfl rfl ⟨rfl, e1, e2, hs.1⟩
      · cases h
    · cases h
  | .callIf c f args, K, _, rs, _, _, h, hK, _ => by
    rw [Map.stmt] at h
    unfold Map.callIfK at h
    split at h
    · simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
      obtain ⟨K1, h1, -, h2⟩ := h
      obtain ⟨-, rfl, -⟩ := answer_link h2 (Map.use_fwd h1 hK).1
      exact stmtUsed_none rfl [_] rfl rfl
    · cases h
  | .dispatch x fs args rets, K, K', rs, rs', next, h, hK, hs => by
    rcases rs with _ | ⟨_ | _ | _ | _ | _ | _ | ⟨tc, rarms⟩ | _, rs⟩ <;> rw [Map.stmt] at h <;>
      try cases h
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨K1, -, -, rfl, rfl⟩ := h
    exact stmtUsed_one rfl rfl trivial
  | .ret _, _, _, _, _, _, h, _, _ => by rw [Map.stmt] at h; cases h

/-! ## Blocks, arms, pieces -/

theorem filter_cons_eq {α : Type} (p : α → Bool) (a : α) (l : List α) :
    (a :: l).filter p = [a].filter p ++ l.filter p := by
  rw [← List.filter_append]; rfl

/-- **A block the walk answers**: its key statements and the key commands it consumes correspond. -/
theorem stmts_link {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} :
    ∀ (ss : List Stmt) {K K' : ℕ} {rs rs' : List (Cmd X)} {next : Prop},
      m.stmts K ss rs = some (K', rs') → m.Known σ K → Stmt.HoldsList C rd σ ss next kret →
      ∃ used, rs = used ++ rs' ∧
        List.Forall₂ (KeyLink m C rd σ kret) (ss.filter stmtKey) (used.filter cmdKey)
  | [], _, _, _, _, _, h, _, _ => by
    rw [Map.stmts] at h
    cases h
    exact ⟨[], rfl, .nil⟩
  | s :: ss, K, K', rs, rs', next, h, hK, hs => by
    rw [Map.stmts] at h
    obtain ⟨⟨K1, rs1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [Stmt.HoldsList] at hs
    obtain ⟨u1, hu1, f1⟩ := stmt_used s h1 hK hs
    obtain ⟨hK1, hn, -⟩ := Map.stmt_fwd (m := m) (C := C) (rd := rd) kret s _ _ _ _ _ h1 hK hs
    obtain ⟨u2, hu2, f2⟩ := stmts_link ss h2 hK1 hn
    refine ⟨u1 ++ u2, by rw [hu1, show rs1 = u2 ++ rs' from hu2, List.append_assoc], ?_⟩
    rw [filter_cons_eq, List.filter_append]
    exact List.rel_append f1 f2

/-- Some arm of a `match` held, at its selector's power of `g`. -/
theorem holdsArms_get {C : CallRel} {rd : Reader} {σ : Val} {x : V} {next : Prop}
    {kret : List E → Prop} : ∀ (j0 : ℕ) (arms : List (List Stmt)),
      Stmt.HoldsArms C rd σ x j0 arms next kret →
      ∃ j, ∃ hj : j < arms.length, σ x = ofK (addressOfIndex (j0 + j)) ∧
        Stmt.HoldsList C rd σ arms[j] next kret
  | _, [], h => by rw [Stmt.HoldsArms] at h; exact h.elim
  | j0, a :: as, h => by
    rw [Stmt.HoldsArms] at h
    rcases h with ⟨hx, ha⟩ | h
    · exact ⟨0, by simp, by simpa using hx, ha⟩
    · obtain ⟨j, hj, hx, ha⟩ := holdsArms_get (j0 + 1) as h
      exact ⟨j + 1, by simp only [List.length_cons]; omega,
        by rw [show j0 + (j + 1) = j0 + 1 + j by omega]; exact hx, ha⟩

/-- Each arm the walk accepts answers its commands' arm exactly. -/
theorem arms_get : ∀ {K : ℕ} (arms : List (List Stmt)) (rarms : List (List (Cmd X))),
    m.arms K arms rarms = true → ∀ j (hj : j < arms.length),
      ∃ hj' : j < rarms.length, ∃ K', m.stmts K arms[j] rarms[j] = some (K', [])
  | _, [], _, _, j, hj => absurd hj (by simp)
  | _, _ :: _, [], h, _, _ => by simp [Map.arms] at h
  | K, a :: as, r :: rs, h, j, hj => by
    rw [Map.arms, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases j with
    | zero =>
      split at h1
      · rename_i k he
        exact ⟨by simp, k, he⟩
      · cases h1
    | succ j =>
      obtain ⟨hj', K', e⟩ := arms_get as rs h2 j (by simpa using hj)
      exact ⟨by simpa using hj', K', e⟩

/-- **A `match` the walk answers, at the arm that held**: its selector is the command's, and the arm's
key statements and its commands' arm's correspond. -/
theorem matchLink_arm {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} {x : V}
    {arms : List (List Stmt)} {tc : Tm X} {rarms : List (List (Cmd X))}
    (h : KeyLink m C rd σ kret (.match_ x arms) (.match_ tc rarms)) :
    σ x = tc.eval (m.rho σ) ∧ ∃ j, ∃ hj : j < arms.length, σ x = ofK (addressOfIndex j) ∧
      ∃ hj' : j < rarms.length,
        List.Forall₂ (KeyLink m C rd σ kret) (arms[j].filter stmtKey) (rarms[j].filter cmdKey) := by
  obtain ⟨hx, K, next, hK, ha, hh⟩ := h
  obtain ⟨j, hj, hxj, hl⟩ := holdsArms_get 0 arms hh
  obtain ⟨hj', K', e⟩ := arms_get arms rarms ha j hj
  obtain ⟨u, hu, f⟩ := stmts_link arms[j] e hK hl
  rw [List.append_nil] at hu
  exact ⟨hx, j, hj, by simpa using hxj, hj', hu ▸ f⟩

/-- Pieces of a block, each answering its commands exactly from the known values `K` (the first) or
`Kc` (the others), leaving those of `Kc` known (`SegsOk`, `SegsOkC` without the call check). -/
def SegsLink (m : Map X) (Kc : ℕ) : ℕ → List (List Stmt) → List (List (Cmd X)) → Prop
  | _, [], [] => True
  | K, p :: P, q :: Q => m.segOk K Kc p q = true ∧ SegsLink m Kc Kc P Q
  | _, _, _ => False

/-- **Pieces the walk answers**: the key statements and the key commands correspond. -/
theorem segs_link {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} {Kc : ℕ}
    {rest : List Stmt} {next : Prop} :
    ∀ (K : ℕ) (P : List (List Stmt)) (Q : List (List (Cmd X))), SegsLink m Kc K P Q →
      m.Known σ K → Stmt.HoldsList C rd σ (P.flatten ++ rest) next kret →
      List.Forall₂ (KeyLink m C rd σ kret) (P.flatten.filter stmtKey) (Q.flatten.filter cmdKey)
  | _, [], [], _, _, _ => .nil
  | K, p :: P, q :: Q, h, hK, hb => by
    obtain ⟨hs, hr⟩ := h
    obtain ⟨k, hk, hkc⟩ := Map.segOk_eq (m := m) hs
    rw [List.flatten_cons, List.append_assoc, holdsList_append] at hb
    obtain ⟨u, hu, f⟩ := stmts_link p hk hK hb
    obtain ⟨hK', hn, -⟩ := Map.stmts_fwd (m := m) (C := C) (rd := rd) kret p _ _ _ _ _ hk hK hb
    have f2 := segs_link Kc P Q hr (Map.known_mono (m := m) hkc hK') hn
    rw [List.append_nil] at hu
    subst hu
    rw [List.flatten_cons, List.flatten_cons, List.filter_append, List.filter_append]
    exact List.rel_append f f2
  | _, [], _ :: _, h, _, _ | _, _ :: _, [], h, _, _ => h.elim

/-- **A body the walk answers**, up to its `ret`: the key statements before it and the key commands
correspond. -/
theorem body_link {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} {next : Prop} :
    ∀ (ss : List Stmt) {K : ℕ} {rs : List (Cmd X)} {rets : List (Tm X)},
      m.body K ss rs rets = true → m.Known σ K → Stmt.HoldsList C rd σ ss next kret →
      ∃ ss1 ss2, ss = ss1 ++ ss2 ∧
        List.Forall₂ (KeyLink m C rd σ kret) (ss1.filter stmtKey) (rs.filter cmdKey)
  | [], _, _, _, h, _, _ => by simp [Map.body] at h
  | s :: ss, K, rs, rets, h, hK, hs => by
    rw [Map.body, Bool.or_eq_true] at h
    rcases h with h | h
    · unfold Map.last at h
      split at h
      · exact ⟨[.ret _], ss, rfl, .nil⟩
      · cases h
    · split at h
      · rename_i p hp
        rw [Stmt.HoldsList] at hs
        obtain ⟨u1, hu1, f1⟩ := stmt_used s hp hK hs
        obtain ⟨hK1, hn, -⟩ := Map.stmt_fwd (m := m) (C := C) (rd := rd) kret s _ _ _ _ _ hp hK hs
        obtain ⟨a, b, hab, f2⟩ := body_link ss h hK1 hn
        refine ⟨s :: a, b, by rw [hab]; rfl, ?_⟩
        rw [hu1, filter_cons_eq, List.filter_append]
        exact List.rel_append f1 f2
      · cases h

/-- **A body in pieces the walk answers**, up to its `ret`. -/
theorem pieces_link {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} {Kc : ℕ}
    {rets : List (Tm X)} {next : Prop} :
    ∀ (K : ℕ) (P : List (List Stmt)) (Q : List (List (Cmd X))), m.Pieces Kc rets K P Q →
      m.Known σ K → Stmt.HoldsList C rd σ P.flatten next kret →
      ∃ ss1 ss2, P.flatten = ss1 ++ ss2 ∧
        List.Forall₂ (KeyLink m C rd σ kret) (ss1.filter stmtKey) (Q.flatten.filter cmdKey)
  | K, [ss], [rs], h, hK, hb => by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hb ⊢
    exact body_link ss h hK hb
  | K, ss :: s' :: P, rs :: r' :: Q, h, hK, hb => by
    obtain ⟨hs, hr⟩ := h
    obtain ⟨k, hk, hkc⟩ := Map.segOk_eq (m := m) hs
    rw [List.flatten_cons, holdsList_append] at hb
    obtain ⟨u, hu, f⟩ := stmts_link ss hk hK hb
    obtain ⟨hK', hn, -⟩ := Map.stmts_fwd (m := m) (C := C) (rd := rd) kret ss _ _ _ _ _ hk hK hb
    obtain ⟨a, b, hab, f2⟩ := pieces_link Kc (s' :: P) (r' :: Q) hr (Map.known_mono (m := m) hkc hK') hn
    rw [List.append_nil] at hu
    subst hu
    refine ⟨ss ++ a, b, by rw [List.flatten_cons, hab, List.append_assoc], ?_⟩
    rw [List.flatten_cons, List.filter_append, List.filter_append]
    exact List.rel_append f f2
  | _, [], _, h, _, _ | _, [_], [], h, _, _ | _, [_], _ :: _ :: _, h, _, _
  | _, _ :: _ :: _, [], h, _, _ | _, _ :: _ :: _, [_], h, _, _ => by simp [Map.Pieces] at h

/-! ## The `n`-th key statement -/

/-- **The key statement and the key command at `n`**: what corresponding lists give, the
statements' list possibly longer. -/
def LinkAtN {α β : Type} (R : α → β → Prop) (ls : List α) (lc : List β) : Prop :=
  ∀ (n : ℕ) (c : β), lc[n]? = some c → ∃ s, ls[n]? = some s ∧ R s c

theorem linkAtN_of {α β : Type} {R : α → β → Prop} {ls : List α} {lc : List β}
    (h : List.Forall₂ R ls lc) : LinkAtN R ls lc := by
  intro n c hc
  have hl := h.length_eq
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp hc
  exact ⟨ls[n]'(by omega), List.getElem?_eq_getElem _, List.forall₂_iff_get.mp h |>.2 n (by omega) hn⟩

theorem linkAtN_prefix {α β : Type} {R : α → β → Prop} {p : α → Bool} {l l1 l2 : List α}
    {lc : List β} (he : l = l1 ++ l2) (h : List.Forall₂ R (l1.filter p) lc) :
    LinkAtN R (l.filter p) lc := by
  intro n c hc
  obtain ⟨s, hs, hr⟩ := linkAtN_of h n c hc
  exact ⟨s, by rw [he, List.filter_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hs).1,
    hs], hr⟩

/-- The position in `l` of the `n`-th element `p` selects (past the end if none). -/
def nthPos {α : Type} (p : α → Bool) : List α → ℕ → ℕ
  | [], _ => 0
  | a :: l, n => if p a then (if n = 0 then 0 else nthPos p l (n - 1) + 1) else nthPos p l n + 1

theorem getElem?_nthPos {α : Type} (p : α → Bool) :
    ∀ (l : List α) (n : ℕ) {a : α}, (l.filter p)[n]? = some a → l[nthPos p l n]? = some a
  | [], _, _, h => by simp at h
  | b :: l, n, a, h => by
    rw [List.filter_cons] at h
    unfold nthPos
    by_cases hb : p b = true
    · simp only [hb, ↓reduceIte] at h ⊢
      cases n with
      | zero => simpa using h
      | succ n =>
        simp only [List.getElem?_cons_succ] at h
        simpa using getElem?_nthPos p l n h
    · have hb' : p b = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ↓reduceIte] at h ⊢
      simpa using getElem?_nthPos p l n h

end
end LeanVM.Guest.B1.Sig
