/-
  LeanVM.Guest.B1.Sig.LinkTok

  A link's key statements carry their commands' terms (`SynKey`), and the token outputs of the `KECCAK` commands a
  linked flat body runs hold the states a decoration by terms gives them.
-/

module

public import LeanVM.Guest.B1.Sig.LinkKeccakF
import LeanVM.Parameters.Generator

/-!
# Token outputs through a link

`SynKey m s c`: a key statement's values' terms (`Map.h`) are its command's: a `KECCAK` atom's message, token and
output values, a `match`'s selector, its arms answered by the link. The link's walk gives it of a block's key
statements and the commands they consume, at no valuation (`stmts_syn`, `segs_syn`), and of a `match`'s arms
(`synKey_arm`).

`CTok rd ρ S c`: a `KECCAK` command with a token output `t` has the state `S t` there on `rd`; `CRun`: a command
so, the key commands of the arm a `match` takes, or a call's returns of terms `T`. On a linked flat body whose path
names each token value `p` by `S (m.h p)`, every key command runs so (`cRun_flat`, `cRun_of_walk`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.KeccakHash

@[expose] public section

variable {X : Type} [DecidableEq X]

/-! ## The link by terms -/

/-- **A key statement and its command, by terms**: a `KECCAK` atom's values' terms are its command's; a `match`'s
selector's term is its command's, and its arms answer the command's arms; a call's arguments' and returns' terms are
its command's. -/
def SynKey (m : Map X) : Stmt → Cmd X → Prop
  | .atom (.keccak msgs tok outs _ _), .keccak tmsgs ttok touts _ _ =>
    msgs.map m.h = tmsgs ∧ m.h tok = ttok ∧ outs.map m.h = touts
  | .match_ x arms, .match_ tc rarms => m.h x = tc ∧ ∃ K, m.arms K arms rarms = true
  | .call _ args rets, .call _ _ targs trets => args.map m.h = targs ∧ rets.map m.h = trets
  | _, _ => True

variable {m : Map X}

/-- An answer's values have their terms, and it leaves the commands after its own. -/
theorem answer_syn : ∀ {K K' : ℕ} {ds : List V} {ts : List (Tm X)} {rs rs' : List (Cmd X)},
    m.answer K ds ts rs = some (K', rs') → rs' = rs ∧ ds.map m.h = ts
  | _, _, [], [], _, _, h => by
    simp only [Map.answer_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | _, _, d :: ds, t :: ts, _, _, h => by
    simp only [Map.answer_cons, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
    obtain ⟨K1, -, he, h2⟩ := h
    obtain ⟨hr, es⟩ := answer_syn h2
    exact ⟨hr, by rw [List.map_cons, Tm.eqb_sound he, es]⟩
  | _, _, [], _ :: _, _, _, h | _, _, _ :: _, [], _, _, h => by
    simp [(Map.answer_mismatch _ _ _).1, (Map.answer_mismatch _ _ _).2] at h

/-- The commands a statement consumes, and its link by terms if it is a key statement. -/
def StmtSyn (m : Map X) (s : Stmt) (rs rs' : List (Cmd X)) : Prop :=
  ∃ used, rs = used ++ rs' ∧ List.Forall₂ (SynKey m) ([s].filter stmtKey) (used.filter cmdKey)

theorem stmtSyn_none {s : Stmt} {rs rs' : List (Cmd X)} (hs : stmtKey s = false) (used : List (Cmd X))
    (hr : rs = used ++ rs') (hu : used.filter cmdKey = []) : StmtSyn m s rs rs' :=
  ⟨used, hr, by rw [List.filter_singleton, hs, hu]; exact .nil⟩

theorem stmtSyn_one {s : Stmt} {c : Cmd X} {rs' : List (Cmd X)} (hs : stmtKey s = true) (hc : cmdKey c = true)
    (h : SynKey m s c) : StmtSyn m s (c :: rs') rs' :=
  ⟨[c], rfl, by rw [List.filter_singleton, hs, List.filter_singleton, hc]; exact .cons h .nil⟩

theorem atom_syn {K K' : ℕ} {a : Atom} {rs rs' : List (Cmd X)} (h : m.atom K a rs = some (K', rs')) :
    StmtSyn m (.atom a) rs rs' := by
  unfold Map.atom at h
  split at h
  · obtain ⟨u, hu, hf⟩ := assign_used h
    exact stmtSyn_none rfl u hu hf
  · obtain ⟨K1, -, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hu, hf⟩ := assign_used h2
    exact stmtSyn_none rfl u hu hf
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h3⟩ := h
    obtain ⟨u, hu, hf⟩ := assign_used h3
    exact stmtSyn_none rfl u hu hf
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h3⟩ := h
    obtain ⟨u, hu, hf⟩ := assign_used h3
    exact stmtSyn_none rfl u hu hf
  · split at h
    · obtain ⟨rfl, -⟩ := answer_syn h
      exact stmtSyn_none rfl [_] rfl rfl
    · cases h
  · split at h
    · obtain ⟨rfl, -⟩ := answer_syn h
      exact stmtSyn_none rfl [_] rfl rfl
    · cases h
  · split at h
    · obtain ⟨rfl, -⟩ := answer_syn h
      exact stmtSyn_one rfl rfl trivial
    · cases h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hl, rfl⟩, rfl⟩ := hc
      obtain ⟨rfl, e⟩ := answer_syn h
      rw [List.map_append] at e
      obtain ⟨e1, e2⟩ := List.append_inj e (by simp [hl])
      simp only [List.map_cons, List.cons.injEq] at e2
      exact stmtSyn_one rfl rfl ⟨e1, e2.1, e2.2⟩
    · cases h
  · obtain ⟨rfl, -⟩ := answer_syn h
    exact stmtSyn_none rfl [_] rfl rfl
  · obtain ⟨rfl, -⟩ := answer_syn h
    exact stmtSyn_none rfl [_] rfl rfl
  · obtain ⟨rfl, -⟩ := answer_syn h
    exact stmtSyn_none rfl [_] rfl rfl
  · cases h
    exact stmtSyn_none rfl [] rfl rfl
  · cases h

/-- **A statement the link answers**: what it consumes, and its link by terms. -/
theorem stmt_syn : ∀ (s : Stmt) {K K' : ℕ} {rs rs' : List (Cmd X)},
    m.stmt K s rs = some (K', rs') → StmtSyn m s rs rs'
  | .atom a, _, _, _, _, h => by
    rw [Map.stmt, Map.atomK_eq] at h
    exact atom_syn h
  | .ite c z n, _, _, _, _, h => by
    rw [Map.stmt] at h
    unfold Map.branch at h
    split at h <;>
      simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, reduceCtorEq] at h
    obtain ⟨K1, -, -, h2⟩ := h
    split at h2 <;> cases h2
    exact stmtSyn_none rfl [_] rfl rfl
  | .match_ x arms, K, K', rs, rs', h => by
    rcases rs with _ | ⟨_ | _ | _ | _ | _ | _ | ⟨tc, rarms⟩ | _, rs⟩ <;> rw [Map.stmt] at h <;>
      try cases h
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨K1, -, ⟨hc, ha⟩, rfl, rfl⟩ := h
    exact stmtSyn_one rfl rfl ⟨Tm.eqb_sound hc, K1, ha⟩
  | .call f args rets, K, K', rs, rs', h => by
    rw [Map.stmt] at h
    unfold Map.callK at h
    split at h
    · split at h
      · rename_i hb
        rw [Bool.and_eq_true] at hb
        obtain ⟨rfl, e⟩ := answer_syn h
        rw [appR_eq, appR_eq, List.map_append] at e
        obtain ⟨e1, e2⟩ := List.append_inj e (by simp [Nat.eq_of_beq_eq_true hb.2])
        exact stmtSyn_one rfl rfl ⟨e1, e2⟩
      · cases h
    · cases h
  | .callIf c f args, K, _, rs, _, h => by
    rw [Map.stmt] at h
    unfold Map.callIfK at h
    split at h
    · simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
      obtain ⟨K1, -, -, h2⟩ := h
      obtain ⟨rfl, -⟩ := answer_syn h2
      exact stmtSyn_none rfl [_] rfl rfl
    · cases h
  | .dispatch x fs args rets, K, K', rs, rs', h => by
    rcases rs with _ | ⟨_ | _ | _ | _ | _ | _ | ⟨tc, rarms⟩ | _, rs⟩ <;> rw [Map.stmt] at h <;>
      try cases h
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨K1, -, -, rfl, rfl⟩ := h
    exact stmtSyn_one rfl rfl trivial
  | .ret _, _, _, _, _, h => by rw [Map.stmt] at h; cases h

/-- **A block the link answers**: its key statements and the key commands it consumes correspond by terms. -/
theorem stmts_syn : ∀ (ss : List Stmt) {K K' : ℕ} {rs rs' : List (Cmd X)},
    m.stmts K ss rs = some (K', rs') →
      ∃ used, rs = used ++ rs' ∧ List.Forall₂ (SynKey m) (ss.filter stmtKey) (used.filter cmdKey)
  | [], _, _, _, _, h => by
    rw [Map.stmts] at h
    cases h
    exact ⟨[], rfl, .nil⟩
  | s :: ss, K, K', rs, rs', h => by
    rw [Map.stmts] at h
    obtain ⟨⟨K1, rs1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u1, hu1, f1⟩ := stmt_syn s h1
    obtain ⟨u2, hu2, f2⟩ := stmts_syn ss h2
    refine ⟨u1 ++ u2, by rw [hu1, show rs1 = u2 ++ rs' from hu2, List.append_assoc], ?_⟩
    rw [filter_cons_eq, List.filter_append]
    exact List.rel_append f1 f2

/-- **A `match`'s arms by terms**: each arm's key statements and its command arm's key commands correspond. -/
theorem synKey_arm {x : V} {arms : List (List Stmt)} {tc : Tm X} {rarms : List (List (Cmd X))}
    (h : SynKey m (.match_ x arms) (.match_ tc rarms)) (j : ℕ) (hj : j < arms.length) :
    ∃ hj' : j < rarms.length, List.Forall₂ (SynKey m) (arms[j].filter stmtKey) (rarms[j].filter cmdKey) := by
  obtain ⟨-, K, ha⟩ := h
  obtain ⟨hj', K', e⟩ := arms_get arms rarms ha j hj
  obtain ⟨u, hu, f⟩ := stmts_syn arms[j] e
  rw [List.append_nil] at hu
  exact ⟨hj', hu ▸ f⟩

/-- **Pieces the link answers**: the key statements and the key commands correspond by terms. -/
theorem segs_syn {Kc : ℕ} : ∀ (K : ℕ) (P : List (List Stmt)) (Q : List (List (Cmd X))), SegsLink m Kc K P Q →
    List.Forall₂ (SynKey m) (P.flatten.filter stmtKey) (Q.flatten.filter cmdKey)
  | _, [], [], _ => .nil
  | K, p :: P, q :: Q, h => by
    obtain ⟨hs, hr⟩ := h
    obtain ⟨k, hk, -⟩ := Map.segOk_eq (m := m) hs
    obtain ⟨u, hu, f⟩ := stmts_syn p hk
    have f2 := segs_syn Kc P Q hr
    rw [List.append_nil] at hu
    subst hu
    rw [List.flatten_cons, List.flatten_cons, List.filter_append, List.filter_append]
    exact List.rel_append f f2
  | _, [], _ :: _, h | _, _ :: _, [], h => h.elim

/-! ## Token outputs -/

/-- **A command writing a token has its state**: a `KECCAK` command with a token output `t` (`more`) has the state
`S t` there on `rd`. -/
def CTok (rd : Reader) (ρ : X → E) (S : Tm X → KeccakState) : Cmd X → Prop
  | .keccak _ _ tos _ fl => fl.more = true → ∀ t, tos[2]? = some t → rd.TokenOf (t.eval ρ) (S t)
  | _ => True

/-- **A command run with its token outputs' states**: a `match`'s, at the arm its selector takes, each of that arm's
key commands; a call's returns of terms `T` theirs; any other command its own. -/
def CRun (rd : Reader) (ρ : X → E) (S : Tm X → KeccakState) (T : Tm X → Prop) : Cmd X → Prop
  | .match_ tc arms => ∃ j, ∃ hj : j < arms.length, tc.eval ρ = ofK (addressOfIndex j) ∧
      ∀ c ∈ arms[j].filter cmdKey, CTok rd ρ S c
  | .keccak tm tt tos imm fl => CTok rd ρ S (.keccak tm tt tos imm fl)
  | .call _ _ _ trets => ∀ t ∈ trets, T t → rd.TokenOf (t.eval ρ) (S t)
  | _ => True

theorem forall₂_and {α β : Type} {R R' : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → List.Forall₂ R' l1 l2 →
      List.Forall₂ (fun a b => R a b ∧ R' a b) l1 l2
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, h' => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.mp h'
    exact .cons ⟨h, h1⟩ (forall₂_and hs h2)

theorem forall₂_fst {α β : Type} {R R' : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ (fun a b => R a b ∧ R' a b) l1 l2) : List.Forall₂ R l1 l2 :=
  h.imp fun _ _ h => h.1

theorem forall₂_snd {α β : Type} {R R' : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ (fun a b => R a b ∧ R' a b) l1 l2) : List.Forall₂ R' l1 l2 :=
  h.imp fun _ _ h => h.2

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ {y : β}, y ∈ l2 → ∃ x ∈ l1, R x y
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons (a := a) (b := b) hr hs, y, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨a, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, hxy⟩ := forall₂_mem_right hs h
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

variable {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} in
/-- **A body the walk answers, by values and by terms**, up to its `ret` (`body_link`, `SynKey`). -/
theorem body_linkS {next : Prop} :
    ∀ (ss : List Stmt) {K : ℕ} {rs : List (Cmd X)} {rets : List (Tm X)},
      m.body K ss rs rets = true → m.Known σ K → Stmt.HoldsList C rd σ ss next kret →
      ∃ ss1 ss2, ss = ss1 ++ ss2 ∧
        List.Forall₂ (fun s c => KeyLink m C rd σ kret s c ∧ SynKey m s c) (ss1.filter stmtKey) (rs.filter cmdKey)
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
        obtain ⟨u1', hu1', f1'⟩ := stmt_syn s hp
        obtain rfl : u1' = u1 := List.append_cancel_right (hu1'.symm.trans hu1)
        obtain ⟨hK1, hn, -⟩ := Map.stmt_fwd (m := m) (C := C) (rd := rd) kret s _ _ _ _ _ hp hK hs
        obtain ⟨a, b, hab, f2⟩ := body_linkS ss h hK1 hn
        refine ⟨s :: a, b, by rw [hab]; rfl, ?_⟩
        rw [hu1, filter_cons_eq, List.filter_append]
        exact List.rel_append (forall₂_and f1 f1') f2
      · cases h

variable {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop} in
/-- **A body in pieces the walk answers, by values and by terms**, up to its `ret` (`pieces_link`, `SynKey`). -/
theorem pieces_linkS {Kc : ℕ} {rets : List (Tm X)} {next : Prop} :
    ∀ (K : ℕ) (P : List (List Stmt)) (Q : List (List (Cmd X))), m.Pieces Kc rets K P Q →
      m.Known σ K → Stmt.HoldsList C rd σ P.flatten next kret →
      ∃ ss1 ss2, P.flatten = ss1 ++ ss2 ∧
        List.Forall₂ (fun s c => KeyLink m C rd σ kret s c ∧ SynKey m s c) (ss1.filter stmtKey)
          (Q.flatten.filter cmdKey)
  | K, [ss], [rs], h, hK, hb => by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hb ⊢
    exact body_linkS ss h hK hb
  | K, ss :: s' :: P, rs :: r' :: Q, h, hK, hb => by
    obtain ⟨hs, hr⟩ := h
    obtain ⟨k, hk, hkc⟩ := Map.segOk_eq (m := m) hs
    rw [List.flatten_cons, holdsList_append] at hb
    obtain ⟨u, hu, f⟩ := stmts_link ss hk hK hb
    obtain ⟨u', hu', f'⟩ := stmts_syn ss hk
    obtain ⟨hK', hn, -⟩ := Map.stmts_fwd (m := m) (C := C) (rd := rd) kret ss _ _ _ _ _ hk hK hb
    obtain ⟨a, b, hab, f2⟩ := pieces_linkS Kc (s' :: P) (r' :: Q) hr (Map.known_mono (m := m) hkc hK') hn
    rw [List.append_nil] at hu hu'
    subst hu
    subst hu'
    refine ⟨ss ++ a, b, by rw [List.flatten_cons, hab, List.append_assoc], ?_⟩
    rw [List.flatten_cons, List.filter_append, List.filter_append]
    exact List.rel_append (forall₂_and f f') f2
  | _, [], _, h, _, _ | _, [_], [], h, _, _ | _, [_], _ :: _ :: _, h, _, _
  | _, _ :: _ :: _, [], h, _, _ | _, _ :: _ :: _, [_], h, _, _ => by simp [Map.Pieces] at h

variable {C : CallRel} {rdm rd : Reader} {σ : Val} {kret : List E → Prop} {S : Tm X → KeccakState}
  {tkf : V → Bool} {T : Tm X → Prop}

/-- **A `KECCAK` atom of the path names its command's token output's state**, its token output a token value that
the path names by `S` of its term. -/
theorem cTok_atom {a : Atom} {c : Cmd X} (hl : KeyLink m C rdm σ kret (.atom a) c) (hs : SynKey m (.atom a) c)
    (hk : ∀ msgs tok outs imm fl, a = .keccak msgs tok outs imm fl → fl.more = true →
      tkf (outs.getD 2 default) = true)
    (ht : ∀ p ∈ atomUses a, tkf p = true → rd.TokenOf (σ p) (S (m.h p))) : CTok rd (m.rho σ) S c := by
  cases a with
  | keccak msgs tok outs imm flags =>
    cases c with
    | keccak tm tt tos imm' fl' =>
      obtain ⟨rfl, rfl, -, -, ho⟩ := hl
      obtain ⟨-, -, rfl⟩ := hs
      intro hm t h2
      rw [List.getElem?_map] at h2
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h2
      have hpd : outs.getD 2 default = p := by rw [List.getD_eq_getElem?_getD, hp]; rfl
      have hσ : σ p = (m.h p).eval (m.rho σ) := by
        have := congrArg (·[2]?) ho
        simp only [List.getElem?_map, hp, Option.map_some, List.map_map, Function.comp_apply,
          Option.some.injEq] at this
        exact this
      rw [← hσ]
      exact ht p (by simp [atomUses, List.mem_of_getElem? hp]) (hpd ▸ hk _ _ _ _ _ rfl hm)
    | hash2 => trivial
    | _ => exact hl.elim
  | _ => cases c <;> exact hl.elim

/-- **An atom of an arm of atoms runs** when the walk takes that arm. -/
theorem walk_atoms_mem : ∀ {l : List Stmt} {e : List Ev}, l.all isAtomS = true → walk σ l = .fall e →
    ∀ {a : Atom}, Stmt.atom a ∈ l → Ev.atom a ∈ e
  | [], _, _, _, _, h => absurd h List.not_mem_nil
  | s :: l, e, hl, hw, a, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    cases s with
    | atom b =>
      rw [walk, walk1] at hw
      obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
      rw [Out.fall.injEq] at h1
      subst h1
      rcases List.mem_cons.mp h with h | h
      · rw [Stmt.atom.injEq] at h; subst h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (walk_atoms_mem hl.2 h2 h)
    | _ => simp [isAtomS] at hl

/-- **An atom of the arm a `match` takes runs.** -/
theorem walkArms_mem {x : V} {arms : List (List Stmt)} (hall : ∀ a ∈ arms, a.all isAtomS = true)
    (hlen : arms.length ≤ 2 ^ 32) {j : ℕ} (hj : j < arms.length) (hx : σ x = ofK (addressOfIndex j)) {e : List Ev}
    (hw : walkArms σ x 0 arms = .fall e) {a : Atom} (ha : Stmt.atom a ∈ arms[j]) : Ev.atom a ∈ e := by
  obtain ⟨i, hi, hxi, hwi⟩ := walkArms_fall arms 0 hw
  rw [Nat.zero_add] at hxi
  have e' : i = j := gpow_injOn (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega))
    (ofK_injective (hxi.symm.trans hx))
  subst e'
  exact walk_atoms_mem (hall _ (List.getElem_mem hi)) hwi ha

/-- **The key commands of a linked flat block that falls through run with their token outputs' states**: its
`KECCAK`s' token outputs are token values, and the path `Es` names each token value `p` by `S (m.h p)`. -/
theorem cRun_flat {Es : List Ev}
    (hk : ∀ msgs tok outs imm fl, Ev.atom (.keccak msgs tok outs imm fl) ∈ Es → fl.more = true →
      tkf (outs.getD 2 default) = true)
    (ht : ∀ p, tkf p = true → (∃ e ∈ Es, p ∈ e.uses) → rd.TokenOf (σ p) (S (m.h p))) :
    ∀ {ss : List Stmt} {cs : List (Cmd X)} {es : List Ev},
    ss.all flatS = true → ss.all notDispatch = true → walk σ ss = .fall es → (∀ e ∈ es, e ∈ Es) →
    (∀ f args rets, Stmt.call f args rets ∈ ss → ∀ r ∈ rets, T (m.h r) → tkf r = true) →
    List.Forall₂ (KeyLink m C rdm σ kret) (ss.filter stmtKey) cs → List.Forall₂ (SynKey m) (ss.filter stmtKey) cs →
    ∀ c ∈ cs, CRun rd (m.rho σ) S T c
  | [], cs, _, _, _, _, _, _, hF, _ => by
    simp only [List.filter_nil, List.forall₂_nil_left_iff] at hF
    subst hF
    intro c hc
    exact absurd hc List.not_mem_nil
  | s :: ss, cs, es, hflat, hnd, hw, hE, hcl, hF, hS => by
    simp only [List.all_cons, Bool.and_eq_true] at hflat hnd
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    have hE1 : ∀ e ∈ e1, e ∈ Es := fun e he => hE e (List.mem_append_left _ he)
    have hE2 : ∀ e ∈ e2, e ∈ Es := fun e he => hE e (List.mem_append_right _ he)
    -- an atom of the path names its token values
    have hat : ∀ a, Ev.atom a ∈ e1 → ∀ p ∈ atomUses a, tkf p = true → rd.TokenOf (σ p) (S (m.h p)) :=
      fun a ha p hp htk => ht p htk ⟨_, hE1 _ ha, hp⟩
    have hka : ∀ a, Ev.atom a ∈ e1 → ∀ msgs tok outs imm fl, a = .keccak msgs tok outs imm fl → fl.more = true →
        tkf (outs.getD 2 default) = true := fun a ha msgs tok outs imm fl he hm => by
      subst he; exact hk _ _ _ _ _ (hE1 _ ha) hm
    cases hks : stmtKey s
    · simp only [List.filter_cons, hks, Bool.false_eq_true, ↓reduceIte] at hF hS
      exact cRun_flat hk ht hflat.2 hnd.2 h2 hE2 (fun f a r h => hcl f a r (List.mem_cons_of_mem _ h)) hF hS
    · simp only [List.filter_cons, hks, ↓reduceIte] at hF hS
      obtain ⟨c, cs', hl, hF', rfl⟩ := List.forall₂_cons_left_iff.mp hF
      obtain ⟨hs, hS'⟩ := List.forall₂_cons.mp hS
      intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hc'
      · cases s with
        | atom a =>
          rw [walk1, Out.fall.injEq] at h1
          subst h1
          have hct := cTok_atom hl hs (hka a List.mem_cons_self) (hat a List.mem_cons_self)
          cases c' with
          | match_ => cases a <;> exact hl.elim
          | keccak => exact hct
          | call => cases a <;> exact hl.elim
          | _ => trivial
        | match_ x arms =>
          cases c' with
          | match_ tc rarms =>
            simp only [flatS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hflat
            obtain ⟨hxe, j, hj, hxj, hj', hF2⟩ := matchLink_arm hl
            obtain ⟨hj'', hS2⟩ := synKey_arm hs j hj
            refine ⟨j, hj', hxe.symm.trans hxj, fun c2 hc2 => ?_⟩
            obtain ⟨s2, hs2, hl2, hy2⟩ := forall₂_mem_right (forall₂_and hF2 hS2) hc2
            have hs2' := List.mem_of_mem_filter hs2
            have hatom := hflat.1.2 _ (List.getElem_mem hj) s2 hs2'
            cases s2 with
            | atom a =>
              rw [walk1] at h1
              have ha := walkArms_mem (fun a ha => List.all_eq_true.mpr (hflat.1.2 a ha)) hflat.1.1 hj hxj h1 hs2'
              exact cTok_atom hl2 hy2 (hka a ha) (hat a ha)
            | _ => simp [isAtomS] at hatom
          | _ => exact hl.elim
        | call f args rets =>
          cases c' with
          | call f' R targs trets =>
            rw [walk1, Out.fall.injEq] at h1
            subst h1
            obtain ⟨-, -, hr, -⟩ := hl
            obtain ⟨-, rfl⟩ := hs
            intro t ht' hT
            obtain ⟨r, hr', rfl⟩ := List.mem_map.mp ht'
            rw [List.map_map] at hr
            have hσr : σ r = (m.h r).eval (m.rho σ) := List.map_inj_left.mp hr r hr'
            rw [← hσr]
            exact ht r (hcl f args rets List.mem_cons_self r hr' hT)
              ⟨_, hE1 _ List.mem_cons_self, List.mem_append_right _ hr'⟩
          | _ => exact hl.elim
        | dispatch => simp [notDispatch] at hnd
        | ite => simp [flatS] at hflat
        | callIf => simp [stmtKey] at hks
        | ret => simp [stmtKey] at hks
      · exact cRun_flat hk ht hflat.2 hnd.2 h2 hE2 (fun f a r h => hcl f a r (List.mem_cons_of_mem _ h)) hF' hS'
          c' hc'

/-- **The key commands of a linked body run with their token outputs' states**: the body `A ++ B`, `A` flat without
`ret` or `dispatch`, its key statements answering the commands `cs`, on a returning walk whose `KECCAK`s' token outputs
are token values and whose path names each token value `p` by `S (m.h p)`. -/
theorem cRun_of_walk {A B : List Stmt} {cs : List (Cmd X)} {es : List Ev} {vs : List V}
    (hA : A.all flatS = true) (hd : A.all notDispatch = true) (hr : Stmt.noRetList A = true)
    (hw : walk σ (A ++ B) = .ret es vs)
    (hF : List.Forall₂ (KeyLink m C rdm σ kret) (A.filter stmtKey) cs)
    (hS : List.Forall₂ (SynKey m) (A.filter stmtKey) cs)
    (hk : ∀ msgs tok outs imm fl, Ev.atom (.keccak msgs tok outs imm fl) ∈ es → fl.more = true →
      tkf (outs.getD 2 default) = true)
    (ht : ∀ p, tkf p = true → (∃ e ∈ es, p ∈ e.uses) → rd.TokenOf (σ p) (S (m.h p)))
    (hcl : ∀ f args rets, Stmt.call f args rets ∈ A → ∀ r ∈ rets, T (m.h r) → tkf r = true) :
    ∀ c ∈ cs, CRun rd (m.rho σ) S T c := by
  obtain ⟨esA, hwA, rfl⟩ := walk_split_ret hA hr hw
  exact cRun_flat hk ht hA hd hwA (fun e he => List.mem_append_left _ he) hcl hF hS

end
end LeanVM.Guest.B1.Sig
