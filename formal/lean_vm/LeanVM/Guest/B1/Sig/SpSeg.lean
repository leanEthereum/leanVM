/-
  LeanVM.Guest.B1.Sig.SpSeg

  A reference function with calls and `assert_in_k`s: its body as segments, and the link of a core
  function to it in pieces.
-/

module

public import LeanVM.Guest.Ref.Link
import LeanVM.Guest.CoreLemmas

/-!
# Segmented reference functions

`LeanVM.Guest.Ref`'s commands answer no call. A reference function whose source calls other
functions is a list of segments (`Seg`): runs of commands, calls (`Seg.call f args rets`: the
callee's relation on the arguments' words and the returned names' words) and `assert_in_k`s
(`Seg.inK a b`). Its relation (`SegFunc.Sem`) holds under a call relation.

The link (`Map.PiecesS`) cuts the core body into pieces against the segments cut into pieces,
each piece from its own set of known values
(`segPieces`): a run of commands is checked as `Map.Pieces` checks one (`Map.segOk`, the last by
`Map.body`), a call or an `assert_in_k` against the one statement that is it, its values read
known and their terms the segment's (`Map.specialOk`). The map is inferred by the walk of the
commands with each call's returned values named at the call (`inferSeg`).

* `Map.piecesS_fwd_at`: from a valuation of the core values, the names' words (their owners')
  satisfy every segment, the listed values owning their names;
* `Map.piecesS_bwd_at`: from a valuation of the names satisfying every segment, the core values'
  words (their terms') satisfy the body.
-/

namespace LeanVM.Guest.Ref

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

variable {X : Type}

/-! ## Segments -/

/-- A segment of a reference function's body. -/
inductive Seg (X : Type) where
  /-- A run of commands. -/
  | cmds (cs : List (Cmd X))
  /-- A call of `f` on the words of `args`, returning the words of the names `rets`. -/
  | call (f : FnId) (args : List (Tm X)) (rets : List X)
  /-- `assert_in_k(a, b)`: both words in `K`. -/
  | inK (a b : Tm X)

/-- The relation of a segment, under the call relation `C`. -/
def Seg.Sat (C : CallRel) (rd : Reader) (ρ : X → E) : Seg X → Prop
  | .cmds cs => Cmd.SatList rd ρ cs
  | .call f args rets => C f (args.map (Tm.eval ρ)) (rets.map ρ)
  | .inK a b => IsInK (a.eval ρ) ∧ IsInK (b.eval ρ)

/-- A reference function in segments: its parameters' names, its segments, its returned terms. -/
structure SegFunc (X : Type) where
  params : List X
  segs : List (Seg X)
  rets : List (Tm X)

/-- A segmented reference function's relation: some valuation of the names takes the parameters
to the arguments, satisfies every segment and takes the returned terms to the return words. -/
def SegFunc.Sem (C : CallRel) (rd : Reader) (r : SegFunc X) (args rets : List E) : Prop :=
  ∃ ρ : X → E, r.params.map ρ = args ∧ (∀ s ∈ r.segs, s.Sat C rd ρ) ∧
    r.rets.map (Tm.eval ρ) = rets

/-- The segments cut into pieces: each run of commands into the pieces of the lengths its entry of
`cuts` gives, the others whole. -/
def segPieces : List (Seg X) → List (List ℕ) → List (Seg X)
  | .cmds cs :: ss, c :: cuts => (cutAt c cs).map .cmds ++ segPieces ss cuts
  | s :: ss, _ :: cuts => s :: segPieces ss cuts
  | ss, [] => ss
  | [], _ => []

variable {C : CallRel} {rd : Reader}

theorem sat_segPieces {ρ : X → E} : ∀ (ss : List (Seg X)) (cuts : List (List ℕ)),
    (∀ s ∈ segPieces ss cuts, s.Sat C rd ρ) ↔ ∀ s ∈ ss, s.Sat C rd ρ
  | [], _ :: _ => by simp [segPieces]
  | [], [] => by simp [segPieces]
  | s :: ss, [] => by simp [segPieces]
  | .cmds cs :: ss, c :: cuts => by
    have ih : (∀ s ∈ segPieces ss cuts, s.Sat C rd ρ) ↔ ∀ s ∈ ss, s.Sat C rd ρ :=
      sat_segPieces ss cuts
    have hc : (∀ s ∈ (cutAt c cs).map Seg.cmds, s.Sat C rd ρ) ↔ Cmd.SatList rd ρ cs := by
      have : ∀ l : List (List (Cmd X)), (∀ s ∈ l.map Seg.cmds, s.Sat C rd ρ) ↔
          Cmd.SatList rd ρ l.flatten := fun l => by
        induction l with
        | nil => simp [Cmd.SatList]
        | cons a l ih =>
          simp only [List.map_cons, List.mem_cons, forall_eq_or_imp, List.flatten_cons,
            Cmd.satList_append, ih]
          exact Iff.rfl
      rw [this, flatten_cutAt]
    simp only [segPieces, List.mem_append, List.mem_cons]
    constructor
    · intro h
      refine fun s hs => hs.elim (fun e => e ▸ hc.mp fun t ht => h t (.inl ht))
        fun hs => ih.mp (fun t ht => h t (.inr ht)) s hs
    · intro h t ht
      rcases ht with ht | ht
      · exact hc.mpr (h _ (.inl rfl)) t ht
      · exact ih.mpr (fun s hs => h s (.inr hs)) t ht
  | .call f a r :: ss, _ :: cuts => by
    have ih : (∀ s ∈ segPieces ss cuts, s.Sat C rd ρ) ↔ ∀ s ∈ ss, s.Sat C rd ρ :=
      sat_segPieces ss cuts
    simp only [segPieces, List.mem_cons, forall_eq_or_imp, ih]
  | .inK a b :: ss, _ :: cuts => by
    have ih : (∀ s ∈ segPieces ss cuts, s.Sat C rd ρ) ↔ ∀ s ∈ ss, s.Sat C rd ρ :=
      sat_segPieces ss cuts
    simp only [segPieces, List.mem_cons, forall_eq_or_imp, ih]

/-! ## The check -/

variable [DecidableEq X] (m : Map X)

/-- Read the values `ds` from the known `K`, leaving those of `Kc` known. -/
def Map.readsOk (K Kc : ℕ) (ds : List V) : Bool :=
  match m.uses K ds with
  | some k => k &&& Kc == Kc
  | none => false

/-- A call or an `assert_in_k` against the one statement that is it: its values read known (a
returned value an owner), their terms the segment's. -/
def Map.specialOk (K Kc : ℕ) (ss : List Stmt) : Seg X → Bool
  | .call f args rets => match ss with
    | [.call f' args' rets'] => Nat.beq f f' && Tm.eqbs (args'.map m.h) args &&
        Tm.eqbs (rets'.map m.h) (rets.map .v) && m.readsOk K Kc (args' ++ rets')
    | _ => false
  | .inK a b => match ss with
    | [.atom (.assertInK a' b')] => Tm.eqbs [m.h a', m.h b'] [a, b] && m.readsOk K Kc [a', b']
    | _ => false
  | .cmds _ => false

/-- A body in pieces against its segments in pieces, from the known values `Ks`: each piece but
the last answers its segment from its entry of `Ks`, leaving the next entry's values known, and the
last, a run of commands, ends the body, returning `rets`. -/
def Map.PiecesS (rets : List (Tm X)) : List ℕ → List (List Stmt) → List (Seg X) → Prop
  | [K], [ss], [.cmds rs] => m.body K ss rs rets = true
  | K :: K' :: Ks, ss :: s' :: P, .cmds rs :: q' :: Q =>
      m.segOk K K' ss rs = true ∧ Map.PiecesS rets (K' :: Ks) (s' :: P) (q' :: Q)
  | K :: K' :: Ks, ss :: s' :: P, q :: q' :: Q =>
      m.specialOk K K' ss q = true ∧ Map.PiecesS rets (K' :: Ks) (s' :: P) (q' :: Q)
  | _, _, _ => False

/-- A piece's check from the known values `K`, leaving those of `K'`: `Map.segOk` for a run of
commands, `Map.specialOk` for a call or an `assert_in_k`. -/
def Map.pieceOk (K K' : ℕ) (ss : List Stmt) : Seg X → Bool
  | .cmds rs => m.segOk K K' ss rs
  | q => m.specialOk K K' ss q

/-- A call piece's values pass its segment's words: its arguments' words are the segment's terms'
at the names' words `ρ`, its returns' the names'. Nothing for any other piece. -/
def Seg.Agrees (σ : Val) (ρ : X → E) (ss : List Stmt) : Seg X → Prop
  | .call _ args rets => ∀ f' args' rets', ss = [.call f' args' rets'] →
      args'.map σ = args.map (Tm.eval ρ) ∧ rets'.map σ = rets.map ρ
  | _ => True

/-- `Map.PiecesS` from its pieces read by index. -/
theorem Map.piecesS_of {rets : List (Tm X)} :
    ∀ (n : ℕ) (Ks : List ℕ) (P : List (List Stmt)) (Q : List (Seg X)), Ks.length = n + 1 →
      P.length = n + 1 → Q.length = n + 1 →
      (∀ i < n, m.pieceOk (Ks.getD i 0) (Ks.getD (i + 1) 0) (P.getD i []) (Q.getD i (.cmds [])) =
        true) →
      (∃ rs, Q.getD n (.cmds []) = .cmds rs ∧ m.body (Ks.getD n 0) (P.getD n []) rs rets = true) →
      m.PiecesS rets Ks P Q
  | 0, Ks, P, Q, hK, hP, hQ, _, ⟨rs, hq, ht⟩ => by
    obtain ⟨K, rfl⟩ := List.length_eq_one_iff.mp hK
    obtain ⟨ss, rfl⟩ := List.length_eq_one_iff.mp hP
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hQ
    simp only [List.getD_cons_zero] at hq
    subst hq
    simpa [Map.PiecesS] using ht
  | n + 1, Ks, P, Q, hK, hP, hQ, hs, ht => by
    match Ks, P, Q, hK, hP, hQ with
    | K :: K' :: Ks, ss :: s' :: P, q :: q' :: Q, hK, hP, hQ =>
      have h0 := hs 0 (by omega)
      have rest := Map.piecesS_of (rets := rets) n (K' :: Ks) (s' :: P) (q' :: Q) (by simpa using hK)
        (by simpa using hP) (by simpa using hQ)
        (fun i hi => by simpa using hs (i + 1) (by omega)) (by simpa using ht)
      cases q with
      | cmds rs => exact ⟨by simpa [Map.pieceOk] using h0, rest⟩
      | call f a r => exact ⟨by simpa [Map.pieceOk] using h0, rest⟩
      | inK a b => exact ⟨by simpa [Map.pieceOk] using h0, rest⟩
    | [], _, _, h, _, _ | [_], _, _, h, _, _ | _, [], _, _, h, _ | _, [_], _, _, h, _
    | _, _, [], _, _, h | _, _, [_], _, _, h => simp at h

/-! ## Soundness -/

omit [DecidableEq X] in
private theorem Map.known_mono' {σ : Val} {K Kc : ℕ} (h : K &&& Kc = Kc) (hK : m.Known σ K) :
    m.Known σ Kc :=
  ⟨hK.1, fun k hk => hK.2 k (by
    rw [← h, Nat.testBit_and] at hk; exact ((Bool.and_eq_true _ _).mp hk).1)⟩

private theorem Map.segOk_eq' {K Kc : ℕ} {ss : List Stmt} {rs : List (Cmd X)}
    (h : m.segOk K Kc ss rs = true) :
    ∃ k, m.stmts K ss rs = some (k, []) ∧ k &&& Kc = Kc := by
  unfold Map.segOk at h
  split at h
  exacts [⟨_, ‹_›, by simpa using h⟩, by cases h]

omit [DecidableEq X] in
private theorem Map.readsOk_eq {K Kc : ℕ} {ds : List V} (h : m.readsOk K Kc ds = true) :
    ∃ k, m.uses K ds = some k ∧ k &&& Kc = Kc := by
  unfold Map.readsOk at h
  split at h
  exacts [⟨_, ‹_›, by simpa using h⟩, by cases h]

/-- What a special piece gives forward: its segment's relation at the names' words, and the
values `Kc` known after it. -/
private theorem Map.special_fwd {σ : Val} {K Kc : ℕ} {s : Stmt} {q : Seg X} {next : Prop}
    {kret : List E → Prop} (h : m.specialOk K Kc [s] q = true) (hK : m.Known σ K)
    (hs : s.Holds C rd σ next kret) :
    q.Sat C rd (m.rho σ) ∧ m.Known σ Kc ∧ next ∧ Seg.Agrees σ (m.rho σ) [s] q := by
  cases q with
  | cmds _ => simp [Map.specialOk] at h
  | call f args rets =>
    cases s with
    | call f' args' rets' =>
      simp only [Map.specialOk, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hf, ha⟩, hr⟩, hu⟩ := h
      obtain ⟨k, hu, hk⟩ := Map.readsOk_eq m hu
      obtain ⟨hK', e⟩ := Map.uses_fwd hu hK
      rw [List.map_append, List.map_append, List.map_append] at e
      obtain ⟨ea, er⟩ := List.append_inj e (by simp)
      rw [Stmt.Holds] at hs
      have ea' : args'.map σ = args.map (Tm.eval (m.rho σ)) := by
        rw [ea, Tm.eqbs_sound ha]
      have er' : rets'.map σ = rets.map (m.rho σ) := by
        rw [er, Tm.eqbs_sound hr, List.map_map]; rfl
      refine ⟨?_, Map.known_mono' m hk hK', hs.2, fun f'' a'' r'' e => ?_⟩
      · rw [Seg.Sat, Nat.eq_of_beq_eq_true hf, ← ea', ← er']
        exact hs.1
      · simp only [List.cons.injEq, Stmt.call.injEq, and_true] at e
        obtain ⟨-, rfl, rfl⟩ := e
        exact ⟨ea', er'⟩
    | _ => simp [Map.specialOk] at h
  | inK a b =>
    cases s with
    | atom at_ =>
      cases at_ with
      | assertInK a' b' =>
        simp only [Map.specialOk, Bool.and_eq_true] at h
        obtain ⟨ht, hu⟩ := h
        obtain ⟨k, hu, hk⟩ := Map.readsOk_eq m hu
        obtain ⟨hK', e⟩ := Map.uses_fwd hu hK
        have et := Tm.eqbs_sound ht
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at et e
        rw [Stmt.Holds, Atom.Holds, e.1, e.2, et.1, et.2] at hs
        exact ⟨hs.1, Map.known_mono' m hk hK', hs.2, trivial⟩
      | _ => simp [Map.specialOk] at h
    | _ => simp [Map.specialOk] at h

private theorem Map.piecesS_fwd {σ : Val} {kret : List E → Prop} {rets : List (Tm X)} :
    ∀ (K : ℕ) (Ks : List ℕ) (P : List (List Stmt)) (Q : List (Seg X)), m.PiecesS rets (K :: Ks) P Q →
      m.Known σ K → Stmt.HoldsList C rd σ P.flatten False kret →
      (∀ q ∈ Q, q.Sat C rd (m.rho σ)) ∧ kret (rets.map (Tm.eval (m.rho σ))) ∧
        ∀ i, Seg.Agrees σ (m.rho σ) (P.getD i []) (Q.getD i (.cmds []))
  | K, [], [ss], [.cmds rs], h, hK, hb => by
    rw [Map.PiecesS] at h
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hb
    obtain ⟨hs, hr⟩ := Map.body_fwd _ _ _ _ h hK hb
    refine ⟨by simpa [Seg.Sat] using hs, hr, fun i => ?_⟩
    rcases i with _ | i <;> simp [Seg.Agrees]
  | K, K' :: Ks, ss :: s' :: P, .cmds rs :: q' :: Q, h, hK, hb => by
    rw [Map.PiecesS] at h
    obtain ⟨k, hs, hk⟩ := Map.segOk_eq' m h.1
    rw [List.flatten_cons, holdsList_append] at hb
    obtain ⟨hK', hn, i⟩ := Map.stmts_fwd kret ss _ _ _ _ _ hs hK hb
    obtain ⟨hr, hret, ha⟩ := Map.piecesS_fwd K' Ks _ _ h.2 (Map.known_mono' m hk hK') hn
    refine ⟨fun q hq => ?_, hret, fun j => ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      exacts [i Cmd.satList_nil, hr q hq]
    · rcases j with _ | j
      · simp [Seg.Agrees]
      · simpa using ha j
  | K, K' :: Ks, ss :: s' :: P, .call f a r :: q' :: Q, h, hK, hb
  | K, K' :: Ks, ss :: s' :: P, .inK a r :: q' :: Q, h, hK, hb => by
    simp only [Map.PiecesS] at h
    obtain ⟨h1, h2⟩ := h
    match ss, h1 with
    | [s], h1 =>
      rw [List.flatten_cons, List.singleton_append, Stmt.HoldsList] at hb
      obtain ⟨hq, hK', hn, hag⟩ := Map.special_fwd m h1 hK hb
      obtain ⟨hr, hret, ha⟩ := Map.piecesS_fwd K' Ks _ _ h2 hK' hn
      refine ⟨fun q hq' => ?_, hret, fun j => ?_⟩
      · rcases List.mem_cons.mp hq' with rfl | hq'
        exacts [hq, hr q hq']
      · rcases j with _ | j
        · simpa using hag
        · simpa using ha j
    | [], h1 | _ :: _ :: _, h1 => simp [Map.specialOk] at h1
  | _, _, [], _, h, _, _ | _, _, _ :: _, [], h, _, _ | _, _, [_], _ :: _ :: _, h, _, _
  | _, _, _ :: _ :: _, [_], h, _, _ | _, _, [_], [.call ..], h, _, _
  | _, _, [_], [.inK ..], h, _, _ | _, _ :: _, [_], [_], h, _, _
  | _, [], _ :: _ :: _, _ :: _ :: _, h, _, _ => by simp [Map.PiecesS] at h

/-- What a special piece needs backward: its segment's relation at the names' words gives its
statement at the values' words (their terms'). -/
private theorem Map.special_bwd {ρ : X → E} {K Kc : ℕ} {s : Stmt} {q : Seg X} {next : Prop}
    {kret : List E → Prop} (h : m.specialOk K Kc [s] q = true) (hq : q.Sat C rd ρ) (hn : next) :
    s.Holds C rd (m.sig ρ) next kret := by
  have hsig : ∀ l : List V, l.map (m.sig ρ) = (l.map m.h).map (Tm.eval ρ) :=
    fun l => (List.map_map ..).symm
  cases q with
  | cmds _ => simp [Map.specialOk] at h
  | call f args rets =>
    cases s with
    | call f' args' rets' =>
      simp only [Map.specialOk, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hf, ha⟩, hr⟩, -⟩ := h
      rw [Stmt.Holds, hsig, hsig, Tm.eqbs_sound ha, Tm.eqbs_sound hr, ← Nat.eq_of_beq_eq_true hf]
      refine ⟨?_, hn⟩
      rw [List.map_map]
      exact hq
    | _ => simp [Map.specialOk] at h
  | inK a b =>
    cases s with
    | atom at_ =>
      cases at_ with
      | assertInK a' b' =>
        simp only [Map.specialOk, Bool.and_eq_true] at h
        have et := Tm.eqbs_sound h.1
        simp only [List.cons.injEq, and_true] at et
        rw [Stmt.Holds, Atom.Holds]
        exact ⟨⟨by rw [show m.sig ρ a' = (m.h a').eval ρ from rfl, et.1]; exact hq.1,
          by rw [show m.sig ρ b' = (m.h b').eval ρ from rfl, et.2]; exact hq.2⟩, hn⟩
      | _ => simp [Map.specialOk] at h
    | _ => simp [Map.specialOk] at h

private theorem Map.piecesS_bwd {ρ : X → E} {kret : List E → Prop} {rets : List (Tm X)} :
    ∀ (K : ℕ) (Ks : List ℕ) (P : List (List Stmt)) (Q : List (Seg X)), m.PiecesS rets (K :: Ks) P Q →
      (∀ q ∈ Q, q.Sat C rd ρ) → kret (rets.map (Tm.eval ρ)) →
      Stmt.HoldsList C rd (m.sig ρ) P.flatten False kret
  | K, [], [ss], [.cmds rs], h, hs, hk => by
    rw [Map.PiecesS] at h
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact Map.body_bwd _ _ _ _ h (by simpa [Seg.Sat] using hs) hk
  | K, K' :: Ks, ss :: s' :: P, .cmds rs :: q' :: Q, h, hs, hk => by
    rw [Map.PiecesS] at h
    obtain ⟨k, hst, -⟩ := Map.segOk_eq' m h.1
    rw [List.flatten_cons, holdsList_append]
    exact Map.stmts_bwd kret ss _ _ _ _ _ hst (by simpa [Seg.Sat] using hs _ List.mem_cons_self)
      fun _ => Map.piecesS_bwd K' Ks _ _ h.2 (fun q hq => hs q (List.mem_cons_of_mem _ hq)) hk
  | K, K' :: Ks, ss :: s' :: P, .call f a r :: q' :: Q, h, hs, hk
  | K, K' :: Ks, ss :: s' :: P, .inK a r :: q' :: Q, h, hs, hk => by
    simp only [Map.PiecesS] at h
    obtain ⟨h1, h2⟩ := h
    match ss, h1 with
    | [s], h1 =>
      rw [List.flatten_cons, List.singleton_append, Stmt.HoldsList]
      exact Map.special_bwd m h1 (hs _ List.mem_cons_self)
        (Map.piecesS_bwd K' Ks _ _ h2 (fun q hq => hs q (List.mem_cons_of_mem _ hq)) hk)
    | [], h1 | _ :: _ :: _, h1 => simp [Map.specialOk] at h1
  | _, _, [], _, h, _, _ | _, _, _ :: _, [], h, _, _ | _, _, [_], _ :: _ :: _, h, _, _
  | _, _, _ :: _ :: _, [_], h, _, _ | _, _, [_], [.call ..], h, _, _
  | _, _, [_], [.inK ..], h, _, _ | _, _ :: _, [_], [_], h, _, _
  | _, [], _ :: _ :: _, _ :: _ :: _, h, _, _ => by simp [Map.PiecesS] at h

omit [DecidableEq X] in
private theorem map_v_eval' (ρ : X → E) (l : List X) : (l.map Tm.v).map (Tm.eval ρ) = l.map ρ := by
  rw [List.map_map]; rfl

/-- **A map that checks a core function's body in pieces against a segmented reference function
makes it that function**: from a valuation of the core values, the names' words (their owners')
satisfy every segment and give the return words; the listed values own their names. -/
theorem Map.piecesS_fwd_at [Coded X] {f : Fn} {r : SegFunc X} {K : ℕ} {Ks : List ℕ}
    {cuts : List (List ℕ)}
    {P : List (List Stmt)} {pos : List (ℕ × X)}
    (hd : distinct m.ent 0 = true) (hu : m.uses 0 f.params = some K)
    (hp : f.params.map m.h = r.params.map .v) (hP : f.body = P.flatten)
    (hs : m.PiecesS r.rets (K :: Ks) P (segPieces r.segs cuts)) (hpos : ownersAt m pos = true)
    {σ : Val}
    {kret : List E → Prop} (hb : Stmt.HoldsList C rd σ f.body False kret) :
    f.params.map σ = r.params.map (m.rho σ) ∧ (∀ p ∈ pos, m.rho σ p.2 = σ (.n p.1)) ∧
      (∀ s ∈ r.segs, s.Sat C rd (m.rho σ)) ∧ kret (r.rets.map (Tm.eval (m.rho σ))) ∧
        ∀ i, Seg.Agrees σ (m.rho σ) (P.getD i []) ((segPieces r.segs cuts).getD i (.cmds [])) := by
  obtain ⟨hK, ep⟩ := Map.uses_fwd (σ := σ) hu
    ⟨fun _ _ => Map.rho_owner hd σ, fun k hk => by simp at hk⟩
  obtain ⟨hsat, hret, hag⟩ := Map.piecesS_fwd m K Ks P _ hs hK (hP ▸ hb)
  refine ⟨by rw [ep, hp, map_v_eval'], fun p hp => ?_, (sat_segPieces _ cuts).mp hsat, hret, hag⟩
  have := List.all_eq_true.mp hpos p hp
  split at this
  · rename_i x he
    rw [← of_decide_eq_true this]
    exact Map.rho_owner hd σ he
  · cases this

/-- **A map that checks a core function's body in pieces against a segmented reference function
makes that function the core function's**: from a valuation of the names satisfying every segment,
the core values' words (their terms', `Map.sig`) satisfy the body and give the return words; the
listed values take their names' words. -/
theorem Map.piecesS_bwd_at {f : Fn} {r : SegFunc X} {K : ℕ} {Ks : List ℕ} {cuts : List (List ℕ)}
    {P : List (List Stmt)} {pos : List (ℕ × X)}
    (hp : f.params.map m.h = r.params.map .v) (hP : f.body = P.flatten)
    (hs : m.PiecesS r.rets (K :: Ks) P (segPieces r.segs cuts)) (hpos : ownersAt m pos = true)
    {ρ : X → E} {kret : List E → Prop} (hsat : ∀ s ∈ r.segs, s.Sat C rd ρ)
    (hret : kret (r.rets.map (Tm.eval ρ))) :
    f.params.map (m.sig ρ) = r.params.map ρ ∧ (∀ p ∈ pos, m.sig ρ (.n p.1) = ρ p.2) ∧
      Stmt.HoldsList C rd (m.sig ρ) f.body False kret := by
  refine ⟨?_, fun p hp => ?_,
    hP ▸ Map.piecesS_bwd m K Ks P _ hs ((sat_segPieces _ cuts).mpr hsat) hret⟩
  · rw [← map_v_eval' ρ r.params, ← hp, List.map_map]
    rfl
  · have := List.all_eq_true.mp hpos p hp
    show (m.e p.1).1.eval ρ = ρ p.2
    split at this
    · rename_i x he
      rw [he, ← of_decide_eq_true this]
      rfl
    · cases this

/-! ## Inferring the map -/

/-- The commands of the runs of segments, in order. -/
def segCmds : List (Seg X) → List (Cmd X)
  | .cmds cs :: ss => cs ++ segCmds ss
  | _ :: ss => segCmds ss
  | [] => []

/-- The calls among the segments, in order: their arguments' terms and their returned names. -/
def segCalls : List (Seg X) → List (List (Tm X) × List X)
  | .call _ args rets :: ss => (args, rets) :: segCalls ss
  | _ :: ss => segCalls ss
  | [] => []

/-- The inference's walk of a top-level block: a call names its arguments not named yet and its
returned values by the next call segment's terms; a hinted value squared into itself (`x = x * x`,
a bit pinned Boolean) is named by the command it answers; any other statement as `Acc.stmt`
does. -/
def Acc.stmtsSeg [Coded X] : Acc X → List Stmt → List (Cmd X) → List (List (Tm X) × List X) → Acc X
  | a, [], _, _ => a
  | a, .call _ args rets :: ss, rs, (targs, names) :: ns =>
      Acc.stmtsSeg ((a.names args targs).names rets (names.map .v)) ss rs ns
  | a, .atom (.mul d x y) :: ss, .eq t t' :: rs, ns =>
      match Acc.stmt (bif B1.vEqb d x && B1.vEqb d y then a.name d t else a) (.atom (.mul d x y))
          (.eq t t' :: rs) with
      | (a', rs') => Acc.stmtsSeg a' ss rs' ns
  | a, s :: ss, rs, ns =>
      match Acc.stmt a s rs with
      | (a', rs') => Acc.stmtsSeg a' ss rs' ns

/-- **The map of a core function and a segmented reference function that agree**, inferred by
the walk of the check (`infer`), each call's values named at the call. -/
def inferSeg [Coded X] (f : Fn) (r : SegFunc X) : Map X :=
  match Acc.stmtsSeg (((⟨[], 0, 0⟩ : Acc X).names f.params (r.params.map .v))) f.body
      (segCmds r.segs) (segCalls r.segs) with
  | ⟨rev, _, _⟩ => Map.ofList (rev.reverse.map (·.getD (.const 0, false)))

end
end LeanVM.Guest.Ref
