/-
  LeanVM.Guest.B1.Sig.PlacedZeroChunks

  `PlacedZero`'s check on a block cut into chunks: the values of a long body's check, one kernel
  run per chunk, from the states between them.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZero
import Mathlib.Tactic.SplitIfs

/-!
# A check in chunks

The check of a body of some hundred thousand statements (`main_loop3`) is too much for one kernel
run. A body cut into chunks (`pieces`) has its facts (`anL`) and its check (`chkL`) given chunk by
chunk: a chunk's claim is its result from the state its predecessor's claim ends in. `anL_chain`
and `chkL_chain` join the claims, the last chunk's the one the chain ends in. A check can also start
a chunk from fewer facts than the state that reaches it (`chkL_anti`): `chkL_chain_from` starts every
chunk from the facts the whole check starts from (`main_loop4`), and `passStep` is a step of the pass
whose result the kernel writes out.
-/

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Guest.Core

@[expose] public section

/-- A body cut into chunks of the given lengths, and what remains after them. -/
def pieces : List ℕ → List Stmt → List (List Stmt) × List Stmt
  | [], b => ([], b)
  | n :: ns, b =>
    match pieces ns (b.drop n) with
    | (cs, l) => (b.take n :: cs, l)

theorem pieces_length : ∀ (ns : List ℕ) (b : List Stmt), (pieces ns b).1.length = ns.length
  | [], _ => rfl
  | n :: ns, b => by simp [pieces, pieces_length ns]

theorem pieces_flatten : ∀ (ns : List ℕ) (b : List Stmt), (pieces ns b).1.flatten ++ (pieces ns b).2 = b
  | [], _ => rfl
  | n :: ns, b => by
    have := pieces_flatten ns (b.drop n)
    simp only [pieces, List.flatten_cons, List.append_assoc, this, List.take_append_drop]

variable (sm rp : FnId → List ℕ) (rp0 : List ℕ)

theorem meetO_assoc (a b c : Option ℕ) : meetO (meetO a b) c = meetO a (meetO b c) := by
  cases a <;> cases b <;> cases c <;> simp [meetO, Nat.and_assoc]

/-- **A block's facts, by its parts**: the facts of `A` and then those of `B` from where `A` falls through. -/
theorem anL_append (S : ℕ) : ∀ (A B : List Stmt), anL sm rp0 S (A ++ B) =
    (match (anL sm rp0 S A).1 with
      | none => none
      | some S' => (anL sm rp0 S' B).1,
     match (anL sm rp0 S A).1 with
      | none => (anL sm rp0 S A).2
      | some S' => meetO (anL sm rp0 S A).2 (anL sm rp0 S' B).2)
  | [], B => by simp [anL, meetO]
  | x :: A, B => by
    rw [List.cons_append]
    cases h : (an1 sm rp0 S x).1 with
    | none => simp [anL, h]
    | some S1 =>
      have ih := anL_append S1 A B
      cases h1 : (anL sm rp0 S1 A).1 with
      | none => simp [anL, h, ih, h1]
      | some S' => simp [anL, h, ih, h1, meetO_assoc]

/-- **`n` chunks' facts, then a last block's**: each chunk's claim from the state its predecessor's ends in,
`S i` the state before chunk `i`. -/
theorem anL_chain : ∀ (cs : List (List Stmt)) (S : ℕ → ℕ) (r : ℕ → Option ℕ) (l : List Stmt),
    (∀ i < cs.length, anL sm rp0 (S i) (cs.getD i []) = (some (S (i + 1)), r i)) →
    anL sm rp0 (S 0) (cs.flatten ++ l) =
      ((anL sm rp0 (S cs.length) l).1,
       (List.range cs.length).foldr (fun i a ↦ meetO (r i) a) (anL sm rp0 (S cs.length) l).2)
  | [], S, r, l, _ => by simp
  | c :: cs, S, r, l, h => by
    have h0 := h 0 (by simp)
    have ih := anL_chain cs (fun i ↦ S (i + 1)) (fun i ↦ r (i + 1)) l fun i hi ↦ by
      simpa using h (i + 1) (by simpa using hi)
    rw [List.flatten_cons, List.append_assoc, anL_append]
    simp only [List.getD_cons_zero] at h0
    rw [h0]
    simp only [ih, List.length_cons, List.range_succ_eq_map, List.foldr_cons, List.foldr_map]

/-- The check of a block up to where `A` ends: its bad values so far and the state it ends in, none when it
does not fall through. -/
def chkP (S : ℕ) (nF nR : List Tag) : List Stmt → List Tag × Option (ℕ × List Tag)
  | [] => ([], some (S, nF))
  | x :: xs =>
    match (an1 sm rp0 S x).1 with
    | none => ((chk1 sm rp rp0 S nF nR x).2, none)
    | some S1 =>
      match chkP S1 (chk1 sm rp rp0 S nF nR x).1 nR xs with
      | (b, st) => ((chk1 sm rp rp0 S nF nR x).2 ++ b, st)

/-- **A block's check, by its parts.** -/
theorem chkL_append (nR : List Tag) : ∀ (S : ℕ) (nF : List Tag) (A B : List Stmt),
    chkL sm rp rp0 S nF nR (A ++ B) = (chkP sm rp rp0 S nF nR A).1 ++
      match (chkP sm rp rp0 S nF nR A).2 with
      | none => []
      | some (S', nF') => chkL sm rp rp0 S' nF' nR B
  | S, nF, [], B => by simp [chkP]
  | S, nF, x :: A, B => by
    rw [List.cons_append]
    cases h : (an1 sm rp0 S x).1 with
    | none => simp [chkL, chkP, h]
    | some S1 =>
      have ih := chkL_append nR S1 (chk1 sm rp rp0 S nF nR x).1 A B
      simp only [chkL, chkP, h, ih]
      rcases chkP sm rp rp0 S1 (chk1 sm rp rp0 S nF nR x).1 nR A with ⟨b, st⟩
      simp

/-- **`n` chunks' checks, then a last block's**: chunk `i` from the state `S i` and needs `nF i` ends in the next
ones, all its bad values satisfying `Q`, and so do the last block's. -/
theorem chkL_chain (nR : List Tag) (Q : Tag → Prop) : ∀ (cs : List (List Stmt)) (S : ℕ → ℕ) (nF : ℕ → List Tag)
    (l : List Stmt),
    (∀ i < cs.length, (chkP sm rp rp0 (S i) (nF i) nR (cs.getD i [])).2 = some (S (i + 1), nF (i + 1)) ∧
      ∀ p ∈ (chkP sm rp rp0 (S i) (nF i) nR (cs.getD i [])).1, Q p) →
    (∀ p ∈ chkL sm rp rp0 (S cs.length) (nF cs.length) nR l, Q p) →
    ∀ p ∈ chkL sm rp rp0 (S 0) (nF 0) nR (cs.flatten ++ l), Q p
  | [], S, nF, l, _, hl => by simpa using hl
  | c :: cs, S, nF, l, h, hl => by
    have h0 := h 0 (by simp)
    have ih := chkL_chain nR Q cs (fun i ↦ S (i + 1)) (fun i ↦ nF (i + 1)) l (fun i hi ↦ by
      simpa using h (i + 1) (by simpa using hi)) (by simpa using hl)
    rw [List.flatten_cons, List.append_assoc, chkL_append]
    simp only [List.getD_cons_zero] at h0
    rw [h0.1]
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h0.2 p hp
    · exact ih p hp

/-! ## Restarting a chunk from fewer facts

A chunk's check needs no exact state: from fewer facts it finds every bad value it finds from more
(`chkL_anti`, `chkP_anti`), and it ends in fewer facts and the same needs. So each chunk can start
from one set `T` that every state of the run holds (`chkL_chain_from`): the check's starting facts,
which its states only add to, and which each chunk's claim checks it ends in. -/

/-- Every value `S` has, `T` has. -/
def Incl (S T : ℕ) : Prop := ∀ v, has S v = true → has T v = true

theorem incl_refl (S : ℕ) : Incl S S := fun _ h ↦ h

theorem Incl.trans {S T U : ℕ} (h1 : Incl S T) (h2 : Incl T U) : Incl S U := fun v h ↦ h2 v (h1 v h)

theorem incl_of_sub {T S : ℕ} (h : sub T S = true) : Incl T S := fun _ hv ↦ has_of_sub h hv

theorem has_put_of_has {S : ℕ} {v : V} (w : V) (h : has S v = true) : has (put S w) v = true := by
  unfold put
  split_ifs
  · simp only [has, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at h ⊢
    exact ⟨h.1, Or.inl h.2⟩
  · exact h

theorem has_put_self (S : ℕ) {w : V} (hw : flat w = true) : has (put S w) w = true := by
  simp [has, put, hw, Nat.testBit_or]

theorem incl_put {S T : ℕ} (h : Incl S T) (w : V) : Incl (put S w) (put T w) := fun v hv ↦ by
  rcases has_put hv with hv' | rfl
  · exact has_put_of_has w (h v hv')
  · simp only [has, Bool.and_eq_true] at hv
    exact has_put_self T hv.1

theorem incl_put_right {S T : ℕ} (h : Incl S T) (w : V) : Incl S (put T w) := fun v hv ↦
  has_put_of_has w (h v hv)

theorem incl_putList {S T : ℕ} (h : Incl S T) : ∀ ws : List V, Incl (putList S ws) (putList T ws)
  | [] => h
  | w :: ws => incl_putList (incl_put h w) ws

theorem incl_putOpt {S T : ℕ} (h : Incl S T) : ∀ o : Option V, Incl (putOpt S o) (putOpt T o)
  | some w => incl_put h w
  | none => h

theorem incl_land {a b c d : ℕ} (h1 : Incl a b) (h2 : Incl c d) : Incl (a &&& c) (b &&& d) := fun v hv ↦ by
  obtain ⟨ha, hc⟩ := has_land hv
  have hb := h1 v ha
  have hd := h2 v hc
  simp only [has, Bool.and_eq_true, Nat.testBit_and] at hb hd ⊢
  exact ⟨hb.1, hb.2, hd.2⟩

theorem incl_pinAtom {S T : ℕ} (h : Incl S T) : ∀ a : Atom, Incl (pinAtom S a) (pinAtom T a)
  | .const d c => by
    simp only [pinAtom]
    split_ifs
    · exact incl_put h d
    · exact h
  | .add d a b => by
    simp only [pinAtom]
    by_cases hS : (has S a && has S b) = true
    · have hT : (has T a && has T b) = true := by
        simp only [Bool.and_eq_true] at hS ⊢
        exact ⟨h a hS.1, h b hS.2⟩
      simp only [hS, hT, ↓reduceIte]
      exact incl_put h d
    · simp only [hS, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact incl_put_right h d
      · exact h
  | .copy d s => by
    simp only [pinAtom]
    by_cases hS : (has S d || has S s) = true
    · have hT : (has T d || has T s) = true := by
        simp only [Bool.or_eq_true] at hS ⊢
        exact hS.imp (h d) (h s)
      simp only [hS, hT, ↓reduceIte]
      exact incl_put (incl_put h d) s
    · simp only [hS, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact incl_put_right (incl_put_right h d) s
      · exact h
  | .keccak ins _ f => by
    simp only [pinAtom]
    split_ifs
    · exact incl_putOpt (incl_putOpt h _) _
    · exact incl_putOpt (incl_putOpt (incl_putOpt (incl_putOpt h _) _) _) _
  | .mul .. | .load .. | .assertEq .. | .assertNe .. | .rangeCheck .. | .assertInK .. | .frameAddr ..
  | .hint _ | .touch .. => h

/-- Both none, or both sets, the first's values in the second. -/
def OIncl : Option ℕ → Option ℕ → Prop
  | none, none => True
  | some a, some b => Incl a b
  | _, _ => False

theorem oIncl_meetO : ∀ {a b c d : Option ℕ}, OIncl a b → OIncl c d → OIncl (meetO a c) (meetO b d)
  | none, none, _, _, _, h => h
  | some _, some _, none, none, h, _ => h
  | some _, some _, some _, some _, h1, h2 => incl_land h1 h2
  | none, some _, _, _, h, _ => False.elim h
  | some _, none, _, _, h, _ => False.elim h
  | some _, some _, none, some _, _, h => False.elim h
  | some _, some _, some _, none, _, h => False.elim h

mutual
/-- **A statement's facts from more facts are more**, falling through and returning, and none for both or neither. -/
theorem an1_mono : ∀ (x : Stmt) {S T : ℕ}, Incl S T →
    OIncl (an1 sm rp0 S x).1 (an1 sm rp0 T x).1 ∧ OIncl (an1 sm rp0 S x).2 (an1 sm rp0 T x).2
  | .atom a, _, _, h => ⟨incl_pinAtom h a, trivial⟩
  | .ite _ z n, _, _, h => by
    simp only [an1]
    exact ⟨oIncl_meetO (anL_mono z h).1 (anL_mono n h).1, oIncl_meetO (anL_mono z h).2 (anL_mono n h).2⟩
  | .match_ _ arms, _, _, h => by
    simp only [an1]
    exact anArms_mono arms h
  | .call .., _, _, h => ⟨incl_putList h _, trivial⟩
  | .callIf .., _, _, h => ⟨h, trivial⟩
  | .dispatch .., _, _, h => ⟨h, trivial⟩
  | .ret _, _, _, h => ⟨trivial, incl_putList h _⟩

/-- **A block's facts from more facts are more.** -/
theorem anL_mono : ∀ (ss : List Stmt) {S T : ℕ}, Incl S T →
    OIncl (anL sm rp0 S ss).1 (anL sm rp0 T ss).1 ∧ OIncl (anL sm rp0 S ss).2 (anL sm rp0 T ss).2
  | [], _, _, h => ⟨h, trivial⟩
  | x :: xs, S, T, h => by
    have hx := an1_mono x h
    simp only [anL]
    revert hx
    cases (an1 sm rp0 S x).1 <;> cases (an1 sm rp0 T x).1 <;> intro hx
    · exact ⟨trivial, hx.2⟩
    · exact False.elim hx.1
    · exact False.elim hx.1
    · have ih := anL_mono xs hx.1
      exact ⟨ih.1, oIncl_meetO hx.2 ih.2⟩

/-- **The arms' facts from more facts are more.** -/
theorem anArms_mono : ∀ (arms : List (List Stmt)) {S T : ℕ}, Incl S T →
    OIncl (anArms sm rp0 S arms).1 (anArms sm rp0 T arms).1 ∧ OIncl (anArms sm rp0 S arms).2 (anArms sm rp0 T arms).2
  | [], _, _, _ => ⟨trivial, trivial⟩
  | a :: as, _, _, h => by
    simp only [anArms]
    exact ⟨oIncl_meetO (anL_mono a h).1 (anArms_mono as h).1, oIncl_meetO (anL_mono a h).2 (anArms_mono as h).2⟩
end

/-- A statement's needs after it do not depend on the facts. -/
theorem chk1_fst (S T : ℕ) (nF nR : List Tag) :
    ∀ x : Stmt, (chk1 sm rp rp0 S nF nR x).1 = (chk1 sm rp rp0 T nF nR x).1
  | .atom _ | .ite .. | .match_ .. | .call .. | .callIf .. | .dispatch .. | .ret _ => rfl

theorem mem_filter_has {S T : ℕ} (h : Incl S T) {l : List Tag} {p : Tag} (hp : p ∈ l.filter fun p ↦ !has T p.1) :
    p ∈ l.filter fun p ↦ !has S p.1 := by
  simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true] at hp ⊢
  refine ⟨hp.1, ?_⟩
  cases hs : has S p.1
  · rfl
  · rw [h _ hs] at hp
    cases hp.2

mutual
/-- **A statement's check from more facts finds no other bad value.** -/
theorem chk1_anti : ∀ (x : Stmt) {S T : ℕ} {nF nR : List Tag}, Incl S T →
    ∀ p ∈ (chk1 sm rp rp0 T nF nR x).2, p ∈ (chk1 sm rp rp0 S nF nR x).2
  | .atom _, _, _, _, _, _, _, hp => hp
  | .ite _ z n, _, _, _, _, h, p, hp => by
    simp only [chk1, List.mem_append] at hp ⊢
    exact hp.imp (chkL_anti z h p) (chkL_anti n h p)
  | .match_ _ arms, _, _, _, _, h, p, hp => by
    simp only [chk1] at hp ⊢
    exact chkArms_anti arms h p hp
  | .call .., _, _, _, _, _, _, hp => hp
  | .callIf .., _, _, _, _, _, _, hp => hp
  | .dispatch .., _, _, _, _, _, _, hp => hp
  | .ret _, _, _, _, _, h, _, hp => mem_filter_has (incl_putList h _) hp

/-- **A block's check from more facts finds no other bad value.** -/
theorem chkL_anti : ∀ (ss : List Stmt) {S T : ℕ} {nF nR : List Tag}, Incl S T →
    ∀ p ∈ chkL sm rp rp0 T nF nR ss, p ∈ chkL sm rp rp0 S nF nR ss
  | [], _, _, _, _, h, _, hp => mem_filter_has h hp
  | x :: xs, S, T, nF, nR, h, p, hp => by
    have hx := (an1_mono sm rp0 x h).1
    simp only [chkL, List.mem_append] at hp ⊢
    rw [chk1_fst sm rp rp0 T S] at hp
    refine hp.imp (chk1_anti x h p) fun hp ↦ ?_
    revert hx hp
    cases (an1 sm rp0 S x).1 <;> cases (an1 sm rp0 T x).1 <;> intro hx hp
    · exact hp
    · exact False.elim hx
    · exact False.elim hx
    · exact chkL_anti xs hx p hp

/-- **The arms' checks from more facts find no other bad value.** -/
theorem chkArms_anti : ∀ (arms : List (List Stmt)) {S T : ℕ} {nR : List Tag}, Incl S T →
    ∀ p ∈ chkArms sm rp rp0 T nR arms, p ∈ chkArms sm rp rp0 S nR arms
  | [], _, _, _, _, _, hp => hp
  | a :: as, _, _, _, h, p, hp => by
    simp only [chkArms, List.mem_append] at hp ⊢
    exact hp.imp (chkL_anti a h p) (chkArms_anti as h p)
end

/-- Both none, or both states, the first's facts in the second's and the same needs. -/
def PIncl : Option (ℕ × List Tag) → Option (ℕ × List Tag) → Prop
  | none, none => True
  | some (a, n), some (b, m) => Incl a b ∧ n = m
  | _, _ => False

/-- **A block's check up to its end from more facts** finds no other bad value and ends in more facts and the same
needs. -/
theorem chkP_anti : ∀ (A : List Stmt) {S T : ℕ} {nF nR : List Tag}, Incl S T →
    (∀ p ∈ (chkP sm rp rp0 T nF nR A).1, p ∈ (chkP sm rp rp0 S nF nR A).1) ∧
      PIncl (chkP sm rp rp0 S nF nR A).2 (chkP sm rp rp0 T nF nR A).2
  | [], _, _, _, _, h => ⟨fun _ hp ↦ hp, h, rfl⟩
  | x :: xs, S, T, nF, nR, h => by
    have hx := (an1_mono sm rp0 x h).1
    have hc := chk1_anti sm rp rp0 x (nF := nF) (nR := nR) h
    simp only [chkP]
    rw [chk1_fst sm rp rp0 T S]
    revert hx
    cases (an1 sm rp0 S x).1 <;> cases (an1 sm rp0 T x).1 <;> intro hx
    · exact ⟨hc, trivial⟩
    · exact False.elim hx
    · exact False.elim hx
    · have ih := chkP_anti xs (nF := (chk1 sm rp rp0 S nF nR x).1) (nR := nR) hx
      refine ⟨fun p hp ↦ ?_, ih.2⟩
      rcases List.mem_append.mp hp with hp | hp
      · exact List.mem_append_left _ (hc p hp)
      · exact List.mem_append_right _ (ih.1 p hp)

/-- **Chunk `i`'s check from the facts `T`** and the needs `nF i` ends holding `T` with the needs `nF (i + 1)`, its
bad values satisfying `Q`. -/
def ChunkOk (T : ℕ) (nF : ℕ → List Tag) (nR : List Tag) (Q : Tag → Prop) (cs : List (List Stmt)) (i : ℕ) : Prop :=
  (chkP sm rp rp0 T (nF i) nR (cs.getD i [])).2.map (fun s ↦ (sub T s.1, s.2)) = some (true, nF (i + 1)) ∧
    ∀ p ∈ (chkP sm rp rp0 T (nF i) nR (cs.getD i [])).1, Q p

instance (T : ℕ) (nF : ℕ → List Tag) (nR : List Tag) (Q : Tag → Prop) [DecidablePred Q] (cs : List (List Stmt))
    (i : ℕ) : Decidable (ChunkOk sm rp rp0 T nF nR Q cs i) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **`n` chunks' checks, then a last block's, each from the facts `T`** (`ChunkOk`), the last block's bad values
satisfying `Q`: a check from more facts than `T` has its bad values satisfying `Q`. -/
theorem chkL_chain_from (nR : List Tag) (Q : Tag → Prop) (T : ℕ) : ∀ (cs : List (List Stmt)) (nF : ℕ → List Tag)
    (l : List Stmt) {S : ℕ}, (∀ i < cs.length, ChunkOk sm rp rp0 T nF nR Q cs i) →
    (∀ p ∈ chkL sm rp rp0 T (nF cs.length) nR l, Q p) →
    Incl T S → ∀ p ∈ chkL sm rp rp0 S (nF 0) nR (cs.flatten ++ l), Q p
  | [], _, l, _, _, hl, hS => fun p hp ↦ hl p (chkL_anti sm rp rp0 l hS p hp)
  | c :: cs, nF, l, S, h, hl, hS => by
    have h0 := h 0 (by simp)
    simp only [ChunkOk, List.getD_cons_zero] at h0
    obtain ⟨hb, hq⟩ := chkP_anti sm rp rp0 c (nF := nF 0) (nR := nR) hS
    rw [List.flatten_cons, List.append_assoc, chkL_append]
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h0.2 p (hb p hp)
    revert h0 hq hp
    cases (chkP sm rp rp0 T (nF 0) nR c).2 with
    | none => intro h0; simp at h0
    | some st =>
      obtain ⟨F, n'⟩ := st
      cases (chkP sm rp rp0 S (nF 0) nR c).2 with
      | none => intro _ hq; exact False.elim hq
      | some st' =>
        obtain ⟨F', n''⟩ := st'
        intro h0 hq hp
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h0
        obtain ⟨⟨hTF, rfl⟩, -⟩ := h0
        obtain ⟨hFF, rfl⟩ := hq
        have ih := chkL_chain_from nR Q T cs (fun i ↦ nF (i + 1)) l (S := F')
          (fun i hi ↦ by simpa [ChunkOk] using h (i + 1) (by simpa using hi)) (by simpa using hl)
          ((incl_of_sub hTF).trans hFF)
        exact ih p hp

/-! ## A pass's steps, by the kernel -/

/-- A block's facts where it falls through and never returns, `0` otherwise: a step of a pass that the
kernel writes out (`kernel_lit`), its value `0` only when the block falls through with no facts or does
not fall through. -/
def passStep (S : ℕ) (b : List Stmt) : ℕ :=
  match anL sm rp0 S b with
  | (some S', none) => S'
  | _ => 0

/-- **A nonzero step falls through and never returns.** -/
theorem anL_of_passStep {S S' : ℕ} {b : List Stmt} (h : passStep sm rp0 S b = S') (h0 : S' ≠ 0) :
    anL sm rp0 S b = (some S', none) := by
  unfold passStep at h
  split at h
  · next S'' he => rw [he, h]
  · exact absurd h.symm h0

/-- The needs a block's check hands on where it falls through: `chk1`'s, which read no facts (`chk1_fst`). -/
def needsL (nF : List Tag) : List Stmt → List Tag
  | [] => nF
  | x :: xs => needsL (chk1 sm rp rp0 0 nF [] x).1 xs

end

end LeanVM.Guest.B1.Sig.PlacedZero
