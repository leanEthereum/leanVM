/-
  LeanVM.Guest.Exact.Pins

  A computed hint pinned by the atoms around it in its block: the next atom (`pinsInverse`), or the
  `limbs` hints of `fs_pack` and `challenge_lanes`, which the atoms after them and a `KECCAK` pin.
-/

module

public import LeanVM.Guest.Exact.Atoms
public import LeanVM.Guest.Word
import LeanVM.Guest.Value.Tower
public import LeanVM.Guest.Value.KeccakLayout

/-!
# Pinned in context

`Stmt.blockPinOk p q [] ss`: every atom `a` of `ss` satisfying `p` passes `q pre a post`, where `pre`
are the atoms before it in its block, nearest first, and `post` the statements after it there
(`Stmt.blockNextOk`, but with the context on both sides). `walk_pinsIn`: on a path, each such atom
has every atom of `pre` and of `Stmt.runAtoms post` (the atoms the block runs after it, past calls,
up to its first branch or return) on the path too.

`pinsAll` is the check: an `inverse` followed by its `assertNe`, or one of two `limbs` hints of one
word, each pinned by what the guest does with it:

* `pinsTop` (`fs_pack`): `c = (0, 1, 0)`, `m = x·c`, `hint [l] = limbs m`, `assert_in_k l, l`,
  `s = (0, 0, 1)`, `t = s·l`, `u = x + t`, and a `KECCAK` of the run reading `u` (or a copy of
  it), which rejects a nonzero limb `2`: `x + y²·l` has a zero top limb, so `l` is `x`'s top limb,
  the low limb of `m = x·y`;
* `pinsLane` (`challenge_lanes`): `hint [l] = limbs v`, `w = v + l`, `k = (1, 0, 1)`, `z = w·k`,
  `assert_in_k l, z`: `(v + l)·y⁻¹` is in `K` only when `l` is `v`'s low limb.

`exact_of_pins`, `exact_of_pins_except`, `exact_of_pins_sites`: a path of a body passing the check is
exact (`exact_of_pinned`, `exact_of_pinned_except`, `exact_of_sites` with the context).
-/

namespace LeanVM.Guest.Core

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- The atoms a block runs before its first branch or return, past its calls (which fall
through). -/
def Stmt.runAtoms : List Stmt → List Atom
  | [] => []
  | .atom a :: rest => a :: Stmt.runAtoms rest
  | .call .. :: rest => Stmt.runAtoms rest
  | .callIf .. :: rest => Stmt.runAtoms rest
  | .dispatch .. :: rest => Stmt.runAtoms rest
  | .ite .. :: _ => []
  | .match_ .. :: _ => []
  | .ret _ :: _ => []

/-- The atoms before the next statement: an atom joins them, any other statement clears them. -/
def Stmt.preAfter (pre : List Atom) : Stmt → List Atom
  | .atom a => a :: pre
  | _ => []

-- Structural recursion, one function per type of the nest, as `Stmt.blockNextOk`'s.
mutual
/-- A statement after the atoms `pre`, heading `rest`, passes: an atom `q pre a rest` unless it
fails `p`, the blocks nested in it `blockPinOk`. -/
def Stmt.pinOk (p : Atom → Bool) (q : List Atom → Atom → List Stmt → Bool) :
    List Atom → Stmt → List Stmt → Bool
  | pre, .atom a, rest => !p a || q pre a rest
  | _, .ite _ z n, _ => Stmt.blockPinOk p q [] z && Stmt.blockPinOk p q [] n
  | _, .match_ _ arms, _ => Stmt.armsPinOk p q arms
  | _, .call .., _ => true
  | _, .callIf .., _ => true
  | _, .dispatch .., _ => true
  | _, .ret _, _ => true

/-- **Every atom `a` satisfying `p` passes `q pre a post`** in its block, `pre` the atoms before it
there (after the atoms given), `post` the statements after it; in the nested blocks too. -/
def Stmt.blockPinOk (p : Atom → Bool) (q : List Atom → Atom → List Stmt → Bool) :
    List Atom → List Stmt → Bool
  | _, [] => true
  | pre, s :: rest => Stmt.pinOk p q pre s rest && Stmt.blockPinOk p q (Stmt.preAfter pre s) rest

/-- `Stmt.blockPinOk` of every arm. -/
def Stmt.armsPinOk (p : Atom → Bool) (q : List Atom → Atom → List Stmt → Bool) : List (List Stmt) → Bool
  | [] => true
  | a :: as => Stmt.blockPinOk p q [] a && Stmt.armsPinOk p q as
end

section
variable {p : Atom → Bool} {q : List Atom → Atom → List Stmt → Bool}

mutual
/-- **A block none of whose atoms satisfies `p` passes `Stmt.blockPinOk p q`**, after any atoms. -/
theorem blockPinOk_of_atomsAll : ∀ (pre : List Atom) (ss : List Stmt),
    Stmt.atomsAll (fun a => !p a) ss = true → Stmt.blockPinOk p q pre ss = true
  | _, [], _ => by rw [Stmt.blockPinOk]
  | pre, .atom a :: rest, h => by
      rw [Stmt.atomsAll, Stmt.atomOk, Bool.and_eq_true] at h
      have hp : p a = false := by simpa using h.1
      rw [Stmt.blockPinOk, Stmt.pinOk, hp, blockPinOk_of_atomsAll _ rest h.2]; rfl
  | _, .ite _ z n :: rest, h => by
      simp only [Stmt.atomsAll, Stmt.atomOk, Bool.and_eq_true] at h
      rw [Stmt.blockPinOk, Stmt.pinOk, blockPinOk_of_atomsAll [] z h.1.1, blockPinOk_of_atomsAll [] n h.1.2,
        blockPinOk_of_atomsAll _ rest h.2]; rfl
  | _, .match_ _ arms :: rest, h => by
      simp only [Stmt.atomsAll, Stmt.atomOk, Bool.and_eq_true] at h
      rw [Stmt.blockPinOk, Stmt.pinOk, armsPinOk_of_atomsAll arms h.1, blockPinOk_of_atomsAll _ rest h.2]; rfl
  | _, .call .. :: rest, h | _, .callIf .. :: rest, h | _, .dispatch .. :: rest, h | _, .ret _ :: rest, h => by
      rw [Stmt.atomsAll, Stmt.atomOk, Bool.true_and] at h
      rw [Stmt.blockPinOk, Stmt.pinOk, Bool.true_and]; exact blockPinOk_of_atomsAll _ rest h

/-- `blockPinOk_of_atomsAll` for arms. -/
theorem armsPinOk_of_atomsAll : ∀ (as : List (List Stmt)), Stmt.armsAtomsAll (fun a => !p a) as = true →
    Stmt.armsPinOk p q as = true
  | [], _ => by rw [Stmt.armsPinOk]
  | a :: as, h => by
      rw [Stmt.armsAtomsAll, Bool.and_eq_true] at h
      rw [Stmt.armsPinOk, blockPinOk_of_atomsAll [] a h.1, armsPinOk_of_atomsAll as h.2]; rfl
end
end

/-- A `KECCAK` reading `u` among its cells. -/
def readsCell (u : V) : Atom → Bool
  | .keccak ins _ _ => ins.any fun v ↦ decide (v = u)
  | _ => false

/-- An atom of `run` is a `KECCAK` reading `u`, or reading a copy of `u` made in `run`. -/
def keccakReads (run : List Atom) (u : V) : Bool :=
  run.any (readsCell u) ||
    run.any fun b ↦ match b with
      | .copy w u' => decide (u' = u) && run.any (readsCell w)
      | _ => false

/-- **`fs_pack`'s top limb**: `c = (0, 1, 0)`, `m = x·c` before the hint `hint [l] = limbs m`;
`assert_in_k l, l`, `s = (0, 0, 1)`, `t = s·l`, `u = x + t` after it, and a `KECCAK` of the run
reading `u`. -/
def pinsTop : List Atom → Atom → List Stmt → Bool
  | .mul m' x c :: .const c' w :: _, .hint (.limbs m [l]),
      .atom (.assertInK l1 l2) :: .atom (.const s w2) :: .atom (.mul t s' l3) :: .atom (.add u x' t') :: rest =>
    decide (m' = m) && decide (c' = c) && decide (w = word 0 1) && decide (l1 = l) && decide (l2 = l) &&
      decide (w2 = word 0 0 1) && decide (s' = s) && decide (l3 = l) && decide (x' = x) && decide (t' = t) &&
      keccakReads (Stmt.runAtoms rest) u
  | _, _, _ => false

/-- **`challenge_lanes`' low limb**: `hint [l] = limbs v`, then `w = v + l`, `k = (1, 0, 1)`,
`z = w·k`, `assert_in_k l, z`. -/
def pinsLane : Atom → List Stmt → Bool
  | .hint (.limbs v [l]),
      .atom (.add w v' l') :: .atom (.const k c) :: .atom (.mul z w' k') :: .atom (.assertInK l'' z') :: _ =>
    decide (v' = v) && decide (l' = l) && decide (c = word 1 0 1) && decide (w' = w) && decide (k' = k) &&
      decide (l'' = l) && decide (z' = z)
  | _, _ => false

/-- **The pinned-hint check**: the next atom pins an `inverse` (`pinsInverse`), or a `limbs` hint is
`fs_pack`'s or `challenge_lanes`'. -/
def pinsAll (pre : List Atom) (a : Atom) (post : List Stmt) : Bool :=
  (match post with
    | .atom b :: _ => pinsInverse a b
    | _ => false) || pinsTop pre a post || pinsLane a post

end
end LeanVM.Guest.Core

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value

@[expose] public section

/-- A hint that is not computed is exact. -/
theorem exact_of_not_computed {rd : Reader} {σ : Val} : ∀ {a : Atom}, isComputed a = false → a.Exact rd σ
  | .hint (.witness ..), _ | .hint (.alloc ..), _ | .hint (.allocDyn ..), _ => trivial
  | .hint (.bits ..), h | .hint (.bitsExp ..), h | .hint (.digitsExp ..), h | .hint (.windowsExp ..), h
  | .hint (.limbs ..), h | .hint (.log2Ceil ..), h | .hint (.inverse ..), h => by simp [isComputed] at h
  | .const .., _ | .add .., _ | .mul .., _ | .copy .., _ | .load .., _ | .assertEq .., _ | .assertNe .., _
  | .rangeCheck .., _ | .assertInK .., _ | .keccak .., _ | .touch .., _ | .frameAddr .., _ => trivial

/-! ## The algebra of the two `limbs` pins -/

/-- `x·y`'s low limb is `x`'s top limb. -/
theorem mul_y_limb0' (x : E) : (x * word 0 1).limb 0 = x.limb 2 := by
  rw [eq_ofLimbs x, word, mul_limbs]
  simp [K.ofBits_zero, K.ofBits_one]

/-- A word of `K` added at `y²` makes the top limb zero only as `x`'s top limb. -/
theorem top_pin {x l : E} (hl : IsInK l) (hz : (x + word 0 0 1 * l).limb 2 = 0) :
    l = ofK (x.limb 2) := by
  obtain ⟨h1, h2⟩ := hl
  rw [eq_ofLimbs l, h1, h2, word, mul_limbs, eq_ofLimbs x, add_limbs] at hz
  simp only [ofLimbs_limb2, K.ofBits_zero, K.ofBits_one] at hz
  have hz' : x.limb 2 + l.limb 0 = 0 := by simpa using hz
  rw [eq_ofLimbs l, h1, h2, ofK_eq_ofLimbs, k_add_eq_zero_iff.mp hz']

/-- `(v + l)·(1 + y²)` in `K`, `l` in `K`, makes `l` the low limb of `v`. -/
theorem lane_pin {v l : E} (hl : IsInK l) (hz : IsInK ((v + l) * word 1 0 1)) :
    l = ofK (v.limb 0) := by
  obtain ⟨h1, h2⟩ := hl
  have h := hz.2
  rw [eq_ofLimbs v, eq_ofLimbs l, h1, h2, add_limbs, word, mul_limbs] at h
  simp only [ofLimbs_limb2, K.ofBits_zero, K.ofBits_one] at h
  have hc : v.limb 2 + v.limb 2 = 0 := k_add_eq_zero_iff.mpr rfl
  have h' : v.limb 0 + l.limb 0 = 0 := by simpa [add_assoc, hc] using h
  rw [eq_ofLimbs l, h1, h2, ofK_eq_ofLimbs, k_add_eq_zero_iff.mp h']

/-- A `KECCAK` that holds reads cells with zero top limbs. -/
theorem keccakHolds_tops {f : KeccakFlags} {ins outs : List E} (h : KeccakHolds f ins outs) :
    Keccak.TopsZero (cellsOf ins) := by
  obtain ⟨input, hi, -⟩ := h
  cases hv : f.val
  · exact ((Keccak.keccakInput_noVal hv _ _).mp hi).1
  · exact ((Keccak.keccakInput_val hv _ _).mp hi).1

/-- A cell a holding `KECCAK` reads has a zero top limb. -/
theorem readsCell_top {rd : Reader} {σ : Val} {u : V} {b : Atom} (hr : readsCell u b = true)
    (hb : b.Holds rd σ) : (σ u).limb 2 = 0 := by
  cases b with
  | keccak ins outs flags =>
    obtain ⟨hlen, -, hk⟩ := hb
    simp only [readsCell, List.any_eq_true, decide_eq_true_eq] at hr
    obtain ⟨v, hv, rfl⟩ := hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have ht := keccakHolds_tops hk ⟨i, by omega⟩
    simpa [cellsOf, List.getD_eq_getElem?_getD, hi] using ht
  | _ => simp [readsCell] at hr

/-- A word a holding `KECCAK` of the run reads, or a copy of it reads, has a zero top limb. -/
theorem keccakReads_top {rd : Reader} {σ : Val} {run : List Atom} {u : V} (hr : keccakReads run u = true)
    (hh : ∀ b ∈ run, b.Holds rd σ) : (σ u).limb 2 = 0 := by
  simp only [keccakReads, Bool.or_eq_true, List.any_eq_true] at hr
  rcases hr with ⟨b, hb, hr⟩ | ⟨b, hb, hr⟩
  · exact readsCell_top hr (hh b hb)
  · cases b with
    | copy w u' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hr
      obtain ⟨rfl, b', hb', hr'⟩ := hr
      have hc : σ w = σ u' := hh _ hb
      rw [← hc]
      exact readsCell_top hr' (hh b' hb')
    | _ => simp at hr

/-- `fs_pack`'s top-limb hint is exact when the atoms around it hold and its packed cell's top
limb is zero. -/
theorem top_exact {rd : Reader} {σ : Val} {m x c l s t u : V} (hm : σ m = σ x * σ c) (hc : σ c = word 0 1)
    (hl : IsInK (σ l)) (hs : σ s = word 0 0 1) (ht : σ t = σ s * σ l) (hu : σ u = σ x + σ t)
    (hz : (σ u).limb 2 = 0) : (Atom.hint (.limbs m [l])).Exact rd σ := by
  rw [hu, ht, hs] at hz
  show [σ l] = [ofK ([(σ m).limb 0, (σ m).limb 1, (σ m).limb 2].getD 0 0)]
  rw [List.getD_cons_zero, hm, hc, mul_y_limb0', top_pin hl hz]

/-- `challenge_lanes`' low-limb hint is exact when the atoms after it hold. -/
theorem lane_exact {rd : Reader} {σ : Val} {v l w k z : V} (hw : σ w = σ v + σ l) (hk : σ k = word 1 0 1)
    (hz : σ z = σ w * σ k) (hin : IsInK (σ l) ∧ IsInK (σ z)) : (Atom.hint (.limbs v [l])).Exact rd σ := by
  rw [hz, hw, hk] at hin
  show [σ l] = [ofK ([(σ v).limb 0, (σ v).limb 1, (σ v).limb 2].getD 0 0)]
  rw [List.getD_cons_zero, lane_pin hin.1 hin.2]

/-- **A hint passing `pinsAll` is exact**, on any reader, when the atoms before it and those its
block runs after it hold. -/
theorem pinsAll_exact {rd : Reader} {σ : Val} {pre : List Atom} {a : Atom} {post : List Stmt}
    (h : pinsAll pre a post = true) (hpre : ∀ b ∈ pre, b.Holds rd σ)
    (hpost : ∀ b ∈ Stmt.runAtoms post, b.Holds rd σ) (rd' : Reader) : a.Exact rd' σ := by
  simp only [pinsAll, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · split at h
    · rename_i b rest
      cases a with
      | hint hh =>
        cases hh with
        | inverse x i =>
          cases b with
          | assertNe x' i' p' =>
            simp only [pinsInverse, Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨rfl, rfl⟩ := h
            have := inverse_exact (hpost _ List.mem_cons_self)
            exact this
          | _ => simp [pinsInverse] at h
        | _ => simp [pinsInverse] at h
      | _ => simp [pinsInverse] at h
    · simp at h
  · unfold pinsTop at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩, e10⟩, hk⟩ := h
      subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
      have hz := keccakReads_top hk fun b hb ↦ hpost b (by simp [Stmt.runAtoms, hb])
      exact top_exact (hpre _ List.mem_cons_self) (hpre _ (List.mem_cons_of_mem _ List.mem_cons_self)) (hpost _ List.mem_cons_self).1 (hpost _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (hpost _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (hpost _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hz
    · simp at h
  · unfold pinsLane at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩ := h
      subst e1 e2 e3 e4 e5 e6 e7
      exact lane_exact (hpost _ List.mem_cons_self) (hpost _ (List.mem_cons_of_mem _ List.mem_cons_self)) (hpost _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (hpost _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · simp at h

/-! ## On a path -/

variable {p : Atom → Bool} {q : List Atom → Atom → List Stmt → Bool} {σ : Val}

/-- Events in which each atom `a` satisfying `p` passes `q pre a post` with the atoms of `pre` and
`Stmt.runAtoms post` among the events or the context `ctx`. -/
def PinsIn (p : Atom → Bool) (q : List Atom → Atom → List Stmt → Bool) (ctx es : List Ev) : Prop :=
  ∀ a, Ev.atom a ∈ es → p a = true → ∃ pre post, q pre a post = true ∧
    (∀ b ∈ pre, Ev.atom b ∈ ctx ++ es) ∧ ∀ b ∈ Stmt.runAtoms post, Ev.atom b ∈ ctx ++ es

theorem pinsIn_noAtom {ctx l : List Ev} (h : ∀ a, Ev.atom a ∉ l) : PinsIn p q ctx l :=
  fun a ha _ ↦ absurd ha (h a)

theorem pinsIn_ctx {ctx es : List Ev} (h : PinsIn p q [] es) : PinsIn p q ctx es := by
  intro a ha hp
  obtain ⟨pre, post, hq, h1, h2⟩ := h a ha hp
  exact ⟨pre, post, hq, fun b hb ↦ List.mem_append_right _ (by simpa using h1 b hb),
    fun b hb ↦ List.mem_append_right _ (by simpa using h2 b hb)⟩

theorem pinsIn_append {ctx e1 e2 : List Ev} (h1 : PinsIn p q ctx e1) (h2 : PinsIn p q [] e2) :
    PinsIn p q ctx (e1 ++ e2) := by
  intro a ha hp
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨pre, post, hq, k1, k2⟩ := h1 a ha hp
    refine ⟨pre, post, hq, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · rcases List.mem_append.mp (k1 b hb) with h | h <;> simp [h]
    · rcases List.mem_append.mp (k2 b hb) with h | h <;> simp [h]
  · obtain ⟨pre, post, hq, k1, k2⟩ := h2 a ha hp
    refine ⟨pre, post, hq, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · have := k1 b hb; simp only [List.nil_append] at this; simp [this]
    · have := k2 b hb; simp only [List.nil_append] at this; simp [this]

theorem pinsIn_seq {ctx : List Ev} {o k : Out} (ho : PinsIn p q [] o.evs) (hk : PinsIn p q [] k.evs) :
    PinsIn p q ctx (o.seq k).evs := by
  cases o with
  | fall e =>
    cases k with
    | fall e' => exact pinsIn_append (pinsIn_ctx ho) hk
    | ret e' vs => exact pinsIn_append (pinsIn_ctx ho) hk
    | stuck => exact pinsIn_noAtom (by simp [Out.seq, Out.pre, Out.evs])
  | ret e vs => exact pinsIn_ctx ho
  | stuck => exact pinsIn_noAtom (by simp [Out.seq, Out.evs])

theorem pinsIn_pick {x : V} {args rets : List V} :
    ∀ (j : ℕ) (fs : List FnId), PinsIn p q [] (pick σ x args rets j fs).evs
  | _, [] => pinsIn_noAtom (by simp [pick, Out.evs])
  | j, f :: fs => by
    unfold pick
    split
    · exact pinsIn_noAtom (by simp [Out.evs])
    · exact pinsIn_pick (j + 1) fs

/-- A dispatch calls one callee or gets stuck. -/
theorem pick_fall {x : V} {args rets : List V} :
    ∀ (j : ℕ) (fs : List FnId), pick σ x args rets j fs = .stuck ∨
      ∃ f, pick σ x args rets j fs = .fall [.call f args rets]
  | _, [] => .inl rfl
  | j, f :: fs => by
    unfold pick
    split
    · exact .inr ⟨f, rfl⟩
    · exact pick_fall (j + 1) fs

/-- After a statement that falls through or gets stuck, a block keeps the path of the rest. -/
theorem walk1_fall {s : Stmt}
    (hs : walk1 σ s ≠ .stuck → ∃ e, walk1 σ s = .fall e) (ss : List Stmt) (hw : walk σ (s :: ss) ≠ .stuck) :
    ∀ b, Ev.atom b ∈ (walk σ ss).evs → Ev.atom b ∈ (walk σ (s :: ss)).evs := by
  intro b hb
  rw [walk] at hw ⊢
  cases h1 : walk1 σ s with
  | stuck => rw [h1] at hw; simp [Out.seq] at hw
  | ret e vs => obtain ⟨e', he⟩ := hs (by rw [h1]; simp); rw [h1] at he; cases he
  | fall e =>
    rw [h1] at hw
    cases h2 : walk σ ss with
    | stuck => rw [h2] at hb; simp [Out.evs] at hb
    | fall e' => rw [h2] at hb; simp only [Out.evs] at hb; simp [Out.seq, Out.pre, Out.evs, hb]
    | ret e' vs => rw [h2] at hb; simp only [Out.evs] at hb; simp [Out.seq, Out.pre, Out.evs, hb]

/-- **The atoms a block runs before its first branch are on its path**, if it is not stuck. -/
theorem runAtoms_mem : ∀ (ss : List Stmt), walk σ ss ≠ .stuck →
    ∀ b ∈ Stmt.runAtoms ss, Ev.atom b ∈ (walk σ ss).evs
  | [], _ => by simp [Stmt.runAtoms]
  | .atom a :: rest, hw => by
    have e : walk σ (.atom a :: rest) = (walk σ rest).pre [.atom a] := by rw [walk, walk1]; rfl
    rw [e] at hw ⊢
    cases hr : walk σ rest with
    | stuck => rw [hr] at hw; simp [Out.pre] at hw
    | fall es =>
      intro b hb
      simp only [Stmt.runAtoms, List.mem_cons] at hb
      rcases hb with rfl | hb
      · simp [Out.pre, Out.evs]
      · have := runAtoms_mem rest (by rw [hr]; simp) b hb
        rw [hr] at this
        simp only [Out.evs] at this
        simp only [Out.pre, Out.evs, List.singleton_append]
        exact List.mem_cons_of_mem _ this
    | ret es vs =>
      intro b hb
      simp only [Stmt.runAtoms, List.mem_cons] at hb
      rcases hb with rfl | hb
      · simp [Out.pre, Out.evs]
      · have := runAtoms_mem rest (by rw [hr]; simp) b hb
        rw [hr] at this
        simp only [Out.evs] at this
        simp only [Out.pre, Out.evs, List.singleton_append]
        exact List.mem_cons_of_mem _ this
  | .call f args rets :: rest, hw => fun b hb ↦
    walk1_fall (fun _ ↦ ⟨_, rfl⟩) rest hw b
      (runAtoms_mem rest (fun h ↦ hw (by rw [walk, h]; simp [walk1, Out.seq, Out.pre])) b hb)
  | .callIf c f args :: rest, hw => fun b hb ↦
    walk1_fall (fun _ ↦ ⟨_, rfl⟩) rest hw b
      (runAtoms_mem rest (fun h ↦ hw (by rw [walk, h]; simp [walk1, Out.seq, Out.pre])) b hb)
  | .dispatch x fs args rets :: rest, hw => fun b hb ↦ by
    have hp := pick_fall (σ := σ) (x := x) (args := args) (rets := rets) 0 fs
    refine walk1_fall (fun h ↦ ?_) rest hw b
      (runAtoms_mem rest (fun h ↦ hw (by
        rw [walk, h]; rcases hp with hp | ⟨f, hp⟩ <;> simp [walk1, hp, Out.seq, Out.pre])) b hb)
    rcases hp with hp | ⟨f, hp⟩
    · exact absurd (by simp only [walk1, hp]) h
    · exact ⟨[Ev.call f args rets], by simp only [walk1, hp]⟩
  | .ite .. :: _, _ => by simp [Stmt.runAtoms]
  | .match_ .. :: _, _ => by simp [Stmt.runAtoms]
  | .ret _ :: _, _ => by simp [Stmt.runAtoms]

mutual
/-- **A block passing `Stmt.blockPinOk` after the atoms `pre`** has, on its path, each atom satisfying
`p` with the atoms of its context: those of `pre` given, those on the path. -/
theorem walk_pinsIn : ∀ (pre : List Atom) (ss : List Stmt), Stmt.blockPinOk p q pre ss = true →
    PinsIn p q (pre.map .atom) (walk σ ss).evs
  | _, [], _ => pinsIn_noAtom (by simp [walk, Out.evs])
  | pre, .atom a :: rest, h => by
    simp only [Stmt.blockPinOk, Stmt.pinOk, Stmt.preAfter, Bool.and_eq_true] at h
    have ih := walk_pinsIn (a :: pre) rest h.2
    have e : walk σ (.atom a :: rest) = (walk σ rest).pre [.atom a] := by rw [walk, walk1]; rfl
    rw [e]
    have hrun := runAtoms_mem (σ := σ) rest
    cases hw : walk σ rest with
    | stuck => exact pinsIn_noAtom (by simp [Out.pre, Out.evs])
    | fall es | ret es _ =>
      rw [hw] at ih hrun
      simp only [Out.evs] at ih hrun
      show PinsIn p q (pre.map .atom) ([.atom a] ++ es)
      have key : ∀ x, x ∈ (a :: pre).map Ev.atom ++ es → x ∈ pre.map Ev.atom ++ ([.atom a] ++ es) := by
        intro x hx
        simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
        tauto
      intro a' ha' hp
      simp only [List.singleton_append, List.mem_cons, Ev.atom.injEq] at ha'
      rcases ha' with rfl | ha'
      · have hq : q pre a' rest = true := by simpa [hp] using h.1
        refine ⟨pre, rest, hq, fun b hb ↦ by simp [hb], fun b hb ↦ ?_⟩
        exact List.mem_append_right _ (List.mem_append_right _ (hrun (by simp) b hb))
      · obtain ⟨pre', post, hq, h1, h2⟩ := ih a' ha' hp
        exact ⟨pre', post, hq, fun b hb ↦ key _ (h1 b hb), fun b hb ↦ key _ (h2 b hb)⟩
  | _, .ite c z n :: rest, h => by
    simp only [Stmt.blockPinOk, Stmt.pinOk, Stmt.preAfter, Bool.and_eq_true] at h
    rw [walk, walk1]
    refine pinsIn_seq ?_ (by simpa using walk_pinsIn [] rest h.2)
    cases hb : (if σ c = 0 then walk σ z else walk σ n) with
    | stuck => exact pinsIn_noAtom (by simp [Out.pre, Out.evs])
    | fall es | ret es _ =>
      have hb' : PinsIn p q [] (if σ c = 0 then walk σ z else walk σ n).evs := by
        split
        · simpa using walk_pinsIn [] z h.1.1
        · simpa using walk_pinsIn [] n h.1.2
      rw [hb] at hb'
      simp only [Out.pre, Out.evs]
      exact pinsIn_append (pinsIn_noAtom (by simp)) hb'
  | _, .match_ x arms :: rest, h => by
    simp only [Stmt.blockPinOk, Stmt.pinOk, Stmt.preAfter, Bool.and_eq_true] at h
    rw [walk, walk1]
    exact pinsIn_seq (walkArms_pinsIn x 0 arms h.1) (by simpa using walk_pinsIn [] rest h.2)
  | _, .call _ _ _ :: rest, h => by
    simp only [Stmt.blockPinOk, Stmt.pinOk, Stmt.preAfter, Bool.true_and] at h
    rw [walk, walk1]
    exact pinsIn_seq (pinsIn_noAtom (by simp [Out.evs])) (by simpa using walk_pinsIn [] rest h)
  | _, .callIf c _ _ :: rest, h => by
    simp only [Stmt.blockPinOk, Stmt.pinOk, Stmt.preAfter, Bool.true_and] at h
    rw [walk, walk1]
    refine pinsIn_seq (pinsIn_noAtom ?_) (by simpa using walk_pinsIn [] rest h)
    intro a ha
    simp only [Out.evs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | ha
    · cases ha
    · split at ha <;> cases ha
  | _, .dispatch _ _ _ _ :: rest, h => by
    simp only [Stmt.blockPinOk, Stmt.pinOk, Stmt.preAfter, Bool.true_and] at h
    rw [walk, walk1]
    exact pinsIn_seq (pinsIn_pick 0 _) (by simpa using walk_pinsIn [] rest h)
  | _, .ret _ :: rest, h => by
    rw [walk, walk1]
    exact pinsIn_noAtom (by simp [Out.seq, Out.evs])

/-- `walk_pinsIn` for the arms of a `match`. -/
theorem walkArms_pinsIn (x : V) : ∀ (j : ℕ) (as : List (List Stmt)), Stmt.armsPinOk p q as = true →
    PinsIn p q [] (walkArms σ x j as).evs
  | _, [], _ => pinsIn_noAtom (by simp [walkArms, Out.evs])
  | j, a :: as, h => by
    simp only [Stmt.armsPinOk, Bool.and_eq_true] at h
    rw [walkArms]
    split
    · simpa using walk_pinsIn [] a h.1
    · exact walkArms_pinsIn x (j + 1) as h.2
end

/-- **A path of a body whose computed hints pass `pinsAll` is exact**, on every reader. -/
theorem exact_of_pins {rd : Reader} {body : List Stmt} {es : List Ev} {vs : List V}
    (hpin : Stmt.blockPinOk isComputed pinsAll [] body = true) (hw : walk σ body = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rd σ) (rd' : Reader) : ∀ e ∈ es, e.Exact rd' σ := by
  have hp := walk_pinsIn (σ := σ) [] body hpin
  rw [hw] at hp
  intro e he
  cases e with
  | atom a =>
    cases hc : isComputed a with
    | false => exact exact_of_not_computed hc
    | true =>
      obtain ⟨pre, post, hq, h1, h2⟩ := hp a he hc
      exact pinsAll_exact hq (fun b hb ↦ hes (.atom b) (by simpa [Out.evs] using h1 b hb))
        (fun b hb ↦ hes (.atom b) (by simpa [Out.evs] using h2 b hb)) rd'
  | _ => trivial

/-- **A path whose computed hints pass `pinsAll` but those satisfying `p2`** is exact where those are. -/
theorem exact_of_pins_except {rd : Reader} {body : List Stmt} {es : List Ev} {vs : List V} {p2 : Atom → Bool}
    (hpin : Stmt.blockPinOk (fun a => isComputed a && !p2 a) pinsAll [] body = true)
    (hw : walk σ body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ)
    (h2 : ∀ a, Ev.atom a ∈ es → p2 a = true → a.Exact rd σ) : ∀ e ∈ es, e.Exact rd σ := by
  have hp := walk_pinsIn (σ := σ) [] body hpin
  rw [hw] at hp
  intro e he
  cases e with
  | atom a =>
    cases h2a : p2 a with
    | true => exact h2 a he h2a
    | false =>
      cases hc : isComputed a with
      | false => exact exact_of_not_computed hc
      | true =>
        obtain ⟨pre, post, hq, k1, k2⟩ := hp a he (by simp [hc, h2a])
        exact pinsAll_exact hq (fun b hb ↦ hes (.atom b) (by simpa [Out.evs] using k1 b hb))
          (fun b hb ↦ hes (.atom b) (by simpa [Out.evs] using k2 b hb)) rd
  | _ => trivial

/-- **A path whose computed hints pass `pinsAll` but the atoms `sites`** is exact where those are. -/
theorem exact_of_pins_sites {rd : Reader} {body : List Stmt} {es : List Ev} {vs : List V}
    {sites : List Atom}
    (hpin : Stmt.blockPinOk (fun a => isComputed a && !decide (a ∈ sites)) pinsAll [] body = true)
    (hw : walk σ body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ)
    (h : ∀ a ∈ sites, Ev.atom a ∈ es → a.Exact rd σ) : ∀ e ∈ es, e.Exact rd σ :=
  exact_of_pins_except (p2 := fun a => decide (a ∈ sites)) hpin hw hes fun a ha h2 => h a (of_decide_eq_true h2) ha

end
end LeanVM.Guest.Memory
