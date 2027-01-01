/-
  LeanVM.Guest.Exact.Pins

  A computed hint pinned by the atoms around it in its block: the next atom (`pinsInverse`), or the
  `limbs` hints of `fs_pack`, `challenge_lanes`, `conjugate` and `pack_pair`, which the atoms around them and a
  `KECCAK` pin.
-/

module

public import LeanVM.Guest.Exact.Atoms
public import LeanVM.Core.Word
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.Tower
import LeanVM.Core.Value.Conjugate
public import LeanVM.Parameters.Field
public import LeanVM.Core.Vc
import LeanVM.Guest.Value.KeccakChain

/-!
# Pinned in context

`Stmt.blockPinOk p q [] ss`: every atom `a` of `ss` satisfying `p` passes `q pre a post`, where `pre`
are the atoms before it in its block, nearest first, and `post` the statements after it there
(`Stmt.blockNextOk`, but with the context on both sides). `walk_pinsIn`: on a path, each such atom
has every atom of `pre` and of `Stmt.runAtoms post` (the atoms the block runs after it, past calls,
up to its first branch or return) on the path too.

`pinsAll` is the check: an `inverse` followed by its `assertNe`, or a `limbs` hint pinned by what
the guest does with it:

* `pinsTop` (`fs_pack`): `c = (0, 1, 0)`, `m = x·c`, `hint [l] = limbs m`, `assert_in_k l, l`,
  `s = (0, 0, 1)`, `t = s·l`, `u = x + t`, and a `KECCAK` of the run reading `u` (or a copy of
  it), which rejects a nonzero limb `2`: `x + y²·l` has a zero top limb, so `l` is `x`'s top limb,
  the low limb of `m = x·y`;
* `pinsLane` (`challenge_lanes`): `hint [l] = limbs v`, `w = v + l`, `k = (1, 0, 1)`, `z = w·k`,
  `assert_in_k l, z`: `(v + l)·y⁻¹` is in `K` only when `l` is `v`'s low limb;
* `pinsConj` (`conjugate`): `hint [a, b] = limbs v`, `w = v + a`, `k = (1, 0, 1)`, `m = w·k`, `n = m + b`,
  `t = n·k`, `assert_in_k a, b`, `assert_in_k t, t`: `((v + a)·y⁻¹ + b)·y⁻¹` is in `K` only when `a` and `b` are
  `v`'s two low limbs;
* `pinsPairTop`, `pinsPairLow` (`pack_pair`): the same two pins with the atoms found anywhere in the
  context, the cell's zero top limb from a `KECCAK` of the run reading it or `o + u`, `o` an output
  of a `KECCAK` that writes `16`-byte cells (`topZero`: an absorb), or from its split;
* `pinsSplit` (`B.splitHalves`, the cell two blocks share): `hint [lo, hi] = limbs c`, `t = y·hi`, `c = lo + t`, each
  half a word of `8` bytes (`holds8`): a `KECCAK` of the run reads it, or its sum with such a word, as a layout's word
  of `8` bytes. Then the halves are `c`'s two low limbs, and `c`'s top limb is zero (`split_cell`).

A state that a function continues from memory was written by another one: its word of `8` bytes is one only by its
writer. `pinsWith ws` takes such words as the values `ws`, and `exact_of_pinsWith` asks what they hold; `pinsAll` is
`pinsWith []`.

`exact_of_pins`, `exact_of_pins_except`, `exact_of_pins_sites`: a path of a body passing the check is
exact (`exact_of_pinned`, `exact_of_pinned_except`, `exact_of_sites` with the context).
-/

namespace LeanVM.Core

open LeanVM.Core LeanVM.Guest LeanVM.Parameters LeanVM.Semantics
open LeanVM.Core.Value.Keccak (cellsOfState)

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

/-- A `KECCAK` in a layout of `16`-byte cells reading `u` as one of its words `0` to `8`, of at most `16` bytes. -/
def readsCell (u : V) : Atom → Bool
  | .keccak ins _ (.mk 0 _) | .keccak ins _ (.mk 1 _) => (ins.take 9).any fun v ↦ decide (v = u)
  | _ => false

/-- An atom of `run` is a `KECCAK` in a layout of `16`-byte cells reading `u`, or a copy of `u` made in `run`. -/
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

/-- **`conjugate`'s two low limbs**: `hint [a, b] = limbs v`, then `w = v + a`, `k = (1, 0, 1)`, `m = w·k`,
`n = m + b`, `k' = (1, 0, 1)`, `t = n·k'`, `assert_in_k a, b`, `assert_in_k t, t`. -/
def pinsConj : Atom → List Stmt → Bool
  | .hint (.limbs v [a, b]),
      .atom (.add w v' a') :: .atom (.const k c) :: .atom (.mul m w' k') :: .atom (.add n m' b') ::
        .atom (.const j c') :: .atom (.mul t n' j') :: .atom (.assertInK a'' b'') :: .atom (.assertInK t' _) :: _ =>
    decide (v' = v) && decide (a' = a) && decide (c = word 1 0 1) && decide (w' = w) && decide (k' = k) &&
      decide (m' = m) && decide (b' = b) && decide (c' = word 1 0 1) && decide (n' = n) && decide (j' = j) &&
      decide (a'' = a) && decide (b'' = b) && decide (t' = t)
  | _, _ => false

/-- A `KECCAK` writing `o` as one of a state's words `0` to `8` in a layout of `16`-byte cells, or as a digest's. -/
def outCell (o : V) : Atom → Bool
  | .keccak _ outs (.mk _ 0) | .keccak _ outs (.mk _ 1) | .keccak _ outs (.mk _ 7) =>
    (outs.take 9).any fun w ↦ decide (w = o)
  | _ => false

/-- An atom of `run` sets `c = w`. -/
def hasConst (run : List Atom) (c : V) (w : E) : Bool :=
  run.any fun b ↦ match b with
    | .const c' w' => decide (c' = c) && decide (w' = w)
    | _ => false

/-- A `KECCAK` in a layout of `16`-byte cells reading `u` as its word of `8` bytes: word `8` of layout `0`,
word `0` of layout `1`. -/
def readsHalf (u : V) : Atom → Bool
  | .keccak ins _ (.mk 0 _) => ins[8]?.any (V.beq u)
  | .keccak ins _ (.mk 1 _) => ins[0]?.any (V.beq u)
  | _ => false

/-- A `KECCAK` writing `o` as its state's word of `8` bytes. -/
def outHalf (o : V) : Atom → Bool
  | .keccak _ outs (.mk _ 0) => outs[8]?.any (V.beq o)
  | .keccak _ outs (.mk _ 1) => outs[0]?.any (V.beq o)
  | _ => false

/-- **`u` holds `8` bytes by the run**, the values `ws` holding `8`: a `KECCAK` of it reads `u` as its word of `8`
bytes, or, `n` steps deep, so it does a copy of `u`, or `o + u` with `o` one of `ws` or a `KECCAK`'s output of `8`
bytes. One pass of the run a step, which ends at the first atom that shows it. -/
def holds8 (ws : List V) (run : List Atom) : ℕ → V → Bool
  | 0, _ => false
  | n + 1, u => run.any fun b ↦ readsHalf u b || match b with
    | .copy d u' => V.beq u' u && holds8 ws run n d
    | .add d a b => (V.beq a u && (decide (b ∈ ws) || run.any (outHalf b)) && holds8 ws run n d) ||
        (V.beq b u && (decide (a ∈ ws) || run.any (outHalf a)) && holds8 ws run n d)
    | _ => false

/-- **`c` is split into `lo` and `hi`** in the run: `c = lo + t`, `t = y·hi`, both halves of `8` bytes. -/
def isSplit (ws : List V) (run : List Atom) (c lo hi : V) : Bool :=
  run.any fun b ↦ match b with
    | .add c' lo' t => V.beq c' c && V.beq lo' lo && holds8 ws run 4 lo && run.any fun b ↦ match b with
      | .mul t' k hi' => V.beq t' t && V.beq hi' hi && hasConst run k (word 0 1) && holds8 ws run 4 hi
      | _ => false
    | _ => false

/-- **`u` has a zero top limb by the run**: a `KECCAK` of it reads `u` (or a copy), or reads `o + u`
for `o` an output of a `KECCAK` of it (an absorb), or the run splits `u` into halves. -/
def topZero (run : List Atom) (u : V) : Bool :=
  keccakReads run u || run.any fun b ↦ match b with
    | .add d o u' => decide (u' = u) && run.any (outCell o) && keccakReads run d
    | .hint (.limbs c [lo, hi]) => decide (c = u) && isSplit [] run u lo hi
    | _ => false

/-- An `assert_in_k` of `run` names `l`. -/
def inKOf (run : List Atom) (l : V) : Bool :=
  run.any fun b ↦ match b with
    | .assertInK a b' => decide (a = l) || decide (b' = l)
    | _ => false

/-- **`pack_pair`'s top limb**, the atoms found in the context: `m = x·c` with `c = (0, 1, 0)`
before the hint `hint [l] = limbs m`; after it `l` asserted in `K`, `t = s·l` with `s = (0, 0, 1)`,
and `u = x + t` with a zero top limb (`topZero`). -/
def pinsPairTop (pre : List Atom) : Atom → List Stmt → Bool
  | .hint (.limbs m [l]), post =>
    let run := Stmt.runAtoms post
    inKOf run l && pre.any fun b ↦ match b with
      | .mul m' x c => decide (m' = m) && hasConst pre c (word 0 1) && run.any fun b ↦ match b with
        | .add u x' t => decide (x' = x) && topZero run u && run.any fun b ↦ match b with
          | .mul t' s l' => decide (t' = t) && decide (l' = l) && hasConst run s (word 0 0 1)
          | _ => false
        | _ => false
      | _ => false
  | _, _ => false

/-- **`pack_pair`'s low limb**, the atoms found in the run after the hint `hint [l] = limbs v`: `l`
asserted in `K`, `w = v + l`, and `z = w·k` with `k = (1, 0, 1)` and a zero top limb. -/
def pinsPairLow : Atom → List Stmt → Bool
  | .hint (.limbs v [l]), post =>
    let run := Stmt.runAtoms post
    inKOf run l && run.any fun b ↦ match b with
      | .add w v' l' => decide (v' = v) && decide (l' = l) && run.any fun b ↦ match b with
        | .mul z w' k => decide (w' = w) && hasConst run k (word 1 0 1) && topZero run z
        | _ => false
      | _ => false
  | _, _ => false

/-- **A shared cell's two halves**: `hint [lo, hi] = limbs c`, and the run after it splits `c` into them. -/
def pinsSplit (ws : List V) : Atom → List Stmt → Bool
  | .hint (.limbs c [lo, hi]), post => isSplit ws (Stmt.runAtoms post) c lo hi
  | _, _ => false

/-- **The pinned-hint check**, the values `ws` holding `8` bytes: the next atom pins an `inverse` (`pinsInverse`), or a
`limbs` hint is `fs_pack`'s, `challenge_lanes`', `conjugate`'s, `pack_pair`'s or a split cell's. -/
def pinsWith (ws : List V) (pre : List Atom) (a : Atom) (post : List Stmt) : Bool :=
  (match post with
    | .atom b :: _ => pinsInverse a b
    | _ => false) || pinsTop pre a post || pinsLane a post || pinsConj a post || pinsPairTop pre a post ||
    pinsPairLow a post || pinsSplit ws a post

/-- **The pinned-hint check** of a body alone: `pinsWith`, nothing assumed. -/
abbrev pinsAll : List Atom → Atom → List Stmt → Bool := pinsWith []

end
end LeanVM.Core

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Core.Value.Keccak (WordHolds lowHalf highHalf split_cell getD_keccakWritten_asInput
  keccakInput_eq_some_iff wordHolds_wordOfBytes)

@[expose] public section

/-- A hint that is not computed is exact. -/
theorem exact_of_not_computed {rd : Reader} {σ : Val} : ∀ {a : Atom}, isComputed a = false → a.Exact rd σ
  | .hint (.witness ..), _ | .hint (.alloc ..), _ | .hint (.allocDyn ..), _ => trivial
  | .hint (.bits ..), h | .hint (.bitsExp ..), h | .hint (.digitsExp ..), h | .hint (.windowsExp ..), h
  | .hint (.limbs ..), h | .hint (.log2Ceil ..), h | .hint (.inverse ..), h => by simp [isComputed] at h
  | .const .., _ | .add .., _ | .mul .., _ | .copy .., _ | .load .., _ | .assertEq .., _ | .assertNe .., _
  | .rangeCheck .., _ | .assertInK .., _ | .keccak .., _ | .touch .., _ | .frameAddr .., _ => trivial

/-! ## The algebra of the `limbs` pins -/

private theorem word_y : word 0 1 = y := rfl

private theorem word_y_sq : word 0 0 1 = y * y := by rw [y_mul_y]; rfl

private theorem word_y_inv : word 1 0 1 = y⁻¹ := by rw [y_inv]; rfl

/-- `x·y`'s low limb is `x`'s top limb. -/
theorem mul_y_limb0 (x : E) : (x * y).limb 0 = x.limb 2 := by
  conv_lhs => rw [eq_ofLimbs x, ofLimbs_mul_y]
  rfl

/-- `(v + l)·y⁻¹`, `l` in `K`, has a zero top limb only when `l` is `v`'s low limb. -/
theorem lane_pin {v l : E} (hl : IsInK l) (hz : ((v + l) * word 1 0 1).limb 2 = 0) : l = ofK (v.limb 0) := by
  obtain ⟨c, rfl⟩ := (isInK_iff l).mp hl
  rw [word_y_inv, add_ofK_mul_y_inv, ofLimbs_limb2] at hz
  rw [k_add_eq_zero_iff.mp hz]

/-- One of the words `0` to `8` that a holding `KECCAK` reads in a layout of `16`-byte cells has a zero top limb. -/
theorem readsCell_top {rd : Reader} {σ : Val} {u : V} {b : Atom} (hr : readsCell u b = true)
    (hb : b.Holds rd σ) : (σ u).limb 2 = 0 := by
  have key : ∀ {ins outs : List V} {f : KeccakFlags} (odd : Bool), f.input = Keccak.cellLayout odd →
      (Atom.keccak ins outs f).Holds rd σ → ((ins.take 9).any fun v ↦ decide (v = u)) = true → (σ u).limb 2 = 0 := by
    rintro ins outs f odd hf ⟨hlen, -, hk⟩ hr
    simp only [List.any_eq_true, decide_eq_true_eq] at hr
    obtain ⟨v, hv, rfl⟩ := hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hi9 : i < 9 := by simp at hi; omega
    have ht := ((keccakHolds_cells hf).mp hk).1.1 ⟨i, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    simpa [cellsOf, List.getD_eq_getElem?_getD, show i < ins.length by omega] using ht
  unfold readsCell at hr
  split at hr
  · exact key false rfl hb hr
  · exact key true rfl hb hr
  · simp at hr

/-- A word a holding `KECCAK` of the run reads, or a copy of it reads, has a zero top limb. -/
theorem keccakReads_top {rd : Reader} {σ : Val} {run : List Atom} {u : V} (hr : keccakReads run u = true)
    (hh : ∀ b ∈ run, b.Holds rd σ) : (σ u).limb 2 = 0 := by
  simp only [LeanVM.Core.keccakReads, Bool.or_eq_true, List.any_eq_true] at hr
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

/-- One of the words `0` to `8` of a state that a holding `KECCAK` writes in a layout of `16`-byte cells, or of a
digest, has a zero top limb. -/
theorem outCell_top {rd : Reader} {σ : Val} {o : V} {b : Atom} (hr : outCell o b = true) (hb : b.Holds rd σ) :
    (σ o).limb 2 = 0 := by
  have key : ∀ {ins outs : List V} {f : KeccakFlags}, (∀ (O : KeccakState) (os : List E),
      KeccakWrites f O os → ∀ i < keccakOutCount f, i < 9 → (os.getD i 0).limb 2 = 0) →
      (Atom.keccak ins outs f).Holds rd σ → ((outs.take 9).any fun w ↦ decide (w = o)) = true →
      (σ o).limb 2 = 0 := by
    rintro ins outs f hf ⟨-, hlen, input, -, hw⟩ hr
    simp only [List.any_eq_true, decide_eq_true_eq] at hr
    obtain ⟨w, hw', rfl⟩ := hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw'
    rw [List.length_take, Nat.lt_min] at hi
    simpa [List.getD_eq_getElem?_getD, hi.2] using hf _ _ hw i (hlen ▸ hi.2) hi.1
  have state : ∀ {f : KeccakFlags} (odd : Bool), f.output = Keccak.cellOutput odd →
      ∀ (O : KeccakState) (os : List E), KeccakWrites f O os → ∀ i < keccakOutCount f, i < 9 →
        (os.getD i 0).limb 2 = 0 := by
    intro f odd hf O os h i _ hi
    rw [h.cell_all hf ⟨i, by omega⟩]
    exact Keccak.cellsOfState_limb2 O odd hi
  unfold outCell at hr
  split at hr
  · exact key (state false rfl) hb hr
  · exact key (state true rfl) hb hr
  · refine key (fun O os h i hi _ ↦ ?_) hb hr
    match i, hi with
    | 0, _ => rw [h.digest_fst (.inl rfl)]; rfl
    | 1, _ => rw [h.digest_snd (.inl rfl)]; rfl
  · simp at hr

theorem hasConst_eq {rd : Reader} {σ : Val} {run : List Atom} {c : V} {w : E} (h : hasConst run c w = true)
    (hh : ∀ b ∈ run, b.Holds rd σ) : σ c = w := by
  simp only [hasConst, List.any_eq_true] at h
  obtain ⟨b, hb, h⟩ := h
  cases b with
  | const c' w' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hh _ hb
  | _ => simp at h

private theorem some_of_beq {o : Option V} {u : V} (h : o.any (V.beq u) = true) : o = some u := by
  cases o with
  | none => simp at h
  | some v => rw [V.beq_iff.mp h]

/-- The word a holding `KECCAK` reads in its layout's word of `8` bytes holds `8`. -/
theorem readsHalf_holds {rd : Reader} {σ : Val} {u : V} {b : Atom} (hr : readsHalf u b = true) (hb : b.Holds rd σ) :
    WordHolds 8 (σ u) := by
  have key : ∀ {ins outs : List V} {l : KeccakInputLayout} {w : KeccakOutputLayout} (c : Fin 12), l.size c = 8 →
      (Atom.keccak ins outs (.mk l w)).Holds rd σ → ins[c.val]? = some u → WordHolds 8 (σ u) := by
    rintro ins outs l w c hs ⟨-, -, input, hin, -⟩ hu
    have := (keccakInput_eq_some_iff.mp hin).1 c
    rw [hs] at this
    simpa [cellsOf, List.getD_eq_getElem?_getD, hu] using this
  unfold readsHalf at hr
  split at hr
  · exact key 8 (by decide) hb (some_of_beq hr)
  · exact key 0 (by decide) hb (some_of_beq hr)
  · simp at hr

/-- The word a holding `KECCAK` writes in its layout's word of `8` bytes holds `8`. -/
theorem outHalf_holds {rd : Reader} {σ : Val} {o : V} {b : Atom} (hr : outHalf o b = true) (hb : b.Holds rd σ) :
    WordHolds 8 (σ o) := by
  have key : ∀ {ins outs : List V} {r : KeccakInputLayout} {l : Fin 7} (c : Fin 12), KeccakInputLayout.size l.castSucc c = 8 →
      (Atom.keccak ins outs (.mk r (.asInput l))).Holds rd σ → outs[c.val]? = some o → WordHolds 8 (σ o) := by
    rintro ins outs r l c hs ⟨-, -, input, -, h⟩ ho
    have hc := h c (by rw [length_keccakWritten, KeccakOutputLayout.words_asInput]; exact c.isLt)
    rw [getD_keccakWritten_asInput] at hc
    have : σ o = stateWord l.castSucc (keccakF1600 input) c := by
      simpa [List.getD_eq_getElem?_getD, ho] using hc
    rw [this, ← hs]
    exact wordHolds_wordOfBytes _ _ _
  unfold outHalf at hr
  split at hr
  · exact key (l := 0) 8 (by decide) hb (some_of_beq hr)
  · exact key (l := 1) 0 (by decide) hb (some_of_beq hr)
  · simp at hr

/-- A word `holds8` names holds `8` bytes, the atoms of the run holding, those of `ws` holding `8`. -/
theorem holds8_holds {rd : Reader} {σ : Val} {ws : List V} {run : List Atom} (hh : ∀ b ∈ run, b.Holds rd σ)
    (h8 : ∀ v ∈ ws, WordHolds 8 (σ v)) : ∀ (n : ℕ) {u : V}, holds8 ws run n u = true → WordHolds 8 (σ u)
  | 0, _, h => by simp [holds8] at h
  | n + 1, u, h => by
    rw [holds8, List.any_eq_true] at h
    obtain ⟨b, hb, h⟩ := h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact readsHalf_holds h (hh b hb)
    · have known : ∀ {o : V}, (decide (o ∈ ws) || run.any (outHalf o)) = true → WordHolds 8 (σ o) := by
        intro o ho
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at ho
        rcases ho with ho | ⟨b', hb', ho⟩
        · exact h8 _ ho
        · exact outHalf_holds ho (hh b' hb')
      cases b with
      | copy d u' =>
        simp only [Bool.and_eq_true, V.beq_iff] at h
        obtain ⟨rfl, h⟩ := h
        have hc : σ d = σ u' := hh _ hb
        exact hc ▸ holds8_holds hh h8 n h
      | add d x z =>
        have e : σ d = σ x + σ z := hh _ hb
        simp only [Bool.or_eq_true (V.beq _ _ && _ && _), Bool.and_eq_true, V.beq_iff] at h
        rcases h with ⟨⟨rfl, ho⟩, hd⟩ | ⟨⟨rfl, ho⟩, hd⟩
        · have := (holds8_holds hh h8 n hd).add (known ho)
          rwa [e, add_assoc, e_add_self, add_zero] at this
        · have := (known ho).add (holds8_holds hh h8 n hd)
          rwa [e, ← add_assoc, e_add_self, zero_add] at this
      | _ => simp at h

/-- **A split cell's halves**, the atoms of the run holding: `c`'s two low limbs, its top one zero. -/
theorem isSplit_eq {rd : Reader} {σ : Val} {ws : List V} {run : List Atom} {c lo hi : V}
    (h : isSplit ws run c lo hi = true) (hh : ∀ b ∈ run, b.Holds rd σ) (h8 : ∀ v ∈ ws, WordHolds 8 (σ v)) :
    σ lo = lowHalf (σ c) ∧ σ hi = highHalf (σ c) ∧ (σ c).limb 2 = 0 := by
  simp only [isSplit, List.any_eq_true] at h
  obtain ⟨b, hb, h⟩ := h
  cases b with
  | add c' lo' t =>
    simp only [Bool.and_eq_true, V.beq_iff, List.any_eq_true] at h
    obtain ⟨⟨⟨rfl, rfl⟩, hl⟩, b, hb2, h⟩ := h
    cases b with
    | mul t' k hi' =>
      simp only [Bool.and_eq_true, V.beq_iff] at h
      obtain ⟨⟨⟨rfl, rfl⟩, hk⟩, hr⟩ := h
      have e1 : σ c' = σ lo' + σ t' := hh _ hb
      have e2 : σ t' = σ k * σ hi' := hh _ hb2
      rw [hasConst_eq hk hh, word_y] at e2
      rw [e2] at e1
      exact (split_cell (holds8_holds hh h8 4 hl) (holds8_holds hh h8 4 hr)).mp e1.symm
    | _ => simp at h
  | _ => simp at h

/-- A word `topZero` names has a zero top limb, the atoms of the run holding. -/
theorem topZero_top {rd : Reader} {σ : Val} {run : List Atom} {u : V} (hr : topZero run u = true)
    (hh : ∀ b ∈ run, b.Holds rd σ) : (σ u).limb 2 = 0 := by
  simp only [topZero, Bool.or_eq_true, List.any_eq_true] at hr
  rcases hr with hr | ⟨b, hb, hr⟩
  · exact keccakReads_top hr hh
  · cases b with
    | add d o u' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hr
      obtain ⟨⟨rfl, b', hb', ho⟩, hd⟩ := hr
      have e : σ d = σ o + σ u' := hh _ hb
      have h1 := keccakReads_top hd hh
      rw [e, limb_add, outCell_top ho (hh b' hb'), zero_add] at h1
      exact h1
    | hint h =>
      split at hr
      · simp_all
      · rename_i heq
        cases heq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        obtain ⟨rfl, hr⟩ := hr
        exact (isSplit_eq hr hh (by simp)).2.2
      · simp at hr
    | _ => simp at hr

theorem inKOf_isInK {rd : Reader} {σ : Val} {run : List Atom} {l : V} (h : inKOf run l = true)
    (hh : ∀ b ∈ run, b.Holds rd σ) : IsInK (σ l) := by
  simp only [inKOf, List.any_eq_true] at h
  obtain ⟨b, hb, h⟩ := h
  cases b with
  | assertInK a b' =>
    have hk : IsInK (σ a) ∧ IsInK (σ b') := hh _ hb
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | rfl
    · exact hk.1
    · exact hk.2
  | _ => simp at h

/-- **A top-limb hint is exact**: `m = x·y`, `l` in `K` and `x + y²·l` with a zero top limb. -/
theorem top_exact {rd : Reader} {σ : Val} {m x c l s t u : V} (hm : σ m = σ x * σ c) (hc : σ c = word 0 1)
    (hl : IsInK (σ l)) (hs : σ s = word 0 0 1) (ht : σ t = σ s * σ l) (hu : σ u = σ x + σ t)
    (hz : (σ u).limb 2 = 0) : (Atom.hint (.limbs m [l])).Exact rd σ := by
  rw [hu, ht, hs, word_y_sq] at hz
  show [σ l] = [ofK ([(σ m).limb 0, (σ m).limb 1, (σ m).limb 2].getD 0 0)]
  rw [List.getD_cons_zero, hm, hc, word_y, mul_y_limb0, (top_pin_iff _ _).mp ⟨hl, hz⟩]

/-- **A low-limb hint is exact**: `l` in `K` and `(v + l)·y⁻¹` with a zero top limb. -/
theorem lane_exact {rd : Reader} {σ : Val} {v l w k z : V} (hw : σ w = σ v + σ l) (hk : σ k = word 1 0 1)
    (hz : σ z = σ w * σ k) (hl : IsInK (σ l)) (h2 : (σ z).limb 2 = 0) : (Atom.hint (.limbs v [l])).Exact rd σ := by
  rw [hz, hw, hk] at h2
  show [σ l] = [ofK ([(σ v).limb 0, (σ v).limb 1, (σ v).limb 2].getD 0 0)]
  rw [List.getD_cons_zero, lane_pin hl h2]

/-- `pinsConj` pins its hint. -/
theorem pinsConj_exact {rd : Reader} {σ : Val} {a : Atom} {post : List Stmt} (h : pinsConj a post = true)
    (hrun : ∀ b ∈ Stmt.runAtoms post, b.Holds rd σ) (rd' : Reader) : a.Exact rd' σ := by
  unfold pinsConj at h
  split at h
  · rename_i v a b w v' a' k c m w' k' n m' b' j c' t n' j' a'' b'' t' t'' rest
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
    simp only [Stmt.runAtoms, List.forall_mem_cons, Atom.Holds] at hrun
    obtain ⟨e1, e2, e3, e4, e5, e6, ⟨i1, i2⟩, ⟨i3, -⟩, -⟩ := hrun
    rw [e6, e4, e3, e1, e2, e5, word_y_inv] at i3
    obtain ⟨l0, l1⟩ := (limbs_iff _ _ _).mp ⟨i1, i2, i3⟩
    show [σ _, σ _] = [ofK ([(σ _).limb 0, (σ _).limb 1, (σ _).limb 2].getD 0 0),
      ofK ([(σ _).limb 0, (σ _).limb 1, (σ _).limb 2].getD 1 0)]
    rw [l0, l1]
    rfl
  · simp at h

/-- `pinsPairTop` pins its hint. -/
theorem pinsPairTop_exact {rd : Reader} {σ : Val} {pre : List Atom} {a : Atom} {post : List Stmt}
    (h : pinsPairTop pre a post = true) (hpre : ∀ b ∈ pre, b.Holds rd σ)
    (hrun : ∀ b ∈ Stmt.runAtoms post, b.Holds rd σ) (rd' : Reader) : a.Exact rd' σ := by
  unfold pinsPairTop at h
  split at h
  · simp only [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨hl, b, hb, h⟩ := h
    cases b with
    | mul m' x c =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      obtain ⟨⟨rfl, hc⟩, b, hb2, h⟩ := h
      cases b with
      | add u x' t =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
        obtain ⟨⟨rfl, hz⟩, b, hb3, h⟩ := h
        cases b with
        | mul t' s l' =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨rfl, rfl⟩, hs⟩ := h
          exact top_exact (hpre _ hb) (hasConst_eq hc hpre) (inKOf_isInK hl hrun) (hasConst_eq hs hrun) (hrun _ hb3)
            (hrun _ hb2) (topZero_top hz hrun)
        | _ => simp at h
      | _ => simp at h
    | _ => simp at h
  · simp at h

/-- `pinsPairLow` pins its hint. -/
theorem pinsPairLow_exact {rd : Reader} {σ : Val} {a : Atom} {post : List Stmt} (h : pinsPairLow a post = true)
    (hrun : ∀ b ∈ Stmt.runAtoms post, b.Holds rd σ) (rd' : Reader) : a.Exact rd' σ := by
  unfold pinsPairLow at h
  split at h
  · simp only [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨hl, b, hb, h⟩ := h
    cases b with
    | add w v' l' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      obtain ⟨⟨rfl, rfl⟩, b, hb2, h⟩ := h
      cases b with
      | mul z w' k =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, hk⟩, hz⟩ := h
        exact lane_exact (hrun _ hb) (hasConst_eq hk hrun) (hrun _ hb2) (inKOf_isInK hl hrun) (topZero_top hz hrun)
      | _ => simp at h
    | _ => simp at h
  · simp at h

/-- `pinsSplit` pins its hint. -/
theorem pinsSplit_exact {rd : Reader} {σ : Val} {ws : List V} {a : Atom} {post : List Stmt}
    (h : pinsSplit ws a post = true) (hrun : ∀ b ∈ Stmt.runAtoms post, b.Holds rd σ)
    (h8 : ∀ v ∈ ws, WordHolds 8 (σ v)) (rd' : Reader) : a.Exact rd' σ := by
  unfold pinsSplit at h
  split at h
  · obtain ⟨e1, e2, -⟩ := isSplit_eq h hrun h8
    show [σ _, σ _] = [ofK ([(σ _).limb 0, (σ _).limb 1, (σ _).limb 2].getD 0 0),
      ofK ([(σ _).limb 0, (σ _).limb 1, (σ _).limb 2].getD 1 0)]
    rw [e1, e2]
    rfl
  · simp at h

/-- **A hint passing `pinsWith ws` is exact**, on any reader, when the atoms before it and those its
block runs after it hold, and the words `ws` hold `8` bytes. -/
theorem pinsWith_exact {rd : Reader} {σ : Val} {ws : List V} {pre : List Atom} {a : Atom} {post : List Stmt}
    (h : pinsWith ws pre a post = true) (hpre : ∀ b ∈ pre, b.Holds rd σ)
    (hpost : ∀ b ∈ Stmt.runAtoms post, b.Holds rd σ) (h8 : ∀ v ∈ ws, WordHolds 8 (σ v)) (rd' : Reader) :
    a.Exact rd' σ := by
  simp only [pinsWith, Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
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
      exact top_exact (hpre _ List.mem_cons_self) (hpre _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (hpost _ List.mem_cons_self).1 (hpost _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (hpost _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (hpost _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hz
    · simp at h
  · unfold pinsLane at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩ := h
      subst e1 e2 e3 e4 e5 e6 e7
      have hin := hpost _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      exact lane_exact (hpost _ List.mem_cons_self) (hpost _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (hpost _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hin.1 hin.2.2
    · simp at h
  · exact pinsConj_exact h hpost rd'
  · exact pinsPairTop_exact h hpre hpost rd'
  · exact pinsPairLow_exact h hpost rd'
  · exact pinsSplit_exact h hpost h8 rd'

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
theorem pick_stuck_or_call {x : V} {args rets : List V} :
    ∀ (j : ℕ) (fs : List FnId), pick σ x args rets j fs = .stuck ∨
      ∃ f, pick σ x args rets j fs = .fall [.call f args rets]
  | _, [] => .inl rfl
  | j, f :: fs => by
    unfold pick
    split
    · exact .inr ⟨f, rfl⟩
    · exact pick_stuck_or_call (j + 1) fs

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
    have hp := pick_stuck_or_call (σ := σ) (x := x) (args := args) (rets := rets) 0 fs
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

/-- **A path of a body whose computed hints pass `pinsWith ws` is exact**, on every reader, the words `ws` holding `8`
bytes. -/
theorem exact_of_pinsWith {rd : Reader} {body : List Stmt} {es : List Ev} {vs : List V} {ws : List V}
    (hpin : Stmt.blockPinOk isComputed (pinsWith ws) [] body = true) (hw : walk σ body = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rd σ) (h8 : ∀ v ∈ ws, WordHolds 8 (σ v)) (rd' : Reader) :
    ∀ e ∈ es, e.Exact rd' σ := by
  have hp := walk_pinsIn (σ := σ) [] body hpin
  rw [hw] at hp
  intro e he
  cases e with
  | atom a =>
    cases hc : isComputed a with
    | false => exact exact_of_not_computed hc
    | true =>
      obtain ⟨pre, post, hq, h1, h2⟩ := hp a he hc
      exact pinsWith_exact hq (fun b hb ↦ hes (.atom b) (by simpa [Out.evs] using h1 b hb))
        (fun b hb ↦ hes (.atom b) (by simpa [Out.evs] using h2 b hb)) h8 rd'
  | _ => trivial

/-- **A path of a body whose computed hints pass `pinsAll` is exact**, on every reader. -/
theorem exact_of_pins {rd : Reader} {body : List Stmt} {es : List Ev} {vs : List V}
    (hpin : Stmt.blockPinOk isComputed pinsAll [] body = true) (hw : walk σ body = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rd σ) (rd' : Reader) : ∀ e ∈ es, e.Exact rd' σ :=
  exact_of_pinsWith hpin hw hes (by simp) rd'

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
        exact pinsWith_exact hq (fun b hb ↦ hes (.atom b) (by simpa [Out.evs] using k1 b hb))
          (fun b hb ↦ hes (.atom b) (by simpa [Out.evs] using k2 b hb)) (by simp) rd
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
