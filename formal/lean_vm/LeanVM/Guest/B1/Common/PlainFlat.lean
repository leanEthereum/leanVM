/-
  LeanVM.Guest.B1.Common.PlainFlat

  A tree whose reads but its token loads all lie in a region (`Tree.PlainAt`), node by node; a flat run reading
  only through given pointers below given bounds (`readsVia`), decided on its statements.
-/

module

public import LeanVM.Guest.B1.Common.StaticAccs
public import LeanVM.Guest.Memory.RetokPlain
import LeanVM.Guest.Value.Bits

/-!
# Plain reads through pointers

`Tree.PlainAt P tk X t`: every read of `t` but a token load reads a word of `X`; it gives `Tree.PlainIn` on `X`
(`Tree.PlainAt.plainIn`) and holds of a node whose own reads lie in `X` over callees that have it (`plainAt_node`).

`readsVia tkf ptrs s`: the statement reads memory, but at a token load, only through a pointer of `ptrs` below its
bound, and runs no frame address. `plain_flat`: on a flat run so, each pointer `g^b`, every read is a word `b + k`
below the bound.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **Reads in a region**: every read of `t` but a token load reads a word of `X`. -/
def _root_.LeanVM.Guest.Memory.Tree.PlainAt (P : Core.Program) (tk : FnId → V → Bool) (X : ℕ → Prop) (t : Tree) :
    Prop :=
  ∀ A ∈ t.plainAddrs P tk, ∃ i, A = addressOfIndex i ∧ X i

section

variable {P : Core.Program} {tk : FnId → V → Bool} {X Y : ℕ → Prop}

theorem _root_.LeanVM.Guest.Memory.Tree.PlainAt.plainIn {t : Tree} (h : t.PlainAt P tk X) : t.PlainIn P tk X :=
  fun A hA => Or.inl (h A hA)

theorem _root_.LeanVM.Guest.Memory.Tree.PlainAt.mono {t : Tree} (h : t.PlainAt P tk X) (hXY : ∀ i, X i → Y i) :
    t.PlainAt P tk Y := fun A hA =>
  let ⟨i, hi, hx⟩ := h A hA
  ⟨i, hi, hXY i hx⟩

theorem plainAt_phantom {f : FnId} {σ : Val} : (Tree.phantom f σ).PlainAt P tk X := fun A hA => by
  rw [plainAddrs_phantom] at hA
  exact (List.not_mem_nil hA).elim

/-- **A node's reads in `X`**: its own and its callees'. -/
theorem plainAt_node {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (hown : ∀ e ∈ (Tree.node f σ bufs kids).events P, ∀ A ∈ e.plainAddrs (tk f) σ,
      ∃ i, A = addressOfIndex i ∧ X i)
    (hk : ∀ k ∈ kids, k.PlainAt P tk X) : (Tree.node f σ bufs kids).PlainAt P tk X := fun A hA => by
  rcases mem_plainAddrs_node.mp hA with ⟨e, he, hAe⟩ | ⟨k, hk', hAk⟩
  · exact hown e he A hAe
  · exact hk k hk' A hAk

end

/-! ## Pointers -/

/-- A hint's heap words within one of `ptrs`: `len` words from `p·g^off` with `off + len` within `p`'s bound. -/
def destIn (ptrs : List (V × ℕ)) : Dest → Bool
  | .stack _ => true
  | .heap p off len => ptrs.any fun q => q.1 == p && decide (off + len ≤ q.2)

/-- A hint's memory words within `ptrs`. -/
def hintIn (ptrs : List (V × ℕ)) : Hint → Bool
  | .witness _ d | .bits _ _ _ d | .bitsExp _ _ d | .digitsExp _ _ _ _ _ _ d | .windowsExp _ _ _ _ d => destIn ptrs d
  | .log2Ceil b _ _ _ => destIn ptrs b
  | _ => true

/-- **A statement reading through `ptrs`**: a load not of a token value (`tkf`) through a pointer of `ptrs` below
its bound, a hint's words likewise, no frame run. -/
def readsVia (tkf : V → Bool) (ptrs : List (V × ℕ)) : Stmt → Bool
  | .atom (.load d p off) => tkf d || ptrs.any fun q => q.1 == p && decide (off < q.2)
  | .atom (.hint h) => hintIn ptrs h
  | .atom (.frameAddr _ run) => run.isEmpty
  | _ => true

/-- An event with a read is an atom. -/
theorem atom_of_plainAddrs {tkf : V → Bool} {σ : Val} {e : Ev} {A : K} (h : A ∈ e.plainAddrs tkf σ) :
    ∃ a, e = .atom a := by
  cases e with
  | atom a => exact ⟨a, rfl⟩
  | _ => simp [Ev.plainAddrs] at h

theorem gpow_ptr {σ : Val} {p : V} {b : ℕ} (h : σ p = gen ^ b) (k : ℕ) :
    (σ p).limb 0 * addressOfIndex k = addressOfIndex (b + k) := by
  rw [h, Value.gen_pow_eq_ofK, addr_gpow]

/-- A heap destination's words within `ptrs`, each pointer a power of `g`, lie in `X`. -/
theorem destIn_sound {ptrs : List (V × ℕ)} {σ : Val} {X : ℕ → Prop}
    (hX : ∀ q ∈ ptrs, ∃ b, σ q.1 = gen ^ b ∧ ∀ k < q.2, X (b + k)) {d : Dest} (hd : destIn ptrs d = true) :
    ∀ A ∈ d.heapAddrs σ, ∃ i, A = addressOfIndex i ∧ X i := by
  intro A hA
  cases d with
  | stack _ => simp [Dest.heapAddrs] at hA
  | heap p off len =>
    simp only [destIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
    obtain ⟨q, hq, rfl, hle⟩ := hd
    simp only [Dest.heapAddrs, List.mem_map, List.mem_range] at hA
    obtain ⟨k, hk, rfl⟩ := hA
    obtain ⟨b, hb, hXb⟩ := hX q hq
    exact ⟨b + (off + k), gpow_ptr hb _, hXb _ (by omega)⟩

/-- **A flat run reading through pointers `g^b` below their bounds** reads words `b + k` below them. -/
theorem plain_flat {tkf : V → Bool} {ptrs : List (V × ℕ)} {σ : Val} {X : ℕ → Prop} {l : List Stmt}
    (hl : l.all sFlat = true) (hp : l.all (readsVia tkf ptrs) = true)
    (hX : ∀ q ∈ ptrs, ∃ b, σ q.1 = gen ^ b ∧ ∀ k < q.2, X (b + k)) :
    ∀ e ∈ l.flatMap (flEvs σ), ∀ A ∈ e.plainAddrs tkf σ, ∃ i, A = addressOfIndex i ∧ X i := by
  intro e he A hA
  obtain ⟨a, rfl⟩ := atom_of_plainAddrs hA
  have hs := List.all_eq_true.mp hp _ (atom_mem_flat hl he)
  cases a with
  | load d p off =>
    simp only [Ev.plainAddrs] at hA
    split at hA
    · exact (List.not_mem_nil hA).elim
    · rename_i hd
      rw [List.mem_singleton] at hA
      subst hA
      simp only [readsVia, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hs
      rcases hs with hs | ⟨q, hq, rfl, hlt⟩
      · exact absurd hs hd
      · obtain ⟨b, hb, hXb⟩ := hX q hq
        exact ⟨b + off, gpow_ptr hb off, hXb off hlt⟩
  | hint h =>
    simp only [Ev.plainAddrs] at hA
    simp only [readsVia] at hs
    cases h <;> simp only [hintIn] at hs <;> simp only [Core.Hint.heapAddrs] at hA <;>
      first | exact (List.not_mem_nil hA).elim | exact destIn_sound hX hs A hA
  | frameAddr p run =>
    simp only [readsVia, List.isEmpty_iff] at hs
    subst hs
    simp [Ev.plainAddrs, atomEqns] at hA
  | rangeCheck => simp [Ev.plainAddrs] at hA
  | touch => simp [Ev.plainAddrs] at hA
  | _ => simp [Ev.plainAddrs, atomEqns] at hA

end
end LeanVM.Guest.B1
