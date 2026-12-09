/-
  LeanVM.Guest.B1.KeccakGkr.Prod

  The product polynomial in `keccak_layer`: its 47 coefficients read, packed and
  absorbed, and the projection onto the claim's instance weights; a template over a table of
  value numbers.
-/

module

public import LeanVM.Protocol.Keccak.Rmfe
public import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Common.Atoms
public import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.B1.KeccakGkr.Lib
import VCVio.EvalDist.ProbabilityNotation
import Mathlib.Data.List.GetD

/-!
# The product polynomial

Position `k < 47` (`PPos`): the coefficient read into `a` (`cursor[k]`); with a full queue first
the permutation of the waiting scalars (`kc`: its nine message values, the token it continues and
its first output), the first one after the padding run (`pad`, `padRunT`); the coefficient packed
(`fs_pack` from `fb`), the reader `Σ_{i ∈ idx} μ_i` (a chain of additions from `rb`, `readerT`), the
product `r = reader·a` and the running projection `acc = accPrev + r` (`prodPosT`).
`prodPos_facts` reads the facts off a position; `spChain_sound` follows the sponge through the
positions (its token and its waiting cells, `SpOk`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- One position of the product's section: its value numbers. -/
structure PPos where
  a : ℕ
  pad : Option ℕ
  kc : Option (List ℕ × ℕ × ℕ)
  fb : ℕ
  idx : List ℕ
  rb : ℕ
  r : ℕ
  accPrev : Option ℕ
  acc : ℕ
  deriving Inhabited

/-- The additions after the first: `nv = prev + μ_j`. -/
def readerChainT (muB : ℕ) : List ℕ → ℕ → ℕ → List Stmt
  | [], _, _ => []
  | j :: rest, prev, nv => .atom (.add (.n nv) (.n prev) (.n (muB + j))) :: readerChainT muB rest nv (nv + 1)

/-- The reader's additions from `rb`. -/
def readerT (muB : ℕ) : List ℕ → ℕ → List Stmt
  | i0 :: i1 :: rest, rb => .atom (.add (.n rb) (.n (muB + i0)) (.n (muB + i1))) ::
      readerChainT muB rest rb (rb + 1)
  | _, _ => []

/-- The reader's value. -/
def readerOut (muB : ℕ) (idx : List ℕ) (rb : ℕ) : ℕ :=
  match idx with
  | [i] => muB + i
  | _ => rb + idx.length - 2

/-- Position `k`. -/
def prodPosT (cur : V) (muB k : ℕ) (p : PPos) : List Stmt :=
  [.atom (.load (.n p.a) cur k)] ⧺
    (match p.pad with
      | some b => padRunT b
      | none => []) ⧺
    (match p.kc with
      | some (ins, t, o) => [permA (ins.map .n) (.n t) [.n o, .n (o + 1), .n (o + 2)]]
      | none => []) ⧺
    fsPackT (.n p.a) p.fb dsObserve ⧺ readerT muB p.idx p.rb ⧺
    [.atom (.mul (.n p.r) (.n (readerOut muB p.idx p.rb)) (.n p.a))] ⧺
    (match p.accPrev with
      | some q => [.atom (.add (.n p.acc) (.n q) (.n p.r))]
      | none => [])

/-- The positions of a table from position `k`. -/
def prodTFrom (cur : V) (muB : ℕ) : ℕ → List PPos → List Stmt
  | _, [] => []
  | k, p :: ps => prodPosT cur muB k p ++ prodTFrom cur muB (k + 1) ps

/-- The section: the positions of a table. -/
def prodT (cur : V) (muB : ℕ) (tab : List PPos) : List Stmt := prodTFrom cur muB 0 tab

/-! ## The reader -/

/-- The reader's chain of additions, from `prev`: the last value is `prev` plus the indices'
weights. -/
theorem readerChain_val {muB : ℕ} : ∀ (rest : List ℕ) (prev nv : ℕ),
    (∀ a, Stmt.atom a ∈ readerChainT muB rest prev nv → a.Holds rd σ) → rest ≠ [] →
    σ (.n (nv + rest.length - 1)) = σ (.n prev) + (rest.map fun j ↦ σ (.n (muB + j))).sum
  | [], _, _, _, h => absurd rfl h
  | [j], prev, nv, H, _ => by
    have h0 := H (.add (.n nv) (.n prev) (.n (muB + j))) (by simp [readerChainT])
    simp only [Atom.Holds] at h0
    simpa using h0
  | j :: j' :: rest, prev, nv, H, _ => by
    have h0 := H (.add (.n nv) (.n prev) (.n (muB + j))) (by simp [readerChainT])
    simp only [Atom.Holds] at h0
    have ih := readerChain_val (j' :: rest) nv (nv + 1)
      (fun a ha ↦ H a (by rw [readerChainT]; exact List.mem_cons_of_mem _ ha)) (by simp)
    simp only [List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [show nv + (rest.length + 1 + 1) - 1 = nv + 1 + (rest.length + 1) - 1 by omega, ih, h0]
    ring

/-- **The reader's value**: the sum of the weights of its indices. -/
theorem reader_val {muB rb : ℕ} {idx : List ℕ}
    (H : ∀ a, Stmt.atom a ∈ readerT muB idx rb → a.Holds rd σ) (hne : idx ≠ []) :
    σ (.n (readerOut muB idx rb)) = (idx.map fun i ↦ σ (.n (muB + i))).sum := by
  match idx, hne with
  | [i], _ => simp [readerOut]
  | i0 :: i1 :: rest, _ =>
    have h0 := H (.add (.n rb) (.n (muB + i0)) (.n (muB + i1))) (by simp [readerT])
    simp only [Atom.Holds] at h0
    have hro : readerOut muB (i0 :: i1 :: rest) rb = rb + rest.length := by
      simp only [readerOut, List.length_cons]; omega
    rw [hro]
    rcases rest with _ | ⟨j, rest⟩
    · simp [h0]
    · have := readerChain_val (muB := muB) (j :: rest) rb (rb + 1)
        (fun a ha ↦ H a (by rw [readerT]; exact List.mem_cons_of_mem _ ha)) (by simp)
      simp only [List.length_cons, List.map_cons, List.sum_cons] at this ⊢
      rw [show rb + (rest.length + 1) = rb + 1 + (rest.length + 1) - 1 by omega, this, h0]
      ring

/-! ## One position -/

theorem allAtoms_fsPackT (x : V) (b t : ℕ) : AllAtoms (fsPackT x b t) := by
  intro s hs
  simp only [fsPackT, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> exact ⟨_, rfl⟩

/-- The facts of position `k`. -/
theorem prodPos_facts {cur : V} {muB k : ℕ} {p : PPos}
    (H : ∀ a, Stmt.atom a ∈ prodPosT cur muB k p → a.Holds rd σ) :
    LoadHolds rd (σ cur) k (σ (.n p.a)) ∧
    (∀ ins t o, p.kc = some (ins, t, o) →
      (Atom.keccak (ins.map .n) (.n t) [.n o, .n (o + 1), .n (o + 2)] 0 fsFlags).Holds rd σ) ∧
    FsPackOk σ (.n p.a) p.fb dsObserve ∧
    (∀ a, Stmt.atom a ∈ readerT muB p.idx p.rb → a.Holds rd σ) ∧
    σ (.n p.r) = σ (.n (readerOut muB p.idx p.rb)) * σ (.n p.a) ∧
    (∀ q, p.accPrev = some q → σ (.n p.acc) = σ (.n q) + σ (.n p.r)) := by
  have hm : ∀ a, (Stmt.atom a ∈ fsPackT (.n p.a) p.fb dsObserve ∨
      Stmt.atom a ∈ readerT muB p.idx p.rb) → Stmt.atom a ∈ prodPosT cur muB k p := by
    intro a ha
    simp only [prodPosT, List.mem_append]
    rcases ha with ha | ha
    · exact Or.inl (Or.inl (Or.inl (Or.inr ha)))
    · exact Or.inl (Or.inl (Or.inr ha))
  refine ⟨?_, ?_, ?_, fun a ha ↦ H a (hm a (Or.inr ha)), ?_, ?_⟩
  · exact H (.load (.n p.a) cur k) (by simp [prodPosT])
  · intro ins t o hk
    exact H _ (by simp [prodPosT, hk, permA])
  · have := (holdsList_atoms (C := fun _ _ _ ↦ True) (allAtoms_fsPackT (.n p.a) p.fb dsObserve) True
      (fun _ ↦ False)).2 ⟨fun a ha ↦ H a (hm a (Or.inl ha)), trivial⟩
    exact ((holds_fsPackT (C := fun _ _ _ ↦ True) _ _ _ _ _).1 this).1
  · exact H (.mul (.n p.r) (.n (readerOut muB p.idx p.rb)) (.n p.a)) (by simp [prodPosT])
  · intro q hq
    exact H (.add (.n p.acc) (.n q) (.n p.r)) (by simp [prodPosT, hq])

theorem prodTFrom_cons_mem {cur : V} {muB k : ℕ} {p : PPos} {ps : List PPos}
    (H : ∀ a, Stmt.atom a ∈ prodTFrom cur muB k (p :: ps) → a.Holds rd σ) :
    (∀ a, Stmt.atom a ∈ prodPosT cur muB k p → a.Holds rd σ) ∧
      ∀ a, Stmt.atom a ∈ prodTFrom cur muB (k + 1) ps → a.Holds rd σ :=
  ⟨fun a ha ↦ H a (by rw [prodTFrom]; exact List.mem_append_left _ ha),
    fun a ha ↦ H a (by rw [prodTFrom]; exact List.mem_append_right _ ha)⟩

/-! ## The loads -/

/-- Position `k + j` reads its coefficient at `cur·g^(k + j)`. -/
theorem prodTFrom_loads {cur : V} {muB : ℕ} : ∀ (ps : List PPos) (k : ℕ),
    (∀ a, Stmt.atom a ∈ prodTFrom cur muB k ps → a.Holds rd σ) →
    ∀ j (hj : j < ps.length), LoadHolds rd (σ cur) (k + j) (σ (.n ps[j].a))
  | [], _, _, j, hj => absurd hj (by simp)
  | p :: ps, k, H, j, hj => by
    obtain ⟨H0, H1⟩ := prodTFrom_cons_mem H
    rcases j with _ | j
    · simpa using (prodPos_facts H0).1
    · have := prodTFrom_loads ps (k + 1) H1 j (by simpa using hj)
      rw [show k + 1 + j = k + (j + 1) by omega] at this
      simpa using this

/-! ## The sponge -/

/-- The cell values of waiting scalars, in order. -/
def pendCellsV (pv : List (V × V)) : List V := pv.flatMap fun c ↦ [c.1, c.2]

/-- The cells a position's `fs_pack` writes. -/
def cellsOfPos (p : PPos) : V × V := (.n p.fb, .n (p.fb + 1))

/-- One position on the guest's sponge (its token, its waiting cells), the zero cell `z`: with a
full queue, the permutation of the waiting cells continuing the token first. -/
def spStep (z : ℕ) (st : V × List (V × V)) (p : PPos) : Option (V × List (V × V)) :=
  match p.kc with
  | some (ins, t, o) =>
      if st.2.length = 4 ∧ ins.map V.n = pendCellsV st.2 ++ [.n z] ∧ V.n t = st.1 then
        some (.n (o + 2), [cellsOfPos p])
      else none
  | none => if st.2.length < 4 then some (st.1, st.2 ++ [cellsOfPos p]) else none

/-- The positions on the guest's sponge. -/
def spChain (z : ℕ) : V × List (V × V) → List PPos → Option (V × List (V × V))
  | st, [] => some st
  | st, p :: ps =>
      match spStep z st p with
      | some st' => spChain z st' ps
      | none => none

/-- The waiting scalars against their cells' values: the scalar's rate cells. -/
def PendOk (σ : Val) : List (E × ℕ) → List (V × V) → Prop
  | [], [] => True
  | q :: qs, c :: cs =>
      (σ c.1, σ c.2) = Keccak.scalarCells q.1 q.2 ∧ PendOk σ qs cs
  | _, _ => False

/-- The sponge `s` against the guest's cells: its token names `s.state`, and its waiting cells
are `s.pend`'s. -/
def SpOk (rd : Reader) (σ : Val) (s : Fs) (st : V × List (V × V)) : Prop :=
  rd.TokenOf (σ st.1) s.state ∧ PendOk σ s.pend st.2

theorem pendOk_length : ∀ {qs : List (E × ℕ)} {cs : List (V × V)}, PendOk σ qs cs →
    qs.length = cs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [pendOk_length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem pendOk_append : ∀ {qs : List (E × ℕ)} {cs : List (V × V)} {q : E × ℕ} {c : V × V},
    PendOk σ qs cs → (σ c.1, σ c.2) = Keccak.scalarCells q.1 q.2 →
    PendOk σ (qs ++ [q]) (cs ++ [c])
  | [], [], _, _, _, h => ⟨h, trivial⟩
  | _ :: _, _ :: _, _, _, h, hc => ⟨h.1, pendOk_append h.2 hc⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem pendOk_cells : ∀ {qs : List (E × ℕ)} {cs : List (V × V)}, PendOk σ qs cs →
    (pendCellsV cs).map σ = pendCells qs
  | [], [], _ => rfl
  | q :: qs, c :: cs, h => by
    have e := h.1
    simp only [Prod.ext_iff] at e
    simp only [pendCellsV, pendCells, List.flatMap_cons, List.map_cons, List.cons_append,
      List.nil_append] at ⊢
    rw [e.1, e.2]
    congr 2
    exact pendOk_cells h.2
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- **A permutation of the guest's cells**: on the waiting cells (zeros past them) continuing the
token, its words are the sponge's next permutation's challenge and second cell, and a token
naming it. -/
theorem spOk_perm (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {s : Fs}
    {st : V × List (V × V)} (h : SpOk rd σ s st) {ins : List V} {c d t' : E}
    (hk : PermR rd (σ st.1) (ins.map σ) c d t') {zs : List V}
    (hin : ins = pendCellsV st.2 ++ zs)
    (hz : zs.map σ = List.replicate (9 - 2 * st.2.length) 0) (hl : st.2.length ≤ 4) :
    c = challengeOf s.perm ∧ d = powCell s.perm ∧ rd.TokenOf t' s.perm := by
  have hlen := pendOk_length h.2
  have hm : ins.map σ = permMsgs s.pend := by
    rw [permMsgs_eq _ (by omega), hin, List.map_append, pendOk_cells h.2, hz, hlen]
  rw [hm] at hk
  exact hk.sound hf hrows (by omega) h.1

/-- One position on the sponge. -/
theorem spStep_sound (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {z : ℕ}
    (hz : σ (.n z) = 0) {st st' : V × List (V × V)} {p : PPos} (hs : spStep z st p = some st')
    {s : Fs} (h : SpOk rd σ s st)
    (hk : ∀ ins t o, p.kc = some (ins, t, o) →
      (Atom.keccak (ins.map .n) (.n t) [.n o, .n (o + 1), .n (o + 2)] 0 fsFlags).Holds rd σ)
    (hp : FsPackOk σ (.n p.a) p.fb dsObserve) :
    SpOk rd σ (s.absorb (σ (.n p.a)) dsObserve) st' := by
  have hcells : (σ (cellsOfPos p).1, σ (cellsOfPos p).2) =
      Keccak.scalarCells (σ (.n p.a)) dsObserve := fsPackT_cells hp
  have hlen := pendOk_length h.2
  unfold spStep at hs
  split at hs
  · rename_i ins t o hkc
    split at hs
    · rename_i hc
      cases hs
      obtain ⟨hl4, hin, ht⟩ := hc
      have hk' := hk ins t o hkc
      rw [ht] at hk'
      obtain ⟨-, -, htok⟩ := spOk_perm hf hrows h hk'.2.2 (zs := [.n z]) hin
        (by rw [hl4]; simp [hz]) (by omega)
      have hfull : s.pend.length = rateScalars := by rw [hlen, hl4]; rfl
      simp only [Fs.absorb, hfull, ↓reduceIte]
      exact ⟨htok, hcells, trivial⟩
    · cases hs
  · split at hs
    · rename_i hl
      cases hs
      have hne : s.pend.length ≠ rateScalars := by rw [hlen]; unfold rateScalars; omega
      simp only [Fs.absorb, hne, ↓reduceIte]
      exact ⟨h.1, pendOk_append h.2 hcells⟩
    · cases hs

/-- **The positions on the sponge**: from the guest's cells of `s`, the positions absorb their
coefficients, to the cells `spChain` computes. -/
theorem spChain_sound (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {z : ℕ}
    (hz : σ (.n z) = 0) {cur : V} {muB : ℕ} : ∀ (ps : List PPos) (k : ℕ)
    (st stF : V × List (V × V)) (s : Fs), spChain z st ps = some stF → SpOk rd σ s st →
    (∀ a, Stmt.atom a ∈ prodTFrom cur muB k ps → a.Holds rd σ) →
    SpOk rd σ (s.absorbAll (ps.map fun p ↦ σ (.n p.a)) dsObserve) stF
  | [], _, st, stF, s, hc, h, _ => by
    simp only [spChain, Option.some.injEq] at hc
    subst hc; exact h
  | p :: ps, k, st, stF, s, hc, h, H => by
    obtain ⟨H0, H1⟩ := prodTFrom_cons_mem H
    obtain ⟨-, hk, hp, -⟩ := prodPos_facts H0
    simp only [spChain] at hc
    split at hc
    · rename_i st' hs
      exact spChain_sound hf hrows hz ps (k + 1) st' stF _ hc
        (spStep_sound hf hrows hz hs h hk hp) H1
    · cases hc

/-! ## The projection -/

/-- The value number of a running sum, `0` before the first. -/
def ov (σ : Val) : Option ℕ → E
  | none => 0
  | some q => σ (.n q)

/-- The projection's reader of bit `b`: the indices of the masks with bit `b`. -/
def projIdx (b : ℕ) : List ℕ := (List.range 16).filter fun i ↦ (projectLit.getD i 0).testBit b

/-- The running sum's checks from position `k`: each reader is `R`'s (the indices of its
values above `muB`), the first sum is the first product. -/
def accOk (R : ℕ → List ℕ) : Option ℕ → ℕ → List PPos → Bool
  | _, _, [] => true
  | prev, k, p :: ps => p.accPrev == prev && p.idx == R k && p.idx != [] &&
      (prev.isSome || p.acc == p.r) && accOk R (some p.acc) (k + 1) ps

/-- The last running sum. -/
def accLast : Option ℕ → List PPos → Option ℕ
  | prev, [] => prev
  | _, p :: ps => accLast (some p.acc) ps

/-- **The running sum**: the readers times the coefficients. -/
theorem accOk_sound {cur : V} {muB : ℕ} {R : ℕ → List ℕ} : ∀ (ps : List PPos) (prev : Option ℕ)
    (k : ℕ), accOk R prev k ps = true →
    (∀ a, Stmt.atom a ∈ prodTFrom cur muB k ps → a.Holds rd σ) →
    ov σ (accLast prev ps) = ov σ prev + ((List.range ps.length).map fun j ↦
      ((R (k + j)).map fun i ↦ σ (.n (muB + i))).sum * σ (.n (ps.getD j default).a)).sum
  | [], prev, _, _, _ => by simp [accLast]
  | p :: ps, prev, k, hok, H => by
    obtain ⟨H0, H1⟩ := prodTFrom_cons_mem H
    obtain ⟨-, -, -, hrd, hr, hacc⟩ := prodPos_facts H0
    simp only [accOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_true,
      Option.isSome_iff_ne_none] at hok
    obtain ⟨⟨⟨⟨hprev, hidx⟩, hne⟩, hfirst⟩, hrest⟩ := hok
    have ih := accOk_sound ps (some p.acc) (k + 1) hrest H1
    have hv : σ (.n p.acc) = ov σ prev +
        ((R k).map fun i ↦ σ (.n (muB + i))).sum * σ (.n p.a) := by
      rw [← hidx, ← reader_val hrd hne, ← hr]
      rcases prev with _ | q
      · have : p.acc = p.r := by simpa using hfirst
        simp [ov, this]
      · simp [ov, hacc q hprev]
    simp only [accLast, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.sum_cons]
    rw [ih]
    simp only [ov] at hv ⊢
    rw [hv]
    simp only [Nat.add_zero, List.getD_cons_zero, Function.comp_def, Nat.succ_eq_add_one,
      List.getD_cons_succ, show ∀ x, k + 1 + x = k + (x + 1) from fun x ↦ by omega]
    ring

/-- A sum over a filtered range. -/
theorem sum_filter_range (P : ℕ → Bool) (f : ℕ → E) : ∀ n,
    (((List.range n).filter P).map f).sum = ∑ i ∈ Finset.range n, if P i then f i else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append,
      sum_filter_range P f n, Finset.sum_range_succ]
    cases h : P n <;> simp [h]

end
end LeanVM.Guest.B1.VerifySub
