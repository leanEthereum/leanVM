/-
  LeanVM.Guest.B1.KeccakGkr.Prod

  The product polynomial in `keccak_layer`: its 47 coefficients read, packed and
  absorbed, and the projection onto the claim's instance weights; a template over a table of
  value numbers.
-/

module

public import LeanVM.Protocol.Keccak.Rmfe
public import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.B1.Common.Atoms
public import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.B1.KeccakGkr.Lib
import VCVio.EvalDist.ProbabilityNotation
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The product polynomial

Position `k < 47` (`PPos`): the coefficient read into `a` (`cursor[k]`); with a full queue first
the permutation of the waiting scalars (`kc`: its eight rate values, the first of the five
capacity values it reads and the first of its thirteen outputs), the first one after the five loads
of the state's cells `8..12` through the sponge's pointer (`ld`, `stLoadT`); the coefficient
packed (`fs_pack` from `fb`), the product `r = reader·a` by its reader (the value `muB + rd`) and the running
projection `acc = accPrev + r` (`prodPosT`). `prodPositions` computes them. `prodPos_facts` reads the facts off a
position; `spChain_sound` follows the sponge through the positions (its capacity values and its waiting cells, `SpOk`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- One position of the product's section: its value numbers, its reader's from the instance weights'. -/
structure PPos where
  a : ℕ
  ld : Option ℕ
  kc : Option (List ℕ × ℕ × ℕ)
  fb : ℕ
  rd : ℕ
  r : ℕ
  accPrev : Option ℕ
  acc : ℕ
  deriving Inhabited

/-- **The positions of the readers `rds`** from the value `a`, the cells `pend` waiting, the running sum at `acc`. A
full queue (eight cells) is permuted first, on the five capacity values from `cb`, which the first permutation loads,
into the thirteen values of its run. -/
def prodPositions : List ℕ → ℕ → List ℕ → Option ℕ → Option ℕ → List PPos
  | [], _, _, _, _ => []
  | rd :: rds, a, pend, cb, acc =>
    let full := pend.length == 8
    let ld := if full && cb.isNone then some (a + 1) else none
    let o := if ld.isSome then a + 6 else a + 1
    let fb := if full then o + 12 else a + 1
    let sum := if acc.isSome then fb + 9 else fb + 8
    ⟨a, ld, if full then some (pend, cb.getD (a + 1), o) else none, fb, rd, fb + 8, acc, sum⟩ ::
      prodPositions rds (sum + 1) ((if full then [] else pend) ++ [fb + 5, fb + 7])
        (if full then some (o + 8) else cb) (some sum)

/-- Position `k`, the sponge's pointer `fs`. -/
def prodPosT (fs cur : V) (muB k : ℕ) (p : PPos) : List Stmt :=
  [.atom (.load (.n p.a) cur k)] ⧺
    (match p.ld with
      | some b => stLoadT fs b
      | none => []) ⧺
    (match p.kc with
      | some (ins, cb, o) => [permA (ins.map .n ++ vRun cb 4) (vRun o 12)]
      | none => []) ⧺
    fsPackT (.n p.a) p.fb dsObserve ⧺ [.atom (.mul (.n p.r) (.n (muB + p.rd)) (.n p.a))] ⧺
    (match p.accPrev with
      | some q => [.atom (.add (.n p.acc) (.n q) (.n p.r))]
      | none => [])

/-- The positions of a table from position `k`. -/
def prodTFrom (fs cur : V) (muB : ℕ) : ℕ → List PPos → List Stmt
  | _, [] => []
  | k, p :: ps => prodPosT fs cur muB k p ++ prodTFrom fs cur muB (k + 1) ps

/-- The section: the positions of a table. -/
def prodT (fs cur : V) (muB : ℕ) (tab : List PPos) : List Stmt := prodTFrom fs cur muB 0 tab

/-! ## One position -/

theorem allAtoms_fsPackT (x : V) (b t : ℕ) : AllAtoms (fsPackT x b t) := by
  intro s hs
  simp only [fsPackT, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- The facts of position `k`. -/
theorem prodPos_facts {fs cur : V} {muB k : ℕ} {p : PPos}
    (H : ∀ a, Stmt.atom a ∈ prodPosT fs cur muB k p → a.Holds rd σ) :
    LoadHolds rd (σ cur) k (σ (.n p.a)) ∧
    (∀ b, p.ld = some b → StLoadOk rd σ fs b) ∧
    (∀ ins cb o, p.kc = some (ins, cb, o) →
      (Atom.keccak (ins.map .n ++ vRun cb 4) (vRun o 12) fsFlags).Holds rd σ) ∧
    FsPackOk σ (.n p.a) p.fb dsObserve ∧
    σ (.n p.r) = σ (.n (muB + p.rd)) * σ (.n p.a) ∧
    (∀ q, p.accPrev = some q → σ (.n p.acc) = σ (.n q) + σ (.n p.r)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact H (.load (.n p.a) cur k) (by simp [prodPosT])
  · exact fun b hb j hj ↦ H (.load (.n (b + j)) fs (8 + j))
      (by interval_cases j <;> simp [prodPosT, hb, stLoadT])
  · intro ins cb o hk
    exact H _ (by simp [prodPosT, hk, permA])
  · have := (holdsList_atoms (C := fun _ _ _ ↦ True) (allAtoms_fsPackT (.n p.a) p.fb dsObserve) True
      (fun _ ↦ False)).2 ⟨fun a ha ↦ H a (by simp [prodPosT, ha]), trivial⟩
    exact ((holds_fsPackT (C := fun _ _ _ ↦ True) _ _ _ _ _).1 this).1
  · exact H (.mul (.n p.r) (.n (muB + p.rd)) (.n p.a)) (by simp [prodPosT])
  · intro q hq
    exact H (.add (.n p.acc) (.n q) (.n p.r)) (by simp [prodPosT, hq])

theorem prodTFrom_cons_mem {fs cur : V} {muB k : ℕ} {p : PPos} {ps : List PPos}
    (H : ∀ a, Stmt.atom a ∈ prodTFrom fs cur muB k (p :: ps) → a.Holds rd σ) :
    (∀ a, Stmt.atom a ∈ prodPosT fs cur muB k p → a.Holds rd σ) ∧
      ∀ a, Stmt.atom a ∈ prodTFrom fs cur muB (k + 1) ps → a.Holds rd σ :=
  ⟨fun a ha ↦ H a (by rw [prodTFrom]; exact List.mem_append_left _ ha),
    fun a ha ↦ H a (by rw [prodTFrom]; exact List.mem_append_right _ ha)⟩

/-! ## The loads -/

/-- Position `k + j` reads its coefficient at `cur·g^(k + j)`. -/
theorem prodTFrom_loads {fs cur : V} {muB : ℕ} : ∀ (ps : List PPos) (k : ℕ),
    (∀ a, Stmt.atom a ∈ prodTFrom fs cur muB k ps → a.Holds rd σ) →
    ∀ j (hj : j < ps.length), LoadHolds rd (σ cur) (k + j) (σ (.n ps[j].a))
  | [], _, _, j, hj => absurd hj (by simp)
  | p :: ps, k, H, j, hj => by
    obtain ⟨H0, H1⟩ := prodTFrom_cons_mem H
    rcases j with _ | j
    · simpa using (prodPos_facts H0).1
    · have := prodTFrom_loads ps (k + 1) H1 j (by simpa using hj)
      rw [show k + 1 + j = k + (j + 1) by omega] at this
      simpa using this

/-- A position's loads of the state's cells through the pointer `fs`. -/
theorem prodTFrom_ld {fs cur : V} {muB : ℕ} : ∀ (ps : List PPos) (k : ℕ),
    (∀ a, Stmt.atom a ∈ prodTFrom fs cur muB k ps → a.Holds rd σ) →
    ∀ p ∈ ps, ∀ b, p.ld = some b → StLoadOk rd σ fs b
  | [], _, _, _, hp => absurd hp (by simp)
  | p :: ps, k, H, q, hq => by
    obtain ⟨H0, H1⟩ := prodTFrom_cons_mem H
    rcases List.mem_cons.1 hq with rfl | hq
    · exact (prodPos_facts H0).2.1
    · exact prodTFrom_ld ps (k + 1) H1 q hq

/-! ## The sponge -/

/-- The cell values of waiting scalars, in order. -/
def pendCellsV (pv : List (V × V)) : List V := pv.flatMap fun c ↦ [c.1, c.2]

/-- The cells a position's `fs_pack` writes. -/
def cellsOfPos (p : PPos) : V × V := (.n (p.fb + 5), .n (p.fb + 7))

/-- One position on the guest's sponge (its capacity values, its waiting cells): with a full
queue, the permutation of the waiting cells and the capacity first, its output run's cells `8..12`
the next capacity. -/
def spStep (st : List V × List (V × V)) (p : PPos) : Option (List V × List (V × V)) :=
  match p.kc with
  | some (ins, cb, o) =>
      if st.2.length = 4 ∧ ins.map V.n = pendCellsV st.2 ∧ vRun cb 4 = st.1 then
        some (vRun (o + 8) 4, [cellsOfPos p])
      else none
  | none => if st.2.length < 4 then some (st.1, st.2 ++ [cellsOfPos p]) else none

/-- The positions on the guest's sponge. -/
def spChain : List V × List (V × V) → List PPos → Option (List V × List (V × V))
  | st, [] => some st
  | st, p :: ps =>
      match spStep st p with
      | some st' => spChain st' ps
      | none => none

/-- The waiting scalars against their cells' values: the scalar's rate cells, once the first is a
`KECCAK` cell (as the permutation reading it requires). -/
def PendOk (σ : Val) : List (E × ℕ) → List (V × V) → Prop
  | [], [] => True
  | q :: qs, c :: cs =>
      ((σ c.1).limb 2 = 0 → (σ c.1, σ c.2) = Keccak.scalarCells q.1 q.2) ∧ PendOk σ qs cs
  | _, _ => False

/-- The sponge `s` against the guest's values: its capacity values hold `capOf s.state`, and its
waiting cells are `s.pend`'s. -/
def SpOk (σ : Val) (s : Fs) (st : List V × List (V × V)) : Prop :=
  CapV σ st.1 s.state ∧ PendOk σ s.pend st.2

theorem pendOk_length : ∀ {qs : List (E × ℕ)} {cs : List (V × V)}, PendOk σ qs cs →
    qs.length = cs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [pendOk_length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem pendOk_append : ∀ {qs : List (E × ℕ)} {cs : List (V × V)} {q : E × ℕ} {c : V × V},
    PendOk σ qs cs → ((σ c.1).limb 2 = 0 → (σ c.1, σ c.2) = Keccak.scalarCells q.1 q.2) →
    PendOk σ (qs ++ [q]) (cs ++ [c])
  | [], [], _, _, _, h => ⟨h, trivial⟩
  | _ :: _, _ :: _, _, _, h, hc => ⟨h.1, pendOk_append h.2 hc⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem pendOk_cells : ∀ {qs : List (E × ℕ)} {cs : List (V × V)}, PendOk σ qs cs →
    (∀ v ∈ pendCellsV cs, (σ v).limb 2 = 0) → (pendCellsV cs).map σ = pendCells qs
  | [], [], _, _ => rfl
  | q :: qs, c :: cs, h, hz => by
    have e := h.1 (hz _ (by simp [pendCellsV]))
    simp only [Prod.ext_iff] at e
    simp only [pendCellsV, pendCells, List.flatMap_cons, List.map_cons, List.cons_append,
      List.nil_append] at ⊢
    rw [e.1, e.2]
    congr 2
    exact pendOk_cells h.2 fun v hv ↦ hz v (by
      simp only [pendCellsV, List.flatMap_cons, List.mem_append]
      exact Or.inr hv)
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-- **A permutation of a full queue**: on the waiting cells and the capacity values, its output run
from `o` is a run of `s.perm`. -/
theorem spOk_perm_full {s : Fs} {st : List V × List (V × V)} (h : SpOk σ s st)
    (hl : st.2.length = 4) {o : ℕ}
    (hk : (Atom.keccak (pendCellsV st.2 ++ st.1) (vRun o 12) fsFlags).Holds rd σ) :
    RunOf σ (vRun o 12) s.perm := by
  have hlen := pendOk_length h.2
  have hpl : (pendCellsV st.2).length = 8 := by
    simp only [pendCellsV, List.length_flatMap, List.length_cons, List.length_nil]
    rw [show (st.2.map fun _ ↦ 2) = List.replicate st.2.length 2 by simp, List.sum_replicate, hl]
    rfl
  have hcl := permV_cells (by simp [hpl, h.1.length]) hk
  exact permV (by rw [pendOk_cells h.2 fun v hv ↦ hcl v (List.mem_append_left _ hv),
    rateOf_full (by omega)]) h.1 hk

/-- **A permutation of a queue**, the missing cells the padding run's zero `z`: its output run from
`o` is a run of `s.perm`. -/
theorem spOk_perm {s : Fs} {st : List V × List (V × V)} (h : SpOk σ s st) (hl : st.2.length ≤ 4)
    {o z : ℕ} (hz : σ (.n z) = 0)
    (hk : (Atom.keccak (rateIns st.2.length (pendCellsV st.2) z ++ st.1) (vRun o 12) fsFlags).Holds rd σ) :
    RunOf σ (vRun o 12) s.perm := by
  have hlen := pendOk_length h.2
  have hpl : (pendCellsV st.2).length = 2 * st.2.length := by
    simp [pendCellsV, List.length_flatMap, Nat.mul_comm]
  have ht : (pendCellsV st.2).take (2 * st.2.length) = pendCellsV st.2 :=
    List.take_of_length_le hpl.le
  have hcl := permV_cells (by rw [List.length_append, length_rateIns hl hpl.ge, h.1.length]) hk
  refine permV ?_ h.1 hk
  rw [← hlen]
  refine rateIns_words (by omega) hz ?_
  rw [hlen, ht]
  exact pendOk_cells h.2 fun v hv ↦ hcl v (List.mem_append_left _ (List.mem_append_left _ (by rwa [ht])))

/-- One position on the sponge. -/
theorem spStep_sound {st st' : List V × List (V × V)} {p : PPos} (hs : spStep st p = some st')
    {s : Fs} (h : SpOk σ s st)
    (hk : ∀ ins cb o, p.kc = some (ins, cb, o) →
      (Atom.keccak (ins.map .n ++ vRun cb 4) (vRun o 12) fsFlags).Holds rd σ)
    (hp : FsPackOk σ (.n p.a) p.fb dsObserve) :
    SpOk σ (s.absorb (σ (.n p.a)) dsObserve) st' := by
  have hcells : (σ (cellsOfPos p).1).limb 2 = 0 → (σ (cellsOfPos p).1, σ (cellsOfPos p).2) =
      Keccak.scalarCells (σ (.n p.a)) dsObserve := fsPackT_cells hp
  have hlen := pendOk_length h.2
  unfold spStep at hs
  split at hs
  · rename_i ins cb o hkc
    split at hs
    · rename_i hc
      cases hs
      obtain ⟨hl4, hin, hcb⟩ := hc
      have hk' := hk ins cb o hkc
      rw [hin, hcb] at hk'
      have hrun := spOk_perm_full h hl4 hk'
      have hfull : s.pend.length = rateScalars := by rw [hlen, hl4]; rfl
      simp only [Fs.absorb, hfull, ↓reduceIte]
      exact ⟨(runOf_vRun hrun).2.2, hcells, trivial⟩
    · cases hs
  · split at hs
    · rename_i hl
      cases hs
      have hne : s.pend.length ≠ rateScalars := by rw [hlen]; unfold rateScalars; omega
      simp only [Fs.absorb, hne, ↓reduceIte]
      exact ⟨h.1, pendOk_append h.2 hcells⟩
    · cases hs

/-- **The positions on the sponge**: from the guest's values of `s`, the positions absorb their
coefficients, to the values `spChain` computes. -/
theorem spChain_sound {fs cur : V} {muB : ℕ} : ∀ (ps : List PPos) (k : ℕ)
    (st stF : List V × List (V × V)) (s : Fs), spChain st ps = some stF → SpOk σ s st →
    (∀ a, Stmt.atom a ∈ prodTFrom fs cur muB k ps → a.Holds rd σ) →
    SpOk σ (s.absorbAll (ps.map fun p ↦ σ (.n p.a)) dsObserve) stF
  | [], _, st, stF, s, hc, h, _ => by
    simp only [spChain, Option.some.injEq] at hc
    subst hc; exact h
  | p :: ps, k, st, stF, s, hc, h, H => by
    obtain ⟨H0, H1⟩ := prodTFrom_cons_mem H
    obtain ⟨-, -, hk, hp, -⟩ := prodPos_facts H0
    simp only [spChain] at hc
    split at hc
    · rename_i st' hs
      exact spChain_sound ps (k + 1) st' stF _ hc (spStep_sound hs h hk hp) H1
    · cases hc

/-! ## The projection -/

/-- The value number of a running sum, `0` before the first. -/
def ov (σ : Val) : Option ℕ → E
  | none => 0
  | some q => σ (.n q)

/-- The projection's reader of bit `b`: the indices of the masks with bit `b`. -/
def projIdx (b : ℕ) : List ℕ := (List.range 16).filter fun i ↦ (projectLit.getD i 0).testBit b

/-- The running sum's checks from position `k`: each reader is `R`'s, the first sum is the first product. -/
def accOk (R : ℕ → ℕ) : Option ℕ → ℕ → List PPos → Bool
  | _, _, [] => true
  | prev, k, p :: ps => p.accPrev == prev && p.rd == R k && (prev.isSome || p.acc == p.r) &&
      accOk R (some p.acc) (k + 1) ps

/-- The last running sum. -/
def accLast : Option ℕ → List PPos → Option ℕ
  | prev, [] => prev
  | _, p :: ps => accLast (some p.acc) ps

/-- **The running sum**: the readers times the coefficients. -/
theorem accOk_sound {fs cur : V} {muB : ℕ} {R : ℕ → ℕ} : ∀ (ps : List PPos) (prev : Option ℕ)
    (k : ℕ), accOk R prev k ps = true →
    (∀ a, Stmt.atom a ∈ prodTFrom fs cur muB k ps → a.Holds rd σ) →
    ov σ (accLast prev ps) = ov σ prev + ((List.range ps.length).map fun j ↦
      σ (.n (muB + R (k + j))) * σ (.n (ps.getD j default).a)).sum
  | [], prev, _, _, _ => by simp [accLast]
  | p :: ps, prev, k, hok, H => by
    obtain ⟨H0, H1⟩ := prodTFrom_cons_mem H
    obtain ⟨-, -, -, -, hr, hacc⟩ := prodPos_facts H0
    simp only [accOk, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
      Option.isSome_iff_ne_none] at hok
    obtain ⟨⟨⟨hprev, hrd⟩, hfirst⟩, hrest⟩ := hok
    have ih := accOk_sound ps (some p.acc) (k + 1) hrest H1
    have hv : σ (.n p.acc) = ov σ prev + σ (.n (muB + R k)) * σ (.n p.a) := by
      rw [← hrd, ← hr]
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
