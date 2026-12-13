/-
  Guest.Functions.Place.SqAt

  `open_stacked`'s squeeze loop placed (`RelAtIn`): one iteration, its decode call before
  its tail's, and the loop from its first iteration `g^e`, its decoders' frame runs its data.
-/

module

public import Guest.Functions.Bits.QueryWindowsAt
public import Guest.Functions.Whir.SqLoop
import Guest.ValRef
import Guest.Data.ValNames.level_positions__L_loop0
import Guest.StmtsAppend
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring

/-!
# The squeeze loop, placed

A squeeze loop helper's body (`sqLoopBody lv name`) is straight-line: before its `ret []`
(`sqLoopPre`) it allocates nothing, names its squeeze's output run by one `frameAddr` (`sqLoopPre_addrs`),
calls `decode_query_windows__L{depth}_L{capDepth}` (`sqDecName`, at `sqDecArgs`) and its tail
(`sqLoopPre_calls`), and loads through the row `sqz·x` at offsets `0` and `1` and through the row's pointer
at `8 .. 12` (`sqLoopPre_loads`). A loop entered at `fp` has its `m + 1` frames at `fp + t·fs L`, then its
iterations' decoders in order, decoder `t` at `sqDecAt`; from iteration `t` on it takes
`(m - t + 1)·fs L + (m - t)·fs D` words (`sqTot`).

`SqIterC lv`: one iteration's honest values on a memory holding at its row the pointer `t` to the sponge `S`
and the pointer `t'` to a run of the squeeze's state `sqState S` (the loop's body at them with every call
unconstrained, the decoder at the squeeze's challenge), what `Whir/CSqLoop` proves; `SqAtE.lean` places the
loop entered at `g^e` with the bound `g^n`, `e < n`, from `decode_query_windows`' placed completeness
(`QwDecodeAtDE`), on every memory holding in the rows of `sqz` the pointers to the squeezes' runs, the window
table at `tabs` and, in the records at `queries`, what each decoder stores: the positions and, `qWins` past
them, the pointers into its `wins` run (`qwPtrAt`).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open Common.Parameters
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Whir
open Common.Transcript
open Common

@[expose] public section

/-! ## The body's statements -/

/-- The decoder a level's squeeze loop calls. -/
def sqDecName (lv : OsLv) : FnId :=
  dqwName lv.depth lv.capDepth

/-- The decoder call's arguments: the squeezed word, the iteration's records, the window table. -/
def sqDecArgs (lv : OsLv) : List V :=
  [.n (valf% «level_positions» «_loop0» "nxt[0]"), .n (sqLoopE lv),
    .n (valf% «level_positions» «_loop0» "tabs")]

/-- The tail call's arguments. -/
def sqTailArgs (lv : OsLv) : List V :=
  .n (sqLoopE lv + 1 + 4) :: (List.range (5 - 1)).map fun i ↦ .n (i + 1)

/-- The squeeze loop's body before its final `ret []`. -/
def sqLoopPre (lv : OsLv) (name : FnId) : List Stmt :=
  (sqLoopA lv ++ osLoopTailA (sqLoopE lv + 1)) ⧺
    [.callIf (.n (sqLoopE lv + 1 + 2)) name (sqTailArgs lv)]

theorem sqLoopBody_pre (lv : OsLv) (name : FnId) :
    sqLoopBody lv name = sqLoopPre lv name ⧺ [.ret []] := by
  rw [sqLoopBody_split, sqLoopPre, sqTailArgs]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem os_powSteps_straight (x : ℕ) : ∀ ds acc k,
    (osPowSteps x ds acc k).1.all Main.Stmt.straight = true := by
  intro ds
  induction ds with
  | nil => intro _ _; rfl
  | cons d ds ih =>
    intro acc k
    cases d <;> simp [osPowSteps, ih, Main.Stmt.straight]

theorem sqLoopPre_flat (lv : OsLv) (name : FnId) : (sqLoopPre lv name).all Stmt.flat = true := by
  rw [sqLoopPre, List.all_append, sqLoopA_flat lv]
  rfl

theorem sqLoopPre_straight (lv : OsLv) (name : FnId) :
    (sqLoopPre lv name).all Main.Stmt.straight = true := by
  rw [sqLoopPre, List.all_append]
  simp [sqLoopA, stLoadT, padRunT, osPerm, permA, addrT, osLoopTailA, os_powSteps_straight, Main.Stmt.straight]

theorem osPowSteps_mem_mul (x : ℕ) : ∀ (ds : List Bool) (acc k : ℕ), ∀ s ∈ (osPowSteps x ds acc k).1,
    ∃ d a b, s = osMul d a b
  | [], _, _, s, hs => by simp [osPowSteps] at hs
  | true :: ds, acc, k, s, hs => by
    simp only [osPowSteps, ↓reduceIte, List.mem_cons] at hs
    rcases hs with rfl | rfl | hs
    · exact ⟨_, _, _, rfl⟩
    · exact ⟨_, _, _, rfl⟩
    · exact osPowSteps_mem_mul x ds _ _ s hs
  | false :: ds, acc, k, s, hs => by
    simp only [osPowSteps, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact ⟨_, _, _, rfl⟩
    · exact osPowSteps_mem_mul x ds _ _ s hs

theorem fm_pow_nil {α : Type} (F : Stmt → Option α) (hm : ∀ d a b, F (osMul d a b) = none)
    (x : ℕ) (ds : List Bool) (acc k : ℕ) : (osPowSteps x ds acc k).1.filterMap F = [] :=
  List.filterMap_eq_nil_iff.mpr fun s hs => by
    obtain ⟨d, a, b, rfl⟩ := osPowSteps_mem_mul x ds acc k s hs; exact hm d a b

theorem sqLoopPre_allocs (lv : OsLv) (name : FnId) :
    (sqLoopPre lv name).filterMap Main.Stmt.allocSz = [] := by
  simp only [sqLoopPre, sqLoopA, List.filterMap_append,
    fm_pow_nil Main.Stmt.allocSz (fun _ _ _ => rfl),
    List.append_nil]
  rfl

theorem sqLoopPre_addrs (lv : OsLv) (name : FnId) :
    (sqLoopPre lv name).filterMap Main.Stmt.addrS = [(.n 30, .n 17)] := by
  simp only [sqLoopPre, sqLoopA, List.filterMap_append,
    fm_pow_nil Main.Stmt.addrS (fun _ _ _ => rfl),
    List.append_nil]
  rfl

/-- The calls of the squeeze loop's body: the decoder, then the tail. -/
def sqCallsS (lv : OsLv) (name : FnId) : List (Option V × FnId × List V × List V) :=
  [(none, sqDecName lv, sqDecArgs lv, []),
    (some (.n (sqLoopE lv + 1 + 2)), name, sqTailArgs lv, [])]

theorem sqLoopPre_calls (lv : OsLv) (name : FnId) :
    (sqLoopPre lv name).filterMap Main.Stmt.callS = sqCallsS lv name := by
  simp only [sqLoopPre, sqLoopA, List.filterMap_append,
    fm_pow_nil Main.Stmt.callS (fun _ _ _ => rfl),
    List.append_nil]
  rfl

/-- The squeeze's state cells through the row's pointer (`stLoadT`, at `8 .. 12`). -/
def sqStLoads : List (V × ℕ) := (List.range 5).map fun j => ((.n 6 : V), 8 + j)

theorem sqLoopPre_loadsEq (lv : OsLv) (name : FnId) :
    (sqLoopPre lv name).filterMap Stmt.loadS =
      ((.n (valf% «level_positions» «_loop0» "row") : V), 0) :: sqStLoads ++
        [((.n (valf% «level_positions» «_loop0» "row") : V), 1)] := by
  simp only [sqLoopPre, sqLoopA, List.filterMap_append,
    fm_pow_nil Stmt.loadS (fun _ _ _ => rfl),
    List.append_nil]
  rfl

theorem sqLoopPre_loads (lv : OsLv) (name : FnId) :
    ∀ q ∈ (sqLoopPre lv name).filterMap Stmt.loadS,
      (q.1 = .n (valf% «level_positions» «_loop0» "row") ∧ q.2 < 2) ∨ (q.1 = .n 6 ∧ 8 ≤ q.2 ∧ q.2 < 13) := by
  intro q hq
  rw [sqLoopPre_loadsEq] at hq
  simp only [sqStLoads, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | ⟨j, hj, rfl⟩ | rfl
  · exact Or.inl ⟨rfl, by omega⟩
  · exact Or.inr ⟨rfl, by omega, by omega⟩
  · exact Or.inl ⟨rfl, by omega⟩

/-! ## One iteration -/

/-- **An iteration's words**: its parameters, its row `sqz·X`, its decoder's arguments (the challenge of the
squeeze's state `(⟨S, []⟩ : Fs).perm`), its guard, its tail's arguments, the pointer `t` it loads and the
pointer `t'` it stores. -/
def SqIterF (lv : OsLv) (X N sqz queries tabs t t' : E) (S : KeccakState) (σ : Val) : Prop :=
  (osParams 5).map σ = [X, N, sqz, queries, tabs] ∧ σ (.n 5) = sqz * X ∧
    (sqDecArgs lv).map σ = [challengeOf (⟨S, []⟩ : Fs).perm, queries * X ^ (128 / lv.depth), tabs] ∧
    σ (.n (sqLoopE lv + 1 + 2)) = X * gen + N ∧
    (sqTailArgs lv).map σ = [X * gen, N, sqz, queries, tabs] ∧ σ (.n 6) = t ∧ σ (.n 30) = t'

/-- **One iteration's honest values** at `x = X`, on a memory holding at its row `sqz·X` the pointer `t`
to the sponge `S` and after it the pointer `t'` to a run of the squeeze's state: the loop's body before its
tail call holds with every call unconstrained, at the words `SqIterF`. -/
def SqIterC (lv : OsLv) : Prop :=
  ∀ (rd : Reader) (X N sqz queries tabs t t' : E) (S : KeccakState),
    LoadHolds rd (sqz * X) 0 t → PtrAt rd t S → LoadHolds rd (sqz * X) 1 t' →
    StateAt rd t' (⟨S, []⟩ : Fs).perm →
    ∃ σ : Val, AllOk (fun _ _ _ ↦ True) rd σ (sqLoopA lv ++ osLoopTailA (sqLoopE lv + 1)) ∧
      SqIterF lv X N sqz queries tabs t t' S σ

/-! ## The loop -/

/-- The words of the squeeze loop of `m` iterations from iteration `t`: each iteration's frame
and decoder, then the skipped tail's (`fs (tailKey name)`). -/
def sqTot (fs : FnId → ℕ) (lv : OsLv) (name : FnId) (m t : ℕ) : ℕ :=
  (m - t) * fs name + fs (Memory.tailKey name) + (m - t) * fs (sqDecName lv)

/-- Iteration `t`'s decoder, the loop of `m` iterations entered at `fp`: after the loop's frames,
the earlier iterations' decoders. -/
def sqDecAt (fs : FnId → ℕ) (lv : OsLv) (name : FnId) (m fp t : ℕ) : ℕ :=
  fp + m * fs name + fs (Memory.tailKey name) + t * fs (sqDecName lv)

theorem sqDecAt_succ (fs : FnId → ℕ) (lv : OsLv) (name : FnId) (m fp t : ℕ) :
    sqDecAt fs lv name m fp (t + 1) = sqDecAt fs lv name m fp t + fs (sqDecName lv) := by
  unfold sqDecAt; ring

theorem sqDecAt_le (fs : FnId → ℕ) (lv : OsLv) (name : FnId) {m t : ℕ} (fp : ℕ) (ht : t < m) :
    sqDecAt fs lv name m fp t + fs (sqDecName lv) ≤ fp + sqTot fs lv name m 0 := by
  unfold sqDecAt sqTot
  have h1 := Nat.mul_le_mul_right (fs (sqDecName lv)) (show t + 1 ≤ m by omega)
  rw [Nat.succ_mul] at h1
  rw [Nat.sub_zero]
  omega

/-- The decoders' frame runs from iteration `t`, decoder `t'` decoding `w t'`. -/
def sqRuns (fs : FnId → ℕ) (cert : FnId → V → ℕ) (lv : OsLv) (name : FnId) (m fp : ℕ)
    (w : ℕ → E) (t : ℕ) : Layout :=
  ((List.range (m - t)).map fun i =>
    qwRunL cert (sqDecName lv) (sqDecAt fs lv name m fp (t + i)) lv.depth lv.capDepth (w (t + i))).flatten

theorem regionL_sqRuns {fs : FnId → ℕ} {cert : FnId → V → ℕ} {lv : OsLv} {name : FnId}
    {m fp : ℕ} {w : ℕ → E} {t i : ℕ} : RegionL (sqRuns fs cert lv name m fp w t) i ↔
      ∃ t', t ≤ t' ∧ t' < m ∧
        RegionL (qwRunL cert (sqDecName lv) (sqDecAt fs lv name m fp t') lv.depth lv.capDepth (w t')) i := by
  constructor
  · rintro ⟨q, hq, h1, h2⟩
    simp only [sqRuns, List.mem_flatten, List.mem_map, List.mem_range] at hq
    obtain ⟨_, ⟨s, hs, rfl⟩, hq⟩ := hq
    exact ⟨t + s, by omega, by omega, q, hq, h1, h2⟩
  · rintro ⟨t', h1, h2, q, hq, h3, h4⟩
    refine ⟨q, ?_, h3, h4⟩
    simp only [sqRuns, List.mem_flatten, List.mem_map, List.mem_range]
    exact ⟨_, ⟨t' - t, by omega, by rw [show t + (t' - t) = t' by omega]⟩, hq⟩

/-- Blocks in pairwise disjoint windows, each disjoint, are disjoint: the first parts, then the
second parts. -/
theorem os_disj_windows {m : ℕ} (A B : ℕ → Layout) (lo len : ℕ → ℕ)
    (hD : ∀ j < m, DisjL (A j ++ B j)) (hW : ∀ j < m, Within (A j ++ B j) (lo j) (len j))
    (hsep : ∀ i < m, ∀ j < m, i ≠ j → lo i + len i ≤ lo j ∨ lo j + len j ≤ lo i) :
    DisjL (((List.range m).map A).flatten ++ ((List.range m).map B).flatten) := by
  have hwin : ∀ i < m, ∀ j < m, i ≠ j → ∀ x ∈ A i ++ B i, ∀ y ∈ A j ++ B j,
      x.1 + x.2.length ≤ y.1 ∨ y.1 + y.2.length ≤ x.1 := fun i hi j hj hij x hx y hy => by
    have h1 := hW i hi x hx; have h2 := hW j hj y hy; have := hsep i hi j hj hij; omega
  have hpr : ∀ (C : ℕ → Layout), (∀ j < m, ∀ x ∈ C j, x ∈ A j ++ B j) → (∀ j < m, DisjL (C j)) →
      DisjL ((List.range m).map C).flatten := fun C hC hCD => by
    unfold DisjL
    rw [List.pairwise_flatten, List.pairwise_map]
    refine ⟨fun l hl => ?_, (List.pairwise_lt_range (n := m)).imp_of_mem fun hi hj hij x hx y hy => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
      exact hCD j (List.mem_range.mp hj)
    · exact hwin _ (List.mem_range.mp hi) _ (List.mem_range.mp hj) (by omega) x
        (hC _ (List.mem_range.mp hi) x hx) y (hC _ (List.mem_range.mp hj) y hy)
  unfold DisjL
  rw [List.pairwise_append]
  refine ⟨hpr A (fun j _ x hx => List.mem_append_left _ hx)
      (fun j hj => (List.pairwise_append.mp (hD j hj)).1),
    hpr B (fun j _ x hx => List.mem_append_right _ hx)
      (fun j hj => (List.pairwise_append.mp (hD j hj)).2.1), fun x hx y hy => ?_⟩
  obtain ⟨_, hl1, hx⟩ := List.mem_flatten.mp hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl1
  obtain ⟨_, hl2, hy⟩ := List.mem_flatten.mp hy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl2
  rw [List.mem_range] at hi hj
  by_cases hij : i = j
  · subst hij
    exact (List.pairwise_append.mp (hD i hi)).2.2 x hx y hy
  · exact hwin i hi j hj hij x (List.mem_append_left _ hx) y (List.mem_append_right _ hy)

end
end LeanVM.Guest.Functions
