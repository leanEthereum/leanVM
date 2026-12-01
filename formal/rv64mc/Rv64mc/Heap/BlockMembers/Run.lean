/-
  Rv64mc.Heap.BlockMembers.Run

  A small allocation-trace language over `linked_list_allocator`'s model (`Rv64mc.Heap.Llff`) and its vtop theorem.
  A trace is a list of `Op`s naming its blocks by keys: `alloc` (a fresh allocation), `grow` (`GlobalAlloc`'s default
  `realloc`: allocate the new block, then free the key's old one), `free` (a drop), and `sort` (`group_by_word`'s eight
  `counting_sort` passes over the key's buffer, `sortLoop`). A key with no block is an empty `Vec`, which owns no
  allocation: freeing it does nothing and growing it allocates only. Frees use the block's aligned size, as
  `LHeap.dealloc` does (`alignSize` is idempotent on the sizes the allocator hands out).

  **The theorem** (`run_spec`): from any canonical state whose top is at most `U`, a trace of well-formed operations
  succeeds given `U + cost + X + minSize` bytes of heap (`X` the sort loop's room beyond its bound), its top stays at
  most `U + cost` throughout, every block in use at entry survives, and every block it leaves in use ends at most
  `U + cost`. Each allocation is charged its aligned size (`Canon.alloc_hi`), a free nothing (`Canon.dealloc_hi`), and a
  sort `max (3S + 2072) 32832` (`sortLoop_hi`, `sortLoop_vtop`).

  ## Main definitions

  * `Op`, `Op.cost`, `Op.Ok`, `cost`, `freeK`, `idleLoop`, `run`
  * `Inv`: the vtop invariant of a trace's state

  ## Main results

  * `Canon.perm`, `allocate_ends`, `deallocate_ends`, `sortLoop_ends`: the canonical form up to the order of the
    blocks in use; the heap's ends are never moved
  * `transient`: an allocation freed at once leaves the canonical form and the top as they were
  * `sortLoop_some_of_hi`: `sortLoop_some` entered from `Canon` and a top at most `τ` (any input copy)
  * `sortLoop_small_some`: progress of the sort loop for any `S` (in particular `S < 2056`), by `Canon.alloc_ok`
  * `run_spec`: the vtop theorem above
-/

import Rv64mc.Heap.SortLoop

namespace Rv64mc.Heap.BlockMembers

open Rv64mc.Heap.Llff

/-! ## The heap's ends and the order of the blocks in use -/

theorem allocate_ends {l l' : HoleList} {size align p s : Nat} (h : l.allocate size align = some (p, s, l')) :
    l'.bottom = l.bottom ∧ l'.top = l.top := by
  unfold HoleList.allocate at h
  obtain ⟨r, -, he⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, -, rfl⟩ := he
  exact ⟨rfl, rfl⟩

theorem deallocate_ends {l l' : HoleList} {a s : Nat} (h : l.deallocate a s = some l') :
    l'.bottom = l.bottom ∧ l'.top = l.top := by
  unfold HoleList.deallocate at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · split_ifs at h
    · cases h; exact ⟨rfl, rfl⟩
    · obtain ⟨hs, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨rfl, rfl⟩

theorem sortLoop_ends {S stS align : Nat} :
    ∀ (k : Nat) (l : HoleList) (x : Hole) {l' : HoleList} {x' : Hole} {m : Nat},
      sortLoop S stS align k l x = some (l', x', m) → l'.bottom = l.bottom ∧ l'.top = l.top
  | 0, l, x, l', x', m, h => by
    simp only [sortLoop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h; exact ⟨rfl, rfl⟩
  | k + 1, l, x, l', x', m, h => by
    simp only [sortLoop, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨q, t, l₁⟩, ha₁, ⟨p, s, l₂⟩, ha₂, l₃, hd₃, l₄, hd₄, ⟨l'', x'', m'⟩, hr, he⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, -, -⟩ := he
    have e₁ := allocate_ends ha₁; have e₂ := allocate_ends ha₂
    have e₃ := deallocate_ends hd₃; have e₄ := deallocate_ends hd₄
    have e₅ := sortLoop_ends k l₄ ⟨p, s⟩ hr
    exact ⟨by rw [e₅.1, e₄.1, e₃.1, e₂.1, e₁.1], by rw [e₅.2, e₄.2, e₃.2, e₂.2, e₁.2]⟩

/-- The canonical form does not depend on the order of the blocks in use. -/
theorem _root_.Rv64mc.Heap.Llff.Canon.perm {l : HoleList} {live live' : List Hole} (hc : Canon l live)
    (hp : live.Perm live') :
    Canon l live' := by
  refine ⟨hc.align, hc.sorted, hc.hole, fun b hb => hc.block b (hp.mem_iff.2 hb),
    (List.Perm.pairwise_iff (fun h => Disj.symm h) (List.Perm.append_left _ hp)).1 hc.disj, fun x h1 h2 => ?_⟩
  obtain ⟨b, hb, hx⟩ := hc.cover x h1 h2
  refine ⟨b, ?_, hx⟩
  rcases List.mem_append.1 hb with hb | hb
  exacts [List.mem_append_left _ hb, List.mem_append_right _ (hp.mem_iff.1 hb)]

/-- A block just allocated is not one of the others. -/
theorem _root_.Rv64mc.Heap.Llff.Canon.head_not_mem {l : HoleList} {n : Hole} {live : List Hole}
    (hc : Canon l (n :: live)) : n ∉ live := by
  intro hn
  have hd := (List.pairwise_cons.1 (List.pairwise_append.1 hc.disj).2.1).1 n hn
  have := (hc.block n (by simp)).1
  simp only [Disj, Hole.stop, minSize] at hd this; omega

/-- **A transient**: an allocation freed at once (alignment dividing 8) succeeds given room, raises the top by at
most its aligned size, and leaves the canonical form, the top bound and the heap's ends as they were. -/
theorem transient {l : HoleList} {live : List Hole} {U size align : Nat} (hc : Canon l live) (hhi : l.hi ≤ U)
    (hbot : l.bottom ≤ U) (hroom : U + alignSize size + minSize ≤ l.top) (hal : align ∣ 8) :
    ∃ p t l₁ l₂, l.allocate size align = some (p, t, l₁) ∧ l₁.deallocate p t = some l₂ ∧
      l₁.hi ≤ U + alignSize size ∧ Canon l₂ live ∧ l₂.hi ≤ U ∧ l₂.bottom = l.bottom ∧ l₂.top = l.top := by
  obtain ⟨⟨p, t, l₁⟩, ha⟩ := hc.alloc_ok (size := size) hal (by omega)
  obtain ⟨ht, hb₁, ht₁, -⟩ := hc.alloc_spec hal ha
  have hc₁ := allocate_canon l l₁ live size align p t hc (pow_of_dvd_eight hal) ha
  have h₁ := hc.alloc_hi hal ha
  obtain ⟨l₂, hd, hc₂, hb₂, ht₂⟩ := deallocate_canon l₁ _ ⟨p, t⟩ hc₁ (by simp)
  rw [List.erase_cons_head] at hc₂
  have hst : ∀ b ∈ live, b.stop ≤ U := fun b hb => le_trans (hc.stop_le_hi hb) hhi
  refine ⟨p, t, l₁, l₂, ha, hd, by rw [← ht]; omega, hc₂,
    hc₂.hi_le (by rw [hb₂, hb₁]; exact hbot) (by have := hc.hi_le_top; rw [ht₂, ht₁]; omega) hst,
    by rw [hb₂, hb₁], by rw [ht₂, ht₁]⟩

/-! ## The sort loop's progress -/

/-- **`sortLoop_some`'s entry wrapper**: from `Canon` with the input copy anywhere below a top at most `τ`. -/
theorem sortLoop_some_of_hi {S align τ k : Nat} (hal : align ∣ 8) (hS : alignSize S = S) (hS2 : 2056 ≤ S)
    {l : HoleList} {x : Hole} {E : List Hole} (hc : Canon l (x :: E)) (hτ : l.hi ≤ τ)
    (hroom : τ + 4 * S + 4200 ≤ l.top) : ∃ r, sortLoop S 2056 align k l x = some r := by
  have hxs := hc.stop_le_hi (List.mem_cons_self ..)
  have hxk := hc.block x (by simp)
  exact sortLoop_some hal hS hS2 hroom k l x E hc (Or.inr (by omega))
    (fun e he => le_trans (hc.stop_le_hi (List.mem_cons_of_mem _ he)) hτ)
    (by simp only [Hole.stop] at *; omega) rfl (by omega)
    (fun z h1 h2 _ => hc.free_of_hi_le (by omega) h2)

/-- **Progress of the sort loop for any `S`**: `k` passes from a canonical state whose top is at most `U` succeed
given `U + k (2056 + S) + minSize` bytes of heap (`Canon.alloc_ok` before each allocation, `deallocate_canon` for the
frees). -/
theorem sortLoop_small_some {S align : Nat} (hal : align ∣ 8) (hS : alignSize S = S) :
    ∀ (k : Nat) (l : HoleList) (x : Hole) (E : List Hole) (U : Nat), Canon l (x :: E) → l.hi ≤ U →
      U + k * (2056 + S) + minSize ≤ l.top → ∃ r, sortLoop S 2056 align k l x = some r
  | 0, _, _, _, _, _, _, _ => ⟨_, rfl⟩
  | k + 1, l, x, E, U, hc, hU, hroom => by
    have h2056 : alignSize 2056 = 2056 := by decide
    have hk : (k + 1) * (2056 + S) = k * (2056 + S) + (2056 + S) := Nat.succ_mul _ _
    obtain ⟨⟨q, t, l₁⟩, ha₁⟩ := hc.alloc_ok (size := 2056) hal (by rw [h2056]; omega)
    obtain ⟨ht, -, ht₁, -⟩ := hc.alloc_spec hal ha₁
    rw [h2056] at ht; subst ht
    have hc₁ := allocate_canon l l₁ _ 2056 align q 2056 hc (pow_of_dvd_eight hal) ha₁
    have h₁ := hc.alloc_hi hal ha₁
    obtain ⟨⟨p, s, l₂⟩, ha₂⟩ := hc₁.alloc_ok (size := S) hal (by rw [hS, ht₁]; omega)
    obtain ⟨hs, -, -, -⟩ := hc₁.alloc_spec hal ha₂
    have hs' : S = s := by rw [hs, hS]
    subst hs'
    have hc₂ := allocate_canon l₁ l₂ _ S align p S hc₁ (pow_of_dvd_eight hal) (by rw [← hS] at ha₂ ⊢; exact ha₂)
    have hqm : (⟨q, 2056⟩ : Hole) ∈ (⟨p, S⟩ :: ⟨q, 2056⟩ :: x :: E : List Hole) := by simp
    obtain ⟨l₃, hd₃, hc₃, -, -⟩ := deallocate_canon l₂ _ _ hc₂ hqm
    change l₂.deallocate q 2056 = some l₃ at hd₃
    have hxq : x ≠ ⟨q, 2056⟩ := fun h => by
      have := (List.pairwise_cons.1 (List.pairwise_append.1 hc₁.disj).2.1).1 x (by simp)
      rw [h] at this; simp only [Disj, Hole.stop] at this; omega
    obtain ⟨l₄, hd₄, -, -, -⟩ := deallocate_canon l₃ _ x hc₃ (List.mem_erase_of_ne hxq |>.2 (by simp))
    obtain ⟨-, hc₄, -, -, -, h₄⟩ := hc.sort_step hal hS ha₁ ha₂ hd₃ hd₄
    have e := (deallocate_ends hd₄).2.trans ((deallocate_ends hd₃).2.trans ((allocate_ends ha₂).2.trans ht₁))
    obtain ⟨r, hr⟩ := sortLoop_small_some hal hS k l₄ ⟨p, S⟩ E (U + 2056 + S) hc₄ (by omega) (by rw [e]; omega)
    exact ⟨(r.1, r.2.1, max (max l₁.hi l₂.hi) r.2.2), by
      simp only [sortLoop, ha₁, ha₂, hd₃, hd₄, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩

/-! ## The trace language -/

/-- One step of a trace. Keys name blocks; a key with no block is an empty `Vec`. -/
inductive Op where
  /-- Allocate `size` bytes at `align` and name the block `k`. -/
  | alloc (k size align : Nat)
  /-- `GlobalAlloc`'s default `realloc` of `k`'s block to `size` bytes: allocate, then free the old block (if any). -/
  | grow (k size align : Nat)
  /-- Drop `k`: free its block, if any. -/
  | free (k : Nat)
  /-- `group_by_word`'s eight `counting_sort` passes over `k`'s buffer, copies of `S` bytes (`sortLoop`); with no
  buffer (no pairs), each pass only allocates and frees `starts`. -/
  | sort (k S : Nat)

/-- The sort loop's charge: `sortLoop_hi` for `S ≥ 2056`, `sortLoop_vtop`'s `8 (2056 + 2048)` below. -/
def sortCost (S : Nat) : Nat := max (3 * S + 2072) 32832

/-- What an operation may raise the top by. -/
def Op.cost : Op → Nat
  | .alloc _ s _ => alignSize s
  | .grow _ s _ => alignSize s
  | .free _ => 0
  | .sort _ S => sortCost S

/-- The operations the lemmas cover: alignments dividing 8, sort copies of an allocator-aligned size. -/
def Op.Ok : Op → Prop
  | .alloc _ _ a => a ∣ 8
  | .grow _ _ a => a ∣ 8
  | .free _ => True
  | .sort _ S => alignSize S = S

/-- A trace's charge. -/
def cost (ops : List Op) : Nat := (ops.map Op.cost).sum

theorem cost_nil : cost [] = 0 := rfl

theorem cost_cons (o : Op) (ops : List Op) : cost (o :: ops) = o.cost + cost ops := by
  simp [cost]

theorem cost_append (a b : List Op) : cost (a ++ b) = cost a + cost b := by
  simp [cost]

/-- Free key `k`'s block, if any. -/
def freeK (l : HoleList) (env : Nat → Option Hole) (k : Nat) : Option HoleList :=
  match env k with
  | some b => l.deallocate b.addr b.size
  | none => some l

/-- The sort loop over an empty buffer: `k` passes, each allocating and freeing `starts`. -/
def idleLoop (stS align : Nat) : Nat → HoleList → Option (HoleList × Nat)
  | 0, l => some (l, l.hi)
  | k + 1, l => do
    let (q, t, l₁) ← l.allocate stS align
    let l₂ ← l₁.deallocate q t
    let (l', m) ← idleLoop stS align k l₂
    pure (l', max l₁.hi m)

/-- Run a trace: the final hole list, the final keys, and the highest top reached. -/
def run : List Op → HoleList → (Nat → Option Hole) → Option (HoleList × (Nat → Option Hole) × Nat)
  | [], l, env => some (l, env, l.hi)
  | .alloc k s a :: ops, l, env => do
    let (p, t, l₁) ← l.allocate s a
    let (l', env', m) ← run ops l₁ (Function.update env k (some ⟨p, t⟩))
    pure (l', env', max l₁.hi m)
  | .grow k s a :: ops, l, env => do
    let (p, t, l₁) ← l.allocate s a
    let l₂ ← freeK l₁ env k
    let (l', env', m) ← run ops l₂ (Function.update env k (some ⟨p, t⟩))
    pure (l', env', max l₁.hi m)
  | .free k :: ops, l, env => do
    let l₁ ← freeK l env k
    run ops l₁ (Function.update env k none)
  | .sort k S :: ops, l, env =>
    match env k with
    | some x => do
      let (l₁, x', pk) ← sortLoop S 2056 8 8 l x
      let (l', env', m) ← run ops l₁ (Function.update env k (some x'))
      pure (l', env', max pk m)
    | none => do
      let (l₁, pk) ← idleLoop 2056 8 8 l
      let (l', env', m) ← run ops l₁ env
      pure (l', env', max pk m)

/-! ## The invariant -/

/-- The state of a trace entered with the blocks `live₀` in use, on a heap ending at `T`, charged up to `U`: canonical,
top at most `U`, the entry blocks kept, every other block ending at most `U`, the keys naming distinct blocks of the
trace's own. -/
structure Inv (live₀ : List Hole) (T U : Nat) (l : HoleList) (live : List Hole) (env : Nat → Option Hole) : Prop where
  canon : Canon l live
  hi : l.hi ≤ U
  bot : l.bottom ≤ U
  top : l.top = T
  keep : ∀ b ∈ live₀, b ∈ live
  new : ∀ b ∈ live, b ∉ live₀ → b.stop ≤ U
  keyed : ∀ k b, env k = some b → b ∈ live ∧ b ∉ live₀
  inj : ∀ k j b, env k = some b → env j = some b → k = j

variable {live₀ live : List Hole} {T U : Nat} {l : HoleList} {env : Nat → Option Hole}

theorem Inv.init (hc : Canon l live) (hhi : l.hi ≤ U) (hbot : l.bottom ≤ U) :
    Inv live l.top U l live fun _ => none where
  canon := hc
  hi := hhi
  bot := hbot
  top := rfl
  keep _ h := h
  new _ h h' := absurd h h'
  keyed _ _ h := by cases h
  inj _ _ _ h := by cases h

theorem Inv.mono (hi : Inv live₀ T U l live env) {U' : Nat} (h : U ≤ U') : Inv live₀ T U' l live env :=
  ⟨hi.canon, le_trans hi.hi h, le_trans hi.bot h, hi.top, hi.keep, fun b hb h' => le_trans (hi.new b hb h') h,
    hi.keyed, hi.inj⟩

theorem Inv.stop_le (hi : Inv live₀ T U l live env) {b : Hole} (hb : b ∈ live) : b.stop ≤ U :=
  le_trans (hi.canon.stop_le_hi hb) hi.hi

/-- An allocation: the new block is in use, ends at most its aligned size above `U`, and is none of the others. -/
theorem Inv.alloc (hi : Inv live₀ T U l live env) {size align p t : Nat} {l₁ : HoleList} (hal : align ∣ 8)
    (ha : l.allocate size align = some (p, t, l₁)) :
    t = alignSize size ∧ l₁.hi ≤ U + alignSize size ∧ (⟨p, t⟩ : Hole) ∉ live ∧
      Inv live₀ T (U + alignSize size) l₁ (⟨p, t⟩ :: live) env := by
  obtain ⟨ht, hb₁, ht₁, -⟩ := hi.canon.alloc_spec hal ha
  have hc₁ := allocate_canon l l₁ live size align p t hi.canon (pow_of_dvd_eight hal) ha
  have h₁ := hi.canon.alloc_hi hal ha
  have hhi := hi.hi
  refine ⟨ht, by rw [← ht]; omega, hc₁.head_not_mem, hc₁, by rw [← ht]; omega, by rw [hb₁]; have := hi.bot; omega,
    by rw [ht₁, hi.top], fun b hb => List.mem_cons_of_mem _ (hi.keep b hb), fun b hb hb₀ => ?_,
    fun k b hk => ⟨List.mem_cons_of_mem _ (hi.keyed k b hk).1, (hi.keyed k b hk).2⟩, hi.inj⟩
  rcases List.mem_cons.1 hb with rfl | hb
  · simp only [Hole.stop]; rw [← ht]; omega
  · have := hi.new b hb hb₀; omega

/-- Naming a block of the trace's own, in use and named by no other key. -/
theorem Inv.set (hi : Inv live₀ T U l live env) {n : Hole} (hn : n ∈ live) (hn₀ : n ∉ live₀)
    (hfresh : ∀ j, env j ≠ some n) (k : Nat) : Inv live₀ T U l live (Function.update env k (some n)) := by
  refine ⟨hi.canon, hi.hi, hi.bot, hi.top, hi.keep, hi.new, fun j b hj => ?_, fun i j b hi' hj => ?_⟩
  · rw [Function.update_apply] at hj
    split_ifs at hj
    · cases hj; exact ⟨hn, hn₀⟩
    · exact hi.keyed j b hj
  · rw [Function.update_apply] at hi' hj
    split_ifs at hi' hj with h1 h2 h2
    · rw [h1, h2]
    · cases hi'; exact absurd hj (hfresh j)
    · cases hj; exact absurd hi' (hfresh i)
    · exact hi.inj i j b hi' hj

/-- A drop: freeing key `k` never panics; the blocks left are the others. -/
theorem Inv.drop (hi : Inv live₀ T U l live env) (k : Nat) :
    ∃ l' live', freeK l env k = some l' ∧ Inv live₀ T U l' live' (Function.update env k none) ∧
      (∀ b ∈ live', b ∈ live) ∧ ∀ b ∈ live, env k ≠ some b → b ∈ live' := by
  unfold freeK
  cases hk : env k with
  | none =>
    refine ⟨l, live, rfl, ?_, fun _ h => h, fun _ h _ => h⟩
    rw [← hk, Function.update_eq_self]; exact hi
  | some b =>
    obtain ⟨hb, hb₀⟩ := hi.keyed k b hk
    obtain ⟨l', hd, hc', hb', ht'⟩ := deallocate_canon l live b hi.canon hb
    have hne : ∀ c ∈ live₀, c ≠ b := fun c hc e => hb₀ (e ▸ hc)
    refine ⟨l', live.erase b, hd, ⟨hc', le_trans (hi.canon.dealloc_hi hb hd) hi.hi, by rw [hb']; exact hi.bot,
      by rw [ht', hi.top], fun c hc => (List.mem_erase_of_ne (hne c hc)).2 (hi.keep c hc),
      fun c hc hc₀ => hi.new c (List.mem_of_mem_erase hc) hc₀, fun j c hj => ?_, fun i j c hi' hj => ?_⟩,
      fun c hc => List.mem_of_mem_erase hc, fun c hc hkc => (List.mem_erase_of_ne fun e => hkc (by rw [e])).2 hc⟩
    · rw [Function.update_apply] at hj
      split_ifs at hj with hjk
      obtain ⟨hc, hc₀⟩ := hi.keyed j c hj
      refine ⟨(List.mem_erase_of_ne fun e => hjk ?_).2 hc, hc₀⟩
      exact hi.inj j k c hj (e ▸ hk)
    · rw [Function.update_apply] at hi' hj
      split_ifs at hi' hj
      exact hi.inj i j c hi' hj

/-! ## The sort operation -/

theorem idle_spec {stS align : Nat} (hal : align ∣ 8) :
    ∀ (k : Nat) (l : HoleList) (live : List Hole) (U : Nat), Canon l live → l.hi ≤ U → l.bottom ≤ U →
      U + alignSize stS + minSize ≤ l.top →
      ∃ l' m, idleLoop stS align k l = some (l', m) ∧ m ≤ U + alignSize stS ∧ Canon l' live ∧ l'.hi ≤ U ∧
        l'.bottom = l.bottom ∧ l'.top = l.top
  | 0, l, _, U, hc, hhi, _, _ => ⟨l, l.hi, rfl, by omega, hc, hhi, rfl, rfl⟩
  | k + 1, l, live, U, hc, hhi, hbot, hroom => by
    obtain ⟨p, t, l₁, l₂, ha, hd, h₁, hc₂, h₂, hb₂, ht₂⟩ := transient hc hhi hbot hroom hal
    obtain ⟨l', m, hr, hm, hc', h', hb', ht'⟩ :=
      idle_spec hal k l₂ live U hc₂ h₂ (by rw [hb₂]; exact hbot) (by rw [ht₂]; exact hroom)
    refine ⟨l', max l₁.hi m, ?_, max_le h₁ hm, hc', h', by rw [hb', hb₂], by rw [ht', ht₂]⟩
    simp only [idleLoop, ha, hd, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- After the sort loop: the final copy replaces the input under the same key. -/
theorem Inv.sort (hi : Inv live₀ T U l live env) {k : Nat} {x x' : Hole} {l₁ : HoleList} {U' : Nat}
    (hk : env k = some x) (hc₁ : Canon l₁ (x' :: live.erase x)) (hx' : x'.stop ≤ U') (hUU : U ≤ U') (hUT : U' ≤ T)
    (hb₁ : l₁.bottom = l.bottom) (ht₁ : l₁.top = l.top) :
    Inv live₀ T U' l₁ (x' :: live.erase x) (Function.update env k (some x')) := by
  obtain ⟨hx, hx₀⟩ := hi.keyed k x hk
  have hne : ∀ c ∈ live₀, c ≠ x := fun c hc e => hx₀ (e ▸ hc)
  have hx'n := hc₁.head_not_mem
  have hkeep : ∀ c ∈ live₀, c ∈ live.erase x := fun c hc => (List.mem_erase_of_ne (hne c hc)).2 (hi.keep c hc)
  have hother : ∀ j c, env j = some c → j ≠ k → c ∈ live.erase x := fun j c hj hjk =>
    (List.mem_erase_of_ne fun e => hjk (hi.inj j k c hj (by rw [hk, e]))).2 (hi.keyed j c hj).1
  have hbot := hi.bot
  refine ⟨hc₁, hc₁.hi_le (by rw [hb₁]; omega) (by rw [ht₁, hi.top]; exact hUT) fun c hc => ?_, by rw [hb₁]; omega,
    by rw [ht₁, hi.top], fun c hc => List.mem_cons_of_mem _ (hkeep c hc), fun c hc _ => ?_, fun j c hj => ?_,
    fun i j c hi' hj => ?_⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact hx'
    · exact le_trans (hi.stop_le (List.mem_of_mem_erase hc)) hUU
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact hx'
    · exact le_trans (hi.stop_le (List.mem_of_mem_erase hc)) hUU
  · rw [Function.update_apply] at hj
    split_ifs at hj with hjk
    · cases hj; exact ⟨by simp, fun h => hx'n (hkeep _ h)⟩
    · exact ⟨List.mem_cons_of_mem _ (hother j c hj hjk), (hi.keyed j c hj).2⟩
  · rw [Function.update_apply] at hi' hj
    split_ifs at hi' hj with h1 h2 h2
    · rw [h1, h2]
    · cases hi'; exact absurd (hother j _ hj h2) hx'n
    · cases hj; exact absurd (hother i _ hi' h1) hx'n
    · exact hi.inj i j c hi' hj

/-! ## The vtop theorem -/

/-- **A trace's vtop bound.** From the invariant at `U` (in particular any canonical state whose top is at most `U`),
a trace of well-formed operations, with `X` covering every sort's room beyond its charge (`S + 2128`), succeeds given
`U + cost ops + X + minSize` bytes of heap; its top stays at most `U + cost ops`, and the invariant holds at
`U + cost ops` on return. -/
theorem run_spec (live₀ : List Hole) (T X : Nat) :
    ∀ (ops : List Op) (l : HoleList) (live : List Hole) (env : Nat → Option Hole) (U : Nat),
      Inv live₀ T U l live env → (∀ o ∈ ops, o.Ok) → (∀ k S, Op.sort k S ∈ ops → S + 2128 ≤ X) →
      U + cost ops + X + minSize ≤ T →
      ∃ l' live' env' m, run ops l env = some (l', env', m) ∧ m ≤ U + cost ops ∧
        Inv live₀ T (U + cost ops) l' live' env'
  | [], l, live, env, U, hi, _, _, _ => ⟨l, live, env, l.hi, rfl, by simp [cost_nil, hi.hi], by simpa [cost_nil]⟩
  | .alloc k s a :: ops, l, live, env, U, hi, hok, hX, hroom => by
    simp only [cost_cons, Op.cost] at hroom ⊢
    have hal : a ∣ 8 := hok (.alloc k s a) (by simp)
    obtain ⟨⟨p, t, l₁⟩, ha⟩ := hi.canon.alloc_ok (size := s) hal (by have := hi.hi; rw [hi.top]; omega)
    obtain ⟨rfl, h₁, hn, hi₁⟩ := hi.alloc hal ha
    have hi₂ := hi₁.set (by simp) (fun h => hn (hi.keep _ h)) (fun j hj => hn (hi.keyed j _ hj).1) k
    obtain ⟨l', live', env', m, hr, hm, hi'⟩ := run_spec live₀ T X ops l₁ _ _ _ hi₂
      (fun o ho => hok o (by simp [ho])) (fun k S h => hX k S (by simp [h])) (by omega)
    refine ⟨l', live', env', max l₁.hi m, ?_, max_le (by omega) (by omega), by rwa [Nat.add_assoc] at hi'⟩
    simp only [run, ha, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | .grow k s a :: ops, l, live, env, U, hi, hok, hX, hroom => by
    simp only [cost_cons, Op.cost] at hroom ⊢
    have hal : a ∣ 8 := hok (.grow k s a) (by simp)
    obtain ⟨⟨p, t, l₁⟩, ha⟩ := hi.canon.alloc_ok (size := s) hal (by have := hi.hi; rw [hi.top]; omega)
    obtain ⟨rfl, h₁, hn, hi₁⟩ := hi.alloc hal ha
    obtain ⟨l₂, live₂, hf, hi₂, hsub, hkeep⟩ := hi₁.drop k
    have hn₂ : (⟨p, alignSize s⟩ : Hole) ∈ live₂ :=
      hkeep _ (by simp) fun h => hn (hi.keyed k _ h).1
    have hi₃ := hi₂.set hn₂ (fun h => hn (hi.keep _ h))
      (fun j hj => by
        rw [Function.update_apply] at hj
        split_ifs at hj
        exact hn (hi.keyed j _ hj).1) k
    rw [Function.update_idem] at hi₃
    obtain ⟨l', live', env', m, hr, hm, hi'⟩ := run_spec live₀ T X ops l₂ _ _ _ hi₃
      (fun o ho => hok o (by simp [ho])) (fun k S h => hX k S (by simp [h])) (by omega)
    refine ⟨l', live', env', max l₁.hi m, ?_, max_le (by omega) (by omega), by rwa [Nat.add_assoc] at hi'⟩
    simp only [run, ha, hf, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | .free k :: ops, l, live, env, U, hi, hok, hX, hroom => by
    simp only [cost_cons, Op.cost, Nat.zero_add] at hroom ⊢
    obtain ⟨l₁, live₁, hf, hi₁, -, -⟩ := hi.drop k
    obtain ⟨l', live', env', m, hr, hm, hi'⟩ := run_spec live₀ T X ops l₁ _ _ _ hi₁
      (fun o ho => hok o (by simp [ho])) (fun k S h => hX k S (by simp [h])) hroom
    refine ⟨l', live', env', m, ?_, hm, hi'⟩
    simp only [run, hf, hr, Option.bind_eq_bind, Option.bind_some]
  | .sort k S :: ops, l, live, env, U, hi, hok, hX, hroom => by
    simp only [cost_cons, Op.cost] at hroom ⊢
    have hS : alignSize S = S := hok (.sort k S) (by simp)
    have hSX := hX k S (by simp)
    have hal : (8 : Nat) ∣ 8 := dvd_refl 8
    have hhi := hi.hi
    have hT := hi.top
    have hsc : 3 * S + 2072 ≤ sortCost S ∧ 32832 ≤ sortCost S := ⟨le_max_left _ _, le_max_right _ _⟩
    cases hk : env k with
    | none =>
      have h2056 : alignSize 2056 = 2056 := by decide
      obtain ⟨l₁, pk, hidle, hpk, hc₁, hhi₁, hb₁, ht₁⟩ :=
        idle_spec (stS := 2056) hal 8 l live U hi.canon hi.hi hi.bot (by rw [h2056, hT]; omega)
      have hi₁ : Inv live₀ T (U + sortCost S) l₁ live env :=
        (⟨hc₁, hhi₁, by rw [hb₁]; exact hi.bot, by rw [ht₁, hT], hi.keep, hi.new, hi.keyed, hi.inj⟩ :
          Inv live₀ T U l₁ live env).mono (by omega)
      obtain ⟨l', live', env', m, hr, hm, hi'⟩ := run_spec live₀ T X ops l₁ _ _ _ hi₁
        (fun o ho => hok o (by simp [ho])) (fun k S h => hX k S (by simp [h])) (by omega)
      refine ⟨l', live', env', max pk m, ?_, max_le (by rw [h2056] at hpk; omega) (by omega),
        by rwa [Nat.add_assoc] at hi'⟩
      simp only [run, hk, hidle, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    | some x =>
      have hx := (hi.keyed k x hk).1
      have hcx : Canon l (x :: live.erase x) := hi.canon.perm (List.perm_cons_erase hx)
      have hS8 := (Llff.alignSize_spec S); rw [hS] at hS8
      obtain ⟨⟨l₁, x', pk⟩, hsl⟩ : ∃ r, sortLoop S 2056 8 8 l x = some r := by
        by_cases hS2 : 2056 ≤ S
        · exact sortLoop_some_of_hi hal hS hS2 hcx hhi (by rw [hT]; omega)
        · exact sortLoop_small_some hal hS 8 l x _ U hcx hhi (by rw [hT]; simp only [minSize] at *; omega)
      have hends := sortLoop_ends 8 l x hsl
      obtain ⟨hpk, hx', hc₁⟩ : pk ≤ U + sortCost S ∧ x'.stop ≤ U + sortCost S ∧ Canon l₁ (x' :: live.erase x) := by
        by_cases hS2 : 2056 ≤ S
        · obtain ⟨h1, h2, h3, -⟩ := sortLoop_hi hal hS hS2 hcx hhi (by rw [hT]; omega) hsl
          exact ⟨by omega, by omega, h3⟩
        · obtain ⟨h1, h2, h3⟩ := sortLoop_vtop hal hS 8 l x _ l₁ x' pk U hcx hhi hsl
          simp only [minSize] at hS8
          exact ⟨by omega, by omega, h3⟩
      have hi₁ := hi.sort hk hc₁ hx' (by omega) (by omega) hends.1 hends.2
      obtain ⟨l', live', env', m, hr, hm, hi'⟩ := run_spec live₀ T X ops l₁ _ _ _ hi₁
        (fun o ho => hok o (by simp [ho])) (fun k S h => hX k S (by simp [h])) (by omega)
      refine ⟨l', live', env', max pk m, ?_, max_le (by omega) (by omega), by rwa [Nat.add_assoc] at hi'⟩
      simp only [run, hk, hsl, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-! ## Axioms -/

/-- info: 'Rv64mc.Heap.BlockMembers.sortLoop_some_of_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sortLoop_some_of_hi

/-- info: 'Rv64mc.Heap.BlockMembers.sortLoop_small_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sortLoop_small_some

/-- info: 'Rv64mc.Heap.BlockMembers.run_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_spec

end Rv64mc.Heap.BlockMembers
