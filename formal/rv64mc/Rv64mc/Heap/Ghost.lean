/-
  Rv64mc.Heap.Ghost

  The ghost lemmas the machine proofs need beside `Frame.lean`'s (review F1, round 2: R2-1 and R2-5).

  **Provenance** (R2-1). `HeapPost.trans` asks, of every block the second call owns, that it be the caller's own or
  new since the caller's entry (`b ∈ own ∨ b ∉ live`). A buffer a callee returns satisfies it only if the callee's
  `spec` says so, so every contract that returns or regrows a buffer states that the buffer is fresh or recycled
  (`b ∉ live ∨ b ∈ own`, in the callee's `live` and `own`). The clause is closed under composition (`PostRel.fresh`:
  a block absent after a call and present before it was owned). `ghost_alloc_fresh` exports it for one allocation,
  `ghost_realloc` for `realloc`.

  **Monotonicity.** `PostRel.refl` (a call that changes nothing), `PostRel.mono` (a larger `own` or `D`), and
  `PostRel.of_subset` (a callee's `PostRel` at its own, smaller `own`, kept inside the caller's `spec`).

  **The raw size** (R2-5). Rust frees a block with its layout's size, `alignSize` of which is the block's size;
  `LHeap.dealloc` aligns it, so freeing with either is the same step (`dealloc_raw`).

  ## Main results

  * `ghost_alloc_fresh`, `ghost_realloc`, `ghost_dealloc_raw`, `dealloc_raw`
  * `PostRel.fresh`, `PostRel.refl`, `PostRel.mono`, `PostRel.of_subset`
-/

import Rv64mc.Heap.Frame

namespace Rv64mc.Heap

open Rv64mc.Heap.Llff

/-- **A block absent after a call and in use before it was owned**: the provenance clause composes. -/
theorem PostRel.fresh {live own live₁ : List Hole} {τ D : Nat} (h : PostRel live own τ D live₁) {b : Hole}
    (hb : b ∉ live₁) : b ∈ own ∨ b ∉ live := by
  by_cases hl : b ∈ live
  · by_cases ho : b ∈ own
    · exact Or.inl ho
    · exact absurd (h.1 b hl ho) hb
  · exact Or.inr hl

/-- A call that leaves the blocks in use as they were. -/
theorem PostRel.refl (live own : List Hole) (τ D : Nat) : PostRel live own τ D live :=
  ⟨fun _ hb _ => hb, fun _ hb hbl => absurd hb hbl⟩

/-- **A larger `own` or `D`.** -/
theorem PostRel.mono {live own own' live' : List Hole} {τ D D' : Nat} (h : PostRel live own τ D live')
    (ho : ∀ b ∈ own, b ∈ own') (hD : D ≤ D') : PostRel live own' τ D' live' :=
  ⟨fun b hb hbo => h.1 b hb fun h' => hbo (ho b h'), fun b hb hbl => by have := h.2 b hb hbl; omega⟩

/-- A callee's `PostRel` at its own `own₁`, within the caller's `own`: the caller's. -/
theorem PostRel.of_subset {live own own₁ live' : List Hole} {τ D : Nat} (h : PostRel live own₁ τ D live')
    (ho : ∀ b ∈ own₁, b ∈ own) : PostRel live own τ D live' :=
  h.mono ho le_rfl

/-- **One allocation, with its provenance**: `ghost_alloc`, and the new block was not in use. -/
theorem ghost_alloc_fresh {ae : AllocEnv} {h h' : LHeap} {live own : List Hole} {τ size align p : Nat}
    (hg : GhostOk ae h live) (hτ : h.list.hi ≤ τ) (hal : align ∣ 8) (ha : h.alloc size align = some (p, h')) :
    GhostOk ae h' (⟨p, alignSize size⟩ :: live) ∧
      PostRel live own τ (alignSize size) (⟨p, alignSize size⟩ :: live) ∧ (⟨p, alignSize size⟩ : Hole) ∉ live := by
  obtain ⟨hg', hr⟩ := ghost_alloc (own := own) hg hτ hal ha
  refine ⟨hg', hr, fun hm => ?_⟩
  have hd := hg'.2.2.1.disj
  have hpos := (hg'.2.2.1.block ⟨p, alignSize size⟩ (by simp)).1
  have : (⟨p, alignSize size⟩ : Hole) ∉ live := by
    have h2 := (List.pairwise_append.1 hd).2.1
    exact fun hm' => by
      have := (List.pairwise_cons.1 h2).1 _ hm'
      simp only [Disj, Hole.stop] at this
      simp only [minSize] at hpos
      omega
  exact this hm

/-- Freeing with the layout's raw size `s₀` is freeing with the block's size, where `alignSize s₀` is it. -/
theorem dealloc_raw {ae : AllocEnv} {h : LHeap} {live : List Hole} {b : Hole} {s₀ : Nat} (hg : GhostOk ae h live)
    (hb : b ∈ live) (hs : alignSize s₀ = b.size) : h.dealloc b.addr s₀ = h.dealloc b.addr b.size := by
  have hk := hg.2.2.1.block b hb
  unfold LHeap.dealloc
  rw [hs, alignSize_eq hk.2.2.1 hk.1]

/-- **One free at the layout's raw size**: `ghost_dealloc`, through `dealloc_raw`. -/
theorem ghost_dealloc_raw {ae : AllocEnv} {h : LHeap} {live own : List Hole} {τ s₀ : Nat} {b : Hole}
    (hg : GhostOk ae h live) (hb : b ∈ own) (hown : ∀ c ∈ own, c ∈ live) (hs : alignSize s₀ = b.size) :
    ∃ h', h.dealloc b.addr s₀ = some h' ∧ GhostOk ae h' (live.erase b) ∧ PostRel live own τ 0 (live.erase b) := by
  rw [dealloc_raw hg (hown b hb) hs]
  exact ghost_dealloc hg hb hown

/-- **`realloc` as a call** (`grealloc`: allocate, copy, free the old block): it keeps `GhostOk` with the new block
in place of the owned old one, is a `PostRel` at the new block's aligned size, and the new block was not in use. -/
theorem ghost_realloc {ae : AllocEnv} {h h' : LHeap} {live own : List Hole} {τ align newSize p s₀ : Nat}
    {b : Hole} (hg : GhostOk ae h live) (hτ : h.list.hi ≤ τ) (hal : align ∣ 8) (hb : b ∈ own)
    (hown : ∀ c ∈ own, c ∈ live) (hs : alignSize s₀ = b.size)
    (hr : grealloc h b.addr s₀ align newSize = some (p, h')) :
    GhostOk ae h' ((⟨p, alignSize newSize⟩ :: live).erase b) ∧
      PostRel live own τ (alignSize newSize) ((⟨p, alignSize newSize⟩ :: live).erase b) ∧
      (⟨p, alignSize newSize⟩ : Hole) ∉ live := by
  unfold grealloc galloc gdealloc at hr
  rcases ha : h.alloc newSize align with _ | ⟨p₁, h₁⟩
  · simp [ha] at hr
  rcases hd : h₁.dealloc b.addr s₀ with _ | h₂
  · simp [ha, hd] at hr
  simp only [ha, hd, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨hg₁, hr₁, hf⟩ := ghost_alloc_fresh (own := own) hg hτ hal ha
  have hbl₁ : b ∈ (⟨p₁, alignSize newSize⟩ :: live : List Hole) := List.mem_cons_of_mem _ (hown b hb)
  rw [dealloc_raw hg₁ hbl₁ hs] at hd
  obtain ⟨h₃, hd₃, hg₃, hr₃⟩ := ghost_dealloc (τ := τ + alignSize newSize) hg₁ (own := [b])
    (List.mem_singleton_self b) fun c hc => (List.mem_singleton.1 hc) ▸ hbl₁
  rw [hd] at hd₃
  cases hd₃
  refine ⟨hg₃, ?_, hf⟩
  have := hr₁.trans hr₃ fun c hc => Or.inl ((List.mem_singleton.1 hc) ▸ hb)
  simpa using this

/-! ## Axioms -/

/-- info: 'Rv64mc.Heap.PostRel.fresh' depends on axioms: [propext] -/
#guard_msgs in #print axioms PostRel.fresh

/-- info: 'Rv64mc.Heap.PostRel.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PostRel.mono

/-- info: 'Rv64mc.Heap.ghost_alloc_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ghost_alloc_fresh

/-- info: 'Rv64mc.Heap.ghost_dealloc_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ghost_dealloc_raw

/-- info: 'Rv64mc.Heap.ghost_realloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ghost_realloc

end Rv64mc.Heap
