module

public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The blocks a call leaves newly live (`NewLiveIn`), calculus

`NewLiveIn σ σ' T lines lines' extra` (`Statement/Runtime/Pool.lean`) bounds the blocks a call
leaves newly live, or leaves live that were scratch lines, by `extra` and the scratch lines after
it. The lemmas here compose it: a call that keeps the live blocks and the lines (`of_live_eq`), one
whose live blocks after it are the ones before it or `extra` with the lines kept (`of_sub`:
`malloc`, `posix_memalign`, `free`), two calls in a row (`trans`, `trans_nil`), and dropping the
extra blocks no longer live (`weaken`, with `not_mem_erase` for a block `free` took back).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

namespace NewLiveIn

variable {σ σ' σ1 σ2 σ3 : RtState} {T : Nat} {lines lines' l1 l2 l3 : Nat → BitVec 64 × Nat}
  {e e' e1 e2 : List (BitVec 64 × Nat)}

/-- **A call whose live blocks after it are those before it or `e`**, the scratches' lines kept,
leaves only `e` newly live. -/
theorem of_sub (h : ∀ b ∈ σ'.live, b ∈ σ.live ∨ b ∈ e) : NewLiveIn σ σ' T lines lines e :=
  fun b hb hn ↦ hn.imp (fun hn ↦ (h b hb).resolve_left hn) id

/-- **A call that keeps the live blocks and the scratches' lines** leaves none newly live. -/
theorem of_live_eq (h : σ'.live = σ.live) : NewLiveIn σ σ' T lines lines e :=
  of_sub fun _ hb ↦ .inl (h ▸ hb)

/-- **Two calls in a row**: the blocks newly live after both are the first's extra ones, the
second's, or the last lines. -/
theorem trans (h1 : NewLiveIn σ1 σ2 T l1 l2 e1) (h2 : NewLiveIn σ2 σ3 T l2 l3 e2) :
    NewLiveIn σ1 σ3 T l1 l3 (e1 ++ e2) := by
  intro b hb hn
  by_cases hb2 : b ∈ σ2.live
  · rcases h1 b hb2 hn with he | hl
    · exact .inl (List.mem_append_left _ he)
    · exact (h2 b hb (.inr hl)).imp_left (List.mem_append_right _)
  · exact (h2 b hb (.inl hb2)).imp_left (List.mem_append_right _)

/-- **Two calls in a row, the second leaving none newly live** but its lines. -/
theorem trans_nil (h1 : NewLiveIn σ1 σ2 T l1 l2 e1) (h2 : NewLiveIn σ2 σ3 T l2 l3 []) :
    NewLiveIn σ1 σ3 T l1 l3 e1 := by
  simpa using h1.trans h2

/-- **Only the extra blocks still live count**: `e`'s blocks live in `σ'` are among `e'`. -/
theorem weaken (h : NewLiveIn σ σ' T lines lines' e) (he : ∀ b ∈ e, b ∈ σ'.live → b ∈ e') :
    NewLiveIn σ σ' T lines lines' e' :=
  fun b hb hn ↦ (h b hb hn).imp_left fun h ↦ he b h hb

end NewLiveIn

/-- **A block of at least one byte `free` took back is no longer live**: the live blocks are
pairwise apart (`LiveDisjoint`), so the block is live only once. -/
theorem not_mem_erase {l : List (BitVec 64 × Nat)} (h : l.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
    {b : BitVec 64 × Nat} (hb : 0 < b.2) : b ∉ l.erase b := by
  induction l with
  | nil => simp
  | cons c t ih =>
    rw [List.pairwise_cons] at h
    by_cases hc : c = b
    · subst hc
      rw [List.erase_cons_head]
      intro hm
      have := h.1 _ hm
      unfold Apart at this
      omega
    · rw [List.erase_cons_tail (by simpa using hc)]
      simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm hc, ih h.2⟩

end

end ProverAsm.Runtime
