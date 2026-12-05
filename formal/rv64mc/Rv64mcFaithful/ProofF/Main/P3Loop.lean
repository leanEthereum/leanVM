/-
  Rv64mcFaithful.ProofF.Main.P3Loop

  **The openings' loops by strong induction.** The heads `K173`, `K202`, `K228` and `K286` reach each other in a
  cycle (a phase's paths, a path's leaf and siblings, the next path, the next phase). Every edge of the cycle either
  reads a word of the input or moves to a head of lower rank (`173` rank 0, `202` rank 1, `228` and `286` rank 2):
  `μ = 4 (words left) + rank` decreases on each edge (the leaf's copy at 228, which takes no decoder step, is its own loop
  inside its part). `K173b` to `K286b` are the heads restricted to `μ ≤ N` (`MuLe`, the reader's pointer naming its
  word); given each head at `N` from every head below `N`, every head holds (`heads_of_steps`).

  ## Main definitions

  * `MuLe`, `K173b`, `K202b`, `K228b`, `K286b`, `HeadsB`

  ## Main results

  * `muLe_of`: the measure of a reader at word `pos`
  * `heads_of_steps`: `K173`, `K202`, `K228` and `K286` from the steps between them
-/

import Rv64mcFaithful.ProofF.Main.P3Common

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut

/-- **The measure at most `N`**: a reader whose pointer `ptr` is at word `pos` has `4 (words left) + k ≤ N`. -/
def MuLe (V : Ent) (ptr : Word) (k N : Nat) : Prop :=
  ∀ pos, pos ≤ V.words.length → ptr = inputBase + BitVec.ofNat 64 (8 * pos) → 4 * (V.words.length - pos) + k ≤ N

/-- `K173` at measure at most `N` (rank 0, the reader at `s7`). -/
def K173b (V : Ent) (N : Nat) : Prop :=
  ∀ h b bbs bst bop nph acc,
    From V (fun lv r M => M3P V.env V.words V.R0 V.m0 lv r M h b bbs bst bop nph acc ∧ MuLe V (r .x23) 0 N) 346

/-- `K202` at measure at most `N` (rank 1, the reader at `s1`). -/
def K202b (V : Ent) (N : Nat) : Prop :=
  ∀ h b bbs bst bop bpa nph npa q,
    From V (fun lv r M => M3Q V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa nph npa q ∧ MuLe V (r .x9) 1 N) 404

/-- `K228` at measure at most `N` (rank 2, the reader at `s3`). -/
def K228b (V : Ent) (N : Nat) : Prop :=
  ∀ h b bbs bst bop bpa bl nph npa q idx l w,
    From V (fun lv r M => M3L V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa bl nph npa q idx l w ∧
      MuLe V (r .x19) 2 N) 456

/-- `K286` at measure at most `N` (rank 2, the reader at `s7`). -/
def K286b (V : Ent) (N : Nat) : Prop :=
  ∀ h b bbs bst bop bpa bl bsb nph npa q idx leaf hs sacc,
    From V (fun lv r M => M3S V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa bl bsb nph npa q idx leaf hs sacc ∧
      MuLe V (r .x23) 2 N) 572

/-- **Every head at measure at most `N`.** -/
def HeadsB (V : Ent) (N : Nat) : Prop := K173b V N ∧ K202b V N ∧ K228b V N ∧ K286b V N

/-- **The measure of a reader at word `pos`**, the input below `2^24` words. -/
theorem muLe_of {V : Ent} (hlen : V.words.length < 2 ^ 24) {pos k : Nat} (hp : pos ≤ V.words.length) :
    MuLe V (inputBase + BitVec.ofNat 64 (8 * pos)) k (4 * (V.words.length - pos) + k) := by
  intro pos' hp' he
  have e : ∀ i, i ≤ V.words.length → (inputBase + BitVec.ofNat 64 (8 * i)).toNat = 0x10000000 + 8 * i :=
    fun i hi => by rw [toNat_add_ofNat (by unfold inputBase; simp; omega)]; rfl
  have := congrArg BitVec.toNat he
  rw [e pos hp, e pos' hp'] at this
  omega

/-- **Every head from the steps between them**: each head at measure `N` from every head below `N`. -/
theorem heads_of_steps {V : Ent} (hlen : V.words.length < 2 ^ 24)
    (s173 : ∀ N, (∀ m < N, HeadsB V m) → K173b V N) (s202 : ∀ N, (∀ m < N, HeadsB V m) → K202b V N)
    (s228 : ∀ N, (∀ m < N, HeadsB V m) → K228b V N) (s286 : ∀ N, (∀ m < N, HeadsB V m) → K286b V N) :
    K173 V ∧ K202 V ∧ K228 V ∧ K286 V := by
  have hall : ∀ N, HeadsB V N := fun N => by
    induction N using Nat.strong_induction_on with
    | _ N ih => exact ⟨s173 N ih, s202 N ih, s228 N ih, s286 N ih⟩
  refine ⟨fun h b bbs bst bop nph acc lv r M hC => ?_, fun h b bbs bst bop bpa nph npa q lv r M hC => ?_,
    fun h b bbs bst bop bpa bl nph npa q idx l w lv r M hC => ?_,
    fun h b bbs bst bop bpa bl bsb nph npa q idx leaf hs sacc lv r M hC => ?_⟩
  · obtain ⟨pos, hptr, -, hp, -⟩ := hC.reader
    exact (hall _).1 h b bbs bst bop nph acc lv r M ⟨hC, hptr ▸ muLe_of hlen hp⟩
  · obtain ⟨pos, hptr, -, hp, -⟩ := hC.reader
    exact (hall _).2.1 h b bbs bst bop bpa nph npa q lv r M ⟨hC, hptr ▸ muLe_of hlen hp⟩
  · obtain ⟨pos, ⟨hptr, -, hp, -⟩, -⟩ := hC.reader
    exact (hall _).2.2.1 h b bbs bst bop bpa bl nph npa q idx l w lv r M ⟨hC, hptr ▸ muLe_of hlen hp⟩
  · obtain ⟨pos, ⟨hptr, -, hp, -⟩, -⟩ := hC.reader
    exact (hall _).2.2.2 h b bbs bst bop bpa bl bsb nph npa q idx leaf hs sacc lv r M ⟨hC, hptr ▸ muLe_of hlen hp⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Main.heads_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms heads_of_steps

end Rv64mc.ProofF.Main
