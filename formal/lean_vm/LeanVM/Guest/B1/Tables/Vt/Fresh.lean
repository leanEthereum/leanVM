/-
  LeanVM.Guest.B1.Tables.Vt.Fresh

  `verify_tables`' first stream words: the four framework column values, the bytecode share and
  its first round's two coefficients, and the first round's challenge squeezed after them.
-/

module

public import LeanVM.Guest.B1.Tables.Vt.EvalsT
import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.B1.Common.Sponge
import Mathlib.Tactic.IntervalCases

/-!
# The bus's first stream words

The framework decomposition reads, in block order, the memory block's two values (push side), the
final memory and bytecode counts (pull side), each `fs_next` into the rate; a permutation takes
the four. The bytecode's share `S` and its first round's `c0`, `c2` follow, and the round's
challenge is the squeeze after them (a grind of `ROUND2_GRIND_BITS = 0` is no nonce).
`vt_fresh`: on a table's reader, from the token `fs0` naming `S0`, the seven words absorbed on
`S0`, then one squeeze; the token the squeeze writes names its state.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Absorbing -/

theorem fs_absorbAll_append (s : Fs) (l1 l2 : List E) (t : ℕ) :
    s.absorbAll (l1 ++ l2) t = (s.absorbAll l1 t).absorbAll l2 t := by
  simp [Fs.absorbAll, List.foldl_append]

theorem vt_absorbAll_full {s : Fs} (h : s.pend.length = 4) (x : E) (xs : List E) (t : ℕ) :
    s.absorbAll (x :: xs) t = (⟨s.perm, []⟩ : Fs).absorbAll (x :: xs) t := by
  have h1 : s.pend.length = rateScalars := by rw [h]; rfl
  have h2 : ¬ ([] : List (E × ℕ)).length = rateScalars := by simp [rateScalars]
  have e : s.absorb x t = (⟨s.perm, []⟩ : Fs).absorb x t := by
    simp only [Fs.absorb, h1, h2, ↓reduceIte, List.nil_append]
  exact (Fs.absorbAll_cons s x xs t).trans ((congrArg (fun s' ↦ Fs.absorbAll s' xs t) e).trans
    (Fs.absorbAll_cons _ x xs t).symm)

/-- Absorbing four scalars on a full queue: one permutation, the four waiting. -/
theorem vt_absorb_four (s : Fs) (hs : s.pend.length = 4) (a b c d : E) (t : ℕ) :
    s.absorbAll [a, b, c, d] t = ⟨s.perm, [a, b, c, d].map (·, t)⟩ := by
  rw [vt_absorbAll_full hs, absorbAll_short _ _ _ (by simp)]
  rfl

/-- The zeros of the padding run (`keccak_pad_run`'s two zeros). -/
theorem vt_zeros {rd : Reader} {σ : Val} (h : VtH rd σ) :
    σ (.n vtZ) = 0 ∧ σ (.n (vtZ + 1)) = 0 := by
  have z0 := h.atomAt 1327 (.const (.n vtZ) (word 0 0)) (by decide +kernel)
  have z1 := h.atomAt 1328 (.const (.n (vtZ + 1)) (word 0 0)) (by decide +kernel)
  simp only [Atom.Holds, word_zero] at z0 z1
  exact ⟨z0, z1⟩

/-- The message words of a permutation of four scalars, from their packed cells and the zero. -/
theorem vt_msgs4 {σ : Val} {b0 b1 b2 b3 z : ℕ} {t : ℕ} (hz : σ (.n z) = 0)
    (p0 : FsPackOk σ (.n b0) (b0 + 1) t) (p1 : FsPackOk σ (.n b1) (b1 + 1) t)
    (p2 : FsPackOk σ (.n b2) (b2 + 1) t) (p3 : FsPackOk σ (.n b3) (b3 + 1) t) :
    ([.n (b0 + 1), .n (b0 + 1 + 1), .n (b1 + 1), .n (b1 + 1 + 1), .n (b2 + 1), .n (b2 + 1 + 1),
      .n (b3 + 1), .n (b3 + 1 + 1), .n z] : List V).map σ =
      permMsgs ([σ (.n b0), σ (.n b1), σ (.n b2), σ (.n b3)].map (·, t)) := by
  have e0 := fsPackT_cells p0
  have e1 := fsPackT_cells p1
  have e2 := fsPackT_cells p2
  have e3 := fsPackT_cells p3
  rw [permMsgs_eq _ (by simp)]
  simp only [List.map_cons, List.map_nil, pendCells, List.flatMap_cons, List.flatMap_nil,
    List.length_cons, List.length_nil, hz, ← e0, ← e1, ← e2, ← e3]
  rfl

/-- The message words of a permutation of three scalars (`permIns 3`), from their packed cells and
the two zeros. -/
theorem vt_msgs3 {σ : Val} {b0 b1 b2 z : ℕ} {t : ℕ} (hz : σ (.n z) = 0) (hz1 : σ (.n (z + 1)) = 0)
    (p0 : FsPackOk σ (.n b0) (b0 + 1) t) (p1 : FsPackOk σ (.n b1) (b1 + 1) t)
    (p2 : FsPackOk σ (.n b2) (b2 + 1) t) :
    ([.n (b0 + 1), .n (b0 + 1 + 1), .n (b1 + 1), .n (b1 + 1 + 1), .n (b2 + 1), .n (b2 + 1 + 1),
      .n z, .n (z + 1), .n z] : List V).map σ =
      permMsgs ([σ (.n b0), σ (.n b1), σ (.n b2)].map (·, t)) := by
  have e0 := fsPackT_cells p0
  have e1 := fsPackT_cells p1
  have e2 := fsPackT_cells p2
  rw [permMsgs_eq _ (by simp)]
  simp only [List.map_cons, List.map_nil, pendCells, List.flatMap_cons, List.flatMap_nil,
    List.length_cons, List.length_nil, hz, hz1, ← e0, ← e1, ← e2]
  rfl

/-! ## The first words -/

/-- The seven words, in their stream order: the memory's two values, the final memory and bytecode
counts, the bytecode share, its first round's `c0` and `c2`. -/
def vtFreshWords (σ : Val) : List E :=
  [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")),
    σ (.n (val% «verify_tables» "x@3")), σ (.n (val% «verify_tables» "x@4")),
    σ (.n (val% «verify_tables» "x@5")), σ (.n (val% «verify_tables» "x@6")),
    σ (.n (val% «verify_tables» "x@7"))]

/-- The carried sponge after them, from the state `S0`. -/
def vtFreshFs (S0 : KeccakState) (σ : Val) : Fs :=
  (⟨S0, []⟩ : Fs).absorbAll (vtFreshWords σ) dsObserve

/-- **The bus's first stream words** and the bytecode sumcheck's first challenge, on a table's
reader from the token `fs0` naming `S0`: the next token names the state after the squeeze; the
copies of the share and the first round's coefficients the round reads. -/
theorem vt_fresh {rd : Reader} (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {σ : Val}
    (h : VtH rd σ) {S0 : KeccakState} (ht : rd.TokenOf (σ (.n (val% «verify_tables» "fs0"))) S0) :
    ReadsAt rd (σ (.n (val% «verify_tables» "cursor@1"))) (vtFreshWords σ) ∧
      σ (.n (val% «verify_tables» "nxt[0]@2")) = (vtFreshFs S0 σ).squeeze.1 ∧
      rd.TokenOf (σ (.n (val% «verify_tables» "nxt[2]@2"))) (vtFreshFs S0 σ).squeeze.2.state ∧
      σ (.n (val% «verify_tables» "bc_msg[0]")) = σ (.n (val% «verify_tables» "x@5")) ∧
      σ (.n (val% «verify_tables» "bc_msg[1]")) = σ (.n (val% «verify_tables» "x@6")) ∧
      σ (.n (val% «verify_tables» "bc_msg[2]")) = σ (.n (val% «verify_tables» "x@7")) := by
  obtain ⟨_, f0⟩ := h.sliceAt 741 (fsNextT (.n (val% «verify_tables» "cursor@1")) 0 (val% «verify_tables» "x@1")) (by decide +kernel)
  obtain ⟨_, f1⟩ := h.sliceAt 746 (fsNextT (.n (val% «verify_tables» "cursor@1")) 1 (val% «verify_tables» "x@2")) (by decide +kernel)
  obtain ⟨_, f2⟩ := h.sliceAt 1022 (fsNextT (.n (val% «verify_tables» "cursor@1")) 2 (val% «verify_tables» "x@3")) (by decide +kernel)
  obtain ⟨_, f3⟩ := h.sliceAt 1037 (fsNextT (.n (val% «verify_tables» "cursor@1")) 3 (val% «verify_tables» "x@4")) (by decide +kernel)
  obtain ⟨_, f4⟩ := h.sliceAt 1330 (fsNextT (.n (val% «verify_tables» "cursor@1")) 4 (val% «verify_tables» "x@5")) (by decide +kernel)
  obtain ⟨_, f5⟩ := h.sliceAt 1334 (fsNextT (.n (val% «verify_tables» "cursor@1")) 5 (val% «verify_tables» "x@6")) (by decide +kernel)
  obtain ⟨_, f6⟩ := h.sliceAt 1338 (fsNextT (.n (val% «verify_tables» "cursor@1")) 6 (val% «verify_tables» "x@7")) (by decide +kernel)
  rw [holds_fsNextT] at f0 f1 f2 f3 f4 f5 f6
  obtain ⟨⟨l0, p0⟩, -⟩ := f0
  obtain ⟨⟨l1, p1⟩, -⟩ := f1
  obtain ⟨⟨l2, p2⟩, -⟩ := f2
  obtain ⟨⟨l3, p3⟩, -⟩ := f3
  obtain ⟨⟨l4, p4⟩, -⟩ := f4
  obtain ⟨⟨l5, p5⟩, -⟩ := f5
  obtain ⟨⟨l6, p6⟩, -⟩ := f6
  have d5 := h.atomAt 1333 (.copy (.n (val% «verify_tables» "bc_msg[0]")) (.n (val% «verify_tables» "x@5"))) (by decide +kernel)
  have d6 := h.atomAt 1337 (.copy (.n (val% «verify_tables» "bc_msg[1]")) (.n (val% «verify_tables» "x@6"))) (by decide +kernel)
  have d7 := h.atomAt 1341 (.copy (.n (val% «verify_tables» "bc_msg[2]")) (.n (val% «verify_tables» "x@7"))) (by decide +kernel)
  simp only [Atom.Holds] at d5 d6 d7
  obtain ⟨hz, hz1⟩ := vt_zeros h
  -- the two permutations
  obtain ⟨_, k1⟩ := h.sliceAt 1329 [permA [.n ((val% «verify_tables» "x@1") + 1), .n ((val% «verify_tables» "x@1") + 1 + 1),
    .n ((val% «verify_tables» "x@2") + 1), .n ((val% «verify_tables» "x@2") + 1 + 1), .n ((val% «verify_tables» "x@3") + 1),
    .n ((val% «verify_tables» "x@3") + 1 + 1), .n ((val% «verify_tables» "x@4") + 1), .n ((val% «verify_tables» "x@4") + 1 + 1), .n vtZ]
    (.n (val% «verify_tables» "fs0")) [.n (val% «verify_tables» "nxt[0]@1"), .n (val% «verify_tables» "nxt[1]@1"),
    .n (val% «verify_tables» "nxt[2]@1")]] (by decide +kernel)
  obtain ⟨_, k2⟩ := h.sliceAt 1342 [permA [.n ((val% «verify_tables» "x@5") + 1), .n ((val% «verify_tables» "x@5") + 1 + 1),
    .n ((val% «verify_tables» "x@6") + 1), .n ((val% «verify_tables» "x@6") + 1 + 1), .n ((val% «verify_tables» "x@7") + 1),
    .n ((val% «verify_tables» "x@7") + 1 + 1), .n vtZ, .n (vtZ + 1), .n vtZ]
    (.n (val% «verify_tables» "nxt[2]@1")) [.n (val% «verify_tables» "nxt[0]@2"), .n (val% «verify_tables» "nxt[1]@2"),
    .n (val% «verify_tables» "nxt[2]@2")]] (by decide +kernel)
  rw [holds_permA (by rfl), vt_msgs4 hz p0 p1 p2 p3] at k1
  rw [holds_permA (by rfl), vt_msgs3 hz hz1 p4 p5 p6] at k2
  obtain ⟨k1, -⟩ := k1
  obtain ⟨k2, -⟩ := k2
  set s1 : Fs := ⟨S0, [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")),
    σ (.n (val% «verify_tables» "x@3")), σ (.n (val% «verify_tables» "x@4"))].map (·, dsObserve)⟩ with hs1
  obtain ⟨-, -, t1⟩ := k1.sound (s := s1) hf hrows (by simp [hs1]) ht
  set s2 : Fs := ⟨s1.perm, [σ (.n (val% «verify_tables» "x@5")), σ (.n (val% «verify_tables» "x@6")),
    σ (.n (val% «verify_tables» "x@7"))].map (·, dsObserve)⟩ with hs2
  obtain ⟨c2, t2, -⟩ := k2.squeeze (s := s2) hf hrows (by simp [hs2]) t1
  have hF : vtFreshFs S0 σ = s2 := by
    rw [vtFreshFs, show vtFreshWords σ = [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")),
        σ (.n (val% «verify_tables» "x@3")), σ (.n (val% «verify_tables» "x@4"))] ++
        [σ (.n (val% «verify_tables» "x@5")), σ (.n (val% «verify_tables» "x@6")),
        σ (.n (val% «verify_tables» "x@7"))] from rfl,
      fs_absorbAll_append, absorbAll_short ⟨S0, []⟩ _ _ (by simp), vt_absorbAll_full (by simp),
      absorbAll_short _ _ _ (by simp)]
    simp only [List.nil_append, hs2, hs1]
  refine ⟨fun k hk => ?_, by rw [hF]; exact c2, by rw [hF]; exact t2, d5, d6, d7⟩
  simp only [vtFreshWords, List.length_cons, List.length_nil] at hk
  interval_cases k
  · exact l0
  · exact l1
  · exact l2
  · exact l3
  · exact l4
  · exact l5
  · exact l6

end
end LeanVM.Guest.B1.Tables
