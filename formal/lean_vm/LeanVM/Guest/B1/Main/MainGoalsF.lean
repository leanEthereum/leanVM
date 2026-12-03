/-
  LeanVM.Guest.B1.Main.MainGoalsF

  `main`'s first callees on an honest run: the loops writing the hinted claims (`main_loop0`,
  `main_loop1`), the claim lists' cells and bytes, and `main`'s honest buffers.
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.B1.Main.MainGoals
public import LeanVM.Guest.B1.Main.KidCoverAt
public import LeanVM.Guest.B1.Digest.ClaimListAt
public import LeanVM.Guest.Limits
public import LeanVM.Protocol.Verifier.Load
public import LeanVM.Guest.Batch.Node
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Memory.Uniform
public import LeanVM.Guest.B1.Digest.LoopComplete
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Digest.Lists

/-!
# `main`'s first loops, checked

`main_loop0`, `main_loop1` write the hinted duplicate signature claims: each block is
atoms and one heap hint, no load. `mfLoop_pure`: the two place nothing and call only each other.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1.Digest

@[expose] public section

set_option maxRecDepth 100000 in
theorem mfL1_idx : coreProgram.find? fn_idx% «main_loop0» = some (coreProgram.getD idx% «main_loop0» default) :=
  find_of_idx

set_option maxRecDepth 100000 in
theorem mfL2_idx : coreProgram.find? fn_idx% «main_loop1» = some (coreProgram.getD idx% «main_loop1» default) :=
  find_of_idx

set_option maxRecDepth 100000 in
theorem mfL1_shape : loopShapeF (coreProgram.getD idx% «main_loop0» default) fn_idx% «main_loop0» =
    true := by decide +kernel

set_option maxRecDepth 100000 in
theorem mfL2_shape : loopShapeF (coreProgram.getD idx% «main_loop1» default) fn_idx% «main_loop1» =
    true := by decide +kernel

/-- `main`'s first two loops. -/
def mfLoopSet : List FnId := [fn_idx% «main_loop0», fn_idx% «main_loop1»]

/-- Every member of `mfLoopSet` places nothing and calls members only. -/
noncomputable def mfLoopOk : Bool :=
  mfLoopSet.all fun g => match coreProgram.find? g with
    | some fn => Stmt.pureList mfLoopSet fn.body
    | none => true

set_option maxRecDepth 100000 in
theorem mfLoop_ok : mfLoopOk = true := by decide +kernel

theorem mfLoop_pure : coreProgram.PureIn mfLoopSet := by
  intro g hg fn hf
  have h := List.all_eq_true.mp mfLoop_ok g hg
  rw [hf] at h
  exact h

end
end LeanVM.Guest.B1.Main

/-!
# `main`'s first callees on an honest run

* `mfL1_rel`, `mfL2_rel`: the loops are atoms and a heap hint, so they hold on every memory
  (`loopF_complete` at an explicit valuation of each block);
* the claim tables' cells' (`claimCells`) bytes are the bytes the Spec's list digest hashes (`mf_xmss_digest`, `mf_sphincs_digest`);
* `mf_reads`: buffer `i` of `hLmain` holds `hOwn`'s list `i`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1.Digest
open LeanVM.Guest.Hints (claimCells cellsOfBytes cellOfBytes)
open LeanVM.Guest.B1 (CompleteAtD Returns bufL completeAt_of_rel_pureD)

@[expose] public section

/-! ## The loops -/

/-- `main_loop0`'s and `main_loop1`'s valuation at the counter `x`, the end `N`, the table `a` and
the
declared count's `b`. -/
def mfσ1 (x N a b : E) : Val :=
  B1.Val.ofArgs [x, N, a, b, b * x, b * x * (b * x), b * x * (b * x) * (b * x * (b * x)),
    a * (b * x * (b * x) * (b * x * (b * x))), word 2 0, x * word 2 0, x * word 2 0 + N,
    word 2 0, x * word 2 0]

theorem mfL1_rel (rd : Reader) (a b : E) {m : ℕ} (hm : m ≠ 0) :
    coreProgram.Rel rd fn_idx% «main_loop0» [1, gen ^ m, a, b] [] := by
  have hf := mfL1_idx
  have hblk : ∀ j < m, LoopBlock rd (coreProgram.getD idx% «main_loop0» default) (gen ^ j) (gen ^
      m) [a, b] := by
    intro j _
    refine ⟨mfσ1 (gen ^ j) (gen ^ m) a b, rfl, ?_⟩
    rw [show loopPre (coreProgram.getD idx% «main_loop0» default) = (core% «main_loop0» body).take
        10 from rfl]
    intro t ht
    simp only [core_eq% «main_loop0» body, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact And.intro rfl trivial | exact And.intro trivial trivial
  have h := loopF_complete hf mfL1_shape rfl hblk 0 (by omega)
  rwa [pow_zero] at h

theorem mfL2_rel (rd : Reader) (a b : E) {m : ℕ} (hm : m ≠ 0) :
    coreProgram.Rel rd fn_idx% «main_loop1» [1, gen ^ m, a, b] [] := by
  have hf := mfL2_idx
  have hblk : ∀ j < m, LoopBlock rd (coreProgram.getD idx% «main_loop1» default) (gen ^ j) (gen ^
      m) [a, b] := by
    intro j _
    refine ⟨mfσ1 (gen ^ j) (gen ^ m) a b, rfl, ?_⟩
    rw [show loopPre (coreProgram.getD idx% «main_loop1» default) = (core% «main_loop1» body).take
        10 from rfl]
    intro t ht
    simp only [core_eq% «main_loop1» body, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact And.intro rfl trivial | exact And.intro trivial trivial
  have h := loopF_complete hf mfL2_shape rfl hblk 0 (by omega)
  rwa [pow_zero] at h

/-! ## Cells and bytes -/

theorem mf_lane_ofLane (w : UInt64) : K.lane (K.ofLane w) = w := rfl

/-- A cell read off 16 bytes has them as its bytes. -/
theorem mf_cellBytes_ofBytes {b : List UInt8} (h : 16 ≤ b.length) :
    cellBytes (cellOfBytes b) = b.take 16 := by
  simp only [cellBytes, cellOfBytes, limb_ofLimbs, Matrix.cons_val_zero, Matrix.cons_val_one,
    K.toBytes, kOfBytes, mf_lane_ofLane]
  rw [wordBytes_laneOfBytes (by omega), wordBytes_laneOfBytes (by simp; omega),
    ← List.take_add]

theorem mf_cellsBytes_aux : ∀ (n : ℕ) (b : List UInt8), b.length = 16 * n →
    ((List.range n).map fun i => cellOfBytes (b.drop (16 * i))).flatMap cellBytes = b
  | 0, b, h => by simp_all
  | n + 1, b, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons, List.map_map]
    have e : ((fun i => cellOfBytes (b.drop (16 * i))) ∘ Nat.succ) =
        fun i => cellOfBytes ((b.drop 16).drop (16 * i)) := by
      funext i
      simp only [Function.comp, List.drop_drop]
      congr 2
      omega
    rw [e, mf_cellsBytes_aux n (b.drop 16) (by simp; omega), Nat.mul_zero, List.drop_zero,
      mf_cellBytes_ofBytes (by omega), List.take_append_drop]

/-- **Bytes of a multiple of 16 are the bytes of their cells.** -/
theorem mf_cellsBytes_ofBytes {b : List UInt8} {n : ℕ} (h : b.length = 16 * n) :
    cellsBytes (cellsOfBytes b) = b := by
  unfold cellsOfBytes cellsBytes
  rw [h, Nat.mul_div_cancel_left _ (by omega)]
  exact mf_cellsBytes_aux n b h

theorem mf_cellsBytes_flatMap {α : Type} (l : List α) (f : α → List E) :
    cellsBytes (l.flatMap f) = l.flatMap fun a => cellsBytes (f a) := by
  simp only [cellsBytes, List.flatMap_assoc]

theorem mf_length_flatMap {α : Type} {k : ℕ} (f : α → List E) (hf : ∀ a, (f a).length = k) :
    ∀ l : List α, (l.flatMap f).length = k * l.length
  | [] => by simp
  | a :: l => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hf,
      mf_length_flatMap f hf l, Nat.mul_add, Nat.mul_one]
    omega

/-! ### The signature claims -/

theorem mf_claimBytes_length (r p : BitVec 128) (m : BitVec 256) : (claimBytesOf r p m).length = 64 := by
  simp [claimBytesOf, HashSig.littleEndianBytes]

theorem mf_claimCells_length (r p : BitVec 128) (m : BitVec 256) : (claimCells r p m).length = 4 := by
  simp [claimCells, cellsOfBytes, mf_claimBytes_length]

theorem mf_claimCells_bytes (r p : BitVec 128) (m : BitVec 256) :
    cellsBytes (claimCells r p m) = claimBytesOf r p m :=
  mf_cellsBytes_ofBytes (n := 4) (by rw [mf_claimBytes_length])

/-- **The leanXMSS list's digest is its cells'.** -/
theorem mf_xmss_digest (l : List LeanXmssClaim) :
    claimListDigest HashSig.PublicKey.toBytes l = keccak256 (cellsBytes (l.flatMap fun c => claimCells c.1.root c.1.parameter c.2)) := by
  rw [claimListDigest, claimListPreimage, mf_cellsBytes_flatMap]
  congr 2
  funext c
  exact (mf_claimCells_bytes _ _ _).symm

/-- **The leanSPHINCS list's digest is its cells'.** -/
theorem mf_sphincs_digest (l : List LeanSphincsClaim) :
    claimListDigest Sphincs.PublicKey.toBytes l =
      keccak256 (cellsBytes (l.flatMap fun c => claimCells c.1.publicSeed c.1.root c.2)) := by
  rw [claimListDigest, claimListPreimage, mf_cellsBytes_flatMap]
  congr 2
  funext c
  exact (mf_claimCells_bytes _ _ _).symm

/-! ## `main`'s buffers -/

theorem mf_mem_bufL : ∀ (b : ℕ) (sizes : List ℕ) (cs : List (List E)) (i : ℕ),
    i < sizes.length → i < cs.length →
      ((Memory.bases b sizes).getD i 0, cs.getD i []) ∈ bufL b sizes cs
  | _, [], _, _, h, _ => absurd h (by simp)
  | _, _ :: _, [], _, _, h => absurd h (by simp)
  | b, s :: ss, c :: cs, 0, _, _ => by simp [bufL, Memory.bases]
  | b, s :: ss, c :: cs, i + 1, h1, h2 => by
    have := mf_mem_bufL (b + s) ss cs i (by simpa using h1) (by simpa using h2)
    simp only [bufL, Memory.bases, List.zip_cons_cons, List.getD_cons_succ, List.mem_cons] at this ⊢
    exact Or.inr this

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (iv : Digest256) (s : NodeStatement)
  (w : NodeWitness)

/-- `main`'s buffer `i`'s first word. -/
abbrev mfB (i : ℕ) : ℕ := (Memory.bases (fp + fs fn_idx% «main») (mSizes (hData iv s w))).getD i 0

theorem mf_mem {i : ℕ} (hi : i < 10) :
    (mfB fs fp iv s w i, (hOwn iv s w).getD i []) ∈ bufL (fp + fs fn_idx% «main») (mSizes (hData iv s w))
      (hOwn iv s w) :=
  mf_mem_bufL _ _ _ i (by simp only [mSizes, List.length_cons, List.length_nil]; omega)
    (by simp only [hOwn, List.length_cons, List.length_nil]; omega)

/-- **Buffer `i` holds `main`'s honest words.** -/
theorem mf_reads {rd : Reader} (h : MemL rd (hLmain fs fp iv s w)) {i : ℕ} (hi : i < 10) :
    ReadsAt rd (gen ^ mfB fs fp iv s w i) ((hOwn iv s w).getD i []) :=
  Da.reads_of_memL (memL_append.mp h).1 (mf_mem fs fp iv s w hi)

end
end LeanVM.Guest.B1.Main
