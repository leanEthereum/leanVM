/-
  LeanVM.Compiler.Sound.Slices

  The emission of a placed function against its bytecode, slice by slice.
-/

module

public import LeanVM.Compiler.Sound.Fills
public import LeanVM.Compiler.Assemble
public import LeanVM.Core.Code

/-!
# Emission, slice by slice

A placed function's code is `blockOps body 0`, resolved (`Sound/Ops.lean`), and the jump table slots it fills are
`blockFills`. For a large function neither is one kernel evaluation: its body is written as slices (runs of statements,
and runs of the arms of a `match`), and the kernel checks each against the bytecode from the slice's first instruction.

`BlockAt R f cs b q n fl` says that the block `b`, placed at instruction `q` of the function `f`, has `n` instructions,
that resolved by `R` they are those of the code `cs` (in chunks) from `q` on, and that it fills the slots `fl`; `ArmsAt`
and `StagesAt` say it of a run of arms and of a run of stages. The equation of the code is `codeFrom cs q = … ++
codeFrom cs (q + n)`, so slices join by associativity (`BlockAt.cons`, `ArmsAt.cons`, `StagesAt.cons`), and
`BlockAt.chain` makes a chain of `match`es a statement. `codeAt` is `codeFrom` as the kernel evaluates it, unfolding the
chunks from `q` only.
-/

namespace LeanVM.Compiler

open LeanVM.Core LeanVM.Semantics

@[expose] public section

/-- The jump table slots `fl` of the function `f`, each `(slot, instruction)`. -/
def fillsAt (f : FnId) (fl : List (Nat × Nat)) : List Fill := fl.map fun x => (x.1, KVal.at f x.2)

theorem fillsAt_append (f : FnId) (a b : List (Nat × Nat)) : fillsAt f (a ++ b) = fillsAt f a ++ fillsAt f b :=
  List.map_append

/-- The code `cs`, in chunks, from instruction `q` on. -/
def codeFrom (cs : List (List OffsetInstruction)) (q : Nat) : List OffsetInstruction := cs.flatten.drop q

/-- `codeFrom`, reading the chunks from `q`'s on only (`codeAt_eq`). -/
def codeAt (cs : List (List OffsetInstruction)) (q : Nat) : List OffsetInstruction :=
  ((cs.drop (Nat.div q 2048)).flatten).drop (Nat.mod q 2048)

theorem drop_chunks : ∀ (cs : List (List OffsetInstruction)) (n c : Nat), Core.chunked chunkSize cs n = true →
    c * chunkSize ≤ n → (cs.drop c).flatten = cs.flatten.drop (c * chunkSize)
  | cs, _, 0, _, _ => by simp
  | [], _, _ + 1, _, _ => by simp
  | x :: cs, n, c + 1, h, hc => by
      have hs : chunkSize = 2048 := rfl
      rw [Nat.succ_mul] at hc ⊢
      unfold Core.chunked at h
      split at h
      · next hn =>
          simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
          obtain ⟨rfl, hx⟩ := h
          simp only [List.drop_succ_cons, List.drop_nil, List.flatten_nil, List.flatten_cons, List.append_nil]
          exact (List.drop_eq_nil_of_le (by omega)).symm
      · next hn =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [List.drop_succ_cons, drop_chunks cs (n - chunkSize) c h.2 (by omega), List.flatten_cons,
            Nat.add_comm, ← List.drop_drop, ← h.1, List.drop_left]

/-- **`codeAt` is `codeFrom`** on well-chunked code. -/
theorem codeAt_eq {cs : List (List OffsetInstruction)} {n q : Nat} (h : Core.chunked chunkSize cs n = true)
    (hq : q ≤ n) : codeAt cs q = codeFrom cs q := by
  have hs : chunkSize = 2048 := rfl
  unfold codeAt codeFrom
  rw [show Nat.div q 2048 = q / 2048 from rfl, show Nat.mod q 2048 = q % 2048 from rfl,
    drop_chunks cs n (q / 2048) h (by rw [hs]; omega), List.drop_drop, hs]
  congr 1
  omega

section

variable (R : LOp → OffsetInstruction) (f : FnId) (cs : List (List OffsetInstruction))

/-- The block `b` at instruction `q`: its `n` instructions are the code's, and it fills the slots `fl`. -/
structure BlockAt (b : List PStmt) (q n : Nat) (fl : List (Nat × Nat)) : Prop where
  ops : (blockOps b q).map R ++ codeFrom cs (q + n) = codeFrom cs q
  size : blockSize b = n
  fills : blockFills f b q = fillsAt f fl

/-- The arms `as` at instruction `q`, the first being arm `j` of the `match` whose table is at `first`. -/
structure ArmsAt (first : Nat) (as : List (List PStmt)) (j q m n : Nat) (fl : List (Nat × Nat)) : Prop where
  ops : (armsOps as q).map R ++ codeFrom cs (q + n) = codeFrom cs q
  len : as.length = m
  size : armsSize as = n
  fills : armsFills f first as j q = fillsAt f fl

/-- The stages `ss` at instruction `q`, whose tables are at `firsts`. -/
structure StagesAt (firsts : List Nat) (ss : List (List (List PStmt))) (q n : Nat) (fl : List (Nat × Nat)) : Prop where
  ops : (stagesOps ss q).map R ++ codeFrom cs (q + n) = codeFrom cs q
  size : stagesSize ss = n
  fills : stagesFills f firsts ss q = fillsAt f fl

end

/-! ## Joining runs -/

theorem armsSize_append : ∀ (a b : List (List PStmt)), armsSize (a ++ b) = armsSize a + armsSize b
  | [], b => by simp [armsSize]
  | x :: a, b => by simp [armsSize, armsSize_append a b, Nat.add_assoc]

theorem blockOps_append : ∀ (a b : List PStmt) (q : Nat),
    blockOps (a ++ b) q = blockOps a q ++ blockOps b (q + blockSize a)
  | [], b, q => by simp [blockOps, blockSize]
  | s :: a, b, q => by simp [blockOps, blockSize, blockOps_append a b, Nat.add_assoc]

theorem armsOps_append : ∀ (a b : List (List PStmt)) (q : Nat),
    armsOps (a ++ b) q = armsOps a q ++ armsOps b (q + armsSize a)
  | [], b, q => by simp [armsOps, armsSize]
  | x :: a, b, q => by simp [armsOps, armsSize, armsOps_append a b, Nat.add_assoc]

theorem armsFills_append (f : FnId) (first : Nat) : ∀ (a b : List (List PStmt)) (j q : Nat),
    armsFills f first (a ++ b) j q =
      armsFills f first a j q ++ armsFills f first b (j + a.length) (q + armsSize a)
  | [], b, j, q => by simp [armsFills, armsSize]
  | x :: a, b, j, q => by
      simp [armsFills, armsSize, armsFills_append f first a b, Nat.add_assoc, Nat.add_comm 1]

variable {R : LOp → OffsetInstruction} {f : FnId} {cs : List (List OffsetInstruction)}

theorem BlockAt.nil (q : Nat) : BlockAt R f cs (flatR []) q 0 [] :=
  ⟨rfl, rfl, rfl⟩

theorem BlockAt.cons {b : List PStmt} {bs : List (List PStmt)} {q q' n n' : Nat} {fl fl' : List (Nat × Nat)}
    (h : BlockAt R f cs b q n fl) (hq : q + n = q') (h' : BlockAt R f cs (flatR bs) q' n' fl') :
    BlockAt R f cs (flatR (b :: bs)) q (n + n') (fl ++ fl') := by
  subst hq
  have e : flatR (b :: bs) = b ++ flatR bs := by simp only [flatR_eq, List.flatten_cons]
  rw [e]
  refine ⟨?_, by rw [blockSize_append, h.size, h'.size], ?_⟩
  · rw [blockOps_append, h.size, List.map_append, List.append_assoc, ← Nat.add_assoc, h'.ops, h.ops]
  · rw [blockFills_append, h.size, h.fills, h'.fills, fillsAt_append]

theorem ArmsAt.nil {first : Nat} (j q : Nat) : ArmsAt R f cs first (flatR []) j q 0 0 [] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem ArmsAt.cons {first : Nat} {a : List (List PStmt)} {as : List (List (List PStmt))}
    {j j' q q' m m' n n' : Nat} {fl fl' : List (Nat × Nat)} (h : ArmsAt R f cs first a j q m n fl)
    (hj : j + m = j') (hq : q + n = q') (h' : ArmsAt R f cs first (flatR as) j' q' m' n' fl') :
    ArmsAt R f cs first (flatR (a :: as)) j q (m + m') (n + n') (fl ++ fl') := by
  subst hq hj
  have e : flatR (a :: as) = a ++ flatR as := by simp only [flatR_eq, List.flatten_cons]
  rw [e]
  refine ⟨?_, by rw [List.length_append, h.len, h'.len], by rw [armsSize_append, h.size, h'.size], ?_⟩
  · rw [armsOps_append, h.size, List.map_append, List.append_assoc, ← Nat.add_assoc, h'.ops, h.ops]
  · rw [armsFills_append, h.size, h.len, h.fills, h'.fills, fillsAt_append]

theorem StagesAt.nil {firsts : List Nat} (q : Nat) : StagesAt R f cs firsts [] q 0 [] :=
  ⟨rfl, rfl, rfl⟩

theorem StagesAt.cons {first : Nat} {firsts : List Nat} {s : List (List PStmt)} {ss : List (List (List PStmt))}
    {q q' m n n' : Nat} {fl fl' : List (Nat × Nat)} (h : ArmsAt R f cs first s 0 q m n fl) (hq : q + n = q')
    (h' : StagesAt R f cs firsts ss q' n' fl') :
    StagesAt R f cs (first :: firsts) (s :: ss) q (n + n') (fl ++ fl') := by
  subst hq
  refine ⟨?_, by rw [stagesSize, h.size, h'.size], ?_⟩
  · rw [stagesOps, h.size, List.map_append, List.append_assoc, ← Nat.add_assoc, h'.ops, h.ops]
  · rw [stagesFills, h.size, List.headD_cons, List.tail_cons, h.fills, h'.fills, fillsAt_append]

/-- **A chain of `match`es**, from its three first instructions and its stages. -/
theorem BlockAt.chain {hints : List LHint} {join x entry one sfp : Cell} {first : Nat} {firsts : List Nat}
    {ss : List (List (List PStmt))} {q q' n : Nat} {fl : List (Nat × Nat)}
    (hhead : [R (.set join (.local (q' + n))), R (.slot x first entry), R (.jump one entry sfp)] ++ codeFrom cs q' =
      codeFrom cs q)
    (hq : q + 3 = q') (h : StagesAt R f cs (first :: firsts) ss q' n fl) :
    BlockAt R f cs [.chain hints join x entry one sfp (first :: firsts) ss] q (3 + n) fl := by
  subst hq
  refine ⟨?_, by simp [blockSize, stmtSize, h.size], ?_⟩
  · rw [← hhead, ← h.ops]
    simp [blockOps, stmtOps, h.size, Nat.add_assoc]
  · simp [blockFills, stmtFills, h.fills]

theorem forall_mem_flatR_cons {α : Type} {P : α → Prop} {a : List α} {as : List (List α)} (h : ∀ x ∈ a, P x)
    (h' : ∀ x ∈ flatR as, P x) : ∀ x ∈ flatR (a :: as), P x := by
  have e : flatR (a :: as) = a ++ flatR as := by simp only [flatR_eq, List.flatten_cons]
  rw [e]
  exact List.forall_mem_append.2 ⟨h, h'⟩

/-! ## From the kernel's equations -/

section

variable {count : Nat} (hcs : Core.chunked chunkSize cs count = true)

include hcs

theorem BlockAt.of_codeAt {b : List PStmt} {q q' n : Nat} {fl : List (Nat × Nat)}
    (hops : (blockOps b q).map R ++ codeAt cs q' = codeAt cs q) (hsize : blockSize b = n)
    (hfills : blockFills f b q = fillsAt f fl) (hq : q + n = q') (hc : Nat.ble q' count = true) :
    BlockAt R f cs b q n fl := by
  have hc := Nat.le_of_ble_eq_true hc
  subst hq
  refine ⟨?_, hsize, hfills⟩
  rwa [codeAt_eq hcs hc, codeAt_eq hcs (Nat.le_trans (Nat.le_add_right _ _) hc)] at hops

theorem ArmsAt.of_codeAt {first : Nat} {as : List (List PStmt)} {j q q' m n : Nat} {fl : List (Nat × Nat)}
    (hops : (armsOps as q).map R ++ codeAt cs q' = codeAt cs q) (hlen : as.length = m) (hsize : armsSize as = n)
    (hfills : armsFills f first as j q = fillsAt f fl) (hq : q + n = q') (hc : Nat.ble q' count = true) :
    ArmsAt R f cs first as j q m n fl := by
  have hc := Nat.le_of_ble_eq_true hc
  subst hq
  refine ⟨?_, hlen, hsize, hfills⟩
  rwa [codeAt_eq hcs hc, codeAt_eq hcs (Nat.le_trans (Nat.le_add_right _ _) hc)] at hops

theorem codeAt_head {a : List OffsetInstruction} {q q' : Nat} (h : a ++ codeAt cs q' = codeAt cs q)
    (hq : q + 3 = q') (hc : Nat.ble q' count = true) : a ++ codeFrom cs q' = codeFrom cs q := by
  have hc := Nat.le_of_ble_eq_true hc
  rwa [codeAt_eq hcs hc, codeAt_eq hcs (by omega)] at h

/-- **A function's emission from its slices**: the whole body's instructions are the code. -/
theorem BlockAt.whole {b : List PStmt} {n : Nat} {fl : List (Nat × Nat)} (h : BlockAt R f cs b 0 n fl)
    (hn : n = count) : (blockOps b 0).map R = cs.flatten ∧ blockFills f b 0 = fillsAt f fl := by
  subst hn
  refine ⟨?_, h.fills⟩
  have h0 := h.ops
  rw [Nat.zero_add, codeFrom, codeFrom, List.drop_zero,
    List.drop_eq_nil_of_le (Nat.le_of_eq (chunked_spec (by decide) hcs).1), List.append_nil] at h0
  exact h0

end

end
end LeanVM.Compiler
