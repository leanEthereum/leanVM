module

public import ProverAsm.Layout.FillJob.Block.Reads

/-!
# The fills' block closures: a row of six `u32`s

`Xrow`, `Drow` and `Jrow` are 24 bytes, six `u32`s (`U6At`): the row read in memories that agree on its bytes
(`U6At.agree`), and from memory restricted to the bytes `R` (`U6At.of_restrictTo`).
-/

namespace ProverAsm.Layout.FillJob.Block

open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Contract.Layout

@[expose] public section

/-- Six `u32`s at `a`. -/
def U6At (d : DataMem) (a : BitVec 64) (x0 x1 x2 x3 x4 x5 : Nat) : Prop :=
  U32At d a x0 ∧ U32At d (off a 4) x1 ∧ U32At d (off a 8) x2 ∧ U32At d (off a 12) x3 ∧ U32At d (off a 16) x4 ∧
    U32At d (off a 20) x5

variable {d d' : DataMem} {a : BitVec 64} {x0 x1 x2 x3 x4 x5 : Nat}

theorem off_add_ofNat (a : BitVec 64) (o i : Nat) : off a o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **Six `u32`s in memories that agree on their 24 bytes.** -/
theorem U6At.agree (h : U6At d a x0 x1 x2 x3 x4 x5)
    (hag : ∀ i < 24, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    U6At d' a x0 x1 x2 x3 x4 x5 := by
  obtain ⟨h0, h4, h8, h12, h16, h20⟩ := h
  have hag' : ∀ o, o ≤ 20 → ∀ i < 4, d'.get? (off a o + BitVec.ofNat 64 i) = d.get? (off a o + BitVec.ofNat 64 i) :=
    fun o ho i hi => by rw [off_add_ofNat]; exact hag _ (by omega)
  exact ⟨wordAt_agree h0 fun i hi => hag i (by omega), wordAt_agree h4 (hag' 4 (by omega)),
    wordAt_agree h8 (hag' 8 (by omega)), wordAt_agree h12 (hag' 12 (by omega)),
    wordAt_agree h16 (hag' 16 (by omega)), wordAt_agree h20 (hag' 20 (by omega))⟩

/-- **Six `u32`s in memory restricted to `R`**: in memory, their bytes bytes of `R`. -/
theorem U6At.of_restrictTo {R : BitVec 64 → Prop} (h : U6At (restrictTo d R) a x0 x1 x2 x3 x4 x5) :
    U6At d a x0 x1 x2 x3 x4 x5 ∧ ∀ i < 24, R (a + BitVec.ofNat 64 i) := by
  obtain ⟨h0, h4, h8, h12, h16, h20⟩ := h
  obtain ⟨w0, r0⟩ := WordAt.of_restrictTo h0
  obtain ⟨w4, r4⟩ := WordAt.of_restrictTo h4
  obtain ⟨w8, r8⟩ := WordAt.of_restrictTo h8
  obtain ⟨w12, r12⟩ := WordAt.of_restrictTo h12
  obtain ⟨w16, r16⟩ := WordAt.of_restrictTo h16
  obtain ⟨w20, r20⟩ := WordAt.of_restrictTo h20
  refine ⟨⟨w0, w4, w8, w12, w16, w20⟩, fun i hi => ?_⟩
  have e : ∀ o j, R (off a o + BitVec.ofNat 64 j) → R (a + BitVec.ofNat 64 (o + j)) := fun o j h => by
    rwa [off_add_ofNat] at h
  rcases (by omega : i < 4 ∨ (4 ≤ i ∧ i < 8) ∨ (8 ≤ i ∧ i < 12) ∨ (12 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 20) ∨
    20 ≤ i) with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · exact r0 i h
  · have := e 4 (i - 4) (r4 _ (by omega)); rwa [show 4 + (i - 4) = i by omega] at this
  · have := e 8 (i - 8) (r8 _ (by omega)); rwa [show 8 + (i - 8) = i by omega] at this
  · have := e 12 (i - 12) (r12 _ (by omega)); rwa [show 12 + (i - 12) = i by omega] at this
  · have := e 16 (i - 16) (r16 _ (by omega)); rwa [show 16 + (i - 16) = i by omega] at this
  · have := e 20 (i - 20) (r20 _ (by omega)); rwa [show 20 + (i - 20) = i by omega] at this

end

end ProverAsm.Layout.FillJob.Block
