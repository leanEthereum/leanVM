module

public import NativeRustcArm.SphincsVerify.Parse.Util

/-!
# Frame facts carried through the parse's layer stages

A `Fact` is a byte range of the frame with its bytes; `Facts r m L` says each holds in `m`. A fact
is kept by a block that writes none of its range (`Facts.of_block`) and by a call that changes
another range (`Facts.of_call`); the side conditions are decided on the literal lists.
-/

namespace NativeRustcArm.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym

@[expose] public section

/-- `n` bytes `bs` at the frame's offset `o`. -/
structure Fact where
  o : Nat
  n : Nat
  bs : List UInt8
  hl : bs.length = n

/-- Every fact of `L` holds in `m`. -/
def Facts (r : Run) (m : MachineData) (L : List Fact) : Prop :=
  ∀ f ∈ L, BytesAt m.dmem (r.off f.o) f.bs

/-- The ranges of the facts. -/
def rng (L : List Fact) : List (Nat × Nat) := L.map fun f ↦ (f.o, f.n)

/-- Every fact range is in the frame. -/
def InFrame (L : List Fact) : Bool := (rng L).all fun p ↦ decide (p.1 + p.2 ≤ 16960)

/-- No fact range meets `a .. a + n`. -/
def Apart' (L : List Fact) (a n : Nat) : Bool :=
  (rng L).all fun p ↦ decide (p.1 + p.2 ≤ a ∨ a + n ≤ p.1)

variable (r : Run)

theorem Facts.nil (m : MachineData) : Facts r m [] := fun _ h ↦ by simp at h

theorem Facts.cons {m : MachineData} {f : Fact} {L : List Fact} (h : BytesAt m.dmem (r.off f.o) f.bs)
    (hL : Facts r m L) : Facts r m (f :: L) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact h
  · exact hL g hg

theorem Facts.head {m : MachineData} {f : Fact} {L : List Fact} (h : Facts r m (f :: L)) :
    BytesAt m.dmem (r.off f.o) f.bs := h f List.mem_cons_self

theorem Facts.tail {m : MachineData} {f : Fact} {L : List Fact} (h : Facts r m (f :: L)) :
    Facts r m L := fun g hg ↦ h g (List.mem_cons_of_mem _ hg)

theorem Facts.append {m : MachineData} {L M : List Fact} (h1 : Facts r m L) (h2 : Facts r m M) :
    Facts r m (L ++ M) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact h1 g hg
  · exact h2 g hg

/-- **Facts kept by a change in another range of the frame.** -/
theorem Facts.of_range [Kraken.Labels] (hpre : r.Pre) {L : List Fact} {m m₁ : MachineData} {a n : Nat}
    (hF : InFrame L = true) (ha : a + n ≤ 16960) (hd : Apart' L a n = true)
    (hout : SameOutside m.dmem m₁.dmem (InRange (r.off a) n)) (h : Facts r m L) : Facts r m₁ L := by
  intro f hf
  have hm : (f.o, f.n) ∈ rng L := List.mem_map.mpr ⟨f, hf, rfl⟩
  have h1 := List.all_eq_true.mp hF _ hm
  have h2 := List.all_eq_true.mp hd _ hm
  simp only [decide_eq_true_eq] at h1 h2
  exact keep r hpre (h f hf) hout f.hl h2 h1 ha

/-- **Facts kept by a block** that writes none of their ranges. -/
theorem Facts.of_block [Kraken.Labels] (hpre : r.Pre) {L : List Fact} {m m₁ : MachineData}
    {rs : List (BitVec 64 × Nat)} {S : SState} (hm : Match (r.envG m rs) S m₁)
    (hwf : (r.envG m rs).WF) (hfw : S.mem.all (·.r == 0) = true) (hF : InFrame L = true)
    (hn : (rng L).all (fun p ↦ Run.noWriteIn S p.1 p.2) = true) (h : Facts r m L) : Facts r m₁ L := by
  intro f hf
  have hm' : (f.o, f.n) ∈ rng L := List.mem_map.mpr ⟨f, hf, rfl⟩
  have h1 := List.all_eq_true.mp hF _ hm'
  have h2 := List.all_eq_true.mp hn _ hm'
  simp only [decide_eq_true_eq] at h1
  have h3 : Run.noWriteIn S f.o f.bs.length = true := by rw [f.hl]; exact h2
  exact r.bytesAt_keptG hpre hm hwf (by rw [f.hl]; exact h1) (h f hf) hfw h3

end

end NativeRustcArm.SphincsVerifyProof.Parse
