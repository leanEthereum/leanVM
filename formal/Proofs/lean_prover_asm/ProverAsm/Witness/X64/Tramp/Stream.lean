module

public import Elf.X64.Sym.Cfg.Frame

/-!
# A stream copy

`Column::write_block` and `Stream::copy_uninit` copy a block of bytes from `src` to `dst` in three
parts: `memcpy` of the `h` bytes up to `dst`'s next 64-byte boundary, a loop of non-temporal stores
of 64 bytes at a time while they fit, and `memcpy` of the rest. The trampolines of `witness::run`
and `Witness::from_committed` each inline it, with their own registers; what they share is here,
free of the code:

- `Copied d d' dst src n`: the `n` bytes at `dst` in `d'` are those at `src` in `d`
  (`Copied.of_bytesAt` from `memcpy`'s postcondition);
- `Copied.join`: a copy of `a` bytes, then of the next `b`, from memory that the first did not
  write, is a copy of `a + b` bytes;
- `ntLoop`: a loop of 64-byte copies, from a contract of one iteration (`iter`), copies the bytes from
  its offset to its bound.
-/

namespace ProverAsm.Witness.X64.Tramp

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The `n` bytes at `dst` in `d'` are the `n` bytes at `src` in `d`. -/
def Copied (d d' : DataMem) (dst src : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (dst + BitVec.ofNat 64 i) = d.get? (src + BitVec.ofNat 64 i)

end

public section

/-- `memcpy`'s bytes (`MemcpyPost`) from a mapped source are a copy. -/
theorem Copied.of_bytesAt {d d' : DataMem} {dst src : BitVec 64} {n : Nat}
    (h : BytesAt d' dst (bytesOf d src n)) (hm : Mapped d src n) : Copied d d' dst src n := by
  intro i hi
  have := h i (by simpa [NativeRustcX64.bytesOf] using hi)
  rw [this]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  have hs := hm i hi
  revert hs
  cases d.get? (src + BitVec.ofNat 64 i) <;> simp

theorem add_ofNat_add (x : BitVec 64) (a i : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 i = x + BitVec.ofNat 64 (a + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem toNat_add_ofNat_of {x : BitVec 64} {i : Nat} (hx : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt hx]

/-- **Two copies in a row**: `a` bytes, then the next `b` bytes from memory the first did not
write, are a copy of `a + b` bytes, which writes only the destination's `a + b` bytes. -/
theorem Copied.join {d0 d1 d2 : DataMem} {X Y : BitVec 64} {a b : Nat}
    (h1 : Copied d0 d1 X Y a) (s1 : SameOutside d0 d1 (InRange X a))
    (h2 : Copied d1 d2 (X + BitVec.ofNat 64 a) (Y + BitVec.ofNat 64 a) b)
    (s2 : SameOutside d1 d2 (InRange (X + BitVec.ofNat 64 a) b))
    (hX : NoWrap X (a + b)) (hY : NoWrap Y (a + b)) (hap : Apart X (a + b) Y (a + b)) :
    Copied d0 d2 X Y (a + b) ∧ SameOutside d0 d2 (InRange X (a + b)) := by
  unfold NoWrap at hX hY
  unfold Apart at hap
  by_cases hb : b = 0
  · subst hb
    have s2' : ∀ p, d2.get? p = d1.get? p := fun p ↦ s2 p fun h ↦ by unfold InRange at h; omega
    exact ⟨fun i hi ↦ (s2' _).trans (h1 i hi), fun p hp ↦ (s2' p).trans (s1 p hp)⟩
  have hxa : (X + BitVec.ofNat 64 a).toNat = X.toNat + a := toNat_add_ofNat_of (by omega)
  have hX' : (X + BitVec.ofNat 64 a).toNat + b ≤ 2 ^ 64 := by omega
  refine ⟨fun i hi ↦ ?_, fun p hp ↦ ?_⟩
  · have hxi : (X + BitVec.ofNat 64 i).toNat = X.toNat + i := toNat_add_ofNat_of (by omega)
    have hyi : (Y + BitVec.ofNat 64 i).toNat = Y.toNat + i := toNat_add_ofNat_of (by omega)
    by_cases hia : i < a
    · rw [s2 _ fun h ↦ by rw [inRange_iff hX', hxa, hxi] at h; omega]
      exact h1 i hia
    · have e : ∀ Z : BitVec 64, Z + BitVec.ofNat 64 i = Z + BitVec.ofNat 64 a + BitVec.ofNat 64 (i - a) :=
        fun Z ↦ by rw [add_ofNat_add, Nat.add_sub_cancel' (by omega)]
      rw [e X, h2 (i - a) (by omega), ← e Y, s1 _ fun h ↦ by
        rw [inRange_iff (by omega), hyi] at h; omega]
  · rw [s2 p fun h ↦ hp ?_, s1 p fun h ↦ hp ?_]
    · rw [inRange_iff (by omega)] at h ⊢; omega
    · rw [inRange_iff hX', hxa] at h; rw [inRange_iff hX]; omega

section
variable [Host]

/-- **A loop of 64-byte copies**: from a head `Head c m` at offset `c` with `B - c = 64·(n + 1)`,
when each iteration from the head (`iter`) copies the 64 bytes at `Sv + c` to `A + c`, writes only
them, keeps the memory mapped and `Keep` (transitive), and goes back to the head at `c + 64` while
it is below `B` and out otherwise, the machine reaches `out` with the bytes from `c` to `B` copied
and written only there. -/
theorem ntLoop {head out : Int64} {A Sv : BitVec 64} {B : Nat}
    (Head : Nat → MachineData → Prop) (Keep : MachineData → MachineData → Prop)
    (keep_trans : ∀ {a b c}, Keep a b → Keep b c → Keep a c)
    (hA : NoWrap A B) (hS : NoWrap Sv B) (hap : Apart A B Sv B)
    (iter : ∀ c m, c + 64 ≤ B → Head c m → Eventually (step1 Host.exe) (fun st ↦
      Copied m.dmem st.data.dmem (A + BitVec.ofNat 64 c) (Sv + BitVec.ofNat 64 c) 64 ∧
      SameOutside m.dmem st.data.dmem (InRange (A + BitVec.ofNat 64 c) 64) ∧
      Kept m.dmem st.data.dmem ∧ Keep m st.data ∧
      (c + 64 < B → st.pc = head ∧ Head (c + 64) st.data) ∧ (B ≤ c + 64 → st.pc = out))
      ⟨m, head⟩) :
    ∀ (n : Nat) {c : Nat} {m : MachineData}, B - c = 64 * (n + 1) → Head c m →
      Eventually (step1 Host.exe) (fun st ↦ st.pc = out ∧
        Copied m.dmem st.data.dmem (A + BitVec.ofNat 64 c) (Sv + BitVec.ofNat 64 c) (B - c) ∧
        SameOutside m.dmem st.data.dmem (InRange (A + BitVec.ofNat 64 c) (B - c)) ∧
        Kept m.dmem st.data.dmem ∧ Keep m st.data) ⟨m, head⟩ := by
  unfold NoWrap at hA hS
  unfold Apart at hap
  intro n
  induction n with
  | zero =>
    intro c m hn h
    refine (iter c m (by omega) h).mono fun st ⟨hc, hs, hk, hK, _, hout⟩ ↦ ?_
    rw [hn]
    exact ⟨hout (by omega), hc, hs, hk, hK⟩
  | succ n ih =>
    intro c m hn h
    refine (iter c m (by omega) h).bind fun st1 ⟨hc1, hs1, hk1, hK1, hnext, _⟩ ↦ ?_
    obtain ⟨hpc, h1⟩ := hnext (by omega)
    obtain ⟨d1, pc1⟩ := st1
    simp only at hpc
    subst hpc
    refine (ih (c := c + 64) (by omega) h1).mono fun st ⟨hpc, hc2, hs2, hk2, hK2⟩ ↦ ?_
    have hac : ∀ Z : BitVec 64, Z + BitVec.ofNat 64 (c + 64) = Z + BitVec.ofNat 64 c + BitVec.ofNat 64 64 :=
      fun Z ↦ (add_ofNat_add Z c 64).symm
    rw [hac A, hac Sv] at hc2
    rw [hac A] at hs2
    have hcB : B - (c + 64) = B - c - 64 := by omega
    rw [hcB] at hc2 hs2
    have hxc : (A + BitVec.ofNat 64 c).toNat = A.toNat + c := toNat_add_ofNat_of (by omega)
    have hyc : (Sv + BitVec.ofNat 64 c).toNat = Sv.toNat + c := toNat_add_ofNat_of (by omega)
    obtain ⟨hc, hs⟩ := Copied.join hc1 hs1 hc2 hs2 (by unfold NoWrap; omega) (by unfold NoWrap; omega)
      (by unfold Apart; omega)
    rw [show 64 + (B - c - 64) = B - c by omega] at hc hs
    exact ⟨hpc, hc, hs, hk1.trans hk2, keep_trans hK1 hK2⟩

end

end

end ProverAsm.Witness.X64.Tramp
