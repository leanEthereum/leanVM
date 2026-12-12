module

public import NativeRustcArm.WotsLeaf.ChainStepBase
public import NativeRustcArm.Callees

/-!
# Calls inside the hash step (AArch64)

`SG.call`: `SG` survives a callee that changes only bytes of `ChgS`; `memcpyPre_frame`,
`memcpy_post_frame`: `memcpy` between two ranges of the frame; the length cell and the seed.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The bytes of the hasher's length cell holding `n`. -/
def lenBytes (n : Nat) : List UInt8 := (List.range 8).map (byteOf (BitVec.ofNat 64 n))

/-- The address of position `j` of chain `i`. -/
def adrsOf (m0 : MachineData) (i j : Nat) : List UInt8 :=
  (keyOfMem m0.dmem (keyA m0)).adrs 0 i.toUInt32 j.toUInt32

/-- The seed's 18 bytes. -/
def seedL (m0 : MachineData) : List UInt8 := bytesOf m0.dmem (seedA m0) 18

end

public section

theorem SG.call {m0 mc m m' : MachineData} {j : Nat} {P : BitVec 64 → Prop} (g : Geo m0) (hG : SG m0 mc m j)
    (hsame : SameOutside m.dmem m'.dmem P) (hP : ∀ p, P p → ChgS m0 p) (hs : Saved m m')
    : SG m0 mc m' j where
  sp := by rw [← hG.sp]; exact congrArg UInt64.toBitVec hs.2.1
  x21 := by rw [hs.1 .X21 rfl]; exact hG.x21
  x22 := by rw [hs.1 .X22 rfl]; exact hG.x22
  x26 := by rw [hs.1 .X26 rfl]; exact hG.x26
  x27 := by rw [hs.1 .X27 rfl]; exact hG.x27
  x28 := by rw [hs.1 .X28 rfl]; exact hG.x28
  x29 := by rw [hs.1 .X29 rfl]; exact hG.x29
  x19 := by rw [hs.1 .X19 rfl]; exact hG.x19
  c136 := keepS g (by simp [wordB]) (Or.inl (by simp [wordB])) (Or.inl (by simp [wordB]))
    (same_mono hsame fun p hp hq ↦ hp (hP p hq)) hG.c136
  same := same_trans hG.same (same_mono hsame fun p hp hq ↦ hp (hP p hq)) fun _ h ↦ h
  kept := fun p hp ↦ hs.2.2 p (hG.kept p hp)
  keptc := fun p hp ↦ hs.2.2 p (hG.keptc p hp)

variable [Labels]

theorem SG.seed {m0 mc m : MachineData} {j : Nat} (hpre : WotsLeafPre m0) (hG : SG m0 mc m j)
    (hs0 : SameOutside m0.dmem mc.dmem (ChgW m0)) :
    BytesAt m.dmem (seedA m0) (seedL m0) :=
  seed_at hpre (same_trans hs0 hG.same fun _ h ↦ chgS_sub (geo_of hpre) h)

theorem memcpyPre_frame {m0 m : MachineData} (hpre : WotsLeafPre m0) (hk : Kept m0.dmem m.dmem)
    {d s n : Nat} (h0 : m.regs.X0.toBitVec = frA m0 + BitVec.ofNat 64 d)
    (h1 : m.regs.X1.toBitVec = frA m0 + BitVec.ofNat 64 s) (h2 : m.regs.X2.toNat = n)
    (hd : d + n ≤ 2032) (hs : s + n ≤ 2032) (ha : d + n ≤ s ∨ s + n ≤ d) : MemcpyPre m := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hsp := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [h2] at hi
    rw [h0, addr_add_add]
    exact hk _ (mapped_frame0 hpre (d + i) (by omega))
  · intro i hi
    rw [h2] at hi
    rw [h1, addr_add_add]
    exact hk _ (mapped_frame0 hpre (s + i) (by omega))
  · show m.regs.X0.toBitVec.toNat + m.regs.X2.toNat ≤ 2 ^ 64
    rw [h0, toNat_add_ofNat' (by omega), h2]; omega
  · show m.regs.X1.toBitVec.toNat + m.regs.X2.toNat ≤ 2 ^ 64
    rw [h1, toNat_add_ofNat' (by omega), h2]; omega
  · show m.regs.X0.toBitVec.toNat + m.regs.X2.toNat ≤ m.regs.X1.toBitVec.toNat ∨
      m.regs.X1.toBitVec.toNat + m.regs.X2.toNat ≤ m.regs.X0.toBitVec.toNat
    rw [h0, h1, toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega), h2]; omega

omit [Labels] in
/-- What `memcpy` leaves, for a copy within the frame. -/
theorem memcpy_post_frame {m0 m m' : MachineData} {d s n : Nat}
    (h0 : m.regs.X0.toBitVec = frA m0 + BitVec.ofNat 64 d)
    (h1 : m.regs.X1.toBitVec = frA m0 + BitVec.ofNat 64 s) (h2 : m.regs.X2.toNat = n)
    (hpost : MemcpyPost m m') :
    BytesAt m'.dmem (frA m0 + BitVec.ofNat 64 d) (bytesOf m.dmem (frA m0 + BitVec.ofNat 64 s) n) ∧
      SameOutside m.dmem m'.dmem (InRange (frA m0 + BitVec.ofNat 64 d) n) ∧ Saved m m' := by
  obtain ⟨-, hb, hsame, hsaved⟩ := hpost
  rw [h0, h1, h2] at hb
  rw [h0, h2] at hsame
  exact ⟨hb, hsame, hsaved⟩

/-- The round constants are as at the entry, where only `ChgW` changed. -/
theorem rc_keep_step {m0 m : MachineData} (hpre : WotsLeafPre m0)
    (hs : SameOutside m0.dmem m.dmem (ChgW m0)) : BytesAt m.dmem rcAddr rcBytes := by
  have g := geo_of hpre
  obtain ⟨-, ⟨hrcb, hrcn, hrca⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hor⟩ := hpre
  have hrcl : rcBytes.length = 192 := by
    rw [rcBytes, List.length_flatMap]
    simp only [NativeRustc.length_wordBytes]
    rfl
  intro i hi
  rw [hrcl] at hi
  have hr := hrcb i (by rw [hrcl]; exact hi)
  unfold Apart at hrca hor
  rw [stk_toNat g] at hrca
  have hu : wotsLeafStack = 2624 := rfl
  rw [hu] at hrca
  have hrn : rcAddr.toNat + 192 ≤ 2 ^ 64 := hrcn
  have hat := toNat_add_ofNat' (a := rcAddr) (i := i) (by omega)
  rw [hs _ (fun h ↦ by
    rcases h with h | h
    · have h' : InRange m0.regs.X0.toBitVec 55 (rcAddr + BitVec.ofNat 64 i) := h
      rw [inRange_iff g.o, hat] at h'
      omega
    · rw [inRange_stack g, hat] at h
      omega)]
  exact hr

/-- The 192 bytes below the frame are mapped. -/
theorem mapped_below {m0 : MachineData} (hpre : WotsLeafPre m0) :
    Mapped m0.dmem (frA m0 - BitVec.ofNat 64 192) 192 := fun i hi ↦ by
  have g := geo_of hpre
  have h := hpre.1.2.2 (400 + i) (by show 400 + i < 2624; omega)
  have e : m0.regs.SP.toBitVec - BitVec.ofNat 64 wotsLeafStack + BitVec.ofNat 64 (400 + i) =
      frA m0 - BitVec.ofNat 64 192 + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    have h1 := stk_toNat g
    have h2 := frA_toNat g
    have hs := g.s
    have hlt := m0.regs.SP.toBitVec.isLt
    have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
    have h3 : (frA m0 - BitVec.ofNat 64 192).toNat = m0.regs.SP.toNat - 2032 - 192 := by
      rw [toNat_sub_ofNat'' (by omega), h2]
    show (stackBelow m0 wotsLeafStack + BitVec.ofNat 64 (400 + i)).toNat = _
    rw [toNat_add_ofNat' (by omega), h1, toNat_add_ofNat' (by omega), h3]
    omega
  rw [e] at h
  exact h

omit [Labels] in
theorem length_adrsOf' (key : Sphincs.OtsKey) (a b : UInt32) :
    (key.adrs 0 a b).length = 22 := by
  simp [Sphincs.OtsKey.adrs, Sphincs.adrs, Sphincs.be64, Sphincs.be32]

end

end NativeRustcArm.WotsLeaf
