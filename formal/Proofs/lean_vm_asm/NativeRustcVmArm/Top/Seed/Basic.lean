module

public import Bridge.NativeRustcVmArm.Code.Vm.Seed.Names
public import NativeRustcVmArm.Spec.Top
public import NativeRustcVmArm.Top.Seed.Exec

/-!
# `seed`: where things are

The facts `SeedPre` gives as numbers (`Geo`, `geo_of`): the frame of 240 bytes at `frameOf m0`
(the state from its byte 8), the stack, the IV, the public input, the output and the round
constants. What the states after `memset` (`S1`) and after `memcpy` (`S2`) hold. The blocks'
places (`hb<k>`) and the label (`lbl_entry`); the state permuted (`seed_state`).
-/

namespace NativeRustcVmArm.Top.Seed

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Seed NativeVm.Model
open NativeRustcVm (WordsAt Region)

public section

/-- The state `seed` permutes: the IV, the public input, zeros. -/
theorem seed_state (iv : Vector UInt64 4) (P : Vector UInt64 4) :
    (Vector.ofFn (n := 25) fun i ↦
      if h : i.val < 4 then iv[i.val] else if h' : i.val < 8 then P[i.val - 4] else 0).toList =
      iv.toList ++ P.toList ++ List.replicate 17 0 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [Vector.toList_ofFn, List.getElem_ofFn]
  have hl : (iv.toList ++ P.toList).length = 8 := by simp
  have h25 : i < 25 := by simpa using h1
  by_cases ha : i < 4
  · simp only [ha, ↓reduceDIte]
    rw [List.getElem_append_left (by rw [hl]; omega), List.getElem_append_left (by simp; omega)]
    simp
  · by_cases hb : i < 8
    · simp only [ha, hb, ↓reduceDIte]
      rw [List.getElem_append_left (by rw [hl]; omega),
        List.getElem_append_right (by simp; omega)]
      simp
    · simp only [ha, hb, ↓reduceDIte]
      rw [List.getElem_append_right (by rw [hl]; omega), List.getElem_replicate]

/-- The slots `seed`'s prologue fills. -/
theorem slotsIn : SlotsIn slots 208 240 := by simp [SlotsIn, slots]

variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.Seed.b0Offset) :=
  b0_in_code.trans hp.1 (by simp [b0])
theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.Seed.b1Offset) :=
  b1_in_code.trans hp.1 (by simp [b1])
theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.Seed.b2Offset) :=
  b2_in_code.trans hp.1 (by simp [b2])
theorem hb3 (hp : Placed code k) : b3.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.Seed.b3Offset) :=
  b3_in_code.trans hp.1 (by simp [b3])

theorem lbl_entry (hp : Placed code k) : Kraken.Labels.label! NativeRustcVmArm.Vm.Seed.entryLabel = Host.addrOf (k + NativeRustcVmArm.Vm.Seed.b0Offset) :=
  hp.label (j := NativeRustcVmArm.Vm.Seed.entryOffset) NativeRustcVmArm.Vm.Seed.entry_at

end

/-- The frame's address. -/
@[expose] public def frameOf (m0 : MachineData) : BitVec 64 :=
  m0.regs.SP.toBitVec - BitVec.ofNat 64 240

/-- `SeedPre`'s addresses as numbers. -/
public structure Geo [Kraken.Labels] (m0 : MachineData) : Prop where
  s : 640 ≤ m0.regs.SP.toBitVec.toNat
  al : m0.regs.SP.toBitVec.toNat % 16 = 0
  F : (frameOf m0).toNat = m0.regs.SP.toBitVec.toNat - 240
  F8 : (frameOf m0 + BitVec.ofNat 64 8).toNat = m0.regs.SP.toBitVec.toNat - 232
  F72 : (frameOf m0 + BitVec.ofNat 64 72).toNat = m0.regs.SP.toBitVec.toNat - 168
  sb : (m0.regs.SP.toBitVec - BitVec.ofNat 64 seedStack).toNat = m0.regs.SP.toBitVec.toNat - 640
  pub : m0.regs.X2.toBitVec.toNat + 32 ≤ m0.regs.SP.toBitVec.toNat - 640 ∨
    m0.regs.SP.toBitVec.toNat ≤ m0.regs.X2.toBitVec.toNat
  pubN : m0.regs.X2.toBitVec.toNat + 32 ≤ 2 ^ 64
  out : m0.regs.X0.toBitVec.toNat + 200 ≤ m0.regs.SP.toBitVec.toNat - 640 ∨
    m0.regs.SP.toBitVec.toNat ≤ m0.regs.X0.toBitVec.toNat
  outN : m0.regs.X0.toBitVec.toNat + 200 ≤ 2 ^ 64
  rc : rcAddr.toNat + 192 ≤ m0.regs.SP.toBitVec.toNat - 640 ∨
    m0.regs.SP.toBitVec.toNat ≤ rcAddr.toNat
  rcN : rcAddr.toNat + 192 ≤ 2 ^ 64
  iv : m0.regs.X1.toBitVec.toNat + 32 ≤ m0.regs.SP.toBitVec.toNat - 640 ∨
    m0.regs.SP.toBitVec.toNat ≤ m0.regs.X1.toBitVec.toNat
  ivN : m0.regs.X1.toBitVec.toNat + 32 ≤ 2 ^ 64

public section

theorem geo_of [Kraken.Labels] {m0 : MachineData} (hpre : SeedPre m0) : Geo m0 := by
  obtain ⟨⟨hal, hsN, -⟩, ⟨-, hrcN, hrcA⟩, ⟨-, hivN⟩, ⟨-, hpubN⟩,
    ⟨-, houtN⟩, hdI, hdP, hdO⟩ := hpre
  have hS : seedStack = 640 := rfl
  have hsl := m0.regs.SP.toBitVec.isLt
  have hs640 : 640 ≤ m0.regs.SP.toBitVec.toNat := hsN
  have hF : (frameOf m0).toNat = m0.regs.SP.toBitVec.toNat - 240 := toNat_subAddr (by omega)
  have hsb : (stackBelow m0 seedStack).toNat = m0.regs.SP.toBitVec.toNat - 640 :=
    toNat_subAddr (by rw [hS]; omega)
  have hIS : NativeRustcVm.Apart (stackBelow m0 seedStack) seedStack m0.regs.X1.toBitVec 32 :=
    (List.pairwise_pair (R := fun r r' : Region ↦ NativeRustcVm.Apart r.addr r.size r'.addr
      r'.size)).mp hdI
  have hPS : NativeRustcVm.Apart (stackBelow m0 seedStack) seedStack m0.regs.X2.toBitVec 32 :=
    (List.pairwise_pair (R := fun r r' : Region ↦ NativeRustcVm.Apart r.addr r.size r'.addr
      r'.size)).mp hdP
  have hOS : NativeRustcVm.Apart (stackBelow m0 seedStack) seedStack m0.regs.X0.toBitVec 200 :=
    (List.pairwise_pair (R := fun r r' : Region ↦ NativeRustcVm.Apart r.addr r.size r'.addr
      r'.size)).mp hdO
  unfold NativeRustcVm.Apart at hIS hPS hOS
  unfold NativeRustcArm.Apart at hrcA
  unfold NativeRustcArm.NoWrap at hrcN
  rw [hsb, hS] at hIS hPS hOS hrcA
  have hivN' : m0.regs.X1.toBitVec.toNat + 32 ≤ 2 ^ 64 := hivN
  have hpubN' : m0.regs.X2.toBitVec.toNat + 32 ≤ 2 ^ 64 := hpubN
  have houtN' : m0.regs.X0.toBitVec.toNat + 200 ≤ 2 ^ 64 := houtN
  refine ⟨hs640, hal, hF, ?_, ?_, hsb, by omega, hpubN', by omega, houtN', by omega, hrcN,
    by omega, hivN'⟩
  · rw [toNat_addr (by omega), hF]; omega
  · rw [toNat_addr (by omega), hF]; omega

end

/-- After `memset`: the body of the frame, the output and the public input's addresses in X20,
X19, the IV at the frame's byte 8, zeros at its bytes 72 to 207. -/
public structure S1 (m0 m : MachineData) : Prop where
  body : Body m0 240 slots (InStack m0 640) m
  x19 : m.regs.X19 = m0.regs.X2
  x20 : m.regs.X20 = m0.regs.X0
  iv : ∀ I : Vector UInt64 4, WordsAt m0.dmem m0.regs.X1.toBitVec I.toList →
    WordsAt m.dmem (frameOf m0 + BitVec.ofNat 64 8) I.toList
  zeros : BytesAt m.dmem (frameOf m0 + BitVec.ofNat 64 72) (List.replicate (8 * 17) 0)

/-- After `memcpy`: the body of the frame, the output written, the seed at the output. -/
public structure S2 (m0 m : MachineData) : Prop where
  body : Body m0 240 slots (fun q ↦ InStack m0 640 q ∨ InRange m0.regs.X0.toBitVec 200 q) m
  out : ∀ I P : Vector UInt64 4, WordsAt m0.dmem m0.regs.X1.toBitVec I.toList →
    WordsAt m0.dmem m0.regs.X2.toBitVec P.toList →
    WordsAt m.dmem m0.regs.X0.toBitVec (seed I P).toList

end NativeRustcVmArm.Top.Seed
