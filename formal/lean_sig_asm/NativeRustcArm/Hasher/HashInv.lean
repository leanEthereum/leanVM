module

public import NativeRustcArm.Code.Common.Hash.Names

public import NativeRustcArm.Hasher.Bytes
public import NativeRustcArm.Hasher.HashExec

/-!
# `keccak256::hash`: where things are, what its states keep

From the entry state `m0` (output at `oAt m0`, input of `nOf m0` bytes at `dAt m0`, SP `spAt m0`;
the frame of 400 bytes at `frAt m0`, its bytes 200 to 335 the block, its first 200 the state):
`HashPre`'s addresses as numbers (`Geo`, `geo_of`); what the prologue leaves (`Pro`: the
callee-saved registers in their slots); what every state after it keeps (`Fr`: the output
pointer, the input's length, the block's address, SP, X29, X23 to X27, memory as after the
prologue but in the frame's first 336 bytes and `keccak_f`'s stack (`ChgF`), every mapped byte);
memory outside the stack stays as at the entry (`outside_same`). The blocks' places and labels
(`hb<k>`, `lbl_entry`).
-/

namespace NativeRustcArm.Hasher.Hash

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm.Common.Hash NativeRustcArm

@[expose] public section

/-- The output's address at the entry. -/
def oAt (m : MachineData) : BitVec 64 := m.regs.X0.toBitVec
/-- The input's address at the entry. -/
def dAt (m : MachineData) : BitVec 64 := m.regs.X1.toBitVec
/-- The input's length at the entry. -/
def nOf (m : MachineData) : Nat := m.regs.X2.toNat
/-- SP at the entry. -/
def spAt (m : MachineData) : BitVec 64 := m.regs.SP.toBitVec
/-- The frame's address. -/
def frAt (m : MachineData) : BitVec 64 := spAt m - 400#64

/-- The input's bytes at the entry. -/
def dataOf (m0 : MachineData) : List UInt8 := bytesOf m0.dmem (dAt m0) (nOf m0)

/-- The frame's byte `i` in `m`. -/
def frByte (m0 m : MachineData) (i : Nat) : UInt8 :=
  (m.dmem.get? (frAt m0 + BitVec.ofNat 64 i)).getD 0

/-- What the states after the prologue change: the frame's first 336 bytes and `keccak_f`'s
stack. -/
def ChgF (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (frAt m0) 336 p ∨ InRange (frAt m0 - 192#64) 192 p

/-- What the prologue leaves: memory as at the entry but in the frame, the callee-saved registers
in their slots. -/
structure Pro (m0 m1 : MachineData) : Prop where
  same : SameOutside m0.dmem m1.dmem (InRange (frAt m0) 400)
  slots : ∀ p ∈ slots, BytesAt m1.dmem (frAt m0 + BitVec.ofNat 64 p.1)
    ((List.range 8).map (byteOf (m0.regs.getXReg p.2).toBitVec))

/-- What every state after the prologue keeps. -/
structure Fr (m0 m1 m : MachineData) : Prop where
  sp : m.regs.SP.toBitVec = frAt m0
  x19 : (m.regs.getXReg .X19).toBitVec = oAt m0
  x20 : (m.regs.getXReg .X20).toBitVec.toNat = nOf m0
  x22 : (m.regs.getXReg .X22).toBitVec = frAt m0 + 200#64
  x29 : (m.regs.getXReg .X29).toBitVec = frAt m0 + 336#64
  saved : ∀ r ∈ [XReg.X23, .X24, .X25, .X26, .X27], m.regs.getXReg r = m0.regs.getXReg r
  same : SameOutside m1.dmem m.dmem (ChgF m0)
  kept : Kept m0.dmem m.dmem

/-- `HashPre`'s addresses as numbers. -/
structure Geo (m0 : MachineData) : Prop where
  o : (oAt m0).toNat + 32 ≤ 2 ^ 64
  d : (dAt m0).toNat + nOf m0 ≤ 2 ^ 64
  n : nOf m0 < 135
  s : 592 ≤ (spAt m0).toNat
  al : (spAt m0).toNat % 16 = 0
  ds : (dAt m0).toNat + nOf m0 ≤ (spAt m0).toNat - 592 ∨ (spAt m0).toNat ≤ (dAt m0).toNat
  os : (oAt m0).toNat + 32 ≤ (spAt m0).toNat - 592 ∨ (spAt m0).toNat ≤ (oAt m0).toNat

/-- The round constants' place as numbers. -/
structure GeoRc [Labels] (m0 : MachineData) : Prop where
  nw : rcAddr.toNat + 192 ≤ 2 ^ 64
  rs : rcAddr.toNat + 192 ≤ (spAt m0).toNat - 592 ∨ (spAt m0).toNat ≤ rcAddr.toNat

end

public section

theorem stackBelow_toNat {m0 : MachineData} (hs : 592 ≤ (spAt m0).toNat) :
    (stackBelow m0 hashStack).toNat = (spAt m0).toNat - 592 :=
  toNat_sub_ofNat' hs

theorem geo_of {m0 : MachineData} [Labels] (hpre : HashPre m0) : Geo m0 := by
  obtain ⟨⟨hal, hs, -⟩, -, hn, -, hd, -, ho, hds, hos⟩ := hpre
  have hb := stackBelow_toNat (m0 := m0) hs
  have hu : hashStack = 592 := rfl
  unfold Apart at hds hos
  rw [hb, hu] at hds hos
  exact ⟨ho, hd, hn, hs, hal, hds.imp id fun h => by unfold dAt; omega,
    hos.imp id fun h => by unfold oAt; omega⟩

theorem geoRc_of {m0 : MachineData} [Labels] (hpre : HashPre m0) : GeoRc m0 := by
  obtain ⟨⟨-, hs, -⟩, ⟨-, hnw, hrs⟩, -⟩ := hpre
  have hb := stackBelow_toNat (m0 := m0) hs
  have hu : hashStack = 592 := rfl
  unfold Apart at hrs
  rw [hb, hu] at hrs
  exact ⟨hnw, hrs.imp id fun h => by omega⟩

theorem frAt_toNat {m0 : MachineData} (g : Geo m0) : (frAt m0).toNat = (spAt m0).toNat - 400 :=
  toNat_sub_ofNat' (by have := g.s; omega)

theorem frAt_noWrap {m0 : MachineData} (g : Geo m0) : (frAt m0).toNat + 400 ≤ 2 ^ 64 := by
  rw [frAt_toNat g]; have := (spAt m0).isLt; omega

/-- The frame's byte `i` is the stack's byte `192 + i`. -/
theorem stack_frame {m0 : MachineData} (g : Geo m0) (i : Nat) (hi : i < 400) :
    stackBelow m0 hashStack + BitVec.ofNat 64 (192 + i) = frAt m0 + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  have hs := g.s
  rw [toNat_add_ofNat' (by rw [stackBelow_toNat hs]; have := (spAt m0).isLt; omega),
    toNat_add_ofNat' (by rw [frAt_toNat g]; have := (spAt m0).isLt; omega), stackBelow_toNat hs,
    frAt_toNat g]
  omega

/-- `keccak_f`'s stack is the stack's first 192 bytes. -/
theorem stack_keccak {m0 : MachineData} (g : Geo m0) :
    frAt m0 - 192#64 = stackBelow m0 hashStack := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_sub_ofNat' (by rw [frAt_toNat g]; have := g.s; omega), frAt_toNat g,
    stackBelow_toNat g.s]
  omega

/-- The stack below SP is mapped. -/
theorem mapped_stack {m0 : MachineData} [Labels] (hpre : HashPre m0) :
    Mapped m0.dmem (stackBelow m0 hashStack) 592 := hpre.1.2.2

/-- The frame is mapped. -/
theorem mapped_frame {m0 : MachineData} [Labels] (hpre : HashPre m0) :
    Mapped m0.dmem (frAt m0) 400 := fun i hi => by
  rw [← stack_frame (geo_of hpre) i hi]
  exact mapped_stack hpre (192 + i) (by omega)

/-- What the states change, as numbers. -/
theorem chgF_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    ChgF m0 p ↔ (spAt m0).toNat - 592 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat - 64 := by
  have hf := frAt_toNat g
  have h192 : (frAt m0 - 192#64).toNat = (spAt m0).toNat - 592 := by
    rw [stack_keccak g, stackBelow_toNat g.s]
  unfold ChgF
  rw [inRange_iff (by rw [hf]; have := (spAt m0).isLt; omega),
    inRange_iff (by rw [h192]; have := (spAt m0).isLt; omega), hf, h192]
  have := g.s
  omega

/-- The frame, as numbers. -/
theorem frame_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    InRange (frAt m0) 400 p ↔ (spAt m0).toNat - 400 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat := by
  rw [inRange_iff (frAt_noWrap g), frAt_toNat g]
  have := g.s
  omega

/-- **Memory outside the stack is as at the entry** in any state after the prologue. -/
theorem outside_same {m0 m1 m : MachineData} (g : Geo m0) (hpro : Pro m0 m1) (hfr : Fr m0 m1 m)
    {p : BitVec 64} (hp : ¬((spAt m0).toNat - 592 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat)) :
    m.dmem.get? p = m0.dmem.get? p := by
  have h1 := chgF_iff g p
  have h2 := frame_iff g p
  have hc : ¬ChgF m0 p := fun h => hp (by have := h1.mp h; omega)
  have hF : ¬InRange (frAt m0) 400 p := fun h => hp (by
    obtain ⟨h3, h4⟩ := h2.mp h
    exact ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h3, h4⟩)
  exact (hfr.same p hc).trans (hpro.same p hF)

/-- `Fr` after a step that keeps the registers it names and SP, changes memory only in `ChgF`
and unmaps nothing. -/
theorem Fr.update {m0 m1 m m' : MachineData} (hf : Fr m0 m1 m)
    (hr : ∀ r ∈ [XReg.X19, .X20, .X22, .X29, .X23, .X24, .X25, .X26, .X27],
      m'.regs.getXReg r = m.regs.getXReg r)
    (hsp : m'.regs.SP = m.regs.SP) (hs : SameOutside m.dmem m'.dmem (ChgF m0))
    (hk : Kept m.dmem m'.dmem) : Fr m0 m1 m' where
  sp := by rw [hsp]; exact hf.sp
  x19 := by rw [hr .X19 (by simp)]; exact hf.x19
  x20 := by rw [hr .X20 (by simp)]; exact hf.x20
  x22 := by rw [hr .X22 (by simp)]; exact hf.x22
  x29 := by rw [hr .X29 (by simp)]; exact hf.x29
  saved r h := by
    rw [hr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | rfl | rfl | rfl | rfl <;> simp), hf.saved r h]
  same p hp := by rw [hs p hp]; exact hf.same p hp
  kept p hp := hk p (hf.kept p hp)

/-- `Fr` after a callee that meets `Saved` and changes memory only in `ChgF`. -/
theorem Fr.call {m0 m1 m m' : MachineData} (hf : Fr m0 m1 m) (hsv : Saved m m')
    (hs : SameOutside m.dmem m'.dmem (ChgF m0)) : Fr m0 m1 m' :=
  hf.update (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsv.1 _ rfl)
    hsv.2.1 hs hsv.2.2

/-! ## Places -/

variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + b0Offset) :=
  b0_in_code.trans hp.1 (by simp [b0])
theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + b1Offset) :=
  b1_in_code.trans hp.1 (by simp [b1])
theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + b2Offset) :=
  b2_in_code.trans hp.1 (by simp [b2])
theorem hb3 (hp : Placed code k) : b3.IsInfixAt Host.prog (k + b3Offset) :=
  b3_in_code.trans hp.1 (by simp [b3])
theorem hb2ab (hp : Placed code k) : (b2a ++ b2b).IsInfixAt Host.prog (k + b2Offset) := by
  rw [b2a, b2b, List.take_append_drop]
  exact hb2 hp
theorem hb2a (hp : Placed code k) : b2a.IsInfixAt Host.prog (k + b2Offset) :=
  (List.IsInfixAt.append (hb2ab hp)).1
theorem hb2b (hp : Placed code k) : b2b.IsInfixAt Host.prog (k + (b2Offset + b2a.length)) :=
  (List.IsInfixAt.append (hb2ab hp)).2

theorem lbl_entry (hp : Placed code k) :
    Labels.label entryLabel = Host.addrOf (k + b0Offset) :=
  hp.label entry_at

end

end NativeRustcArm.Hasher.Hash
