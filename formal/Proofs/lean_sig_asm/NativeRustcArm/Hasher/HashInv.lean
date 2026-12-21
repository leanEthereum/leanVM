module

public import Bridge.NativeRustcArm.Code.Common.Hash.Names

public import NativeRustcArm.Hasher.FinalizeC
public import NativeRustcArm.Hasher.HashExec
public import NativeRustc.Keccak.Buffer

/-!
# `keccak256::hash`: where things are, what its states keep

From the entry state `m0` (output at `oAt m0`, input `input m0` of `nOf m0` bytes, SP `spAt m0`; the
frame of 400 bytes at `frAt m0`): `HashPre`'s addresses as numbers (`Geo`, `geo_of`); what the
prologue leaves (`Pro`: the callee-saved registers in the frame); what every later state keeps
(`Fr`: SP, X29, the output, input and length in X19 to X21, the block in X22, X23 to X27 as at
the entry, memory as after the
prologue but in the frame's first 336 bytes and `keccak_f`'s stack (`ChgF`), every mapped byte);
the input and the round constants stay as at the entry (`input_same`, `rc_same`); `keccak_f` on the
state (`kf_pre`, `kf_post`). The blocks' places and labels (`hb<k>`, `lbl_entry`).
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

/-- The input. -/
def input (m0 : MachineData) : List UInt8 := bytesOf m0.dmem (dAt m0) (nOf m0)

/-- The state's 200 bytes in the frame of `m`. -/
def stOf (m0 m : MachineData) : List UInt8 := bytesOf m.dmem (frAt m0) 200

/-- The frame's byte `i` in `m`. -/
def frByte (m0 m : MachineData) (i : Nat) : UInt8 := (m.dmem.get? (frAt m0 + BitVec.ofNat 64 i)).getD 0

/-- What the states after the prologue change: `keccak_f`'s stack and the frame's first 336 bytes. -/
def ChgF (m0 : MachineData) (p : BitVec 64) : Prop := InRange (frAt m0 - 192#64) 528 p

/-- What the prologue leaves: memory as at the entry but in the frame, the callee-saved registers
in their slots. -/
structure Pro (m0 m1 : MachineData) : Prop where
  same : SameOutside m0.dmem m1.dmem (InRange (frAt m0) 400)
  slots : ∀ p ∈ slots, BytesAt m1.dmem (frAt m0 + BitVec.ofNat 64 p.1)
    ((List.range 8).map (byteOf (m0.regs.getXReg p.2).toBitVec))

/-- What every state after the prologue `m1` keeps. -/
structure Fr (m0 m1 m : MachineData) : Prop where
  sp : m.regs.SP.toBitVec = frAt m0
  x29 : (m.regs.getXReg .X29).toBitVec = frAt m0 + 336#64
  x19 : (m.regs.getXReg .X19).toBitVec = oAt m0
  x20 : (m.regs.getXReg .X20).toBitVec = m0.regs.X2.toBitVec
  x21 : (m.regs.getXReg .X21).toBitVec = dAt m0
  x22 : (m.regs.getXReg .X22).toBitVec = frAt m0 + 200#64
  saved : ∀ r ∈ [XReg.X23, .X24, .X25, .X26, .X27], m.regs.getXReg r = m0.regs.getXReg r
  same : SameOutside m1.dmem m.dmem (ChgF m0)
  kept : Kept m0.dmem m.dmem

/-- `HashPre`'s addresses as numbers. -/
structure Geo (m0 : MachineData) : Prop where
  n : nOf m0 < 135
  o : (oAt m0).toNat + 32 ≤ 2 ^ 64
  d : (dAt m0).toNat + nOf m0 ≤ 2 ^ 64
  s : 592 ≤ (spAt m0).toNat
  al : (spAt m0).toNat % 16 = 0
  ds : (dAt m0).toNat + nOf m0 ≤ (spAt m0).toNat - 592 ∨ (spAt m0).toNat ≤ (dAt m0).toNat
  os : (oAt m0).toNat + 32 ≤ (spAt m0).toNat - 592 ∨ (spAt m0).toNat ≤ (oAt m0).toNat

/-- The round constants' place as numbers. -/
structure GeoRc [Kraken.Labels] (m0 : MachineData) : Prop where
  nw : rcAddr.toNat + 192 ≤ 2 ^ 64
  rs : rcAddr.toNat + 192 ≤ (spAt m0).toNat - 592 ∨ (spAt m0).toNat ≤ rcAddr.toNat

end

public section

theorem geo_of {m0 : MachineData} [Kraken.Labels] (hpre : HashPre m0) : Geo m0 := by
  obtain ⟨hn, ⟨hal, hs, -⟩, -, -, hd, -, ho, hds, hos⟩ := hpre
  have hs' : 592 ≤ m0.regs.SP.toNat := hs
  have hb : (stackBelow m0 hashStack).toNat = m0.regs.SP.toNat - 592 :=
    Finalize.toNat_sub_ofNat' hs'
  have e1 : (spAt m0).toNat = m0.regs.SP.toNat := rfl
  have hu : hashStack = 592 := rfl
  unfold Apart at hds hos
  rw [hb] at hds hos
  refine ⟨hn, ho, hd, hs', hal, ?_, ?_⟩
  · rw [e1]
    exact hds.imp id fun h => by unfold dAt; omega
  · rw [e1]
    exact hos.imp id fun h => by unfold oAt; omega

theorem geoRc_of {m0 : MachineData} [Kraken.Labels] (hpre : HashPre m0) : GeoRc m0 := by
  obtain ⟨-, ⟨-, hs, -⟩, ⟨-, hnw, hrs⟩, -⟩ := hpre
  have hs' : 592 ≤ m0.regs.SP.toNat := hs
  have hb : (stackBelow m0 hashStack).toNat = m0.regs.SP.toNat - 592 :=
    Finalize.toNat_sub_ofNat' hs'
  have hu : hashStack = 592 := rfl
  have e1 : (spAt m0).toNat = m0.regs.SP.toNat := rfl
  unfold Apart at hrs
  rw [hb] at hrs
  refine ⟨hnw, ?_⟩
  rw [e1]
  exact hrs.imp id fun h => by omega

theorem frAt_toNat {m0 : MachineData} (g : Geo m0) : (frAt m0).toNat = (spAt m0).toNat - 400 :=
  Finalize.toNat_sub_ofNat' (by have := g.s; omega)

theorem stk_toNat {m0 : MachineData} (g : Geo m0) : (frAt m0 - 192#64).toNat = (spAt m0).toNat - 592 := by
  rw [Finalize.toNat_sub_ofNat' (by rw [frAt_toNat g]; have := g.s; omega), frAt_toNat g]
  omega

/-- What the states change, as numbers. -/
theorem chgF_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    ChgF m0 p ↔ (spAt m0).toNat - 592 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat - 64 := by
  have h := stk_toNat g
  have := g.s
  unfold ChgF
  rw [inRange_iff (by rw [h]; have := (spAt m0).isLt; omega), h]
  omega

/-- The frame, as numbers. -/
theorem frame_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    InRange (frAt m0) 400 p ↔ (spAt m0).toNat - 400 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat := by
  have hf := frAt_toNat g
  rw [inRange_iff (by rw [hf]; have := (spAt m0).isLt; omega), hf]
  have := g.s
  omega

/-- **The input is as at the entry** in any state after the prologue. -/
theorem input_same {m0 m1 m : MachineData} (g : Geo m0) (hfr : Fr m0 m1 m) (hpro : Pro m0 m1)
    {i : Nat} (hi : i < nOf m0) :
    m.dmem.get? (dAt m0 + BitVec.ofNat 64 i) = m0.dmem.get? (dAt m0 + BitVec.ofNat 64 i) := by
  have ht := toNat_add_ofNat' (a := dAt m0) (i := i) (by have := g.d; omega)
  rw [hfr.same _ (by rw [chgF_iff g, ht]; have := g.ds; omega),
    hpro.same _ (by rw [frame_iff g, ht]; have := g.ds; omega)]

/-- **The round constants are as at the entry** in any state after the prologue. -/
theorem rc_same {m0 m1 m : MachineData} [Kraken.Labels] (g : Geo m0) (gr : GeoRc m0) (hfr : Fr m0 m1 m)
    (hpro : Pro m0 m1) {i : Nat} (hi : i < 192) :
    m.dmem.get? (rcAddr + BitVec.ofNat 64 i) = m0.dmem.get? (rcAddr + BitVec.ofNat 64 i) := by
  have ht := toNat_add_ofNat' (a := rcAddr) (i := i) (by have := gr.nw; omega)
  rw [hfr.same _ (by rw [chgF_iff g, ht]; have := gr.rs; omega),
    hpro.same _ (by rw [frame_iff g, ht]; have := gr.rs; omega)]

/-- The frame and `keccak_f`'s stack below it are mapped at the entry. -/
theorem mapped_stack0 {m0 : MachineData} [Kraken.Labels] (hpre : HashPre m0) :
    Mapped m0.dmem (frAt m0 - 192#64) 592 := fun i hi => by
  have := hpre.2.1.2.2 i hi
  rwa [show m0.regs.SP.toBitVec - BitVec.ofNat 64 hashStack = frAt m0 - 192#64 by
    rw [frAt, spAt, BitVec.sub_sub]; rfl] at this

theorem frame_sub_add {m0 : MachineData} (g : Geo m0) {i : Nat} (hi : i < 400) :
    frAt m0 - 192#64 + BitVec.ofNat 64 (192 + i) = frAt m0 + BitVec.ofNat 64 i := by
  have hf := frAt_toNat g
  have := g.s
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat' (by rw [stk_toNat g]; have := (spAt m0).isLt; omega),
    toNat_add_ofNat' (by have := (spAt m0).isLt; omega), stk_toNat g]
  omega

/-- The frame is mapped at the entry. -/
theorem mapped_frame0 {m0 : MachineData} [Kraken.Labels] (hpre : HashPre m0) :
    Mapped m0.dmem (frAt m0) 400 := fun i hi => by
  rw [← frame_sub_add (geo_of hpre) hi]
  exact mapped_stack0 hpre (192 + i) (by omega)

/-- `Fr` after a step that keeps SP and X19 to X29, changes memory only in `ChgF` and unmaps
nothing. -/
theorem Fr.update {m0 m1 m m' : MachineData} (hf : Fr m0 m1 m)
    (hr : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X29, .X23, .X24, .X25, .X26, .X27],
      m'.regs.getXReg r = m.regs.getXReg r)
    (hsp : m'.regs.SP = m.regs.SP) (hs : SameOutside m.dmem m'.dmem (ChgF m0))
    (hk : Kept m.dmem m'.dmem) : Fr m0 m1 m' where
  sp := by rw [hsp]; exact hf.sp
  x29 := by rw [hr .X29 (by simp)]; exact hf.x29
  x19 := by rw [hr .X19 (by simp)]; exact hf.x19
  x20 := by rw [hr .X20 (by simp)]; exact hf.x20
  x21 := by rw [hr .X21 (by simp)]; exact hf.x21
  x22 := by rw [hr .X22 (by simp)]; exact hf.x22
  saved r h := by
    rw [hr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | h | h <;> simp [h]), hf.saved r h]
  same p hp := by rw [hs p hp]; exact hf.same p hp
  kept p hp := hk p (hf.kept p hp)

/-- `Fr` after a callee that keeps the callee-saved registers and SP. -/
theorem Fr.call {m0 m1 m m' : MachineData} (hf : Fr m0 m1 m) (hsv : Saved m m')
    (hs : SameOutside m.dmem m'.dmem (ChgF m0)) : Fr m0 m1 m' :=
  hf.update (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsv.1 _ rfl)
    hsv.2.1 hs hsv.2.2

/-- The frame's environment: region 0 the frame. -/
theorem wf_frame {m0 m1 m : MachineData} [Kraken.Labels] (hpre : HashPre m0) (hfr : Fr m0 m1 m) :
    (Env.ofMachine m [(frAt m0, 400)]).WF :=
  Env.wf_of ⟨⟨fun i hi => hfr.kept _ (mapped_frame0 hpre i hi), by
    show _ + 400 ≤ _; rw [frAt_toNat (geo_of hpre)]; have := (spAt m0).isLt; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)

theorem base_frame (m : MachineData) (rest : List (BitVec 64 × Nat)) (F : BitVec 64) :
    (Env.ofMachine m ((F, 400) :: rest)).base 0 = F :=
  Env.base_ofMachine m _ _ rfl

/-- A byte of the frame after a block, from the block's writes. -/
theorem frByte_match {m0 m' m : MachineData} [Kraken.Labels] {rest : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine m' ((frAt m0, 400) :: rest)) S m) {i : Nat} (hi : i < 400) :
    frByte m0 m i = (memByte (Env.ofMachine m' ((frAt m0, 400) :: rest)) S.mem 0 (frAt m0) i).getD 0 := by
  unfold frByte
  rw [hm.mem 0 _ 400 rfl i hi]

/-! ## `keccak_f` on the state -/

/-- `keccak_f`'s precondition, called with SP and X0 the frame. -/
theorem kf_pre [Kraken.Labels] {m0 m1 m : MachineData} (hpre : HashPre m0) (hpro : Pro m0 m1)
    (hfr : Fr m0 m1 m) (hx0 : m.regs.X0.toBitVec = frAt m0) : KeccakFPre m := by
  have g := geo_of hpre
  have gr := geoRc_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hspN : m.regs.SP.toNat = (spAt m0).toNat - 400 := by
    show m.regs.SP.toBitVec.toNat = _
    rw [hfr.sp, hf]
  have hsb : stackBelow m 192 = frAt m0 - 192#64 := by rw [stackBelow, hfr.sp]
  have hsbN := stk_toNat g
  have hrcl : rcBytes.length = 192 := by
    rw [rcBytes, List.length_flatMap]
    simp only [length_wordBytes]
    rfl
  simp only [KeccakFPre, keccakFStack]
  refine ⟨⟨by rw [hspN]; have := g.al; omega, by rw [hspN]; omega, fun i hi => ?_⟩,
    ⟨fun i hi => ?_, gr.nw, ?_⟩, fun i hi => ?_, ?_, ?_, ?_⟩
  · rw [show m.regs.SP.toBitVec - BitVec.ofNat 64 192 = stackBelow m 192 from rfl, hsb]
    exact hfr.kept _ (mapped_stack0 hpre i (by omega))
  · rw [hrcl] at hi
    rw [rc_same g gr hfr hpro hi]
    exact hpre.2.2.1.1 i (by rw [hrcl]; exact hi)
  · show _ + 192 ≤ (stackBelow m 192).toNat ∨ (stackBelow m 192).toNat + 192 ≤ _
    rw [hsb, hsbN]
    have := gr.rs
    omega
  · rw [hx0]
    exact hfr.kept _ (mapped_frame0 hpre i (by omega))
  · show m.regs.X0.toBitVec.toNat + 200 ≤ _
    rw [hx0, hf]
    have := (spAt m0).isLt
    omega
  · show m.regs.X0.toBitVec.toNat + 200 ≤ (stackBelow m 192).toNat ∨
      (stackBelow m 192).toNat + 192 ≤ m.regs.X0.toBitVec.toNat
    rw [hx0, hsb, hsbN, hf]
    omega
  · show m.regs.X0.toBitVec.toNat + 200 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ m.regs.X0.toBitVec.toNat
    rw [hx0, hf]
    have := gr.rs
    omega

/-- **`keccak_f` on the state**: what the frame keeps, the state permuted. -/
theorem kf_post [Kraken.Labels] {m0 m1 m m' : MachineData} (hpre : HashPre m0) (hfr : Fr m0 m1 m)
    (hx0 : m.regs.X0.toBitVec = frAt m0) (hpost : KeccakFPost m m') :
    Fr m0 m1 m' ∧ stOf m0 m' = keccakF (stOf m0 m) := by
  have g := geo_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  obtain ⟨hbytesK, hsameK, hsavedK⟩ := hpost
  have hX0 : m.regs.X0.toBitVec = _ := hx0
  have hsb : stackBelow m 192 = frAt m0 - 192#64 := by rw [stackBelow, hfr.sp]
  rw [hX0] at hbytesK
  rw [hX0, show keccakFStack = 192 from rfl, hsb] at hsameK
  have hsbN := stk_toNat g
  refine ⟨hfr.call hsavedK fun p hp => hsameK p fun hr => hp ?_, ?_⟩
  · have hlt := (spAt m0).isLt
    rw [chgF_iff g]
    rcases hr with hr | hr
    · have := (inRange_iff (show (frAt m0).toNat + 200 ≤ 2 ^ 64 by omega)).mp hr
      omega
    · have := (inRange_iff (show (frAt m0 - 192#64).toNat + 192 ≤ 2 ^ 64 by omega)).mp hr
      omega
  · have := bytesOf_of_bytesAt hbytesK
    rwa [keccakF, length_stateBytes, ← keccakF] at this

/-! ## Places -/

variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + b0Offset) :=
  b0_in_code.trans hp.1 (by simp [b0])
theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + b1Offset) :=
  b1_in_code.trans hp.1 (by simp [b1])
theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + b2Offset) :=
  b2_in_code.trans hp.1 (by simp [b2])
theorem hb2ab (hp : Placed code k) : (b2a ++ b2b).IsInfixAt Host.prog (k + b2Offset) := by
  rw [b2a, b2b, List.take_append_drop]
  exact hb2 hp
theorem hb2a (hp : Placed code k) : b2a.IsInfixAt Host.prog (k + b2Offset) :=
  (List.IsInfixAt.append (hb2ab hp)).1
theorem hb2b (hp : Placed code k) : b2b.IsInfixAt Host.prog (k + (b2Offset + b2a.length)) :=
  (List.IsInfixAt.append (hb2ab hp)).2
theorem hb3 (hp : Placed code k) : b3.IsInfixAt Host.prog (k + b3Offset) :=
  b3_in_code.trans hp.1 (by simp [b3])

theorem lbl_entry (hp : Placed code k) : Kraken.Labels.label! entryLabel = Host.addrOf (k + b0Offset) :=
  hp.label entry_at

end

end NativeRustcArm.Hasher.Hash
