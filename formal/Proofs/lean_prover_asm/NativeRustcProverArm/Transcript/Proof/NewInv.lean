module

public import Bridge.ProverAsm.Statement.Transcript.Arm
public import NativeProver.Transcript.Bytes
public import NativeRustcArm.Hasher.FinalizeC
public import NativeRustcProverArm.Transcript.Proof.Rodata
public import NativeRustcProverArm.Transcript.Proof.NewExec
public import Mathlib.Data.List.GetD

/-!
# `transcript_new`: its contract, where things are, what its states keep

`transcript_new(fs, iv, public_input)` (X0, X1, X2): the 240 bytes at `fs` become a state of the
sponge seeded with the digests at `iv` and `public_input` (`NewPre`, `NewPost`).

From the entry state `m0` (state at `fsAt m0`, digests at `ivAt m0` and `piAt m0`, SP `spAt m0`;
the frame of 336 bytes at `frAt m0`): `NewPre`'s addresses as numbers (`Geo`, `geo_of`); what the
prologue leaves (`Pro`: the callee-saved registers in the frame); what every later state keeps
(`Fr`: SP, the state's address in X19, X20 to X27 as at the entry, memory as after the prologue
but in the frame's first 304 bytes, `keccak_f`'s stack and the state (`ChgF`), every mapped byte);
the round constants stay as at the entry (`rc_same`); `keccak_f` on the lanes (`kf_pre`,
`kf_post`); the bytes the code leaves are a seeded state (`stateBytes_seeded`). The blocks' places
and labels (`hb<k>`, `lbl_entry`).
-/

namespace NativeRustcProverArm.Transcript

open NativeRustc NativeRustcArm ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.Arm
open LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

@[expose] public section

variable [Kraken.Labels]

/-- `transcript_new`'s precondition. -/
def NewPre (m : MachineData) : Prop :=
  let fs := m.regs.X0.toBitVec; let iv := m.regs.X1.toBitVec; let pi := m.regs.X2.toBitVec
  StackOk m newStackSize ∧ RcAt m newStackSize ∧ Mapped m.dmem fs stateSize ∧ NoWrap fs stateSize ∧
    Mapped m.dmem iv digestSize ∧ NoWrap iv digestSize ∧ Mapped m.dmem pi digestSize ∧
    NoWrap pi digestSize ∧ Apart fs stateSize (stackBelow m newStackSize) newStackSize ∧
    Apart iv digestSize (stackBelow m newStackSize) newStackSize ∧
    Apart pi digestSize (stackBelow m newStackSize) newStackSize ∧ Apart fs stateSize rcAddr 192

/-- `transcript_new`'s postcondition. -/
def NewPost (m m' : MachineData) : Prop :=
  let fs := m.regs.X0.toBitVec; let iv := m.regs.X1.toBitVec; let pi := m.regs.X2.toBitVec
  (∀ ivDigest piDigest, BytesAt m.dmem iv (digestBytes ivDigest) →
      BytesAt m.dmem pi (digestBytes piDigest) →
      StateBytes (bytesOf m'.dmem fs stateSize) (seeded ivDigest piDigest)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange fs stateSize p ∨
      InRange (stackBelow m newStackSize) newStackSize p) ∧ Saved m m'

end

end NativeRustcProverArm.Transcript

namespace NativeRustcProverArm.Transcript.New

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm NativeRustcArm.Hasher
open Native.Keccak.Proof NativeProver.Transcript
open ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.Arm
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The state's address at the entry. -/
def fsAt (m : MachineData) : BitVec 64 := m.regs.X0.toBitVec
/-- The IV's address at the entry. -/
def ivAt (m : MachineData) : BitVec 64 := m.regs.X1.toBitVec
/-- The public input's address at the entry. -/
def piAt (m : MachineData) : BitVec 64 := m.regs.X2.toBitVec
/-- SP at the entry. -/
def spAt (m : MachineData) : BitVec 64 := m.regs.SP.toBitVec
/-- The frame's address. -/
def frAt (m : MachineData) : BitVec 64 := spAt m - 336#64

/-- The lanes' 200 bytes in the frame of `m`. -/
def stOf (m0 m : MachineData) : List UInt8 := bytesOf m.dmem (frAt m0 + BitVec.ofNat 64 32) 200

/-- The frame's byte `i` in `m`. -/
def frByte (m0 m : MachineData) (i : Nat) : UInt8 := (m.dmem.get? (frAt m0 + BitVec.ofNat 64 i)).getD 0

/-- What the states after the prologue change: `keccak_f`'s stack, the frame's first 304 bytes and
the state. -/
def ChgF (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (frAt m0 - 192#64) 496 p ∨ InRange (fsAt m0) 240 p

/-- What the prologue leaves: memory as at the entry but in the frame, the callee-saved registers
in their slots. -/
structure Pro (m0 m1 : MachineData) : Prop where
  same : SameOutside m0.dmem m1.dmem (InRange (frAt m0) 336)
  slots : ∀ p ∈ slots, BytesAt m1.dmem (frAt m0 + BitVec.ofNat 64 p.1)
    ((List.range 8).map (byteOf (m0.regs.getXReg p.2).toBitVec))

/-- What every state after the prologue `m1` keeps. -/
structure Fr (m0 m1 m : MachineData) : Prop where
  sp : m.regs.SP.toBitVec = frAt m0
  x19 : (m.regs.getXReg .X19).toBitVec = fsAt m0
  saved : ∀ r ∈ [XReg.X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27],
    m.regs.getXReg r = m0.regs.getXReg r
  same : SameOutside m1.dmem m.dmem (ChgF m0)
  kept : Kept m0.dmem m.dmem

/-- `NewPre`'s addresses as numbers. -/
structure Geo (m0 : MachineData) : Prop where
  fs : (fsAt m0).toNat + 240 ≤ 2 ^ 64
  iv : (ivAt m0).toNat + 32 ≤ 2 ^ 64
  pi : (piAt m0).toNat + 32 ≤ 2 ^ 64
  s : 528 ≤ (spAt m0).toNat
  al : (spAt m0).toNat % 16 = 0
  fsS : (fsAt m0).toNat + 240 ≤ (spAt m0).toNat - 528 ∨ (spAt m0).toNat ≤ (fsAt m0).toNat
  ivS : (ivAt m0).toNat + 32 ≤ (spAt m0).toNat - 528 ∨ (spAt m0).toNat ≤ (ivAt m0).toNat
  piS : (piAt m0).toNat + 32 ≤ (spAt m0).toNat - 528 ∨ (spAt m0).toNat ≤ (piAt m0).toNat

/-- The round constants' place as numbers. -/
structure GeoRc [Kraken.Labels] (m0 : MachineData) : Prop where
  nw : rcAddr.toNat + 192 ≤ 2 ^ 64
  rs : rcAddr.toNat + 192 ≤ (spAt m0).toNat - 528 ∨ (spAt m0).toNat ≤ rcAddr.toNat
  fs : (fsAt m0).toNat + 240 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ (fsAt m0).toNat

end

public section

theorem geo_of {m0 : MachineData} [Kraken.Labels] (hpre : NewPre m0) : Geo m0 := by
  obtain ⟨⟨hal, hs, -⟩, -, -, hfs, -, hiv, -, hpi, hfsS, hivS, hpiS, -⟩ := hpre
  have hs' : 528 ≤ m0.regs.SP.toNat := hs
  have hb : (stackBelow m0 newStackSize).toNat = m0.regs.SP.toNat - 528 :=
    Finalize.toNat_sub_ofNat' hs'
  have e1 : (spAt m0).toNat = m0.regs.SP.toNat := rfl
  have hu : newStackSize = 528 := rfl
  have hst : stateSize = 240 := rfl
  have hdg : digestSize = 32 := rfl
  unfold Apart at hfsS hivS hpiS
  rw [hb] at hfsS hivS hpiS
  refine ⟨hfs, hiv, hpi, hs', hal, ?_, ?_, ?_⟩
  · rw [e1]
    exact hfsS.imp id fun h => by unfold fsAt; omega
  · rw [e1]
    exact hivS.imp id fun h => by unfold ivAt; omega
  · rw [e1]
    exact hpiS.imp id fun h => by unfold piAt; omega

theorem geoRc_of {m0 : MachineData} [Kraken.Labels] (hpre : NewPre m0) : GeoRc m0 := by
  obtain ⟨⟨-, hs, -⟩, ⟨-, hnw, hrs⟩, -, -, -, -, -, -, -, -, -, hfs⟩ := hpre
  have hs' : 528 ≤ m0.regs.SP.toNat := hs
  have hb : (stackBelow m0 newStackSize).toNat = m0.regs.SP.toNat - 528 :=
    Finalize.toNat_sub_ofNat' hs'
  have e1 : (spAt m0).toNat = m0.regs.SP.toNat := rfl
  have hu : newStackSize = 528 := rfl
  unfold Apart at hrs
  rw [hb] at hrs
  refine ⟨hnw, ?_, hfs⟩
  rw [e1]
  exact hrs.imp id fun h => by omega

theorem frAt_toNat {m0 : MachineData} (g : Geo m0) : (frAt m0).toNat = (spAt m0).toNat - 336 :=
  Finalize.toNat_sub_ofNat' (by have := g.s; omega)

theorem stk_toNat {m0 : MachineData} (g : Geo m0) : (frAt m0 - 192#64).toNat = (spAt m0).toNat - 528 := by
  rw [Finalize.toNat_sub_ofNat' (by rw [frAt_toNat g]; have := g.s; omega), frAt_toNat g]
  omega

/-- What the states change, as numbers. -/
theorem chgF_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    ChgF m0 p ↔ (spAt m0).toNat - 528 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat - 32 ∨
      (fsAt m0).toNat ≤ p.toNat ∧ p.toNat < (fsAt m0).toNat + 240 := by
  have h := stk_toNat g
  have := g.s
  unfold ChgF
  rw [inRange_iff (by rw [h]; have := (spAt m0).isLt; omega), inRange_iff g.fs, h]
  omega

/-- The frame, as numbers. -/
theorem frame_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    InRange (frAt m0) 336 p ↔ (spAt m0).toNat - 336 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat := by
  have hf := frAt_toNat g
  rw [inRange_iff (by rw [hf]; have := (spAt m0).isLt; omega), hf]
  have := g.s
  omega

/-- **The round constants are as at the entry** in any state after the prologue. -/
theorem rc_same {m0 m1 m : MachineData} [Kraken.Labels] (g : Geo m0) (gr : GeoRc m0) (hfr : Fr m0 m1 m)
    (hpro : Pro m0 m1) {i : Nat} (hi : i < 192) :
    m.dmem.get? (rcAddr + BitVec.ofNat 64 i) = m0.dmem.get? (rcAddr + BitVec.ofNat 64 i) := by
  have ht := toNat_add_ofNat' (a := rcAddr) (i := i) (by have := gr.nw; omega)
  rw [hfr.same _ (by rw [chgF_iff g, ht]; have := gr.rs; have := gr.fs; omega),
    hpro.same _ (by rw [frame_iff g, ht]; have := gr.rs; omega)]

/-- The frame and `keccak_f`'s stack below it are mapped at the entry. -/
theorem mapped_stack0 {m0 : MachineData} [Kraken.Labels] (hpre : NewPre m0) :
    Mapped m0.dmem (frAt m0 - 192#64) 528 := fun i hi => by
  have := hpre.1.2.2 i hi
  rwa [show m0.regs.SP.toBitVec - BitVec.ofNat 64 newStackSize = frAt m0 - 192#64 by
    rw [frAt, spAt, BitVec.sub_sub]; rfl] at this

theorem frame_sub_add {m0 : MachineData} (g : Geo m0) {i : Nat} (hi : i < 336) :
    frAt m0 - 192#64 + BitVec.ofNat 64 (192 + i) = frAt m0 + BitVec.ofNat 64 i := by
  have hf := frAt_toNat g
  have := g.s
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat' (by rw [stk_toNat g]; have := (spAt m0).isLt; omega),
    toNat_add_ofNat' (by have := (spAt m0).isLt; omega), stk_toNat g]
  omega

/-- The frame is mapped at the entry. -/
theorem mapped_frame0 {m0 : MachineData} [Kraken.Labels] (hpre : NewPre m0) :
    Mapped m0.dmem (frAt m0) 336 := fun i hi => by
  rw [← frame_sub_add (geo_of hpre) hi]
  exact mapped_stack0 hpre (192 + i) (by omega)

/-- `Fr` after a step that keeps SP and X19 to X27, changes memory only in `ChgF` and unmaps
nothing. -/
theorem Fr.update {m0 m1 m m' : MachineData} (hf : Fr m0 m1 m)
    (hr : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27],
      m'.regs.getXReg r = m.regs.getXReg r)
    (hsp : m'.regs.SP = m.regs.SP) (hs : SameOutside m.dmem m'.dmem (ChgF m0))
    (hk : Kept m.dmem m'.dmem) : Fr m0 m1 m' where
  sp := by rw [hsp]; exact hf.sp
  x19 := by rw [hr .X19 (by simp)]; exact hf.x19
  saved r h := by
    rw [hr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | h | h | h | h | h <;> simp [h]), hf.saved r h]
  same p hp := by rw [hs p hp]; exact hf.same p hp
  kept p hp := hk p (hf.kept p hp)

/-- `Fr` after a callee that keeps the callee-saved registers and SP. -/
theorem Fr.call {m0 m1 m m' : MachineData} (hf : Fr m0 m1 m) (hsv : Saved m m')
    (hs : SameOutside m.dmem m'.dmem (ChgF m0)) : Fr m0 m1 m' :=
  hf.update (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsv.1 _ rfl)
    hsv.2.1 hs hsv.2.2

/-- The frame's environment: region 0 the frame. -/
theorem wf_frame {m0 m1 m : MachineData} [Kraken.Labels] (hpre : NewPre m0) (hfr : Fr m0 m1 m) :
    (Env.ofMachine m [(frAt m0, 336)]).WF :=
  Env.wf_of ⟨⟨fun i hi => hfr.kept _ (mapped_frame0 hpre i hi), by
    show _ + 336 ≤ _; rw [frAt_toNat (geo_of hpre)]; have := (spAt m0).isLt; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)

theorem base_frame (m : MachineData) (rest : List (BitVec 64 × Nat)) (F : BitVec 64) :
    (Env.ofMachine m ((F, 336) :: rest)).base 0 = F :=
  Env.base_ofMachine m _ _ rfl

/-- A byte of the frame after a block, from the block's writes. -/
theorem frByte_match {m0 m' m : MachineData} [Kraken.Labels] {rest : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine m' ((frAt m0, 336) :: rest)) S m) {i : Nat} (hi : i < 336) :
    frByte m0 m i = (memByte (Env.ofMachine m' ((frAt m0, 336) :: rest)) S.mem 0 (frAt m0) i).getD 0 := by
  unfold frByte
  rw [hm.mem 0 _ 336 rfl i hi]

/-! ## `keccak_f` on the lanes -/

/-- `keccak_f`'s precondition, called with SP the frame and X0 the lanes. -/
theorem kf_pre [Kraken.Labels] {m0 m1 m : MachineData} (hpre : NewPre m0) (hpro : Pro m0 m1)
    (hfr : Fr m0 m1 m) (hx0 : m.regs.X0.toBitVec = frAt m0 + BitVec.ofNat 64 32) : KeccakFPre m := by
  have g := geo_of hpre
  have gr := geoRc_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hlt := (spAt m0).isLt
  have hspN : m.regs.SP.toNat = (spAt m0).toNat - 336 := by
    show m.regs.SP.toBitVec.toNat = _
    rw [hfr.sp, hf]
  have hsb : stackBelow m 192 = frAt m0 - 192#64 := by rw [stackBelow, hfr.sp]
  have hsbN := stk_toNat g
  have hx0N : m.regs.X0.toBitVec.toNat = (spAt m0).toNat - 304 := by
    rw [hx0, toNat_add_ofNat' (by omega), hf]
    omega
  have hrcl : rcBytes.length = 192 := length_rcBytes
  simp only [KeccakFPre, keccakFStack]
  refine ⟨⟨by rw [hspN]; have := g.al; omega, by rw [hspN]; omega, fun i hi => ?_⟩,
    ⟨fun i hi => ?_, gr.nw, ?_⟩, fun i hi => ?_, ?_, ?_, ?_⟩
  · rw [show m.regs.SP.toBitVec - BitVec.ofNat 64 192 = stackBelow m 192 from rfl, hsb]
    exact hfr.kept _ (mapped_stack0 hpre i (by omega))
  · rw [hrcl] at hi
    rw [rc_same g gr hfr hpro hi]
    exact hpre.2.1.1 i (by rw [hrcl]; exact hi)
  · show _ + 192 ≤ (stackBelow m 192).toNat ∨ (stackBelow m 192).toNat + 192 ≤ _
    rw [hsb, hsbN]
    have := gr.rs
    omega
  · rw [hx0, add_ofNat_add]
    exact hfr.kept _ (mapped_frame0 hpre _ (by omega))
  · show m.regs.X0.toBitVec.toNat + 200 ≤ _
    rw [hx0N]
    omega
  · show m.regs.X0.toBitVec.toNat + 200 ≤ (stackBelow m 192).toNat ∨
      (stackBelow m 192).toNat + 192 ≤ m.regs.X0.toBitVec.toNat
    rw [hx0N, hsb, hsbN]
    omega
  · show m.regs.X0.toBitVec.toNat + 200 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ m.regs.X0.toBitVec.toNat
    rw [hx0N]
    have := gr.rs
    omega

/-- **`keccak_f` on the lanes**: what the frame keeps, the lanes permuted, the frame's other
bytes as they were. -/
theorem kf_post [Kraken.Labels] {m0 m1 m m' : MachineData} (hpre : NewPre m0) (hfr : Fr m0 m1 m)
    (hx0 : m.regs.X0.toBitVec = frAt m0 + BitVec.ofNat 64 32) (hpost : KeccakFPost m m') :
    Fr m0 m1 m' ∧ stOf m0 m' = keccakF (stOf m0 m) ∧
      ∀ i < 336, ¬(32 ≤ i ∧ i < 232) → frByte m0 m' i = frByte m0 m i := by
  have g := geo_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hlt := (spAt m0).isLt
  obtain ⟨hbytesK, hsameK, hsavedK⟩ := hpost
  have hX0 : m.regs.X0.toBitVec = _ := hx0
  have hsb : stackBelow m 192 = frAt m0 - 192#64 := by rw [stackBelow, hfr.sp]
  rw [hX0] at hbytesK
  rw [hX0, show keccakFStack = 192 from rfl, hsb] at hsameK
  have hsbN := stk_toNat g
  have hlanes : (frAt m0 + BitVec.ofNat 64 32).toNat = (spAt m0).toNat - 304 := by
    rw [toNat_add_ofNat' (by omega), hf]
    omega
  have hin : ∀ p, InRange (frAt m0 + BitVec.ofNat 64 32) 200 p ∨ InRange (frAt m0 - 192#64) 192 p →
      (spAt m0).toNat - 528 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat - 336 ∨
        (spAt m0).toNat - 304 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat - 104 := by
    intro p hr
    rcases hr with hr | hr
    · have := (inRange_iff (show (frAt m0 + BitVec.ofNat 64 32).toNat + 200 ≤ 2 ^ 64 by omega)).mp hr
      omega
    · have := (inRange_iff (show (frAt m0 - 192#64).toNat + 192 ≤ 2 ^ 64 by omega)).mp hr
      omega
  refine ⟨hfr.call hsavedK fun p hp => hsameK p fun hr => hp ?_, ?_, fun i hi hni => ?_⟩
  · rw [chgF_iff g]
    have := hin p hr
    omega
  · have := bytesOf_of_bytesAt hbytesK
    rwa [keccakF, Keccak.length_stateBytes, ← keccakF] at this
  · unfold frByte
    rw [hsameK _ fun hr => by
      have := hin _ hr
      rw [toNat_add_ofNat' (by omega), hf] at this
      omega]

/-! ## The bytes of a seeded state -/

/-- **The bytes `transcript_new` leaves are a seeded state**: a zero tag, a zeroed rate, the
capacity of the permuted seed and a zero count, whatever the 24 bytes after the tag. -/
theorem stateBytes_seeded {bytes : List UInt8} (iv publicInput : Digest256)
    (hlen : bytes.length = 240) (htag : ∀ j < 8, bytes.getD j 0 = 0)
    (hrate : ∀ j, 32 ≤ j → j < 160 → bytes.getD j 0 = 0)
    (hcap : ∀ j, 160 ≤ j → j < 232 → bytes.getD j 0 =
      (keccakF (digestBytes iv ++ digestBytes publicInput ++ List.replicate 136 0)).getD (j - 32) 0)
    (hcount : ∀ j, 232 ≤ j → j < 240 → bytes.getD j 0 = 0) :
    StateBytes bytes (seeded iv publicInput) := by
  have hspare : ((bytes.drop 8).take 24).length = scalarSize := by
    rw [List.length_take, List.length_drop, hlen]
    rfl
  have hsplit : bytes = bytes.take 8 ++ ((bytes.drop 8).take 24 ++
      ((bytes.drop 32).take 200 ++ bytes.drop 232)) := by
    rw [show bytes.drop 232 = (bytes.drop 32).drop 200 by rw [List.drop_drop],
      List.take_append_drop, show bytes.drop 32 = (bytes.drop 8).drop 24 by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  have h1 : bytes.take 8 = List.replicate 8 0 :=
    ext_getD (by rw [List.length_take, hlen]; rfl) fun j hj => by
      rw [List.length_take, hlen] at hj
      rw [getD_take, ite_pos' (by omega), htag j (by omega), List.getD_replicate _ (by omega)]
  have h3 : (bytes.drop 32).take 200 = List.replicate 128 0 ++
      (keccakF (digestBytes iv ++ digestBytes publicInput ++ List.replicate 136 0)).drop 128 :=
    ext_getD (by
      rw [List.length_take, List.length_drop, hlen, List.length_append, List.length_drop, keccakF,
        Keccak.length_stateBytes]
      rfl) fun j hj => by
      rw [List.length_take, List.length_drop, hlen] at hj
      rw [getD_take, ite_pos' (by omega), getD_drop]
      by_cases h : j < 128
      · rw [hrate _ (by omega) (by omega), List.getD_append _ _ _ _ (by simpa using h),
          List.getD_replicate _ h]
      · rw [hcap _ (by omega) (by omega), List.getD_append_right _ _ _ _ (by simp; omega),
          List.length_replicate, getD_drop, show 32 + j - 32 = 128 + (j - 128) by omega]
  have h4 : bytes.drop 232 = List.replicate 8 0 :=
    ext_getD (by rw [List.length_drop, hlen]; rfl) fun j hj => by
      rw [List.length_drop, hlen] at hj
      rw [getD_drop, hcount _ (by omega) (by omega), List.getD_replicate _ (by omega)]
  have hbytes : bytes = groundBytes none ((bytes.drop 8).take 24) ++
      lanesBytes (duplexLanes (seedInput iv publicInput)) ++ wordBytes 0 := by
    refine hsplit.trans ?_
    rw [h1, h3, h4, groundBytes_none, duplexLanes, lanesBytes_zeroRate, ← keccakF_lanesBytes,
      lanesBytes_seedInput, show wordBytes 0 = List.replicate 8 0 from rfl]
    simp only [List.append_assoc]
  rw [hbytes]
  exact stateBytes_of_holds (holds_seeded iv publicInput) hspare

/-! ## Places -/

variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + b0Offset) :=
  b0_in_code.trans hp.1 (by simp [b0])
theorem hb0ab (hp : Placed code k) : (b0a ++ b0b).IsInfixAt Host.prog (k + b0Offset) := by
  rw [b0a, b0b, List.take_append_drop]
  exact hb0 hp
theorem hb0a (hp : Placed code k) : b0a.IsInfixAt Host.prog (k + b0Offset) :=
  (List.IsInfixAt.append (hb0ab hp)).1
theorem hb0b (hp : Placed code k) : b0b.IsInfixAt Host.prog (k + (b0Offset + b0a.length)) :=
  (List.IsInfixAt.append (hb0ab hp)).2
theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + b1Offset) :=
  b1_in_code.trans hp.1 (by simp [b1])
theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + b2Offset) :=
  b2_in_code.trans hp.1 (by simp [b2])

theorem lbl_entry (hp : Placed code k) : Kraken.Labels.label! entryLabel = Host.addrOf (k + b0Offset) :=
  hp.label entry_at

end

end NativeRustcProverArm.Transcript.New
