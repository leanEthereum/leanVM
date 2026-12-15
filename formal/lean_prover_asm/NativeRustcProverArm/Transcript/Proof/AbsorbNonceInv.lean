module

public import NativeRustcArm.Hasher.UpdateGeom
public import NativeProver.Transcript.Bytes
public import NativeRustcProverArm.Transcript.Proof.Frame
public import NativeRustcProverArm.Transcript.Proof.AbsorbNonceExec

/-!
# `transcript_absorb_nonce`: its contract and its states

The contract (`AbsorbNoncePre`, `AbsorbNoncePost`): a state of a sponge with no grind's challenge
waiting at X0 (240 bytes) becomes a state of the sponge that bound the nonce in X1
(`nonceBound`), with the stack `keccak_f`'s contract asks for below a 32-byte frame.

From the entry state `m0` (state at `fsAt m0`, SP `spAt m0`) and a state `m1` after the prologue
(`Pro`: X19, X20, X29 and X30 in the frame): what every later state keeps (`Fr`: the state's
address in X19, the nonce in X20, SP, X21 to X28, memory as `m1`'s but in the state and
`keccak_f`'s stack (`Chg`), every mapped byte), and the state at `.LAbsorbNonce_4` with `k`
scalars waiting in the lanes `A` (`Mid`). The addresses as numbers (`Geo`, `geo_of`), the words
and lanes a load reads (`load_word`, `bytesOf_lane`), the bytes of a zeroed rate (`rate_zeroed`),
the blocks' places and labels (`hb<k>`, `lbl_*`).
-/

namespace NativeRustcProverArm.Transcript

open NativeRustc NativeRustcArm ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.Arm
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

@[expose] public section

section
variable [Labels]

/-- `transcript_absorb_nonce`'s precondition. -/
def AbsorbNoncePre (m : MachineData) : Prop :=
  let fs := m.regs.X0.toBitVec
  StackOk m absorbNonceStackSize ∧ RcAt m absorbNonceStackSize ∧
    (∃ sponge, StateBytes (bytesOf m.dmem fs 240) sponge ∧ sponge.ground = none) ∧
    Mapped m.dmem fs 240 ∧ NoWrap fs 240 ∧
    Apart fs 240 (stackBelow m absorbNonceStackSize) absorbNonceStackSize ∧ Apart fs 240 rcAddr 192

/-- `transcript_absorb_nonce`'s postcondition. -/
def AbsorbNoncePost (m m' : MachineData) : Prop :=
  let fs := m.regs.X0.toBitVec
  (∀ sponge, StateBytes (bytesOf m.dmem fs 240) sponge → sponge.ground = none →
      StateBytes (bytesOf m'.dmem fs 240) (nonceBound sponge m.regs.X1)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange fs 240 p ∨
      InRange (stackBelow m absorbNonceStackSize) absorbNonceStackSize p) ∧ Saved m m'

end

end

namespace AbsorbNonce

open NativeRustc.Keccak LeanVM.Protocol.KeccakHash NativeRustcArm.Sym NativeRustcArm.Hasher
open NativeRustcArm.Hasher.Update (toNat_sub_ofNat stackBelow_toNat)
open NativeProver.Transcript

@[expose] public section

/-- The state's address at the entry. -/
def fsAt (m : MachineData) : BitVec 64 := m.regs.X0.toBitVec
/-- SP at the entry. -/
def spAt (m : MachineData) : BitVec 64 := m.regs.SP.toBitVec

/-- The nonce as a scalar: its word, then two zero limbs. -/
def nonceScalar (m : MachineData) : E := ofK (K.ofLane m.regs.X1)

/-- What the function changes after its prologue: the state and `keccak_f`'s stack, below the
frame. -/
def Chg (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (fsAt m0) 240 p ∨ InRange (spAt m0 - 224#64) 192 p

/-- **After the prologue**: the frame holds the registers the epilogue restores, and no other
byte changed. -/
structure Pro (m0 m1 : MachineData) : Prop where
  slots : ∀ p ∈ slots, BytesAt m1.dmem (spAt m0 - 32#64 + BitVec.ofNat 64 p.1)
    ((List.range 8).map (byteOf (m0.regs.getXReg p.2).toBitVec))
  same : SameOutside m0.dmem m1.dmem (InRange (spAt m0 - 32#64) 32)

/-- What every state after the prologue keeps. -/
structure Fr (m0 m1 m : MachineData) : Prop where
  x19 : (m.regs.getXReg .X19).toBitVec = fsAt m0
  x20 : m.regs.getXReg .X20 = m0.regs.X1
  sp : m.regs.SP.toBitVec = spAt m0 - 32#64
  saved : ∀ r ∈ [XReg.X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28],
    m.regs.getXReg r = m0.regs.getXReg r
  same : SameOutside m1.dmem m.dmem (Chg m0)
  kept : Kept m0.dmem m.dmem

/-- **`.LAbsorbNonce_4`**, with `k` scalars waiting in the lanes `A`. -/
structure Mid (m0 m1 : MachineData) (A : KeccakState) (k : Nat) (m : MachineData) : Prop where
  fr : Fr m0 m1 m
  x0 : (m.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 (4 * k)
  lanes : bytesOf m.dmem (fsAt m0 + BitVec.ofNat 64 32) 200 = lanesBytes A

/-- `AbsorbNoncePre`'s addresses as numbers. -/
structure Geo [Labels] (m0 : MachineData) : Prop where
  f : (fsAt m0).toNat + 240 ≤ 2 ^ 64
  s : 224 ≤ (spAt m0).toNat
  al : (spAt m0).toNat % 16 = 0
  fs : (fsAt m0).toNat + 240 ≤ (spAt m0).toNat - 224 ∨ (spAt m0).toNat ≤ (fsAt m0).toNat
  nw : rcAddr.toNat + 192 ≤ 2 ^ 64
  rs : rcAddr.toNat + 192 ≤ (spAt m0).toNat - 224 ∨ (spAt m0).toNat ≤ rcAddr.toNat
  fr : (fsAt m0).toNat + 240 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ (fsAt m0).toNat

end

public section

/-! ## Where things are -/

theorem geo_of [Labels] {m0 : MachineData} (hpre : AbsorbNoncePre m0) : Geo m0 := by
  obtain ⟨⟨hal, hs, -⟩, ⟨-, hnw, hrs⟩, -, -, hf, hfs, hfr⟩ := hpre
  have hs' : 224 ≤ m0.regs.SP.toNat := hs
  have hb : (stackBelow m0 absorbNonceStackSize).toNat = m0.regs.SP.toNat - 224 :=
    stackBelow_toNat hs'
  unfold Apart at hfs hrs
  rw [hb, show absorbNonceStackSize = 224 from rfl] at hfs hrs
  have e1 : (spAt m0).toNat = m0.regs.SP.toNat := rfl
  refine ⟨hf, hs', hal, ?_, hnw, ?_, hfr⟩
  · rw [e1]
    exact hfs.imp id fun h => by unfold fsAt; omega
  · rw [e1]
    exact hrs.imp id fun h => by omega

/-- What the function changes after its prologue, as numbers. -/
theorem chg_iff [Labels] {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    Chg m0 p ↔ ((fsAt m0).toNat ≤ p.toNat ∧ p.toNat < (fsAt m0).toNat + 240) ∨
      ((spAt m0).toNat - 224 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat - 32) := by
  have h224 : (spAt m0 - 224#64).toNat = (spAt m0).toNat - 224 := toNat_sub_ofNat g.s
  unfold Chg
  rw [inRange_iff g.f, inRange_iff (by rw [h224]; have := (spAt m0).isLt; omega), h224]
  have := g.s
  omega

/-- The frame, as numbers. -/
theorem frame_iff [Labels] {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    InRange (spAt m0 - 32#64) 32 p ↔
      (spAt m0).toNat - 32 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat := by
  have h32 : (spAt m0 - 32#64).toNat = (spAt m0).toNat - 32 :=
    toNat_sub_ofNat (by have := g.s; omega)
  rw [inRange_iff (by rw [h32]; have := (spAt m0).isLt; omega), h32]
  have := g.s
  omega

/-- Byte `i` of the frame, among the stack's bytes. -/
theorem stack_frame {s : BitVec 64} {i : Nat} :
    s - BitVec.ofNat 64 224 + BitVec.ofNat 64 (192 + i) = s - 32#64 + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := s.isLt
  omega

/-- `keccak_f`'s stack, below the frame. -/
theorem sp_sub_sub (s : BitVec 64) : s - 32#64 - BitVec.ofNat 64 192 = s - 224#64 := by
  rw [BitVec.sub_sub]
  rfl

/-- **The round constants are as at the entry** in any state after the prologue. -/
theorem rc_same [Labels] {m0 m1 m : MachineData} (g : Geo m0) (hpro : Pro m0 m1)
    (hfr : Fr m0 m1 m) {i : Nat} (hi : i < 192) :
    m.dmem.get? (rcAddr + BitVec.ofNat 64 i) = m0.dmem.get? (rcAddr + BitVec.ofNat 64 i) := by
  have ht := toNat_add_ofNat' (a := rcAddr) (i := i) (by have := g.nw; omega)
  rw [hfr.same _ (by rw [chg_iff g, ht]; have := g.fr; have := g.rs; omega),
    hpro.same _ (by rw [frame_iff g, ht]; have := g.rs; omega)]

/-- `Fr` after a step that keeps its registers and SP, changes memory only in `Chg` and unmaps
nothing. -/
theorem Fr.update {m0 m1 m m' : MachineData} (hf : Fr m0 m1 m)
    (hr : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28],
      m'.regs.getXReg r = m.regs.getXReg r)
    (hsp : m'.regs.SP = m.regs.SP) (hs : SameOutside m.dmem m'.dmem (Chg m0))
    (hk : Kept m.dmem m'.dmem) : Fr m0 m1 m' where
  x19 := by rw [hr .X19 (by simp)]; exact hf.x19
  x20 := by rw [hr .X20 (by simp)]; exact hf.x20
  sp := by rw [hsp]; exact hf.sp
  saved r h := by
    rw [hr r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)), hf.saved r h]
  same p hp := by rw [hs p hp]; exact hf.same p hp
  kept p hp := hk p (hf.kept p hp)

/-! ## Words and lanes in memory -/

/-- Byte `t` of a word. -/
theorem byteOf_toBitVec (w : UInt64) {t : Nat} (ht : t < 8) :
    byteOf w.toBitVec t = (w >>> (8 * t).toUInt64).toUInt8 := by
  have h := congrArg (·.getD t 0) (wordBytes_ofBitVec w.toBitVec)
  simpa [wordBytes, List.getD_eq_getElem?_getD, ht] using h.symm

/-- Byte `t` of a word's bytes. -/
theorem getD_wordBytes (w : UInt64) {t : Nat} (ht : t < 8) :
    (wordBytes w).getD t 0 = (w >>> (8 * t).toUInt64).toUInt8 := by
  simp [wordBytes, List.getD_eq_getElem?_getD, ht]

/-- The word a load reads where memory holds a word's bytes. -/
theorem load_word {env : Env} {r off N : Nat} {a : BitVec 64} (hb : env.base r = a)
    (hN : off + 8 ≤ N) (hmap : Mapped env.mem0 a N) {w : UInt64}
    (hw : bytesOf env.mem0 (a + BitVec.ofNat 64 off) 8 = wordBytes w) :
    env.load r off 8 = w.toBitVec := by
  have h := lane_ofBytes (length_wordBytes w)
  rw [littleEndianLane_wordBytes] at h
  rw [load_eq_bytesOf env hb hN hmap, ← bytesOf_add _ _ hN, hw]
  exact (congrArg UInt64.toBitVec h).symm

/-- **A lane in memory**: the 8 bytes at `8 i` of lanes' bytes are lane `i`'s. -/
theorem bytesOf_lane {d : DataMem} {a : BitVec 64} {A : KeccakState}
    (h : bytesOf d (a + BitVec.ofNat 64 32) 200 = lanesBytes A) {i : Nat} (hi : i < 25) :
    bytesOf d (a + BitVec.ofNat 64 (32 + 8 * i)) 8 = wordBytes (Keccak.lane A i) := by
  rw [← add_ofNat_add, bytesOf_add _ _ (n := 200) (by omega), h, lanesBytes_eq_stateBytes]
  refine ext_getD (by simp [Keccak.length_stateBytes, length_wordBytes]; omega) fun j hj => ?_
  have hj8 : j < 8 := by
    simp only [List.length_take, List.length_drop, Keccak.length_stateBytes] at hj
    omega
  rw [Native.Keccak.Proof.getD_take, ite_pos' hj8, Native.Keccak.Proof.getD_drop,
    getD_stateBytes, getD_wordBytes _ hj8, show (8 * i + j) / 8 = i by omega,
    show (8 * i + j) % 8 = j by omega]

/-- The bytes from `a` are those of a prefix, then the rest. -/
theorem bytesOf_split (d : DataMem) (a : BitVec 64) (n t : Nat) :
    bytesOf d a (n + t) = bytesOf d a n ++ bytesOf d (a + BitVec.ofNat 64 n) t := by
  simp only [NativeRustcArm.bytesOf, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, add_ofNat_add]

/-- **A zeroed rate**: where a block's writes into the lanes are zeros over the rate, the lanes
are the earlier ones with their rate zeroed. -/
theorem rate_zeroed [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r : Nat} {a : BitVec 64} (hr : env.regions[r]? = some (a, 240))
    (hfind : ∀ j < 200, findWrite r (32 + j) S.mem =
      if j < 128 then some (.lit 0, j % 8) else none)
    {A : KeccakState} (hA : bytesOf env.mem0 (a + BitVec.ofNat 64 32) 200 = lanesBytes A) :
    bytesOf m.dmem (a + BitVec.ofNat 64 32) 200 = lanesBytes (zeroRate A) := by
  rw [lanesBytes_zeroRate]
  refine ext_getD (by simp [length_bytesOf, length_lanesBytes, lanesSize]) fun j hj => ?_
  rw [length_bytesOf] at hj
  rw [getD_bytesOf _ _ hj, add_ofNat_add, hm.mem r a 240 hr (32 + j) (by omega)]
  unfold memByte
  rw [hfind j hj, List.getD_eq_getElem?_getD]
  by_cases h : j < 128
  · rw [ite_pos' h, List.getElem?_append_left (by simpa using h)]
    simp [Sym.eval, byteOf, h, -List.reduceReplicate]
  · rw [ite_neg' h, List.getElem?_append_right (by simp; omega), List.length_replicate,
      ← List.getD_eq_getElem?_getD, Native.Keccak.Proof.getD_drop,
      show 128 + (j - 128) = j by omega, ← hA, getD_bytesOf _ _ hj, add_ofNat_add]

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
theorem hb4 (hp : Placed code k) : b4.IsInfixAt Host.prog (k + b4Offset) :=
  b4_in_code.trans hp.1 (by simp [b4])
theorem hb5 (hp : Placed code k) : b5.IsInfixAt Host.prog (k + b5Offset) :=
  b5_in_code.trans hp.1 (by simp [b5])
theorem hb6 (hp : Placed code k) : b6.IsInfixAt Host.prog (k + b6Offset) :=
  b6_in_code.trans hp.1 (by simp [b6])

theorem lbl_entry (hp : Placed code k) : Labels.label entryLabel = Host.addrOf (k + b0Offset) :=
  hp.label entry_at
theorem lbl_3 (hp : Placed code k) : Labels.label label_3 = Host.addrOf (k + b4Offset) :=
  hp.label label_3_at
theorem lbl_4 (hp : Placed code k) : Labels.label label_4 = Host.addrOf (k + b5Offset) :=
  hp.label label_4_at

end

end AbsorbNonce

end NativeRustcProverArm.Transcript
