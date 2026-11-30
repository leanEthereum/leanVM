module

public import X86Bridge.HashHasher
public import Statement.LeanVmGuest

/-!
# `Program::from`: the stacked bytecode is `bytecodeWords`, the IV `fiatShamirIv`, symbolically

`isa::Program::from` (`crates/isa/src/program.rs`) lays each instruction's bytecode tuple (`encode`: the opcode and
the offsets as `g_pow` words, a `SET` immediate's limbs, the flags) at bus coordinate `3 + i` of a vector of
`16 · n` zero words (`stackedW`), and hashes `TAG` and the vector's little-endian bytes with Keccak-256
(`verifier::fiat_shamir_iv`, `ivW`, over the x86 model's `HasherModel.keccak256L`).

Over a `g_pow` that is `x^e` on every `u32` (`GPowOk`, which `X86Bridge.Field.gpowM_eq_of_image` gives the binary's
`g_pow` in the loaded image), an instruction's sixteen words are `formal/`'s `instructionSlots`
(`slotsW_eq`), so the stacked bytecode is `bytecodeWords` (`stackedW_eq`) and the IV is `fiatShamirIv` of it
(`ivW_eq`): the IV is Keccak-256 of the same bytes through `X86Bridge.Hash.keccak256_eq`, never evaluated. For the
deployed guest (`guestProg`, its `2^19` instructions in offset form) the IV is `deployedSeed guestProgram`
(`ivW_guest`), given its offsets are `u32`s (`GuestOpsOk`).
-/

@[expose] public section

namespace X86Bridge.Decode

open LeanVM LeanVM.Protocol LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Arithmetization
open LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (fiatShamirIv)

/-! ## The model -/

/-- A flag word (`u64::from(bool)`). -/
def flagW (b : Bool) : BitVec 64 := if b then 1 else 0

/-- `DerefMode::f_pc`, `f_fp`. -/
def derefFlagsW : DerefMode → BitVec 64 × BitVec 64
  | .cell => (0, 0)
  | .pc => (1, 0)
  | .fp => (0, 1)

/-- `OutCells::flags`: `out_two`, `out_all`. -/
def outFlagsW : KeccakOutputCells → BitVec 64 × BitVec 64
  | .one => (0, 0)
  | .two => (1, 0)
  | .all => (1, 1)

/-- **`encode`**: an instruction's tuple after its pc, the opcode `g_pow(OP_*)`, the offsets as `g_pow` words, a
`SET` immediate's limbs and the flags, zero after them. `gp e` is `g_pow(e)`. -/
def encodeW (gp : ℕ → BitVec 64) : OffsetInstruction → List (BitVec 64)
  | .xor a b c => [gp 0, gp a, gp b, gp c, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .mul a b c => [gp 1, gp a, gp b, gp c, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .set o k0 k1 => [gp 2, gp o, BitVec.ofNat 64 k0, BitVec.ofNat 64 k1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .deref o1 o2 o3 mode =>
    [gp 3, gp o1, gp o2, gp o3, (derefFlagsW mode).1, (derefFlagsW mode).2, 0, 0, 0, 0, 0, 0, 0]
  | .jump oc od of => [gp 4, gp oc, gp od, gp of, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .keccak m0 m1 m2 m3 tail b8 cap out inOdd outOdd outCells =>
    [gp 5, gp m0, gp m1, gp m2, gp m3, gp tail, gp b8, gp cap, gp out, flagW inOdd, flagW outOdd,
      (outFlagsW outCells).1, (outFlagsW outCells).2]

/-- An instruction's sixteen bus coordinates: zero at `0` to `2` (`OPCODE_SLOT = 3`), then `encode`'s. -/
def slotsW (gp : ℕ → BitVec 64) (op : OffsetInstruction) : List (BitVec 64) := [0, 0, 0] ++ encodeW gp op

/-- **The stacked bytecode** of `Program::from`: word `s · n + pc` is coordinate `s` of instruction `pc`. -/
def stackedW (gp : ℕ → BitVec 64) (prog : List OffsetInstruction) : List (BitVec 64) :=
  (List.range 16).flatMap fun s ↦ prog.map fun op ↦ (slotsW gp op).getD s 0

/-- `TAG`'s bytes. -/
def tagW : List UInt8 := "leanvm-v1".toUTF8.toList

/-- **`fiat_shamir_iv`**: Keccak-256 of `TAG` and the stacked words' little-endian bytes, as its four lanes. -/
def ivW (stacked : List (BitVec 64)) : Digest :=
  let S := X86.Pilot.HasherModel.keccak256L (tagW ++ stacked.flatMap fun w ↦ wordBytes (UInt64.ofBitVec w))
  #v[X86.Model.Keccak.lane S 0, X86.Model.Keccak.lane S 1, X86.Model.Keccak.lane S 2, X86.Model.Keccak.lane S 3]

/-- `g_pow` is `x^e` on every `u32`. -/
def GPowOk (gp : ℕ → BitVec 64) : Prop := ∀ e < 2 ^ 32, gp e = (addressOfIndex e).toBitVec

/-- An instruction's offsets are `u32`s (`Op`'s fields). -/
def OpOk : OffsetInstruction → Prop
  | .xor a b c => a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ c < 2 ^ 32
  | .mul a b c => a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ c < 2 ^ 32
  | .set o _ _ => o < 2 ^ 32
  | .deref o1 o2 o3 _ => o1 < 2 ^ 32 ∧ o2 < 2 ^ 32 ∧ o3 < 2 ^ 32
  | .jump oc od of => oc < 2 ^ 32 ∧ od < 2 ^ 32 ∧ of < 2 ^ 32
  | .keccak m0 m1 m2 m3 tail b8 cap out _ _ _ =>
    m0 < 2 ^ 32 ∧ m1 < 2 ^ 32 ∧ m2 < 2 ^ 32 ∧ m3 < 2 ^ 32 ∧ tail < 2 ^ 32 ∧ b8 < 2 ^ 32 ∧ cap < 2 ^ 32 ∧
      out < 2 ^ 32

/-! ## An instruction's words -/

theorem limb0_ofLimbs (c0 c1 : K) : (E.ofLimbs c0 c1).limb 0 = c0 := rfl

theorem limb1_ofLimbs (c0 c1 : K) : (E.ofLimbs c0 c1).limb 1 = c1 := rfl

/-- **An instruction's sixteen words are `formal/`'s `instructionSlots`.** -/
theorem slotsW_eq {gp : ℕ → BitVec 64} (hg : GPowOk gp) {op : OffsetInstruction} (hop : OpOk op) :
    (instructionSlots op.toLeanIsaInstruction).toList.map (·.toBitVec) = slotsW gp op := by
  have h0 := hg 0 (by decide)
  have h1 := hg 1 (by decide)
  have h2 := hg 2 (by decide)
  have h3 := hg 3 (by decide)
  have h4 := hg 4 (by decide)
  have h5 := hg 5 (by decide)
  cases op with
  | xor a b c =>
    obtain ⟨ha, hb, hc⟩ := hop
    simp [instructionSlots, busEntry, OffsetInstruction.toLeanIsaInstruction, Opcode.busCode, slotsW, encodeW,
      h0, hg a ha, hg b hb, hg c hc]
  | mul a b c =>
    obtain ⟨ha, hb, hc⟩ := hop
    simp [instructionSlots, busEntry, OffsetInstruction.toLeanIsaInstruction, Opcode.busCode, slotsW, encodeW,
      h1, hg a ha, hg b hb, hg c hc]
  | set o k0 k1 =>
    simp [instructionSlots, busEntry, OffsetInstruction.toLeanIsaInstruction, Opcode.busCode, slotsW, encodeW,
      h2, hg o hop, OffsetInstruction.immediateWord, limb0_ofLimbs, limb1_ofLimbs, K.ofBits]
  | deref o1 o2 o3 mode =>
    obtain ⟨ha, hb, hc⟩ := hop
    cases mode <;>
      simp [instructionSlots, busEntry, OffsetInstruction.toLeanIsaInstruction, Opcode.busCode, slotsW, encodeW,
        h3, hg o1 ha, hg o2 hb, hg o3 hc, derefFlags, derefFlagsW]
  | jump oc od of =>
    obtain ⟨ha, hb, hc⟩ := hop
    simp [instructionSlots, busEntry, OffsetInstruction.toLeanIsaInstruction, Opcode.busCode, slotsW, encodeW,
      h4, hg oc ha, hg od hb, hg of hc]
  | keccak m0 m1 m2 m3 tail b8 cap out inOdd outOdd outCells =>
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := hop
    cases inOdd <;> cases outOdd <;> cases outCells <;>
      simp [instructionSlots, busEntry, OffsetInstruction.toLeanIsaInstruction, Opcode.busCode, slotsW, encodeW,
        h5, hg m0 q0, hg m1 q1, hg m2 q2, hg m3 q3, hg tail q4, hg b8 q5, hg cap q6, hg out q7, layoutFlagWord,
        keccakOutputFlags, flagW, outFlagsW]

theorem slotsW_getD {gp : ℕ → BitVec 64} (hg : GPowOk gp) {op : OffsetInstruction} (hop : OpOk op) (s : Fin 16) :
    ((instructionSlots op.toLeanIsaInstruction)[s]).toBitVec = (slotsW gp op).getD s 0 := by
  rw [← slotsW_eq hg hop, List.getD_eq_getElem?_getD, List.getElem?_map, Vector.getElem?_toList]
  simp

/-! ## The stacked bytecode -/

/-- **The stacked bytecode is `formal/`'s `bytecodeWords`**, for a program whose instruction `i` is `ops[i]`. -/
theorem stackedW_eq {gp : ℕ → BitVec 64} (hg : GPowOk gp) (P : LeanIsaProgram) (ops : List OffsetInstruction)
    (hlen : ops.length = 2 ^ P.logSize) (hok : ∀ op ∈ ops, OpOk op)
    (hP : ∀ i : Fin (2 ^ P.logSize), P.instructions i = (ops.getD i.val .padding).toLeanIsaInstruction) :
    (bytecodeWords P).map (·.toBitVec) = stackedW gp ops := by
  unfold bytecodeWords stackedW
  rw [List.map_flatMap, ← List.map_coe_finRange_eq_range (n := 16), List.flatMap_map]
  congr 1
  funext s
  rw [List.map_map]
  conv_rhs => rw [show ops = (List.finRange (2 ^ P.logSize)).map fun i ↦ ops.getD i.val .padding from by
    apply List.ext_getElem (by simp [hlen])
    intro n h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]]
  rw [List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, hP i]
  refine slotsW_getD hg (hok _ ?_) s
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact List.getElem_mem _

/-! ## The IV -/

/-- **The IV is `formal/`'s `fiatShamirIv`**: Keccak-256 of the same bytes (`keccak256_eq`), never evaluated. -/
theorem ivW_eq (words : List K) : fiatShamirIv words = ivW (words.map (·.toBitVec)) := by
  have hπ : (LeanVM.Semantics.keccakF1600 : KeccakState → Id KeccakState) =
      fun s ↦ (pure (keccakF1600 s) : Id KeccakState) := rfl
  have h : fiatShamirIv words = keccak256 (LeanVM.Protocol.Verifier.versionTag ++ words.flatMap K.toBytes) := by
    unfold fiatShamirIv LeanVM.Protocol.Verifier.fiatShamirIvWith keccak256
    exact congrArg (fun π ↦ Id.run (keccak256With (m := Id) π
      (LeanVM.Protocol.Verifier.versionTag ++ words.flatMap K.toBytes))) hπ
  have hb : LeanVM.Protocol.Verifier.versionTag ++ words.flatMap K.toBytes =
      tagW ++ (words.map (·.toBitVec)).flatMap fun w ↦ wordBytes (UInt64.ofBitVec w) := by
    rw [List.flatMap_map]
    rfl
  rw [h, hb, X86Bridge.Hash.keccak256_eq]
  rfl

/-- **The IV of the stacked bytecode is the program's `fiatShamirIv`.** -/
theorem ivW_stacked {gp : ℕ → BitVec 64} (hg : GPowOk gp) (P : LeanIsaProgram) (ops : List OffsetInstruction)
    (hlen : ops.length = 2 ^ P.logSize) (hok : ∀ op ∈ ops, OpOk op)
    (hP : ∀ i : Fin (2 ^ P.logSize), P.instructions i = (ops.getD i.val .padding).toLeanIsaInstruction) :
    ivW (stackedW gp ops) = fiatShamirIv (bytecodeWords P) := by
  rw [ivW_eq, stackedW_eq hg P ops hlen hok hP]

/-! ## The deployed guest -/

/-- The deployed guest's `2^19` instructions in offset form, the padding after its code. -/
def guestProg : List OffsetInstruction := (List.range (2 ^ 19)).map fun i ↦ guestCode.getD i .padding

/-- The deployed guest's offsets are `u32`s. -/
def GuestOpsOk : Prop := ∀ op ∈ guestProg, OpOk op

theorem guestProg_length : guestProg.length = 2 ^ guestProgram.logSize := by
  simp [guestProg, guestProgram]

theorem guestProgram_instructions (i : Fin (2 ^ guestProgram.logSize)) :
    guestProgram.instructions i = (guestProg.getD i.val .padding).toLeanIsaInstruction := by
  have hi : i.val < 524288 := i.isLt
  simp [guestProg, guestProgram, List.getD_eq_getElem?_getD, List.getElem?_range hi]

/-- **The deployed guest's stacked bytecode is `bytecodeWords guestProgram`.** -/
theorem stackedW_guest {gp : ℕ → BitVec 64} (hg : GPowOk gp) (hok : GuestOpsOk) :
    (bytecodeWords guestProgram).map (·.toBitVec) = stackedW gp guestProg :=
  stackedW_eq hg guestProgram guestProg guestProg_length hok guestProgram_instructions

/-- **The deployed guest's IV is `deployedSeed guestProgram`.** -/
theorem ivW_guest {gp : ℕ → BitVec 64} (hg : GPowOk gp) (hok : GuestOpsOk) :
    ivW (stackedW gp guestProg) = LeanVM.Node.deployedSeed guestProgram :=
  ivW_stacked hg guestProgram guestProg guestProg_length hok guestProgram_instructions

end X86Bridge.Decode

end
