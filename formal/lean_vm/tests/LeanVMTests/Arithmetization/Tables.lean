import LeanVM.Arithmetization.Boundary
import LeanVM.Arithmetization.Channels
import LeanVM.Semantics.Lemmas
import Clean.Air.Balance
import LeanVM.Arithmetization.Tables.Xor
import LeanVM.Arithmetization.Tables.MulNative
import LeanVM.Arithmetization.Tables.SetConstant
import LeanVM.Arithmetization.Tables.Deref
import LeanVM.Arithmetization.Tables.Jump
import LeanVM.Arithmetization.Tables.Keccak
import Clean.Circuit.WitnessGeneration
import LeanVM.Parameters.MulN
import LeanVM.Guest.Value.FieldBits
import LeanVM.GetElemDecide
import LeanVM.Parameters.Field

/-!
# Tests: the boundary, the channels and the tables

The parts, in order:

* The boundary blocks
* The bus channels
* The six opcode tables
-/

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization

/-!
## The boundary blocks

A classic test for kernel evaluation: the fixtures decide `E` arithmetic in the kernel. One
prover data serves the three blocks, a four-word image (`κ = 2`) read through `imageOf` at
literal indices as in the channel and table tests, beside a two-slot program `bProg` (`logSize =
1`), a `Program` value: the program is public and no table of the data.

The three components are pinned to the Rust blocks (`layout.rs`) as data: each is a
push at count `1` and a pull at the finalize count, on its channel pair, the pull Clean's
direction `.pull` at multiplicity `1`; the verifier of a program is a `Verifier.Program`, whose
operations are its two interactions and nothing else (no witness), whose constraints hold for
every public input, and which pulls the program's sentinel as a constant, `g^1` for the
fixture's two-slot program. The two blocks are preallocated components: the memory block's
`2^κ` rows with the index column fixed to `g^i` (`memMode_fixedAt`), the bytecode block's
`2^N` rows with the counter and the entry fixed to the program's (`bytecodeMode_fixedAt`), each
named so that Clean derives the prover data from its rows (`"mem"`, `"bytecode"`).
`PublicIO` flattens to the four lanes.

For the two seed blocks: the honest row of a word is bound (`MemSpec`), the honest row of a
slot decodes (`BytecodeDecodes`, the block's `Spec`) and is the program's (`BytecodeBindings
bProg`, the per-row reading of `BytecodeRowsAreTheProgram`, unstated by the block), and the row
`memRowOf`/`bytecodeRowOf` builds from the image or the program alone is the honest row and
satisfies the constraints `main` emits (`mem_word_complete`, `bytecode_entry_complete`), with
any finalize count, `0` included, since nothing checks the finalize counts (specification
§6.2). Rejections use actual rows and the blocks' own theorems: a changed limb, the address `0`
and an address past the image fail `MemSpec` and hence the constraints in
every environment over the data (read back through `soundness`); a nonzero spare slot
fails `BytecodeDecodes` the same way, over any data; a
changed opcode and a counter past the program are accepted by the block's circuit, whose `Spec`
names no program, and rejected by `BytecodeBindings bProg`, which the block's fixed columns
enforce (`bytecodeMode_fixedAt`, tested last).
-/

namespace LeanVMTests.Arithmetization.Boundary

/-! ### The fixture: four words, two slots -/

/-- The image: four words, `κ = 2`. -/
def memWords : Array (Vector K 2) := #[#v[1, K.ofBits 2], #v[K.ofBits 4, K.ofBits 5], #v[K.ofBits 7, K.ofBits 8], #v[0, 0]]

/-- The program: an `XOR` and a `JUMP`, `logSize = 1`, a `Program` value (public, not data). -/
def bProg : LeanIsaProgram := ⟨1,
    by decide, ![.xor (addressOfIndex 2) (addressOfIndex 3) (addressOfIndex 4), .jump 1 1 1]⟩

/-- The prover data, its one table matched on arity so that the kernel never compares names
(as in the channel and table tests). -/
def bData : ProverData K := fun _ n ↦
  match n with
  | 2 => memWords
  | _ => #[]

theorem bData_logSize : (imageOf bData).1 = 2 := by
  show min (Nat.log 2 (memRows bData).size) maxLogMem = 2
  rw [show (memRows bData).size = 4 from rfl, show (4 : ℕ) = 2 ^ 2 by decide,
    Nat.log_pow (by norm_num)]
  decide

theorem bData_wellShaped : WellShapedData bData where
  memRows_size := by rw [bData_logSize]; rfl

/-- The word at `g^k` of the fixture's image, as limbs. -/
theorem read_at (k : ℕ) (v : Vector K 2) (hk : k < 4 := by decide)
    (hv : memWords[k]'(by rw [show memWords.size = 4 from rfl]; exact hk) = v :=
      by decide +kernel) :
    (imageOf bData).2.read (addressOfIndex k) = some (E.ofLimbs v[0] v[1]) := by
  have hk' : k < 2 ^ (imageOf bData).1 := by rw [bData_logSize]; omega
  rw [show addressOfIndex k = addressOfIndex ((⟨k, hk'⟩ : Fin (2 ^ (imageOf bData).1)) : ℕ)
      from rfl,
    MemoryImage.read_gpow (by rw [bData_logSize]; decide), imageOf_apply bData_wellShaped _ hv]

/-- The instruction at `g^i` of the fixture's program. -/
theorem fetch_at (i : ℕ) (ins : LeanIsaInstruction) (hi : i < 2 ^ bProg.logSize := by decide)
    (hd : bProg.instructions ⟨i, hi⟩ = ins :=
        by rfl) : bProg.fetch (addressOfIndex i) = some ins := by
  rw [show addressOfIndex i = addressOfIndex ((⟨i, hi⟩ : Fin (2 ^ bProg.logSize)) : ℕ) from rfl,
    LeanIsaProgram.fetch_gpow, hd]

/-! ### The three blocks are their flushes (`layout.rs`) -/

/-- The memory block: the seed push at count `1`, the finalize pull at `cntFin`, on the memory
pair; the row's limbs come first (`⟨m, idx, cntFin⟩`), as the committed columns do. -/
example (r : Var MemRow K) : (memTable.main r).operations 0 =
    [.interact ⟨MemPush.toRaw, .push, 1, toElements (⟨r.idx, 1, r.m⟩ : MemMsg (Expression K))⟩,
     .interact ⟨MemPull.toRaw, .pull, 1, toElements (⟨r.idx, r.cntFin, r.m⟩ : MemMsg (Expression K))⟩] :=
  rfl

/-- The bytecode block, likewise, on the bytecode pair. -/
example (r : Var BytecodeRow K) : (bytecodeTable.main r).operations 0 =
    [.interact ⟨BytecodePush.toRaw, .push, 1,
       toElements (⟨r.idx, 1, r.opcode, r.op⟩ : BytecodeMsg (Expression K))⟩,
     .interact ⟨BytecodePull.toRaw, .pull, 1,
       toElements (⟨r.idx, r.cntFin, r.opcode, r.op⟩ : BytecodeMsg (Expression K))⟩] :=
  rfl

/-- The verifier of `prog`: push `(1, 1)`, pull `(prog.pcFinal, 1)`, both constants, on the state
pair (specification §6.1; `layout.rs`). -/
example (prog : LeanIsaProgram) (pi : Var PublicIO K) :
    ((leanIsaVerifier prog).main pi).operations.interactions =
    [⟨StatePush.toRaw, .push, 1, toElements (⟨1, 1⟩ : Registers (Expression K))⟩,
     ⟨StatePull.toRaw, .pull, 1,
       toElements (⟨Expression.const prog.pcFinal, 1⟩ : Registers (Expression K))⟩] :=
  rfl

/-- The seed count is the word `1 = g^0`. -/
example (env : Environment K) : Expression.eval env (1 : Expression K) = addressOfIndex 0 := by
  simp only [circuit_norm]; rfl

/-- The verifier has no local witness: its circuit operations, the two interactions, allocate
no cell. -/
example (prog : LeanIsaProgram) (pi : Var PublicIO K) :
    Operations.localLength ((leanIsaVerifier prog).main pi).circuitOperations = 0 := by
  simp only [circuit_norm, leanIsaVerifier]

/-- The verifier's constraints hold for every program and public input over every data. -/
example (prog : LeanIsaProgram) (pi : PublicIO K) (data : ProverData K) :
    ConstraintsHold.Completeness (rowEnv data)
      ((leanIsaVerifier prog).main (const pi)).circuitOperations := by
  simp only [circuit_norm, leanIsaVerifier, StatePull, -BitVec.reduceNeg]

/-- The two boundary states are the run's: `(1, 1)`, and `(g^(N_prog - 1), 1)`, which is
`(g^1, 1)` for the fixture's two-slot program. -/
example (env : Environment K) : eval env (⟨1, 1⟩ : Registers (Expression K)) = Registers.initial :=
  verifier_push_eval env

example (env : Environment K) :
    eval env (⟨Expression.const bProg.pcFinal, 1⟩ : Registers (Expression K)) = ⟨addressOfIndex 1,
        1⟩ := by
  rw [verifier_pull_eval]
  rfl

/-! ### The public input -/

-- The four lanes, and nothing else: the sentinel counter is the verifier's constant.
#guard (toElements (⟨#v[1, K.ofBits 2, K.ofBits 3, K.ofBits 4]⟩ : PublicIO K)).toList = [1, K.ofBits 2, K.ofBits 3, K.ofBits 4]
#guard (toElements (PublicIO.ofInput ⟨![K.ofBits 7, K.ofBits 8, K.ofBits 9, K.ofBits 10]⟩)).toList = [K.ofBits 7, K.ofBits 8, K.ofBits 9, K.ofBits 10]

-- Four coordinates.
example : size PublicIO = 4 := rfl

/-! ### The memory block -/

/-- The honest seed row of word `1`: `(g^1, g^3, (4, 5))`, read three times. -/
def memRow1 : MemRow K := ⟨#v[K.ofBits 4, K.ofBits 5], addressOfIndex 1,
    addressOfIndex 3⟩

/-- The honest row is bound to the image. -/
theorem memRow1_spec : MemSpec memRow1 bData := ⟨read_at 1 #v[K.ofBits 4, K.ofBits 5]⟩

/-- Nothing checks the finalize count (specification §6.2): the same row with count `0` is
bound too. -/
example : MemSpec { memRow1 with cntFin := 0 } bData := ⟨read_at 1 #v[K.ofBits 4, K.ofBits 5]⟩

/-- The row `memRowOf` builds from the image is the honest row. -/
example : memRowOf (imageOf bData).2 ⟨1,
    by rw [bData_logSize]; decide⟩ (addressOfIndex 3) = memRow1 := by
  rw [memRowOf, imageOf_apply bData_wellShaped _ (v := #v[K.ofBits 4, K.ofBits 5]) (by decide +kernel)]
  simp only [limb_ofLimbs]
  rfl

/-- Every word of the image has a satisfying seed row from the image alone
(`mem_word_complete`), with any count: word `1` at `g^3`, word `3` at `0`. -/
example : ConstraintsHold.Completeness (rowEnv bData)
    ((memTable.main (const (memRowOf (imageOf bData).2 ⟨1, by rw [bData_logSize]; decide⟩
      (addressOfIndex 3)))).operations 0) :=
  mem_word_complete _ _

example : ConstraintsHold.Completeness (rowEnv bData)
    ((memTable.main (const (memRowOf (imageOf bData).2 ⟨3, by rw [bData_logSize]; decide⟩
      0))).operations 0) :=
  mem_word_complete _ _

/-- A changed limb: the row is no word of the image, so it is not bound … -/
def memRow1' : MemRow K := { memRow1 with m := #v[K.ofBits 4, K.ofBits 7] }

theorem memRow1'_not_spec : ¬ MemSpec memRow1' bData := by
  rintro ⟨h⟩
  rw [show memRow1'.idx = addressOfIndex 1 from rfl, read_at 1 #v[K.ofBits 4, K.ofBits 5]] at h
  exact absurd (Option.some.inj h) (by decide +kernel)

/-- … and the constraints `main` emits on it fail in every environment over the data: its pull
is no read of the image (`soundness`, read back). -/
example (get : ℕ → K) :
    ¬ ConstraintsHold.Soundness ⟨get, bData⟩ ((memTable.main (const memRow1')).operations 0) :=
  fun h ↦ memRow1'_not_spec
    (memTable.soundness 0 ⟨get, bData⟩ (const memRow1') memRow1' ProvableType.eval_const
      trivial h).1

/-- The address `0` is no address: a row there is bound to nothing. -/
example (cntFin : K) (m : Vector K 2) : ¬ MemSpec ⟨m, 0, cntFin⟩ bData := by
  rintro ⟨h⟩
  rw [MemoryImage.read_zero] at h
  cases h

/-- An address past the image, `g^4` at `κ = 2`, is no address either. -/
example (cntFin : K) (m : Vector K 2) : ¬ MemSpec ⟨m, addressOfIndex 4, cntFin⟩ bData := by
  rintro ⟨h⟩
  rw [MemoryImage.read, gLog?_gpow_eq_none (by rw [bData_logSize]) (by decide),
    Option.map_none] at h
  cases h

/-! ### The bytecode block -/

/-- The honest seed row of slot `0`: the `XOR` entry, executed twice. -/
def bcRow0 : BytecodeRow K :=
  ⟨addressOfIndex 0, addressOfIndex 2, Opcode.xor.busCode, #v[addressOfIndex 2, addressOfIndex 3,
      addressOfIndex 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

/-- The honest row decodes: the block's `Spec`, over no data. -/
theorem bcRow0_decodes : BytecodeDecodes bcRow0 :=
  ⟨.xor (addressOfIndex 2) (addressOfIndex 3) (addressOfIndex 4), by decide +kernel⟩

/-- … and is the program's: its entry is the instruction fetched at its counter, the per-row
reading of `BytecodeRowsAreTheProgram`, which the block does not state. -/
theorem bcRow0_bindings : BytecodeBindings bProg bcRow0 :=
  ⟨_, fetch_at 0 (.xor (addressOfIndex 2) (addressOfIndex 3) (addressOfIndex 4)), by decide +kernel⟩

/-- The two slot indices of the fixture's program. -/
theorem slot0_lt : 0 < 2 ^ bProg.logSize := by decide
theorem slot1_lt : 1 < 2 ^ bProg.logSize := by decide

/-- The row `bytecodeRowOf` builds from the program is the honest row, and slot `1` gives the
`JUMP` entry with its nine spare slots zero: the block's rows are a function of the program,
the finalize count aside. -/
example : bytecodeRowOf bProg ⟨0, slot0_lt⟩ (addressOfIndex 2) = bcRow0 := rfl

example : bytecodeRowOf bProg ⟨1, slot1_lt⟩ 1 =
    ⟨addressOfIndex 1, 1, Opcode.jump.busCode, #v[1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ :=
  rfl

/-- Every slot of the program has a satisfying seed row from the program alone
(`bytecode_entry_complete`), with any count, over any data. -/
example : ConstraintsHold.Completeness (rowEnv bData)
    ((bytecodeTable.main (const (bytecodeRowOf bProg ⟨0, slot0_lt⟩ (addressOfIndex
        2)))).operations 0) :=
  bytecode_entry_complete bProg _ _

example (data : ProverData K) : ConstraintsHold.Completeness (rowEnv data)
    ((bytecodeTable.main (const (bytecodeRowOf bProg ⟨1, slot1_lt⟩ 0))).operations 0) :=
  bytecode_entry_complete bProg _ _

/-- A changed opcode: the row still decodes, so the block accepts it, its `Spec` naming no
program (leanVM's block carries the program as public columns it does not check) … -/
def bcRow0' : BytecodeRow K := { bcRow0 with opcode := Opcode.mulNative.busCode }

example : BytecodeDecodes bcRow0' :=
  ⟨.mulNative (addressOfIndex 2) (addressOfIndex 3) (addressOfIndex 4), by decide +kernel⟩

/-- … and it is not the program's: `BytecodeBindings bProg` rejects it, as the block's fixed entry
columns do (below), never its circuit. -/
theorem bcRow0'_not_bound : ¬ BytecodeBindings bProg bcRow0' := by
  rintro ⟨ins, hfetch, hdec⟩
  rw [show bcRow0'.idx = addressOfIndex 0 from rfl, fetch_at 0 (.xor (addressOfIndex 2)
      (addressOfIndex 3) (addressOfIndex 4))] at hfetch
  obtain rfl := Option.some.inj hfetch
  exact absurd hdec (by decide +kernel)

/-- A nonzero spare slot is no instruction: the row decodes to
nothing, fails the block's `Spec` … -/
def bcRow0'' : BytecodeRow K := { bcRow0 with op := #v[addressOfIndex 2, addressOfIndex 3, addressOfIndex 4, 0, 0, 0, 0, 0, 0, 0, 0,
  1] }

theorem bcRow0''_not_decodes : ¬ BytecodeDecodes bcRow0'' := by
  rintro ⟨ins, hdec⟩
  rw [show decode (#v[bcRow0''.opcode] ++ bcRow0''.op) = none by decide +kernel] at hdec
  cases hdec

/-- … and so the constraints `main` emits on it fail in every environment over any data
(`soundness`, read back). -/
example (get : ℕ → K) (data : ProverData K) :
    ¬ ConstraintsHold.Soundness ⟨get, data⟩
      ((bytecodeTable.main (const bcRow0'')).operations 0) :=
  fun h ↦ bcRow0''_not_decodes
    (bytecodeTable.soundness 0 ⟨get, data⟩ (const bcRow0'') bcRow0'' ProvableType.eval_const
      trivial h).1

/-- A counter past the program, `g^2` at `logSize = 1`, fetches nothing: the row is no slot of
the program, whatever its entry, though the block accepts a decodable one. -/
example (cntFin opcode : K) (op : Vector K 12) :
    ¬ BytecodeBindings bProg ⟨addressOfIndex 2, cntFin, opcode, op⟩ := by
  rintro ⟨ins, hfetch, -⟩
  rw [LeanIsaProgram.fetch, gLog?_gpow_eq_none (by decide) (by decide), Option.map_none] at hfetch
  cases hfetch

/-! ### The blocks as preallocated components -/

/-- The blocks are named for the prover data Clean derives from their rows: the memory block's
rows are the `"mem"` table that `imageOf` reads. -/
example : (memComponent 2).circuit.name = memDataName := rfl
example : (bytecodeComponent bProg).circuit.name = "bytecode" := rfl

/-- The memory block of `κ = 2` has four rows, the bytecode block of the two-slot program two. -/
example : (memMode 2).height = 4 := rfl
example : (bytecodeMode bProg).height = 2 := rfl

/-- Row `1` of the memory block is fixed to the address `g^1`: the honest row agrees with it, the
same row at `g^2` does not. -/
example : (memMode 2).FixedAt 1 memRow1 := (memMode_fixedAt (by decide) _).mpr rfl

example : ¬ (memMode 2).FixedAt 1 { memRow1 with idx := addressOfIndex 2 } := fun h ↦
  absurd ((memMode_fixedAt (by decide) _).mp h) (by decide +kernel)

/-- Row `0` of the bytecode block is fixed to the program's slot `0`: the honest row agrees with
it, the row with a changed opcode does not, which is where the block now rejects it. -/
example : (bytecodeMode bProg).FixedAt 0 bcRow0 :=
  (bytecodeMode_fixedAt bProg (by decide) _).mpr rfl

example : ¬ (bytecodeMode bProg).FixedAt 0 bcRow0' := fun h ↦
  absurd (congrArg BytecodeRow.opcode ((bytecodeMode_fixedAt bProg (by decide) _).mp h))
    (by decide +kernel)

end LeanVMTests.Arithmetization.Boundary

/-!
## The bus channels

A classic test for kernel evaluation. The six channels' separators and directions are pinned
against specification §5.1 and `tables.rs`, the three element orders against §6.1, §6.2,
§6.4 and the flush builders of `tables.rs`, on literal messages, and the sixteen-slot
tuples against §5.1. The read gadgets are checked to emit a `pull` then a `push` with the count
advanced by `g`. `imageOf` is read off a two-row prover data, which is `WellShapedData`, and a
correct memory read satisfies `MemPull.Guarantees` while a wrong word does not; a three-row
store and the empty store are shown truncated and not well shaped. The bytecode guarantee is
decodability alone, program- and data-free: an instruction's entry passes on
every data, a flag pair that is no store mode and a nonzero spare slot fail at every counter,
and the guarantee is the same proposition on any two data.

The last section exhibits Clean's bus over `K`: `-1 = 1`, so an interaction's direction is its
own field; a pull of multiplicity `1` is granted the typed guarantee, a pull's `Requirements`
hold at the multiplicities `0` and `1`, an active push owes the guarantee, and
`BalancedInteractions` counts pushes and pulls by direction: a push and a pull of one message
balance, a pull alone does not.
-/

namespace LeanVMTests.Arithmetization

/-! ### Separators and directions (specification §5.1; `tables.rs`) -/

#guard channelSep StatePull.toRaw = addressOfIndex 0
#guard channelSep StatePush.toRaw = addressOfIndex 0
#guard channelSep MemPull.toRaw = addressOfIndex 1
#guard channelSep MemPush.toRaw = addressOfIndex 1
#guard channelSep BytecodePull.toRaw = addressOfIndex 2
#guard channelSep BytecodePush.toRaw = addressOfIndex 2

#guard channelDir StatePull.toRaw = .pull
#guard channelDir MemPull.toRaw = .pull
#guard channelDir BytecodePull.toRaw = .pull
#guard channelDir StatePush.toRaw = .push
#guard channelDir MemPush.toRaw = .push
#guard channelDir BytecodePush.toRaw = .push

-- The separators are the words `1, 2, 4`: `g^0, g^1, g^2` with `g = 0x2`.
#guard channelSep StatePull.toRaw = 0x1
#guard channelSep MemPull.toRaw = K.ofBits 0x2
#guard channelSep BytecodePull.toRaw = K.ofBits 0x4

/-- Separators and directions decide in the kernel. -/
example : channelSep MemPull.toRaw = addressOfIndex 1 ∧ channelDir MemPull.toRaw = .pull ∧
    channelDir MemPush.toRaw = .push := by
  decide +kernel

/-- The two channels of a pair are distinct raw channels, by name. -/
example : StatePull.toRaw ≠ StatePush.toRaw :=
  fun h ↦ absurd (congrArg RawChannel.name h) (by decide)

/-- A channel that is none of the six has separator `0`, which is no separator. -/
def foreign : RawChannel K where
  name := "other"
  arity := 0
  Guarantees _ _ _ := True
  Requirements _ _ _ _ := True

#guard channelSep foreign = 0
#guard channelDir foreign = .push
example : channelSep foreign ≠ channelSep MemPull.toRaw := by decide +kernel

/-! ### Element orders (specification §6.1, §6.2, §6.4; `tables.rs`) -/

def st : Registers K := ⟨addressOfIndex 3, addressOfIndex 5⟩
def mm : MemMsg K := ⟨addressOfIndex 3 * addressOfIndex 5, addressOfIndex 2, #v[K.ofBits 7, K.ofBits
    8]⟩
def bm : BytecodeMsg K := ⟨addressOfIndex 3, addressOfIndex 4, Opcode.deref.busCode, #v[addressOfIndex 4, 1, addressOfIndex 5, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩

#guard (toElements st).toList = [addressOfIndex 3, addressOfIndex 5]
#guard (toElements mm).toList = [addressOfIndex 3 * addressOfIndex 5, addressOfIndex 2, K.ofBits 7,
    K.ofBits 8]
#guard (toElements bm).toList =
  [addressOfIndex 3, addressOfIndex 4, Opcode.deref.busCode, addressOfIndex 4, 1, addressOfIndex 5,
      1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The orders as theorems, through the three `toElements` lemmas. -/
example : (toElements st).toList = [addressOfIndex 3, addressOfIndex 5] := regs_toElements st
example : (toElements mm).toList = [addressOfIndex 3 * addressOfIndex 5, addressOfIndex 2, K.ofBits 7, K.ofBits 8] := by
  rw [memMsg_toElements]; rfl
example : (toElements bm).toList =
    [addressOfIndex 3, addressOfIndex 4, Opcode.deref.busCode, addressOfIndex 4, 1, addressOfIndex
        5, 1, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [bytecodeMsg_toElements]; rfl

-- Sizes: two, four, and fifteen coordinates after the separator: the bytecode message fills the
-- sixteen slots.
example : size Registers = 2 := rfl
example : size MemMsg = 4 := rfl
example : size BytecodeMsg = 15 := rfl

/-- The state message is the machine's register pair: `Registers.initial` is a message. -/
example : (toElements Registers.initial).toList = [1, 1] := by
  rw [regs_toElements]
  rfl

/-! ### The sixteen-slot tuples (specification §5.1) -/

#guard (busTuple StatePull.toRaw (toElements st).toList).toList =
  [1, addressOfIndex 3, addressOfIndex 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
#guard (busTuple MemPush.toRaw (toElements mm).toList).toList =
  [g, addressOfIndex 3 * addressOfIndex 5, addressOfIndex 2, K.ofBits 7, K.ofBits 8, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0]
#guard (busTuple BytecodePull.toRaw (toElements bm).toList).toList =
  [g ^ 2, addressOfIndex 3, addressOfIndex 4, Opcode.deref.busCode, addressOfIndex 4, 1,
      addressOfIndex 5, 1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Slot `0` is the separator, slot `3` the first limb, slot `6` the padding. -/
example : (busTuple MemPull.toRaw (toElements mm).toList)[0] = g ∧
    (busTuple MemPull.toRaw (toElements mm).toList)[3] = K.ofBits 7 ∧
    (busTuple MemPull.toRaw (toElements mm).toList)[5] = 0 := by
  simp only [busTuple_getElem, memMsg_toElements]
  decide +kernel

/-! ### The read gadgets (specification §6.2 "Flush rules") -/

/-- `memRead` is a `pull` then a `push`, the count advanced by `g`. -/
example (a c : Expression K) (v : Vector (Expression K) 2) :
    (memRead a c v).operations 0 =
      [.interact ⟨MemPull.toRaw, .pull, 1, toElements (⟨a, c, v⟩ : MemMsg (Expression K))⟩,
       .interact ⟨MemPush.toRaw, .push, 1,
         toElements (⟨a, Expression.const g * c, v⟩ : MemMsg (Expression K))⟩] :=
  rfl

/-- `memReadIf` is a `pullIf` of multiplicity `flag` then a `push` of the gated counter
`count + g·(flag·count) + flag·count` (`memory_coords_if`, leanVM main `40f877dc`). -/
example (f a c : Expression K) (v : Vector (Expression K) 2) :
    (memReadIf f a c v).operations 0 =
      [.interact ⟨MemPull.toRaw, .pull, f, toElements (⟨a, c, v⟩ : MemMsg (Expression K))⟩,
       .interact ⟨MemPush.toRaw, .push, 1,
         toElements (⟨a, c + Expression.const g * (f * c) + f * c, v⟩ : MemMsg (Expression K))⟩] :=
  rfl

/-- At flag `1` the gated counter is `g·count`, a read; at flag `0` it is the pull's `count`, and
the push is the pull's own tuple: the pair cancels. -/
example (c : K) : gatedCount 1 c = g * c ∧ gatedCount 0 c = c :=
  ⟨gatedCount_one c, gatedCount_zero c⟩

/-- A flag other than `0` and `1` would push a counter that is neither: the gates are bits only
because the bytecode is the program's (`decode` rejects any other output flag). -/
example : gatedCount (g : K) 1 ≠ g * 1 ∧ gatedCount (g : K) 1 ≠ 1 := by
  unfold gatedCount
  decide +kernel

/-- The gated pull's guarantee is granted at flag `1` (multiplicity `1`) and not at flag `0`. -/
example (m : MemMsg K) (data : ProverData K) :
    (MemPull.toRaw.Guarantees 1 (toElements m) data ↔ MemPull.Guarantees m data) ∧
      MemPull.toRaw.Guarantees 0 (toElements m) data := by
  refine ⟨?_, fun h ↦ absurd h (by decide)⟩
  simp [Channel.toRaw, ProvableType.fromElements_toElements]

/-- `bytecodeRead` likewise. -/
example (pc c o : Expression K) (op : Vector (Expression K) 12) :
    (bytecodeRead pc c o op).operations 0 =
      [.interact ⟨BytecodePull.toRaw, .pull, 1,
         toElements (⟨pc, c, o, op⟩ : BytecodeMsg (Expression K))⟩,
       .interact ⟨BytecodePush.toRaw, .push, 1,
         toElements (⟨pc, Expression.const g * c, o, op⟩ : BytecodeMsg (Expression K))⟩] :=
  rfl

/-- The pull's multiplicity `-1` evaluates to `1`: every interaction has multiplicity `1`. -/
example (env : Environment K) : Expression.eval env (-1 : Expression K) = 1 := by
  show (-1 : K) * 1 = 1
  decide

/-! ### The image in the prover data -/

/-- Two memory words, matched on arity so that the kernel never compares table names. The
program has no table: it is public. -/
def sampleData : ProverData K := fun _ n ↦
  match n with
  | 2 => #[#v[1, K.ofBits 2], #v[K.ofBits 4, K.ofBits 5]]
  | _ => #[]

/-- A store whose table is told apart by name: `imageOf` reads `"mem"`. -/
def namedData : ProverData K := fun name n ↦
  match name, n with
  | "mem", 2 => #[#v[K.ofBits 9, K.ofBits 9]]
  | _, _ => #[]

/-- Three memory words: not a power of two. -/
def threeRows : ProverData K := fun _ n ↦
  match n with
  | 2 => #[#v[1, K.ofBits 2], #v[K.ofBits 4, K.ofBits 5], #v[K.ofBits 7, K.ofBits 8]]
  | _ => #[]

/-- The empty store. -/
def emptyData : ProverData K := fun _ _ ↦ #[]

#guard (imageOf sampleData).1 = 1
#guard (imageOf sampleData).2 0 = E.ofLimbs 1 (K.ofBits 2)
#guard (imageOf sampleData).2 1 = E.ofLimbs (K.ofBits 4) (K.ofBits 5)
#guard (imageOf namedData).1 = 0
#guard (imageOf namedData).2 0 = E.ofLimbs (K.ofBits 9) (K.ofBits 9)

-- The floor logarithm truncates: three rows give a one-bit image without the third word.
#guard (imageOf threeRows).1 = 1
#guard (imageOf threeRows).2 1 = E.ofLimbs (K.ofBits 4) (K.ofBits 5)
-- The empty store: one word `0`.
#guard (imageOf emptyData).1 = 0
#guard (imageOf emptyData).2 0 = 0

/-- The log-size of two rows is `1`, through `Nat.log_pow`, under the cap. -/
theorem sampleData_logSize : (imageOf sampleData).1 = 1 := by
  show min (Nat.log 2 (#[(#v[1, K.ofBits 2] : Vector K 2), #v[K.ofBits 4, K.ofBits 5]]).size) maxLogMem = 1
  have h := Nat.log_pow (b := 2) (by norm_num) 1
  rw [pow_one] at h
  rw [show (#[(#v[1, K.ofBits 2] : Vector K 2), #v[K.ofBits 4, K.ofBits 5]]).size = 2 from rfl, h]
  decide

/-- The two-row store is well shaped. -/
theorem sampleData_wellShaped : WellShapedData sampleData where
  memRows_size := by rw [sampleData_logSize]; decide +kernel

/-- The same, through the power-of-two reading. -/
example : WellShapedData sampleData :=
  (wellShapedData_iff _).mpr ⟨1, by decide, by decide +kernel⟩

/-- The floor logarithm of three rows is `1`, under the cap. -/
theorem threeRows_logSize : (imageOf threeRows).1 = 1 := by
  show min (Nat.log 2 (memRows threeRows).size) maxLogMem = 1
  rw [Nat.log_eq_of_pow_le_of_lt_pow (b := 2) (m := 1) (n := (memRows threeRows).size)
    (by decide +kernel) (by decide +kernel)]
  decide

/-- Three rows are not well shaped: the third is dropped. -/
theorem threeRows_not_wellShaped : ¬ WellShapedData threeRows := by
  intro h
  have hsize := h.memRows_size
  rw [threeRows_logSize] at hsize
  exact absurd hsize (by decide +kernel)

/-- The empty store is not well shaped: its image still has one word. -/
example : ¬ WellShapedData emptyData := by
  intro h
  have hsize := h.memRows_size
  rw [show (imageOf emptyData).1 = 0 by
    show min (Nat.log 2 (memRows emptyData).size) maxLogMem = 0
    rw [show (memRows emptyData).size = 0 from rfl, Nat.log_zero_right]
    decide] at hsize
  exact absurd hsize (by decide)

/-- Index `1` of the sample image. -/
def one : Fin (2 ^ (imageOf sampleData).1) := ⟨1, by rw [sampleData_logSize]; decide⟩

/-- A correct read satisfies the memory guarantee: word `1` sits at `g^1`. -/
example : MemPull.Guarantees ⟨addressOfIndex 1, addressOfIndex 0, #v[K.ofBits 4, K.ofBits 5]⟩ sampleData := by
  show (imageOf sampleData).2.read (addressOfIndex 1) = some (E.ofLimbs (K.ofBits 4) (K.ofBits 5))
  rw [show addressOfIndex 1 = addressOfIndex (one : ℕ) from rfl,
    MemoryImage.read_gpow (by rw [sampleData_logSize]; decide),
    imageOf_apply sampleData_wellShaped one (v := #v[K.ofBits 4, K.ofBits 5]) (by decide +kernel)]
  rfl

/-- A wrong word does not: the guarantee is a statement about the committed image. -/
example : ¬ MemPull.Guarantees ⟨addressOfIndex 1, addressOfIndex 0, #v[K.ofBits 4, K.ofBits 7]⟩ sampleData := by
  show ¬ (imageOf sampleData).2.read (addressOfIndex 1) = some (E.ofLimbs (K.ofBits 4) (K.ofBits 7))
  rw [show addressOfIndex 1 = addressOfIndex (one : ℕ) from rfl,
    MemoryImage.read_gpow (by rw [sampleData_logSize]; decide),
    imageOf_apply sampleData_wellShaped one (v := #v[K.ofBits 4, K.ofBits 5]) (by decide +kernel)]
  decide +kernel

/-- The bytecode guarantee is decodability alone: an instruction's entry passes, at any counter
and with any count, over every data (the guarantee reads no data). -/
example (pc c : K) (data : ProverData K) :
    BytecodePull.Guarantees ⟨pc, c, Opcode.jump.busCode, #v[1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ data :=
  ⟨_, decode_entry (.jump 1 1 1)⟩

/-- An entry that decodes to nothing is no bytecode read at any counter: the flag pair `(1, 1)`
is no store mode. -/
example (pc c : K) (data : ProverData K) :
    ¬ BytecodePull.Guarantees ⟨pc, c, Opcode.deref.busCode, #v[1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]⟩ data := by
  rintro ⟨ins, hdec⟩
  have h : decode (#v[Opcode.deref.busCode] ++ #v[(1: K), 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]) = none := by
    decide +kernel
  exact nomatch h.symm.trans hdec

/-- Nor is a nonzero spare slot. -/
example (pc c : K) (data : ProverData K) :
    ¬ BytecodePull.Guarantees ⟨pc, c, Opcode.xor.busCode, #v[1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩
        data := by
  rintro ⟨ins, hdec⟩
  have h : decode (#v[Opcode.xor.busCode] ++ #v[(1: K), 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]) = none := by
    decide +kernel
  exact nomatch h.symm.trans hdec

/-- The guarantee names no program and reads no data: it is the same proposition on any two
data, where the memory guarantee reads its image off the data. -/
example (b : BytecodeMsg K) (data data' : ProverData K) :
    BytecodePull.Guarantees b data ↔ BytecodePull.Guarantees b data' :=
  Iff.rfl

/-- The state pull guarantees nothing. -/
example (s : Registers K) (data : ProverData K) : StatePull.Guarantees s data := trivial

/-! ### Clean's bus over `K` -/

/-- `-1 = 1` in `K`: a multiplicity carries no direction; the interaction's `direction` does. -/
example : (-1 : K) = 1 := by decide

/-- Clean's `toRaw` grants the typed guarantee to a pull of multiplicity `1`. -/
example (v : Vector K 4) (data : ProverData K) :
    MemPull.toRaw.Guarantees 1 v data ↔ MemPull.Guarantees (fromElements v) data := by
  simp [Channel.toRaw]

/-- Clean's `Requirements` of a pull hold at multiplicity `1` … -/
example (v : Vector K 4) (data : ProverData K) : MemPull.toRaw.Requirements .pull 1 v data :=
  .inr rfl

/-- … and at multiplicity `0`. -/
example (v : Vector K 4) (data : ProverData K) : MemPull.toRaw.Requirements .pull 0 v data :=
  .inl rfl

/-- An active push owes the typed guarantee of its message. -/
example (v : Vector K 4) (data : ProverData K) :
    MemPull.toRaw.Requirements .push 1 v data ↔ MemPull.Guarantees (fromElements v) data := by
  simp only [Channel.toRaw, Channel.Direction.push_requirements]
  exact ⟨fun f ↦ f one_ne_zero, fun g _ ↦ g⟩

/-- A `pull` on a push channel is granted nothing: the push channels carry `True`. -/
example (v : Vector K 4) (data : ProverData K) : MemPush.toRaw.Guarantees 1 v data :=
  fun _ ↦ trivial

/-- `K` has characteristic `2`, so balance cannot be a field sum of signed multiplicities. -/
example : ringChar K = 2 := ringChar.eq K 2

/-- An interaction of the message `v` on the memory pull channel, in a direction. -/
def memInteraction (direction : Channel.Direction) (v : Vector K 4) : Interaction K :=
  ⟨MemPull.toRaw, direction, 1, v.toArray, v.size_toArray⟩

/-- Clean's balance counts pushes and pulls by direction: a push of a message and a pull of it
balance, although `ringChar K = 2`. -/
example (v : Vector K 4) :
    BalancedInteractions [memInteraction .push v, memInteraction .pull v] := by
  constructor
  · intro a ha hpull
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact absurd hpull.1 (by simp [memInteraction])
    · exact ⟨memInteraction .push v, by simp, rfl, by simp [Interaction.Push, memInteraction]⟩
  · intro msg _
    by_cases h : v.toArray = msg <;> simp [activeCount, memInteraction, h]

/-- A pull alone does not balance: no push provides its message. -/
example (v : Vector K 4) : ¬ BalancedInteractions [memInteraction .pull v] := by
  rintro ⟨h, -⟩
  obtain ⟨b, hb, -, hpush⟩ := h (memInteraction .pull v) (by simp) ⟨rfl, rfl⟩
  simp only [List.mem_singleton] at hb
  subst hb
  exact absurd rfl (hpush.2 rfl)

end LeanVMTests.Arithmetization

/-!
## The six opcode tables

A classic test for kernel evaluation: the fixtures decide `E` arithmetic and `Regs`
equalities in the kernel. One prover data serves the five small tables: a thirty-two-word image
(`κ = 5`) holding the cells of one instruction per opcode, a `DEREF` in each of the three store
modes and a `JUMP` on each branch, read through `imageOf` at literal indices as in the channel
tests; `KECCAK`, whose row reads twenty-six cells, has a thirty-two-word image of its own. There is no program fixture: the tables are program-free, each row naming
the instruction it executes in its own columns.

For each table: the honest row is bound (`*Bindings`, over `imageOf tabData`) and satisfies its
functional specification (`*Spec`, with `execute` of the row's instruction decided in
the kernel, which also names the successor `main` returns), and every valid execution of the
fixture yields a satisfying row from the execution alone (`*_exec_complete`, on the row
`*RowOf` reads back from the image): the `DEREF` executions in the three store modes, the `JUMP`
executions on both branches in their honest environment `jumpEnv`, whose two witness slots are
what the witness programs compute (`jump_env_iff`); Clean's array generator `Circuit.witgen`
computes the same two values (`#guard`, compiled).

Rejections use actual rows and the tables' own theorems: the counterexample to a
step-only contract, a `DEREF` row with the flag pair `(1, 1)`, executes from its registers
and fails its bindings; a changed input limb (`XOR`, `MUL_NATIVE`), a changed immediate
(`SET_CONSTANT`, which the cell does not hold), and an image cell with a nonzero free limb (`KECCAK`)
fail the constraints `main` emits in every environment over the data, read
back through each table's `soundness`; the two `JUMP` residuals reject the wrong witness `b = 1`
at `v_cond = 0` (`flags_sound`). What a table does not reject is a row
naming an instruction the program does not hold at its counter (an `XOR` row at `pc = g^2`
with honest reads is accepted): that is the bus's, as it is for leanVM's AIRs, and the
boundary tests reject it at the block. The `KECCAK` boundary: a bound row whose output lane is
a wrong but canonical word, consistently in row and image, is locally complete (the table's
`completeness`) and fails `KeccakRelation` and `KeccakSpec`, the failure the Keccak reduction
(the verifier's GKR over the rounds) enforces.

The `MUL_NATIVE` row reproduces the executor's `mul_128bit_word` product (`cpu/mod.rs`)
from the twelve-product coordinates (test at leanVM `a386121f`), and the `KECCAK` row the first
permutation of the executor's `keccak_permutes_in_both_layouts` (`cpu/mod.rs` at leanVM
`4af2cddd`): even layout in, odd layout out, the output lanes Keccak-f[1600] as the pinned
verifier's `keccak_f` (`crates/verifier/src/hash.rs`) computes it.
-/

namespace LeanVMTests.Arithmetization.Tables

/-! ### The fixture: one image -/

-- The executor test `mul_128bit_word` (`cpu/mod.rs`): the operands `x`, `y`
-- and the product `x · y`.
def x0 : K := (K.ofBits 0x0123456789abcdef)
def x1 : K := (K.ofBits 0xfeedfacedeadbeef)
def y0 : K := (K.ofBits 0x9999aaaabbbbcccc)
def y1 : K := (K.ofBits 0x13579bdf2468ace0)
def mulXY : E := E.ofLimbs (K.ofBits 0x1b4ac62c35ac2ecc) (K.ofBits 0x421e3037aaa197d0)

/-- The four-product coordinates of `x · y` (`TOWER_LANES`). -/
def xyLanes : Vector K 2 := #v[x0 * y0 + x1 * y1, x0 * y1 + x1 * y0 + g * (x1 * y1)]

/-- The image, thirty-two words: `x`, `y`, `x + y`, `x · y` at `2..5`; the `SET` immediate at
`6`; the `pc`-mode `DEREF` pointer `g^8` at `7`, its target `g²·g³` (the return address of
`pc = g^3`) at `8`, its local cell at `9`; the `JUMP` cells `c = 1`, `d = g^6`, `f = 1` at
`10..12` and the untaken condition `c = 0` at `13`; zero at `16..24`; the
`cell`-mode `DEREF` pointer `g^26` at `25`, its target at `26` holding the local word at `27`;
the `fp`-mode `DEREF` pointer `g^29` at `28`, its target at `29` holding `fp = 1`, its local cell
at `30`; zero elsewhere. -/
def memTable : Array (Vector K 2) :=
  #[#v[0, 0], #v[0, 0],
    #v[x0, x1], #v[y0, y1], #v[x0 + y0, x1 + y1], xyLanes,
    #v[K.ofBits 7, K.ofBits 8],
    #v[addressOfIndex 8, 0], #v[g ^ 2 * addressOfIndex 3, 0], #v[K.ofBits 5, K.ofBits 6],
    #v[1, 0], #v[addressOfIndex 6, 0], #v[1, 0],
    #v[0, 0], #v[0, 0], #v[0, 0],
    #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0],
    #v[0, 0], #v[0, 0], #v[0, 0],
    #v[addressOfIndex 26, 0], #v[K.ofBits 3, K.ofBits 4], #v[K.ofBits 3, K.ofBits 4],
    #v[addressOfIndex 29, 0], #v[1, 0], #v[K.ofBits 9, K.ofBits 9],
    #v[0, 0]]

/-- The prover data of an image, its one table matched on arity so that the kernel never
compares names (as in the channel tests). -/
def dataOf (mem : Array (Vector K 2)) : ProverData K := fun _ n ↦
  match n with
  | 2 => mem
  | _ => #[]

/-- The fixture's prover data. -/
def tabData : ProverData K := dataOf memTable

theorem dataOf_logSize {mem : Array (Vector K 2)} (h : mem.size = 32) :
    (imageOf (dataOf mem)).1 = 5 := by
  show min (Nat.log 2 (memRows (dataOf mem)).size) maxLogMem = 5
  rw [show memRows (dataOf mem) = mem from rfl, h, show (32 : ℕ) = 2 ^ 5 by decide,
    Nat.log_pow (by norm_num)]
  decide

theorem dataOf_wellShaped {mem : Array (Vector K 2)} (h : mem.size = 32) :
    WellShapedData (dataOf mem) where
  memRows_size := by rw [dataOf_logSize h]; exact h

/-- On a well-shaped thirty-two-word data, the word at `g^k` is row `k` of the image, as
limbs. -/
theorem readAt {data : ProverData K} (hlog : (imageOf data).1 = 5) (hws : WellShapedData data)
    (k : ℕ) (v : Vector K 2) (hk : k < 32 := by decide)
    (hv : (memRows data)[k]'(by rw [hws.memRows_size, hlog]; exact hk) = v := by decide +kernel) :
    (imageOf data).2.read (addressOfIndex k) = some (E.ofLimbs v[0] v[1]) := by
  have hk' : k < 2 ^ (imageOf data).1 := by rw [hlog]; omega
  rw [show addressOfIndex k = addressOfIndex ((⟨k, hk'⟩ : Fin (2 ^ (imageOf data).1)) : ℕ) from rfl,
    MemoryImage.read_gpow (by rw [hlog]; decide), imageOf_apply hws _ hv]

/-- The word at `g^k` of the fixture's image. -/
theorem read_at (k : ℕ) (v : Vector K 2) (hk : k < 32 := by decide)
    (hv : memTable[k]'(by rw [show memTable.size = 32 from rfl]; exact hk) = v :=
      by decide +kernel) :
    (imageOf tabData).2.read (addressOfIndex k) = some (E.ofLimbs v[0] v[1]) :=
  readAt (dataOf_logSize rfl) (dataOf_wellShaped rfl) k v hk hv

/-- `read_at` with the word's two limbs spelled out, for the kernel fixtures. -/
theorem read_lit (k : ℕ) (a b : K) (hk : k < 32 := by decide)
    (hv : memTable[k]'(by rw [show memTable.size = 32 from rfl]; exact hk) = #v[a, b] :=
      by decide +kernel) :
    (imageOf tabData).2.read (addressOfIndex k) = some (E.ofLimbs a b) :=
  read_at k #v[a, b] hk hv

/-- `g · g^k = g^(k + 1)`, oriented for `simp`. -/
theorem g_mul_gpow (k : ℕ) : g * addressOfIndex k = addressOfIndex (k + 1) := (gpow_succ k).symm

/-! ### `XOR` -/

/-- The honest `XOR` row at `pc = g^0`, `fp = 1`: operands `g^2, g^3, g^4`, the words `x`, `y`. -/
def xorRow : XorRow K :=
  ⟨addressOfIndex 0, 1, addressOfIndex 2, addressOfIndex 3, addressOfIndex 4, #v[x0, x1], #v[y0,
      y1], 1, 1, 1, 1⟩

/-- The honest row is bound: the two operand words are the fixture's. -/
theorem xor_bindings : XorBindings (imageOf tabData).2 xorRow := by
  refine ⟨?_, ?_⟩
  · show (imageOf tabData).2.read (1 * addressOfIndex 2) = some (E.ofLimbs x0 x1)
    rw [one_mul]; exact read_at 2 #v[x0, x1]
  · show (imageOf tabData).2.read (1 * addressOfIndex 3) = some (E.ofLimbs y0 y1)
    rw [one_mul]; exact read_at 3 #v[y0, y1]

/-- `XorSpec` on the honest row: bound, and `XOR g^2 g^3 g^4` executes from `(1, 1)` to
`(g, 1)`. -/
theorem xor_spec : XorSpec xorRow ⟨g * addressOfIndex 0, 1⟩ tabData :=
  ⟨xor_bindings, by
    show execute (imageOf tabData).2 ⟨addressOfIndex 0, 1⟩ (.xor (addressOfIndex 2) (addressOfIndex
        3) (addressOfIndex 4)) =
      some ⟨g * addressOfIndex 0, 1⟩
    simp only [execute, executeWith, one_mul, read_at 2 #v[x0, x1], read_at 3 #v[y0, y1],
      read_at 4 #v[x0 + y0, x1 + y1]]
    decide +kernel⟩

/-- The valid execution alone yields a satisfying row (`xor_exec_complete`): no assumption on
the row, the honest prover builds it; `xor_spec` names the successor `main` returns. -/
example : ConstraintsHold.Completeness (rowEnv tabData)
    ((xorTable.main (const (xorRowOf (imageOf tabData).2
      (addressOfIndex 0) 1 (addressOfIndex 2) (addressOfIndex 3) (addressOfIndex 4) 1 1 1
          1))).operations 0) :=
  xor_exec_complete xor_spec.exec_eq 1 1 1 1

/-- The table is program-free: the same honest reads at `pc = g^2`, a counter
whose instruction in the boundary tests' kind of program would be a `SET`, satisfy `XorSpec`
all the same. Which instruction the program holds at a counter is the bus's to check,
as it is for leanVM's `XOR` AIR. -/
def xorRow2 : XorRow K := { xorRow with pc := addressOfIndex 2 }

example : XorSpec xorRow2 ⟨g * addressOfIndex 2, 1⟩ tabData :=
  ⟨⟨xor_bindings.readA_eq, xor_bindings.readB_eq⟩, by
    show execute (imageOf tabData).2 ⟨addressOfIndex 2, 1⟩ (.xor (addressOfIndex 2) (addressOfIndex
        3) (addressOfIndex 4)) =
      some ⟨g * addressOfIndex 2, 1⟩
    simp only [execute, executeWith, one_mul, read_at 2 #v[x0, x1], read_at 3 #v[y0, y1],
      read_at 4 #v[x0 + y0, x1 + y1]]
    decide +kernel⟩

/-- An alleged `XOR` row with operands `0` fails `XorSpec` for every successor: the address `0`
reads nothing. Its counter plays no part. -/
def bogusXor : XorRow K :=
  { xorRow with pc := addressOfIndex 2, oA := 0, oB := 0, oC := 0, vA := #v[0, 0] }

example (next : Registers K) : ¬ XorSpec bogusXor next tabData := by
  rintro ⟨⟨hA, -⟩, -⟩
  rw [show bogusXor.fp * bogusXor.oA = 0 from mul_zero 1, MemoryImage.read_zero] at hA
  cases hA

/-- A changed input limb: `execute` from the registers is unchanged, the bindings fail. -/
def xorRow' : XorRow K := { xorRow with vA := #v[x0 + 1, x1] }

example (next : Registers K) : ¬ XorSpec xorRow' next tabData := by
  rintro ⟨⟨hA, -⟩, -⟩
  rw [show xorRow'.fp * xorRow'.oA = 1 * addressOfIndex 2 from rfl, one_mul, read_at 2 #v[x0, x1]] at hA
  exact absurd (Option.some.inj hA) (by decide +kernel)

/-- …so the constraints `main` emits on it fail in every environment over the fixture: its
second pull is no read of the image (`soundness`, read back). -/
example (get : ℕ → K) :
    ¬ ConstraintsHold.Soundness ⟨get, tabData⟩ ((xorTable.main (const xorRow')).operations 0) := by
  intro h
  have hs : XorSpec xorRow' _ tabData := (xorTable.soundness 0 ⟨get, tabData⟩ (const xorRow')
    xorRow' ProvableType.eval_const trivial h).1
  obtain ⟨⟨hA, -⟩, -⟩ := hs
  rw [show xorRow'.fp * xorRow'.oA = 1 * addressOfIndex 2 from rfl, one_mul, read_at 2 #v[x0, x1]] at hA
  exact absurd (Option.some.inj hA) (by decide +kernel)

/-! ### `MUL_NATIVE` -/

/-- The four-product coordinates of the Rust operands are the Rust product. -/
example : E.ofLimbs xyLanes[0] xyLanes[1] = mulXY := by decide +kernel

/-- The honest `MUL_NATIVE` row at `pc = g^1`. -/
def mulRow : MulRow K :=
  ⟨addressOfIndex 1, 1, addressOfIndex 2, addressOfIndex 3, addressOfIndex 5, #v[x0, x1], #v[y0,
      y1], 1, 1, 1, 1⟩

theorem mul_bindings : MulBindings (imageOf tabData).2 mulRow := by
  refine ⟨?_, ?_⟩
  · show (imageOf tabData).2.read (1 * addressOfIndex 2) = some (E.ofLimbs x0 x1)
    rw [one_mul]; exact read_at 2 #v[x0, x1]
  · show (imageOf tabData).2.read (1 * addressOfIndex 3) = some (E.ofLimbs y0 y1)
    rw [one_mul]; exact read_at 3 #v[y0, y1]

/-- `MulSpec` on the honest row, through the product of the Rust vectors. -/
theorem mul_spec : MulSpec mulRow ⟨g * addressOfIndex 1, 1⟩ tabData :=
  ⟨mul_bindings, by
    show execute (imageOf tabData).2 ⟨addressOfIndex 1, 1⟩ (.mulNative (addressOfIndex 2)
        (addressOfIndex 3) (addressOfIndex 5)) =
      some ⟨g * addressOfIndex 1, 1⟩
    simp only [execute, executeWith, one_mul, read_at 2 #v[x0, x1], read_at 3 #v[y0, y1],
      read_at 5 xyLanes]
    decide +kernel⟩

example : ConstraintsHold.Completeness (rowEnv tabData)
    ((mulTable.main (const (mulRowOf (imageOf tabData).2
      (addressOfIndex 1) 1 (addressOfIndex 2) (addressOfIndex 3) (addressOfIndex 5) 1 1 1
          1))).operations 0) :=
  mul_exec_complete mul_spec.exec_eq 1 1 1 1

/-- A changed input limb fails the bindings, and the constraints in every environment. -/
def mulRow' : MulRow K := { mulRow with vB := #v[y0, y1 + 1] }

example (get : ℕ → K) :
    ¬ ConstraintsHold.Soundness ⟨get, tabData⟩ ((mulTable.main (const mulRow')).operations 0) := by
  intro h
  have hs : MulSpec mulRow' _ tabData := (mulTable.soundness 0 ⟨get, tabData⟩ (const mulRow')
    mulRow' ProvableType.eval_const trivial h).1
  obtain ⟨⟨-, hB⟩, -⟩ := hs
  rw [show mulRow'.fp * mulRow'.oB = 1 * addressOfIndex 3 from rfl, one_mul, read_at 3 #v[y0, y1]] at hB
  exact absurd (Option.some.inj hB) (by decide +kernel)

/-! ### `SET_CONSTANT` -/

/-- The honest `SET_CONSTANT` row at `pc = g^2`: the immediate `7 + 8·y` at `g^6`. -/
def setRow : SetRow K := ⟨addressOfIndex 2, 1, addressOfIndex 6, #v[K.ofBits 7, K.ofBits 8], 1, 1⟩

/-- `SetSpec` on the honest row: `SET_CONSTANT g^6 (7 + 8·y)` executes, the cell holding
the immediate. -/
theorem set_spec : SetSpec setRow ⟨g * addressOfIndex 2, 1⟩ tabData :=
  ⟨by
    show execute (imageOf tabData).2 ⟨addressOfIndex 2, 1⟩ (.setConstant (addressOfIndex 6) (E.ofLimbs (K.ofBits 7) (K.ofBits 8))) =
      some ⟨g * addressOfIndex 2, 1⟩
    simp only [execute, executeWith, one_mul, read_at 6 #v[K.ofBits 7, K.ofBits 8]]
    decide +kernel⟩

example : ConstraintsHold.Completeness (rowEnv tabData)
    ((setTable.main (const (setRowOf (addressOfIndex 2) 1 (addressOfIndex 6) (E.ofLimbs (K.ofBits 7) (K.ofBits 8)) 1 1))).operations 0) :=
  set_exec_complete set_spec.exec_eq 1 1

/-- A changed immediate limb: the cell `fp·o` does not hold the row's immediate, so the row
fails `SetRefines` and the constraints fail in every environment. (Whether the program holds
this immediate at `g^2` is the bus's to check.) -/
def setRow' : SetRow K := { setRow with k := #v[K.ofBits 7, K.ofBits 10] }

example (next : Registers K) : ¬ SetSpec setRow' next tabData := by
  intro h
  obtain ⟨hk, -⟩ := (set_refines_iff _ _ _).mp h
  rw [show setRow'.fp * setRow'.o = 1 * addressOfIndex 6 from rfl, one_mul, read_at 6 #v[K.ofBits 7, K.ofBits 8]] at hk
  exact absurd (Option.some.inj hk) (by decide +kernel)

example (get : ℕ → K) :
    ¬ ConstraintsHold.Soundness ⟨get, tabData⟩ ((setTable.main (const setRow')).operations 0) := by
  intro h
  have hs : SetSpec setRow' _ tabData := (setTable.soundness 0 ⟨get, tabData⟩ (const setRow')
    setRow' ProvableType.eval_const trivial h).1
  obtain ⟨hk, -⟩ := (set_refines_iff _ _ _).mp hs
  rw [show setRow'.fp * setRow'.o = 1 * addressOfIndex 6 from rfl, one_mul, read_at 6 #v[K.ofBits 7, K.ofBits 8]] at hk
  exact absurd (Option.some.inj hk) (by decide +kernel)

/-! ### `DEREF` -/

/-- The honest `DEREF` row at `pc = g^3` in `pc` mode (`f_pc = 1`, `f_fp = 0`): pointer `g^8`
at `g^7`, local cell `g^9`, target `g^8 · 1` holding `g² · g^3`. -/
def derefRow : DerefRow K :=
  ⟨addressOfIndex 3, 1, addressOfIndex 7, 1, addressOfIndex 9, 1, 0, addressOfIndex 8, #v[K.ofBits
      5, K.ofBits 6], 1, 1, 1, 1⟩

/-- The `cell`-mode row at `pc = g^6`: pointer `g^26` at `g^25`, local cell `g^27`, target
`g^26 · 1` holding the local word. -/
def derefCellRow : DerefRow K :=
  ⟨addressOfIndex 6, 1, addressOfIndex 25, 1, addressOfIndex 27, 0, 0, addressOfIndex 26, #v[K.ofBits 3, K.ofBits 4], 1, 1, 1, 1⟩

/-- The `fp`-mode row at `pc = g^7`: pointer `g^29` at `g^28`, local cell `g^30` (read, not
stored), target `g^29 · 1` holding `fp = 1`. -/
def derefFpRow : DerefRow K :=
  ⟨addressOfIndex 7, 1, addressOfIndex 28, 1, addressOfIndex 30, 0, 1, addressOfIndex 29, #v[K.ofBits 9, K.ofBits 9], 1, 1, 1, 1⟩

theorem deref_bindings : DerefBindings (imageOf tabData).2 derefRow .pc := by
  refine ⟨rfl, ?_, ?_⟩
  · show (imageOf tabData).2.read (1 * addressOfIndex 7) = some (E.ofLimbs (addressOfIndex 8) 0)
    rw [one_mul]; exact read_at 7 #v[addressOfIndex 8, 0]
  · show (imageOf tabData).2.read (1 * addressOfIndex 9) = some (E.ofLimbs (K.ofBits 5) (K.ofBits 6))
    rw [one_mul]; exact read_at 9 #v[K.ofBits 5, K.ofBits 6]

theorem derefCell_bindings : DerefBindings (imageOf tabData).2 derefCellRow .cell := by
  refine ⟨rfl, ?_, ?_⟩
  · show (imageOf tabData).2.read (1 * addressOfIndex 25) = some (E.ofLimbs (addressOfIndex 26) 0)
    rw [one_mul]; exact read_at 25 #v[addressOfIndex 26, 0]
  · show (imageOf tabData).2.read (1 * addressOfIndex 27) = some (E.ofLimbs (K.ofBits 3) (K.ofBits 4))
    rw [one_mul]; exact read_at 27 #v[K.ofBits 3, K.ofBits 4]

theorem derefFp_bindings : DerefBindings (imageOf tabData).2 derefFpRow .fp := by
  refine ⟨rfl, ?_, ?_⟩
  · show (imageOf tabData).2.read (1 * addressOfIndex 28) = some (E.ofLimbs (addressOfIndex 29) 0)
    rw [one_mul]; exact read_at 28 #v[addressOfIndex 29, 0]
  · show (imageOf tabData).2.read (1 * addressOfIndex 30) = some (E.ofLimbs (K.ofBits 9) (K.ofBits 9))
    rw [one_mul]; exact read_at 30 #v[K.ofBits 9, K.ofBits 9]

/-- `DEREF g^7 1 g^9` in `pc` mode executes from `(g^3, 1)`: the target holds the return address
`g² · g^3`. -/
theorem deref_exec :
    execute (imageOf tabData).2 ⟨addressOfIndex 3, 1⟩ (.deref (addressOfIndex 7) 1 (addressOfIndex
        9) .pc) =
      some ⟨g * addressOfIndex 3, 1⟩ := by
  simp only [execute, executeWith, one_mul, mul_one, read_lit 7 (addressOfIndex 8) 0,
      Option.bind_eq_bind,
    Option.bind_some, guard, isInK_ofLimbs, ite_true, limb_ofLimbs, Matrix.cons_val_zero,
    read_lit 9 (K.ofBits 5) (K.ofBits 6), read_lit 8 (g ^ 2 * addressOfIndex 3) 0, derefSource, ofK_eq_ofLimbs]
  decide +kernel

/-- In `cell` mode from `(g^6, 1)`: the target holds the local word. -/
theorem derefCell_exec :
    execute (imageOf tabData).2 ⟨addressOfIndex 6, 1⟩ (.deref (addressOfIndex 25) 1 (addressOfIndex
        27) .cell) =
      some ⟨g * addressOfIndex 6, 1⟩ := by
  simp only [execute, executeWith, one_mul, mul_one, read_lit 25 (addressOfIndex 26) 0,
      Option.bind_eq_bind,
    Option.bind_some, guard, isInK_ofLimbs, ite_true, limb_ofLimbs, Matrix.cons_val_zero,
    read_lit 27 (K.ofBits 3) (K.ofBits 4), read_lit 26 (K.ofBits 3) (K.ofBits 4), derefSource]
  decide +kernel

/-- In `fp` mode from `(g^7, 1)`: the target holds `fp = 1`; the local cell is read all the
same. -/
theorem derefFp_exec :
    execute (imageOf tabData).2 ⟨addressOfIndex 7, 1⟩ (.deref (addressOfIndex 28) 1 (addressOfIndex
        30) .fp) =
      some ⟨g * addressOfIndex 7, 1⟩ := by
  simp only [execute, executeWith, one_mul, mul_one, read_lit 28 (addressOfIndex 29) 0,
      Option.bind_eq_bind,
    Option.bind_some, guard, isInK_ofLimbs, ite_true, limb_ofLimbs, Matrix.cons_val_zero,
    read_lit 30 (K.ofBits 9) (K.ofBits 9), read_lit 29 1 0, derefSource, ofK_eq_ofLimbs]
  decide +kernel

/-- `DerefSpec` in each store mode: the bindings and the execution, with the same mode. -/
theorem deref_spec : DerefSpec derefRow ⟨g * addressOfIndex 3, 1⟩ tabData :=
  ⟨.pc, deref_bindings, deref_exec⟩

theorem derefCell_spec : DerefSpec derefCellRow ⟨g * addressOfIndex 6, 1⟩ tabData :=
  ⟨.cell, derefCell_bindings, derefCell_exec⟩

theorem derefFp_spec : DerefSpec derefFpRow ⟨g * addressOfIndex 7, 1⟩ tabData :=
  ⟨.fp, derefFp_bindings, derefFp_exec⟩

/-- A valid execution in each store mode alone yields a satisfying row
(`deref_exec_complete`); its successor is the one `DerefSpec` names. -/
example : ConstraintsHold.Completeness (rowEnv tabData)
    ((derefTable.main (const (derefRowOf (imageOf tabData).2
      (addressOfIndex 3) 1 (addressOfIndex 7) 1 (addressOfIndex 9) .pc 1 1 1 1))).operations 0) :=
  deref_exec_complete deref_exec 1 1 1 1

example : ConstraintsHold.Completeness (rowEnv tabData)
    ((derefTable.main (const (derefRowOf (imageOf tabData).2
      (addressOfIndex 6) 1 (addressOfIndex 25) 1 (addressOfIndex 27) .cell 1 1 1
          1))).operations 0) :=
  deref_exec_complete derefCell_exec 1 1 1 1

example : ConstraintsHold.Completeness (rowEnv tabData)
    ((derefTable.main (const (derefRowOf (imageOf tabData).2
      (addressOfIndex 7) 1 (addressOfIndex 28) 1 (addressOfIndex 30) .fp 1 1 1 1))).operations 0) :=
  deref_exec_complete derefFp_exec 1 1 1 1

/-- The counterexample to a step-only contract: the honest row with the flag pair
`(1, 1)` executes the `pc`-mode instruction from its registers (the flags are no input of
`execute`)… -/
def invalidDeref : DerefRow K := { derefRow with fpc := 1, ffp := 1 }

example : execute (imageOf tabData).2 ⟨invalidDeref.pc, invalidDeref.fp⟩
    (.deref (addressOfIndex 7) 1 (addressOfIndex 9) .pc) = some ⟨g * addressOfIndex 3, 1⟩ :=
  deref_exec

/-- …and fails `DerefSpec` for every successor: `(1, 1)` is no store mode's flags. -/
example (next : Registers K) : ¬ DerefSpec invalidDeref next tabData := by
  rintro ⟨mode, ⟨hflags, -, -⟩, -⟩
  cases mode <;> exact absurd hflags (by decide +kernel)

/-- The flag pair `(1, 1)` cannot be pulled either: its bytecode tuple decodes to nothing, at
this counter or any other and over any data. -/
example (pc : K) (data : ProverData K) :
    ¬ BytecodePull.Guarantees ⟨pc, 1, Opcode.deref.busCode, #v[addressOfIndex 7, 1, addressOfIndex
        9, 1, 1, 0, 0, 0, 0, 0, 0, 0]⟩
      data := by
  rintro ⟨ins, hdec⟩
  have h : decode (#v[Opcode.deref.busCode] ++ #v[addressOfIndex 7, 1, addressOfIndex 9, 1, 1, 0, 0,
      0, 0, 0, 0, 0]) = none := by
    decide +kernel
  exact nomatch h.symm.trans hdec

/-! ### `JUMP` -/

/-- The honest `JUMP` row at `pc = g^4`, taken: `c = 1`, `d = g^6`, `f = 1`. -/
def jumpRow : JumpRow K := ⟨addressOfIndex 4, 1, addressOfIndex 10, addressOfIndex 11,
    addressOfIndex 12, 1, addressOfIndex 6, 1, 1, 1, 1, 1⟩

/-- The untaken `JUMP` row at `pc = g^8`: `c = 0`, the same `d`, `f`. -/
def jumpRow0 : JumpRow K := ⟨addressOfIndex 8, 1, addressOfIndex 13, addressOfIndex 11,
    addressOfIndex 12, 0, addressOfIndex 6, 1, 1, 1, 1, 1⟩

theorem jump_bindings : JumpBindings (imageOf tabData).2 jumpRow := by
  refine ⟨?_, ?_, ?_⟩
  · show (imageOf tabData).2.read (1 * addressOfIndex 10) = some (E.ofLimbs 1 0)
    rw [one_mul]; exact read_at 10 #v[1, 0]
  · show (imageOf tabData).2.read (1 * addressOfIndex 11) = some (E.ofLimbs (addressOfIndex 6) 0)
    rw [one_mul]; exact read_at 11 #v[addressOfIndex 6, 0]
  · show (imageOf tabData).2.read (1 * addressOfIndex 12) = some (E.ofLimbs 1 0)
    rw [one_mul]; exact read_at 12 #v[1, 0]

theorem jump0_bindings : JumpBindings (imageOf tabData).2 jumpRow0 := by
  refine ⟨?_, ?_, ?_⟩
  · show (imageOf tabData).2.read (1 * addressOfIndex 13) = some (E.ofLimbs 0 0)
    rw [one_mul]; exact read_at 13 #v[0, 0]
  · show (imageOf tabData).2.read (1 * addressOfIndex 11) = some (E.ofLimbs (addressOfIndex 6) 0)
    rw [one_mul]; exact read_at 11 #v[addressOfIndex 6, 0]
  · show (imageOf tabData).2.read (1 * addressOfIndex 12) = some (E.ofLimbs 1 0)
    rw [one_mul]; exact read_at 12 #v[1, 0]

/-- `JumpSpec` on the taken row: the branch is taken, to `(g^6, 1)`. -/
theorem jump_spec : JumpSpec jumpRow ⟨addressOfIndex 6, 1⟩ tabData :=
  ⟨jump_bindings, by
    show execute (imageOf tabData).2 ⟨addressOfIndex 4, 1⟩ (.jump (addressOfIndex 10)
        (addressOfIndex 11) (addressOfIndex 12)) =
      some ⟨addressOfIndex 6, 1⟩
    simp only [execute, executeWith, one_mul, read_at 10 #v[1, 0], read_at 11 #v[addressOfIndex
        6, 0],
      read_at 12 #v[1, 0]]
    decide +kernel⟩

/-- `JumpSpec` on the untaken row: fall-through to `(g^9, 1)`. -/
theorem jump0_spec : JumpSpec jumpRow0 ⟨g * addressOfIndex 8, 1⟩ tabData :=
  ⟨jump0_bindings, by
    show execute (imageOf tabData).2 ⟨addressOfIndex 8, 1⟩ (.jump (addressOfIndex 13)
        (addressOfIndex 11) (addressOfIndex 12)) =
      some ⟨g * addressOfIndex 8, 1⟩
    simp only [execute, executeWith, one_mul, read_at 13 #v[0, 0], read_at 11 #v[addressOfIndex
        6, 0],
      read_at 12 #v[1, 0]]
    decide +kernel⟩

/-- Either valid execution alone yields a satisfying row, in its honest environment, witnesses
included; `jump_spec` and `jump0_spec` name the successors `main` returns. -/
example : ConstraintsHold.Completeness
    (jumpEnv tabData
      (jumpRowOf (imageOf tabData).2 (addressOfIndex 4) 1 (addressOfIndex 10) (addressOfIndex 11)
          (addressOfIndex 12) 1 1 1 1))
    ((jumpTable.main (const (jumpRowOf (imageOf tabData).2
      (addressOfIndex 4) 1 (addressOfIndex 10) (addressOfIndex 11) (addressOfIndex 12) 1 1 1
          1))).operations 0) :=
  jump_exec_complete jump_spec.exec_eq 1 1 1 1

example : ConstraintsHold.Completeness
    (jumpEnv tabData
      (jumpRowOf (imageOf tabData).2 (addressOfIndex 8) 1 (addressOfIndex 13) (addressOfIndex 11)
          (addressOfIndex 12) 1 1 1 1))
    ((jumpTable.main (const (jumpRowOf (imageOf tabData).2
      (addressOfIndex 8) 1 (addressOfIndex 13) (addressOfIndex 11) (addressOfIndex 12) 1 1 1
          1))).operations 0) :=
  jump_exec_complete jump0_spec.exec_eq 1 1 1 1

-- Clean's array generator computes the same two witnesses as `jumpEnv` holds: `w = 1⁻¹ = 1`,
-- `b = 1` on the taken row, `w = 0`, `b = 0` on the untaken one (compiled).
#guard (jumpTable.main (const jumpRow)).witgen default #[] = #[1, 1]
#guard (jumpTable.main (const jumpRow0)).witgen default #[] = #[0, 0]

example : (jumpEnv tabData jumpRow).get 0 = 1 ∧ (jumpEnv tabData jumpRow).get 1 = 1 := by
  decide +kernel

/-- With `v_cond = 0` the two residuals `main` asserts force `b = 0`, whatever the inverse `w`:
booleanity of `b` alone would have accepted `b = 1`. -/
example (w b : K) (h1 : b + 0 * w = 0) (h2 : 0 * (b + 1) = 0) : b = 0 := by
  simpa using flags_sound h1 h2

/-! ### `KECCAK` -/

-- The executor test `keccak_permutes_in_both_layouts` at leanVM 4af2cddd, its first permutation:
-- the input lanes (the words `a, b, a, b`, the padding's first byte in lane `8`, its last bit in
-- lane `16`, a zero capacity), and their image under `keccak_f` (`hash.rs`, computed
-- outside Lean).
def kLin : Vector K 25 :=
  #v[K.ofBits 0x123456789abcdef, K.ofBits 0xfedcba9876543210, K.ofBits 0xdeadbeefcafebabe,
    K.ofBits 0xbadf00d0badf00d, K.ofBits 0x123456789abcdef, K.ofBits 0xfedcba9876543210,
    K.ofBits 0xdeadbeefcafebabe, K.ofBits 0xbadf00d0badf00d, K.ofBits 0x1, K.ofBits 0x0,
    K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0,
    K.ofBits 0x8000000000000000, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0,
    K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0, K.ofBits 0x0]

def kLout : Vector K 25 :=
  #v[K.ofBits 0x8dbfafed17b66d45, K.ofBits 0x30fd63be3bf8b935, K.ofBits 0x77167d7a851a2a5a,
    K.ofBits 0xd9174937e0d9005e, K.ofBits 0xa6a08643e0752e62, K.ofBits 0x96fa9d5eb49e3867,
    K.ofBits 0xd3075d1a22781d5, K.ofBits 0x81ae728bf7328686, K.ofBits 0xf51da81b6f1b6499,
    K.ofBits 0xdaf2a8af5b43dbf9, K.ofBits 0xdbf85b3cc1312641, K.ofBits 0x993d35c56291827e,
    K.ofBits 0x47fd59ac60e225e2, K.ofBits 0x36607d1d9e6abed, K.ofBits 0x6cee5561314ca0f3,
    K.ofBits 0x3e20ee955c09012e, K.ofBits 0x8a928dc9e22c3dcf, K.ofBits 0x7f24a1dac6837929,
    K.ofBits 0xd22b33eacce5fcd2, K.ofBits 0x2b1e71fdcd52b881, K.ofBits 0x427618061608ac91,
    K.ofBits 0x44c480aa40bfdbf9, K.ofBits 0x7a29ee993739ddb0, K.ofBits 0xf7f9aa87f90247d1,
    K.ofBits 0xe5177d767bf6bd92]

/-- Output cell `c` in the odd layout: lane `0` alone in the high limb of cell `0`, then the lane
pairs `(2c - 1, 2c)`. -/
def kOutCell (L : Vector K 25) (c : ℕ) : Vector K 2 :=
  if c = 0 then #v[0, L[0]] else #v[L.getD (2 * c - 1) 0, L.getD (2 * c) 0]

/-- The `KECCAK` image: `a, b` at `2, 3`, the tail at `4..7`, `b8` at `8` (its high limb
`0x5555`, which holds no lane in the even layout, is free), the zero capacity at `9..12`, and the
thirteen output cells at `13..25`. -/
def kMemOf (L : Vector K 25) : Array (Vector K 2) :=
  #[(#v[0, 0] : Vector K 2), #v[0, 0], #v[kLin[0], kLin[1]], #v[kLin[2], kLin[3]],
    #v[kLin[8], 0], #v[0, 0], #v[0, 0], #v[0, 0], #v[kLin[16], K.ofBits 0x5555],
    #v[0, 0], #v[0, 0], #v[0, 0], #v[0, 0]] ++
  (List.range 13).toArray.map (kOutCell L) ++ (List.replicate 6 (#v[0, 0] : Vector K 2)).toArray

def kMem : Array (Vector K 2) := kMemOf kLout

/-- The output's 54 pieces: sixteen bits each of its six values (`keccakPieceBit`), of `kLout`'s
lanes. -/
def kPieces : Vector K 54 :=
  #v[K.ofBits 0x6d45, K.ofBits 0x17b6, K.ofBits 0xafed, K.ofBits 0x8dbf, K.ofBits 0xb935,
    K.ofBits 0x3bf8, K.ofBits 0x63be, K.ofBits 0x30fd, K.ofBits 0x2a5a, K.ofBits 0x2e62,
    K.ofBits 0xe075, K.ofBits 0x8643, K.ofBits 0xa6a0, K.ofBits 0x3867, K.ofBits 0xb49e,
    K.ofBits 0x9d5e, K.ofBits 0x96fa, K.ofBits 0x81d5, K.ofBits 0x6499, K.ofBits 0x6f1b,
    K.ofBits 0xa81b, K.ofBits 0xf51d, K.ofBits 0xdbf9, K.ofBits 0x5b43, K.ofBits 0xa8af,
    K.ofBits 0xdaf2, K.ofBits 0x2641, K.ofBits 0x25e2, K.ofBits 0x60e2, K.ofBits 0x59ac,
    K.ofBits 0x47fd, K.ofBits 0xabed, K.ofBits 0xd9e6, K.ofBits 0x7d1, K.ofBits 0x366,
    K.ofBits 0xa0f3, K.ofBits 0x7929, K.ofBits 0xc683, K.ofBits 0xa1da, K.ofBits 0x7f24,
    K.ofBits 0xfcd2, K.ofBits 0xcce5, K.ofBits 0x33ea, K.ofBits 0xd22b, K.ofBits 0xb881,
    K.ofBits 0xdbf9, K.ofBits 0x40bf, K.ofBits 0x80aa, K.ofBits 0x44c4, K.ofBits 0xddb0,
    K.ofBits 0x3739, K.ofBits 0xee99, K.ofBits 0x7a29, K.ofBits 0x47d1]

/-- The honest `KECCAK` row at `pc = g^5`, `fp = 1`: `m = [2, 3, 2, 3]`, `tail = 4`, `b8 = 8`,
`cap = 9`, `out = 13`, even in, odd out, all thirteen output cells written, the free limb
`0x5555`, every count `1`. -/
def keccakRow : KeccakRow K :=
  ⟨addressOfIndex 5, 1, #v[addressOfIndex 2, addressOfIndex 3, addressOfIndex 2, addressOfIndex 3],
      addressOfIndex 4, addressOfIndex 8, addressOfIndex 9, addressOfIndex 13, 0, 1, 1, 1, 0,
    Vector.replicate 8 0, 0, K.ofBits 0x5555, kLin, kLout, kPieces, Vector.replicate 26 1, 1⟩

/-- The honest row's mode: even in, odd out, all thirteen cells. -/
def kMode : KeccakMode := .cells false true .all

/-- The word at `g^k` of a thirty-two-word image, as a value `e` of its limbs. -/
theorem readMem (mem : Array (Vector K 2)) (hs : mem.size = 32) (k : ℕ) (hk : k < 32) (e : E)
    (h : E.ofLimbs (mem[k]'(by rw [hs]; exact hk))[0] (mem[k]'(by rw [hs]; exact hk))[1] = e) :
    (imageOf (dataOf mem)).2.read (addressOfIndex k) = some e :=
  (readAt (dataOf_logSize hs) (dataOf_wellShaped hs) k _ hk rfl).trans (congrArg some h)

/-- The memory index of read cell `c`. -/
def kInIdx : Fin 13 → ℕ := ![2, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

theorem keccakRow_inOffset : ∀ c : Fin 13,
    keccakRow.fp * keccakInputCellOffset keccakRow.oms keccakRow.otail keccakRow.ob8
        keccakRow.ocap c =
      addressOfIndex (kInIdx c) := by
  simp only [K.mul_eq_ofBits_mulN]
  decide +kernel

theorem keccakRow_outOffset : ∀ c : Fin 13,
    keccakRow.fp * (g ^ c.val * keccakRow.oout) = addressOfIndex (c.val + 13) := by
  intro c
  rw [addressOfIndex, LeanVM.Guest.Value.g_pow_eq_ofBits (by omega),
    LeanVM.Guest.Value.g_pow_eq_ofBits (by omega), K.mul_eq_ofBits_mulN, K.mul_eq_ofBits_mulN]
  revert c
  decide +kernel

/-- The honest row is bound to the image. -/
theorem keccak_bindings : KeccakBindings (imageOf (dataOf kMem)).2 keccakRow kMode := by
  refine ⟨fun c ↦ ?_, fun c _ ↦ ?_⟩
  · refine (congrArg (imageOf (dataOf kMem)).2.read (keccakRow_inOffset c)).trans ?_
    fin_cases c <;> exact readMem _ (by decide +kernel) _ (by decide) _ (by decide +kernel)
  · refine (congrArg (imageOf (dataOf kMem)).2.read (keccakRow_outOffset c)).trans ?_
    fin_cases c <;> exact readMem _ (by decide +kernel) _ (by decide) _ (by decide +kernel)

/-- The permutation of the input lanes is the executor's, in one kernel evaluation of
Keccak-f[1600], in its scalar form (`keccakF_eq_keccakFScalar`). -/
theorem keccak_lanes :
    ∀ l : Fin 25, stateLanes (keccakF1600 (laneState keccakRow.inLanes)) l = kLout[l] := by
  rw [LeanVM.Fast.Keccak.keccakF_eq_keccakFScalar]
  decide +kernel

/-- Keccak-f[1600] of the input lanes is the state of `kLout`. -/
theorem keccak_state : keccakF1600 (laneState keccakRow.inLanes) = laneState kLout.get := by
  rw [← laneState_stateLanes (keccakF1600 _)]
  exact congrArg laneState (funext keccak_lanes)

/-- The named assumption holds of the honest row: its lanes, and its pieces those of `kLout`. -/
theorem keccak_relation : KeccakRelation keccakRow := by
  refine ⟨funext fun l ↦ (keccak_lanes l).symm, ?_⟩
  rw [keccak_state]
  funext p
  revert p
  decide +kernel

/-- The honest row's flags are its mode's. -/
theorem keccak_flags : KeccakFlags keccakRow kMode := by
  intro k
  fin_cases k <;> rfl

/-- A mode whose flags the honest row's are is its mode. -/
theorem keccak_mode {mode : KeccakMode} (hf : KeccakFlags keccakRow mode) : mode = kMode :=
  keccakFlagWord_injective (hf.flagWord.symm.trans keccak_flags.flagWord)

/-- `KeccakSpec` on the honest row, through `keccak_refines_of`: bound, permuting, and the
successor is `(g · g^5, 1)`. -/
theorem keccak_spec : KeccakSpec keccakRow ⟨g * addressOfIndex 5, 1⟩ (dataOf kMem) :=
  keccak_refines_of ⟨kMode, keccak_flags, keccak_bindings⟩ keccak_relation

/-- The valid execution alone yields a satisfying row, with any counts. -/
example : ConstraintsHold.Completeness (rowEnv (dataOf kMem))
    ((keccakTable.main (const (keccakRowOf (imageOf (dataOf kMem)).2 (addressOfIndex 5) 1
        keccakRow.oms
      (addressOfIndex 4) (addressOfIndex 8) (addressOfIndex 9) (addressOfIndex 13) kMode
        (Vector.replicate 26 1) 1))).operations 0) := by
  obtain ⟨mode, hf, -, hexec⟩ := keccak_spec
  obtain rfl := keccak_mode hf
  exact keccak_exec_complete hexec _ _

/-- A nonzero free limb is rejected: an image whose first output cell (odd layout) has a nonzero
low limb, which holds no lane, does not balance the row's read of it, so the constraints `main`
emits on the honest row fail in every environment over that image. -/
def badMem : Array (Vector K 2) := kMem.set! 13 #v[1, kLout[0]]

example (get : ℕ → K) :
    ¬ ConstraintsHold.Soundness ⟨get, dataOf badMem⟩
      ((keccakTable.main (const keccakRow)).operations 0) := by
  intro h
  have hs : KeccakSpec keccakRow _ (dataOf badMem) :=
    (keccakTable.soundness 0 ⟨get, dataOf badMem⟩ (const keccakRow) keccakRow
      ProvableType.eval_const keccak_relation h).1
  obtain ⟨mode, hf, hb, -⟩ := hs
  obtain rfl := keccak_mode hf
  have h0 := hb.out_eq 0 (by decide)
  rw [keccakRow_outOffset 0] at h0
  change (imageOf (dataOf badMem)).2.read (addressOfIndex 13) = _ at h0
  rw [readMem badMem (by decide +kernel) 13 (by decide) _ rfl] at h0
  exact absurd (Option.some.inj h0) (by decide +kernel)

/-- The boundary with the Keccak reduction: an output lane holding a wrong but canonical word,
consistently in the row and in the image. The row is bound and locally complete, and it fails
the permutation relation and the functional specification: that failure is the Keccak GKR's to
enforce. -/
def wrongLout : Vector K 25 := kLout.set 0 (kLout[0] + 1)

def keccakRow' : KeccakRow K := { keccakRow with lout := wrongLout }

/-- The wrong row is bound to the image holding its output lanes. -/
theorem keccak'_bindings :
    KeccakBindings (imageOf (dataOf (kMemOf wrongLout))).2 keccakRow' kMode := by
  refine ⟨fun c ↦ ?_, fun c _ ↦ ?_⟩
  · refine (congrArg (imageOf (dataOf (kMemOf wrongLout))).2.read (keccakRow_inOffset c)).trans ?_
    fin_cases c <;> exact readMem _ (by decide +kernel) _ (by decide) _ (by decide +kernel)
  · refine (congrArg (imageOf (dataOf (kMemOf wrongLout))).2.read (keccakRow_outOffset c)).trans ?_
    fin_cases c <;> exact readMem _ (by decide +kernel) _ (by decide) _ (by decide +kernel)

example : ConstraintsHold.Completeness (rowEnv (dataOf (kMemOf wrongLout)))
    ((keccakTable.main (const keccakRow')).operations 0) :=
  have hf : KeccakFlags keccakRow' kMode := keccak_flags
  (keccakTable.completeness 0 (rowEnv (dataOf (kMemOf wrongLout))) (const keccakRow')
    (by simp only [circuit_norm, keccakTable, keccakTableFree, memRead, memReadIf, bytecodeRead,
      -BitVec.reduceNeg])
    keccakRow' ProvableType.eval_const_prover ⟨kMode, hf, keccak'_bindings⟩).1

theorem keccak'_no_relation : ¬ KeccakRelation keccakRow' := by
  intro h
  exact absurd ((congrFun h.1 0).trans (keccak_lanes 0)) (by decide +kernel)

/-- Writing all thirteen cells, the wrong row fails the functional specification: every output lane
is bound to a written cell, which the execution checks against Keccak-f[1600]. -/
example (next : Registers K) : ¬ KeccakSpec keccakRow' next (dataOf (kMemOf wrongLout)) := by
  rintro ⟨mode, hf, hb, hexec⟩
  obtain rfl := keccak_mode hf
  exact absurd ((congrFun (KeccakRefines.lanes_of_all hb hexec) 0).trans (keccak_lanes 0))
    (by decide +kernel)

/-- The same wrong lanes in a row writing output cell `0` alone (`out_cells = One`): lane `0` is
in cell `0` (odd layout), so the row still fails; a wrong lane the row writes to no cell would not
be seen by memory at all, and is the Keccak reduction's to reject (`KeccakRelation`). -/
def keccakRowOne : KeccakRow K := { keccakRow' with outTwo := 0, outAll := 0 }

example (next : Registers K) : ¬ KeccakSpec keccakRowOne next (dataOf (kMemOf wrongLout)) := by
  rintro ⟨mode, hf, hb, hexec⟩
  have hm : mode = .cells false true .one := by
    have hone : KeccakFlags keccakRowOne (.cells false true .one) := by
      intro k; fin_cases k <;> rfl
    exact keccakFlagWord_injective (hf.flagWord.symm.trans hone.flagWord)
  subst hm
  obtain ⟨input, output, hin, hout, hcells, -⟩ :=
    (execute_keccak_eq_some_iff _ _ _ _ _ _ _ _ _).mp hexec
  have h0 : output 0 = laneCells keccakRowOne.outLanes true 0 0 :=
    Option.some.inj ((hout 0 (by decide)).symm.trans (hb.out_eq 0 (by decide)))
  have hc := hcells 0 (by decide)
  have hinput : input = laneCells keccakRowOne.inLanes false keccakRowOne.free := by
    funext c; exact Option.some.inj ((hin c).symm.trans (hb.in_eq c))
  simp only [keccakWrittenCells] at hc
  rw [h0, hinput, stateOfCells_laneCells, cellsOfState_eq_laneCells] at hc
  revert hc
  show ¬ laneCells wrongLout.get true 0 0 =
    laneCells (stateLanes (keccakF1600 (laneState keccakRow.inLanes))) true 0 0
  rw [show stateLanes (keccakF1600 (laneState keccakRow.inLanes)) = kLout.get from
    funext keccak_lanes]
  decide +kernel

end LeanVMTests.Arithmetization.Tables
