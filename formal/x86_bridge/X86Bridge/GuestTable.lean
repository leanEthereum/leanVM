module

public import X86Bridge.GuestProgram
public import X86Bridge.DigestSd

/-!
# `Program::from` on the kept guest: the stacked bytecode and the IV are `formal/`'s

`FvPModel.progOf` builds the node's view of the guest (`ProgV`: the stacked bytecode's length, the IV's bytes, the
stacked words, the instruction count) from the kept instructions' words over `gpI`, `g_pow` read from the binary's
tables `G_LOW` and `G_HIGH`. `gpI` is `x^e` on every `u32` (`gpI_ok`, the bridge's `GPowOk`), an instruction's words
decode to the tuple the bridge's `encodeW` gives (`encode_opWords`), so the stacked words are the bridge's `stackedW`
(`stackedM_eq`) and the IV's bytes its `ivW`'s (`ivBytes_eq`). For the deployed guest (`progOf_guest`): `16 * 2^19`
words, `formal/`'s `bytecodeWords guestProgram`, the IV `deployedSeed guestProgram`, `2^19` instructions.
-/

@[expose] public section

namespace X86Bridge.GuestTable

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest LeanVM.Semantics
open LeanVM LeanVM.Arithmetization
open X86.Pilot.FvPModel
open X86Bridge.Decode (opWords encodeW slotsW stackedW ivW GPowOk OpWordsOk)
open X86Bridge.GuestProgram (cvOf)

/-! ## `g_pow` over the tables -/

theorem tw_bytes (ws : Array UInt64) {i : ℕ} (hi : i < ws.size) : tw (X86.Tables.bytes ws) i = ws[i].toBitVec := by
  have hl := Field.bytes_length ws
  have he : (((X86.Tables.bytes ws).data.toList.drop (8 * i)).take 8) =
      (List.range 8).map fun k => (ws[i] >>> (8 * k).toUInt64).toUInt8 := by
    refine List.ext_getElem? fun k => ?_
    by_cases hk : k < 8
    · rw [List.getElem?_take, ite_eq_left hk, List.getElem?_drop, Field.bytes_toList,
        Field.getElem?_flatMap_const 8 _ (fun _ => by simp) _ i k hk, Array.getElem?_toList,
        Array.getElem?_eq_getElem hi]
      simp
    · rw [List.getElem?_take, ite_eq_right hk, List.getElem?_eq_none (by simp; omega)]
  unfold tw
  rw [he, Field.ofBytes_le]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
  rfl

theorem gLow_tw {i : ℕ} (hi : i < 2 ^ 16) : BF64.ofBitVec (tw X86.Tables.gLow i) = addressOfIndex i := by
  rw [X86.Tables.gLow, tw_bytes _ (by rw [Field.powers_size]; exact hi), ← getElem!_pos (X86.Tables.powers 2) i
    (by rw [Field.powers_size]; exact hi)]
  exact Field.kOf_powers 2 hi

theorem gHigh_tw {i : ℕ} (hi : i < 2 ^ 16) : BF64.ofBitVec (tw X86.Tables.gHigh i) = addressOfIndex (65536 * i) := by
  rw [X86.Tables.gHigh, tw_bytes _ (by rw [Field.powers_size]; exact hi), ← getElem!_pos (X86.Tables.powers _) i
    (by rw [Field.powers_size]; exact hi)]
  show LeanVM.Prover.Fast.kOf _ = _
  rw [Field.kOf_powers _ hi, Field.kOf_hiStep, ← pow_mul]

/-- **`gpI` is `x^e`** on every `u32`. -/
theorem gpI_ok : GPowOk gpI := by
  intro e he
  have h : BF64.ofBitVec (gpI e) = addressOfIndex e := by
    unfold gpI
    by_cases h0 : e / 65536 = 0
    · rw [ite_eq_left h0]
      exact gLow_tw (by omega)
    · rw [ite_eq_right h0, Field.kOf_mulF64, gLow_tw (by omega), gHigh_tw (by omega), ← pow_add, Nat.mod_add_div]
  exact congrArg (·.toBitVec) h

/-! ## The stacked words -/

/-- **An instruction's words decode to the bridge's tuple.** -/
theorem encode_opWords (gp : ℕ → BitVec 64) {op : OffsetInstruction} (h : OpWordsOk op) :
    X86.Pilot.IsaFrom.encode gp (opOfW (opWords op)) = encodeW gp op := by
  cases op with
  | set o k0 k1 =>
    simp only [opWords, Decode.u64Words, opOfW, List.cons_append, List.nil_append, List.getD_cons_zero,
      List.getD_cons_succ, Nat.mod_add_div]
    rfl
  | deref o1 o2 o3 mode => cases mode <;> rfl
  | keccak m0 m1 m2 m3 tail b8 cap out inOdd outOdd outCells =>
    cases inOdd <;> cases outOdd <;> cases outCells <;> rfl
  | _ => rfl

theorem stv_eq {ops : List OffsetInstruction} (hok : ∀ op ∈ ops, OpWordsOk op) {s pc : ℕ} (hs : s < 16)
    (hpc : pc < ops.length) :
    stvM (ops.map opWords) (ops.length * s + pc) = (slotsW gpI (ops[pc])).getD s 0 := by
  have hn : 0 < ops.length := by omega
  have hd : (ops.length * s + pc) / ops.length = s := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hpc, Nat.zero_add]
  have hm : (ops.length * s + pc) % ops.length = pc := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpc]
  have hget : (ops.map opWords).getD pc [] = opWords ops[pc] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hpc]
    rfl
  unfold stvM
  rw [List.length_map, hd, hm, hget]
  by_cases h3 : 3 ≤ s
  · rw [ite_eq_left ⟨h3, hs⟩, encode_opWords gpI (hok _ (List.getElem_mem hpc)), slotsW,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    simp
  · rw [ite_eq_right (fun h => h3 h.1), slotsW, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
    have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl

/-- **The stacked words are the bridge's `stackedW`.** -/
theorem stackedM_eq {ops : List OffsetInstruction} (hok : ∀ op ∈ ops, OpWordsOk op) :
    stackedM (ops.map opWords) = stackedW gpI ops := by
  refine List.ext_getElem? fun i => ?_
  rcases Nat.eq_zero_or_pos ops.length with h0 | hn
  · rw [List.eq_nil_of_length_eq_zero h0]
    rfl
  · by_cases hi : i < 16 * ops.length
    · obtain ⟨s, pc, hs, hpc, rfl⟩ : ∃ s pc, s < 16 ∧ pc < ops.length ∧ i = ops.length * s + pc :=
        ⟨i / ops.length, i % ops.length, by rw [Nat.div_lt_iff_lt_mul hn]; omega, Nat.mod_lt _ hn,
          (Nat.div_add_mod i ops.length).symm⟩
      rw [stackedM, List.getElem?_map, List.getElem?_range (by rw [List.length_map]; omega), Option.map_some,
        stackedW, Field.getElem?_flatMap_const ops.length _ (fun _ => by simp) _ s pc hpc,
        List.getElem?_range hs, Option.bind_some, List.getElem?_map, List.getElem?_eq_getElem hpc, Option.map_some,
        stv_eq hok hs hpc]
    · rw [List.getElem?_eq_none (by simp [stackedM]; omega), List.getElem?_eq_none]
      simp only [stackedW, List.length_flatMap, List.length_map, List.map_const', List.sum_replicate,
        List.length_range, smul_eq_mul]
      omega

/-! ## The IV -/

theorem tag_eq : X86.Pilot.IsaFrom.tagB = Decode.tagW := by decide +kernel

theorem ivBytes_lanes (S : X86.Model.Keccak.KeccakState) :
    ivBytes S = digestBytes #v[X86.Model.Keccak.lane S 0, X86.Model.Keccak.lane S 1, X86.Model.Keccak.lane S 2,
      X86.Model.Keccak.lane S 3] := by
  have e : digestBytes #v[X86.Model.Keccak.lane S 0, X86.Model.Keccak.lane S 1, X86.Model.Keccak.lane S 2,
      X86.Model.Keccak.lane S 3] = [X86.Model.Keccak.lane S 0, X86.Model.Keccak.lane S 1,
      X86.Model.Keccak.lane S 2, X86.Model.Keccak.lane S 3].flatMap wordBytes := rfl
  rw [e]
  simp only [ivBytes, Digest.le8_word, List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- **The IV's bytes** are those of the bridge's `ivW`. -/
theorem ivBytes_eq (ws : List (BitVec 64)) :
    ivBytes (X86.Pilot.HasherModel.keccak256L (X86.Pilot.IsaFrom.tagB ++ ws.flatMap X86.Pilot.ByteVecKit.le8)) =
      digestBytes (ivW ws) := by
  have hw : ws.flatMap X86.Pilot.ByteVecKit.le8 = ws.flatMap fun w => wordBytes (UInt64.ofBitVec w) :=
    Wire.flatMap_congr fun w _ => Digest.le8_word (UInt64.ofBitVec w)
  rw [tag_eq, hw, ivBytes_lanes]
  rfl

/-! ## The deployed guest -/

/-- **`Program::from` of a kept program**: `16 n` words, the bridge's stacked words and IV over `gpI`, `n` ops. -/
theorem progOf_cvOf (c : Decode.CompiledW) (hok : ∀ op ∈ c.prog, OpWordsOk op) :
    progOf (cvOf c) = ⟨16 * c.prog.length, digestBytes (ivW (stackedW gpI c.prog)), stackedW gpI c.prog,
      c.prog.length⟩ := by
  have hl := GuestProgram.cvOf_ops_length c
  have hs : stackedM (cvOf c).ops = stackedW gpI c.prog := stackedM_eq hok
  unfold progOf
  rw [hl, hs, ivBytes_eq]

/-- **The deployed guest as `Program::from` gives it**: `16 * 2^19` words, `formal/`'s `bytecodeWords guestProgram`,
the IV's bytes `deployedSeed guestProgram`'s, `2^19` instructions. -/
theorem progOf_guest :
    progOf (cvOf Decode.guestW) = ⟨16 * 2 ^ 19, digestBytes (LeanVM.Node.deployedSeed guestProgram),
      (bytecodeWords guestProgram).map (·.toBitVec), 2 ^ 19⟩ := by
  have hok : ∀ op ∈ Decode.guestW.prog, OpWordsOk op := Decode.guestW_ok.ops
  have hn : Decode.guestW.prog.length = 2 ^ 19 := by
    have e2 : Decode.guestProg.length = 2 ^ 19 := by
      simp only [Decode.guestProg, List.length_map, List.length_range]
    exact (congrArg List.length Decode.guestW_prog).trans e2
  have hst : stackedW gpI Decode.guestW.prog = (bytecodeWords guestProgram).map (·.toBitVec) :=
    (congrArg (stackedW gpI) Decode.guestW_prog).trans (Decode.stackedW_guest gpI_ok Decode.guestOpsOk).symm
  have hiv : ivW (stackedW gpI Decode.guestW.prog) = LeanVM.Node.deployedSeed guestProgram :=
    (congrArg (fun p => ivW (stackedW gpI p)) Decode.guestW_prog).trans (Decode.ivW_guest gpI_ok Decode.guestOpsOk)
  rw [progOf_cvOf _ hok, hiv, hst, hn]

end X86Bridge.GuestTable

end
