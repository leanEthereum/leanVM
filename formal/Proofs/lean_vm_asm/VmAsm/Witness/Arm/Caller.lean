module

public import Bridge.VmAsm.Statement.Arm
public import SphincsAsm.Witness.Mem
import NativeRustcVm.WordView
public meta import Bridge.NativeVm.Entry.Data

/-! A concrete caller that passes the entry checks, independently of the verdict on its proof. -/

namespace VmAsm.Witness.Arm.Caller

open NativeVm.Entry NativeVm.Model NativeVm.Transcript
open NativeRustcVm (wordBytes wordView wordView_of_wordsAt length_wordsBytes)
open SphincsAsm.Witness (HoldsAt)

@[expose] public section

abbrev ctx : UInt64 := 0x10000000
abbrev areas : Areas := ⟨0x10001000, 0x10002000, 0x10003000, 100196⟩
abbrev proofBytes : List UInt8 := [0]
abbrev bytecode : List UInt64 := [0]
abbrev pubWords : Vector UInt64 4 := Vector.replicate 4 0
abbrev program : List UInt64 := prepare bytecode
abbrev work : List UInt64 := List.replicate areas.workCount.toNat 0
abbrev context : List UInt64 :=
  [areas.proof, proofBytes.length.toUInt64, areas.program, program.length.toUInt64,
    0, 0, 0, 0, areas.work, areas.workCount]

end

public theorem programLength : program.length = 6 := by
  have hiv : (fiatShamirIv bytecode.toArray).toList.length = 4 := by simp
  have hblock : chunksOf (2 ^ blockLog) bytecode = [bytecode] := by
    have hn : (2 : Nat) ^ blockLog ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by native_decide))
    have hb : bytecode.length ≤ (2 : Nat) ^ blockLog := Nat.pow_pos (by native_decide)
    rw [chunksOf]
    simp only [show bytecode ≠ [] from List.cons_ne_nil _ _, hn, or_self, dite_false,
      List.take_of_length_le hb, List.drop_eq_nil_of_le hb]
    rw [chunksOf]
    simp
  have hblockLen : (blockWords bytecode).length = 1 := by
    simp [blockWords, blockMembers]
  unfold program prepare
  rw [hblock, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    List.length_cons, hiv, hblockLen]

public theorem entryChecks : CountsOk areas proofBytes.length program.length ∧
    AreasOk areas proofBytes.length := by
  rw [programLength]
  refine ⟨by unfold CountsOk; native_decide,
    ⟨by native_decide, by native_decide, by native_decide, by native_decide, fun _ => by decide⟩⟩

public theorem entry {d : Mem 64}
    (hc : HoldsAt d ctx.toBitVec (context.flatMap wordBytes))
    (hb : HoldsAt d areas.proof.toBitVec proofBytes)
    (hp : HoldsAt d areas.program.toBitVec (program.flatMap wordBytes))
    (hw : HoldsAt d areas.work.toBitVec (work.flatMap wordBytes)) :
    EntryPre d ctx areas proofBytes program pubWords := by
  have hctx {i : Nat} (hi : i < ctxWords) : wordView d (wd ctx i) = some context[i] :=
    wordView_of_wordsAt hc hi
  have hprogFit : Fits areas.program program.length := by rw [programLength]; unfold Fits; native_decide
  have hprogDisj : Disj ctx ctxWords areas.program program.length := by
    rw [programLength]; unfold Disj; native_decide
  have hprogWork : Disj areas.program program.length areas.work areas.workCount.toNat := by
    rw [programLength]; unfold Disj; native_decide
  refine {
    ctxSome := fun k hk => by rw [hctx hk]; rfl
    proofPtr := hctx (by decide : 0 < ctxWords)
    proofLen := hctx (by decide : 1 < ctxWords)
    programPtr := hctx (by decide : 2 < ctxWords)
    programLen := hctx (by decide : 3 < ctxWords)
    pubWords := ?_
    workPtr := hctx (by decide : 8 < ctxWords)
    workCount := hctx (by decide : 9 < ctxWords)
    L64 := by native_decide
    n64 := by rw [programLength]; native_decide
    fitCtx := by unfold Fits; native_decide
    ctxAligned := by native_decide
    ctxNonzero := by native_decide
    proofBytes := hb
    programWords := fun _ hi => wordView_of_wordsAt hp hi
    workSome := ?_
    fitProof := by native_decide
    fitProgram := hprogFit
    fitWork := by unfold Fits; native_decide
    disjCtxProof := fun _ => by unfold NativeRustcVm.Apart; native_decide
    disjCtxProgram := fun _ => hprogDisj
    disjCtxWork := fun _ => by unfold Disj; native_decide
    disjProofWork := fun _ _ => by unfold NativeRustcVm.Apart; native_decide
    disjProgramWork := fun _ _ => hprogWork }
  · intro i hi
    have hi' : 4 + i < ctxWords := by change 4 + i < 10; omega
    rw [hctx hi']
    have heq : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases heq with heq | heq | heq | heq <;> subst i <;> rfl
  · intro k hk
    have hk' : k < work.length := by simpa only [work, List.length_replicate] using hk
    rw [wordView_of_wordsAt hw hk']; rfl

end VmAsm.Witness.Arm.Caller
