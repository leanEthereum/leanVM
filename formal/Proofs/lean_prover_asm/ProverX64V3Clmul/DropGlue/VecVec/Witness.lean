module

public import ProverX64V3Clmul.DropGlue.Contract
public import ProverX64V3Clmul.Shim.Drop.Run
public import ProverAsm.Runtime.LibcWitness.Together
public import ProverAsm.Runtime.LibcWitness.States
public import ProverAsm.Heavy

/-!
# `VecVecDropSpec`'s precondition holds of a nonempty `Vec<Vec<T>>`

`fieldsOk_empty` and `vecOk_empty` (`VecVec.Spec`) witness the layout's conditions on empty `Vec`s
only. `pre_nonempty` shows that every clause of `VecVecDropSpec`'s precondition (`VecOk` and
`GluePre`) holds together of a value whose drop frees two live blocks: a `Vec<Vec<T>>` at `objW`
(capacity `1`, length `1`) whose one inner `Vec` (in the outer buffer `outW`, capacity `1`, length
`1`) owns the buffer `inW`. The drop frees `inW`, then `outW`, the blocks `blW`, and reads the inner
`Vec`'s header in `outW`.

The machine is the runtime witness's (`LibcWitness`: its host's labels, its memory `m0.dmem` with
the GOT), with the value and the two blocks written at `0x50000000` and 64 bytes of stack below
RSP. The runtime is one whose invariant always holds (`rtW`) and which owns nothing (`σW`):
`GluePre` takes the runtime as a parameter, and the clauses checked here are the drop's own.
-/

namespace ProverX64V3Clmul.DropGlue.VecVec.Witness

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Model.End
open ProverX64V3Clmul.Shim.Drop (Within)

@[expose] public section

/-- The value. -/
abbrev objW : BitVec 64 := 0x50000000#64

/-- The outer buffer, one inner `Vec`. -/
abbrev outW : BitVec 64 := 0x50000020#64

/-- The inner buffer, one 8-byte element. -/
abbrev inW : BitVec 64 := 0x50000040#64

/-- The 64 bytes of stack below RSP (`0x40000000`) and the return address. -/
abbrev stkW : BitVec 64 := 0x3fffffc0#64

/-- The words from `objW`: the value `(cap 1, ptr outW, len 1)` and a pad word, the outer buffer's
inner `Vec` `(cap 1, ptr inW, len 1)` and a pad word, the inner buffer's element. -/
def words : List Nat := [1, 0x50000020, 1, 0, 1, 0x50000040, 1, 0, 0]

/-- The bytes from `objW`, little-endian. -/
def objByte (i : Nat) : UInt8 := UInt8.ofNat (words.getD (i / 8) 0 / 256 ^ (i % 8))

/-- The memory: the runtime witness's, with the stack and the value and its blocks. -/
def dW : DataMem := writeBytes (writeBytes m0.dmem stkW (fun _ ↦ 0) 72) objW objByte 72

/-- The blocks the drop frees, in order. -/
def blW : List (BitVec 64 × Nat) := [(inW, 8), (outW, 24)]

/-- A runtime whose invariant holds of each state that names no thread. -/
def rtW : Runtime := ⟨0, 0, fun _ ↦ True, fun σ _ ↦ ∀ i, σ.tls i = 0, fun _ _ _ h _ ↦ h,
  fun _ _ h i _ hn ↦ absurd (h i) hn, fun _ _ _ h _ i hn _ ↦ absurd (h i) hn⟩

/-- The runtime owns nothing; the two blocks are live. -/
def σW : RtState := ⟨fun _ ↦ False, blW, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- RSP `0x40000000`, the value at RDI. -/
def mW : MachineData where
  regs := { rsp := 0x40000000, rdi := 0x50000000 }
  dmem := dW

end

public section

theorem rsp_mW : rspOf mW = 0x40000000#64 := rfl

theorem dW_get (p : BitVec 64) : dW.get? p =
    if (p - objW).toNat < 72 then some (objByte (p - objW).toNat)
    else if (p - stkW).toNat < 72 then some 0 else m0.dmem.get? p := by
  unfold dW
  rw [get?_writeBytes _ _ _ _ _ (by decide), get?_writeBytes _ _ _ _ _ (by decide)]

theorem dW_obj {p : BitVec 64} (h : (p - objW).toNat < 72) : dW.get? p = some (objByte (p - objW).toNat) := by
  rw [dW_get, ite_eq_left h]

theorem dW_stk {p : BitVec 64} (h1 : ¬ (p - objW).toNat < 72) (h2 : (p - stkW).toNat < 72) :
    dW.get? p = some 0 := by
  rw [dW_get, ite_eq_right h1, ite_eq_left h2]

theorem dW_m0 {p : BitVec 64} (h1 : ¬ (p - objW).toNat < 72) (h2 : ¬ (p - stkW).toNat < 72) :
    dW.get? p = m0.dmem.get? p := by
  rw [dW_get, ite_eq_right h1, ite_eq_right h2]

/-- The bytes from `objW` are data memory. -/
theorem mapped_obj {p : BitVec 64} {n : Nat} (h : (p - objW).toNat + n ≤ 72) : Mapped dW p n :=
  fun i hi ↦ by
    rw [dW_obj (by bv_omega)]
    rfl

theorem words_lt : ∀ k < 9, words.getD k 0 < 256 ^ 8 := by decide

/-- Word `k` from `objW`. -/
theorem wordAt_obj {k : Nat} (hk : k < 9) : WordAt dW (objW + BitVec.ofNat 64 (8 * k)) 8 (words.getD k 0) := by
  refine wordAt_of_digits (words_lt k hk) fun i hi ↦ ?_
  have e : (objW + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 i - objW).toNat = 8 * k + i := by bv_omega
  rw [dW_obj (by rw [e]; omega), e, objByte, show (8 * k + i) / 8 = k by omega,
    show (8 * k + i) % 8 = i by omega]

theorem field_obj {k : Nat} (hk : k < 9) : fieldOf dW objW k = words.getD k 0 := (wordAt_obj hk).2

theorem field_out {k : Nat} (hk : k < 5) : fieldOf dW outW k = words.getD (4 + k) 0 := by
  unfold fieldOf
  rw [show outW + BitVec.ofNat 64 (8 * k) = objW + BitVec.ofNat 64 (8 * (4 + k)) by bv_omega]
  exact (wordAt_obj (by omega)).2

theorem ptr_obj : ptrOf dW objW 1 = outW := by
  unfold ptrOf
  rw [field_obj (by decide)]
  rfl

/-- **The drop frees the inner buffer, then the outer.** -/
theorem free_eq : vecVecFree dW objW = [inW, outW] := by
  have hin : vecFree dW outW = [inW] := by
    unfold vecFree ptrOf
    rw [field_out (k := 0) (by decide), field_out (k := 1) (by decide)]
    rfl
  have hout : vecFree dW objW = [outW] := by
    unfold vecFree
    rw [field_obj (k := 0) (by decide), ptr_obj]
    rfl
  have h1 : arrayFree 24 outW 1 (vecFree dW) = vecFree dW outW := by
    simp [arrayFree]
  unfold vecVecFree
  rw [ptr_obj, field_obj (k := 2) (by decide), show words.getD 2 0 = 1 from rfl, h1, hin, hout]
  rfl

/-- **The drop reads the inner `Vec`'s header in the outer buffer.** -/
theorem reads_eq : vecVecReads dW objW = [(outW, 24)] := by
  unfold vecVecReads
  rw [ptr_obj, field_obj (k := 2) (by decide)]
  rfl

/-- The GOT slots' addresses, from the runtime witness's host. -/
theorem got_toNat {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    (gotAddr l + BitVec.ofNat 64 i).toNat = 0xA000 + 8 * runtimeSyms.idxOf l + i ∧
      runtimeSyms.idxOf l < 13 := by
  have := (runtimeSyms_idx l hl).1
  refine ⟨?_, this⟩
  rw [host_got l hl, toNat_rsv (by simp; omega), toNat_rsv (by simp; omega)]
  simp only [gotW, BitVec.toNat_ofNat]

/-- The GOT slots hold the runtime's functions in `dW`, apart from the blocks. -/
theorem gotSlotsW : GotSlots σW dW := by
  obtain ⟨⟨hw, -, hpw⟩, -⟩ :=
    gotSlotsOf rsvByte heapByte (σ := ⟨fun _ ↦ False, [], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩) (fun _ h ↦ h.elim) (fun _ h ↦ nomatch h)
  refine ⟨fun l hl ↦ ⟨(hw l hl).1.of_agree fun i hi ↦ ?_, (hw l hl).2.1, fun _ _ h ↦ h⟩,
    fun b hb l hl i hi h ↦ ?_, hpw⟩
  · obtain ⟨e, hlt⟩ := got_toNat hl hi
    generalize gotAddr l + BitVec.ofNat 64 i = p at e ⊢
    exact dW_m0 (by bv_omega) (by bv_omega)
  · obtain ⟨e, hlt⟩ := got_toNat hl hi
    unfold InRange at h
    generalize gotAddr l + BitVec.ofNat 64 i = p at e h
    simp only [σW, blW, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> dsimp only at h <;> bv_omega

/-- **`VecVecDropSpec`'s precondition holds of a `Vec<Vec<T>>` whose one inner `Vec` owns a live
block**: the value within its capacity, the inner `Vec` too, with a nonzero capacity, the drop
freeing the inner buffer and then the outer, both live, mapped and apart. -/
theorem pre_nonempty :
    VecOk mW.dmem (reg mW .rdi) ∧ VecOk mW.dmem outW ∧ fieldOf mW.dmem outW 0 ≠ 0 ∧
      vecVecFree mW.dmem (reg mW .rdi) = [inW, outW] ∧
      GluePre rtW 64 σW [(reg mW .rdi, 24)] (vecVecFree mW.dmem (reg mW .rdi))
        (vecVecReads mW.dmem (reg mW .rdi)) blW mW := by
  rw [show reg mW .rdi = objW from rfl, show mW.dmem = dW from rfl]
  have hsr : ∀ p : BitVec 64, scratchRet mW 64 p → (p - stkW).toNat < 72 := fun p hs ↦ by
    change (p - (rspOf mW - BitVec.ofNat 64 64)).toNat < 64 + 8 at hs
    rw [rsp_mW] at hs
    exact hs
  have hstk : StackOk mW 64 := by
    refine ⟨by rw [rsp_mW]; decide, by rw [rsp_mW]; decide, fun i hi ↦ ?_⟩
    show (dW.get? _).isSome
    rw [rsp_mW, dW_stk (by bv_omega) (by bv_omega)]
    rfl
  have hlive : LiveApart σW dW := by
    refine ⟨fun _ _ _ _ h ↦ h, ?_, fun b hb ↦ ?_⟩
    · show [(inW, 8), (outW, 24)].Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2
      refine List.Pairwise.cons (fun b hb ↦ ?_) (List.pairwise_singleton _ _)
      rw [List.mem_singleton] at hb
      subst hb
      unfold Apart
      decide
    · simp only [σW, blW, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ⟨mapped_obj (by decide), by unfold NoWrap; decide, by decide, by decide⟩
      · exact ⟨mapped_obj (by decide), by unfold NoWrap; decide, by decide, by decide⟩
  have hgotoff : GotOffStack mW 64 := fun l hl i hi hs ↦ by
    have hs' := hsr _ hs
    obtain ⟨e, hlt⟩ := got_toNat hl hi
    generalize gotAddr l + BitVec.ofNat 64 i = p at e hs'
    bv_omega
  refine ⟨?_, ?_, ?_, free_eq, ⟨hstk, fun _ ↦ rfl, hlive, fun _ _ h ↦ h, gotSlotsW, hgotoff⟩, rfl,
    fun q hq ↦ ?_, fun o ho l hl i hi h ↦ ?_, by rw [free_eq]; rfl, by decide,
    fun b hb ↦ ⟨hb, ?_⟩, fun b hb i hi ↦ ?_, ?_⟩
  · show fieldOf dW objW 2 ≤ fieldOf dW objW 0
    rw [field_obj (k := 2) (by decide), field_obj (k := 0) (by decide)]
    decide
  · show fieldOf dW outW 2 ≤ fieldOf dW outW 0
    rw [field_out (k := 2) (by decide), field_out (k := 0) (by decide)]
    decide
  · rw [field_out (k := 0) (by decide)]
    decide
  · -- The value: data memory, not wrapping, off the stack.
    rw [List.mem_singleton] at hq
    subst hq
    refine ⟨mapped_obj (by decide), by unfold NoWrap; decide, fun i hi ↦ ⟨fun h ↦ h, fun hs ↦ ?_⟩⟩
    have hs' := hsr _ hs
    dsimp only at hi
    bv_omega
  · -- The value is apart from the GOT.
    rw [List.mem_singleton] at ho
    subst ho
    obtain ⟨e, hlt⟩ := got_toNat hl hi
    unfold InRange at h
    generalize gotAddr l + BitVec.ofNat 64 i = p at e h
    dsimp only at h
    bv_omega
  · simp only [blW, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  · -- The blocks: apart from the value and off the stack.
    simp only [blW, List.mem_cons, List.not_mem_nil, or_false] at hb
    refine ⟨fun o ho h ↦ ?_, fun hs ↦ ?_⟩
    · rw [List.mem_singleton] at ho
      subst ho
      unfold InRange at h
      rcases hb with rfl | rfl <;> dsimp only at h hi <;> bv_omega
    · have hs' := hsr _ hs
      rcases hb with rfl | rfl <;> dsimp only at hs' hi <;> bv_omega
  · -- The read lies in the outer buffer.
    rw [reads_eq]
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    exact ⟨(outW, 24), List.mem_cons_of_mem _ (List.mem_singleton_self _), Nat.le_refl _, Nat.le_refl _⟩

end

#guard_axioms pre_nonempty

end ProverX64V3Clmul.DropGlue.VecVec.Witness
