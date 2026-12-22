module

public import ProverX64V3Clmul.KeccakGkr.Prove.Point
public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Eq

/-!
# `Witness::prove`'s copies (x86-64)

`memcpy` and the elements it copies.

- `f192At_byte`, `sliceE_byte`: an element's bytes, a slice's bytes, are data memory in `R`;
- `eAt_of_f192At`: the statement's `F192At` is the runtime's `EAt`;
- `memcpy_post`: `memcpy`'s postcondition with its scratch stack: memory changed only in the
  destination and the stack, a destination byte off the stack the source's.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)

public section

theorem natAt_byte {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {n v : Nat}
    (h : ProverAsm.Statement.NatAt R d a n v) {i : Nat} (hi : i < n) :
    (d.get? (a + BitVec.ofNat 64 i)).isSome ∧ R (a + BitVec.ofNat 64 i) := by
  have hl : i < (ProverAsm.Statement.leBytes n v).length := by
    simpa [ProverAsm.Statement.leBytes] using hi
  exact ⟨by rw [h.2.1 i hl]; rfl, h.2.2 i hl⟩

/-- **An element's bytes** are data memory in `R`. -/
theorem f192At_byte {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {x : LeanVM.Parameters.E}
    (h : ProverAsm.Statement.F192At R d a x) {r : Nat} (hr : r < 24) :
    (d.get? (a + BitVec.ofNat 64 r)).isSome ∧ R (a + BitVec.ofNat 64 r) := by
  obtain ⟨h0, h1, h2⟩ := h
  by_cases r8 : r < 8
  · exact natAt_byte h0 r8
  by_cases r16 : r < 16
  · have := natAt_byte h1 (i := r - 8) (by omega)
    rwa [ProverAsm.Statement.at', add_add_ofNat, show 8 + (r - 8) = r by omega] at this
  · have := natAt_byte h2 (i := r - 16) (by omega)
    rwa [ProverAsm.Statement.at', add_add_ofNat, show 16 + (r - 16) = r by omega] at this

/-- **A slice's bytes** are data memory in `R`. -/
theorem sliceE_byte {R : BitVec 64 → Prop} {d : DataMem} {ptr : Nat} {xs : List LeanVM.Parameters.E}
    (h : ProverAsm.Statement.SliceAt 24 8 (ProverAsm.Statement.F192At R) d ptr xs) {i : Nat}
    (hi : i < 24 * xs.length) :
    (d.get? (BitVec.ofNat 64 ptr + BitVec.ofNat 64 i)).isSome ∧
      R (BitVec.ofNat 64 ptr + BitVec.ofNat 64 i) := by
  have hq : i / 24 < xs.length := by omega
  have := f192At_byte (h.2.2.2 (i / 24) hq) (r := i % 24) (Nat.mod_lt _ (by decide))
  rwa [BitVec.ofNat_add, add_add_ofNat, show 24 * (i / 24) + i % 24 = i by omega] at this

theorem eAt_of_f192At {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {x : LeanVM.Parameters.E}
    (h : ProverAsm.Statement.F192At R d a x) : EAt d a x :=
  ⟨wordAt_of_natAt h.1, wordAt_of_natAt h.2.1, wordAt_of_natAt h.2.2⟩

/-- **`memcpy`'s effect**, with its scratch stack: memory changed only in the destination and the
stack, a destination byte off the stack holding the source's, the callee-saved registers kept. -/
theorem memcpy_post {S : Nat} {m m' : MachineData} (h : UpToScratch S MemcpyPost m m') :
    SameOutside m.dmem m'.dmem (fun p ↦ InRange (reg m .rdi) (reg m .rdx).toNat p ∨ scratch m S p) ∧
      (∀ i < (reg m .rdx).toNat, ¬scratch m S (reg m .rdi + BitVec.ofNat 64 i) →
        (m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i)).isSome →
        m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i)) ∧
      (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ Kept m.dmem m'.dmem := by
  obtain ⟨⟨dd, ⟨-, hb, hs, hsv⟩, hs2⟩, hk⟩ := h
  refine ⟨fun p hp ↦ (hs2 p fun h ↦ hp (.inr h)).trans (hs p fun h ↦ hp (.inl h)),
    fun i hi hns hsm ↦ ?_, hsv.1, hk⟩
  rw [hs2 _ hns, hb i (by simp [NativeRustcX64.bytesOf]; exact hi)]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  cases hx : m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i) with
  | none => rw [hx] at hsm; cases hsm
  | some v => rfl

end

end ProverX64V3Clmul.KeccakGkr.Prove
