module

public import ProverX64V3Clmul.KeccakGkr.Prove.Point
public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Eq

/-!
# `Witness::prove`'s copies (x86-64)

`memcpy` and the elements it copies.

- `f192At_byte`, `sliceE_byte`: an element's bytes, a slice's bytes, are data memory in `R`;
- `eAt_of_f192At`: the statement's `F192At` is the runtime's `EAt`;
- `memcpy_post`: `memcpy`'s postcondition with its scratch stack: memory changed only in the
  destination and the stack, a destination byte off the stack the source's;
- `natAt_copy`, `f192At_copy`, `elemsE_copy`: a value read where its bytes were copied;
- `elemsAt_append`, `elemsAt_drop`: elements in turn, and a suffix.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile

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

/-- **A word as a layout's number**: a `WordAt` below `256^n` is `NatAt`'s little-endian bytes. -/
theorem natAt_of_wordAt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hv : v < 256 ^ n) : ProverAsm.Statement.NatAt (fun _ ↦ True) d a n v := by
  refine ⟨hv, fun i hi ↦ ?_, fun _ _ ↦ trivial⟩
  have hi' : i < n := by simpa [ProverAsm.Statement.leBytes] using hi
  rw [h.byte hi']
  simp only [ProverAsm.Statement.leBytes, List.getElem_map, List.getElem_range, Option.some.injEq]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', Nat.mod_mod]

/-- **The runtime's `EAt` is the statement's `F192At`.** -/
theorem f192At_of_eAt {d : DataMem} {a : BitVec 64} {x : LeanVM.Parameters.E} (h : EAt d a x) :
    ProverAsm.Statement.F192At (fun _ ↦ True) d a x :=
  ⟨natAt_of_wordAt h.1 (UInt64.toNat_lt _), natAt_of_wordAt h.2.1 (UInt64.toNat_lt _),
    natAt_of_wordAt h.2.2 (UInt64.toNat_lt _)⟩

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


/-- **Bytes copied**: a number read at `b` in `d'` whose bytes are those at `a` in `d`. -/
theorem natAt_copy {R : BitVec 64 → Prop} {d d' : DataMem} {a b : BitVec 64} {n v : Nat}
    (h : ProverAsm.Statement.NatAt R d a n v)
    (hag : ∀ i < n, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    ProverAsm.Statement.NatAt (fun _ ↦ True) d' b n v :=
  ⟨h.1, fun i hi ↦ (hag i (by simpa [ProverAsm.Statement.leBytes] using hi)).trans (h.2.1 i hi),
    fun _ _ ↦ trivial⟩

/-- **An element copied.** -/
theorem f192At_copy {R : BitVec 64 → Prop} {d d' : DataMem} {a b : BitVec 64}
    {x : LeanVM.Parameters.E} (h : ProverAsm.Statement.F192At R d a x)
    (hag : ∀ i < 24, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    ProverAsm.Statement.F192At (fun _ ↦ True) d' b x :=
  ⟨natAt_copy h.1 fun i hi ↦ hag i (by omega),
    natAt_copy h.2.1 fun i hi ↦ by
      rw [ProverAsm.Statement.at', ProverAsm.Statement.at', add_add_ofNat, add_add_ofNat]
      exact hag _ (by omega),
    natAt_copy h.2.2 fun i hi ↦ by
      rw [ProverAsm.Statement.at', ProverAsm.Statement.at', add_add_ofNat, add_add_ofNat]
      exact hag _ (by omega)⟩

/-- **Elements copied**: `xs` at `dst` in `d'`, whose bytes are those of `xs` at `src` in `d`. -/
theorem elemsE_copy {R : BitVec 64 → Prop} {d d' : DataMem} {src dst : Nat}
    {xs : List LeanVM.Parameters.E}
    (h : ProverAsm.Statement.ElemsAt 24 (ProverAsm.Statement.F192At R) d src xs)
    (hdst : dst + 24 * xs.length ≤ 2 ^ 64)
    (hag : ∀ i < 24 * xs.length, d'.get? (BitVec.ofNat 64 dst + BitVec.ofNat 64 i) =
      d.get? (BitVec.ofNat 64 src + BitVec.ofNat 64 i)) :
    ProverAsm.Statement.ElemsAt 24 (ProverAsm.Statement.F192At fun _ ↦ True) d' dst xs :=
  ⟨hdst, fun i hi ↦ f192At_copy (h.2 i hi) fun j hj ↦ by
    rw [BitVec.ofNat_add, BitVec.ofNat_add, add_add_ofNat, add_add_ofNat]
    exact hag _ (by omega)⟩

/-- **Elements in turn**: `xs`, then `ys` right after. -/
theorem elemsAt_append {α : Type} {size : Nat} {elem : DataMem → BitVec 64 → α → Prop}
    {d : DataMem} {ptr : Nat} {xs ys : List α}
    (hx : ProverAsm.Statement.ElemsAt size elem d ptr xs)
    (hy : ProverAsm.Statement.ElemsAt size elem d (ptr + size * xs.length) ys) :
    ProverAsm.Statement.ElemsAt size elem d ptr (xs ++ ys) := by
  refine ⟨by rw [List.length_append, Nat.mul_add, ← Nat.add_assoc]; exact hy.1, fun i hi ↦ ?_⟩
  rw [List.length_append] at hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact hx.2 i h
  · rw [List.getElem_append_right (by omega)]
    have := hy.2 (i - xs.length) (by omega)
    rwa [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)] at this

/-- **A suffix**: the elements past the `k` first. -/
theorem elemsAt_drop {α : Type} {size : Nat} {elem : DataMem → BitVec 64 → α → Prop}
    {d : DataMem} {ptr : Nat} {xs : List α}
    (h : ProverAsm.Statement.ElemsAt size elem d ptr xs) {k : Nat} (hk : k ≤ xs.length) :
    ProverAsm.Statement.ElemsAt size elem d (ptr + size * k) (xs.drop k) := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [List.length_drop, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' hk]
    exact h.1
  · rw [List.length_drop] at hi
    rw [List.getElem_drop]
    have := h.2 (k + i) (by omega)
    rwa [Nat.mul_add, ← Nat.add_assoc] at this

end


end ProverX64V3Clmul.KeccakGkr.Prove
