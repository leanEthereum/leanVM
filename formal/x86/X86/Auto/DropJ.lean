module

public import X86.Auto.Outer

/-!
# A heap range given back to the outer bytes, with its `J1` fact

`At2H.heapToOut` moves `A`'s last heap range to the outer ranges as one-byte ranges; at a cut whose outer ranges are
`allocO … ++ J` with `J1 m0 J`, `At2H.heapDropJ` does it and keeps that form: the block's bytes are not data memory
at the entry (a block the function allocated).
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {fsz c : Nat} {J : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **`A`'s last heap range `e` (at `(x, l)`) dropped**, its bytes joining `J`. -/
theorem At2H.heapDropJ (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hJ : J1 m0 J) (hr : A.hregs = [])
    {T : List (Sym × Sym)} {e : Sym × Sym} (hh : A.heap = T ++ [e]) {x : BitVec 64} {l : Nat}
    (he : (e.1.eval (A.envAt k g st.data), (e.2.eval (A.envAt k g st.data)).toNat) = (x, l))
    (hpos : A.rs.all (fun q => decide (0 < q.2)) = true)
    (hnew : ∀ i < l, m0.dmem.get? (x + BitVec.ofNat 64 i) = none) :
    J1 m0 (J ++ bytesJ x l) ∧ At2H k m0 fsz (allocO m0 fsz c ++ (J ++ bytesJ x l)) { A with heap := T, hregs := [] } P
      g st := by
  have hD := At2H.heapToOut hA hr hh he hpos
  rw [List.append_assoc] at hD
  exact ⟨hJ.append (J1.bytes hnew), hD⟩

end

end

end X86.Auto
