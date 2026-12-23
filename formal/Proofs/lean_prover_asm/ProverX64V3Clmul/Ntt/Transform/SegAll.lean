module

public import ProverX64V3Clmul.Ntt.Transform.SegTp
public import ProverX64V3Clmul.Ntt.Transform.SegDp
public import ProverX64V3Clmul.Ntt.Transform.SegHo
public import ProverX64V3Clmul.Ntt.Transform.SegGa
public import ProverX64V3Clmul.Ntt.Transform.KitGa

/-!
# `transform`'s segments

`segments_of`: `Segments` from the four dispatches the kit runs (`tp_seg`, `ga_seg` on the walks
`gaD`, `gaI`, `dp_seg`, `ho_seg`), each with its site's output bytes, facts and preconditions, the
gathered pass's batch at its head (`GaTag`), and `with_message`'s call (`c926` to `c1158`) from its
fact being `False` (`seg_withMessage`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)

@[expose] public section

variable [Host]

/-- **`transform`'s segments**, for the facts at the dispatches' heads that give the kit's and the
facts at their ends that follow from the kit's, the heap part kept across them. -/
theorem segments_of {k : Nat} {rt : Runtime} {X : DispPool}
    {HdT HdG HdD HdH : DispCtx → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {heap : Nat → (Nat → BitVec 64) → BitVec 64 → Prop}
    {fact : Nat → (Nat → BitVec 64) → MachineData → Prop} {Q : MachineState → Prop}
    (hQ : ∀ st, AtStop st → Q st)
    {BfT BfG BfD BfH : BitVec 64 → Prop}
    {ValT ValG ValD ValH : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreDT PreIT PreDG PreIG PreDD PreID PreDH : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hinT : ∀ g d, fact 291 g d → KitIn tpK k Out BfT ValT PreDT PreIT g (g 8) rt X HdT d)
    (houtT : ∀ g d, (∃ d0, fact 291 g d0) → KitDone tpK k Out BfT ValT PreDT g (g 8) rt X HdT d →
      fact 427 g d)
    (hheapT : ∀ g a, heap 291 g a → heap 427 g a)
    (hinG : ∀ g d, fact 602 g d → KitIn gaK k Out BfG ValG PreDG PreIG g (g 8) rt X HdG d)
    (htagG : ∀ g d, fact 602 g d → GaTag g)
    (houtG : ∀ g d, (∃ d0, fact 602 g d0) → KitDone gaK k Out BfG ValG PreDG g (g 8) rt X HdG d →
      fact 457 g d)
    (hheapG : ∀ g a, heap 602 g a → heap 457 g a)
    (hinD : ∀ g d, fact 1022 g d → KitIn dpK k Out BfD ValD PreDD PreID g (g 8) rt X HdD d)
    (houtD : ∀ g d, (∃ d0, fact 1022 g d0) → KitDone dpK k Out BfD ValD PreDD g (g 8) rt X HdD d →
      fact 1158 g d)
    (hheapD : ∀ g a, heap 1022 g a → heap 1158 g a)
    (hinH : ∀ g d, fact 1231 g d → KitInP hoK k Out BfH ValH PreDH g (g 8) rt X HdH d)
    (houtH : ∀ g d, (∃ d0, fact 1231 g d0) → KitDone hoK k Out BfH ValH PreDH g (g 8) rt X HdH d →
      fact 1417 g d)
    (hheapH : ∀ g a, heap 1231 g a → heap 1417 g a) (hinl : HoInlSpec k rt X Out BfH ValH PreDH)
    (h926 : ∀ g d, ¬ fact 926 g d) :
    Segments k m0 Out heap fact Q :=
  ⟨tp_seg hp hinT houtT hheapT hQ, ga_seg gaD gaI hp hinG htagG houtG hheapG hQ, seg_withMessage h926, dp_seg hp hinD houtD hheapD hQ,
    ho_seg hp hinH houtH hheapH hQ hinl⟩

end

end ProverX64V3Clmul.Ntt.Transform
