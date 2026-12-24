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
    {HdT HdD HdH : DispCtx → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    {HdG : (Nat → BitVec 64) → DispCtx → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {heap : Nat → (Nat → BitVec 64) → BitVec 64 → Prop}
    {fact : Nat → (Nat → BitVec 64) → MachineData → Prop} {Q : MachineState → Prop}
    (hQ : ∀ st, AtStop st → Q st)
    {BfT BfD : BitVec 64 → Prop} {BfH : MachineData → BitVec 64 → Prop}
    {BfG : (Nat → BitVec 64) → BitVec 64 → Prop}
    {ValT ValD ValH : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {ValG : (Nat → BitVec 64) → RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreDT PreIT PreDD PreID PreDH : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    {PreDG PreIG : (Nat → BitVec 64) → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hinT : ∀ g st, At2 k m0 fsz Out (heap 291) c291 (fact 291) g st →
      KitIn tpK k Out BfT ValT PreDT PreIT g (g 8) rt X HdT st.data)
    (houtT : ∀ g st d, At2 k m0 fsz Out (heap 291) c291 (fact 291) g st →
      KitDone tpK k Out BfT ValT PreDT g (g 8) rt X (fun kc σ l d1 ↦ HdT kc σ l d1 ∧ d1 = st.data) d →
      fact 427 g d)
    (hheapT : ∀ g a, heap 291 g a → heap 427 g a)
    (hinG : ∀ g st, At2 k m0 fsz Out (heap 602) c602 (fact 602) g st →
      KitIn gaK k Out (BfG g) (ValG g) (PreDG g) (PreIG g) g (g 8) rt X (HdG g) st.data)
    (htagG : ∀ g d, fact 602 g d → GaTag g)
    (houtG : ∀ g st d, At2 k m0 fsz Out (heap 602) c602 (fact 602) g st →
      KitDone gaK k Out (BfG g) (ValG g) (PreDG g) g (g 8) rt X (fun kc σ l d1 ↦ HdG g kc σ l d1 ∧ d1 = st.data) d →
      fact 457 g d)
    (hheapG : ∀ g a, heap 602 g a → heap 457 g a)
    (hinD : ∀ g st, At2 k m0 fsz Out (heap 1022) c1022 (fact 1022) g st →
      KitIn dpK k Out BfD ValD PreDD PreID g (g 8) rt X HdD st.data)
    (houtD : ∀ g st d, At2 k m0 fsz Out (heap 1022) c1022 (fact 1022) g st →
      KitDone dpK k Out BfD ValD PreDD g (g 8) rt X (fun kc σ l d1 ↦ HdD kc σ l d1 ∧ d1 = st.data) d →
      fact 1158 g d)
    (hheapD : ∀ g a, heap 1022 g a → heap 1158 g a)
    (hinH : ∀ g st, At2 k m0 fsz Out (heap 1231) c1231 (fact 1231) g st →
      KitInP hoK k Out (BfH st.data) ValH PreDH g (g 8) rt X HdH st.data)
    (houtH : ∀ g st d, At2 k m0 fsz Out (heap 1231) c1231 (fact 1231) g st →
      KitDone hoK k Out (BfH st.data) ValH PreDH g (g 8) rt X (fun kc σ l d1 ↦ HdH kc σ l d1 ∧ d1 = st.data) d →
      fact 1417 g d)
    (hheapH : ∀ g a, heap 1231 g a → heap 1417 g a)
    (hjobH : ∀ g st c σc lines n Sd Sw, At2 k m0 fsz Out (heap 1231) c1231 (fact 1231) g st →
      KitAt hoK k Out (BfH st.data) ValH PreDH g (g 8) rt X c σc lines n Sd Sw st.data → HdH c σc lines st.data →
      ∃ a, HandOver.HoJobAt a c σc lines n (BfH st.data) st.data ∧
        ∀ σ' lines' m m', HandOver.hoVal a n (fun q ↦ InRange c.base 16 q ∨ InRange c.lo (c.S - 8) q) σc lines σ' lines'
          m m' → ValH σc lines σ' lines' m m')
    (h926 : ∀ g d, ¬ fact 926 g d) :
    Segments k m0 Out heap fact Q :=
  ⟨tp_seg hp hinT houtT hheapT hQ, ga_seg gaD gaI hp hinG htagG houtG hheapG hQ, seg_withMessage h926, dp_seg hp hinD houtD hheapD hQ,
    ho_seg hp hinH houtH hheapH hQ hjobH⟩

end

end ProverX64V3Clmul.Ntt.Transform
