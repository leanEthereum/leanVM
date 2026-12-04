import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA17a

/-!
# A17's states after `sumcheck`

`S1828` (after `sumcheck`'s `Ok`) and `S1846` (the equalities freed, checked), and the entries of A17's two exits
into the shared drop code: `E1944` (`sumcheck`'s `Err`) and `U1961` (unchecked).
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open LeanVM.Protocol.Verifier (FoldRound)

/-- The budget after `sumcheck`: C14's, the equalities, `sumcheck`'s peak. -/
abbrev scP (X : Ctx) (cfg : Model.WhirConfigRust) (ℓ : Nat) (al : List E) : Nat :=
  c14P X cfg ℓ al + allocP (GenF.Layouts.OptionE.byteSize * (X.logN - al.length)) + sumcheckP 3 (X.logN - al.length)

/-- **At label 1828** (`sumcheck`'s `Ok`): `K17` with the equalities (`bO`, at `0x2a8`, pointer in `x9`) and
`tail` (`bTl`, pointer in `0xc8`, length in `0x68`, capacity its length in `x22`) allocated, the transcript at
`t2`, the claim `c'` in the result slot's `0x2d8`, `0x2e0`; the inverses' size in `x18`; the rest `afterSumcheck`. -/
def S1828 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (al : List E)
    (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (tail : List E) (c' : E) (t2 : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ g lv bO bTl, K17 X cfg sc ℓ s al rs sub F (!t2.checked) (bO ++ bTl) (scP X cfg ℓ al) g lv r M ∧
    OptEVecAtH M (X.at_ 0x2a8) (List.replicate (X.logN - al.length) none) bO ∧ Tr X M t2 ∧
    r .x22 = BitVec.ofNat 64 tail.length ∧
    BodyAtH GenF.Layouts.E.byteSize EEl M tail.length (M.getMem (X.at_ 0xc8)) tail bTl ∧
    M.getMem (X.at_ 0x68) = BitVec.ofNat 64 tail.length ∧ tail.length = X.logN - al.length ∧
    ESl X M 0x2d8 0x2e0 c' ∧ r .x9 = M.getMem (X.at_ 0x2b0) ∧ r .x18 = M.getMem (X.at_ 0x40) ∧
    r .x19 = (if t2.checked then 1#64 else 0#64) ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧
    r .x25 = X.regs .x10 ∧
    X.run = (afterSumcheck cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded tail c').run t2 ∧
    (vsoFail X.t X.d X.cs X.regs ↔ afterSumcheckFail cfg (basisRust X.cs sc) s.glued al tail t2)

/-- **At label 1846** (the equalities freed, checked): `K17` with `tail` allocated, the claim `c'` in `x21` and
`0x1d8`, `1` in `x19`; the rest `afterSumcheck`. -/
def S1846 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (al : List E)
    (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (tail : List E) (c' : E) (t2 : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ g lv bTl, K17 X cfg sc ℓ s al rs sub F false bTl (scP X cfg ℓ al) g lv r M ∧ Tr X M t2 ∧
    t2.checked = true ∧ r .x22 = BitVec.ofNat 64 tail.length ∧
    BodyAtH GenF.Layouts.E.byteSize EEl M tail.length (M.getMem (X.at_ 0xc8)) tail bTl ∧
    M.getMem (X.at_ 0x68) = BitVec.ofNat 64 tail.length ∧ tail.length = X.logN - al.length ∧
    r .x21 = (Model.limbs c').1 ∧ M.getMem (X.at_ 0x1d8) = (Model.limbs c').2 ∧ r .x19 = 1#64 ∧
    r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x25 = X.regs .x10 ∧
    X.run = (afterSumcheck cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded tail c').run t2 ∧
    (vsoFail X.t X.d X.cs X.regs ↔ afterSumcheckFail cfg (basisRust X.cs sc) s.glued al tail t2)

/-- **1944, `sumcheck`'s `Err`** (from 1827): `K17` with the equalities allocated (`bO`, at `0x2a8`, pointer in
`x9`), the checked flag in `x19`, the inverses' size in `x18`, `ALLOC` in `x23`, the `Err` word in `0xc8`. -/
def E1944 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t' : Model.TState, ∃ cfg sc ℓ s al rs sub F δ g lv bO,
    K17 X cfg sc ℓ s al rs sub F (!t'.checked) bO δ g lv r M ∧
    OptEVecAtH M (X.at_ 0x2a8) (List.replicate (X.logN - al.length) none) bO ∧
    r .x9 = M.getMem (X.at_ 0x2b0) ∧ r .x18 = M.getMem (X.at_ 0x40) ∧
    r .x19 = (if t'.checked then 1#64 else 0#64) ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧
    X.run = none ∧ ¬ vsoFail X.t X.d X.cs X.regs ∧
    M.getMem (X.at_ 0xc8) ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag

/-- **1961, unchecked** (from 1845): `K17` with the words owned and `tail` allocated (pointer in `0xc8`, capacity
in `x22`), `0` in `x19`, the inverses' size in `x18`, `ALLOC` in `x23`; the Model `Ok` at the transcript's `t2`. -/
def U1961 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ t2 : Model.TState, ∃ cfg sc ℓ s al rs sub F tail δ g lv bTl,
    K17 X cfg sc ℓ s al rs sub F true bTl δ g lv r M ∧
    r .x22 = BitVec.ofNat 64 tail.length ∧
    BodyAtH GenF.Layouts.E.byteSize EEl M tail.length (M.getMem (X.at_ 0xc8)) tail bTl ∧
    r .x19 = 0#64 ∧ r .x18 = M.getMem (X.at_ 0x40) ∧ r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧
    X.run = some ((), t2) ∧ Tr X M t2

end Rv64mc.ProofF.Whir.StackedOpening
