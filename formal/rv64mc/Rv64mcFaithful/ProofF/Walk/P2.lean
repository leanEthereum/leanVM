/-
  Rv64mcFaithful.ProofF.Walk.P2

  **P2** (labels 151 to 214, 305 to 326): `g2`, from `C1` by cases on `next_scalars`' Model. Its `none` goes to
  `E522` (`segN`); its `some` runs the high limbs' loop (`segL`), the public words and `table_rows`' allocation
  (`segA`), the rows and the rate's check (`segR`), and `build_layout` (`segB`) to `C2`.

  ## Main results

  * `Pc.ofC1`, `g2`
-/

import Rv64mcFaithful.ProofF.Walk.P2L
import Rv64mcFaithful.ProofF.Walk.P2B

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link)

variable {V : Ent} {L : Link} {need : Nat}

/-- **`C1`'s `some` arm as `Pc`.** -/
theorem Pc.ofC1 (hO : Ok V L need) {lv : List Hole} {r : Reg → Word} {M : MachineState} {ann : List E}
    {t1 : Model.TState} (hC : V.on Cut.C1 lv r M)
    (hn : (Model.TM.nextScalars 8).run (walkT0 V.bc V.pi V.pf) = some (ann, t1)) :
    ∃ bA, Pc V lv M ann t1 bA := by
  obtain ⟨hfr, -, -, -, hnf, hres⟩ := hC
  simp only [hn] at hres
  obtain ⟨bA, hvec, hcap, htr, hheap⟩ := hres
  rw [hO.sl_eq] at hvec hcap
  exact ⟨bA, ⟨r, hfr⟩, hn, hnf, hvec, hcap, htr, hheap⟩

/-- **P2**: `C1` to `C2`, or to `E522`, `E511` or `E501` on an `Err`. -/
theorem g2 : G2 := fun V L need hO hK hE522 hE511 hE501 lv r M hC => by
  rcases hn : (Model.TM.nextScalars 8).run (walkT0 V.bc V.pi V.pf) with _ | ⟨ann, t1⟩
  · exact segN hO hE522 hC hn
  obtain ⟨bA, hP⟩ := Pc.ofC1 hO hC hn
  obtain ⟨hfr, h18, h23, ⟨h24, h22, h20, h19⟩, -, -⟩ := hC
  exact segL hO hE511 hP r (hfr.sp.trans hO.sp_eq) h23 fun r' h2 e18 e19 e20 e22 e23 e24 e21 e26 e27 hall =>
    segA hO hP r' h2 (e18.trans h18) e23 e21 e26 e27 (e24.trans h24) (e22.trans h22) (e20.trans h20)
      (e19.trans h19) hall fun r1 M1 hS => segR hO hE501 hP r1 M1 hS fun _ _ r2 M2 hS2 => segB hO hK r2 M2 hS2

/-- info: 'Rv64mc.ProofF.Walk.Pc.ofC1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pc.ofC1

/-- info: 'Rv64mc.ProofF.Walk.g2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms g2

end Rv64mc.ProofF.Walk
