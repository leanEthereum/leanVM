/-
  Rv64mc.Proof.Bus.BusBalB.PB

  **Part B of `verify_bus_balance`'s no-abort proof**, from `C2InvB` at instruction 266 to `LInvB0` at the side
  loop's head (477): the bytecode's share (`bs1B_ok`, `bs2aB_ok`, `bs2bB_ok`) and the framework and forms
  (`fw1B_ok`, `fw2B_ok`, `fw3B_ok`), within `cB` of the allowance (`kF2 ≤ cB`, `nx_cB`).

  Two facts the joins and the ledger do not give, taken as stated here:

  * `C2InvB` does not carry `memory`'s length (`MemLen`, at least two elements, `next_scalars(2)`'s), which
    `closure#2`'s `LenOk` asks: `partBM` proves `PartBM`, `PartB` from `C2InvB ∧ MemLen`, and `partB_of` gives
    `PartB` wherever `C2InvB` implies `MemLen`;
  * `from_elem::<Vec<Form>>`'s no-abort contract (`BoolB2c5.fromElemVecFormW`) does not state its copies' lengths,
    which `FormsInit` asks: the part takes it with `CopyLen` (`FvWL`).

  ## Main definitions

  * `PartBM`

  ## Main results

  * `partBM`, `partB_of`
-/

import Rv64mc.Proof.Bus.BusBalB.PBF3

namespace Rv64mc.Proof.Bus.BusBalB.PB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Bus.BusBalT (Ctx)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **Part B from `C2InvB` and `MemLen`** (pc 532) to `LInvB0` (pc 954): `PartB` with `memory`'s length at the
    entry. -/
def PartBM (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    CtxB env top regs m → Cont p i Q ret top rest 138 (FInvB env ret top regs m) →
    ErrCont env p i Q ret top rest regs m → Cont p i Q ret top rest 954 (LInvB0 env ret top regs m) →
    Cont p i Q ret top rest 532 (fun R M => C2InvB env ret top regs m R M ∧ MemLen top M)

/-- **Part B of `verify_bus_balance` with no abort**, from its callees' no-abort contracts with their heap use and
    the two static slices' windows (`eq_factors`, side 2's weights). -/
theorem partBM (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need needN needS needC needK needD needM needE needG needF needFe needFv : Nat}
    (hn : 1152 ≤ need) (hnN : 1152 + needN ≤ need) (hnS : 1152 + needS ≤ need) (hnC : 1152 + needC ≤ need)
    (hnK : 1152 + needK ≤ need) (hnD : 1152 + needD ≤ need) (hnM : 1152 + needM ≤ need)
    (hnE : 1152 + needE ≤ need) (hnG : 1152 + needG ≤ need) (hnF : 1152 + needF ≤ need)
    (hnFe : 1152 + needFe ≤ need) (hnFv : 1152 + needFv ≤ need)
    (hns : NsW env p L.nextScalar.idx needN) (hsc : ScW env p L.sumcheck.idx needS)
    (hcat : CsW env p L.concat.idx needC) (hek : EkW env p L.eqKernel.idx needK) (hdt : DtW env p L.dot.idx needD)
    (hem : MuW env p L.mul.idx needM) (hev : EvW env p L.bytecode_Evaluate.idx needE)
    (hgp : GpW env p L.gpow.idx needG) (hfc : FcW env p L.closure2.idx needF)
    (hfe : FeW env p L.form_AsSpecFromElem_FromElemGlobal.idx needFe)
    (hfv : FvWL env p L.vecForm_AsSpecFromElem_FromElemGlobal.idx needFv)
    (hst : inWindow L.d_c96_2ea9ab91.addr (24 * 4) = true ∧ L.d_c96_2ea9ab91.addr.toNat % 8 = 0)
    (hst2 : inWindow L.d_c16_4cbbd8ca.addr 16 = true ∧ L.d_c16_4cbbd8ca.addr.toNat % 8 = 0) :
    PartBM env p i need := by
  intro Q ret top rest regs m hstk h16 hW hC hCB _ herr hnext
  exact bs1B_ok env p i L hp hL hnN hnS hns hsc hst hstk h16 hW hC hCB
    (fun pc R M h hx => herr pc (by unfold ErrPc; omega) R M hx)
    (bs2aB_ok env p i L hp hL hnN hnC hns hcat hstk h16 hW hC hCB (herr 298 (by unfold ErrPc; omega))
    (bs2bB_ok env p i L hp hL hnK hnD hnM hnE hek hdt hem hev hstk h16 hW hC hCB
      (fun pc R M h hx => herr pc (by unfold ErrPc; omega) R M hx)
    (fw1B_ok env p i L hp hL hnG hnF hgp hfc hstk h16 hW hC hCB
    (fw2B_ok env p i L hp hL hnFe hnFv hfe hfv hstk h16 hW hC hCB
    (fw3B_ok env p i L hp hL hst2 hn hstk h16 hW hC hnext)))))

/-- **`PartB` from `PartBM`** where `C2InvB` gives `memory`'s length. -/
theorem partB_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : PartBM env p i need)
    (hmem : ∀ {ret top : Word} {regs : Reg → Word} {m : MachineState} {R : Reg → Word} {M : MachineState},
      C2InvB env ret top regs m R M → MemLen top M) : PartB env p i need :=
  fun hstk h16 hW hC hCB hfin herr hnext R M hI => h hstk h16 hW hC hCB hfin herr hnext R M ⟨hI, hmem hI⟩

/-- **`PartB`**: `C2InvB` carries `MemLen`. -/
theorem partB {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : PartBM env p i need) : PartB env p i need :=
  partB_of h fun hI => hI.2.2.2.2.2.2

end Rv64mc.Proof.Bus.BusBalB.PB

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PB.partBM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PB.partBM

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PB.partB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PB.partB
