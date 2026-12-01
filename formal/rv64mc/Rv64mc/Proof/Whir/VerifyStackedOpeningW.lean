/-
  Rv64mc.Proof.Whir.VerifyStackedOpeningW

  `verify_stacked_opening` (`lib.rs`, function 66) with values and no abort (`fnB`: `FnB`, `Defs`), two-sided: `Ok`
  and the transcript at the mirror's last state exactly where `Model.verifyStackedOpeningRust` succeeds, an `Err`
  (not `Ok`'s niche) where it fails; and its windowed partial form (`specW_of`). The run is
  `VerifyStackedOpeningB.total`'s, cut into `Entry.entryF` (to the copy loop's head, at least one claim),
  `Loop.loopF` (the values copied; past `512` claims the exit with `29`), `MidA.midAF` (`sample`, `powers`) and
  `MidB.midBF` (`dot`, `verify_whir` by its functional contract `VerifyWhirW.FnB`, the exit).

  The callees: `alloc`, `reserve`, `handle_error` in their no-abort forms (as `VerifyStackedOpeningB.total` takes
  them); `Sponge::sample` no-abort (`SaW`) with its partial contract (`Sample.spec`); `powers` no-abort (`PwW`, whose
  `PowersT.PostT` holds `Powers.Post`); `dot` no-abort over `OwnSlice` slices (`DotB.sliceB`'s form) with its
  partial contract over owned slices (`DotOwn.specOwn`); `verify_whir` by `VerifyWhirW.FnB`.

  ## Main results

  * `fnB`, `specW_of`
-/

import Rv64mc.Proof.Whir.VerifyStackedOpeningW.Entry
import Rv64mc.Proof.Whir.VerifyStackedOpeningW.Loop
import Rv64mc.Proof.Whir.VerifyStackedOpeningW.MidA
import Rv64mc.Proof.Whir.VerifyStackedOpeningW.MidB

namespace Rv64mc.Proof.Whir.VerifyStackedOpeningW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.InducedWeightT (SliceN)
open Rv64mc.Proof.Whir.VerifyWhirB (AlW RsW PwW)
open Rv64mc.Gen.Verifier.VerifyStackedOpening (Link tmpl)

/-- **`verify_stacked_opening` with values and no abort**, with 128 bytes of stack beyond its callees'. -/
theorem fnB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needH nS nW nD nV : Nat} (hnA : 128 + needA ≤ need) (hnR : 128 + needR ≤ need)
    (hnH : 128 + needH ≤ need) (hnS : 128 + nS ≤ need) (hnW : 128 + nW ≤ need) (hnD : 128 + nD ≤ need)
    (hnV : 128 + nV ≤ need)
    (hal : AlW env p L.alloc.idx needA) (hres : RsW env p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH)
    (hsa : VerifyWhirB.SaW env p L.sample.idx nS) (hsaS : Sample.spec env p L.sample.idx nS)
    (hpw : PwW env p L.powers.idx nW)
    (hdot : HoldsT env p L.dot.idx nD (Multilinear.DotSliceSafeT.PreO env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hdotF : Multilinear.DotOwn.specOwn env p L.dot.idx nD)
    (hvw : VerifyWhirW.FnB env p L.verifyWhirVerifyStackedOpeningClosure1.idx nV) :
    FnB env p i need := by
  intro t root cs Q ret top rest regs m hpre _ hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, hnx, ⟨hB, hpa, hne⟩, h16⟩, hW⟩ := hpre
  have hcs := hpa.1.1.2.2.2.2.2.2
  have hlen : (regs .x15).toNat = cs.length := by
    have hl := hcs.1
    unfold Env.Live at hl
    have := (env.next m).isLt
    simp only [Layouts.StackClaim.byteSize] at hl
    rw [hpa.1.1.2.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hne' : (regs .x15).toNat ≠ 0 := fun h => hne (List.eq_nil_of_length_eq_zero (hlen ▸ h))
  obtain ⟨hsw, hsa8⟩ : InWin env (regs .x14) (80 * (regs .x15).toNat) ∧ (regs .x14).toNat % 8 = 0 :=
    (hB.1.2.2.2.2.2.2.2.2.2.1 : SliceN env (regs .x14) (regs .x15) 80).resolve_left hne'
  have hk' : ∀ r' m', HoldsT.post env (PostS env t root cs) VerifyStackedOpeningT.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩ :=
    fun r' m' ⟨⟨ha, hf, hs, hT, hX⟩, hc⟩ => hk r' m' ⟨⟨ha, hf, hs, hT, post_of_sPost hX⟩, hc⟩
  exact entryF env p i L hp hL hnA hnR hnH hal hres hhe ⟨⟨⟨hra, hsp⟩, hstk, hst, hnx, hB, h16⟩, hW⟩ hne'
    (cs := cs) fun q R M h =>
      loopF env p i L hp hk' hstk (by omega) h16 hW hsp hB.1 hsw hsa8 hcs hlen
        (midAF env p i L hp hL hnS hnW (saF_of hsa hsaS) hpw hstk h16 hW hsp hB.1 hpa hne hlen
          (midBF env p i L hp hL hnD hnV (dotF_of hdot hdotF) hvw hk' hstk h16 hW hnx hsp hB hpa hlen)) _ R M h

/-- **`verify_stacked_opening`'s windowed partial contract** under `PreF`, from `fnB`. -/
theorem specW_of (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR needH nS nW nD nV : Nat} (hnA : 128 + needA ≤ need)
    (hnR : 128 + needR ≤ need) (hnH : 128 + needH ≤ need) (hnS : 128 + nS ≤ need) (hnW : 128 + nW ≤ need)
    (hnD : 128 + nD ≤ need) (hnV : 128 + nV ≤ need)
    (hal : AlW env p L.alloc.idx needA) (hres : RsW env p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH)
    (hsa : VerifyWhirB.SaW env p L.sample.idx nS) (hsaS : Sample.spec env p L.sample.idx nS)
    (hpw : PwW env p L.powers.idx nW)
    (hdot : HoldsT env p L.dot.idx nD (Multilinear.DotSliceSafeT.PreO env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hdotF : Multilinear.DotOwn.specOwn env p L.dot.idx nD)
    (hvw : VerifyWhirW.FnB env p L.verifyWhirVerifyStackedOpeningClosure1.idx nV) :
    specW env p i need :=
  ofB (fnB env p i L hp hL hnA hnR hnH hnS hnW hnD hnV hal hres hhe hsa hsaS hpw hdot hdotF hvw)

end Rv64mc.Proof.Whir.VerifyStackedOpeningW

/-- info: 'Rv64mc.Proof.Whir.VerifyStackedOpeningW.fnB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.VerifyStackedOpeningW.fnB
