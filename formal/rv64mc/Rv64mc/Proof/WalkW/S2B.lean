/-
  Rv64mc.Proof.WalkW.S2B

  `walk`'s functional part `S2`, its second run (template labels 97 to 117): `WalkT.s2b` re-run with
  `next_scalars(2)`'s partial contract (`ns2Sealed`) and `Digest::from_halves`' digest (`fhSealed2`). Where the
  Model's `next_scalars(2)` fails the slot holds `Err` and the whole run fails (`X236W`); where it returns the two
  halves, the code loads their limbs (`pair_get`) and `from_halves` leaves the Model's root at `sp + 0x380`, and the
  rest past the ghost root (`trAt_roots`) is `kO` at that root (`J2W`). The `Layout` and the transcript are kept by
  both calls (`lay_keep`, `trAt_keep`).

  ## Main definitions

  * `FJ2`, `J2W`

  ## Main results

  * `s2bW`
-/

import Rv64mc.Proof.WalkW.S2A

namespace Rv64mc.Proof.WalkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- At `J` (pc 234), the root read: the rest is `kO` at the root, which is at `sp + 0x380`. -/
def FJ2 (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (top : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ (layout : Model.LayoutRust) (rows : List (BitVec 64)) (rate : BitVec 64) (root : List (BitVec 8))
    (tk : Model.TState),
    Rest env bc pi pf top M (S2P.kO bc pi layout rows rate root) tk ∧ R .x18 = rate ∧
      BuiltLayoutAt env M (lay top) layout bc ∧ DigestAt M (rootA top) root ∧
      (∃ lm, Model.buildLayoutRust bc.len lm rows = some layout) ∧ 16 ≤ layout.stackLog ∧ layout.stackLog ≤ 30

/-- `J` with `FJ2`. -/
def J2W : InvW := fun bc pi pf env ret top regs m R M => J env ret top regs m R M ∧ FJ2 env bc pi pf top R M

set_option rv_sym.heap true in
/-- **`S2W` from step 97 to step 117**: `next_scalars(2)`, the length checks, `from_halves`. -/
theorem s2bW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needF needP : Nat} (hnN : 1264 + needN ≤ need) (hnF : 1264 + needF ≤ need)
    (hnP : 1264 + needP ≤ need) (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hnsF : Spec.Transcript.NextScalars.spec env p L.nextScalars.idx needN)
    (hfh : Hash.DigestFromHalvesT.specT env p L.fromHalves.idx needF)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (g472 : Goes env p i Q ret top rest regs m 472 (X236W bc pi pf))
    (g234 : Goes env p i Q ret top rest regs m 234 (J2W bc pi pf)) :
    Goes env p i Q ret top rest regs m 194 (J1W bc pi pf) := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hbc, h18a, h18b, hLS⟩, layout, rows, rate, tk, ⟨hRun, hTA⟩, h18, hBL, hbl,
    hsl⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hns' := S2P.ns2Sealed hns hnsF (M1 := M) hlim hW.top_le hal hB.2.1 hB.2.2.1 (by rw [hB.2.2.2]; exact hpO)
    hTA
  have hfh' := S2P.fhSealed2 hfh hlim hW.top_le hal
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22
  have hX := PLift.up (And.intro hLS (And.intro hbc hpM))
  have hF := PLift.up (And.intro hRun (And.intro hTA (And.intro h18 (And.intro hBL (And.intro hbl hsl)))))
  clear hLS hbc hpM hRun hTA h18 hBL hbl hsl
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hwS' : env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 80 ≤ 0xc0000000 := by omega
  clear hwS
  rv_introT hRR
  rv_symT hp stop [234, 472] with [hL, hlim] using [hns', hfh', hpb]
  · unfold S2P.Ns2Pre NsPre; exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  all_goals
    obtain ⟨hLS, hbc, hpM⟩ := hX.down
    have hpost := hret1_16
    unfold S2P.Ns2Post at hpost
    obtain ⟨hNs, hNF⟩ := hpost
    unfold NsPost at hNs
    obtain ⟨hT, hO, h328, hV⟩ := hNs
    obtain ⟨hB1, hA1⟩ := BaseM.call hB hret1_14 (fun a ha => by have := nsOut (by omega) rfl rfl ha; omega)
      hret1_17 hret1_15 hlim hT hO h328
    obtain ⟨-, -, hr1⟩ := mem_call hB.1 hret1_14 (fun a ha => by have := nsOut (by omega) rfl rfl ha; omega)
      hret1_17 hret1_15 hlim
    have hLS1 := hLS.keep hA1 (by omega) fun b h1 h2 => hr1 b (by omega) fun ho => by
      rcases tOut (by decide) (by omega) rfl rfl ho with h | h <;> omega
    have hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hB1.1.1.2.1
    have e0 : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  · obtain ⟨hRun, -⟩ := hF.down
    have hnone : (Model.TM.nextScalars 2).run tk = none := by
      cases hr : (Model.TM.nextScalars 2).run tk with
      | none => rfl
      | some q =>
        unfold S2P.Ns2F at hNF
        rw [hr] at hNF
        exact absurd hc (S2P.fresh_tag hNF.1)
    obtain ⟨lm, hl⟩ := hLS1.1
    exact g472 _ _ ⟨⟨⟨rfl, outs3 hB1.1 hC hlim⟩, lm, hl.out3 hhS hwS'.2 (by omega) hnx1 (by omega)⟩,
      S2P.retW_err3 (RunEq.bind_none hRun hnone)⟩
  iterate 8
    first
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.2.1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.2.2.1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.2.2.2.1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.2.2.2.2.1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.2.2.2.2.2.1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.2.2.2.2.2.2
  · unfold FhPre; exact ⟨rfl, rfl⟩
  · have hpO1 := hA1.owned_keep hpO
    obtain ⟨hB4, hA4⟩ := hB1.callKeep hpO1 hret4_14 (fun a ha => by have := fhOut (by omega) hal rfl ha; omega)
      hret4_18 hret4_15 hlim
    obtain ⟨-, -, hr4⟩ := mem_call hB1.1 hret4_14 (fun a ha => by have := fhOut (by omega) hal rfl ha; omega)
      hret4_18 hret4_15 hlim
    have hLS4 := hLS1.keep hA4 (by omega) fun b h1 h2 => hr4 b (by omega) fun ho => by
      have := fhOut (by omega) hal rfl ho; omega
    have hA := hA1.trans hA4
    obtain ⟨hRun, -, h18, hBL, hbl, hsl⟩ := hF.down
    cases hr : (Model.TM.nextScalars 2).run tk with
    | none =>
      unfold S2P.Ns2F at hNF
      rw [hr] at hNF
      exact absurd hNF hc_1
    | some q =>
      obtain ⟨xs, t'⟩ := q
      unfold S2P.Ns2F at hNF
      rw [hr] at hNF
      obtain ⟨hFr, hT1⟩ := hNF
      have hlen : xs.length = 2 := Model.Returns.nextScalars 2 tk xs t' hr
      obtain ⟨-, hel⟩ := S2P.fresh_slice hFr (by omega)
      obtain ⟨pg0, pg1⟩ := S2P.pair_get hel hlen
      have hD : DigestAt m4 (rootA top)
          (Model.digestFromHalvesRust (Model.limbs (xs.getD 0 0)) (Model.limbs (xs.getD 1 0))) :=
        ⟨by simp [Model.digestFromHalvesRust, Model.length_toLeBytes], by rw [pg0, pg1]; exact hret4_16⟩
      have hRun1 := RunEq.bind_some hRun hr
      unfold S2P.cR at hRun1
      have hRun2 := RunEq.bind_some hRun1 (S2P.ghostRoot_run _ _ _ t')
      have hT4 := S2P.trAt_keep hT1 hA4 (fun b h1 h2 => hr4 b (by omega) fun ho => by
        have := fhOut (by omega) hal rfl ho; omega) (by omega) hB1.2.2.2 hpO1
      obtain ⟨lm0, hLW⟩ := hLS.1
      obtain ⟨lm1, hLW1⟩ := hLS1.1
      have hBL1 := S2P.lay_keep hBL hA1 (fun b h1 h2 => hr1 b (by omega) fun ho => by
        rcases tOut (by decide) (by omega) rfl rfl ho with h | h <;> omega) (by omega) hbc hLW.2.2.2.2.2.2.1
      have hBL4 := S2P.lay_keep hBL1 hA4 (fun b h1 h2 => hr4 b (by omega) fun ho => by
        have := fhOut (by omega) hal rfl ho; omega) (by omega) (hbc.keep hA1) hLW1.2.2.2.2.2.2.1
      exact g234 _ _ ⟨⟨⟨rfl, rfl, hB4, OpeningsT.keep hpM hpO hA⟩, rfl, hbc.keep hA, h18a, h18b, hLS4⟩,
        layout, rows, rate, _, _, ⟨hRun2, S2P.trAt_roots hT4 _⟩, h18, hBL4, hD, hbl, hsl⟩

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.s2bW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.s2bW
