/-
  Rv64mc.Proof.WalkC.S7ED

  `walk`'s combined parts from label 585 on, assembled: `s7ED` (labels 585 to 661, `pb1E` to `pb3bE`: `ring_switch`,
  `committed(QKECCAK)`, the box, the iterator), `s7E` (labels 541 to 661, with `s7EA`) and `s67E` (labels 524 to 661,
  with `s6E`: `verify_keccak` and `S7`), from `I524E` to `S8`'s join `I661E` or the exit at label 192.

  The callees' contracts are hypotheses in the form the image's `Table` theorems give them: `grow_one`
  (`BoolB1a2.growOneColumnClaimW`), `ring_switch`'s no-abort contract (`BoolB2a4.ringSwitchW`), its owed point
  length (`BoolB3d2.ringSwitchPt`) and its functional one (`TranscriptP8P3m.ringSwitchF`), `committed`
  (`LayoutLeafT.committed`, `BoolB3b.committedW`), `Box::new_uninit` (`BoolB0.boxNewUninitW`), `verify_keccak`
  (`BoolB2b5.verifyKeccakW` and the named hypothesis `HypF4`).

  ## Main results

  * `s7ED`, `s7E`, `s67E`
-/

import Rv64mc.Proof.WalkC.S7ED3
import Rv64mc.Proof.WalkC.S6E

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.WalkT (Goes)
open Rv64mc.Proof.WalkB (HRsPt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-- **`S7E` from label 585** (pc 1170): `ring_switch`, `committed(QKECCAK)`, the box and the iterator, to `I661E`, or
    an `Err` to `X192C`. -/
theorem s7ED (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needC needB : Nat} (hnR : 1264 + needR ≤ need) (hnC : 1264 + needC ≤ need)
    (hnB : 1264 + needB ≤ need)
    (hrs : HoldsT env p L.ringSwitch.idx needR (Whir.RingSwitchB.PreB env)
      (fun regs m r' m' => Whir.RingSwitchB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Whir.RingSwitchB.rsBudget regs m)
      Whir.RingSwitchT.Out)
    (hpt : HRsPt env p L.ringSwitch.idx needR) (hrF : Whir.RingSwitchW.FnT env p L.ringSwitch.idx needR)
    (hcmF : Layout.CommittedT.specT env p L.committed.idx needC)
    (hcmW : HoldsT env p L.committed.idx needC (WalkB.CmPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Spec.Layout.Committed.Out)
    (hbox : HoldsT env p L.boxNewUninit.idx needB (Fits env Runtime.BoxNewUninitB.boxBudget)
      (fun _ m r' m' => ((r' .x10).toNat % 8 = 0 ∧ env.Fresh m m' (r' .x10) 80) ∧
        (env.next m').toNat ≤ (env.next m).toNat + 87)) :
    PartC env p i need 1170 J585E [(1322, I661E), (384, X192C)] := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC hCB hAl hF houts
  have g661 : Goes env p i Q ret top rest regs m 1322 (I661E bc pi pf) := houts (1322, I661E) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 (X192C bc pi pf) := houts (384, X192C) (by simp)
  have q634 := pb3bE p i L hp (by omega) bc pi pf hstk hal hW h2 hC hCB hAl hF
    (List.forall_mem_cons.2 ⟨g661, fun _ h => nomatch h⟩)
  have q632 := pb3aE p i L hp hL hnB hbox bc pi pf hstk hal hW h2 hC hCB hAl hF
    (List.forall_mem_cons.2 ⟨q634, fun _ h => nomatch h⟩)
  have q606 := pb2E p i L hp hL hnC hcmF hcmW bc pi pf hstk hal hW h2 hC hCB hAl hF
    (List.forall_mem_cons.2 ⟨q632, List.forall_mem_cons.2 ⟨g192, fun _ h => nomatch h⟩⟩)
  exact pb1E p i L hp hL hnR hrs hpt hrF bc pi pf hstk hal hW h2 hC hCB hAl hF
    (List.forall_mem_cons.2 ⟨q606, List.forall_mem_cons.2 ⟨g192, fun _ h => nomatch h⟩⟩)

/-- **`S7E`** (labels 541 to 661): from `I541E` to `I661E`, or an `Err` to `X192C`. -/
theorem s7E (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needR needC needB : Nat} (hnG : 1264 + needG ≤ need) (hnR : 1264 + needR ≤ need)
    (hnC : 1264 + needC ≤ need) (hnB : 1264 + needB ≤ need)
    (hgo : HoldsT env p L.rawVecColumnClaim_GrowOne.idx needG
      (Runtime.GrowOneB.GrowOnePreB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize)
      (fun regs m r' m' => Runtime.GrowOneB.GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat +
          Runtime.GrowOneB.growOneBudget Layouts.ColumnClaim.byteSize regs m)
      Spec.Runtime.GrowOut)
    (hrs : HoldsT env p L.ringSwitch.idx needR (Whir.RingSwitchB.PreB env)
      (fun regs m r' m' => Whir.RingSwitchB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Whir.RingSwitchB.rsBudget regs m)
      Whir.RingSwitchT.Out)
    (hpt : HRsPt env p L.ringSwitch.idx needR) (hrF : Whir.RingSwitchW.FnT env p L.ringSwitch.idx needR)
    (hcmF : Layout.CommittedT.specT env p L.committed.idx needC)
    (hcmW : HoldsT env p L.committed.idx needC (WalkB.CmPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Spec.Layout.Committed.Out)
    (hbox : HoldsT env p L.boxNewUninit.idx needB (Fits env Runtime.BoxNewUninitB.boxBudget)
      (fun _ m r' m' => ((r' .x10).toNat % 8 = 0 ∧ env.Fresh m m' (r' .x10) 80) ∧
        (env.next m').toNat ≤ (env.next m).toNat + 87)) :
    PartC env p i need 1082 I541E [(1322, I661E), (384, X192C)] := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC hCB hAl hF houts
  have g661 : Goes env p i Q ret top rest regs m 1322 (I661E bc pi pf) := houts (1322, I661E) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 (X192C bc pi pf) := houts (384, X192C) (by simp)
  have q585 := s7ED p i L hp hL hnR hnC hnB hrs hpt hrF hcmF hcmW hbox bc pi pf hstk hal hW h2 hC hCB hAl hF
    (List.forall_mem_cons.2 ⟨g661, List.forall_mem_cons.2 ⟨g192, fun _ h => nomatch h⟩⟩)
  exact s7EA p i L hp hL hnG hgo bc pi pf hstk hal hW h2 hC hCB hAl hF
    (List.forall_mem_cons.2 ⟨q585, List.forall_mem_cons.2 ⟨g192, fun _ h => nomatch h⟩⟩)

/-- **`S6E` then `S7E`** (labels 524 to 661): from `I524E`, `verify_keccak` and `S7`, to `I661E`, or an `Err` to
    `X192C`. -/
theorem s67E (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needG needR needC needB : Nat} (hnK : 1264 + needK ≤ need) (hnG : 1264 + needG ≤ need)
    (hnR : 1264 + needR ≤ need) (hnC : 1264 + needC ≤ need) (hnB : 1264 + needB ≤ need)
    (hvk : HoldsT env p L.verifyKeccak.idx needK (Keccak.VerifyKeccakB.PreB env)
      (fun regs m r' m' => Keccak.VerifyKeccakB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Keccak.VerifyKeccakB.vkBudget regs m) Keccak.VerifyKeccakT.Out)
    (hF4 : HypF4 env p L.verifyKeccak.idx needK)
    (hgo : HoldsT env p L.rawVecColumnClaim_GrowOne.idx needG
      (Runtime.GrowOneB.GrowOnePreB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize)
      (fun regs m r' m' => Runtime.GrowOneB.GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat +
          Runtime.GrowOneB.growOneBudget Layouts.ColumnClaim.byteSize regs m)
      Spec.Runtime.GrowOut)
    (hrs : HoldsT env p L.ringSwitch.idx needR (Whir.RingSwitchB.PreB env)
      (fun regs m r' m' => Whir.RingSwitchB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Whir.RingSwitchB.rsBudget regs m)
      Whir.RingSwitchT.Out)
    (hpt : HRsPt env p L.ringSwitch.idx needR) (hrF : Whir.RingSwitchW.FnT env p L.ringSwitch.idx needR)
    (hcmF : Layout.CommittedT.specT env p L.committed.idx needC)
    (hcmW : HoldsT env p L.committed.idx needC (WalkB.CmPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Spec.Layout.Committed.Out)
    (hbox : HoldsT env p L.boxNewUninit.idx needB (Fits env Runtime.BoxNewUninitB.boxBudget)
      (fun _ m r' m' => ((r' .x10).toNat % 8 = 0 ∧ env.Fresh m m' (r' .x10) 80) ∧
        (env.next m').toNat ≤ (env.next m).toNat + 87)) :
    PartC env p i need 1048 I524E [(1322, I661E), (384, X192C)] := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC hCB hAl hF houts
  have g661 : Goes env p i Q ret top rest regs m 1322 (I661E bc pi pf) := houts (1322, I661E) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 (X192C bc pi pf) := houts (384, X192C) (by simp)
  have q541 := s7E p i L hp hL hnG hnR hnC hnB hgo hrs hpt hrF hcmF hcmW hbox bc pi pf hstk hal hW h2 hC hCB hAl hF
    (List.forall_mem_cons.2 ⟨g661, List.forall_mem_cons.2 ⟨g192, fun _ h => nomatch h⟩⟩)
  exact s6E p i L hp hL hnK hvk hF4 bc pi pf hstk hal hW h2 hC hCB hAl hF
    (List.forall_mem_cons.2 ⟨q541, List.forall_mem_cons.2 ⟨g192, fun _ h => nomatch h⟩⟩)

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.s7ED' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s7ED

/-- info: 'Rv64mc.Proof.WalkC.s7E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s7E

/-- info: 'Rv64mc.Proof.WalkC.s67E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s67E
