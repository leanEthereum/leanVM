/-
  Rv64mc.Proof.WalkB.S5TC

  Part C of `walk`'s part `S5X` with no abort (template labels 382 to 439), `WalkT.c1` and `WalkT.c2` re-run with
  `XT5` and the public point's length: from `I382B`, `Sponge::sample`, `Digest::halves`, `committed(0)` (its `Err`
  to `X192`; its `Ok` gives the public point's length, `pub_res`), to `J416B`; then `from_elem` of that length (never
  empty: the `panic_bounds_check` branch is refuted, the length is at least `1`), its first element stored,
  `clone`, `multilinear_eval::<K>`, to `J440B`.

  ## Main definitions

  * `nB5`, `J416B`, `J440B`

  ## Main results

  * `XT5.fresh`, `c1B`, `c2B`
-/

import Rv64mc.Proof.WalkB.S5TK

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.WalkT (Inv Goes Ctx tr sp St5 T5 H5 W5 RowsS I382 J416 J440 X192 SaP SaQ HvP FeP CkP CkQ MeP MeQ)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The tail's base bound: the first state's `NEXT` and the loop's charges. -/
abbrev nB5 (env : Env) (Ms : MachineState) : Nat := (env.next Ms).toNat + cL5

/-- **After `committed(0)`'s `Ok` with no abort** (label 416): `J416`, the public point's length (`a2`, the
    placement's variables), at most `157` claims, `XT5` within the loop's charges. -/
def J416B (Ms : MachineState) (c0 q0 rq rn : Word) (La : Model.LayoutRust) : Inv := fun env ret top regs m R M =>
  J416 Ms c0 q0 rq rn env ret top regs m R M ∧ PubLen5 La (R .x12).toNat ∧
    (M.getMem (top + 18446744073709551336#64)).toNat ≤ 157 ∧
    XT5 env top La (M.getMem (top + 18446744073709551328#64)) (M.getMem (top + 18446744073709551336#64))
      (nB5 env Ms) M

/-- **After the first `multilinear_eval::<K>` with no abort** (label 440): `J440`, the public point's length (`s11`)
    and the clone's length word (`sp + 0x468`) it, at most `157` claims, `XT5` within `cA5` more. -/
def J440B (Ms : MachineState) (c0 q0 rq rn : Word) (La : Model.LayoutRust) : Inv := fun env ret top regs m R M =>
  J440 Ms c0 q0 rq rn env ret top regs m R M ∧ PubLen5 La (R .x27).toNat ∧
    M.getMem (top + 18446744073709551480#64) = R .x27 ∧ (M.getMem (top + 18446744073709551336#64)).toNat ≤ 157 ∧
    XT5 env top La (M.getMem (top + 18446744073709551328#64)) (M.getMem (top + 18446744073709551336#64))
      (nB5 env Ms + cA5) M

set_option hygiene false in
/-- Two addresses apart, as numbers. -/
local macro "nea" : tactic => `(tactic| (apply Tactic.ne_of_toNat; first
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | omega))

/-- **Part C, labels 382 to 415, with no abort**: from `I382B` through `sample`, `halves` and `committed` to
    `J416B`, or `X192`. -/
theorem c1B (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needH needC : Nat} (hnS : 1264 + needS ≤ need) (hnH : 1264 + needH ≤ need)
    (hnC : 1264 + needC ≤ need)
    (hsa : HoldsT env p L.sample.idx needS (Transcript.SampleT.PreT env)
      (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Sample.Out)
    (hhv : HoldsT env p L.halves.idx needH (WalkT.HvSafePre env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Rv64mc.Spec.Hash.DigestHalves.Out)
    (hcmF : Layout.CommittedT.specT env p L.committed.idx needC)
    (hcmW : HoldsT env p L.committed.idx needC (CmPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Spec.Layout.Committed.Out)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word} {La : Model.LayoutRust}
    {bc : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0) (hSB : SB5 env top regs m Ms c0 q0 rq rn La bc)
    (g192 : Goes env p i Q ret top rest regs m 384 X192)
    (gJ : Goes env p i Q ret top rest regs m 832 (J416B Ms c0 q0 rq rn La)) :
    Goes env p i Q ret top rest regs m 764 (I382B Ms c0 q0 rq rn La) := by
  intro R M ⟨⟨hR, h8, h22, h28, h30, c, q, l, hS, h18, h25, hc8, hd0, hd8⟩, hlb, hXL⟩
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hS.base.1.2.1 hS.base.1.1.1).callee (by tn)
  have e70 : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  have hT0 : T5 env ret top regs m Ms c0 q0 rq rn (M.setMem (top + 18446744073709550464#64) (R .x18)) c q l l := by
    refine ⟨WalkT.St5.frame hS hC hH hlim (by rw [e70]; omega) (by rw [e70]; omega) (.inl (by rw [e70]; omega))
      (by unfold W5; rw [e70]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (config := { decide := true }) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne,
        ne_eq, BitVec.add_right_inj, not_false_eq_true]
    exacts [h28, h30, h18, hc8, hd0, hd8]
  rw [hd0, hd8] at hXL
  rw [hd8] at hlb
  have hX0 : XT5 env top La q l (nB5 env Ms) (M.setMem (top + 18446744073709550464#64) (R .x18)) :=
    ((XT5.ofXL hXL).frame hS hlim (by rw [e70]; omega) (by rw [e70]; omega)).mono (by
      unfold nB5 cL5; have := Nat.mul_le_mul_left cC5 hlb; omega)
  have hsa' := saKB (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l) (L := La)
    (n := nB5 env Ms) hsa hC hH hlim
  have hhv' := hvKB (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l) (L := La)
    (n := nB5 env Ms) hhv hC hH hlim htop hal
  have hcm' := cmKB (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l) (L := La)
    (n := nB5 env Ms) hcmF hcmW hC hH hlim htop hal
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold Rv64mc.Proof.Runtime.MemsetT.InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hst0 := hT0.st.base.1.2.2.1
  have hnx0 := hT0.st.base.1.1.2.1
  have hX := PLift.up (And.intro hT0 hX0)
  have hY := PLift.up (And.intro hSB hlb)
  clear hS hT0 hX0 h28 h30 hc8 hd0 hd8 hXL hSB hlb
  rv_introT hR'
  rv_symT hp stop [832, 384] with [hL, hlim] using [hsa', hhv', hcm']
  · unfold SaPB SaP; exact ⟨⟨rfl, rfl, hX.down.1⟩, hX.down.2⟩
  · unfold SaQB SaQ at hret1_16; exact hret1_16.1.st.base.1.1.2.1
  · unfold SaQB SaQ at hret1_16; unfold HvPB HvP; exact ⟨⟨rfl, rfl, h22, hret1_16.1⟩, hret1_16.2⟩
  · unfold HvQB WalkT.HvQ at hret2_16; exact hret2_16.1.st.base.1.1.2.1
  · unfold HvQB WalkT.HvQ at hret2_16
    unfold CmPB
    exact ⟨rfl, rfl, rfl, rfl, rfl, hret2_16.1, hret2_16.2, bc,
      hY.down.1.lay _ (RelB.of_rl (by omega) hret2_16.1.st.rel)⟩
  · unfold CmQB at hret3_16
    obtain ⟨hT3, hX3, hRes⟩ := hret3_16
    have hP := pub_res hY.down.1.ok hRes hc
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hP
    refine gJ _ _ ⟨⟨rfl, h8, c, q, l, hT3, h25⟩, hP, ?_, ?_⟩
    · rw [hT3.wl]; exact hY.down.2
    · rw [hT3.wq, hT3.wl]; exact hX3
  · unfold CmQB at hret3_16
    rw [h8]
    exact g192 _ _ (WalkT.x192_err hret3_16.1.st hH hC hlim rfl)

/-- **`XT5` across the two stores of the public point's first element**, in `from_elem`'s fresh buffer above the
    claims'. -/
theorem xt_fe2 {ret top : Word} {regs : Reg → Word} {m Ms M1 : MachineState} {c0 q0 rq rn c q l l0 v1 v2 : Word}
    {La : Model.LayoutRust} {n : Nat} {r r' : Reg → Word} {M : MachineState}
    (h : WalkT.FeQ env ret top regs m Ms c0 q0 rq rn c q l l0 r M r' M1) (hX : XT5 env top La q l n M1)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hc : ¬ M1.getMem (top + 18446744073709551360#64) = 0#64) :
    XT5 env top La q l n ((M1.setMem (M1.getMem (top + 18446744073709551352#64)) v1).setMem
      (M1.getMem (top + 18446744073709551352#64) + 8#64) v2) := by
  have hlay := env.layout
  unfold WalkT.FeQ at h
  obtain ⟨hT, hb, hf⟩ := h
  have hn0 : (M1.getMem (top + 18446744073709551360#64)).toNat ≠ 0 := fun e => hc (BitVec.eq_of_toNat_eq e)
  obtain ⟨fq, fms, fm, fhi⟩ := hf.resolve_left hn0
  have hnM : (env.next M1).toNat ≤ env.heapEnd.toNat := hT.st.base.1.1.2.1
  have htl := top.isLt
  generalize M1.getMem (top + 18446744073709551352#64) = a at fq fms fm fhi ⊢
  have e8 : (a + 8#64).toNat = a.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlo : ∀ b : Word, b.toNat + 8 ≤ a.toNat ∨ (env.next M1).toNat ≤ b.toNat →
      ((M1.setMem a v1).setMem (a + 8#64) v2).getMem b = M1.getMem b := fun b hb => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have hS := hT.st
  refine hX.keep (by unfold Env.next; rw [hlo _ (.inr (by omega))]; exact hX.nx) ?_ fun j hj => ⟨?_, ?_⟩
  · have := hX.gr; unfold Ground at this ⊢; rw [hlo _ (.inr (by rw [etr]; omega))]; exact this
  · obtain ⟨e, -⟩ := claimW hS (o := 16) hj (by omega)
    have := hS.cl.2.1
    refine hlo _ (.inl ?_)
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, e]
    rcases fq with f0 | f0
    · omega
    · have : 48 * j + 48 ≤ 48 * c.toNat := by omega
      omega
  · obtain ⟨e, -⟩ := claimW hS (o := 24) hj (by omega)
    have := hS.cl.2.1
    refine hlo _ (.inl ?_)
    rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, e]
    rcases fq with f0 | f0
    · omega
    · have : 48 * j + 48 ≤ 48 * c.toNat := by omega
      omega

/-- **Part C, labels 416 to 439, with no abort**: from `J416B` through `from_elem` (never empty), `clone` and
    `multilinear_eval::<K>` to `J440B`. -/
theorem c2B (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needF needC needE : Nat} (hnF : 1264 + needF ≤ need) (hnC : 1264 + needC ≤ need)
    (hnE : 1264 + needE ≤ need)
    (hfe : HoldsT env p L.fromElemGlobal.idx needF (Runtime.FromElemB.FromElemPreB env)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.FromElemB.feBudget regs m) SretVecOut)
    (hcl : HoldsT env p L.clone.idx needC (Runtime.CloneB.ClonePreB env 16)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.CloneB.cloneBudget 16 regs m) SretVecOut)
    (hme : HoldsT env p L.multilinearEvalK.idx needE (Multilinear.MultilinearEvalKB.PreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + Multilinear.MultilinearEvalKB.mlkBudget)
      (Rv64mc.Spec.Whir.SretOut 24))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word}
    {La : Model.LayoutRust} {bc : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0)
    (hSB : SB5 env top regs m Ms c0 q0 rq rn La bc)
    (gJ : Goes env p i Q ret top rest regs m 880 (J440B Ms c0 q0 rq rn La)) :
    Goes env p i Q ret top rest regs m 832 (J416B Ms c0 q0 rq rn La) := by
  intro R M ⟨⟨hR, h8, c, q, l, hT, h18⟩, hPL, hlb, hXT⟩
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hT.st.base.1.2.1 hT.st.base.1.1.1).callee (by tn)
  have hend := hW.heapEnd_le
  have hst0 := hT.st.base.1.2.2.1
  have hnx0 := hT.st.base.1.1.2.1
  rw [hT.wq, hT.wl] at hXT
  rw [hT.wl] at hlb
  have hfe' := feKB (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l) (L := La)
    (n := nB5 env Ms) hfe hC hH hlim htop hal
  have hck' := ckKB (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l) (L := La)
    (n := nB5 env Ms + cFe5) hcl hC hH hlim htop hal
  have hme' := meKB (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l) (L := La)
    (n := nB5 env Ms + cFe5 + cC5) hme hC hH hlim htop hal
  have hfit : ∀ (N x c' : Nat), N ≤ nB5 env Ms + x → x + c' ≤ cT5 → N + c' ≤ env.heapEnd.toNat :=
    fun N x c' h1 h2 => fitT (by unfold nB5 at h1; exact h1) h2 hSB.nx hCB.fit
  have hX := PLift.up (And.intro hT hXT)
  have hY := PLift.up (And.intro hPL (And.intro hlb hfit))
  clear hT hXT hPL hlb hfit hSB
  rv_introT hR'
  rv_symT hp stop [880, 1472] with [hL, hlim] using [hfe', hck', hme']
  · obtain ⟨hT, hXT⟩ := hX.down
    obtain ⟨hPL, -, hfit⟩ := hY.down
    unfold FePB FeP
    refine ⟨⟨rfl, rfl, hT⟩, hXT, hPL.2.1, hfit _ 0 _ (by have := hXT.nx; omega) ?_⟩
    unfold cT5 cA5; omega
  · exfalso
    unfold FeQB at hret1_16
    have h1 := hY.down.1.1
    have e : m1.getMem (top + 18446744073709551360#64) = R .x12 := hret1_16.2.2
    rw [e] at hc
    rw [hc] at h1
    simp at h1
  all_goals unfold FeQB at hret1_16
  · exact (WalkT.fe2 (v1 := 0#64) (v2 := 0#64) hret1_16.1 hC hlim hend hc).1
  · exact (WalkT.fe2 (v1 := 0#64) (v2 := 0#64) hret1_16.1 hC hlim hend hc).2.1
  · exact (WalkT.fe2 (v1 := 0#64) (v2 := 0#64) hret1_16.1 hC hlim hend hc).2.2.1
  · exact (WalkT.fe2 (v1 := 0#64) (v2 := 0#64) hret1_16.1 hC hlim hend hc).2.2.2.1
  · exact (WalkT.fe2 hret1_16.1 hC hlim hend hc).2.2.2.2.1.st.base.1.2.2.1
  · exact (WalkT.fe2 hret1_16.1 hC hlim hend hc).2.2.2.2.1.st.base.1.1.2.1
  · obtain ⟨-, -, -, -, hT2, hn2, hb2⟩ := WalkT.fe2 (v1 := R .x24) (v2 := R .x25) hret1_16.1 hC hlim hend hc
    obtain ⟨hPL, -, hfit⟩ := hY.down
    have hX2 := xt_fe2 (v1 := R .x24) (v2 := R .x25) hret1_16.1 hret1_16.2.1 hlim hc
    have e3f0 : m1.getMem (top + 18446744073709551360#64) = R .x12 := hret1_16.2.2
    unfold CkPB CkP
    refine ⟨⟨rfl, rfl, hb2, hT2⟩, hX2, ?_, hfit _ cFe5 _ hX2.nx ?_⟩
    · rw [e3f0]; exact hPL.2.1
    · unfold cT5 cA5; omega
  · rw [(WalkT.fe2 hret1_16.1 hC hlim hend hc).2.2.2.2.2.1]; exact hret1_14.1
  · unfold CkQB CkQ at hret2_16; exact hret2_16.1.1.st.base.1.1.2.1
  · unfold CkQB CkQ at hret2_16
    have hfit := hY.down.2.2
    unfold MePB MeP
    exact ⟨⟨rfl, rfl, hret2_16.1.1, hret2_16.1.2.1, hret2_16.1.2.2⟩, hret2_16.2.1,
      hfit _ (cFe5 + cC5) _ (by have := hret2_16.2.1.nx; omega) (by unfold cT5 cA5; omega)⟩
  · have a1 := hret1_14.1
    have a2 := hret2_14.1
    rw [(WalkT.fe2 (v1 := R .x24) (v2 := R .x25) hret1_16.1 hC hlim hend hc).2.2.2.2.2.1] at a2
    omega
  · unfold MeQB MeQ at hret3_16
    unfold CkQB at hret2_16
    obtain ⟨hPL, hlb, -⟩ := hY.down
    have e3f0 : m1.getMem (top + 18446744073709551360#64) = R .x12 := hret1_16.2.2
    have e468 := hret2_16.2.2
    refine gJ _ _ ⟨⟨rfl, h8, hret3_16.1.2.2, hret3_16.1.2.1, c, q, l, hret3_16.1.1, h18⟩, ?_, ?_, ?_, ?_⟩
    · show PubLen5 La (MachineState.getMem m1 (top + 18446744073709551360#64)).toNat
      rw [e3f0]; exact hPL
    · exact hret3_16.2.2.trans e468
    · rw [hret3_16.1.1.wl]; exact hlb
    · rw [hret3_16.1.1.wq, hret3_16.1.1.wl]
      exact hret3_16.2.1.mono (by unfold cA5; omega)

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.c1B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.c1B

/-- info: 'Rv64mc.Proof.WalkB.c2B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.c2B

/-- info: 'Rv64mc.Proof.WalkB.xt_fe2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.xt_fe2
