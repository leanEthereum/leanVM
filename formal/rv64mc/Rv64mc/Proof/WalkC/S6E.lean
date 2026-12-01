/-
  Rv64mc.Proof.WalkC.S6E

  `walk`'s combined part `S6E` (template labels 524 to 541): `S6D`'s run (`s6D`) from `I524E` to `I541E`, carrying the
  separation `S7` needs of the column claims' spare capacity. `verify_keccak` is called through `vkSealedE`:
  `vkSealedC` (from F4's functional contract, `fnT_of_F4`) with F4's freshness of the openings and the claims'
  capacity word kept. At the entry, `I524E`'s `Keep5` forms give `Rob7` (`rob7_of_keep5`); at the return it is kept
  (`Rob7.keep`: the call agrees on the heap, above `top` and on `FrW`), and the openings, fresh since the call, lie
  above the claims' live buffer (`OpApart`).

  ## Main definitions

  * `VkPostE`

  ## Main results

  * `vkSealedE`, `s6E`
-/

import Rv64mc.Proof.WalkC.S541Defs
import Rv64mc.Proof.WalkC.S6

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Goes Ctx sp tr VkPre VkPost B6 row5 row5_w)
open Rv64mc.Proof.WalkW (slot lay)
open Rv64mc.Proof.WalkB (VkPreX VkPostX VkPreB VkPostB fin541B logSteps_word depth_word wB k5 cS6 cS7 cS8 cS9 cP66)
open Rv64mc.Spec.Keccak.VerifyKeccak (shapeOf)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- After `verify_keccak`, sealed: `VkPostC`, the claims' capacity word (`sp + 0x3c8`) kept, and on `Ok(openings)`
    the openings at `slot` fresh since the call. -/
@[irreducible] def VkPostE (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (sh : Model.KeccakShape) (t : Model.TState) (inst output : List E) (r : Reg → Word) (M' : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  VkPostC env ret top regs m sh t inst output r M' r' m' ∧
    m'.getMem (top + 18446744073709551320#64) = M'.getMem (top + 18446744073709551320#64) ∧
    match (Model.verifyKeccakRust sh inst output).run t with
    | some (o, _) => OpeningsFresh env M' m' (slot top) o
    | none => True

/-- **`verify_keccak`'s contract at its call** (label 540) with F4: from `VkPreC` to `VkPostE`. -/
theorem vkSealedE {p : Lprog (Op Reg) Reg} {j needK : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    (hvk : HoldsT env p j needK (Keccak.VerifyKeccakB.PreB env)
      (fun regs m r' m' => Keccak.VerifyKeccakB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Keccak.VerifyKeccakB.vkBudget regs m) Keccak.VerifyKeccakT.Out)
    (hF4 : HypF4 env p j needK)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) (sh : Model.KeccakShape) (t : Model.TState) (inst output : List E) :
    HoldsT env p j needK (VkPreC env ret top regs m sh t inst output) (VkPostE env ret top regs m sh t inst output)
      Keccak.VerifyKeccakT.Out := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr' : (tr top).toNat = top.toNat - 1112 := by tn
  have hP1 := hC.pO
  simp only [Layouts.Proof.byteSize] at hP1
  have hF' : HoldsT env p j needK (VkPreC env ret top regs m sh t inst output)
      (fun regs m r' m' => Keccak.VerifyKeccakW.PostF env t inst output regs m r' m' ∧
        VkFresh env t inst output regs m r' m') Keccak.VerifyKeccakT.Out AbortStop := by
    refine Isa.TContract.mono (hF4 t inst output) (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
      ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    unfold VkPreC at hcp
    obtain ⟨hX, hT, hs, hl1, hE, h25, hl2, -⟩ := hcp
    unfold VkPreX at hX
    obtain ⟨hv, -⟩ := hX
    unfold VkPreB at hv
    obtain ⟨hv, -, -, -, -, -, hd2, -⟩ := hv
    unfold VkPre at hv
    obtain ⟨e2, e10, e11, s1, s2, hB, -⟩ := hv
    have hnm : (env.next m).toNat ≤ (env.next M').toNat := hB.1.1.1
    refine ⟨?_, ?_, ?_, hs, hl1, hE, h25, hl2, hd2⟩
    · unfold Keccak.VerifyKeccakT.PreT
      rw [e2, e10, e11]
      refine ⟨hB.2.1, hB.2.2.1, .inr ⟨by omega, by omega⟩, by rw [es]; omega, ⟨.inr (by rw [es, hsp]; omega),
        by omega⟩, by unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Transcript.byteSize]
                      rw [es, etr']; omega,
        by rw [hB.2.2.2]; unfold Rv64mc.Spec.Transcript.Apart; simp only [Layouts.Proof.byteSize]; rw [es]
           rcases hP1.1 with h | h <;> omega, s1, s2⟩
    · rw [e11]; exact hT
    · unfold NextScalar.SlotArgs ProofSafe proofAddr InFrame Apart Env.Live
      rw [e2, e10, e11, hB.2.2.2]
      simp only [Layouts.Proof.byteSize, Layouts.Transcript.byteSize, Layouts.ResultKeccakOpenings.byteSize]
      rw [hsp, es, etr']
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, by omega, ?_⟩
      · rcases hP1.1 with h | h
        · exact .inl (by omega)
        · exact .inr (by omega)
      · rcases hP1.1 with h | h <;> omega
  have hG : HoldsT env p j needK (VkPreC env ret top regs m sh t inst output)
      (fun _ M' _ m' => m'.getMem (top + 18446744073709551320#64) = M'.getMem (top + 18446744073709551320#64) ∧
        match (Model.verifyKeccakRust sh inst output).run t with
        | some (o, _) => OpeningsFresh env M' m' (slot top) o
        | none => True) Keccak.VerifyKeccakT.Out AbortStop := by
    refine Isa.TContract.mono hF' (fun _ _ _ _ h => h)
      (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ⟨⟨ha, hf, hst, ?_⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)
    have he2 := hpre.1.1.2
    have hcp := hpre.1.2.2.2.2.1
    unfold VkPreC at hcp
    obtain ⟨hX, -, -, -, -, -, -, hsh⟩ := hcp
    unfold VkPreX at hX
    obtain ⟨hv, -⟩ := hX
    unfold VkPreB at hv
    obtain ⟨hv, -⟩ := hv
    unfold VkPre at hv
    obtain ⟨e2, e10, e11, -, -, -, -⟩ := hv
    have e2' : top' = sp top := he2.symm.trans e2
    subst e2'
    refine ⟨?_, ?_⟩
    · have eh : (top + 18446744073709551320#64).toNat = top.toNat - 296 := by tn
      have e336 : (tr top + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = top.toNat - 776 := by
        simp only [Layouts.Transcript.stream_offset]; rw [toNat_add_ofNat (by omega)]; omega
      refine hf.getMem_above (by omega) (by rw [hsp, eh]; omega) fun ho => ?_
      unfold Keccak.VerifyKeccakT.Out at ho
      rw [e10, e11] at ho
      rcases ho with h | h | h
      · unfold InRange at h; rw [es, eh] at h; omega
      · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; rw [etr', eh] at h; omega
      · have := congrArg BitVec.toNat h; rw [eh, e336] at this; omega
    · have hfr := hP.2
      unfold VkFresh at hfr
      subst hsh
      rw [e10] at hfr
      exact hfr
  exact Isa.TContract.mono ((vkSealedC hvk (fnT_of_F4 hF4) hC hlim htop hal sh t inst output).and_post hG)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ⟨⟨ha, hf, hst, by unfold VkPostE; exact hP⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)

/-- **`S6E`**: from `I524E`, `verify_keccak` with F4, to `I541E`. -/
theorem s6E (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK : Nat} (hnK : 1264 + needK ≤ need)
    (hvk : HoldsT env p L.verifyKeccak.idx needK (Keccak.VerifyKeccakB.PreB env)
      (fun regs m r' m' => Keccak.VerifyKeccakB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Keccak.VerifyKeccakB.vkBudget regs m) Keccak.VerifyKeccakT.Out)
    (hF4 : HypF4 env p L.verifyKeccak.idx needK) :
    PartC env p i need 1048 I524E [(1082, I541E), (384, X192C)] := by
  intro bc pi pf Q ret top rest regs m hstk hal hW hx2 hC hCB hAl hF houts R M hI
  have g541 : Goes env p i Q ret top rest regs m 1082 (I541E bc pi pf) := houts (1082, I541E) (by simp)
  clear houts hAl hF
  obtain ⟨⟨hI, h0, hH, hHB⟩, g, bus, claims, evs, tk, ⟨hRun, hTA⟩, hGh, hCS, hFK, hEv⟩ := hI
  have hFr := hFK M Keep5.refl
  have hCC := hCS.self
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hIB := hI
  obtain ⟨⟨⟨hR, hR8, hB, hO⟩, hLS, hW3, hCl, h22, hRows, h13, h70⟩, hTB, hLM⟩ := hI
  have hfit : (env.next M).toNat + cS6 ≤ env.heapEnd.toNat := by
    have f1 := hTB.2.2
    have f2 := hCB.fit
    have ew : wB = k5 + cS6 + cS7 + cS8 + cS9 + cP66 := rfl
    rw [ew] at f2
    linarith
  obtain ⟨l, bc', hBL, hOk, -, -, -, hRW⟩ := hLM
  have hn6 : (M.getMem (top + 18446744073709550392#64)).toNat = 6 := hRW.1
  have h92 : (M.getMem (M.getMem (top + 18446744073709550400#64) + 280#64)).toNat = 92 := by
    have := (hRW.2 5 (by decide)).2.1
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
    exact this
  obtain ⟨hls, h30⟩ := logSteps_word hBL hOk
  have hd := depth_word hBL hOk
  obtain ⟨lm, hbl⟩ := hGh.1
  obtain ⟨hdep, hls64⟩ := buildLayoutRust_keccak hbl
  have hsh := shape_words hFr.1 hls64 (by rw [hdep]; decide)
  obtain ⟨pv, hpv, hl92, hs1, hl1, he2, hl2⟩ := row5F hEv hn6 h92
  have hrun := runEq_kKec hRun hpv hl92
  clear hRun hEv hpv hbl
  obtain ⟨lmw, hLW⟩ := hLS.1
  have hbcw : M.getMem (lay top + 144#64) = regs .x11 := hLW.2.2.2.2.2.2.1
  clear hLW
  have hvk' := vkSealedE (ret := ret) hvk hF4 hC hlim htop hal g.layout.keccak tk pv.1 ((pv.2.drop 40).take 25)
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hlay := env.layout
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
  have hRob := rob7_of_keep5 hlim (by omega) hCS hFK hbcw hC.bc.2.1
    ⟨hC.bc.2.2.1.1.imp_left fun h => le_trans h hnm, hC.bc.2.2.1.2⟩
  have hhi : (M.getMem (top + 18446744073709551328#64)).toNat + 48 * (M.getMem (top + 18446744073709551320#64)).toNat
      ≤ (env.next M).toNat := by
    have hle := hCl.2.1
    have hl0 : (M.getMem (top + 18446744073709551336#64)).toNat ≠ 0 := fun e =>
      h0 (BitVec.eq_of_toNat_eq (by simpa using e))
    rcases hCl.1 with hc0 | ⟨-, hlv, -⟩
    · omega
    · unfold Env.Live at hlv; omega
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hB6 : B6 env ret top regs m M := ⟨hB, hO, hLS, hW3, hCl, h70⟩
  have h5 := PLift.up fun hc => row5_w hRows h13 hc hW'
  have hX := PLift.up (And.intro hB6 (And.intro hRows (And.intro hTB (And.intro hfit (And.intro hls
    (And.intro hd (And.intro h0 (And.intro hH hHB))))))))
  have hY := PLift.up (And.intro hTA (And.intro hs1 (And.intro hl1 (And.intro he2 (And.intro hl2
    (And.intro hsh hl92))))))
  have hZ := PLift.up (And.intro hrun (And.intro hGh (And.intro hFr (And.intro hCC (And.intro hbcw
    (And.intro hnm (And.intro hRob hhi)))))))
  replace hC := fun (_ : True) => hC
  replace hIB := fun (_ : True) => hIB
  clear hB hO hLS hW3 hCl h70 hB6 hRows hTB hfit hls hd hBL hOk hRW hCB h0 hH hHB hTA hs1 hl1 he2 hl2 hsh hrun hGh
    hFr hCC hbcw hnm hdep hls64 hl92 hCS hFK hRob hhi
  rv_introT hR'
  rv_symT hp stop [1082, 1496, 1518] with [hL, hlim] using [hvk']
  -- `evaluations[OP_KECCAK]`: six rows
  · exfalso; have := BitVec.le_def.1 hc; rw [h13] at this; simp only [BitVec.toNat_ofNat] at this; omega
  · exact (h5.down (by assumption)).2.2.2.1
  · exact (h5.down (by assumption)).2.2.2.2
  -- `values[40..65]`: `92` values
  · exfalso; have := BitVec.le_def.1 hc; simp only [BitVec.toNat_ofNat] at this; omega
  · exact (h5.down (by assumption)).1.1
  · exact (h5.down (by assumption)).1.2
  · exact (h5.down (by assumption)).2.1.1
  · exact (h5.down (by assumption)).2.1.2
  · exact (h5.down (by assumption)).2.2.1.1
  · exact (h5.down (by assumption)).2.2.1.2
  · obtain ⟨hB6, hRows, hTB, hfit, hls, hd, h0, hH, hHB⟩ := hX.down
    rw [h13] at hc_1
    obtain ⟨v1, v2⟩ := row5 hRows (BitVec.lt_def.1 hc_1)
    have o1 := Rv64mc.Proof.Keccak.VerifyKeccakT.vecOk_of v1
    have o2 := Rv64mc.Proof.Keccak.VerifyKeccakT.vecOk_of v2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at o1 o2
    have hl := BitVec.lt_def.1 hc
    simp only [BitVec.toNat_ofNat] at hl
    unfold VkPreC
    refine ⟨?_, ?_⟩
    · unfold VkPreX
      refine ⟨?_, h0, hH, hHB⟩
      unfold VkPreB
      refine ⟨?_, hTB.1, hTB.2.1, rfl, ?_, ?_, ?_, hfit⟩
      rotate_left
      · show (M.getMem (top + 18446744073709551040#64)).toNat ≤ 30
        rw [hls]; exact h30
      · show 8 < (M.getMem (top + 18446744073709551048#64)).toNat
        rw [hd]; decide
      · show (M.getMem (top + 18446744073709551048#64)).toNat ≤ 12
        rw [hd]
      unfold VkPre
      refine ⟨rfl, rfl, rfl, Multilinear.OwnSliceT.OwnSlice.of_bufT o1.1 o1.2.1 hnx, ?_, hB6⟩
      have s2 := ((Multilinear.OwnSliceT.OwnSlice.of_bufT (top := top + 18446744073709550352#64) o2.1 o2.2.1
        hnx).drop (k := 40) (by omega)).take (k := 25) (by omega)
      rw [show (640#64 : Word) = BitVec.ofNat 64 (16 * 40) from rfl]
      exact s2
    · obtain ⟨hTA, hs1, hl1, he2, hl2, hsh, hl92⟩ := hY.down
      exact ⟨hTA, hs1, hl1, he2, by simp [hl92], hl2, hsh⟩
  · unfold VkPostE at hret1_16
    obtain ⟨hPC, hcap, hfr⟩ := hret1_16
    unfold VkPostC at hPC
    obtain ⟨hPX, hFW, hA, hRes⟩ := hPC
    unfold VkPostX at hPX
    obtain ⟨hP, b0, bH, bHB⟩ := hPX
    have hfin := fin541B hlim (hC trivial) (hIB trivial) hP
    unfold VkPostB at hP
    obtain ⟨hv, -, -, -, -, -, -, k328, -⟩ := hP
    unfold VkPost at hv
    obtain ⟨⟨bB, bO, bL, b3, bC, b70⟩, k3d8, bres⟩ := hv
    obtain ⟨hrun, hGh, hFr, hCC, hbcw, hnm, hRob, hhi⟩ := hZ.down
    refine g541 _ _ ⟨⟨⟨⟨⟨rfl, hR8, bB, bO⟩, bL, b3, bC, h22.trans k3d8.symm, bres, b70⟩, hfin⟩, b0, bH, bHB⟩, ?_⟩
    have hb := (hC trivial).bc
    have hFr' := frF_keep hFr hA hFW (by omega) (by omega) hbcw hb.2.1
      ⟨hb.2.2.1.1.imp_left fun h => le_trans h hnm, hb.2.2.1.2⟩
    have hCC' := WalkW.cCs_keep ⟨hA.next, hA.below⟩ hCC
    rw [← k328, ← k3d8] at hCC'
    unfold VkRes at hRes
    cases hres : (Model.verifyKeccakRust g.layout.keccak pv.1 ((pv.2.drop 40).take 25)).run tk with
    | none =>
      rw [hres] at hRes
      exact .inr ⟨runNone_kKec hrun hres, hRes⟩
    | some ot =>
      obtain ⟨o, t'⟩ := ot
      rw [hres] at hRes
      refine .inl ⟨g, bus, claims, o, tk.streamOffset, t', ⟨hrun.bind_some hres, hRes.2⟩, hGh, hFr', hCC', hRes.1,
        ?_, ?_⟩
      · rw [hcap, k328, k3d8]
        exact hRob.keep ⟨hA.next, bB.1.1.2.1, fun b hb _ => hA.below b hb, hA.above, hFW⟩
      · rw [hcap, k328]
        simp only [hres] at hfr
        unfold OpeningsFresh at hfr
        obtain ⟨f1, f2, f3⟩ := hfr
        have bap : ∀ {X : MachineState} a n, FreshOr env M X a n → BufApart X a n
            (M.getMem (top + 18446744073709551328#64)).toNat
            ((M.getMem (top + 18446744073709551328#64)).toNat +
              48 * (M.getMem (top + 18446744073709551320#64)).toNat) :=
          fun a n h =>
          h.imp_right fun h => .inr (by unfold Env.Fresh at h; omega)
        unfold OpApart
        refine ⟨bap _ _ f1, bap _ _ f2, ?_⟩
        revert f3
        cases o.outputs with
        | none => intro _; trivial
        | some pw => intro f3; exact bap _ _ f3

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.vkSealedE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.vkSealedE

/-- info: 'Rv64mc.Proof.WalkC.s6E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s6E
