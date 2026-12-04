/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PAAx

  **V-AA of `verify_layer`** (`GAA`, labels 1267 to 1350): the first `sumcheck`'s `Err` forwarded (to 1487); the
  second `sumcheck` (`[None; 11]` from the static data), its `Err` forwarded (to 1497); `next_scalars(3)`, its `Err`
  forwarded (to 1508); the two `eq_kernel`s of the local point's halves; on an unchecked transcript straight to
  `sample` (1589); else `Zip::new` and closure 3's `E::sum`, to its return (1351). The transcript is kept by T's
  announced `TranscriptAtH.keep` (`TrKeepT`).

  The part is cut after each heap callee: `A1282` (the second `sumcheck`'s return), `A1298` (`next_scalars(3)`'s),
  `A1312` and `A1317` (the two kernels' returns).

  ## Main definitions

  * `Pfx`, `A1282`, `A1298`, `Lyr`, `A1312`, `A1317`, `A1332`, `A1346`, `st4`, `st5`, `st6`, `EkWo`

  ## Main results

  * the Model's side: `vl_none_sc1`, `not_vlFail_sc1`, `vl_none_sc2`, `not_vlFail_sc2`, `vlFail_sc2`,
    `vl_none_ns3`, `not_vlFail_ns3`, `vlFail_ns3`
  * `aa0` (1267 to 1487), `aa1` (to 1282), `aa2err`, `aa2` (to 1298 or 1497), `aa3err`, `aa3` (to 1312 or 1508),
    `aa4` (to 1317), `aa5a` (to 1332 or 1589), `aa5b1` (to 1346), `aa5b2` (to 1351), `aa2_all`, `aa3_all`
  * `gAA_nb`: `GAA` where the second `sumcheck`'s static `None`s end below the stack limit (`nones`; `GAA` itself
    lacks that environment fact)
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PA
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PAB
import Rv64mc.Model.Complete.Invariant

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap

/-! ## The Model's side: the three `Err`s and the two panics -/

section Model

variable {shape : Model.KeccakShape} {step : Nat} {c : KeccakClaim} {t t1 tg t2 t3 t4 : Model.TState}
  {product point lp : List E} {s v1 v2 : E}

/-- **The first `sumcheck` failing fails the layer.** -/
theorem vl_none_sc1 (hns : (Model.TM.nextScalars 47).run t = some (product, t1))
    (hpc : (vlCheck1 shape step c product).run t1 = some ((), t1))
    (hg : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = some ((), tg))
    (hs : Model.TM.sample.run tg = some (s, t2))
    (h1 : (Model.TM.sumcheck (Model.polyEvalRust product s) 3 (c.point.map some)).run t2 = none) :
    (Model.verifyLayerRust shape step c).run t = none := by
  simp only [vlCheck1] at hpc
  simp only [Model.verifyLayerRust, StateT.run_bind, hns, Option.bind_eq_bind]
  simp only [Option.bind, hpc, hg, hs, h1]

/-- **The first `sumcheck` failing without its panic is no panic of the layer.** -/
theorem not_vlFail_sc1 (hns : (Model.TM.nextScalars 47).run t = some (product, t1))
    (hpc : (vlCheck1 shape step c product).run t1 = some ((), t1))
    (hg : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = some ((), tg))
    (hs : Model.TM.sample.run tg = some (s, t2))
    (h1 : (Model.TM.sumcheck (Model.polyEvalRust product s) 3 (c.point.map some)).run t2 = none)
    (hf : ¬ sumcheckFail 3 (c.point.map some) ([], Model.polyEvalRust product s) t2) : ¬ vlFail shape step c t := by
  rintro (hf' | ⟨product', t1', h1', t2', hc1, hgf | ⟨t3', hg3, s', t4', hs4,
      hf' | ⟨point', v1', t5', hsc1, -⟩⟩⟩)
  · exact nextScalars_ok_not_fail 47 hns hf'
  all_goals rw [hns, Option.some.injEq, Prod.mk.injEq] at h1'; obtain ⟨rfl, rfl⟩ := h1'
  all_goals rw [hpc, Option.some.injEq, Prod.mk.injEq] at hc1; obtain ⟨-, rfl⟩ := hc1
  · exact grindCheck_ok_not_fail hg hgf
  all_goals rw [hg, Option.some.injEq, Prod.mk.injEq] at hg3; obtain ⟨-, rfl⟩ := hg3
  all_goals rw [hs, Option.some.injEq, Prod.mk.injEq] at hs4; obtain ⟨rfl, rfl⟩ := hs4
  · exact hf hf'
  · rw [h1] at hsc1; cases hsc1

/-- **The second `sumcheck` failing fails the layer.** -/
theorem vl_none_sc2 (hns : (Model.TM.nextScalars 47).run t = some (product, t1))
    (hpc : (vlCheck1 shape step c product).run t1 = some ((), t1))
    (hg : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = some ((), tg))
    (hs : Model.TM.sample.run tg = some (s, t2))
    (h1 : (Model.TM.sumcheck (Model.polyEvalRust product s) 3 (c.point.map some)).run t2 = some ((point, v1), t3))
    (h2 : (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 = none) :
    (Model.verifyLayerRust shape step c).run t = none := by
  simp only [vlCheck1] at hpc
  simp only [Model.verifyLayerRust, StateT.run_bind, hns, Option.bind_eq_bind]
  simp only [Option.bind, hpc, hg, hs, h1, h2]

/-- **The second `sumcheck` failing without its panic is no panic of the layer.** -/
theorem not_vlFail_sc2 (hns : (Model.TM.nextScalars 47).run t = some (product, t1))
    (hpc : (vlCheck1 shape step c product).run t1 = some ((), t1))
    (hg : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = some ((), tg))
    (hs : Model.TM.sample.run tg = some (s, t2))
    (h1 : (Model.TM.sumcheck (Model.polyEvalRust product s) 3 (c.point.map some)).run t2 = some ((point, v1), t3))
    (h2 : (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 = none)
    (hf : ¬ sumcheckFail 4 (List.replicate 11 none) ([], v1) t3) : ¬ vlFail shape step c t := by
  rintro (hf' | ⟨product', t1', h1', t2', hc1, hgf | ⟨t3', hg3, s', t4', hs4, hf' | ⟨point', v1', t5', hsc1,
    hf' | ⟨lp', v2', t6', hsc2, -⟩⟩⟩⟩)
  · exact nextScalars_ok_not_fail 47 hns hf'
  all_goals rw [hns, Option.some.injEq, Prod.mk.injEq] at h1'; obtain ⟨rfl, rfl⟩ := h1'
  all_goals rw [hpc, Option.some.injEq, Prod.mk.injEq] at hc1; obtain ⟨-, rfl⟩ := hc1
  · exact grindCheck_ok_not_fail hg hgf
  all_goals rw [hg, Option.some.injEq, Prod.mk.injEq] at hg3; obtain ⟨-, rfl⟩ := hg3
  all_goals rw [hs, Option.some.injEq, Prod.mk.injEq] at hs4; obtain ⟨rfl, rfl⟩ := hs4
  · exact sumcheck_ok_not_fail _ _ _ _ h1 hf'
  all_goals rw [h1, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hsc1; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsc1
  · exact hf hf'
  · rw [h2] at hsc2; cases hsc2

/-- **The second `sumcheck`'s panic is the layer's.** -/
theorem vlFail_sc2 (hns : (Model.TM.nextScalars 47).run t = some (product, t1))
    (hpc : (vlCheck1 shape step c product).run t1 = some ((), t1))
    (hg : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = some ((), tg))
    (hs : Model.TM.sample.run tg = some (s, t2))
    (h1 : (Model.TM.sumcheck (Model.polyEvalRust product s) 3 (c.point.map some)).run t2 = some ((point, v1), t3))
    (hf : sumcheckFail 4 (List.replicate 11 none) ([], v1) t3) : vlFail shape step c t :=
  Or.inr ⟨product, t1, hns, t1, hpc, Or.inr ⟨tg, hg, s, t2, hs, Or.inr ⟨point, v1, t3, h1, Or.inl hf⟩⟩⟩

/-- **`next_scalars(3)` failing fails the layer.** -/
theorem vl_none_ns3 (hns : (Model.TM.nextScalars 47).run t = some (product, t1))
    (hpc : (vlCheck1 shape step c product).run t1 = some ((), t1))
    (hg : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = some ((), tg))
    (hs : Model.TM.sample.run tg = some (s, t2))
    (h1 : (Model.TM.sumcheck (Model.polyEvalRust product s) 3 (c.point.map some)).run t2 = some ((point, v1), t3))
    (h2 : (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 = some ((lp, v2), t4))
    (h3 : (Model.TM.nextScalars 3).run t4 = none) :
    (Model.verifyLayerRust shape step c).run t = none := by
  simp only [vlCheck1] at hpc
  simp only [Model.verifyLayerRust, StateT.run_bind, hns, Option.bind_eq_bind]
  simp only [Option.bind, hpc, hg, hs, h1, h2, h3]

/-- **`next_scalars(3)` failing without its panic is no panic of the layer.** -/
theorem not_vlFail_ns3 (hns : (Model.TM.nextScalars 47).run t = some (product, t1))
    (hpc : (vlCheck1 shape step c product).run t1 = some ((), t1))
    (hg : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = some ((), tg))
    (hs : Model.TM.sample.run tg = some (s, t2))
    (h1 : (Model.TM.sumcheck (Model.polyEvalRust product s) 3 (c.point.map some)).run t2 = some ((point, v1), t3))
    (h2 : (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 = some ((lp, v2), t4))
    (h3 : (Model.TM.nextScalars 3).run t4 = none) (hf : ¬ nextScalarsFail 3 t4) : ¬ vlFail shape step c t := by
  rintro (hf' | ⟨product', t1', h1', t2', hc1, hgf | ⟨t3', hg3, s', t4', hs4, hf' | ⟨point', v1', t5', hsc1,
    hf' | ⟨lp', v2', t6', hsc2, hf' | ⟨ts', t7', hn3, -⟩⟩⟩⟩⟩)
  · exact nextScalars_ok_not_fail 47 hns hf'
  all_goals rw [hns, Option.some.injEq, Prod.mk.injEq] at h1'; obtain ⟨rfl, rfl⟩ := h1'
  all_goals rw [hpc, Option.some.injEq, Prod.mk.injEq] at hc1; obtain ⟨-, rfl⟩ := hc1
  · exact grindCheck_ok_not_fail hg hgf
  all_goals rw [hg, Option.some.injEq, Prod.mk.injEq] at hg3; obtain ⟨-, rfl⟩ := hg3
  all_goals rw [hs, Option.some.injEq, Prod.mk.injEq] at hs4; obtain ⟨rfl, rfl⟩ := hs4
  · exact sumcheck_ok_not_fail _ _ _ _ h1 hf'
  all_goals rw [h1, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hsc1; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsc1
  · exact sumcheck_ok_not_fail _ _ _ _ h2 hf'
  all_goals rw [h2, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hsc2; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsc2
  · exact hf hf'
  · rw [h3] at hn3; cases hn3

/-- **`next_scalars(3)`'s panic is the layer's.** -/
theorem vlFail_ns3 (hns : (Model.TM.nextScalars 47).run t = some (product, t1))
    (hpc : (vlCheck1 shape step c product).run t1 = some ((), t1))
    (hg : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = some ((), tg))
    (hs : Model.TM.sample.run tg = some (s, t2))
    (h1 : (Model.TM.sumcheck (Model.polyEvalRust product s) 3 (c.point.map some)).run t2 = some ((point, v1), t3))
    (h2 : (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 = some ((lp, v2), t4))
    (hf : nextScalarsFail 3 t4) : vlFail shape step c t :=
  Or.inr ⟨product, t1, hns, t1, hpc, Or.inr ⟨tg, hg, s, t2, hs, Or.inr ⟨point, v1, t3, h1,
    Or.inr ⟨lp, v2, t4, h2, Or.inl hf⟩⟩⟩⟩

end Model

/-! ## V-AA, the first `sumcheck`'s `Err` (labels 1267 to 1271) -/

set_option rv_sym.heap true in
/-- **The first `sumcheck`'s `Err`** (labels 1267 to 1271): to its forwarding at 1487. -/
theorem aa0 {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E} {t2 : Model.TState}
    {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {r : Reg → Word} {M : MachineState}
    (hMid : Mid V product t1 pcap pptr bP s t2 mptr bM M) (hbE : BufH eptr (24 * V.c.point.length) bE)
    (s210 : M.getMem (V.sl 0x210) = eptr) (s238 : M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length)
    (hB : Base V (bP ++ bM ++ bE) (spentZ V) r M) (s2b0 : M.getMem (V.sl 0x2b0) = 0xffffffffffffffff#64)
    (hrun : (Model.TM.sumcheck (Model.polyEvalRust product s) 3 (V.c.point.map some)).run t2 = none)
    (hnf : ¬ sumcheckFail 3 (V.c.point.map some) ([], Model.polyEvalRust product s) t2)
    (hk : ∀ r' M', C1487 V r' M' → At V 2974 r' M') : At V 2534 r M := by
  have hp := hO.hp
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hal : V.sp.toNat % 16 = 0 := by omega
  have s2b0' : M.getMem (V.sp + 688#64) = 0xffffffffffffffff#64 := s2b0
  obtain ⟨hPr, hPC, hSm, ⟨⟨-, -, hbuf, -, -, s8, s10⟩, s38⟩, -, -, s48, -, s50, s58⟩ := hMid
  obtain ⟨tg, hg, hsm⟩ := hSm
  have hR := hB.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [2974, 2544]
  · refine hk _ _ ⟨bP, bM, bE, pcap, pptr, eptr, ⟨vl_none_sc1 hPr.1 hPC hg hsm hrun,
      not_vlFail_sc1 hPr.1 hPC hg hsm hrun hnf, ⟨Tactic.rf_get_x2 .., hB.2⟩, s48⟩, ?_, s50, s58, s8, s10,
      ⟨mptr, s38, hbuf⟩, hbE, s210, s238, Tactic.rf_get_x22 ..⟩
    have h := hPr.2.2.1
    simpa only [GenF.Layouts.E.byteSize] using h
  · exact absurd s2b0' hc

/-! ## What holds from label 1267 to 1351 -/

/-- **The state from label 1267 on** besides the layer's buffers: `Mid`, `equalities`' buffer and slot, the point's
length at `0x238`, `kappa`'s inputs in the frame and the callee-saved registers. -/
def Pfx (V : Ent) (product : List E) (t1 : Model.TState) (pcap : Nat) (pptr : Word) (bP : List Hole) (s : E)
    (t2 : Model.TState) (mptr : Word) (bM : List Hole) (eptr : Word) (bE : List Hole) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Mid V product t1 pcap pptr bP s t2 mptr bM M ∧ BufH eptr (24 * V.c.point.length) bE ∧
    M.getMem (V.sl 0x210) = eptr ∧ M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length ∧
    KSl V s kappaSlots M ∧ KRg s kappaRegs r

/-- **`Pfx` is kept** where its slots (below `0x68`, and from `0x188` to `0x268`), the product's and `mu`'s blocks
and `kappa`'s registers are. -/
theorem Pfx.keep {V : Ent} {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole}
    {s : E} {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} (hP : Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M)
    (hsk : ∀ off, off < 0x68 ∨ 0x188 ≤ off ∧ off < 0x268 → M'.getMem (V.sl off) = M.getMem (V.sl off))
    (hbk : ∀ d ∈ bP ++ bM, ∀ a : Word, d.Mem a.toNat → M'.getMem a = M.getMem a)
    (hKR : ∀ q ∈ kappaRegs, r' q.1 = r q.1) : Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r' M' := by
  obtain ⟨hMid, hbE, s210, s238, hKS, hKR0⟩ := hP
  refine ⟨mid_keep hMid (fun off ho => hsk off (.inl (by omega))) hbk, hbE,
    (hsk _ (.inr ⟨by decide, by decide⟩)).trans s210, (hsk _ (.inr ⟨by decide, by decide⟩)).trans s238,
    fun q hq => ?_, fun q hq => (hKR q hq).trans (hKR0 q hq)⟩
  have hq1 : 0x188 ≤ q.1 ∧ q.1 < 0x268 := by revert hq; generalize q = q'; revert q'; decide
  rw [hsk _ (.inr hq1)]; exact hKS q hq

/-- **The second `sumcheck`'s eleven `None`s** at the link's address in the static data: readable below the stack
limit (given that its 264 bytes end there), off the heap, apart from the transcript, aligned, each tag `None`'s. -/
theorem nones {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {M : MachineState} (hS : V.env.Static M)
    (hNB : L.d_c264_44b8aa4d.addr.toNat + 264 ≤ V.env.stackLimit.toNat) (live : List Hole) :
    InputOk V.env live V.sp V.tr L.d_c264_44b8aa4d.addr
        (GenF.Layouts.OptionE.byteSize * (List.replicate 11 (none : Option E)).length) ∧
      ((List.replicate 11 (none : Option E)) = [] ∨ L.d_c264_44b8aa4d.addr.toNat % 8 = 0) ∧
      ∀ k (h : k < (List.replicate 11 (none : Option E)).length),
        OptEAtH M (L.d_c264_44b8aa4d.addr + BitVec.ofNat 64 (GenF.Layouts.OptionE.byteSize * k))
          ((List.replicate 11 (none : Option E))[k].map Model.limbs) := by
  have hd := hO.data.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hw : TV.d_c264_44b8aa4d_words = List.replicate 33 0#64 := by decide
  have q0 := hO.pre.2.data_ok _ (hd 0 (by rw [hw]; decide))
  simp only [Nat.mul_zero, BitVec.add_zero] at q0
  have i0 := data_in_static hS (hd 0 (by rw [hw]; decide))
  simp only [Nat.mul_zero, BitVec.add_zero] at i0
  have i32 := data_in_static hS (hd 32 (by rw [hw]; decide))
  rw [toNat_add_ofNat (by have := inWindow_iff.1 q0.1; omega)] at i32
  have hlay := V.env.layout
  have hok := V.env.alloc_ok
  have htt := tr_top hO
  have hfr := hO.frame
  have hsl := hO.pre.2.stackLimit_ge
  have hae := hO.hae
  have w0 := inWindow_iff.1 q0.1
  have htop : V.env.alloc.top = 0x78000000 := by rw [hae]; rfl
  simp only [List.length_replicate, GenF.Layouts.OptionE.byteSize, Nat.reduceMul]
  refine ⟨⟨.inr ⟨?_, .inl (by omega)⟩, .inr (.inl ⟨.inr (by omega), ?_⟩), .inr (.inl (by
    simp only [Ent.tr] at htt ⊢; omega))⟩, .inr q0.2, fun k hk => ?_⟩
  · rw [show L.d_c264_44b8aa4d.addr.toNat / 8 * 8 = L.d_c264_44b8aa4d.addr.toNat by omega,
      show (L.d_c264_44b8aa4d.addr.toNat + 264 + 7) / 8 * 8 - L.d_c264_44b8aa4d.addr.toNat = 264 by omega,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, inWindow_iff]
    omega
  · have h5 := hok.2.2.2.2
    rw [hae] at h5 ⊢
    simp only [AllocEnv.image] at h5 ⊢
    omega
  · simp only [List.getElem_replicate, Option.map_none, OptEAtH, GenF.Layouts.OptionE.tagOffset,
      GenF.Layouts.OptionE.None.tag, BitVec.add_zero]
    have e := V.env.static_data M hS _ (hd (3 * k) (by rw [hw, List.length_replicate]; omega))
    simp only [hw, List.getElem_replicate] at e
    rw [show 24 * k = 8 * (3 * k) by ring]
    exact e

/-! ## V-AA, the second `sumcheck` (labels 1267 to 1281) -/

/-- **Label 1282, the second `sumcheck`'s return**: the first one's point in `x23` (capacity), `x24` (pointer),
`x25` (length), `x22 = -1`; where `Ok`, `local`'s vector at the scratch slot (block `bL`) and `v2` at `0x2c8`, the
transcript at `t4`; where `Err`, its niche. -/
def A1282 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 bPt,
    Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M ∧ r .x20 = V.tr ∧ Sc1 product s t2 point v1 t3 V.c ∧
    EBuf M (r .x24) (r .x23).toNat point bPt ∧ r .x25 = BitVec.ofNat 64 point.length ∧
    r .x22 = 0xffffffffffffffff#64 ∧
    match (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 with
    | some ((lp, v2), t4) => ∃ bL, Base V (bP ++ bM ++ bE ++ bPt ++ bL)
          (spentZ V + scD V.c.point.length + scD 11) r M ∧ Tr V (bP ++ bM ++ bE ++ bPt ++ bL) t4 M ∧
        EVecAtH M (V.sl 0x2b0) (lp.map Model.limbs) bL ∧ EAtH M (V.sl 0x2c8) (Model.limbs v2)
    | none => Base V (bP ++ bM ++ bE ++ bPt) (spentZ V + scD V.c.point.length) r M ∧
        M.getMem (V.sl 0x2b0) = 0xffffffffffffffff#64 ∧ ¬ sumcheckFail 4 (List.replicate 11 none) ([], v1) t3

/-- **What a transcript callee entered at a cut keeps**: the cut's blocks' words, the frame outside its slot, the
saved registers; `Base` with its new blocks and drift where it returns. -/
theorem tcall_keep {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r : Reg → Word} {M m1 : MachineState} (hB : Base V bs spent r M) {n : Nat}
    (hn : n ≤ 0x30) (hF : FrameW (CallW V (bs ++ V.live) n M) M m1) :
    (∀ off, off < 0x4e0 → (off + 8 ≤ 0x2b0 ∨ 0x2b0 + n ≤ off) →
        m1.getMem (V.sl off) = M.getMem (V.sl off)) ∧
      (∀ d ∈ bs ++ V.live, ∀ a : Word, d.Mem a.toNat → m1.getMem a = M.getMem a) ∧ Saved V m1 ∧
      ∀ {g' : LHeap} {live' : List Hole} {bufs : List Hole} {D : Nat} {r' : Reg → Word},
        AllocAt V.env.alloc m1 g' live' → PostRel (bs ++ V.live) [] (V.τ + spent) D live' →
        live'.Perm (bufs ++ (bs ++ V.live)) → (∀ b ∈ bufs, b ∉ bs ++ V.live) → V.env.Static m1 →
        m1.code = M.code → r' .x2 = V.sp → Base V (bs ++ bufs) (spent + D) r' m1 := by
  have hH := hB.2.2.2.2.2
  have hlvb : ∀ d ∈ bs ++ V.live, d.addr + d.size ≤ 0x78000000 := fun d hd => by
    rcases List.mem_append.1 hd with hd | hd
    · exact (own_block hO hH hd).2.1
    · exact (live_block hO hH hd).2.1
  obtain ⟨hsk, hbk, hOW, hOL⟩ := callW_facts hO hlvb hn hF
  have hsv : Saved V m1 := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (by omega)]; exact hB.2.1 k hk
  exact ⟨hsk, hbk, hsv, fun hA' hr hp hfr hS hc h2 =>
    base_call hO hB (regs := fun _ => V.sp) rfl hA' hr hp hfr hF hOW hOL hsv hS hc h2⟩

/-- **Label 1282 from the second `sumcheck`'s return**: `C1267`'s `Ok` facts at `M`, the callee's frame, heap post
and Model post. -/
theorem aa1_post {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E} {t2 : Model.TState}
    {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E} {t3 : Model.TState}
    {bPt : List Hole} {r r' : Reg → Word} {M m1 : MachineState}
    (hP : Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M) (hSc1 : Sc1 product s t2 point v1 t3 V.c)
    (hB : Base V (bP ++ bM ++ bE ++ bPt) (spentZ V + scD V.c.point.length) r M)
    (hEP : EBuf M (M.getMem (V.sl 0x2b8)) (M.getMem (V.sl 0x2b0)).toNat point bPt)
    (hF : FrameW (CallW V (bP ++ bM ++ bE ++ bPt ++ V.live) 40 M) M m1) (hS : V.env.Static m1)
    (hc : m1.code = M.code) {h' : LHeap} {live' : List Hole} (hA' : AllocAt V.env.alloc m1 h' live')
    (hr : PostRel (bP ++ bM ++ bE ++ bPt ++ V.live) [] (V.τ + (spentZ V + scD V.c.point.length)) (scD 11) live')
    (hm : match (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 with
      | some ((point, c), t') => ∃ bufs, live'.Perm (bufs ++ (bP ++ bM ++ bE ++ bPt ++ V.live)) ∧
          (∀ b ∈ bufs, b ∉ bP ++ bM ++ bE ++ bPt ++ V.live) ∧
          EVecAtH m1 (V.sl 0x2b0 + BitVec.ofNat 64 GenF.Layouts.VecEE.f0) (point.map Model.limbs) bufs ∧
          m1.getMem (V.sl 0x2b0 + BitVec.ofNat 64 (GenF.Layouts.VecEE.f0 + GenF.Layouts.Vec.cap)) =
            BitVec.ofNat 64 point.length ∧
          EAtH m1 (V.sl 0x2b0 + BitVec.ofNat 64 GenF.Layouts.VecEE.f1) (Model.limbs c) ∧
          TranscriptAtH V.env m1 V.tr t' V.bs ∧ proofAddr m1 V.tr = proofAddr M V.tr
      | none => live'.Perm (bP ++ bM ++ bE ++ bPt ++ V.live) ∧
          m1.getMem (V.sl 0x2b0 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.tagOffset) =
            BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.tag ∧
          ErrWordOk m1 (V.sl 0x2b0 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.f0) ∧
          ¬ sumcheckFail 4 (List.replicate 11 none) ([], v1) t3)
    (hTr : Tr V (bP ++ bM ++ bE ++ bPt) t3 M) (h2 : r' .x2 = V.sp) (h20 : r' .x20 = V.tr)
    (h22 : r' .x22 = 0xffffffffffffffff#64) (h23 : r' .x23 = M.getMem (V.sl 0x2b0))
    (h24 : r' .x24 = M.getMem (V.sl 0x2b8))
    (h25 : r' .x25 = BitVec.ofNat 64 point.length) (hKR : ∀ q ∈ kappaRegs, r' q.1 = r q.1) : A1282 V r' m1 := by
  have e : bP ++ bM ++ bE ++ bPt ++ V.live = (bP ++ bM ++ bE ++ bPt) ++ V.live := by simp only [List.append_assoc]
  rw [e] at hF hr
  obtain ⟨hsk, hbk, -, hbase⟩ := tcall_keep hO hB (by decide) hF
  have hP' := hP.keep (fun off ho => hsk off (by omega) (.inl (by omega)))
    (fun d hd a ha => hbk d (by simp only [List.mem_append] at hd ⊢; tauto) a ha) hKR
  have hEP' : EBuf m1 (r' .x24) (r' .x23).toNat point bPt := by
    rw [h24, h23]; exact ebuf_blk hEP fun d hd => hbk d (by simp [hd])
  refine ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, bPt, hP', h20, hSc1, hEP', h25, h22,
    ?_⟩
  split at hm
  · obtain ⟨bufs, hp, hfrs, hev, -, hea, hT, hq⟩ := hm
    rw [e] at hp hfrs
    refine ⟨bufs, hbase hA' hr hp hfrs hS hc h2, ⟨hT, hq.trans hTr.2⟩, ?_, ?_⟩
    · simpa only [GenF.Layouts.VecEE.f0, BitVec.add_zero] using hev
    · simpa only [Ent.sl, GenF.Layouts.VecEE.f1, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using hea
  · obtain ⟨hp, htag, -, hnf⟩ := hm
    rw [e] at hp
    have hr0 : PostRel ((bP ++ bM ++ bE ++ bPt) ++ V.live) [] (V.τ + (spentZ V + scD V.c.point.length)) 0 live' :=
      ⟨fun b hb _ => hp.mem_iff.2 hb, fun b hb hbl => absurd (hp.mem_iff.1 hb) hbl⟩
    have hB' := hbase (bufs := []) hA' hr0 (by simpa using hp) (by simp) hS hc h2
    simp only [List.append_nil, Nat.add_zero] at hB'
    exact ⟨hB', by simpa [GenF.Layouts.ResultVecEE.tagOffset] using htag, hnf⟩

/-- **The peak covers a callee entered with the charges `spent`** where `spent` and its peak are within `vlP`'s. -/
theorem room_of {V : Ent} {spent P : Nat}
    (h : spent + P ≤ vlPR V.regs V.m) (hroom : Room V.env.alloc V.τ (vlPR V.regs V.m)) :
    Room V.env.alloc (V.τ + spent) P := by
  unfold Room at hroom ⊢; omega

/-- `vlPR` at the entry's arguments, as `vlP` of `log_steps` and the point's length. -/
theorem vlPR_eq {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need) :
    vlPR V.regs V.m = vlP V.shape.logSteps V.c.point.length := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hkc, -⟩, hva⟩ := hO.vl
  obtain ⟨h12, -, -, -, -, h4, hle, h59, -⟩ := hva
  obtain ⟨bm, bp, bw, -, -, hpv, -, -⟩ := hkc
  obtain ⟨cp, pp, -, -, hlen, -, -⟩ := evec_ebuf hpv
  have e : V.regs .x15 + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.len) =
      V.regs .x15 + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.point + BitVec.ofNat 64 GenF.Layouts.Vec.len := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  unfold vlPR
  rw [e, hlen, h12, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show V.shape.logSteps < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show V.c.point.length < 2 ^ 64 by omega)]

set_option maxHeartbeats 420000 in
-- one executor run: 15 instructions and `sumcheck`, its pre's side goals closed from the frame's facts
set_option rv_sym.heap true in
/-- **The second `sumcheck`** (labels 1267 to 1281), from label 1267's `Ok`: to its return (`A1282`). -/
theorem aa1 {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    (hNB : L.d_c264_44b8aa4d.addr.toNat + 264 ≤ V.env.stackLimit.toNat)
    {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E} {t2 : Model.TState}
    {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E} {t3 : Model.TState}
    {bPt : List Hole} {r : Reg → Word} {M : MachineState}
    (hP : Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M) (h20 : r .x20 = V.tr)
    (hSc1 : Sc1 product s t2 point v1 t3 V.c)
    (hB : Base V (bP ++ bM ++ bE ++ bPt) (spentZ V + scD V.c.point.length) r M)
    (hTr : Tr V (bP ++ bM ++ bE ++ bPt) t3 M) (s2b0 : M.getMem (V.sl 0x2b0) ≠ 0xffffffffffffffff#64)
    (hEP : EBuf M (M.getMem (V.sl 0x2b8)) (M.getMem (V.sl 0x2b0)).toNat point bPt)
    (s2c0 : M.getMem (V.sl 0x2c0) = BitVec.ofNat 64 point.length)
    (s2c8 : M.getMem (V.sl 0x2c8) = (Model.limbs v1).1) (s2d0 : M.getMem (V.sl 0x2d0) = (Model.limbs v1).2)
    (hk : ∀ r' M', A1282 V r' M' → At V 2564 r' M') : At V 2534 r M := by
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nS, hS, hnS⟩ := hO.callees.2.2.2.2.2.2.2.2.2.1
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hstkS : V.env.stackLimit.toNat + nS ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal : V.sp.toNat % 16 = 0 := by omega
  obtain ⟨⟨g, hat, hhi⟩, -, -, -⟩ := id hB.2.2.2.2.2
  have s2b0' : M.getMem (V.sp + 688#64) ≠ 0xffffffffffffffff#64 := s2b0
  have s2c8' : M.getMem (V.sp + 712#64) = (Model.limbs v1).1 := s2c8
  have s2d0' : M.getMem (V.sp + 720#64) = (Model.limbs v1).2 := s2d0
  have hts : True → TranscSlotPre V.env (bP ++ bM ++ bE ++ bPt ++ V.live) V.bs V.sp V.tr (V.sl 0x2b0) 40 t3 M :=
    fun _ => tslot_pre hO hTr (fun b hb => List.mem_append_right _ hb) (by decide) (by decide) (by decide)
  have hns := fun (_ : True) => nones hO hB.2.2.2.1 hNB (bP ++ bM ++ bE ++ bPt ++ V.live)
  have hR := And.intro hB.1 h20
  unfold At
  rv_introT hR
  rv_symTH hp stop [2564, 2974] with [hL, hnS] using [hS t3 V.bs v1 (List.replicate 11 none)
    (bP ++ bM ++ bE ++ bPt ++ V.live) [] (V.τ + (spentZ V + scD V.c.point.length))]
  · exact absurd hc s2b0'
  · exact hB.2.2.2.1
  · exact (hts trivial).1
  · exact (hts trivial).2.1.1
  · exact (hts trivial).2.1.2.1
  · exact (hts trivial).2.1.2.2.1
  · exact (hts trivial).2.1.2.2.2
  · exact (hts trivial).2.2.1
  · exact (hts trivial).2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.2.2.2
  · rw [hL.d_c264_44b8aa4d]; exact (hns trivial).1.1
  · rw [hL.d_c264_44b8aa4d]; exact (hns trivial).1.2.1
  · rw [hL.d_c264_44b8aa4d]; exact (hns trivial).1.2.2
  · rw [hL.d_c264_44b8aa4d]; exact (hns trivial).2.1
  · rw [hL.d_c264_44b8aa4d]; exact (hns trivial).2.2
  · exact ⟨g, hat, by simp, hhi⟩
  · intro fr st r' m' ⟨h10, hs⟩ ha
    refine hO.hstop fr st r' m' ⟨h10, ?_⟩ ha
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, show (11#64 : Word).toNat = 11 from rfl,
      show (4#64 : Word).toNat = 4 from rfl] at hs
    rcases hs with hr | hf
    · left; intro hroom; apply hr
      refine room_of ?_ hroom
      have h1 := scD_le_scP 3 V.c.point.length
      have h2 := ekD_le_ekP (V.c.point.length - V.pb)
      rw [vlPR_eq hO]
      unfold vlP
      simp only [spentZ, Ent.pb, scP] at h1 h2 ⊢
      have e47 : nsD 47 = nsP 47 := rfl
      omega
    · right
      obtain ⟨tg, hg, hsm⟩ := hP.1.2.2.1
      exact vlFail_sc2 hP.1.1.1 hP.1.2.1 hg hsm hSc1 hf
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    simp only [show (11#64 : Word).toNat = 11 from rfl, show (4#64 : Word).toNat = 4 from rfl] at hr hm
    have hF : FrameW (CallW V (bP ++ bM ++ bE ++ bPt ++ V.live) 40 M) M m1 := fun a ha => hret1_14 a fun hw => ha (by
      simp only [HeapW, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hw
      exact hw)
    refine hk _ _ (aa1_post hO hP hSc1 hB hEP hF hret1_15 hret1_17 hA' hr hm hTr (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      ((Tactic.rf_get_x25 ..).trans s2c0) ?_)
    intro q hq
    simp only [kappaRegs, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Tactic.rf_get_x9 ..
    · exact Tactic.rf_get_x18 ..
    · exact Tactic.rf_get_x19 ..
    · exact Tactic.rf_get_x21 ..
    · exact Tactic.rf_get_x26 ..
    · exact Tactic.rf_get_x27 ..

/-! ## V-AA, `next_scalars(3)` (labels 1282 to 1297) -/

set_option rv_sym.heap true in
/-- **The second `sumcheck`'s `Err`** (labels 1282 to 1285): to its forwarding at 1497. -/
theorem aa2err {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E} {t2 : Model.TState}
    {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E} {t3 : Model.TState}
    {bPt : List Hole} {r : Reg → Word} {M : MachineState}
    (hP : Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M) (hSc1 : Sc1 product s t2 point v1 t3 V.c)
    (hEP : EBuf M (r .x24) (r .x23).toNat point bPt) (h22 : r .x22 = 0xffffffffffffffff#64)
    (hrun : (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 = none)
    (hB : Base V (bP ++ bM ++ bE ++ bPt) (spentZ V + scD V.c.point.length) r M)
    (s2b0 : M.getMem (V.sl 0x2b0) = 0xffffffffffffffff#64)
    (hnf : ¬ sumcheckFail 4 (List.replicate 11 none) ([], v1) t3)
    (hk : ∀ r' M', C1497 V r' M' → At V 2994 r' M') : At V 2564 r M := by
  have hp := hO.hp
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hal : V.sp.toNat % 16 = 0 := by omega
  have s2b0' : M.getMem (V.sp + 688#64) = 0xffffffffffffffff#64 := s2b0
  obtain ⟨⟨hPr, hPC, hSm, ⟨⟨-, -, hbuf, -, -, s8, s10⟩, s38⟩, -, -, s48, -, s50, s58⟩,
      hbE, s210, s238, -⟩ := hP
  obtain ⟨tg, hg, hsm⟩ := hSm
  have hR := And.intro hB.1 h22
  unfold At
  rv_introT hR
  rv_symTH hp stop [2994, 2572]
  · refine hk _ _ ⟨bP, bM, bE, bPt, pcap, pptr, eptr, ⟨vl_none_sc2 hPr.1 hPC hg hsm hSc1 hrun,
      not_vlFail_sc2 hPr.1 hPC hg hsm hSc1 hrun hnf, ⟨Tactic.rf_get_x2 .., hB.2⟩, s48⟩, ?_, s50, s58, s8, s10,
      ⟨mptr, s38, hbuf⟩, hbE, s210, ?_, s238⟩
    · have h := hPr.2.2.1
      simpa only [GenF.Layouts.E.byteSize] using h
    · rw [Tactic.rf_get_x24, Tactic.rf_get_x23]
      have h := hEP.1
      simpa only [GenF.Layouts.E.byteSize] using h
  · exact absurd s2b0' hc

/-- **Label 1298, `next_scalars(3)`'s return**: the point's and `local`'s headers stored (`0x168` to `0x180`), `v2`'s
low limb at `0x160` and its high limb in `x22`, `local`'s length in `x8`; where `Ok`, `t`'s vector at the scratch
slot (block `bT`) and the transcript at `t5`; where `Err`, its niche. -/
def A1298 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 cpt bPt lp v2 t4 cl lptr bL,
    Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M ∧ Sc1 product s t2 point v1 t3 V.c ∧
    (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 = some ((lp, v2), t4) ∧ lp.length = 11 ∧
    r .x23 = BitVec.ofNat 64 cpt ∧ r .x20 = V.tr ∧
    (∃ pp, M.getMem (V.sl 0x170) = pp ∧ M.getMem (V.sl 0x168) = BitVec.ofNat 64 point.length ∧
      EBuf M pp cpt point bPt) ∧
    M.getMem (V.sl 0x178) = BitVec.ofNat 64 cl ∧ M.getMem (V.sl 0x180) = lptr ∧ EBuf M lptr cl lp bL ∧
    M.getMem (V.sl 0x160) = (Model.limbs v2).1 ∧ r .x22 = (Model.limbs v2).2 ∧ r .x8 = 11#64 ∧
    match (Model.TM.nextScalars 3).run t4 with
    | some (tt, t5) => ∃ bT, Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT)
          (spentZ V + scD V.c.point.length + scD 11 + nsD 3) r M ∧ Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT) t5 M ∧
        EVecAtH M (V.sl 0x2b0) (tt.map Model.limbs) bT
    | none => Base V (bP ++ bM ++ bE ++ bPt ++ bL) (spentZ V + scD V.c.point.length + scD 11) r M ∧
        M.getMem (V.sl 0x2b0) = 0xffffffffffffffff#64 ∧ ¬ nextScalarsFail 3 t4

/-- The five stores of labels 1286 to 1291: the point's length and pointer, `local`'s capacity and pointer, `v2`'s
low limb. -/
def st5 (V : Ent) (M : MachineState) (x25 x24 : Word) : MachineState :=
  ((((M.setMem (V.sp + 360#64) x25).setMem (V.sp + 368#64) x24).setMem (V.sp + 376#64)
    (M.getMem (V.sp + 688#64))).setMem (V.sp + 384#64) (M.getMem (V.sp + 696#64))).setMem
    (V.sp + 352#64) (M.getMem (V.sp + 712#64))

/-- **What the five stores keep and write.** -/
theorem st5_facts {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    (M : MachineState) (x25 x24 : Word) :
    KeepHi V M (st5 V M x25 x24) ∧ (st5 V M x25 x24).code = M.code ∧
      (∀ off, off < 0x4e0 → off ≠ 0x160 → off ≠ 0x168 → off ≠ 0x170 →
          off ≠ 0x178 → off ≠ 0x180 →
        (st5 V M x25 x24).getMem (V.sl off) = M.getMem (V.sl off)) ∧
      (st5 V M x25 x24).getMem (V.sl 0x168) = x25 ∧ (st5 V M x25 x24).getMem (V.sl 0x170) = x24 ∧
      (st5 V M x25 x24).getMem (V.sl 0x178) = M.getMem (V.sl 0x2b0) ∧
      (st5 V M x25 x24).getMem (V.sl 0x180) = M.getMem (V.sl 0x2b8) ∧
      (st5 V M x25 x24).getMem (V.sl 0x160) = M.getMem (V.sl 0x2c8) := by
  have hfr := hO.frame
  have hsl := hO.pre.2.stackLimit_ge
  have t : ∀ off, off < 0x4e0 → V.env.stackLimit.toNat ≤ (V.sl off).toNat ∧ (V.sl off).toNat < V.top.toNat :=
    fun off ho => by rw [show (V.sl off).toNat = _ from sl_toNat hO ho]; omega
  have ne : ∀ a b, a < 0x4e0 → b < 0x4e0 → a ≠ b → V.sl a ≠ V.sl b := fun a b ha hb h => slot_ne hO ha hb h
  refine ⟨(((((KeepHi.store (t 0x168 (by decide)).1 (t 0x168 (by decide)).2).setm (t 0x170 (by decide)).1
    (t 0x170 (by decide)).2).setm (t 0x178 (by decide)).1 (t 0x178 (by decide)).2).setm (t 0x180 (by decide)).1
    (t 0x180 (by decide)).2).setm (t 0x160 (by decide)).1 (t 0x160 (by decide)).2), by
      simp only [st5, MachineState.code_setMem], fun off ho h1 h2 h3 h4 h5 => ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [st5]
  · rw [MachineState.getMem_setMem_ne (a := V.sp + 352#64) (ne _ _ ho (by decide) h1),
      MachineState.getMem_setMem_ne (a := V.sp + 384#64) (ne _ _ ho (by decide) h5),
      MachineState.getMem_setMem_ne (a := V.sp + 376#64) (ne _ _ ho (by decide) h4),
      MachineState.getMem_setMem_ne (a := V.sp + 368#64) (ne _ _ ho (by decide) h3),
      MachineState.getMem_setMem_ne (a := V.sp + 360#64) (ne _ _ ho (by decide) h2)]
  · rw [MachineState.getMem_setMem_ne (a := V.sp + 352#64) (ne _ _ (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (a := V.sp + 384#64) (ne _ _ (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (a := V.sp + 376#64) (ne _ _ (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (a := V.sp + 368#64) (ne _ _ (by decide) (by decide) (by decide))]
    exact MachineState.getMem_setMem_eq
  · rw [MachineState.getMem_setMem_ne (a := V.sp + 352#64) (ne _ _ (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (a := V.sp + 384#64) (ne _ _ (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (a := V.sp + 376#64) (ne _ _ (by decide) (by decide) (by decide))]
    exact MachineState.getMem_setMem_eq
  · rw [MachineState.getMem_setMem_ne (a := V.sp + 352#64) (ne _ _ (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (a := V.sp + 384#64) (ne _ _ (by decide) (by decide) (by decide))]
    exact MachineState.getMem_setMem_eq
  · rw [MachineState.getMem_setMem_ne (a := V.sp + 352#64) (ne _ _ (by decide) (by decide) (by decide))]
    exact MachineState.getMem_setMem_eq
  · exact MachineState.getMem_setMem_eq

/-- **A `Vec`'s capacity word is not `Err`'s niche.** -/
theorem evec_cap_ne {M : MachineState} {a : Word} {xs : List E} {bs : List Hole}
    (h : EVecAtH M a (xs.map Model.limbs) bs) : M.getMem a ≠ 0xffffffffffffffff#64 := by
  obtain ⟨cap, ptr, hcap, -, -, hclt, hE⟩ := evec_ebuf h
  simp only [GenF.Layouts.Vec.cap, BitVec.add_zero] at hcap
  have := hE.2.2.1
  simp only [GenF.Layouts.E.byteSize] at this
  rw [hcap]; intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclt] at this
  simp at this; omega

/-- **Label 1298 from `next_scalars(3)`'s return**: label 1282's `Ok` facts at `M`, the five stores, the callee's
frame, heap post and Model post. -/
theorem aa2_post (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E}
    {t3 : Model.TState} {bPt : List Hole} {lp : List E} {v2 : E} {t4 : Model.TState} {bL : List Hole}
    {r r' : Reg → Word} {M m1 : MachineState}
    (hP : Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M) (hSc1 : Sc1 product s t2 point v1 t3 V.c)
    (hEP : EBuf M (r .x24) (r .x23).toNat point bPt) (h25 : r .x25 = BitVec.ofNat 64 point.length)
    (hrun : (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 = some ((lp, v2), t4))
    (hB : Base V (bP ++ bM ++ bE ++ bPt ++ bL) (spentZ V + scD V.c.point.length + scD 11) r M)
    (hTr : Tr V (bP ++ bM ++ bE ++ bPt ++ bL) t4 M) (hEL : EVecAtH M (V.sl 0x2b0) (lp.map Model.limbs) bL)
    (hEV : EAtH M (V.sl 0x2c8) (Model.limbs v2))
    (hF : FrameW (CallW V (bP ++ bM ++ bE ++ bPt ++ bL ++ V.live) 24 (st5 V M (r .x25) (r .x24)))
      (st5 V M (r .x25) (r .x24)) m1) (hS : V.env.Static m1) (hc : m1.code = (st5 V M (r .x25) (r .x24)).code)
    {h' : LHeap} {live' : List Hole} (hA' : AllocAt V.env.alloc m1 h' live')
    (hr : PostRel (bP ++ bM ++ bE ++ bPt ++ bL ++ V.live) [] (V.τ + (spentZ V + scD V.c.point.length + scD 11))
      (collectP 3) live')
    (hm : match (Model.TM.nextScalars 3).run t4 with
      | some (vs, t') => ∃ bufs, live'.Perm (bufs ++ (bP ++ bM ++ bE ++ bPt ++ bL ++ V.live)) ∧
          (∀ b ∈ bufs, b ∉ bP ++ bM ++ bE ++ bPt ++ bL ++ V.live) ∧
          ResultVecEAt m1 (V.sl 0x2b0) (some (vs.map Model.limbs)) bufs ∧
          m1.getMem (V.sl 0x2b0 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap 3) ∧
          TranscriptAtH V.env m1 V.tr t' V.bs ∧
          proofAddr m1 V.tr = proofAddr (st5 V M (r .x25) (r .x24)) V.tr
      | none => live'.Perm (bP ++ bM ++ bE ++ bPt ++ bL ++ V.live) ∧ ResultVecEAt m1 (V.sl 0x2b0) none [] ∧
          m1.getMem (V.sl 0x2b0 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0) =
            BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∧ ¬ nextScalarsFail 3 t4)
    (h2 : r' .x2 = V.sp) (h20 : r' .x20 = V.tr) (h22 : r' .x22 = M.getMem (V.sl 0x2d0)) (h23 : r' .x23 = r .x23)
    (h8 : r' .x8 = M.getMem (V.sl 0x2c0)) (hKR : ∀ q ∈ kappaRegs, r' q.1 = r q.1) : A1298 V r' m1 := by
  obtain ⟨hK5, hc5, hsk5, w168, w170, w178, w180, w160⟩ := st5_facts hO M (r .x25) (r .x24)
  have hH := hB.2.2.2.2.2
  have hsv5 : Saved V (st5 V M (r .x25) (r .x24)) := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hB.2.1 k hk
  have hB5 := base_keep hO hB hK5 (static_keep hB.2.2.2.1 hK5) hc5 hsv5 (r' := r) hB.1
  have hTr5 := tr_keep hTK hO hTr hK5
  have e : bP ++ bM ++ bE ++ bPt ++ bL ++ V.live = (bP ++ bM ++ bE ++ bPt ++ bL) ++ V.live := by
    simp only [List.append_assoc]
  rw [e] at hF hr
  obtain ⟨hsk1, hbk1, -, hbase⟩ := tcall_keep hO hB5 (by decide) hF
  have hblk : ∀ d ∈ bP ++ bM ++ bE ++ bPt ++ bL, ∀ a : Word, d.Mem a.toNat → m1.getMem a = M.getMem a :=
    fun d hd a ha => by
      rw [hbk1 d (List.mem_append_left _ hd) a ha]
      have := own_block hO hH hd
      simp only [Hole.Mem, Hole.stop] at ha
      exact hK5 a fun h => by have := hO.pre.2.stackLimit_ge; omega
  have hsk : ∀ off, off + 8 ≤ 0x2b0 → off ≠ 0x160 → off ≠ 0x168 → off ≠ 0x170 →
      off ≠ 0x178 → off ≠ 0x180 →
      m1.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho h1 h2 h3 h4 h5 => by
    rw [hsk1 off (by omega) (.inl ho), hsk5 off (by omega) h1 h2 h3 h4 h5]
  have hsk' : ∀ off, off + 8 ≤ 0x2b0 → m1.getMem (V.sl off) = (st5 V M (r .x25) (r .x24)).getMem (V.sl off) :=
    fun off ho => hsk1 off (by omega) (.inl ho)
  have hP' := hP.keep (fun off ho => hsk off (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun d hd a ha => hblk d (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hd))) a ha)
    hKR
  have hll : lp.length = 11 := by
    have := Model.Returns.sumcheck v1 4 (List.replicate 11 none) _ _ _ hrun
    rw [List.length_replicate] at this; exact this
  obtain ⟨cl, lptr, hcl, hlp, hlen, hclt, hEL'⟩ := evec_ebuf hEL
  simp only [Ent.sl, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero,
    BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd, hll] at hcl hlp hlen
  have hEV' := hEV
  simp only [EAtH, Ent.sl, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc,
    BitVec.ofNat_add_ofNat, Nat.reduceAdd] at hEV'
  refine ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, (r .x23).toNat, bPt, lp, v2, t4,
    cl, lptr, bL, hP', hSc1, hrun, hll, by rw [h23, BitVec.ofNat_toNat, BitVec.setWidth_eq], h20,
    ⟨r .x24, (hsk' _ (by decide)).trans w170, (hsk' _ (by decide)).trans (w168.trans (by rw [h25])),
      ebuf_blk hEP fun d hd => hblk d (by simp [hd])⟩,
    (hsk' _ (by decide)).trans (w178.trans hcl), (hsk' _ (by decide)).trans (w180.trans hlp),
    ebuf_blk hEL' fun d hd => hblk d (by simp [hd]), (hsk' _ (by decide)).trans (w160.trans hEV'.1),
    h22.trans hEV'.2, h8.trans (by simp only [Ent.sl] at hlen ⊢; rw [hlen]), ?_⟩
  split at hm
  · obtain ⟨bufs, hp, hfrs, hev, -, hT, hq⟩ := hm
    rw [e] at hp hfrs
    exact ⟨bufs, hbase hA' hr hp hfrs hS (hc.trans hc5) h2, ⟨hT, hq.trans hTr5.2⟩, hev⟩
  · obtain ⟨hp, ⟨-, htag⟩, -, hnf⟩ := hm
    rw [e] at hp
    have hr0 : PostRel ((bP ++ bM ++ bE ++ bPt ++ bL) ++ V.live) []
        (V.τ + (spentZ V + scD V.c.point.length + scD 11)) 0 live' :=
      ⟨fun b hb _ => hp.mem_iff.2 hb, fun b hb hbl => absurd (hp.mem_iff.1 hb) hbl⟩
    have hB' := hbase (bufs := []) hA' hr0 (by simpa using hp) (by simp) hS (hc.trans hc5) h2
    simp only [List.append_nil, Nat.add_zero] at hB'
    exact ⟨hB', by simpa [GenF.Layouts.ResultVecE.tagOffset] using htag, hnf⟩

set_option maxHeartbeats 400000 in
-- one executor run: 16 instructions, five stores and `next_scalars`, the cut rebuilt past them
set_option rv_sym.heap true in
/-- **`next_scalars(3)`** (labels 1282 to 1297), from the second `sumcheck`'s `Ok`: the headers stored, to its return
(`A1298`). -/
theorem aa2 (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need)
    {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E} {t2 : Model.TState}
    {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E} {t3 : Model.TState}
    {bPt : List Hole} {lp : List E} {v2 : E} {t4 : Model.TState} {bL : List Hole} {r : Reg → Word}
    {M : MachineState}
    (hP : Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M) (h20 : r .x20 = V.tr)
    (hSc1 : Sc1 product s t2 point v1 t3 V.c) (hEP : EBuf M (r .x24) (r .x23).toNat point bPt)
    (h25 : r .x25 = BitVec.ofNat 64 point.length) (h22 : r .x22 = 0xffffffffffffffff#64)
    (hrun : (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 = some ((lp, v2), t4))
    (hB : Base V (bP ++ bM ++ bE ++ bPt ++ bL) (spentZ V + scD V.c.point.length + scD 11) r M)
    (hTr : Tr V (bP ++ bM ++ bE ++ bPt ++ bL) t4 M) (hEL : EVecAtH M (V.sl 0x2b0) (lp.map Model.limbs) bL)
    (hEV : EAtH M (V.sl 0x2c8) (Model.limbs v2))
    (hk : ∀ r' M', A1298 V r' M' → At V 2596 r' M') : At V 2564 r M := by
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nN, hNS, hnN⟩ := hO.callees.1
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hstkN : V.env.stackLimit.toNat + nN ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  obtain ⟨⟨g, hat, hhi⟩, -, -, -⟩ := id hB.2.2.2.2.2
  have hK5 := (st5_facts hO M (r .x25) (r .x24)).1
  have hts : True → TranscSlotPre V.env (bP ++ bM ++ bE ++ bPt ++ bL ++ V.live) V.bs V.sp V.tr (V.sl 0x2b0) 24 t4
      (st5 V M (r .x25) (r .x24)) := fun _ =>
    tslot_pre hO (tr_keep hTK hO hTr hK5) (fun b hb => List.mem_append_right _ hb) (by decide) (by decide)
      (by decide)
  have hcap : M.getMem (V.sp + 688#64) ≠ 0xffffffffffffffff#64 := evec_cap_ne hEL
  have hR := And.intro hB.1 (And.intro h20 h22)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2596, 2994] with [hL, hnN] using [hNS t4 V.bs
    (bP ++ bM ++ bE ++ bPt ++ bL ++ V.live) [] (V.τ + (spentZ V + scD V.c.point.length + scD 11))]
  · exact absurd hc hcap
  · exact static_keep hB.2.2.2.1 hK5
  · exact (hts trivial).1
  · exact (hts trivial).2.1.1
  · exact (hts trivial).2.1.2.1
  · exact (hts trivial).2.1.2.2.1
  · exact (hts trivial).2.1.2.2.2
  · exact (hts trivial).2.2.1
  · exact (hts trivial).2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.2.2.2
  · exact ⟨g, Drop.VecVecForm.allocAt_above hat hK5.low, by simp, hhi⟩
  · intro fr st r' m' ⟨h10, hs⟩ ha
    refine hO.hstop fr st r' m' ⟨h10, ?_⟩ ha
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, show (3#64 : Word).toNat = 3 from rfl] at hs
    rcases hs with hr | hf
    · left; intro hroom; apply hr
      refine room_of ?_ hroom
      have h1 := scD_le_scP 3 V.c.point.length
      have h2 := scD_le_scP 4 11
      have h3 := ekD_le_ekP (V.c.point.length - V.pb)
      rw [vlPR_eq hO]
      unfold vlP
      simp only [spentZ, Ent.pb, scP] at h1 h2 h3 ⊢
      have e47 : nsD 47 = nsP 47 := rfl
      have e3 : collectP 3 = nsP 3 := rfl
      omega
    · right
      obtain ⟨tg, hg, hsm⟩ := hP.1.2.2.1
      exact vlFail_ns3 hP.1.1.1 hP.1.2.1 hg hsm hSc1 hrun hf
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    simp only [show (3#64 : Word).toNat = 3 from rfl] at hr hm
    have hF : FrameW (CallW V (bP ++ bM ++ bE ++ bPt ++ bL ++ V.live) 24 (st5 V M (r .x25) (r .x24)))
        (st5 V M (r .x25) (r .x24)) m1 := fun a ha => hret1_14 a fun hw => ha (by
      simp only [HeapW, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hw
      exact hw)
    refine hk _ _ (aa2_post hTK hO hP hSc1 hEP h25 hrun hB hTr hEL hEV hF hret1_15 hret1_17 hA' hr hm
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x8 ..) ?_)
    intro q hq
    simp only [kappaRegs, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Tactic.rf_get_x9 ..
    · exact Tactic.rf_get_x18 ..
    · exact Tactic.rf_get_x19 ..
    · exact Tactic.rf_get_x21 ..
    · exact Tactic.rf_get_x26 ..
    · exact Tactic.rf_get_x27 ..

/-! ## V-AA, the two kernels (labels 1298 to 1316) -/

set_option rv_sym.heap true in
/-- **`next_scalars(3)`'s `Err`** (labels 1298 to 1302): to its forwarding at 1508. -/
theorem aa3err {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E} {t2 : Model.TState}
    {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E} {t3 : Model.TState}
    {cpt : Nat} {bPt : List Hole} {lp : List E} {v2 : E} {t4 : Model.TState} {cl : Nat} {lptr : Word}
    {bL : List Hole} {r : Reg → Word} {M : MachineState}
    (hP : Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M) (hSc1 : Sc1 product s t2 point v1 t3 V.c)
    (hrun2 : (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 = some ((lp, v2), t4))
    (h23 : r .x23 = BitVec.ofNat 64 cpt)
    (hpt : ∃ pp, M.getMem (V.sl 0x170) = pp ∧ M.getMem (V.sl 0x168) = BitVec.ofNat 64 point.length ∧
      EBuf M pp cpt point bPt)
    (s178 : M.getMem (V.sl 0x178) = BitVec.ofNat 64 cl) (s180 : M.getMem (V.sl 0x180) = lptr)
    (hEL : EBuf M lptr cl lp bL)
    (hrun : (Model.TM.nextScalars 3).run t4 = none)
    (hB : Base V (bP ++ bM ++ bE ++ bPt ++ bL) (spentZ V + scD V.c.point.length + scD 11) r M)
    (s2b0 : M.getMem (V.sl 0x2b0) = 0xffffffffffffffff#64) (hnf : ¬ nextScalarsFail 3 t4)
    (hk : ∀ r' M', C1508 V r' M' → At V 3016 r' M') : At V 2596 r M := by
  have hp := hO.hp
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hal : V.sp.toNat % 16 = 0 := by omega
  have s2b0' : M.getMem (V.sp + 688#64) = 0xffffffffffffffff#64 := s2b0
  obtain ⟨⟨hPr, hPC, hSm, ⟨⟨-, -, hbuf, -, -, s8, s10⟩, s38⟩, -, -, s48, -, s50, s58⟩,
      hbE, s210, s238, -⟩ := hP
  obtain ⟨tg, hg, hsm⟩ := hSm
  obtain ⟨pp, s170, -, hEP⟩ := hpt
  have hR := And.intro hB.1 h23
  unfold At
  rv_introT hR
  rv_symTH hp stop [3016, 2606]
  · refine hk _ _ ⟨bP, bM, bE, bPt, bL, pcap, pptr, eptr, ⟨vl_none_ns3 hPr.1 hPC hg hsm hSc1 hrun2 hrun,
      not_vlFail_ns3 hPr.1 hPC hg hsm hSc1 hrun2 hrun hnf, ⟨Tactic.rf_get_x2 .., hB.2⟩, s48⟩, ?_,
          s50, s58, s8, s10,
      ⟨mptr, s38, hbuf⟩, hbE, s210, ⟨pp, cpt, s170, ?_, Tactic.rf_get_x23 ..⟩, Tactic.rf_get_x10 ..,
      ⟨cl, lptr, s178, s180, ?_⟩, s238⟩
    · have h := hPr.2.2.1
      simpa only [GenF.Layouts.E.byteSize] using h
    · have h := hEP.1
      simpa only [GenF.Layouts.E.byteSize] using h
    · have h := hEL.1
      simpa only [GenF.Layouts.E.byteSize] using h
  · exact absurd s2b0' hc

/-- **The layer's state from label 1298 on**, `Ok`'s: the Model's three steps from `t3`, the point's, `local`'s and
`t`'s buffers and slots, `v2`'s limbs, `local`'s length in `x8`, `t`'s pointer and length in `x25`, `x24`. -/
def Lyr (V : Ent) (point : List E) (v1 : E) (t3 : Model.TState) (cpt : Nat) (bPt : List Hole) (lp : List E)
    (v2 : E) (t4 : Model.TState) (cl : Nat) (lptr : Word) (bL : List Hole) (tt : List E) (t5 : Model.TState)
    (ct : Nat) (bT : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Sc2 v1 t3 lp v2 t4 tt t5 ∧ lp.length = 11 ∧ tt.length = 3 ∧ r .x23 = BitVec.ofNat 64 cpt ∧
    (∃ pp, M.getMem (V.sl 0x170) = pp ∧ M.getMem (V.sl 0x168) = BitVec.ofNat 64 point.length ∧
      EBuf M pp cpt point bPt) ∧
    M.getMem (V.sl 0x178) = BitVec.ofNat 64 cl ∧ M.getMem (V.sl 0x180) = lptr ∧ EBuf M lptr cl lp bL ∧
    M.getMem (V.sl 0x160) = (Model.limbs v2).1 ∧ r .x22 = (Model.limbs v2).2 ∧ r .x8 = 11#64 ∧
    M.getMem (V.sl 0x158) = BitVec.ofNat 64 ct ∧ EBuf M (r .x25) ct tt bT ∧ r .x24 = 3#64

/-- **`Lyr` is kept** where its slots (`0x158` to `0x180`), its blocks and its registers are. -/
theorem Lyr.keep {V : Ent} {point : List E} {v1 : E} {t3 : Model.TState} {cpt : Nat} {bPt : List Hole}
    {lp : List E} {v2 : E} {t4 : Model.TState} {cl : Nat} {lptr : Word} {bL : List Hole} {tt : List E}
    {t5 : Model.TState} {ct : Nat} {bT : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    (h : Lyr V point v1 t3 cpt bPt lp v2 t4 cl lptr bL tt t5 ct bT r M)
    (hsk : ∀ off, 0x158 ≤ off → off ≤ 0x180 → M'.getMem (V.sl off) = M.getMem (V.sl off))
    (hbk : ∀ d ∈ bPt ++ bL ++ bT, ∀ a : Word, d.Mem a.toNat → M'.getMem a = M.getMem a)
    (h8 : r' .x8 = r .x8) (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24)
    (h25 : r' .x25 = r .x25) : Lyr V point v1 t3 cpt bPt lp v2 t4 cl lptr bL tt t5 ct bT r' M' := by
  obtain ⟨hSc2, hll, htl, e23, ⟨pp, s170, s168, hEP⟩, s178, s180, hEL, s160, e22, e8, s158, hET, e24⟩ := h
  refine ⟨hSc2, hll, htl, h23.trans e23, ⟨pp, (hsk _ (by decide) (by decide)).trans s170,
    (hsk _ (by decide) (by decide)).trans s168, ebuf_blk hEP fun d hd => hbk d (by simp [hd])⟩,
    (hsk _ (by decide) (by decide)).trans s178, (hsk _ (by decide) (by decide)).trans s180,
    ebuf_blk hEL fun d hd => hbk d (by simp [hd]), (hsk _ (by decide) (by decide)).trans s160, h22.trans e22,
    h8.trans e8, (hsk _ (by decide) (by decide)).trans s158, by rw [h25]; exact ebuf_blk hET fun d hd => hbk d (by
      simp [hd]), h24.trans e24⟩

/-- **Label 1312, the first kernel's return**: `eq_z`'s vector at `0x280` (block `bZ`), `local`'s pointer in `x20`. -/
def A1312 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 cpt bPt lp v2 t4 cl lptr bL tt t5 ct bT bZ,
    Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M ∧ Sc1 product s t2 point v1 t3 V.c ∧
    Lyr V point v1 t3 cpt bPt lp v2 t4 cl lptr bL tt t5 ct bT r M ∧ r .x20 = lptr ∧
    Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ)
      (spentZ V + scD V.c.point.length + scD 11 + nsD 3 + ekD 6) r M ∧
    Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ) t5 M ∧
    EVecAtH M (V.sl 0x280) ((Model.eqKernelRust (lp.take 6)).map Model.limbs) bZ

/-- **Label 1317, the second kernel's return**: `eq_lane`'s vector at `0x298` (block `bN`). -/
def A1317 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 cpt bPt lp v2 t4 cl lptr bL tt t5 ct bT bZ bN,
    Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M ∧ Sc1 product s t2 point v1 t3 V.c ∧
    Lyr V point v1 t3 cpt bPt lp v2 t4 cl lptr bL tt t5 ct bT r M ∧
    Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) (spentL V) r M ∧
    Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) t5 M ∧
    EVecAtH M (V.sl 0x280) ((Model.eqKernelRust (lp.take 6)).map Model.limbs) bZ ∧
    EVecAtH M (V.sl 0x298) ((Model.eqKernelRust (lp.drop 6)).map Model.limbs) bN

/-- **A sub-slice of a buffer of `E`s** in a block the call owns: `eq_kernel`'s slice (`ESliceH`, `KeptH`) at
element `k`, for `n` elements, for any callee's stack pointer and live set holding the cut's blocks. -/
theorem ebuf_sub {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {M : MachineState} (hH : Heap V bs spent M) {ptr : Word} {cap : Nat}
    {xs : List E} {c : List Hole} (hE : EBuf M ptr cap xs c) (hc : ∀ d ∈ c, d ∈ bs) {k n : Nat}
    (hkn : k + n ≤ xs.length) (hn : 0 < n) (sp : Word) {lv : List Hole} (hlv : ∀ d ∈ bs, d ∈ lv) :
    ESliceH V.env sp (ptr + BitVec.ofNat 64 (16 * k)) (BitVec.ofNat 64 n) ((xs.drop k).take n) M ∧
      KeptH V.env lv [] sp (ptr + BitVec.ofNat 64 (16 * k))
        (GenF.Layouts.E.byteSize * ((xs.drop k).take n).length) ∧
      0x20000000 ≤ ptr.toNat ∧ ptr.toNat + 16 * xs.length ≤ 0x78000000 ∧
      (ptr + BitVec.ofNat 64 (16 * k)).toNat = ptr.toNat + 16 * k := by
  obtain ⟨hbuf, hle, hlt, hel⟩ := hE
  simp only [GenF.Layouts.E.byteSize] at hbuf hlt
  obtain ⟨d, rfl, hda, hds⟩ : ∃ d, c = [d] ∧ d.addr = ptr.toNat ∧ d.size = alignSize (16 * cap) := by
    rcases hbuf with ⟨h0, -⟩ | ⟨-, d, h1, h2, h3⟩
    · omega
    · exact ⟨d, h1, h2, h3⟩
  have hdb := own_block hO hH (hc d (by simp))
  have hal := Shared.le_alignSize (16 * cap)
  have hsl := hO.pre.2.stackLimit_ge
  have hl : ((xs.drop k).take n).length = n := by simp only [List.length_take, List.length_drop]; omega
  have q : (ptr + BitVec.ofNat 64 (16 * k)).toNat = ptr.toNat + 16 * k := toNat_add_ofNat (by omega)
  refine ⟨⟨by rw [hl], ⟨by simp only [List.length_map, hl, GenF.Layouts.E.byteSize]; omega, fun i hi => ?_⟩,
    .inr ⟨by rw [q]; omega, by rw [inWindow_iff, q, hl]; simp only [GenF.Layouts.E.byteSize]; omega,
      .inl (by rw [q, hl]; simp only [GenF.Layouts.E.byteSize]; omega)⟩⟩, fun x h1 h2 hw => ?_, by omega, by omega,
    q⟩
  · simp only [List.length_map, hl] at hi
    have hk' : k + i < (xs.map Model.limbs).length := by simp only [List.length_map]; omega
    have he := hel.2 (k + i) hk'
    have ea : ptr + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * i) =
        ptr + BitVec.ofNat 64 (Layouts.E.byteSize * (k + i)) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact congrArg (fun m => ptr + BitVec.ofNat 64 m)
        (by simp only [GenF.Layouts.E.byteSize, Layouts.E.byteSize]; ring)
    rw [List.getElem_map, ea]
    simp only [List.getElem_take, List.getElem_drop]
    rw [List.getElem_map] at he
    exact he
  · simp only [hl, GenF.Layouts.E.byteSize] at h2
    rw [q] at h1 h2
    rcases hw with ⟨hw1, -⟩ | hw | ⟨hw1, hw2⟩ | ⟨-, -, hw⟩
    · omega
    · exact hw
    · obtain ⟨i1, -⟩ := imgFacts hO.hae
      rw [i1] at hw1; omega
    · exact hw ⟨d, hlv d (hc d (by simp)), by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- The write set of `eq_kernel` entered at `sp` with its slot at `sp + o`. -/
abbrev EkWo (V : Ent) (live : List Hole) (o : Nat) (M : MachineState) : Word → Prop :=
  HeapW V.env live [] (fun _ _ a => (V.sl o).toNat ≤ a.toNat ∧ a.toNat < (V.sl o).toNat + 24) (fun _ => V.sp) M

/-- **What `eq_kernel` entered at a cut keeps**: the frame outside its slot, the cut's blocks' words, the saved
registers; a step's frame (for the transcript); `Base` with its new blocks and drift where it returns. -/
theorem ekcall_keep {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r : Reg → Word} {M m1 : MachineState} (hB : Base V bs spent r M) {o : Nat}
    (ho : o + 24 ≤ 0x478) (hF : FrameW (EkWo V (bs ++ V.live) o M) M m1) :
    (∀ off, off < 0x4e0 → (off + 8 ≤ o ∨ o + 24 ≤ off) → m1.getMem (V.sl off) = M.getMem (V.sl off)) ∧
      (∀ d ∈ bs ++ V.live, ∀ a : Word, d.Mem a.toNat → m1.getMem a = M.getMem a) ∧ Saved V m1 ∧
      FrameW (StepW V.env (bs ++ V.live) V.top) M m1 ∧
      ∀ {g' : LHeap} {live' : List Hole} {bufs : List Hole} {D : Nat} {r' : Reg → Word},
        AllocAt V.env.alloc m1 g' live' → PostRel (bs ++ V.live) [] (V.τ + spent) D live' →
        live'.Perm (bufs ++ (bs ++ V.live)) → (∀ b ∈ bufs, b ∉ bs ++ V.live) → V.env.Static m1 →
        m1.code = M.code → r' .x2 = V.sp → Base V (bs ++ bufs) (spent + D) r' m1 := by
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hsl := hO.pre.2.stackLimit_ge
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  have hH := hB.2.2.2.2.2
  have tO : (V.sl o).toNat = V.top.toNat - 0x4e0 + o := sl_toNat hO (by omega)
  have hss := V.env.stat_le_stack
  have hsk : ∀ off, off < 0x4e0 → (off + 8 ≤ o ∨ o + 24 ≤ off) →
      m1.getMem (V.sl off) = M.getMem (V.sl off) :=
    fun off hoff h => by
      have t : (V.sl off).toNat = _ := sl_toNat hO hoff
      refine hF _ fun hw => ?_
      rcases hw with ⟨-, h1⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
      · simp only at h1; omega
      · omega
      · rw [i1] at h2; omega
      · rw [i12] at h2; omega
  have hlvb : ∀ d ∈ bs ++ V.live, d.addr + d.size ≤ 0x78000000 := fun d hd => by
    rcases List.mem_append.1 hd with hd | hd
    · exact (own_block hO hH hd).2.1
    · exact (live_block hO hH hd).2.1
  have hbk : ∀ d ∈ bs ++ V.live, ∀ a : Word, d.Mem a.toNat → m1.getMem a = M.getMem a := fun d hd a ha => by
    have := hlvb d hd
    simp only [Hole.Mem, Hole.stop] at ha
    refine hF _ fun hw => ?_
    rcases hw with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, hp⟩
    · omega
    · omega
    · rw [i1] at h1; omega
    · exact hp ⟨d, hd, by simp, ⟨ha.1, by simp only [Hole.stop]; omega⟩⟩
  have hsv : Saved V m1 := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (by omega)]; exact hB.2.1 k hk
  have hOW : ∀ a : Word, ((V.sl o).toNat ≤ a.toNat ∧ a.toNat < (V.sl o).toNat + 24) → Wr V a :=
    fun a ha => Or.inl ⟨by omega, by rw [hO.sp0]; omega⟩
  have hOL : ∀ b ∈ V.live, ∀ a : Word, b.Mem a.toNat →
      ¬ ((V.sl o).toNat ≤ a.toNat ∧ a.toNat < (V.sl o).toNat + 24) := fun b hb a ha hw => by
    have := live_block hO hH hb
    simp only [Hole.Mem, Hole.stop] at ha; omega
  refine ⟨hsk, hbk, hsv, hF.mono fun a hw => ?_, fun hA' hr hp hfr hS hc h2 =>
    base_call hO hB (regs := fun _ => V.sp) rfl hA' hr hp hfr hF hOW hOL hsv hS hc h2⟩
  rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h
  · exact .inl ⟨h1, by simp only at h2; omega⟩
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **Label 1312 from the first kernel's return**: `next_scalars(3)`'s `Ok` facts at `M`, the store of `t`'s
capacity (label 1303), the callee's frame, heap post and result. -/
theorem aa3_post (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E}
    {t3 : Model.TState} {cpt : Nat} {bPt : List Hole} {lp : List E} {v2 : E} {t4 : Model.TState} {cl : Nat}
    {lptr : Word} {bL : List Hole} {tt : List E} {t5 : Model.TState} {bT : List Hole} {r r' : Reg → Word}
    {M m1 : MachineState}
    (hP : Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M) (hSc1 : Sc1 product s t2 point v1 t3 V.c)
    (hrun2 : (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 = some ((lp, v2), t4)) (hll : lp.length = 11)
    (h23 : r .x23 = BitVec.ofNat 64 cpt)
    (hpt : ∃ pp, M.getMem (V.sl 0x170) = pp ∧ M.getMem (V.sl 0x168) = BitVec.ofNat 64 point.length ∧
      EBuf M pp cpt point bPt)
    (s178 : M.getMem (V.sl 0x178) = BitVec.ofNat 64 cl) (s180 : M.getMem (V.sl 0x180) = lptr)
    (hEL : EBuf M lptr cl lp bL) (s160 : M.getMem (V.sl 0x160) = (Model.limbs v2).1)
    (h22 : r .x22 = (Model.limbs v2).2) (h8 : r .x8 = 11#64)
    (hrun : (Model.TM.nextScalars 3).run t4 = some (tt, t5))
    (hB : Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT) (spentZ V + scD V.c.point.length + scD 11 + nsD 3) r M)
    (hTr : Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT) t5 M) (hET : EVecAtH M (V.sl 0x2b0) (tt.map Model.limbs) bT)
    (hF : FrameW (EkWo V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ V.live) 0x280
      (M.setMem (V.sl 0x158) (M.getMem (V.sl 0x2b0)))) (M.setMem (V.sl 0x158) (M.getMem (V.sl 0x2b0))) m1)
    (hS : V.env.Static m1) (hc : m1.code = M.code) {h' : LHeap} {live' : List Hole}
    (hA' : AllocAt V.env.alloc m1 h' live')
    (hr : PostRel (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ V.live) []
      (V.τ + (spentZ V + scD V.c.point.length + scD 11 + nsD 3)) (ekD 6) live')
    (hm : ∃ bufs, FreshBufs (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ V.live) [] bufs live' ∧
      EVecAtH m1 (V.sl 0x280) ((Model.eqKernelRust (lp.take 6)).map Model.limbs) bufs)
    (h2 : r' .x2 = V.sp) (h8' : r' .x8 = r .x8) (h22' : r' .x22 = r .x22) (h23' : r' .x23 = r .x23)
    (h24 : r' .x24 = M.getMem (V.sl 0x2c0)) (h25 : r' .x25 = M.getMem (V.sl 0x2b8))
    (h20 : r' .x20 = M.getMem (V.sl 0x180)) (hKR : ∀ q ∈ kappaRegs, r' q.1 = r q.1) : A1312 V r' m1 := by
  have hfr := hO.frame
  have hsl := hO.pre.2.stackLimit_ge
  have hH := hB.2.2.2.2.2
  have t158 : (V.sl 0x158).toNat = V.top.toNat - 0x4e0 + 0x158 := sl_toNat hO (by decide)
  have hK1 : KeepHi V M (M.setMem (V.sl 0x158) (M.getMem (V.sl 0x2b0))) := KeepHi.store (by omega) (by omega)
  have hsk0 : ∀ off, off < 0x4e0 → off ≠ 0x158 →
      (M.setMem (V.sl 0x158) (M.getMem (V.sl 0x2b0))).getMem (V.sl off) = M.getMem (V.sl off) := fun off ho hne =>
    MachineState.getMem_setMem_ne (slot_ne hO ho (by decide) hne)
  have hB1 := base_keep hO hB hK1 (static_keep hB.2.2.2.1 hK1) (by simp only [MachineState.code_setMem])
    (fun k hk => by
      have hk' : k < 13 := by simpa [savedRegs] using hk
      rw [hsk0 _ (by omega) (by omega)]; exact hB.2.1 k hk) hB.1
  have e : bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ V.live = (bP ++ bM ++ bE ++ bPt ++ bL ++ bT) ++ V.live := by
    simp only [List.append_assoc]
  rw [e] at hF hr hm
  obtain ⟨hsk1, hbk1, -, hFs, hbase⟩ := ekcall_keep hO hB1 (by decide) hF
  have hblk : ∀ d ∈ bP ++ bM ++ bE ++ bPt ++ bL ++ bT, ∀ a : Word, d.Mem a.toNat → m1.getMem a = M.getMem a :=
    fun d hd a ha => by
      rw [hbk1 d (List.mem_append_left _ hd) a ha]
      have := own_block hO hH hd
      simp only [Hole.Mem, Hole.stop] at ha
      exact hK1 a fun h => by omega
  have hsk : ∀ off, off + 8 ≤ 0x280 → off ≠ 0x158 → m1.getMem (V.sl off) = M.getMem (V.sl off) :=
    fun off ho hne => by rw [hsk1 off (by omega) (.inl ho), hsk0 off (by omega) hne]
  have hP' := hP.keep (fun off ho => hsk off (by omega) (by omega))
    (fun d hd a ha => hblk d (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hd)))) a ha) hKR
  have htl : tt.length = 3 := Model.Returns.nextScalars 3 _ _ _ hrun
  obtain ⟨ct, tptr, hct, htp, htlen, -, hET'⟩ := evec_ebuf hET
  simp only [Ent.sl, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero,
    BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd, htl] at hct htp htlen
  obtain ⟨pp, s170, s168, hEP⟩ := hpt
  obtain ⟨bufs, ⟨hp, hfrs⟩, hev⟩ := hm
  rw [List.diff_nil] at hp
  have hlv : ∀ c ∈ V.live, c ∈ (bP ++ bM ++ bE ++ bPt ++ bL ++ bT) ++ V.live := fun c hc =>
    List.mem_append_right _ hc
  have hET1 : EBuf m1 (r' .x25) ct tt bT := by
    rw [h25]; simp only [Ent.sl] at htp ⊢; rw [htp]; exact ebuf_blk hET' fun d hd => hblk d (by simp [hd])
  have h24' : r' .x24 = 3#64 := by rw [h24]; simp only [Ent.sl] at htlen ⊢; rw [htlen]
  have s158 : m1.getMem (V.sl 0x158) = BitVec.ofNat 64 ct := by
    rw [hsk1 _ (by decide) (.inl (by decide)), MachineState.getMem_setMem_eq]
    simp only [Ent.sl] at hct ⊢; exact hct
  have hEP' : EBuf m1 pp cpt point bPt := ebuf_blk hEP fun d hd => hblk d (by simp [hd])
  have hEL' : EBuf m1 lptr cl lp bL := ebuf_blk hEL fun d hd => hblk d (by simp [hd])
  refine ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, cpt, bPt, lp, v2, t4, cl, lptr, bL,
    tt, t5, ct, bT, bufs, hP', hSc1, ⟨⟨hrun2, hrun⟩, hll, htl, h23'.trans h23, ⟨pp, (hsk _ (by decide)
    (by decide)).trans s170, (hsk _ (by decide) (by decide)).trans s168, hEP'⟩,
    (hsk _ (by decide) (by decide)).trans s178, (hsk _ (by decide) (by decide)).trans s180, hEL',
    (hsk _ (by decide) (by decide)).trans s160, h22'.trans h22, h8'.trans h8, s158, hET1, h24'⟩,
    h20.trans s180, hbase hA' hr hp (fun b hb => (hfrs b hb).resolve_right (by simp)) hS
      (hc.trans (by simp only [MachineState.code_setMem])) h2, tr_stepT hTK hO (tr_keep hTK hO hTr hK1) hFs hlv, hev⟩

set_option maxHeartbeats 560000 in
-- one executor run: 14 instructions, a store and `eq_kernel`, its slice of `local` and the transcript's step
set_option rv_sym.heap true in
/-- **The first kernel** (labels 1298 to 1311), from `next_scalars(3)`'s `Ok`: `eq_kernel(&local[..6])`, to its
return (`A1312`). -/
theorem aa3 (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E}
    {t3 : Model.TState} {cpt : Nat} {bPt : List Hole} {lp : List E} {v2 : E} {t4 : Model.TState} {cl : Nat}
    {lptr : Word} {bL : List Hole} {tt : List E} {t5 : Model.TState} {bT : List Hole} {r : Reg → Word}
    {M : MachineState}
    (hP : Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M) (hSc1 : Sc1 product s t2 point v1 t3 V.c)
    (hrun2 : (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 = some ((lp, v2), t4)) (hll : lp.length = 11)
    (h23 : r .x23 = BitVec.ofNat 64 cpt)
    (hpt : ∃ pp, M.getMem (V.sl 0x170) = pp ∧ M.getMem (V.sl 0x168) = BitVec.ofNat 64 point.length ∧
      EBuf M pp cpt point bPt)
    (s178 : M.getMem (V.sl 0x178) = BitVec.ofNat 64 cl) (s180 : M.getMem (V.sl 0x180) = lptr)
    (hEL : EBuf M lptr cl lp bL) (s160 : M.getMem (V.sl 0x160) = (Model.limbs v2).1)
    (h22 : r .x22 = (Model.limbs v2).2) (h8 : r .x8 = 11#64)
    (hrun : (Model.TM.nextScalars 3).run t4 = some (tt, t5))
    (hB : Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT) (spentZ V + scD V.c.point.length + scD 11 + nsD 3) r M)
    (hTr : Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT) t5 M) (hET : EVecAtH M (V.sl 0x2b0) (tt.map Model.limbs) bT)
    (hk : ∀ r' M', A1312 V r' M' → At V 2624 r' M') : At V 2596 r M := by
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nK, hEK, hnK⟩ := hO.callees.2.2.1
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hstkK : V.env.stackLimit.toNat + nK ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  have hsl := hO.pre.2.stackLimit_ge
  obtain ⟨⟨g, hat, hhi⟩, -, -, -⟩ := id hB.2.2.2.2.2
  have t158 : (V.sp + 344#64).toNat = V.top.toNat - 0x4e0 + 344 := sl_toNat hO (off := 344) (by decide)
  have t640 : (V.sp + 640#64).toNat = V.top.toNat - 0x4e0 + 640 := sl_toNat hO (off := 640) (by decide)
  have hK1 : KeepHi V M (M.setMem (V.sp + 344#64) (M.getMem (V.sp + 688#64))) := KeepHi.store (by omega) (by omega)
  have hsub := fun (_ : True) => ebuf_sub hO (heap_keep hO hB.2.2.2.2.2 hK1)
    (ebuf_keep hO hB.2.2.2.2.2 hK1 hEL fun d hd => by simp [hd]) (fun d hd => by simp [hd]) (k := 0) (n := 6)
    (by omega) (by omega) V.sp (lv := bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ V.live)
    (fun d hd => List.mem_append_left _ hd)
  simp only [Nat.mul_zero, BitVec.add_zero, List.drop_zero] at hsub
  have s180' : M.getMem (V.sp + 384#64) = lptr := s180
  have hcap := evec_cap_ne hET
  have hR := And.intro hB.1 (And.intro h8 (And.intro h22 h23))
  unfold At
  rv_introT hR
  rv_symTH hp stop [2624, 3016, 3512] with [hL, hnK] using [hEK (lp.take 6)
    (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ V.live) [] (V.τ + (spentZ V + scD V.c.point.length + scD 11 + nsD 3))]
  · exact absurd hc hcap
  · exact static_keep hB.2.2.2.1 hK1
  · left; exact ⟨by rw [t640]; omega, by rw [t640]; simp only [GenF.Layouts.Vec.byteSize]; omega⟩
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, List.length_take, hll]; rfl
  · rw [s180']; exact (hsub trivial).1.2.1.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [s180']; exact (hsub trivial).1.2.1.2
  · rw [s180']; exact (hsub trivial).1.2.2
  · rw [s180']; exact (hsub trivial).2.1
  · rw [s180']; right; right
    have := (hsub trivial).2.2
    rw [List.length_take, hll, t640]; simp only [GenF.Layouts.E.byteSize]; omega
  · rw [List.length_take, hll]; decide
  · exact ⟨g, Drop.VecVecForm.allocAt_above hat hK1.low, by simp, hhi⟩
  · intro fr st r' m' hs ha
    refine hO.hstop fr st r' m' ⟨hs.1, .inl fun hroom => hs.2 (room_of ?_ hroom)⟩ ha
    have h1 := scD_le_scP 3 V.c.point.length
    have h2 := scD_le_scP 4 11
    have h3 := ekD_le_ekP (V.c.point.length - V.pb)
    rw [vlPR_eq hO, List.length_take, hll, show min 6 11 = 6 from rfl]
    unfold vlP
    simp only [spentZ, Ent.pb, scP, ekP, ekD] at h1 h2 h3 ⊢
    have e47 : nsD 47 = nsP 47 := rfl
    have e3 : nsD 3 = nsP 3 := rfl
    omega
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    rw [List.length_take, hll, show min 6 11 = 6 from rfl] at hr
    simp only [EqKernelPost, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hm
    have hF : FrameW (EkWo V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ V.live) 0x280
        (M.setMem (V.sl 0x158) (M.getMem (V.sl 0x2b0)))) (M.setMem (V.sl 0x158) (M.getMem (V.sl 0x2b0))) m1 :=
      fun a ha => hret1_14 a fun hw => ha (by
        simp only [HeapW, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hw
        exact hw)
    refine hk _ _ (aa3_post hTK hO hP hSc1 hrun2 hll h23 hpt s178 s180 hEL s160 h22 h8 hrun hB hTr hET hF hret1_15
      (hret1_17.trans (by simp only [MachineState.code_setMem])) hA' hr hm.1 (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x8 ..).trans h8.symm) ((Tactic.rf_get_x22 ..).trans h22.symm)
      ((Tactic.rf_get_x23 ..).trans h23.symm) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x20 ..) ?_)
    intro q hq
    simp only [kappaRegs, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Tactic.rf_get_x9 ..
    · exact Tactic.rf_get_x18 ..
    · exact Tactic.rf_get_x19 ..
    · exact Tactic.rf_get_x21 ..
    · exact Tactic.rf_get_x26 ..
    · exact Tactic.rf_get_x27 ..

/-- **Label 1317 from the second kernel's return**: label 1312's facts at `M`, the callee's frame, heap post and
result. -/
theorem aa4_post (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E}
    {t3 : Model.TState} {cpt : Nat} {bPt : List Hole} {lp : List E} {v2 : E} {t4 : Model.TState} {cl : Nat}
    {lptr : Word} {bL : List Hole} {tt : List E} {t5 : Model.TState} {ct : Nat} {bT bZ : List Hole}
    {r r' : Reg → Word} {M m1 : MachineState}
    (hP : Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M) (hSc1 : Sc1 product s t2 point v1 t3 V.c)
    (hLy : Lyr V point v1 t3 cpt bPt lp v2 t4 cl lptr bL tt t5 ct bT r M)
    (hB : Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ)
      (spentZ V + scD V.c.point.length + scD 11 + nsD 3 + ekD 6) r M)
    (hTr : Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ) t5 M)
    (hEZ : EVecAtH M (V.sl 0x280) ((Model.eqKernelRust (lp.take 6)).map Model.limbs) bZ)
    (hF : FrameW (EkWo V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ V.live) 0x298 M) M m1)
    (hS : V.env.Static m1) (hc : m1.code = M.code) {h' : LHeap} {live' : List Hole}
    (hA' : AllocAt V.env.alloc m1 h' live')
    (hr : PostRel (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ V.live) []
      (V.τ + (spentZ V + scD V.c.point.length + scD 11 + nsD 3 + ekD 6)) (ekD 5) live')
    (hm : ∃ bufs, FreshBufs (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ V.live) [] bufs live' ∧
      EVecAtH m1 (V.sl 0x298) ((Model.eqKernelRust (lp.drop 6)).map Model.limbs) bufs)
    (h2 : r' .x2 = V.sp) (h8 : r' .x8 = r .x8) (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23)
    (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) (hKR : ∀ q ∈ kappaRegs, r' q.1 = r q.1) :
    A1317 V r' m1 := by
  have e : bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ V.live = (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ) ++ V.live := by
    simp only [List.append_assoc]
  rw [e] at hF hr hm
  obtain ⟨hsk1, hbk1, -, hFs, hbase⟩ := ekcall_keep hO hB (by decide) hF
  have hblk : ∀ d ∈ bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ, ∀ a : Word, d.Mem a.toNat →
      m1.getMem a = M.getMem a :=
    fun d hd a ha => hbk1 d (List.mem_append_left _ hd) a ha
  have hP' := hP.keep (fun off ho => hsk1 off (by omega) (.inl (by omega)))
    (fun d hd a ha => hblk d (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hd))))) a ha) hKR
  have hLy' := hLy.keep (fun off h1 h2 => hsk1 off (by omega) (.inl (by omega)))
    (fun d hd a ha => hblk d (by simp only [List.mem_append] at hd ⊢; tauto) a ha) h8 h22 h23 h24 h25
  obtain ⟨bufs, ⟨hp, hfrs⟩, hev⟩ := hm
  rw [List.diff_nil] at hp
  have hlv : ∀ c ∈ V.live, c ∈ (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ) ++ V.live := fun c hc =>
    List.mem_append_right _ hc
  have hEZ' : EVecAtH m1 (V.sl 0x280) ((Model.eqKernelRust (lp.take 6)).map Model.limbs) bZ := by
    refine EVecAtH.move hEZ (fun o ho => ?_) fun b hb y h1 h2 => hblk b (by simp [hb]) y ⟨h1, h2⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · simpa only [Ent.sl, GenF.Layouts.Vec.cap, BitVec.add_zero] using hsk1 0x280 (by decide) (.inl (by decide))
    · simpa only [Ent.sl, GenF.Layouts.Vec.ptr, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using
        hsk1 0x288 (by decide) (.inl (by decide))
    · simpa only [Ent.sl, GenF.Layouts.Vec.len, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using
        hsk1 0x290 (by decide) (.inl (by decide))
  exact ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, cpt, bPt, lp, v2, t4, cl, lptr, bL,
    tt, t5, ct, bT, bZ, bufs, hP', hSc1, hLy', hbase hA' hr hp (fun b hb => (hfrs b hb).resolve_right (by simp)) hS hc
      h2, tr_stepT hTK hO hTr hFs hlv, hEZ', hev⟩

set_option maxHeartbeats 440000 in
-- one executor run: 5 instructions and `eq_kernel`, its slice of `local` and the transcript's step
set_option rv_sym.heap true in
/-- **The second kernel** (labels 1312 to 1316): `eq_kernel(&local[6..])`, to its return (`A1317`). -/
theorem aa4 (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → A1312 V r M →
    (∀ r' M', A1317 V r' M' → At V 2634 r' M') → At V 2624 r M := by
  intro V L need r M hO hC hk
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, cpt, bPt, lp, v2, t4, cl, lptr, bL,
    tt, t5, ct, bT, bZ, hP, hSc1, hLy, h20, hB, hTr, hEZ⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nK, hEK, hnK⟩ := hO.callees.2.2.1
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hstkK : V.env.stackLimit.toNat + nK ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  have hsl := hO.pre.2.stackLimit_ge
  obtain ⟨⟨g, hat, hhi⟩, -, -, -⟩ := id hB.2.2.2.2.2
  have h8 : r .x8 = 11#64 := hLy.2.2.2.2.2.2.2.2.2.2.1
  have hll : lp.length = 11 := hLy.2.1
  have hd5 : (lp.drop 6).length = 5 := by rw [List.length_drop, hll]
  have t664 : (V.sp + 664#64).toNat = V.top.toNat - 0x4e0 + 664 := sl_toNat hO (off := 664) (by decide)
  have hsub := fun (_ : True) => ebuf_sub hO hB.2.2.2.2.2 hLy.2.2.2.2.2.2.2.1 (fun d hd => by simp [hd]) (k := 6)
    (n := 5) (by omega) (by omega) V.sp (lv := bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ V.live)
    (fun d hd => List.mem_append_left _ hd)
  rw [List.take_of_length_le (by omega)] at hsub
  simp only [Nat.reduceMul] at hsub
  have hR := And.intro hB.1 (And.intro h8 h20)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2634] with [hL, hnK] using [hEK (lp.drop 6)
    (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ V.live) [] (V.τ + (spentZ V + scD V.c.point.length + scD 11 + nsD 3 +
      ekD 6))]
  · exact hB.2.2.2.1
  · left; exact ⟨by rw [t664]; omega, by rw [t664]; simp only [GenF.Layouts.Vec.byteSize]; omega⟩
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, hd5]
  · exact (hsub trivial).1.2.1.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact (hsub trivial).1.2.1.2
  · exact (hsub trivial).1.2.2
  · exact (hsub trivial).2.1
  · right; right
    have := (hsub trivial).2.2
    rw [hd5, t664, this.2.2]; simp only [GenF.Layouts.E.byteSize]; omega
  · exact ⟨g, hat, by simp, hhi⟩
  · intro fr st r' m' hs ha
    refine hO.hstop fr st r' m' ⟨hs.1, .inl fun hroom => hs.2 (room_of ?_ hroom)⟩ ha
    have h1 := scD_le_scP 3 V.c.point.length
    have h2 := scD_le_scP 4 11
    have h3 := ekD_le_ekP (V.c.point.length - V.pb)
    have h4 := ekD_le_ekP 6
    rw [vlPR_eq hO, hd5]
    unfold vlP
    simp only [spentZ, Ent.pb, scP, ekP, ekD] at h1 h2 h3 h4 ⊢
    have e47 : nsD 47 = nsP 47 := rfl
    have e3 : nsD 3 = nsP 3 := rfl
    omega
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    rw [hd5] at hr
    simp only [EqKernelPost, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hm
    have hF : FrameW (EkWo V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ V.live) 0x298 M) M m1 :=
      fun a ha => hret1_14 a fun hw => ha (by
        simp only [HeapW, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hw
        exact hw)
    refine hk _ _ (aa4_post hTK hO hP hSc1 hLy hB hTr hEZ hF hret1_15 hret1_17 hA' hr hm.1 (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x8 ..).trans h8.symm) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) ?_)
    intro q hq
    simp only [kappaRegs, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Tactic.rf_get_x9 ..
    · exact Tactic.rf_get_x18 ..
    · exact Tactic.rf_get_x19 ..
    · exact Tactic.rf_get_x21 ..
    · exact Tactic.rf_get_x26 ..
    · exact Tactic.rf_get_x27 ..

/-! ## V-AA, the headers and the test (labels 1317 to 1331) -/

/-- The six stores of labels 1323 to 1330: `eq_lane`'s capacity, `eq_z`'s header moved to `0x268`, `eq_lane`'s
pointer and length. -/
def st6 (V : Ent) (M : MachineState) : MachineState :=
  (((((M.setMem (V.sp + 328#64) (M.getMem (V.sp + 664#64))).setMem (V.sp + 616#64) (M.getMem (V.sp + 640#64))).setMem
    (V.sp + 624#64) (M.getMem (V.sp + 648#64))).setMem (V.sp + 632#64) (M.getMem (V.sp + 656#64))).setMem
    (V.sp + 336#64) (M.getMem (V.sp + 672#64))).setMem (V.sp + 320#64) (M.getMem (V.sp + 680#64))

/-- **What the six stores keep and write.** -/
theorem st6_facts {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    (M : MachineState) :
    KeepHi V M (st6 V M) ∧ (st6 V M).code = M.code ∧
      (∀ off, off < 0x4e0 → off ≠ 0x148 → off ≠ 0x268 → off ≠ 0x270 → off ≠ 0x278 →
          off ≠ 0x150 → off ≠ 0x140 →
        (st6 V M).getMem (V.sl off) = M.getMem (V.sl off)) ∧
      (st6 V M).getMem (V.sl 0x148) = M.getMem (V.sl 0x298) ∧
          (st6 V M).getMem (V.sl 0x268) = M.getMem (V.sl 0x280) ∧
      (st6 V M).getMem (V.sl 0x270) = M.getMem (V.sl 0x288) ∧
          (st6 V M).getMem (V.sl 0x278) = M.getMem (V.sl 0x290) ∧
      (st6 V M).getMem (V.sl 0x150) = M.getMem (V.sl 0x2a0) ∧ (st6 V M).getMem (V.sl 0x140) = M.getMem
          (V.sl 0x2a8) := by
  have hfr := hO.frame
  have hsl := hO.pre.2.stackLimit_ge
  have t : ∀ off, off < 0x4e0 → V.env.stackLimit.toNat ≤ (V.sl off).toNat ∧ (V.sl off).toNat < V.top.toNat :=
    fun off ho => by rw [show (V.sl off).toNat = _ from sl_toNat hO ho]; omega
  have ne : ∀ a b, a < 0x4e0 → b < 0x4e0 → a ≠ b → V.sl a ≠ V.sl b := fun a b ha hb h => slot_ne hO ha hb h
  have g : ∀ {X : MachineState} {a b : Nat} {v : Word}, a < 0x4e0 → b < 0x4e0 → a ≠ b →
      (X.setMem (V.sl b) v).getMem (V.sl a) = X.getMem (V.sl a) := fun ha hb h =>
    MachineState.getMem_setMem_ne (ne _ _ ha hb h)
  refine ⟨((((((KeepHi.store (t 0x148 (by decide)).1 (t 0x148 (by decide)).2).setm (t 0x268 (by decide)).1
    (t 0x268 (by decide)).2).setm (t 0x270 (by decide)).1 (t 0x270 (by decide)).2).setm (t 0x278 (by decide)).1
    (t 0x278 (by decide)).2).setm (t 0x150 (by decide)).1 (t 0x150 (by decide)).2).setm (t 0x140 (by decide)).1
    (t 0x140 (by decide)).2), by simp only [st6, MachineState.code_setMem], fun off ho h1 h2 h3 h4 h5 h6 => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (g (b := 0x140) ho (by decide) h6).trans ((g (b := 0x150) ho (by decide) h5).trans
      ((g (b := 0x278) ho (by decide) h4).trans ((g (b := 0x270) ho (by decide) h3).trans
      ((g (b := 0x268) ho (by decide) h2).trans (g (b := 0x148) ho (by decide) h1)))))
  · exact (g (b := 0x140) (by decide) (by decide) (by decide)).trans ((g (b := 0x150) (by decide) (by decide)
      (by decide)).trans ((g (b := 0x278) (by decide) (by decide) (by decide)).trans ((g (b := 0x270) (by decide)
      (by decide) (by decide)).trans ((g (b := 0x268) (by decide) (by decide) (by decide)).trans
      MachineState.getMem_setMem_eq))))
  · exact (g (b := 0x140) (by decide) (by decide) (by decide)).trans ((g (b := 0x150) (by decide) (by decide)
      (by decide)).trans ((g (b := 0x278) (by decide) (by decide) (by decide)).trans ((g (b := 0x270) (by decide)
      (by decide) (by decide)).trans MachineState.getMem_setMem_eq)))
  · exact (g (b := 0x140) (by decide) (by decide) (by decide)).trans ((g (b := 0x150) (by decide) (by decide)
      (by decide)).trans ((g (b := 0x278) (by decide) (by decide) (by decide)).trans MachineState.getMem_setMem_eq))
  · exact (g (b := 0x140) (by decide) (by decide) (by decide)).trans ((g (b := 0x150) (by decide) (by decide)
      (by decide)).trans MachineState.getMem_setMem_eq)
  · exact (g (b := 0x140) (by decide) (by decide) (by decide)).trans MachineState.getMem_setMem_eq
  · exact MachineState.getMem_setMem_eq

/-- **The layer's buffers after the six stores**: label 1317's state rebuilt at `st6`, with `Bufs`. -/
theorem m6_facts (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E}
    {t3 : Model.TState} {cpt : Nat} {bPt : List Hole} {lp : List E} {v2 : E} {t4 : Model.TState} {cl : Nat}
    {lptr : Word} {bL : List Hole} {tt : List E} {t5 : Model.TState} {ct : Nat} {bT bZ bN : List Hole}
    {r r' : Reg → Word} {M : MachineState}
    (hP : Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M)
    (hLy : Lyr V point v1 t3 cpt bPt lp v2 t4 cl lptr bL tt t5 ct bT r M)
    (hB : Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) (spentL V) r M)
    (hTr : Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) t5 M)
    (hEZ : EVecAtH M (V.sl 0x280) ((Model.eqKernelRust (lp.take 6)).map Model.limbs) bZ)
    (hEN : EVecAtH M (V.sl 0x298) ((Model.eqKernelRust (lp.drop 6)).map Model.limbs) bN)
    (h2 : r' .x2 = V.sp) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) :
    Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r (st6 V M) ∧
      Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) (spentL V) r' (st6 V M) ∧
      Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) t5 (st6 V M) ∧
      Bufs V point lp tt v2 cpt bPt bL bT bZ bN r' (st6 V M) ∧
      M.getMem (V.sl 0x2a0) = (st6 V M).getMem (V.sl 0x150) ∧
      M.getMem (V.sl 0x2a8) = (st6 V M).getMem (V.sl 0x140) := by
  obtain ⟨hK, hc, hsk, w148, w268, w270, w278, w150, w140⟩ := st6_facts hO M
  have hH := hB.2.2.2.2.2
  have hsv : Saved V (st6 V M) := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hB.2.1 k hk
  have hsl := hO.pre.2.stackLimit_ge
  have hblk : ∀ d ∈ bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN, ∀ a : Word, d.Mem a.toNat →
      (st6 V M).getMem a = M.getMem a := fun d hd a ha => by
    have := own_block hO hH hd
    simp only [Hole.Mem, Hole.stop] at ha
    exact hK a fun h => by omega
  have hP' := hP.keep (fun off ho => hsk off (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)) (fun d hd a ha => hblk d (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hd)))))) a ha) fun _ _ => rfl
  obtain ⟨-, -, -, -, ⟨pp, s170, s168, hEP⟩, s178, s180, hEL, s160, -, -, s158, hET, e24⟩ := hLy
  have kk : ∀ off, 0x158 ≤ off → off ≤ 0x180 → (st6 V M).getMem (V.sl off) = M.getMem (V.sl off) :=
    fun off h1 h2' => hsk off (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨cn, nptr, hcn, hnp, hnl, -, hEN'⟩ := evec_ebuf hEN
  simp only [Ent.sl, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero,
    BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd] at hcn hnp hnl
  refine ⟨hP', base_keep hO hB hK (static_keep hB.2.2.2.1 hK) hc hsv h2, tr_keep hTK hO hTr hK,
    ⟨⟨pp, (kk _ (by decide) (by decide)).trans s170, (kk _ (by decide) (by decide)).trans s168,
      ebuf_blk hEP fun d hd => hblk d (by simp [hd])⟩,
    ⟨cl, lptr, (kk _ (by decide) (by decide)).trans s178, (kk _ (by decide) (by decide)).trans s180,
      ebuf_blk hEL fun d hd => hblk d (by simp [hd])⟩, (kk _ (by decide) (by decide)).trans s160,
    ⟨ct, (kk _ (by decide) (by decide)).trans s158,
      by rw [h25]; exact ebuf_blk hET fun d hd => hblk d (by simp [hd])⟩,
    h24.trans e24, ?_, ⟨cn, nptr, w148.trans hcn, w150.trans hnp, w140.trans hnl,
      ebuf_blk hEN' fun d hd => hblk d (by simp [hd])⟩⟩, w150.symm, w140.symm⟩
  refine EVecAtH.move hEZ (fun o ho => ?_) fun b hb y h1 h2' => hblk b (by simp [hb]) y ⟨h1, h2'⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · simpa only [Ent.sl, GenF.Layouts.Vec.cap, BitVec.add_zero] using w268
  · simpa only [Ent.sl, GenF.Layouts.Vec.ptr, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using w270
  · simpa only [Ent.sl, GenF.Layouts.Vec.len, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using w278

/-- **Label 1332, the checked transcript**: label 1317's state with the layer's buffers in their slots (`Bufs`),
`eq_lane`'s pointer and length in `x12`, `x8`. -/
def A1332 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN,
    Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M ∧ Sc1 product s t2 point v1 t3 V.c ∧
    Sc2 v1 t3 lp v2 t4 tt t5 ∧ lp.length = 11 ∧ t5.checked ∧
    Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) (spentL V) r M ∧
    Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) t5 M ∧
    Bufs V point lp tt v2 cpt bPt bL bT bZ bN r M ∧ r .x23 = BitVec.ofNat 64 cpt ∧ r .x22 = (Model.limbs v2).2 ∧
    r .x12 = M.getMem (V.sl 0x150) ∧ r .x8 = M.getMem (V.sl 0x140)

/-- **Label 1589 from label 1317, unchecked**: the layer's check skipped. -/
theorem c1589_unchecked (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E}
    {t3 : Model.TState} {cpt : Nat} {bPt : List Hole} {lp : List E} {v2 : E} {t4 : Model.TState} {cl : Nat}
    {lptr : Word} {bL : List Hole} {tt : List E} {t5 : Model.TState} {ct : Nat} {bT bZ bN : List Hole}
    {r r' : Reg → Word} {M : MachineState}
    (hP : Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M) (hSc1 : Sc1 product s t2 point v1 t3 V.c)
    (hLy : Lyr V point v1 t3 cpt bPt lp v2 t4 cl lptr bL tt t5 ct bT r M)
    (hB : Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) (spentL V) r M)
    (hTr : Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) t5 M)
    (hEZ : EVecAtH M (V.sl 0x280) ((Model.eqKernelRust (lp.take 6)).map Model.limbs) bZ)
    (hEN : EVecAtH M (V.sl 0x298) ((Model.eqKernelRust (lp.drop 6)).map Model.limbs) bN)
    (hf : t5.checked = false) (h2 : r' .x2 = V.sp) (h21 : r' .x21 = V.tr) (h22 : r' .x22 = pptr)
    (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) : C1589 V r' (st6 V M) := by
  obtain ⟨hP', hB', hTr', hBf', -, -⟩ := m6_facts hTK hO hP hLy hB hTr hEZ hEN h2 h24 h25
  obtain ⟨hMid, hbE, s210, s238, -, -⟩ := hP'
  exact ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt, bL, bT,
    bZ, bN, hMid, hbE, s210, hSc1, hLy.1, whenChecked_skip hf _, hB', hTr', hBf', s238, h21, h22,
    h23.trans hLy.2.2.2.1⟩

/-- **Label 1332 from label 1317, checked.** -/
theorem a1332_mk (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E}
    {t3 : Model.TState} {cpt : Nat} {bPt : List Hole} {lp : List E} {v2 : E} {t4 : Model.TState} {cl : Nat}
    {lptr : Word} {bL : List Hole} {tt : List E} {t5 : Model.TState} {ct : Nat} {bT bZ bN : List Hole}
    {r r' : Reg → Word} {M : MachineState}
    (hP : Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M) (hSc1 : Sc1 product s t2 point v1 t3 V.c)
    (hLy : Lyr V point v1 t3 cpt bPt lp v2 t4 cl lptr bL tt t5 ct bT r M)
    (hB : Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) (spentL V) r M)
    (hTr : Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) t5 M)
    (hEZ : EVecAtH M (V.sl 0x280) ((Model.eqKernelRust (lp.take 6)).map Model.limbs) bZ)
    (hEN : EVecAtH M (V.sl 0x298) ((Model.eqKernelRust (lp.drop 6)).map Model.limbs) bN)
    (hck : t5.checked = true) (h2 : r' .x2 = V.sp) (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23)
    (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) (h12 : r' .x12 = M.getMem (V.sl 0x2a0))
    (h8 : r' .x8 = M.getMem (V.sl 0x2a8)) (hKR : ∀ q ∈ kappaRegs, r' q.1 = r q.1) : A1332 V r' (st6 V M) := by
  obtain ⟨hP', hB', hTr', hBf', w150, w140⟩ := m6_facts hTK hO hP hLy hB hTr hEZ hEN h2 h24 h25
  exact ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt, bL, bT,
    bZ, bN, hP'.keep (fun _ _ => rfl) (fun _ _ _ _ => rfl) hKR, hSc1, hLy.1, hLy.2.1, hck, hB', hTr', hBf',
        h23.trans hLy.2.2.2.1,
    h22.trans hLy.2.2.2.2.2.2.2.2.2.1, h12.trans w150, h8.trans w140⟩

set_option rv_sym.heap true in
/-- **The headers and the test** (labels 1317 to 1331, and 1587, 1588): `eq_z`'s and `eq_lane`'s headers stored; on
an unchecked transcript to `sample` (1589), else to 1332. -/
theorem aa5a (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → A1317 V r M →
    (∀ r' M', C1589 V r' M' → At V 3178 r' M') → (∀ r' M', A1332 V r' M' → At V 2664 r' M') →
    At V 2634 r M := by
  intro V L need r M hO hC hk1 hk2
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, cpt, bPt, lp, v2, t4, cl, lptr, bL,
    tt, t5, ct, bT, bZ, bN, hP, hSc1, hLy, hB, hTr, hEZ, hEN⟩ := hC
  have hp := hO.hp
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  have s40 : M.getMem (V.sp + 64#64) = V.tr := hP.1.2.2.2.2.2.1
  have htt := tr_top hO
  have hbyte : M.getByte (V.tr + 352#64) = Spec.Transcript.boolByte t5.checked := hTr.1.checked
  have wck : inWindow (V.tr + 352#64) 1 = true := by
    rw [inWindow_iff, BitVec.toNat_add, show (352#64 : Word).toNat = 352 from rfl,
      Nat.mod_eq_of_lt (by simp only [Ent.tr] at htt ⊢; omega)]
    simp only [Ent.tr] at htt ⊢; omega
  have hKR : ∀ (r' : Reg → Word), r' .x9 = r .x9 → r' .x18 = r .x18 → r' .x19 = r .x19 → r' .x21 = r .x21 →
      r' .x26 = r .x26 → r' .x27 = r .x27 → ∀ q ∈ kappaRegs, r' q.1 = r q.1 := by
    intro r' h9 h18 h19 h21 h26 h27 q hq
    simp only [kappaRegs, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have s58 : M.getMem (V.sp + 88#64) = pptr := hP.1.2.2.2.2.2.2.2.2.2
  have hR := hB.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [3178, 2664]
  · rw [s40, hbyte] at hc
    have hf : t5.checked = false := by
      cases hv : t5.checked
      · rfl
      · rw [hv] at hc; exact absurd hc (by decide)
    exact hk1 _ _ (c1589_unchecked hTK hO hP hSc1 hLy hB hTr hEZ hEN hf (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x21 ..).trans s40) ((Tactic.rf_get_x22 ..).trans s58) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..))
  · rw [s40, hbyte] at hc
    have hck : t5.checked = true := by
      cases hv : t5.checked
      · rw [hv] at hc; exact absurd hc (by decide)
      · rfl
    exact hk2 _ _ (a1332_mk hTK hO hP hSc1 hLy hB hTr hEZ hEN hck (Tactic.rf_get_x2 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x12 ..)
      (Tactic.rf_get_x8 ..) (hKR _ (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..)
        (Tactic.rf_get_x21 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)))

/-! ## V-AA, closure 3 (labels 1332 to 1350) -/

/-- **Label 1346, `Zip::new`'s return** (checked): `v2`'s high limb at `0x128`, the `Zip` at `0x2b0` (the weights'
pointer and length, the chunk size `64`, `eq_lane`'s pointer, index `0`, the length `25`). -/
def A1346 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN,
    Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M ∧ Sc1 product s t2 point v1 t3 V.c ∧
    Sc2 v1 t3 lp v2 t4 tt t5 ∧ lp.length = 11 ∧ t5.checked ∧
    Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) (spentL V) r M ∧
    Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) t5 M ∧
    Bufs V point lp tt v2 cpt bPt bL bT bZ bN r M ∧ r .x23 = BitVec.ofNat 64 cpt ∧
    M.getMem (V.sl 0x128) = (Model.limbs v2).2 ∧
    M.getMem (V.sl 0x2b0) = V.m.getMem (V.ca + 56#64) ∧ M.getMem (V.sl 0x2b8) = BitVec.ofNat 64 1600 ∧
    M.getMem (V.sl 0x2c0) = 64#64 ∧ M.getMem (V.sl 0x2c8) = M.getMem (V.sl 0x150) ∧ M.getMem (V.sl 0x2d8) = 0#64 ∧
    M.getMem (V.sl 0x2e0) = 25#64

/-- The four stores of labels 1332 to 1340: `v2`'s high limb, the `Chunks`' pointer, length and size. -/
def st4 (V : Ent) (M : MachineState) (x22 : Word) : MachineState :=
  (((M.setMem (V.sp + 296#64) x22).setMem (V.sp + 1112#64)
    ((M.setMem (V.sp + 296#64) x22).getMem (M.getMem (V.sp + 96#64) + 56#64))).setMem (V.sp + 1120#64)
    ((M.setMem (V.sp + 296#64) x22).getMem (M.getMem (V.sp + 96#64) + 64#64))).setMem (V.sp + 1128#64) 64#64

/-- **What the four stores and `Zip::new` keep and write**, the claim's header read through `0x60`. -/
theorem zip_facts {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r : Reg → Word} {M m1 : MachineState} (hB : Base V bs spent r M) (x22 : Word)
    (s60 : M.getMem (V.sp + 96#64) = V.ca)
    (hF : ∀ a, ¬ StackW V.env V.sp (fun a => (V.sp + 688#64).toNat / 8 * 8 ≤ a.toNat ∧
      a.toNat < (V.sp + 688#64).toNat + 56) a → m1.getMem a = (st4 V M x22).getMem a) :
    KeepHi V M m1 ∧
      (∀ off, off < 0x4e0 → off ≠ 0x128 → off ≠ 0x458 → off ≠ 0x460 → off ≠ 0x468 →
          (off + 8 ≤ 0x2b0 ∨ 0x2e8 ≤ off) →
        m1.getMem (V.sl off) = M.getMem (V.sl off)) ∧
      m1.getMem (V.sl 0x128) = x22 ∧ (st4 V M x22).getMem (V.sp + 1112#64) = V.m.getMem (V.ca + 56#64) ∧
      (st4 V M x22).getMem (V.sp + 1112#64 + 8#64) = BitVec.ofNat 64 1600 ∧
      (st4 V M x22).getMem (V.sp + 1112#64 + 16#64) = 64#64 ∧ V.env.Static (st4 V M x22) := by
  have hfr := hO.frame
  have hsl := hO.pre.2.stackLimit_ge
  have hspn := sp_toNat hO
  have t : ∀ off, off < 0x4e0 → V.env.stackLimit.toNat ≤ (V.sl off).toNat ∧ (V.sl off).toNat < V.top.toNat :=
    fun off ho => by rw [show (V.sl off).toNat = _ from sl_toNat hO ho]; omega
  have ne : ∀ a b, a < 0x4e0 → b < 0x4e0 → a ≠ b → V.sl a ≠ V.sl b := fun a b ha hb h => slot_ne hO ha hb h
  have g : ∀ {X : MachineState} {a b : Nat} {v : Word}, a < 0x4e0 → b < 0x4e0 → a ≠ b →
      (X.setMem (V.sl b) v).getMem (V.sl a) = X.getMem (V.sl a) := fun ha hb h =>
    MachineState.getMem_setMem_ne (ne _ _ ha hb h)
  have hK4 : KeepHi V M (st4 V M x22) := (((KeepHi.store (t 0x128 (by decide)).1 (t 0x128 (by decide)).2).setm
    (t 0x458 (by decide)).1 (t 0x458 (by decide)).2).setm (t 0x460 (by decide)).1 (t 0x460 (by decide)).2).setm
    (t 0x468 (by decide)).1 (t 0x468 (by decide)).2
  have h688 : (V.sp + 688#64).toNat = V.top.toNat - 0x4e0 + 688 := sl_toNat hO (off := 688) (by decide)
  have hK1 : KeepHi V (st4 V M x22) m1 := fun a ha => hF a fun hw => by
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ha ⟨by omega, by omega⟩
  have hca := ca_off hO
  have hc56 : (V.ca + 56#64).toNat = V.ca.toNat + 56 := (hdr_kept hO hB (k := 56) (by decide)).1
  have hc64 : (V.ca + 64#64).toNat = V.ca.toNat + 64 := (hdr_kept hO hB (k := 64) (by decide)).1
  have h56 : (M.setMem (V.sp + 296#64) x22).getMem (V.ca + 56#64) = M.getMem (V.ca + 56#64) :=
    MachineState.getMem_setMem_ne fun e => by
      have := t 0x128 (by decide); simp only [Ent.sl] at this; rw [← e, hc56] at this; omega
  have h64 : (M.setMem (V.sp + 296#64) x22).getMem (V.ca + 64#64) = M.getMem (V.ca + 64#64) :=
    MachineState.getMem_setMem_ne fun e => by
      have := t 0x128 (by decide); simp only [Ent.sl] at this; rw [← e, hc64] at this; omega
  have hhd := claim_hdr hO hB
  have hw16 : V.c.weights.length = 1600 := hO.vl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ne' : ∀ a b : Nat, a < 0x4e0 → b < 0x4e0 → a ≠ b →
      V.sp + BitVec.ofNat 64 a ≠ V.sp + BitVec.ofNat 64 b :=
    fun a b ha hb h => slot_ne hO ha hb h
  refine ⟨hK4.trans hK1, fun off ho h1 h2 h3 h4 h5 => ?_, ?_, ?_, ?_, ?_, static_keep hB.2.2.2.1 hK4⟩
  · have tt : (V.sl off).toNat = V.top.toNat - 0x4e0 + off := sl_toNat hO ho
    rw [hF _ fun hw => by rcases hw with ⟨-, h⟩ | ⟨ha1, ha2⟩ <;> omega]
    simp only [st4, s60]
    exact (g (b := 0x468) ho (by decide) h4).trans ((g (b := 0x460) ho (by decide) h3).trans
      ((g (b := 0x458) ho (by decide) h2).trans (g (b := 0x128) ho (by decide) h1)))
  · have tt : (V.sl 0x128).toNat = V.top.toNat - 0x4e0 + 0x128 := sl_toNat hO (by decide)
    rw [hF _ fun hw => by rcases hw with ⟨-, h⟩ | ⟨ha1, ha2⟩ <;> omega]
    simp only [st4]
    exact (g (b := 0x468) (by decide) (by decide) (by decide)).trans ((g (b := 0x460) (by decide) (by decide)
      (by decide)).trans ((g (b := 0x458) (by decide) (by decide) (by decide)).trans MachineState.getMem_setMem_eq))
  · simp only [st4, s60]
    rw [MachineState.getMem_setMem_ne (ne' 1112 1128 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne' 1112 1120 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_eq, h56]
    exact (hdr_kept hO hB (k := 56) (by decide)).2.2.1
  · simp only [st4, s60, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    rw [MachineState.getMem_setMem_ne (ne' 1120 1128 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_eq, h64, hhd.2.1, hw16]
  · simp only [st4, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact MachineState.getMem_setMem_eq

/-- **`eq_lane` has 32 elements.** -/
theorem eqLane_len {lp : List E} (hll : lp.length = 11) : (Model.eqKernelRust (lp.drop 6)).length = 32 := by
  rw [eqKernelRust_length (by rw [List.length_drop, hll]; decide), List.length_drop, hll]; rfl

/-- **Label 1346 from `Zip::new`'s return.** -/
theorem aa5b1_post (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E}
    {t3 : Model.TState} {lp : List E} {v2 : E} {t4 : Model.TState} {tt : List E} {t5 : Model.TState} {cpt : Nat}
    {bPt bL bT bZ bN : List Hole} {r r' : Reg → Word} {M m1 : MachineState}
    (hP : Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M) (hSc1 : Sc1 product s t2 point v1 t3 V.c)
    (hSc2 : Sc2 v1 t3 lp v2 t4 tt t5) (hll : lp.length = 11) (hck : t5.checked)
    (hB : Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) (spentL V) r M)
    (hTr : Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) t5 M)
    (hBf : Bufs V point lp tt v2 cpt bPt bL bT bZ bN r M) (h23 : r .x23 = BitVec.ofNat 64 cpt)
    (hF : ∀ a, ¬ StackW V.env V.sp (fun a => (V.sp + 688#64).toNat / 8 * 8 ≤ a.toNat ∧
      a.toNat < (V.sp + 688#64).toNat + 56) a → m1.getMem a = (st4 V M (Model.limbs v2).2).getMem a)
    (hS : V.env.Static m1) (hc : m1.code = (st4 V M (Model.limbs v2).2).code)
    (z0 : m1.getMem (V.sp + 688#64) = (st4 V M (Model.limbs v2).2).getMem (V.sp + 1112#64))
    (z8 : m1.getMem (V.sp + 688#64 + 8#64) = (st4 V M (Model.limbs v2).2).getMem (V.sp + 1112#64 + 8#64))
    (z16 : m1.getMem (V.sp + 688#64 + 16#64) = (st4 V M (Model.limbs v2).2).getMem (V.sp + 1112#64 + 16#64))
    (z24 : m1.getMem (V.sp + 688#64 + 24#64) = M.getMem (V.sl 336))
    (z40 : m1.getMem (V.sp + 688#64 + 40#64) = 0#64)
    (z48 : m1.getMem (V.sp + 688#64 + 48#64) = BitVec.ofNat 64 (ZipNew.zipLen
      ((st4 V M (Model.limbs v2).2).getMem (V.sp + 1112#64 + 8#64)).toNat
      ((st4 V M (Model.limbs v2).2).getMem (V.sp + 1112#64 + 16#64)).toNat (M.getMem (V.sl 336))
      (M.getMem (V.sl 336) + M.getMem (V.sl 320) <<< 4)))
    (h2 : r' .x2 = V.sp) (h23' : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25)
    (hKR : ∀ q ∈ kappaRegs, r' q.1 = r q.1) : A1346 V r' m1 := by
  have s60 : M.getMem (V.sp + 96#64) = V.ca := hP.1.2.2.2.2.2.2.2.1
  obtain ⟨hK, hsk, w128, w0, w8, w16, -⟩ := zip_facts hO hB (Model.limbs v2).2 s60 hF
  have hH := hB.2.2.2.2.2
  have hsv : Saved V m1 := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hB.2.1 k hk
  have hc' : m1.code = M.code := hc.trans (by simp only [st4, MachineState.code_setMem])
  have hsl := hO.pre.2.stackLimit_ge
  have hblk : ∀ d ∈ bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN, ∀ a : Word, d.Mem a.toNat →
      m1.getMem a = M.getMem a := fun d hd a ha => by
    have := own_block hO hH hd
    simp only [Hole.Mem, Hole.stop] at ha
    exact hK a fun h => by omega
  have hP' := hP.keep (fun off ho => hsk off (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun d hd a ha => hblk d (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hd)))))) a ha) hKR
  have hBf' := bufs_keep hO hH hK hBf (fun c hc => by
      simp only [List.mem_append] at hc ⊢; rcases hc with (((hc | hc) | hc) | hc) | hc <;> simp [hc])
    (fun off h1 h2' _ => hsk off (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) h24 h25
  have s140 : M.getMem (V.sl 320) = BitVec.ofNat 64 32 := by
    obtain ⟨-, -, -, -, -, -, ⟨cn, nptr, -, -, h140, -⟩⟩ := hBf
    rw [eqLane_len hll] at h140; exact h140
  have hz : ZipNew.zipLen 1600 64 (M.getMem (V.sl 336)) (M.getMem (V.sl 336) + BitVec.ofNat 64 32 <<< 4) = 25 := by
    unfold ZipNew.zipLen
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
    decide
  refine ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt, bL,
    bT, bZ, bN, hP', hSc1, hSc2, hll, hck, base_keep hO hB hK hS hc' hsv h2, tr_keep hTK hO hTr hK, hBf',
    h23'.trans h23, w128, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact z0.trans w0
  · simpa only [Ent.sl, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using z8.trans w8
  · simpa only [Ent.sl, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using z16.trans w16
  · have := z24.trans (hsk 0x150 (by decide) (by decide) (by decide) (by decide) (by decide) (.inl (by decide))).symm
    simpa only [Ent.sl, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using this
  · simpa only [Ent.sl, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using z40
  · rw [w8, w16, s140, show (BitVec.ofNat 64 1600).toNat = 1600 from rfl, show (64#64 : Word).toNat = 64 from rfl,
      hz] at z48
    simpa only [Ent.sl, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using z48

set_option linter.unusedTactic false in
set_option rv_sym.heap true in
/-- **`Zip::new`** (labels 1332 to 1345), checked: to its return (`A1346`). -/
theorem aa5b1 (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → A1332 V r M →
    (∀ r' M', A1346 V r' M' → At V 2692 r' M') → At V 2664 r M := by
  intro V L need r M hO hC hk
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt, bL,
    bT, bZ, bN, hP, hSc1, hSc2, hll, hck, hB, hTr, hBf, h23, h22, h12, h8⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nZ, hZN, hnZ⟩ := hO.callees.2.2.2.2.2.2.2.2.2.2.1
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hstkZ : V.env.stackLimit.toNat + nZ ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  have hsl := hO.pre.2.stackLimit_ge
  have s60 : M.getMem (V.sp + 96#64) = V.ca := hP.1.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, w56, a56, w64, a64⟩ := (claim_hdr hO hB).2.2
  have t : ∀ off, off < 0x4e0 → V.env.stackLimit.toNat ≤ (V.sl off).toNat ∧ (V.sl off).toNat < V.top.toNat :=
    fun off ho => by rw [show (V.sl off).toNat = _ from sl_toNat hO ho]; omega
  have hK4 : KeepHi V M (st4 V M (Model.limbs v2).2) := (((KeepHi.store (t 0x128 (by decide)).1
    (t 0x128 (by decide)).2).setm (t 0x458 (by decide)).1 (t 0x458 (by decide)).2).setm (t 0x460 (by decide)).1
    (t 0x460 (by decide)).2).setm (t 0x468 (by decide)).1 (t 0x468 (by decide)).2
  have t1112 : (V.sp + 1112#64).toNat = V.top.toNat - 0x4e0 + 1112 := sl_toNat hO (off := 1112) (by decide)
  have hR := And.intro hB.1 (And.intro h22 (And.intro h23 (And.intro h12 h8)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [2692] with [hL, hnZ] using [hZN]
  all_goals try (rw [s60]; first | exact w56 | exact w64 | exact a56 | exact a64)
  all_goals try exact static_keep hB.2.2.2.1 hK4
  · right
    rw [show (V.sp + 1112#64).toNat / 8 * 8 = (V.sp + 1112#64).toNat by omega,
      show ((V.sp + 1112#64).toNat + 24 + 7) / 8 * 8 - (V.sp + 1112#64).toNat = 24 by omega, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    exact ⟨(hO.slot (off := 1112) (w := 24) (by decide)).1, .inr (by omega)⟩
  · have hF : ∀ a, ¬ StackW V.env V.sp (fun a => (V.sp + 688#64).toNat / 8 * 8 ≤ a.toNat ∧
        a.toNat < (V.sp + 688#64).toNat + 56) a → m1.getMem a = (st4 V M (Model.limbs v2).2).getMem a :=
      fun a ha => hret1_14 a fun hw => ha hw
    refine hk _ _ (aa5b1_post hTK hO hP hSc1 hSc2 hll hck hB hTr hBf h23 hF hret1_15 hret1_23 hret1_16 hret1_17
      hret1_18 hret1_19 hret1_21 hret1_22 (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x23 ..).trans h23.symm)
      (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) ?_)
    intro q hq
    simp only [kappaRegs, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Tactic.rf_get_x9 ..
    · exact Tactic.rf_get_x18 ..
    · exact Tactic.rf_get_x19 ..
    · exact Tactic.rf_get_x21 ..
    · exact Tactic.rf_get_x26 ..
    · exact Tactic.rf_get_x27 ..

/-- **The claim's weights as a slice** at a cut, its pointer as the entry's header has it. -/
theorem weights_eslice {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r : Reg → Word} {M : MachineState} (hB : Base V bs spent r M) (sp : Word) :
    ESliceH V.env sp (V.m.getMem (V.ca + 56#64)) (BitVec.ofNat 64 V.c.weights.length) V.c.weights M := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hkc, hcb, -⟩, hva⟩ := hO.vl
  obtain ⟨bm, bp, bw, -, -, -, hwv, hbs⟩ := hkc
  have hbv : ∀ b ∈ bw, b ∈ V.live := fun b hb => hcb b (by rw [hbs]; simp [hb])
  have hw16 : V.c.weights.length = 1600 := hva.2.2.2.2.2.2.2.2.2.2
  have hP : M.getMem (V.ca + BitVec.ofNat 64 (48 + 8)) = V.m.getMem (V.ca + 56#64) :=
    (hdr_kept hO hB (k := 56) (by decide)).2.2.1
  have hz := fun z (hz : z < V.c.weights.length) => claim_vec_rd hO hB (off := 48) (by decide)
    (show EVecAtH V.m (V.ca + BitVec.ofNat 64 48) _ bw from hwv) hbv hz
  have hsl := hO.pre.2.stackLimit_ge
  obtain ⟨-, -, h8, hlo, hhi, -, -⟩ := hz 0 (by omega)
  rw [hP] at h8 hlo hhi
  refine ⟨rfl, ⟨by simp only [List.length_map, GenF.Layouts.E.byteSize]; omega, fun k hk => ?_⟩, .inr ⟨h8, ?_,
    .inl (by simp only [GenF.Layouts.E.byteSize]; omega)⟩⟩
  · simp only [List.length_map] at hk
    obtain ⟨-, -, -, -, -, e0, e1⟩ := hz k hk
    rw [hP] at e0 e1
    simp only [List.getElem_map, EAtH, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1,
      BitVec.add_zero, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact ⟨e0, e1⟩
  · rw [inWindow_iff]; simp only [GenF.Layouts.E.byteSize]; omega

/-- **Closure 3's `Map`** after the store of `&eq_z` (label 1347): label 1346's `Zip`, the claim's weights, `eq_lane`
and `eq_z` as `SumLocal.MapAt` reads them. -/
theorem mapAt_mk {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {r : Reg → Word} {M : MachineState} {point lp tt : List E} {v2 : E} {cpt : Nat}
    {bPt bL bT bZ bN : List Hole} (hB : Base V bs (spentL V) r M) (hll : lp.length = 11)
    (hBf : Bufs V point lp tt v2 cpt bPt bL bT bZ bN r M) (hsub : ∀ c ∈ bPt ++ bL ++ bT ++ bZ ++ bN, c ∈ bs)
    (z0 : M.getMem (V.sl 0x2b0) = V.m.getMem (V.ca + 56#64)) (z8 : M.getMem (V.sl 0x2b8) = BitVec.ofNat 64 1600)
    (z16 : M.getMem (V.sl 0x2c0) = 64#64) (z24 : M.getMem (V.sl 0x2c8) = M.getMem (V.sl 0x150))
    (z40 : M.getMem (V.sl 0x2d8) = 0#64) (z48 : M.getMem (V.sl 0x2e0) = 25#64) :
    SumLocal.MapAt V.env V.sp (V.sp + 688#64) V.c.weights (Model.eqKernelRust (lp.take 6))
      (Model.eqKernelRust (lp.drop 6)) (M.setMem (V.sp + 744#64) (V.sp + 616#64)) := by
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hsl := hO.pre.2.stackLimit_ge
  have t744 : (V.sp + 744#64).toNat = V.top.toNat - 0x4e0 + 744 := sl_toNat hO (off := 744) (by decide)
  have hK : KeepHi V M (M.setMem (V.sp + 744#64) (V.sp + 616#64)) := KeepHi.store (by omega) (by omega)
  have hsk : ∀ off, off < 0x4e0 → off ≠ 0x2e8 →
      (M.setMem (V.sp + 744#64) (V.sp + 616#64)).getMem (V.sl off) = M.getMem (V.sl off) := fun off ho hne =>
    MachineState.getMem_setMem_ne (slot_ne hO ho (by decide) hne)
  have hsv : Saved V (M.setMem (V.sp + 744#64) (V.sp + 616#64)) := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (by omega)]; exact hB.2.1 k hk
  have hB' := base_keep hO hB hK (static_keep hB.2.2.2.1 hK) (by simp only [MachineState.code_setMem]) hsv hB.1
  have hH' := hB'.2.2.2.2.2
  have hw16 : V.c.weights.length = 1600 := hO.vl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hBf' := bufs_keep hO hB.2.2.2.2.2 hK hBf hsub (fun off h1 h2 _ => hsk off (by omega) (by omega)) rfl rfl
  obtain ⟨-, -, -, -, -, hEZ, ⟨cn, nptr, -, s150, -, hEN⟩⟩ := hBf'
  have hel := eqLane_len hll
  have hzl : (Model.eqKernelRust (lp.take 6)).length = 64 := by
    rw [eqKernelRust_length (by rw [List.length_take, hll]; decide), List.length_take, hll]; rfl
  have t688 : (V.sp + 688#64).toNat = V.top.toNat - 0x4e0 + 688 := sl_toNat hO (off := 688) (by decide)
  have t616 : (V.sp + 616#64).toNat = V.top.toNat - 0x4e0 + 616 := sl_toNat hO (off := 616) (by decide)
  have e0 : (M.setMem (V.sp + 744#64) (V.sp + 616#64)).getMem (V.sp + 688#64) = V.m.getMem (V.ca + 56#64) :=
    (hsk 0x2b0 (by decide) (by decide)).trans z0
  have e8 : (M.setMem (V.sp + 744#64) (V.sp + 616#64)).getMem (V.sp + 688#64 + 8#64) = BitVec.ofNat 64 1600 := by
    simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd]
    exact (hsk 0x2b8 (by decide) (by decide)).trans z8
  have e16 : (M.setMem (V.sp + 744#64) (V.sp + 616#64)).getMem (V.sp + 688#64 + 16#64) = 64#64 := by
    simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd]
    exact (hsk 0x2c0 (by decide) (by decide)).trans z16
  have e24 : (M.setMem (V.sp + 744#64) (V.sp + 616#64)).getMem (V.sp + 688#64 + 24#64) = nptr := by
    simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd]
    exact (hsk 0x2c8 (by decide) (by decide)).trans (z24.trans ((hsk 0x150 (by decide) (by decide)).symm.trans s150))
  have e40 : (M.setMem (V.sp + 744#64) (V.sp + 616#64)).getMem (V.sp + 688#64 + 40#64) = 0#64 := by
    simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd]
    exact (hsk 0x2d8 (by decide) (by decide)).trans z40
  have e48 : (M.setMem (V.sp + 744#64) (V.sp + 616#64)).getMem (V.sp + 688#64 + 48#64) = 25#64 := by
    simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd]
    exact (hsk 0x2e0 (by decide) (by decide)).trans z48
  have e56 : (M.setMem (V.sp + 744#64) (V.sp + 616#64)).getMem (V.sp + 688#64 + 56#64) = V.sp + 616#64 := by
    simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd]
    exact MachineState.getMem_setMem_eq
  have hae := hO.hae
  have hblk : ∀ b ∈ bZ, V.env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ V.env.alloc.top ∧ b.addr % 8 = 0 :=
    fun b hb => by
      have := own_block hO hH' (hsub b (by simp [hb]))
      rw [hae]; simp only [AllocEnv.image]; omega
  have hwin : 0x10000000 ≤ V.env.alloc.bottom ∧ V.env.alloc.top ≤ 0x78000000 := by
    rw [hae]; simp only [AllocEnv.image]; omega
  have hws := weights_eslice hO hB' V.sp
  rw [hw16] at hws
  refine ⟨by rw [t688]; omega, (hO.slot (off := 688) (w := 64) (by decide)).1, .inr (by rw [t688]; omega),
    by rw [e0, e8]; exact hws, e16, by rw [e24]; exact ebuf_eslice hO hH' hEN (fun d hd => hsub d (by simp [hd])) V.sp,
    e40, by rw [e48, hw16, hel]; rfl, by rw [e56, t616]; omega, by rw [e56]; exact (hO.slot (off := 616) (w := 24)
      (by decide)).1, by rw [e56]; exact .inr (by rw [t616]; omega), ?_⟩
  rw [e56]
  exact evec_eslice hEZ hblk hwin

/-- **Label 1351 from closure 3's return.** -/
theorem c1351_mk (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E}
    {t3 : Model.TState} {lp : List E} {v2 : E} {t4 : Model.TState} {tt : List E} {t5 : Model.TState} {cpt : Nat}
    {bPt bL bT bZ bN : List Hole} {al : E} {r r' : Reg → Word} {M m1 : MachineState}
    (hP : Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M) (hSc1 : Sc1 product s t2 point v1 t3 V.c)
    (hSc2 : Sc2 v1 t3 lp v2 t4 tt t5) (hck : t5.checked)
    (hB : Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) (spentL V) r M)
    (hTr : Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) t5 M)
    (hBf : Bufs V point lp tt v2 cpt bPt bL bT bZ bN r M) (h23 : r .x23 = BitVec.ofNat 64 cpt)
    (s128 : M.getMem (V.sl 0x128) = (Model.limbs v2).2) (hK : KeepHi V M m1)
    (hsk : ∀ off, off < 0x4e0 → off ≠ 0x2e8 → m1.getMem (V.sl off) = M.getMem (V.sl off))
    (hS : V.env.Static m1) (hc : m1.code = M.code)
    (hal : Model.atLocalRust V.c.weights (Model.eqKernelRust (lp.take 6)) (Model.eqKernelRust (lp.drop 6)) = some al)
    (h2 : r' .x2 = V.sp) (h10 : r' .x10 = (Model.limbs al).1) (h11 : r' .x11 = (Model.limbs al).2)
    (h23' : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25)
    (hKR : ∀ q ∈ kappaRegs, r' q.1 = r q.1) : C1351 V r' m1 := by
  have hH := hB.2.2.2.2.2
  have hsl := hO.pre.2.stackLimit_ge
  have hsv : Saved V m1 := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (by omega)]; exact hB.2.1 k hk
  have hblk : ∀ d ∈ bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN, ∀ a : Word, d.Mem a.toNat →
      m1.getMem a = M.getMem a := fun d hd a ha => by
    have := own_block hO hH hd
    simp only [Hole.Mem, Hole.stop] at ha
    exact hK a fun h => by omega
  obtain ⟨hMid, hbE, s210, s238, hKS, -⟩ := hP.keep (fun off ho => hsk off (by omega) (by omega))
    (fun d hd a ha => hblk d (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hd)))))) a ha) hKR
  have hKR' : KRg s kappaRegs r' := fun q hq => (hKR q hq).trans (hP.2.2.2.2.2 q hq)
  have hBf' := bufs_keep hO hH hK hBf (fun c hc => by
      simp only [List.mem_append] at hc ⊢; rcases hc with (((hc | hc) | hc) | hc) | hc <;> simp [hc])
    (fun off h1 h2' _ => hsk off (by omega) (by omega)) h24 h25
  exact ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt, bL,
    bT, bZ, bN, al, hMid, hbE, s210, hSc1, hSc2, hck, base_keep hO hB hK hS hc hsv h2, tr_keep hTK hO hTr hK, hBf',
    s238, hal, ⟨h10, h11⟩, h23'.trans h23, hKS, hKR', (hsk _ (by decide) (by decide)).trans s128⟩

set_option maxHeartbeats 310000 in
-- one executor run: 5 instructions and closure 3, its `Map` read through the store of `&eq_z`
set_option rv_sym.heap true in
/-- **Closure 3** (labels 1346 to 1350): `at_local`, to its return (`C1351`). -/
theorem aa5b2 (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → A1346 V r M →
    (∀ r' M', C1351 V r' M' → At V 2702 r' M') → At V 2692 r M := by
  intro V L need r M hO hC hk
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt, bL,
    bT, bZ, bN, hP, hSc1, hSc2, hll, hck, hB, hTr, hBf, h23, s128, z0, z8, z16, z24, z40, z48⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nS, hSL, hnS⟩ := hO.callees.2.2.2.2.2.2.2.2.2.2.2.1
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hstkS : V.env.stackLimit.toNat + nS ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  have hsl := hO.pre.2.stackLimit_ge
  have hSL' := keepAbove (hSL V.c.weights (Model.eqKernelRust (lp.take 6)) (Model.eqKernelRust (lp.drop 6)))
  have hm := fun (_ : True) => mapAt_mk hO hB hll hBf (fun c hc => by
      simp only [List.mem_append] at hc ⊢; rcases hc with (((hc | hc) | hc) | hc) | hc <;> simp [hc])
    z0 z8 z16 z24 z40 z48
  have t744 : (V.sp + 744#64).toNat = V.top.toNat - 0x4e0 + 744 := sl_toNat hO (off := 744) (by decide)
  have hK : KeepHi V M (M.setMem (V.sp + 744#64) (V.sp + 616#64)) := KeepHi.store (by omega) (by omega)
  have hw16 : V.c.weights.length = 1600 := hO.vl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hal := Model.atLocalRust_eq V.c.weights lp hw16 hll
  have hR := hB.1
  unfold At
  rv_introT hR
  have e688 : (M.setMem (V.sp + 744#64) (V.sp + 616#64)).getMem (V.sp + 688#64) = M.getMem (V.sp + 688#64) :=
    MachineState.getMem_setMem_ne (slot_ne hO (a := 688) (b := 744) (by decide) (by decide) (by decide))
  have e712 : (M.setMem (V.sp + 744#64) (V.sp + 616#64)).getMem (V.sp + 688#64 + 24#64) =
      M.getMem (V.sp + 712#64) := by
    simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd]
    exact MachineState.getMem_setMem_ne (slot_ne hO (a := 712) (b := 744) (by decide) (by decide) (by decide))
  rv_symTH hp stop [2702] with [hL, hnS] using [hSL']
  · exact static_keep hB.2.2.2.1 hK
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact (hm trivial).2.2.2.1.1
  · rw [← e688]; exact (hm trivial).2.2.2.1.2.1.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact (hm trivial).2.2.2.1.2.1.2
  · rw [← e688]; exact (hm trivial).2.2.2.1.2.2
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact (hm trivial).2.2.2.2.1
  · rw [← e712]; exact (hm trivial).2.2.2.2.2.1.2.1.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact (hm trivial).2.2.2.2.2.1.2.1.2
  · rw [← e712]; exact (hm trivial).2.2.2.2.2.1.2.2
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact (hm trivial).2.2.2.2.2.2.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact (hm trivial).2.2.2.2.2.2.2.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact (hm trivial).2.2.2.2.2.2.2.2.2.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact (hm trivial).2.2.2.2.2.2.2.2.2.2.2.1
  · exact (hm trivial).2.2.2.2.2.2.2.2.2.2.2.2.1.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact (hm trivial).2.2.2.2.2.2.2.2.2.2.2.2.1.2
  · exact (hm trivial).2.2.2.2.2.2.2.2.2.2.2.2.2
  · intro fr st r' m' hs _
    have hn := hs.2
    rw [hal] at hn; exact absurd hn (by simp)
  · obtain ⟨v, hv, h10, h11⟩ := hret1_16
    have hab := hret1_17
    rw [hal, Option.some.injEq] at hv
    subst hv
    have hK1 : KeepHi V (M.setMem (V.sp + 744#64) (V.sp + 616#64)) m1 := KeepHi.call hO hret1_14
    have hsk : ∀ off, off < 0x4e0 → off ≠ 0x2e8 → m1.getMem (V.sl off) = M.getMem (V.sl off) :=
        fun off ho hne => by
      have t : (V.sl off).toNat = _ := sl_toNat hO ho
      rw [hab _ (by rw [BitVec.le_def, t, hspn]; omega)]
      exact MachineState.getMem_setMem_ne (slot_ne hO ho (by decide) hne)
    refine hk _ _ (c1351_mk hTK hO hP hSc1 hSc2 hck hB hTr hBf h23 s128 (hK.trans hK1) hsk hret1_15
      (hret1_18.trans (by simp only [MachineState.code_setMem])) hal (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x10 ..).trans h10) ((Tactic.rf_get_x11 ..).trans h11) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) ?_)
    intro q hq
    simp only [kappaRegs, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Tactic.rf_get_x9 ..
    · exact Tactic.rf_get_x18 ..
    · exact Tactic.rf_get_x19 ..
    · exact Tactic.rf_get_x21 ..
    · exact Tactic.rf_get_x26 ..
    · exact Tactic.rf_get_x27 ..

/-! ## V-AA, composed -/

/-- **From label 1282**: the second `sumcheck`'s `Ok` to `next_scalars(3)`'s return, its `Err` forwarded. -/
theorem aa2_all (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → A1282 V r M →
    (∀ r' M', A1298 V r' M' → At V 2596 r' M') → (∀ r' M', C1497 V r' M' → At V 2994 r' M') →
        At V 2564 r M := by
  intro V L need r M hO hC hk1 hk2
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, bPt, hP, h20, hSc1, hEP, h25, h22,
    hm⟩ := hC
  rcases hrun : (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 with _ | ⟨⟨lp, v2⟩, t4⟩ <;>
    rw [hrun] at hm
  · obtain ⟨hB, s2b0, hnf⟩ := hm
    exact aa2err hO hP hSc1 hEP h22 hrun hB s2b0 hnf hk2
  · obtain ⟨bL, hB, hTr, hEL, hEV⟩ := hm
    exact aa2 hTK hO hP h20 hSc1 hEP h25 h22 hrun hB hTr hEL hEV hk1

/-- **From label 1298**: `next_scalars(3)`'s `Ok` to the second kernel's return, its `Err` forwarded. -/
theorem aa3_all (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → A1298 V r M →
    (∀ r' M', A1317 V r' M' → At V 2634 r' M') → (∀ r' M', C1508 V r' M' → At V 3016 r' M') →
        At V 2596 r M := by
  intro V L need r M hO hC hk1 hk2
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, cpt, bPt, lp, v2, t4, cl, lptr, bL,
    hP, hSc1, hrun2, hll, h23, h20, hpt, s178, s180, hEL, s160, h22, h8, hm⟩ := hC
  rcases hrun : (Model.TM.nextScalars 3).run t4 with _ | ⟨tt, t5⟩ <;> rw [hrun] at hm
  · obtain ⟨hB, s2b0, hnf⟩ := hm
    exact aa3err hO hP hSc1 hrun2 h23 hpt s178 s180 hEL hrun hB s2b0 hnf hk2
  · obtain ⟨bT, hB, hTr, hET⟩ := hm
    exact aa3 hTK hO hP hSc1 hrun2 hll h23 hpt s178 s180 hEL s160 h22 h8 hrun hB hTr hET
      fun r' M' h => aa4 hTK V L need r' M' hO h hk1

set_option linter.unusedVariables false in
-- `hNB` is used through `aa1`
/-- **V-AA** (`GAA`, labels 1267 to 1350), from T's announced `TranscriptAtH.keep`, where the second `sumcheck`'s
eleven `None`s (264 bytes of the static data) end below the stack limit (the environment fact `GAA` lacks: see
`nones`). -/
theorem gAA_nb (hTK : TrKeepT) : ∀ V L need r M, Ok V L need →
    L.d_c264_44b8aa4d.addr.toNat + 264 ≤ V.env.stackLimit.toNat → C1267 V r M →
    (∀ r' M', C1351 V r' M' → At V 2702 r' M') → (∀ r' M', C1589 V r' M' → At V 3178 r' M') →
    (∀ r' M', C1487 V r' M' → At V 2974 r' M') → (∀ r' M', C1497 V r' M' → At V 2994 r' M') →
    (∀ r' M', C1508 V r' M' → At V 3016 r' M') → At V 2534 r M := by
  intro V L need r M hO hNB hC k1351 k1589 k1487 k1497 k1508
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, hMid, hbE, s210, s238, h20, hKS, hKR, hm⟩ := hC
  have hP : Pfx V product t1 pcap pptr bP s t2 mptr bM eptr bE r M := ⟨hMid, hbE, s210, s238, hKS, hKR⟩
  rcases hrun : (Model.TM.sumcheck (Model.polyEvalRust product s) 3 (V.c.point.map some)).run t2 with
    _ | ⟨⟨point, v1⟩, t3⟩ <;> rw [hrun] at hm
  · obtain ⟨hB, s2b0, hnf⟩ := hm
    exact aa0 hO hMid hbE s210 s238 hB s2b0 hrun hnf k1487
  · obtain ⟨bPt, hB, hTr, s2b0, hEP, s2c0, s2c8, s2d0⟩ := hm
    refine aa1 hO hNB hP h20 hrun hB hTr s2b0 hEP s2c0 s2c8 s2d0 fun r' M' h => ?_
    refine aa2_all hTK V L need r' M' hO h (fun r'' M'' h' => ?_) k1497
    refine aa3_all hTK V L need r'' M'' hO h' (fun r3 M3 h3 => ?_) k1508
    exact aa5a hTK V L need r3 M3 hO h3 k1589 fun r4 M4 h4 =>
      aa5b1 hTK V L need r4 M4 hO h4 fun r5 M5 h5 => aa5b2 hTK V L need r5 M5 hO h5 k1351

/-- **V-AA** (`GAA`), from T's announced `TranscriptAtH.keep`, the static slice's bound from `Ok.hNB`. -/
theorem gAA_of (hTK : TrKeepT) : GAA :=
  fun V L need r M hO => gAA_nb hTK V L need r M hO hO.hNB

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gAA_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gAA_of

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gAA_nb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gAA_nb
