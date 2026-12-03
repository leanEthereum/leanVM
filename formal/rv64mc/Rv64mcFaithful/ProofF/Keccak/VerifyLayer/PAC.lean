/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PAC

  **V-AC of `verify_layer`** (`GAC`, labels 1589 to 1657): `beta = sample()` (T's `SampleC` on the transcript's
  sponge, carried back to the transcript by T's announced `TranscriptAtH.of_sponge`, `TrSpongeT`), the 25 lane
  weights (closure 4), the next weights (closure 5, `from_iter`), the new value `t[0] + beta (t[1] + beta t[2])` by
  two `E::mul`s, `linear_transpose` into the result's slot, and the result's claim; the composed run equation of
  `Model.verifyLayerRust` that label 1658 carries. The transcript is kept by T's announced `TranscriptAtH.keep`
  (`TrKeepT`).

  The part is cut after each callee: `A1592` (`sample`'s return), `A1603` (closure 4's), `A1613` (closure 5's),
  `A1634` (the second `E::mul`'s).

  ## Main definitions

  * `Ac`, `A1592`, `A1603`, `Nx`, `A1613`, `st4b`, `A1634`, `InRes`, `st8`

  ## Main results

  * `grindBits2`, `vl_some` (the Model's run, `some`)
  * `bufs_blk`, `Ac.keep`, `st4b_facts`, `ac2_post`
  * `ac1a` (to 1592), `ac1b` (to 1603), `st4b_get`, `ac2` (to 1613), `Nx.keep`, `mul2_limbs`, `ac3` (to 1634)
  * `res_facts`, `tr_res`, `base_res`, `evec_of_ebuf`, `ltcall_keep`, `st8_facts`, `add_limbs`, `ac4_post`, `ac4`
    (to 1658)
  * `gAC_of`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PAAx

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.Spec.Keccak.LaneWeights (laneWeights)

/-! ## The Model's side -/

/-- **The second grind's bits**: `grinding_bits(2)` is `0`. -/
theorem grindBits2 : Model.grindingBitsRust (BitVec.ofNat 128 2) = 0 := by decide

/-- **`verify_layer`'s run, `some`**: every step succeeds, the layer's check passes or is skipped, and the
transpose of the next weights is `w`. -/
theorem vl_some {shape : Model.KeccakShape} {step : Nat} {c : KeccakClaim} {t t1 tg t2 t3 t4 t5 : Model.TState}
    {product point lp tt w : List E} {s v1 v2 : E}
    (hns : (Model.TM.nextScalars 47).run t = some (product, t1))
    (hpc : (vlCheck1 shape step c product).run t1 = some ((), t1))
    (hg : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = some ((), tg))
    (hs : Model.TM.sample.run tg = some (s, t2))
    (h1 : (Model.TM.sumcheck (Model.polyEvalRust product s) 3 (c.point.map some)).run t2 = some ((point, v1), t3))
    (h2 : (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 = some ((lp, v2), t4))
    (h3 : (Model.TM.nextScalars 3).run t4 = some (tt, t5))
    (hc : (vlCheck2 c (Model.sumRust (Model.instanceWeightsRust s)) lp v2 tt).run t5 = some ((), t5))
    (hw : Model.linearTransposeRust (Model.nextWeightsRust (Model.eqKernelRust (lp.take 6))
      (Model.eqKernelRust (lp.drop 6)) t5.sponge.sample.1) = some w) :
    (Model.verifyLayerRust shape step c).run t = some (⟨tt.getD 0 0 + t5.sponge.sample.1 * (tt.getD 1 0 +
      t5.sponge.sample.1 * tt.getD 2 0), Model.instanceWeightsRust s, point, w⟩,
      { t5 with sponge := t5.sponge.sample.2 }) := by
  simp only [vlCheck1] at hpc
  simp only [vlCheck2] at hc
  simp only [Model.verifyLayerRust, StateT.run_bind, hns, Option.bind_eq_bind]
  simp only [Option.bind, hpc, hg, hs, h1, h2, h3, hc, grindBits2]
  simp only [StateT.run, Model.TM.grindCheck, ↓reduceIte, Model.TM.sample, hw, Model.TM.ofOption]
  rfl

/-! ## V-AC, `sample` (labels 1589 to 1591) -/

/-- **The layer's buffers are kept** where nothing below the stack limit changed and their frame slots are kept. -/
theorem bufs_blk {V : Ent} {M M' : MachineState} {point lp tt : List E} {v2 : E} {cpt : Nat}
    {bPt bL bT bZ bN : List Hole} {r r' : Reg → Word}
    (hBf : Bufs V point lp tt v2 cpt bPt bL bT bZ bN r M)
    (hbk : ∀ d ∈ bPt ++ bL ++ bT ++ bZ ++ bN, ∀ a : Word, d.Mem a.toNat → M'.getMem a = M.getMem a)
    (hsk : ∀ off, 0x140 ≤ off → off ≤ 0x278 → M'.getMem (V.sl off) = M.getMem (V.sl off))
    (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) : Bufs V point lp tt v2 cpt bPt bL bT bZ bN r' M' := by
  obtain ⟨⟨pp, s170, s168, hEP⟩, ⟨cl, lptr, s178, s180, hEL⟩, s160, ⟨ct, s158, hET⟩, h24', hEZ,
    ⟨cn, nptr, s148, s150, s140, hEN⟩⟩ := hBf
  have m : ∀ {c}, c ∈ bPt ∨ c ∈ bL ∨ c ∈ bT ∨ c ∈ bZ ∨ c ∈ bN →
      c ∈ bPt ++ bL ++ bT ++ bZ ++ bN :=
      fun h => by
    simp only [List.mem_append]; rcases h with h | h | h | h | h <;> simp [h]
  refine ⟨⟨pp, (hsk _ (by decide) (by decide)).trans s170, (hsk _ (by decide) (by decide)).trans s168,
    ebuf_blk hEP fun c hc => hbk c (m (.inl hc))⟩, ⟨cl, lptr, (hsk _ (by decide) (by decide)).trans s178,
    (hsk _ (by decide) (by decide)).trans s180, ebuf_blk hEL fun c hc => hbk c (m (.inr (.inl hc)))⟩,
    (hsk _ (by decide) (by decide)).trans s160, ⟨ct, (hsk _ (by decide) (by decide)).trans s158, by
      rw [h25]; exact ebuf_blk hET fun c hc => hbk c (m (.inr (.inr (.inl hc))))⟩, h24.trans h24', ?_,
    ⟨cn, nptr, (hsk _ (by decide) (by decide)).trans s148, (hsk _ (by decide) (by decide)).trans s150, (hsk _
        (by decide) (by decide)).trans s140,
      ebuf_blk hEN fun c hc => hbk c (m (.inr (.inr (.inr (.inr hc)))))⟩⟩
  refine EVecAtH.move hEZ (fun o ho => ?_) fun b hb y h1 h2 => hbk b (m (.inr (.inr (.inr (.inl hb))))) y ⟨h1, h2⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · simpa only [Ent.sl, GenF.Layouts.Vec.cap, BitVec.add_zero] using hsk 0x268 (by decide) (by decide)
  · simpa only [Ent.sl, GenF.Layouts.Vec.ptr, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using hsk 0x270 (by decide)
      (by decide)
  · simpa only [Ent.sl, GenF.Layouts.Vec.len, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using hsk 0x278 (by decide)
      (by decide)

/-- **The state from label 1592 on**, before the next weights: label 1589's, the transcript at the sample's state,
`beta` in `(x10, x11)` (label 1592) or `(x8, x18)` (label 1594 on). -/
def Ac (V : Ent) (product : List E) (t1 : Model.TState) (pcap : Nat) (pptr : Word) (bP : List Hole) (s : E)
    (t2 : Model.TState) (mptr : Word) (bM : List Hole) (eptr : Word) (bE : List Hole) (point : List E) (v1 : E)
    (t3 : Model.TState) (lp : List E) (v2 : E) (t4 : Model.TState) (tt : List E) (t5 : Model.TState) (cpt : Nat)
    (bPt bL bT bZ bN : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Mid V product t1 pcap pptr bP s t2 mptr bM M ∧ BufH eptr (24 * V.c.point.length) bE ∧
    M.getMem (V.sl 0x210) = eptr ∧ Sc1 product s t2 point v1 t3 V.c ∧ Sc2 v1 t3 lp v2 t4 tt t5 ∧
    (Model.TM.whenChecked (do
      let atLocal ← Model.TM.ofOption
        (Model.atLocalRust V.c.weights (Model.eqKernelRust (lp.take 6)) (Model.eqKernelRust (lp.drop 6)))
      Model.TM.require (atLocal * (Model.sumRust (Model.instanceWeightsRust s) * tt.getD 0 0 +
        (Model.sumRust (Model.instanceWeightsRust s) + tt.getD 1 0) * tt.getD 2 0) = v2))).run t5 = some ((), t5) ∧
    Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) (spentL V) r M ∧
    Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) { t5 with sponge := t5.sponge.sample.2 } M ∧
    Bufs V point lp tt v2 cpt bPt bL bT bZ bN r M ∧ M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length ∧
    r .x22 = pptr ∧ r .x23 = BitVec.ofNat 64 cpt

/-- **Label 1592, `sample`'s return.** -/
def A1592 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN,
    Ac V product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN r M ∧
    LimbsIn (r .x10) (r .x11) t5.sponge.sample.1

set_option rv_sym.heap true in
/-- **`sample`** (labels 1589 to 1591): to its return (`A1592`). -/
theorem ac1a (hTS : TrSpongeT) : ∀ V L need r M, Ok V L need → C1589 V r M →
    (∀ r' M', A1592 V r' M' → At V 3184 r' M') → At V 3178 r M := by
  intro V L need r M hO hC hk
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt, bL,
    bT, bZ, bN, hMid, hbE, s210, hSc1, hSc2, hck2, hB, hTr, hBf, s238, h21, h22, h23⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nA, hSmp, hnA⟩ := hO.callees.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hstkA : V.env.stackLimit.toNat + nA ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  have htt := tr_top hO
  have hsp : SpongeAt M V.tr t5.sponge := by simpa using hTr.1.sponge
  have hta : V.tr.toNat % 8 = 0 := hTr.1.aligned
  have hR := And.intro hB.1 (And.intro h21 (And.intro h22 h23))
  unfold At
  rv_introT hR
  rv_symTH hp stop [3184] with [hL, hnA] using [hSmp t5.sponge]
  · exact hB.2.2.2.1
  · have hl : ∀ a : Word, a.toNat < V.env.stackLimit.toNat → m1.getMem a = M.getMem a := fun a ha =>
      hret1_14 a fun hw => by
        rcases hw with ⟨h1, -⟩ | ⟨h1, -⟩
        · omega
        · simp only [Ent.tr] at htt h1; have := hO.pre.2.stackLimit_ge; omega
    have hsk : ∀ off, off < 0x4e0 → m1.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho => by
      have t : (V.sl off).toNat = _ := sl_toNat hO ho
      exact hret1_14 _ fun hw => by
        rcases hw with ⟨-, h1⟩ | ⟨h1, -⟩
        · omega
        · simp only [Ent.tr] at htt h1; omega
    have hK : KeepT V M m1 := KeepT.call hO (by decide) hret1_14
    have hsv : Saved V m1 := fun k hk => by
      have hk' : k < 13 := by simpa [savedRegs] using hk
      rw [hsk _ (by omega)]; exact hB.2.1 k hk
    have hF : FrameW (fun a => (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) ∨
        (V.tr.toNat ≤ a.toNat ∧ a.toNat < V.tr.toNat + 328)) M m1 := fun a ha => hret1_14 a fun hw => ha (by
      rcases hw with ⟨h1, h2⟩ | h
      · exact .inl ⟨h1, by omega⟩
      · exact .inr h)
    have hH := hB.2.2.2.2.2
    refine hk _ _ ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt,
      bPt, bL, bT, bZ, bN, ⟨mid_keep hMid (fun off ho => hsk off (by omega)) (fun d hd a ha => hl a (by
        have := own_block hO hH (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hd))))))
        simp only [Hole.Mem, Hole.stop] at ha; omega)), hbE, (hsk _ (by decide)).trans s210, hSc1, hSc2, hck2,
      base_keepT hO hB hK hret1_15 hret1_19 hsv (Tactic.rf_get_x2 ..), tr_sponge hTS hO hTr.1 hTr.2 hF hret1_18,
      bufs_blk hBf (fun d hd a ha => hl a (by
        have := own_block hO hH (show d ∈ bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN by
          simp only [List.mem_append] at hd ⊢; rcases hd with (((hd | hd) | hd) | hd) | hd <;> simp [hd])
        simp only [Hole.Mem, Hole.stop] at ha; omega)) (fun off _ h2 => hsk off (by omega)) (Tactic.rf_get_x24 ..)
        (Tactic.rf_get_x25 ..), (hsk _ (by decide)).trans s238,
      Tactic.rf_get_x22 .., Tactic.rf_get_x23 ..⟩, Tactic.rf_get_x10 .., Tactic.rf_get_x11 ..⟩

/-- **`Ac` is kept** where only the stack below `top` changed, the slots below `0x2b0` are kept and so are its
registers. -/
theorem Ac.keep (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E}
    {t3 : Model.TState} {lp : List E} {v2 : E} {t4 : Model.TState} {tt : List E} {t5 : Model.TState} {cpt : Nat}
    {bPt bL bT bZ bN : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    (h : Ac V product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN r M)
    (hK : KeepHi V M M')
    (hsk : ∀ off, off < 0x4e0 → (off + 8 ≤ 0x2b0 ∨ 0x478 ≤ off) →
        M'.getMem (V.sl off) = M.getMem (V.sl off))
    (hS : V.env.Static M') (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) (h22 : r' .x22 = r .x22)
    (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) :
    Ac V product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN r' M' := by
  obtain ⟨hMid, hbE, s210, hSc1, hSc2, hck2, hB, hTr, hBf, s238, e22, e23⟩ := h
  have hH := hB.2.2.2.2.2
  have hsl := hO.pre.2.stackLimit_ge
  have hblk : ∀ d ∈ bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN, ∀ a : Word, d.Mem a.toNat →
      M'.getMem a = M.getMem a := fun d hd a ha => by
    have := own_block hO hH hd
    simp only [Hole.Mem, Hole.stop] at ha
    exact hK a fun h => by omega
  have hsv : Saved V M' := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (.inr (by omega))]; exact hB.2.1 k hk
  have hTr' : Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) { t5 with sponge := t5.sponge.sample.2 } M' :=
    tr_keep hTK hO hTr hK
  exact ⟨mid_keep hMid (fun off ho => hsk off (by omega) (.inl (by omega))) (fun d hd a ha => hblk d
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ hd)))))) a ha), hbE,
    (hsk _ (by decide) (.inl (by decide))).trans s210, hSc1, hSc2, hck2, base_keep hO hB hK hS hc hsv h2, hTr',
    bufs_keep hO hH hK hBf (fun c hc => by
      simp only [List.mem_append] at hc ⊢; rcases hc with (((hc | hc) | hc) | hc) | hc <;> simp [hc])
      (fun off h1 h2' _ => hsk off (by omega) (.inl (by omega))) h24 h25,
    (hsk _ (by decide) (.inl (by decide))).trans s238, h22.trans e22, h23.trans e23⟩

/-- **Label 1603, closure 4's return**: `beta` in `(x8, x18)`, `eq_lane`'s pointer in `x26`, the 25 lane weights at
`0x2b0`, its address in `x9`. -/
def A1603 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN,
    Ac V product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN r M ∧
    LimbsIn (r .x8) (r .x18) t5.sponge.sample.1 ∧ r .x26 = M.getMem (V.sl 0x150) ∧ r .x9 = V.sp + 688#64 ∧
    EListAt M (V.sp + 688#64) ((laneWeights (Model.eqKernelRust (lp.drop 6)) t5.sponge.sample.1).map Model.limbs)

set_option rv_sym.heap true in
/-- **Closure 4** (labels 1592 to 1602): the lane weights, to its return (`A1603`). -/
theorem ac1b (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → A1592 V r M →
    (∀ r' M', A1603 V r' M' → At V 3206 r' M') → At V 3184 r M := by
  intro V L need r M hO hC hk
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt, bL,
    bT, bZ, bN, hA, h10, h11⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nW, hLW, hnW⟩ := hO.callees.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB := hA.2.2.2.2.2.2.1
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hstkW : V.env.stackLimit.toNat + nW ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  have hll : lp.length = 11 := by
    have := Model.Returns.sumcheck v1 4 (List.replicate 11 none) _ _ _ hA.2.2.2.2.1.1
    rw [List.length_replicate] at this; exact this
  obtain ⟨-, -, -, -, -, -, ⟨cn, nptr, -, s150, s140, hEN⟩⟩ := hA.2.2.2.2.2.2.2.2.1
  have hsl := fun (_ : True) => ebuf_eslice hO hB.2.2.2.2.2 hEN (fun d hd => by simp [hd]) V.sp
  have s150' : M.getMem (V.sp + 336#64) = nptr := s150
  have s140' : M.getMem (V.sp + 320#64) = BitVec.ofNat 64 (Model.eqKernelRust (lp.drop 6)).length := s140
  have t688 : (V.sp + 688#64).toNat = V.top.toNat - 0x4e0 + 688 := sl_toNat hO (off := 688) (by decide)
  have hR := And.intro hB.1 (And.intro h10 h11)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3206] with [hL, hnW] using [hLW (Model.eqKernelRust (lp.drop 6)) t5.sponge.sample.1]
  · exact hB.2.2.2.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [s150']; exact (hsl trivial).2.1.2
  · rw [s150']; exact (hsl trivial).2.2
  · rw [eqLane_len hll]; decide
  · have hK : KeepHi V M m1 := fun a ha => hret1_14 a fun hw => ha (by
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, by omega⟩
      · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at h1 h2
        exact ⟨by omega, by omega⟩)
    have hsk : ∀ off, off < 0x4e0 → (off + 8 ≤ 0x2b0 ∨ 0x478 ≤ off) →
        m1.getMem (V.sl off) = M.getMem (V.sl off) :=
      fun off ho h => by
        have t : (V.sl off).toNat = _ := sl_toNat hO ho
        exact hret1_14 _ fun hw => by
          rcases hw with ⟨-, h1⟩ | ⟨h1, h2⟩
          · omega
          · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at h1 h2
            omega
    exact hk _ _ ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt,
      bL, bT, bZ, bN, hA.keep hTK hO hK hsk hret1_15 hret1_17 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x22 ..)
        (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..), ⟨Tactic.rf_get_x8 ..,
            Tactic.rf_get_x18 ..⟩,
      by rw [Tactic.rf_get_x26, hsk 0x150 (by decide) (.inl (by decide))]; rfl, Tactic.rf_get_x9 .., hret1_16⟩

/-! ## V-AC, closure 5 (labels 1603 to 1612) -/

/-- **The state from label 1613 on**: label 1603's with the next weights' `Vec` at `0x440` (block `bX`) charged. -/
def Nx (V : Ent) (product : List E) (t1 : Model.TState) (pcap : Nat) (pptr : Word) (bP : List Hole) (s : E)
    (t2 : Model.TState) (mptr : Word) (bM : List Hole) (eptr : Word) (bE : List Hole) (point : List E) (v1 : E)
    (t3 : Model.TState) (lp : List E) (v2 : E) (t4 : Model.TState) (tt : List E) (t5 : Model.TState) (cpt : Nat)
    (bPt bL bT bZ bN bX : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Mid V product t1 pcap pptr bP s t2 mptr bM M ∧ BufH eptr (24 * V.c.point.length) bE ∧
    M.getMem (V.sl 0x210) = eptr ∧ Sc1 product s t2 point v1 t3 V.c ∧ Sc2 v1 t3 lp v2 t4 tt t5 ∧
    (Model.TM.whenChecked (do
      let atLocal ← Model.TM.ofOption
        (Model.atLocalRust V.c.weights (Model.eqKernelRust (lp.take 6)) (Model.eqKernelRust (lp.drop 6)))
      Model.TM.require (atLocal * (Model.sumRust (Model.instanceWeightsRust s) * tt.getD 0 0 +
        (Model.sumRust (Model.instanceWeightsRust s) + tt.getD 1 0) * tt.getD 2 0) = v2))).run t5 = some ((), t5) ∧
    Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ bX) (spentL V + NextWeights.nwP 0 1600) r M ∧
    Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ bX) { t5 with sponge := t5.sponge.sample.2 } M ∧
    Bufs V point lp tt v2 cpt bPt bL bT bZ bN r M ∧ M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length ∧
    r .x22 = pptr ∧ r .x23 = BitVec.ofNat 64 cpt ∧ LimbsIn (r .x8) (r .x18) t5.sponge.sample.1 ∧
    r .x26 = M.getMem (V.sl 0x150) ∧ lp.length = 11 ∧
    EVecAtH M (V.sl 0x440) ((Model.nextWeightsRust (Model.eqKernelRust (lp.take 6)) (Model.eqKernelRust (lp.drop 6))
      t5.sponge.sample.1).map Model.limbs) bX

/-- **Label 1613, closure 5's return.** -/
def A1613 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN bX,
    Nx V product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN bX r M

/-- The four stores of labels 1605 to 1608: `from_iter`'s iterator (`&lane_weights`, `&eq_z`, `0`, `1600`). -/
def st4b (V : Ent) (M : MachineState) : MachineState :=
  (((M.setMem (V.sp + 1112#64) (V.sp + 688#64)).setMem (V.sp + 1120#64) (V.sp + 616#64)).setMem (V.sp + 1128#64)
    0#64).setMem (V.sp + 1136#64) 1600#64

/-- **What the four stores keep and write.** -/
theorem st4b_facts {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    (M : MachineState) :
    KeepHi V M (st4b V M) ∧ (st4b V M).code = M.code ∧
      (∀ off, off < 0x4e0 → (off < 0x458 ∨ 0x478 ≤ off) →
          (st4b V M).getMem (V.sl off) = M.getMem (V.sl off)) ∧
      (st4b V M).getMem (V.sp + 1112#64) = V.sp + 688#64 ∧ (st4b V M).getMem (V.sp + 1120#64) = V.sp + 616#64 := by
  have hfr := hO.frame
  have hsl := hO.pre.2.stackLimit_ge
  have t : ∀ off, off < 0x4e0 → V.env.stackLimit.toNat ≤ (V.sl off).toNat ∧ (V.sl off).toNat < V.top.toNat :=
    fun off ho => by rw [show (V.sl off).toNat = _ from sl_toNat hO ho]; omega
  have g : ∀ {X : MachineState} {a b : Nat} {v : Word}, a < 0x4e0 → b < 0x4e0 → a ≠ b →
      (X.setMem (V.sl b) v).getMem (V.sl a) = X.getMem (V.sl a) := fun ha hb h =>
    MachineState.getMem_setMem_ne (slot_ne hO ha hb h)
  refine ⟨(((KeepHi.store (t 0x458 (by decide)).1 (t 0x458 (by decide)).2).setm (t 0x460 (by decide)).1
    (t 0x460 (by decide)).2).setm (t 0x468 (by decide)).1 (t 0x468 (by decide)).2).setm (t 0x470 (by decide)).1
    (t 0x470 (by decide)).2, by simp only [st4b, MachineState.code_setMem], fun off ho h => ?_, ?_, ?_⟩
  · exact (g (b := 0x470) ho (by decide) (by omega)).trans ((g (b := 0x468) ho (by decide)
      (by omega)).trans ((g (b := 0x460) ho (by decide) (by omega)).trans (g (b := 0x458) ho
      (by decide) (by omega))))
  · exact (g (b := 0x470) (by decide) (by decide) (by decide)).trans ((g (b := 0x468) (by decide) (by decide)
      (by decide)).trans ((g (b := 0x460) (by decide) (by decide) (by decide)).trans MachineState.getMem_setMem_eq))
  · exact (g (b := 0x470) (by decide) (by decide) (by decide)).trans ((g (b := 0x468) (by decide) (by decide)
      (by decide)).trans MachineState.getMem_setMem_eq)

/-- **Label 1613 from closure 5's return.** -/
theorem ac2_post (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E}
    {t3 : Model.TState} {lp : List E} {v2 : E} {t4 : Model.TState} {tt : List E} {t5 : Model.TState} {cpt : Nat}
    {bPt bL bT bZ bN : List Hole} {r r' : Reg → Word} {M m1 : MachineState}
    (hA : Ac V product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN r M)
    (h818 : LimbsIn (r .x8) (r .x18) t5.sponge.sample.1) (h26 : r .x26 = M.getMem (V.sl 0x150))
    (hF : FrameW (EkWo V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ V.live) 0x440 (st4b V M)) (st4b V M) m1)
    (hS : V.env.Static m1) (hc : m1.code = (st4b V M).code) {h' : LHeap} {live' : List Hole}
    (hA' : AllocAt V.env.alloc m1 h' live')
    (hr : PostRel (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ V.live) [] (V.τ + spentL V)
      (NextWeights.nwP 0 1600) live')
    (hm : ∃ bufs, live' = bufs ++ (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ V.live) ∧
      (∀ b ∈ bufs, b ∉ bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ V.live) ∧
      EVecAtH m1 (V.sp + 1088#64) ((Spec.Keccak.NextWeights.products (laneWeights (Model.eqKernelRust (lp.drop 6))
        t5.sponge.sample.1) (Model.eqKernelRust (lp.take 6)) 0 1600).map Model.limbs) bufs)
    (h2 : r' .x2 = V.sp) (h8 : r' .x8 = r .x8) (h18 : r' .x18 = r .x18) (h22 : r' .x22 = r .x22)
    (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) (h26' : r' .x26 = r .x26) :
    A1613 V r' m1 := by
  obtain ⟨hK4, hc4, hsk4, -, -⟩ := st4b_facts hO M
  obtain ⟨hMid, hbE, s210, hSc1, hSc2, hck2, hB, hTr, hBf, s238, e22, e23⟩ := hA
  have hH := hB.2.2.2.2.2
  have hsl := hO.pre.2.stackLimit_ge
  have hsv4 : Saved V (st4b V M) := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk4 _ (by omega) (.inr (by omega))]; exact hB.2.1 k hk
  have hB4 := base_keep hO hB hK4 (static_keep hB.2.2.2.1 hK4) hc4 hsv4 hB.1
  have e : bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ V.live =
      (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) ++ V.live := by simp only [List.append_assoc]
  rw [e] at hF hr hm
  obtain ⟨hsk1, hbk1, -, hFs, hbase⟩ := ekcall_keep hO hB4 (by decide) hF
  have hsk : ∀ off, off + 8 ≤ 0x440 → m1.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho => by
    rw [hsk1 off (by omega) (.inl ho), hsk4 off (by omega) (.inl (by omega))]
  have hblk : ∀ d ∈ bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN, ∀ a : Word, d.Mem a.toNat →
      m1.getMem a = M.getMem a := fun d hd a ha => by
    rw [hbk1 d (List.mem_append_left _ hd) a ha]
    have := own_block hO hH hd
    simp only [Hole.Mem, Hole.stop] at ha
    exact hK4 a fun h => by omega
  obtain ⟨bufs, hlv', hfrs, hev⟩ := hm
  rw [Spec.Keccak.NextWeights.products_eq] at hev
  have hll : lp.length = 11 := by
    have := Model.Returns.sumcheck v1 4 (List.replicate 11 none) _ _ _ hSc2.1
    rw [List.length_replicate] at this; exact this
  have hlv : ∀ c ∈ V.live, c ∈ (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) ++ V.live := fun c hc =>
    List.mem_append_right _ hc
  refine ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt, bL,
    bT, bZ, bN, bufs, mid_keep hMid (fun off ho => hsk off (by omega)) (fun d hd a ha => hblk d
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ hd)))))) a ha), hbE, (hsk _ (by decide)).trans s210, hSc1,
    hSc2, hck2, hbase hA' hr (by rw [hlv']) hfrs hS (hc.trans hc4) h2,
    tr_stepT hTK hO (tr_keep hTK hO hTr hK4) hFs hlv,
    bufs_blk hBf (fun d hd a ha => hblk d (by
        simp only [List.mem_append] at hd ⊢; rcases hd with (((hd | hd) | hd) | hd) | hd <;> simp [hd]) a ha)
      (fun off _ h2 => hsk off (by omega)) h24 h25, (hsk _ (by decide)).trans s238, h22.trans e22, h23.trans e23,
    ⟨h8.trans h818.1, h18.trans h818.2⟩, by rw [h26', h26, hsk 0x150 (by decide)], hll, hev⟩

/-! ## V-AC, closure 5's call (labels 1603 to 1612) and the products (labels 1613 to 1633) -/

/-- **What the four stores keep below them**: every word under `0x458`. -/
theorem st4b_get {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    (M : MachineState) {a : Word} (ha : a.toNat < V.sp.toNat + 1112) : (st4b V M).getMem a = M.getMem a := by
  have hspn := sp_toNat hO
  have t : ∀ off, off < 0x4e0 → (V.sp + BitVec.ofNat 64 off).toNat = V.top.toNat - 0x4e0 + off :=
    fun off ho => sl_toNat hO ho
  have n : ∀ off, 1112 ≤ off → off < 0x4e0 → a ≠ V.sp + BitVec.ofNat 64 off := fun off h1 h2 e => by
    have := t off h2; rw [← e] at this; omega
  simp only [st4b]
  rw [MachineState.getMem_setMem_ne (n 1136 (by decide) (by decide)),
    MachineState.getMem_setMem_ne (n 1128 (by decide) (by decide)),
    MachineState.getMem_setMem_ne (n 1120 (by decide) (by decide)),
    MachineState.getMem_setMem_ne (n 1112 (by decide) (by decide))]

set_option maxHeartbeats 360000 in
-- one executor run: 10 instructions and `from_iter`, its iterator's four stores read back through its pre
set_option rv_sym.heap true in
/-- **Closure 5** (labels 1603 to 1612): the next weights by `from_iter`, to its return (`A1613`). -/
theorem ac2 (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → A1603 V r M →
    (∀ r' M', A1613 V r' M' → At V 3226 r' M') → At V 3206 r M := by
  intro V L need r M hO hC hk
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt, bL,
    bT, bZ, bN, hA, h818, h26, h9, hEL⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nW, hNW, hnW⟩ := hO.callees.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB := hA.2.2.2.2.2.2.1
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hsl := hO.pre.2.stackLimit_ge
  have hstkW : V.env.stackLimit.toNat + nW ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  have hll : lp.length = 11 := by
    have := Model.Returns.sumcheck v1 4 (List.replicate 11 none) _ _ _ hA.2.2.2.2.1.1
    rw [List.length_replicate] at this; exact this
  obtain ⟨hK4, -, hsk4, g1112, g1120⟩ := st4b_facts hO M
  have hH4 := heap_keep hO hB.2.2.2.2.2 hK4
  have hS4 := static_keep hB.2.2.2.1 hK4
  obtain ⟨-, -, -, -, -, hEZ, -⟩ := hA.2.2.2.2.2.2.2.2.1
  have hEZ4 : EVecAtH (st4b V M) (V.sp + 616#64) ((Model.eqKernelRust (lp.take 6)).map Model.limbs) bZ := by
    refine EVecAtH.move hEZ (fun o ho => ?_) fun b hb y h1 h2 => st4b_get hO M ?_
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      have t : ∀ o, o < 24 → (V.sp + 616#64 + BitVec.ofNat 64 o).toNat = V.sp.toNat + 616 + o := fun o h => by
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, sl_toNat hO (by omega), hspn]; omega
      rcases ho with rfl | rfl | rfl <;> exact st4b_get hO M (by
        rw [t _ (by decide)]; simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]; omega)
    · have := own_block hO hB.2.2.2.2.2 (b := b) (by simp [hb])
      simp only [Hole.stop] at h2; omega
  have hEL4 : EListAt (st4b V M) (V.sp + 688#64)
      ((laneWeights (Model.eqKernelRust (lp.drop 6)) t5.sponge.sample.1).map Model.limbs) := by
    refine elist_keep hEL fun k hk => st4b_get hO M ?_
    simp only [List.length_map] at hk
    have : (laneWeights (Model.eqKernelRust (lp.drop 6)) t5.sponge.sample.1).length = 25 := by simp [laneWeights]
    rw [this] at hk
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, sl_toNat hO (by omega), hspn]; omega
  simp only [st4b] at hK4 hH4 hS4 hEZ4 hEL4 g1112 g1120
  have hR := And.intro hB.1 h9
  unfold At
  rv_introT hR
  rv_symTH hp stop [3226] with [hL, hnW] using [hNW (laneWeights (Model.eqKernelRust (lp.drop 6))
    t5.sponge.sample.1) (Model.eqKernelRust (lp.take 6)) bZ 0 1600
    (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ V.live) [] (V.τ + spentL V)]
  · left; have := sl_toNat hO (off := 1112) (by decide); constructor <;> omega
  · left; have := sl_toNat hO (off := 688) (by decide); simp only [GenF.Layouts.E.byteSize]; constructor <;> omega
  · simp [laneWeights]
  · left; have := sl_toNat hO (off := 616) (by decide); simp only [GenF.Layouts.Vec.byteSize]
    constructor <;> omega
  · rw [show V.sp + 1112#64 + 8#64 = V.sp + 1120#64 by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat], g1120]
    simpa only [EVecAtH, PVecAtH, VecAtH, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero]
      using hEZ4
  · intro b hb
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))
  · rw [eqKernelRust_length (xs := lp.take 6) (by rw [List.length_take, hll]; decide), List.length_take, hll]
    decide
  · obtain ⟨⟨g, hat, hhi⟩, -⟩ := hH4
    exact ⟨g, hat, by simp, hhi⟩
  · intro fr st r' m' hs ha
    refine hO.hstop fr st r' m' ⟨hs.1, .inl fun hroom => hs.2 (room_of ?_ hroom)⟩ ha
    have h1 := scD_le_scP 3 V.c.point.length
    have h2 := scD_le_scP 4 11
    have h3 := ekD_le_ekP (V.c.point.length - V.pb)
    have h4 := ekD_le_ekP 6
    have h5 := ekD_le_ekP 5
    rw [vlPR_eq hO]
    unfold vlP
    simp only [spentL, Ent.pb, scP, ekP, ekD] at h1 h2 h3 h4 h5 ⊢
    have e47 : nsD 47 = nsP 47 := rfl
    have e3 : nsD 3 = nsP 3 := rfl
    omega
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    simp only [NextWeights.NwPost, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hm
    have hF : FrameW (EkWo V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ V.live) 0x440 (st4b V M)) (st4b V M)
        m1 := fun a ha => hret1_14 a fun hw => ha (by
          simp only [HeapW, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hw
          exact hw)
    exact hk _ _ (ac2_post hTK hO hA h818 h26 hF hret1_15 hret1_17 hA' hr hm (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..))

/-- **`Nx` is kept** where only the stack below `top` changed, the frame's slots are kept and so are its
registers. -/
theorem Nx.keep (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E}
    {t3 : Model.TState} {lp : List E} {v2 : E} {t4 : Model.TState} {tt : List E} {t5 : Model.TState} {cpt : Nat}
    {bPt bL bT bZ bN bX : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    (h : Nx V product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN bX r M)
    (hK : KeepHi V M M') (hsk : ∀ off, off < 0x4e0 → M'.getMem (V.sl off) = M.getMem (V.sl off))
    (hS : V.env.Static M') (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) (h8 : r' .x8 = r .x8)
    (h18 : r' .x18 = r .x18) (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24)
    (h25 : r' .x25 = r .x25) (h26 : r' .x26 = r .x26) :
    Nx V product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN bX r' M' := by
  obtain ⟨hMid, hbE, s210, hSc1, hSc2, hck2, hB, hTr, hBf, s238, e22, e23, e818, e26, hll, hEX⟩ := h
  have hH := hB.2.2.2.2.2
  have hsl := hO.pre.2.stackLimit_ge
  have hblk : ∀ d ∈ bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ bX, ∀ a : Word, d.Mem a.toNat →
      M'.getMem a = M.getMem a := fun d hd a ha => by
    have := own_block hO hH hd
    simp only [Hole.Mem, Hole.stop] at ha
    exact hK a fun h => by omega
  have hsv : Saved V M' := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega)]; exact hB.2.1 k hk
  refine ⟨mid_keep hMid (fun off ho => hsk off (by omega)) (fun d hd a ha => hblk d
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hd))))))) a ha), hbE,
    (hsk _ (by decide)).trans s210, hSc1, hSc2, hck2, base_keep hO hB hK hS hc hsv h2, tr_keep hTK hO hTr hK,
    bufs_keep hO hH hK hBf (fun c hc => by
      simp only [List.mem_append] at hc ⊢; rcases hc with (((hc | hc) | hc) | hc) | hc <;> simp [hc])
      (fun off h1 h2' _ => hsk off (by omega)) h24 h25,
    (hsk _ (by decide)).trans s238, h22.trans e22, h23.trans e23, ⟨h8.trans e818.1, h18.trans e818.2⟩,
    by rw [h26, e26, hsk _ (by decide)], hll, ?_⟩
  refine EVecAtH.move hEX (fun o ho => ?_) fun b hb y h1 h2 => hblk b (List.mem_append_right _ hb) y ⟨h1, h2⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · simpa only [Ent.sl, GenF.Layouts.Vec.cap, BitVec.add_zero] using hsk 0x440 (by decide)
  · simpa only [Ent.sl, GenF.Layouts.Vec.ptr, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using hsk 0x448 (by decide)
  · simpa only [Ent.sl, GenF.Layouts.Vec.len, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using hsk 0x450 (by decide)

/-- **Label 1634, the second `E::mul`'s return**: `t[0]` in `(x9, x19)`, `beta (t[1] + beta t[2])` in `(x10, x11)`. -/
def A1634 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN bX,
    Nx V product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN bX r M ∧
    LimbsIn (r .x9) (r .x19) (tt.getD 0 0) ∧
    LimbsIn (r .x10) (r .x11) (t5.sponge.sample.1 * (tt.getD 1 0 + t5.sponge.sample.1 * tt.getD 2 0))

/-- **The two products on limbs**, in the order the code computes them. -/
theorem mul2_limbs (b t1 t2 : E) : Model.eMul ((Model.limbs b).1, (Model.limbs b).2)
    ((Model.eMul ((Model.limbs b).1, (Model.limbs b).2) ((Model.limbs t2).1, (Model.limbs t2).2)).1 ^^^
      (Model.limbs t1).1, (Model.eMul ((Model.limbs b).1, (Model.limbs b).2)
        ((Model.limbs t2).1, (Model.limbs t2).2)).2 ^^^ (Model.limbs t1).2) =
    Model.limbs (b * (t1 + b * t2)) := by
  simp only [Prod.mk.eta]
  rw [Model.eMul_eq, ← Model.eMul_eq b (t1 + b * t2), ← Model.eAdd_eq]
  simp only [Model.eAdd, BitVec.xor_comm]

set_option rv_sym.heap true in
/-- **The two products** (labels 1613 to 1633): `t[0..3]` read, `beta t[2]` and `beta (t[1] + beta t[2])` by two
`E::mul`s, to the second's return (`A1634`). -/
theorem ac3 (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → A1613 V r M →
    (∀ r' M', A1634 V r' M' → At V 3268 r' M') → At V 3226 r M := by
  intro V L need r M hO hC hk
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt, bL,
    bT, bZ, bN, bX, hN⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nC, hCl, hnC⟩ := hO.callees.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC' := keepAbove hCl
  have hB := hN.2.2.2.2.2.2.1
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hstkC : V.env.stackLimit.toNat + nC ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  have hsl := hO.pre.2.stackLimit_ge
  have htl : tt.length = 3 := Model.Returns.nextScalars 3 _ _ _ hN.2.2.2.2.1.2
  have hBf := hN.2.2.2.2.2.2.2.2.1
  obtain ⟨ct, s158, hET⟩ := hBf.2.2.2.1
  have h24 : r .x24 = 3#64 := hBf.2.2.2.2.1
  have hbT : ∀ c ∈ bT, c ∈ bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ bX := fun c hc => by simp [hc]
  obtain ⟨a0, a1, w0, w1, l0, l1, q0, q1, hlo, hhi⟩ := ebuf_rd hO hB.2.2.2.2.2 hET hbT (k := 0) (by omega)
  obtain ⟨b0, b1, x0, x1, n0, n1, p0, p1, -, -⟩ := ebuf_rd hO hB.2.2.2.2.2 hET hbT (k := 1) (by omega)
  obtain ⟨c0, c1, y0, y1, o0, o1, u0, u1, -, -⟩ := ebuf_rd hO hB.2.2.2.2.2 hET hbT (k := 2) (by omega)
  simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at a0 a1 w0 w1 l0 l1 q0 q1
  simp only [Nat.reduceMul, Nat.reduceAdd] at b0 b1 x0 x1 n0 n1 p0 p1 c0 c1 y0 y1 o0 o1 u0 u1
  have h818 := hN.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR := And.intro hB.1 (And.intro h24 (And.intro h818.1 h818.2))
  unfold At
  rv_introT hR
  rv_symTH hp stop [3268] with [hL, hnC] using [hC']
  · exact w0
  · exact w1
  · exact x0
  · exact x1
  · exact y0
  · exact y1
  · exact hB.2.2.2.1
  · have hsk : ∀ off, off < 0x4e0 → m2.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho => by
      have t : (V.sl off).toNat = V.top.toNat - 0x4e0 + off := sl_toNat hO ho
      have hle : V.sp ≤ V.sl off := by rw [BitVec.le_def, t, hspn]; omega
      rw [hret2_18 _ hle, hret1_18 _ hle]
    refine hk _ _ ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt,
      bPt, bL, bT, bZ, bN, bX, hN.keep hTK hO ((KeepHi.call hO hret1_14).trans (KeepHi.call hO hret2_14)) hsk
        hret2_15 (hret2_19.trans hret1_19) (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x8 ..).trans h818.1.symm)
        ((Tactic.rf_get_x18 ..).trans h818.2.symm) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
        ((Tactic.rf_get_x24 ..).trans h24.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..),
      ⟨(Tactic.rf_get_x9 ..).trans a0, (Tactic.rf_get_x19 ..).trans a1⟩,
      ⟨(Tactic.rf_get_x10 ..).trans (by rw [c0, c1, b0, b1, mul2_limbs]),
        (Tactic.rf_get_x11 ..).trans (by rw [c0, c1, b0, b1, mul2_limbs])⟩⟩

/-! ## V-AC, `linear_transpose` and the result (labels 1634 to 1657) -/

/-- The result's slot, `88` bytes at `a0`. -/
def InRes (V : Ent) (a : Word) : Prop := V.res.toNat ≤ a.toNat ∧ a.toNat < V.res.toNat + 88

/-- **The result's slot**: 8-aligned, above the frame, below the stack's top. -/
theorem res_facts {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need) :
    V.res.toNat % 8 = 0 ∧ V.top.toNat ≤ V.res.toNat ∧ V.res.toNat + 88 ≤ 0xc0000000 := by
  obtain ⟨-, ⟨hra, hle, hhi⟩, -⟩ := hO.vl
  rw [hO.sp0] at hle
  exact ⟨hra, hle, hhi⟩

/-- **The transcript at a cut is kept by a step that also writes the result's slot**: the slot is apart from the
transcript, its `Proof` and its blocks (`TranscSlotPre`). -/
theorem tr_res (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {bs : List Hole} {tk : Model.TState} {M M' : MachineState} {lv : List Hole}
    (hT : Tr V bs tk M) (hF : FrameW (fun a => StepW V.env lv V.top a ∨ InRes V a) M M')
    (hlv : ∀ c ∈ V.live, c ∈ lv) : Tr V bs tk M' := by
  obtain ⟨-, -, ⟨hbl, ⟨-, -, hrq, -⟩, -, hoff, -, -, -, hapT, hapP, -⟩, ⟨htr1, htr2⟩, -, -⟩ := hO.vl
  obtain ⟨hra, hle, hhi⟩ := res_facts hO
  rw [hO.sp0] at htr1 hrq
  have hfr := hO.frame
  have hs := V.env.stat_le_stack
  rw [hO.hae] at hs; simp only [AllocEnv.image] at hs
  obtain ⟨hT1, hq⟩ := hT
  simp only [Ent.tr] at hq ⊢
  rw [← hq] at hrq hoff hapP
  unfold BytecodeNew.ReadOk at hrq
  unfold OffFree at hoff
  unfold Spec.Transcript.Apart at hapT hapP
  rw [hO.hae] at hoff; simp only [AllocEnv.image] at hoff
  simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Transcript.byteSize,
    GenF.Layouts.ResultKeccakClaim.byteSize] at hrq htr2 hoff hapT hapP
  simp only [Ent.res] at hra hle hhi
  have hpq : proofAddr M' (V.regs .x11) = proofAddr M (V.regs .x11) := by
    unfold proofAddr
    refine hF _ fun hx => ?_
    rcases hx with hx | ⟨h1, h2⟩
    · rcases stepW_img hO hx with h | h | h
      all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h; simp only [GenF.Layouts.Transcript.proof] at h; omega)
    · simp only [Ent.res] at h1 h2
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2; simp only [GenF.Layouts.Transcript.proof] at h1 h2; omega
  refine ⟨hTK _ _ _ _ _ _ _ hT1 hF (fun x h1 h2 hx => ?_) (fun x h1 h2 hx => ?_) (fun b hb x h1 h2 hx => ?_),
    hpq.trans hq⟩
  · simp only [GenF.Layouts.Transcript.byteSize, Ent.tr] at h1 h2
    rcases hx with hx | ⟨h3, h4⟩
    · rcases stepW_img hO hx with h | h | h <;> omega
    · simp only [Ent.res] at h3 h4; omega
  · simp only [GenF.Layouts.Proof.byteSize, Ent.tr] at h1 h2
    rcases hx with hx | ⟨h3, h4⟩
    · rcases hrq with h0 | ⟨-, h3 | h3⟩
      · simp at h0
      · rcases hoff with h0 | ⟨ho1, ho2⟩ | ⟨c, hc, hc1, hc2⟩
        · simp at h0
        · rcases stepW_img hO hx with h | h | h <;> omega
        · have hcb := hO.blk hc
          simp only [Hole.stop] at hcb
          rcases stepW_img hO hx with h | h | ⟨-, -, h⟩
          · omega
          · omega
          · exact h c (hlv c hc) ⟨by omega, by simp only [Hole.stop]; omega⟩
      · rcases stepW_img hO hx with h | h | h <;> omega
    · simp only [Ent.res] at h3 h4; omega
  · have hc := hbl b hb
    have hcb := hO.blk hc
    simp only [Hole.stop] at hcb
    rcases hx with hx | ⟨h3, h4⟩
    · rcases stepW_img hO hx with h | h | ⟨-, -, h⟩
      · omega
      · omega
      · exact h b (hlv b hc) ⟨by omega, by simp only [Hole.stop]; omega⟩
    · simp only [Ent.res] at h3 h4; omega

/-- **Writes into the result's slot keep `Base`**: the slot is on the caller's stack, above the frame, the heap and
the static data, inside the contract's `Out`. -/
theorem base_res {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r r' : Reg → Word} {M M' : MachineState} (hB : Base V bs spent r M)
    (hF : FrameW (InRes V) M M') (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) : Base V bs spent r' M' := by
  obtain ⟨hra, hle, hhi⟩ := res_facts hO
  have hfrm := hO.frame
  have hspn := sp_toNat hO
  have hsl := hO.pre.2.stackLimit_ge
  have hss := V.env.stat_le_stack
  have hlay := V.env.layout
  rw [hO.hae] at hss; simp only [AllocEnv.image] at hss
  have hne : ∀ b : Word, b.toNat < V.top.toNat → M'.getMem b = M.getMem b := fun b hb =>
    hF b fun h => by unfold InRes at h; omega
  obtain ⟨-, hsv, hfr, hst, hcode, ⟨⟨h, hat, hhi'⟩, hnd, hfs, hlv⟩⟩ := hB
  refine ⟨h2, fun j hj => ?_, hfr.trans hF fun a ha => HeapW.out (Or.inl ha), V.env.static_frameW hst hF
    fun a ha => by unfold InRes at ha; omega, hc.trans hcode,
    ⟨⟨h, Drop.VecVecForm.allocAt_above hat fun b hb => hne b (by omega), hhi'⟩, hnd, hfs,
      fun c hc b hb => ?_⟩⟩
  · have hj' : j < 13 := by simpa [savedRegs] using hj
    rw [hne _ (by have t := sl_toNat hO (off := 1240 - 8 * j) (by omega); unfold Ent.sl at t ⊢; omega)]
    exact hsv j hj
  · have hcb := hO.blk hc
    simp only [Hole.Mem, Hole.stop] at hb hcb
    rw [hne b (by omega)]; exact hlv c hc b hb

/-- **A `Vec<E>` from its header's words and its buffer.** -/
theorem evec_of_ebuf {M : MachineState} {a ptr : Word} {cap : Nat} {xs : List E} {bs : List Hole}
    (hE : EBuf M ptr cap xs bs) (hc : cap < 2 ^ 64) (h0 : M.getMem a = BitVec.ofNat 64 cap)
    (h8 : M.getMem (a + 8#64) = ptr) (h16 : M.getMem (a + 16#64) = BitVec.ofNat 64 xs.length) :
    EVecAtH M a (xs.map Model.limbs) bs := by
  obtain ⟨hbuf, hle, hlt, hel⟩ := hE
  refine ⟨cap, ptr, bs, List.replicate xs.length [], ?_, h8, by rw [List.length_map]; exact h16,
    by rw [List.length_map]; exact hle, hc, hlt, hbuf, by simp, fun k hk _ => ⟨?_, by simp⟩,
    by rw [List.flatten_replicate_nil, List.append_nil]⟩
  · rw [show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl, BitVec.add_zero]; exact h0
  · exact (EAtH_iff_EAt).2 (hel.2 k hk)

/-- **What `linear_transpose` entered at a cut keeps**: the frame, the cut's blocks' words, the saved registers; a
step's frame with the result's slot (for the transcript); `Base` with its new blocks and drift where it returns. -/
theorem ltcall_keep {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r : Reg → Word} {M m1 : MachineState} (hB : Base V bs spent r M)
    {regs : Reg → Word} (h2r : regs .x2 = V.sp) (h10r : regs .x10 = V.res + 48#64)
    (hF : FrameW (HeapW V.env (bs ++ V.live) [] LinearTranspose.LtOut regs M) M m1) :
    (∀ off, off < 0x4e0 → m1.getMem (V.sl off) = M.getMem (V.sl off)) ∧
      (∀ d ∈ bs ++ V.live, ∀ a : Word, d.Mem a.toNat → m1.getMem a = M.getMem a) ∧ Saved V m1 ∧
      FrameW (fun a => StepW V.env (bs ++ V.live) V.top a ∨ InRes V a) M m1 ∧
      ∀ {g' : LHeap} {live' : List Hole} {bufs : List Hole} {D : Nat} {r' : Reg → Word},
        AllocAt V.env.alloc m1 g' live' → PostRel (bs ++ V.live) [] (V.τ + spent) D live' →
        live'.Perm (bufs ++ (bs ++ V.live)) → (∀ b ∈ bufs, b ∉ bs ++ V.live) → V.env.Static m1 →
        m1.code = M.code → r' .x2 = V.sp → Base V (bs ++ bufs) (spent + D) r' m1 := by
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hsl := hO.pre.2.stackLimit_ge
  obtain ⟨hra, hle, hhi⟩ := res_facts hO
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  have hH := hB.2.2.2.2.2
  have t48 : (V.res + 48#64).toNat = V.res.toNat + 48 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Ent.res] at hhi ⊢; omega
  have hW : ∀ a, HeapW V.env (bs ++ V.live) [] LinearTranspose.LtOut regs M a →
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat) ∨ InRes V a ∨
        (V.env.alloc.heap ≤ a.toNat ∧ a.toNat < V.env.alloc.heap + V.env.alloc.statSize) ∨
        (V.env.alloc.bottom ≤ a.toNat ∧ a.toNat < V.env.alloc.top ∧ ¬ Prot (bs ++ V.live) [] a.toNat) := by
    intro a hw
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h
    · rw [h2r] at h2; exact .inl ⟨h1, h2⟩
    · simp only [h10r, t48, GenF.Layouts.Vec.byteSize] at h1 h2
      exact .inr (.inl ⟨by simp only [Ent.res] at h1 ⊢; omega, by simp only [Ent.res] at h2 ⊢; omega⟩)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have hss := V.env.stat_le_stack
  have hsk : ∀ off, off < 0x4e0 → m1.getMem (V.sl off) = M.getMem (V.sl off) := fun off hoff => by
    have t : (V.sl off).toNat = _ := sl_toNat hO hoff
    refine hF _ fun hw => ?_
    rcases hW _ hw with ⟨-, h1⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
    · omega
    · simp only [Ent.res] at h1 hle; omega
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
    rcases hW _ hw with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, hp⟩
    · omega
    · simp only [Ent.res] at h1 hle; omega
    · rw [i1] at h1; omega
    · exact hp ⟨d, hd, by simp, ⟨ha.1, by simp only [Hole.stop]; omega⟩⟩
  have hsv : Saved V m1 := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega)]; exact hB.2.1 k hk
  have hOW : ∀ a : Word, LinearTranspose.LtOut regs M a → Wr V a := fun a ha => by
    simp only [LinearTranspose.LtOut, h10r, t48, GenF.Layouts.Vec.byteSize] at ha
    have e : V.res.toNat = (V.regs .x10).toNat := rfl
    exact HeapW.out (Or.inl ⟨by omega,
      by simp only [GenF.Layouts.ResultKeccakClaim.byteSize]; omega⟩)
  have hOL : ∀ b ∈ V.live, ∀ a : Word, b.Mem a.toNat → ¬ LinearTranspose.LtOut regs M a :=
      fun b hb a ha hw => by
    have := live_block hO hH hb
    simp only [LinearTranspose.LtOut, h10r, t48] at hw
    simp only [Hole.Mem, Hole.stop] at ha; omega
  refine ⟨hsk, hbk, hsv, hF.mono fun a hw => ?_, fun hA' hr hp hfr hS hc h2 =>
    base_call hO hB h2r hA' hr hp hfr hF hOW hOL hsv hS hc h2⟩
  rcases hW a hw with ⟨h1, h2⟩ | h | h | h
  · exact .inl (.inl ⟨h1, by omega⟩)
  · exact .inr h
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))

/-- The eight stores of labels 1645 to 1655: the result's `mu` (`16`, `mu`'s buffer from `0x38`, `16`), `point`
(`cp`, the pointer from `0x170`, the length from `0x168`) and `value` (`lo`, `hi`). -/
def st8 (V : Ent) (X : MachineState) (cp lo hi : Word) : MachineState :=
  (((((((X.setMem V.res 16#64).setMem (V.res + 8#64) (X.getMem (V.sp + 56#64))).setMem (V.res + 16#64) 16#64).setMem
    (V.res + 24#64) cp).setMem (V.res + 32#64) (X.getMem (V.sp + 368#64))).setMem (V.res + 40#64)
    (X.getMem (V.sp + 360#64))).setMem (V.res + 72#64) lo).setMem (V.res + 80#64) hi

/-- **What the eight stores keep and write.** -/
theorem st8_facts {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    (X : MachineState) (cp lo hi : Word) :
    FrameW (InRes V) X (st8 V X cp lo hi) ∧ (st8 V X cp lo hi).code = X.code ∧
      (st8 V X cp lo hi).getMem V.res = 16#64 ∧ (st8 V X cp lo hi).getMem (V.res + 8#64) = X.getMem (V.sp + 56#64) ∧
      (st8 V X cp lo hi).getMem (V.res + 16#64) = 16#64 ∧ (st8 V X cp lo hi).getMem (V.res + 24#64) = cp ∧
      (st8 V X cp lo hi).getMem (V.res + 32#64) = X.getMem (V.sp + 368#64) ∧
      (st8 V X cp lo hi).getMem (V.res + 40#64) = X.getMem (V.sp + 360#64) ∧
      (st8 V X cp lo hi).getMem (V.res + 72#64) = lo ∧ (st8 V X cp lo hi).getMem (V.res + 80#64) = hi ∧
      ∀ k, 48 ≤ k → k < 72 → (st8 V X cp lo hi).getMem (V.res + BitVec.ofNat 64 k) =
        X.getMem (V.res + BitVec.ofNat 64 k) := by
  obtain ⟨hra, hle, hhi⟩ := res_facts hO
  have t : ∀ k, k < 88 → (V.res + BitVec.ofNat 64 k).toNat = V.res.toNat + k := fun k hk => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have n : ∀ a b, a < 88 → b < 88 → a ≠ b → V.res + BitVec.ofNat 64 a ≠ V.res + BitVec.ofNat 64 b :=
    fun a b ha hb h e => by have := congrArg BitVec.toNat e; rw [t a ha, t b hb] at this; omega
  have n0 : ∀ b, 0 < b → b < 88 → V.res + BitVec.ofNat 64 b ≠ V.res := fun b h1 h2 e => by
    have := congrArg BitVec.toNat e; rw [t b h2] at this; omega
  have g : ∀ {Y : MachineState} {a b : Nat} {v : Word}, a < 88 → b < 88 → a ≠ b →
      (Y.setMem (V.res + BitVec.ofNat 64 b) v).getMem (V.res + BitVec.ofNat 64 a) =
        Y.getMem (V.res + BitVec.ofNat 64 a) := fun ha hb h => MachineState.getMem_setMem_ne (n _ _ ha hb h)
  have n56 : ∀ b, b < 88 → V.sp + 56#64 ≠ V.res + BitVec.ofNat 64 b := fun b hb e => by
    have := sl_toNat hO (off := 56) (by decide); rw [e, t b hb] at this; have := hO.frame; omega
  have n56' : V.sp + 56#64 ≠ V.res := fun e => by
    have := sl_toNat hO (off := 56) (by decide); rw [e] at this; have := hO.frame; omega
  have nk : ∀ k, 48 ≤ k → k < 72 → ∀ b, b < 88 → (b < 48 ∨ 72 ≤ b) →
      V.res + BitVec.ofNat 64 k ≠ V.res + BitVec.ofNat 64 b := fun k h1 h2 b hb h => n k b (by omega) hb (by omega)
  refine ⟨fun a ha => ?_, by simp only [st8, MachineState.code_setMem], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    MachineState.getMem_setMem_eq, fun k h1 h2 => ?_⟩
  · have ne : ∀ b, b < 88 → a ≠ V.res + BitVec.ofNat 64 b := fun b hb e => ha (by
      unfold InRes; rw [e, t b hb]; omega)
    have ne0 : a ≠ V.res := fun e => ha (by unfold InRes; rw [e]; omega)
    simp only [st8]
    rw [MachineState.getMem_setMem_ne (ne 80 (by decide)), MachineState.getMem_setMem_ne (ne 72 (by decide)),
      MachineState.getMem_setMem_ne (ne 40 (by decide)), MachineState.getMem_setMem_ne (ne 32 (by decide)),
      MachineState.getMem_setMem_ne (ne 24 (by decide)), MachineState.getMem_setMem_ne (ne 16 (by decide)),
      MachineState.getMem_setMem_ne (ne 8 (by decide)), MachineState.getMem_setMem_ne ne0]
  rotate_right
  · have ne0 : V.res + BitVec.ofNat 64 k ≠ V.res := n0 k (by omega) (by omega)
    simp only [st8]
    simp (disch := first
      | exact nk k h1 h2 _ (by decide) (by decide)
      | exact ne0) only [MachineState.getMem_setMem_ne]
  all_goals
    simp only [st8]
    simp (disch := first
      | exact n _ _ (by decide) (by decide) (by decide)
      | exact (n0 _ (by decide) (by decide)).symm
      | exact n0 _ (by decide) (by decide)
      | exact n56 _ (by decide)
      | exact n56') only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]

/-- **A sum's limbs**, the second term's first (the code's `xor` order). -/
theorem add_limbs (x y : E) :
    Model.limbs (x + y) = ((Model.limbs y).1 ^^^ (Model.limbs x).1, (Model.limbs y).2 ^^^ (Model.limbs x).2) := by
  rw [← Model.eAdd_eq]; simp only [Model.eAdd, BitVec.xor_comm]

/-- **Label 1658 from `linear_transpose`'s return and the eight stores.** -/
theorem ac4_post (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E}
    {t3 : Model.TState} {lp : List E} {v2 : E} {t4 : Model.TState} {tt : List E} {t5 : Model.TState} {cpt : Nat}
    {bPt bL bT bZ bN bX : List Hole} {r r' regs : Reg → Word} {M m1 : MachineState}
    (hN : Nx V product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN bX r M)
    (h2r : regs .x2 = V.sp) (h10r : regs .x10 = V.res + 48#64)
    (hF : FrameW (HeapW V.env (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ bX ++ V.live) []
      LinearTranspose.LtOut regs M) M m1)
    (hS : V.env.Static m1) (hc : m1.code = M.code) {h' : LHeap} {live' : List Hole}
    (hA' : AllocAt V.env.alloc m1 h' live')
    (hr : PostRel (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ bX ++ V.live) []
      (V.τ + (spentL V + NextWeights.nwP 0 1600)) LinearTranspose.ltP live')
    (hm : ∃ w bW, Model.linearTransposeRust (Model.nextWeightsRust (Model.eqKernelRust (lp.take 6))
        (Model.eqKernelRust (lp.drop 6)) t5.sponge.sample.1) = some w ∧
      EVecAtH m1 (V.res + 48#64) (w.map Model.limbs) bW ∧
      live' = bW ++ (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ bX ++ V.live) ∧
      ∀ b ∈ bW, b ∉ bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ bX ++ V.live)
    (h2 : r' .x2 = V.sp) (h8 : r' .x8 = M.getMem (V.sp + 1096#64)) (h9 : r' .x9 = m1.getMem (V.sp + 8#64))
    (h13 : r' .x13 = m1.getMem (V.sp + 1088#64)) (h18 : r' .x18 = m1.getMem (V.sp + 16#64))
    (h19 : r' .x19 = V.res) (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24)
    (h25 : r' .x25 = r .x25) (h26 : r' .x26 = r .x26) :
    C1658 V r' (st8 V m1 (r .x23)
      ((Model.limbs (t5.sponge.sample.1 * (tt.getD 1 0 + t5.sponge.sample.1 * tt.getD 2 0))).1 ^^^
        (Model.limbs (tt.getD 0 0)).1)
      ((Model.limbs (t5.sponge.sample.1 * (tt.getD 1 0 + t5.sponge.sample.1 * tt.getD 2 0))).2 ^^^
        (Model.limbs (tt.getD 0 0)).2)) := by
  obtain ⟨hMid, hbE, s210, hSc1, hSc2, hck2, hB, hTr, hBf, s238, e22, e23, e818, e26, hll, hEX⟩ := hN
  obtain ⟨w, bW, hw, hEW, hlv', hfrs⟩ := hm
  have hH := hB.2.2.2.2.2
  have hsl := hO.pre.2.stackLimit_ge
  have hfr := hO.frame
  have hspn := sp_toNat hO
  obtain ⟨hra, hle, hhi⟩ := res_facts hO
  have e : bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ bX ++ V.live =
      (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ bX) ++ V.live := by simp only [List.append_assoc]
  rw [e] at hF hr hlv' hfrs
  obtain ⟨hsk1, hbk1, -, hFs, hbase⟩ := ltcall_keep hO hB h2r h10r hF
  have hB1 := hbase (bufs := bW) (r' := r') hA' hr (by rw [hlv']) hfrs hS hc h2
  generalize hm2 : st8 V m1 (r .x23) _ _ = m2
  obtain ⟨hF8, hc8, g0, g8, g16, g24, g32, g40, g72, g80, g48⟩ := st8_facts hO m1 (r .x23)
    ((Model.limbs (t5.sponge.sample.1 * (tt.getD 1 0 + t5.sponge.sample.1 * tt.getD 2 0))).1 ^^^
      (Model.limbs (tt.getD 0 0)).1)
    ((Model.limbs (t5.sponge.sample.1 * (tt.getD 1 0 + t5.sponge.sample.1 * tt.getD 2 0))).2 ^^^
      (Model.limbs (tt.getD 0 0)).2)
  rw [hm2] at hF8 hc8 g0 g8 g16 g24 g32 g40 g72 g80 g48
  -- what the call and the stores keep
  have nres : ∀ off, off < 0x4e0 → ¬ InRes V (V.sl off) := fun off ho h => by
    have := sl_toNat hO ho; unfold InRes Ent.sl at h; omega
  have hsk : ∀ off, off < 0x4e0 → m2.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho =>
    (hF8 _ (nres off ho)).trans (hsk1 off ho)
  have hblk : ∀ d ∈ bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ bX, ∀ a : Word, d.Mem a.toNat →
      m2.getMem a = M.getMem a := fun d hd a ha => by
    have := own_block hO hH hd
    simp only [Hole.Mem, Hole.stop] at ha
    rw [hF8 a fun h => by unfold InRes at h; simp only [Ent.res] at hle h; omega]
    exact hbk1 d (List.mem_append_left _ hd) a ha
  have hH1 := hB1.2.2.2.2.2
  have hblkW : ∀ d ∈ bW, ∀ a : Word, d.Mem a.toNat → m2.getMem a = m1.getMem a := fun d hd a ha => by
    have := own_block hO hH1 (List.mem_append_right _ hd)
    simp only [Hole.Mem, Hole.stop] at ha
    exact hF8 a fun h => by unfold InRes at h; simp only [Ent.res] at hle h; omega
  -- the Model's run
  obtain ⟨tg, hg, hsm⟩ := hMid.2.2.1
  have hrun := vl_some hMid.1.1 hMid.2.1 hg hsm hSc1 hSc2.1 hSc2.2 hck2 hw
  have hMid' := mid_keep hMid (fun off ho => hsk off (by omega)) fun d hd a ha => hblk d
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hd))))))) a ha
  obtain ⟨-, -, -, ⟨⟨-, -, hbM, hm8, hmlt, s8, s10⟩, s38⟩, hELM, -, s48, -⟩ := hMid
  obtain ⟨pp, s170, s168, hEP⟩ := hBf.1
  have hbM' : ∀ d ∈ bM, ∀ a : Word, d.Mem a.toNat → m2.getMem a = M.getMem a :=
    fun d hd => hblk d (by simp [hd])
  have hEM : EBuf m2 mptr 16 (Model.instanceWeightsRust s) bM := ebuf_blk ⟨by rwa [show GenF.Layouts.E.byteSize * 16
    = 256 from rfl], by rw [weights_length], by simp only [GenF.Layouts.E.byteSize]; omega, hELM⟩ hbM'
  have hEP' := ebuf_blk hEP fun d hd => hblk d (by simp [hd])
  have q : ∀ a b : Nat, V.res + BitVec.ofNat 64 a + BitVec.ofNat 64 b = V.res + BitVec.ofNat 64 (a + b) :=
    fun a b => by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have q0 : V.res + BitVec.ofNat 64 0 = V.res := BitVec.add_zero _
  refine ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt, bL,
    bT, bZ, bN, _, _, bX, bW, hrun, hMid', hbE, (hsk _ (by decide)).trans s210, hSc1, hSc2, base_res hO hB1 hF8 hc8 h2,
    tr_res hTK hO hTr (FrameW.trans hFs hF8 fun a h => .inr h) (fun c hc => List.mem_append_right _ hc),
    bufs_blk hBf (fun d hd => hblk d (by
        simp only [List.mem_append] at hd ⊢; rcases hd with (((hd | hd) | hd) | hd) | hd <;> simp [hd]))
      (fun off _ h2 => hsk off (by omega)) h24 h25,
    ⟨bM, bPt, bW, ?_, ?_, ?_, ?_, rfl⟩, ⟨_, EVecAtH.move hEX (fun o ho => ?_) fun b hb y h1 h2 =>
      hblk b (List.mem_append_right _ hb) y ⟨h1, h2⟩⟩, h19, h9.trans ((hsk1 8 (by decide)).trans s8),
    h18.trans ((hsk1 16 (by decide)).trans s10), h22.trans e22, h8.trans (hsk 0x448 (by decide)).symm,
    h13.trans ((hsk1 0x440 (by decide)).trans (hsk 0x440 (by decide)).symm),
    h26.trans (e26.trans (hsk 0x150 (by decide)).symm), h23.trans e23, (hsk _ (by decide)).trans s238⟩
  · simp only [EAtH, GenF.Layouts.KeccakClaim.value, GenF.Layouts.E.c0, GenF.Layouts.E.c1, q, Nat.add_zero,
      Nat.reduceAdd]
    rw [g72, add_limbs]
    exact ⟨rfl, g80⟩
  · refine evec_of_ebuf hEM (by decide) ?_ ?_ ?_
    · simp only [GenF.Layouts.KeccakClaim.mu, q0]; exact g0
    · simp only [GenF.Layouts.KeccakClaim.mu, q0]; exact g8.trans ((hsk1 56 (by decide)).trans s38)
    · simp only [GenF.Layouts.KeccakClaim.mu, q0, weights_length]; exact g16
  · refine evec_of_ebuf hEP' (by have := hEP.2.2.1; simp only [GenF.Layouts.E.byteSize] at this; omega) ?_ ?_ ?_
    · exact g24.trans e23
    · simp only [GenF.Layouts.KeccakClaim.point, q]; exact g32.trans ((hsk1 0x170 (by decide)).trans s170)
    · simp only [GenF.Layouts.KeccakClaim.point, q]; exact g40.trans ((hsk1 0x168 (by decide)).trans s168)
  · refine EVecAtH.move hEW (fun o ho => ?_) fun b hb y h1 h2 => hblkW b hb y ⟨h1, h2⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · simpa only [GenF.Layouts.KeccakClaim.weights, GenF.Layouts.Vec.cap, q] using g48 48 (by decide) (by decide)
    · simpa only [GenF.Layouts.KeccakClaim.weights, GenF.Layouts.Vec.ptr, q] using g48 56 (by decide) (by decide)
    · simpa only [GenF.Layouts.KeccakClaim.weights, GenF.Layouts.Vec.len, q] using g48 64 (by decide) (by decide)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · simpa only [Ent.sl, GenF.Layouts.Vec.cap, BitVec.add_zero] using hsk 0x440 (by decide)
    · simpa only [Ent.sl, GenF.Layouts.Vec.ptr, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using hsk 0x448 (by decide)
    · simpa only [Ent.sl, GenF.Layouts.Vec.len, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using hsk 0x450 (by decide)

set_option maxHeartbeats 390000 in
-- one executor run: 24 instructions, `linear_transpose` and the eight stores into the result's slot
set_option rv_sym.heap true in
/-- **`linear_transpose` and the result** (labels 1634 to 1657): the next weights transposed into the result's
slot, its `mu`, `point` and `value` stored, to label 1658 (`C1658`). -/
theorem ac4 (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → A1634 V r M →
    (∀ r' M', C1658 V r' M' → At V 3316 r' M') → At V 3268 r M := by
  intro V L need r M hO hC hk
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt, bL,
    bT, bZ, bN, bX, hN, h919, h1011⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nT, hLT, hnT⟩ := hO.callees.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB := hN.2.2.2.2.2.2.1
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hstkT : V.env.stackLimit.toNat + nT ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  have hsl := hO.pre.2.stackLimit_ge
  have s48 : M.getMem (V.sp + 72#64) = V.res := hN.1.2.2.2.2.2.2.1
  obtain ⟨cx, px, -, hpx, hlx, -, hEXb⟩ := evec_ebuf hN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, hELx, hwx⟩ := ebuf_eslice hO hB.2.2.2.2.2 hEXb (fun d hd => List.mem_append_right _ hd) V.sp
  have e1096 : M.getMem (V.sp + 1096#64) = px := by
    simpa only [Ent.sl, GenF.Layouts.Vec.ptr, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using hpx
  have e1104 : M.getMem (V.sp + 1104#64) = BitVec.ofNat 64 (Model.nextWeightsRust (Model.eqKernelRust (lp.take 6))
      (Model.eqKernelRust (lp.drop 6)) t5.sponge.sample.1).length := by
    simpa only [Ent.sl, GenF.Layouts.Vec.len, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using hlx
  obtain ⟨hra, hle, hhi⟩ := res_facts hO
  have t48 : (V.res + 48#64).toNat = V.res.toNat + 48 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hR := And.intro hB.1 (And.intro h919.1 (And.intro h919.2 (And.intro h1011.1 h1011.2)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [3316] with [hL, hnT] using [hLT (Model.nextWeightsRust (Model.eqKernelRust (lp.take 6))
      (Model.eqKernelRust (lp.drop 6)) t5.sponge.sample.1)
    (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ bX ++ V.live) [] (V.τ + (spentL V + NextWeights.nwP 0 1600))]
  all_goals simp only [s48] at *
  · exact hB.2.2.2.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [e1096]; exact hELx.2
  · rw [e1096]; exact hwx
  · obtain ⟨⟨g, hat, hhi'⟩, -⟩ := hB.2.2.2.2.2
    exact ⟨g, hat, by simp, hhi'⟩
  · intro fr st r' m' hs ha
    rcases hs.2 with h | h
    · exact hO.hstop fr st r' m'
        ⟨hs.1, .inl fun hroom => h (room_of (by have := spent_le_vlPR hO; omega) hroom)⟩ ha
    · exact absurd h (by unfold LinearTranspose.LtFail; simp [Model.linearTransposeRust, Model.nextWeightsRust])
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    simp only [LinearTranspose.LtPost, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hm
    obtain ⟨w, bW, hw, hEW, hlv', hfrs⟩ := hm
    refine hk _ _ (ac4_post hTK hO hN ?_ ?_ hret1_14 hret1_15 hret1_17 hA' hr
      ⟨w, bW, hw, hEW, hlv', hfrs⟩ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x13 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..))
    all_goals simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]

/-- **V-AC** (`GAC`, labels 1589 to 1657), from T's announced `TranscriptAtH.keep` and `TranscriptAtH.of_sponge`. -/
theorem gAC_of (hTK : TrKeepT) (hTS : TrSpongeT) : GAC := fun V L need r M hO hC hk =>
  ac1a hTS V L need r M hO hC fun r1 M1 h1 => ac1b hTK V L need r1 M1 hO h1 fun r2 M2 h2 =>
    ac2 hTK V L need r2 M2 hO h2 fun r3 M3 h3 => ac3 hTK V L need r3 M3 hO h3 fun r4 M4 h4 =>
      ac4 hTK V L need r4 M4 hO h4 hk

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.vl_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.vl_some

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.ac1a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.ac1a

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.ac1b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.ac1b

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.ac2_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.ac2_post

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.ac2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.ac2

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.ac3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.ac3

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.tr_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.tr_res

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.base_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.base_res

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.ltcall_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.ltcall_keep

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.st8_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.st8_facts

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.ac4_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.ac4_post

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.ac4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.ac4

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gAC_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gAC_of
