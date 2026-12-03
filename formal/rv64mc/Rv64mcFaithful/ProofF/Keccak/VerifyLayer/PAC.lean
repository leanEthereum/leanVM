/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PAC

  **V-AC of `verify_layer`** (`GAC`, labels 1589 to 1657): `beta = sample()` (T's `SampleC` on the transcript's
  sponge, carried back to the transcript by T's announced `TranscriptAtH.of_sponge`, `TrSpongeT`), the 25 lane
  weights (closure 4), the next weights (closure 5, `from_iter`), the new value `t[0] + beta (t[1] + beta t[2])` by
  two `E::mul`s, `linear_transpose` into the result's slot, and the result's claim; the composed run equation of
  `Model.verifyLayerRust` that label 1658 carries. The transcript is kept by T's announced `TranscriptAtH.keep`
  (`TrKeepT`).

  The part is cut after each callee: `A1592` (`sample`'s return), `A1603` (closure 4's), `A1613` (closure 5's).

  ## Main definitions

  * `Ac`, `A1592`, `A1603`, `Nx`, `A1613`, `st4b`

  ## Main results

  * `grindBits2`, `vl_some` (the Model's run, `some`)
  * `bufs_blk`, `Ac.keep`, `st4b_facts`, `ac2_post`
  * `ac1a` (to 1592), `ac1b` (to 1603); not yet: `ac2` (closure 5's call), `ac3`, `ac4`, `gAC_of`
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
  · simpa only [Ent.sl, Layouts.Vec.cap, BitVec.add_zero] using hsk 0x268 (by decide) (by decide)
  · simpa only [Ent.sl, Layouts.Vec.ptr, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using hsk 0x270 (by decide)
      (by decide)
  · simpa only [Ent.sl, Layouts.Vec.len, BitVec.add_assoc, BitVec.ofNat_add_ofNat] using hsk 0x278 (by decide)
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
