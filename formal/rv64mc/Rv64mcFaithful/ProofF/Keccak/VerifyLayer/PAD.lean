/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PAD

  **V-AD of `verify_layer`, the `Ok` path's drops** (`GAD`, labels 1658 to 1736): the next weights, `eq_lane`, `eq_z`,
  `t`, `local`, `equalities` and the product freed in turn, each where it has a block, then the epilogue's cut
  with the `Ok` post: the result's claim in the slot owning `mu`, the point and the weights (new blocks, the live
  set a permutation of them and the entry's), the transcript at the Model's final state. The transcript is kept
  across the frees by T's announced `TranscriptAtH.keep` (`TrKeepT`).

  ## Main definitions

  * `okF`, `OkBufs`, `OkSt`: the blocks still to free and the state between the frees

  ## Main results

  * `perm_erase_last`, `free_slots`, `claim_free`, `ekD_le_ekP`, `scD_le_scP`, `spent_le_vlPR`, `c1572_of_ok`
  * `gAD_of`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PT1
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PE1
import Rv64mcFaithful.ProofF.Shared.Lemmas.Move

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap

/-- **The `Ok` path's blocks still to free** after `7 - k` frees: the first `k` of the product, `equalities`, `local`,
`t`, `eq_z`, `eq_lane` and the next weights. -/
def okF (bP bE bL bT bZ bN bX : List Hole) : Nat → List Hole
  | 0 => []
  | 1 => bP
  | 2 => bP ++ bE
  | 3 => bP ++ bE ++ bL
  | 4 => bP ++ bE ++ bL ++ bT
  | 5 => bP ++ bE ++ bL ++ bT ++ bZ
  | 6 => bP ++ bE ++ bL ++ bT ++ bZ ++ bN
  | _ => bP ++ bE ++ bL ++ bT ++ bZ ++ bN ++ bX

/-- **The buffers to free, as their words give them**: each a `BufH` at its pointer of its capacity's bytes. -/
def OkBufs (V : Ent) (r : Reg → Word) (M : MachineState) (bP bE bL bT bZ bN bX : List Hole) : Prop :=
  BufH (M.getMem (V.sl 0x448)) (16 * (M.getMem (V.sl 0x440)).toNat) bX ∧
    BufH (M.getMem (V.sl 0x150)) (16 * (M.getMem (V.sl 0x148)).toNat) bN ∧
    BufH (M.getMem (V.sl 0x270)) (16 * (M.getMem (V.sl 0x268)).toNat) bZ ∧
    BufH (r .x25) (16 * (M.getMem (V.sl 0x158)).toNat) bT ∧
    BufH (M.getMem (V.sl 0x180)) (16 * (M.getMem (V.sl 0x178)).toNat) bL ∧
    BufH (M.getMem (V.sl 0x210)) (24 * V.c.point.length) bE ∧
    M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length ∧ BufH (r .x22) (16 * (M.getMem (V.sl 0x50)).toNat) bP

theorem OkBufs.keep {V : Ent} {r r' : Reg → Word} {M M' : MachineState} {bP bE bL bT bZ bN bX : List Hole}
    (h : OkBufs V r M bP bE bL bT bZ bN bX) (hs : ∀ off, off < 0x4e0 → M'.getMem (V.sl off) = M.getMem (V.sl off))
    (h22 : r' .x22 = r .x22) (h25 : r' .x25 = r .x25) : OkBufs V r' M' bP bE bL bT bZ bN bX := by
  obtain ⟨hX, hN, hZ, hT, hL, hE, h238, hP⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (hs _ (by decide)).trans h238, ?_⟩
  · rw [hs _ (by decide), hs _ (by decide)]; exact hX
  · rw [hs _ (by decide), hs _ (by decide)]; exact hN
  · rw [hs _ (by decide), hs _ (by decide)]; exact hZ
  · rw [hs _ (by decide), h25]; exact hT
  · rw [hs _ (by decide), hs _ (by decide)]; exact hL
  · rw [hs _ (by decide)]; exact hE
  · rw [hs _ (by decide), h22]; exact hP

/-- **The state between the `Ok` path's frees**, `k` of them left: the Model's `some`, the cut's common part with the
claim's blocks `bK` and the ones still to free, the charge within the peak, the transcript, the result's claim,
the buffers' words, the allocator's static and `HoleList` in `x9`, `x18`, and the registers the next frees read. -/
def OkSt (V : Ent) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ spent c' t' bK bP bE bL bT bZ bN bX bs, (Model.verifyLayerRust V.shape V.step V.c).run V.t = some (c', t') ∧
    Base V bs spent r M ∧ spent ≤ vlPR V.regs V.m ∧ bs.Perm (bK ++ okF bP bE bL bT bZ bN bX k) ∧ Tr V bs t' M ∧
    KeccakClaimAtH M V.res c' bK ∧ OkBufs V r M bP bE bL bT bZ bN bX ∧
    r .x9 = 0xa0002008#64 ∧ r .x18 = 0xa0002010#64 ∧
    (k = 7 → r .x13 = M.getMem (V.sl 0x440) ∧ r .x8 = M.getMem (V.sl 0x448)) ∧
    (6 ≤ k → r .x26 = M.getMem (V.sl 0x150)) ∧
    (k ≤ 5 → r .x8 = M.getMem (V.sl 0x50) ∧ r .x19 = M.getMem (V.sl 0x238) ∧ r .x20 = M.getMem (V.sl 0x178))

/-- **A block off a list a permutation of `K ++ F ++ [b]`.** -/
theorem perm_erase_last {bs K F : List Hole} {b : Hole} (hp : bs.Perm (K ++ F ++ [b])) (hnd : bs.Nodup) :
    (bs.erase b).Perm (K ++ F) := by
  have hnd' := hp.nodup_iff.1 hnd
  have hn : b ∉ K ++ F := fun h => (List.nodup_append.1 hnd').2.2 _ h _ (List.mem_singleton_self _) rfl
  refine (hp.erase b).trans ?_
  rw [List.erase_append_right _ hn, List.erase_cons_head, List.append_nil]

/-- **A free keeps the frame's words.** -/
theorem free_slots {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {lv : List Hole} {M M2 : MachineState} (hF : FrameW (StepW V.env lv V.sp) M M2) :
    ∀ off, off < 0x4e0 → M2.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho => by
  have t : (V.sl off).toNat = V.top.toNat - 0x4e0 + off := sl_toNat hO ho
  have hss := V.env.stat_le_stack
  have hsl := hO.pre.2.stackLimit_ge
  have hfr := hO.frame
  have hspn := sp_toNat hO
  rw [hO.hae] at hss; simp only [AllocEnv.image] at hss
  exact hF _ fun hw => by rcases stepW_img hO hw with h | h | h <;> omega

/-- **A free keeps the result's claim**: its header on the caller's stack, its blocks in use. -/
theorem claim_free {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {lv bK : List Hole} {M M2 : MachineState} {c' : KeccakClaim} (hF : FrameW (StepW V.env lv V.sp) M M2)
    (hK : ∀ b ∈ bK, b ∈ lv) (hKb : ∀ b ∈ bK, b.addr + b.size ≤ 0x78000000) (hC : KeccakClaimAtH M V.res c' bK) :
    KeccakClaimAtH M2 V.res c' bK := by
  obtain ⟨-, ⟨-, hle, hhi⟩, -⟩ := hO.vl
  rw [hO.sp0] at hle
  have hle' : V.top.toNat ≤ V.res.toNat := hle
  have hhi' : V.res.toNat + 88 ≤ 0xc0000000 := hhi
  have hss := V.env.stat_le_stack
  have hsl := hO.pre.2.stackLimit_ge
  have hfr := hO.frame
  have hspn := sp_toNat hO
  rw [hO.hae] at hss; simp only [AllocEnv.image] at hss
  have hA : ∀ k, k < 88 → ¬ StepW V.env lv V.sp (V.res + BitVec.ofNat 64 k) := fun k hk hw => by
    have e : (V.res + BitVec.ofNat 64 k).toNat = V.res.toNat + k := toNat_add_ofNat (by omega)
    rcases stepW_img hO hw with h | h | h <;> omega
  have hA' : ∀ o v, o + v < 88 → ¬ StepW V.env lv V.sp (V.res + BitVec.ofNat 64 o + BitVec.ofNat 64 v) :=
    fun o v h => by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact hA _ h
  have hWb : ∀ c ∈ bK, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.addr + c.size → ¬ StepW V.env lv V.sp x :=
    fun c hc x h1 h2 hw => by
      have := hKb c hc
      rcases stepW_img hO hw with h | h | ⟨-, -, h⟩
      · omega
      · omega
      · exact h c (hK c hc) ⟨h1, by simp only [Hole.stop]; omega⟩
  obtain ⟨bm, bp, bw, hv, hmu, hpt, hw, rfl⟩ := hC
  have e72 : (V.res + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.value).toNat = V.res.toNat + 72 :=
    toNat_add_ofNat (by simp only [GenF.Layouts.KeccakClaim.value]; omega)
  refine ⟨bm, bp, bw, EAtH.keep (fun y h1 h2 => hF _ fun hw' => ?_) hv (by omega),
    EVecAtH.keep hmu hF ⟨hA' _ _ (by decide), hA' _ _ (by decide), hA' _ _ (by decide)⟩
      (fun b hb => hWb b (by simp [hb])),
    EVecAtH.keep hpt hF ⟨hA' _ _ (by decide), hA' _ _ (by decide), hA' _ _ (by decide)⟩
      (fun b hb => hWb b (by simp [hb])),
    EVecAtH.keep hw hF ⟨hA' _ _ (by decide), hA' _ _ (by decide), hA' _ _ (by decide)⟩
      (fun b hb => hWb b (by simp [hb])), rfl⟩
  rcases stepW_img hO hw' with h | h | h <;> omega

/-- `eq_kernel`'s drift is within its peak. -/
theorem ekD_le_ekP (n : Nat) : ekD n ≤ ekP n := by
  simp only [ekD, ekP, eqKernelP]; omega

/-- `sumcheck`'s drift is within its peak. -/
theorem scD_le_scP (count n : Nat) : scD n ≤ scP count n := by
  simp only [scD, scP, sumcheckP]
  split
  · subst_vars; simp [allocP]
  · omega

/-- **The `Ok` path's charges are within the contract's peak.** -/
theorem spent_le_vlPR {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need) :
    spentL V + NextWeights.nwP 0 1600 + LinearTranspose.ltP ≤ vlPR V.regs V.m := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hkc, -⟩, hva⟩ := hO.vl
  obtain ⟨h12, -, -, -, -, h4, hle, h59, -⟩ := hva
  obtain ⟨bm, bp, bw, -, -, hpv, -, -⟩ := hkc
  obtain ⟨cp, pp, -, -, hlen, -, -⟩ := evec_ebuf hpv
  have e : V.regs .x15 + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.len) =
      V.regs .x15 + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.point + BitVec.ofNat 64 GenF.Layouts.Vec.len := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  unfold vlPR vlP spentL
  rw [e, hlen, h12, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show V.shape.logSteps < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show V.c.point.length < 2 ^ 64 by omega)]
  simp only [Ent.pb]
  have := ekD_le_ekP (V.c.point.length - (V.shape.logSteps - 4))
  have := scD_le_scP 3 V.c.point.length
  have := scD_le_scP 4 11
  have := ekD_le_ekP 6
  have := ekD_le_ekP 5
  have e47 : nsD 47 = nsP 47 := rfl
  have e3 : nsD 3 = nsP 3 := rfl
  omega

/-- **The `Ok` path's end is the epilogue's cut**: nothing left to free, the claim in the slot. -/
theorem c1572_of_ok {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {r : Reg → Word} {M : MachineState} (h : OkSt V 0 r M) : C1572 V r M := by
  obtain ⟨spent, c', t', bK, bP, bE, bL, bT, bZ, bN, bX, bs, hrun, hB, hsp, hperm, hTr, hCl, -⟩ := h
  have hH := hB.2.2.2.2.2
  obtain ⟨h2, hsv, hfr, hst, hcode, ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩⟩ := hB
  simp only [okF, List.append_nil] at hperm
  refine ⟨h2, hsv, hfr, hst, hcode, g, bs ++ V.live, hat,
    ⟨fun b hb _ => List.mem_append_right _ hb, fun b hb hbl => ?_⟩, ?_⟩
  · rcases List.mem_append.1 hb with h | h
    · have := (hbs b h).2; omega
    · exact absurd h hbl
  simp only [VlPost, hrun]
  have e : V.regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultKeccakClaim.Ok.f0 = V.res := BitVec.add_zero _
  refine ⟨?_, ⟨bK, hperm.append_right _, fun b hb => (hbs b (hperm.symm.subset hb)).1,
    by rw [e]; exact hCl, fun b hb => (own_block hO hH (hperm.symm.subset hb)).2.2⟩,
    hTr.1, hTr.2⟩
  obtain ⟨bm, bp, bw, -, hmu, -⟩ := hCl
  obtain ⟨cap, ptr, hc0, -, -, -, ⟨-, -, hlt, -⟩⟩ := evec_ebuf hmu
  simp only [GenF.Layouts.KeccakClaim.mu, GenF.Layouts.Vec.cap, BitVec.add_zero] at hc0
  simp only [GenF.Layouts.E.byteSize] at hlt
  intro he
  rw [show V.regs .x10 = V.res from rfl, hc0] at he
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  simp only [GenF.Layouts.ResultKeccakClaim.Err.tag] at this
  omega

/-- **Label 1658's state is the first free's**: the claim's blocks and the seven to free, by their words. -/
theorem ok_init {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {r : Reg → Word} {M : MachineState} (hC : C1658 V r M) : OkSt V 7 r M := by
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt, bL,
    bT, bZ, bN, c', t', bX, bW, hrun, hMid, hbE, h210, -, -, hB, hTr, hBf, hCl, ⟨xs, hX⟩, -, h9, h18, h22, h8, h13,
    h26, -, h238⟩ := hC
  obtain ⟨hPr, -, -, -, -, -, -, -, h50, -⟩ := hMid
  obtain ⟨-, ⟨cl, lptr, h178, h180, hbL⟩, -, ⟨ct, h158, hbT⟩, -, hZ, ⟨cn, nptr, h148, h150, -, hbN⟩⟩ := hBf
  obtain ⟨cz, zptr, h268, h270, -, -, hbZ⟩ := evec_ebuf hZ
  obtain ⟨cx, xptr, h440, h448, -, -, hbX⟩ := evec_ebuf hX
  have hH := hB.2.2.2.2.2
  have e0 : ∀ o, V.sl o + BitVec.ofNat 64 GenF.Layouts.Vec.cap = V.sl o := fun o => by
    simp only [GenF.Layouts.Vec.cap]; exact BitVec.add_zero _
  have e8 : ∀ o, V.sl o + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = V.sl (o + 8) := fun o => by
    simp only [Ent.sl, GenF.Layouts.Vec.ptr, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rw [e0] at h268 h440
  rw [e8] at h270 h448
  refine ⟨_, c', t', bM ++ bPt ++ bW, bP, bE, bL, bT, bZ, bN, bX, _, hrun, hB, spent_le_vlPR hO,
    List.perm_iff_count.2 fun a => by simp only [okF, List.count_append]; omega, hTr, hCl,
    ⟨?_, ?_, ?_, ?_, ?_, by rw [h210]; exact hbE, h238, ?_⟩, h9, h18, fun _ => ⟨h13, h8⟩, fun _ => h26,
    fun h => absurd h (by decide)⟩
  · rw [h448, h440]; exact bufH_ofNat hO hH (fun b hb => by simp [hb]) (by simpa only [GenF.Layouts.E.byteSize]
      using hbX.1)
  · rw [h150, h148]; exact bufH_ofNat hO hH (fun b hb => by simp [hb]) (by simpa only [GenF.Layouts.E.byteSize]
      using hbN.1)
  · rw [h270, h268]; exact bufH_ofNat hO hH (fun b hb => by simp [hb]) (by simpa only [GenF.Layouts.E.byteSize]
      using hbZ.1)
  · rw [h158]; exact bufH_ofNat hO hH (fun b hb => by simp [hb]) (by simpa only [GenF.Layouts.E.byteSize]
      using hbT.1)
  · rw [h180, h178]; exact bufH_ofNat hO hH (fun b hb => by simp [hb]) (by simpa only [GenF.Layouts.E.byteSize]
      using hbL.1)
  · rw [h22, h50]; exact bufH_ofNat hO hH (fun b hb => by simp [hb]) (by simpa only [GenF.Layouts.E.byteSize]
      using hPr.2.2.1)

/-! ## The seven frees -/

set_option hygiene false in
/-- The common set-up of a free on the `Ok` path. -/
macro "ad_setup" : tactic => `(tactic| (
  obtain ⟨spent, c', t', bK, bP, bE, bL, bT, bZ, bN, bX, bs, hrun, hB, hsp, hperm, hTr, hCl, hBf, h9, h18, h7, h6,
    h5⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nD, hD, hnD⟩ := hO.callees.2.2.2.1
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hB.2.2.2.2.2
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hsl := hO.pre.2.stackLimit_ge
  have hstkD : V.env.stackLimit.toNat + nD ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal : V.sp.toNat % 16 = 0 := by omega))

set_option hygiene false in
/-- A buffer of the `Ok` path with a block: the block, its membership and bounds. -/
macro "ad_blk" hb:term:max blk:term:max : tactic => `(tactic| (
  rcases buf16 $hb with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbsz⟩
  · exact absurd h0 hc
  obtain ⟨ba, bsz⟩ := blk
  simp only at hba hbsz
  subst hba hbsz
  have hmem : $blk ∈ bs := hperm.symm.subset (by simp [okF])
  have hk' := hat.1.2.2.1.block _ (List.mem_append_left _ hmem)
  have htp := hat.1.2.1
  rw [hO.hae] at htp; simp only [AllocEnv.image, Hole.stop] at hk' htp))

set_option hygiene false in
/-- The free's precondition on the `Ok` path. -/
macro "ad_pre" sz:tactic : tactic => `(tactic| (
  refine Drop.VecVecForm.freePre_intro hat (List.mem_append_left _ hmem) ?_ ?_ ?_ ?_
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; try rfl
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
  · (simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    $sz))

set_option hygiene false in
/-- A free on the `Ok` path: `dealloc_site`, the cut's common part, the frame's words, the blocks' permutation, the
transcript and the claim kept. -/
macro "ad_free" pre:term:max blk:term:max sz:tactic : tactic => `(tactic| (
  obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hO.hae) hat (b := $blk)
    (List.mem_append_left _ hmem)
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.hae]; rfl)
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; try rfl)
    (by (simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]); $sz)
    hret1_14 hret1_16 (a := 2684362760#64) (by rw [hO.hae]; rfl) rfl
  simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hF4
  have hS2 : V.env.Static (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
    have hlay := V.env.layout
    have hok := V.env.alloc_ok
    unfold AllocEnv.Ok at hok
    rw [hO.hae] at hlay hok; simp only [AllocEnv.image] at hlay hok
    refine V.env.static_setMem hret1_15 ?_
    show 2684362760 < _ ∨ _ ≤ 2684362760; omega
  have hB2 := base_free hO hB hmem hat hhi hd hA4 hF4 hS2 (by rw [MachineState.code_setMem, hret1_17])
    (r' := fun _ => V.sp) rfl
  rw [List.erase_append_left _ hmem] at hF4
  have hsl2 := free_slots hO hF4
  have hperm2 : (bs.erase $blk).Perm (bK ++ $pre) :=
    perm_erase_last (by rw [List.append_assoc]; exact hperm) hnd
  have hTr2 := tr_step hTK hO hTr hF4 (fun c hc => List.mem_append_right _ hc) (le_refl _)
  have hCl2 := claim_free hO hF4 (fun b hb => List.mem_append_left _ (hperm2.symm.subset (List.mem_append_left _ hb)))
    (fun b hb => (own_block hO hB.2.2.2.2.2 (hperm.symm.subset (List.mem_append_left _ hb))).2.1) hCl))

set_option hygiene false in
/-- The size of a buffer of `E`s: `cap << 4`. -/
macro "ad_sz4" : tactic => `(tactic| (
  rw [shl4_blk rfl (by first | omega | (simp only [Ent.sl] at hk'; omega))]; try rfl))

set_option rv_sym.heap true in
/-- **Labels 1658 to 1667**: the next weights freed. -/
theorem ad7 (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → OkSt V 7 r M →
    (∀ r' M', OkSt V 6 r' M' → At V 3336 r' M') → At V 3316 r M := by
  intro V L need r M hO hC hk
  ad_setup
  obtain ⟨h13, h8⟩ := h7 rfl
  have hFree := Drop.VecVecForm.free_contract hO.hae hD g (bs ++ V.live)
    ⟨(M.getMem (V.sl 0x448)).toNat, alignSize (16 * (M.getMem (V.sl 0x440)).toNat)⟩
  have hR := And.intro hB.1 (And.intro h9 (And.intro h18 (And.intro h13 h8)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [3336] with [hL, hnD] using [hFree]
  · rcases buf16 hBf.1 with ⟨-, rfl⟩ | ⟨h0, -⟩
    · refine hk _ _ ⟨spent, c', t', bK, bP, bE, bL, bT, bZ, bN, [], bs, hrun, ⟨rfl, hB.2⟩, hsp,
        by simpa only [okF, List.append_nil] using hperm, hTr, hCl, hBf.keep (fun _ _ => rfl) rfl rfl, rfl, rfl,
        fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide)⟩
      rw [Tactic.rf_get_x26]; exact h6 (by decide)
    · exact absurd hc h0
  · exact hB.2.2.2.1
  all_goals ad_blk hBf.1
    (⟨(M.getMem (V.sl 0x448)).toNat, alignSize (16 * (M.getMem (V.sl 0x440)).toNat)⟩ : Hole)
  · ad_pre ad_sz4
  · ad_free (okF bP bE bL bT bZ bN
      [⟨(M.getMem (V.sl 0x448)).toNat, alignSize (16 * (M.getMem (V.sl 0x440)).toNat)⟩] 6)
      (⟨(M.getMem (V.sl 0x448)).toNat, alignSize (16 * (M.getMem (V.sl 0x440)).toNat)⟩ : Hole) ad_sz4
    refine hk _ _ ⟨spent, c', t', bK, bP, bE, bL, bT, bZ, bN, _, _, hrun, ⟨rfl, hB2.2⟩, hsp, hperm2, hTr2, hCl2,
      hBf.keep hsl2 rfl rfl, rfl, rfl, fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide)⟩
    rw [Tactic.rf_get_x26, hsl2 _ (by decide)]
    exact h6 (by decide)

set_option rv_sym.heap true in
/-- **Labels 1668 to 1681**: `eq_lane` freed; the ladder's registers loaded. -/
theorem ad6 (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → OkSt V 6 r M →
    (∀ r' M', OkSt V 5 r' M' → At V 3364 r' M') → At V 3336 r M := by
  intro V L need r M hO hC hk
  ad_setup
  have hFree := Drop.VecVecForm.free_contract hO.hae hD g (bs ++ V.live)
    ⟨(M.getMem (V.sl 0x150)).toNat, alignSize (16 * (M.getMem (V.sl 0x148)).toNat)⟩
  have hR := And.intro hB.1 (And.intro h9 (And.intro h18 (h6 (by decide))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [3364] with [hL, hnD] using [hFree]
  · rcases buf16 hBf.2.1 with ⟨-, rfl⟩ | ⟨h0, -⟩
    · refine hk _ _ ⟨spent, c', t', bK, bP, bE, bL, bT, bZ, [], bX, bs, hrun, ⟨rfl, hB.2⟩, hsp,
        by simpa only [okF, List.append_nil] using hperm, hTr, hCl, hBf.keep (fun _ _ => rfl) rfl rfl, rfl, rfl,
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩⟩
      · rw [Tactic.rf_get_x8]; rfl
      · rw [Tactic.rf_get_x19]; rfl
      · rw [Tactic.rf_get_x20]; rfl
    · exact absurd hc h0
  · exact hB.2.2.2.1
  all_goals ad_blk hBf.2.1
    (⟨(M.getMem (V.sl 0x150)).toNat, alignSize (16 * (M.getMem (V.sl 0x148)).toNat)⟩ : Hole)
  · ad_pre ad_sz4
  · ad_free (okF bP bE bL bT bZ [⟨(M.getMem (V.sl 0x150)).toNat, alignSize (16 * (M.getMem (V.sl 0x148)).toNat)⟩]
      bX 5) (⟨(M.getMem (V.sl 0x150)).toNat, alignSize (16 * (M.getMem (V.sl 0x148)).toNat)⟩ : Hole) ad_sz4
    refine hk _ _ ⟨spent, c', t', bK, bP, bE, bL, bT, bZ, _, bX, _, hrun, ⟨rfl, hB2.2⟩, hsp, hperm2, hTr2, hCl2,
      hBf.keep hsl2 rfl rfl, rfl, rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨?_, ?_, ?_⟩⟩
    · rw [Tactic.rf_get_x8, hsl2 _ (by decide)]; rfl
    · rw [Tactic.rf_get_x19, hsl2 _ (by decide)]; rfl
    · rw [Tactic.rf_get_x20, hsl2 _ (by decide)]; rfl

set_option rv_sym.heap true in
/-- **Labels 1682 to 1692**: `eq_z` freed. -/
theorem ad5 (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → OkSt V 5 r M →
    (∀ r' M', OkSt V 4 r' M' → At V 3386 r' M') → At V 3364 r M := by
  intro V L need r M hO hC hk
  ad_setup
  obtain ⟨h8, h19, h20⟩ := h5 (by decide)
  have hFree := Drop.VecVecForm.free_contract hO.hae hD g (bs ++ V.live)
    ⟨(M.getMem (V.sl 0x270)).toNat, alignSize (16 * (M.getMem (V.sl 0x268)).toNat)⟩
  have hR := And.intro hB.1 (And.intro h9 h18)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3386] with [hL, hnD] using [hFree]
  · rcases buf16 hBf.2.2.1 with ⟨-, rfl⟩ | ⟨h0, -⟩
    · refine hk _ _ ⟨spent, c', t', bK, bP, bE, bL, bT, [], bN, bX, bs, hrun, ⟨rfl, hB.2⟩, hsp,
        by simpa only [okF, List.append_nil] using hperm, hTr, hCl, hBf.keep (fun _ _ => rfl) rfl rfl, rfl, rfl,
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩⟩
      · rw [Tactic.rf_get_x8]; exact h8
      · rw [Tactic.rf_get_x19]; exact h19
      · rw [Tactic.rf_get_x20]; exact h20
    · exact absurd hc h0
  · exact hB.2.2.2.1
  all_goals ad_blk hBf.2.2.1
    (⟨(M.getMem (V.sl 0x270)).toNat, alignSize (16 * (M.getMem (V.sl 0x268)).toNat)⟩ : Hole)
  · ad_pre ad_sz4
  · ad_free (okF bP bE bL bT [⟨(M.getMem (V.sl 0x270)).toNat, alignSize (16 * (M.getMem (V.sl 0x268)).toNat)⟩]
      bN bX 4) (⟨(M.getMem (V.sl 0x270)).toNat, alignSize (16 * (M.getMem (V.sl 0x268)).toNat)⟩ : Hole) ad_sz4
    refine hk _ _ ⟨spent, c', t', bK, bP, bE, bL, bT, _, bN, bX, _, hrun, ⟨rfl, hB2.2⟩, hsp, hperm2, hTr2, hCl2,
      hBf.keep hsl2 rfl rfl, rfl, rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨?_, ?_, ?_⟩⟩
    · rw [Tactic.rf_get_x8, hsl2 _ (by decide)]; exact h8
    · rw [Tactic.rf_get_x19, hsl2 _ (by decide)]; exact h19
    · rw [Tactic.rf_get_x20, hsl2 _ (by decide)]; exact h20

set_option rv_sym.heap true in
/-- **Labels 1693 to 1703**: `t` freed. -/
theorem ad4 (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → OkSt V 4 r M →
    (∀ r' M', OkSt V 3 r' M' → At V 3408 r' M') → At V 3386 r M := by
  intro V L need r M hO hC hk
  ad_setup
  obtain ⟨h8, h19, h20⟩ := h5 (by decide)
  have hFree := Drop.VecVecForm.free_contract hO.hae hD g (bs ++ V.live)
    ⟨(r .x25).toNat, alignSize (16 * (M.getMem (V.sl 0x158)).toNat)⟩
  have hR := And.intro hB.1 (And.intro h9 h18)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3408] with [hL, hnD] using [hFree]
  · rcases buf16 hBf.2.2.2.1 with ⟨-, rfl⟩ | ⟨h0, -⟩
    · refine hk _ _ ⟨spent, c', t', bK, bP, bE, bL, [], bZ, bN, bX, bs, hrun, ⟨rfl, hB.2⟩, hsp,
        by simpa only [okF, List.append_nil] using hperm, hTr, hCl, hBf.keep (fun _ _ => rfl) rfl rfl, rfl, rfl,
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩⟩
      · rw [Tactic.rf_get_x8]; exact h8
      · rw [Tactic.rf_get_x19]; exact h19
      · rw [Tactic.rf_get_x20]; exact h20
    · exact absurd hc h0
  · exact hB.2.2.2.1
  all_goals ad_blk hBf.2.2.2.1 (⟨(r .x25).toNat, alignSize (16 * (M.getMem (V.sl 0x158)).toNat)⟩ : Hole)
  · ad_pre ad_sz4
  · ad_free (okF bP bE bL [⟨(r .x25).toNat, alignSize (16 * (M.getMem (V.sl 0x158)).toNat)⟩] bZ bN bX 3)
      (⟨(r .x25).toNat, alignSize (16 * (M.getMem (V.sl 0x158)).toNat)⟩ : Hole) ad_sz4
    refine hk _ _ ⟨spent, c', t', bK, bP, bE, bL, _, bZ, bN, bX, _, hrun, ⟨rfl, hB2.2⟩, hsp, hperm2, hTr2, hCl2,
      hBf.keep hsl2 rfl rfl, rfl, rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨?_, ?_, ?_⟩⟩
    · rw [Tactic.rf_get_x8, hsl2 _ (by decide)]; exact h8
    · rw [Tactic.rf_get_x19, hsl2 _ (by decide)]; exact h19
    · rw [Tactic.rf_get_x20, hsl2 _ (by decide)]; exact h20

set_option rv_sym.heap true in
/-- **Labels 1704 to 1713**: `local` freed. -/
theorem ad3 (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → OkSt V 3 r M →
    (∀ r' M', OkSt V 2 r' M' → At V 3428 r' M') → At V 3408 r M := by
  intro V L need r M hO hC hk
  ad_setup
  obtain ⟨h8, h19, h20⟩ := h5 (by decide)
  have hFree := Drop.VecVecForm.free_contract hO.hae hD g (bs ++ V.live)
    ⟨(M.getMem (V.sl 0x180)).toNat, alignSize (16 * (M.getMem (V.sl 0x178)).toNat)⟩
  have hR := And.intro hB.1 (And.intro h9 (And.intro h18 h20))
  unfold At
  rv_introT hR
  rv_symTH hp stop [3428] with [hL, hnD] using [hFree]
  · rcases buf16 hBf.2.2.2.2.1 with ⟨-, rfl⟩ | ⟨h0, -⟩
    · refine hk _ _ ⟨spent, c', t', bK, bP, bE, [], bT, bZ, bN, bX, bs, hrun, ⟨rfl, hB.2⟩, hsp,
        by simpa only [okF, List.append_nil] using hperm, hTr, hCl, hBf.keep (fun _ _ => rfl) rfl rfl, rfl, rfl,
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨?_, ?_, rfl⟩⟩
      · rw [Tactic.rf_get_x8]; exact h8
      · rw [Tactic.rf_get_x19]; exact h19
    · exact absurd hc h0
  · exact hB.2.2.2.1
  all_goals ad_blk hBf.2.2.2.2.1
    (⟨(M.getMem (V.sl 0x180)).toNat, alignSize (16 * (M.getMem (V.sl 0x178)).toNat)⟩ : Hole)
  · ad_pre ad_sz4
  · ad_free (okF bP bE [⟨(M.getMem (V.sl 0x180)).toNat, alignSize (16 * (M.getMem (V.sl 0x178)).toNat)⟩] bT bZ
      bN bX 2) (⟨(M.getMem (V.sl 0x180)).toNat, alignSize (16 * (M.getMem (V.sl 0x178)).toNat)⟩ : Hole) ad_sz4
    refine hk _ _ ⟨spent, c', t', bK, bP, bE, _, bT, bZ, bN, bX, _, hrun, ⟨rfl, hB2.2⟩, hsp, hperm2, hTr2, hCl2,
      hBf.keep hsl2 rfl rfl, rfl, rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨?_, ?_, ?_⟩⟩
    · rw [Tactic.rf_get_x8, hsl2 _ (by decide)]; exact h8
    · rw [Tactic.rf_get_x19, hsl2 _ (by decide)]; exact h19
    · rw [Tactic.rf_get_x20, hsl2 _ (by decide)]

/-- `equalities`' size, `(n << 4) + (n << 3)`, is `24 n`. -/
theorem shl43 {n : Nat} (h : n < 2 ^ 59) : ((BitVec.ofNat 64 n <<< 4) + (BitVec.ofNat 64 n <<< 3)).toNat = 24 * n := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n * 2 ^ 4 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show n * 2 ^ 3 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

set_option rv_sym.heap true in
/-- **Labels 1714 to 1725**: `equalities` freed. -/
theorem ad2 (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → OkSt V 2 r M →
    (∀ r' M', OkSt V 1 r' M' → At V 3452 r' M') → At V 3428 r M := by
  intro V L need r M hO hC hk
  ad_setup
  obtain ⟨h8, h19, h20⟩ := h5 (by decide)
  obtain ⟨-, -, -, -, -, hva⟩ := hO.vl
  obtain ⟨-, -, -, -, -, -, -, h59, -⟩ := hva
  have h19' : r .x19 = BitVec.ofNat 64 V.c.point.length := h19.trans hBf.2.2.2.2.2.2.1
  have hFree := Drop.VecVecForm.free_contract hO.hae hD g (bs ++ V.live)
    ⟨(M.getMem (V.sl 0x210)).toNat, alignSize (24 * V.c.point.length)⟩
  have hR := And.intro hB.1 (And.intro h9 (And.intro h18 h19'))
  have hz : BitVec.ofNat 64 V.c.point.length = 0#64 ↔ V.c.point.length = 0 := by
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show V.c.point.length < 2 ^ 64 by omega)]
        at this
    · intro e; rw [e]
  unfold At
  rv_introT hR
  rv_symTH hp stop [3452] with [hL, hnD] using [hFree]
  · rcases hBf.2.2.2.2.2.1 with ⟨-, rfl⟩ | ⟨hpos, -⟩
    · refine hk _ _ ⟨spent, c', t', bK, bP, [], bL, bT, bZ, bN, bX, bs, hrun, ⟨rfl, hB.2⟩, hsp,
        by simpa only [okF, List.append_nil] using hperm, hTr, hCl, hBf.keep (fun _ _ => rfl) rfl rfl, rfl, rfl,
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩⟩
      · rw [Tactic.rf_get_x8]; exact h8
      · rw [Tactic.rf_get_x19]; exact h19'.symm.trans h19
      · rw [Tactic.rf_get_x20]; exact h20
    · have := hz.1 hc; omega
  · exact hB.2.2.2.1
  all_goals
    rcases hBf.2.2.2.2.2.1 with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbsz⟩
    · exact absurd (hz.2 (by omega)) hc
    obtain ⟨ba, bsz⟩ := blk
    simp only at hba hbsz
    subst hba hbsz
    have hmem : (⟨(M.getMem (V.sl 0x210)).toNat, alignSize (24 * V.c.point.length)⟩ : Hole) ∈ bs :=
      hperm.symm.subset (by simp [okF])
    have hk' := hat.1.2.2.1.block _ (List.mem_append_left _ hmem)
    have htp := hat.1.2.1
    rw [hO.hae] at htp; simp only [AllocEnv.image, Hole.stop] at hk' htp
  · ad_pre (rw [shl43 h59])
  · ad_free (okF bP [⟨(M.getMem (V.sl 0x210)).toNat, alignSize (24 * V.c.point.length)⟩] bL bT bZ bN bX 1)
      (⟨(M.getMem (V.sl 0x210)).toNat, alignSize (24 * V.c.point.length)⟩ : Hole) (rw [shl43 h59])
    refine hk _ _ ⟨spent, c', t', bK, bP, _, bL, bT, bZ, bN, bX, _, hrun, ⟨rfl, hB2.2⟩, hsp, hperm2, hTr2, hCl2,
      hBf.keep hsl2 rfl rfl, rfl, rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨?_, ?_, ?_⟩⟩
    · rw [Tactic.rf_get_x8, hsl2 _ (by decide)]; exact h8
    · rw [Tactic.rf_get_x19, hsl2 _ (by decide)]; exact h19'.symm.trans h19
    · rw [Tactic.rf_get_x20, hsl2 _ (by decide)]; exact h20

set_option rv_sym.heap true in
/-- **Labels 1726 to 1736**: the product freed; to the epilogue with the `Ok` post. -/
theorem ad1 (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → OkSt V 1 r M →
    (∀ r' M', C1572 V r' M' → At V 3144 r' M') → At V 3452 r M := by
  intro V L need r M hO hC hk
  ad_setup
  obtain ⟨h8, h19, h20⟩ := h5 (by decide)
  have hFree := Drop.VecVecForm.free_contract hO.hae hD g (bs ++ V.live)
    ⟨(r .x22).toNat, alignSize (16 * (M.getMem (V.sl 0x50)).toNat)⟩
  have hR := And.intro hB.1 (And.intro h9 (And.intro h18 h8))
  unfold At
  rv_introT hR
  rv_symTH hp stop [3144] with [hL, hnD] using [hFree]
  · rcases buf16 hBf.2.2.2.2.2.2.2 with ⟨-, rfl⟩ | ⟨h0, -⟩
    · refine hk _ _ (c1572_of_ok hO ⟨spent, c', t', bK, [], bE, bL, bT, bZ, bN, bX, bs, hrun, ⟨rfl, hB.2⟩, hsp,
        by simpa only [okF, List.append_nil] using hperm, hTr, hCl, hBf.keep (fun _ _ => rfl) rfl rfl, rfl, rfl,
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨rfl, ?_, ?_⟩⟩)
      · rw [Tactic.rf_get_x19]; exact h19
      · rw [Tactic.rf_get_x20]; exact h20
    · exact absurd hc h0
  · exact hB.2.2.2.1
  all_goals ad_blk hBf.2.2.2.2.2.2.2
    (⟨(r .x22).toNat, alignSize (16 * (M.getMem (V.sl 0x50)).toNat)⟩ : Hole)
  · ad_pre ad_sz4
  · ad_free (okF [⟨(r .x22).toNat, alignSize (16 * (M.getMem (V.sl 0x50)).toNat)⟩] bE bL bT bZ bN bX 0)
      (⟨(r .x22).toNat, alignSize (16 * (M.getMem (V.sl 0x50)).toNat)⟩ : Hole) ad_sz4
    refine hk _ _ (c1572_of_ok hO ⟨spent, c', t', bK, _, bE, bL, bT, bZ, bN, bX, _, hrun, ⟨rfl, hB2.2⟩, hsp,
      hperm2, hTr2, hCl2, hBf.keep hsl2 rfl rfl, rfl, rfl, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩⟩)
    · rw [Tactic.rf_get_x8, hsl2 _ (by decide)]
    · rw [Tactic.rf_get_x19, hsl2 _ (by decide)]; exact h19
    · rw [Tactic.rf_get_x20, hsl2 _ (by decide)]; exact h20

/-- **V-AD** (labels 1658 to 1736): the `Ok` path's seven frees, then the epilogue with the `Ok` post. -/
theorem gAD_of (hTK : TrKeepT) : GAD := fun V L need r M hO hC hk =>
  ad7 hTK V L need r M hO (ok_init hO hC) fun _ _ h6 => ad6 hTK V L need _ _ hO h6 fun _ _ h5 =>
    ad5 hTK V L need _ _ hO h5 fun _ _ h4 => ad4 hTK V L need _ _ hO h4 fun _ _ h3 =>
      ad3 hTK V L need _ _ hO h3 fun _ _ h2 => ad2 hTK V L need _ _ hO h2 fun _ _ h1 =>
        ad1 hTK V L need _ _ hO h1 hk

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gAD_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gAD_of
