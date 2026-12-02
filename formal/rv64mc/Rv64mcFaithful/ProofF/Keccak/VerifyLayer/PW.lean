/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PW

  **V-W1 and V-W2 of `verify_layer`** (`GW1`, labels 684 to 763; `GW2`, 764 to 856). V-W1: `mu`'s buffer by the
  inlined allocation (`allocate_first_fit` into `sp + 0x458`, `halt` on `Err`, `used` raised: A0's `AffSpecT.site`,
  `AffNew`, `AffErr`), `s` and the allocator spilled, the powers copied into the frame (`copies764`) and the first
  instance weight (the powers at `RMFE_EMBED[0]`'s bits) in `(x11, x10)`. V-W2: that weight stored into `mu`'s block,
  the remaining powers copied (`copies857`), the masks built (`Consts`), to the embedding loop at `i = 1`. The
  transcript is kept by T's announced `TranscriptAtH.keep` (`TrKeepT`).

  ## Main definitions

  * `W1W`, `W2W`, `W2N` (the stores' write sets)

  ## Main results

  * `add_ne_add`, `vlPR_ge`, `pw_rd`, `tr_stepT`, `c764_mk`, `w0_eq`
  * `heap_eq_of_mem`, `tr_own`, `c857_mk`
  * `w1`, `gW1_of`, `w2`, `gW2_of`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PU
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.ModelC
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.BytecodeNew.Cut

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto

/-- Two frame addresses `sp + a`, `sp + b` differ where the offsets do. -/
theorem add_ne_add {x a b : Word} (h : a ≠ b) : x + a ≠ x + b := fun e => h ((BitVec.add_right_inj x).1 e)

/-- **The peak covers the allocations up to `mu`'s**: `product`, `segments` and `mu`'s 256 bytes. -/
theorem vlPR_ge {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need) :
    nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256 ≤ vlPR V.regs V.m := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hkc, -⟩, hva⟩ := hO.vl
  obtain ⟨h12, -, -, -, -, -, hle, hlt, -⟩ := hva
  obtain ⟨bm, bp, bw, -, -, hpv, -, -⟩ := hkc
  obtain ⟨_, _, _, _, -, -, hl, -⟩ := hpv
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at hl
  unfold vlPR vlP
  rw [h12, hl, BitVec.toNat_ofNat, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  simp only [Ent.pb, nsD, nsP, ekD, ekP, eqKernelP]
  omega

/-- **A power read from the frame**, `powers[b]`'s two limbs. -/
theorem pw_rd {V : Ent} {X : MachineState} {s : E}
    (hEL : EListAt X (V.sl 0x2b0) ((Model.instancePowersRust s).map Model.limbs)) {b : Nat} (hb : b < 24) :
    X.getMem (V.sl (0x2b0 + 16 * b)) = (Model.limbs ((Model.instancePowersRust s).getD b 0)).1 ∧
      X.getMem (V.sl (0x2b0 + 16 * b + 8)) = (Model.limbs ((Model.instancePowersRust s).getD b 0)).2 := by
  have hl : (Model.instancePowersRust s).length = 24 := powersAcc_length s 24
  obtain ⟨h0, h1⟩ := hEL.2 b (by simp [hl, hb])
  simp only [Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map, BitVec.add_zero] at h0 h1
  rw [List.getD_eq_getElem _ _ (by omega)]
  have e0 : V.sl 0x2b0 + BitVec.ofNat 64 (16 * b) = V.sl (0x2b0 + 16 * b) := by
    simp only [Ent.sl]; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have e8 : V.sl 0x2b0 + BitVec.ofNat 64 (16 * b) + BitVec.ofNat 64 8 = V.sl (0x2b0 + 16 * b + 8) := by
    simp only [Ent.sl]; rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat,
      Nat.add_assoc]
  rw [e0] at h0
  rw [e8] at h1
  exact ⟨h0, h1⟩


/-- **The transcript at a cut is kept by a step** whose stack part reaches `top` (`tr_step`'s, for a step that also
stores into the frame). -/
theorem tr_stepT (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {bs : List Hole} {tk : Model.TState} {M M' : MachineState} {lv : List Hole}
    (hT : Tr V bs tk M) (hF : FrameW (StepW V.env lv V.top) M M') (hlv : ∀ c ∈ V.live, c ∈ lv) :
    Tr V bs tk M' := by
  obtain ⟨-, -, ⟨hbl, ⟨-, -, hrq, -⟩, -, hoff, -⟩, ⟨htr1, htr2⟩, -, -⟩ := hO.vl
  rw [hO.sp0] at htr1 hrq
  have hfr := hO.frame
  have hs := V.env.stat_le_stack
  rw [hO.hae] at hs; simp only [AllocEnv.image] at hs
  obtain ⟨hT1, hq⟩ := hT
  simp only [Ent.tr] at hq ⊢
  rw [← hq] at hrq hoff
  unfold BytecodeNew.ReadOk at hrq
  unfold OffFree at hoff
  rw [hO.hae] at hoff; simp only [AllocEnv.image] at hoff
  simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Transcript.byteSize] at hrq htr2 hoff
  have hpq : proofAddr M' (V.regs .x11) = proofAddr M (V.regs .x11) := by
    unfold proofAddr
    refine hF _ fun hx => ?_
    rcases stepW_img hO hx with h | h | h
    all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h; simp only [GenF.Layouts.Transcript.proof] at h; omega)
  refine ⟨hTK _ _ _ _ _ _ _ hT1 hF (fun x h1 h2 hx => ?_) (fun x h1 h2 hx => ?_) (fun b hb x h1 h2 hx => ?_),
    hpq.trans hq⟩
  · simp only [GenF.Layouts.Transcript.byteSize, Ent.tr] at h1 h2
    rcases stepW_img hO hx with h | h | h <;> omega
  · simp only [GenF.Layouts.Proof.byteSize, Ent.tr] at h1 h2
    rcases hrq with h0 | ⟨-, h3 | h3⟩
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
  · have hc := hbl b hb
    have hcb := hO.blk hc
    simp only [Hole.stop] at hcb
    rcases stepW_img hO hx with h | h | ⟨-, -, h⟩
    · omega
    · omega
    · exact h b (hlv b hc) ⟨by omega, by simp only [Hole.stop]; omega⟩

/-- The stores of labels 696 to 763: frame words from `sp + 8` below `sp + 0x238`, and `used`. -/
def W1W (V : Ent) (a : Word) : Prop :=
  (V.sp.toNat + 8 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x238) ∨ a.toNat = 0xa0002008

/-- **Label 764 from the allocation's facts**: the frame and the heap after `allocate_first_fit` (at `m1`, after
the slot store at `M1`) and the stores (`W1W`), `mu`'s block `q` allocated (`AllocNew`), and the words the stores
leave in the frame. -/
theorem c764_mk (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 t2 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole}
    {s : E} {r r' : Reg → Word} {M m1 M' : MachineState} {g g' : LHeap} {q : Nat} {mptr v16 : Word}
    (hB : Base V bP (nsD 47 + ekD (V.c.point.length - V.pb)) r M) (hTr : Tr V bP t2 M)
    (hPr : Prod V product t1 pcap pptr bP M) (hPC : PC V product t1) (hSm : Samp t1 s t2)
    (hEL : EListAt M (V.sl 0x2b0) ((Model.instancePowersRust s).map Model.limbs))
    (hf1 : ∀ a, ¬ (StepW V.env (bP ++ V.live) V.sp a ∨ a = V.sp + 1112#64 ∨ a = V.sp + 1112#64 + 8 ∨
      a = V.sp + 1112#64 + 16) → m1.getMem a = (M.setMem (V.sp + 16#64) v16).getMem a)
    (hFC : FrameW (W1W V) m1 M')
    (hN : AllocNew V.env g (bP ++ V.live) (V.τ + (nsD 47 + ekD (V.c.point.length - V.pb))) 256 8 q g' M')
    (hS : V.env.Static M') (hc : M'.code = M.code) (hmp : mptr.toNat = q)
    (s28 : M'.getMem (V.sl 0x28) = (Model.limbs s).2) (s30 : M'.getMem (V.sl 0x30) = (Model.limbs s).1)
    (s8 : M'.getMem (V.sl 0x8) = 0xa0002008#64) (s10 : M'.getMem (V.sl 0x10) = 0xa0002010#64)
    (s40 : M'.getMem (V.sl 0x40) = V.tr) (s48 : M'.getMem (V.sl 0x48) = V.res)
    (s60 : M'.getMem (V.sl 0x60) = V.ca) (s50 : M'.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap)
    (s58 : M'.getMem (V.sl 0x58) = pptr) (s238 : M.getMem (V.sl 0x238) = 47#64)
    (hcp : Copies V s copies764 M') (h2 : r' .x2 = V.sp) (h20 : r' .x20 = mptr)
    (hw0 : LimbsIn (r' .x11) (r' .x10) ((Model.instanceWeightsRust s).getD 0 0)) : C764 V r' M' := by
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hsl := hO.pre.2.stackLimit_ge
  have hss := V.env.stat_le_stack
  rw [hO.hae] at hss; simp only [AllocEnv.image] at hss
  obtain ⟨⟨g0, hat, hhi⟩, hnd, hbs, hlv⟩ := id hB.2.2.2.2.2
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, -, -⟩ := imgFacts hO.hae
  have t16 : (V.sp + 16#64).toNat = V.top.toNat - 0x4e0 + 16 := sl_toNat hO (by decide)
  have tq : (V.sp + 1112#64).toNat = V.top.toNat - 0x4e0 + 1112 := sl_toNat hO (by decide)
  have t28 : (V.sp + 1112#64 + 8).toNat = V.top.toNat - 0x4e0 + 1120 := by
    rw [BitVec.toNat_add, tq]; simp; omega
  have t36 : (V.sp + 1112#64 + 16).toNat = V.top.toNat - 0x4e0 + 1128 := by
    rw [BitVec.toNat_add, tq]; simp; omega
  -- what the call and the stores change: the stack below `top`, the static, the free heap
  have hFW : FrameW (StepW V.env (bP ++ V.live) V.top) M M' := by
    intro a ha
    have n1 : ¬ W1W V a := by
      rintro (⟨h1, h2⟩ | h)
      · exact ha (StepW.stack (by omega) (by omega))
      · exact ha (StepW.static (by omega) (by omega))
    have n2 : ¬ (StepW V.env (bP ++ V.live) V.sp a ∨ a = V.sp + 1112#64 ∨ a = V.sp + 1112#64 + 8 ∨
        a = V.sp + 1112#64 + 16) := by
      rintro (h | h | h | h)
      · rcases h with h | h | h | ⟨h1, h2, hp⟩
        · exact ha (StepW.stack h.1 (by omega))
        · exact h.elim
        · exact ha (StepW.static h.1 h.2)
        · exact ha (Or.inr (Or.inr (Or.inr ⟨h1, h2, hp⟩)))
      · subst h; exact ha (StepW.stack (by omega) (by omega))
      · subst h; exact ha (StepW.stack (by omega) (by omega))
      · subst h; exact ha (StepW.stack (by omega) (by omega))
    have n3 : a ≠ V.sp + 16#64 := by rintro rfl; exact ha (StepW.stack (by omega) (by omega))
    rw [hFC a n1, hf1 a n2, MachineState.getMem_setMem_ne n3]
  have hsk : ∀ off, off < 0x4e0 → 0x238 ≤ off → (off < 0x458 ∨ 0x470 ≤ off) →
      M'.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho h1 h2 => by
    have t : (V.sl off).toNat = _ := sl_toNat hO ho
    have n1 : ¬ W1W V (V.sl off) := by rintro (⟨-, h⟩ | h) <;> omega
    have n2 : ¬ (StepW V.env (bP ++ V.live) V.sp (V.sl off) ∨ V.sl off = V.sp + 1112#64 ∨
        V.sl off = V.sp + 1112#64 + 8 ∨ V.sl off = V.sp + 1112#64 + 16) := by
      rintro (h | h | h | h)
      · rcases stepW_img hO h with h | h | h <;> omega
      all_goals have := congrArg BitVec.toNat h; omega
    rw [hFC _ n1, hf1 _ n2, MachineState.getMem_setMem_ne
      (show V.sl off ≠ V.sp + 16#64 from sl_ne hO (b := 16) ho (by decide) (by omega))]
  have hsv : Saved V M' := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (by omega) (by omega)]
    exact hB.2.1 k hk
  have hlvE : ∀ c ∈ V.live, c ∈ bP ++ V.live := fun c hc => List.mem_append_right _ hc
  have hmb : (⟨q, alignSize 256⟩ : Hole).stop ≤
      V.τ + (nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256) := by
    have := hN.mem.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
    have := hN.top
    omega
  have hH : Heap V (bP ++ [⟨q, alignSize 256⟩]) (nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256) M' := by
    refine ⟨⟨g', BytecodeNew.AllocAt.perm hN.mem (by rw [List.append_assoc]; exact List.perm_middle.symm),
      by have := hN.top; omega⟩,
      List.nodup_append.2 ⟨hnd, List.nodup_singleton _, fun a ha b hb e => ?_⟩, fun b hb => ?_,
      fun b hb a ha => ?_⟩
    · simp only [List.mem_singleton] at hb
      subst hb e
      exact hN.fresh (List.mem_append_left _ ha)
    · rcases List.mem_append.1 hb with hb | hb
      · exact ⟨(hbs b hb).1, by have := (hbs b hb).2; omega⟩
      · simp only [List.mem_singleton] at hb
        subst hb
        exact ⟨fun h => hN.fresh (List.mem_append_right _ h), hmb⟩
    · refine (hFW a fun hw => ?_).trans (hlv b hb a ha)
      have hcb := hO.blk hb
      have ha' := ha
      simp only [Hole.Mem, Hole.stop] at ha' hcb
      rcases stepW_img hO hw with h | h | ⟨-, -, h⟩
      · omega
      · omega
      · exact h b (hlvE b hb) ha
  have hB' : Base V (bP ++ [⟨q, alignSize 256⟩]) (nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256) r' M' :=
    ⟨h2, hsv, fun a ha => (hFW a fun h => ha (StepW.heapW h (fun c hc _ => hlvE c hc) (by rw [hO.sp0]))).trans
      (hB.2.2.1 a ha), hS, hc.trans hB.2.2.2.2.1, hH⟩
  have hpw : ∀ k, k < 2 * ((Model.instancePowersRust s).map Model.limbs).length →
      M'.getMem (V.sl 0x2b0 + BitVec.ofNat 64 (8 * k)) = M.getMem (V.sl 0x2b0 + BitVec.ofNat 64 (8 * k)) :=
    fun k hk => by
      simp only [List.length_map, show (Model.instancePowersRust s).length = 24 from powersAcc_length s 24] at hk
      have e : V.sl 0x2b0 + BitVec.ofNat 64 (8 * k) = V.sl (0x2b0 + 8 * k) := by
        simp only [Ent.sl]; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      rw [e]
      exact hsk _ (by omega) (by omega) (by omega)
  refine ⟨product, t1, pcap, pptr, bP, s, t2, mptr, [⟨q, alignSize 256⟩], hB', tr_stepT hTK hO hTr hFW hlvE,
    ⟨hPr.1, hPr.2.1, ebuf_step hO hB.2.2.2.2.2 hFW hPr.2.2 fun c hc => ⟨by simp [hc], by simp [hc]⟩⟩, hPC, hSm,
    ⟨s30, s28, .inr ⟨by decide, _, rfl, hmp.symm, rfl⟩, by rw [hmp]; exact hN.al8,
      by rw [hmp]; have := hN.hi; rw [hO.hae] at this; simp only [AllocEnv.image] at this; omega, s8, s10⟩,
    h20, elist_keep hEL hpw, hcp, hw0, s40, s48, s60, s50, s58, ?_⟩
  rw [hsk _ (by decide) (by decide) (by decide)]; exact s238


/-- **The first instance weight's limbs**: the powers at `RMFE_EMBED[0]`'s bits `0, 1, 3, 8, 10, 14, 15, 22`. -/
theorem w0_eq (s : E) : Model.limbs ((Model.instanceWeightsRust s).getD 0 0) =
    ((Model.limbs ((Model.instancePowersRust s).getD 0 0)).1 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 1 0)).1 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 3 0)).1 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 8 0)).1 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 10 0)).1 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 14 0)).1 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 15 0)).1 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 22 0)).1,
    (Model.limbs ((Model.instancePowersRust s).getD 0 0)).2 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 1 0)).2 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 3 0)).2 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 8 0)).2 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 10 0)).2 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 14 0)).2 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 15 0)).2 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 22 0)).2)
    := by
  rw [weight_limbs s (by decide)]
  have e : (List.range 24).filter (fun b => Model.bit32 (Model.rmfeEmbedRust.getD 0 0) b) =
      [0, 1, 3, 8, 10, 14, 15, 22] := by decide
  rw [e]
  simp only [List.map_cons, List.map_nil, Model.eSum, List.foldl_cons, List.foldl_nil, Model.eAdd, Model.eZero,
    BitVec.zero_xor]

set_option hygiene false in
/-- A frame word read through the stores of labels 696 to 763. -/
macro "w1_rd" : tactic => `(tactic| (
  simp only [Ent.sl]
  simp (disch := first | (refine add_ne_add ?_; decide) | (refine hAn _ ?_; decide)) only
    [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]))

set_option maxHeartbeats 1200000 in
-- one executor run: 80 instructions and `allocate_first_fit` on two paths, then 31 frame words read through
-- the stores
set_option rv_sym.heap true in
/-- **Labels 684 to 763**: `mu`'s buffer allocated, the powers copied, the first weight. -/
theorem w1 (hTK : TrKeepT) (V : Ent) (L : GenF.Verifier.Keccak.VerifyLayer.Link) (need : Nat) (r : Reg → Word)
    (M : MachineState) (hO : Ok V L need) (hC : C684 V r M)
    (hk : ∀ r' M', C764 V r' M' → At V 1528 r' M') : At V 1368 r M := by
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, hB, hTr, hPr, hPC, hSm, hs, hEL, s40, s48, s60, s50, s58, s238⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  have hAff := hO.callees.2.2.2.2.2.2.1
  have hH := hO.callees.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal : V.sp.toNat % 16 = 0 := by omega
  have hstop := hO.hstop
  have hS0 := hB.2.2.2.1
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hB.2.2.2.2.2
  have hA1 : L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo = 0xa0002008#64 := hL.d_ALLOCATOR_1.trans hO.hDA1
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  have eA : (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo).toNat = V.env.alloc.heap := by rw [hA1, i1]; rfl
  have hAS : AllocAtS V.env M g (bP ++ V.live) := ⟨hat⟩
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts V.env hW
  have ha := hAff.site hO.hae (lv := bP ++ V.live) hhi eA
  have hR := hB.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [1528] with [hL] using [ha, hH]
  · have tq : (V.sp + 1112#64).toNat = V.top.toNat - 0x4e0 + 1112 := sl_toNat hO (by decide)
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := V.sp + 1120#64)
      (by rw [show (V.sp + 1120#64).toNat = _ from sl_toNat hO (by decide), tq]) hc
    have hq := hN.ptr (V.sp + 1112#64) rfl
    have hD := hN.done (V.sp + 1128#64) (by rw [show (V.sp + 1128#64).toNat = _ from sl_toNat hO (by decide), tq])
    have hAn : ∀ c, c < 0x4e0 → V.sp + BitVec.ofNat 64 c ≠ L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo :=
        fun c hc e => by
      have t : (V.sp + BitVec.ofNat 64 c).toNat = _ := sl_toNat hO hc
      rw [e, eA] at t
      omega
    have hst : ∀ c, c < 0x4e0 → (V.sp + BitVec.ofNat 64 c).toNat < V.env.alloc.heap ∨
        V.env.alloc.heap + V.env.alloc.statSize ≤ (V.sp + BitVec.ofNat 64 c).toNat := fun c hc => by
      have t : (V.sp + BitVec.ofNat 64 c).toNat = _ := sl_toNat hO hc
      omega
    have hbt : ∀ c, c < 0x4e0 → (V.sp + BitVec.ofNat 64 c).toNat < V.env.alloc.bottom ∨
        V.env.alloc.top ≤ (V.sp + BitVec.ofNat 64 c).toNat := fun c hc => by
      have t : (V.sp + BitVec.ofNat 64 c).toNat = _ := sl_toNat hO hc
      omega
    have hD3 := ((hD.under (w := r .x26) (hst 40 (by decide)) (hbt 40 (by decide))).under (w := r .x25)
      (hst 48 (by decide)) (hbt 48 (by decide))).under (w := L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo)
      (hst 8 (by decide)) (hbt 8 (by decide))
    have t28 : (V.sp + 1112#64 + 8).toNat = V.top.toNat - 0x4e0 + 1120 := by
      rw [BitVec.toNat_add, tq]; simp; omega
    have t36 : (V.sp + 1112#64 + 16).toNat = V.top.toNat - 0x4e0 + 1128 := by
      rw [BitVec.toNat_add, tq]; simp; omega
    have hn1 : ∀ off, off < 0x458 → ¬ (StepW V.env (bP ++ V.live) V.sp (V.sp + BitVec.ofNat 64 off) ∨
        V.sp + BitVec.ofNat 64 off = V.sp + 1112#64 ∨ V.sp + BitVec.ofNat 64 off = V.sp + 1112#64 + 8 ∨
        V.sp + BitVec.ofNat 64 off = V.sp + 1112#64 + 16) := fun off ho => by
      have t : (V.sp + BitVec.ofNat 64 off).toNat = _ := sl_toNat hO (by omega)
      rintro (h | h | h | h)
      · rcases stepW_img hO h with h | h | h <;> omega
      · rw [h, tq] at t; omega
      · rw [h, t28] at t; omega
      · rw [h, t36] at t; omega
    have hm1 : ∀ off, off < 0x458 → off ≠ 0x10 →
        m1.getMem (V.sp + BitVec.ofNat 64 off) = M.getMem (V.sp + BitVec.ofNat 64 off) := fun off ho h10 => by
      have hne : BitVec.ofNat 64 off ≠ 16#64 := fun e => by
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        omega
      rw [hret1_14 _ (hn1 off ho), MachineState.getMem_setMem_ne (add_ne_add hne)]
    have hm10 : m1.getMem (V.sp + 16#64) = 0xa0002010#64 := by
      rw [hret1_14 _ (hn1 16 (by decide)), MachineState.getMem_setMem_eq, hA1]
      rfl
    have hPv : ∀ b, b < 24 → (Model.limbs ((Model.instancePowersRust s).getD b 0)).1 =
        M.getMem (V.sp + BitVec.ofNat 64 (0x2b0 + 16 * b)) := fun b hb => (pw_rd hEL hb).1.symm
    have hPv' : ∀ b, b < 24 → (Model.limbs ((Model.instancePowersRust s).getD b 0)).2 =
        M.getMem (V.sp + BitVec.ofNat 64 (0x2b0 + 16 * b + 8)) := fun b hb => (pw_rd hEL hb).2.symm
    refine hk _ _ (c764_mk hTK hO hB hTr hPr hPC hSm hEL hret1_14 ?_
      (hD3.keep (W := fun a => V.sp.toNat + 8 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x238) ?_ ?_) ?_ ?_ hq
      ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ s238 ?_ rfl rfl ?_)
    · rv_frameTH
    · rv_frameTH
    · intro a ha
      exact keepA_out hD3.mem.1 ⟨by omega, by omega⟩
    · have hwf := hW.winFacts
      unfold WinFacts at hwf
      refine EnvH.static_frameW hret1_15 (W := W1W V) ?_ fun a ha => ?_
      · rv_frameTH
      · rcases ha with ⟨h1, h2⟩ | h <;> omega
    · simp only [MachineState.code_setMem]; rw [hret1_17]; simp only [MachineState.code_setMem]
    · w1_rd; exact hs.2
    · w1_rd; exact hs.1
    · w1_rd; exact hA1
    · w1_rd; exact hm10
    · w1_rd; rw [hm1 _ (by decide) (by decide)]; exact s40
    · w1_rd; rw [hm1 _ (by decide) (by decide)]; exact s48
    · w1_rd; rw [hm1 _ (by decide) (by decide)]; exact s60
    · w1_rd; rw [hm1 _ (by decide) (by decide)]; exact s50
    · w1_rd; rw [hm1 _ (by decide) (by decide)]; exact s58
    · intro x hx
      simp only [copies764, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp only [ite_true, Bool.false_eq_true, ite_false]
        w1_rd
        rw [hm1 _ (by decide) (by decide)]
        simp (disch := decide) only [hPv, hPv', Nat.reduceMul, Nat.reduceAdd]
    · unfold LimbsIn
      rw [w0_eq]
      simp (disch := decide) only [Tactic.rf, hm1, hPv, hPv', Nat.reduceMul, Nat.reduceAdd]
      generalize M.getMem (V.sp + 688#64) = a688
      generalize M.getMem (V.sp + 696#64) = a696
      generalize M.getMem (V.sp + 704#64) = a704
      generalize M.getMem (V.sp + 712#64) = a712
      generalize M.getMem (V.sp + 736#64) = a736
      generalize M.getMem (V.sp + 744#64) = a744
      generalize M.getMem (V.sp + 816#64) = a816
      generalize M.getMem (V.sp + 824#64) = a824
      generalize M.getMem (V.sp + 848#64) = a848
      generalize M.getMem (V.sp + 856#64) = a856
      generalize M.getMem (V.sp + 912#64) = a912
      generalize M.getMem (V.sp + 920#64) = a920
      generalize M.getMem (V.sp + 928#64) = a928
      generalize M.getMem (V.sp + 936#64) = a936
      generalize M.getMem (V.sp + 1040#64) = a1040
      generalize M.getMem (V.sp + 1048#64) = a1048
      constructor <;> ac_rfl
  · left
    have hn := AffErr.of_eq hret1_16 (w := V.sp + 1120#64)
      (by rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega) hc
    have := galloc_none_not_room hat.1 hhi ⟨1, rfl⟩ hn
    have hge := vlPR_ge hO
    unfold Room at this ⊢
    simp only [show (256#64 : Word).toNat = 256 from rfl] at this
    omega

/-- **V-W1** (`GW1`, labels 684 to 763), from T's announced `TranscriptAtH.keep`. -/
theorem gW1_of (hTK : TrKeepT) : GW1 := fun V L need r M hO hC hk => w1 hTK V L need r M hO hC hk

/-- **Two blocks in use at a cut sharing a word are equal** (`Canon`'s disjointness). -/
theorem heap_eq_of_mem {V : Ent} {bs : List Hole} {spent : Nat} {M : MachineState} (hH : Heap V bs spent M)
    {c d : Hole} (hc : c ∈ bs ++ V.live) (hd : d ∈ bs ++ V.live) {x : Nat} (hcx : c.Mem x) (hdx : d.Mem x) :
    c = d := by
  obtain ⟨⟨g, hat, -⟩, -⟩ := hH
  exact hat.1.2.2.1.eq_of_mem (List.mem_append_right _ hc) (List.mem_append_right _ hd) hcx hdx

/-- The stores of labels 764 to 856: the stack below `top` and the block `b` (`mu`'s). -/
def W2W (V : Ent) (b : Hole) (a : Word) : Prop :=
  (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) ∨ b.Mem a.toNat

/-- **The transcript at a cut is kept** by stores into the stack below `top` and into a block `b` the call owns. -/
theorem tr_own (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {bs bs' : List Hole} {spent : Nat} {tk : Model.TState} {M M' : MachineState} {b : Hole}
    (hT : Tr V bs tk M) (hH : Heap V bs' spent M) (hb : b ∈ bs') (hF : FrameW (W2W V b) M M') : Tr V bs tk M' := by
  obtain ⟨-, -, ⟨hbl, ⟨-, -, hrq, -⟩, -, hoff, -⟩, ⟨htr1, htr2⟩, -, -⟩ := hO.vl
  rw [hO.sp0] at htr1 hrq
  have hfr := hO.frame
  have hob := own_block hO hH hb
  have hbl' := (hH.2.2.1 b hb).1
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  obtain ⟨hT1, hq⟩ := hT
  simp only [Ent.tr] at hq ⊢
  rw [← hq] at hrq hoff
  unfold BytecodeNew.ReadOk at hrq
  unfold OffFree at hoff
  simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Transcript.byteSize] at hrq htr2 hoff
  have hpq : proofAddr M' (V.regs .x11) = proofAddr M (V.regs .x11) := by
    unfold proofAddr
    refine hF _ fun hx => ?_
    simp only [W2W, Hole.Mem, Hole.stop] at hx
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hx
    simp only [GenF.Layouts.Transcript.proof] at hx
    omega
  refine ⟨hTK _ _ _ _ _ _ _ hT1 hF (fun x h1 h2 hx => ?_) (fun x h1 h2 hx => ?_) (fun c hc x h1 h2 hx => ?_),
    hpq.trans hq⟩
  · simp only [GenF.Layouts.Transcript.byteSize, Ent.tr] at h1 h2
    simp only [W2W, Hole.Mem, Hole.stop] at hx
    omega
  · simp only [GenF.Layouts.Proof.byteSize, Ent.tr] at h1 h2
    rcases hrq with h0 | ⟨-, h3 | h3⟩
    · simp at h0
    · rcases hx with hx | hx
      · omega
      · rcases hoff with h0 | ⟨ho1, ho2⟩ | ⟨c, hc, hc1, hc2⟩
        · simp at h0
        · simp only [Hole.Mem, Hole.stop] at hx; omega
        · have hcb := hO.blk hc
          simp only [Hole.stop, Hole.Mem] at hcb hx
          by_cases hxc : c.Mem x.toNat
          · exact hbl' (heap_eq_of_mem hH (List.mem_append_left _ hb) (List.mem_append_right _ hc)
              (by simp only [Hole.Mem, Hole.stop]; omega) hxc ▸ hc)
          · simp only [Hole.Mem, Hole.stop] at hxc; omega
    · simp only [W2W, Hole.Mem, Hole.stop] at hx; omega
  · have hcl := hbl c hc
    have hcb := hO.blk hcl
    simp only [Hole.stop] at hcb
    rcases hx with hx | hx
    · omega
    · by_cases hxc : c.Mem x.toNat
      · exact hbl' (heap_eq_of_mem hH (List.mem_append_left _ hb) (List.mem_append_right _ hcl) hx hxc ▸ hcl)
      · simp only [Hole.Mem, Hole.stop] at hxc hx; omega

set_option linter.unusedSimpArgs false in
-- one `simp` for both words of an element, whose offsets differ
/-- **Label 857 at `i = 1`** from label 764's facts and the stores of labels 764 to 856 (`W2W`). -/
theorem c857_mk (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 t2 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole}
    {s : E} {mptr : Word} {b : Hole} {r r' : Reg → Word} {M M' : MachineState}
    (hB : Base V (bP ++ [b]) (nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256) r M)
    (hTr : Tr V (bP ++ [b]) t2 M) (hPr : Prod V product t1 pcap pptr bP M) (hPC : PC V product t1)
    (hSm : Samp t1 s t2) (hba : b.addr = mptr.toNat) (hbs : b.size = alignSize 256) (hm8 : mptr.toNat % 8 = 0)
    (hmlt : mptr.toNat + 256 < 2 ^ 64) (hF : FrameW (W2W V b) M M') (hS : V.env.Static M') (hc : M'.code = M.code)
    (hsk : ∀ off, off < 0x4e0 → 0x238 ≤ off → M'.getMem (V.sl off) = M.getMem (V.sl off))
    (s30 : M'.getMem (V.sl 0x30) = (Model.limbs s).1) (s28 : M'.getMem (V.sl 0x28) = (Model.limbs s).2)
    (s8 : M'.getMem (V.sl 0x8) = 0xa0002008#64) (s10 : M'.getMem (V.sl 0x10) = 0xa0002010#64)
    (s38 : M'.getMem (V.sl 0x38) = mptr)
    (hEL : EListAt M' mptr (((Model.instanceWeightsRust s).take 1).map Model.limbs))
    (hcp : Copies V s copies857 M') (hcs : Consts V M')
    (s40 : M'.getMem (V.sl 0x40) = V.tr) (s48 : M'.getMem (V.sl 0x48) = V.res)
    (s60 : M'.getMem (V.sl 0x60) = V.ca) (s50 : M'.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap)
    (s58 : M'.getMem (V.sl 0x58) = pptr) (s238 : M.getMem (V.sl 0x238) = 47#64)
    (h2 : r' .x2 = V.sp) (h1 : r' .x1 = 1#64) (h20 : r' .x20 = mptr + 24#64) : C857 V 1 r' M' := by
  have hfr := hO.frame
  have hsl := hO.pre.2.stackLimit_ge
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  have hH := hB.2.2.2.2.2
  have hbm : b ∈ bP ++ [b] := by simp
  have hob := own_block hO hH hbm
  have hbl := (hH.2.2.1 b hbm).1
  have hss := V.env.stat_le_stack
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs', hlv⟩ := id hH
  -- a word of `b` is in no other block in use
  have hnot : ∀ c ∈ bP ++ [b] ++ V.live, c ≠ b → ∀ x : Nat, b.Mem x → ¬ c.Mem x :=
    fun c hc hne x ha hca => hne (heap_eq_of_mem hH hc (List.mem_append_left _ hbm) hca ha)
  have hlow : ∀ a : Word, ¬ W2W V b a → M'.getMem a = M.getMem a := hF
  have hsv : Saved V M' := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (by omega)]
    exact hB.2.1 k hk
  have hH' : Heap V (bP ++ [b]) (nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256) M' := by
    refine ⟨⟨g, allocAt_frame hat hF fun a ha => ?_, hhi⟩, hnd, hbs', fun c hc a ha => ?_⟩
    · rcases ha with ⟨h1, h2⟩ | ha
      · exact keepA_out hat.1 ⟨by omega, by omega⟩
      · exact keepA_live hat.1 (by simp only [Hole.Mem, Hole.stop] at ha; omega)
          (List.mem_append_left _ hbm) ha
    · refine (hlow a fun hw => ?_).trans (hlv c hc a ha)
      have hcb := hO.blk hc
      rcases hw with ⟨h1, h2⟩ | hw
      · simp only [Hole.Mem, Hole.stop] at ha hcb; omega
      · exact hnot c (List.mem_append_right _ hc) (fun e => hbl (e ▸ hc)) _ hw ha
  have hWr : ∀ a, W2W V b a → Wr V a := fun a hw => by
    rcases hw with ⟨h1, h2⟩ | hw
    · exact Or.inl ⟨h1, by rw [hO.sp0]; exact h2⟩
    · refine Or.inr (Or.inr (Or.inr ⟨by simp only [Hole.Mem, Hole.stop] at hw; omega,
        by simp only [Hole.Mem, Hole.stop] at hw; omega, ?_⟩))
      rintro ⟨c, hc, -, hca⟩
      exact hnot c (List.mem_append_right _ hc) (fun e => hbl (e ▸ hc)) _ hw hca
  have hB' : Base V (bP ++ [b]) (nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256) r' M' :=
    ⟨h2, hsv, fun a ha => (hlow a fun hw => ha (hWr a hw)).trans (hB.2.2.1 a ha), hS, hc.trans hB.2.2.2.2.1, hH'⟩
  have hE : EBuf M' pptr pcap product bP := by
    obtain ⟨hbuf, hle, hlt, hl', he⟩ := hPr.2.2
    refine ⟨hbuf, hle, hlt, hl', fun k hk => ?_⟩
    obtain ⟨e0, e1⟩ := he k hk
    rcases hbuf with ⟨h0c, -⟩ | ⟨-, c, hcq, hca, hcs⟩
    · simp only [List.length_map] at hk; simp only [GenF.Layouts.E.byteSize] at h0c; omega
    have hcm : c ∈ bP ++ [b] := by rw [hcq]; simp
    have hcb := own_block hO hH hcm
    have hcne : c ≠ b := fun e => by
      subst e; rw [hcq] at hnd; simp at hnd
    have hal := Drop.VecVecForm.le_alignSize (GenF.Layouts.E.byteSize * pcap)
    simp only [List.length_map] at hk
    simp only [GenF.Layouts.E.byteSize] at hal hcs hlt
    have hpl := pptr.isLt
    refine ⟨(hlow _ fun hw => ?_).trans e0, (hlow _ fun hw => ?_).trans e1⟩ <;>
    · simp only [W2W, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, BitVec.add_zero, BitVec.toNat_add,
        BitVec.toNat_ofNat] at hw
      rcases hw with ⟨h1, -⟩ | hw
      · omega
      · refine hnot c (List.mem_append_left _ hcm) hcne _ hw ?_
        simp only [Hole.Mem, Hole.stop, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, BitVec.add_zero,
          BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
  exact ⟨product, t1, pcap, pptr, bP, s, t2, mptr, [b], le_rfl, by decide, hB', tr_own hTK hO hTr hH hbm hF,
    ⟨hPr.1, hPr.2.1, hE⟩, hPC, hSm,
    ⟨⟨s30, s28, .inr ⟨by decide, b, rfl, hba, hbs⟩, hm8, hmlt, s8, s10⟩, s38⟩,
    h1, h20, hEL, hcp, hcs, s40, s48, s60, s50, s58, by rw [hsk _ (by decide) (by decide)]; exact s238⟩

/-- The stores of labels 764 to 856, narrowly: frame words from `sp + 8` below `sp + 0x238`, and the block `b`. -/
def W2N (V : Ent) (b : Hole) (a : Word) : Prop :=
  (V.sp.toNat + 8 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x238) ∨ b.Mem a.toNat

set_option hygiene false in
/-- The address disequalities of labels 764 to 856's stores. -/
macro "w2_disch" : tactic => `(tactic| first
  | (refine add_ne_add ?_; decide)
  | (refine hMa _ ?_; decide)
  | (refine (hMa _ ?_).symm; decide)
  | (refine hMb _ ?_; decide)
  | (refine (hMb _ ?_).symm; decide)
  | exact hMc
  | exact hMc.symm)

/-- A word read through the stores of labels 764 to 856. -/
macro "w2_rd" : tactic => `(tactic| (
  simp only [Ent.sl]
  simp (disch := w2_disch) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]))

set_option maxHeartbeats 1150000 in
-- one executor run: 93 instructions, 41 stores, then 75 words read through the stores
set_option rv_sym.heap true in
/-- **Labels 764 to 856**: the first weight stored, the powers copied, the masks built. -/
theorem w2 (hTK : TrKeepT) (V : Ent) (L : GenF.Verifier.Keccak.VerifyLayer.Link) (need : Nat) (r : Reg → Word)
    (M : MachineState) (hO : Ok V L need) (hC : C764 V r M)
    (hk : ∀ r' M', C857 V 1 r' M' → At V 1714 r' M') : At V 1528 r M := by
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, hB, hTr, hPr, hPC, hSm, hMB, h20, hEL, hcp, hw0, s40, s48,
    s60, s50, s58, s238⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hS0 := hB.2.2.2.1
  obtain ⟨s30, s28, hbuf, hm8, hmlt, s8, s10⟩ := hMB
  obtain ⟨-, b, rfl, hba, hbs⟩ :
      0 < 256 ∧ ∃ b : Hole, bM = [b] ∧ b.addr = mptr.toNat ∧ b.size = alignSize 256 :=
    hbuf.resolve_left fun h => by simp at h
  have hob := own_block hO hB.2.2.2.2.2 (b := b) (by simp)
  have hal := Drop.VecVecForm.le_alignSize 256
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  have e8 : (mptr + 8#64).toNat = mptr.toNat + 8 := by rw [BitVec.toNat_add]; simp; omega
  have hw0' : inWindow mptr 8 = true := hW.heap (by omega) (by omega)
  have hw8 : inWindow (mptr + 8#64) 8 = true := hW.heap (by omega) (by omega)
  have ha8 : (mptr + 8#64).toNat % 8 = 0 := by omega
  have hR := And.intro hB.1 h20
  unfold At
  rv_introT hR
  rv_symTH hp stop [1714] with [hL]
  · exact hw0'
  · exact hW.noCodeAt_of_code (by simp only [MachineState.code_setMem]) hw0' (by decide)
  · exact hw8
  · exact hW.noCodeAt_of_code (by simp only [MachineState.code_setMem]) hw8 (by decide)
  have hss := V.env.stat_le_stack
  have hMa : ∀ c, c < 0x4e0 → V.sp + BitVec.ofNat 64 c ≠ mptr := fun c hc e => by
    have t : (V.sp + BitVec.ofNat 64 c).toNat = _ := sl_toNat hO hc
    rw [e] at t; omega
  have hMb : ∀ c, c < 0x4e0 → V.sp + BitVec.ofNat 64 c ≠ mptr + 8#64 := fun c hc e => by
    have t : (V.sp + BitVec.ofNat 64 c).toNat = _ := sl_toNat hO hc
    rw [e, e8] at t; omega
  have hMc : mptr ≠ mptr + 8#64 := fun e => by have := congrArg BitVec.toNat e; omega
  have hPv : ∀ b, b < 24 → (Model.limbs ((Model.instancePowersRust s).getD b 0)).1 =
      M.getMem (V.sp + BitVec.ofNat 64 (0x2b0 + 16 * b)) := fun b hb => (pw_rd hEL hb).1.symm
  have hPv' : ∀ b, b < 24 → (Model.limbs ((Model.instancePowersRust s).getD b 0)).2 =
      M.getMem (V.sp + BitVec.ofNat 64 (0x2b0 + 16 * b + 8)) := fun b hb => (pw_rd hEL hb).2.symm
  have hbM : ∀ a : Word, mptr.toNat ≤ a.toNat → a.toNat < mptr.toNat + 16 → b.Mem a.toNat := fun a h1 h2 => by
    simp only [Hole.Mem, Hole.stop]; omega
  refine hk _ _ (c857_mk hTK hO hB hTr hPr hPC hSm hba hbs hm8 hmlt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ s238 rfl rfl rfl)
  · refine FrameW.mono (W := W2N V b) ?_ fun a ha => ?_
    · rv_frameTH
      · exact Or.inr (hbM _ le_rfl (by omega))
      · exact Or.inr (hbM _ (by omega) (by omega))
    · rcases ha with ⟨h1, h2⟩ | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr h
  · have hwf := hW.winFacts
    unfold WinFacts at hwf
    refine EnvH.static_frameW hS0 (W := W2N V b) ?_ fun a ha => ?_
    · rv_frameTH
      · exact Or.inr (hbM _ le_rfl (by omega))
      · exact Or.inr (hbM _ (by omega) (by omega))
    · rcases ha with ⟨h1, h2⟩ | h
      · omega
      · simp only [Hole.Mem, Hole.stop] at h; omega
  · simp only [MachineState.code_setMem]
  · intro off ho h
    have t : (V.sl off).toNat = _ := sl_toNat hO ho
    refine (show FrameW (W2N V b) M _ by
      rv_frameTH
      · exact Or.inr (hbM _ le_rfl (by omega))
      · exact Or.inr (hbM _ (by omega) (by omega))) _ fun hw => ?_
    rcases hw with ⟨-, h2⟩ | h2
    · omega
    · simp only [Hole.Mem, Hole.stop] at h2; omega
  · w2_rd; exact s30
  · w2_rd; exact s28
  · w2_rd; exact s8
  · w2_rd; exact s10
  · w2_rd
  · have e1 : ((Model.instanceWeightsRust s).take 1).map Model.limbs =
        [Model.limbs ((Model.instanceWeightsRust s).getD 0 0)] := by
      have hl := weights_length s
      rcases h : Model.instanceWeightsRust s with _ | ⟨w, ws⟩
      · rw [h] at hl; simp at hl
      · simp
    rw [e1]
    refine ⟨by simp only [List.length_cons, List.length_nil, Layouts.E.byteSize]; omega, fun k hk => ?_⟩
    simp only [List.length_cons, List.length_nil] at hk
    obtain rfl : k = 0 := by omega
    simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, Nat.mul_zero, BitVec.add_zero,
      List.getElem_cons_zero]
    simp (disch := w2_disch) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
    exact hw0
  · intro x hx
    simp only [copies857, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (refine Eq.trans ?_ (hcp _ ?m)
         case m => decide
         dsimp only; w2_rd)
      | (dsimp only; simp only [ite_true, Bool.false_eq_true, ite_false]; w2_rd
         simp (disch := decide) only [hPv, hPv', Nat.reduceMul, Nat.reduceAdd])
  · intro x hx
    simp only [embedConsts, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (dsimp only; w2_rd)
  · w2_rd; exact s40
  · w2_rd; exact s48
  · w2_rd; exact s60
  · w2_rd; exact s50
  · w2_rd; exact s58

/-- **V-W2** (`GW2`, labels 764 to 856), from T's announced `TranscriptAtH.keep`. -/
theorem gW2_of (hTK : TrKeepT) : GW2 := fun V L need r M hO hC hk => w2 hTK V L need r M hO hC hk

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gW1_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gW1_of

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gW2_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gW2_of
