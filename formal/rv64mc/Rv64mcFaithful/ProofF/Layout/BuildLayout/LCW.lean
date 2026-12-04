/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.LCW

  **CW of `build_layout`** (`GCW`, labels 1376 to 1385, 1122 to 1189, 1295 to 1300): the placements' header and the
  four vectors' copied into the frame, `memcpy` of their `0x60` bytes into `sret`, the rest of the `Layout` stored
  after them (`segA`); then the offsets' and the kappas' buffers freed (`segB`, `segC`), to the epilogue `CR` with the
  `Layout`. The niche check at 1385 is not taken: the placements' capacity `pcap 158` is not `2^64 - 1`. The frees come
  after the writes into `sret`, outside `StepW`, so the states between them carry `LCW.MO` in place of `BaseG`.

  ## Main results

  * in `LCW`: `cpy`, `S1174`, `S1183`, `wk_cpy`, `nsr_stk`, `bk_of`, `segA_fin`, `bk_free`, `segA` (labels 1376
    to 1173), `segB` (1174 to 1182), `segC` (1183 to 1300)
  * `gCW`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.LCW0
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl getMem_sl_ne)
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)

namespace LCW

variable {V : Ent} {L : Link} {need : Nat}

/-- The kappas' capacity. -/
abbrev kc6 : Nat := capAfter 5 5 (tablesRust.map (·.width))

/-- **Before the offsets' free** (label 1174): `MO` over the layout's blocks, the offsets' and the kappas' buffers,
`LO`; the allocator's static in `s2`, its `HoleList` in `s8`, the offsets' pointer `s3` and size `s9`, the kappas'
pointer `s5` and capacity at `sp + 0xd0`. -/
def S1174 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bL, MO V D (⟨(r .x19).toNat, alignSize (16 * 158)⟩ :: ⟨(r .x21).toNat, alignSize (8 * kc6)⟩ :: bL) M g
    lv ∧
    LO V bL M ∧ r .x2 = V.sp ∧ r .x18 = 0xa0002008#64 ∧ r .x24 = 0xa0002010#64 ∧
    r .x25 = BitVec.ofNat 64 (16 * 158) ∧ M.getMem (sl V.sp 0xd0) = BitVec.ofNat 64 kc6

/-- **The copy into the frame** (labels 1122 to 1146): the twelve words at `sp + 0x100` to `sp + 0x160`. -/
def cpy (M : MachineState) (sp : Word) : MachineState :=
  M.setMem (sp + 352#64) (M.getMem (sp + 256#64))
    |>.setMem (sp + 360#64) (M.getMem (sp + 264#64))
    |>.setMem (sp + 368#64) (M.getMem (sp + 272#64))
    |>.setMem (sp + 376#64) (M.getMem (sp + 280#64))
    |>.setMem (sp + 384#64) (M.getMem (sp + 288#64))
    |>.setMem (sp + 392#64) (M.getMem (sp + 296#64))
    |>.setMem (sp + 400#64) (M.getMem (sp + 304#64))
    |>.setMem (sp + 408#64) (M.getMem (sp + 312#64))
    |>.setMem (sp + 416#64) (M.getMem (sp + 320#64))
    |>.setMem (sp + 424#64) (M.getMem (sp + 328#64))
    |>.setMem (sp + 432#64) (M.getMem (sp + 336#64))
    |>.setMem (sp + 440#64) (M.getMem (sp + 344#64))

/-- **`memcpy`'s bytes give the frame's twelve words at `sret`.** -/
theorem wk_cpy (hO : Ok V L need) {M m1 : MachineState}
    (h16 : ∀ k < (96#64).toNat, m1.getByte (V.R0 .x10 + BitVec.ofNat 64 k) =
      (cpy M V.sp).getByte (V.sp + 352#64 + BitVec.ofNat 64 k)) :
    Multilinear.ExtendClaims.WK M m1 (sl V.sp 0x100) (V.R0 .x10) 0x60 := by
  have hC := hO.fx.ctx
  have hslt := sret_lt hO
  have hs8 := (sret_hdr hO).1
  have hspN : V.sp.toNat + 0x240 = V.top.toNat := hC.spN
  have hsp8 : V.sp.toNat % 8 = 0 := by have := hC.al; omega
  simp only [show (96#64 : Word).toNat = 96 from rfl] at h16
  have e352 := Frame.sl_toNat hC (Λ := lay) (o := 352) (by decide)
  simp only [sl] at e352
  have hpp : ∀ (X : MachineState) (v : Word) (j o : Nat), j < 0x240 → o < 0x240 → j ≠ o →
      (X.setMem (V.sp + BitVec.ofNat 64 j) v).getMem (V.sp + BitVec.ofNat 64 o) = X.getMem (V.sp + BitVec.ofNat 64 o) :=
    fun X v j o hj ho hne => MachineState.getMem_setMem_ne fun he => hne (by
      have h1 := congrArg BitVec.toNat he
      have := Frame.sl_toNat hC (Λ := lay) hj; have := Frame.sl_toNat hC (Λ := lay) ho
      simp only [sl] at *; omega)
  intro o ho h8
  obtain ⟨k, rfl⟩ : ∃ k, o = 8 * k := ⟨o / 8, by omega⟩
  rw [getMem_copy hs8 (by rw [e352]; omega) (by omega) (by rw [e352]; omega) (by omega) h16]
  have hk : k < 12 := by omega
  interval_cases k <;> simp (disch := decide) only [cpy, sl, BitVec.add_assoc, BitVec.ofNat_add_ofNat, hpp,
    MachineState.getMem_setMem_eq, Nat.reduceMul, Nat.reduceAdd]

/-- **A word of the stack below `top` is off the result.** -/
theorem nsr_stk (hO : Ok V L need) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) (hl : ∀ c ∈ V.live, c ∈ lv) {a : Word}
    (h1 : V.env.stackLimit.toNat ≤ a.toNat) (h2 : a.toNat < V.top.toNat) : ¬ SR V a := by
  intro ha
  have hfr := hO.fr
  have hss := V.env.stat_le_stack
  rw [hO.fx.ctx.hae] at hss; simp only [AllocEnv.image] at hss
  obtain ⟨-, hH⟩ := sret_hdr hO
  simp only [SR, GenF.Layouts.Layout.byteSize] at ha
  rcases hH with ⟨h3, -⟩ | ⟨b, hb, h3, h4⟩
  · omega
  · have := Frame.blk_bd hO.fx.ctx hA (hl b hb); simp only [Hole.stop] at h4; omega

/-- **The blocks of `B` are kept** by writes in the result and above the heap. -/
theorem bk_of (hO : Ok V L need) {D : Nat} {B bL : List Hole} {M X : MachineState} {g : LHeap} {lv : List Hole}
    (hH : HeapAt V.env V.live V.τ D B M g lv) (hs : ∀ b ∈ bL, b ∈ B)
    (hX : ∀ a : Word, a.toNat < 0x78000000 → ¬ SR V a → X.getMem a = M.getMem a) :
    Multilinear.ExtendClaims.BK M X bL := by
  rintro y ⟨c, hc, hy⟩
  have hl : ∀ c ∈ V.live, c ∈ lv := fun c hc => hH.2.1.symm.subset (List.mem_append_right _ hc)
  have hcl : c ∈ lv := hH.2.1.symm.subset (List.mem_append_left _ (hs c hc))
  have hbd := Frame.blk_bd hO.fx.ctx hH.1 hcl
  have hfr := hO.fr
  have hss := V.env.stat_le_stack
  rw [hO.fx.ctx.hae] at hss; simp only [AllocEnv.image] at hss
  simp only [Hole.Mem, Hole.stop] at hy
  refine hX y (by omega) fun ha => ?_
  obtain ⟨-, hHd⟩ := sret_hdr hO
  simp only [SR, GenF.Layouts.Layout.byteSize] at ha
  rcases hHd with ⟨h3, -⟩ | ⟨b, hb, h3, h4⟩
  · omega
  · have hne : c ≠ b := fun e => (hH.2.2.1 c (hs c hc)).1 (e ▸ hb)
    rcases live_disj hH.1 hcl (hl b hb) hne with h | h <;> simp only [Hole.stop] at h h4 <;> omega

/-- **`S1174` from `CW`'s facts**, through the copy into the frame (`Mc`), `memcpy` and the stores into `sret`
(`X`). -/
theorem segA_fin (hO : Ok V L need) {D : Nat} {M Mc X : MachineState} {g : LHeap} {lv : List Hole}
    {r r' : Reg → Word} {bK bO bP bh bT bu bl bc : List Hole} {ps : List (Option PlacementRust)}
    (hB : Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D
      (bh ++ (bT ++ bu ++ bl ++ bc ++ (bK ++ bO ++ bP))) r M g lv)
    (hFix : Fix V.sp V.R0 V.m0 V.rows M) (hHts : Hts V.sp M V.rows 6 bh) (hTl : Tl V.sp M bT)
    (hV : Vecs V.sp M (vcap (·.flushes.push.length) 6) (vcap (·.flushes.pull.length) 6)
      (vcap (·.countColumns.length) 6) (blk V.rows 6).1 (blk V.rows 6).2.1 (blk V.rows 6).2.2 bu bl bc)
    (s128 : M.getMem (sl V.sp 0x128) = BitVec.ofNat 64 (blk V.rows 6).1.length)
    (s140 : M.getMem (sl V.sp 0x140) = BitVec.ofNat 64 (blk V.rows 6).2.1.length)
    (s158 : M.getMem (sl V.sp 0x158) = BitVec.ofNat 64 (blk V.rows 6).2.2.length)
    (sf0 : M.getMem (sl V.sp 0xf0) = BitVec.ofNat 64 ((hts V.rows).getD 5 0))
    (hd0 : M.getMem (sl V.sp 0xd0) = BitVec.ofNat 64 kc6)
    (hK : BufW 8 UEl M (r .x21) kc6 (kapE V.R0 V.m0 V.rows 6) bK)
    (hOf : BufW 16 OEl M (r .x19) 158 (stackRust (kapE V.R0 V.m0 V.rows 6)).1 bO)
    (he0 : M.getMem (sl V.sp 0xe0) = BitVec.ofNat 64 (stackRust (kapE V.R0 V.m0 V.rows 6)).2)
    (hps : pls (kapE V.R0 V.m0 V.rows 6) 158 = some ps)
    (hPb : BufW 24 PEl M (M.getMem (sl V.sp 0x168)) (pcap 158) ps bP)
    (hc1 : FrameW (Frame.FW V.toEnt 0x160 0x1c0) M Mc) (hcc : Mc.code = M.code)
    (hc2 : FrameW (fun a => SR V a ∨ (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) Mc X)
    (hxc : X.code = Mc.code)
    (hW : Multilinear.ExtendClaims.WK M X (sl V.sp 0x100) (V.R0 .x10) 0x60)
    (w60 : X.getMem (V.R0 .x10 + 96#64) = BitVec.ofNat 64 (pcap 158))
    (w68 : X.getMem (V.R0 .x10 + 104#64) = M.getMem (sl V.sp 0x168))
    (w70 : X.getMem (V.R0 .x10 + 112#64) = 158#64) (w78 : X.getMem (V.R0 .x10 + 120#64) = M.getMem (sl V.sp 0x20))
    (w80 : X.getMem (V.R0 .x10 + 128#64) = M.getMem (sl V.sp 0x68))
    (w88 : X.getMem (V.R0 .x10 + 136#64) = M.getMem (sl V.sp 0x40))
    (w90 : X.getMem (V.R0 .x10 + 144#64) = M.getMem (sl V.sp 0x10))
    (w98 : X.getMem (V.R0 .x10 + 152#64) = M.getMem (sl V.sp 0x38))
    (wa0 : X.getMem (V.R0 .x10 + 160#64) = M.getMem (sl V.sp 0x30))
    (wa8 : X.getMem (V.R0 .x10 + 168#64) = M.getMem (sl V.sp 0xe0))
    (wb0 : X.getMem (V.R0 .x10 + 176#64) = M.getMem (sl V.sp 0xf0))
    (wb8 : X.getMem (V.R0 .x10 + 184#64) = 12#64)
    (h2 : r' .x2 = V.sp) (h18 : r' .x18 = M.getMem (sl V.sp 0xf8)) (h24 : r' .x24 = M.getMem (sl V.sp 0xc8))
    (h25 : r' .x25 = M.getMem (sl V.sp 0xd8)) (h19 : r' .x19 = r .x19) (h21 : r' .x21 = r .x21)
    (hc8 : M.getMem (sl V.sp 0xc8) = 0xa0002010#64) (hd8 : M.getMem (sl V.sp 0xd8) = BitVec.ofNat 64 (16 * 158)) :
    S1174 V D r' X g lv := by
  have hC := hO.fx.ctx
  have hfr := hO.fr
  have hss := V.env.stat_le_stack
  rw [hC.hae] at hss; simp only [AllocEnv.image] at hss
  have hstk := hC.stk
  have hspN := hC.spN
  have hl : ∀ c ∈ V.live, c ∈ lv := fun c hc => hB.heap.2.1.symm.subset (List.mem_append_right _ hc)
  have hB' := Frame.base_keep hC hB hc1 (by decide) (by decide) hcc hB.hsp hB.kr
  obtain ⟨a1, a2, a3, a4, a5⟩ := mo_out hO hB' hc2 hxc
  have hbK := bufW_one (fun _ _ _ _ h => h.2.2) hK (by decide)
  have hbO := bufW_one (fun _ _ _ _ h => h.1) hOf (by decide)
  subst hbK hbO
  have hXM : ∀ a : Word, ¬ SR V a → ¬ (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat) →
      ¬ Frame.FW V.toEnt 0x160 0x1c0 a → X.getMem a = M.getMem a :=
    fun a h1 h3 h4 => (hc2 a (fun h => h.elim h1 h3)).trans (hc1 a h4)
  refine ⟨bT ++ bu ++ bl ++ bc ++ bP ++ bh, ⟨a1, heapAt_perm a2 ?_, a3, a4, a5⟩, ?_, h2, ?_, ?_, ?_, ?_⟩
  · rw [h19, h21]
    simp only [List.perm_iff_count, List.count_append, List.count_cons, List.count_nil]
    intro x; omega
  · have hsub : ∀ b ∈ bT ++ bu ++ bl ++ bc ++ bP ++ bh, b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++
        ([⟨(r .x21).toNat, alignSize (8 * kc6)⟩] ++ [⟨(r .x19).toNat, alignSize (16 * 158)⟩] ++ bP)) := by
      intro b hb
      simp only [List.mem_append, List.mem_singleton] at hb ⊢
      rcases hb with ((((h | h) | h) | h) | h) | h <;> simp only [h, true_or, or_true]
    have hBK : Multilinear.ExtendClaims.BK M X (bT ++ bu ++ bl ++ bc ++ bP ++ bh) :=
      bk_of hO hB.heap hsub fun a ha hn => hXM a hn (by omega) fun h => by unfold Frame.FW at h; omega
    have hkm : Km V.sp V.R0 M := hB.km
    exact lo_intro hFix hHts hTl hV s128 s140 s158 sf0 he0 hps hPb hkm hW w60 w68 w70 w78 w80 w88 w90 w98 wa0
      wa8 wb0 wb8 hBK
  · rw [h18]; exact hTl.2.2.2.2.2
  · rw [h24]; exact hc8
  · rw [h25]; exact hd8
  · have := Frame.sl_toNat hC (Λ := lay) (o := 0xd0) (by decide)
    rw [hXM _ (nsr_stk hO hB.heap.1 hl (by omega) (by omega)) (by omega) (by unfold Frame.FW; omega)]
    exact hd0

set_option maxHeartbeats 350000 in
set_option rv_sym.heap true in
/-- **Labels 1376 to 1173**: the `Layout` written at `sret`. -/
theorem segA (hO : Ok V L need) {D : Nat} (k : ∀ r M g lv, S1174 V D r M g lv → At V 2348 r M) :
    From V (V.on CW D) 2752 := by
  intro r M g lv ⟨bP, ps, hPl, hps, h160, hPb, h23⟩
  obtain ⟨bK, bO, hP0, hd0, hK, h22, hd8, hOf, he0, hc8, h6, he8⟩ := hPl
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hFix, hHts⟩, hTl, hV, s128, s140, s158, sf0⟩ := id hP0
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hCx.hae
  obtain ⟨nM, hmc, hnM⟩ := hO.callees.memcpy
  have hWt : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hWs : WindowsH V.env V.sp M := hWt.callee (by omega)
  have hst := hB.static
  unfold At Frame.At
  have hR := And.intro h2 h6
  rv_introT hR
  have hl : ∀ c ∈ V.live, c ∈ lv := fun c hc => hB.heap.2.1.symm.subset (List.mem_append_right _ hc)
  have hs8 := (sret_hdr hO).1
  have hslt := sret_lt hO
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have hnc : ∀ (X : MachineState) (k : Nat), X.code = V.m0.code → k + 8 ≤ 192 → k % 8 = 0 →
      noCodeAt X (V.R0 .x10 + BitVec.ofNat 64 k) 8 = true := fun X k hX hk h8 =>
    (hO.pre.2.after hX).noCodeAt (FErr.sret_word hO hB.heap.1 hl hk h8).2.1 (by decide)
  have hspN : V.sp.toNat + 0x240 = V.top.toNat := hCx.spN
  have hss := V.env.stat_le_stack
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  have hstk := hCx.stk
  have hsl : ∀ o, o < 0x240 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o :=
    fun o ho => Frame.sl_toNat hCx (Λ := lay) ho
  have hsr : ∀ k, k < 192 → (V.R0 .x10 + BitVec.ofNat 64 k).toNat = (V.R0 .x10).toNat + k :=
    fun k hk => toNat_add_ofNat (by omega)
  have hsk : ∀ (X : MachineState) (v : Word) (k o : Nat), k < 192 → o < 0x240 →
      (X.setMem (V.R0 .x10 + BitVec.ofNat 64 k) v).getMem (V.sp + BitVec.ofNat 64 o) =
        X.getMem (V.sp + BitVec.ofNat 64 o) :=
    fun X v k o hk ho => MachineState.getMem_setMem_ne fun he => by
      have h1 := congrArg BitVec.toNat he
      rw [hsl o ho, hsr k hk] at h1
      exact nsr_stk hO hB.heap.1 hl (a := V.sp + BitVec.ofNat 64 o) (by rw [hsl o ho]; omega)
        (by rw [hsl o ho]; omega) (by simp only [SR, GenF.Layouts.Layout.byteSize]; rw [hsl o ho]; omega)
  have hpp : ∀ (X : MachineState) (v : Word) (j o : Nat), j < 0x240 → o < 0x240 → j ≠ o →
      (X.setMem (V.sp + BitVec.ofNat 64 j) v).getMem (V.sp + BitVec.ofNat 64 o) = X.getMem (V.sp + BitVec.ofNat 64 o) :=
    fun X v j o hj ho hne => MachineState.getMem_setMem_ne fun he => hne (by
      have h1 := congrArg BitVec.toNat he; rw [hsl o ho, hsl j hj] at h1; omega)
  have hrr : ∀ (X : MachineState) (v : Word) (j k : Nat), j < 192 → k < 192 → j ≠ k →
      (X.setMem (V.R0 .x10 + BitVec.ofNat 64 j) v).getMem (V.R0 .x10 + BitVec.ofNat 64 k) =
        X.getMem (V.R0 .x10 + BitVec.ofNat 64 k) :=
    fun X v j k hj hk hne => MachineState.getMem_setMem_ne fun he => hne (by
      have h1 := congrArg BitVec.toNat he; rw [hsr k hk, hsr j hj] at h1; omega)
  rv_symTH hp stop [2348, 2366] through [2244] with [hL] using [hmc]
  all_goals try exact (FErr.sret_word hO hB.heap.1 hl (by decide) rfl).2.1
  all_goals try (apply hnc _ _ _ (by decide) rfl; simp only [MachineState.code_setMem, hret1_18, hB.code])
  all_goals try exact absurd (h160.symm.trans hc) (by decide)
  · have e : (V.sp + 352#64).toNat = V.sp.toNat + 352 := toNat_add_ofNat (by omega)
    have hsp8 : V.sp.toNat % 8 = 0 := by have := hCx.al; omega
    refine .inr ⟨hWs.stackObj ?_ ?_, .inr ?_⟩ <;>
      simp only [BitVec.toNat_ofNat, e, show (96#64 : Word).toNat = 96 from rfl] <;> omega
  · have e96 : (96#64 : Word).toNat = 96 := rfl
    rw [e96]
    rcases (sret_hdr hO).2 with ⟨h1, -⟩ | ⟨b, hb, h1, h3⟩
    · exact .inr (.inl ⟨by omega, by omega⟩)
    · have := Frame.blk_bd hCx hB.heap.1 (hl b hb)
      simp only [Hole.stop] at h3
      rw [hae]; simp only [AllocEnv.image]
      exact .inr (.inr ⟨by omega, by omega⟩)
  · have e : (V.sp + 352#64).toNat = V.sp.toNat + 352 := toNat_add_ofNat (by omega)
    have e96 : (96#64 : Word).toNat = 96 := rfl
    rw [e96, e]
    rcases (sret_hdr hO).2 with ⟨h1, -⟩ | ⟨b, hb, h1, h3⟩
    · exact .inr (by omega)
    · have := Frame.blk_bd hCx hB.heap.1 (hl b hb)
      simp only [Hole.stop] at h3
      exact .inl (by omega)
  all_goals
    have hm1 : ∀ o, o < 0x240 →
        m1.getMem (V.sp + BitVec.ofNat 64 o) = (cpy M V.sp).getMem (V.sp + BitVec.ofNat 64 o) :=
      fun o ho => hret1_14 _ fun h => by
        unfold StackW at h
        rcases h with h | h
        · rw [hsl o ho] at h; omega
        · exact nsr_stk hO hB.heap.1 hl (a := V.sp + BitVec.ofNat 64 o) (by rw [hsl o ho]; omega)
            (by rw [hsl o ho]; omega) (by
              simp only [show (96#64 : Word).toNat = 96 from rfl, hsl o ho] at h
              simp only [SR, GenF.Layouts.Layout.byteSize]; rw [hsl o ho]; omega)
  · simp (disch := decide) only [cpy, hsk, hm1, hpp] at hc
    exact absurd he8 hc
  refine k _ _ g lv ?_
  simp (disch := decide) only [cpy, hsk, hm1, hpp, h23, BitVec.reduceAdd]
  have hc1 : FrameW (Frame.FW V.toEnt 0x160 0x1c0) M (cpy M V.sp) := by
    intro a ha
    have hfw : ∀ (X : MachineState) (o : Nat) (v : Word), 0x160 ≤ o → o < 0x1c0 →
        (X.setMem (V.sp + BitVec.ofNat 64 o) v).getMem a = X.getMem a :=
      fun X o v h1 h2 => MachineState.getMem_setMem_ne fun h => ha (h ▸ Frame.fw_sl hCx h1 h2 (by decide))
    simp (disch := decide) only [cpy, hfw]
  have hsrw : ∀ a, ¬ SR V a → ∀ (X : MachineState) (v : Word) (k : Nat), k < 192 →
      (X.setMem (V.R0 .x10 + BitVec.ofNat 64 k) v).getMem a = X.getMem a :=
    fun a ha X v k hk => MachineState.getMem_setMem_ne fun h => ha (h ▸ sr_of hO hk)
  refine segA_fin hO (Mc := cpy M V.sp) hB hFix hHts hTl hV s128 s140 s158 sf0 hd0 hK hOf he0 hps hPb hc1
    (by simp only [cpy, MachineState.code_setMem]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_
    hc8 hd8
  · intro a ha
    simp (disch := decide) only [hsrw a fun h => ha (.inl h)]
    refine hret1_14 a fun h => ?_
    unfold StackW at h
    rcases h with h | h
    · exact ha (.inr h)
    · simp only [show (96#64 : Word).toNat = 96 from rfl] at h
      exact ha (.inl (by simp only [SR, GenF.Layouts.Layout.byteSize]; omega))
  · simp only [MachineState.code_setMem, hret1_18, cpy]
  · intro o ho h8
    simp (disch := omega) only [hrr]
    exact wk_cpy hO hret1_16 o ho h8
  all_goals try simp (disch := decide) only [hrr, MachineState.getMem_setMem_eq]
  all_goals first | rfl | assumption

/-- **Before the kappas' free** (label 1183): `MO` over the layout's blocks and the kappas' buffer, `LO`; the
allocator's static in `s2`, its `HoleList` in `s8`, the kappas' pointer `s5` and capacity at `sp + 0xd0`. -/
def S1183 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bL, MO V D (⟨(r .x21).toNat, alignSize (8 * kc6)⟩ :: bL) M g lv ∧ LO V bL M ∧ r .x2 = V.sp ∧
    r .x18 = 0xa0002008#64 ∧ r .x24 = 0xa0002010#64 ∧ M.getMem (sl V.sp 0xd0) = BitVec.ofNat 64 kc6

/-- **`BK` and `sret` across a free**, from `mo_free`'s facts. -/
theorem bk_free {D : Nat} {b : Hole} {B bL : List Hole} {M M' : MachineState} {g' : LHeap} {lv : List Hole}
    (hM : MO V D (B.erase b) M' g' (lv.erase b)) (hs : ∀ c ∈ bL, c ∈ B.erase b)
    (hK : Frame.Kp lay V.toEnt (lv.erase b) M M') : Multilinear.ExtendClaims.BK M M' bL :=
  fun _ ⟨c, hc, hy⟩ => hK.2 c (hM.2.1.2.1.symm.subset (List.mem_append_left _ (hs c hc))) _ hy

set_option rv_sym.heap true in
/-- **Labels 1174 to 1182**: the offsets' buffer freed. -/
theorem segB (hO : Ok V L need) {D : Nat} (k : ∀ r M g lv, S1183 V D r M g lv → At V 2366 r M) :
    ∀ r M g lv, S1174 V D r M g lv → At V 2348 r M := by
  intro r M g lv ⟨bL, hM, hLO, h2, h18, h24, h25, hd0⟩
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hae := hCx.hae
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hb : (⟨(r .x19).toNat, alignSize (16 * 158)⟩ : Hole) ∈ lv :=
    hM.2.1.2.1.symm.subset (List.mem_append_left _ (List.mem_cons_self ..))
  have hFree := Shared.free_contract hae hD g lv ⟨(r .x19).toNat, alignSize (16 * 158)⟩
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h18 (And.intro h24 h25))
  rv_introT hR
  have hspN : V.sp.toNat + 0x240 = V.top.toNat := hCx.spN
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hM.2.2.2.2).callee (by omega)
  rv_symTH hp stop [2366] with [hL, hnD] using [hFree]
  · exact hM.2.2.2.1
  · refine Shared.freePre_intro hM.2.1.1 hb ?_ ?_ ?_ ?_ <;>
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rfl
  obtain ⟨g', hM', hK', hS'⟩ := mo_free hO hM (List.mem_cons_self ..)
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hae]; rfl)
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl) hret1_14 hret1_16 hret1_15 hret1_17
  have hs : ∀ c ∈ bL,
      c ∈ (⟨(r .x19).toNat, alignSize (16 * 158)⟩ :: ⟨(r .x21).toNat, alignSize (8 * kc6)⟩ :: bL).erase
         ⟨(r .x19).toNat, alignSize (16 * 158)⟩ := by
    rw [List.erase_cons_head]; exact fun c hc => List.mem_cons_of_mem _ hc
  refine k _ _ g' (lv.erase ⟨(r .x19).toNat, alignSize (16 * 158)⟩)
    ⟨bL, ?_, lo_keep hO hLO hS' (bk_free hM' hs hK'), rfl, rfl, rfl, ?_⟩
  · rw [List.erase_cons_head] at hM'
    exact hM'
  · rw [hK'.1 0xd0 (by decide)]; exact hd0

set_option rv_sym.heap true in
/-- **Labels 1183 to 1189, 1295 to 1300**: the kappas' buffer freed, to the epilogue with the `Layout`. -/
theorem segC (hO : Ok V L need) {D : Nat} (k : From V (V.on CR D) 332) :
    ∀ r M g lv, S1183 V D r M g lv → At V 2366 r M := by
  intro r M g lv ⟨bL, hM, hLO, h2, h18, h24, hd0⟩
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hae := hCx.hae
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hb : (⟨(r .x21).toNat, alignSize (8 * kc6)⟩ : Hole) ∈ lv :=
    hM.2.1.2.1.symm.subset (List.mem_append_left _ (List.mem_cons_self ..))
  have hFree := Shared.free_contract hae hD g lv ⟨(r .x21).toNat, alignSize (8 * kc6)⟩
  have hspN : V.sp.toNat + 0x240 = V.top.toNat := hCx.spN
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hM.2.2.2.2).callee (by omega)
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h18 h24)
  rv_introT hR
  rv_symTH hp stop [332] with [hL, hnD] using [hFree]
  · exact absurd (hd0.symm.trans hc) (by decide)
  · exact hM.2.2.2.1
  · refine Shared.freePre_intro hM.2.1.1 hb ?_ ?_ ?_ ?_ <;>
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [show M.getMem (V.sp + 208#64) = _ from hd0]; decide
  have e208 : M.getMem (V.sp + 208#64) = BitVec.ofNat 64 kc6 := hd0
  obtain ⟨g', hM', hK', hS'⟩ := mo_free hO hM (List.mem_cons_self ..) rfl
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hae]; rfl) rfl
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, e208]; decide) hret1_14 hret1_16 hret1_15 hret1_17
  have hs : ∀ c ∈ bL,
      c ∈ (⟨(r .x21).toNat, alignSize (8 * kc6)⟩ :: bL).erase ⟨(r .x21).toNat, alignSize (8 * kc6)⟩ := by
    rw [List.erase_cons_head]; exact fun c hc => hc
  have hLO' := lo_keep hO hLO hS' (bk_free hM' hs hK')
  rw [List.erase_cons_head] at hM'
  exact k _ _ g' _ ⟨bL, rfl, hM'.1.1, hM'.2.1, .inl hLO', hM'.2.2.1, hM'.2.2.2.1, hM'.2.2.2.2⟩

end LCW

open LCW in
theorem gCW : GCW := fun _ _ _ hO _ k => segA hO (segB hO (segC hO k))

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gCW
