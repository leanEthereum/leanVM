/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.P0

  **Part P0 of `RingWeight::evaluate`** (labels 0 to 119, 1018 to 1022, 1047 to 1056): from C0, the prologue, the
  header's reads, the lengths' check (to the assertion's stop), the empty point's set-up (to EL at `0` or R), `buf`
  allocated (to the halt without room) and the point copied into it, the masks, and coefficient 0's head: I0 at
  `(0, 0)`, or X with no coefficients.

  ## Main results

  * `p0_proof`: `P0Goal`, under the static word `0x8888888888888888` the masks read.
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.P0Defs

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Shared.Contracts (EListAtH)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts)
open Rv64mc.GenF.Verifier.RingSwitch.RingWeight.Evaluate (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

namespace P0

set_option rv_sym.heap true in
theorem s2a (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k104 : ∀ r M, S52 X r M → AtV p i Q ret top rest 104 r M)
    (k2046 : ∀ r M, ELAt X 0 r M → AtV p i Q ret top rest 2046 r M)
    (k2060 : ∀ r M, RAt X r M → AtV p i Q ret top rest 2060 r M)
    {g : LHeap} (hAt : AllocAt X.env.alloc X.m g X.live) (hhi : g.list.hi ≤ X.τ)
    (r : Reg → Word) (hr : P42 X r) : AtV p i Q ret top rest 42 r (proM X) := by
  have hs := hyp_spOk hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hsp := hs.2.1
  have hlo := hs.1
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hal := F.al
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hDA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = BitVec.ofNat 64 X.env.alloc.heap := by
    rw [(hL.d_ALLOCATOR).trans F.hDA, hae]; rfl
  have hA8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by rw [hae]; rfl
  have ha := F.hA.site hae (g := g) (lv := X.live) hhi hA8
  have hHt := F.hH
  have hM := F.hM
  have hAF := F.hAF
  have hSt : X.env.Static X.m := hE.1.2.2.1
  have hk0 := pro_stk hs
  have hStP : X.env.Static (proM X) := X.env.static_frameW hSt hk0 fun a ha => .inr (by
    unfold StkT at ha; have := X.env.layout; omega)
  have hcP : (proM X).code = X.m.code := by unfold proM; simp only [MachineState.code_setMem]
  have hWM : WindowsH X.env top (proM X) := hW.after hcP
  have hS' : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (ringEvalP X.w) ∨ X.w.evaluate X.x = none) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩ := hS
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hW
  have hAS : AllocAtS X.env (proM X) g X.live := ⟨allocAt_keep hAt hk0 fun a ha => by unfold StkT at ha; omega⟩
  have hR := hr
  unfold P42 at hR
  unfold AtV
  rv_introT hR
  obtain ⟨hn16, hcp, hnc40, hnl, hncl⟩ := hdr hE
  obtain ⟨hx12, hxl⟩ := x_len hE
  have hLN : X.m.getMem (X.regs .x10 + 16#64) = X.regs .x12 → ¬ X.regs .x12 = 0#64 → X.x.length = X.n ∧ 0 < X.n :=
    fun h1 h2 => by
      rw [hn16, hx12] at h1
      have hl := (ofNat_inj (by omega) (by omega) h1).symm
      refine ⟨hl, Nat.pos_of_ne_zero fun h0 => h2 ?_⟩
      rw [hx12, hl, h0]
  have hL0 : X.m.getMem (X.regs .x10 + 16#64) = X.regs .x12 → X.regs .x12 = 0#64 → X.n = 0 ∧ X.x = [] :=
    fun h1 h2 => by
      rw [hn16, hx12] at h1
      rw [hx12] at h2
      have hl := ofNat_inj (by omega) (by omega) h1
      have h0 := ofNat_inj (by omega) (by omega) h2
      exact ⟨by omega, List.eq_nil_of_length_eq_zero h0⟩
  have h16 : (BitVec.ofNat 64 (16 * X.n)).toNat = 16 * X.n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e256 := at_toNat hs (o := 256) (by omega)
  have e264 : (X.sp + 264#64).toNat = (X.sp + 256#64).toNat + 8 := by
    rw [show X.sp + 264#64 = X.at_ 264 from rfl, at_toNat hs (by omega)]; unfold Ctx.at_ at e256; omega
  have e272 : (X.sp + 272#64).toNat = (X.sp + 256#64).toNat + 16 := by
    rw [show X.sp + 272#64 = X.at_ 272 from rfl, at_toNat hs (by omega)]; unfold Ctx.at_ at e256; omega
  rv_symTH hp stop [104, 2046, 2060] with [hL] using [ha, hHt, hM, hAF]
  · -- the empty point, no coefficients: R
    obtain ⟨h0, hx0⟩ := hL0 hc_1 hc_2
    rw [hnc40] at hc
    have hc0 := ofNat_inj (by omega) (by omega) hc
    refine k2060 _ _ ⟨pro_fr hs hSt (Tactic.rf_get_x2 ..), by rw [hx0, h0]; rfl, ⟨g, hAS.get⟩, ?_, ?_⟩
    · simp only [Tactic.rf_get_x8, hc0, passes_zero, e0, Model.limbs_zero, Model.eZero]
    · simp only [Tactic.rf_get_x19, hc0, passes_zero, e1, Model.limbs_zero, Model.eZero]
  · -- the empty point: EL at `0`
    obtain ⟨h0, hx0⟩ := hL0 hc_1 hc_2
    rw [hnc40] at hc
    refine k2046 _ _ ⟨pro_fr hs hSt (Tactic.rf_get_x2 ..), h0, hx0, Nat.pos_of_ne_zero fun h => hc (by rw [h]),
      ⟨g, hAS.get, hhi⟩, ?_, ?_, ?_, ?_⟩
    · simp only [Tactic.rf_get_x8, passes_zero, e0, Model.limbs_zero, Model.eZero]
    · simp only [Tactic.rf_get_x19, passes_zero, e1, Model.limbs_zero, Model.eZero]
    · rw [Tactic.rf_get_x18, hcp]; simp
    · rw [Tactic.rf_get_x10, hcp, hnc40, shl16 hncl]
  · -- the request's size
    obtain ⟨hl, hn⟩ := hLN hc_1 hc
    have := (x_win hE hl hn).2.1
    rw [hx12, hl, shl16 hnl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (8#64 : Word).toNat = 8 from rfl]
    omega
  · -- the allocation failed: the halt
    obtain ⟨hl, hn⟩ := hLN hc_1 hc_2
    have hsh : X.regs .x12 <<< 4 = BitVec.ofNat 64 (16 * X.n) := by rw [hx12, hl, shl16 hnl]
    rw [hsh, h16, show (8#64 : Word).toNat = 8 from rfl] at hret1_16
    have hnone := AffErr.of_eq hret1_16 (w := X.sp + 264#64) e264 hc
    refine .inl fun hR => galloc_none_not_room hAt.1 hhi ⟨1, rfl⟩ hnone ?_
    rwa [ringEvalP_pos hn] at hR
  rotate_right
  · -- the lengths differ: the assertion
    refine .inr ?_
    unfold Model.RingWeightRust.evaluate Model.ringWeightRust
    split_ifs with h
    · exact absurd (by rw [hn16, hx12]; exact congrArg _ h) hc
    · rfl
  all_goals obtain ⟨hl, hn⟩ := hLN hc_1 hc_2
  all_goals have hsh : X.regs .x12 <<< 4 = BitVec.ofNat 64 (16 * X.n) := by rw [hx12, hl, shl16 hnl]
  all_goals rw [hsh, h16, show (8#64 : Word).toNat = 8 from rfl] at hret1_16
  all_goals obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e264 hc
  all_goals have hq := hN.ptr _ rfl
  all_goals have hD := hN.done (X.sp + 272#64) e272
  all_goals have hql := hD.lo
  all_goals have hqh := hD.hi
  all_goals have hq8 := hD.al8
  all_goals have hale := le_alignSize (16 * X.n)
  all_goals obtain ⟨p1, p2, p3, b, hbl, hba, hbs⟩ := pt_win hE hn
  · -- `memcpy`'s source readable
    rw [hsh, h16]
    right
    rw [show X.m.getMem (X.regs .x10 + 8#64) = pp X from rfl]
    have ea : (pp X).toNat / 8 * 8 = (pp X).toNat := by omega
    have eb : ((pp X).toNat + 16 * X.n + 7) / 8 * 8 = (pp X).toNat + 16 * X.n := by omega
    rw [ea, eb, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.add_sub_cancel_left]
    exact ⟨inWindow_iff.2 (.inl ⟨by omega, by omega⟩), .inl (by omega)⟩
  · -- `memcpy`'s destination: the new block
    rw [hsh, h16, hq]
    right; right
    constructor <;> omega
  · -- the two ranges apart
    have hdj := disj_head hD.mem.1.2.2.1 hbl
    simp only [Disj, Hole.stop] at hdj
    rw [hsh, h16, hq, show X.m.getMem (X.regs .x10 + 8#64) = pp X from rfl]
    omega
  · -- label 52
    simp only [hDA, hsh, h16] at hret3_14 hret3_16 hret3_18
    rw [hsh]
    have hm := s52_mem hs hE hae hn hret1_14 hret1_17 hN hret3_14 hret3_15 hret3_16 hret3_18
      (r := Tactic.rf (r3 .x0) (r3 .x1) X.sp (r3 .x3) (r3 .x4) (r3 .x5) (r3 .x6) (r3 .x7) 0#64
        (X.m.getMem (X.regs .x10 + 40#64)) (r3 .x10) (r3 .x11) (r3 .x12) (r3 .x13) (r3 .x14) (r3 .x15) (r3 .x16)
        (r3 .x17) (X.m.getMem (X.regs .x10 + 32#64)) 0#64 (BitVec.ofNat 64 (16 * X.n)) (X.regs .x11)
        (m1.getMem (X.sp + 256#64)) (r .x23) (r .x24) (r .x25) (r .x26) (r .x27) (r3 .x28) (r3 .x29) (r3 .x30)
        (r3 .x31)) (Tactic.rf_get_x2 ..)
    refine k104 _ (Mf X m1 m3) ⟨hm.1, hl, hn, hm.2.1, hm.2.2, Tactic.rf_get_x8 .., Tactic.rf_get_x19 ..,
      (Tactic.rf_get_x9 ..).trans hnc40, (Tactic.rf_get_x18 ..).trans hcp, Tactic.rf_get_x20 .., Tactic.rf_get_x21 ..,
      (Tactic.rf_get_x22 ..).trans ?_⟩
    show _ = (Mf X m1 m3).getMem (X.sp + 8#64)
    unfold Mf
    rw [MachineState.getMem_setMem_eq]

/-- **I0 at `(0, 0)`** from label 52's state and the stores of labels 53 to 116: `Fr` and `Bf` kept, `buf` holding
the point (`frobAt 0 0`), the cursors, the ends, the total `0`, coefficient 0's cursor, the masks; coefficient 0 in
`x8`, `x9`. -/
theorem i0_of {X : Ctx} {need : Nat} {ret top : Word} (hs : SpOk X top) (hE : Entry X need ret top)
    {r r' : Reg → Word} {M M' : MachineState} {bB : List Hole} (hFr : Fr X r M) (hl : X.x.length = X.n)
    (hn : 0 < X.n) (hnc : 0 < X.nc) (hncl : X.nc < 2 ^ 60) (hB : Bf X M bB)
    (hPt : EListAtH M (M.getMem (X.at_ 0x8)) (X.w.point.map Model.limbs)) (hW : FrameW (TmpW X 0x28 0x118) M M')
    (hc : M'.code = M.code) (h2 : r' .x2 = X.sp)
    (w28 : M'.getMem (X.at_ 0x28) = M.getMem (X.at_ 0x8) + 8#64) (w30 : M'.getMem (X.at_ 0x30) = X.xp + 8#64)
    (w38 : M'.getMem (X.at_ 0x38) = X.cp + BitVec.ofNat 64 X.nc <<< 4)
    (w60 : M'.getMem (X.at_ 0x60) = X.xp + 8#64 + BitVec.ofNat 64 (16 * X.n))
    (w48 : M'.getMem (X.at_ 0x48) = 0#64) (w40 : M'.getMem (X.at_ 0x40) = 0#64)
    (w50 : M'.getMem (X.at_ 0x50) = X.cp) (w58 : M'.getMem (X.at_ 0x58) = 0x55555555#64)
    (w68 : M'.getMem (X.at_ 0x68) = 0xffffffff#64) (w70 : M'.getMem (X.at_ 0x70) = 0x0000ffff0000ffff#64)
    (w78 : M'.getMem (X.at_ 0x78) = 0x00ff00ff00ff00ff#64) (wc0 : M'.getMem (X.at_ 0xc0) = 0xff000000#64)
    (wc8 : M'.getMem (X.at_ 0xc8) = 0x0f0f0f0f0f0f0f0f#64) (wd0 : M'.getMem (X.at_ 0xd0) = 0x1111111111111111#64)
    (wd8 : M'.getMem (X.at_ 0xd8) = 0x4444444444444444#64) (we0 : M'.getMem (X.at_ 0xe0) = 0x8888888888888888#64)
    (we8 : M'.getMem (X.at_ 0xe8) = 0xff00#64) (wf0 : M'.getMem (X.at_ 0xf0) = 0x2222222222222222#64)
    (r8 : r' .x8 = M.getMem X.cp) (r9 : r' .x9 = M.getMem (X.cp + 8#64))
    (r10 : r' .x10 = M.getMem (X.at_ 0x8) + 8#64) (r11 : r' .x11 = X.xp + 8#64) (hMk : Mk r') :
    I0At X 0 0 r' M' := by
  obtain ⟨hFr', hB'⟩ := keep_tail hs hFr hB hn (hW.mono fun a h => .inr h) hc h2
  have m8 : M'.getMem (X.at_ 0x8) = M.getMem (X.at_ 0x8) :=
    tmpW_slot hs (by norm_num) hW (by norm_num) (.inl (by norm_num))
  have hbt := bf_top hB hn
  simp only [GenF.Layouts.E.byteSize] at hbt
  have hv := coef_val hE hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnc
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, Nat.mul_zero, BitVec.add_zero] at hv
  refine ⟨hFr', ⟨hl, hn, hnc, hn, ⟨bB, hB'⟩, ?_, by rw [w28, m8], w30, by rw [w38, shl16 hncl], ?_, ?_, ?_, ?_,
    w58, w68, w70, w78, wc0, wc8, wd0, wd8, we0, we8, wf0⟩, ?_, ?_, ?_, ?_, hMk⟩
  · rw [m8, frobAt_zero, passes_zero]
    refine elist_keep hPt fun a h1 h2 => hW a fun ⟨o, _, ho, he⟩ => ?_
    simp only [List.length_map, GenF.Layouts.E.byteSize] at h2
    exact slot_ne hs (by omega) (a := a) (by unfold Ctx.n at hbt; omega) he.symm
  · rw [w60, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [w48, passes_zero]; simp only [e0, Model.limbs_zero, Model.eZero]
  · rw [w40, passes_zero]; simp only [e1, Model.limbs_zero, Model.eZero]
  · rw [w50]; simp
  · rw [r8, prodAt_zero]; exact hv.1
  · rw [r9, prodAt_zero]; exact hv.2
  · rw [r10, m8]; rfl
  · rw [r11]; rfl

-- the run from label 52 through the masks and coefficient 0's head, then the cut I0 named term by term
set_option maxHeartbeats 265000 in
set_option rv_sym.heap true in
theorem s2b (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k240 : ∀ r M, I0At X 0 0 r M → AtV p i Q ret top rest 240 r M)
    (k2014 : ∀ r M, XAt X r M → AtV p i Q ret top rest 2014 r M)
    (hd8 : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data)
    (r : Reg → Word) (M : MachineState) (hS52 : S52 X r M) : AtV p i Q ret top rest 104 r M := by
  have hs := hyp_spOk hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hsp := hs.2.1
  have hlo := hs.1
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hal := F.al
  have hx2 : X.regs .x2 = top := hE.1.1.2
  obtain ⟨hFr, hl, hn, ⟨bB, hB⟩, hPt, h8, h19, h9, h18, h20, h21, h22⟩ := hS52
  obtain ⟨-, -, -, hnl, hncl⟩ := hdr hE
  have hd8' : (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo, 0x8888888888888888#64) ∈ X.env.data := by
    rw [hL.d_c8_d07a1b83]; exact hd8
  have hdw : inWindow (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo) 8 = true := (hW.data_ok _ hd8').1
  have hda : (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo).toNat % 8 = 0 := (hW.data_ok _ hd8').2
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcode
  have hR := And.intro hFr.1 (And.intro h8 (And.intro h19 (And.intro h9 (And.intro h18 (And.intro h20
    (And.intro h21 h22))))))
  clear h8 h19 h9 h18 h20 h21 h22
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [2014, 226] with [hL]
  · -- no coefficients: X
    have hc0 := ofNat_inj (by omega) (by omega) hc
    exact k2014 _ _ ⟨⟨Tactic.rf_get_x2 .., hFr.2⟩, hl, hn, ⟨bB, hB⟩,
      by simp only [Tactic.rf_get_x8, hc0, passes_zero, e0, Model.limbs_zero, Model.eZero],
      by simp only [Tactic.rf_get_x19, hc0, passes_zero, e1, Model.limbs_zero, Model.eZero]⟩
  · exact hdw
  have hStM : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e56 : (X.sp + 56#64).toNat = X.sp.toNat + 56 := at_toNat hs (o := 0x38) (by norm_num)
  have hd88 : (M.setMem (X.sp + 56#64) (X.cp + BitVec.ofNat 64 X.nc <<< 4)).getMem
      (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo) = 0x8888888888888888#64 :=
    X.env.static_data _ (X.env.static_setMem_stack hStM (by rw [e56]; omega)) _ hd8'
  rw [hd88]
  have hnc : 0 < X.nc := Nat.pos_of_ne_zero fun h => hc (by rw [h])
  obtain ⟨hcb, hct, hc8, -⟩ := coef_win hE hnc
  have ec8 : (X.cp + 8#64).toNat = X.cp.toNat + 8 := toNat_add_ofNat (by omega)
  have hcw0 : inWindow X.cp 8 = true := inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
  have hcw8 : inWindow (X.cp + 8#64) 8 = true := inWindow_iff.2 (.inl ⟨by rw [ec8]; omega, by rw [ec8]; omega⟩)
  rv_symTH hp stop [240] with [hL]
  · exact hcw0
  · exact hcw8
  refine k240 _ _ (i0_of hs hE hFr hl hn hnc hncl hB hPt ?_ (by simp only [MachineState.code_setMem])
    (Tactic.rf_get_x2 ..) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · repeat refine FrameW.setMem ?_ (tmpW_at (by norm_num) (by norm_num))
    exact FrameW.refl _ _
  all_goals simp only [Ctx.at_]
  all_goals rv_mem
  all_goals rfl

end P0

open P0 in
/-- **Part P0**: from C0, to I0 at `(0, 0)`, X, EL at `0`, R, or the stops. -/
theorem p0_proof (hd8 : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data) :
    P0Goal env p i L n need := by
  intro X Q ret top rest hH k240 k2014 k2046 k2060 r M h0
  obtain ⟨rfl, rfl, hPre, g, hAt, hhi⟩ := h0
  have hx2 : X.regs .x2 = top := hH.2.2.1.1.1.2
  obtain ⟨ha8, hrd, -⟩ := hPre
  rcases hrd with h | ⟨hw, hloc⟩
  · simp [GenF.Layouts.RingWeight.byteSize] at h
  simp only [GenF.Layouts.RingWeight.byteSize] at hw hloc
  have ea : (X.regs .x10).toNat / 8 * 8 = (X.regs .x10).toNat := by omega
  have eb : ((X.regs .x10).toNat + 48 + 7) / 8 * 8 = (X.regs .x10).toNat + 48 := by omega
  rw [ea, eb, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.add_sub_cancel_left, inWindow_iff] at hw
  rw [ea, eb, hx2] at hloc
  exact s0 X Q ret top rest hH (s1 X Q ret top rest hH (by omega) hw fun r hr =>
    s2a X Q ret top rest hH (fun r M h => s2b X Q ret top rest hH k240 k2014 hd8 r M h) k2046 k2060 hAt hhi r hr)

end Rv64mc.ProofF.Whir.RingWeight

/-- info: 'Rv64mc.ProofF.Whir.RingWeight.p0_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.RingWeight.p0_proof
