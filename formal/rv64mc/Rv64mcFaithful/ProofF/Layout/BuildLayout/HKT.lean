/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.HKT

  **KT of `build_layout`** (`GKT`, labels 794 to 900): table `t`'s opcode, height and width read (labels 794 to
  805, `seg0`), `vec![height; width]` built (for a height that is not `0`: the allocation at 813 and the fill loop,
  `segN` with `LKT.fill`; for a height `0`: the allocation at 831 and `memset`, `segZ`), then the kappas' room test,
  `reserve`, copy and free (`LKT.segX`, `KKR.segR`, `KKE.segE`).

  ## Main results

  * in `HKT`: `KH`, `km_mono`, `km_regs`, `seg0`, `segN`, `segZ`, `segT`
  * `gKT`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.LKT
import Rv64mcFaithful.ProofF.Layout.BuildLayout.KKE
import Rv64mcFaithful.ProofF.Layout.BuildLayout.HUT
import Rv64mcFaithful.ProofF.Layout.BuildLayout.BMemset
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl tab getMem_sl_ne)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)

namespace HKT

variable {V : Ent} {L : Link} {need : Nat}

/-- **Table `t`'s fields read** (labels 806 and 824): `KT`'s facts, the height in `s4`, the width in `s7`, `8 w` in
`s8`, table `t`'s address in `s11`. -/
def KH (V : Ent) (D t : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  t < 6 ∧ ∃ bK, Post0 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D bK r M g lv ∧
    M.getMem (sl V.sp 0x1c0) = BitVec.ofNat 64 (kc t) ∧ M.getMem (sl V.sp 0x1c8) = r .x21 ∧
    BufW 8 UEl M (r .x21) (kc t) (kapE V.R0 V.m0 V.rows t) bK ∧
    r .x22 = BitVec.ofNat 64 (kapE V.R0 V.m0 V.rows t).length ∧ M.getMem (sl V.sp 0x1d0) = r .x22 ∧
    r .x20 = BitVec.ofNat 64 (htt V.rows t) ∧ r .x23 = BitVec.ofNat 64 (wd t) ∧
    r .x24 = BitVec.ofNat 64 (8 * wd t) ∧
    r .x27 = tP V.sp M t ∧ r .x8 = tP V.sp M 6 ∧ r .x9 = 0xa0001258#64 ∧
    (∀ i, i < 6 → (r .x9 + BitVec.ofNat 64 (8 * i), BitVec.ofNat 64 (tableWidthsRust.getD i 0)) ∈ V.env.data) ∧
    r .x18 = 0x7ffffffffffffff8#64 ∧ r .x26 = 0xa0002010#64

/-- **`KM` at a larger bound.** -/
theorem km_mono {D D' t c : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : KM V D t c r M g lv) (hD : D ≤ D') : KM V D' t c r M g lv := by
  obtain ⟨ht, bK, bt, hP, hr⟩ := h
  refine ⟨ht, bK, bt, ?_, hr⟩
  simpa using post0_trans (Bn := []) (r' := r) (M' := M) (D' := D') (g' := g) (lv' := lv) hP
    (fun B _ hB => by
      obtain ⟨h1, h2, h3, h4⟩ := hB.heap
      simpa using ({ hB with heap := ⟨h1, h2, fun b hb => ⟨(h3 b hb).1, (h3 b hb).2.trans (by omega)⟩,
        h4.trans (by omega)⟩ } : Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D' B r M g lv))
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)

/-- **`KM` at new registers** agreeing on the ones it states. -/
theorem km_regs {D t c : Nat} {r r' : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : KM V D t c r M g lv) (e2 : r' .x2 = r .x2) (e8 : r' .x8 = r .x8) (e9 : r' .x9 = r .x9)
    (e18 : r' .x18 = r .x18) (e19 : r' .x19 = r .x19) (e20 : r' .x20 = r .x20) (e21 : r' .x21 = r .x21)
    (e22 : r' .x22 = r .x22) (e23 : r' .x23 = r .x23) (e24 : r' .x24 = r .x24) (e25 : r' .x25 = r .x25)
    (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) : KM V D t c r' M g lv := by
  obtain ⟨ht, bK, bt, hP, hr⟩ := h
  obtain ⟨_, _, _, _, _, ⟨hB, -⟩, -⟩ := id hP
  refine ⟨ht, bK, bt, post0_regs hP (e2.trans hB.hsp), ?_⟩
  rw [e8, e9, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27]
  exact hr

set_option rv_sym.heap true in
/-- **Labels 794 to 805**: table `t`'s opcode (below `6`, so 1425 is not taken), its height `heights[opcode]` and
width `TABLE_WIDTHS[opcode]`, then the height test. -/
theorem seg0 (hO : Ok V L need) {D t : Nat}
    (k1 : ∀ r M g lv, KH V D t r M g lv → htt V.rows t ≠ 0 → At V 1612 r M)
    (k2 : ∀ r M g lv, KH V D t r M g lv → htt V.rows t = 0 → At V 1648 r M) :
    From V (V.on KT D t) 1588 := by
  intro r M g lv ⟨ht, bK, hP, h1c0, h1c8, hK, h22, h1d0, h10, h8, h9a, h9, h18, h26⟩
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hTl, -⟩ := id hP
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by have := hCx.spN; omega)
  have hin : ∀ c ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ bK), c ∈ lv := fun c hc =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hc)
  have hbT : ∀ b ∈ bT, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hbh : ∀ b ∈ bh, b ∈ lv := fun b hb => hin b (by simp [hb])
  obtain ⟨ho6, hwd, hw92⟩ := tab_facts.1 t ht
  obtain ⟨wo, lo, -, hop⟩ := HUT.op_at hWs hB.heap.1 hbT hTl ht
  have hl6 : V.rows.length = 6 := hF.2.1
  have hw92' : wd t ≤ 92 := hw92
  have hhl : ((hts V.rows).take 6).length = 6 := by simp [hts, hl6, tableLogFloorsRust]
  obtain ⟨-, whh, ahh, -⟩ := buf_acc hWs hH hB.heap.1 hbh (t := 8 * (tab t).opcode) (by omega)
  have hvh := bufU_get hH (show (tab t).opcode < ((hts V.rows).take 6).length by omega)
  have h40 : M.getMem (V.sp + 64#64) = 6#64 := hTl.2.2.1
  have hvh' : M.getMem (M.getMem (sl V.sp 104) + BitVec.ofNat 64 (8 * (tab t).opcode)) =
      BitVec.ofNat 64 (htt V.rows t) := by
    rw [hvh]; congr 1
    have : (tab t).opcode < (hts V.rows).length := by simp [hts, hl6, tableLogFloorsRust]; omega
    simp [htt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
  have eA : M.getMem (V.sp + 104#64) + M.getMem (tP V.sp M t + 72#64) <<< 3 =
      M.getMem (sl V.sp 104) + BitVec.ofNat 64 (8 * (tab t).opcode) := by
    rw [hop, shl3 _ (by omega)]
  have hd : (r .x9 + BitVec.ofNat 64 (8 * (tab t).opcode), BitVec.ofNat 64 (wd t)) ∈ V.env.data := by
    have := h9 _ ho6; rwa [hwd] at this
  have eW : M.getMem (tP V.sp M t + 72#64) <<< 3 + 2684359256#64 = r .x9 + BitVec.ofNat 64 (8 * (tab t).opcode) := by
    rw [hop, shl3 _ (by omega), h9a, BitVec.add_comm]
  have hval : M.getMem (r .x9 + BitVec.ofNat 64 (8 * (tab t).opcode)) = BitVec.ofNat 64 (wd t) :=
    V.env.static_data _ hB.static _ hd
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h10 (And.intro h9a h18))
  rv_introT hR
  rv_symTH hp stop [1612, 1648, 2850] with [hL]
  all_goals try (rw [h40, hop] at hc; simp only [BitVec.le_def, BitVec.toNat_ofNat] at hc; omega)
  · exact wo
  · rw [eA]; exact whh
  · rw [eA]; exact ahh (by omega)
  · rw [eW]; exact (hWs.data_ok _ hd).1
  · rw [eW]; exact (hWs.data_ok _ hd).2
  · rw [eA, hvh'] at hc
    refine k2 _ _ g lv ⟨ht, bK, post0_regs hP (Tactic.rf_get_x2 ..), h1c0, by rw [Tactic.rf_get_x21]; exact h1c8,
      by rw [Tactic.rf_get_x21]; exact hK, by rw [Tactic.rf_get_x22]; exact h22, by rw [Tactic.rf_get_x22]; exact h1d0,
      by rw [Tactic.rf_get_x20, eA, hvh'], by rw [Tactic.rf_get_x23, eW, hval],
      by rw [Tactic.rf_get_x24, eW, hval, shl3 _ (by omega)], Tactic.rf_get_x27 .., by rw [Tactic.rf_get_x8]; exact h8,
      Tactic.rf_get_x9 .., by rw [Tactic.rf_get_x9, ← h9a]; exact h9, Tactic.rf_get_x18 ..,
      by rw [Tactic.rf_get_x26]; exact h26⟩ ?_
    have := htt_le V.rows t
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    omega
  · rw [eA, hvh'] at hc
    refine k1 _ _ g lv ⟨ht, bK, post0_regs hP (Tactic.rf_get_x2 ..), h1c0, by rw [Tactic.rf_get_x21]; exact h1c8,
      by rw [Tactic.rf_get_x21]; exact hK, by rw [Tactic.rf_get_x22]; exact h22, by rw [Tactic.rf_get_x22]; exact h1d0,
      by rw [Tactic.rf_get_x20, eA, hvh'], by rw [Tactic.rf_get_x23, eW, hval],
      by rw [Tactic.rf_get_x24, eW, hval, shl3 _ (by omega)], Tactic.rf_get_x27 .., by rw [Tactic.rf_get_x8]; exact h8,
      Tactic.rf_get_x9 .., by rw [Tactic.rf_get_x9, ← h9a]; exact h9, Tactic.rf_get_x18 ..,
      by rw [Tactic.rf_get_x26]; exact h26⟩ ?_
    intro h0
    exact hc (by rw [h0])

set_option rv_sym.heap true in
/-- **Labels 806 to 823, 861 to 863** (a height that is not `0`): the overflow test (`8 w` small, so 1001 is not
taken), `w = 0` (not taken: `wd_two`), the buffer (`8 w` bytes, `allocate_first_fit` into `sp + 0x160`, `halt` on
`Err`, the part's stop), `used` raised, the fill loop's registers, to its head at word `0`. -/
theorem segN (hO : Ok V L need) {D t : Nat} (hS : Stops V (D + alignSize (8 * wd t)))
    (k : ∀ r M g lv, LKT.S864 V (D + alignSize (8 * wd t)) t 0 r M g lv → At V 1728 r M) :
    ∀ r M g lv, KH V D t r M g lv → At V 1612 r M := by
  intro r M g lv ⟨ht, bK, hP, h1c0, h1c8, hK, h22, h1d0, h20, h23, h24, h27, h8, h9a, h9, h18, h26⟩
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hAl := hO.fx.hA
  have hfr := hCx.fr
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hP
  have h2 := hB.hsp
  have hae := hCx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 352#64).toNat = V.sp.toNat + 0x160 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 360#64).toNat = (V.sp + 352#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 368#64).toNat = (V.sp + 352#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hf8 : M.getMem (sl V.sp 0xf8) = 2684362760#64 := hTl.2.2.2.2.2
  have hw92 : wd t ≤ 92 := (tab_facts.1 t ht).2.2
  have hw2 := LKT.wd_two t ht
  have hsz : (BitVec.ofNat 64 (8 * wd t)).toNat = 8 * wd t := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h18 (And.intro h20 (And.intro h23 (And.intro h24 h26))))
  rv_introT hR
  rv_symTH hp stop [1728, 2002, 1718] with [hL, hAl] using [ha, hH]
  · simp only [BitVec.lt_def, BitVec.toNat_ofNat] at hc; omega
  · have := congrArg BitVec.toNat hc; rw [hsz] at this; simp at this; omega
  · exact hB.static
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    rw [hsz]
    unfold Room at hr ⊢
    omega
  all_goals have e1 : MachineState.getMem m1 (V.sp + 248#64) = 2684362760#64 :=
    (Frame.site_keep hCx hret1_14 (o := 0x160) (o' := 0xf8) (by decide) (by decide) (by decide)).trans hf8
  all_goals rw [e1]
  all_goals try decide
  all_goals try exact hWs.noCodeAt_of_code hret1_17 (by decide) (by decide)
  obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
  have hq := hN.ptr (V.sp + 352#64) rfl
  have hD := hN.done (V.sp + 368#64) e16
  simp only [hsz, show (8#64 : Word).toNat = 8 from rfl] at hD
  subst hq
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have hst := V.env.static_setMem hret1_15 (a := 2684362760#64)
    (v := MachineState.getMem m1 2684362760#64 + MachineState.getMem m1 (V.sp + 368#64)) (by rw [eA]; omega)
  have hBm := fun B (hB0 : Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) =>
    (Frame.allocS hCx (o := 0x160) (by decide) (by decide) hB0 hret1_14 hD hst hret1_17 h2 trivial).1
  have hK0 := (Frame.allocS hCx (o := 0x160) (by decide) (by decide) hB hret1_14 hD hst hret1_17 h2 trivial).2
  have hal := le_alignSize (8 * wd t)
  have hhi := hD.hi
  generalize MachineState.setMem m1 2684362760#64
    (MachineState.getMem m1 2684362760#64 + MachineState.getMem m1 (V.sp + 368#64)) = Ma at hBm hK0 ⊢
  generalize MachineState.getMem m1 (V.sp + 352#64) = p at hBm hK0 hhi hal ⊢
  have hP1 := post0_trans (Bn := [⟨p.toNat, alignSize (8 * wd t)⟩]) hP (fun B _ hB0 => hBm B hB0)
    (fun o ho => by
      have ho' : o < 0x160 := by simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      exact hK0.1 o (show o < 0x240 by omega) (.inl ho'))
    (fun c hc _ y hy => hK0.2 c hc y hy)
  obtain ⟨-, hin⟩ := post0_blocks hP
  have e108 := hK0.1 0x108 (by decide) (.inl (by decide))
  refine k _ _ g' _ ⟨ht, by omega, bK, post0_regs hP1 (Tactic.rf_get_x2 ..),
    (hK0.1 0x1c0 (by decide) (.inr (by decide))).trans h1c0,
    (hK0.1 0x1c8 (by decide) (.inr (by decide))).trans (by rw [Tactic.rf_get_x21]; exact h1c8), ?_,
    by rw [Tactic.rf_get_x22]; exact h22, (hK0.1 0x1d0 (by decide) (.inr (by decide))).trans
      (by rw [Tactic.rf_get_x22]; exact h1d0), ?_, by rw [Tactic.rf_get_x10, Tactic.rf_get_x25]; simp,
    by rw [Tactic.rf_get_x11, Tactic.rf_get_x25], Tactic.rf_get_x20 .., Tactic.rf_get_x19 .., Tactic.rf_get_x23 ..,
    Tactic.rf_get_x24 .., ?_, ?_, by rw [Tactic.rf_get_x9]; exact h9a, by rw [Tactic.rf_get_x9]; exact h9,
    Tactic.rf_get_x18 .., Tactic.rf_get_x26 ..⟩
  · rw [Tactic.rf_get_x21]
    exact bufW_keep uEl_keep hK fun y ⟨c, hc, hm⟩ => hK0.2 c (hin c hc).1 y hm
  · rw [Tactic.rf_get_x25]
    exact ⟨[⟨p.toNat, alignSize (8 * wd t)⟩], [], by simp, by omega, by omega,
      .inr ⟨by omega, _, rfl, rfl, rfl⟩,
      rfl, fun k hk => absurd hk (by simp), by simp⟩
  · rw [Tactic.rf_get_x27, h27]; simp only [tP]; rw [e108]
  · rw [Tactic.rf_get_x8, h8]; simp only [tP]; rw [e108]

set_option rv_sym.heap true in
/-- **Labels 824 to 846** (a height `0`): the overflow test and `w = 0` (neither taken), the buffer (`8 w` bytes,
`allocate_first_fit` into `sp + 0x160`, `halt` on `Err`, the part's stop) zeroed by `memset`, `used` raised, `s4 = 6`,
to label 847 at `KM` (its `w` heights are the zeros). -/
theorem segZ (hO : Ok V L need) {D t : Nat} (hS : Stops V (D + alignSize (8 * wd t)))
    (k : ∀ r M g lv, KM V (D + alignSize (8 * wd t)) t (kc t) r M g lv → At V 1694 r M) :
    ∀ r M g lv, KH V D t r M g lv → htt V.rows t = 0 → At V 1648 r M := by
  intro r M g lv ⟨ht, bK, hP, h1c0, h1c8, hK, h22, h1d0, h20, h23, h24, h27, h8, h9a, h9, h18, h26⟩ hz
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hAl := hO.fx.hA
  have hfr := hCx.fr
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hP
  have h2 := hB.hsp
  have hae := hCx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  obtain ⟨nM, hms, hnM⟩ := hO.callees.memset
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 352#64).toNat = V.sp.toNat + 0x160 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 360#64).toNat = (V.sp + 352#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 368#64).toNat = (V.sp + 352#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hf8 : M.getMem (sl V.sp 0xf8) = 2684362760#64 := hTl.2.2.2.2.2
  have h48 : M.getMem (V.sp + 72#64) = 6#64 := hF.2.2.2.2.2.1
  have hw92 : wd t ≤ 92 := (tab_facts.1 t ht).2.2
  have hw2 := LKT.wd_two t ht
  have hsz : (BitVec.ofNat 64 (8 * wd t)).toNat = 8 * wd t := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h18 (And.intro h22 (And.intro h23 (And.intro h24 h26))))
  rv_introT hR
  rv_symTH hp stop [1694, 2002, 1788] with [hL, hAl] using [ha, hH, hms]
  · simp only [BitVec.lt_def, BitVec.toNat_ofNat] at hc; omega
  · have := congrArg BitVec.toNat hc; rw [hsz] at this; simp at this; omega
  · exact hB.static
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    rw [hsz]
    unfold Room at hr ⊢
    omega
  all_goals have e1 : MachineState.getMem m1 (V.sp + 248#64) = 2684362760#64 :=
    (Frame.site_keep hCx hret1_14 (o := 0x160) (o' := 0xf8) (by decide) (by decide) (by decide)).trans hf8
  all_goals try rw [e1]
  all_goals try decide
  all_goals try exact hWs.noCodeAt_of_code hret1_17 (by decide) (by decide)
  all_goals try (have hwf := hWs.winFacts; unfold WinFacts at hwf; rw [eA]; omega)
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 (by assumption)
    have hq := hN.ptr (V.sp + 352#64) rfl
    have hD := hN.done (V.sp + 368#64) e16
    simp only [hsz, show (8#64 : Word).toNat = 8 from rfl] at hD
    subst hq
    have hal := le_alignSize (8 * wd t)
    have hhi := hD.hi
    have hlo := hD.lo
    have ha8 := hD.al8
  · refine .inr (.inr ⟨?_, ?_⟩) <;> (try rw [hsz]) <;> omega
  rw [e1] at hret3_14 hret3_18
  simp only [hsz] at hret3_14 hret3_16
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have hf2 := memset_w (env := V.env) (s := 8 * wd t) (P := Frame.FW V.toEnt 0x160 0x160) ha8 hal hret3_14
  have hc3 : m3.code = M.code := by rw [hret3_18, MachineState.code_setMem, hret1_17]
  have hG := fun B (hB0 : Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) =>
    Frame.allocG hCx (lo := 0x20) (hi := 0x1d8) (o := 0x160) (w0 := 0x160) (w1 := 0x160) (r' := r)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hB0 hret1_14 hD hf2
      hret3_15 hc3 h2 trivial
  have hK0 := (hG _ hB).2
  have hs3 : ∀ o, o < 0x240 → ¬ (0x160 ≤ o ∧ o < 0x178) → MachineState.getMem m3 (sl V.sp o) =
      M.getMem (sl V.sp o) := fun o ho hn => hK0.1 o ho fun h => by rcases h with h | h <;> omega
  have hP1 := post0_trans (Bn := [⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize (8 * wd t)⟩]) hP
    (fun B _ hB0 => (hG B hB0).1)
    (fun o ho => by
      have ho' : o < 0x160 := by simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      exact hs3 o (by omega) (by omega))
    (fun c hc _ y hy => hK0.2 c hc y hy)
  obtain ⟨-, hin⟩ := post0_blocks hP
  have e108 := hs3 0x108 (by decide) (by decide)
  have s48 : MachineState.getMem m1 (V.sp + 72#64) = 6#64 :=
    (Frame.site_keep hCx hret1_14 (o := 0x160) (o' := 0x48) (by decide) (by decide) (by decide)).trans h48
  have hq64 : (MachineState.getMem m1 (V.sp + 352#64)).toNat + 8 * wd t < 2 ^ 64 := by omega
  refine k _ _ g' _ ⟨ht, bK, [⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize (8 * wd t)⟩],
    post0_regs hP1 (Tactic.rf_get_x2 ..), (hs3 0x1c0 (by decide) (by decide)).trans h1c0,
    (hs3 0x1c8 (by decide) (by decide)).trans (by rw [Tactic.rf_get_x21]; exact h1c8), ?_,
    Tactic.rf_get_x22 .., (hs3 0x1d0 (by decide) (by decide)).trans
      (by rw [Tactic.rf_get_x22]; exact h1d0.trans h22), ?_, Tactic.rf_get_x19 .., Tactic.rf_get_x23 ..,
    Tactic.rf_get_x24 .., ?_, ?_, by rw [Tactic.rf_get_x9]; exact h9a, by rw [Tactic.rf_get_x9]; exact h9,
    Tactic.rf_get_x18 .., Tactic.rf_get_x26 .., by rw [Tactic.rf_get_x20]; exact s48⟩
  · rw [Tactic.rf_get_x21]
    exact bufW_keep uEl_keep hK fun y ⟨c, hc, hm⟩ => hK0.2 c (hin c hc).1 y hm
  · rw [Tactic.rf_get_x25, hz]
    refine ⟨[⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize (8 * wd t)⟩], List.replicate (wd t) [],
      by simp, by omega, by omega, .inr ⟨by omega, _, rfl, rfl, rfl⟩, by simp, fun j hj _ => ?_, by simp⟩
    simp only [List.length_replicate] at hj
    simp only [UEl, List.getElem_replicate, and_true]
    exact ⟨by decide, zero_words ha8 hq64 (fun k hk => (hret3_16 k hk).trans (by decide)) (by omega) (by omega)⟩
  · rw [Tactic.rf_get_x27, h27]; simp only [tP]; rw [e108]
  · rw [Tactic.rf_get_x8, h8]; simp only [tP]; rw [e108]

set_option rv_sym.heap true in
/-- **Labels 847 to 849**: the kappas' room test after the zeroed buffer, to label 850 or 872 at `KM`. -/
theorem segT (hO : Ok V L need) {D t : Nat}
    (k1 : ∀ r M g lv, KM V D t (kc t) r M g lv → ¬ wd t ≤ kc t - (kapE V.R0 V.m0 V.rows t).length →
      At V 1700 r M)
    (k2 : ∀ r M g lv, KM V D t (kc (t + 1)) r M g lv → At V 1744 r M) :
    ∀ r M g lv, KM V D t (kc t) r M g lv → At V 1694 r M := by
  intro r M g lv hM
  obtain ⟨ht, bK, bt, hP, h1c0, h1c8, hK, h22, h1d0, hT, h19, h23, h24, h27, h8, h9a, h9, h18, h26, h20⟩ := id hM
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, -⟩, -⟩ := id hP
  have h2 := hB.hsp
  obtain ⟨-, -, hle, hc64, -⟩ := id hK
  have hw92 : wd t ≤ 92 := (tab_facts.1 t ht).2.2
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by have := hCx.spN; omega)
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have hR := And.intro h2 (And.intro h22 h23)
  unfold At Frame.At
  rv_introT hR
  rv_symTH hp stop [1700, 1744] with [hL]
  all_goals rw [show M.getMem (V.sp + 448#64) = _ from h1c0] at hc
  · refine k2 _ _ g lv ?_
    rw [LKT.kc_room V.rows V.R0 V.m0 ht
      (Classical.not_not.1 fun hn => BitVec.not_lt.2 hc ((LKT.room_lt hle hc64 (by omega)).2 hn))]
    exact km_regs hM ((Tactic.rf_get_x2 ..).trans h2.symm) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
      ((Tactic.rf_get_x22 ..).trans h22.symm) ((Tactic.rf_get_x23 ..).trans h23.symm) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
  · exact k1 _ _ g lv (km_regs hM ((Tactic.rf_get_x2 ..).trans h2.symm) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
      ((Tactic.rf_get_x22 ..).trans h22.symm) ((Tactic.rf_get_x23 ..).trans h23.symm) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)) ((LKT.room_lt hle hc64 (by omega)).1 hc)

end HKT

open HKT in
/-- **KT** (labels 794 to 900): table `t`'s fields, `vec![height; width]` (filled, or zeroed for a height `0`), the
kappas' `reserve` where they lack room, the copy and the free, to `KT` at `t + 1` or `KD`. -/
theorem gKT : GKT := by
  intro V L need hO D t hS kN kD
  have hE := KKE.segE hO (D := D + cKT t) kN kD
  have hlen := kap_length (V.R0 .x12).toNat (lgb (nbc V.m0 V.R0)) V.rows t
  have ec : D + cKT t = D + alignSize (8 * wd t) + rsvC 8 (kc t) (kapE V.R0 V.m0 V.rows t).length (wd t) := by
    simp only [kapE, hlen, cKT, Nat.add_assoc]
  have hS' : Stops V (D + alignSize (8 * wd t)) := Frame.stops_mono hS (by rw [ec]; omega)
  have k1 : ∀ r M g lv, KM V (D + alignSize (8 * wd t)) t (kc t) r M g lv →
      ¬ wd t ≤ kc t - (kapE V.R0 V.m0 V.rows t).length → At V 1700 r M :=
    KKR.segR hO (by rw [← ec]; exact hS) fun r M g lv h => hE r M g lv (by rw [ec]; exact h)
  have k2 : ∀ r M g lv, KM V (D + alignSize (8 * wd t)) t (kc (t + 1)) r M g lv → At V 1744 r M :=
    fun r M g lv h => hE r M g lv (km_mono h (by rw [ec]; omega))
  exact seg0 hO (fun r M g lv h _ => segN hO hS' (fun r M g lv h => LKT.fill hO (LKT.segX hO k1 k2) 0
      (by have := LKT.wd_two t h.1; omega) r M g lv h) r M g lv h)
    (fun r M g lv h hz => segZ hO hS' (segT hO k1 k2) r M g lv h hz)

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gKT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gKT
