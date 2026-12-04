/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.FH

  **H of `build_layout`** (`GH`, labels 127 to 161, 122 to 126): row `k`'s height, `max (log2_ceil rows[k])
  floor[k]` (the saturating decrement, the smear and the SWAR popcount: `log_zero`, `log_pos`), stored into the
  heights' buffer, to `HH` at row `k + 1` or, after the sixth row, `CH`.

  ## Main results

  * in `FH`: `row_at` (row `k` through a step's memory), `bufW_push`, `hts_get`, `headA`, `tail`
  * `gH`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.FE0
import Rv64mc.Proof.Multilinear.StackOffsetsW.Vals

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)
open Rv64mc.ProofF.Layout.Tables (sl getMem_sl_ne)
open Rv64mc.Proof.Multilinear.StackOffsetsW (log_zero log_pos)

namespace FH

variable {V : Ent} {L : Link} {need : Nat}

/-- **Row `j`** through a memory a step wrote from the entry: kept, in a window, aligned. -/
theorem row_at (hO : Ok V L need) {M : MachineState} (hF : FrameW (StepW V.env V.live (V.sp + 0x240#64)) V.m0 M)
    {j : Nat} (hj : j < 6) : (∃ h : j < V.rows.length, M.getMem (V.R0 .x13 + BitVec.ofNat 64 (8 * j)) = V.rows[j]) ∧
      inWindow (V.R0 .x13 + BitVec.ofNat 64 (8 * j)) 8 = true ∧
      (V.R0 .x13 + BitVec.ofNat 64 (8 * j)).toNat % 8 = 0 := by
  have hpre := hO.pre.1.2.2.2.1.1
  have hl : V.rows.length = 6 := hpre.2.1
  have hH := hO.fx.r0sp ▸ hpre.2.2.2.2.2.2.1
  rw [hl] at hH
  obtain ⟨he, hout, hiw⟩ := FE0.hdr_word hO (k := 8 * j) hH (by omega)
  have hfr := hO.fr
  have hss := V.env.stat_le_stack
  have hae := hO.fx.ctx.hae
  have htop : V.env.alloc.top = 0x78000000 := by rw [hae]; rfl
  have hwf := (hO.pre.2 : WindowsH V.env V.top V.m0).winFacts
  unfold WinFacts at hwf
  refine ⟨⟨by omega, ?_⟩, hiw, by rw [he]; have := hH.1; omega⟩
  rw [hF _ fun hw => ?_]
  · exact hpre.2.2.2.1.2 j (by omega)
  · rw [show V.sp + 0x240#64 = V.top from hO.fx.ctx.top] at hw
    rcases hH.2 with ⟨h1, -⟩ | ⟨c, hc, -, h1, h2⟩
    · rcases hw with h | h | h | ⟨-, h, -⟩
      · omega
      · exact h
      · omega
      · omega
    · obtain ⟨g0, hA0, -, -⟩ := hO.fx.ctx.hheap
      have hb := Frame.blk_bd hO.fx.ctx hA0 hc
      simp only [Hole.stop] at h2
      rcases hw with h | h | h | ⟨-, -, h⟩
      · omega
      · exact h
      · omega
      · exact h ⟨c, hc, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **A `usize` pushed into a buffer** of capacity `c` with room: the store at the end. -/
theorem bufW_push {M : MachineState} {ptr : Word} {c : Nat} {xs : List Nat} {bs : List Hole}
    (h : BufW 8 UEl M ptr c xs bs) (hl : xs.length < c) {v : Nat} (hv : v < 2 ^ 64) :
    BufW 8 UEl (M.setMem (ptr + BitVec.ofNat 64 (8 * xs.length)) (BitVec.ofNat 64 v)) ptr c (xs ++ [v]) bs := by
  obtain ⟨buf, ebs, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨buf, ebs ++ [[]], by simp; omega, h2, h3, h4, by simp [h5], fun i hi hi' => ?_, by simp [h7]⟩
  simp only [List.length_append, List.length_singleton] at hi hi'
  rcases Nat.lt_or_ge i xs.length with hi2 | hi2
  · have e : ptr + BitVec.ofNat 64 (8 * i) ≠ ptr + BitVec.ofNat 64 (8 * xs.length) := by
      intro he
      have := congrArg BitVec.toNat he
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
      omega
    obtain ⟨u1, u2, u3⟩ := h6 i hi2 (by omega)
    refine ⟨by rw [List.getElem_append_left hi2]; exact u1, ?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne e, List.getElem_append_left hi2]; exact u2
    · rw [List.getElem_append_left (by omega)]; exact u3
  · obtain rfl : i = xs.length := by omega
    refine ⟨by simpa using hv, ?_, by simp [h5]⟩
    rw [MachineState.getMem_setMem_eq]; simp

/-- Table `k`'s height. -/
theorem hts_get {rows : List Word} (hl : rows.length = 6) {k : Nat} (hk : k < 6) :
    (hts rows).take (k + 1) = (hts rows).take k ++
      [max (log2CeilRust (rows.getD k 0)) (tableLogFloorsRust.getD k 0)] := by
  have hlen : (hts rows).length = 6 := by simp [hts, hl, tableLogFloorsRust]
  rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
  simp only [Option.toList_some, List.append_cancel_left_eq, List.cons.injEq, and_true]
  simp only [hts, List.getElem_map, List.getElem_zip]
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp [tableLogFloorsRust]; omega)]

/-- Table `k`'s height as the code holds it in `t1` at label 122. -/
abbrev hv (rows : List Word) (k : Nat) : Word :=
  BitVec.ofNat 64 (max (log2CeilRust (rows.getD k 0)) (tableLogFloorsRust.getD k 0))

/-- **Label 122** at row `k`: `HH`, the height in `t1`. -/
def S122 (V : Ent) (D k : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  V.on HH D k r M g lv ∧ r .x6 = hv V.rows k

theorem log_le (w : Word) : log2CeilRust w ≤ 64 := by unfold log2CeilRust; omega

theorem floor_le (k : Nat) : tableLogFloorsRust.getD k 0 ≤ 9 := by
  unfold tableLogFloorsRust
  rcases k with _ | _ | _ | _ | _ | _ | k <;> simp

/-- The floor wins where it is at least the log. -/
theorem pick_ge {a b : Nat} (ha : a ≤ 64) (hb : b ≤ 9) (h : BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) :
    BitVec.ofNat 64 b = BitVec.ofNat 64 (max a b) := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h
  rw [Nat.max_eq_right h]

/-- The log wins where the floor is below it. -/
theorem pick_lt {a b : Nat} (ha : a ≤ 64) (hb : b ≤ 9) (h : BitVec.ofNat 64 b < BitVec.ofNat 64 a) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 (max a b) := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h
  rw [Nat.max_eq_left (by omega)]

set_option rv_sym.heap true in
/-- **Labels 127 to 161**: row `k`'s `log2_ceil` and its floor's maximum in `t1`, to label 122. -/
theorem headA (hO : Ok V L need) {D k : Nat} (kA : ∀ r M g lv, S122 V D k r M g lv → At V 244 r M) :
    From V (V.on HH D k) 254 := by
  intro r M g lv hH
  obtain ⟨hk, bh, hB, hF, hT, h17, h10, h5, h12, h11, h13, h14, h15, h16, h8, h20, f0, f1, f2, f3, f4, f5⟩ := id hH
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  obtain ⟨⟨hjl, hrow⟩, hiw, hal⟩ := row_at hO hB.frame hk
  have hfl : M.getMem (sl V.sp (384 + 8 * k)) = BitVec.ofNat 64 (tableLogFloorsRust.getD k 0) := by
    interval_cases k
    · exact f0
    · exact f1
    · exact f2
    · exact f3
    · exact f4
    · exact f5
  have hfw : inWindow (sl V.sp (384 + 8 * k)) 8 = true :=
    Frame.sl_win hO.fx.ctx (by show 384 + 8 * k + 8 ≤ 0x240; omega)
  have hfa : (sl V.sp (384 + 8 * k)).toNat % 8 = 0 :=
    Frame.sl_al hO.fx.ctx (by show 384 + 8 * k < 0x240; omega) (by omega)
  have hgd : V.rows.getD k 0 = V.rows[k] := List.getD_eq_getElem _ _ hjl
  have hk' : ∀ r', r' .x2 = V.sp → r' .x17 = V.R0 .x13 + BitVec.ofNat 64 (8 * k) →
      r' .x10 = sl V.sp (384 + 8 * k) → r' .x5 = M.getMem (sl V.sp 104) + BitVec.ofNat 64 (8 * k) →
      r' .x12 = M.getMem (sl V.sp 104) + 48#64 → r' .x11 = 64#64 → r' .x13 = 6148914691236517205#64 →
      r' .x14 = 3689348814741910323#64 → r' .x15 = 1085102592571150095#64 → r' .x16 = 72340172838076673#64 →
      r' .x8 = 8#64 → r' .x20 = 2684362760#64 → r' .x6 = hv V.rows k → At V 244 r' M :=
    fun r' e2 e17 e10 e5 e12 e11 e13 e14 e15 e16 e8 e20 e6 => kA r' M g lv ⟨⟨hk, bh, { hB with hsp := e2 }, hF, hT,
      e17, e10, e5, e12, e11, e13, e14, e15, e16, e8, e20, f0, f1, f2, f3, f4, f5⟩, e6⟩
  unfold At Frame.At at hk' ⊢
  have hR := And.intro h2 (And.intro h17 (And.intro h10 (And.intro h5 (And.intro h12 (And.intro h11
    (And.intro h13 (And.intro h14 (And.intro h15 (And.intro h16 (And.intro h8 h20))))))))))
  rv_introT hR
  rv_symTH hp stop [244] with [hL]
  · exact hiw
  · exact hfw
  · exact absurd hc (by simp)
  · have hz := log_zero hc_1
    rw [hrow, ← hgd] at hz
    refine hk' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x17 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x5 ..)
      (Tactic.rf_get_x12 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x13 ..) (Tactic.rf_get_x14 ..)
      (Tactic.rf_get_x15 ..) (Tactic.rf_get_x16 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x20 ..) ?_
    rw [Tactic.rf_get_x6 .., hfl]
    exact pick_ge (log_le _) (floor_le k) (by rw [← hz]; exact BitVec.le_def.2 (Nat.zero_le _))
  · exact hfw
  · have hX := log_pos (M.getMem (V.R0 .x13 + BitVec.ofNat 64 (8 * k)))
    have hc' : BitVec.ofNat 64 (tableLogFloorsRust.getD k 0) <
        BitVec.ofNat 64 (log2CeilRust (M.getMem (V.R0 .x13 + BitVec.ofNat 64 (8 * k)))) := by
      rw [← hfl, ← hX]; exact hc
    rw [hrow, ← hgd] at hc'
    refine hk' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x17 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x5 ..)
      (Tactic.rf_get_x12 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x13 ..) (Tactic.rf_get_x14 ..)
      (Tactic.rf_get_x15 ..) (Tactic.rf_get_x16 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x20 ..) ?_
    rw [Tactic.rf_get_x6 ..]
    refine hX.trans ?_
    rw [hrow, ← hgd]
    exact pick_lt (log_le _) (floor_le k) hc'
  · have hX := log_pos (M.getMem (V.R0 .x13 + BitVec.ofNat 64 (8 * k)))
    have hc' : BitVec.ofNat 64 (log2CeilRust (M.getMem (V.R0 .x13 + BitVec.ofNat 64 (8 * k)))) ≤
        BitVec.ofNat 64 (tableLogFloorsRust.getD k 0) := by
      rw [← hfl, ← hX]; exact hc
    rw [hrow, ← hgd] at hc'
    refine hk' _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x17 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x5 ..)
      (Tactic.rf_get_x12 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x13 ..) (Tactic.rf_get_x14 ..)
      (Tactic.rf_get_x15 ..) (Tactic.rf_get_x16 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x20 ..) ?_
    rw [Tactic.rf_get_x6 .., hfl]
    exact pick_ge (log_le _) (floor_le k) hc'

/-- A frame slot's cursor steps up by `8`. -/
theorem sl8 (sp : Word) (o k : Nat) : sl sp (o + 8 * k) + 8#64 = sl sp (o + 8 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- The heights' cursor reaches the buffer's end after the sixth row. -/
theorem end_iff (P : Word) {k : Nat} (hk : k < 6) :
    P + BitVec.ofNat 64 (8 * k) + 8#64 = P + 48#64 ↔ k + 1 = 6 := by
  rw [FE0.inc8, BitVec.add_right_inj]
  interval_cases k <;> decide

set_option rv_sym.heap true in
/-- **Labels 122 to 126**: the height stored into the heights' buffer, the cursors stepped, to row `k + 1` or `CH`. -/
theorem tail (hO : Ok V L need) {D k : Nat} (kN : k + 1 < 6 → From V (V.on HH D (k + 1)) 254)
    (kC : k + 1 = 6 → From V (V.on CH D) 362) : ∀ r M g lv, S122 V D k r M g lv → At V 244 r M := by
  intro r M g lv ⟨hH, h6⟩
  obtain ⟨hk, bh, hB, hF, hT, h17, h10, h5, h12, h11, h13, h14, h15, h16, h8, h20, f0, f1, f2, f3, f4, f5⟩ := id hH
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hcd := hB.code
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hcd
  have hT' := hT
  obtain ⟨buf, ebs, hlc, -, hpn, hbuf, hel, -, hbs⟩ := hT'
  obtain ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbz⟩ := hbuf
  · omega
  have hbB : b ∈ bh := by rw [hbs]; simp
  have hbl : b ∈ lv := hB.heap.2.1.symm.subset (List.mem_append_left _ hbB)
  have hbd := Frame.blk_bd hO.fx.ctx hB.heap.1 hbl
  have hal : 8 * 6 ≤ alignSize (8 * 6) := le_alignSize _
  have hae := hO.fx.ctx.hae
  have ea : (M.getMem (sl V.sp 104) + BitVec.ofNat 64 (8 * k)).toNat = (M.getMem (sl V.sp 104)).toNat + 8 * k :=
    toNat_add_ofNat (by omega)
  have hiw : inWindow (M.getMem (sl V.sp 104) + BitVec.ofNat 64 (8 * k)) 8 = true :=
    hWs.heapObj (by rw [ea]; omega) (by rw [ea, hae]; simp only [AllocEnv.image]; omega)
  have hlk : (List.take k (hts V.rows)).length = k := by
    rw [List.length_take]; simp [hts, hF.2.1, tableLogFloorsRust]; omega
  generalize hM' : M.setMem (M.getMem (sl V.sp 104) + BitVec.ofNat 64 (8 * k)) (hv V.rows k) = M'
  have hks : ∀ o, o < 0x240 → M'.getMem (sl V.sp o) = M.getMem (sl V.sp o) := fun o ho => by
    have := Frame.sl_toNat hO.fx.ctx (o := o) ho
    rw [← hM', MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [this, ea]; show ¬ _ = _; omega))]
  have hfw : FrameW (fun x => b.Mem x.toNat) M M' := by
    rw [← hM']; exact (FrameW.refl _ _).setMem (by simp only [Hole.Mem, Hole.stop]; omega)
  have hc' : M'.code = M.code := by rw [← hM']; simp
  have hF' : Fix V.sp V.R0 V.m0 V.rows M' := by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hF
    exact ⟨g1, g2, (hks 0x20 (by decide)).trans g3, (hks 0x30 (by decide)).trans g4,
      (hks 0x38 (by decide)).trans g5, (hks 0x48 (by decide)).trans g6, (hks 0x70 (by decide)).trans g7⟩
  have hT1 : Hts V.sp M' V.rows (k + 1) bh := by
    have := bufW_push hT (by omega) (v := max (log2CeilRust (V.rows.getD k 0)) (tableLogFloorsRust.getD k 0))
      (by have := log_le (V.rows.getD k 0); have := floor_le k; omega)
    rw [hlk, ← hts_get hF.2.1 hk] at this
    unfold Hts; rw [hks 0x68 (by decide), ← hM']; exact this
  have hN : k + 1 < 6 → ∀ r', r' .x2 = V.sp → r' .x17 = V.R0 .x13 + BitVec.ofNat 64 (8 * k) + 8#64 →
      r' .x10 = sl V.sp (384 + 8 * k) + 8#64 → r' .x5 = M.getMem (sl V.sp 104) + BitVec.ofNat 64 (8 * k) + 8#64 →
      r' .x12 = M.getMem (sl V.sp 104) + 48#64 → r' .x11 = r .x11 → r' .x13 = r .x13 → r' .x14 = r .x14 →
      r' .x15 = r .x15 → r' .x16 = r .x16 → r' .x8 = r .x8 → r' .x20 = r .x20 → At V 254 r' M' :=
    fun hk1 r' e2 e17 e10 e5 e12 e11 e13 e14 e15 e16 e8 e20 => kN hk1 r' M' g lv ⟨hk1, bh,
      Frame.base_storeB hO.fx.ctx hB hbB hfw hc' e2 trivial, hF', hT1,
      by rw [e17, FE0.inc8], by rw [e10, sl8], by rw [e5, FE0.inc8, hks 0x68 (by decide)],
      by rw [e12, hks 0x68 (by decide)], e11.trans h11, e13.trans h13, e14.trans h14, e15.trans h15,
      e16.trans h16, e8.trans h8, e20.trans h20, (hks _ (by decide)).trans f0, (hks _ (by decide)).trans f1,
      (hks _ (by decide)).trans f2, (hks _ (by decide)).trans f3, (hks _ (by decide)).trans f4,
      (hks _ (by decide)).trans f5⟩
  have hC : k + 1 = 6 → ∀ r', r' .x2 = V.sp → r' .x8 = r .x8 → r' .x20 = r .x20 → At V 362 r' M' := by
    intro hk1 r' e2 e8 e20
    obtain rfl : k = 5 := by omega
    exact kC hk1 r' M' g lv ⟨bh, ⟨by simpa using Frame.base_storeB hO.fx.ctx hB hbB hfw hc' e2 trivial, hF', hT1⟩,
      e8.trans h8, e20.trans h20⟩
  unfold At Frame.At at hN hC ⊢
  have hR := And.intro h2 (And.intro h17 (And.intro h10 (And.intro h5 (And.intro h12 h6))))
  rv_introT hR
  rv_symTH hp stop [254, 362] with [hL]
  · exact hiw
  · rw [ea]; have := hbd.2.2.2; omega
  · exact hWs.noCodeAt hiw (by decide)
  · rw [hM'] at *
    exact hC ((end_iff _ hk).1 hc) _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x20 ..)
  · rw [hM'] at *
    exact hN (by have := mt (end_iff _ hk).2 hc; omega) _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x17 ..)
      (Tactic.rf_get_x10 ..) (Tactic.rf_get_x5 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x11 ..)
      (Tactic.rf_get_x13 ..) (Tactic.rf_get_x14 ..) (Tactic.rf_get_x15 ..) (Tactic.rf_get_x16 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x20 ..)

end FH

/-- **H** (labels 127 to 161, 122 to 126). -/
theorem gH : GH := fun _ _ _ hO _ _ kN kC => FH.headA hO (FH.tail hO kN kC)

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gH
