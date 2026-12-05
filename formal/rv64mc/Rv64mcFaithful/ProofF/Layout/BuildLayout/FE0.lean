/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.FE0

  **E0 of `build_layout`** (`GE0`, labels 0 to 121): the prologue (`sp` lowered by `0x240`, `ra`, `s0` to `s11`
  saved, the rows' address at `sp + 0x70`), the guards (`log2_strict` of the bytecode's length through the de Bruijn
  table, `log_memory`'s range, each row at most `2^30`, `log_bytecode`'s range; `CEg` with code `1` or `15` where one
  fails, the Model's `none`), the slots `Fix` names and the floors, the frame invariant `Km`, the heights' buffer
  (`48` bytes, `allocate_first_fit` into `sp + 0x1c0`, `halt` on `Err`, the part's stop), its pointer at
  `sp + 0x68`, to `HH` at row `0`.

  ## Main definitions

  * `FE0.S15`, `FE0.S46`, `FE0.S54`, `FE0.S86`: the states at labels 15, 46 (the rows' loop head), 54 and 86

  ## Main results

  * in `FE0`: `errAt` (the guards' `Err` from a memory written only in the frame), `base0`, `seg0` to `seg3`, `loop`
  * `gE0`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.FCommon

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open Rv64mc.ProofF.Layout.Tables (sl getMem_sl_ne)

namespace FE0

/-- **After the saves** (label 15): `sp` lowered, the arguments in place, the saves and the rows' address stored. -/
def S15 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = V.sp ∧ r .x10 = V.R0 .x10 ∧ r .x11 = V.R0 .x11 ∧ r .x12 = V.R0 .x12 ∧ r .x13 = V.R0 .x13 ∧
    r .x14 = 6#64 ∧ Saved V.sp V.R0 M ∧ M.getMem (sl V.sp 0x70) = V.R0 .x13 ∧
    FrameW (Frame.FW V.toEnt 0x70 0x240) V.m0 M ∧ M.code = V.m0.code

variable {V : Ent} {L : Link} {need : Nat}

set_option rv_sym.heap true in
/-- **Labels 0 to 14**: the prologue. -/
theorem seg0 (hO : Ok V L need) (k : ∀ r M, S15 V r M → At V 30 r M) : At V 0 V.R0 V.m0 := by
  have hp := hO.fx.ctx.hp
  have hfr := hO.fr
  have h2 : V.R0 .x2 = V.sp + 576#64 := by
    rw [hO.fx.r0sp, hO.fx.hsp]; simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  have hpre := hO.pre.1.2.2.2.1.1
  have h14 : V.R0 .x14 = 6#64 := by rw [hpre.2.2.1, hpre.2.1]
  have hWs : WindowsH V.env V.top V.m0 := hO.pre.2
  unfold At Frame.At
  have hR := And.intro h2 h14
  rv_introT hR
  rv_symTH hp stop [30]
  refine k _ _ ⟨Tactic.rf_get_x2 .., Tactic.rf_get_x10 .., Tactic.rf_get_x11 .., Tactic.rf_get_x12 ..,
    Tactic.rf_get_x13 .., Tactic.rf_get_x14 .., ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (config := { decide := true }) (disch := decide) only [sl, getMem_sl_ne,
        MachineState.getMem_setMem_eq]
  · simp (config := { decide := true }) (disch := decide) only [sl, MachineState.getMem_setMem_eq]
  · repeat refine FrameW.setMem ?_ ?_
    all_goals first
      | exact FrameW.refl _ _
      | exact Frame.fw_sl hO.fx.ctx (by decide) (by decide) (by decide)
  · simp only [MachineState.code_setMem]


/-- **A word of a region the precondition places by `HdrH`**: its number, outside the frame, in a window. -/
theorem hdr_word (hO : Ok V L need) {a : Word} {n : Nat} (h : HdrH V.live [] V.top a.toNat n) {k : Nat}
    (hk : k + 8 ≤ n) : (a + BitVec.ofNat 64 k).toNat = a.toNat + k ∧
      (V.top.toNat ≤ a.toNat + k ∨ a.toNat + k + 8 ≤ 0x78000000) ∧ inWindow (a + BitVec.ofNat 64 k) 8 = true := by
  have hw := hO.pre.2
  have hf := hO.fr
  obtain ⟨g0, hA0, -, -⟩ := hO.fx.ctx.hheap
  have hn : a.toNat + n ≤ 0xc0000000 := by
    rcases h.2 with ⟨-, h3⟩ | ⟨c, hc, -, -, h3⟩
    · exact h3
    · have := Frame.blk_bd hO.fx.ctx hA0 hc; simp only [Hole.stop] at h3; omega
  have e : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := toNat_add_ofNat (by omega)
  refine ⟨e, ?_, ?_⟩
  · rcases h.2 with ⟨h1, -⟩ | ⟨c, hc, -, h1, h3⟩
    · exact .inl (by omega)
    · have := Frame.blk_bd hO.fx.ctx hA0 hc; simp only [Hole.stop] at h3; exact .inr (by omega)
  · rcases h.2 with ⟨h1, h3⟩ | ⟨c, hc, -, h1, h3⟩
    · exact hw.stackObj (by rw [e]; omega) (by rw [e]; omega)
    · have := Frame.blk_bd hO.fx.ctx hA0 hc
      simp only [Hole.stop] at h3
      have hae := hO.fx.ctx.hae
      exact hw.heapObj (by rw [e]; omega) (by rw [e, hae]; simp only [AllocEnv.image]; omega)

/-- A word outside the frame below the entry's `sp` is kept by stores into the frame. -/
theorem keep_out (hO : Ok V L need) {lo hi : Nat} {M : MachineState} (hfw : FrameW (Frame.FW V.toEnt lo hi) V.m0 M)
    (hhi : hi ≤ 0x240) {a : Word} (ha : V.top.toNat ≤ a.toNat ∨ a.toNat + 8 ≤ 0x78000000) :
    M.getMem a = V.m0.getMem a := by
  have hf := hO.fr
  refine hfw a fun hw => ?_
  unfold Frame.FW at hw
  rcases ha with ha | ha <;> omega

/-- **The guards' `Err`** from a memory written only in the frame: the code in `a1`, the Model's `none`. -/
theorem errAt (hO : Ok V L need) (kE : From V (V.on CEg) 326) {r : Reg → Word} {M : MachineState}
    (hfw : FrameW (Frame.FW V.toEnt 0x70 0x240) V.m0 M) (hcd : M.code = V.m0.code) (hsv : Saved V.sp V.R0 M)
    (h2 : r .x2 = V.sp) (h10 : r .x10 = V.R0 .x10) (h11 : (r .x11).toNat < errVariants)
    (hn : buildLayoutRust (nbc V.m0 V.R0) (V.R0 .x12) V.rows = none) : At V 326 r M := by
  have hf := hO.fr
  have hlay := V.env.layout
  obtain ⟨g0, hA0, -, hτ0⟩ := hO.fx.ctx.hheap
  have hFW : ∀ a : Word, Frame.FW V.toEnt 0x70 0x240 a → V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat :=
    fun a hw => by unfold Frame.FW at hw; omega
  refine kE r M g0 V.live ⟨h2, hsv, h10, h11, ⟨Drop.VecVecForm.allocAt_above hA0 fun a ha => hfw a fun hw => by
      have := hFW a hw; omega, List.Perm.refl _, fun b hb => absurd hb List.not_mem_nil, by omega⟩,
    hfw.mono fun a hw => StepW.stack (hFW a hw).1 (by
      have := hFW a hw
      rw [show V.sp + 0x240#64 = V.top by rw [hO.fx.ctx.top.symm]]; omega),
    V.env.static_frameW hO.pre.1.2.2.1 hfw fun a hw => by have := hFW a hw; omega, hcd, hn⟩

/-- **The rows' loop head** (label 46) after `j` rows: the log of the bytecode's length in `a3`, `log_memory` in
range, the rows before `j` at most `2^30`; the rows' cursor `a7`, the bytes left `a6`. -/
def S46 (V : Ent) (j : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  j < 6 ∧ r .x2 = V.sp ∧ r .x10 = V.R0 .x10 ∧ r .x11 = V.R0 .x11 ∧ r .x12 = V.R0 .x12 ∧ r .x14 = 6#64 ∧
    r .x15 = 1073741825#64 ∧ r .x16 = BitVec.ofNat 64 (48 - 8 * j) ∧ r .x17 = V.R0 .x13 + BitVec.ofNat 64 (8 * j) ∧
    r .x6 = 48#64 ∧ Saved V.sp V.R0 M ∧ M.getMem (sl V.sp 0x70) = V.R0 .x13 ∧
    FrameW (Frame.FW V.toEnt 0x70 0x240) V.m0 M ∧ M.code = V.m0.code ∧
    (∃ lg, log2StrictRust (BitVec.ofNat 64 (nbc V.m0 V.R0)) = some lg ∧ lg < 64 ∧ r .x13 = BitVec.ofNat 64 lg) ∧
    1#64 ≤ V.R0 .x12 ∧ V.R0 .x12 ≤ 30#64 ∧ ∀ t (ht : t < V.rows.length), t < j → V.rows[t] ≤ 1073741824#64

/-- The static data kept by stores into the frame. -/
theorem static_of (hO : Ok V L need) {lo hi : Nat} {M : MachineState}
    (hfw : FrameW (Frame.FW V.toEnt lo hi) V.m0 M) : V.env.Static M := by
  have hf := hO.fr
  have hlay := V.env.layout
  exact V.env.static_frameW hO.pre.1.2.2.1 hfw fun a hw => by unfold Frame.FW at hw; omega

/-- **The de Bruijn table's base** `B`: its aligned words `dtW` from `B - 3`, aligned and low in the windows, and every
byte of the table's first 64 in a window. -/
theorem dt_facts (hO : Ok V L need) :
    (L.d_c69_18e75470.hi + L.d_c69_18e75470.lo - 3#64).toNat % 8 = 0 ∧
      (L.d_c69_18e75470.hi + L.d_c69_18e75470.lo - 3#64).toNat + 72 < 2 ^ 64 ∧
      3 ≤ (L.d_c69_18e75470.hi + L.d_c69_18e75470.lo).toNat ∧
      ∀ x : Word, inWindow (L.d_c69_18e75470.hi + L.d_c69_18e75470.lo + x >>> 58) 1 = true := by
  have hWs : WindowsH V.env V.top V.m0 := hO.pre.2
  have hD := hO.fx.dDT
  generalize L.d_c69_18e75470.hi + L.d_c69_18e75470.lo = B at hD ⊢
  have h0 := hWs.data_ok _ (hD 0 (by decide))
  simp only [Nat.mul_zero, BitVec.add_zero] at h0
  have hB := inWindow_iff.1 h0.1
  have hA : (B - 3#64).toNat = B.toNat - 3 ∧ 3 ≤ B.toNat := by
    rw [BitVec.toNat_sub] at hB ⊢; have := B.isLt; simp only [show (3#64 : Word).toNat = 3 from rfl] at hB ⊢; omega
  refine ⟨h0.2, by omega, hA.2, fun x => ?_⟩
  have hx : (x >>> 58).toNat < 64 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := x.isLt; omega
  have hk : ((x >>> 58).toNat + 3) / 8 < dtW.length := by simp [dtW]; omega
  have hq := hD _ hk
  have e1 : (B - 3#64 + BitVec.ofNat 64 (8 * (((x >>> 58).toNat + 3) / 8))).toNat =
      B.toNat - 3 + 8 * (((x >>> 58).toNat + 3) / 8) := by
    rw [toNat_add_ofNat (by omega), hA.1]
  have e2 : (B + x >>> 58).toNat = B.toNat + (x >>> 58).toNat := by
    rw [BitVec.toNat_add]; omega
  exact hWs.dataSub hq (by simp only; rw [e1, e2]; omega) (by simp only; rw [e1, e2]; omega)

set_option rv_sym.heap true in
/-- **Labels 15 to 45**: `log2_strict` of the bytecode's length (`Err` code `1` where it fails), `log_memory`'s
range (`Err` code `15`), to the rows' loop at row `0`. -/
theorem seg1 (hO : Ok V L need) (kE : From V (V.on CEg) 326) (k : ∀ r M, S46 V 0 r M → At V 92 r M)
    (r : Reg → Word) (M : MachineState) (hS : S15 V r M) : At V 30 r M := by
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  obtain ⟨h2, h10, h11, h12, h13, h14, hsv, h70, hfw, hcd⟩ := hS
  have hWs : WindowsH V.env V.top V.m0 := hO.pre.2
  have hpre := hO.pre.1.2.2.2.1.1
  obtain ⟨he, hout, hiw⟩ := hdr_word hO (k := 24) (hO.fx.r0sp ▸ hpre.2.2.2.2.2.1) (by decide)
  have hw : M.getMem (V.R0 .x11 + 24#64) = BitVec.ofNat 64 (nbc V.m0 V.R0) := by
    rw [keep_out hO hfw (by decide) (by rw [he]; exact hout)]
    simp [nbc, bytecodeLenAt]
  have hd8 := hO.fx.dDB 0 (by decide)
  have hd8w := hWs.data_ok _ hd8
  simp only [Nat.mul_zero, BitVec.add_zero] at hd8w hd8
  obtain ⟨hd8i, hd8a⟩ := hd8w
  have hst := static_of hO hfw
  have hmul : M.getMem (L.d_c8_14ca7de5.hi + L.d_c8_14ca7de5.lo) = 0x0218a392cd3d5dbf#64 :=
    V.env.static_data M hst _ hd8
  obtain ⟨hta, htn, ht3, htw⟩ := dt_facts hO
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h10 (And.intro h11 (And.intro h12 (And.intro h13 h14))))
  rv_introT hR
  rv_symTH hp stop [326, 92] with [hL]
  · exact hiw
  · rw [hw] at hc
    exact errAt hO kE hfw hcd hsv (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) (by rw [Tactic.rf_get_x11 ..]; decide)
      (bl_none fun ⟨_, hl, _⟩ => by rw [pow_none (BitVec.not_lt.2 hc)] at hl; cases hl)
  · rw [hc_2] at hc_1; exact absurd hc_1 (by decide)
  · rw [hc_2] at hc_1; exact absurd hc_1 (by decide)
  · exact hd8i
  · exact htw _
  · rw [hw] at hc_1
    obtain ⟨lg, hlg, hwe, hl⟩ := pow_some hc_1
    refine k _ _ ⟨by decide, Tactic.rf_get_x2 .., Tactic.rf_get_x10 .., Tactic.rf_get_x11 .., Tactic.rf_get_x12 ..,
      Tactic.rf_get_x14 .., Tactic.rf_get_x15 .., Tactic.rf_get_x16 .., ?_, Tactic.rf_get_x6 .., hsv, h70, hfw, hcd,
      ⟨lg, hl, hlg, ?_⟩, ((lm_iff _).1 hc_3).1, ((lm_iff _).1 hc_3).2, fun t _ ht => absurd ht (by omega)⟩
    · rw [Tactic.rf_get_x17 ..]; simp only [sl] at h70; rw [h70]; simp
    · rw [Tactic.rf_get_x13 .., hw, hwe]; exact debruijn hst hO.fx.dDT hta htn ht3 hmul hlg
  · exact errAt hO kE hfw hcd hsv (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) (by rw [Tactic.rf_get_x11 ..]; decide)
      (bl_none fun ⟨_, _, h1, h2', _⟩ => absurd ((lm_iff _).2 ⟨h1, h2'⟩) (BitVec.not_le.2 hc))

/-- **The guards passed** (label 54): `log_bytecode` in `a5`, the rows' bytes `t1 = 48`, `a3 = 31`. -/
def S54 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = V.sp ∧ r .x10 = V.R0 .x10 ∧ r .x11 = V.R0 .x11 ∧ r .x12 = V.R0 .x12 ∧ r .x14 = 6#64 ∧ r .x6 = 48#64 ∧
    r .x15 = BitVec.ofNat 64 (lgb (nbc V.m0 V.R0)) ∧ Saved V.sp V.R0 M ∧ M.getMem (sl V.sp 0x70) = V.R0 .x13 ∧
    FrameW (Frame.FW V.toEnt 0x70 0x240) V.m0 M ∧ M.code = V.m0.code ∧ Guards (nbc V.m0 V.R0) (V.R0 .x12) V.rows

/-- **Row `j`** read through a memory written only in the frame. -/
theorem row_get (hO : Ok V L need) {M : MachineState} (hfw : FrameW (Frame.FW V.toEnt 0x70 0x240) V.m0 M) {j : Nat}
    (hj : j < 6) : (∃ h : j < V.rows.length, M.getMem (V.R0 .x13 + BitVec.ofNat 64 (8 * j)) = V.rows[j]) ∧
      inWindow (V.R0 .x13 + BitVec.ofNat 64 (8 * j)) 8 = true ∧
      (V.R0 .x13 + BitVec.ofNat 64 (8 * j)).toNat % 8 = 0 := by
  have hpre := hO.pre.1.2.2.2.1.1
  have hl : V.rows.length = 6 := hpre.2.1
  have hH := hO.fx.r0sp ▸ hpre.2.2.2.2.2.2.1
  rw [hl] at hH
  obtain ⟨he, hout, hiw⟩ := hdr_word hO (k := 8 * j) hH (by omega)
  refine ⟨⟨by omega, ?_⟩, hiw, by rw [he]; have := hH.1; omega⟩
  rw [keep_out hO hfw (by decide) (by rw [he]; exact hout)]
  exact hpre.2.2.2.1.2 j (by omega)

/-- The guards bound every row by `2^30`. -/
theorem guard_row {n : Nat} {lm : Word} {rows : List Word} (h : Guards n lm rows) {j : Nat} (hj : j < rows.length) :
    rows[j] ≤ 1073741824#64 := by
  obtain ⟨_, _, _, _, ha, _⟩ := h
  have := List.all_eq_true.1 ha _ (List.getElem_mem hj)
  simpa using this

/-- The rows' byte count steps down by `8`. -/
theorem dec8 {j : Nat} (hj : j + 1 < 6) :
    BitVec.ofNat 64 (48 - 8 * j) + 18446744073709551608#64 = BitVec.ofNat 64 (48 - 8 * (j + 1)) := by
  have : j < 5 := by omega
  interval_cases j <;> decide

/-- The rows' byte count reaches `0` only after the last row. -/
theorem last8 {j : Nat} (hj : j < 6) (h : BitVec.ofNat 64 (48 - 8 * j) + 18446744073709551608#64 = 0#64) :
    j = 5 := by
  interval_cases j <;> first | rfl | exact absurd h (by decide)

/-- The rows' cursor steps up by `8`. -/
theorem inc8 (a : Word) (j : Nat) :
    a + BitVec.ofNat 64 (8 * j) + 8#64 = a + BitVec.ofNat 64 (8 * (j + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- A word below `2^30 + 1` is at most `2^30`. -/
theorem le_row {x : Word} (h : x < 1073741825#64) : x ≤ 1073741824#64 := by
  rw [BitVec.lt_def] at h; rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat] at h ⊢; omega

/-- Rows each at most `2^30` pass the guards' test. -/
theorem rows_all {rows : List Word} (h : ∀ t (ht : t < rows.length), rows[t] ≤ 1073741824#64) :
    (rows.all fun r => r ≤ 1#64 <<< 30) = true := by
  refine List.all_eq_true.2 fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hx
  simpa using h t ht

/-- `log - 4` as the code computes it is `lgb`. -/
theorem lgb_eq {n lg : Nat} (hl : log2StrictRust (BitVec.ofNat 64 n) = some lg) (hlg : lg < 64) (h4 : 4 ≤ lg) :
    BitVec.ofNat 64 lg + 18446744073709551612#64 = BitVec.ofNat 64 (lgb n) := by
  have e : lgb n = lg - 4 := by simp only [lgb, hl, Option.getD_some]
  rw [e]
  have e1 : (BitVec.ofNat 64 lg).toNat = lg := by rw [BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, e1, show (18446744073709551612#64 : Word).toNat = 18446744073709551612 from rfl,
    show lg + 18446744073709551612 = (lg - 4) + 2 ^ 64 by omega, Nat.add_mod_right, BitVec.toNat_ofNat]

set_option rv_sym.heap true in
/-- **The rows' loop** (labels 46 to 53): each row at most `2^30` (`Err` code `15` past it), then `log_bytecode`'s
range (`Err` code `15`), to label 54. -/
theorem loop (hO : Ok V L need) (kE : From V (V.on CEg) 326) (k : ∀ r M, S54 V r M → At V 108 r M) :
    ∀ j, j < 6 → ∀ r M, S46 V j r M → At V 92 r M := by
  refine down 6 fun j hj ih r M hS => ?_
  have hl6 : V.rows.length = 6 := hO.pre.1.2.2.2.1.1.2.1
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  obtain ⟨-, h2, h10, h11, h12, h14, h15, h16, h17, h6, hsv, h70, hfw, hcd, ⟨lg, hl, hlg, h13⟩, hm1, hm2, hok⟩ := hS
  obtain ⟨⟨hjl, hrow⟩, hiw, hal⟩ := row_get hO hfw hj
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h10 (And.intro h11 (And.intro h12 (And.intro h13 (And.intro h14
    (And.intro h15 (And.intro h16 (And.intro h17 h6))))))))
  rv_introT hR
  rv_symTH hp stop [326, 92, 108] with [hL]
  · exact hiw
  · exact errAt hO kE hfw hcd hsv (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) (by rw [Tactic.rf_get_x11 ..]; decide)
      (bl_none fun hG => by
        have h1 := guard_row hG hjl
        rw [hrow] at hc
        rw [BitVec.le_def] at hc h1; simp only [BitVec.toNat_ofNat] at hc h1; omega)
  · have hj1 : j + 1 < 6 := by
      by_contra hn
      exact hc (by have : j = 5 := by omega
                   subst this; decide)
    refine ih hj1 _ _ ⟨hj1, Tactic.rf_get_x2 .., Tactic.rf_get_x10 .., Tactic.rf_get_x11 .., Tactic.rf_get_x12 ..,
      Tactic.rf_get_x14 .., Tactic.rf_get_x15 .., by rw [Tactic.rf_get_x16 ..]; exact dec8 hj1,
      by rw [Tactic.rf_get_x17 ..]; exact inc8 _ _, Tactic.rf_get_x6 .., hsv, h70, hfw, hcd,
      ⟨lg, hl, hlg, Tactic.rf_get_x13 ..⟩, hm1, hm2, fun t ht htj => ?_⟩
    rcases Nat.lt_or_ge t j with h | h
    · exact hok t ht h
    · obtain rfl : t = j := by omega
      rw [← hrow]; exact le_row hc_1
  · have hj5 := last8 hj hc_2
    exact errAt hO kE hfw hcd hsv (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) (by rw [Tactic.rf_get_x11 ..]; decide)
      (bl_none fun ⟨L', hL', _, _, _, h4, h34⟩ => by
        rw [hl] at hL'; cases hL'
        exact absurd ((lb_iff hlg).2 ⟨h4, h34⟩) (BitVec.not_lt.2 hc))
  · have hj5 := last8 hj hc_2
    obtain ⟨h4, h34⟩ := (lb_iff hlg).1 hc
    refine k _ _ ⟨Tactic.rf_get_x2 .., Tactic.rf_get_x10 .., Tactic.rf_get_x11 .., Tactic.rf_get_x12 ..,
      Tactic.rf_get_x14 .., Tactic.rf_get_x6 .., by rw [Tactic.rf_get_x15 ..]; exact lgb_eq hl hlg h4, hsv, h70, hfw,
      hcd, ⟨lg, hl, hm1, hm2, rows_all fun t ht => ?_, h4, h34⟩⟩
    rcases Nat.lt_or_ge t j with h | h
    · exact hok t ht h
    · obtain rfl : t = j := by omega
      rw [← hrow]; exact le_row hc_1

/-- **Before the heights' allocation** (label 86): `BaseG` at the bound `0` with no block, `Fix`, the floors;
`s1 = 48` (the buffer's bytes), `s0 = 8`, the allocator's static in `s4`. -/
def S86 (V : Ent) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ 0 [] r M g lv ∧ Fix V.sp V.R0 V.m0 V.rows M ∧
    r .x9 = 48#64 ∧ r .x8 = 8#64 ∧ r .x20 = 0xa0002008#64 ∧
    M.getMem (sl V.sp 0x180) = 0#64 ∧ M.getMem (sl V.sp 0x188) = 0#64 ∧ M.getMem (sl V.sp 0x190) = 0#64 ∧
    M.getMem (sl V.sp 0x198) = 0#64 ∧ M.getMem (sl V.sp 0x1a0) = 0#64 ∧ M.getMem (sl V.sp 0x1a8) = 9#64

/-- **`BaseG` at the bound `0`** after stores into the frame above `sp + 8`, `Km` written. -/
theorem base0 (hO : Ok V L need) {M : MachineState} (hf : FrameW (Frame.FW V.toEnt 0x8 0x240) V.m0 M)
    (hc : M.code = V.m0.code) (hk : Km V.sp V.R0 M) {r : Reg → Word} (h2 : r .x2 = V.sp) {P : Prop}
    (k : ∀ g, Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ 0 [] r M g V.live → P) : P := by
  have hfr := hO.fr
  have hlay := V.env.layout
  obtain ⟨g0, hA0, -, hτ0⟩ := hO.fx.ctx.hheap
  have hFW : ∀ a : Word, Frame.FW V.toEnt 0x8 0x240 a → V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat :=
    fun a hw => by unfold Frame.FW at hw; omega
  exact k g0 ⟨h2, hk, trivial, ⟨Drop.VecVecForm.allocAt_above hA0 fun a ha => hf a fun hw => by
      have := hFW a hw; omega, List.Perm.refl _, fun b hb => absurd hb List.not_mem_nil, by omega⟩,
    hf.mono fun a hw => StepW.stack (hFW a hw).1 (by
      have := hFW a hw
      rw [show V.sp + BitVec.ofNat 64 0x240 = V.top by rw [hO.fx.ctx.top.symm]]; omega),
    V.env.static_frameW hO.pre.1.2.2.1 hf fun a hw => by have := hFW a hw; omega, hc⟩

set_option rv_sym.heap true in
/-- **Labels 54 to 85**: the guards' values and the floors into the frame, the frame invariant written, to label
86. -/
theorem seg2 (hO : Ok V L need) (k : ∀ r M g lv, S86 V r M g lv → At V 172 r M) (r : Reg → Word)
    (M : MachineState) (hS : S54 V r M) : At V 108 r M := by
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hAl := hO.fx.hA
  have hfr := hO.fr
  obtain ⟨h2, h10, h11, h12, h14, h6, h15, hsv, h70, hfw, hcd, hG⟩ := hS
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hcd
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h10 (And.intro h11 (And.intro h12 (And.intro h14 (And.intro h6 h15)))))
  rv_introT hR
  rv_symTH hp stop [172] with [hL, hAl]
  have hsv' := hsv
  unfold Saved at hsv'
  simp only [sl] at hsv' h70
  refine base0 hO ?_ ?_ ?_ (Tactic.rf_get_x2 ..) fun g hB => k _ _ g V.live ⟨hB, ⟨hG, hO.pre.1.2.2.2.1.1.2.1, ?_, ?_,
    ?_, ?_, ?_⟩, Tactic.rf_get_x9 .., Tactic.rf_get_x8 .., by rw [Tactic.rf_get_x20 .., hAl], ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 3
  all_goals try (simp (config := { decide := true }) (disch := decide) only [sl, getMem_sl_ne,
        MachineState.getMem_setMem_eq, h70]; done)
  · repeat refine FrameW.setMem ?_ ?_
    all_goals first
      | exact hfw.mono fun a h => by unfold Frame.FW at *; omega
      | exact Frame.fw_sl hO.fx.ctx (by decide) (by decide) (by decide)
  · simp only [MachineState.code_setMem, hcd]
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp (config := { decide := true }) (disch := decide) only [sl, getMem_sl_ne,
        MachineState.getMem_setMem_eq, hsv'.1, hsv'.2.1, hsv'.2.2.1, hsv'.2.2.2.1, hsv'.2.2.2.2.1,
        hsv'.2.2.2.2.2.1, hsv'.2.2.2.2.2.2.1, hsv'.2.2.2.2.2.2.2.1, hsv'.2.2.2.2.2.2.2.2.1,
        hsv'.2.2.2.2.2.2.2.2.2.1, hsv'.2.2.2.2.2.2.2.2.2.2.1, hsv'.2.2.2.2.2.2.2.2.2.2.2.1,
        hsv'.2.2.2.2.2.2.2.2.2.2.2.2]

set_option rv_sym.heap true in
/-- **Labels 86 to 121**: the heights' buffer (`48` bytes, `allocate_first_fit` into `sp + 0x1c0`, `halt` on
`Err`, the part's stop), `used` raised, its pointer at `sp + 0x68`, the popcount's masks, to `HH` at row `0`. -/
theorem seg3 (hO : Ok V L need) (hS : Stops V cE0) (kH : From V (V.on HH cE0 0) 254) (r : Reg → Word)
    (M : MachineState) (g : LHeap) (lv : List Hole) (hC : S86 V r M g lv) : At V 172 r M := by
  obtain ⟨hB, hF, h9, h8, h20, f0, f1, f2, f3, f4, f5⟩ := hC
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hAl := hO.fx.hA
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.ctx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 448#64).toNat = V.sp.toNat + 0x1c0 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 456#64).toNat = (V.sp + 448#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 464#64).toNat = (V.sp + 448#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h9 (And.intro h8 h20))
  rv_introT hR
  rv_symTH hp stop [254] with [hL, hAl] using [ha, hH]
  · exact hB.static
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    have hR := galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn
    rw [show (48#64 : Word).toNat = 48 from rfl, Nat.add_zero] at hR
    exact hS fr st r' m' ⟨h10, hR⟩ hacc
  · obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 448#64) rfl
    have hD := hN.done (V.sp + 464#64) e16
    simp only [show (48#64 : Word).toNat = 48 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have hst := V.env.static_setMem hret1_15 (a := 2684362760#64)
      (v := MachineState.getMem m1 2684362760#64 + MachineState.getMem m1 (V.sp + 464#64)) (by rw [eA]; omega)
    obtain ⟨hB', hK⟩ := Frame.allocS hO.fx.ctx (o := 0x1c0) (by decide) (by decide) hB hret1_14 hD hst hret1_17
      (r' := r) h2 trivial
    rw [Nat.zero_add, List.nil_append] at hB'
    have hA8 : (2684362760#64 : Word).toNat < V.sp.toNat := by rw [eA]; omega
    have hs : ∀ o (v' : Word), o < 0x1c0 → o ≠ 0x68 →
        ((MachineState.setMem m1 2684362760#64 (MachineState.getMem m1 2684362760#64 +
          MachineState.getMem m1 (V.sp + 464#64))).setMem (V.sp + 104#64) v').getMem (sl V.sp o) =
          M.getMem (sl V.sp o) := fun o v' h1 h2 => by
      unfold sl
      rw [getMem_sl_ne (Tactic.ne_of_toNat (by simp only [BitVec.toNat_ofNat]; omega))]
      exact hK.1 o (by show o < 0x240; omega) (.inl h1)
    have hP : (MachineState.getMem m1 (V.sp + 448#64)).toNat + 48 < 2 ^ 64 := by
      have := hD.hi; omega
    have e68 : ((MachineState.setMem m1 2684362760#64 (MachineState.getMem m1 2684362760#64 +
        MachineState.getMem m1 (V.sp + 464#64))).setMem (V.sp + 104#64) (MachineState.getMem m1 (V.sp + 448#64))).getMem
        (sl V.sp 104) = MachineState.getMem m1 (V.sp + 448#64) := by
      simp only [sl, MachineState.getMem_setMem_eq]
    have hm1 : ∀ o, o < 0x1c0 → MachineState.getMem m1 (sl V.sp o) = M.getMem (sl V.sp o) := fun o h => by
      rw [← hK.1 o (by show o < 0x240; omega) (.inl h), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
        rw [Frame.sl_toNat hO.fx.ctx (by show o < 0x240; omega)]; omega))]
    obtain ⟨hFg, hFl, hF20, hF30, hF38, hF48, hF70⟩ := hF
    have hs' : ∀ o, o < 0x1c0 → o ≠ 0x68 → ∀ w, M.getMem (sl V.sp o) = w →
        ((MachineState.setMem m1 2684362760#64 (MachineState.getMem m1 2684362760#64 +
          MachineState.getMem m1 (V.sp + 464#64))).setMem (V.sp + 104#64)
          (MachineState.getMem m1 (V.sp + 448#64))).getMem (sl V.sp o) = w :=
      fun o h1 h2 w hw => (hs o _ h1 h2).trans hw
    refine kH _ _ g' (⟨q, alignSize 48⟩ :: lv) ⟨by decide, [⟨q, alignSize 48⟩], ?_, ⟨hFg, hFl,
      hs' 32 (by decide) (by decide) _ hF20, hs' 48 (by decide) (by decide) _ hF30,
      hs' 56 (by decide) (by decide) _ hF38, hs' 72 (by decide) (by decide) _ hF48,
      hs' 112 (by decide) (by decide) _ hF70⟩, ?_, ?_, ?_, ?_, ?_,
      Tactic.rf_get_x11 .., Tactic.rf_get_x13 .., Tactic.rf_get_x14 .., Tactic.rf_get_x15 .., Tactic.rf_get_x16 ..,
      Tactic.rf_get_x8 .., Tactic.rf_get_x20 .., hs' 384 (by decide) (by decide) _ f0,
      hs' 392 (by decide) (by decide) _ f1, hs' 400 (by decide) (by decide) _ f2,
      hs' 408 (by decide) (by decide) _ f3, hs' 416 (by decide) (by decide) _ f4,
      hs' 424 (by decide) (by decide) _ f5⟩
    · exact Frame.base_keep hO.fx.ctx hB' (lo := 0x68) (hi := 0x70)
        (FrameW.setMem (FrameW.refl _ _) (Frame.fw_sl hO.fx.ctx (by decide) (by decide) (by decide))) (by decide)
        (by decide) (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..) trivial
    · unfold Hts BufW
      rw [e68]
      refine ⟨[⟨q, alignSize 48⟩], [], by simp, by decide, by omega, .inr ⟨by decide, _, rfl, hq.symm, rfl⟩,
        by simp, fun k h => absurd h (by simp), by simp⟩
    · have := hm1 112 (by decide)
      simp only [sl] at this hF70
      rw [Tactic.rf_get_x17 .., this, hF70]; simp
    · rw [Tactic.rf_get_x10 ..]
    · rw [Tactic.rf_get_x5 .., e68]; simp
    · rw [Tactic.rf_get_x12 .., e68]

end FE0

open FE0 in
/-- **E0** (labels 0 to 121): the prologue, the guards (`CEg` where one fails), the heights' buffer, to `HH` at row
`0`. -/
theorem gE0 : GE0 := fun V L need hO hS kE kH =>
  seg0 hO fun r M h => seg1 hO kE (fun r M h => loop hO kE (fun r M h => seg2 hO (fun r M g lv h =>
    seg3 hO hS kH r M g lv h) r M h) 0 (by decide) r M h) r M h

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gE0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gE0
