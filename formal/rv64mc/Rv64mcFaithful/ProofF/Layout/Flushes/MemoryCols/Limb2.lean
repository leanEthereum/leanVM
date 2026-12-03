/-
  Rv64mcFaithful.ProofF.Layout.Flushes.MemoryCols.Limb2

  **`memory_cols`' second limb** into the slot `sp + 192` (labels 34 to 62): `col(columns[1], 0)` through `ColC`
  (`brA`), or `constant(ZERO)`'s one-term buffer of 40 bytes (the inlined `allocate_first_fit`, halting on `Err`)
  with its term and header stored (`brB`, `toJoin`), to `S4` at label 63.

  ## Main definitions

  * `D4`, `S4`

  ## Main results

  * `brA`, `toJoin`, `brB`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.MemoryCols.Copy
import Rv64mcFaithful.ProofF.Auto.Site

namespace Rv64mc.ProofF.Layout.Flushes.MemoryCols

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr AllocNew allocAt_frame keepA_out)
open Rv64mc.GenF.Verifier.Layout.Flushes.MemoryCols (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC needM needD : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes} {address : Form}
  {cols : List Word} {ebs abs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}

/-- What the two limbs allocate. -/
abbrev D4 (cols : List Word) : Nat := colP + (if 2 ≤ cols.length then colP else alignSize 40)

/-- **The state at label 63**: `HC` at `D4` with the second limb's blocks `cbs1` beside the first's, the first
limb at `sp + 48`, the second `v1` at the slot `sp + 192`, `memColsValues` the two, the run's registers. -/
structure S4 (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (cols : List Word) (cbs0 cbs1 : List Hole) (v1 : Form) (R : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop where
  hc : HC env top ret R0 m0 live τ (D4 cols) (cbs1 ++ cbs0) M g lv
  r2 : R .x2 = spOf top
  r8 : R .x8 = R0 .x12
  r9 : R .x9 = R0 .x11
  r18 : R .x18 = R0 .x10
  r21 : R .x21 = 0xa0002008#64
  r22 : R .x22 = R0 .x22
  r23 : R .x23 = R0 .x23
  r24 : R .x24 = R0 .x24
  r25 : R .x25 = R0 .x25
  r26 : R .x26 = R0 .x26
  r27 : R .x27 = R0 .x27
  col0 : ∃ h : 0 < cols.length, memColsValues (cols.map BitVec.toNat) = [Model.colRust (cols[0]'h).toNat 0, v1] ∧
    FormAtH M (spOf top + 48#64) (Model.colRust (cols[0]'h).toNat 0) cbs0
  col1 : FormAtH M (spOf top + 192#64) v1 cbs1

/-- **`D4` and `memory`'s peak are `memory_cols`'**. -/
theorem d4_peak : D4 cols + memoryP f.push.length f.pull.length address (R0 .x12).toNat
    (memColsValues (cols.map BitVec.toNat)) = PF f address cols R0 := by
  unfold PF memoryColsP; simp only [List.length_map, GenF.Layouts.VecUsizeE.byteSize]

set_option rv_sym.heap true in
/-- **The second column** (labels 34 to 39): `columns[1]` read from the image's static data, `col(columns[1], 0)`
into the slot, to label 63. -/
theorem brA (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    (hstop : Stop env p Q τ f address cols R0 m0)
    {cbs0 : List Hole} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : S3 env top ret R0 m0 live τ cols cbs0 R M g lv) (h2l : 2 ≤ cols.length)
    (hk : ∀ cbs1 R' M' g' lv', S4 env top ret R0 m0 live τ cols cbs0 cbs1 (Model.colRust (cols[1]'h2l).toNat 0) R' M'
      g' lv' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkC
  have hw := F.win
  have hal := F.al
  have hWs : WindowsH env top M := hw.after hS.hc.code
  have hsl := hw.stackLimit_ge
  obtain ⟨-, -, -, -, -, -, -, -, hDW⟩ := F.pre
  have hd1 : (R0 .x13 + 8#64, cols[1]'h2l) ∈ env.data := hDW 1 h2l
  have hd := env.static_data _ hS.hc.static _ hd1
  have e10 : spOf top + 192#64 = top + 18446744073709551536#64 := by rw [spOf, BitVec.add_assoc]; rfl
  have hD : colP + colP ≤ PF f address cols R0 := by
    unfold PF memoryColsP; simp only [List.length_map, h2l, ↓reduceIte]; omega
  have hR := And.intro hS.r2 hS.r19
  unfold spOf at hR
  rv_introT hR
  rv_symTH hp stop [77] with [hL]
  · exact hw.data hd1
  · exact (hw.data_ok _ hd1).2
  refine col_at F hstop hD hS.hc (by body_at) (callee_site hL.col hL.s1 (Tactic.rf_get_x1 ..))
    (Tactic.rf_get_x2 ..) (by rw [e10]; exact Tactic.rf_get_x10 ..) fun cbs1 R' M' g' lv' hH _ hF habi hkeep hblk => ?_
  obtain ⟨a2, a8, a9, a18, -, -, a21, a22, a23, a24, a25, a26, a27⟩ := habi
  rw [Tactic.rf_get_x11, hd, Tactic.rf_get_x12] at hF
  simp only [Tactic.rf_get_x8, Tactic.rf_get_x9, Tactic.rf_get_x18, Tactic.rf_get_x21, Tactic.rf_get_x22,
    Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x25, Tactic.rf_get_x26,
    Tactic.rf_get_x27] at a8 a9 a18 a21 a22 a23 a24 a25 a26 a27
  obtain ⟨hl, hF0⟩ := hS.col0
  have eS : (spOf top).toNat = top.toNat - 272 := toNat_neg rfl (by omega)
  have e48 : (spOf top + 48#64).toNat = top.toNat - 224 := by rw [toNat_add_ofNat (by omega), eS]; omega
  have hF0' : FormAtH M' (spOf top + 48#64) (Model.colRust (cols[0]'hl).toNat 0) cbs0 := by
    refine formAtH_congr hF0 (fun o ho => ?_) fun y ⟨b, hb, hm⟩ =>
      hblk b (hS.hc.perm.mem_iff.2 (List.mem_append_left _ hb)) y hm
    have e : (spOf top + 48#64 + BitVec.ofNat 64 o).toNat = top.toNat - 224 + o := by
      rw [toNat_add_ofNat (by rw [e48]; omega), e48]
    exact hkeep _ (by rw [e]; omega) (.inl (by rw [e]; omega))
  have hR2 := And.intro a2 (And.intro a8 (And.intro a9 (And.intro a18 (And.intro a21 (And.intro a22 (And.intro a23
    (And.intro a24 (And.intro a25 (And.intro a26 a27)))))))))
  clear a2 a8 a9 a18 a21 a22 a23 a24 a25 a26 a27
  have hC : True → HC env top ret R0 m0 live τ (D4 cols) (cbs1 ++ cbs0) M' g' lv' := fun _ => by
    simp only [D4, h2l, ↓reduceIte]; exact hH
  have hC0 : True → ∃ h : 0 < cols.length, memColsValues (cols.map BitVec.toNat) =
      [Model.colRust (cols[0]'h).toNat 0, Model.colRust (cols[1]'h2l).toNat 0] ∧
      FormAtH M' (spOf top + 48#64) (Model.colRust (cols[0]'h).toNat 0) cbs0 := fun _ => ⟨hl, vals_two h2l, hF0'⟩
  have hC1 : True → FormAtH M' (spOf top + 192#64) (Model.colRust (cols[1]'h2l).toNat 0) cbs1 := fun _ => hF
  clear hF hF0' hF0 hH hkeep hblk
  rv_introT hR2
  rv_symTH hp stop [126] with [hL]
  exact hk cbs1 _ _ g' lv' ⟨hC trivial, Tactic.rf_get_x2 .., (Tactic.rf_get_x8 ..).trans hS.r8,
    (Tactic.rf_get_x9 ..).trans hS.r9, (Tactic.rf_get_x18 ..).trans hS.r18,
    (Tactic.rf_get_x21 ..).trans hS.r21, (Tactic.rf_get_x22 ..).trans hS.r22,
    (Tactic.rf_get_x23 ..).trans hS.r23, (Tactic.rf_get_x24 ..).trans hS.r24,
    (Tactic.rf_get_x25 ..).trans hS.r25, (Tactic.rf_get_x26 ..).trans hS.r26,
    (Tactic.rf_get_x27 ..).trans hS.r27, hC0 trivial, hC1 trivial⟩

set_option hygiene false in
/-- Two words of `toJoin`'s stores apart, by their numbers. -/
local macro "nevM" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat; simp only [eQ8, eQ16, eQ24, eQ32, hq, e536, e544, e552, eAn]; omega))

set_option hygiene false in
/-- A word of `toJoin`'s final memory, read through its stores. -/
local macro "rd" : tactic => `(tactic| (
  rw [hM]; simp (disch := nevM) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]))

set_option rv_sym.heap true in
/-- **`constant(ZERO)`'s term and header stored** (labels 49 to 62) after the allocation of its one-term buffer
`⟨q, 40⟩`, the `used` counter raised, to label 63. -/
theorem toJoin (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {cbs0 : List Hole} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : S3 env top ret R0 m0 live τ cols cbs0 R M g lv) (h1 : cols.length = 1)
    {m1 : MachineState} {g' : LHeap} {q : Nat}
    (hN : AffNew env g lv (τ + colP) 40 8 q g' (spOf top).toNat 2684362760#64 m1)
    (hf1 : ∀ a, ¬(StepW env lv (spOf top) a ∨ a = spOf top ∨ a = spOf top + 8 ∨ a = spOf top + 16) →
      m1.getMem a = M.getMem a) (hst1 : env.Static m1) (hcd1 : m1.code = M.code) {R2 : Reg → Word}
    (h2 : R2 .x2 = top + 18446744073709551344#64) (h19 : R2 .x19 = 8#64) (h21 : R2 .x21 = 2684362760#64)
    (h8 : R2 .x8 = R0 .x12) (h9 : R2 .x9 = R0 .x11) (h18 : R2 .x18 = R0 .x10) (h22 : R2 .x22 = R0 .x22)
    (h23 : R2 .x23 = R0 .x23) (h24 : R2 .x24 = R0 .x24) (h25 : R2 .x25 = R0 .x25) (h26 : R2 .x26 = R0 .x26)
    (h27 : R2 .x27 = R0 .x27)
    (hk : ∀ cbs1 R' M' g' lv', S4 env top ret R0 m0 live τ cols cbs0 cbs1 (Model.constantRust 0) R' M' g' lv' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R2, m1⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkC
  have hae := F.hae
  have hw := F.win
  have hal := F.al
  have hWs : WindowsH env top m1 := hw.after (hcd1.trans hS.hc.code)
  have hsl := hw.stackLimit_ge
  have htop := hw.top_le
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have eS : (top + 18446744073709551344#64).toNat = top.toNat - 272 := toNat_neg rfl (by omega)
  have hq : (m1.getMem (top + 18446744073709551344#64)).toNat = q := hN.ptr _ rfl
  have hNd := hN.done (top + 18446744073709551360#64)
    (by rw [(toNat_neg (k := 256) rfl (by omega) : (top + 18446744073709551360#64).toNat = top.toNat - 256)]
        show _ = (top + 18446744073709551344#64).toNat + 16; rw [eS]; omega)
  have a40 : alignSize 40 = 40 := by decide
  have hqlo := hNd.lo
  have hqhi := hNd.hi
  have hq8 := hNd.al8
  rw [a40] at hqhi
  have hR := And.intro h2 (And.intro h19 h21)
  rv_introT hR
  rv_symTH hp stop [126] with [hL]
  generalize hQ : m1.getMem (top + 18446744073709551344#64) = Qw at hq ⊢
  have hql : q < 2 ^ 64 := by omega
  have eQ0 : Qw = BitVec.ofNat 64 q := BitVec.eq_of_toNat_eq (by rw [hq, BitVec.toNat_ofNat]; omega)
  have eQ8 : (Qw + 8#64).toNat = q + 8 := by rw [toNat_add_ofNat (by omega), hq]
  have eQ16 : (Qw + 16#64).toNat = q + 16 := by rw [toNat_add_ofNat (by omega), hq]
  have eQ24 : (Qw + 24#64).toNat = q + 24 := by rw [toNat_add_ofNat (by omega), hq]
  have eQ32 : (Qw + 32#64).toNat = q + 32 := by rw [toNat_add_ofNat (by omega), hq]
  have e536 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have e544 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  have e552 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := toNat_neg rfl (by omega)
  have eAn : (2684362760#64 : Word).toNat = 2684362760 := rfl
  set M2 := ((((((((m1.setMem (Qw + 32#64) 0#64).setMem (2684362760#64)
    (m1.getMem 2684362760#64 + m1.getMem (top + 18446744073709551360#64))).setMem Qw 0#64).setMem (Qw + 8#64)
    8#64).setMem (Qw + 16#64) 0#64).setMem (Qw + 24#64) 0#64).setMem (top + 18446744073709551536#64) 1#64).setMem
    (top + 18446744073709551544#64) Qw).setMem (top + 18446744073709551552#64) 1#64 with hM
  clear_value M2
  have hwf := hw.winFacts
  unfold WinFacts at hwf
  generalize hMa : m1.setMem 2684362760#64
    (m1.getMem 2684362760#64 + m1.getMem (top + 18446744073709551360#64)) = Ma at hNd
  -- the words the stores miss
  have kM : ∀ y : Word, (y.toNat < q ∨ q + 40 ≤ y.toNat) → (y.toNat < top.toNat - 80 ∨ top.toNat - 56 ≤ y.toNat) →
      y.toNat ≠ 2684362760 → M2.getMem y = m1.getMem y := fun y h1 h2 h3 => by
    rw [hM]
    simp (disch := nevM) only [MachineState.getMem_setMem_ne]
  have kA2 : M2.getMem 2684362760#64 = Ma.getMem 2684362760#64 := by
    rw [← hMa, MachineState.getMem_setMem_eq]; rd
  have hFr : FrameW (fun a => (⟨q, 40⟩ : Hole).Mem a.toNat ∨ (top.toNat - 80 ≤ a.toNat ∧ a.toNat < top.toNat - 56))
      Ma M2 := fun a ha => by
    by_cases hA : a.toNat = 2684362760
    · rw [show a = 2684362760#64 from BitVec.eq_of_toNat_eq hA, kA2]
    · rw [kM a ?_ ?_ hA, ← hMa, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eAn]; exact hA))]
      · by_contra hc; exact ha (.inl (by simp only [Hole.Mem, Hole.stop]; omega))
      · by_contra hc; exact ha (.inr ⟨by omega, by omega⟩)
  have hA' : AllocAt env.alloc M2 g' (⟨q, 40⟩ :: lv) := by
    refine allocAt_frame (a40 ▸ hNd.mem) hFr fun a ha => ?_
    rcases ha with ha | ⟨h1, h3⟩
    · exact hNd.keepA (a40 ▸ ha)
    · exact keepA_out hNd.mem.1 ⟨by omega, by omega⟩
  have hlive : ∀ b ∈ live, b ∈ lv := fun b hb => hS.hc.perm.mem_iff.2 (List.mem_append_right _ hb)
  have hstw : ∀ a, StepW env lv (spOf top) a → StepW env live top a := fun a h =>
    h.mono hlive (by rw [show (spOf top).toNat = top.toNat - 272 from eS]; omega)
  have hm1 : ∀ a : Word, ¬ StepW env lv (spOf top) a → (a.toNat < top.toNat - 272 ∨ top.toNat - 248 ≤ a.toNat) →
      m1.getMem a = M.getMem a := fun a ha h => hf1 a fun h' => by
    rcases h' with h' | rfl | rfl | rfl
    · exact ha h'
    · rw [eS] at h; omega
    · rw [BitVec.toNat_add, eS] at h; simp at h; omega
    · rw [BitVec.toNat_add, eS] at h; simp at h; omega
  have nstk : ∀ a : Word, top.toNat - 272 ≤ a.toNat → ¬ StepW env lv (spOf top) a := fun a h => by
    rintro (⟨-, h'⟩ | h' | h' | ⟨-, h', -⟩)
    · rw [eS] at h'; omega
    · exact h'
    · omega
    · omega
  have hkS : ∀ a : Word, top.toNat - 248 ≤ a.toNat → (a.toNat < top.toNat - 80 ∨ top.toNat - 56 ≤ a.toNat) →
      M2.getMem a = M.getMem a := by
    intro a h1 h2
    have hn : a.toNat ≠ 2684362760 := by omega
    have hq' : q + 40 ≤ a.toNat := by omega
    have h3 : top.toNat - 272 ≤ a.toNat := le_trans (Nat.sub_le_sub_left (by decide) _) h1
    rw [kM a (.inr hq') h2 hn]
    exact hm1 a (nstk a h3) (.inr h1)
  have hD4 : D4 cols = colP + 40 := by simp only [D4, h1, show ¬ (2 ≤ 1) by decide, ↓reduceIte, a40]
  have hqS : (⟨q, 40⟩ : Hole).stop ≤ τ + D4 cols := by
    have h5 := hNd.mem.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
    have h6 := hNd.top
    simp only [Hole.stop, a40] at h5 h6 ⊢
    rw [hD4]; omega
  have eS' : (spOf top).toNat = top.toNat - 272 := eS
  have e48 : (spOf top + 48#64).toNat = top.toNat - 224 := by rw [toNat_add_ofNat (by omega), eS']; omega
  obtain ⟨hl, hF0⟩ := hS.col0
  have hF0' : FormAtH M2 (spOf top + 48#64) (Model.colRust (cols[0]'hl).toNat 0) cbs0 := by
    refine formAtH_congr hF0 (fun o ho => ?_) fun y ⟨b, hb, hm⟩ => ?_
    · have e : (spOf top + 48#64 + BitVec.ofNat 64 o).toNat = top.toNat - 224 + o := by
        rw [toNat_add_ofNat (by rw [e48]; omega), e48]
      exact hkS _ (by rw [e]; omega) (.inl (by rw [e]; omega))
    · have hbl : b ∈ lv := hS.hc.perm.mem_iff.2 (List.mem_append_left _ hb)
      have hbk := hS.hc.mem.1.2.2.1.block b hbl
      have hbb := Rv64mc.ProofF.Shared.alloc_block_bd hae hS.hc.mem hbl
      have hd := live_disj hA' (List.mem_cons_self ..) (List.mem_cons_of_mem _ hbl)
        (fun h => hNd.fresh (by rw [a40, h]; exact hbl))
      simp only [Hole.Mem, Hole.stop, Disj] at hm hbk hd
      rw [kM y (by omega) (by omega) (by omega)]
      refine hm1 y (fun h => ?_) (.inl (by omega))
      rcases h with ⟨h4, -⟩ | h4 | h4 | ⟨-, -, hp⟩
      · omega
      · exact h4
      · omega
      · exact hp ⟨b, hbl, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
  have e192 : spOf top + 192#64 = top + 18446744073709551536#64 := by rw [spOf, BitVec.add_assoc]; rfl
  have e200 : top + 18446744073709551536#64 + 8#64 = top + 18446744073709551544#64 := by rw [BitVec.add_assoc]; rfl
  have e208 : top + 18446744073709551536#64 + 16#64 = top + 18446744073709551552#64 := by rw [BitVec.add_assoc]; rfl
  have hC1 : FormAtH M2 (spOf top + 192#64) (Model.constantRust 0) [⟨q, 40⟩] := by
    have h := Memory.cstForm (M := M2) (a := top + 18446744073709551536#64) (q := Qw) (c := 0)
      (Memory.cstTerm (w := 8#64) (by rd) (by rd) (by rd)
        (by rw [Model.limbs_zero, show Model.eZero.1 = 0#64 from rfl]; rd)
        (by rw [Model.limbs_zero, show Model.eZero.2 = 0#64 from rfl]; rd))
      (by rw [hq]; omega) (by rd) (by rw [e200]; rd) (by rw [e208]; rd)
    rwa [hq, ← e192] at h
  refine hk [⟨q, 40⟩] _ M2 g' (⟨q, 40⟩ :: lv) ⟨⟨hA', hS.hc.perm.cons _, ?_, ?_, ?_, ?_, ?_, ?_⟩, Tactic.rf_get_x2 ..,
    (Tactic.rf_get_x8 ..).trans h8, (Tactic.rf_get_x9 ..).trans h9, (Tactic.rf_get_x18 ..).trans h18,
    Tactic.rf_get_x21 .., (Tactic.rf_get_x22 ..).trans h22, (Tactic.rf_get_x23 ..).trans h23,
    (Tactic.rf_get_x24 ..).trans h24, (Tactic.rf_get_x25 ..).trans h25, (Tactic.rf_get_x26 ..).trans h26,
    (Tactic.rf_get_x27 ..).trans h27, ⟨hl, vals_one h1, hF0'⟩, hC1⟩
  · intro b hb
    rcases List.mem_append.1 hb with h | h
    · rw [List.mem_singleton] at h; subst h
      exact ⟨fun hl' => hNd.fresh (by rw [a40]; exact hlive _ hl'), hqS⟩
    · have := hS.hc.new b h; rw [hD4]; exact ⟨this.1, by omega⟩
  · have h6 := hNd.top; rw [hD4]; rw [a40] at h6; exact h6
  · intro a ha
    have hq1 : ¬ (⟨q, 40⟩ : Hole).Mem a.toNat := fun h => ha (hstw a (hNd.stepW (a40 ▸ h)))
    have hs1 : ¬ (top.toNat - 80 ≤ a.toNat ∧ a.toNat < top.toNat - 56) := fun h =>
      ha (StepW.stack (by omega) (by omega))
    have hA1 : a.toNat ≠ 2684362760 := fun h => ha (StepW.static (le_of_eq (by rw [i1, h]))
      (by rw [h, i1, i2]; decide))
    rw [hFr a (fun h => h.elim hq1 hs1), ← hMa,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eAn]; exact hA1)), hf1 a ?_, hS.hc.frame a ha]
    rintro (h | rfl | rfl | rfl)
    · exact ha (hstw a h)
    · exact ha (StepW.stack (by rw [eS]; omega) (by rw [eS]; omega))
    · exact ha (StepW.stack (by rw [BitVec.toNat_add, eS]; simp; omega) (by rw [BitVec.toNat_add, eS]; simp; omega))
    · exact ha (StepW.stack (by rw [BitVec.toNat_add, eS]; simp; omega) (by rw [BitVec.toNat_add, eS]; simp; omega))
  · exact saved_keep (by omega) hS.hc.saved fun a h3 h4 => hkS a (by omega) (.inr h3)
  · refine env.static_frameW (hMa ▸ env.static_setMem hst1 (by rw [eAn]; have := env.heap_le_static; omega)) hFr
      fun a ha => ?_
    have := env.heap_le_static
    have := env.layout
    rcases ha with ha | ⟨h3, -⟩
    · simp only [Hole.Mem, Hole.stop] at ha; omega
    · omega
  · rw [hM]; simp only [MachineState.code_setMem]; exact hcd1.trans hS.hc.code

set_option rv_sym.heap true in
/-- **`constant(ZERO)`** (labels 40 to 62): its one-term buffer allocated (the inlined `allocate_first_fit`; on `Err`
the halt, out of room for `memory_cols`' peak), then `toJoin`. -/
theorem brB (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    (hstop : Stop env p Q τ f address cols R0 m0)
    {cbs0 : List Hole} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : S3 env top ret R0 m0 live τ cols cbs0 R M g lv) (h1 : cols.length = 1)
    (hk : ∀ cbs1 R' M' g' lv', S4 env top ret R0 m0 live τ cols cbs0 cbs1 (Model.constantRust 0) R' M' g' lv' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkC
  have hae := F.hae
  have hw := F.win
  have hal := F.al
  have hWs : WindowsH env top M := hw.after hS.hc.code
  have hsl := hw.stackLimit_ge
  have htop := hw.top_le
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  have eA : (0xa0002008#64 : Word).toNat = env.alloc.heap := by rw [i1]; rfl
  have ha := F.haff.site hae (g := g) (lv := lv) hS.hc.hi eA
  have hA' := AllocAtS.intro hS.hc.mem
  have hH := F.hhalt
  have hst := hS.hc.static
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have eS : (top + 18446744073709551344#64).toNat = top.toNat - 272 := toNat_neg rfl (by omega)
  have e8 : (top + 18446744073709551352#64).toNat = top.toNat - 264 := toNat_neg rfl (by omega)
  have hP : colP + alignSize 40 ≤ PF f address cols R0 := by
    unfold PF memoryColsP; simp only [List.length_map, h1, show ¬ (2 ≤ 1) by decide, ↓reduceIte,
      GenF.Layouts.VecUsizeE.byteSize]; omega
  have hR := And.intro hS.r2 hS.r21
  unfold spOf at hR
  rv_introT hR
  rv_symTH hp stop [98] with [hL] using [ha, hH]
  -- `Err`: no room
  · intro fr st r' m' h10 hacc
    refine hstop fr st r' m' ⟨h10, fun hroom => ?_⟩ hacc
    have hn : galloc g 40 8 = none :=
      AffErr.of_eq hret1_16 (w := top + 18446744073709551352#64) (by rw [e8, eS]; omega) hc
    refine galloc_none_not_room hS.hc.mem.1 hS.hc.hi ⟨1, rfl⟩ hn ?_
    unfold Room at hroom ⊢
    omega
  -- `Ok`: the constant's buffer
  · obtain ⟨q, g', hNw⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551352#64) (by rw [e8, eS]; omega) hc
    exact toJoin F hS h1 hNw hret1_14 hret1_15 hret1_17 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x8 ..).trans hS.r8) ((Tactic.rf_get_x9 ..).trans hS.r9)
      ((Tactic.rf_get_x18 ..).trans hS.r18) ((Tactic.rf_get_x22 ..).trans hS.r22)
      ((Tactic.rf_get_x23 ..).trans hS.r23) ((Tactic.rf_get_x24 ..).trans hS.r24)
      ((Tactic.rf_get_x25 ..).trans hS.r25) ((Tactic.rf_get_x26 ..).trans hS.r26)
      ((Tactic.rf_get_x27 ..).trans hS.r27) hk

end Rv64mc.ProofF.Layout.Flushes.MemoryCols
