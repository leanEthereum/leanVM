/-
  Rv64mcFaithful.ProofF.Layout.Flushes.MemoryCols.Entry

  **`memory_cols`' prologue and first limb** (labels 0 to 17): the registers saved, `columns[0]` read from the
  image's static data, then `col(columns[0], 0)` into the slot `sp + 192` through `ColC` (`col_at`, which the second
  limb's call reuses), to `S2` at label 18.

  ## Main definitions

  * `S2`

  ## Main results

  * `col_at`: a `col` call into the slot `sp + 192`, from `HC` to `HC` with the column's blocks beside
  * `entry`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.MemoryCols.Defs
import Rv64mc.TacticH.SymTH
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Layout.Flushes.MemoryCols

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Layout.Flushes.MemoryCols (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC needM needD : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes} {address : Form}
  {cols : List Word} {ebs abs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}

/-- `memory_cols`' peak, at the entry's registers. -/
abbrev PF (f : Flushes) (address : Form) (cols : List Word) (R0 : Reg → Word) : Nat :=
  memoryColsP f.push.length f.pull.length address (R0 .x12).toNat (cols.map BitVec.toNat)

/-- **`memory_cols`' stop**: the allocator's, at its peak. -/
abbrev Stop (env : EnvH) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (τ : Nat) (f : Flushes) (address : Form)
    (cols : List Word) (R0 : Reg → Word) (m0 : MachineState) : Prop :=
  ∀ fr st r' m', HeapStop env.alloc τ (PF f address cols R0) R0 m0 r' m' →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **A `col` call into the slot `sp + 192`** (`ColC`), from `HC` at `D` with `D + colP` within the peak: the
continuation at `pc + 1` gets `HC` at `D + colP` with the column's blocks `cbs` beside, the column at the slot, the
calling convention's registers, the frame's words outside the slot and the words of the blocks in use kept. -/
theorem col_at (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    (hstop : Stop env p Q τ f address cols R0 m0) {D : Nat} (hD : D + colP ≤ PF f address cols R0) {nb : List Hole}
    {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hH : HC env top ret R0 m0 live τ D nb M g lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee p R tgt = some L.col.idx)
    (h2 : R .x2 = spOf top) (h10 : R .x10 = spOf top + 192#64)
    (hk : ∀ cbs R' M' g' lv', HC env top ret R0 m0 live τ (D + colP) (cbs ++ nb) M' g' lv' →
      (∀ b ∈ cbs, b ∉ lv) → FormAtH M' (spOf top + 192#64) (Model.colRust (R .x11).toNat (R .x12).toNat) cbs →
      AbiRegs (spOf top) R R' →
      (∀ a : Word, top.toNat - 272 ≤ a.toNat → (a.toNat < top.toNat - 80 ∨ top.toNat - 56 ≤ a.toNat) →
        M'.getMem a = M.getMem a) →
      (∀ b ∈ lv, ∀ x : Word, b.Mem x.toNat → M'.getMem x = M.getMem x) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc + 1, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩ := by
  have hw := F.win
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hstk := F.stkC
  have hal := F.al
  have hsl := hw.stackLimit_ge
  have eS : (spOf top).toNat = top.toNat - 272 := toNat_neg rfl (by omega)
  have eC : (spOf top + 192#64).toNat = top.toNat - 80 := by rw [toNat_add_ofNat (by omega), eS]; omega
  have u2 : updReg R .x1 rv .x2 = spOf top := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg R .x1 rv .x10 = spOf top + 192#64 := (Concat.upd_ne (by decide)).trans h10
  have u11 : updReg R .x1 rv .x11 = R .x11 := Concat.upd_ne (by decide)
  have u12 : updReg R .x1 rv .x12 = R .x12 := Concat.upd_ne (by decide)
  have hlive : ∀ b ∈ live, b ∈ lv := fun b hb => hH.perm.mem_iff.2 (List.mem_append_right _ hb)
  refine ContractTH.call F.hcol (live := lv) (own := []) (τ := τ + D) F.hp hi hc (by rw [h2, eS]; omega) hH.static
    (by rw [h2, eS]; omega) (by rw [h2]; exact (hw.after hH.code).callee (by rw [eS]; omega)) hH.mem (by simp)
    hH.hi
    ⟨rfl, by
      rw [u2, u10, eC]
      exact ⟨by omega, .inl ⟨by rw [eS]; omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩⟩
    ?_ ?_
  · intro fr st r' m' ⟨h10', hr⟩
    exact hstop fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; omega)⟩
  · intro r' m' g' lv' hA' hrel ⟨cbs, hF, hperm, hfresh⟩ habi hfr' hst' hcode'
    rw [u10, u11, u12] at hF
    rw [h2] at habi
    have hOut : ∀ a : Word, FormOut (updReg R .x1 rv) M a → top.toNat - 80 ≤ a.toNat ∧ a.toNat < top.toNat - 56 :=
      fun a ha => by
        unfold FormOut at ha; rw [u10, eC] at ha; simp only [GenF.Layouts.Form.byteSize] at ha; omega
    have hW : ∀ a, ¬ StepW env live top a → ¬ HeapW env lv [] FormOut (updReg R .x1 rv) M a := fun a ha hw' => ha (by
      rcases hw' with ⟨h1, h3⟩ | h1 | h1 | ⟨h1, h3, hp⟩
      · rw [u2, eS] at h3; exact StepW.stack h1 (by omega)
      · have := hOut a h1; exact StepW.stack (by omega) (by omega)
      · exact .inr (.inr (.inl h1))
      · exact StepW.free h1 h3 fun b hb hm => hp ⟨b, hlive b hb, by simp, hm⟩)
    have hkeep : ∀ a : Word, top.toNat - 272 ≤ a.toNat → (a.toNat < top.toNat - 80 ∨ top.toNat - 56 ≤ a.toNat) →
        m'.getMem a = M.getMem a := fun a h1 h3 => by
      by_cases ht : a.toNat < top.toNat
      · exact HeapW.keeps hfr' (by rw [u2, eS]; omega) (fun h => by have := hOut a h; omega) (by omega) (by omega)
      · exact hfr' a fun h => by
          rcases h with ⟨-, h⟩ | h | h | ⟨-, h, -⟩
          · rw [u2, eS] at h; omega
          · have := hOut a h; omega
          · omega
          · omega
    have hblk : ∀ b ∈ lv, ∀ x : Word, b.Mem x.toNat → m'.getMem x = M.getMem x := fun b hb x hx => by
      refine hfr' x (Memory.notW_blk (own' := []) hw hH.mem hb (by simp) hx fun h => ?_)
      have := hOut x h
      have hk := hH.mem.1.2.2.1.block b hb
      have e2 := hH.mem.1.2.1
      simp only [Hole.Mem, Hole.stop] at hx hk
      omega
    have hcn : ∀ b ∈ cbs, b ∉ lv ∧ b.stop ≤ τ + (D + colP) := fun b hb =>
      ⟨hfresh b hb, by have := hrel.2 b (hperm.mem_iff.2 (List.mem_append_left _ hb)) (hfresh b hb); omega⟩
    have hperm' : lv'.Perm ((cbs ++ nb) ++ live) := by
      rw [List.append_assoc]; exact hperm.trans (hH.perm.append_left cbs)
    refine hk cbs r' m' g' lv'
      { mem := hA', perm := hperm', new := ?_, hi := ?_,
        frame := fun a ha => (hfr' a (hW a ha)).trans (hH.frame a ha),
        saved := saved_keep (by omega) hH.saved fun a h1 h3 => hkeep a (by omega) (.inr h1),
        static := hst', code := hcode'.trans hH.code } (fun b hb => (hcn b hb).1) hF (Concat.abiRegs_upd habi)
      hkeep hblk
    · intro b hb
      rcases List.mem_append.1 hb with h | h
      · exact ⟨fun hl => (hcn b h).1 (hlive b hl), (hcn b h).2⟩
      · have := hH.new b h; exact ⟨this.1, by omega⟩
    · obtain ⟨h0, hA0, -, hτ0⟩ := F.hheap
      refine Concat.hi_le_new env.alloc_ok.2.1 hA0 hτ0 hA' (fun b hb hbl => ?_)
        fun b _ hbl => (F.live_bound hbl).2.2.1
      rcases List.mem_append.1 (hperm'.mem_iff.1 hb) with h | h
      · rcases List.mem_append.1 h with h | h
        · exact (hcn b h).2
        · have := hH.new b h; omega
      · exact absurd h hbl

/-- **The state after the first `col`** (label 18): `HC` at `colP` with the column's blocks `cbs0`, the column
`col(columns[0], 0)` at the slot `sp + 192`, the run's registers. -/
structure S2 (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (cols : List Word) (cbs0 : List Hole) (R : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop
    where
  hc : HC env top ret R0 m0 live τ colP cbs0 M g lv
  r2 : R .x2 = spOf top
  r8 : R .x8 = R0 .x12
  r9 : R .x9 = R0 .x11
  r18 : R .x18 = R0 .x10
  r19 : R .x19 = R0 .x13
  r20 : R .x20 = R0 .x14
  r22 : R .x22 = R0 .x22
  r23 : R .x23 = R0 .x23
  r24 : R .x24 = R0 .x24
  r25 : R .x25 = R0 .x25
  r26 : R .x26 = R0 .x26
  r27 : R .x27 = R0 .x27
  col0 : ∃ h : 0 < cols.length, FormAtH M (spOf top + 192#64) (Model.colRust (cols[0]'h).toNat 0) cbs0

set_option rv_sym.heap true in
theorem entry (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    (hstop : Stop env p Q τ f address cols R0 m0) (he : R0 .x1 = ret) (hst : env.Static m0)
    (hk : ∀ cbs0 R' M' g' lv', S2 env top ret R0 m0 live τ cols cbs0 R' M' g' lv' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 36, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, R0, m0⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkC
  have hw := F.win
  obtain ⟨f1, -, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  obtain ⟨g, hA, -, hτ⟩ := F.hheap
  obtain ⟨hfP, hsv⟩ := memP_ok (env := env) (top := top) (m0 := m0) (ret := ret) (R0 := R0) (by omega)
  have hf : FrameW (StepW env live top) m0 (memP m0 top ret R0) :=
    hfP.mono fun a ha => StepW.stack ha.1 ha.2
  have hA' : AllocAt env.alloc (memP m0 top ret R0) g live := allocAt_keep hA hfP fun a ha => ⟨by omega, by omega⟩
  have hstM : env.Static (memP m0 top ret R0) :=
    EnvH.static_frameW hst hfP fun a ha => .inr (by have := env.layout; omega)
  have hcM : (memP m0 top ret R0).code = m0.code := by simp only [memP, MachineState.code_setMem]
  obtain ⟨-, -, -, -, -, hl1, -, -, hDW⟩ := F.pre
  have hd0 : (R0 .x13, cols[0]'(by omega)) ∈ env.data := by
    have h := hDW 0 (by omega)
    rwa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h
  have hd := env.static_data _ hstM _ hd0
  have hH0 : HC env top ret R0 m0 live τ 0 [] (memP m0 top ret R0) g live :=
    ⟨hA', by simp, by simp, hτ.trans (Nat.le_add_right _ _), hf, hsv, hstM, hcM⟩
  have hD0 : 0 + colP ≤ PF f address cols R0 := by unfold PF memoryColsP; omega
  have e10 : spOf top + 192#64 = top + 18446744073709551536#64 := by rw [spOf, BitVec.add_assoc]; rfl
  have hl0 : 0 < cols.length := by omega
  have hR := And.intro he F.hsp
  rv_introT hR
  rv_symTH hp stop [35] with [hL]
  · exact hw.data hd0
  · exact (hw.data_ok _ hd0).2
  · refine col_at F hstop hD0 hH0 (by body_at) (callee_site hL.col hL.s0 (Tactic.rf_get_x1 ..))
      (Tactic.rf_get_x2 ..) (by rw [e10]; exact Tactic.rf_get_x10 ..) fun cbs R' M' g' lv' hH _ hF habi _ _ => ?_
    obtain ⟨a2, a8, a9, a18, a19, a20, -, a22, a23, a24, a25, a26, a27⟩ := habi
    rw [Tactic.rf_get_x11, hd, Tactic.rf_get_x12] at hF
    simp only [Tactic.rf_get_x8, Tactic.rf_get_x9, Tactic.rf_get_x18, Tactic.rf_get_x19, Tactic.rf_get_x20,
      Tactic.rf_get_x22, Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x25, Tactic.rf_get_x26,
      Tactic.rf_get_x27] at a8 a9 a18 a19 a20 a22 a23 a24 a25 a26 a27
    exact hk cbs R' M' g' lv' ⟨by simpa using hH, a2, a8, a9, a18, a19, a20, a22, a23, a24, a25, a26, a27,
      ⟨hl0, hF⟩⟩

end Rv64mc.ProofF.Layout.Flushes.MemoryCols
