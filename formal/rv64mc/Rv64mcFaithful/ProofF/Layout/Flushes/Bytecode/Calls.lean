/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.Calls

  **The two `col`s and `counted`** (labels 241 to 259): `col(0, 0)` into the slot `sp + 56` (`col_at`, from `S6`),
  the separator's `Form` `(1, q, 1)` stored at `sp + 32` and `col(count, 1)` into the slot `sp + 80`, then
  `Flushes::counted` through `CountedC` with the prefix `[constant(SEP_BYTECODE), col(0, 0)]` at `sp + 32`, the
  counter at `sp + 80` and the concatenation as the suffix, to `SC` at label 260.

  ## Main definitions

  * `S7`, `S8`

  ## Main results

  * `col_at`: a `col` call into a frame slot, from `HC` to `HC` with the column's blocks beside
  * `col1`, `col2`, `counted_call`, `calls`
  * `mid`: from `d1b`'s two exits through `operands`' drop, the separator and the calls to `SC`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.Sep
import Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.Post

namespace Rv64mc.ProofF.Layout.Flushes.Bytecode

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Drop.VecVecForm (formsB)
open Rv64mc.GenF.Verifier.Layout.Flushes.Bytecode (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needP needS needC needK needD : Nat}
  {top ret : Word} {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes}
  {operands : List Form} {ebs obs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}

/-- **A `col` call into the frame slot `sp + o`** (`ColC`), from `HC` at `D` with `D + colP` within the peak: the
continuation at `pc + 1` gets `HC` at `D + colP` with the column's blocks `cbs` beside, the column at the slot, the
calling convention's registers, the frame's words outside the slot and the words of the blocks in use kept. -/
theorem col_at (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    (hstop : Stop env p Q τ f operands R0 m0) {D : Nat} (hD : D + colP ≤ PF f operands R0) {base nb : List Hole}
    (hbase : ∀ b ∈ base, b ∈ live) {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hH : HC env top ret R0 m0 base τ D nb M g lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee p R tgt = some L.col.idx) {o : Nat}
    (ho : o + 24 ≤ 104) (ho8 : o % 8 = 0) (h2 : R .x2 = spOf top) (h10 : (R .x10).toNat = top.toNat - 208 + o)
    (hk : ∀ cbs R' M' g' lv', HC env top ret R0 m0 base τ (D + colP) (cbs ++ nb) M' g' lv' →
      (∀ b ∈ cbs, b ∉ lv) → FormAtH M' (R .x10) (Model.colRust (R .x11).toNat (R .x12).toNat) cbs →
      AbiRegs (spOf top) R R' →
      (∀ a : Word, top.toNat - 208 ≤ a.toNat → (a.toNat < top.toNat - 208 + o ∨ top.toNat - 208 + o + 24 ≤ a.toNat) →
        M'.getMem a = M.getMem a) →
      (∀ b ∈ lv, ∀ x : Word, b.Mem x.toNat → M'.getMem x = M.getMem x) →
      At p i Q ret top rest (pc + 1) R' M') :
    At p i Q ret top rest pc R M := by
  have hw := F.win
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hstk := F.stkC
  have hal := F.al
  have hsl := hw.stackLimit_ge
  have eS : (spOf top).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have u2 : updReg R .x1 rv .x2 = spOf top := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg R .x1 rv .x10 = R .x10 := Concat.upd_ne (by decide)
  have u11 : updReg R .x1 rv .x11 = R .x11 := Concat.upd_ne (by decide)
  have u12 : updReg R .x1 rv .x12 = R .x12 := Concat.upd_ne (by decide)
  have hlive : ∀ b ∈ base, b ∈ lv := fun b hb => hH.perm.mem_iff.2 (List.mem_append_right _ hb)
  refine ContractTH.call F.hcol (live := lv) (own := []) (τ := τ + D) F.hp hi hc (by rw [h2, eS]; omega) hH.static
    (by rw [h2, eS]; omega) (by rw [h2]; exact (hw.after hH.code).callee (by rw [eS]; omega)) hH.mem (by simp)
    hH.hi
    ⟨rfl, by
      rw [u2, u10, h10]
      exact ⟨by omega, .inl ⟨by rw [eS]; omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩⟩
    ?_ ?_
  · intro fr st r' m' ⟨h10', hr⟩
    exact hstop fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; omega)⟩
  · intro r' m' g' lv' hA' hrel ⟨cbs, hF, hperm, hfresh⟩ habi hfr' hst' hcode'
    rw [u10, u11, u12] at hF
    rw [h2] at habi
    have hOut : ∀ a : Word, FormOut (updReg R .x1 rv) M a →
        top.toNat - 208 + o ≤ a.toNat ∧ a.toNat < top.toNat - 208 + o + 24 := fun a ha => by
      unfold FormOut at ha; rw [u10, h10] at ha; simp only [GenF.Layouts.Form.byteSize] at ha; omega
    have hW : ∀ a, ¬ StepW env base top a → ¬ HeapW env lv [] FormOut (updReg R .x1 rv) M a := fun a ha hw' =>
      ha (by
        rcases hw' with ⟨h1, h3⟩ | h1 | h1 | ⟨h1, h3, hp⟩
        · rw [u2, eS] at h3; exact StepW.stack h1 (by omega)
        · have := hOut a h1; exact StepW.stack (by omega) (by omega)
        · exact .inr (.inr (.inl h1))
        · exact StepW.free h1 h3 fun b hb hm => hp ⟨b, hlive b hb, by simp, hm⟩)
    have hkeep : ∀ a : Word, top.toNat - 208 ≤ a.toNat →
        (a.toNat < top.toNat - 208 + o ∨ top.toNat - 208 + o + 24 ≤ a.toNat) → m'.getMem a = M.getMem a :=
      fun a h1 h3 => by
        by_cases ht : a.toNat < top.toNat
        · exact HeapW.keeps hfr' (by rw [u2, eS]; omega) (fun h => by have := hOut a h; omega) (by omega)
            (by omega)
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
    have hperm' : lv'.Perm ((cbs ++ nb) ++ base) := by
      rw [List.append_assoc]; exact hperm.trans (hH.perm.append_left cbs)
    refine hk cbs r' m' g' lv'
      { mem := hA', perm := hperm', new := ?_, hi := ?_,
        frame := fun a ha => (hfr' a (hW a ha)).trans (hH.frame a ha),
        saved := saved_keep (by omega) hH.saved fun a h1 h3 => hkeep a (by omega) (.inr (by omega)),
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
      · exact absurd (hbase b h) hbl

/-- **The concatenation's `Form`s kept** where its buffer and its `Form`s' blocks are. -/
theorem cvs_keep {M M' : MachineState} {cp : Word} {sbs lv : List Hole}
    (h : FormSliceAtH M cp ([headF R0] ++ operands) sbs)
    (hb0 : (⟨cp.toNat, alignSize (24 * (operands.length + 1))⟩ : Hole) ∈ lv) (hsb : ∀ b ∈ sbs, b ∈ lv)
    (hk : ∀ b ∈ lv, ∀ y : Word, b.Mem y.toNat → M'.getMem y = M.getMem y) :
    FormSliceAtH M' cp ([headF R0] ++ operands) sbs := by
  obtain ⟨ebv, hp', harr, rfl⟩ := formSliceAtH_arr h
  have hsz := le_alignSize (24 * (operands.length + 1))
  refine FormSliceAtH.of_arr hp' (harr.keepF hp' fun y hy => ?_)
  rcases hy with ⟨h3, h4⟩ | ⟨b, hb, hm⟩
  · refine hk _ hb0 y ?_
    simp only [Hole.Mem, Hole.stop, List.length_append, List.length_singleton] at h4 ⊢; omega
  · exact hk b (hsb b hb) y hm

/-- **The state at the second `col` call** (label 251): `S6`'s with `col(0, 0)` at `colOf top` owning `cbs1` (`HC`
at its cost too), the separator's `Form` `(1, q, 1)` at `sp + 32`, the call's arguments `(sp + 80, count, 1)`,
`count` in `s3`. -/
structure S7 (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live obs : List Hole) (τ : Nat)
    (operands : List Form) (B sbs : List Hole) (cp : Word) (q : Nat) (cbs1 : List Hole) (R : Reg → Word)
    (M : MachineState) (g : LHeap) (lv : List Hole) : Prop where
  hc : HC env top ret R0 m0 (live.diff obs) τ (64 + concatP (ssOf R0 operands) + 40 + colP)
    (cbs1 ++ ⟨q, 40⟩ :: B) M g lv
  eB : B = ⟨cp.toNat, alignSize (24 * (operands.length + 1))⟩ :: sbs
  cvs : FormSliceAtH M cp ([headF R0] ++ operands) sbs
  cst : FormAtH M (top + 18446744073709551440#64) (Model.constantRust Model.sepBytecodeRust) [⟨q, 40⟩]
  col : FormAtH M (colOf top) (Model.colRust 0 0) cbs1
  cap0 : M.getMem (BitVec.ofNat 64 q) = 0#64
  qb : env.alloc.bottom ≤ q ∧ q + 40 ≤ env.alloc.top ∧ q % 8 = 0
  r2 : R .x2 = spOf top
  r8 : R .x8 = 0xa0002010#64
  r9 : R .x9 = cp
  r10 : R .x10 = top + 18446744073709551488#64
  r11 : R .x11 = R0 .x11
  r12 : R .x12 = 1#64
  r18 : R .x18 = BitVec.ofNat 64 (operands.length + 1)
  r19 : R .x19 = R0 .x11
  r21 : R .x21 = BitVec.ofNat 64 q
  r24 : R .x24 = 0xa0002008#64
  s16 : M.getMem (top + 18446744073709551424#64) = BitVec.ofNat 64 (operands.length + 1)
  s24 : M.getMem (top + 18446744073709551432#64) = R0 .x10

set_option rv_sym.heap true in
/-- **The first `col`** (labels 241 to 250): `col(0, 0)` into `sp + 56`, then the separator's `Form` stored at
`sp + 32` and the second `col`'s arguments set, from `S6` to `S7`. -/
theorem col1 (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    (hstop : Stop env p Q τ f operands R0 m0) {B sbs : List Hole} {cp : Word} {q : Nat} {R : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hS : S6 env top ret R0 m0 live obs τ operands B sbs cp q R M g lv)
    (h1 : R .x1 = L.s14.hi)
    (hk : ∀ cbs1 R' M' g' lv', S7 env top ret R0 m0 live obs τ operands B sbs cp q cbs1 R' M' g' lv' →
      R' .x1 = L.s15.hi → At p i Q ret top rest 503 R' M') :
    At p i Q ret top rest 483 R M := by
  have hp := F.hp
  have hL := F.hL
  have hw := F.win
  have hal := F.al
  have hstk := F.stkC
  have hsl := hw.stackLimit_ge
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have eS : (spOf top).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have hD := pf_sep f operands R0
  refine col_at F hstop (D := 64 + concatP (ssOf R0 operands) + 40) (by omega)
    (fun b hb => List.diff_subset _ _ hb) hS.hc (by body_at) (callee_site hL.col hL.s14 h1) (o := 56)
    (by decide) (by decide) hS.r2 (by rw [hS.r10, toNat_add_ofNat (by omega), eS]) ?_
  intro cbs1 R' M' g' lv' hH hfr hF habi hkeep hblk
  rw [hS.r10, hS.r11, hS.r12] at hF
  obtain ⟨a2, a8, a9, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27⟩ := habi
  have hWs : WindowsH env top M' := hw.after hH.code
  have hR := And.intro a2 (And.intro (a21.trans hS.r21) (And.intro (a9.trans hS.r9) (a18.trans hS.r18)))
  unfold spOf at hR
  show At p i Q ret top rest 484 R' M'
  unfold At
  rv_introT hR
  rv_symTH hp stop [503] with [hL]
  have hsb := hS.eB
  have e32 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have e40 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have e48 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  set M3 := ((M'.setMem (top + 18446744073709551448#64) (BitVec.ofNat 64 q)).setMem (top + 18446744073709551440#64)
    1#64).setMem (top + 18446744073709551456#64) 1#64 with hM
  clear_value M3
  have hf3 : FrameW (fun a => top.toNat - 176 ≤ a.toNat ∧ a.toNat < top.toNat - 152) M' M3 := fun a ha => by
    rw [hM]
    simp (disch := (apply Tactic.ne_of_toNat; simp only [e32, e40, e48]; omega)) only
      [MachineState.getMem_setMem_ne]
  have hfS : FrameW (fun a => top.toNat - 208 ≤ a.toNat ∧ a.toNat < top.toNat - 104) M' M3 := fun a ha =>
    hf3 a fun h => ha ⟨by omega, by omega⟩
  have hae := F.hae
  have hlow : ∀ b ∈ lv', ∀ y : Word, b.Mem y.toNat → ¬ (top.toNat - 176 ≤ y.toNat ∧ y.toNat < top.toNat - 152) :=
    fun b hb y hy => by
      have := Rv64mc.ProofF.Shared.alloc_block_bd hae hH.mem hb
      simp only [Hole.Mem, Hole.stop] at hy; omega
  have hlv : ∀ b ∈ lv, b ∈ lv' := fun b hb => hH.perm.mem_iff.2 (by
    rcases List.mem_append.1 (hS.hc.perm.mem_iff.1 hb) with h | h
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact List.mem_append_right _ h)
  have hk3 : ∀ b ∈ lv, ∀ y : Word, b.Mem y.toNat → M3.getMem y = M.getMem y := fun b hb y hy => by
    rw [hf3 y (hlow b (hlv b hb) y hy), hblk b hb y hy]
  have hqlv : (⟨q, 40⟩ : Hole) ∈ lv := hS.hc.perm.mem_iff.2 (List.mem_append_left _ (List.mem_cons_self ..))
  obtain ⟨hq1, hq2, hq3⟩ := hS.qb
  have hqN : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat]; omega
  have hterm : TermAtH M3 (BitVec.ofNat 64 q) ([], Model.sepBytecodeRust) [] :=
    termAtH_congr hS.term (by rw [hqN]; omega)
      (fun y h3 h4 => hk3 _ hqlv y (by simp only [Hole.Mem, Hole.stop]; rw [hqN] at h3 h4; omega))
      (fun y ⟨b, hb, _⟩ => absurd hb (by simp))
  have hcst := Memory.cstForm (a := top + 18446744073709551440#64) hterm (by rw [hqN]; omega)
    (by rw [hM]; simp (disch := (apply Tactic.ne_of_toNat; simp only [e32, e40, e48]; omega)) only
      [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq])
    (by rw [show top + 18446744073709551440#64 + 8#64 = top + 18446744073709551448#64 by
          rw [BitVec.add_assoc]; rfl, hM]
        simp (disch := (apply Tactic.ne_of_toNat; simp only [e32, e40, e48]; omega)) only
          [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq])
    (by rw [show top + 18446744073709551440#64 + 16#64 = top + 18446744073709551456#64 by
          rw [BitVec.add_assoc]; rfl, hM, MachineState.getMem_setMem_eq])
  rw [hqN] at hcst
  have eC : spOf top + 56#64 = colOf top := by rw [spOf, BitVec.add_assoc]; rfl
  have eCn : (colOf top).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
  rw [eC] at hF
  have hcol : FormAtH M3 (colOf top) (Model.colRust 0 0) cbs1 := by
    refine formAtH_congr hF (fun o ho => hf3 _ ?_) fun y ⟨b, hb, hm⟩ =>
      hf3 y (hlow b (hH.perm.mem_iff.2 (List.mem_append_left _ (List.mem_append_left _ hb))) y hm)
    have e : (colOf top + BitVec.ofNat 64 o).toNat = top.toNat - 152 + o := by
      rw [toNat_add_ofNat (by rw [eCn]; omega), eCn]
    simp only [e]; omega
  have e16 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
  have e24 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
  have hS8 := hS.s8
  refine hk cbs1 _ M3 g' lv' ⟨HC.stk hH (by omega) hfS
    (EnvH.static_frameW hH.static hfS fun a ha => .inr (by have := env.layout; omega))
    (by rw [hM]; simp only [MachineState.code_setMem]), hS.eB,
    cvs_keep hS.cvs (hS.hc.perm.mem_iff.2 (by rw [hS.eB]; simp))
      (fun b hb => hS.hc.perm.mem_iff.2 (by rw [hS.eB]; simp [hb])) hk3, hcst, hcol, ?_, ⟨hq1, hq2, hq3⟩,
    Tactic.rf_get_x2 .., (Tactic.rf_get_x8 ..).trans (a8.trans hS.r8), Tactic.rf_get_x9 ..,
    Tactic.rf_get_x10 .., (Tactic.rf_get_x11 ..).trans hS8, Tactic.rf_get_x12 .., Tactic.rf_get_x18 ..,
    (Tactic.rf_get_x19 ..).trans hS8, Tactic.rf_get_x21 .., (Tactic.rf_get_x24 ..).trans (a24.trans hS.r24), ?_, ?_⟩
    (Tactic.rf_get_x1 ..)
  · rw [hk3 _ hqlv _ (by simp only [Hole.Mem, Hole.stop, hqN]; omega)]; exact hS.cap0
  · rw [hf3 _ (by simp only [e16]; omega), hkeep _ (by rw [e16]; omega) (.inl (by rw [e16]; omega))]; exact hS.s16
  · rw [hf3 _ (by simp only [e24]; omega), hkeep _ (by rw [e24]; omega) (.inl (by rw [e24]; omega))]; exact hS.s24

/-- **The state at the `counted` call** (label 259): `S7`'s with `col(count, 1)` at `sp + 80` owning `cbs2` (`HC` at
its cost too), the call's arguments `(self, sp + 32, sp + 80, count, cp, operands.len() + 1)`. -/
structure S8 (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live obs : List Hole) (τ : Nat)
    (operands : List Form) (B sbs : List Hole) (cp : Word) (q : Nat) (cbs1 cbs2 : List Hole) (R : Reg → Word)
    (M : MachineState) (g : LHeap) (lv : List Hole) : Prop where
  hc : HC env top ret R0 m0 (live.diff obs) τ (64 + concatP (ssOf R0 operands) + 40 + colP + colP)
    (cbs2 ++ (cbs1 ++ ⟨q, 40⟩ :: B)) M g lv
  eB : B = ⟨cp.toNat, alignSize (24 * (operands.length + 1))⟩ :: sbs
  cvs : FormSliceAtH M cp ([headF R0] ++ operands) sbs
  cst : FormAtH M (top + 18446744073709551440#64) (Model.constantRust Model.sepBytecodeRust) [⟨q, 40⟩]
  col : FormAtH M (colOf top) (Model.colRust 0 0) cbs1
  cnt : FormAtH M (top + 18446744073709551488#64) (Model.colRust (R0 .x11).toNat 1) cbs2
  cnew : ∀ b ∈ cbs2, b ∉ cbs1 ++ ⟨q, 40⟩ :: B
  cap0 : M.getMem (BitVec.ofNat 64 q) = 0#64
  qb : env.alloc.bottom ≤ q ∧ q + 40 ≤ env.alloc.top ∧ q % 8 = 0
  r2 : R .x2 = spOf top
  r8 : R .x8 = 0xa0002010#64
  r9 : R .x9 = cp
  r10 : R .x10 = R0 .x10
  r11 : R .x11 = top + 18446744073709551440#64
  r12 : R .x12 = top + 18446744073709551488#64
  r13 : R .x13 = R0 .x11
  r14 : R .x14 = cp
  r15 : R .x15 = BitVec.ofNat 64 (operands.length + 1)
  r18 : R .x18 = BitVec.ofNat 64 (operands.length + 1)
  r21 : R .x21 = BitVec.ofNat 64 q
  r24 : R .x24 = 0xa0002008#64
  s16 : M.getMem (top + 18446744073709551424#64) = BitVec.ofNat 64 (operands.length + 1)

set_option rv_sym.heap true in
/-- **The second `col`** (labels 251 to 258): `col(count, 1)` into `sp + 80`, then `counted`'s arguments set, from
`S7` to `S8`. -/
theorem col2 (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    (hstop : Stop env p Q τ f operands R0 m0) {B sbs : List Hole} {cp : Word} {q : Nat} {cbs1 : List Hole}
    {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : S7 env top ret R0 m0 live obs τ operands B sbs cp q cbs1 R M g lv) (h1 : R .x1 = L.s15.hi)
    (hk : ∀ cbs2 R' M' g' lv', S8 env top ret R0 m0 live obs τ operands B sbs cp q cbs1 cbs2 R' M' g' lv' →
      R' .x1 = L.s16.hi → At p i Q ret top rest 519 R' M') :
    At p i Q ret top rest 503 R M := by
  have hp := F.hp
  have hL := F.hL
  have hw := F.win
  have hal := F.al
  have hstk := F.stkC
  have hsl := hw.stackLimit_ge
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have eS : (spOf top).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have hD := pf_sep f operands R0
  have e80 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  refine col_at F hstop (D := 64 + concatP (ssOf R0 operands) + 40 + colP) (by omega)
    (fun b hb => List.diff_subset _ _ hb) hS.hc (by body_at) (callee_site hL.col hL.s15 h1) (o := 80)
    (by decide) (by decide) hS.r2 (by rw [hS.r10, e80]; omega) ?_
  intro cbs2 R' M' g' lv' hH hfr hF habi hkeep hblk
  rw [hS.r10, hS.r11, hS.r12] at hF
  obtain ⟨a2, a8, a9, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27⟩ := habi
  have hWs : WindowsH env top M' := hw.after hH.code
  have hR := And.intro a2 (And.intro (a19.trans hS.r19) (And.intro (a9.trans hS.r9) (a18.trans hS.r18)))
  unfold spOf at hR
  show At p i Q ret top rest 504 R' M'
  unfold At
  rv_introT hR
  rv_symTH hp stop [519] with [hL]
  have e32 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have e16 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
  have eCn : (colOf top).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
  have hqlv : (⟨q, 40⟩ : Hole) ∈ lv :=
    hS.hc.perm.mem_iff.2 (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
  have hhd : ∀ (a : Word) (n : Nat), a.toNat = top.toNat - n → 128 + 24 ≤ n → n ≤ 208 →
      ∀ o, o = 0 ∨ o = 8 ∨ o = 16 → M'.getMem (a + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o) :=
    fun a n ha h3 h4 o ho => by
      have e : (a + BitVec.ofNat 64 o).toNat = top.toNat - n + o := by rw [toNat_add_ofNat (by omega), ha]
      exact hkeep _ (by rw [e]; omega) (.inl (by rw [e]; omega))
  have hcst : FormAtH M' (top + 18446744073709551440#64) (Model.constantRust Model.sepBytecodeRust) [⟨q, 40⟩] :=
    formAtH_congr hS.cst (hhd _ 176 e32 (by decide) (by decide)) fun y ⟨b, hb, hm⟩ => by
      rw [List.mem_singleton] at hb; subst hb; exact hblk _ hqlv y hm
  have hcol : FormAtH M' (colOf top) (Model.colRust 0 0) cbs1 :=
    formAtH_congr hS.col (hhd _ 152 eCn (by decide) (by decide)) fun y ⟨b, hb, hm⟩ =>
      hblk b (hS.hc.perm.mem_iff.2 (List.mem_append_left _ (List.mem_append_left _ hb))) y hm
  refine hk cbs2 _ M' g' lv' ⟨hH, hS.eB,
    cvs_keep hS.cvs (hS.hc.perm.mem_iff.2 (by rw [hS.eB]; simp))
      (fun b hb => hS.hc.perm.mem_iff.2 (by rw [hS.eB]; simp [hb])) hblk, hcst, hcol, hF,
    fun b hb h => hfr b hb (hS.hc.perm.mem_iff.2 (List.mem_append_left _ h)), ?_, hS.qb,
    Tactic.rf_get_x2 .., (Tactic.rf_get_x8 ..).trans (a8.trans hS.r8), Tactic.rf_get_x9 ..,
    (Tactic.rf_get_x10 ..).trans ?_, Tactic.rf_get_x11 .., Tactic.rf_get_x12 .., Tactic.rf_get_x13 ..,
    Tactic.rf_get_x14 .., Tactic.rf_get_x15 .., Tactic.rf_get_x18 .., (Tactic.rf_get_x21 ..).trans (a21.trans hS.r21),
    (Tactic.rf_get_x24 ..).trans (a24.trans hS.r24), ?_⟩ (Tactic.rf_get_x1 ..)
  · rw [hblk _ hqlv _ (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; have := hS.qb; omega)]
    exact hS.cap0
  · exact hS.s24
  · rw [hkeep _ (by rw [e16]; omega) (.inl (by rw [e16]; omega))]; exact hS.s16

/-- **`bytecode`'s peak** is its cost up to `counted` plus `counted`'s. -/
theorem pf_eq (f : Flushes) (operands : List Form) (R0 : Reg → Word) :
    64 + concatP (ssOf R0 operands) + 40 + colP + colP + countedP f.push.length f.pull.length
      [Model.constantRust Model.sepBytecodeRust, Model.colRust 0 0] (Model.colRust (R0 .x11).toNat 1) (R0 .x11).toNat
      ([headF R0] ++ operands) = PF f operands R0 := by
  have a24 : alignSize 24 = 24 := by decide
  have a40 : alignSize 40 = 40 := by decide
  unfold PF bytecodeP ssOf headF
  simp only [GenF.Layouts.Form.byteSize, GenF.Layouts.VecUsizeE.byteSize, a24, a40]
  omega

/-- **A block owned or not in use at entry is apart from a header where `HdrH` says** (`Memory.notOut_blk`, for a
heap whose blocks hold the entry's unowned ones only). -/
theorem notOut_blk' {M : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt env.alloc M g lv)
    (hstk : env.alloc.top ≤ top.toNat) (hlv : ∀ b ∈ live, b ∉ own → b ∈ lv) {a n : Nat}
    (hH : HdrH live own top a n) {b : Hole} (hb : b ∈ lv) (hbo : b ∈ own ∨ b ∉ live) {x : Nat} (hx : b.Mem x) :
    ¬ (a ≤ x ∧ x < a + n) := by
  have hk := hA.1.2.2.1.block b hb
  have e2 := hA.1.2.1
  simp only [Hole.Mem, Hole.stop] at hx hk
  rintro ⟨h1, h3⟩
  rcases hH.2 with ⟨h4, -⟩ | ⟨c, hc, hco, h4, h5⟩
  · omega
  · have hne : b ≠ c := by rintro rfl; rcases hbo with h | h <;> contradiction
    have hd := live_disj hA hb (hlv c hc hco) hne
    simp only [Disj, Hole.stop] at hd h5
    omega

/-- The blocks' rearrangement of `counted_call`. -/
theorem perm_re (A C D E G : List Hole) (x y : Hole) :
    ((A ++ (C ++ x :: y :: D)) ++ (E ++ G)).Perm ((E ++ A) ++ ((x :: (C ++ (D ++ [y]))) ++ G)) := by
  refine List.perm_iff_count.2 fun a => ?_
  simp only [List.count_append, List.count_cons, List.count_nil]
  split_ifs <;> omega

/-- **The `counted` call itself** (label 259), from `S8` to `SC`. -/
theorem counted_call (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    (hstop : Stop env p Q τ f operands R0 m0) {B sbs : List Hole} {cp : Word} {q : Nat} {cbs1 cbs2 : List Hole}
    {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : S8 env top ret R0 m0 live obs τ operands B sbs cp q cbs1 cbs2 R M g lv) (h1 : R .x1 = L.s16.hi)
    (hk : ∀ R' M' g' lv', SC env top ret R0 m0 live own τ f operands ebs q cp cbs1 sbs R' M' g' lv' →
      At p i Q ret top rest 520 R' M') :
    At p i Q ret top rest 519 R M := by
  have hw := F.win
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hstk := F.stkK
  have hal := F.al
  have hsl := hw.stackLimit_ge
  have hae := F.hae
  have hC := hS.hc
  have eS : (spOf top).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have e32 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have e80 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have eCn : (colOf top).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
  have e16 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
  have hP := pf_eq f operands R0
  obtain ⟨hown, hnd, hFA, hHa, -⟩ := F.pre
  rw [F.hsp] at hFA hHa
  obtain ⟨h0, hA0, hown0, hτ0⟩ := F.hheap
  obtain ⟨hHF, ⟨bs0, hF0, hbs0⟩, hKept⟩ := hFA
  have u : ∀ r : Reg, r ≠ .x1 → updReg R .x1 (L.base + 0x410#64) r = R r := fun r h => Concat.upd_ne h
  -- the blocks
  set fB := flushesBufs m0 (R0 .x10).toNat with hfBd
  have hlnd : live.Nodup := canon_nodup hA0.1.2.2.1
  have hlvnd : lv.Nodup := canon_nodup hC.mem.1.2.2.1
  have hfBo : ∀ b ∈ fB, b ∈ own := fun b hb => hown ▸ List.mem_append_left _ hb
  have hobo : ∀ b ∈ obs, b ∈ own := fun b hb => hown ▸ List.mem_append_right _ hb
  have hfBob : ∀ b ∈ fB, b ∉ obs := fun b hb ho =>
    (List.nodup_append.1 (hown ▸ hnd)).2.2 b hb b ho rfl
  have hbaseI : ∀ b, b ∈ live.diff obs ↔ b ∈ live ∧ b ∉ obs := fun b => hlnd.mem_sdiff_iff
  have hbase : ∀ b ∈ live, b ∉ own → b ∈ live.diff obs := fun b hb hbo =>
    (hbaseI b).2 ⟨hb, fun h => hbo (hobo b h)⟩
  have hblv : ∀ b ∈ live.diff obs, b ∈ lv := fun b hb => hC.perm.mem_iff.2 (List.mem_append_right _ hb)
  have hnblv : ∀ b ∈ cbs2 ++ (cbs1 ++ ⟨q, 40⟩ :: B), b ∈ lv := fun b hb =>
    hC.perm.mem_iff.2 (List.mem_append_left _ hb)
  have hfBl : ∀ b ∈ fB, b ∈ live.diff obs := fun b hb => (hbaseI b).2 ⟨hown0 b (hfBo b hb), hfBob b hb⟩
  have hnew : ∀ b ∈ cbs2 ++ (cbs1 ++ ⟨q, 40⟩ :: B), b ∉ live.diff obs := fun b hb => (hC.new b hb).1
  -- the `Flushes`' header kept, so its buffers are as at entry
  have hxb : (R0 .x10).toNat + 48 ≤ 0xc0000000 := by
    rcases hHF.2 with ⟨-, h⟩ | ⟨b, hb, -, -, h⟩
    · exact h
    · have := F.live_bound hb; simp only [Hole.stop, GenF.Layouts.Flushes.byteSize] at this h; omega
  have hm : ∀ o1 o2 : Nat, o1 + o2 < 48 →
      memNat M ((R0 .x10).toNat + o1 + o2) = memNat m0 ((R0 .x10).toNat + o1 + o2) := fun o1 o2 ho => by
    unfold memNat
    rw [F.keep_hdr hC.frame hHF hbase (by rw [BitVec.toNat_ofNat]; omega)
      (by rw [BitVec.toNat_ofNat]; simp only [GenF.Layouts.Flushes.byteSize]; omega)]
  have hfB : flushesBufs M (R0 .x10).toNat = fB := by
    unfold flushesBufs; rw [hm _ _ (by decide), hm _ _ (by decide), hm _ _ (by decide), hm _ _ (by decide), hfBd]
    rfl
  have hc2 : ∀ b ∈ cbs2, b ∈ cbs2 ++ (cbs1 ++ ⟨q, 40⟩ :: B) := fun b hb => List.mem_append_left _ hb
  have hnown : ∀ b ∈ live.diff obs, b ∉ fB → b ∉ fB ++ cbs2 := fun b hb hbf h => by
    rcases List.mem_append.1 h with h | h
    · exact hbf h
    · exact hnew b (hc2 b h) hb
  have hnown' : ∀ b ∈ live, b ∉ own → b ∉ fB ++ cbs2 := fun b hb hbo =>
    hnown b (hbase b hb hbo) fun h => hbo (hfBo b h)
  have hnb' : ∀ b ∈ cbs1 ++ ⟨q, 40⟩ :: B, b ∉ fB ++ cbs2 := fun b hb h => by
    have hb' : b ∈ cbs2 ++ (cbs1 ++ ⟨q, 40⟩ :: B) := List.mem_append_right _ hb
    rcases List.mem_append.1 h with h | h
    · exact hnew b hb' (hfBl b h)
    · exact hS.cnew b h hb
  have hor : ∀ b, b ∉ live.diff obs → b ∈ own ∨ b ∉ live := fun b hb => by
    by_cases hl : b ∈ live
    · exact .inl (hobo b (Classical.byContradiction fun ho => hb ((hbaseI b).2 ⟨hl, ho⟩)))
    · exact .inr hl
  have hdr : ∀ a n, HdrH live own top a n → HdrH lv (fB ++ cbs2) (spOf top) a n :=
    fun a n h => ⟨h.1, h.2.imp (fun h' => ⟨by rw [eS]; omega, h'.2⟩)
      fun ⟨b, hb, hbo, h3, h4⟩ => ⟨b, hblv b (hbase b hb hbo), hnown' b hb hbo, h3, h4⟩⟩
  have hownd : (fB ++ cbs2).Nodup := by
    have h2 := (List.nodup_append.1 (hC.perm.nodup_iff.1 hlvnd)).1
    refine List.nodup_append.2 ⟨(List.nodup_append.1 (hown ▸ hnd)).1, (List.nodup_append.1 h2).1, ?_⟩
    intro a ha b hb e
    subst e
    exact hnew a (hc2 a hb) (hfBl a ha)
  have hownin : ∀ b ∈ fB ++ cbs2, b ∈ lv := fun b hb => by
    rcases List.mem_append.1 hb with h | h
    · exact hblv b (hfBl b h)
    · exact hnblv b (hc2 b h)
  have hcp : (⟨cp.toNat, alignSize (24 * (operands.length + 1))⟩ : Hole) ∈ cbs1 ++ ⟨q, 40⟩ :: B := by
    rw [hS.eB]; simp
  have hsbB : ∀ b ∈ sbs, b ∈ cbs1 ++ ⟨q, 40⟩ :: B := fun b hb => by rw [hS.eB]; simp [hb]
  have hq : (⟨q, 40⟩ : Hole) ∈ cbs1 ++ ⟨q, 40⟩ :: B := by simp
  have hc1 : ∀ b ∈ cbs1, b ∈ cbs1 ++ ⟨q, 40⟩ :: B := fun b hb => List.mem_append_left _ hb
  have hin : ∀ b ∈ cbs1 ++ ⟨q, 40⟩ :: B, b ∈ lv := fun b hb => hnblv b (List.mem_append_right _ hb)
  have hor' : ∀ b ∈ cbs1 ++ ⟨q, 40⟩ :: B, b ∈ own ∨ b ∉ live := fun b hb =>
    hor b (hnew b (List.mem_append_right _ hb))
  -- the `Flushes` kept since entry
  have hkl : ∀ (b : Hole) (y : Word), b ∈ live → b ∉ own → b.addr ≤ y.toNat → y.toNat < b.addr + b.size →
      M.getMem y = m0.getMem y := fun b y hb hbo h1 h3 =>
    hC.frame y (F.not_stepW_live hb (hbase b hb hbo) (by simp only [Hole.Mem, Hole.stop]; omega))
  have hF1 : FlushesAtH M (R0 .x10) f bs0 := by
    refine Memory.flushes_keep (W := fun a => M.getMem a ≠ m0.getMem a) (fun _ h => Classical.not_not.1 h)
      (fun o ho h => h ?_) hF0 fun b hb x h3 h4 h => h ?_
    · have e : ((R0 .x10) + BitVec.ofNat 64 o).toNat = (R0 .x10).toNat + o := toNat_add_ofNat (by omega)
      exact F.keep_hdr hC.frame hHF hbase (by rw [e]; omega)
        (by rw [e]; simp only [GenF.Layouts.Flushes.byteSize]; omega)
    · rcases List.mem_append.1 (hbs0.mem_iff.1 hb) with h' | h'
      · exact hC.frame x (F.not_stepW_live (hown0 b (hfBo b h')) (hfBl b h')
          (by simp only [Hole.Mem, Hole.stop]; omega))
      · exact hkl b x (hKept b h').1 (hKept b h').2.1 h3 h4
  have hpre : FormSliceAtH M (top + 18446744073709551440#64)
      [Model.constantRust Model.sepBytecodeRust, Model.colRust 0 0] ([⟨q, 40⟩] ++ cbs1) := by
    have e : top + 18446744073709551440#64 + 24#64 = colOf top := by rw [BitVec.add_assoc]; rfl
    have h := FormSliceAtH.cons hS.col (FormSliceAtH.nil (p := colOf top + 24#64)) (by rw [eCn]; simp; omega)
    rw [List.append_nil, ← e] at h
    exact FormSliceAtH.cons hS.cst h (by rw [e32]; simp; omega)
  have hcpb := Rv64mc.ProofF.Shared.alloc_block_bd hae hC.mem (hin _ hcp)
  have hsz := le_alignSize (24 * (operands.length + 1))
  simp only at hcpb
  refine ContractTH.call (F.hcnt f [Model.constantRust Model.sepBytecodeRust, Model.colRust 0 0]
    (Model.colRust (R0 .x11).toNat 1) ([headF R0] ++ operands) ebs ([⟨q, 40⟩] ++ cbs1) cbs2 sbs)
    (live := lv) (own := fB ++ cbs2) (τ := τ + (64 + concatP (ssOf R0 operands) + 40 + colP + colP)) F.hp
    (by body_at) (callee_site F.hL.counted F.hL.s16 h1) (by rw [hS.r2, eS]; omega) hC.static
    (by rw [hS.r2, eS]; omega) (by rw [hS.r2]; exact (hw.after hC.code).callee (by rw [eS]; omega)) hC.mem hownin
    hC.hi ?_ ?_ ?_
  · unfold CountedPre
    rw [u .x2 (by decide), u .x10 (by decide), u .x11 (by decide), u .x12 (by decide), u .x14 (by decide),
      u .x15 (by decide), hS.r2, hS.r10, hS.r11, hS.r12, hS.r14, hS.r15, hfB]
    refine ⟨rfl, hownd, ⟨hdr _ _ hHF, ⟨bs0, hF1, by rw [hfB]; exact hbs0⟩, fun b hb => ?_⟩, rfl, ?_, hpre,
      fun b hb => ?_, ?_, hS.cnt, by simp, .inr ⟨?_, .inr ⟨_, hin _ hcp, hnb' _ hcp, le_rfl, ?_⟩⟩, hS.cvs,
      fun b hb => ⟨hin b (hsbB b hb), hnb' b (hsbB b hb)⟩⟩
    · obtain ⟨k1, k2, k3⟩ := hKept b hb
      exact ⟨hblv b (hbase b k1 k2), hnown' b k1 k2, k3⟩
    · rw [e32]; exact ⟨by omega, .inl ⟨by rw [eS]; omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
    · rcases List.mem_append.1 hb with h | h
      · rw [List.mem_singleton] at h; subst h; exact ⟨hin _ hq, hnb' _ hq⟩
      · exact ⟨hin b (hc1 b h), hnb' b (hc1 b h)⟩
    · rw [e80]; exact ⟨by omega, .inl ⟨by rw [eS]; omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
    · exact hcpb.2.2.2
    · simp only [Hole.stop, GenF.Layouts.Form.byteSize, List.length_append, List.length_singleton]; omega
  · intro fr st r' m' ⟨h10', hr⟩
    refine hstop fr st r' m' ⟨h10', fun hroom => hr ?_⟩
    rw [u .x13 (by decide), hS.r13]
    unfold Room at hroom ⊢
    omega
  · intro r' m' g' lv' hA' hrel ⟨bufs, bs, hF', hbs, hperm, hfresh⟩ habi hfr' hst' hcode'
    rw [u .x10 (by decide), u .x13 (by decide), hS.r10, hS.r13] at hF'
    rw [hS.r2] at habi
    obtain ⟨a2, a8, a9, a18, -, -, a21, -, -, a24, -, -, -⟩ := Concat.abiRegs_upd habi
    -- the live set
    have hL : (live.diff obs).Perm (fB ++ live.diff own) := by
      have hn2 : (fB ++ live.diff own).Nodup := List.nodup_append.2 ⟨(List.nodup_append.1 (hown ▸ hnd)).1,
        hlnd.diff, fun a ha b hb e => by subst e; exact (hlnd.mem_sdiff_iff.1 hb).2 (hfBo a ha)⟩
      refine (List.perm_ext_iff_of_nodup hlnd.diff hn2).2 fun b => ?_
      rw [hbaseI, List.mem_append, hlnd.mem_sdiff_iff]
      constructor
      · rintro ⟨h, hn⟩
        by_cases ho : b ∈ own
        · rw [hown] at ho
          rcases List.mem_append.1 ho with ho | ho
          · exact .inl ho
          · exact absurd ho hn
        · exact .inr ⟨h, ho⟩
      · rintro (h | ⟨h, hn⟩)
        · exact ⟨hown0 b (hfBo b h), hfBob b h⟩
        · exact ⟨h, fun h' => hn (hobo b h')⟩
    have hdiff : (lv.diff (fB ++ cbs2)).Perm (dropB q cp operands.length cbs1 sbs ++ live.diff own) := by
      have hB' : (cbs2 ++ (cbs1 ++ (⟨q, 40⟩ : Hole) :: B)) ++ live.diff obs =
          (cbs2 ++ (cbs1 ++ (⟨q, 40⟩ : Hole) ::
            (⟨cp.toNat, alignSize (24 * (operands.length + 1))⟩ : Hole) :: sbs)) ++ live.diff obs := by
        rw [hS.eB]
      have h := ((hB' ▸ hC.perm).trans (List.Perm.append_left _ hL)).trans (perm_re _ _ _ _ _ _ _)
      have h' := h.diff_right (fB ++ cbs2)
      rwa [Concat.append_diff_self] at h'
    have hnoS : ∀ x : Word, env.stackLimit.toNat ≤ x.toNat → x.toNat < top.toNat →
        ¬ FlushesOut (updReg R .x1 (L.base + 0x410#64)) M x := fun x h3 h4 hx => by
      unfold FlushesOut at hx
      rw [u .x10 (by decide), hS.r10] at hx
      rcases hHF.2 with ⟨h5, -⟩ | ⟨b, hb, -, -, h5⟩
      · omega
      · have := F.live_bound hb; simp only [Hole.stop, GenF.Layouts.Flushes.byteSize] at this h5 hx; omega
    have hnoB : ∀ b ∈ lv, (b ∈ own ∨ b ∉ live) → ∀ x : Word, b.Mem x.toNat →
        ¬ FlushesOut (updReg R .x1 (L.base + 0x410#64)) M x := fun b hb hbo x hx h => by
      unfold FlushesOut at h
      rw [u .x10 (by decide), hS.r10] at h
      exact notOut_blk' hC.mem (by omega) (fun b hb hbo => hblv b (hbase b hb hbo)) hHF hb hbo hx h
    have hkeep : ∀ a : Word, top.toNat - 208 ≤ a.toNat → a.toNat < top.toNat → m'.getMem a = M.getMem a :=
      fun a h3 h4 => HeapW.keeps hfr' (by rw [u .x2 (by decide), hS.r2, eS]; omega) (hnoS a (by omega) h4)
        (by omega) (by omega)
    have hkb : ∀ b ∈ cbs1 ++ ⟨q, 40⟩ :: B, ∀ y : Word, b.Mem y.toNat → m'.getMem y = M.getMem y :=
      fun b hb y hy => hfr' y (Memory.notW_blk hw hC.mem (hin b hb) (hnb' b hb) hy
        (hnoB b (hin b hb) (hor' b hb) y hy))
    obtain ⟨hq1, hq2, hq3⟩ := hS.qb
    refine hk r' m' g' lv'
      { r2 := a2, r8 := a8.trans hS.r8, r9 := a9.trans hS.r9, r18 := a18.trans hS.r18, r21 := a21.trans hS.r21,
        r24 := a24.trans hS.r24, mem := hA',
        post := ⟨bufs, bs, hF', hbs, hperm.trans (hdiff.append_left bufs), fun b hb => ?_⟩,
        stops := fun b hb hbl => ?_, frame := ?_,
        saved := saved_keep (by omega) hC.saved fun a h3 h4 => hkeep a (by omega) h4,
        static := hst', code := hcode'.trans hC.code, cap0 := ?_, col := ?_,
        cvs := cvs_keep hS.cvs hcp hsbB hkb, s16 := ?_ }
    · rcases hfresh b hb with h | h
      · by_cases ho : b ∈ own
        · exact .inr ho
        · exact .inl fun hl => h (hblv b (hbase b hl ho))
      · rcases List.mem_append.1 h with h | h
        · exact .inr (hfBo b h)
        · exact (hor b (hnew b (hc2 b h))).symm
    · rw [← hP]
      by_cases hbv : b ∈ lv
      · rcases List.mem_append.1 (hC.perm.mem_iff.1 hbv) with h | h
        · have := (hC.new b h).2; omega
        · exact absurd ((hbaseI b).1 h).1 hbl
      · have := hrel.2 b hb hbv
        rw [u .x13 (by decide), hS.r13] at this
        omega
    · have h1' : FrameW (HeapW env live own FlushesOut R0 m0) m0 M := fun a ha =>
        hC.frame a fun hs => ha (hs.heapW hbase (by rw [F.hsp]))
      refine FrameH.trans h1' hfr' (fun a ⟨b, hb, hbo, hm⟩ => ⟨b, hblv b (hbase b hb hbo), hnown' b hb hbo, hm⟩)
        (by rw [u .x2 (by decide), hS.r2, F.hsp, eS]; omega) fun a ha => .inr (.inl ?_)
      unfold FlushesOut at ha ⊢
      rwa [u .x10 (by decide), hS.r10] at ha
    · rw [hkb _ hq _ (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)]; exact hS.cap0
    · refine formAtH_congr hS.col (fun o ho => ?_) fun y ⟨b, hb, hm⟩ => hkb b (hc1 b hb) y hm
      have e : (colOf top + BitVec.ofNat 64 o).toNat = top.toNat - 152 + o := by
        rw [toNat_add_ofNat (by rw [eCn]; omega), eCn]
      exact hkeep _ (by rw [e]; omega) (by rw [e]; omega)
    · rw [hkeep _ (by rw [e16]; omega) (by rw [e16]; omega)]; exact hS.s16

/-- **The two `col`s and `counted`** (labels 241 to 259), from `S6` to `SC`. -/
theorem calls (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    (hstop : Stop env p Q τ f operands R0 m0) {B sbs : List Hole} {cp : Word} {q : Nat} {R : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hS : S6 env top ret R0 m0 live obs τ operands B sbs cp q R M g lv)
    (h1 : R .x1 = L.s14.hi)
    (hk : ∀ cbs R' M' g' lv', SC env top ret R0 m0 live own τ f operands ebs q cp cbs sbs R' M' g' lv' →
      At p i Q ret top rest 520 R' M') :
    At p i Q ret top rest 483 R M :=
  col1 F hstop hS h1 fun cbs1 _ _ _ _ h7 h1' =>
    col2 F hstop h7 h1' fun _ _ _ _ _ h8 h2' => counted_call F hstop h8 h2' (hk cbs1)

/-- **The middle of `bytecode`** (labels 162 to 259): from `d1b`'s two exits (label 205 with no `Form`, label 164
with the index zero), `operands` dropped (`d2`), the heap's state back in `HC` (`s5_of`), the separator's buffer
(`sep`) and the calls (`calls`), to `SC` at label 260; the concatenation's pointer `cp` is the frame's word at
`sp + 40` in the drops' snapshot `Ms`. -/
theorem mid (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    (hstop : Stop env p Q τ f operands R0 m0) {q0 q1 : Nat} {Ms : MachineState} {g : LHeap} {Ls B : List Hole}
    {pc : Nat} {r : Reg → Word} {M : MachineState}
    (hD : DS env top ret R0 m0 live τ operands obs q0 q1 Ms g Ls B)
    (hpc : pc = 410 ∧ BitVec.ofNat 64 operands.length = 0#64 ∨
      pc = 328 ∧ BitVec.ofNat 64 operands.length ≠ 0#64 ∧ r .x23 = 0#64)
    (hX : X env top m0 Ms Ls (own2 Ms R0 q0 q1) (Ms.getMem (top + 18446744073709551448#64))
      (BitVec.ofNat 64 (operands.length + 1)) (formsB Ms (R0 .x13).toNat) (Ls.diff (own2 Ms R0 q0 q1)) r M)
    (h25 : r .x25 = m0.getMem (R0 .x13 + 8#64)) (h26 : r .x26 = BitVec.ofNat 64 operands.length)
    (h27 : r .x27 = m0.getMem (R0 .x13))
    (hk : ∀ q cbs sbs R' M' g' lv', SC env top ret R0 m0 live own τ f operands ebs q
      (Ms.getMem (top + 18446744073709551448#64)) cbs sbs R' M' g' lv' → At p i Q ret top rest 520 R' M') :
    At p i Q ret top rest pc r M :=
  d2 F hD hpc hX h25 h26 h27 fun _ _ hX' => by
    obtain ⟨sbs, _, hS5⟩ := s5_of F hD hX'
    exact sep F hstop hS5 fun q _ _ _ _ hS6 h1 => calls F hstop hS6 h1 fun cbs => hk q cbs sbs

/-- info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mid

/-- info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms calls

end Rv64mc.ProofF.Layout.Flushes.Bytecode
