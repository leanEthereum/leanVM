/-
  Rv64mcFaithful.ProofF.Bus.FromElemForms.Drop

  **`from_elem::<Vec<Form>>` for `n = 0`, the element's drop** (wave B2), labels 166 to 256: each form's terms'
  buffer freed where its capacity is not zero (the forms have no term, so the monomials' loop is dead), then the
  element's buffer, each through `deallocate` and the inlined `used -= size` (`Shared/Lemmas/Free.lean`'s
  `free_site`), on the heap's state `HS` with the element's blocks still to free.

  ## Main definitions

  * `Ex`, `DSt`, `D176`, `N174`, `D217`, `D256`

  ## Main results

  * `Ex.of`, `dsite`, `d166`, `dstep`, `dnext`, `dloop`
-/

import Rv64mcFaithful.ProofF.Bus.FromElemForms.Cuts

namespace Rv64mc.ProofF.Bus.FromElemForms

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.GenF.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal (Link tmpl)

/-- **The element at `a1`**: its buffer's capacity `cap0`, pointer `ptr0` and block `buf`, its forms' blocks
`ebs`. -/
structure Ex (m : MachineState) (a1 : Word) (fs : List Form) (be : List Hole) (cap0 : Nat) (ptr0 : Word)
    (buf : List Hole) (ebs : List (List Hole)) : Prop where
  c0 : m.getMem a1 = BitVec.ofNat 64 cap0
  p0 : m.getMem (a1 + 8#64) = ptr0
  l0 : m.getMem (a1 + 16#64) = BitVec.ofNat 64 fs.length
  le : fs.length ≤ cap0
  pw : ptr0.toNat + 24 * cap0 < 2 ^ 64
  bf : BufH ptr0 (24 * cap0) buf
  el : ebs.length = fs.length
  f : ∀ j (h : j < fs.length) (h' : j < ebs.length), FormAtH m (ptr0 + BitVec.ofNat 64 (24 * j)) fs[j] ebs[j]
  bs : be = buf ++ ebs.flatten

theorem Ex.of {m : MachineState} {a1 : Word} {fs : List Form} {be : List Hole} (h : FormsAtH m a1 fs be) :
    ∃ cap0 ptr0 buf ebs, Ex m a1 fs be cap0 ptr0 buf ebs := by
  obtain ⟨cap0, ptr0, buf, ebs, hc0, hp0, hl0, hle, -, hpw, hbuf, hel, hf, hbs⟩ := h
  exact ⟨cap0, ptr0, buf, ebs, by simpa using hc0, hp0, hl0, hle, hpw, hbuf, hel, hf, hbs⟩

/-- **The drop's frame facts**: `sp`, `a0` in `s9`, `a1` in `s10`, the saves, the memory frame, the static data, the
code. -/
def DSt (env : EnvH) (top ret : Word) (regs : Reg → Word) (m : MachineState) (live be : List Hole) (R : Reg → Word)
    (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551376#64 ∧ R .x25 = regs .x10 ∧ R .x26 = regs .x11) ∧
  (∀ a : Word, top.toNat - 104 ≤ a.toNat → a.toNat < top.toNat → M.getMem a = (mem0 m top ret regs).getMem a) ∧
  FrameW (Wr env top live be) m M ∧ env.Static M ∧ M.code = m.code

/-- **The forms' loop** (label 176): form `j < k` next, the forms after it and the buffer still to free. -/
def D176 (env : EnvH) (top ret : Word) (regs : Reg → Word) (m : MachineState) (live be : List Hole) (k : Nat)
    (ptr0 : Word) (buf : List Hole) (ebs : List (List Hole)) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  DSt env top ret regs m live be R M ∧
  (R .x8 = BitVec.ofNat 64 k ∧ R .x9 = BitVec.ofNat 64 j ∧ R .x18 = ptr0 ∧ R .x19 = 0xa0002010#64 ∧
    R .x21 = 0xa0002008#64) ∧ j < k ∧
  HS env live be m M ((ebs.drop j).flatten ++ buf) (live.diff be)

/-- **The element's buffer next** (label 217). -/
def D217 (env : EnvH) (top ret : Word) (regs : Reg → Word) (m : MachineState) (live be : List Hole) (ptr0 : Word)
    (buf : List Hole) (R : Reg → Word) (M : MachineState) : Prop :=
  DSt env top ret regs m live be R M ∧ R .x18 = ptr0 ∧ HS env live be m M buf (live.diff be)

/-- **Everything freed** (label 256), the empty result's words in `s1` and `s2`. -/
def D256 (env : EnvH) (top ret : Word) (regs : Reg → Word) (m : MachineState) (live be : List Hole)
    (R : Reg → Word) (M : MachineState) : Prop :=
  DSt env top ret regs m live be R M ∧ R .x9 = 0#64 ∧ R .x18 = 8#64 ∧ HS env live be m M [] (live.diff be)

/-- **Form `j` freed** (label 174). -/
def N174 (env : EnvH) (top ret : Word) (regs : Reg → Word) (m : MachineState) (live be : List Hole) (k : Nat)
    (ptr0 : Word) (buf : List Hole) (ebs : List (List Hole)) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  DSt env top ret regs m live be R M ∧
  (R .x8 = BitVec.ofNat 64 k ∧ R .x9 = BitVec.ofNat 64 j ∧ R .x18 = ptr0 ∧ R .x19 = 0xa0002010#64 ∧
    R .x21 = 0xa0002008#64) ∧ j < k ∧
  HS env live be m M ((ebs.drop (j + 1)).flatten ++ buf) (live.diff be)

section Drop

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
  {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
  {fs : List Form} {be : List Hole}

/-- **A drop site's free**: after the call and `used -= size`, the frame facts and the heap's state without the
freed block. -/
theorem dsite (F : Fx env p i L need Q ret top rest regs m live τ fs be) {R regsC r1 : Reg → Word}
    {M m1 : MachineState} {h : LHeap} {lv : List Hole} {b : Hole} {rem fin : List Hole}
    (hst : DSt env top ret regs m live be R M) (hat : AllocAt env.alloc M h lv) (hn : (b :: rem).Nodup)
    (hin : ∀ c ∈ b :: rem, c ∈ lv ∧ c ∈ be) (hd : lv.diff (b :: rem) = fin) (hlo : ∀ c ∈ live, c ∉ be → c ∈ lv)
    (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m.getMem a)
    (hC2 : regsC .x2 = top + 18446744073709551376#64) (h10 : regsC .x10 = 0xa0002010#64)
    (h11 : (regsC .x11).toNat = b.addr) (h13 : alignSize (regsC .x13).toNat = b.size)
    (hf : ∀ a, ¬ DeallocW env h.list regsC M a → m1.getMem a = M.getMem a)
    (hpost : DeallocPost h.list regsC M r1 m1) (hS1 : env.Static m1) (hc1 : m1.code = M.code) :
    (∀ r' : Reg → Word, r' .x2 = R .x2 → r' .x25 = R .x25 → r' .x26 = R .x26 →
      DSt env top ret regs m live be r' (m1.setMem allocA (m1.getMem allocA - r1 .x11))) ∧
      HS env live be m (m1.setMem allocA (m1.getMem allocA - r1 .x11)) rem fin := by
  obtain ⟨hR, hsv, hF, -, hcode⟩ := hst
  have hlim := F.lim
  have e240 : (top + 18446744073709551376#64).toNat = top.toNat - 240 := toNat_neg (k := 240) rfl (by omega)
  obtain ⟨hHS, hWr, hab, hS', hc'⟩ := free_site F.hae (top := top) hC2 (by rw [e240]; omega) (by rw [e240]; omega)
    hat hn hin hd hlo hkp h10 h11 h13 hf hpost hS1 hc1
  refine ⟨fun r' h2 h25 h26 => ⟨⟨h2.trans hR.1, h25.trans hR.2.1, h26.trans hR.2.2⟩, fun a h1 h2 => ?_,
    FrameW.trans hF hWr fun _ h => h, hS', hc'.trans hcode⟩, hHS⟩
  rw [← hsv a h1 h2]
  exact hab a (by rw [BitVec.le_def, e240]; omega)

set_option maxHeartbeats 15000 in -- one executor run over labels 166 to 176 or 217
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 166 to 176 or 217**: the element's length and buffer read; the heap's state with every block of the
element to free. -/
theorem d166 (F : Fx env p i L need Q ret top rest regs m live τ fs be) {g : LHeap}
    (hA : AllocAt env.alloc m g live) (hst : env.Static m) {cap0 : Nat} {ptr0 : Word} {buf : List Hole}
    {ebs : List (List Hole)} (hE : Ex m (regs .x11) fs be cap0 ptr0 buf ebs) {R : Reg → Word} {M : MachineState}
    (hC : C166 top ret regs m R M)
    (h176 : ∀ R M, D176 env top ret regs m live be fs.length ptr0 buf ebs 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 352, ret, top⟩ :: rest, R, M⟩)
    (h217 : ∀ R M, D217 env top ret regs m live be ptr0 buf R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 434, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 332, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hx2 := F.x2
  have hlim := F.lim
  have hw := F.win
  obtain ⟨-, hnd, -, -, -, h11a, h11b, h11c, -⟩ := F.pre
  rw [hx2] at h11a
  obtain ⟨hR, hn, rfl⟩ := hC
  have hMm := Mm.mem0 (ret := ret) hA (le_refl _) hx2 (by omega) hst hw
  have hWS := hMm.2.2.2.2.1
  have hA1 : L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo = 0xa0002008#64 := hL.d_ALLOCATOR_1.trans F.hD.2.1
  have r8 : (mem0 m top ret regs).getMem (regs .x11 + 8#64) = ptr0 :=
    (hMm.up hx2 (by omega) (by rw [toNat_add_lt (by omega)]; omega)).trans hE.p0
  have r16 : (mem0 m top ret regs).getMem (regs .x11 + 16#64) = BitVec.ofNat 64 fs.length :=
    (hMm.up hx2 (by omega) (by rw [toNat_add_lt (by omega)]; omega)).trans hE.l0
  have hk64 : fs.length < 2 ^ 64 := by have := hE.le; have := hE.pw; omega
  -- the heap's state and the frame facts
  obtain ⟨g', hA', -⟩ := hMm.1
  have hHS : HS env live be m (mem0 m top ret regs) (ebs.flatten ++ buf) (live.diff be) := by
    have hbs := hE.bs
    refine ⟨g', live, hA', ?_, fun b hb => ?_, ?_, fun c hc _ => hc, fun c hc a ha => hMm.inLive hc hc ha⟩
    · rw [hbs] at hnd; exact List.perm_append_comm.nodup_iff.1 hnd
    · have hb' : b ∈ be := by rw [hbs]; exact List.perm_append_comm.mem_iff.1 hb
      exact ⟨F.sub b hb', hb'⟩
    · rw [hbs]; exact List.Perm.diff_left live List.perm_append_comm
  have hD : ∀ R', R' .x2 = top + 18446744073709551376#64 → R' .x25 = regs .x10 → R' .x26 = regs .x11 →
      DSt env top ret regs m live be R' (mem0 m top ret regs) := fun R' h2 h25 h26 =>
    ⟨⟨h2, h25, h26⟩, fun _ _ _ => rfl,
      fun a ha => mem0_frame (env := env) (by omega) a fun ⟨h1, h2⟩ => ha (.inl ⟨by omega, h2⟩),
      hMm.2.2.2.1, hMm.2.2.2.2.2⟩
  rv_introT hR
  rv_symTH hp stop [352, 434] with [hL] using []
  -- no form
  · rw [r16] at hc
    have hk0 : fs.length = 0 := by
      have := congrArg BitVec.toNat hc
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at this
    have he : ebs = [] := List.eq_nil_of_length_eq_zero (hE.el.trans hk0)
    subst he
    exact h217 _ _ ⟨hD _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..),
      (Tactic.rf_get_x18 ..).trans r8, by simpa using hHS⟩
  -- the forms' loop
  · rw [r16] at hc
    have hk0 : 0 < fs.length := Nat.pos_of_ne_zero fun h => hc (by rw [h])
    exact h176 _ _ ⟨hD _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..),
      ⟨(Tactic.rf_get_x8 ..).trans r16, Tactic.rf_get_x9 .., (Tactic.rf_get_x18 ..).trans r8,
        (Tactic.rf_get_x19 ..).trans (by rw [hA1]; rfl), (Tactic.rf_get_x21 ..).trans hA1⟩, hk0,
      by simpa using hHS⟩

set_option maxHeartbeats 100000 in -- one executor run over labels 176 to 174, its free and the dead monomials' loop
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 176 to 174**: form `j`'s terms' buffer freed where its capacity is not zero. -/
theorem dstep (F : Fx env p i L need Q ret top rest regs m live τ fs be) {cap0 : Nat} {ptr0 : Word}
    {buf : List Hole} {ebs : List (List Hole)} (hE : Ex m (regs .x11) fs be cap0 ptr0 buf ebs) {j : Nat}
    {R : Reg → Word} {M : MachineState} (hC : D176 env top ret regs m live be fs.length ptr0 buf ebs j R M)
    (hk : ∀ R M, N174 env top ret regs m live be fs.length ptr0 buf ebs j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 348, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 352, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hlim := F.lim
  obtain ⟨nD, hDe, hnD⟩ := F.hDe
  have hstk := F.stk
  have hnt := F.pre.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hst, ⟨h8, h9, h18, h19, h21⟩, hj, hHS⟩ := hC
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hjl : j < ebs.length := by rw [hE.el]; exact hj
  obtain ⟨capj, ptrj, bufj, tbs, hcj, hpj, hlj, -, -, hpwj, hbufj, htl, -, hbsj⟩ := hE.f j hj hjl
  simp only [GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
    BitVec.add_zero] at hcj hpj hlj
  simp only [GenF.Layouts.VecUsizeE.byteSize] at hpwj hbufj
  have hft : fs[j].terms = [] := hnt _ (List.getElem_mem hj)
  rw [hft] at hlj htl
  have htn : tbs = [] := List.eq_nil_of_length_eq_zero htl
  subst htn
  simp only [List.flatten_nil, List.append_nil] at hbsj
  have hdj : ebs.drop j = ebs[j] :: ebs.drop (j + 1) := _root_.List.drop_eq_getElem_cons hjl
  -- the element's buffer, still to free
  have hc0 : 0 < cap0 := by have := hE.le; omega
  obtain ⟨Bb, hbuf, hBa, hBs⟩ : ∃ Bb : Hole, buf = [Bb] ∧ Bb.addr = ptr0.toNat ∧ Bb.size = alignSize (24 * cap0) := by
    rcases hE.bf with ⟨h0, -⟩ | ⟨-, b, hb, h1, h2⟩
    · omega
    · exact ⟨b, hb, h1, h2⟩
  have hBr : Bb ∈ (ebs.drop j).flatten ++ buf := by simp [hbuf]
  have hBb := hs_block F.hae hHS hBr
  rw [hBa, hBs] at hBb
  have hal := Shared.le_alignSize (24 * cap0)
  have hpw := hE.pw
  have hle := hE.le
  have hX : True → BitVec.ofNat 64 j <<< 4 + BitVec.ofNat 64 j <<< 3 = BitVec.ofNat 64 (24 * j) := fun _ => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have eA : True → ∀ o, o < 24 → (ptr0 + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o).toNat =
      ptr0.toNat + 24 * j + o := fun _ o ho => by
    rw [toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega)]
  have rd : True → ∀ o, o < 24 → M.getMem (ptr0 + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o) =
      m.getMem (ptr0 + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o) := fun _ o ho =>
    hs_read hHS hBr (by simp only [Hole.Mem, Hole.stop, hBa, hBs]; rw [eA trivial o ho]; omega)
  have hR := And.intro hst.1 (And.intro h8 (And.intro h9 (And.intro h18 (And.intro h19 h21))))
  rv_introT hR
  rv_symTH hp stop [348] with [hL] using [free_contract F.hae hDe h lv ⟨ptrj.toNat, alignSize (40 * capj)⟩]
  all_goals
    have rd0 : M.getMem (ptr0 + (BitVec.ofNat 64 j <<< 4 + BitVec.ofNat 64 j <<< 3)) = BitVec.ofNat 64 capj := by
      have := rd trivial 0 (by omega)
      rw [BitVec.add_zero] at this
      rw [hX trivial, this, hcj]
    have rd8 : M.getMem (ptr0 + (BitVec.ofNat 64 j <<< 4 + BitVec.ofNat 64 j <<< 3) + 8#64) = ptrj := by
      rw [hX trivial, rd trivial 8 (by omega), hpj]
    have rd16 : M.getMem (ptr0 + (BitVec.ofNat 64 j <<< 4 + BitVec.ofNat 64 j <<< 3) + 16#64) = 0#64 := by
      rw [hX trivial, rd trivial 16 (by omega), hlj]; rfl
    have e0 : (ptr0 + (BitVec.ofNat 64 j <<< 4 + BitVec.ofNat 64 j <<< 3)).toNat = ptr0.toNat + 24 * j := by
      rw [hX trivial, toNat_add_lt (by omega)]
    have e8 := eA trivial 8 (by omega)
    have e16 := eA trivial 16 (by omega)
    rw [← hX trivial] at e8 e16
  · rw [inWindow_iff, e16]; omega
  · rw [e16]; omega
  · rw [inWindow_iff, e8]; omega
  · rw [e8]; omega
  · rw [inWindow_iff, e0]; omega
  · rw [e0]; omega
  -- no terms' buffer
  · rw [rd0] at hc
    have hcz : capj = 0 := by
      have := congrArg BitVec.toNat hc
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    have hbj : bufj = [] := by
      rcases hbufj with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · simp [hcz] at h
    rw [hdj, hbsj, hbj] at hHS
    exact hk _ _ ⟨⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 ..⟩, hst.2⟩,
      ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩,
      hj, by simpa using hHS⟩
  · exact hst.2.2.2.1
  -- the monomials' loop: dead, the form having no term
  rotate_left 4
  iterate 10 exact absurd rd16 (by assumption)
  -- the terms' buffer freed
  all_goals
    rw [rd0] at hc
    have hcz : capj ≠ 0 := fun h => hc (by rw [h])
    have hbj : bufj = [⟨ptrj.toNat, alignSize (40 * capj)⟩] := by
      rcases hbufj with ⟨h, -⟩ | ⟨-, ⟨ba, bs⟩, hb, h1, h2⟩
      · omega
      · simp only at h1 h2; rw [hb, h1, h2]
    rw [hdj, hbsj, hbj] at hn hin hd
    simp only [List.flatten_cons, List.cons_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have h40 : ∀ w : Word, w = BitVec.ofNat 64 capj → alignSize (w <<< 5 + w <<< 3).toNat = alignSize (40 * capj) :=
      fun w hw => by
        subst hw
        congr 1
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        omega
  · exact freePre_intro hat hbl rfl (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; rw [rd8]) rfl
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h40 _ rd0)
  · exact (F.win.callee (by rw [toNat_neg (k := 240) rfl (by omega)]; omega)).after hst.2.2.2.2
  · exact (F.win.after (by rw [‹m1.code = M.code›, hst.2.2.2.2])).noCodeAt (by decide) (by decide)
  · obtain ⟨hSt, hHS'⟩ := dsite F hst hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; rw [rd8])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h40 _ rd0)
    exact hk _ _ ⟨hSt _ ((Tactic.rf_get_x2 ..).trans hst.1.1.symm) ((Tactic.rf_get_x25 ..).trans hst.1.2.1.symm)
      ((Tactic.rf_get_x26 ..).trans hst.1.2.2.symm),
      ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..⟩,
      hj, hHS'⟩

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 174 to 176 or 217**: the next form, or the element's buffer after the last. -/
theorem dnext (F : Fx env p i L need Q ret top rest regs m live τ fs be) {ptr0 : Word} {buf : List Hole}
    {ebs : List (List Hole)} (hel : ebs.length = fs.length) {j : Nat} {R : Reg → Word} {M : MachineState}
    (hC : N174 env top ret regs m live be fs.length ptr0 buf ebs j R M)
    (h176 : ∀ R M, D176 env top ret regs m live be fs.length ptr0 buf ebs (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 352, ret, top⟩ :: rest, R, M⟩)
    (h217 : ∀ R M, D217 env top ret regs m live be ptr0 buf R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 434, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 348, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  obtain ⟨hst, ⟨h8, h9, h18, h19, h21⟩, hj, hHS⟩ := hC
  have hk64 : True → fs.length < 2 ^ 64 := fun _ => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hk24⟩ := F.pre
    simp only [GenF.Layouts.Form.byteSize] at hk24; omega
  have hj' : True → j < fs.length := fun _ => hj
  have hR := And.intro hst.1 (And.intro h8 (And.intro h9 (And.intro h18 (And.intro h19 h21))))
  clear hj
  rv_introT hR
  rv_symTH hp stop [352, 434] with [] using []
  all_goals
    have hj := hj' trivial
    have hk := hk64 trivial
    have e1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [e1] at hc
  -- the last form
  · have hj1 : j + 1 = fs.length := by
      have := congrArg BitVec.toNat hc
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    rw [hj1, ← hel, List.drop_length] at hHS
    exact h217 _ _ ⟨⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 ..⟩, hst.2⟩,
      Tactic.rf_get_x18 .., by simpa using hHS⟩
  -- the next
  · have hj1 : j + 1 < fs.length := by
      rcases Nat.lt_or_ge (j + 1) fs.length with h | h
      · exact h
      · exact absurd (by rw [show j + 1 = fs.length by omega]) hc
    exact h176 _ _ ⟨⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 ..⟩, hst.2⟩,
      ⟨Tactic.rf_get_x8 .., (Tactic.rf_get_x9 ..).trans e1, Tactic.rf_get_x18 .., Tactic.rf_get_x19 ..,
        Tactic.rf_get_x21 ..⟩, hj1, hHS⟩

/-- **Labels 176 to 217**, by `Total.loop` on the forms left. -/
theorem dloop (F : Fx env p i L need Q ret top rest regs m live τ fs be) {cap0 : Nat} {ptr0 : Word}
    {buf : List Hole} {ebs : List (List Hole)} (hE : Ex m (regs .x11) fs be cap0 ptr0 buf ebs)
    (h217 : ∀ R M, D217 env top ret regs m live be ptr0 buf R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 434, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, D176 env top ret regs m live be fs.length ptr0 buf ebs j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 352, ret, top⟩ :: rest, R, M⟩ := by
  intro j0 R0 M0 hC0
  refine Total.loop (I := rvIsa) (fun d R M => ∃ j, d = fs.length - j ∧
    D176 env top ret regs m live be fs.length ptr0 buf ebs j R M) (fun d R M hI ih => ?_) _ R0 M0 ⟨j0, rfl, hC0⟩
  obtain ⟨j, rfl, hC⟩ := hI
  have hj := hC.2.2.1
  exact dstep F hE hC fun R M h => dnext F hE.el h
    (fun R M h' => ih _ _ _ (by omega) ⟨j + 1, rfl, h'⟩) h217

end Drop

end Rv64mc.ProofF.Bus.FromElemForms
