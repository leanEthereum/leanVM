/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.NoneD

  **The `None` round's polynomial** (labels 297 to 332): the head's and the tail's headers stored (`nd_hdr`, to the
  cut `N304`), `concat` of the two (`nd_call`, to the cut `N308`), the head and the tail freed, the grind's
  numerator, to `Gd0` at label 212 or `Gd` at 333.

  ## Main definitions

  * `N304`: the headers stored; `N308`: `concat` returned

  ## Main results

  * `ns_len`, `tb_evec`, `ly_sw`, `at_add`, `bufH_top`, `nd_hdr`, `nd_call`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.NoneC

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open LeanVM.Parameters (E)

variable {X : Ctx} {need : Nat}

theorem ns_len {n : Nat} {t t' : Model.TState} {xs : List E} (h : (Model.TM.nextScalars n).run t = some (xs, t')) :
    xs.length = n :=
  Model.Returns.nextScalars n t xs t' h

/-- **A header over a `TB`** is an `EVecAtH`. -/
theorem tb_evec {M : MachineState} {a ptr : Word} {cap : Nat} {xs : List E} {bs : List Hole}
    (hc : M.getMem a = BitVec.ofNat 64 cap) (hp : M.getMem (a + 8#64) = ptr)
    (hl : M.getMem (a + 16#64) = BitVec.ofNat 64 xs.length) (h : TB M ptr cap xs bs) :
    EVecAtH M a (xs.map Model.limbs) bs := by
  obtain ⟨hbuf, hle, hlt, hpl, hel⟩ := h
  refine ⟨cap, ptr, bs, List.replicate xs.length [], ?_, ?_, ?_, by simpa using hle, hlt,
    by simpa [GenF.Layouts.E.byteSize] using hpl, by simpa [GenF.Layouts.E.byteSize] using hbuf, by simp,
    fun j hj _ => ⟨?_, by simp⟩, by simp⟩
  · simpa [GenF.Layouts.Vec.cap] using hc
  · simpa [GenF.Layouts.Vec.ptr] using hp
  · simpa [GenF.Layouts.Vec.len] using hl
  · simpa [GenF.Layouts.E.byteSize] using hel j (by simpa using hj)

/-- `ly` through a write set `SW` (`lp_sw` with `Rgy`). -/
theorem ly_sw (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {lv : List Hole} {lo hi : Nat}
    {M M' : MachineState} (hf : FrameW (SW X lv lo hi) M M') (hhi : hi ≤ 0xe8) (hlo : 0x98 ≤ lo) {g : LHeap}
    (hA : AllocAt X.env.alloc M g lv) (hl : ∀ b ∈ X.live, b ∈ lv) {k : Nat} {pt : List E} {c : E}
    {tk : Model.TState} {Q : Word} (hQ : X.pb Q ∈ lv) {r r' : Reg → Word} (h : Ly X k pt c tk Q r M)
    (hst : X.env.Static M') (hc : M'.code = M.code) (hR : Rgy X k r') (r2 : r' .x2 = X.sp) :
    Ly X k pt c tk Q r' M' := by
  obtain ⟨F, hE, hX, -, hk, hAc, hP⟩ := h
  exact ⟨Fr.sw O C hf hhi F hl hst hc r2, Eqs.sw O hf hhi F hA.1 hl hE, Fx.sw O C hf (by omega) hX, hR, hk, hAc,
    Pt.sw O C hf hA hl hQ (by omega) hlo hP⟩

/-- **`concat` returned** (label 308): the polynomial `[c0, claim + Σ tail] ++ tail` at `0xa0` owning `bp`, fresh;
the head (at `s4`) and the tail's buffer (at `s7`, capacity in `s2`) still in use, to free. -/
def N308 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q c0 t1 tail t2 bt cap bp, Ly X k pt c tk Q r M ∧
    (∃ h, AllocAt X.env.alloc M h (bp ++ (⟨(r .x20).toNat, alignSize 32⟩ :: bt) ++ X.pb Q :: X.live) ∧
      (∀ b ∈ bp, b ∉ (⟨(r .x20).toNat, alignSize 32⟩ :: bt) ++ X.pb Q :: X.live) ∧
      (∀ b ∈ ⟨(r .x20).toNat, alignSize 32⟩ :: bt, b ∉ X.pb Q :: X.live) ∧
      ∀ b ∈ X.pb Q :: X.live, b.stop ≤ X.τ + X.D) ∧
    Tr X t2 M ∧ M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k) ∧ X.e k = none ∧
    Model.TM.nextScalar.run tk = some (c0, t1) ∧ (Model.TM.nextScalars X.cs2).run t1 = some (tail, t2) ∧
    Poly X ([c0, c + Model.sumRust tail] ++ tail) bp M ∧
    r .x18 = BitVec.ofNat 64 cap ∧ BufH (r .x23) (16 * cap) bt ∧ cap < 2 ^ 64

/-- **The headers stored** (label 304): the head `[c0, claim + Σ tail]` at `0xb8` owning its block, the tail at `0xd0`
owning `bt`. -/
def N304 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q c0 t1 tail t2 bt cap, Ly X k pt c tk Q r M ∧
    HpR X Q (⟨(r .x20).toNat, alignSize 32⟩ :: bt) (X.τ + X.D + collectP X.cs2 + 32) M ∧ Tr X t2 M ∧
    M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k) ∧ X.e k = none ∧
    Model.TM.nextScalar.run tk = some (c0, t1) ∧ (Model.TM.nextScalars X.cs2).run t1 = some (tail, t2) ∧
    EVecAtH M (X.at_ 0xb8) ([c0, c + Model.sumRust tail].map Model.limbs) [⟨(r .x20).toNat, alignSize 32⟩] ∧
    EVecAtH M (X.at_ 0xd0) (tail.map Model.limbs) bt ∧
    r .x18 = BitVec.ofNat 64 cap ∧ BufH (r .x23) (16 * cap) bt ∧ cap < 2 ^ 64 ∧ tail.length ≤ cap

set_option rv_sym.heap true in
/-- **The headers** (labels 297 to 303): to `N304`. -/
theorem nd_hdr {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hN : ∀ R M, N304 X k R M → At X p i Q rest 608 R M)
    {R : Reg → Word} {M : MachineState} (h : N297 X k R M) : At X p i Q rest 594 R M := by
  obtain ⟨pt, c, tk, Qp, c0, t1, tail, t2, bt, cap, hNb, hc0, hcs⟩ := h
  have F := hNb.1.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have K : Unit → Nb X k pt c tk Qp c0 t1 tail t2 bt cap R M := fun _ => hNb
  clear hNb
  unfold At
  rv_introT hx2
  rv_symTH hp stop [608]
  obtain ⟨hLy, ⟨g, hA, hfr, hold, hhi⟩, T, -, -, s70, he, hns, hns2, -, -, a8, alo, ahi, x18, x25, hTB⟩ := K ()
  simp only [at_lit X (o := 0xb8) (k := 18446744073709551464) rfl, at_lit X (o := 0xc0) (k := 18446744073709551472) rfl,
    at_lit X (o := 0xc8) (k := 18446744073709551480) rfl, at_lit X (o := 0xd0) (k := 18446744073709551488) rfl,
    at_lit X (o := 0xd8) (k := 18446744073709551496) rfl, at_lit X (o := 0xe0) (k := 18446744073709551504) rfl]
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hg := hA.1
  have hl : ∀ b ∈ X.live, b ∈ (⟨(R .x20).toNat, alignSize 32⟩ :: bt) ++ X.pb Qp :: X.live := fun b hb =>
    List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  have hQ : X.pb Qp ∈ (⟨(R .x20).toNat, alignSize 32⟩ :: bt) ++ X.pb Qp :: X.live :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hf0 : FrameW (fun y => X.sp.toNat + 0xb8 ≤ y.toNat ∧ y.toNat < X.sp.toNat + 0xe8) M _ :=
    ((((((FrameW.refl _ M).setMem (a := X.at_ 0xb8) (v := 2#64) (by rw [O.at_toNat (by decide)]; omega)).setMem
      (a := X.at_ 0xc0) (v := R .x20) (by rw [O.at_toNat (by decide)]; omega)).setMem
      (a := X.at_ 0xc8) (v := 2#64) (by rw [O.at_toNat (by decide)]; omega)).setMem
      (a := X.at_ 0xd0) (v := R .x18) (by rw [O.at_toNat (by decide)]; omega)).setMem
      (a := X.at_ 0xd8) (v := R .x23) (by rw [O.at_toNat (by decide)]; omega)).setMem
      (a := X.at_ 0xe0) (v := R .x25) (by rw [O.at_toNat (by decide)]; omega)
  have hf : FrameW (SW X ((⟨(R .x20).toNat, alignSize 32⟩ :: bt) ++ X.pb Qp :: X.live) 0xa0 0xe8) M _ :=
    hf0.mono fun y h => .inr (.inl ⟨by omega, h.2⟩)
  have hst := X.env.static_frameW hSt hf fun a h => sw_static O C h
  have hbm : (⟨(R .x20).toNat, alignSize 32⟩ : Hole) ∈ (⟨(R .x20).toNat, alignSize 32⟩ :: bt) ++ X.pb Qp :: X.live :=
    List.mem_cons_self ..
  have hbl : (⟨(R .x20).toNat, alignSize 32⟩ : Hole) ∉ X.live := fun h =>
    hfr _ (List.mem_cons_self ..) (List.mem_cons_of_mem _ h)
  have hkb : ∀ y : Word, (R .x20).toNat ≤ y.toNat → y.toNat < (R .x20).toNat + 32 → _ := fun y h1 h2 =>
    blk_sw' O C hf hg hl hbm hbl (y := y) h1 (by simp only [alignSize_32]; omega)
  have hkA : ∀ y : Word, (X.sp.toNat + 0xb8 ≤ y.toNat ∧ y.toNat < X.sp.toNat + 0xe8) → Auto.KeepA X.env g y :=
    fun y hy => Auto.keepA_out hg (by omega)
  have t16 : (R .x20 + 16#64).toNat = (R .x20).toNat + 16 := toNat_add_ofNat (by omega)
  refine hN _ _ ⟨pt, c, tk, Qp, c0, t1, tail, t2, bt, cap,
    ly_sw O C hf (by decide) (by decide) hA hl hQ hLy hst (by simp only [MachineState.code_setMem])
      (by obtain ⟨a, b, c, d, e, f⟩ := hLy.2.2.2.1; exact ⟨a, b, c, d, e, f⟩) rfl,
    ⟨g, Auto.allocAt_frame hA hf0 hkA, hfr, hold, hhi⟩, Tr.keepU C T hf0 fun y h => loc_wrU O F ⟨by omega, h.2⟩,
    (slot_sw' O C hf (by decide) (.inl (by decide))).trans s70, he, hns, hns2, ?_, ?_, x18, ?_, hTB.2.2.1,
    hTB.2.1⟩ <;>
    try simp only [Tactic.rf]
  · refine tb_evec (cap := 2) ?_ ?_ ?_ ⟨.inr ⟨by decide, _, rfl, rfl, rfl⟩, by simp, by decide, by omega,
    fun j hj => ?_⟩
    · simp (disch := (apply at_ne O <;> norm_num)) only [MachineState.getMem_setMem_ne,
        MachineState.getMem_setMem_eq]
    · rw [at_b8_8]
      simp (disch := (apply at_ne O <;> norm_num)) only [MachineState.getMem_setMem_ne,
        MachineState.getMem_setMem_eq]
    · rw [at_b8_16]
      simp (disch := (apply at_ne O <;> norm_num)) only [MachineState.getMem_setMem_ne,
        MachineState.getMem_setMem_eq]
      rfl
    · rcases j with _ | _ | j
      · exact EAtH.keep (fun y h1 h2 => hkb y (by simpa using h1) (by simp at h2; omega)) (by simpa using hc0)
          (by simp; omega)
      · exact EAtH.keep (fun y h1 h2 => hkb y (by simp at h1; omega) (by simp at h2; omega)) (by simpa using hcs)
          (by simp; omega)
      · simp at hj
  · have ed8 : X.at_ 0xd0 + 8#64 = X.at_ 0xd8 := by unfold Ctx.at_; rw [BitVec.add_assoc]; rfl
    have ed16 : X.at_ 0xd0 + 16#64 = X.at_ 0xe0 := by unfold Ctx.at_; rw [BitVec.add_assoc]; rfl
    refine tb_evec (cap := cap) ?_ ?_ ?_ (hTB.keep fun d hd y h1 h2 => blk_sw' O C hf hg hl
      (List.mem_append_left _ (List.mem_cons_of_mem _ hd))
      (fun h => hfr d (List.mem_cons_of_mem _ hd) (List.mem_cons_of_mem _ h)) h1 h2)
    · simp (disch := (apply at_ne O <;> norm_num)) only [MachineState.getMem_setMem_ne,
        MachineState.getMem_setMem_eq]
      exact x18
    · rw [ed8]
      simp (disch := (apply at_ne O <;> norm_num)) only [MachineState.getMem_setMem_ne,
        MachineState.getMem_setMem_eq]
    · rw [ed16, MachineState.getMem_setMem_eq]
      exact x25
  · exact hTB.1

theorem at_add (X : Ctx) (o d : Nat) : X.at_ o + BitVec.ofNat 64 d = X.at_ (o + d) := by
  unfold Ctx.at_; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- A buffer's bytes in use end below the heap's top. -/
theorem bufH_top {ae : AllocEnv} {g : LHeap} {lv : List Hole} (hg : GhostOk ae g lv) {ptr : Word} {n : Nat}
    {bt : List Hole} (hB : BufH ptr n bt) (hbt : ∀ b ∈ bt, b ∈ lv) : n ≤ ae.top := by
  rcases hB with ⟨rfl, -⟩ | ⟨-, b, rfl, -, hs⟩
  · omega
  · obtain ⟨-, -, -, -, h2⟩ := hg.2.2.1.block b (hbt b (List.mem_singleton_self _))
    rw [hg.2.1] at h2
    have := le_alignSize n
    simp only [Hole.stop] at h2
    omega

set_option rv_sym.heap true in
/-- **`concat`** (labels 304 to 307): the polynomial at `0xa0`; to `N308`, or the stop without room. -/
theorem nd_call {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {nC : Nat}
    (hCV : ConcatVecEC X.env p L.concat.idx nC) (hnC : 0x150 + nC ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hstop : Stop X p Q)
    (hN : ∀ R M, N308 X k R M → At X p i Q rest 616 R M)
    {R : Reg → Word} {M : MachineState} (h : N304 X k R M) : At X p i Q rest 608 R M := by
  obtain ⟨pt, c, tk, Qp, c0, t1, tail, t2, bt, cap, hLy, hH, T, s70, he, hns, hns2, hE1, hE2, x18, hB, hcap, hlc⟩ := h
  have F := hLy.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hng := O.need_ge
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have eb8 : X.top + 18446744073709551464#64 = X.at_ 0xb8 := at_lit X rfl
  have ea0 : X.top + 18446744073709551440#64 = X.at_ 0xa0 := at_lit X rfl
  have ed0 : X.at_ 0xb8 + BitVec.ofNat 64 GenF.Layouts.Vec.byteSize = X.at_ 0xd0 := by
    unfold Ctx.at_; rw [BitVec.add_assoc]; rfl
  obtain ⟨g, hA, hfr, hold, hhi⟩ := hH
  have hg := hA.1
  have hlen : tail.length = X.cs2 := ns_len hns2
  have hcnt := cs2_eq F
  have hkn := hLy.2.2.2.2.1
  have htop : 16 * tail.length ≤ X.env.alloc.top := by
    have := bufH_top hg hB fun b hb => List.mem_append_left _ (List.mem_cons_of_mem _ hb)
    omega
  have hwf := O.win.winFacts
  unfold WinFacts at hwf
  have h8 : X.sp.toNat % 8 = 0 := by omega
  have K : Unit → (Ly X k pt c tk Qp R M ∧ Tr X t2 M) := fun _ => ⟨hLy, T⟩
  clear hLy T
  unfold At
  rv_introT hx2
  rv_symTH hp stop [616] with [hL, hnC] using [hCV [Model.limbs c0, Model.limbs (c + Model.sumRust tail)]
    (tail.map Model.limbs) [⟨(R .x20).toNat, alignSize 32⟩] bt
    ((⟨(R .x20).toNat, alignSize 32⟩ :: bt) ++ X.pb Qp :: X.live) [] (X.τ + X.D + collectP X.cs2 + 32)]
  all_goals try simp only [at_lit X (o := 0xb8) (k := 18446744073709551464) rfl,
    at_lit X (o := 0xc0) (k := 18446744073709551472) rfl, at_lit X (o := 0xc8) (k := 18446744073709551480) rfl,
    at_lit X (o := 0xd0) (k := 18446744073709551488) rfl, at_lit X (o := 0xd8) (k := 18446744073709551496) rfl,
    at_lit X (o := 0xe0) (k := 18446744073709551504) rfl, at_lit X (o := 0xa0) (k := 18446744073709551440) rfl]
  · simp only [EVecAtH, PVecAtH, VecAtH, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
      at_add, Nat.reduceAdd] at hE1
    exact hE1
  · simp only [EVecAtH, PVecAtH, VecAtH, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
      at_add, Nat.reduceAdd] at hE2
    exact hE2
  · exact fun b hb => List.mem_append_left _ hb
  · right
    rw [O.at_toNat (by decide)]
    simp only [vecB, GenF.Layouts.Vec.byteSize]
    refine ⟨?_, .inr ?_⟩
    · rw [inWindow_iff, BitVec.toNat_ofNat]; omega
    · rw [show X.top + 18446744073709551280#64 = X.sp from rfl, hsp]; omega
  · rw [O.at_toNat (by decide)]
    simp only [vecB, GenF.Layouts.Vec.byteSize]
    exact .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩)
  · rw [O.at_toNat (by decide)]
    simp only [vecB, GenF.Layouts.Vec.byteSize]
    exact .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩)
  · simp only [eB, GenF.Layouts.E.byteSize, List.length_map, List.length_cons, List.length_nil]
    omega
  · exact ⟨g, hA, by simp, hhi⟩
  · intro fr st r' m' ⟨h10, hs⟩ ha
    refine hstop fr st r' m' ⟨h10, .inl fun hr => hs ?_⟩ ha
    obtain ⟨-, -, -, -, -, -, hl1, -⟩ := hE1
    obtain ⟨-, -, -, -, -, -, hl2, -⟩ := hE2
    simp only [GenF.Layouts.Vec.len, at_add, Nat.reduceAdd, List.length_map, List.length_cons,
      List.length_nil] at hl1 hl2
    simp only [concatBytes, updReg_apply, reduceCtorEq, ite_false, Tactic.rf, GenF.Layouts.Vec.len,
      GenF.Layouts.Vec.byteSize, at_add, Nat.reduceAdd, hl1, hl2, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show tail.length < 2 ^ 64 by omega)]
    rw [show GenF.Layouts.E.byteSize * (2 + tail.length) = 16 * X.count by
      simp only [GenF.Layouts.E.byteSize]; omega]
    exact (room_round F (by omega) hr).2
  · obtain ⟨h', live', hA', -, ⟨bufs, hperm, hbn, hEV⟩, -⟩ := hret1_16
    obtain ⟨hLy, T⟩ := K ()
    have hA1 := allocAt_perm hA' hperm
    have hl : ∀ b ∈ X.live, b ∈ (⟨(R .x20).toNat, alignSize 32⟩ :: bt) ++ X.pb Qp :: X.live := fun b hb =>
      List.mem_append_right _ (List.mem_cons_of_mem _ hb)
    have hQ : X.pb Qp ∈ (⟨(R .x20).toNat, alignSize 32⟩ :: bt) ++ X.pb Qp :: X.live :=
      List.mem_append_right _ (List.mem_cons_self ..)
    have hfw : FrameW (fun y => StepW X.env ((⟨(R .x20).toNat, alignSize 32⟩ :: bt) ++ X.pb Qp :: X.live) X.sp y ∨
        (X.sp.toNat + 0xa0 ≤ y.toNat ∧ y.toNat < X.sp.toNat + 0xe8)) M m1 := fun a ha => hret1_14 a fun hw => ha (by
      simp only [HeapW, MayWriteH, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hw
      rcases hw with hw | hw | hw | hw
      · exact .inl (.inl hw)
      · rw [ea0, O.at_toNat (by decide)] at hw
        simp only [vecB, GenF.Layouts.Vec.byteSize] at hw
        have hw' : X.sp.toNat + 0xa0 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0xe8 := by omega
        exact .inr hw'
      · exact .inl (.inr (.inr (.inl hw)))
      · exact .inl (.inr (.inr (.inr hw))))
    have hf : FrameW (SW X ((⟨(R .x20).toNat, alignSize 32⟩ :: bt) ++ X.pb Qp :: X.live) 0xa0 0xe8) M m1 :=
      hfw.mono fun y h => h.elim .inl fun h => .inr (.inl h)
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, ea0] at hEV
    refine hN _ _ ⟨pt, c, tk, Qp, c0, t1, tail, t2, bt, cap, bufs,
      ly_sw O C hf (by decide) (by decide) hA hl hQ hLy hret1_15 hret1_17 hLy.2.2.2.1 rfl,
      ⟨h', by simp only [Tactic.rf, List.append_assoc]; exact hA1, by simp only [Tactic.rf]; exact hbn,
        by simp only [Tactic.rf]; exact hfr, hold⟩,
      Tr.keepU C T hfw fun y h => h.elim (fun h => h.heapW (fun b hb _ => hl b hb) (by rw [F.2.1]; omega))
        (fun h => loc_wrU O F ⟨by omega, h.2⟩),
      (slot_sw' O C hf (by decide) (.inl (by decide))).trans s70, he, hns, hns2, ?_, x18, hB, hcap⟩
    simpa only [Poly, List.map_append, List.map_cons, List.map_nil] using hEV

end Rv64mc.ProofF.Transcript.Sumcheck
