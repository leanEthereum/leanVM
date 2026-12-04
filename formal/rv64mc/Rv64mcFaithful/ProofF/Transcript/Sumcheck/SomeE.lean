/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.SomeE

  **The `Some f` round's polynomial** (labels 172 to 182): the head's and the tail's headers stored (`sd_hdr`, to the
  cut `S179`), `concat` of the two (`sd_call`, to the cut `S183`).

  ## Main definitions

  * `S179`: the headers stored; `S183`: `concat` returned

  ## Main results

  * `lw_sw`, `lw_free`, `sd_hdr`, `sd_call`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.SomeD

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open LeanVM.Parameters (E)

variable {X : Ctx} {need : Nat}

/-- `Lw` through a write set `SW`. -/
theorem lw_sw (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {lv : List Hole} {lo hi : Nat}
    {M M' : MachineState} (hf : FrameW (SW X lv lo hi) M M') (hhi : hi ≤ 0xe8) (hlo : 0x98 ≤ lo) {g : LHeap}
    (hA : AllocAt X.env.alloc M g lv) (hl : ∀ b ∈ X.live, b ∈ lv) {k : Nat} {f : E} {pt : List E} {c : E}
    {tk : Model.TState} {Q : Word} (hQ : X.pb Q ∈ lv) {r r' : Reg → Word} (h : Lw X k f pt c tk Q r M)
    (hst : X.env.Static M') (hc : M'.code = M.code) (h19 : r' .x19 = X.regs .x11) (r2 : r' .x2 = X.sp) :
    Lw X k f pt c tk Q r' M' := by
  obtain ⟨F, hE, hX, -, hk, hAc, hP, he, h48, h50⟩ := h
  exact ⟨Fr.sw O C hf hhi F hl hst hc r2, Eqs.sw O hf hhi F hA.1 hl hE, Fx.sw O C hf (by omega) hX, h19, hk, hAc,
    Pt.sw O C hf hA hl hQ (by omega) hlo hP, he, (slot_sw' O C hf (by decide) (.inl (by omega))).trans h48,
    (slot_sw' O C hf (by decide) (.inl (by omega))).trans h50⟩

/-- **`Lw` through a free** writing a step's set of the blocks `lv` still in use after it (`ly_free`'s shape). -/
theorem lw_free (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {lv : List Hole}
    {M M' : MachineState} (hf : FrameW (fun y => StepW X.env lv X.sp y) M M') {g : LHeap}
    (hg : GhostOk X.env.alloc g lv) (hl : ∀ b ∈ X.live, b ∈ lv) {k : Nat} {f : E} {pt : List E} {c : E}
    {tk : Model.TState} {Q : Word} (hQ : X.pb Q ∈ lv) {r r' : Reg → Word} (h : Lw X k f pt c tk Q r M)
    (hst : X.env.Static M') (hc : M'.code = M.code) (h19 : r' .x19 = X.regs .x11) (r2 : r' .x2 = X.sp) :
    Lw X k f pt c tk Q r' M' := by
  have hf' : FrameW (SW X lv 0xa0 0xa0) M M' := hf.mono fun y h => .inl h
  obtain ⟨F, hE, hX, -, hk, hAc, ⟨h60, h90, h88, hlen, hel, hin, hnl⟩, he, h48, h50⟩ := h
  refine ⟨Fr.sw O C hf' (by decide) F hl hst hc r2, Eqs.sw O hf' (by decide) F hg hl hE,
    Fx.sw O C hf' (by decide) hX, h19, hk, hAc, ⟨(slot_sw' O C hf' (by decide) (by decide)).trans h60,
    (slot_sw' O C hf' (by decide) (by decide)).trans h90, (slot_sw' O C hf' (by decide) (by decide)).trans h88,
    hlen, fun i hi => ?_, hin, hnl⟩, he, (slot_sw' O C hf' (by decide) (by decide)).trans h48,
    (slot_sw' O C hf' (by decide) (by decide)).trans h50⟩
  have hbk := hg.2.2.1.block _ hQ
  rw [hg.1, hg.2.1] at hbk
  simp only [Ctx.pb, Hole.stop] at hbk
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hal := le_alignSize (GenF.Layouts.E.byteSize * X.n)
  simp only [GenF.Layouts.E.byteSize] at hal hbk
  have hx : (Q + BitVec.ofNat 64 (16 * i)).toNat = Q.toNat + 16 * i := toNat_add_ofNat (by omega)
  refine EAtH.keep (fun y h1 h2 => blk_sw' O C hf' hg hl hQ hnl ?_ ?_) (hel i hi) (by omega)
  · simp only [Ctx.pb]; omega
  · simp only [Ctx.pb, GenF.Layouts.E.byteSize]; omega

/-- **The headers stored** (label 179): the head `[claim + f Σ tail]` at `0xb8` owning its block (at `s0`), the tail
at `0xd0` owning `bt`; `1` in `s4`. -/
def S179 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q f tail t2 bt cap, Lw X k f pt c tk Q r M ∧ r .x20 = 1#64 ∧
    HpR X Q (⟨(r .x8).toNat, alignSize 16⟩ :: bt) (X.τ + X.D + collectP X.cs1 + 16) M ∧ Tr X t2 M ∧
    M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k) ∧ (Model.TM.nextScalars X.cs1).run tk = some (tail, t2) ∧
    EVecAtH M (X.at_ 0xb8) ([c + f * Model.sumRust tail].map Model.limbs) [⟨(r .x8).toNat, alignSize 16⟩] ∧
    EVecAtH M (X.at_ 0xd0) (tail.map Model.limbs) bt ∧
    r .x26 = BitVec.ofNat 64 cap ∧ BufH (r .x23) (16 * cap) bt ∧ cap < 2 ^ 64 ∧ tail.length ≤ cap

set_option rv_sym.heap true in
/-- **The headers** (labels 172 to 178): to `S179`. -/
theorem sd_hdr {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hN : ∀ R M, S179 X k R M → At X p i Q rest 358 R M)
    {R : Reg → Word} {M : MachineState} (h : S172 X k R M) : At X p i Q rest 344 R M := by
  obtain ⟨pt, c, tk, Qp, f, tail, t2, bt, cap, hd, hNw, x8, hEh⟩ := h
  subst x8
  have F := hNw.1.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have K : Unit → Nw X k f pt c tk Qp tail t2 bt cap (R .x8) R M := fun _ => hNw
  clear hNw
  unfold At
  rv_introT hx2
  rv_symTH hp stop [358]
  obtain ⟨hLw, ⟨g, hA, hfr, hold, hhi⟩, T, s70, hns2, -, a8, alo, ahi, x26, x25, hTB⟩ := K ()
  simp only [at_lit X (o := 0xb8) (k := 18446744073709551464) rfl, at_lit X (o := 0xc0) (k := 18446744073709551472) rfl,
    at_lit X (o := 0xc8) (k := 18446744073709551480) rfl, at_lit X (o := 0xd0) (k := 18446744073709551488) rfl,
    at_lit X (o := 0xd8) (k := 18446744073709551496) rfl, at_lit X (o := 0xe0) (k := 18446744073709551504) rfl]
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hg := hA.1
  have hl : ∀ b ∈ X.live, b ∈ (⟨(R .x8).toNat, alignSize 16⟩ :: bt) ++ X.pb Qp :: X.live := fun b hb =>
    List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  have hQ : X.pb Qp ∈ (⟨(R .x8).toNat, alignSize 16⟩ :: bt) ++ X.pb Qp :: X.live :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hf0 : FrameW (fun y => X.sp.toNat + 0xb8 ≤ y.toNat ∧ y.toNat < X.sp.toNat + 0xe8) M _ :=
    ((((((FrameW.refl _ M).setMem (a := X.at_ 0xb8) (v := 1#64) (by rw [O.at_toNat (by decide)]; omega)).setMem
      (a := X.at_ 0xc0) (v := R .x8) (by rw [O.at_toNat (by decide)]; omega)).setMem
      (a := X.at_ 0xc8) (v := 1#64) (by rw [O.at_toNat (by decide)]; omega)).setMem
      (a := X.at_ 0xd0) (v := R .x26) (by rw [O.at_toNat (by decide)]; omega)).setMem
      (a := X.at_ 0xd8) (v := R .x23) (by rw [O.at_toNat (by decide)]; omega)).setMem
      (a := X.at_ 0xe0) (v := R .x25) (by rw [O.at_toNat (by decide)]; omega)
  have hf : FrameW (SW X ((⟨(R .x8).toNat, alignSize 16⟩ :: bt) ++ X.pb Qp :: X.live) 0xa0 0xe8) M _ :=
    hf0.mono fun y h => .inr (.inl ⟨by omega, h.2⟩)
  have hst := X.env.static_frameW hSt hf fun a h => sw_static O C h
  have hbm : (⟨(R .x8).toNat, alignSize 16⟩ : Hole) ∈ (⟨(R .x8).toNat, alignSize 16⟩ :: bt) ++ X.pb Qp :: X.live :=
    List.mem_cons_self ..
  have hbl : (⟨(R .x8).toNat, alignSize 16⟩ : Hole) ∉ X.live := fun h =>
    hfr _ (List.mem_cons_self ..) (List.mem_cons_of_mem _ h)
  have hkb : ∀ y : Word, (R .x8).toNat ≤ y.toNat → y.toNat < (R .x8).toNat + 16 → _ := fun y h1 h2 =>
    blk_sw' O C hf hg hl hbm hbl (y := y) h1 (by simp only [alignSize_16]; omega)
  have hkA : ∀ y : Word, (X.sp.toNat + 0xb8 ≤ y.toNat ∧ y.toNat < X.sp.toNat + 0xe8) → Auto.KeepA X.env g y :=
    fun y hy => Auto.keepA_out hg (by omega)
  refine hN _ _ ⟨pt, c, tk, Qp, f, tail, t2, bt, cap,
    lw_sw O C hf (by decide) (by decide) hA hl hQ hLw hst (by simp only [MachineState.code_setMem]) hLw.2.2.2.1 rfl,
    rfl, ⟨g, Auto.allocAt_frame hA hf0 hkA, hfr, hold, hhi⟩, Tr.keepU C T hf0 fun y h => loc_wrU O F ⟨by omega, h.2⟩,
    (slot_sw' O C hf (by decide) (.inl (by decide))).trans s70, hns2, ?_, ?_, x26, ?_, hTB.2.2.1,
    hTB.2.1⟩ <;>
    try simp only [Tactic.rf]
  · refine tb_evec (cap := 1) ?_ ?_ ?_
      ⟨.inr ⟨by decide, _, rfl, rfl, rfl⟩, by simp, by decide, by omega, fun j hj => ?_⟩
    · simp (disch := (apply at_ne O <;> norm_num)) only [MachineState.getMem_setMem_ne,
        MachineState.getMem_setMem_eq]
    · rw [at_b8_8]
      simp (disch := (apply at_ne O <;> norm_num)) only [MachineState.getMem_setMem_ne,
        MachineState.getMem_setMem_eq]
    · rw [at_b8_16]
      simp (disch := (apply at_ne O <;> norm_num)) only [MachineState.getMem_setMem_ne,
        MachineState.getMem_setMem_eq]
      rfl
    · rcases j with _ | j
      · exact EAtH.keep (fun y h1 h2 => hkb y (by simpa using h1) (by simp at h2; omega)) (by simpa using hEh)
          (by simp; omega)
      · simp at hj
  · have ed8 : X.at_ 0xd0 + 8#64 = X.at_ 0xd8 := by unfold Ctx.at_; rw [BitVec.add_assoc]; rfl
    have ed16 : X.at_ 0xd0 + 16#64 = X.at_ 0xe0 := by unfold Ctx.at_; rw [BitVec.add_assoc]; rfl
    refine tb_evec (cap := cap) ?_ ?_ ?_ (hTB.keep fun d hd y h1 h2 => blk_sw' O C hf hg hl
      (List.mem_append_left _ (List.mem_cons_of_mem _ hd))
      (fun h => hfr d (List.mem_cons_of_mem _ hd) (List.mem_cons_of_mem _ h)) h1 h2)
    · simp (disch := (apply at_ne O <;> norm_num)) only [MachineState.getMem_setMem_ne,
        MachineState.getMem_setMem_eq]
      exact x26
    · rw [ed8]
      simp (disch := (apply at_ne O <;> norm_num)) only [MachineState.getMem_setMem_ne,
        MachineState.getMem_setMem_eq]
    · rw [ed16, MachineState.getMem_setMem_eq]
      exact x25
  · exact hTB.1

/-- **`concat` returned** (label 183): the polynomial `[claim + f Σ tail] ++ tail` at `0xa0` owning `bp`, fresh; the
head (at `s0`) and the tail's buffer (at `s7`, capacity in `s10`) still in use, to free. -/
def S183 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q f tail t2 bt cap bp, Lw X k f pt c tk Q r M ∧ r .x20 = 1#64 ∧
    (∃ h, AllocAt X.env.alloc M h (bp ++ (⟨(r .x8).toNat, alignSize 16⟩ :: bt) ++ X.pb Q :: X.live) ∧
      (∀ b ∈ bp, b ∉ (⟨(r .x8).toNat, alignSize 16⟩ :: bt) ++ X.pb Q :: X.live) ∧
      (∀ b ∈ ⟨(r .x8).toNat, alignSize 16⟩ :: bt, b ∉ X.pb Q :: X.live) ∧
      ∀ b ∈ X.pb Q :: X.live, b.stop ≤ X.τ + X.D) ∧
    Tr X t2 M ∧ M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k) ∧
    (Model.TM.nextScalars X.cs1).run tk = some (tail, t2) ∧ Poly X ([c + f * Model.sumRust tail] ++ tail) bp M ∧
    r .x26 = BitVec.ofNat 64 cap ∧ BufH (r .x23) (16 * cap) bt ∧ cap < 2 ^ 64

set_option rv_sym.heap true in
/-- **`concat`** (labels 179 to 182): the polynomial at `0xa0`; to `S183`, or the stop without room. -/
theorem sd_call {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {nC : Nat}
    (hCV : ConcatVecEC X.env p L.concat.idx nC) (hnC : 0x150 + nC ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hstop : Stop X p Q)
    (hN : ∀ R M, S183 X k R M → At X p i Q rest 366 R M)
    {R : Reg → Word} {M : MachineState} (h : S179 X k R M) : At X p i Q rest 358 R M := by
  obtain ⟨pt, c, tk, Qp, f, tail, t2, bt, cap, hLw, x20, hH, T, s70, hns2, hE1, hE2, x26, hB, hcap, hlc⟩ := h
  have F := hLw.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hng := O.need_ge
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have ea0 : X.top + 18446744073709551440#64 = X.at_ 0xa0 := at_lit X rfl
  obtain ⟨g, hA, hfr, hold, hhi⟩ := hH
  have hg := hA.1
  have hlen : tail.length = X.cs1 := ns_len hns2
  have hcnt := cs1_eq F
  have h2c : 2 ≤ X.count := F.1.2.2.2.2.1
  have hkn := hLw.2.2.2.2.1
  have htop : 16 * tail.length ≤ X.env.alloc.top := by
    have := bufH_top hg hB fun b hb => List.mem_append_left _ (List.mem_cons_of_mem _ hb)
    omega
  have hwf := O.win.winFacts
  unfold WinFacts at hwf
  have h8 : X.sp.toNat % 8 = 0 := by omega
  have K : Unit → (Lw X k f pt c tk Qp R M ∧ Tr X t2 M) := fun _ => ⟨hLw, T⟩
  clear hLw T
  unfold At
  rv_introT hx2
  rv_symTH hp stop [366] with [hL, hnC] using [hCV [Model.limbs (c + f * Model.sumRust tail)]
    (tail.map Model.limbs) [⟨(R .x8).toNat, alignSize 16⟩] bt
    ((⟨(R .x8).toNat, alignSize 16⟩ :: bt) ++ X.pb Qp :: X.live) [] (X.τ + X.D + collectP X.cs1 + 16)]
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
    rw [show GenF.Layouts.E.byteSize * (1 + tail.length) = 16 * X.count by
      simp only [GenF.Layouts.E.byteSize]; omega]
    exact (room_round1 F (by omega) hr).2
  · obtain ⟨h', live', hA', -, ⟨bufs, hperm, hbn, hEV⟩, -⟩ := hret1_16
    obtain ⟨hLw, T⟩ := K ()
    have hA1 := allocAt_perm hA' hperm
    have hl : ∀ b ∈ X.live, b ∈ (⟨(R .x8).toNat, alignSize 16⟩ :: bt) ++ X.pb Qp :: X.live := fun b hb =>
      List.mem_append_right _ (List.mem_cons_of_mem _ hb)
    have hQ : X.pb Qp ∈ (⟨(R .x8).toNat, alignSize 16⟩ :: bt) ++ X.pb Qp :: X.live :=
      List.mem_append_right _ (List.mem_cons_self ..)
    have hfw : FrameW (fun y => StepW X.env ((⟨(R .x8).toNat, alignSize 16⟩ :: bt) ++ X.pb Qp :: X.live) X.sp y ∨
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
    have hf : FrameW (SW X ((⟨(R .x8).toNat, alignSize 16⟩ :: bt) ++ X.pb Qp :: X.live) 0xa0 0xe8) M m1 :=
      hfw.mono fun y h => h.elim .inl fun h => .inr (.inl h)
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, ea0] at hEV
    refine hN _ _ ⟨pt, c, tk, Qp, f, tail, t2, bt, cap, bufs,
      lw_sw O C hf (by decide) (by decide) hA hl hQ hLw hret1_15 hret1_17 hLw.2.2.2.1 rfl, x20,
      ⟨h', by simp only [Tactic.rf, List.append_assoc]; exact hA1, by simp only [Tactic.rf]; exact hbn,
        by simp only [Tactic.rf]; exact hfr, hold⟩,
      Tr.keepU C T hfw fun y h => h.elim (fun h => h.heapW (fun b hb _ => hl b hb) (by rw [F.2.1]; omega))
        (fun h => loc_wrU O F ⟨by omega, h.2⟩),
      (slot_sw' O C hf (by decide) (.inl (by decide))).trans s70, hns2, ?_, x26, hB, hcap⟩
    simpa only [Poly, List.map_append, List.map_cons, List.map_nil] using hEV

end Rv64mc.ProofF.Transcript.Sumcheck
