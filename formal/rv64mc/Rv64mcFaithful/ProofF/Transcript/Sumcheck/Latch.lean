/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.Latch

  **The end of `sumcheck`'s push** (labels 443 to 455, 69 to 71): the new claim stored at `0x78`, `0x80`, the round's
  polynomial freed (`DeallocSpecTC.site`, none for capacity `0`), to the latch's cut `Lat` at label 69 (`free_ok`);
  then the next equality's address, to `Rd (k + 1)` or, after the last round, the `Ok` exit (`latch_ok`).

  ## Main definitions

  * `WL`: the write set of the stores and the free; `Lat`: the cut at label 69

  ## Main results

  * `wL_wrU`, `wL_s`, `wL_static`, `slot_wL`, `pt_wL`, `lat_of`, `eqAt_succ`, `eqAt_inj`
  * `free_ok`, `latch_ok`, `push_part` (`Parts.push`)
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Push
import Rv64mcFaithful.ProofF.Transcript.Sumcheck.OkExit

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open LeanVM.Parameters (E)

variable {X : Ctx} {need : Nat}

/-- **The latch's cut** (label 69): round `k` pushed, the polynomial freed, the new claim at `0x78`, `0x80`. -/
def Lat (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c t' Q, LoopN X k pt c t' Q r M ∧ Hp X Q M ∧ Tr X t' M ∧ M.getMem (X.at_ 0x78) = (Model.limbs c).1 ∧
    M.getMem (X.at_ 0x80) = (Model.limbs c).2

/-- **The stores' and the free's write set**: a step's with the point's buffer and the entry's blocks in use, the
allocator's static, the claim's two slots. -/
def WL (X : Ctx) (Q y : Word) : Prop :=
  StepW X.env (X.pb Q :: X.live) X.sp y ∨ y = allocA ∨ y = X.at_ 0x78 ∨ y = X.at_ 0x80

theorem wL_wrU (O : X.Ok need) {r : Reg → Word} {M : MachineState} (F : Fr X r M) {Q y : Word} (h : WL X Q y) :
    WrU X y := by
  have hAd : allocA.toNat = X.env.alloc.heap := by rw [O.alloc]; rfl
  have := O.sp_toNat; have := O.room'
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hwf := O.win.winFacts; unfold WinFacts at hwf
  rcases h with h | rfl | rfl | rfl
  · exact h.heapW (fun c hc _ => List.mem_cons_of_mem _ hc) (by rw [F.2.1]; omega)
  · exact HeapW.static (by rw [hAd]) (by rw [hAd]; omega)
  · exact loc_wrU O F (loc_at O (by decide))
  · exact loc_wrU O F (loc_at O (by decide))

theorem wL_s (O : X.Ok need) {Q y : Word} (h : WL X Q y) :
    y.toNat < X.top.toNat - 0x68 ∨ X.top.toNat ≤ y.toNat := by
  have hAd : allocA.toNat = X.env.alloc.heap := by rw [O.alloc]; rfl
  have := O.sp_toNat; have := O.room'
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  left
  rcases h with h | rfl | rfl | rfl
  · rcases h with h | h | h | ⟨h1, h2, -⟩
    · omega
    · exact h.elim
    · omega
    · omega
  · rw [hAd]; omega
  · have := O.at_toNat (o := 0x78) (by decide); omega
  · have := O.at_toNat (o := 0x80) (by decide); omega

theorem wL_static (O : X.Ok need) {Q y : Word} (h : WL X Q y) :
    y.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ y.toNat := by
  have hAd : allocA.toNat = X.env.alloc.heap := by rw [O.alloc]; rfl
  have := O.room'; have := X.env.layout
  rcases h with h | rfl | rfl | rfl
  · exact h.static_apart
  · rw [hAd]; have := X.env.alloc_ok; have := X.env.stat_le_stack
    have hwf := O.win.winFacts; unfold WinFacts at hwf; omega
  · have := O.at_toNat (o := 0x78) (by decide); omega
  · have := O.at_toNat (o := 0x80) (by decide); omega

/-- A frame slot other than the claim's is outside `WL`. -/
theorem slot_wL (O : X.Ok need) {Q : Word} {o : Nat} (ho : o < 0x150) (h1 : o ≠ 0x78) (h2 : o ≠ 0x80) :
    ¬ WL X Q (X.at_ o) := by
  rintro (h | h | h | h)
  · exact slot_stepW O ho h
  · exact at_ne_A O ho h
  · exact at_ne O ho (by decide) h1 h
  · exact at_ne O ho (by decide) h2 h

/-- A word of the point's buffer is outside `WL`. -/
theorem pt_wL (O : X.Ok need) {Q : Word} (hin : InHeapB X.env (X.pb Q)) {y : Word} (h1 : Q.toNat ≤ y.toNat)
    (h2 : y.toNat < Q.toNat + 16 * X.n) : ¬ WL X Q y := by
  have hAd : allocA.toNat = X.env.alloc.heap := by rw [O.alloc]; rfl
  have := O.room'
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have := le_alignSize (16 * X.n)
  have hwf := O.win.winFacts; unfold WinFacts at hwf
  unfold InHeapB Ctx.pb at hin
  simp only [GenF.Layouts.E.byteSize] at hin
  rintro ((⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨-, -, hp⟩) | rfl | rfl | rfl)
  · omega
  · exact h
  · omega
  · exact hp ⟨X.pb Q, List.mem_cons_self .., by simp, by
      unfold Ctx.pb; simp only [Hole.Mem, Hole.stop, GenF.Layouts.E.byteSize]; omega⟩
  · rw [hAd] at h1 h2; omega
  · have := O.at_toNat (o := 0x78) (by decide); omega
  · have := O.at_toNat (o := 0x80) (by decide); omega

/-- **`Lat` from round `k`'s pushed state** after the stores and the free. -/
theorem lat_of (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {k : Nat} {pt : List E} {c : E}
    {t' : Model.TState} {Q : Word} {r r' : Reg → Word} {M Mf : MachineState} {g h : LHeap} {lv : List Hole}
    (hLp : LoopN X k pt c t' Q r M) (hg : GhostOk X.env.alloc g lv) (hl : ∀ b ∈ X.live, b ∈ lv) (T : Tr X t' M)
    (hf : FrameW (WL X Q) M Mf) (hst : X.env.Static Mf) (hc : Mf.code = M.code) (hR : RgN X k r')
    (r2 : r' .x2 = X.sp) (hA : AllocAt X.env.alloc Mf h (X.pb Q :: X.live)) (hhi : h.list.hi ≤ X.τ + X.D)
    (h78 : Mf.getMem (X.at_ 0x78) = (Model.limbs c).1) (h80 : Mf.getMem (X.at_ 0x80) = (Model.limbs c).2) :
    Lat X k r' Mf := by
  obtain ⟨F, hE, hX, -, hk, hAc, ⟨p60, p90, p88, hlen, hel, hin, hnl⟩, h98⟩ := hLp
  have hWU : ∀ y, WL X Q y → WrU X y := fun y h => wL_wrU O F h
  have hs : ∀ o, o < 0x150 → o ≠ 0x78 → o ≠ 0x80 → Mf.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o h1 h2 h3 => hf _ (slot_wL O h1 h2 h3)
  obtain ⟨x0, x8, x10, x18, x20, x28, x30, x38, x58, x68⟩ := hX
  refine ⟨pt, c, t', Q, ⟨Fr.keepU O F hf hWU (fun y h => wL_s O h) hst hc r2,
    eqs_keep F.1 (fun y h1 h2 => hf y fun h => eqsU_lv F hg hl y h1 h2 (hWU y h)) hE,
    ⟨(hs _ (by decide) (by decide) (by decide)).trans x0, (hs _ (by decide) (by decide) (by decide)).trans x8,
      (hs _ (by decide) (by decide) (by decide)).trans x10, (hs _ (by decide) (by decide) (by decide)).trans x18,
      (hs _ (by decide) (by decide) (by decide)).trans x20, (hs _ (by decide) (by decide) (by decide)).trans x28,
      (hs _ (by decide) (by decide) (by decide)).trans x30, (hs _ (by decide) (by decide) (by decide)).trans x38,
      (hs _ (by decide) (by decide) (by decide)).trans x58, (hs _ (by decide) (by decide) (by decide)).trans x68⟩,
    hR, hk, hAc, ⟨(hs _ (by decide) (by decide) (by decide)).trans p60,
      (hs _ (by decide) (by decide) (by decide)).trans p90, (hs _ (by decide) (by decide) (by decide)).trans p88,
      hlen, fun j hj => ?_, hin, hnl⟩, (hs _ (by decide) (by decide) (by decide)).trans h98⟩,
    ⟨h, hA, hhi⟩, Tr.keepU C T hf hWU, h78, h80⟩
  have hin' := hin
  unfold InHeapB Ctx.pb at hin'
  simp only [GenF.Layouts.E.byteSize] at hin'
  have := le_alignSize (16 * X.n)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have := X.env.stackLimit.isLt
  have ej : ∀ o, o ≤ 8 → (Q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o).toNat = Q.toNat + 16 * j + o :=
    fun o ho => by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have he := hel j hj
  unfold EAtH at he ⊢
  simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1] at he ⊢
  exact ⟨(hf _ (pt_wL O hin (by rw [ej 0 (by omega)]; omega) (by rw [ej 0 (by omega)]; omega))).trans he.1,
    (hf _ (pt_wL O hin (by rw [ej 8 (by omega)]; omega) (by rw [ej 8 (by omega)]; omega))).trans he.2⟩

set_option rv_sym.heap true in
/-- **The claim stored, the polynomial freed** (labels 443 to 455): to `Lat` at label 69. -/
theorem free_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {needF : Nat}
    (hDe : DeallocSpecTC X.env p L.deallocate.idx needF) (hnF : 0x150 + needF ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hlat : ∀ R M, Lat X k R M → At X p i Q rest 138 R M)
    {R : Reg → Word} {M : MachineState} (h : P443 X k R M) : At X p i Q rest 886 R M := by
  obtain ⟨pt, c, t', Qp, poly, bp, hLp, ⟨g, hA, hfr, hst⟩, hPo, T, h8, h23, h10, h11⟩ := h
  have F := hLp.1
  have hR := hLp.2.2.2.1
  obtain ⟨r18, r19, r20, r21, r22, r24, r26, r27⟩ := id hR
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hnr := O.room
  have hng := O.need_ge
  simp only [GenF.Needs.Verifier.Transcript.Sumcheck] at hng
  have hae := O.alloc
  have hAd : allocA.toNat = X.env.alloc.heap := by rw [hae]; rfl
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hl : ∀ b ∈ X.live, b ∈ bp ++ X.pb Qp :: X.live := fun b hb =>
    List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  have hg := hA.1
  obtain ⟨buf', hbuf', rfl⟩ := hPo.blocks
  obtain ⟨cap, ptr, -, -, hcap, hptr, -, -, hlt, hpl, -, -, -, -⟩ := hPo
  rw [hcap, hptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hbuf'
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, Ctx.at_eq, BitVec.add_assoc, BitVec.reduceAdd]
    at hcap hptr
  have hx8 : R .x8 = BitVec.ofNat 64 cap := h8.trans (by rw [at_a0]; exact hcap)
  have hx23 : R .x23 = ptr := h23.trans (by rw [at_a8]; exact hptr)
  clear h8 h23
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have e78 : X.top + 18446744073709551400#64 = X.at_ 0x78 := by rw [Ctx.at_eq]; rfl
  have e80 : X.top + 18446744073709551408#64 = X.at_ 0x80 := by rw [Ctx.at_eq]; rfl
  have n78 : X.at_ 0x80 ≠ X.at_ 0x78 := at_ne O (by decide) (by decide) (by decide)
  have hcap0 : cap ≠ 0 → BitVec.ofNat 64 cap ≠ 0#64 := fun h0 he => by
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    exact h0 this
  have hM2 : ∀ v w : Word, FrameW (fun y => y = X.at_ 0x78 ∨ y = X.at_ 0x80) M
      ((M.setMem (X.at_ 0x78) v).setMem (X.at_ 0x80) w) := fun v w =>
    ((FrameW.refl _ M).setMem (.inl rfl)).setMem (.inr rfl)
  have hkA : ∀ y : Word, (y = X.at_ 0x78 ∨ y = X.at_ 0x80) → Auto.KeepA X.env g y := fun y hy => by
    rcases hy with rfl | rfl
    · have := O.at_toNat (o := 0x78) (by decide); exact Auto.keepA_out hg (by omega)
    · have := O.at_toNat (o := 0x80) (by decide); exact Auto.keepA_out hg (by omega)
  have h78 : ∀ v w : Word, ((M.setMem (X.at_ 0x78) v).setMem (X.at_ 0x80) w).getMem (X.at_ 0x78) = v := fun v w => by
    rw [MachineState.getMem_setMem_ne n78.symm, MachineState.getMem_setMem_eq]
  have h80 : ∀ v w : Word, ((M.setMem (X.at_ 0x78) v).setMem (X.at_ 0x80) w).getMem (X.at_ 0x80) = w := fun v w => by
    rw [MachineState.getMem_setMem_eq]
  have K : Unit → (LoopN X k pt c t' Qp R M ∧ Tr X t' M) := fun _ => ⟨hLp, T⟩
  clear hLp T
  unfold At
  rcases hbuf' with ⟨hc0, rfl⟩ | ⟨hcp, b, rfl, hba, hbs⟩
  · -- no buffer
    have hcap0 : cap = 0 := by simp only [GenF.Layouts.E.byteSize] at hc0; omega
    subst hcap0
    rv_introT hx2
    rv_symTH hp stop [138]
    · obtain ⟨hLp, T⟩ := K ()
      rw [e78, e80]
      simp only [List.nil_append] at hA hl hg
      have hf : FrameW (WL X Qp) M ((M.setMem (X.at_ 0x78) (R .x10)).setMem (X.at_ 0x80) (R .x11)) :=
        (hM2 _ _).mono fun y h => .inr (.inr h)
      exact hlat _ _ (lat_of O C hLp hg hl T hf (X.env.static_frameW hSt hf fun a h => wL_static O h)
        (by simp only [MachineState.code_setMem]) hR rfl (Auto.allocAt_frame hA (hM2 _ _) hkA)
        (hi_le_of_stops hA.1 (List.mem_cons_self ..) hst) ((h78 _ _).trans h10) ((h80 _ _).trans h11))
    · exact absurd (hx8.trans (by rfl)) hc
  · simp only [List.singleton_append] at hA hfr hl hg
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 (List.mem_cons_self ..)
    have hgD := hDe.site hae (b := b) (lv := b :: X.pb Qp :: X.live)
      (List.mem_cons_self ..) (List.erase_cons_head ..) hd' hAd
    simp only [GenF.Layouts.E.byteSize] at hcp hbs hpl
    have hc16 : (BitVec.ofNat 64 cap <<< 4).toNat = 16 * cap := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, -⟩ := hwf
    rv_introT hx2
    rv_symTH hp stop [138] with [hL] using [hgD]
    · exact absurd (hx8.symm.trans hc) (hcap0 (by omega))
    · rw [e78, e80]; exact ⟨Auto.allocAt_frame hA (hM2 _ _) hkA⟩
    · show alignSize (R .x8 <<< 4).toNat = _
      rw [hx8, hc16, hbs]
    · obtain ⟨hLp, T⟩ := K ()
      rw [e78, e80] at hret1_14 hret1_19
      rw [r22]
      have hf : FrameW (WL X Qp) M (m1.setMem allocA (m1.getMem allocA - r1 .x11)) := fun y hy => by
        simp only [WL, not_or] at hy
        rw [MachineState.getMem_setMem_ne hy.2.1, hret1_14 y hy.1, MachineState.getMem_setMem_ne hy.2.2.2,
          MachineState.getMem_setMem_ne hy.2.2.1]
      have hs : ∀ o, o < 0x150 → (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem (X.at_ o) =
          ((M.setMem (X.at_ 0x78) (R .x10)).setMem (X.at_ 0x80) (R .x11)).getMem (X.at_ o) := fun o ho => by
        rw [MachineState.getMem_setMem_ne (at_ne_A O ho), hret1_14 _ (slot_stepW O ho)]
      have hA1 := hret1_18.get
      exact hlat _ _ (lat_of O C hLp hg hl T hf (X.env.static_frameW hSt hf fun a h => wL_static O h)
        (by simp only [MachineState.code_setMem] at hret1_19 ⊢; exact hret1_19)
        ⟨r18, r19, r20, r21, rfl, r24, r26, r27⟩ rfl hA1 (hi_le_of_stops hA1.1 (List.mem_cons_self ..) hst)
        ((hs _ (by decide)).trans ((h78 _ _).trans h10)) ((hs _ (by decide)).trans ((h80 _ _).trans h11)))

theorem eqAt_succ (X : Ctx) (k : Nat) : X.eqAt k + 24#64 = X.eqAt (k + 1) := by
  unfold Ctx.eqAt
  rw [BitVec.add_assoc, show 24 * (k + 1) = 24 * k + 24 by ring, BitVec.ofNat_add]

/-- Equality addresses up to `n` are distinct. -/
theorem eqAt_inj {r : Reg → Word} {M : MachineState} (F : Fr X r M) {j : Nat} (hj : j ≤ X.n) (hn : 0 < X.n)
    (h : X.eqAt j = X.eqAt X.n) : j = X.n := by
  have hw := (eqs_win F.1).resolve_left (by omega)
  have e : ∀ l, l ≤ X.n → (X.eqAt l).toNat = (X.regs .x15).toNat + 24 * l := fun l hl => by
    unfold Ctx.eqAt; rw [toNat_add_ofNat (by omega)]
  have := congrArg BitVec.toNat h
  rw [e j hj, e X.n le_rfl] at this
  omega

set_option rv_sym.heap true in
/-- **The latch** (labels 69 to 71): the next equality's address; `Rd (k + 1)`, or after the last round the `Ok`
exit. -/
theorem latch_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m)
    (U : Rv64mc.ProofF.Runtime.FromElemOpt.Unwritten X.env X.live X.regs X.m (X.regs .x10) 40) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hRd : ∀ R M, Rd X (k + 1) R M → At X p i Q rest 144 R M)
    (hRet : ∀ R M, RetS X R M → At X p i Q rest 1026 R M)
    {R : Reg → Word} {M : MachineState} (h : Lat X k R M) : At X p i Q rest 138 R M := by
  obtain ⟨pt, c, t', Qp, hLp, hH, T, h78, h80⟩ := h
  have F := hLp.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have h58 := hLp.2.2.1.2.2.2.2.2.2.2.2.1
  have e58 : X.at_ 0x58 = X.top + 18446744073709551368#64 := by rw [Ctx.at_eq]; rfl
  rw [e58] at h58
  have r26 := hLp.2.2.2.1.2.2.2.2.2.2.1
  have K : Unit → (LoopN X k pt c t' Qp R M ∧ Hp X Qp M ∧ Tr X t' M) := fun _ => ⟨hLp, hH, T⟩
  clear hLp hH T
  unfold At
  rv_introT hx2
  rv_symTH hp stop [144, 942]
  all_goals
    obtain ⟨⟨F, hE, hFx, ⟨r18, r19, r20, r21, r22, r24, -, r27⟩, hk, hAc, hPt, h98⟩, hH, T⟩ := K ()
    rw [h58, r26, eqAt_succ] at hc
  · -- the last round: the `Ok` exit
    have hn := eqAt_inj F (by omega) (by omega) hc
    obtain ⟨p60, p90, p88, hlen, hel, hin, hnl⟩ := hPt
    obtain ⟨h, hA, hhi⟩ := hH
    have hn24 := Fr.n_lt F
    have hin' := hin
    unfold InHeapB Ctx.pb at hin'
    simp only [GenF.Layouts.E.byteSize] at hin'
    have := le_alignSize (16 * X.n)
    obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
    have := X.env.stackLimit.isLt
    rw [hn] at hAc
    refine ok_exit hp O C U hRet (Fr.loc O F (FrameW.refl _ M) rfl rfl) hFx.1 hAc.full p88 p90
      (by rw [h98, hlen, hn]) h78 h80 (by omega) (by omega) (by omega) (.inr ⟨by omega, X.pb Qp, rfl, rfl,
        by unfold Ctx.pb; simp only [GenF.Layouts.E.byteSize]⟩) hel hA
      (fun b hb => by rw [List.mem_singleton.1 hb]; exact hnl)
      (fun b hb => by rw [List.mem_singleton.1 hb]; exact (hA.1.2.2.1.stop_le_hi (List.mem_cons_self ..)).trans hhi) T
  · have hk1 : k + 1 < X.n := by
      rcases Nat.lt_or_ge (k + 1) X.n with h | h
      · exact h
      · exact absurd (by rw [show k + 1 = X.n by omega]) hc
    exact hRd _ _ ⟨pt, c, t', Qp, ⟨Fr.loc O F (FrameW.refl _ M) rfl rfl, hE, hFx,
      ⟨r18, r19, r20, r21, r22, r24, by show R .x26 + 24#64 = _; rw [r26, eqAt_succ], r27⟩, hk1, hAc, hPt⟩, hH, T,
      h78, h80⟩

/-- **Part 5**: from `Smp k`, `Rd (k + 1)` or the `Ok` exit's `RetS` (`Parts.push`). -/
theorem push_part {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m)
    (U : Rv64mc.ProofF.Runtime.FromElemOpt.Unwritten X.env X.live X.regs X.m (X.regs .x10) 40) {nD nP needF : Nat}
    (hD : DuplexC X.env p L.duplex.idx nD) (hnD : 0x150 + nD ≤ need)
    (hPE : Rv64mc.ProofF.Shared.Contracts.PolyEvalC X.env p L.polyEval.idx nP) (hnP : 0x150 + nP ≤ need)
    (hDe : DeallocSpecTC X.env p L.deallocate.idx needF) (hnF : 0x150 + needF ≤ need)
    {Q : State rvIsa → Prop} {rest : List Frame} (k : Nat)
    (hRd : ∀ R M, Rd X (k + 1) R M → At X p i Q rest 144 R M)
    (hRet : ∀ R M, RetS X R M → At X p i Q rest 1026 R M) : ∀ R M, Smp X k R M → At X p i Q rest 830 R M :=
  fun _ _ h => smp_ok hp hL O C hD hnD (fun _ _ h => push_ok hp O C (fun _ _ h => eval_ok hp hL O C hPE hnP
    (fun _ _ h => free_ok hp hL O C hDe hnF (fun _ _ h => latch_ok hp O C U hRd hRet h) h) h) h) h

end Rv64mc.ProofF.Transcript.Sumcheck
