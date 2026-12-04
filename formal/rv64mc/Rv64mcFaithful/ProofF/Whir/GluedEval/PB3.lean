/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.PB3

  **`B3Goal`** (labels 83 to 147, 1448, 1449): the subspace stored at `0x110`, the zip's length `q`, the masks and
  the cursors' starts; from the cut G3 to G4 at query 0, or with no query to GE.

  ## Main results

  * `S3`, `kvec_move`, `qf0_of`, `tot_zero`, `g4_of`, `ge_of`, `b3_proof`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.PB2

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Heap (StepW allocAt_keep)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat} {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word}

/-- **The words B3 stores**: `sp + 8`, `0x28 .. 0x38`, `0x40 .. 0x50` and `0x60 .. 0x140`, missing the call's slots
and the roots' header. -/
def S3 (X : Ctx) (a : Word) : Prop :=
  (X.sp.toNat + 0x60 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x140) ∨ a.toNat = X.sp.toNat + 8 ∨
    (X.sp.toNat + 0x28 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x38) ∨
    (X.sp.toNat + 0x40 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x50)

/-- **A `Vec<K>`'s header copied** to `b`. -/
theorem kvec_move {M : MachineState} {a b : Word} {ks : List Word} {bs : List Hole} (h : KVecAtH M a ks bs)
    (e0 : M.getMem (b + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
    (e1 : M.getMem (b + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
    (e2 : M.getMem (b + BitVec.ofNat 64 GenF.Layouts.Vec.len) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len)) :
    KVecAtH M b ks bs := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, hl, rest⟩ := h
  exact ⟨cap, ptr, buf, ebs, e0.trans hc, e1.trans hp, e2.trans hl, rest⟩

/-- **The subspace built** from G3's roots and inverses by stores into `S3`: the headers copied to `0x110`, `0x128`,
the inverses' pointer again at `8`. -/
theorem qf0_of (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E} {roots : List K}
    {bR bI : List Hole} {δ : Nat} {ptr : Word} {r R : Reg → Word} {M M' : MachineState}
    (hP : PF X ml qs qw roots bR r M) (hI : InvAt M ptr roots roots.length bI) (hHp : Hp X M (bR ++ bI) δ)
    (hF : FrameW (S3 X) M M') (hc : M'.code = M.code) (h2 : R .x2 = X.sp)
    (e110 : M'.getMem (X.at_ 0x110) = M.getMem (X.at_ 0x140))
    (e118 : M'.getMem (X.at_ 0x118) = M.getMem (X.at_ 0x148))
    (e120 : M'.getMem (X.at_ 0x120) = M.getMem (X.at_ 0x150))
    (e128 : M'.getMem (X.at_ 0x128) = BitVec.ofNat 64 roots.length) (e130 : M'.getMem (X.at_ 0x130) = ptr)
    (e138 : M'.getMem (X.at_ 0x138) = BitVec.ofNat 64 roots.length) (e8 : M'.getMem (X.at_ 8) = ptr) :
    QF0 X ml qs qw ⟨roots, roots.map Model.kInvK⟩ bR bI R M' ∧ Hp X M' (bR ++ bI) δ := by
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hsp := hH.sp_toNat
  have hroom := hH.room
  have hx2 := hH.x2
  have := X.env.layout
  obtain ⟨hFr, hWt, hg, hml, hrt, hSl, hKR, -⟩ := hP
  have hgb := hH.gb_heap hFr hWt hg
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, hSt, hcode⟩ := hFr
  obtain ⟨h, lv, hA, hlv, hown, hhi⟩ := hHp
  have kA : ∀ o, o < 0x1c0 → ¬ ((0x60 ≤ o ∧ o < 0x140) ∨ o = 8 ∨ (0x28 ≤ o ∧ o < 0x38) ∨ (0x40 ≤ o ∧ o < 0x50)) →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho hn => hF _ fun hw => by unfold S3 at hw; rw [hH.at_toNat ho] at hw; omega
  have kO : ∀ a : Word, (a.toNat < X.env.stackLimit.toNat ∨ top.toNat ≤ a.toNat) → M'.getMem a = M.getMem a :=
    fun a ha => hF _ fun hw => by unfold S3 at hw; omega
  have kB : ∀ b ∈ bR ++ bI, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ S3 X x :=
    fun b hb x h1 h2 hw => by
      have := allocAt_block hA (hlv.symm.subset (List.mem_append_left _ hb))
      unfold S3 at hw; omega
  have kW : ∀ c, c < 56 → M'.getMem (X.regs .x11 + BitVec.ofNat 64 c) =
      M.getMem (X.regs .x11 + BitVec.ofNat 64 c) := fun c hc => kO _ (hH.hdr_out hc).2.2
  have hKR' : KVecAtH M' (X.at_ 0x140) (roots.map BF64.toBitVec) bR :=
    KVecAtH.keep hKR hF (by
      simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, at_add]
      refine ⟨?_, ?_, ?_⟩ <;> intro hw <;> unfold S3 at hw <;> rw [hH.at_toNat (by decide)] at hw <;> omega)
      fun b hb => kB b (List.mem_append_left _ hb)
  obtain ⟨cR, -, -, -, -, -, -, hleR, hltR, -⟩ := hKR
  simp only [List.length_map] at hleR
  obtain ⟨hbI, hlt, hinv⟩ := hI
  refine ⟨⟨⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hg, hml, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨h, lv, ?_, hlv, hown, hhi⟩⟩
  · rw [kA _ (by decide) (by decide)]; exact f1
  · rw [kA _ (by decide) (by decide)]; exact f2
  · rw [kA _ (by decide) (by decide)]; exact f3
  · rw [kA _ (by decide) (by decide)]; exact f4
  · rw [kA _ (by decide) (by decide)]; exact f5
  · rw [kA _ (by decide) (by decide)]; exact f6
  · rw [kA _ (by decide) (by decide)]; exact f7
  · rw [kA _ (by decide) (by decide)]; exact f8
  · rw [kA _ (by decide) (by decide)]; exact f9
  · rw [kA _ (by decide) (by decide)]; exact f10
  · rw [kA _ (by decide) (by decide)]; exact f11
  · rw [kA _ (by decide) (by decide)]; exact f12
  · rw [kA _ (by decide) (by decide)]; exact f13
  · exact FrameW.trans hFW hF fun a ha => HeapW.stack (by unfold S3 at ha; omega) (by unfold S3 at ha; rw [hx2]; omega)
  · exact EnvH.static_frameW hSt hF fun a ha => by unfold S3 at ha; omega
  · exact hc.trans hcode
  · -- the weight and the point
    obtain ⟨hW, hX⟩ := hWt
    show GluedWeightAtH M' (X.regs .x11) X.g X.gb ∧ EListAtH M' (X.regs .x12) (X.x.map Model.limbs)
    rw [hg] at hW ⊢
    refine ⟨gw_keep hW hF (fun c hc hw => ?_) fun b hb x h1 h2 hw => ?_, ?_⟩
    · have := (hH.hdr_out hc).2.2; unfold S3 at hw; omega
    · have := hgb b hb; unfold InHeapB at this; unfold S3 at hw; omega
    · obtain ⟨-, -, -, -, -, -, hK, -, -⟩ := hH.pre
      refine elist_keep hX fun a h1 h2' => kO a ?_
      by_contra hn
      simp only [List.length_map] at h2'
      exact hK a h1 (by simpa [GenF.Layouts.E.byteSize] using h2') (.inl ⟨by omega, by rw [hx2]; omega⟩)
  · rw [Model.SubspaceRust.new, hrt]; rfl
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hSl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [kA _ (by decide) (by decide)]; exact s1
    · rw [kA _ (by decide) (by decide), kW _ (by decide)]; exact s2
    · rw [kA _ (by decide) (by decide), kW _ (by decide)]; exact s3
    · rw [kA _ (by decide) (by decide)]; exact s4
    · rw [kA _ (by decide) (by decide)]; exact s5
    · rw [kA _ (by decide) (by decide)]; exact s6
  · refine ⟨bR, bI, ?_, ?_, rfl⟩
    · refine kvec_move hKR' ?_ ?_ ?_ <;>
      · simp only [GenF.Layouts.Subspace.roots, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
          at_add, Nat.reduceAdd]
        first
        | rw [e110, kA _ (by decide) (by decide)]
        | rw [e118, kA _ (by decide) (by decide)]
        | rw [e120, kA _ (by decide) (by decide)]
    · refine ⟨roots.length, ptr, bI, List.replicate roots.length [], ?_, ?_, ?_, by simp, by omega, hlt, hbI,
        by simp, fun k hk _ => ⟨?_, by simp⟩, by simp⟩
      · simp only [GenF.Layouts.Subspace.inverses, GenF.Layouts.Vec.cap, at_add, Nat.reduceAdd]; exact e128
      · simp only [GenF.Layouts.Subspace.inverses, GenF.Layouts.Vec.ptr, at_add, Nat.reduceAdd]; exact e130
      · simp only [GenF.Layouts.Subspace.inverses, GenF.Layouts.Vec.len, at_add, Nat.reduceAdd, List.length_map]
        exact e138
      · simp only [List.length_map] at hk
        simp only [List.getElem_map, Model.kInvK, BF64.toBitVec_ofBitVec]
        rcases hbI with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
        · simp only [GenF.Layouts.K.byteSize] at h0; omega
        have hal := le_alignSize (GenF.Layouts.K.byteSize * roots.length)
        simp only [GenF.Layouts.K.byteSize] at hal hbs hlt ⊢
        have t : (ptr + BitVec.ofNat 64 (8 * k)).toNat = ptr.toNat + 8 * k := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hF _ (kB b (by simp) _ (by rw [t]; omega) (by rw [t]; omega))]
        exact hinv k hk hk
  · exact e128
  · rw [e8, e130]
  · exact allocAt_keep hA hF fun a ha => by unfold S3 at ha; constructor <;> omega

/-- **No query yet**: the sum of none is zero. -/
theorem tot_zero (s : Model.SubspaceRust) (x qw : List E) (qs : List (BitVec 64)) :
    Model.limbs (tot s x qw qs 0) = (0#64, 0#64) := by
  simp only [tot, List.take_zero, List.foldl_nil]
  exact Model.limbs_zero

/-- **G4 at query 0** from G3 by B3's stores. -/
theorem g4_of (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E} {roots : List K}
    {bR bI : List Hole} {ptr : Word} {r R : Reg → Word} {M M' : MachineState}
    (hP : PF X ml qs qw roots bR r M) (hI : InvAt M ptr roots roots.length bI)
    (hHp : Hp X M (bR ++ bI) (qδ ml roots.length 0)) (hF : FrameW (S3 X) M M') (hc : M'.code = M.code)
    (h2 : R .x2 = X.sp) (e110 : M'.getMem (X.at_ 0x110) = M.getMem (X.at_ 0x140))
    (e118 : M'.getMem (X.at_ 0x118) = M.getMem (X.at_ 0x148))
    (e120 : M'.getMem (X.at_ 0x120) = M.getMem (X.at_ 0x150))
    (e128 : M'.getMem (X.at_ 0x128) = BitVec.ofNat 64 roots.length) (e130 : M'.getMem (X.at_ 0x130) = ptr)
    (e138 : M'.getMem (X.at_ 0x138) = BitVec.ofNat 64 roots.length) (e8 : M'.getMem (X.at_ 8) = ptr)
    (hMks : Mks X M' (min qw.length qs.length)) (hMk : Mk R) (hq : 0 < min qw.length qs.length)
    (r13 : R .x13 = 0#64) (r15 : R .x15 = 0#64) (r14 : R .x14 = 0#64) (r27 : R .x27 = X.regs .x13) :
    G4At X ml qs qw ⟨roots, roots.map Model.kInvK⟩ 0 bR bI R M' := by
  obtain ⟨hQ, hHp'⟩ := qf0_of hH hP hI hHp hF hc h2 e110 e118 e120 e128 e130 e138 e8
  exact ⟨⟨hQ, hMks⟩, hMk, hq, r13, by rw [r15, tot_zero], by rw [r14, tot_zero], r27, hHp'⟩

/-- **GE with no query** from G3 by B3's stores. -/
theorem ge_of (hH : Hyp env p i L n need X Q ret top) {ml : Nat} {qs : List Word} {qw : List E} {roots : List K}
    {bR bI : List Hole} {ptr : Word} {r R : Reg → Word} {M M' : MachineState}
    (hP : PF X ml qs qw roots bR r M) (hI : InvAt M ptr roots roots.length bI)
    (hHp : Hp X M (bR ++ bI) (qδ ml roots.length 0)) (hF : FrameW (S3 X) M M') (hc : M'.code = M.code)
    (h2 : R .x2 = X.sp) (e110 : M'.getMem (X.at_ 0x110) = M.getMem (X.at_ 0x140))
    (e118 : M'.getMem (X.at_ 0x118) = M.getMem (X.at_ 0x148))
    (e120 : M'.getMem (X.at_ 0x120) = M.getMem (X.at_ 0x150))
    (e128 : M'.getMem (X.at_ 0x128) = BitVec.ofNat 64 roots.length) (e130 : M'.getMem (X.at_ 0x130) = ptr)
    (e138 : M'.getMem (X.at_ 0x138) = BitVec.ofNat 64 roots.length) (e8 : M'.getMem (X.at_ 8) = ptr)
    (hq : min qw.length qs.length = 0) (r15 : R .x15 = 0#64) (r14 : R .x14 = 0#64) :
    GEAt X ml qs qw ⟨roots, roots.map Model.kInvK⟩ bR bI R M' := by
  obtain ⟨hQ, hHp'⟩ := qf0_of hH hP hI hHp hF hc h2 e110 e118 e120 e128 e130 e138 e8
  exact ⟨hQ, by rw [r15, hq, tot_zero], by rw [r14, hq, tot_zero], by rw [hq]; exact hHp'⟩

set_option maxHeartbeats 260000 in -- one symbolic run over the stretch, closed with its cuts' lemmas
set_option rv_sym.heap true in
theorem b3_proof : B3Goal env p i L n need := by
  intro X Q ret top rest ml qs qw roots bR bI hH k4 kE r M hG
  obtain ⟨hP, hI, -, hHp⟩ := hG
  have hp := hH.2.1.hp
  have hL := hH.2.1.hL
  have hD8 : (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo, 0x8888888888888888#64) ∈ X.env.data := by
    rw [hL.d_c8_d07a1b83]; exact hH.1 ▸ hH.2.1.hD8
  have hwin := hH.win
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have h2 : r .x2 = X.sp := hP.1.1
  have hcode : M.code = X.m.code := hP.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hP.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hP.2.2.2.2.2.1
  have hlens : qs.length < 2 ^ 64 ∧ qw.length < 2 ^ 64 := by
    have hW := hP.2.1.1
    rw [hP.2.2.1] at hW
    obtain ⟨-, bq, bw, -, ⟨cq, -, -, -, -, -, -, hq1, hq2, -⟩, ⟨cw, -, -, -, -, -, -, hw1, hw2, -⟩, -⟩ := hW
    simp only [List.length_map] at hw1
    omega
  obtain ⟨hqs, hqw⟩ := hlens
  have hRead : ∀ m : MachineState, X.env.Static m →
      m.getMem (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo) = 0x8888888888888888#64 := fun m h => getMem_data hD8 h
  have hR := And.intro h2 (And.intro hP.2.2.2.2.2.2.2.1 (And.intro hP.2.2.2.2.2.2.2.2.1 (And.intro
    hP.2.2.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.2)))
  unfold AtV at k4 kE ⊢
  rv_introT hR
  rv_symTH hp stop [316, 2900] with [hL]
  all_goals try exact (hwin.data_ok _ hD8).1
  all_goals try exact (hwin.data_ok _ hD8).2
  · rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqw, Nat.mod_eq_of_lt hqs] at hc_1
    have hq : 0 < min qw.length qs.length := by
      have : qw.length ≠ 0 := fun e => hc (by rw [e])
      omega
    rw [hRead _ ?_]
    refine k4 ⟨roots, roots.map Model.kInvK⟩ _ _ ?_
    refine g4_of hH hP hI hHp ?_ ?_ (Tactic.rf_get_x2 ..) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hq rfl rfl rfl rfl
    · repeat (first | refine FrameW.setMem ?_ ?_ | exact FrameW.refl _ _)
      all_goals unfold S3; rw [hH.sp_add_toNat (by decide)]; omega
    · simp only [MachineState.code_setMem]
    iterate 7
      · simp only [Ctx.at_]; rv_mem
        first | rfl | exact s5
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp only [Ctx.at_]; rv_mem
      all_goals try rfl
      · rw [show M.getMem (X.sp + 56#64) = _ from s4]
      · rw [Nat.min_eq_left (by omega)]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
    · repeat (first | exact hSt | refine EnvH.static_setMem_stack ?_ ?_)
      all_goals rw [hH.sp_add_toNat (by decide)]; omega
  · have hq : min qw.length qs.length = 0 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqw] at this
      have : qw.length = 0 := this
      omega
    refine kE ⟨roots, roots.map Model.kInvK⟩ _ _ ?_
    refine ge_of hH hP hI hHp ?_ ?_ (Tactic.rf_get_x2 ..) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hq rfl rfl
    · repeat (first | refine FrameW.setMem ?_ ?_ | exact FrameW.refl _ _)
      all_goals unfold S3; rw [hH.sp_add_toNat (by decide)]; omega
    · simp only [MachineState.code_setMem]
    iterate 7
      · simp only [Ctx.at_]; rv_mem
        first | rfl | exact s5
  · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqw, Nat.mod_eq_of_lt hqs] at hc_1
    have hq : 0 < min qw.length qs.length := by
      have : qs.length ≠ 0 := fun e => hc (by rw [e])
      omega
    rw [hRead _ ?_]
    refine k4 ⟨roots, roots.map Model.kInvK⟩ _ _ ?_
    refine g4_of hH hP hI hHp ?_ ?_ (Tactic.rf_get_x2 ..) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hq rfl rfl rfl rfl
    · repeat (first | refine FrameW.setMem ?_ ?_ | exact FrameW.refl _ _)
      all_goals unfold S3; rw [hH.sp_add_toNat (by decide)]; omega
    · simp only [MachineState.code_setMem]
    iterate 7
      · simp only [Ctx.at_]; rv_mem
        first | rfl | exact s5
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp only [Ctx.at_]; rv_mem
      all_goals try rfl
      · rw [show M.getMem (X.sp + 56#64) = _ from s4]
      · rw [Nat.min_eq_right hc_1]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
    · repeat (first | exact hSt | refine EnvH.static_setMem_stack ?_ ?_)
      all_goals rw [hH.sp_add_toNat (by decide)]; omega
  · have hq : min qw.length qs.length = 0 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqs] at this
      have : qs.length = 0 := this
      omega
    refine kE ⟨roots, roots.map Model.kInvK⟩ _ _ ?_
    refine ge_of hH hP hI hHp ?_ ?_ (Tactic.rf_get_x2 ..) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hq rfl rfl
    · repeat (first | refine FrameW.setMem ?_ ?_ | exact FrameW.refl _ _)
      all_goals unfold S3; rw [hH.sp_add_toNat (by decide)]; omega
    · simp only [MachineState.code_setMem]
    iterate 7
      · simp only [Ctx.at_]; rv_mem
        first | rfl | exact s5

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.b3_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.b3_proof

end Rv64mc.ProofF.Whir.GluedEval
