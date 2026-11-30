/-
  Rv64mc.Proof.Layout.BuildLayoutF.TailLoopEx

  `build_layout` (function 45)'s placements loop past `next` (pc 830 to 802, 864 or 914), as `BuildLayoutT.ex_ok`
  with the values: at the slice's end, the `Layout`'s stores (`OkSF`, the placements the Model's `mapM` of every
  kappa); at `Model.placementRust`'s error, the residual's error (`ErrSF`, the Model refusing); at a value, its store
  (`PSF`), through `do_reserve_and_handle` when the buffer is full, which copies the placements to the new buffer
  (`drF_sealed`, `Grown`).

  ## Main definitions

  * `DrG`

  ## Main results

  * `drF_sealed`, `opt_tag`, `out_end`, `out_err`, `out_some`, `mapM_step`, `layout_none`, `mapM_all`, `arr_move`,
    `ex_okF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.TailLoopSt
import Rv64mc.Proof.Runtime.GrownWords

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Spec.Layout (ElemsAt UsizesAt OptPlacementAt)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.BuildLayoutT (SF Fr Kb hPl up1 iterT_upd vecT_of DrPre DrPost DrOut ErrS)
open Rv64mc.Proof.Layout.PlacementNextT (IterT)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- What `do_reserve_and_handle` keeps of the placements, sealed: the new buffer's bytes the old one's. -/
@[irreducible] def DrG (env : Env) (top : Word) (M M' : MachineState) : Prop :=
  ∃ need, Grown env M M' (hPl top) need 24

/-- **`do_reserve_and_handle`'s contract at label 425**, `BuildLayoutT.dr_sealed`'s and the copy. -/
theorem drF_sealed {p : Lprog (Op Reg) Reg} {j needD : Nat} {top : Word}
    (hdr : Runtime.DoReserveT.DoReserveSpecT env p j needD) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) :
    HoldsT env p j needD (DrPre env top) (fun r M r' M' => DrPost env top r M r' M' ∧ DrG env top M M') (DrOut top)
      (Stop := AbortStop) := by
  have hH : (hPl top).toNat = top.toNat - 176 := top_sub rfl (by omega)
  have hS : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  refine Isa.TContract.mono hdr (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold DrPre at hcp
    obtain ⟨r2, r10, -, -, r13, r14, hV⟩ := hcp
    have hR := hV.2.1
    have ⟨_, _, hb, hcap⟩ := hR
    have h16 : Layouts.RawVecInner.byteSize = 16 := rfl
    unfold Runtime.GrowAmortizedT.GrowPreT GrowPre
    rw [r2, r10, r13, r14]
    refine ⟨⟨⟨.inr (by omega), by omega⟩, by decide, by decide, by decide, ?_, hcap⟩, hR⟩
    exact hb.imp id fun h => h.2.1
  · have hcp := hpre.1.2.2.2.2.1
    unfold DrPre at hcp
    obtain ⟨-, r10, r11, r12, -, r14, -⟩ := hcp
    obtain ⟨gG, hR⟩ := hP
    rw [r10, r14] at gG
    simp only [r10, r14] at hR
    have g1 := gG.1
    have g2 := gG.2.1
    simp only [r11, r12] at g1
    refine ⟨⟨ha, ⟨hf.1, hf.2.1, fun a hna => hf.2.2 a fun hw => hna ?_⟩, hst, ?_, ?_⟩, hc⟩
    · rcases hw with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · refine .inr (.inr (.inr ?_))
        unfold GrowOut at h
        rw [r10, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at h
        exact h
    · unfold DrPost
      simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at g1 g2
      exact ⟨by simpa [vecCap_eq] using g1, by simpa [vecCap_eq, vecPtr_eq] using g2, by simpa using hR⟩
    · unfold DrG
      exact ⟨_, gG⟩

/-- **The placements moved** to `b`, word by word. -/
theorem arr_move {M M' : MachineState} {a b : Word} {ps : List (Option PlacementRust)}
    (h : ArrayAt 24 OptPlacementAt M a ps) (ha : a.toNat + 24 * ps.length < 2 ^ 64)
    (hb : b.toNat + 24 * ps.length < 2 ^ 64)
    (hk : ∀ j, j < 3 * ps.length → M'.getMem (b + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j))) :
    ArrayAt 24 OptPlacementAt M' b ps := by
  intro k hk'
  have e : ∀ c : Word, c.toNat + 24 * ps.length < 2 ^ 64 → ∀ o, o < 3 →
      c + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 (8 * o) = c + BitVec.ofNat 64 (8 * (3 * k + o)) :=
    fun c hc o ho => BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega),
        toNat_add_ofNat (by omega)]; omega)
  have e0 : ∀ c : Word, c.toNat + 24 * ps.length < 2 ^ 64 →
      c + BitVec.ofNat 64 (24 * k) = c + BitVec.ofNat 64 (8 * (3 * k + 0)) := fun c hc => by
    have := e c hc 0 (by omega); simpa using this
  refine opt_copy (h k hk') ?_ ?_ ?_
  · rw [e0 b hb, e0 a ha, hk _ (by omega)]
  · rw [show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl, e b hb 1 (by omega), e a ha 1 (by omega),
      hk _ (by omega)]
  · rw [show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl, e b hb 2 (by omega), e a ha 2 (by omega),
      hk _ (by omega)]

/-- An `Option<Placement>`'s tag is not `2`. -/
theorem opt_tag {M : MachineState} {a : Word} {o : Option PlacementRust} (h : OptPlacementAt M a o) :
    M.getMem a ≠ 2#64 := by
  cases o with
  | none =>
    simp only [OptPlacementAt, Layouts.OptionPlacement.tagOffset, BitVec.add_zero] at h
    rw [h]; decide
  | some pl =>
    simp only [OptPlacementAt, Layouts.OptionPlacement.tagOffset, BitVec.add_zero] at h
    rw [h.1]; decide

/-- Tag `2` and the residual unset: the slice's end. -/
theorem out_end {top kp : Word} {ks : List Nat} {offs : List (Option (BitVec 64))} {k : Nat} {M : MachineState}
    (h : NxOutF top ks offs kp k M) (ht : M.getMem (top + 18446744073709551488#64) = 2#64)
    (hr : M.getMem (top + 18446744073709551384#64) = 18446744073709551615#64) : k = ks.length := by
  rcases h with ⟨hk, -, -⟩ | ⟨-, ⟨-, -, h3⟩ | ⟨o, -, hO, -⟩⟩
  · exact hk
  · rw [hr] at h3; exact absurd h3 (by decide)
  · exact absurd ht (opt_tag hO)

/-- Tag `2` and the residual set: `Model.placementRust`'s error at kappa `k`. -/
theorem out_err {top kp : Word} {ks : List Nat} {offs : List (Option (BitVec 64))} {k : Nat} {M : MachineState}
    (h : NxOutF top ks offs kp k M) (ht : M.getMem (top + 18446744073709551488#64) = 2#64)
    (hr : ¬ M.getMem (top + 18446744073709551384#64) = 18446744073709551615#64) :
    ∃ hk : k < ks.length, placementRust offs (ks[k], k) = none := by
  rcases h with ⟨-, -, h3⟩ | ⟨hk, ⟨hn, -, -⟩ | ⟨o, -, hO, -⟩⟩
  · exact absurd h3 hr
  · exact ⟨hk, hn⟩
  · exact absurd ht (opt_tag hO)

/-- A tag other than `2`: `Model.placementRust`'s value at kappa `k`. -/
theorem out_some {top kp : Word} {ks : List Nat} {offs : List (Option (BitVec 64))} {k : Nat} {M : MachineState}
    (h : NxOutF top ks offs kp k M) (ht : ¬ M.getMem (top + 18446744073709551488#64) = 2#64) :
    ∃ hk : k < ks.length, ∃ o, placementRust offs (ks[k], k) = some o ∧
      OptPlacementAt M (top + 18446744073709551488#64) o ∧
      M.getMem (top + 18446744073709551384#64) = 18446744073709551615#64 ∧
      M.getMem (top + 18446744073709551288#64) = kp + BitVec.ofNat 64 (8 * (k + 1)) ∧
      M.getMem (top + 18446744073709551304#64) = BitVec.ofNat 64 (k + 1) := by
  rcases h with ⟨-, h2, -⟩ | ⟨hk, ⟨-, h2, -⟩ | ⟨o, h1, h2, h3, h4, h5⟩⟩
  · exact absurd h2 ht
  · exact absurd h2 ht
  · exact ⟨hk, o, h1, h2, h3, h4, h5⟩

/-- The placements' `mapM` one kappa further. -/
theorem mapM_step {ks : List Nat} {offs : List (Option (BitVec 64))} {k : Nat} {ps : List (Option PlacementRust)}
    {o : Option PlacementRust} (hk : k < ks.length) (hps : (ks.zipIdx.take k).mapM (placementRust offs) = some ps)
    (ho : placementRust offs (ks[k], k) = some o) :
    (ks.zipIdx.take (k + 1)).mapM (placementRust offs) = some (ps ++ [o]) := by
  rw [mapM_take_succ _ _ (by simpa using hk), hps, zipIdx_get, ho]
  rfl

/-- The Model refuses at `Model.placementRust`'s error. -/
theorem layout_none {bc : BytecodeRust} {regs : Reg → Word} {rows : List (BitVec 64)} {k : Nat}
    (hg : Guard bc.len (regs .x12) rows) (hk : k < (ksB bc regs rows).length)
    (hn : placementRust (offsB bc regs rows) ((ksB bc regs rows)[k], k) = none) :
    buildLayoutRust bc.len (regs .x12) rows = none := by
  have hk' : k < (ksB bc regs rows).zipIdx.length := by simpa using hk
  have hm : (ksOf bc.len (regs .x12) rows).zipIdx.mapM (placementRust (stackRust (ksOf bc.len (regs .x12) rows)).1) =
      none := mapM_none_of hk' (by rw [zipIdx_get]; exact hn)
  rw [buildLayoutRust_of hg, hm]
  rfl

/-- At the slice's end, the placements' `mapM` of every kappa. -/
theorem mapM_all {bc : BytecodeRust} {regs : Reg → Word} {rows : List (BitVec 64)} {ps : List (Option PlacementRust)}
    (hps : ((ksB bc regs rows).zipIdx.take (ksB bc regs rows).length).mapM (placementRust (offsB bc regs rows)) =
      some ps) :
    (ksOf bc.len (regs .x12) rows).zipIdx.mapM (placementRust (stackRust (ksOf bc.len (regs .x12) rows)).1) =
      some ps := by
  rw [List.take_of_length_le (by simp)] at hps
  exact hps

set_option rv_sym.heap true in
/-- **The loop's exits** (pc 830 to 802, 864 or 914) at kappa `k`, with the values. -/
theorem ex_okF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD : Nat} (hnD : 544 + needD ≤ need)
    (hdr : Runtime.DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needD)
    {bc : BytecodeRust} {rows : List (BitVec 64)}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (k : Nat)
    (h802 : ∀ R M, PSF env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 802, ret, top⟩ :: rest, R, M⟩)
    (h914 : ∀ R M, OkSF env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩)
    (h864 : ∀ R M, ErrSF env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PNF env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨M0, MT, B, hcw, hp', hl, M1, ME, kp, q, cap, ps, r2, r19, r24, r9, hSF, hF01, hFr, hX, hV, hVf, r22,
    r21, r8, hw, hadv, r18, r20, r23, hD, hH, hkl, hps, hpl, hk21, hA, hout⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hFr.mem
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hdrS := drF_sealed (top := top) hdr hlim
  obtain ⟨-, hle, hcap⟩ := FormReprT.vecT_buf hV
  have hb := PairFormT.vecT_bufCap hV
  replace hSF := fun _ : True => hSF
  replace hF01 := fun _ : True => hF01
  replace hX := fun _ : True => hX
  replace hFr := fun _ : True => hFr
  replace hV := fun _ : True => hV
  replace hVf := fun _ : True => hVf
  replace hw := fun _ : True => hw
  replace hadv := fun _ : True => hadv
  replace hb := fun _ : True => hb
  replace hD := fun _ : True => hD
  replace hH := fun _ : True => hH
  replace hps := fun _ : True => hps
  replace hA := fun _ : True => hA
  replace hout := fun _ : True => hout
  have hl544 : 544 ≤ top.toNat := by omega
  have hlay := env.layout
  rv_introT r2
  rv_symT hp stop [802, 864, 866, 914] with [hL, hnD] using [hdrS]
  · -- `cap = -1`: no vector has it
    exfalso
    rw [vecCap_eq, hc] at hcap
    simp at hcap
  · rw [r9] at hc_1
    have hk := out_end (hout trivial) hc_1 hc_2
    have hb' := hb trivial
    rw [vecCap_eq, vecPtr_eq, show hPl top + 8#64 = top + 18446744073709551448#64 by rw [BitVec.add_assoc]; rfl]
      at hb'
    refine h914 _ _ ⟨M0, MT, B, hcw, hp', hl, by rw [Tactic.rf_get_x2], ?_, by rw [Tactic.rf_get_x19, r19],
      by rw [Tactic.rf_get_x24, r24], hSF trivial, fr_trans (hF01 trivial) (hFr trivial),
      by rw [Tactic.rf_get_x9, Tactic.rf_get_x8]; exact hb',
      by rw [Tactic.rf_get_x9, Tactic.rf_get_x21, r21, ← vecCap_eq]; exact hle,
      by rw [Tactic.rf_get_x9, ← vecCap_eq]; exact hcap, hX trivial, ps, mapM_all (hk ▸ hps trivial),
      by rw [Tactic.rf_get_x21, hk21, hpl], ?_, by rw [Tactic.rf_get_x18, r18], by rw [Tactic.rf_get_x23, r23],
      by rw [Tactic.rf_get_x20, r20]⟩
    · rw [Tactic.rf_get_x22, (hFr trivial).lo hlim (by decide) (by decide), (hF01 trivial).lo hlim (by decide)
        (by decide)]
      exact (hSF trivial).2.1.2.1
    · rw [Tactic.rf_get_x8, show top + 18446744073709551448#64 = hPl top + 8#64 by rw [BitVec.add_assoc]; rfl,
        ← vecPtr_eq, ← r22]
      exact hA trivial
  · rw [r9] at hc_1
    obtain ⟨hk, hn⟩ := out_err (hout trivial) hc_1 hc
    refine h864 _ _ ⟨⟨M0, MT, B, hcw, hp', hl, by rw [Tactic.rf_get_x2], ?_, hSF trivial,
      fr_trans (hF01 trivial) (hFr trivial)⟩, layout_none (hX trivial).1 hk hn⟩
    rw [Tactic.rf_get_x22, (hFr trivial).lo hlim (by decide) (by decide), (hF01 trivial).lo hlim (by decide)
      (by decide)]
    exact (hSF trivial).2.1.2.1
  all_goals
    have hne : M.getMem (top + 18446744073709551488#64) ≠ 2#64 := by rwa [← r9]
    have hIt := hadv trivial hne
    obtain ⟨hk, o, hpo, hO, hres, hcur, hcnt⟩ := out_some (hout trivial) hne
    have hps' := mapM_step hk (hps trivial) hpo
  · -- room: the store
    have hlt : (vecLen M (hPl top)).toNat < (vecCap M (hPl top)).toNat := by
      rw [← r21]
      have : R .x21 ≠ vecCap M (hPl top) := by rwa [vecCap_eq]
      have : (R .x21).toNat ≠ (vecCap M (hPl top)).toNat := fun h => this (BitVec.eq_of_toNat_eq h)
      rw [r21] at this ⊢; omega
    refine h802 _ _ ⟨M0, MT, B, hcw, hp', hl, M1, ME, kp, q, cap, ps, o, by rw [Tactic.rf_get_x2],
      by rw [Tactic.rf_get_x19, r19], by rw [Tactic.rf_get_x24, r24], by rw [Tactic.rf_get_x9, r9], hSF trivial,
      hF01 trivial, hFr trivial, hX trivial, hV trivial, (hVf trivial).resolve_left (by omega),
      by rw [Tactic.rf_get_x22, r22], by rw [Tactic.rf_get_x21, r21], by rw [Tactic.rf_get_x21, r21]; exact hlt,
      by rw [Tactic.rf_get_x8, Tactic.rf_get_x21, r8], hw trivial, hIt, by rw [Tactic.rf_get_x18, r18],
      by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x23, r23], hD trivial, hH trivial, hk, hcur, hcnt, hres,
      hps', hpl, by rw [Tactic.rf_get_x21, hk21], by rw [Tactic.rf_get_x22]; exact hA trivial, hO⟩
  · unfold DrPre
    exact ⟨by rw [up1, Tactic.rf_get_x2], by rw [up1, Tactic.rf_get_x10], by rw [up1, Tactic.rf_get_x11, r21],
      by rw [up1, Tactic.rf_get_x12], by rw [up1, Tactic.rf_get_x13], by rw [up1, Tactic.rf_get_x14],
      hV trivial⟩
  · -- full: `do_reserve_and_handle`, the placements copied, then the store
    have hH0 : (hPl top).toNat = top.toNat - 176 := top_sub rfl (by omega)
    have hH8 : (hPl top + 8#64).toNat = top.toNat - 168 := by rw [toNat_add_ofNat (by omega), hH0]; omega
    have hH16 : (hPl top + 16#64).toNat = top.toNat - 160 := by rw [toNat_add_ofNat (by omega), hH0]; omega
    have hdo : ∀ a : Word, DrOut top (fun _ => 0#64) M a → a.toNat = top.toNat - 176 ∨ a.toNat = top.toNat - 168 :=
      fun a ha => by rcases ha with rfl | rfl <;> omega
    obtain ⟨F1, rd1⟩ := Fr.call hlim (hFr trivial) hret1_14 (fun a ha => by have := hdo a ha; omega)
      (fun a ha ho => keep1_1 a ha ho) hret1_18 hret1_15
    have rd1' : ∀ a : Word, top.toNat - 544 ≤ a.toNat → a.toNat ≠ top.toNat - 176 → a.toNat ≠ top.toNat - 168 →
        MachineState.getMem m1 a = M.getMem a := fun a h1 h2 h3 =>
      rd1 a h1 fun ho => by have := hdo a ho; omega
    have hG := hret1_17
    unfold DrG at hG
    obtain ⟨need', hG⟩ := hG
    unfold DrPost at hret1_16
    obtain ⟨g1, ⟨g2, g3⟩, g4⟩ := hret1_16
    have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := hret1_14.1
    have k16 := rd1' (hPl top + 16#64) (by omega) (by omega) (by omega)
    have el : vecLen m1 (hPl top) = vecLen M (hPl top) := by rw [vecLen_eq, vecLen_eq, k16]
    have hV1 : VecT env m1 (hPl top) 24 := ⟨(hV trivial).1, g4, by rw [el]; omega⟩
    have hP0 := (Fr.get (hFr trivial)).2.1
    have hq1 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
    have q488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := top_sub rfl (by omega)
    have rdc : ∀ c : Word, 18446744073709551072 ≤ c.toNat → c.toNat ≠ 18446744073709551440 →
        c.toNat ≠ 18446744073709551448 → MachineState.getMem m1 (top + c) = M.getMem (top + c) := fun c h1 h2 h3 => by
      have := c.isLt
      have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
      exact rd1' _ (by omega) (by omega) (by omega)
    -- the placements in the new buffer
    have hlenk : (vecLen M (hPl top)).toNat = k := by rw [← r21, hk21]
    have hcapk : (vecCap M (hPl top)).toNat = k := by rw [vecCap_eq, ← hc, hk21]
    have hArr : ArrayAt 24 OptPlacementAt m1 (vecPtr m1 (hPl top)) ps := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · intro j hj; omega
      obtain ⟨o1, o2, o3⟩ := (hb trivial).resolve_left (by omega)
      unfold Env.Live at o2
      obtain ⟨-, n2, n3⟩ := (g4.2.2.1).resolve_left (by
        rw [Runtime.GrowOne.rvCapAt_eq, ← vecCap_eq]; omega)
      unfold Env.Live at n2
      rw [Runtime.GrowOne.rvPtrAt_eq, ← vecPtr_eq] at n2 n3
      rw [← vecCap_eq] at n2
      have hnx1 := (env.next m1).isLt
      have hnx0 := (env.next M).isLt
      refine arr_move (hA trivial) (by rw [r22]; omega) (by omega) fun j hj => ?_
      have hw := Runtime.GrownWords.Grown.word (o := 8 * j) hG
        (by rw [Runtime.GrowOne.rvPtrAt_eq, ← vecPtr_eq]; exact o3)
        (by rw [Runtime.GrowOne.rvPtrAt_eq, ← vecPtr_eq]; exact n3) (by omega)
        (by rw [Runtime.GrowOne.rvCapAt_eq, ← vecCap_eq]; omega)
        (by rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecPtr_eq, ← vecCap_eq]; omega)
        (by rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecPtr_eq, ← vecCap_eq]; omega)
      simp only [Runtime.GrowOne.rvPtrAt_eq, ← vecPtr_eq] at hw
      rw [hw, r22]
    refine h802 _ _ ⟨M0, MT, B, hcw, hp', hl, M1, ME, kp, q, cap, ps, o, by rw [Tactic.rf_get_x2],
      by rw [Tactic.rf_get_x19, r19], by rw [Tactic.rf_get_x24, r24], by rw [Tactic.rf_get_x9, r9], hSF trivial,
      hF01 trivial, F1, hX trivial, hV1, by omega, ?_, by rw [Tactic.rf_get_x21, r21, el],
      by rw [Tactic.rf_get_x21, r21]; omega, by rw [Tactic.rf_get_x8, Tactic.rf_get_x21, r8], ?_, ?_,
      by rw [Tactic.rf_get_x18, r18], by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x23, r23], hD trivial,
      (hH trivial).of_dr rd1', hk, by rw [rdc _ (by decide) (by decide) (by decide)]; exact hcur,
      by rw [rdc _ (by decide) (by decide) (by decide)]; exact hcnt,
      by rw [rdc _ (by decide) (by decide) (by decide)]; exact hres, hps', hpl,
      by rw [Tactic.rf_get_x21, hk21], ?_, ?_⟩
    · rw [Tactic.rf_get_x22, vecPtr_eq, show hPl top + 8#64 = top + 18446744073709551448#64 by
        rw [BitVec.add_assoc]; rfl]
    · rw [rdc _ (by decide) (by decide) (by decide)]; exact hw trivial
    · refine iterT_upd hIt (fun a h1 _ _ _ _ => rd1' a ?_ ?_ ?_) (.inl ?_) hn1
      · rw [top_sub (k := 544) rfl (by omega)] at h1; exact h1
      all_goals first | (rw [hq1] at *; omega) | exact rd1' _ (by omega) (by omega) (by omega)
    · rw [Tactic.rf_get_x22, show top + 18446744073709551448#64 = hPl top + 8#64 by
        rw [BitVec.add_assoc]; rfl, ← vecPtr_eq]
      exact hArr
    · have e8 : (top + 18446744073709551488#64 + 8#64).toNat = top.toNat - 120 := by
        rw [toNat_add_ofNat (by omega)]; omega
      have e16 : (top + 18446744073709551488#64 + 16#64).toNat = top.toNat - 112 := by
        rw [toNat_add_ofNat (by omega)]; omega
      exact opt_copy hO (rd1' _ (by omega) (by omega) (by omega)) (rd1' _ (by omega) (by omega) (by omega))
        (rd1' _ (by omega) (by omega) (by omega))

end Rv64mc.Proof.Layout.BuildLayoutF
