/-
  Rv64mcFaithful.ProofF.Whir.SampleQueries.Alloc

  `sample_queries`' result buffer (labels 35 to 77): for `count = 0` the empty `Vec` (pointer `8`) to the exit
  (label 140); else `Vec::with_capacity(count)` by the inlined `GlobalAlloc::alloc` (`allocate_first_fit`, `halt` on
  `Err`, `used` raised), the header `(count, P, 0)` in the frame, the depth by the de Bruijn table (`depth`), the
  ground's tag word, to the outer loop's head (label 78, `OI` at `0`). The halt is reached only without `Room`.

  ## Main results

  * `alloc_ok`
-/

import Rv64mcFaithful.ProofF.Whir.SampleQueries.Fin
import Rv64mcFaithful.ProofF.Whir.SampleQueries.Depth

namespace Rv64mc.ProofF.Whir.SampleQueries

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW HolesOk)
open Rv64mc.GenF.Verifier.Whir.SampleQueries (Link tmpl)

/-- `alloc_site_err` with the call's register file fixed by its frame. -/
theorem aff_err {M m1 : MachineState} {g : LHeap} {regs r' : Reg → Word} {s8 : Word}
    (_hf : ∀ a, ¬ AffW g.list.holes regs M a → m1.getMem a = M.getMem a) (hal : (regs .x12).toNat ∣ 8)
    (hpost : AffPost g.list.holes regs M r' m1) (hs8 : s8.toNat = (regs .x10).toNat + 8) (hz : m1.getMem s8 = 0) :
    galloc g (regs .x13).toNat (regs .x12).toNat = none :=
  alloc_site_err hal hpost hs8 hz

/-- A register of a call's file, written as `rv_sym` leaves it. -/
macro "rf_simp" : tactic => `(tactic| simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, Tactic.rf_get_x11,
  Tactic.rf_get_x12, Tactic.rf_get_x13])

/-- **A word `allocate_first_fit` does not write**: off its result's three words, `first.next` and the holes. -/
theorem aff_keep {hs : List Hole} {regs1 : Reg → Word} {M m1 : MachineState} {a : Word}
    (hf : ∀ a, ¬ AffW hs regs1 M a → m1.getMem a = M.getMem a)
    (h10 : (regs1 .x10).toNat + 24 ≤ a.toNat ∨ a.toNat + 8 ≤ (regs1 .x10).toNat)
    (hlt : (regs1 .x10).toNat + 24 < 2 ^ 64) (h11 : a ≠ regs1 .x11 + 8) (hh : ∀ g ∈ hs, ¬ g.Mem a.toNat) :
    m1.getMem a = M.getMem a :=
  hf a fun hw => by
    unfold AffW at hw
    rcases hw with h' | h' | h' | h' | ⟨g, hg, hgm⟩
    · subst h'; omega
    · subst h'; rw [BitVec.toNat_add] at h10; simp at h10; omega
    · subst h'; rw [BitVec.toNat_add] at h10; simp at h10; omega
    · exact h11 h'
    · exact hh g hg hgm

/-- **The inlined allocation keeps what the parts keep and the sponge**: its frame misses the saved words (at or
above `top - 104`) and the sponge (on the caller's stack, or in a block in use). -/
theorem kp_step {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {t : Model.TState}
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m M M1 : MachineState} {s : Model.SpongeRust} (E : Ent env p i L needD t live τ Q ret top rest regs m)
    (hK : Kp env live top ret regs m M) (hS : SpongeAt M (spg regs) s)
    (hF : FrameW (StepW env live (top + 18446744073709551512#64)) M M1) (hst1 : env.Static M1)
    (hc1 : M1.code = M.code) :
    Kp env live top ret regs m M1 ∧ SpongeAt M1 (spg regs) s := by
  have hw := E.win
  have hstk := E.stk
  have hsp := E.sp
  have wf := hw.winFacts
  unfold WinFacts at wf
  obtain ⟨-, -, -, hS0, -, hd, ⟨hlt, hpr⟩, -⟩ := E.pre
  rw [hsp] at hpr
  have hwh := sponge_where hS0 (hsp ▸ hd)
  have q104 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩, hfr, hst, hcd⟩ := hK
  have e : ∀ c q : Nat, c + q = 2 ^ 64 → q ≤ 104 → 0 < q →
      M1.getMem (top + BitVec.ofNat 64 c) = M.getMem (top + BitVec.ofNat 64 c) := fun c q h1 h2 h3 =>
    hF _ fun h => by
      have : (top + BitVec.ofNat 64 c).toNat = top.toNat - q := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rcases h with h | h | h | h
      · rw [q104] at h; omega
      · exact h
      · omega
      · omega
  refine ⟨⟨⟨(e _ 8 rfl (by omega) (by omega)).trans s1, (e _ 16 rfl (by omega) (by omega)).trans s2,
    (e _ 24 rfl (by omega) (by omega)).trans s3, (e _ 32 rfl (by omega) (by omega)).trans s4,
    (e _ 40 rfl (by omega) (by omega)).trans s5, (e _ 48 rfl (by omega) (by omega)).trans s6,
    (e _ 56 rfl (by omega) (by omega)).trans s7, (e _ 64 rfl (by omega) (by omega)).trans s8,
    (e _ 72 rfl (by omega) (by omega)).trans s9, (e _ 80 rfl (by omega) (by omega)).trans s10,
    (e _ 88 rfl (by omega) (by omega)).trans s11, (e _ 96 rfl (by omega) (by omega)).trans s12,
    (e _ 104 rfl (by omega) (by omega)).trans s13⟩,
    hfr.trans hF fun x hx => StepW.heapW hx (fun b hb _ => hb) (by rw [q104, hsp]; omega), hst1,
    hc1.trans hcd⟩, sponge_keep hS hF (fun x h1 h2 h => ?_) (by unfold spg at hwh; rcases hwh with h | h <;> omega)⟩
  simp only [GenF.Layouts.Sponge.byteSize] at hpr
  obtain ⟨n1, n2, n3⟩ := hpr x h1 h2
  rcases h with h | h | h | ⟨hb, ht, hp⟩
  · rw [q104] at h; exact n1 ⟨h.1, by omega⟩
  · exact h
  · exact n2 h
  · obtain ⟨b, hb', hm⟩ := n3 hb ht
    exact hp ⟨b, hb', List.not_mem_nil, hm⟩

theorem queriesP_pos {regs : Reg → Word} {m : MachineState} (h : (regs .x13).toNat ≠ 0) :
    queriesP regs m = alignSize (8 * (regs .x13).toNat) := by
  simp only [queriesP, abuf]
  split
  · omega
  · rfl

-- the side goals' closers are one `first` list over every goal of the executor run: each alternative is used
-- one executor run through the allocation, the halt and the depth's read, then the outer loop's entry built
set_option maxHeartbeats 330000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
set_option rv_sym.heap true in
/-- **The result's buffer**, from label 35 to the outer loop's head or the exit. -/
theorem alloc_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {t : Model.TState}
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (E : Ent env p i L needD t live τ Q ret top rest regs m)
    (h156 : ∀ d R M, OI env t live τ top ret regs m (R .x20) d 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 156, ret, top⟩ :: rest, R, M⟩)
    (h280 : ∀ R M, FinS env t live τ top ret regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 280, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S70 env t live τ top ret regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 70, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hS
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstop := E.hstop
  have hae := E.hae
  have hDa : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans E.hD
  have hstk := E.stk
  obtain ⟨h2, h12, h13, h18, h19, hpow, hlt, hK, hl0, hl2, ⟨h, hA, ho, hτ⟩, hSp⟩ := hS
  obtain ⟨d, hd64, hbl, hlog⟩ := log2_some E.pre.2.2.1 hpow
  have e : ∀ c q : Nat, c + q = 2 ^ 64 → q ≤ 176 → 0 < q → (top + BitVec.ofNat 64 c).toNat = top.toNat - q :=
    fun c q h1 h2 h3 => by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hK' := hK
  obtain ⟨-, -, hst, hcd⟩ := hK'
  have hpre := E.pre
  obtain ⟨-, -, -, hS0, -, hd, -⟩ := hpre
  have hwh := sponge_where hS0 (E.sp ▸ hd)
  unfold spg spongeAddr at hwh
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hwh
  have e3 : (regs .x13 <<< 3).toNat = 8 * (regs .x13).toNat := by rw [toNat_shl (by omega)]; omega
  have hDc : L.d_c64_b1d69b10.hi + L.d_c64_b1d69b10.lo = 0xa0000643#64 := hL.d_c64_b1d69b10.trans E.hdB
  have wf := hw.winFacts
  unfold WinFacts at wf
  have I := imgFacts hae
  unfold ImgFacts at I
  have hHO := holesOk_of_canon hA.1.2.2.1
  rw [hA.1.1, hA.1.2.1] at hHO
  have ha := E.haff h.list.holes
  have hR := And.intro h2 (And.intro h12 (And.intro h13 (And.intro h18 h19)))
  rv_introT hR
  rv_symTH hp stop [156, 280] with [hL] using [ha, E.hhalt]
  all_goals try first
    | exact hHO.1
    | exact hHO.2
    | exact ⟨1, rfl⟩
    | omega
    | (rw [hl2]; exact inWindow_iff.2 (by omega))
    | (rw [hl2]; have := hS0.aligned; simp only [spg, spongeAddr, GenF.Layouts.Transcript.sponge, BitVec.add_zero,
        Rv64mc.Layouts.Sponge.byteAlign] at this; exact this)
    | (rw [e3]; show _ + 8 ≤ _; omega)
    | (rw [hDc]; refine inWindow_iff.2 (.inr ⟨?_, ?_⟩) <;>
        rw [BitVec.toNat_add, toNat_shr] <;> simp <;> omega)
  · -- `count = 0`: the empty `Vec`, to the exit
    have hz : (regs .x13).toNat = 0 := by have := congrArg BitVec.toNat hc_1; rw [e3] at this; simp at this; omega
    have hz' : regs .x13 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hz]; rfl)
    have q1 := e _ 152 rfl (by omega) (by omega)
    have q2 := e _ 144 rfl (by omega) (by omega)
    have q3 := e _ 136 rfl (by omega) (by omega)
    have q4 := e _ 168 rfl (by omega) (by omega)
    obtain ⟨K1, H1, S1⟩ := keep_local (a := top + 18446744073709551464#64) (v := 0#64) E hK ⟨h, hA, ho, hτ⟩ hSp
      (by omega) (by omega)
    obtain ⟨K2, H2, S2⟩ := keep_local (a := top + 18446744073709551472#64) (v := 8#64) E K1 H1 S1 (by omega) (by omega)
    obtain ⟨K3, H3, S3⟩ := keep_local (a := top + 18446744073709551480#64) (v := 0#64) E K2 H2 S2 (by omega) (by omega)
    obtain ⟨K4, ⟨h4, H4, -, -⟩, S4⟩ := keep_local (a := top + 18446744073709551448#64) (v := regs .x13) E K3 H3 S3
      (by omega) (by omega)
    have q0 := e _ 176 rfl (by omega) (by omega)
    have q5 := e _ 160 rfl (by omega) (by omega)
    refine h280 _ _ ⟨rfl, K4, 8#64, [], t, [], h4, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun k hk => absurd hk (by simp),
      S4, by simp, by rw [hz]; decide, by rw [hz]; exact BufH.nil _, by simpa using H4, by simp⟩
    · rw [Rv64mc.Proof.Whir.SampleQueriesP.run_eq hlog, Rv64mc.Proof.Whir.SampleQueriesP.loop_stop (by simp [hz])]
    all_goals simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne]
    · exact hl0
    · exact hl2
    · exact hz'.symm
    · rfl
  · -- `8 count = 0` with `count ≠ 0`: no such run
    exfalso
    have := congrArg BitVec.toNat hc_1; rw [e3] at this; simp at this
    exact hc (BitVec.eq_of_toNat_eq (by simp; omega))
  · obtain ⟨I1, -, I3, I4, -, I6, -⟩ := I
    have hHA := hA.2.2.2.2.2.2
    rw [I3, I4, I6] at hHA
    rw [hL.d_ALLOCATOR, E.hD, show ((2684362760#64 + 8#64 : Word).toNat + 8) = env.alloc.heap + 16 by rw [I1]; rfl]
    exact hHA
  · -- the halt: the allocation failed, so there is no room for it
    have hn0 : (regs .x13).toNat ≠ 0 := fun h0 => hc_1 (BitVec.eq_of_toNat_eq (by rw [e3, h0]; rfl))
    have q72 := e _ 128 rfl (by omega) (by omega)
    have k8 : (top + 18446744073709551496#64).toNat = (top + 18446744073709551488#64).toNat + 8 := by
      rw [e _ 120 rfl (by omega) (by omega), q72]; omega
    simp only [Tactic.rf_set_x1] at hret1_14
    have hn := aff_err (r' := r1) hret1_14 (by rf_simp; exact ⟨1, rfl⟩) hret1_16 (by rf_simp; exact k8) hc
    have hn' : galloc h (8 * (regs .x13).toNat) 8 = none := by rw [← e3]; exact hn
    rw [queriesP_pos hn0]
    exact galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hn'
  · have t160 : MachineState.getMem m1 (top + 18446744073709551456#64) = regs .x11 := by
      rw [aff_keep hret1_14
        (by rf_simp; rw [e _ 128 rfl (by omega) (by omega), e _ 160 rfl (by omega) (by omega)]; omega)
        (by rf_simp; rw [e _ 128 rfl (by omega) (by omega)]; omega)
        (by rf_simp; rw [hL.d_ALLOCATOR, E.hD]; apply Tactic.ne_of_toNat
            rw [e _ 160 rfl (by omega) (by omega)]; simp; omega)
        (fun g hg hgm => by have := hole_free hA.1 hg hgm; rw [e _ 160 rfl (by omega) (by omega)] at this; omega)]
      exact hl2
    rw [t160]; exact inWindow_iff.2 (by omega)
  · have t160 : MachineState.getMem m1 (top + 18446744073709551456#64) = regs .x11 := by
      rw [aff_keep hret1_14
        (by rf_simp; rw [e _ 128 rfl (by omega) (by omega), e _ 160 rfl (by omega) (by omega)]; omega)
        (by rf_simp; rw [e _ 128 rfl (by omega) (by omega)]; omega)
        (by rf_simp; rw [hL.d_ALLOCATOR, E.hD]; apply Tactic.ne_of_toNat
            rw [e _ 160 rfl (by omega) (by omega)]; simp; omega)
        (fun g hg hgm => by have := hole_free hA.1 hg hgm; rw [e _ 160 rfl (by omega) (by omega)] at this; omega)]
      exact hl2
    rw [t160]; have := hS0.aligned; simp only [spongeAddr, GenF.Layouts.Transcript.sponge, BitVec.add_zero,
      Rv64mc.Layouts.Sponge.byteAlign] at this; exact this
  · -- the buffer allocated: the outer loop's head
    have hn0 : (regs .x13).toNat ≠ 0 := fun h0 => hc_1 (BitVec.eq_of_toNat_eq (by rw [e3, h0]; rfl))
    obtain ⟨I1, -, I3, I4, -, I6, -⟩ := I
    have q128 := e _ 128 rfl (by omega) (by omega)
    have q104 := e _ 104 rfl (by omega) (by omega)
    have k8 : (top + 18446744073709551496#64).toNat = (top + 18446744073709551488#64).toNat + 8 := by
      rw [e _ 120 rfl (by omega) (by omega), q128]; omega
    have k16 : (top + 18446744073709551504#64).toNat = (top + 18446744073709551488#64).toNat + 16 := by
      rw [e _ 112 rfl (by omega) (by omega), q128]; omega
    have k24 : (top + 18446744073709551488#64).toNat + 24 ≤ (top + 18446744073709551512#64).toNat := by
      rw [q104, q128]; omega
    have kl : env.stackLimit.toNat ≤ (top + 18446744073709551488#64).toNat := by omega
    have kself : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by rw [hDa, I1]; rfl
    have ka : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hDa, I1]; rfl
    have t176 := aff_keep (a := top + 18446744073709551440#64) hret1_14
      (by rf_simp; rw [q128, e _ 176 rfl (by omega) (by omega)]; omega) (by rf_simp; rw [q128]; omega)
      (by rf_simp; rw [hDa]; apply Tactic.ne_of_toNat; rw [e _ 176 rfl (by omega) (by omega)]; simp; omega)
      (fun g hg hgm => by have := hole_free hA.1 hg hgm; rw [e _ 176 rfl (by omega) (by omega)] at this; omega)
    have t160 := aff_keep (a := top + 18446744073709551456#64) hret1_14
      (by rf_simp; rw [q128, e _ 160 rfl (by omega) (by omega)]; omega) (by rf_simp; rw [q128]; omega)
      (by rf_simp; rw [hDa]; apply Tactic.ne_of_toNat; rw [e _ 160 rfl (by omega) (by omega)]; simp; omega)
      (fun g hg hgm => by have := hole_free hA.1 hg hgm; rw [e _ 160 rfl (by omega) (by omega)] at this; omega)
    simp only [Tactic.rf_set_x1] at hret1_14
    obtain ⟨P, g', hga, hP0, hA2, hfresh, hhi, ⟨hPb, hPt, hP8⟩, hFr⟩ :=
      alloc_site (r' := r1) (offs_of_image hae) hA hτ (by rf_simp; exact kself) (by rf_simp; exact kl)
        (by rf_simp; exact k24) (by rf_simp; exact ⟨1, rfl⟩) hret1_14 hret1_16 (by rf_simp; exact k8) hc_2 ka
        (by rf_simp; exact k16) rfl
    simp only [Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x13, e3] at hga hP0 hA2 hfresh hhi hPt
    rw [← hP0] at hA2 hfresh hPt hPb
    have hst1 : env.Static (MachineState.setMem m1 (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (MachineState.getMem m1 (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          MachineState.getMem m1 (top + 18446744073709551504#64))) :=
      EnvH.static_setMem hret1_15 (by rw [ka]; have := env.alloc_ok.2.2.2.2; omega)
    obtain ⟨K1, S1⟩ := kp_step E hK hSp hFr hst1 (by simp only [MachineState.code_setMem, hret1_17])
    have q152 := e _ 152 rfl (by omega) (by omega)
    have q144 := e _ 144 rfl (by omega) (by omega)
    have q136 := e _ 136 rfl (by omega) (by omega)
    have q168 := e _ 168 rfl (by omega) (by omega)
    have q176 := e _ 176 rfl (by omega) (by omega)
    have q160 := e _ 160 rfl (by omega) (by omega)
    obtain ⟨K2, A2, S2⟩ := store_local (a := top + 18446744073709551464#64) (v := regs .x13) E K1 hA2 S1
      (by omega) (by omega)
    obtain ⟨K3, A3, S3⟩ := store_local (a := top + 18446744073709551472#64)
      (v := MachineState.getMem m1 (top + 18446744073709551488#64)) E K2 A2 S2 (by omega) (by omega)
    obtain ⟨K4, A4, S4⟩ := store_local (a := top + 18446744073709551480#64) (v := 0#64) E K3 A3 S3
      (by omega) (by omega)
    obtain ⟨K5, A5, S5⟩ := store_local (a := top + 18446744073709551448#64) (v := regs .x13) E K4 A4 S4
      (by omega) (by omega)
    have hsb := A5.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
    simp only [Hole.stop] at hsb
    have hx8 := depth (M := ((((MachineState.setMem m1 (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (MachineState.getMem m1 (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          MachineState.getMem m1 (top + 18446744073709551504#64))).setMem
            (top + 18446744073709551464#64) (regs .x13)).setMem (top + 18446744073709551472#64)
              (MachineState.getMem m1 (top + 18446744073709551488#64))).setMem
                (top + 18446744073709551480#64) 0#64).setMem (top + 18446744073709551448#64) (regs .x13))
      (M' := ((MachineState.setMem m1 (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (MachineState.getMem m1 (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          MachineState.getMem m1 (top + 18446744073709551504#64))).setMem
            (top + 18446744073709551464#64) (regs .x13)).setMem (top + 18446744073709551472#64)
              (MachineState.getMem m1 (top + 18446744073709551488#64)))
      K5.2.2.1 K3.2.2.1 E.hmul E.htab hd64 hbl
    rw [← E.hdB, ← hL.d_c64_b1d69b10, ← E.hdA, ← hL.d_c8_14ca7de5] at hx8
    refine h156 d _ _ ⟨rfl, hx8, rfl, rfl, rfl, rfl, ?_, K5, ⟨g', A5, hfresh, ?_⟩, hlog, hlt, by omega,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, [], t, (regs .x13).toNat, rfl, by omega, fun k hk => absurd hk (by simp), S5,
      Rv64mc.Proof.Whir.SampleQueriesP.run_eq hlog⟩
    · simp only [Tactic.rf_get_x14, spg, spongeAddr, GenF.Layouts.Transcript.sponge, BitVec.add_zero]
      rw [t160, hl2]
    · rw [queriesP_pos hn0]; exact hsb.trans hhi
    all_goals simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne]
    · exact t176.trans hl0
    · exact t160.trans hl2
    · rfl
  · -- `count = 0` with `8 count ≠ 0`: no such run
    exfalso
    exact hc_1 (BitVec.eq_of_toNat_eq (by rw [e3, show (regs .x13).toNat = 0 by rw [hc]; rfl]; rfl))

end Rv64mc.ProofF.Whir.SampleQueries
