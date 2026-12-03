/-
  Rv64mcFaithful.ProofF.Whir.LanesOf.Zero

  `lanes_of` at level `0`, from label 41 (program counter 82): the capacity's overflow check (`len >> 59`, never set:
  the row lies in a window); for `len = 0` the empty `Vec` to the exit (label 79); else the buffer of `16 len` bytes by
  the inlined `GlobalAlloc::alloc` (`allocate_first_fit`, `halt` on `Err`, `used` raised) to the copy loop's head
  (label 70, `ZeroI` at `0`). The halt is reached only where the allocation fails, so without `Room` for the peak.

  ## Main results

  * `lanesP_zero`, `zero_ok`
-/

import Rv64mcFaithful.ProofF.Whir.LanesOf.Ext

namespace Rv64mc.ProofF.Whir.LanesOf

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW HolesOk)
open Rv64mc.GenF.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0 (Link tmpl)

theorem lanesP_zero {row : List Word} {regs : Reg → Word} {m : MachineState} (hlv : regs .x11 = 0#64)
    (hn0 : row.length ≠ 0) : lanesP row regs m = alignSize (16 * row.length) := by
  have := lanes_zero_length (row := row) hlv
  simp only [lanes, List.length_map] at this
  simp only [lanesP, abuf, GenF.Layouts.E.byteSize, this]
  split
  · omega
  · rfl

set_option rv_sym.heap true in
theorem zero_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {row : List Word} {live : List Hole}
    {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (E : Ent env p i L row live τ Q ret top rest regs m) (hlv : regs .x11 = 0#64)
    (hloop : ∀ R M, ZeroI env row live τ top ret regs m 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 140, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ProS env live τ top ret regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 82, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hS
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstop := E.hstop
  have hae := E.hae
  have hDa : L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo = 0xa0002008#64 := hL.d_ALLOCATOR_1.trans E.hD1
  have hsp := E.sp
  have hstk := E.stk
  have hpre := E.pre
  obtain ⟨-, ⟨hs8, hs1, hs2⟩, h13, -⟩ := hpre
  have hr8 := row_al E.pre
  obtain ⟨h2, h8, h9, h18, h11, ⟨c21, c22, c23, c24, c25, c26, c27⟩, ⟨hsv, hfr, hst, hcd⟩, h, hA, -, hτ⟩ := hS
  have wf := hw.winFacts
  unfold WinFacts at wf
  have I := imgFacts hae
  unfold ImgFacts at I
  have hlen : row.length < 2 ^ 29 := by
    rcases Nat.eq_zero_or_pos row.length with h0 | h0
    · omega
    · have := row_win E.pre (by omega); omega
  have e13 : (regs .x13).toNat = row.length := by rw [h13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e4 : (regs .x13 <<< 4).toNat = 16 * row.length := by rw [toNat_shl (by rw [e13]; omega), e13]; omega
  have hHO := holesOk_of_canon hA.1.2.2.1
  rw [hA.1.1, hA.1.2.1] at hHO
  have hHA := hA.2.2.2.2.2.2
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h18 (And.intro h11 (And.intro c21 (And.intro c22
    (And.intro c23 (And.intro c24 (And.intro c25 (And.intro c26 c27))))))))))
  have ha := E.haff h.list.holes
  rv_introT hR
  rv_symTH hp stop [140, 158] with [hL, hDa] using [ha, E.hhalt]
  all_goals try first
    | exact hHO.1
    | exact hHO.2
    | exact ⟨1, rfl⟩
    | omega
  · -- `len = 0`: the empty `Vec`
    have hn0 : row.length = 0 := by rw [← e13, hc]; rfl
    have hl0 : (lanes row regs).length = 0 := by rw [lanes_zero_length hlv]; exact hn0
    exact fin E _ _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨hsv, hfr, hst, hcd⟩, 0, [], h, hc,
      by rw [hl0]; rfl, by omega, by rw [Tactic.rf_get_x10]; decide, BufH.nil _, fun k hk => absurd hk (by omega),
      by simpa using hA, by simp⟩
  · obtain ⟨I1, -, I3, I4, -, I6, -⟩ := I
    rw [I3, I4, I6] at hHA
    rw [hDa, show ((2684362760#64 + 8#64 : Word).toNat + 8) = env.alloc.heap + 16 by rw [I1]; rfl]
    exact hHA
  · rw [e4]; show 16 * row.length + 8 ≤ 2 ^ 63; omega
  · -- the halt: the allocation failed, so there is no room for it
    have hn0 : row.length ≠ 0 := fun h0 => hc_2 (BitVec.eq_of_toNat_eq (by rw [e13, h0]; rfl))
    have ex : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
    have k8 : (top + 18446744073709551552#64).toNat = (top + 18446744073709551544#64).toNat + 8 := by
      rw [ex, toNat_neg (k := 64) rfl (by omega)]; omega
    simp only [Tactic.rf_set_x1] at hret1_14
    have hn := aff_err (r' := r1) hret1_14 (by rf_simp; exact ⟨1, rfl⟩) hret1_16 (by rf_simp; exact k8) hc
    have hn' : galloc h (16 * row.length) 8 = none := by rw [← e4]; exact hn
    rw [lanesP_zero hlv hn0]
    exact galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hn'
  · -- the buffer allocated: the copy loop's head
    have hn0 : row.length ≠ 0 := fun h0 => hc_2 (BitVec.eq_of_toNat_eq (by rw [e13, h0]; rfl))
    obtain ⟨I1, -, I3, I4, -, I6, -⟩ := I
    have ex : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
    have k8 : (top + 18446744073709551552#64).toNat = (top + 18446744073709551544#64).toNat + 8 := by
      rw [ex, toNat_neg (k := 64) rfl (by omega)]; omega
    have k16 : (top + 18446744073709551560#64).toNat = (top + 18446744073709551544#64).toNat + 16 := by
      rw [ex, toNat_neg (k := 56) rfl (by omega)]; omega
    have k24 : (top + 18446744073709551544#64).toNat + 24 ≤ (top + 18446744073709551568#64).toNat := by
      rw [ex, toNat_neg (k := 48) rfl (by omega)]; omega
    have kl : env.stackLimit.toNat ≤ (top + 18446744073709551544#64).toNat := by omega
    have kself : (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo + 8#64).toNat = env.alloc.heap + 8 := by rw [hDa, I1]; rfl
    have ka : (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo).toNat = env.alloc.heap := by rw [hDa, I1]; rfl
    simp only [Tactic.rf_set_x1] at hret1_14
    obtain ⟨P, g', hga, hP0, hA2, hfresh, hhi, ⟨hPb, hPt, hP8⟩, hFr⟩ :=
      alloc_site (r' := r1) (offs_of_image hae) hA hτ (by rf_simp; exact kself) (by rf_simp; exact kl)
        (by rf_simp; exact k24) (by rf_simp; exact ⟨1, rfl⟩)
        hret1_14 hret1_16 (by rf_simp; exact k8) hc ka (by rf_simp; exact k16) rfl
    simp only [Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x13, e4] at hga hP0 hA2 hfresh hhi hPt
    rw [← hP0] at hA2 hfresh hPt hPb
    have hla : 16 * row.length ≤ alignSize (16 * row.length) := by
      unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
    have hsb := hA2.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
    simp only [Hole.stop] at hsb
    have hok := env.alloc_ok.2.2.2.2
    have hnw : ∀ a : Word, top.toNat - 48 ≤ a.toNat → a.toNat < top.toNat →
        MachineState.getMem (MachineState.setMem m1 (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo)
          (MachineState.getMem m1 (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo) +
            MachineState.getMem m1 (top + 18446744073709551560#64))) a = M.getMem a := fun a h1 h2 =>
      hFr a fun hw => by
        unfold StepW MayWriteH at hw
        rw [toNat_neg (k := 48) rfl (by omega)] at hw
        rcases hw with h | h | h | h <;> first | exact h | omega
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsv
    have e : ∀ c k : Nat, c + k = 2 ^ 64 → k ≤ 48 → 0 < k →
        (top + BitVec.ofNat 64 c).toNat = top.toNat - k := fun c k h1 h2 h3 => by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have et : (regs .x13 <<< 3 + 18446744073709551608#64).toNat = 8 * row.length - 8 := by
      rw [BitVec.toNat_add, toNat_shl (by rw [e13]; omega), e13]; simp; omega
    have et3 : ((regs .x13 <<< 3 + 18446744073709551608#64) >>> 3).toNat = row.length - 1 := by
      rw [toNat_shr, et]; simp; omega
    have et4 : ((regs .x13 <<< 3 + 18446744073709551608#64) >>> 3 <<< 4).toNat = 16 * (row.length - 1) := by
      rw [toNat_shl (by rw [et3]; omega), et3]; omega
    refine hloop _ _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
      by rw [Tactic.rf_get_x9]; exact h13, ?_, ?_, MachineState.getMem m1 (top + 18446744073709551544#64), g', rfl,
      rfl, ?_, by omega, hA2, hfresh, ?_, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
    · have := e _ 8 rfl (by omega) (by omega)
      rw [hnw _ (by omega) (by omega), s1]
    · have := e _ 16 rfl (by omega) (by omega)
      rw [hnw _ (by omega) (by omega), s2]
    · have := e _ 24 rfl (by omega) (by omega)
      rw [hnw _ (by omega) (by omega), s3]
    · have := e _ 32 rfl (by omega) (by omega)
      rw [hnw _ (by omega) (by omega), s4]
    · have := e _ 40 rfl (by omega) (by omega)
      rw [hnw _ (by omega) (by omega), s5]
    · have := e _ 48 rfl (by omega) (by omega)
      rw [hnw _ (by omega) (by omega), s6]
    · exact hfr.trans hFr fun a h => StepW.heapW h (fun b hb _ => hb)
        (by rw [toNat_neg (k := 48) rfl (by omega), hsp]; omega)
    · exact EnvH.static_setMem hret1_15 (by rw [ka]; omega)
    · simp only [MachineState.code_setMem, hret1_17, hcd]
    · apply BitVec.eq_of_toNat_eq
      rw [Tactic.rf_get_x11, BitVec.toNat_add, et3, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp; omega
    · apply BitVec.eq_of_toNat_eq
      have hrw := row_win E.pre hn0
      rw [Tactic.rf_get_x18, BitVec.toNat_add, et, toNat_add_ofNat (by omega)]; omega
    · apply BitVec.eq_of_toNat_eq
      rw [Tactic.rf_get_x13, BitVec.toNat_add, BitVec.toNat_add, et4, toNat_add_ofNat (by omega)]
      have : (24#64 : Word).toNat = 24 := rfl
      omega
    · rw [lanesP_zero hlv hn0]; omega
  · -- `len >> 59` is zero: the row lies in a window
    exfalso
    exact hc (BitVec.eq_of_toNat_eq (by rw [toNat_shr, e13]; simp; omega))

end Rv64mc.ProofF.Whir.LanesOf
