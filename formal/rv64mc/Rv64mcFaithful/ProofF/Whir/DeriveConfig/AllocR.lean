/-
  Rv64mcFaithful.ProofF.Whir.DeriveConfig.AllocR

  `derive_config` from label 77 to label 95: `log_inv_rates = vec![log_inv_rate]`, the inlined allocation of 8
  bytes (`allocate_first_fit`, `halt` on `Err`, `used` raised), the rate stored, the header `(1, ptr, 1)` at
  `sp + 0x20`, and `folds[0]` read back. The halt is reached only where the allocation fails, so without `Room` for
  the peak. The state after it, `SC`, is the first of the frame's shape `Hd` (the slice's pointer and the two
  headers) and `Vs` (the vectors' words and blocks), which every later part keeps.

  ## Main definitions

  * `Hd`, `Vs`, `SC`

  ## Main results

  * `allocR`
-/

import Rv64mcFaithful.ProofF.Whir.DeriveConfig.AllocF

namespace Rv64mc.ProofF.Whir.DeriveConfig

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW HolesOk)
open Rv64mc.GenF.Verifier.Whir.DeriveConfig (Link tmpl)

/-- **The frame's words**: the slice's pointer `q` at `sp`, `folds`' header `(cF, pF, nF)` at `sp + 8`,
`log_inv_rates`' `(cR, pR, nR)` at `sp + 0x20`. -/
def Hd (M : MachineState) (top q cF pF nF cR pR nR : Word) : Prop :=
  M.getMem (top + 0xffffffffffffff30#64) = q ∧ M.getMem (top + 0xffffffffffffff38#64) = cF ∧
    M.getMem (top + 0xffffffffffffff40#64) = pF ∧ M.getMem (top + 0xffffffffffffff48#64) = nF ∧
    M.getMem (top + 0xffffffffffffff50#64) = cR ∧ M.getMem (top + 0xffffffffffffff58#64) = pR ∧
    M.getMem (top + 0xffffffffffffff60#64) = nR

/-- **The two vectors**: `nF` folds at `pF`, `nR` rates `r + 3 k` at `pR`, both 8-aligned, their buffers (of `cF`
and `cR` words) the blocks in use besides `live`, rates' first, new, ending at most `τ + B`. -/
def Vs (env : EnvH) (live : List Hole) (τ B : Nat) (M : MachineState) (r : Nat) (pF pR : Word)
    (cF cR nF nR : Nat) : Prop :=
  Folds M pF nF ∧ Rates M pR r nR ∧ pF.toNat % 8 = 0 ∧ pR.toNat % 8 = 0 ∧
    HS env live τ B M [⟨pR.toNat, alignSize (8 * cR)⟩, ⟨pF.toNat, alignSize (8 * cF)⟩]

/-- **Label 95** (program counter 190): both vectors of one element (`folds = [6]`, `log_inv_rates = [r]`),
`folds[0]` in `a0`, `log_n`, the slice's length, the slot and the rate in `s1`, `s4`, `s5`, `s6`. -/
def SC (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (b a : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffff30#64 ∧ R .x9 = regs .x11 ∧ R .x10 = 6#64 ∧ R .x20 = qw (2 * (15 * b + a) + 1) ∧
    R .x21 = regs .x10 ∧ R .x22 = regs .x12 ∧ Ix b a regs ∧ Kp env live top ret regs m M ∧
    ∃ pF pR, Hd M top (qw (2 * (15 * b + a))) 1#64 pF 1#64 1#64 pR 1#64 ∧ Vs env live τ 32 M (b + 1) pF pR 1 1 1 1

/-- **A word of the frame above the call's result is kept by `allocate_first_fit`.** -/
theorem aff_keep {env : EnvH} {M m1 : MachineState} {g : LHeap} {lv : List Hole} {regs : Reg → Word} {x : Word}
    (hf : FrameW (AffW g.list.holes regs M) M m1) (hA : AllocAt env.alloc M g lv)
    (hsl : env.stackLimit.toNat ≤ x.toNat) (h10 : (regs .x10).toNat + 24 < 2 ^ 64)
    (h0 : x.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ x.toNat)
    (h11 : (regs .x11).toNat + 16 ≤ env.stackLimit.toNat) : m1.getMem x = M.getMem x := by
  have hlay := env.layout
  refine hf x fun hw => ?_
  rcases hw with h | h | h | h | ⟨g0, hg0, hm⟩
  · subst h; omega
  · subst h; rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)] at h0; omega
  · subst h; rw [BitVec.toNat_add, show (16 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)] at h0; omega
  · subst h
    have := (regs .x11).isLt
    rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl] at hsl
    have := Nat.mod_le ((regs .x11).toNat + 8) (2 ^ 64)
    by_cases hlt : (regs .x11).toNat + 8 < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hlt] at hsl; omega
    · omega
  · have := hole_free hA.1 hg0 hm; omega

set_option maxHeartbeats 310000 in -- one executor run: 18 instructions, the allocation, `halt`, the heap and frame
set_option rv_sym.heap true in
/-- **Label 77 to label 95**: `log_inv_rates = vec![log_inv_rate]`. -/
theorem allocR {env : EnvH} {p : Lprog (Op Reg) Reg} {i needG : Nat} {L : Link} {live : List Hole} {τ : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (E : Ent env p i needG L live τ Q ret top rest regs m) {b a : Nat}
    (hk : ∀ R M, SC env live τ top ret regs m b a R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 190, ret, top⟩ :: rest, R, M⟩) {R : Reg → Word} {M : MachineState}
    (hS : SB env live τ top ret regs m b a R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩ := by
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstk := E.stk
  have hae := E.hae
  obtain ⟨h2, h8, h18, h9, h19, h20, h21, h22, ⟨hb, ha4, hrb, hra⟩, hK, s0, s8, s10, s18, hF6, hP8, g, lv, hA, hlv,
    hbf, hτ⟩ := hS
  have hK' : True → Kp env live top ret regs m M := fun _ => hK
  obtain ⟨hsv, hfr, hst, hcd⟩ := hK
  clear hsv
  obtain ⟨-, -, hs1, hs2⟩ := E.pre
  rw [E.sp] at hs1
  simp only [GenF.Layouts.ResultWhirConfig.byteSize] at hs2
  have I := imgFacts hae
  unfold ImgFacts at I
  obtain ⟨I1, I2, I3, I4, -, I6, -⟩ := I
  have hHO := holesOk_of_canon hA.1.2.2.1
  rw [hA.1.1, hA.1.2.1] at hHO
  have hHA := hA.2.2.2.2.2.2
  rw [I3, I4, I6] at hHA
  have hlay := env.layout
  have hhe := hw.heapEnd_le
  have hsl := hw.stackLimit_ge
  have hss := env.stat_le_stack
  -- `folds`' block, in use
  have hbF : (⟨(R .x23).toNat, 16⟩ : Hole) ∈ lv := hlv.mem_iff.2 (List.mem_cons_self ..)
  have hFk := hA.1.2.2.1.block _ hbF
  rw [hA.1.1, hA.1.2.1] at hFk
  dsimp only [Hole.stop] at hFk
  have hFm : (⟨(R .x23).toNat, 16⟩ : Hole).Mem (R .x23).toNat := by simp only [Hole.Mem, Hole.stop]; omega
  have hτ' : g.list.hi ≤ τ + 16 := hτ
  have hgA := E.haff g.list.holes
  have hR := And.intro h2 (And.intro h8 (And.intro h18 (And.intro h9 (And.intro h19 (And.intro h20 (And.intro h21
    h22))))))
  rv_introT hR
  rv_symTH hp stop [190] with [hL] using [hgA, E.hhalt]
  · rw [show ((2684362768#64 : Word).toNat + 8) = env.alloc.heap + 16 by rw [I1]; rfl]; exact hHA
  · exact hHO.1
  · exact hHO.2
  · exact ⟨1, rfl⟩
  · -- the halt: the allocation failed, so there is no room for it
    intro fr st r' m' h2' hacc
    have hx : (top + 18446744073709551464#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
    have hn := aff_err (r' := r1) hret1_14 hret1_16 (s8 := top + 18446744073709551472#64) (by rf_simp; exact ⟨1, rfl⟩)
      (by rf_simp; rw [hx, toNat_neg (k := 144) rfl (by omega)]; omega) hc
    refine E.hstop fr st r' m' ⟨h2', fun hr => galloc_none_not_room hA.1 hτ' ⟨1, rfl⟩ hn ?_⟩ hacc
    simp only [Room, configP] at hr ⊢
    rf_simp
    rw [show alignSize (8#64 : Word).toNat = 16 by decide]
    omega
  all_goals
    have hx : (top + 18446744073709551464#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
    obtain ⟨P, g', hga, hP0, hA2, hfresh, hhi, ⟨hPb, hPt, hP8'⟩, hFr⟩ :=
      alloc_site (sp := top + 18446744073709551512#64) (a := 2684362760#64)
        (s := top + 18446744073709551480#64) (r' := r1) (offs_of_image hae) hA hτ'
        (by rf_simp; rw [I1]; rfl) (by rf_simp; omega)
        (by rf_simp; rw [hx, toNat_neg (k := 104) rfl (by omega)]; omega) (by rf_simp; exact ⟨1, rfl⟩)
        hret1_14 hret1_16 (by rf_simp; rw [hx, toNat_neg (k := 144) rfl (by omega)]; omega) hc
        (by rw [I1]; rfl) (by rf_simp; rw [hx, toNat_neg (k := 136) rfl (by omega)]; omega) rfl
    simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, Tactic.rf_get_x13] at hP0 hA2 hfresh hhi hPt
    rw [show alignSize (8#64 : Word).toNat = 16 by decide] at hA2 hfresh hhi hPt
    have hPw : MachineState.getMem m1 (top + 18446744073709551464#64) = BitVec.ofNat 64 P := by
      rw [← hP0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hPn : (MachineState.getMem m1 (top + 18446744073709551464#64)).toNat = P := hP0
  · rw [hPw]; exact hw.heap (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)
  · rw [hPn]; omega
  · refine WindowsH.noCodeAt_of_code hw ?_ ?_ (by decide)
    · simp only [MachineState.code_setMem, hret1_17, hcd]
    · rw [hPw]; exact hw.heap (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)
  · -- label 95
    have t200 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
    have t176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
    have t168 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
    have t160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
    have hD : (2684362760#64 : Word).toNat = 0xa0002008 := rfl
    have hlvs : ∀ c ∈ live, c ∈ lv := fun c hc => hlv.mem_iff.2 (List.mem_cons_of_mem _ hc)
    have hPm : ({ addr := P, size := 16 } : Hole).Mem (MachineState.getMem m1 (top +
        18446744073709551464#64)).toNat := by
      rw [hPn]; simp only [Hole.Mem, Hole.stop]; omega
    have hPF : P ≠ (R .x23).toNat := fun e => by
      have := hA2.1.2.2.1.eq_of_mem (List.mem_append_right _ (List.mem_cons_self ..))
        (List.mem_append_right _ (List.mem_cons_of_mem _ hbF)) (x := P) (by simp only [Hole.Mem, Hole.stop]; omega)
        (by rw [e]; exact hFm)
      exact hfresh (by rw [this]; exact hbF)
    have hF0 : (m1.setMem 2684362760#64 (MachineState.getMem m1 2684362760#64 +
        MachineState.getMem m1 (top + 18446744073709551480#64))).getMem (R .x23) = 6#64 := by
      rw [step_keep hA hFr hbF hFm]
      have := hF6 0 (by omega)
      simp only [Nat.mul_zero, ↓reduceIte] at this
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      exact this
    have hs12 : regs .x12 = BitVec.ofNat 64 (b + 1) := by
      apply BitVec.eq_of_toNat_eq; rw [hrb, BitVec.toNat_ofNat]; omega
    have hPlt : P + 16 ≤ top.toNat - 208 := by omega
    have hDlt : 0xa0002008 + 48 ≤ top.toNat - 208 := by rw [I1, I2] at hss; omega
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hPn]; omega)), hF0]
    refine hk _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨hb, ha4, hrb, hra⟩, (hK' trivial).step (((((hFr.mono fun x hs =>
      Wp.of_step hs hlvs (by rw [toNat_neg (k := 104) rfl (by omega)]; omega)).setMem (Wp.blk hA2
        (List.mem_cons_self ..) (fun h => hfresh (hlvs _ h)) (fun c hc => List.mem_cons_of_mem _ (hlvs c
            hc)) hPm)).setMem
        (Wp.stk (by omega) (by omega))).setMem (Wp.stk (by omega) (by omega))).setMem (Wp.stk (by omega) (by omega)))
        (by simp only [MachineState.code_setMem, hret1_17]) E.sp (by omega) hs1, R .x23,
      MachineState.getMem m1 (top + 18446744073709551464#64), ?_, ?_⟩
    all_goals
      have t208 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
      have t192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
      have t184 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
      have hk1 : ∀ x : Word, env.stackLimit.toNat ≤ x.toNat → x.toNat + 160 ≤ top.toNat →
          m1.getMem x = M.getMem x := fun x h1 h2 =>
        aff_keep hret1_14 hA h1 (by rf_simp; rw [hx]; omega) (by rf_simp; rw [hx]; omega)
          (by rf_simp; rw [show (2684362768#64 : Word).toNat = 2684362768 from rfl]; rw [I1, I2] at hss; omega)
      clear hret1_14 hret1_16 hga hgA hk
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := (apply Tactic.ne_of_toNat; simp only [t208, t200, t192, t184, t176, t168, t160, hPn, hD]; omega))
        only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
      · rw [hk1 _ (by omega) (by omega)]; exact s0
      · rw [hk1 _ (by omega) (by omega)]; exact s8
      · rw [hk1 _ (by omega) (by omega)]; exact s10
      · rw [hk1 _ (by omega) (by omega)]; exact s18
    · refine ⟨fun k hk => ?_, fun k hk => ?_, hP8, by rw [hPn]; exact hP8', ?_⟩
      · obtain rfl : k = 0 := by omega
        show MachineState.getMem _ (_ + BitVec.ofNat 64 0) = BitVec.ofNat 64 6
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        simp (disch := (apply Tactic.ne_of_toNat; simp only [t176, t168, t160, hPn]; omega))
          only [MachineState.getMem_setMem_ne]
        rw [← hF0, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hD]; omega))]
      · obtain rfl : k = 0 := by omega
        show MachineState.getMem _ (_ + BitVec.ofNat 64 0) = BitVec.ofNat 64 (b + 1 + 3 * 0)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        simp (disch := (apply Tactic.ne_of_toNat; simp only [t176, t168, t160, hPn]; omega))
          only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
        exact hs12
      · rw [hPn, show alignSize (8 * 1) = 16 by decide]
        refine ⟨g', _, allocAt_store (allocAt_store (allocAt_store (allocAt_blk hA2 (List.mem_cons_self ..) hPm)
          (by omega)) (by omega)) (by omega), List.Perm.cons _ hlv, fun c hc => ?_, by omega⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨fun h => hfresh (hlvs _ h), (hA2.1.2.2.1.stop_le_hi (List.mem_cons_self ..)).trans (by omega)⟩
        · obtain ⟨h1, h2⟩ := hbf c hc
          exact ⟨h1, by omega⟩

end Rv64mc.ProofF.Whir.DeriveConfig
