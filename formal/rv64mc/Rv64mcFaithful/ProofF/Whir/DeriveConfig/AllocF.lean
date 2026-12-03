/-
  Rv64mcFaithful.ProofF.Whir.DeriveConfig.AllocF

  `derive_config` from label 41 to label 77: `WHIR_QUERIES`' entry read (labels 41 to 53, the slice's pointer and
  length, `tbl_addr`), then `folds = vec![6]`: the inlined allocation of 8 bytes (`allocate_first_fit`, `halt` on
  `Err`, `used` raised), `6` stored, the header `(1, ptr, 1)` at `sp + 8`. The halt is reached only where the
  allocation fails, so without `Room` for the peak.

  ## Main definitions

  * `Ix`, `SB`

  ## Main results

  * `tbl_addr`, `allocF`
-/

import Rv64mcFaithful.ProofF.Whir.DeriveConfig.Entry

namespace Rv64mc.ProofF.Whir.DeriveConfig

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW HolesOk)
open Rv64mc.GenF.Verifier.Whir.DeriveConfig (Link tmpl)
open Rv64mc.ProofF.Drop.VecVecForm (allocAt_above)

/-- The window's indices: rate `b + 1`, size `a + 16`. -/
def Ix (b a : Nat) (regs : Reg → Word) : Prop :=
  b < 4 ∧ a < 15 ∧ (regs .x12).toNat = b + 1 ∧ (regs .x11).toNat = a + 16

/-- **Label 77** (program counter 154): `folds = [6]` at `pF` (`s7`), its header `(1, pF, 1)` at `sp + 8`, the
slice's pointer at `sp`, its length in `s4`; `ALLOCATOR` in `s2`, its `HoleList` in `s0`, `log_n`, the slot and
the rate in `s1`, `s5`, `s6`, `1` in `s3`; the heap with `pF`'s block in use. -/
def SB (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (b a : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffff30#64 ∧ R .x8 = 0xa0002010#64 ∧ R .x18 = 0xa0002008#64 ∧ R .x9 = regs .x11 ∧
    R .x19 = 1#64 ∧ R .x20 = qw (2 * (15 * b + a) + 1) ∧ R .x21 = regs .x10 ∧ R .x22 = regs .x12 ∧
    Ix b a regs ∧ Kp env live top ret regs m M ∧ M.getMem (top + 0xffffffffffffff30#64) = qw (2 * (15 * b + a)) ∧
    M.getMem (top + 0xffffffffffffff38#64) = 1#64 ∧ M.getMem (top + 0xffffffffffffff40#64) = R .x23 ∧
    M.getMem (top + 0xffffffffffffff48#64) = 1#64 ∧ Folds M (R .x23) 1 ∧ (R .x23).toNat % 8 = 0 ∧
    HS env live τ 16 M [⟨(R .x23).toNat, 16⟩]

private theorem tbl_addr_all : ∀ b < 4, ∀ a < 15,
    0xa0001928#64 + (BitVec.ofNat 64 (b + 1) <<< 8 - BitVec.ofNat 64 (b + 1) <<< 4) +
        (BitVec.ofNat 64 (a + 16) + 18446744073709551600#64) <<< 4 + 18446744073709551376#64 =
      0xa0001928#64 + BitVec.ofNat 64 (8 * (2 * (15 * b + a))) ∧
    0xa0001928#64 + (BitVec.ofNat 64 (b + 1) <<< 8 - BitVec.ofNat 64 (b + 1) <<< 4) +
        (BitVec.ofNat 64 (a + 16) + 18446744073709551600#64) <<< 4 + 18446744073709551384#64 =
      0xa0001928#64 + BitVec.ofNat 64 (8 * (2 * (15 * b + a) + 1)) := by
  decide +kernel

/-- **The entry's address**: rate `b + 1`'s row (`240` bytes) and size `a + 16`'s entry (`16` bytes). -/
theorem tbl_addr {x11 x12 : Word} {b a : Nat} (hb : b < 4) (ha : a < 15) (h12 : x12.toNat = b + 1)
    (h11 : x11.toNat = a + 16) :
    0xa0001928#64 + (x12 <<< 8 - x12 <<< 4) + (x11 + 18446744073709551600#64) <<< 4 + 18446744073709551376#64 =
      0xa0001928#64 + BitVec.ofNat 64 (8 * (2 * (15 * b + a))) ∧
    0xa0001928#64 + (x12 <<< 8 - x12 <<< 4) + (x11 + 18446744073709551600#64) <<< 4 + 18446744073709551384#64 =
      0xa0001928#64 + BitVec.ofNat 64 (8 * (2 * (15 * b + a) + 1)) := by
  obtain rfl : x12 = BitVec.ofNat 64 (b + 1) := by
    apply BitVec.eq_of_toNat_eq; rw [h12, BitVec.toNat_ofNat]; omega
  obtain rfl : x11 = BitVec.ofNat 64 (a + 16) := by
    apply BitVec.eq_of_toNat_eq; rw [h11, BitVec.toNat_ofNat]; omega
  exact tbl_addr_all b hb a ha

/-- `alloc_site_err` with the call's register file read off its frame. -/
theorem aff_err {hs : List Hole} {M m1 : MachineState} {g : LHeap} {regs r' : Reg → Word} {s8 : Word}
    (_hf : FrameW (AffW hs regs M) M m1) (hpost : AffPost g.list.holes regs M r' m1) (hal : (regs .x12).toNat ∣ 8)
    (hs8 : s8.toNat = (regs .x10).toNat + 8) (hz : m1.getMem s8 = 0) :
    galloc g (regs .x13).toNat (regs .x12).toNat = none :=
  alloc_site_err hal hpost hs8 hz

/-- A register of a call's file, written as `rv_sym` leaves it. -/
macro "rf_simp" : tactic => `(tactic| simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, Tactic.rf_get_x11,
  Tactic.rf_get_x12, Tactic.rf_get_x13])

set_option rv_sym.heap true in
/-- **Label 41 to label 77**: the table's entry, then `folds = vec![6]`. -/
theorem allocF {env : EnvH} {p : Lprog (Op Reg) Reg} {i needG : Nat} {L : Link} {live : List Hole} {τ : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (E : Ent env p i needG L live τ Q ret top rest regs m) {b a : Nat}
    (hk : ∀ R M, SB env live τ top ret regs m b a R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩) {R : Reg → Word} {M : MachineState}
    (hS : S41 env live τ top ret regs m b a R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 82, ret, top⟩ :: rest, R, M⟩ := by
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstk := E.stk
  have hae := E.hae
  have hDa : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans E.hD
  have hTa : L.d_c960_dba1010e.hi + L.d_c960_dba1010e.lo = 0xa0001928#64 := hL.d_c960_dba1010e.trans E.hT
  obtain ⟨h2, h10, h11, h12, h13, hb, ha4, hrb, hra, hK, g, hA, -, hτ⟩ := hS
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
  have hj0 : 2 * (15 * b + a) < 120 := by omega
  have hq0 := E.hdata _ (table_mem hj0)
  have hq1 := E.hdata _ (table_mem (j := 2 * (15 * b + a) + 1) (by omega))
  have hadr := tbl_addr (x11 := regs .x11) (x12 := regs .x12) hb ha4 hrb hra
  have hadr' : True → _ := fun _ => hadr
  clear hadr
  have hgA := E.haff g.list.holes
  have hR := And.intro h2 (And.intro h10 (And.intro h11 (And.intro h12 h13)))
  rv_introT hR
  rv_symTH hp stop [154] with [hL] using [hgA, E.hhalt]
  · rw [hTa, (hadr' trivial).1]; exact (hw.data_ok _ hq0).1
  · rw [hTa, (hadr' trivial).1]; exact (hw.data_ok _ hq0).2
  · rw [hTa, (hadr' trivial).2]; exact (hw.data_ok _ hq1).1
  · rw [hTa, (hadr' trivial).2]; exact (hw.data_ok _ hq1).2
  · rw [hDa, show ((0xa0002008#64 + 8#64 : Word).toNat + 8) = env.alloc.heap + 16 by rw [I1]; rfl]; exact hHA
  · exact hHO.1
  · exact hHO.2
  · exact ⟨1, rfl⟩
  · -- the halt: the allocation failed, so there is no room for it
    intro fr st r' m' h2' hacc
    have hx : (top + 18446744073709551464#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
    have hn := aff_err (r' := r1) hret1_14 hret1_16 (s8 := top + 18446744073709551472#64) (by rf_simp; exact ⟨1, rfl⟩)
      (by rf_simp; rw [hx, toNat_neg (k := 144) rfl (by omega)]; omega) hc
    refine E.hstop fr st r' m' ⟨h2', fun hr => galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hn ?_⟩ hacc
    simp only [Room, configP] at hr ⊢
    rf_simp
    rw [show alignSize (8#64 : Word).toNat = 16 by decide]
    omega
  all_goals
    have hx : (top + 18446744073709551464#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
    obtain ⟨P, g', hga, hP0, hA2, hfresh, hhi, ⟨hPb, hPt, hP8⟩, hFr⟩ :=
      alloc_site (sp := top + 18446744073709551512#64) (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (s := top + 18446744073709551480#64) (r' := r1) (offs_of_image hae) hA hτ
        (by rf_simp; rw [hDa]; rw [I1]; rfl) (by rf_simp; omega)
        (by rf_simp; rw [hx, toNat_neg (k := 104) rfl (by omega)]; omega) (by rf_simp; exact ⟨1, rfl⟩)
        hret1_14 hret1_16 (by rf_simp; rw [hx, toNat_neg (k := 144) rfl (by omega)]; omega) hc
        (by rw [hDa, I1]; rfl) (by rf_simp; rw [hx, toNat_neg (k := 136) rfl (by omega)]; omega) rfl
    simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, Tactic.rf_get_x13] at hP0 hA2 hfresh hhi hPt
    rw [show alignSize (8#64 : Word).toNat = 16 by decide] at hA2 hfresh hhi hPt
    have hPw : MachineState.getMem m1 (top + 18446744073709551464#64) = BitVec.ofNat 64 P := by
      rw [← hP0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hPn : (MachineState.getMem m1 (top + 18446744073709551464#64)).toNat = P := hP0
    have hlay := env.layout
    have hhe := hw.heapEnd_le
  · rw [hPw]; exact hw.heap (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)
  · rw [hPn]; omega
  · refine WindowsH.noCodeAt_of_code hw ?_ ?_ (by decide)
    · simp only [MachineState.code_setMem, hret1_17, hcd]
    · rw [hPw]; exact hw.heap (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)
  · -- label 77
    have hq0v : M.getMem (L.d_c960_dba1010e.hi + L.d_c960_dba1010e.lo + (regs .x12 <<< 8 - regs .x12 <<< 4) +
        (regs .x11 + 18446744073709551600#64) <<< 4 + 18446744073709551376#64) = qw (2 * (15 * b + a)) := by
      rw [hTa, (hadr' trivial).1]; exact env.static_data M hst _ hq0
    have hq1v : M.getMem (L.d_c960_dba1010e.hi + L.d_c960_dba1010e.lo + (regs .x12 <<< 8 - regs .x12 <<< 4) +
        (regs .x11 + 18446744073709551600#64) <<< 4 + 18446744073709551384#64) = qw (2 * (15 * b + a) + 1) := by
      rw [hTa, (hadr' trivial).2]; exact env.static_data M hst _ hq1
    have hDn : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = 0xa0002008 := by rw [hDa]; rfl
    have t208 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
    have t200 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
    have t192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
    have t184 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
    have hsl := hw.stackLimit_ge

    have hW0 : Wp env live top (regs .x10) (top + 18446744073709551408#64) := Wp.stk (by omega) (by omega)
    have hF0 : FrameW (Wp env live top (regs .x10)) M
        ((m1.setMem (top + 18446744073709551408#64) (qw (2 * (15 * b + a)))).setMem
          (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
          (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (top + 18446744073709551480#64))) :=
      fun x hx => by
        rw [get_swap (fun (e : x = top + 18446744073709551408#64) => hx (e ▸ hW0))]
        exact hFr x fun hs => hx (Wp.of_step hs (fun b hb => hb) (by rw [toNat_neg (k := 104) rfl (by omega)]; omega))
    have hA3 : AllocAt env.alloc ((m1.setMem (top + 18446744073709551408#64) (qw (2 * (15 * b + a)))).setMem
        (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (top + 18446744073709551480#64))) g'
        ({ addr := P, size := 16 } :: live) :=
      allocAt_above hA2 fun x hx => get_swap fun e => by rw [e, t208] at hx; omega
    have hPm : ({ addr := P, size := 16 } : Hole).Mem (MachineState.getMem m1 (top +
        18446744073709551464#64)).toNat := by
      rw [hPn]; simp only [Hole.Mem, Hole.stop]; omega
    rw [hq1v, hq0v]
    refine hk _ _ ⟨rfl, by show L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 = _; rw [hDa]; rfl, hDa, rfl, rfl, rfl,
      rfl, rfl, ⟨hb, ha4, hrb, hra⟩, (hK' trivial).step ((((hF0.setMem (Wp.blk hA3 (List.mem_cons_self ..) hfresh
        (fun b hb => List.mem_cons_of_mem _ hb) hPm)).setMem (Wp.stk (by omega) (by omega))).setMem
        (Wp.stk (by omega) (by omega))).setMem (Wp.stk (by omega) (by omega)))
        (by simp only [MachineState.code_setMem, hret1_17]) E.sp (by omega) hs1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    have hss := env.stat_le_stack
    have hPlt : P + 16 ≤ top.toNat - 208 := by omega
    have hDlt : 0xa0002008 + 48 ≤ top.toNat - 208 := by rw [I1, I2] at hss; omega
    clear hret1_14 hret1_16 hFr hga hgA hk hadr' hq0 hq1 hq0v hq1v
    all_goals try (simp (disch := (apply Tactic.ne_of_toNat; simp only [t208, t200, t192, t184, hPn, hDn]; omega))
      only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq])
    all_goals simp only [Tactic.rf_get_x23]
    · intro k hk
      obtain rfl : k = 0 := by omega
      show MachineState.getMem _ (_ + BitVec.ofNat 64 0) = BitVec.ofNat 64 6
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp (disch := (apply Tactic.ne_of_toNat; simp only [t208, t200, t192, t184, hPn, hDn]; omega))
        only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
    · rw [hPn]; exact hP8
    · rw [hPn]
      refine ⟨g', _, allocAt_store (allocAt_store (allocAt_store (allocAt_blk hA3 (List.mem_cons_self ..) hPm)
        (by omega)) (by omega)) (by omega), List.Perm.refl _, fun c hc => ?_, hhi⟩
      obtain rfl := List.mem_singleton.1 hc
      exact ⟨hfresh, (hA3.1.2.2.1.stop_le_hi (List.mem_cons_self ..)).trans hhi⟩

end Rv64mc.ProofF.Whir.DeriveConfig
