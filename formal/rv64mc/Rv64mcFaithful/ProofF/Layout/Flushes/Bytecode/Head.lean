/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.Head

  **`vec![constant(gpow(opcode))]`** (labels 39 to 70): the constant's one-term buffer `q1` allocated (the inlined
  `allocate_first_fit`, halting on `Err`), its term stored (the empty monomial, `gpow(opcode)`), the head `Form`
  `(1, q1, 1)` stored in the buffer `q0`, `operands.len() + 1` and the capacity test (its `capacity_overflow`
  unreachable), to `S3` at label 71.

  ## Main definitions

  * `S3`

  ## Main results

  * `alloc2`, `head`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.Entry

namespace Rv64mc.ProofF.Layout.Flushes.Bytecode

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr AllocNew allocAt_frame allocAt_setMem KeepA keepA_out keepA_live)
open Rv64mc.GenF.Verifier.Layout.Flushes.Bytecode (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needP needS needC needK needD : Nat}
  {top ret : Word} {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes}
  {operands : List Form} {ebs obs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}

/-- `constant(gpow(opcode))`, the head `Form`. -/
abbrev headF (R0 : Reg → Word) : Form := Model.constantRust (Model.gpowRust (BitVec.ofNat 64 (R0 .x12).toNat))

/-- **The state at the capacity test's target** (label 71): the head vector's buffer `⟨q0, 24⟩` holding the head
`Form` `(1, q1, 1)` over its one term at `q1` (`HC` at `64`), `operands.len()` in `s10`, plus one in `s2`. -/
structure S3 (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (operands : List Form) (q0 q1 : Nat) (R : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) :
    Prop where
  hc : HC env top ret R0 m0 live τ 64 [⟨q1, 40⟩, ⟨q0, 24⟩] M g lv
  r2 : R .x2 = spOf top
  r8 : R .x8 = 0xa0002010#64
  r9 : R .x9 = R0 .x13
  r18 : R .x18 = BitVec.ofNat 64 (operands.length + 1)
  r19 : R .x19 = R0 .x11
  r20 : R .x20 = R0 .x10
  r22 : R .x22 = BitVec.ofNat 64 q0
  r24 : R .x24 = 0xa0002008#64
  r26 : R .x26 = BitVec.ofNat 64 operands.length
  head : FormAtH M (BitVec.ofNat 64 q0) (headF R0) [⟨q1, 40⟩]
  w0 : M.getMem (BitVec.ofNat 64 q0) = 1#64
  w8 : M.getMem (BitVec.ofNat 64 q0 + 8#64) = BitVec.ofNat 64 q1
  w16 : M.getMem (BitVec.ofNat 64 q0 + 16#64) = 1#64
  t0 : M.getMem (BitVec.ofNat 64 q1) = 0#64
  q0b : env.alloc.bottom ≤ q0 ∧ q0 + 24 ≤ env.alloc.top ∧ q0 % 8 = 0
  q1b : env.alloc.bottom ≤ q1 ∧ q1 + 40 ≤ env.alloc.top ∧ q1 % 8 = 0

set_option hygiene false in
/-- Two words of `head`'s stores apart, by their numbers. -/
local macro "nevM" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat; simp only [eQ8, eQ16, eQ24, eQ32, hq, eP8, eP16, hP0, eA]; omega))

set_option hygiene false in
/-- A word of `head`'s final memory, read through its stores. -/
local macro "rd" : tactic => `(tactic| (
  simp (disch := nevM) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]))

set_option rv_sym.heap true in
/-- **The head built** (labels 50 to 70): `used` updated, the term at `q1` and the head `Form` at `q0` stored,
`operands.len() + 1`, the capacity test (its overflow branch impossible), to `S3`. -/
theorem head (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {R : Reg → Word} {M : MachineState} {g g' : LHeap} {lv : List Hole} {q0 q1 : Nat}
    (hN : AffNew env g lv (τ + 24) 40 8 q1 g' (top + 18446744073709551440#64).toNat 0xa0002008#64 M)
    (hperm : lv.Perm ([⟨q0, 24⟩] ++ live)) (hq0 : (⟨q0, 24⟩ : Hole) ∉ live ∧ q0 + 24 ≤ τ + 24)
    (hq0b : env.alloc.bottom ≤ q0 ∧ q0 + 24 ≤ env.alloc.top ∧ q0 % 8 = 0)
    (hf : FrameW (StepW env live top) m0 M) (hsv : Saved top ret R0 M) (hst : env.Static M)
    (hcode : M.code = m0.code)
    (h2 : R .x2 = top + 18446744073709551408#64) (h8 : R .x8 = 0xa0002010#64) (h9 : R .x9 = R0 .x13)
    (h18 : R .x18 = (Model.ePow (2#64, 0#64) (R0 .x12)).1) (h19 : R .x19 = R0 .x11) (h20 : R .x20 = R0 .x10)
    (h21 : R .x21 = (Model.ePow (2#64, 0#64) (R0 .x12)).2) (h22 : R .x22 = BitVec.ofNat 64 q0)
    (h23 : R .x23 = 8#64) (h24 : R .x24 = 0xa0002008#64)
    (hk : ∀ R' M' g'' lv', S3 env top ret R0 m0 live τ operands q0 q1 R' M' g'' lv' →
      At p i Q ret top rest 142 R' M') :
    At p i Q ret top rest 100 R M := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkC
  have hae := F.hae
  have hw := F.win
  have hal := F.al
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have eA : (0xa0002008#64 : Word).toNat = env.alloc.heap := by rw [i1]; rfl
  have eS : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have e176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have e160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  have hq : (M.getMem (top + 18446744073709551440#64)).toNat = q1 := hN.ptr _ rfl
  have hNd := hN.done (top + 18446744073709551456#64) (by rw [e160, e176]; omega)
  have a40 : alignSize 40 = 40 := by decide
  have hqlo := hNd.lo
  have hqhi := hNd.hi
  have hq8 := hNd.al8
  rw [a40] at hqhi
  obtain ⟨hown, hnd, hFA, hHo, hFo⟩ := F.pre
  rw [F.hsp] at hHo
  simp only [GenF.Layouts.Vec.byteSize] at hHo
  have hwo : ∀ j, j ≤ 16 → inWindow (R0 .x13 + BitVec.ofNat 64 j) 8 = true := fun j hj => by
    have := hw.top_le
    have := hw.heapEnd_le
    rcases hHo.2 with ⟨h1, h3⟩ | ⟨b, hb, -, h1, h3⟩
    · have e : (R0 .x13 + BitVec.ofNat 64 j).toNat = (R0 .x13).toNat + j := toNat_add_ofNat (by omega)
      exact hw.stackObj (by rw [e]; have := hw.stackLimit_ge; omega) (by rw [e]; omega)
    · have := F.live_bound hb
      have e : (R0 .x13 + BitVec.ofNat 64 j).toNat = (R0 .x13).toNat + j := toNat_add_ofNat (by omega)
      exact hw.heap (by rw [e]; omega) (by rw [e]; omega)
  have hsl := env.stackLimit.isLt
  have hx : (env.alloc.heap + env.alloc.statSize ≤ (R0 .x13).toNat ∨ (R0 .x13).toNat + 24 ≤ env.alloc.heap) ∧
      (R0 .x13).toNat + 24 ≤ 0xc0000000 := by
    rcases hHo.2 with ⟨h1, h3⟩ | ⟨b, hb, -, h1, h3⟩
    · omega
    · have := F.live_bound hb; omega
  have e16 : (R0 .x13 + 16#64).toNat = (R0 .x13).toNat + 16 := toNat_add_ofNat (by omega)
  have hlen : M.getMem (R0 .x13 + 16#64) = BitVec.ofNat 64 operands.length := by
    rw [F.keep_hdr hf hHo (fun b hb _ => hb) (by rw [e16]; omega) (by rw [e16]; omega)]
    obtain ⟨-, -, -, -, -, -, h, -⟩ := hFo
    exact h
  have hstU : env.Static (M.setMem 0xa0002008#64 (M.getMem 0xa0002008#64 + M.getMem (top + 18446744073709551456#64))) :=
    EnvH.static_setMem hst (by have := env.alloc_ok.2.2.2.2; rw [eA]; omega)
  have hd2 : (M.setMem 0xa0002008#64 (M.getMem 0xa0002008#64 + M.getMem (top + 18446744073709551456#64))).getMem
      (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo) = 0x0555555555555555#64 := env.static_data _ hstU _ F.hd
  have hlenU : (M.setMem 0xa0002008#64 (M.getMem 0xa0002008#64 + M.getMem (top + 18446744073709551456#64))).getMem
      (R0 .x13 + 16#64) = BitVec.ofNat 64 operands.length := by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA, e16]; omega)), hlen]
  have hlt := F.len_lt
  have hWs : WindowsH env top M := hw.after hcode
  have hql : q1 + 40 < 2 ^ 64 := by omega
  have hP0 : (BitVec.ofNat 64 q0).toNat = q0 := by rw [BitVec.toNat_ofNat]; omega
  have tn : ∀ (w : Word) (n j : Nat), w.toNat = n → n + j < 2 ^ 64 → (w + BitVec.ofNat 64 j).toNat = n + j :=
    fun w n j h1 h2 => by rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat]; omega
  have eP8 := tn _ _ 8 hP0 (by omega)
  have eP16 := tn _ _ 16 hP0 (by omega)
  have eQ8 := tn _ _ 8 hq (by omega)
  have eQ16 := tn _ _ 16 hq (by omega)
  have eQ24 := tn _ _ 24 hq (by omega)
  have eQ32 := tn _ _ 32 hq (by omega)
  have hqw : ∀ j, j ≤ 16 → j % 8 = 0 → inWindow (BitVec.ofNat 64 q0 + BitVec.ofNat 64 j) 8 = true ∧
      (BitVec.ofNat 64 q0 + BitVec.ofNat 64 j).toNat % 8 = 0 := fun j hj hj8 => by
    have e := tn _ _ j hP0 (by omega)
    have := hw.top_le
    have := hw.heapEnd_le
    refine ⟨hw.heap (by rw [e]; omega) (by rw [e]; omega), by rw [e]; omega⟩
  have w0 : inWindow (BitVec.ofNat 64 q0) 8 = true := by simpa using (hqw 0 (by omega) rfl).1
  have a0 : (BitVec.ofNat 64 q0).toNat % 8 = 0 := by rw [hP0]; omega
  obtain ⟨w8, a8⟩ := hqw 8 (by omega) rfl
  obtain ⟨w16, a16⟩ := hqw 16 (by omega) rfl
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h18 (And.intro h21 (And.intro h22
    (And.intro h23 h24))))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [142, 138] with [hL]
  all_goals try first
    | exact hwo 16 (by omega)
    | exact hw.data F.hd
    | exact (hw.data_ok _ F.hd).2
  · have hA : AllocAt env.alloc (M.setMem 0xa0002008#64 (M.getMem 0xa0002008#64 +
        M.getMem (top + 18446744073709551456#64))) g' (⟨q1, 40⟩ :: lv) := a40 ▸ hNd.mem
    have hfr : (⟨q1, 40⟩ : Hole) ∉ lv := a40 ▸ hNd.fresh
    have hsub : ∀ b ∈ [⟨q0, 24⟩] ++ live, b ∈ lv := fun b hb => hperm.symm.subset hb
    have hbase : ∀ b ∈ live, b ∈ (⟨q1, 40⟩ : Hole) :: lv := fun b hb =>
      List.mem_cons_of_mem _ (hsub b (List.mem_append_right _ hb))
    have hq1l : (⟨q1, 40⟩ : Hole) ∉ live := fun h => hfr (hsub _ (List.mem_append_right _ h))
    have hq0m : (⟨q0, 24⟩ : Hole) ∈ (⟨q1, 40⟩ : Hole) :: lv := List.mem_cons_of_mem _ (hsub _ (by simp))
    have hstp := hA.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
    simp only [Hole.stop] at hstp
    have htop := hNd.top
    rw [a40] at htop
    have hdisj : q0 + 24 ≤ q1 ∨ q1 + 40 ≤ q0 := by
      by_contra hc'
      have := hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hq0m) (List.mem_append_right _ (List.mem_cons_self ..))
        (x := max q0 q1) (by simp only [Hole.Mem, Hole.stop]; omega) (by simp only [Hole.Mem, Hole.stop]; omega)
      simp at this
    have hlay := env.layout
    have hao := env.alloc_ok.2.2.2.2
    have kq1 : ∀ w : Word, q1 ≤ w.toNat → w.toNat < q1 + 40 → KeepA env g' w := fun w h1 h2 =>
      keepA_live hA.1 (by omega) (List.mem_cons_self ..) (by simp only [Hole.Mem, Hole.stop]; omega)
    have kq0 : ∀ w : Word, q0 ≤ w.toNat → w.toNat < q0 + 24 → KeepA env g' w := fun w h1 h2 =>
      keepA_live hA.1 (by omega) hq0m (by simp only [Hole.Mem, Hole.stop]; omega)
    have hg : Model.limbs (Model.gpowRust (BitVec.ofNat 64 (R0 .x12).toNat)) = Model.ePow (2#64, 0#64) (R0 .x12) := by
      rw [Model.gpowRust, Model.limbs_gen, Model.ofLimbsW, Model.limbs_ofLimbs, BF64.toBitVec_ofBitVec,
        BF64.toBitVec_ofBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
    have hq1w : BitVec.ofNat 64 q1 = M.getMem (top + 18446744073709551440#64) :=
      BitVec.eq_of_toNat_eq (by rw [hq, BitVec.toNat_ofNat]; omega)
    refine hk _ _ g' (⟨q1, 40⟩ :: lv)
      { hc := { mem := ?_, perm := hperm.cons _, new := ?_, hi := by omega, frame := ?_,
                saved := saved_keep (by omega) hsv fun a h1 h2 => by
                  simp (disch := nevM) only [MachineState.getMem_setMem_ne],
                static := env.static_frame _ _ (fun a h1 h2 => by
                  simp (disch := nevM) only [MachineState.getMem_setMem_ne]) hst,
                code := by simp only [MachineState.code_setMem, hcode] }
        r2 := Tactic.rf_get_x2 .., r8 := Tactic.rf_get_x8 .., r9 := Tactic.rf_get_x9 ..,
        r18 := by
          rw [Tactic.rf_get_x18, hlen]
          exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
        r19 := (Tactic.rf_get_x19 ..).trans h19, r20 := (Tactic.rf_get_x20 ..).trans h20,
        r22 := Tactic.rf_get_x22 .., r24 := Tactic.rf_get_x24 .., r26 := (Tactic.rf_get_x26 ..).trans hlen,
        head := ?_, w0 := by rd, w8 := by rd; exact hq1w.symm, w16 := by rd, t0 := by rw [hq1w]; rd,
        q0b := hq0b, q1b := ⟨hqlo, hqhi, hq8⟩ }
    · refine allocAt_setMem (allocAt_setMem (allocAt_setMem (allocAt_setMem (allocAt_setMem (allocAt_setMem
        (allocAt_setMem (allocAt_setMem hA ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
      all_goals first
        | (apply kq1 <;> simp only [hq, eQ8, eQ16, eQ24, eQ32] <;> omega)
        | (apply kq0 <;> simp only [hP0, eP8, eP16] <;> omega)
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ⟨hq1l, by simp only [Hole.stop]; omega⟩
      · exact ⟨hq0.1, by simp only [Hole.stop]; omega⟩
    · intro a ha
      have n1 : a.toNat ≠ env.alloc.heap := fun h => ha (StepW.static (by omega) (by omega))
      have n2 : ¬ (q1 ≤ a.toNat ∧ a.toNat < q1 + 40) := fun h =>
        ha (stepW_new hA (List.mem_cons_self ..) hq1l hbase (by simp only [Hole.Mem, Hole.stop]; omega))
      have n3 : ¬ (q0 ≤ a.toNat ∧ a.toNat < q0 + 24) := fun h =>
        ha (stepW_new hA hq0m hq0.1 hbase (by simp only [Hole.Mem, Hole.stop]; omega))
      simp (disch := nevM) only [MachineState.getMem_setMem_ne]
      exact hf a ha
    · rw [show [(⟨q1, 40⟩ : Hole)] = [⟨(M.getMem (top + 18446744073709551440#64)).toNat, 40⟩] by rw [hq]]
      exact Memory.cstForm (Memory.cstTerm (c := Model.gpowRust (BitVec.ofNat 64 (R0 .x12).toNat)) (w := 8#64)
        (by rd) (by rd)
        (by rd) (by rw [hg]; rd) (by rw [hg]; rd)) (by omega) (by rd) (by rd) (by rd)
  · rw [hlen] at hc
    bv_omega

set_option rv_sym.heap true in
/-- **The constant's term buffer** (labels 39 to 49): the inlined `allocate_first_fit` of 40 bytes (`Err`: halt, no
room), then `head`. -/
theorem alloc2 (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    (hstop : Stop env p Q τ f operands R0 m0) {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    {q0 : Nat} (hS : S1 env top ret R0 m0 live τ q0 R M g lv)
    (hk : ∀ q1 R' M' g'' lv', S3 env top ret R0 m0 live τ operands q0 q1 R' M' g'' lv' →
      At p i Q ret top rest 142 R' M') :
    At p i Q ret top rest 78 R M := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkP
  have hae := F.hae
  have hw := F.win
  have hC := hS.hc
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  have eA' : (0xa0002008#64 : Word).toNat = env.alloc.heap := by rw [i1]; rfl
  have ha := F.haff.site hae (g := g) (lv := lv) hC.hi eA'
  have hA' := AllocAtS.intro hC.mem
  have hH := F.hhalt
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hsl := env.stackLimit.isLt
  have eS : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have e176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have e168 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have s8 : (top + 18446744073709551440#64 + 8).toNat = top.toNat - 168 := by
    rw [BitVec.toNat_add, e176]; simp; omega
  have s16 : (top + 18446744073709551440#64 + 16).toNat = top.toNat - 160 := by
    rw [BitVec.toNat_add, e176]; simp; omega
  have hq0 := hC.new _ (List.mem_singleton_self _)
  have hq0m : (⟨q0, 24⟩ : Hole) ∈ lv := hC.perm.symm.subset (by simp)
  have hq0b : env.alloc.bottom ≤ q0 ∧ q0 + 24 ≤ env.alloc.top ∧ q0 % 8 = 0 := by
    have hb := hC.mem.1.2.2.1.block _ hq0m
    have e1 := hC.mem.1.1
    have e2 := hC.mem.1.2.1
    simp only [Hole.stop] at hb
    exact ⟨by omega, by omega, hS.q8⟩
  have hR := And.intro hS.r2 (And.intro hS.r8 (And.intro hS.r9 (And.intro hS.r10 (And.intro hS.r11
    (And.intro hS.r19 (And.intro hS.r20 (And.intro hS.r22 hS.r24)))))))
  have hst := hC.static
  have hWs : WindowsH env top M := hw.after hC.code
  unfold spOf at hR
  unfold Stop PF at hstop
  unfold At
  rv_introT hR
  rv_symTH hp stop [100] with [hL] using [ha, hH]
  -- `Err`: no room
  · have hn : galloc g 40 8 = none := AffErr.of_eq hret1_16 (w := top + 18446744073709551448#64)
      (by rw [e168, e176]; omega) hc
    intro hr
    refine galloc_none_not_room hC.mem.1 hC.hi ⟨1, rfl⟩ hn ?_
    unfold Room bytecodeP at hr
    unfold Room
    have : alignSize 24 = 24 := by decide
    have : alignSize 40 = 40 := by decide
    have : alignSize GenF.Layouts.VecUsizeE.byteSize = 40 := by decide
    simp only [GenF.Layouts.Form.byteSize] at hr
    omega
  -- `Ok`: the term buffer
  · obtain ⟨q, g', hNw⟩ :=
      AffNew.of_ne hret1_16 (w := top + 18446744073709551448#64) (by rw [e168, e176]; omega) hc
    have hW : ∀ a : Word, top.toNat - 104 ≤ a.toNat → ¬(StepW env lv (top + 18446744073709551408#64) a ∨
        a = top + 18446744073709551440#64 ∨ a = top + 18446744073709551440#64 + 8 ∨
        a = top + 18446744073709551440#64 + 16) := fun a h1 => by
      rintro (h | rfl | rfl | rfl)
      · rcases h with h | h | h | h
        · rw [eS] at h; omega
        · exact h
        · omega
        · omega
      · rw [e176] at h1; omega
      · rw [s8] at h1; omega
      · rw [s16] at h1; omega
    have hf : FrameW (StepW env live top) m0 m1 := fun a ha => by
      refine (hret1_14 a ?_).trans (hC.frame a ha)
      rintro (h | rfl | rfl | rfl)
      · exact ha (h.mono (fun b hb => hC.perm.symm.subset (List.mem_append_right _ hb)) (by rw [eS]; omega))
      · exact ha (StepW.stack (by rw [e176]; omega) (by rw [e176]; omega))
      · exact ha (StepW.stack (by rw [s8]; omega) (by rw [s8]; omega))
      · exact ha (StepW.stack (by rw [s16]; omega) (by rw [s16]; omega))
    have hsv : Saved top ret R0 m1 := saved_keep (by omega) hC.saved fun a h1 _ => hret1_14 a (hW a h1)
    have hcode : m1.code = m0.code := hret1_17.trans hC.code
    exact head F hNw hC.perm ⟨hq0.1, by simp only [Hole.stop] at hq0; omega⟩ hq0b hf hsv hret1_15 hcode
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (hk q)

end Rv64mc.ProofF.Layout.Flushes.Bytecode
