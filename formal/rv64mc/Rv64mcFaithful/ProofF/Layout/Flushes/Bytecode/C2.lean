/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.C2

  **The concatenation's buffer and its two `spec_extend`s** (labels 71 to 108): the `Flushes` pointer saved at
  `sp + 24`, `operands`' capacity and pointer read, the buffer of `24 (len + 1)` bytes allocated into the slot
  `sp + 32` (the inlined `allocate_first_fit`, halting on `Err`; its size never zero), `used` updated, the vector's
  header stored (`SE … 0`), then `spec_extend` of the head vector's one `Form` and of `operands` (`ext_call`), to
  `SE … 2` at label 109.

  ## Main definitions

  * `S4`

  ## Main results

  * `sh43`, `c2a`, `c2b`, `c2c`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.Ext
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Layout.Flushes.Bytecode

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr AllocNew allocAt_frame allocAt_setMem KeepA keepA_out keepA_live)
open Rv64mc.GenF.Verifier.Layout.Flushes.Bytecode (Link tmpl)

/-- **The code's `24 n`**, as two shifts. -/
theorem sh43 {n : Nat} (hn : n < 2 ^ 59) :
    (BitVec.ofNat 64 n <<< 4 + BitVec.ofNat 64 n <<< 3).toNat = 24 * n := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftLeft_eq]
  omega

/-- **The concatenation's buffer is part of its cost.** -/
theorem buf_le {R0 : Reg → Word} {operands : List Form} :
    alignSize (24 * (operands.length + 1)) ≤ concatP (ssOf R0 operands) := by
  have h1 : ([headF R0] ++ operands).length = operands.length + 1 := by simp
  unfold concatP bufCost
  simp only [ssOf, List.flatten_cons, List.flatten_nil, List.append_nil, h1, Nat.add_one_ne_zero, ↓reduceIte,
    GenF.Layouts.Form.byteSize]
  omega

/-- **The state after the buffer's allocation returned `Ok`** (label 85): `AffNew` for `24 (len + 1)` bytes in the
slot `sp + 32`, the head vector's blocks and words as in `S3`, the `Flushes` pointer at `sp + 24`, the registers. -/
structure S4 (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (operands : List Form) (q0 q1 q : Nat) (g g' : LHeap) (lv : List Hole) (R : Reg → Word) (M : MachineState) :
    Prop where
  hN : AffNew env g lv (τ + 64) (24 * (operands.length + 1)) 8 q g' (cvOf top).toNat 0xa0002008#64 M
  perm : lv.Perm ([⟨q1, 40⟩, ⟨q0, 24⟩] ++ live)
  new : ∀ b ∈ [(⟨q1, 40⟩ : Hole), ⟨q0, 24⟩], b ∉ live ∧ b.stop ≤ τ + 64
  frame : FrameW (StepW env live top) m0 M
  saved : Saved top ret R0 M
  static : env.Static M
  code : M.code = m0.code
  head : FormAtH M (BitVec.ofNat 64 q0) (headF R0) [⟨q1, 40⟩]
  w0 : M.getMem (BitVec.ofNat 64 q0) = 1#64
  w8 : M.getMem (BitVec.ofNat 64 q0 + 8#64) = BitVec.ofNat 64 q1
  w16 : M.getMem (BitVec.ofNat 64 q0 + 16#64) = 1#64
  t0 : M.getMem (BitVec.ofNat 64 q1) = 0#64
  s24 : M.getMem (top + 18446744073709551432#64) = R0 .x10
  q0b : env.alloc.bottom ≤ q0 ∧ q0 + 24 ≤ env.alloc.top ∧ q0 % 8 = 0
  q1b : env.alloc.bottom ≤ q1 ∧ q1 + 40 ≤ env.alloc.top ∧ q1 % 8 = 0
  r2 : R .x2 = top + 18446744073709551408#64
  r8 : R .x8 = 0xa0002010#64
  r18 : R .x18 = BitVec.ofNat 64 (operands.length + 1)
  r19 : R .x19 = R0 .x11
  r22 : R .x22 = BitVec.ofNat 64 q0
  r24 : R .x24 = 0xa0002008#64
  r25 : R .x25 = m0.getMem (R0 .x13 + 8#64)
  r26 : R .x26 = BitVec.ofNat 64 operands.length
  r27 : R .x27 = m0.getMem (R0 .x13)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needP needS needC needK needD : Nat}
  {top ret : Word} {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes}
  {operands : List Form} {ebs obs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}

set_option rv_sym.heap true in
/-- **The buffer's allocation** (labels 71 to 84): the `Flushes` pointer saved, `operands`' header read, the
inlined `allocate_first_fit` of `24 (len + 1)` bytes (never zero; `Err`: halt, no room), to `S4`. -/
theorem c2a (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    (hstop : Stop env p Q τ f operands R0 m0) {q0 q1 : Nat} {R : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hS : S3 env top ret R0 m0 live τ operands q0 q1 R M g lv)
    (hk : ∀ q g' R' M', S4 env top ret R0 m0 live τ operands q0 q1 q g g' lv R' M' →
      At p i Q ret top rest 170 R' M') :
    At p i Q ret top rest 142 R M := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkS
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
  have hlt := F.len_lt
  have eS : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have e176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have e168 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have e184 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
  have s8 : (top + 18446744073709551440#64 + 8).toNat = top.toNat - 168 := by
    rw [BitVec.toNat_add, e176]; simp; omega
  have s16 : (top + 18446744073709551440#64 + 16).toNat = top.toNat - 160 := by
    rw [BitVec.toNat_add, e176]; simp; omega
  have h24 : (BitVec.ofNat 64 (operands.length + 1) <<< 4 + BitVec.ofNat 64 (operands.length + 1) <<< 3).toNat =
      24 * (operands.length + 1) := sh43 (by omega)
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
  have hwo0 : inWindow (R0 .x13) 8 = true := by simpa using hwo 0 (by omega)
  have hx13 : (R0 .x13).toNat + 24 ≤ 0xc0000000 := by
    rcases hHo.2 with ⟨h1, h3⟩ | ⟨b, hb, -, h1, h3⟩
    · omega
    · have := F.live_bound hb; omega
  have e8 : (R0 .x13 + 8#64).toNat = (R0 .x13).toNat + 8 := toNat_add_ofNat (by omega)
  have hk0 : M.getMem (R0 .x13) = m0.getMem (R0 .x13) :=
    F.keep_hdr hC.frame hHo (fun b hb _ => hb) le_rfl (by omega)
  have hk8 : M.getMem (R0 .x13 + 8#64) = m0.getMem (R0 .x13 + 8#64) :=
    F.keep_hdr hC.frame hHo (fun b hb _ => hb) (by rw [e8]; omega) (by rw [e8]; omega)
  have hR := And.intro hS.r2 (And.intro hS.r8 (And.intro hS.r9 (And.intro hS.r18 (And.intro hS.r20
    (And.intro hS.r22 hS.r24)))))
  have hst := hC.static
  have hWs : WindowsH env top M := hw.after hC.code
  unfold spOf at hR
  unfold Stop PF at hstop
  unfold At
  rv_introT hR
  rv_symTH hp stop [170, 182] with [hL] using [ha, hH]
  · exact hwo0
  · exact hwo 8 (by omega)
  -- a zero size: impossible
  · exfalso
    have := congrArg BitVec.toNat hc
    rw [h24] at this
    simp at this
  · rw [h24]; simp only [BitVec.toNat_ofNat]; omega
  -- `Err`: no room
  · have hn : galloc g (24 * (operands.length + 1)) 8 = none := by
      have := AffErr.of_eq hret1_16 (w := top + 18446744073709551448#64) (by rw [e168, e176]; omega) hc
      rwa [h24] at this
    intro hr
    refine galloc_none_not_room hC.mem.1 hC.hi ⟨1, rfl⟩ hn ?_
    have hpf : 64 + concatP (ssOf R0 operands) ≤
        bytecodeP f.push.length f.pull.length (R0 .x11).toNat (R0 .x12).toNat operands := pf_ge f operands R0
    have := buf_le (R0 := R0) (operands := operands)
    unfold Room at hr ⊢
    omega
  -- `Ok`: the buffer
  · obtain ⟨q, g', hNw⟩ :=
      AffNew.of_ne hret1_16 (w := top + 18446744073709551448#64) (by rw [e168, e176]; omega) hc
    rw [h24] at hNw
    have hlv : ∀ b ∈ lv, ∀ a : Word, b.Mem a.toNat → m1.getMem a = M.getMem a := fun b hb a ha => by
      have hk := hC.mem.1.2.2.1.block b hb
      have e1 := hC.mem.1.1
      have e2 := hC.mem.1.2.1
      simp only [Hole.Mem, Hole.stop] at ha hk
      rw [hret1_14 a ?_, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e184]; omega))]
      rintro (h | rfl | rfl | rfl)
      · rcases h with h | h | h | ⟨-, -, hp⟩
        · omega
        · exact h
        · omega
        · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
      · rw [e176] at ha; omega
      · rw [s8] at ha; omega
      · rw [s16] at ha; omega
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
    have hq0m : (⟨q0, 24⟩ : Hole) ∈ lv := hC.perm.symm.subset (by simp)
    have hq1m : (⟨q1, 40⟩ : Hole) ∈ lv := hC.perm.symm.subset (by simp)
    have hP0 : (BitVec.ofNat 64 q0).toNat = q0 := by rw [BitVec.toNat_ofNat]; have := hS.q0b; omega
    have hP1 : (BitVec.ofNat 64 q1).toNat = q1 := by rw [BitVec.toNat_ofNat]; have := hS.q1b; omega
    have k0 : ∀ j, j < 24 → m1.getMem (BitVec.ofNat 64 q0 + BitVec.ofNat 64 j) =
        M.getMem (BitVec.ofNat 64 q0 + BitVec.ofNat 64 j) := fun j hj => by
      have := hS.q0b
      exact hlv _ hq0m _ (by simp only [Hole.Mem, Hole.stop]; rw [toNat_add_ofNat (by omega), hP0]; omega)
    have hne : ∀ c : Nat, c < 24 → R0 .x13 + BitVec.ofNat 64 c ≠ top + 18446744073709551432#64 := fun c hc' => by
      apply Tactic.ne_of_toNat
      rw [toNat_add_ofNat (by omega), e184]
      rcases hHo.2 with ⟨h1, h3⟩ | ⟨b, hb, -, h1, h3⟩
      · omega
      · have := F.live_bound hb; omega
    refine hk q g' _ m1
      { hN := hNw, perm := hC.perm, new := hC.new,
        frame := fun a ha => by
          refine (hret1_14 a ?_).trans ?_
          · rintro (h | rfl | rfl | rfl)
            · exact ha (h.mono (fun b hb => hC.perm.symm.subset (List.mem_append_right _ hb)) (by rw [eS]; omega))
            · exact ha (StepW.stack (by rw [e176]; omega) (by rw [e176]; omega))
            · exact ha (StepW.stack (by rw [s8]; omega) (by rw [s8]; omega))
            · exact ha (StepW.stack (by rw [s16]; omega) (by rw [s16]; omega))
          · rw [MachineState.getMem_setMem_ne fun h => ha (by
              subst h; exact StepW.stack (by rw [e184]; omega) (by rw [e184]; omega))]
            exact hC.frame a ha,
        saved := saved_keep (by omega) hC.saved fun a h1 _ => by
          rw [hret1_14 a (hW a (by omega)), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e184]; omega))],
        static := hret1_15,
        code := by rw [hret1_17, MachineState.code_setMem, hC.code],
        head := Concat.formEl_keep M m1 _ _ _ hS.head (by rw [hP0]; have := hS.q0b; omega)
          (fun y h1 h3 => hlv _ hq0m y (by simp only [Hole.Mem, Hole.stop]; rw [hP0] at h1 h3; omega))
          fun y ⟨b, hb, hm⟩ => by rw [List.mem_singleton] at hb; subst hb; exact hlv _ hq1m y hm,
        w0 := by rw [hlv _ hq0m _ (by simp only [Hole.Mem, Hole.stop, hP0]; omega), hS.w0],
        w8 := by rw [← hS.w8, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, k0 8 (by omega)],
        w16 := by rw [← hS.w16, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, k0 16 (by omega)],
        t0 := by rw [hlv _ hq1m _ (by simp only [Hole.Mem, Hole.stop, hP1]; omega), hS.t0],
        s24 := by
          rw [hret1_14 _ ?_, MachineState.getMem_setMem_eq]
          rintro (h | h | h | h)
          · rcases h with h | h | h | h
            · rw [eS, e184] at h; omega
            · exact h
            · rw [e184] at h; omega
            · rw [e184] at h; omega
          · exact absurd (congrArg BitVec.toNat h) (by rw [e184, e176]; omega)
          · exact absurd (congrArg BitVec.toNat h) (by rw [e184, s8]; omega)
          · exact absurd (congrArg BitVec.toNat h) (by rw [e184, s16]; omega),
        q0b := hS.q0b, q1b := hS.q1b,
        r2 := Tactic.rf_get_x2 .., r8 := Tactic.rf_get_x8 .., r18 := Tactic.rf_get_x18 ..,
        r19 := (Tactic.rf_get_x19 ..).trans hS.r19, r22 := Tactic.rf_get_x22 .., r24 := Tactic.rf_get_x24 ..,
        r25 := by
          rw [Tactic.rf_get_x25, MachineState.getMem_setMem_ne (hne 8 (by omega)), hk8],
        r26 := (Tactic.rf_get_x26 ..).trans hS.r26,
        r27 := by
          rw [Tactic.rf_get_x27, MachineState.getMem_setMem_ne (by simpa using hne 0 (by omega)), hk0] }

theorem spent0 {R0 : Reg → Word} {operands : List Form} :
    Concat.spentC (ssOf R0 operands) 0 = alignSize (24 * (operands.length + 1)) := by
  have h1 : ([headF R0] ++ operands).length = operands.length + 1 := by simp
  rw [Concat.spentC_zero]
  unfold bufCost
  simp only [ssOf, List.flatten_cons, List.flatten_nil, List.append_nil, h1, Nat.add_one_ne_zero, ↓reduceIte]

set_option rv_sym.heap true in
/-- **`used` updated, the vector's header stored and the first `spec_extend`** (labels 85 to 100), from `S4` to
`SE … 1` at label 101. -/
theorem c2b (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    (hstop : Stop env p Q τ f operands R0 m0) {q0 q1 q : Nat} {g g' : LHeap} {lv : List Hole} {R : Reg → Word}
    {M : MachineState} (hS : S4 env top ret R0 m0 live τ operands q0 q1 q g g' lv R M)
    (hk : ∀ R' M' g'' lv', SE env top ret R0 m0 live τ operands q0 q1 1 M' g'' lv' →
      RE R0 m0 top operands q0 R' → At p i Q ret top rest 202 R' M') :
    At p i Q ret top rest 170 R M := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkS
  have hae := F.hae
  have hw := F.win
  have hal := F.al
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hsl := env.stackLimit.isLt
  have hlt := F.len_lt
  have eA : (0xa0002008#64 : Word).toNat = env.alloc.heap := by rw [i1]; rfl
  have eS : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have e176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have e168 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have e160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  have e184 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
  have hNd := hS.hN.done (top + 18446744073709551456#64) (by rw [e160, e176]; omega)
  have hq := hS.hN.ptr (top + 18446744073709551440#64) rfl
  have hqlo := hNd.lo
  have hqhi := hNd.hi
  have hsz := le_alignSize (24 * (operands.length + 1))
  have hst := hS.static
  have hWs : WindowsH env top M := hw.after hS.code
  have hR := And.intro hS.r2 (And.intro hS.r18 (And.intro hS.r22 hS.r24))
  unfold At
  rv_introT hR
  rv_symTH hp stop [201] with [hL]
  have a24 : alignSize 24 = 24 := by decide
  have hA := hNd.mem
  have hfr := hNd.fresh
  have hsub : ∀ b ∈ [⟨q1, 40⟩, ⟨q0, 24⟩] ++ live, b ∈ lv := fun b hb => hS.perm.symm.subset hb
  have hq0m : (⟨q0, 24⟩ : Hole) ∈ lv := hsub _ (by simp)
  have hq1m : (⟨q1, 40⟩ : Hole) ∈ lv := hsub _ (by simp)
  have hP0 : (BitVec.ofNat 64 q0).toNat = q0 := by rw [BitVec.toNat_ofNat]; have := hS.q0b; omega
  have hP1 : (BitVec.ofNat 64 q1).toNat = q1 := by rw [BitVec.toNat_ofNat]; have := hS.q1b; omega
  have hst' := hA.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
  have htop' := hNd.top
  simp only [Hole.stop] at hst'
  -- the memory's four stores
  have hstk4 : ∀ a : Word, top.toNat - 176 ≤ a.toNat → a.toNat < top.toNat - 152 →
      ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
        ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) := fun a h1 h2 => ⟨by omega, by omega⟩
  have hfS : FrameW (fun a => top.toNat - 176 ≤ a.toNat ∧ a.toNat < top.toNat - 152)
      (M.setMem 0xa0002008#64 (M.getMem 0xa0002008#64 + M.getMem (top + 18446744073709551456#64)))
      ((((M.setMem 0xa0002008#64 (M.getMem 0xa0002008#64 + M.getMem (top + 18446744073709551456#64))).setMem
        (top + 18446744073709551440#64) (BitVec.ofNat 64 (operands.length + 1))).setMem
        (top + 18446744073709551448#64) (M.getMem (top + 18446744073709551440#64))).setMem
        (top + 18446744073709551456#64) 0#64) :=
    (((FrameW.refl _ _).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩
  have hA2 := allocAt_keep hA hfS fun a h => hstk4 a h.1 h.2
  have hkb : ∀ b ∈ lv, ∀ y : Word, b.Mem y.toNat →
      ((((M.setMem 0xa0002008#64 (M.getMem 0xa0002008#64 + M.getMem (top + 18446744073709551456#64))).setMem
        (top + 18446744073709551440#64) (BitVec.ofNat 64 (operands.length + 1))).setMem
        (top + 18446744073709551448#64) (M.getMem (top + 18446744073709551440#64))).setMem
        (top + 18446744073709551456#64) 0#64).getMem y = M.getMem y := fun b hb y hy => by
    have hk := hA.1.2.2.1.block b (List.mem_cons_of_mem _ hb)
    have e1 := hA.1.1
    have e2 := hA.1.2.1
    simp only [Hole.Mem, Hole.stop] at hy hk
    rw [hfS y fun h => by omega, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega))]
  have k0 : ∀ j, j < 24 → ((((M.setMem 0xa0002008#64 (M.getMem 0xa0002008#64 +
        M.getMem (top + 18446744073709551456#64))).setMem
        (top + 18446744073709551440#64) (BitVec.ofNat 64 (operands.length + 1))).setMem
        (top + 18446744073709551448#64) (M.getMem (top + 18446744073709551440#64))).setMem
        (top + 18446744073709551456#64) 0#64).getMem (BitVec.ofNat 64 q0 + BitVec.ofNat 64 j) =
        M.getMem (BitVec.ofNat 64 q0 + BitVec.ofNat 64 j) := fun j hj => by
    have := hS.q0b
    exact hkb _ hq0m _ (by simp only [Hole.Mem, Hole.stop]; rw [toNat_add_ofNat (by omega), hP0]; omega)
  have hhead := Concat.formEl_keep M _ _ _ _ hS.head (by rw [hP0]; have := hS.q0b; omega)
    (fun y h1 h3 => hkb _ hq0m y (by simp only [Hole.Mem, Hole.stop]; rw [hP0] at h1 h3; omega))
    fun y ⟨b, hb, hm⟩ => by rw [List.mem_singleton] at hb; subst hb; exact hkb _ hq1m y hm
  have hbase : ∀ b ∈ live, b ∈ (⟨q, alignSize (24 * (operands.length + 1))⟩ : Hole) :: lv := fun b hb =>
    List.mem_cons_of_mem _ (hsub b (List.mem_append_right _ hb))
  have hql : (⟨q, alignSize (24 * (operands.length + 1))⟩ : Hole) ∉ live := fun h =>
    hfr (hsub _ (List.mem_append_right _ h))
  have hD : 64 + Concat.spentC (ssOf R0 operands) 0 = 64 + alignSize (24 * (operands.length + 1)) := by rw [spent0]
  refine ext_call F hstop (k := 0) (g := g')
    (lv := ⟨q, alignSize (24 * (operands.length + 1))⟩ :: lv) (by decide) (by body_at) ?_
    (callee_site hL.specExtend hL.s5 (Tactic.rf_get_x1 ..))
    (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) (sbs := [⟨q1, 40⟩]) ?_ ?_ ?_ ?_
    fun r' M' g'' lv' hS1 habi => hk r' M' g'' lv' hS1 (RE.of_abi ⟨Tactic.rf_get_x2 .., hS.r8, hS.r19,
      Tactic.rf_get_x22 .., Tactic.rf_get_x24 .., hS.r25, hS.r26, hS.r27⟩ habi)
  · refine { cap := ?_, vec := ⟨[⟨q, alignSize (24 * (operands.length + 1))⟩], ?_, ?_⟩, head := hhead,
             w0 := by rw [hkb _ hq0m _ (by simp only [Hole.Mem, Hole.stop, hP0]; have := hS.q0b; omega), hS.w0],
             w8 := by rw [← hS.w8, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, k0 8 (by omega)],
             w16 := by rw [← hS.w16, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, k0 16 (by omega)],
             t0 := by rw [hkb _ hq1m _ (by simp only [Hole.Mem, Hole.stop, hP1]; have := hS.q1b; omega), hS.t0],
             s24 := by
               rw [hfS _ (by show ¬ (_ ∧ _); rw [e184]; omega),
                 MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA, e184]; omega)),
                 hS.s24],
             q0b := hS.q0b, q1b := hS.q1b }
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e160, e176]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e168, e176]; omega)), MachineState.getMem_setMem_eq]
    · refine ⟨operands.length + 1, M.getMem (top + 18446744073709551440#64),
        [⟨q, alignSize (24 * (operands.length + 1))⟩], [], ?_, ?_, ?_, by simp, by omega,
        by rw [hq]; simp only [GenF.Layouts.Form.byteSize]; omega,
        .inr ⟨by simp only [GenF.Layouts.Form.byteSize]; omega, ⟨q, alignSize (24 * (operands.length + 1))⟩, rfl,
          hq.symm, rfl⟩, rfl, fun k h => absurd h (by simp), by simp⟩
      · rw [show cvOf top + BitVec.ofNat 64 GenF.Layouts.Vec.cap = top + 18446744073709551440#64 by simp,
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e160, e176]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e168, e176]; omega)),
          MachineState.getMem_setMem_eq]
      · rw [show cvOf top + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = top + 18446744073709551448#64 by
            rw [cvOf, BitVec.add_assoc]; rfl,
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e160, e168]; omega)), MachineState.getMem_setMem_eq]
      · rw [show cvOf top + BitVec.ofNat 64 GenF.Layouts.Vec.len = top + 18446744073709551456#64 by
            rw [cvOf, BitVec.add_assoc]; rfl, MachineState.getMem_setMem_eq]
        rfl
    · rw [hD]
      refine { mem := hA2, perm := ?_, new := ?_, hi := by omega, frame := fun a ha => ?_,
               saved := saved_keep (by omega) hS.saved fun a h1 h2 => ?_,
               static := EnvH.static_setMem_stack (EnvH.static_setMem_stack (EnvH.static_setMem_stack
                 (EnvH.static_setMem hS.static (by have := env.alloc_ok.2.2.2.2; rw [eA]; omega)) (by rw [e176]; omega))
                 (by rw [e168]; omega)) (by rw [e160]; omega),
               code := by simp only [MachineState.code_setMem, hS.code] }
      · exact List.Perm.cons _ hS.perm
      · intro b hb
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact ⟨hql, by simp only [Hole.stop]; omega⟩
        · have := hS.new _ (List.mem_cons_self ..); exact ⟨this.1, by omega⟩
        · have := hS.new _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)); exact ⟨this.1, by omega⟩
      · rw [hfS a fun h => ha (StepW.stack (by omega) (by omega)),
          MachineState.getMem_setMem_ne fun h => ha (by subst h; exact StepW.static (by rw [eA]) (by rw [eA]; omega))]
        exact hS.frame a ha
      · rw [hfS a (by omega), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega))]
  · show FormSliceAtH _ _ [headF R0] _
    have h := FormSliceAtH.cons hhead (FormSliceAtH.nil (p := BitVec.ofNat 64 q0 + 24#64)) (by
      rw [hP0]; have := hS.q0b; simp only [List.length_nil]; omega)
    rw [List.append_nil] at h
    exact h
  · intro b hb; rw [List.mem_singleton] at hb; exact .inr hb
  · show _ = _ + 24 * 1
    rw [Tactic.rf_get_x12, Tactic.rf_get_x11, toNat_add_ofNat (by rw [hP0]; have := hS.q0b; omega)]
  · refine .inr ⟨by rw [Tactic.rf_get_x11, hP0]; exact hS.q0b.2.2, ⟨q0, 24⟩, .inr rfl, by rw [Tactic.rf_get_x11, hP0],
      by rw [Tactic.rf_get_x11, hP0]; simp [Hole.stop]⟩


/-- **`operands`' `Form`s as a slice** from its pointer, kept by a run that protects the entry's blocks; their
blocks the entry's, in a block of the entry's where non-empty. -/
theorem Fx.ops_slice (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {base : List Hole} {M : MachineState} (hf : FrameW (StepW env base top) m0 M) (hbase : ∀ b ∈ live, b ∈ base) :
    ∃ sbs, FormSliceAtH M (m0.getMem (R0 .x13 + 8#64)) operands sbs ∧ (∀ b ∈ sbs, b ∈ live) ∧
      (operands = [] ∨ ((m0.getMem (R0 .x13 + 8#64)).toNat % 8 = 0 ∧ ∃ b, (b ∈ live ∨ b = (⟨0, 0⟩ : Hole)) ∧
        b.addr ≤ (m0.getMem (R0 .x13 + 8#64)).toNat ∧
        (m0.getMem (R0 .x13 + 8#64)).toNat + 24 * operands.length ≤ b.stop)) := by
  obtain ⟨hown, -, -, -, hFo⟩ := F.pre
  obtain ⟨g0, hA0, hol, -⟩ := F.hheap
  obtain ⟨cap, ptr, buf, eb, -, hp, -, hle, hlt, hov, hbuf, hlen, he, hobs⟩ := hFo
  have hp' : m0.getMem (R0 .x13 + 8#64) = ptr := hp
  rw [hp']
  have hobl : ∀ b ∈ obs, b ∈ live := fun b hb => hol b (by rw [hown]; exact List.mem_append_right _ hb)
  have hov' : ptr.toNat + 24 * operands.length < 2 ^ 64 := by
    have := Nat.mul_le_mul_left 24 hle; simp only [GenF.Layouts.Form.byteSize] at hov; omega
  have hreg : operands = [] ∨ (ptr.toNat % 8 = 0 ∧ ∃ b ∈ buf, b ∈ live ∧ b.addr ≤ ptr.toNat ∧
      ptr.toNat + 24 * operands.length ≤ b.stop) := by
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, h1, h2⟩
    · left; simp only [GenF.Layouts.Form.byteSize] at h0
      exact List.eq_nil_of_length_eq_zero (by have := Nat.mul_le_mul_left 24 hle; omega)
    · right
      have hbl : b ∈ live := hobl b (by rw [hobs]; simp)
      have hbd := alloc_block_bd F.hae hA0 hbl
      have hz := le_alignSize (24 * cap)
      have hm := Nat.mul_le_mul_left 24 hle
      simp only [GenF.Layouts.Form.byteSize, Hole.stop] at h2 ⊢
      exact ⟨by omega, b, List.mem_singleton_self _, hbl, by omega, by omega⟩
  have hsl : FormSliceAtH m0 ptr operands eb.flatten := ⟨eb, by simpa using hov', hlen, he, rfl⟩
  obtain ⟨ebs', hov2, harr, hfl⟩ := formSliceAtH_arr hsl
  refine ⟨eb.flatten, ?_, fun b hb => hobl b (by rw [hobs]; exact List.mem_append_right _ hb), ?_⟩
  · rw [hfl]
    refine FormSliceAtH.of_arr hov2 (harr.keepF hov2 fun y hy => hf y ?_)
    rcases hy with ⟨h1, h2⟩ | ⟨b, hb, hm⟩
    · rcases hreg with h0 | ⟨-, b, hb, hbl, h3, h4⟩
      · subst h0; simp at h2; omega
      · exact F.not_stepW_live hbl (hbase b hbl) (by simp only [Hole.Mem, Hole.stop] at h4 ⊢; omega)
    · have hbl : b ∈ live := hobl b (by rw [hobs]; exact List.mem_append_right _ (hfl ▸ hb))
      exact F.not_stepW_live hbl (hbase b hbl) hm
  · rcases hreg with h0 | ⟨h8, b, -, hbl, h3, h4⟩
    · exact .inl h0
    · exact .inr ⟨h8, b, .inl hbl, h3, h4⟩

set_option rv_sym.heap true in
/-- **The second `spec_extend`** (labels 101 to 108): `operands`' slice, from `SE … 1` to `SE … 2` at label 109. -/
theorem c2c (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    (hstop : Stop env p Q τ f operands R0 m0) {q0 q1 : Nat} {g : LHeap} {lv : List Hole} {R : Reg → Word}
    {M : MachineState} (hS : SE env top ret R0 m0 live τ operands q0 q1 1 M g lv)
    (hR0 : RE R0 m0 top operands q0 R)
    (hk : ∀ R' M' g'' lv', SE env top ret R0 m0 live τ operands q0 q1 2 M' g'' lv' →
      RE R0 m0 top operands q0 R' → At p i Q ret top rest 218 R' M') :
    At p i Q ret top rest 202 R M := by
  have hp := F.hp
  have hL := F.hL
  have hlt := F.len_lt
  obtain ⟨B, -, hC⟩ := hS.vec
  obtain ⟨sbs, hsl, hsb, hsrc⟩ := F.ops_slice hC.frame fun b hb => hb
  have hR := And.intro hR0.r2 (And.intro hR0.r25 hR0.r26)
  unfold spOf at hR
  unfold At
  rv_introT hR
  rv_symTH hp stop [217] with [hL]
  refine ext_call F hstop (k := 1) (g := g) (lv := lv) (by decide) (by body_at) hS
    (callee_site hL.specExtend hL.s6 (Tactic.rf_get_x1 ..)) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..)
    (sbs := sbs) ?_ (fun b hb => .inl (hsb b hb)) ?_ ?_
    fun r' M' g'' lv' hS2 habi => hk r' M' g'' lv' hS2 (RE.of_abi ⟨Tactic.rf_get_x2 .., hR0.r8, hR0.r19,
      hR0.r22, hR0.r24, Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., hR0.r27⟩ habi)
  · exact hsl
  · show _ = _ + 24 * operands.length
    have hb := hsl.choose_spec.1
    simp only [GenF.Layouts.Form.byteSize] at hb
    rw [Tactic.rf_get_x12, Tactic.rf_get_x11, BitVec.toNat_add, sh43 (by omega)]
    omega
  · rcases hsrc with h0 | ⟨h8, b, hb, h3, h4⟩
    · exact .inl h0
    · rcases hb with hb | rfl
      · exact .inr ⟨by rw [Tactic.rf_get_x11]; exact h8, b, .inl hb, by rw [Tactic.rf_get_x11]; exact h3,
          by rw [Tactic.rf_get_x11]; exact h4⟩
      · simp only [Hole.stop] at h4
        exact .inl (show operands = [] from List.eq_nil_of_length_eq_zero (by omega))


end Rv64mc.ProofF.Layout.Flushes.Bytecode

/--
info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.c2a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.Bytecode.c2a

/--
info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.c2b' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.Bytecode.c2b

/--
info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.c2c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.Bytecode.c2c
