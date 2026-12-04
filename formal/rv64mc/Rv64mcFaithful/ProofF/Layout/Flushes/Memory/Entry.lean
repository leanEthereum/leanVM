import Rv64mcFaithful.ProofF.Layout.Flushes.Memory.Defs
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.Flushes.Memory

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr AllocNew allocAt_frame keepA_out)
open Rv64mc.GenF.Verifier.Layout.Flushes.Memory (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC needK needD : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes} {address : Form}
  {values : List Form} {ebs abs vbs : List Hole}

set_option hygiene false in
/-- Two words of `toCol`'s stores apart, by their numbers. -/
local macro "nevM" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat; simp only [eQ8, eQ16, eQ24, eQ32, hq, eS, e136, e128, e120, e112, e104]; omega))

set_option hygiene false in
/-- A word of `toCol`'s final memory, read through its stores. -/
local macro "rd" : tactic => `(tactic| (
  rw [hM]; simp (disch := nevM) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]))

set_option rv_sym.heap true in
theorem toCol (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    {Q : State rvIsa → Prop} {rest : List Frame} {R : Reg → Word} {m1 : MachineState} {g g' : LHeap} {q : Nat}
    (hN : AffNew env g live τ 40 8 q g' (spOf top).toNat (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) m1)
    (hf : FrameW (StepW env live top) m0 m1) (hsv : Saved top ret R0 m1) (hst : env.Static m1)
    (hcode : m1.code = m0.code)
    (h2 : R .x2 = top + 18446744073709551472#64) (h8 : R .x8 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64)
    (h18 : R .x18 = R0 .x13) (h19 : R .x19 = R0 .x12) (h20 : R .x20 = R0 .x10) (h21 : R .x21 = R0 .x11)
    (h22 : R .x22 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (h23 : R .x23 = 8#64)
    (h24 : R .x24 = R0 .x24) (h25 : R .x25 = R0 .x25) (h26 : R .x26 = R0 .x26) (h27 : R .x27 = R0 .x27)
    (hk : ∀ R' M' g'', S1 env top ret R0 m0 live τ address abs q L.s1.hi R' M' g'' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 103, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 52, ret, top⟩ :: rest, R, m1⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkC
  have hae := F.hae
  have hw := F.win
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  have hA8 := F.hA
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have eS : (top + 18446744073709551472#64).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have hq : (m1.getMem (top + 18446744073709551472#64)).toNat = q := hN.ptr _ rfl
  have hNd := hN.done (top + 18446744073709551488#64) (by rw [e128, eS]; omega)
  have a40 : alignSize 40 = 40 := by decide
  have hqlo := hNd.lo
  have hqhi := hNd.hi
  have hq8 := hNd.al8
  rw [a40] at hqhi
  obtain ⟨hown, hnd, hFA, hHa, hFa, hvl, hHv, hFv, hvb⟩ := F.pre
  rw [F.hsp] at hHa hHv
  simp only [GenF.Layouts.Form.byteSize] at hHa hHv
  have hwin : ∀ j, j ≤ 16 → inWindow (R0 .x11 + BitVec.ofNat 64 j) 8 = true := fun j hj => by
    have := hw.top_le
    have := hw.heapEnd_le
    rcases hHa.2 with ⟨h1, h3⟩ | ⟨b, hb, -, h1, h3⟩
    · have e : (R0 .x11 + BitVec.ofNat 64 j).toNat = (R0 .x11).toNat + j := toNat_add_ofNat (by omega)
      exact hw.stackObj (by rw [e]; have := hw.stackLimit_ge; omega) (by rw [e]; omega)
    · have := F.live_bound hb
      have e : (R0 .x11 + BitVec.ofNat 64 j).toNat = (R0 .x11).toNat + j := toNat_add_ofNat (by omega)
      exact hw.heap (by rw [e]; omega) (by rw [e]; omega)
  have hR := And.intro h2 (And.intro h8 (And.intro h18 (And.intro h19 (And.intro h20 (And.intro h21
    (And.intro h22 h23))))))
  rv_introT hR
  rv_symTH hp stop [103] with [hL]
  · simpa using hwin 0 (by omega)
  · exact hwin 8 (by omega)
  · exact hwin 16 (by omega)
  have hwf := hw.winFacts
  unfold WinFacts at hwf
  generalize hQ : m1.getMem (top + 18446744073709551472#64) = Qw at hq ⊢
  have hql : q < 2 ^ 64 := by omega
  have eQ0 : Qw = BitVec.ofNat 64 q := BitVec.eq_of_toNat_eq (by rw [hq, BitVec.toNat_ofNat]; omega)
  have eQ8 : (Qw + 8#64).toNat = q + 8 := by rw [toNat_add_ofNat (by omega), hq]
  have eQ16 : (Qw + 16#64).toNat = q + 16 := by rw [toNat_add_ofNat (by omega), hq]
  have eQ24 : (Qw + 24#64).toNat = q + 24 := by rw [toNat_add_ofNat (by omega), hq]
  have eQ32 : (Qw + 32#64).toNat = q + 32 := by rw [toNat_add_ofNat (by omega), hq]
  have e136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
  have e120 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := toNat_neg rfl (by omega)
  have e112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  have e104 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := toNat_neg rfl (by omega)
  have eSv : ∀ k, 8 ≤ k → k ≤ 72 → ∀ c : Word, c.toNat + k = 2 ^ 64 → (top + c).toNat = top.toNat - k :=
    fun k h1 h2 c hc => toNat_neg hc (by omega)
  have hNd' := hNd
  generalize hMa : m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
    (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (top + 18446744073709551488#64)) = Ma at hNd' ⊢
  have kA : ∀ y : Word, y.toNat ≠ env.alloc.heap → Ma.getMem y = m1.getMem y := fun y hy => by
    rw [← hMa, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega))]
  set M := ((((((((((Ma.setMem Qw 0#64).setMem (Qw + 8#64) 8#64).setMem (Qw + 16#64) 0#64).setMem (Qw + 24#64)
    2#64).setMem (Qw + 32#64) 0#64).setMem (top + 18446744073709551504#64) (Ma.getMem (R0 .x11 + 8#64))).setMem
    (top + 18446744073709551512#64) (Ma.getMem (R0 .x11 + 16#64))).setMem (top + 18446744073709551472#64)
    1#64).setMem (top + 18446744073709551480#64) Qw).setMem (top + 18446744073709551488#64) 1#64).setMem
    (top + 18446744073709551496#64) (Ma.getMem (R0 .x11)) with hM
  -- the words the stores miss
  have kM : ∀ y : Word, (y.toNat < q ∨ q + 40 ≤ y.toNat) →
      (y.toNat < top.toNat - 144 ∨ top.toNat - 96 ≤ y.toNat) → M.getMem y = Ma.getMem y := fun y h1 h2 => by
    rw [hM]
    simp (disch := nevM) only [MachineState.getMem_setMem_ne]
  have hFr : FrameW (fun a => (⟨q, 40⟩ : Hole).Mem a.toNat ∨ (top.toNat - 144 ≤ a.toNat ∧ a.toNat < top.toNat))
      Ma M := fun a ha => by
    refine kM a ?_ ?_
    · by_contra hc; exact ha (.inl (by simp only [Hole.Mem, Hole.stop]; omega))
    · by_contra hc; exact ha (.inr ⟨by omega, by omega⟩)
  have hss := env.stat_le_stack
  have hsk : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hA' : AllocAt env.alloc M g' (⟨q, 40⟩ :: live) := by
    refine allocAt_frame (a40 ▸ hNd'.mem) hFr fun a ha => ?_
    rcases ha with ha | ⟨h1, h3⟩
    · exact hNd'.keepA (a40 ▸ ha)
    · exact keepA_out hNd'.mem.1 ⟨by omega, by omega⟩
  have hframe : FrameW (StepW env live top) m0 M := fun a ha => by
    rw [hFr a fun h => ha ?_, kA a fun h => ha (StepW.static (by omega) (by omega)), hf a ha]
    rcases h with h | ⟨h1, h3⟩
    · exact hNd.stepW (a40 ▸ h)
    · exact StepW.stack (by omega) h3
  have hown' : ∀ b ∈ abs, b ∈ live := fun b hb =>
    (F.hheap.choose_spec.2.1) b (hown ▸ List.mem_append_right _ hb)
  have sv : ∀ c : Word, 18446744073709551544 ≤ c.toNat → c.toNat ≤ 18446744073709551608 →
      M.getMem (top + c) = m1.getMem (top + c) := fun c h1 h2 => by
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := toNat_neg (by omega) (by omega)
    rw [kM _ (.inr (by rw [e]; omega)) (.inr (by rw [e]; omega)), kA _ (by rw [e]; omega)]
  have rM : ∀ a v, M.getMem a = v → M.getMem a = v := fun _ _ h => h
  have hx11 : ∀ o, o = 0 ∨ o = 8 ∨ o = 16 →
      Ma.getMem (R0 .x11 + BitVec.ofNat 64 o) = m0.getMem (R0 .x11 + BitVec.ofNat 64 o) := fun o ho => by
    have : o ≤ 16 := by omega
    have := hw.top_le
    have := hw.heapEnd_le
    have e : (R0 .x11 + BitVec.ofNat 64 o).toNat = (R0 .x11).toNat + o :=
      toNat_add_ofNat (by
        rcases hHa.2 with ⟨h1, h3⟩ | ⟨b, hb, -, h1, h3⟩
        · omega
        · have := F.live_bound hb; omega)
    rw [kA _ ?_, F.keep_hdr hf hHa (by rw [e]; omega) (by rw [e]; omega)]
    rw [e]; rcases hHa.2 with ⟨h1, h3⟩ | ⟨b, hb, -, h1, h3⟩
    · omega
    · have := F.live_bound hb; omega
  have e10 : spOf top + 48#64 = top + 18446744073709551520#64 := by rw [spOf, BitVec.add_assoc]; rfl
  refine hk _ _ g' { r1 := rfl, r2 := rfl, r8 := by show _ + _ = _; rw [hA8]; rfl, r9 := eQ0
                     r10 := by rw [e10]; rfl
                     r11 := rfl, r12 := rfl, r18 := rfl, r19 := rfl, r20 := rfl, r22 := hA8
                     r24 := h24, r25 := h25, r26 := h26, r27 := h27
                     mem := hA', hi := a40 ▸ hNd'.top, fresh := a40 ▸ hNd'.fresh, qlo := hqlo, qhi := hqhi
                     q8 := hq8, frame := hframe, saved := ?_, static := ?_, code := ?_, cst := ?_, cap0 := ?_
                     addr := ?_ }
  · obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hsv
    exact ⟨by rw [sv _ (by decide) (by decide), s1], by rw [sv _ (by decide) (by decide), s2],
      by rw [sv _ (by decide) (by decide), s3], by rw [sv _ (by decide) (by decide), s4],
      by rw [sv _ (by decide) (by decide), s5], by rw [sv _ (by decide) (by decide), s6],
      by rw [sv _ (by decide) (by decide), s7], by rw [sv _ (by decide) (by decide), s8],
      by rw [sv _ (by decide) (by decide), s9]⟩
  · refine env.static_frameW (hMa ▸ env.static_setMem hst (by rw [eA]; have := env.heap_le_static; omega)) hFr
      fun a ha => ?_
    have := env.heap_le_static
    have := env.layout
    rcases ha with ha | ⟨h1, -⟩
    · simp only [Hole.Mem, Hole.stop] at ha; omega
    · omega
  · rw [hM, ← hMa]; exact hcode
  · have a8 : top + 18446744073709551472#64 + 8#64 = top + 18446744073709551480#64 := by
      rw [BitVec.add_assoc]; rfl
    have a16 : top + 18446744073709551472#64 + 16#64 = top + 18446744073709551488#64 := by
      rw [BitVec.add_assoc]; rfl
    have h := cstForm (M := M) (a := top + 18446744073709551472#64) (q := Qw) (c := gen)
      (cstTerm (w := 8#64) (by rd) (by rd) (by rd) (by rw [Model.limbs_gen, show Model.eGen.1 = 2#64 from rfl]; rd)
        (by rw [Model.limbs_gen, show Model.eGen.2 = 0#64 from rfl]; rd))
      (by rw [hq]; omega) (by rd) (by rw [a8]; rd) (by rw [a16]; rd)
    rwa [hq] at h
  · rw [← eQ0]; rd
  · have e24 : spOf top + 24#64 = top + 18446744073709551496#64 := by rw [spOf, BitVec.add_assoc]; rfl
    have e32 : top + 18446744073709551496#64 + 8#64 = top + 18446744073709551504#64 := by
      rw [BitVec.add_assoc]; rfl
    have e40 : top + 18446744073709551496#64 + 16#64 = top + 18446744073709551512#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [e24]
    refine formAtH_move hFa ?_ ?_ ?_ fun y ⟨b, hb, hm⟩ => hframe y (F.not_stepW_live (hown' b hb) hm)
    · have := hx11 0 (.inl rfl)
      rw [show R0 .x11 + BitVec.ofNat 64 0 = R0 .x11 from BitVec.add_zero _] at this
      rw [← this]; rd
    · rw [← hx11 8 (.inr (.inl rfl)), e32]; rd
    · rw [← hx11 16 (.inr (.inr rfl)), e40]; rd

/-- **The memory after the prologue**: `ra`, `s0`, `s1`, `s2` to `s7` stored below `top`. -/
abbrev memP (m : MachineState) (top ret : Word) (R0 : Reg → Word) : MachineState :=
  ((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (R0 .x8)).setMem
    (top + 18446744073709551592#64) (R0 .x9)).setMem (top + 18446744073709551584#64) (R0 .x18)).setMem
    (top + 18446744073709551576#64) (R0 .x19)).setMem (top + 18446744073709551568#64) (R0 .x20)).setMem
    (top + 18446744073709551560#64) (R0 .x21)).setMem (top + 18446744073709551552#64) (R0 .x22)).setMem
    (top + 18446744073709551544#64) (R0 .x23)

/-- **`Saved` kept** by a memory that agrees on the frame's top 72 bytes. -/
theorem saved_keep {M M' : MachineState} (hst : 72 ≤ top.toNat) (hsv : Saved top ret R0 M)
    (hk : ∀ a : Word, top.toNat - 72 ≤ a.toNat → a.toNat < top.toNat → M'.getMem a = M.getMem a) :
    Saved top ret R0 M' := by
  have k : ∀ c : Word, 18446744073709551544 ≤ c.toNat → c.toNat ≤ 18446744073709551608 →
      M'.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := toNat_neg (by omega) (by omega)
    exact hk _ (by rw [e]; omega) (by rw [e]; omega)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hsv
  exact ⟨by rw [k _ (by decide) (by decide), s1], by rw [k _ (by decide) (by decide), s2],
    by rw [k _ (by decide) (by decide), s3], by rw [k _ (by decide) (by decide), s4],
    by rw [k _ (by decide) (by decide), s5], by rw [k _ (by decide) (by decide), s6],
    by rw [k _ (by decide) (by decide), s7], by rw [k _ (by decide) (by decide), s8],
    by rw [k _ (by decide) (by decide), s9]⟩

set_option hygiene false in
/-- Two of the frame's top words apart (with `hs` in scope). -/
local macro "nevP" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat; rw [hs _ (by decide) (by decide), hs _ (by decide) (by decide)]
  simp only [BitVec.toNat_ofNat]; omega))

/-- **The prologue's memory**: written only in the frame, the saved registers in place. -/
theorem memP_ok (hstk : env.stackLimit.toNat + 144 ≤ top.toNat) :
    FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m0 (memP m0 top ret R0) ∧
      Saved top ret R0 (memP m0 top ret R0) := by
  have hs : ∀ c : Word, 18446744073709551544 ≤ c.toNat → c.toNat ≤ 18446744073709551608 →
      (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := fun c h1 h2 => toNat_neg (by omega) (by omega)
  have w : ∀ c : Word, 18446744073709551544 ≤ c.toNat → c.toNat ≤ 18446744073709551608 →
      env.stackLimit.toNat ≤ (top + c).toNat ∧ (top + c).toNat < top.toNat := fun c h1 h2 => by
    rw [hs c h1 h2]; omega
  refine ⟨((((((((((FrameW.refl _ _).setMem (w _ (by decide) (by decide))).setMem (w _ (by decide) (by decide))).setMem
    (w _ (by decide) (by decide))).setMem (w _ (by decide) (by decide))).setMem (w _ (by decide) (by decide))).setMem
    (w _ (by decide) (by decide))).setMem (w _ (by decide) (by decide))).setMem (w _ (by decide) (by decide))).setMem
    (w _ (by decide) (by decide))), ?_⟩
  unfold Saved memP
  simp (disch := nevP) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, and_self]

set_option rv_sym.heap true in
theorem entry (F : Fx env p i L needC needK needD top m0 R0 live own τ f address values ebs abs vbs)
    {Q : State rvIsa → Prop} {rest : List Frame}
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (memoryP f.push.length f.pull.length address (R0 .x12).toNat values)
      R0 m0 r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (he : R0 .x1 = ret) (hst : env.Static m0)
    (hk : ∀ q R' M' g'', S1 env top ret R0 m0 live τ address abs q L.s1.hi R' M' g'' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 103, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, R0, m0⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkC
  have hae := F.hae
  have hw := F.win
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  obtain ⟨g, hA, -, hτ⟩ := F.hheap
  have hA8 := F.hA
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have ha := F.haff.site hae (g := g) (lv := live) hτ eA
  have hA' := AllocAtS.intro hA
  have hH := F.hhalt
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  obtain ⟨hfP, hsvP⟩ := memP_ok (env := env) (top := top) (m0 := m0) (ret := ret) (R0 := R0) (by omega)
  have hsl := env.stackLimit.isLt
  have eS : (top + 18446744073709551472#64).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  have e136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
  have s8 : (top + 18446744073709551472#64 + 8).toNat = top.toNat - 136 := by
    rw [BitVec.toNat_add, eS]; simp; omega
  have s16 : (top + 18446744073709551472#64 + 16).toNat = top.toNat - 128 := by
    rw [BitVec.toNat_add, eS]; simp; omega
  have hR := And.intro he F.hsp
  rv_introT hR
  rv_symTH hp stop [52] with [hL] using [ha, hH]
  -- `Err`: no room
  · have hn : galloc g 40 8 = none := AffErr.of_eq hret1_16 (w := top + 18446744073709551480#64)
      (by rw [e136, eS]; omega) hc
    intro hr
    refine galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hn ?_
    unfold Room memoryP at hr
    unfold Room
    simp only [GenF.Layouts.VecUsizeE.byteSize] at hr
    omega
  -- `Ok`: the constant's buffer
  · obtain ⟨q, g', hNw⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551480#64) (by rw [e136, eS]; omega) hc
    have hW : ∀ a : Word, top.toNat - 72 ≤ a.toNat → ¬(StepW env live (top + 18446744073709551472#64) a ∨
        a = top + 18446744073709551472#64 ∨ a = top + 18446744073709551472#64 + 8 ∨
        a = top + 18446744073709551472#64 + 16) := fun a h1 => by
      rintro (h | rfl | rfl | rfl)
      · rcases h with h | h | h | h
        · rw [eS] at h; omega
        · exact h
        · omega
        · omega
      · omega
      · rw [s8] at h1; omega
      · rw [s16] at h1; omega
    have hf : FrameW (StepW env live top) m0 m1 := fun a ha => by
      refine (hret1_14 a ?_).trans (hfP a fun h => ha (StepW.stack h.1 h.2))
      rintro (h | rfl | rfl | rfl)
      · exact ha (h.mono (fun b hb => hb) (by rw [eS]; omega))
      · exact ha (StepW.stack (by omega) (by omega))
      · exact ha (StepW.stack (by rw [s8]; omega) (by rw [s8]; omega))
      · exact ha (StepW.stack (by rw [s16]; omega) (by rw [s16]; omega))
    have hsv : Saved top ret R0 m1 := saved_keep (by omega) hsvP fun a h1 _ => hret1_14 a (hW a h1)
    have hcode : m1.code = m0.code := hret1_17.trans (by simp only [MachineState.code_setMem])
    have hN' : AffNew env g live τ 40 8 q g' (spOf top).toNat (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) m1 := hNw
    exact toCol F hN' hf hsv hret1_15 hcode (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (hk q)
