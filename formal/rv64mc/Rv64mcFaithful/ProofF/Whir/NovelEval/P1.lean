/-
  Rv64mcFaithful.ProofF.Whir.NovelEval.P1

  **P1** (labels 0 to 86, 518, 519): the frame and the thirteen saves, `vec![K(1)]` by
  `allocate_first_fit(ALLOC + 8, 8, 8)` (its failure to `halt`, the stop's `¬ Room` by `stop_one`), `used += size`,
  the basis' header at `0x128`, the slots `Sl0`; with `what` empty to the basis done, else the masks `Mks` and pass 0.
  Five executor runs: `s0` (label 0), `s1` (labels 1 to 20), `s2` (21 to 28, 518, 519), `s3` (29 to 41), `s4` (42 to
  86).

  ## Main results

  * `sv`, `m42`: the memory after the saves and at label 42
  * `c42_of`: the frame, the basis and the allocator at label 42
  * `p1_proof`
-/

import Rv64mcFaithful.ProofF.Whir.NovelEval.Store
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Whir.NovelEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts keepA_out)
open Rv64mc.ProofF.Shared (getMem_data)

namespace P1

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.NovelEval.Link} {n need : Nat}

/-- **The thirteen saves** (labels 1 to 13). -/
def sv (X : Ctx) : MachineState :=
  ((((((((((((X.m.setMem (X.sp + 440#64) (X.regs Reg.x1)).setMem (X.sp + 432#64) (X.regs Reg.x8)).setMem
    (X.sp + 424#64) (X.regs Reg.x9)).setMem (X.sp + 416#64) (X.regs Reg.x18)).setMem
    (X.sp + 408#64) (X.regs Reg.x19)).setMem (X.sp + 400#64) (X.regs Reg.x20)).setMem
    (X.sp + 392#64) (X.regs Reg.x21)).setMem (X.sp + 384#64) (X.regs Reg.x22)).setMem
    (X.sp + 376#64) (X.regs Reg.x23)).setMem (X.sp + 368#64) (X.regs Reg.x24)).setMem
    (X.sp + 360#64) (X.regs Reg.x25)).setMem (X.sp + 352#64) (X.regs Reg.x26)).setMem
    (X.sp + 344#64) (X.regs Reg.x27)

/-- The registers at label 21. -/
def R21 (X : Ctx) (r : Reg → Word) : Prop :=
  r .x2 = X.sp ∧ r .x8 = X.regs .x10 ∧ r .x9 = BitVec.ofNat 64 X.env.alloc.heap ∧
    r .x18 = BitVec.ofNat 64 X.env.alloc.heap + 8#64 ∧ r .x20 = X.regs .x11 ∧ r .x21 = X.regs .x12 ∧
    r .x22 = X.regs .x13

/-- The entry's stack pointer: room for the frame above the stack limit, below the windows' top. -/
theorem lohi {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} (hH : Hyp env p i L n need X Q ret top) :
    X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat ∧ (X.regs .x2).toNat ≤ 0xc0000000 := by
  obtain ⟨hXe, F, hE, -⟩ := hH
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hwf := F.win.winFacts
  unfold WinFacts at hwf
  have := F.room
  subst hXe
  rw [hx2]
  omega

theorem heap_eq {p : Lprog (Op Reg) Reg} {X : Ctx} {L : GenF.Verifier.Whir.NovelEval.Link} (hL : L.WF p)
    (hDA : L.d_ALLOCATOR.addr = 0xa0002008#64) (hae : X.env.alloc = AllocEnv.image) :
    L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = BitVec.ofNat 64 X.env.alloc.heap := by
  rw [(hL.d_ALLOCATOR).trans hDA, hae]; rfl

set_option rv_sym.heap true in
/-- **The frame's allocation** (label 0). -/
theorem s0 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k2 : AtV p i Q ret top rest 2 (updReg X.regs .x2 X.sp) X.m) : AtV p i Q ret top rest 0 X.regs X.m := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hx2 : X.regs .x2 = top := hE.1.1.2
  unfold AtV
  rv_symTH hp stop [2] with [hL]
  exact k2

set_option rv_sym.heap true in
/-- **The saves and the arguments** (labels 1 to 20). -/
theorem s1 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k42 : ∀ r, R21 X r → AtV p i Q ret top rest 42 r (sv X)) :
    AtV p i Q ret top rest 2 (updReg X.regs .x2 X.sp) X.m := by
  obtain ⟨hlo, hhi⟩ := lohi hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal := F.al
  rw [← hx2] at hal
  have htop : 0x1c0 ≤ (X.regs .x2).toNat := by omega
  have hwin2 : WindowsH X.env (X.regs .x2) X.m := by rw [hx2]; exact hW
  have hcode : X.m.code = X.m.code := rfl
  have hDA := heap_eq (X := X) hL F.hDA F.hae
  unfold AtV
  rv_symTH hp stop [42] with [hL]
  iterate 39 fr_side htop hwin2 hcode
  exact k42 _ ⟨by simp [Lprog.updReg_apply], by simp [Lprog.updReg_apply], by simp [Lprog.updReg_apply, hDA],
    by simp [Lprog.updReg_apply, hDA], by simp [Lprog.updReg_apply], by simp [Lprog.updReg_apply],
    by simp [Lprog.updReg_apply]⟩

/-- The words of the frame. -/
def Stk (X : Ctx) (a : Word) : Prop := X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat

theorem stk_at {X : Ctx} (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat) {o : Nat} (ho : o < 0x1c0) :
    Stk X (X.sp + BitVec.ofNat 64 o) := by
  unfold Stk; rw [fr_toNat (by omega) ho]; omega

theorem sv_stk {X : Ctx} (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat) : FrameW (Stk X) X.m (sv X) := by
  unfold sv
  iterate 13 refine FrameW.setMem ?_ (stk_at hsl (by decide))
  exact FrameW.refl _ _

/-- The continuation at label 29: the allocation returned. -/
def K58 (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (X : Ctx)
    (g : LHeap) : Prop :=
  ∀ r m1 q g', R21 X r →
    AffNew X.env g X.live X.τ 8 8 q g' (X.sp + 320#64).toNat (BitVec.ofNat 64 X.env.alloc.heap) m1 →
    (∀ a, ¬(StepW X.env X.live X.sp a ∨ a = X.sp + 320#64 ∨ a = X.sp + 320#64 + 8 ∨ a = X.sp + 320#64 + 16) →
      m1.getMem a = (sv X).getMem a) → m1.code = X.m.code → X.env.Static m1 → AtV p i Q ret top rest 58 r m1

/-- **`vec![K(1)]`'s failure**: no room for `novelP`. -/
theorem stop_one {X : Ctx} {g : LHeap} (hg : GhostOk X.env.alloc g X.live) (hhi : g.list.hi ≤ X.τ)
    (hn : galloc g 8 8 = none) : ¬ Room X.env.alloc X.τ (novelP X.count X.what) := by
  intro hR
  refine galloc_none_not_room hg hhi ⟨1, rfl⟩ hn ?_
  unfold Room novelP allocP at *
  simp only [kb8, show (8 : Nat) ≠ 0 by omega, ↓reduceIte] at hR
  omega

set_option rv_sym.heap true in
/-- **`vec![K(1)]`** (labels 21 to 28, 518, 519): `allocate_first_fit(ALLOC + 8, 8, 8)`, its failure to `halt`. -/
theorem s2 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top) (g : LHeap)
    (hAt : AllocAt X.env.alloc X.m g X.live) (hhi0 : g.list.hi ≤ X.τ) (k58 : K58 p i Q ret top rest X g)
    (r : Reg → Word) (hr : R21 X r) : AtV p i Q ret top rest 42 r (sv X) := by
  obtain ⟨hlo, hhi⟩ := lohi hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hW := F.win
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal := F.al
  rw [← hx2] at hal
  have htop : 0x1c0 ≤ (X.regs .x2).toNat := by omega
  have hA8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by rw [hae]; rfl
  have ha := F.hA.site hae (g := g) (lv := X.live) hhi0 hA8
  have hHt := F.hH
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hW
  have hl := X.env.layout
  have hAS : AllocAtS X.env (sv X) g X.live := ⟨allocAt_keep hAt (sv_stk hlo) fun a ha => by
    unfold Stk at ha; omega⟩
  have hcode : (sv X).code = X.m.code := by unfold sv; simp only [MachineState.code_setMem]
  have hWM : WindowsH X.env top (sv X) := hW.after hcode
  have hsp := sp_toNat (X := X) htop
  have hS0 : X.env.Static X.m := hE.1.2.2.1
  have hg := hAt.1
  have e8 : (X.sp + 328#64).toNat = (X.sp + 320#64).toNat + 8 := by
    rw [fr_toNat htop (by omega), fr_toNat htop (by omega)]
  have h8 : (8#64 : Word).toNat = 8 := rfl
  clear hAt
  unfold AtV
  rv_introT hr
  rv_symTH hp stop [58] with [hL] using [ha, hHt]
  · exact X.env.static_frameW hS0 (sv_stk hlo) fun a ha => by unfold Stk at ha; omega
  · -- the allocation failed: `halt`
    rw [h8] at hret1_16
    intro fr st r' m' h10 hac
    exact hS fr st r' m' ⟨h10, .inl (stop_one hg hhi0 (AffErr.of_eq hret1_16 e8 hc))⟩ hac
  · rw [h8] at hret1_16
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    exact k58 _ _ q g' ⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 ..,
      Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 ..⟩ hN hret1_14 (hret1_17.trans hcode) hret1_15

/-- **The memory at label 42** after the allocator's call `m1`: `a0` at `0x8`, `used += size`, `K(1)` at the
block, the basis' header at `0x128`, the allocator's static and hole list at `0x28`, `0x20`. -/
def m42 (X : Ctx) (m1 : MachineState) : MachineState :=
  (((((((m1.setMem (X.sp + 8#64) (X.regs .x10)).setMem (BitVec.ofNat 64 X.env.alloc.heap)
    ((m1.setMem (X.sp + 8#64) (X.regs .x10)).getMem (BitVec.ofNat 64 X.env.alloc.heap) +
      m1.getMem (X.sp + 336#64))).setMem (m1.getMem (X.sp + 320#64)) 1#64).setMem (X.sp + 296#64) 1#64).setMem
    (X.sp + 304#64) (m1.getMem (X.sp + 320#64))).setMem (X.sp + 312#64) 1#64).setMem
    (X.sp + 40#64) (BitVec.ofNat 64 X.env.alloc.heap)).setMem (X.sp + 32#64) (BitVec.ofNat 64 X.env.alloc.heap + 8#64)

/-- **The cut at label 42**: the frame, the arguments, `Sl0`, the basis `[K(1)]` owning `bB`, the registers. -/
def C42 (X : Ctx) (bB : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Ar X M ∧ Sl0 X M ∧ BasAt X M 0 bB ∧ Hp X M bB (spentP 0) ∧
    r .x9 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x18 = BitVec.ofNat 64 X.env.alloc.heap + 8#64 ∧ r .x19 = 1#64 ∧
    r .x20 = X.regs .x11 ∧ r .x21 = X.regs .x12 ∧ r .x22 = X.regs .x13 ∧ r .x26 = M.getMem (X.at_ 0x130)

theorem one_bv : (1 : K).toBitVec = 1#64 := rfl

/-- **The frame, the basis and the allocator at label 42** from the allocator's call `m1` returning `q`. -/
theorem c42_of {X : Ctx} {need : Nat} {ret top : Word} {r : Reg → Word} {m1 : MachineState} {g g' : LHeap} {q : Nat}
    (hE : Entry X need ret top) (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat)
    (hae : X.env.alloc = AllocEnv.image)
    (hN : AffNew X.env g X.live X.τ 8 8 q g' (X.sp + 320#64).toNat (BitVec.ofNat 64 X.env.alloc.heap) m1)
    (hF1 : ∀ a, ¬(StepW X.env X.live X.sp a ∨ a = X.sp + 320#64 ∨ a = X.sp + 320#64 + 8 ∨
      a = X.sp + 320#64 + 16) → m1.getMem a = (sv X).getMem a)
    (hc1 : m1.code = X.m.code) (h2 : r .x2 = X.sp) :
    Fr X r (m42 X m1) ∧ Ar X (m42 X m1) ∧ Sl0 X (m42 X m1) ∧ BasAt X (m42 X m1) 0 [⟨q, alignSize 8⟩] ∧
      Hp X (m42 X m1) [⟨q, alignSize 8⟩] (spentP 0) ∧
      (m42 X m1).getMem (X.at_ 0x130) = m1.getMem (X.sp + 320#64) := by
  have htop : 0x1c0 ≤ (X.regs .x2).toNat := by omega
  have e : ∀ o, o < 0x1c0 → (X.sp + BitVec.ofNat 64 o).toNat = (X.regs .x2).toNat - 0x1c0 + o := fun o ho =>
    fr_toNat htop ho
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hS0 : X.env.Static X.m := hE.1.2.2.1
  have hA8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by rw [hae]; rfl
  have ha8 : alignSize 8 = 16 := by decide
  have hD0 := hN.done (X.sp + 336#64) (by rw [e 336 (by omega), e 320 (by omega)])
  have hq := hN.ptr (X.sp + 320#64) rfl
  have hq1 := hD0.lo
  have hq2 := hD0.hi
  rw [ha8] at hq2
  have hs8 : X.env.alloc.heap + 8 ≤ X.env.alloc.heap + X.env.alloc.statSize := by rw [hae]; decide
  have nA : ∀ o, o < 0x1c0 → X.sp + BitVec.ofNat 64 o ≠ BitVec.ofNat 64 X.env.alloc.heap := fun o ho h => by
    have := congrArg BitVec.toNat h; rw [e o ho, hA8] at this; omega
  have nQ : ∀ o, o < 0x1c0 → X.sp + BitVec.ofNat 64 o ≠ m1.getMem (X.sp + 320#64) := fun o ho h => by
    have := congrArg BitVec.toNat h; rw [e o ho, hq] at this; omega
  have nAQ : m1.getMem (X.sp + 320#64) ≠ BitVec.ofNat 64 X.env.alloc.heap := fun h => by
    have := congrArg BitVec.toNat h; rw [hq, hA8] at this; omega
  have hAk : ∀ o v (M' : MachineState), o < 0x1c0 →
      (M'.setMem (BitVec.ofNat 64 X.env.alloc.heap) v).getMem (X.sp + BitVec.ofNat 64 o) =
        M'.getMem (X.sp + BitVec.ofNat 64 o) := fun o _ _ ho => MachineState.getMem_setMem_ne (nA o ho)
  have hQk : ∀ o v (M' : MachineState), o < 0x1c0 →
      (M'.setMem (m1.getMem (X.sp + 320#64)) v).getMem (X.sp + BitVec.ofNat 64 o) =
        M'.getMem (X.sp + BitVec.ofNat 64 o) := fun o _ _ ho => MachineState.getMem_setMem_ne (nQ o ho)
  have r320 : ∀ c, c < 24 → X.sp + 320#64 + BitVec.ofNat 64 c = X.sp + BitVec.ofNat 64 (320 + c) := fun c hc => by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  have m1g : ∀ o, o + 8 ≤ 0x1c0 → o ≠ 320 → o ≠ 328 → o ≠ 336 →
      m1.getMem (X.sp + BitVec.ofNat 64 o) = (sv X).getMem (X.sp + BitVec.ofNat 64 o) := fun o ho a b c =>
    hF1 _ fun h => by
      rcases h with h | h | h | h
      · exact not_step_at hsl (by omega) h
      · have := congrArg BitVec.toNat h; rw [e o (by omega), e 320 (by omega)] at this; omega
      · rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, r320 8 (by omega)] at h
        have := congrArg BitVec.toNat h; rw [e o (by omega), e 328 (by omega)] at this; omega
      · rw [show (16 : Word) = BitVec.ofNat 64 16 from rfl, r320 16 (by omega)] at h
        have := congrArg BitVec.toNat h; rw [e o (by omega), e 336 (by omega)] at this; omega
  have eA : (m1.setMem (X.sp + 8#64) (X.regs .x10)).getMem (BitVec.ofNat 64 X.env.alloc.heap) =
      m1.getMem (BitVec.ofNat 64 X.env.alloc.heap) := MachineState.getMem_setMem_ne (nA 8 (by omega)).symm
  have hstk : ∀ o, o + 8 ≤ 0x1c0 → Stk X (X.sp + BitVec.ofNat 64 o) := fun o ho => stk_at hsl (by omega)
  -- the allocator after the stores
  have hD1 := hD0.under (s' := X.sp + 8#64) (w := X.regs .x10) (by rw [e 8 (by omega)]; omega)
    (by rw [e 8 (by omega)]; omega)
  rw [← eA] at hD1
  have hD2 := hD1.keep (W := fun a => a = m1.getMem (X.sp + 320#64)) ((FrameW.refl _ _).setMem (v := 1#64) rfl)
    fun a ha => ha ▸ hD1.keepA (by simp only [Hole.Mem, Hole.stop]; rw [hq, ha8]; omega)
  have hD3 : AllocNew X.env g X.live X.τ 8 8 q g' (m42 X m1) := hD2.keep (W := Stk X)
    (((((((FrameW.refl _ _).setMem (hstk 296 (by omega))).setMem (hstk 304 (by omega))).setMem
      (hstk 312 (by omega))).setMem (hstk 40 (by omega))).setMem (hstk 32 (by omega))))
    fun a ha => keepA_out hD2.mem.1 ⟨.inr (by unfold Stk at ha; omega), .inr (by unfold Stk at ha; omega)⟩
  -- the call's write set
  have k0 : FrameW X.Wr X.m (sv X) := (sv_stk hsl).mono fun a h => .inl h
  have k1 : FrameW X.Wr (sv X) m1 := fun a ha => hF1 a fun h => ha (by
    rcases h with h | rfl | rfl | rfl
    · exact step_wr hsl (own := []) (List.Perm.refl _) h
    · exact .inl (hstk 320 (by omega))
    · rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, r320 8 (by omega)]; exact .inl (hstk 328 (by omega))
    · rw [show (16 : Word) = BitVec.ofNat 64 16 from rfl, r320 16 (by omega)]; exact .inl (hstk 336 (by omega)))
  have k2 : FrameW X.Wr m1 (m42 X m1) :=
    ((((((((FrameW.refl _ _).setMem (.inl (hstk 8 (by omega)))).setMem (.inr (.inr (.inl ⟨by rw [hA8],
      by rw [hA8]; omega⟩)))).setMem (step_wr hsl (own := []) (List.Perm.refl _) (hD0.stepW (by
        simp only [Hole.Mem, Hole.stop]; rw [hq, ha8]; omega)))).setMem (.inl (hstk 296 (by omega)))).setMem
      (.inl (hstk 304 (by omega)))).setMem (.inl (hstk 312 (by omega)))).setMem (.inl (hstk 40 (by omega)))).setMem
      (.inl (hstk 32 (by omega)))
  have hWr : FrameW X.Wr X.m (m42 X m1) := (k0.trans k1 fun _ h => h).trans k2 fun _ h => h
  have hSt : X.env.Static (m42 X m1) := X.env.static_frameW hS0 hWr fun a ha => by
    rcases ha with h | h | h | ⟨h1, h2, -⟩
    · omega
    · exact h.elim
    · omega
    · omega
  have hcode : (m42 X m1).code = X.m.code := by unfold m42; simp only [MachineState.code_setMem]; exact hc1
  have hrd : ∀ o, o + 8 ≤ 0x1c0 → o ≠ 8 → o ≠ 296 → o ≠ 304 → o ≠ 312 → o ≠ 40 → o ≠ 32 → o ≠ 320 → o ≠ 328 →
      o ≠ 336 → (m42 X m1).getMem (X.at_ o) = (sv X).getMem (X.at_ o) := by
    intro o ho a1 a2 a3 a4 a5 a6 a7 a8 a9
    unfold m42 Ctx.at_
    rw [sm_off (by omega) (by omega) a6, sm_off (by omega) (by omega) a5, sm_off (by omega) (by omega) a4,
      sm_off (by omega) (by omega) a3, sm_off (by omega) (by omega) a2, hQk o _ _ (by omega), hAk o _ _ (by omega),
      sm_off (by omega) (by omega) a1, m1g o ho a7 a8 a9]
  have hFr : Fr X r (m42 X m1) := by
    refine ⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hWr, hSt, hcode⟩ <;>
    · rw [hrd _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      unfold sv Ctx.at_
      simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq]
  have hq64 : q < 2 ^ 64 := by omega
  have hqw : m1.getMem (X.sp + 320#64) = BitVec.ofNat 64 q :=
    BitVec.eq_of_toNat_eq (by rw [hq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64])
  have g130 : (m42 X m1).getMem (X.at_ 0x130) = m1.getMem (X.sp + 320#64) := by
    unfold m42 Ctx.at_
    simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq]
  refine ⟨hFr, ar_keep hE ⟨hE.pre.1.2.1, hE.pre.2.2.1.2.1⟩ hWr, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨g', _, hD3.mem, List.Perm.refl _,
    fun b hb => by rw [List.mem_singleton.1 hb]; exact hD3.fresh, ?_⟩, g130⟩
  · unfold m42 Ctx.at_
    simp (disch := omega) only [sm_off, hAk, hQk, MachineState.getMem_setMem_eq]
  · unfold m42 Ctx.at_
    rw [MachineState.getMem_setMem_eq]
  · unfold m42 Ctx.at_
    simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq]
  · unfold m42 Ctx.at_
    simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq]; rfl
  · unfold m42 Ctx.at_
    simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq]; rfl
  · rw [g130]
    refine ⟨.inr ⟨by decide, _, rfl, hq.symm, rfl⟩, by rw [hq]; simp only [capK, kb8]; omega,
      by simp [basW, basK, capK], fun j hj _ => ?_⟩
    have hj0 : j = 0 := by simp [basW, basK] at hj; omega
    subst hj0
    simp only [basW, basK, List.map_cons, List.map_nil, List.getElem_cons_zero, one_bv, kb8, Nat.mul_zero,
      BitVec.add_zero]
    unfold m42
    rw [MachineState.getMem_setMem_ne (nQ 32 (by omega)).symm, MachineState.getMem_setMem_ne (nQ 40 (by omega)).symm,
      MachineState.getMem_setMem_ne (nQ 312 (by omega)).symm, MachineState.getMem_setMem_ne (nQ 304 (by omega)).symm,
      MachineState.getMem_setMem_ne (nQ 296 (by omega)).symm, MachineState.getMem_setMem_eq]
  · have := hD3.top
    simp only [spentP, growP, allocP, kb8, show (8 : Nat) ≠ 0 by omega, ↓reduceIte, Nat.add_zero]
    exact this

set_option rv_sym.heap true in
/-- **`used += size`, the basis' header and `Sl0`** (labels 29 to 41). -/
theorem s3 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top) (g : LHeap)
    (k84 : ∀ bB r M, C42 X bB r M → AtV p i Q ret top rest 84 r M) : K58 p i Q ret top rest X g := by
  intro r m1 q g' hr hN hF1 hc1 hSt1
  obtain ⟨hlo, hhi⟩ := lohi hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hW := F.win
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal := F.al
  rw [← hx2] at hal
  have htop : 0x1c0 ≤ (X.regs .x2).toNat := by omega
  have hwin2 : WindowsH X.env (X.regs .x2) X.m := by rw [hx2]; exact hW
  have hcode := hc1
  have hA8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by rw [hae]; rfl
  have hD := hN.done (X.sp + 336#64) (by rw [fr_toNat htop (by omega), fr_toNat htop (by omega)])
  have hq1 := hD.lo
  have hq2 := hD.hi
  have hq3 := hD.al8
  have hQ := hN.ptr (X.sp + 320#64) rfl
  have hl := X.env.layout
  unfold AtV
  rv_introT hr
  rv_symTH hp stop [84] with [hL]
  iterate 22 fr_side htop hwin2 hcode
  obtain ⟨hFr, hAr, hSl, hB, hHp, g130⟩ := c42_of hE (by omega) hae hN hF1 hc1 (Tactic.rf_get_x2 ..)
  exact k84 _ _ _ ⟨hFr, hAr, hSl, hB, hHp, Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 ..,
    Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., by rw [Tactic.rf_get_x26]; exact g130.symm⟩

/-- The frame, the arguments, `Sl0`, the basis and the allocator from label 42. -/
def P0 (X : Ctx) (bB : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Ar X M ∧ Sl0 X M ∧ BasAt X M 0 bB ∧ Hp X M bB (spentP 0)

/-- **`P0` kept** by a store to a slot below the basis' header, apart from `Sl0`'s. -/
theorem p0_set {X : Ctx} {need : Nat} {ret top : Word} {bB : List Hole} {r : Reg → Word} {M : MachineState}
    {v : Word} (hE : Entry X need ret top) (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat)
    (h : P0 X bB r M) {o : Nat} (ho : o + 8 ≤ 0x128) (h8 : o ≠ 8) (h20 : o ≠ 0x20) (h28 : o ≠ 0x28) :
    P0 X bB r (M.setMem (X.sp + BitVec.ofNat 64 o) v) := by
  obtain ⟨hFr, hAr, ⟨s8, s20, s28⟩, ⟨b1, b2, b3⟩, hHp⟩ := h
  obtain ⟨-, hb, -, -⟩ := bas_heap ⟨b1, b2, b3⟩ hHp
  have := X.env.layout
  have ha := fr_toNat (X := X) (by omega) (o := o) (by omega)
  simp only [Ctx.at_] at s8 s20 s28 b1 b2 b3 hb
  refine ⟨fr_setMem hFr hsl (by omega), ar_setMem hE hAr hsl (by omega), ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    hp_setMem hHp (by omega)⟩
  all_goals simp only [Ctx.at_]; rw [sm_off (by omega) (by omega) (by omega)]
  · exact s8
  · exact s20
  · exact s28
  · exact b1
  · exact b2
  · exact kbuf_out b3 (.inr (by omega))

/-- **Pass 0's head** from `P0`, the masks and the registers. -/
theorem n1_of {X : Ctx} {bB : List Hole} {r : Reg → Word} {M : MachineState} (hP : P0 X bB r M) (hMk : Mks X M)
    (h0 : 0 < X.what.length) (h8 : r .x8 = 0x0000000000ff0000#64) (h9 : r .x9 = BitVec.ofNat 64 X.env.alloc.heap)
    (h18 : r .x18 = BitVec.ofNat 64 X.env.alloc.heap + 8#64) (h19 : r .x19 = BitVec.ofNat 64 (2 ^ 0))
    (h20 : r .x20 = X.regs .x11) (h21 : r .x21 = X.regs .x12 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * 0))
    (h25 : r .x25 = 0x000000000000ff00#64) (h26 : r .x26 = M.getMem (X.at_ 0x130))
    (h27 : r .x27 = 0x4444444444444444#64) : N1At X 0 bB r M :=
  ⟨⟨hP.1, hP.2.1, hP.2.2.1, hMk, ⟨Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩, h0, hP.2.2.2.1⟩, h8, h9,
    h18, h19, h20, h21, h25, h26, h27, hP.2.2.2.2⟩

set_option rv_sym.heap true in
/-- **The masks** (labels 42 to 86): with `what` empty to the basis done, else the masks `Mks` and pass 0. -/
theorem s4 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k1 : ∀ bB r M, N1At X 0 bB r M → AtV p i Q ret top rest 182 r M)
    (k5 : ∀ bB r M, N5At X 0 bB r M → AtV p i Q ret top rest 862 r M) (bB : List Hole) (r : Reg → Word)
    (M : MachineState) (hC : C42 X bB r M) : AtV p i Q ret top rest 84 r M := by
  obtain ⟨hlo, hhi⟩ := lohi hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hal := F.al
  rw [← hx2] at hal
  have htop : 0x1c0 ≤ (X.regs .x2).toNat := by omega
  have hwin2 : WindowsH X.env (X.regs .x2) X.m := by rw [hx2]; exact hW
  obtain ⟨hFr, hAr, hSl, hB, hHp, h9, h18, h19, h20, h21, h22, h26⟩ := hC
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2 := hFr.1
  have hdat : (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo, 0x8888888888888888#64) ∈ X.env.data := by
    rw [hL.d_c8_d07a1b83]; exact F.hD8
  have hd1 := hW.data_ok _ hdat
  have hdv : ∀ v, (M.setMem (X.sp + 48#64) v).getMem (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo) =
      0x8888888888888888#64 := fun v =>
    getMem_data hdat (EnvH.static_setMem_stack hSt (by rw [fr_toNat htop (by omega)]; omega))
  have hst := Stash.mk (And.intro hFr (And.intro hAr (And.intro hSl (And.intro hB hHp))))
  clear hFr hAr hSl hB hHp
  have hR := And.intro h2 (And.intro h9 (And.intro h18 (And.intro h19 (And.intro h20 (And.intro h21
    (And.intro h22 h26))))))
  unfold AtV at k1 k5 ⊢
  rv_introT hR
  rv_symTH hp stop [182, 862] with [hL]
  all_goals try (guard_target =ₛ inWindow (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo) 8 = true; exact hd1.1)
  all_goals try (guard_target =ₛ (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo).toNat % 8 = 0; exact hd1.2)
  all_goals try fr_side htop hwin2 hcode
  all_goals obtain ⟨hFr, hAr, hSl, hB, hHp⟩ := hst.out
  · -- `what` empty: the basis done
    have hw := what_lt hE
    have h0 : X.what.length = 0 := by
      rw [x13_eq hE] at hc
      have := congrArg BitVec.toNat hc
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact k5 _ _ _ ⟨⟨Tactic.rf_get_x2 .., hFr.2⟩, hAr, hSl, ⟨⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩,
      .inl h0.symm⟩, hB, Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x26 .., hHp⟩
  · -- the masks and pass 0
    have hw := what_lt hE
    have h0 : 0 < X.what.length := by
      rw [x13_eq hE] at hc
      refine Nat.pos_of_ne_zero fun h => hc ?_
      rw [h]
    have hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat := by omega
    refine k1 bB _ _ (n1_of ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ h0 (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) ?_
      (Tactic.rf_get_x25 ..) ?_ (Tactic.rf_get_x27 ..))
    · iterate 11 refine p0_set hE hsl ?_ (by omega) (by omega) (by omega) (by omega)
      exact ⟨⟨Tactic.rf_get_x2 .., hFr.2⟩, hAr, hSl, hB, hHp⟩
    rotate_left 11
    · rw [Tactic.rf_get_x21, kb8, Nat.mul_zero, BitVec.add_zero]
    · rw [Tactic.rf_get_x26]; simp only [Ctx.at_]
      simp (disch := omega) only [sm_off]
    all_goals simp only [Ctx.at_]; simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq, hdv]
    rw [x13_eq hE, shl3, kb8]

end P1

open P1 in
theorem p1_proof {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.NovelEval.Link}
    {n need : Nat} : P1Goal env p i L n need := by
  intro X Q ret top rest hH k1 k5 r M h0
  obtain ⟨rfl, rfl, -, g, hAt, hhi⟩ := h0
  exact s0 X Q ret top rest hH (s1 X Q ret top rest hH (s2 X Q ret top rest hH g hAt hhi
    (s3 X Q ret top rest hH g (s4 X Q ret top rest hH k1 k5))))

end Rv64mc.ProofF.Whir.NovelEval

/-- info: 'Rv64mc.ProofF.Whir.NovelEval.p1_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.NovelEval.p1_proof
