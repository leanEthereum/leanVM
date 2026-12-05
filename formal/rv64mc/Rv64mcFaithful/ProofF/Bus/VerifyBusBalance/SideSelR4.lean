/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideSelR4

  **Part B32 of `verify_bus_balance`, its fourth run** (wave B2), labels 2852 to 2862: from `P3`, the selectors' and
  the shifted fingerprints' slices copied (`Q4` at 2859), then `known = dot(fsel, shifted)` (`DotC`) stored at
  `sp + 0x108`, `sp + 0x100`; to `P4` at 2863. `dot` stops only where side `k`'s head panics (`dot_fail`), so where
  `VerifyBusBalanceFail` holds. `Vx.b32_p4` composes the four runs from `SInv k`.

  ## Main results

  * `dot_fail`
  * `Vx.b32_r4a`: from `P3` to `Q4`
  * `Vx.b32_r4b`: from `Q4` to `P4`
  * `Vx.b32_p4`: from `SInv k` to `P4`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideSelR1
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideSelR3
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FailSplit
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Shared.Contracts (DotC ESliceH)
open Rv64mc.ProofF.Bus.Selectors Rv64mc.ProofF.Bus.Shifted

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- Side `k`'s shifted fingerprints. -/
abbrev shOf (l : Model.LayoutRust) (V : Bcv) (fp0 fp1 : List E) (k : Nat) : List E :=
  (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.1.map ((sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2 + ·)

/-- Part B32's spending after the shifted fingerprints. -/
abbrev d3Of (l : Model.LayoutRust) (V : Bcv) (fp0 fp1 : List E) (k : Nat) : Nat :=
  allocP (16 * (fwOf l V fp0 fp1 k).length) + allocP (16 * (tabOf l V fp0 fp1 k).length) +
    allocP (16 * (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.1.length)

variable (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
  (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) in
/-- **`Q4`, label 2859**: `P3`, the selectors' and the shifted fingerprints' slices copied to `sp + 0xf8`,
`sp + 0xe8`, `sp + 0xd0` and in `a0` to `a3`. -/
structure Q4 (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt : List Hole)
    (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form)) (ts : List E)
    (liveC : List Hole) (regsC : Reg → Word) (mC : MachineState) (fb : List Hole) (fsel : List E) (tb' : List Hole)
    (tsel : List E) (sb' : List Hole) : Prop where
  g : Gs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt V tb fp0 fp1 k fs ts liveC regsC mC
    (fb ++ tb' ++ sb') (d3Of l V fp0 fp1 k)
  fsel : (fwOf l V fp0 fp1 k).mapM (·.eqAbove V.mid.pt) = some fsel ∧
    EVecAtH m (spOf R0 + 0x4d8#64) (fsel.map Model.limbs) fb ∧
    m.getMem (spOf R0 + 0x4d8#64) = BitVec.ofNat 64 (fwOf l V fp0 fp1 k).length
  tsel : (tabOf l V fp0 fp1 k).mapM (·.eqAbove V.mid.pt) = some tsel ∧
    EVecAtH m (spOf R0 + 0x4f0#64) (tsel.map Model.limbs) tb' ∧
    m.getMem (spOf R0 + 0x4f0#64) = BitVec.ofNat 64 (tabOf l V fp0 fp1 k).length
  shifted : EVecAtH m (spOf R0 + 0x508#64) ((shOf l V fp0 fp1 k).map Model.limbs) sb'
  words : m.getMem (spOf R0 + 0x170#64) = BitVec.ofNat 64 (16 * k) ∧
    m.getMem (spOf R0 + 0x120#64) = mC.getMem (recA R0 k + 56#64) ∧
    m.getMem (spOf R0 + 0x4c8#64) = mC.getMem (recA R0 k + 64#64) ∧
    m.getMem (spOf R0 + 0x4d0#64) = mC.getMem (recA R0 k + 72#64) ∧
    m.getMem (spOf R0 + 0xe0#64) = mC.getMem (recA R0 k) ∧
    m.getMem (spOf R0 + 0x168#64) = mC.getMem (recA R0 k + 24#64)
  d8 : m.getMem (spOf R0 + 0xd8#64) = mC.getMem (recA R0 k + 8#64)
  cp : m.getMem (spOf R0 + 0xf8#64) = m.getMem (spOf R0 + 0x4e0#64) ∧
    m.getMem (spOf R0 + 0xe8#64) = m.getMem (spOf R0 + 0x4e8#64) ∧
    m.getMem (spOf R0 + 0xd0#64) = m.getMem (spOf R0 + 0x510#64)
  rg : regs .x8 = mC.getMem (recA R0 k + 48#64) ∧ regs .x9 = mC.getMem (recA R0 k + 32#64) ∧
    regs .x10 = m.getMem (spOf R0 + 0x4e0#64) ∧ regs .x11 = m.getMem (spOf R0 + 0x4e8#64) ∧
    regs .x12 = m.getMem (spOf R0 + 0x510#64) ∧ regs .x13 = m.getMem (spOf R0 + 0x518#64)

/-- The frame words labels 2852 to 2858 write. -/
def Wq4 (c : Nat) : Prop := c = 0xf8 ∨ c = 0xe8 ∨ c = 0xd0

instance : DecidablePred Wq4 := fun _ => by unfold Wq4; infer_instance

/-- **`Q4` from `P3`** across the slices' copies. -/
theorem Vx.q4_mk (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {fb : List Hole} {fsel : List E} {tb' : List Hole} {tsel : List E} {sb' : List Hole}
    (h : P3 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      fb fsel tb' tsel sb')
    {M' : MachineState} (hf : FrameW (FSb R0 Wq4) m M') {regs' : Reg → Word}
    (r2 : regs' .x2 = spOf R0) (r24 : regs' .x24 = regs .x24) (r26 : regs' .x26 = regs .x26)
    (r27 : regs' .x27 = regs .x27) (r8 : regs' .x8 = regs .x8) (r9 : regs' .x9 = regs .x9)
    (r10 : regs' .x10 = m.getMem (spOf R0 + 0x4e0#64)) (r11 : regs' .x11 = m.getMem (spOf R0 + 0x4e8#64))
    (r12 : regs' .x12 = m.getMem (spOf R0 + 0x510#64)) (r13 : regs' .x13 = m.getMem (spOf R0 + 0x518#64))
    (i0 : M'.getMem (spOf R0 + 0xf8#64) = m.getMem (spOf R0 + 0x4e0#64))
    (i1 : M'.getMem (spOf R0 + 0xe8#64) = m.getMem (spOf R0 + 0x4e8#64))
    (i2 : M'.getMem (spOf R0 + 0xd0#64) = m.getMem (spOf R0 + 0x510#64)) :
    Q4 env l t bs live0 R0 m0 τ0 live regs' M' bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      fb fsel tb' tsel sb' := by
  have G := h.g
  have sb := G.sub
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := G.heap.budget
  have ag := Vx.blk_agr V hA (fun _ h => h) (Nat.le_refl _) (hf.mono fun x hx => .inr hx)
  have hfb : ∀ b ∈ fb, b ∈ live := fun b hb => sb.2.2.1 b (List.mem_append_left _ (List.mem_append_left _ hb))
  have htb : ∀ b ∈ tb', b ∈ live := fun b hb => sb.2.2.1 b (List.mem_append_left _ (List.mem_append_right _ hb))
  have hsb : ∀ b ∈ sb', b ∈ live := fun b hb => sb.2.2.1 b (List.mem_append_right _ hb)
  have w : ∀ c, c < 0x5d0 → ¬ Wq4 c →
      M'.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc hw => ag.word hc hw
  refine ⟨Vx.gs_store V G (hf.mono fun x ⟨c, hc, h1, h2⟩ => ⟨c, by
    unfold Wq4 at hc; unfold Wr32 wr32L; rcases hc with rfl | rfl | rfl <;> decide, h1, h2⟩) r2 r24 r26 r27,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨f1, f2, f3⟩ := h.fsel
    exact ⟨f1, evec_keep f2 (ag.hk (by decide) (by decide)) (ag.blk hfb),
      (w 0x4d8 (by decide) (by decide)).trans f3⟩
  · obtain ⟨f1, f2, f3⟩ := h.tsel
    exact ⟨f1, evec_keep f2 (ag.hk (by decide) (by decide)) (ag.blk htb),
      (w 0x4f0 (by decide) (by decide)).trans f3⟩
  · exact evec_keep h.shifted (ag.hk (by decide) (by decide)) (ag.blk hsb)
  · obtain ⟨w1, w2, w3, w4, w5, w6⟩ := h.words
    exact ⟨(w 0x170 (by decide) (by decide)).trans w1, (w 0x120 (by decide) (by decide)).trans w2,
      (w 0x4c8 (by decide) (by decide)).trans w3, (w 0x4d0 (by decide) (by decide)).trans w4,
      (w 0xe0 (by decide) (by decide)).trans w5, (w 0x168 (by decide) (by decide)).trans w6⟩
  · exact (w 0xd8 (by decide) (by decide)).trans h.d8
  · rw [w 0x4e0 (by decide) (by decide), w 0x4e8 (by decide) (by decide), w 0x510 (by decide) (by decide)]
    exact ⟨i0, i1, i2⟩
  · rw [w 0x4e0 (by decide) (by decide), w 0x4e8 (by decide) (by decide), w 0x510 (by decide) (by decide),
      w 0x518 (by decide) (by decide)]
    exact ⟨r8.trans h.rg.1, r9.trans h.rg.2, r10, r11, r12, r13⟩

set_option rv_sym.heap true in
/-- **Labels 2852 to 2858**: the selectors' and the shifted fingerprints' slices copied; to `Q4` at 2859. -/
theorem Vx.b32_r4a (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {fb : List Hole} {fsel : List E} {tb' : List Hole} {tsel : List E} {sb' : List Hole}
    (h : P3 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      fb fsel tb' tsel sb')
    (hk : ∀ regs' m', Q4 env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts
      liveC regsC mC fb fsel tb' tsel sb' → Run p i Q ret top rest m0 5718 regs' m') :
    Run p i Q ret top rest m0 5704 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hR : regs .x2 = top + 18446744073709550128#64 := h.g.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [5718] with [hL] using []
  subst hP
  simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero] at *
  refine hk _ _ (Vx.q4_mk V h ?_ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..)
    (Tactic.rf_get_x27 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..)
    (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) ?_ ?_ ?_) (by simpa only [MachineState.code_setMem] using hcd)
  · iterate 3 refine FrameW.setMem ?_ (Vx.blk_fsw V (by decide) (by decide))
    exact FrameW.refl _ _
  all_goals simp (disch := decide) only [blk_gs_ne, MachineState.getMem_setMem_eq]

variable (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
  (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) in
/-- **`P4`, label 2863**: `Q4`, and `known = dot(fsel, shifted)` at `sp + 0x108`, `sp + 0x100`. -/
structure P4 (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt : List Hole)
    (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form)) (ts : List E)
    (liveC : List Hole) (regsC : Reg → Word) (mC : MachineState) (fb : List Hole) (fsel : List E) (tb' : List Hole)
    (tsel : List E) (sb' : List Hole) (kn : E) : Prop where
  g : Gs env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt V tb fp0 fp1 k fs ts liveC regsC mC
    (fb ++ tb' ++ sb') (d3Of l V fp0 fp1 k)
  fvec : (fwOf l V fp0 fp1 k).mapM (·.eqAbove V.mid.pt) = some fsel ∧
    EVecAtH m (spOf R0 + 0x4d8#64) (fsel.map Model.limbs) fb ∧
    m.getMem (spOf R0 + 0x4d8#64) = BitVec.ofNat 64 (fwOf l V fp0 fp1 k).length
  tvec : (tabOf l V fp0 fp1 k).mapM (·.eqAbove V.mid.pt) = some tsel ∧
    EVecAtH m (spOf R0 + 0x4f0#64) (tsel.map Model.limbs) tb' ∧
    m.getMem (spOf R0 + 0x4f0#64) = BitVec.ofNat 64 (tabOf l V fp0 fp1 k).length
  shifted : EVecAtH m (spOf R0 + 0x508#64) ((shOf l V fp0 fp1 k).map Model.limbs) sb'
  words : m.getMem (spOf R0 + 0x170#64) = BitVec.ofNat 64 (16 * k) ∧
    m.getMem (spOf R0 + 0x120#64) = mC.getMem (recA R0 k + 56#64) ∧
    m.getMem (spOf R0 + 0x4c8#64) = mC.getMem (recA R0 k + 64#64) ∧
    m.getMem (spOf R0 + 0x4d0#64) = mC.getMem (recA R0 k + 72#64) ∧
    m.getMem (spOf R0 + 0xe0#64) = mC.getMem (recA R0 k) ∧
    m.getMem (spOf R0 + 0x168#64) = mC.getMem (recA R0 k + 24#64)
  d8 : m.getMem (spOf R0 + 0xd8#64) = mC.getMem (recA R0 k + 8#64)
  cp : m.getMem (spOf R0 + 0xf8#64) = m.getMem (spOf R0 + 0x4e0#64) ∧
    m.getMem (spOf R0 + 0xe8#64) = m.getMem (spOf R0 + 0x4e8#64) ∧
    m.getMem (spOf R0 + 0xd0#64) = m.getMem (spOf R0 + 0x510#64)
  known : Model.dotRust fsel (shOf l V fp0 fp1 k) = some kn ∧
    (m.getMem (spOf R0 + 0x108#64), m.getMem (spOf R0 + 0x100#64)) = Model.limbs kn
  rg : regs .x8 = mC.getMem (recA R0 k + 48#64) ∧ regs .x9 = mC.getMem (recA R0 k + 32#64)

/-- The frame words labels 2861 and 2862 write. -/
def Wp4 (c : Nat) : Prop := c = 0x108 ∨ c = 0x100

instance : DecidablePred Wp4 := fun _ => by unfold Wp4; infer_instance

/-- **`known`'s `dot` panics only where side `k`'s head does**, so where `verify_bus_balance` does. -/
theorem dot_fail {B : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E}
    (hm : SidesModel l bc t B tb fp0 fp1 k fs ts) (hk : k < 3) {fsel : List E}
    (hf : (fwOf l B fp0 fp1 k).mapM (·.eqAbove B.mid.pt) = some fsel)
    (hd : Model.dotRust fsel (shOf l B fp0 fp1 k) = none) : VerifyBusBalanceFail l bc t := by
  rw [vbbFail_split hm.1 hm.2.1 hm.2.2.1]
  exact .inr ⟨k, List.mem_range.2 hk, fs, ts, hm.2.2.2, .inr (.inr (.inl ⟨fsel, hf, hd⟩))⟩

set_option maxHeartbeats 240000 in -- one executor run: the `dot` call and its stores
set_option rv_sym.heap true in
/-- **Labels 2859 to 2862**: `known = dot(fsel, shifted)`, stored at `sp + 0x108`, `sp + 0x100`; to `P4` at 2863.
`dot` stops only where side `k`'s head panics. -/
theorem Vx.b32_r4b (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDot : DotC env p L.dot.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {liveC : List Hole} {regsC : Reg → Word}
    {mC : MachineState} {fb : List Hole} {fsel : List E} {tb' : List Hole} {tsel : List E} {sb' : List Hole}
    (h : Q4 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts liveC regsC mC
      fb fsel tb' tsel sb')
    (hk : ∀ regs' m' kn, P4 env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs
      ts liveC regsC mC fb fsel tb' tsel sb' kn → Run p i Q ret top rest m0 5726 regs' m') :
    Run p i Q ret top rest m0 5718 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have G := h.g
  have sb := G.sub
  have hk3 := G.h.model.2
  have hmod := G.h.model.1
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := G.heap.budget
  have hfb : ∀ b ∈ fb, b ∈ live := fun b hb => sb.2.2.1 b (List.mem_append_left _ (List.mem_append_left _ hb))
  have hsb : ∀ b ∈ sb', b ∈ live := fun b hb => sb.2.2.1 b (List.mem_append_right _ hb)
  have e4e0 : spOf R0 + 0x4d8#64 + 8#64 = spOf R0 + 0x4e0#64 := by rw [BitVec.add_assoc]; rfl
  have e4e8 : spOf R0 + 0x4d8#64 + 16#64 = spOf R0 + 0x4e8#64 := by rw [BitVec.add_assoc]; rfl
  have e510 : spOf R0 + 0x508#64 + 8#64 = spOf R0 + 0x510#64 := by rw [BitVec.add_assoc]; rfl
  have e518 : spOf R0 + 0x508#64 + 16#64 = spOf R0 + 0x518#64 := by rw [BitVec.add_assoc]; rfl
  have hF := (esl_evec hA V.hae h.fsel.2.1 hfb (sp := spOf R0)).1
  have hS := (esl_evec hA V.hae h.shifted hsb (sp := spOf R0)).1
  rw [e4e0, e4e8, ← h.rg.2.2.1, ← h.rg.2.2.2.1] at hF
  rw [e510, e518, ← h.rg.2.2.2.2.1, ← h.rg.2.2.2.2.2] at hS
  obtain ⟨f1, f2, f3⟩ := hF
  obtain ⟨v1, v2, v3⟩ := hS
  have hR : regs .x2 = top + 18446744073709550128#64 := G.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [5726] with [hL, hnD] using [keepAbove (hDot fsel (shOf l B fp0 fp1 k))]
  all_goals subst hP
  all_goals simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero,
    updReg_apply, reduceCtorEq, ite_false] at *
  · have := V.stk; omega
  · exact V.static G.fr.frame
  · intro j hj; rw [Tactic.rf_get_x10]; exact f2.2 j hj
  · simpa only [Tactic.rf_get_x10, Tactic.rf_get_x2] using f3
  · intro j hj; rw [Tactic.rf_get_x12]; exact v2.2 j hj
  · simpa only [Tactic.rf_get_x12, Tactic.rf_get_x2] using v3
  · intro fr st r' m' hs hacc
    exact V.hstop fr st r' m' ⟨hs.1, .inr (dot_fail hmod hk3 h.fsel.1 hs.2)⟩ hacc
  · obtain ⟨v, hv, h10, h11⟩ := hret1_16
    have hspL : env.stackLimit.toNat ≤ (spOf R0).toNat := by omega
    have hf0 : FrameW (fun x => (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat) ∨ FSb R0 Wp4 x) m
        ((m1.setMem (spOf R0 + 264#64) (r1 .x10)).setMem (spOf R0 + 256#64) (r1 .x11)) := by
      iterate 2 refine FrameW.setMem ?_ (.inr (Vx.blk_fsw V (by decide) (by decide)))
      exact fun a ha => hret1_14 a fun hw => ha (hw.imp_right False.elim)
    have hfS : FrameW (fun x => StepW env live (spOf R0) x ∨ FSb R0 Wp4 x) m
        ((m1.setMem (spOf R0 + 264#64) (r1 .x10)).setMem (spOf R0 + 256#64) (r1 .x11)) :=
      hf0.mono fun x hx => hx.imp_left fun h => StepW.stack h.1 h.2
    have ag := Vx.blk_agr V hA (fun _ h => h) (Nat.le_refl _) hfS
    have H := blk_heapFr G.heap hf0 fun x hx => by
      rcases hx with h' | ⟨c, -, -, he⟩
      · exact h'.1
      · omega
    have htb : ∀ b ∈ tb', b ∈ live := fun b hb =>
      sb.2.2.1 b (List.mem_append_left _ (List.mem_append_right _ hb))
    have w : ∀ c, c < 0x5d0 → ¬ Wp4 c → ((m1.setMem (spOf R0 + 264#64) (r1 .x10)).setMem (spOf R0 + 256#64)
        (r1 .x11)).getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
      fun c hc hw => ag.word hc hw
    refine hk _ _ v ⟨Vx.gs_run V G hA sb.1 sb.2.2.2
      (fun c hc => .inl (by unfold Wp4 at hc; rcases hc with rfl | rfl <;> decide)) hfS H (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      (by simpa only [MachineState.code_setMem] using hret1_18.trans hcd)
    · obtain ⟨f1, f2, f3⟩ := h.fsel
      exact ⟨f1, evec_keep f2 (ag.hk (by decide) (by decide)) (ag.blk hfb),
        (w 0x4d8 (by decide) (by decide)).trans f3⟩
    · obtain ⟨f1, f2, f3⟩ := h.tsel
      exact ⟨f1, evec_keep f2 (ag.hk (by decide) (by decide)) (ag.blk htb),
        (w 0x4f0 (by decide) (by decide)).trans f3⟩
    · exact evec_keep h.shifted (ag.hk (by decide) (by decide)) (ag.blk hsb)
    · obtain ⟨w1, w2, w3, w4, w5, w6⟩ := h.words
      exact ⟨(w 0x170 (by decide) (by decide)).trans w1, (w 0x120 (by decide) (by decide)).trans w2,
        (w 0x4c8 (by decide) (by decide)).trans w3, (w 0x4d0 (by decide) (by decide)).trans w4,
        (w 0xe0 (by decide) (by decide)).trans w5, (w 0x168 (by decide) (by decide)).trans w6⟩
    · exact (w 0xd8 (by decide) (by decide)).trans h.d8
    · obtain ⟨c1, c2, c3⟩ := h.cp
      rw [w 0xf8 (by decide) (by decide), w 0xe8 (by decide) (by decide), w 0xd0 (by decide) (by decide),
        w 0x4e0 (by decide) (by decide), w 0x4e8 (by decide) (by decide), w 0x510 (by decide) (by decide)]
      exact ⟨c1, c2, c3⟩
    · refine ⟨hv, ?_⟩
      simp (disch := decide) only [blk_gs_ne, MachineState.getMem_setMem_eq]
      exact Prod.ext h10 h11
    · simp only [Tactic.rf_get_x8, Tactic.rf_get_x9]
      exact ⟨h.rg.1, h.rg.2.1⟩

/-- **Labels 2797 to 2862**: from `SInv k` to `P4` at 2863, side `k`'s selectors, its shifted fingerprints and
`known`. -/
theorem Vx.b32_p4 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nS nH nD : Nat}
    (hSel : SelectorsC env p L.asSpecFromIterNestedEMapH0a73a2e7_FromIter.idx nS) (hnS : 0x5d0 + nS ≤ need)
    (hSh : ShiftedC env p L.asSpecFromIterNestedEMapHe708b3b5_FromIter.idx nH) (hnH : 0x5d0 + nH ≤ need)
    (hDot : DotC env p L.dot.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E}
    (h : SInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts)
    (hk : ∀ live' regs' m' fb fsel tb' tsel sb' kn, P4 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb
      bfs bfm bt B tb fp0 fp1 k fs ts live regs m fb fsel tb' tsel sb' kn → Run p i Q ret top rest m0 5726 regs' m') :
    Run p i Q ret top rest m0 5594 regs m :=
  Vx.b32_r1 V hSel hnS h fun _ _ _ _ _ h1 => Vx.b32_r2 V hSel hnS h1 fun _ _ _ _ _ h2 =>
    Vx.b32_r3 V hSh hnH h2 fun _ _ _ _ h3 => Vx.b32_r4a V h3 fun _ _ h4 =>
      Vx.b32_r4b V hDot hnD h4 fun _ _ _ h5 => hk _ _ _ _ _ _ _ _ _ h5

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.Vx.b32_p4' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Vx.b32_p4

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.dot_fail' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dot_fail

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
