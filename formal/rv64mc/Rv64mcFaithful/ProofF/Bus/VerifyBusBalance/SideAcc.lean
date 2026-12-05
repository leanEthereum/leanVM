/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideAcc

  **Part B37 of `verify_bus_balance`, its first run** (wave B2), labels 3313 to 3319: from `BOut`, the block loop's
  partial total added to `known` at `sp + 0x108`, `sp + 0x100`, the table selectors' length loaded into `x11`; to the
  local cut `Sum` at 3320, where B32's skip edge meets it.

  ## Main results

  * `Vx.sum_of_bout`: `Sum` from `BOut` after the two stores
  * `Vx.b37a`: labels 3313 to 3319, in the shape of `side_step`'s premise `b37a`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BlkKeep

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- The two frame words labels 3313 to 3318 write. -/
def Wa (c : Nat) : Prop := c = 0x108 ∨ c = 0x100

instance : DecidablePred Wa := fun _ => by unfold Wa; infer_instance

/-- **`Sum` from `BOut`** after the stores of `known + pr` at `sp + 0x108`, `sp + 0x100`, the table selectors'
length in `x11`. -/
theorem Vx.sum_of_bout (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {fn : List (List Form)} {pr : E}
    (h : BOut env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts S fn pr)
    {M' : MachineState} (hf : FrameW (FSb R0 Wa) m M')
    (i108 : M'.getMem (spOf R0 + 0x108#64) = regs .x13 ^^^ m.getMem (spOf R0 + 0x108#64))
    (i100 : M'.getMem (spOf R0 + 0x100#64) = regs .x25 ^^^ m.getMem (spOf R0 + 0x100#64)) {regs' : Reg → Word}
    (r2 : regs' .x2 = spOf R0) (r24 : regs' .x24 = regs .x24) (r26 : regs' .x26 = regs .x26)
    (r27 : regs' .x27 = regs .x27) (r11 : regs' .x11 = m.getMem (spOf R0 + 0xc8#64)) :
    Sum env l t bs live0 R0 m0 τ0 live regs' M' bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts S fn pr := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have hlim := V.lim
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have hW : ∀ c, Wa c → Wk c := fun c hc => by unfold Wa at hc; unfold Wk; omega
  have ag : Agr R0 live Wa m M' := Vx.blk_agr V hA (fun _ h => h) (Nat.le_refl _) (hf.mono fun x hx => .inr hx)
  have w : ∀ c, c < 0x5d0 → ¬ Wk c → M'.getMem (spOf R0 + BitVec.ofNat 64 c) =
      m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c h1 h2 => agr_wk ag hW h1 h2
  have hown : ∀ x ∈ loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m, x ∈ live := fun x hx =>
    h.heap.perm.symm.subset (List.mem_append_left _ hx)
  have hS : ∀ x ∈ sideOwn bL wb bp bm bk bb bfs bfm bt R0 m, x ∈ live := fun x hx => hown x (sideOwn_sub_loopOwn x hx)
  have h0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hP := sideOwn_parts (bL := bL) (wb := wb) (bp := bp) (bm := bm) (bk := bk) (bb := bb) (bfs := bfs) (bfm := bfm)
    (bt := bt) (R0 := R0) (m := m)
  have hB := loopOwn_bufs (bL := bL) (wb := wb) (bp := bp) (bm := bm) (bk := bk) (bb := bb) (bfs := bfs) (bfm := bfm)
    (bt := bt) (R0 := R0) (m := m) (k := k)
  have hk3 := h.model.2.1
  have hmod := h.model.1
  have hfW : ∀ x, FSb R0 Wa x → (spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568 :=
    fun x hx => by obtain ⟨c, -, hc, he⟩ := hx; exact ⟨by omega, by omega⟩
  have fr' := V.fr_keep h.fr hf (fun x hx => .inr (.inl (hfW x hx))) h0 (Nat.le_refl _) r2
  have hst := V.static fr'.frame
  have hR := h.rest.keep hA (by rw [(chkd_lens hmod.1).1]) (by rw [(chkd_lens hmod.1).2.1]) ag
    (fun c hc hwc => by unfold Wa at hwc; simp [restOffs] at hc; omega) (fun b hb => hS b (hP.1 b hb))
  have r8 : M'.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64) =
      m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofNat_add2]; exact w _ (by omega) (by unfold Wk; omega)
  have hfn := shp_blocksTo (l := l) (pt := B.mid.pt) (k := k) (sw := (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1)
    (sb := (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (S := S) (bl := (sideArgs l B.mid.w B.mid.b fp0 fp1 k).1)
    (shp_sidesTo hmod.2.2.2).1 (min S.tsel.length (sideBlocks l k).length)
  have hm4 : blocksTo l B.mid.pt k (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 S (sideArgs l B.mid.w B.mid.b fp0 fp1 k).1 fs
      (min S.tsel.length (sideBlocks l k).length) = (fn, pr) := h.model.2.2.2
  rw [hm4] at hfn
  have sc := shp_caps hfn (shp_fcAt l (k + 1)).2
  refine ⟨fr', sd_keep h.sd ag hW r26 r27, r24.trans h.side, r11.trans h.loop.tsel.1,
    ⟨(w 0xe8 (by decide) (by decide)).trans h.loop.fsel.1, h.loop.fsel.2.imp_right fun he => ?_⟩,
    h.loop.tsel.2.imp_right fun he => ?_, ?_, ?_, ?_, (w 0x170 (by decide) (by decide)).trans h.loop.words.2.2.2.2.2,
    ⟨?_, ?_⟩, recs_keep3 h.records ag hW (fun x hx => hS x (hP.2.2.1 x hx)) hR.1 hst,
    Vx.layouts_keep2 V h.layouts ag hW (fun x hx => hS x (hP.2.1 x hx)), hR.1,
    forms_keep2 h.forms ag hW (fun x hx => hS x (hP.2.2.2.1 x hx)) sc.1 sc.2,
    TotalsAt.keep h.totals ag (by decide) (fun x hx => hS x (hP.2.2.2.2 x hx)), ?_,
    V.tr_keep h.transcript h.fr.proof hA hf (fun x hx => .inr (hfW x hx)) h0 (Nat.le_refl _), h.model, h.early,
    h.sides_ok, h.blocks_ok⟩
  · rw [w 0xf8 (by decide) (by decide)]
    exact esAt_blk hA (fun x hx => hown x (hB.2.1 x hx)) h.loop.fsel_cap he (ag.blk fun x hx => hown x (hB.2.1 x hx))
  · rw [w 0x178 (by decide) (by decide)]
    exact esAt_blk hA (fun x hx => hown x (hB.2.2.1 x hx)) h.loop.tsel_cap he
      (ag.blk fun x hx => hown x (hB.2.2.1 x hx))
  · rw [w 0x4d8 (by decide) (by decide)]; exact h.loop.fsel_cap
  · rw [w 0x4f0 (by decide) (by decide)]; exact h.loop.tsel_cap
  · rw [i108, i100, ← Model.eAdd_eq, ← h.loop.known, ← h.part, BitVec.xor_comm (regs .x13),
      BitVec.xor_comm (regs .x25)]
    rfl
  · rw [w 0xd8 (by decide) (by decide), r8]; exact h.loop.fp.1
  · rw [w 0xe0 (by decide) (by decide), w _ (by omega) (by unfold Wk; omega)]; exact h.loop.fp.2
  · have hH := blk_heapFr h.heap hf fun x hx => by have := hfW x hx; omega
    rw [← loopOwn_congr (M' := M') fun c hc => w c (by simp at hc; omega) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; unfold Wk; omega)] at hH
    exact hH

set_option rv_sym.heap true in
/-- **Labels 3313 to 3319**: from `BOut` to `Sum` at 3320. -/
theorem Vx.b37a (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {k : Nat}
    {fs : List (List Form)} {ts : List E} :
    ∀ live regs m bfs bfm bt S fn pr, BOut env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb
      fp0 fp1 k fs ts S fn pr →
      (∀ live' regs' m', Sum env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k
        fs ts S fn pr → Run p i Q ret top rest m0 6640 regs' m') →
      Run p i Q ret top rest m0 6626 regs m := by
  intro live regs m bfs bfm bt S fn pr h hk hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [6640] with [hL] using []
  subst hP
  simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero] at *
  refine hk _ _ _ (Vx.sum_of_bout V h ?_ ?_ ?_ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..)
    (Tactic.rf_get_x27 ..) ?_) (by simpa only [MachineState.code_setMem] using hcd)
  · iterate 2 refine FrameW.setMem ?_ (Vx.blk_fsw V (by decide) (by decide))
    exact FrameW.refl _ _
  all_goals simp (disch := decide) only [blk_gs_ne, MachineState.getMem_setMem_eq, Tactic.rf_get_x11]

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.Vx.b37a' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Vx.b37a

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
