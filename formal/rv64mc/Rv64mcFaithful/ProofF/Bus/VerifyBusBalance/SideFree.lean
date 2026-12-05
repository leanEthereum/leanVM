/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideFree

  **Part B37's frees and exit** (wave B2), labels 3365 to 3386 and 2794 to 2796: the shifted fingerprints' buffer
  and record `k`'s freed (each skipped at capacity `0`), the side counter raised; to `SInv (k + 1)` at 2797, or to
  `SOut` at 3395 after the third side.

  ## Main results

  * `sinv_of_tl`, `sout_of_tl`: the next side's `SInv`, or `SOut` after the third, from `Tl`
  * `Vx.tl_free`: `Tl` after one of its own blocks is freed
  * `Vx.b37_fsh`: labels 3365 to 3374, the shifted fingerprints' buffer freed
  * `Vx.b37_frc`: labels 3375 to 3386, record `k`'s buffer freed
  * `Vx.b37_exit`: labels 2794 to 2796, from `Tl` with nothing left to free
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SidePush

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Auto (AllocAtS free_hi)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **`SInv (k + 1)` from `Tl`** with side `k`'s total pushed and nothing left to free, the counter raised. -/
theorem sinv_of_tl {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fn : List (List Form)} {ts : List E} {spent : Nat}
    {S : SideVals} {pr : E}
    (h : Tl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn
      (ts ++ [sideTot B.mid.tv k S pr]) bt [] spent S pr ts) (hsp : spent ≤ spentTo l bc (18 + k))
    (hk : k + 1 < 3) {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r24 : regs' .x24 = BitVec.ofNat 64 (k + 1))
    (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) :
    SInv env l t bs live0 R0 m0 τ0 live regs' m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 (k + 1) fn
      (ts ++ [sideTot B.mid.tv k S pr]) := by
  obtain ⟨τ, hτa, hτ⟩ := h.heap.budget
  have hH : HeapAt env live0 τ0 live m _ _ := ⟨h.heap.perm, h.heap.allocator, ⟨τ, hτa, Nat.le_trans hτ
    (Nat.add_le_add_left hsp τ0)⟩⟩
  rw [List.append_nil, show 18 + k = 17 + (k + 1) by omega] at hH
  exact ⟨{ h.fr with sp := r2 }, { h.sd with alloc := ⟨r26.trans h.sd.alloc.1, r27.trans h.sd.alloc.2⟩ }, r24,
    h.records, h.layouts, h.rest, h.forms, h.totals, hH, h.transcript, ⟨h.model.1, hk⟩, h.early, h.sides_ok⟩

/-- **`SOut` from `Tl`** after the third side, its total pushed and nothing left to free, the counter at three. -/
theorem sout_of_tl {bL wb bp bm bk bb : List Hole} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {fn : List (List Form)} {ts : List E} {spent : Nat} {S : SideVals} {pr : E}
    (h : Tl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb [] bfm B tb fp0 fp1 2 fn
      (ts ++ [sideTot B.mid.tv 2 S pr]) bt [] spent S pr ts) (hsp : spent ≤ spentTo l bc 20)
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r24 : regs' .x24 = 3#64)
    (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) :
    SOut env l t bs live0 R0 m0 τ0 live regs' m bc bL wb bp bm bk bb bfm bt B tb fp0 fp1 fn
      (ts ++ [sideTot B.mid.tv 2 S pr]) := by
  obtain ⟨τ, hτa, hτ⟩ := h.heap.budget
  have hH : HeapAt env live0 τ0 live m _ _ := ⟨h.heap.perm, h.heap.allocator, ⟨τ, hτa, Nat.le_trans hτ
    (Nat.add_le_add_left hsp τ0)⟩⟩
  rw [List.append_nil] at hH
  have h4 := h.totals.2
  simp only [List.append_eq_nil_iff, List.cons_ne_nil, and_false, ite_false] at h4
  exact ⟨{ h.fr with sp := r2 }, { h.sd with alloc := ⟨r26.trans h.sd.alloc.1, r27.trans h.sd.alloc.2⟩ }, r24,
    h.rest, h.forms, ⟨h.totals, h4⟩, h.layouts, h.records.1, hH, h.transcript, h.model.1, h.early, h.sides_ok⟩

/-- **`Tl` at new registers** keeping `x2`, `x24`, `x26`, `x27`. -/
theorem Tl.at_regs {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fn : List (List Form)} {ts' : List E} {bt own : List Hole}
    {spent : Nat} {S : SideVals} {pr : E} {tsN : List E}
    (h : Tl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn ts' bt own spent S pr
      tsN) {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r24 : regs' .x24 = regs .x24)
    (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) :
    Tl env l t bs live0 R0 m0 τ0 live regs' m bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn ts' bt own spent S pr
      tsN :=
  { h with
    fr := { h.fr with sp := r2 }
    sd := { h.sd with alloc := ⟨r26.trans h.sd.alloc.1, r27.trans h.sd.alloc.2⟩ }
    side := r24.trans h.side }

/-- **`Tl` with its own blocks restated.** -/
theorem Tl.own_eq {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fn : List (List Form)} {ts' : List E} {bt own own' : List Hole}
    {spent : Nat} {S : SideVals} {pr : E} {tsN : List E}
    (h : Tl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn ts' bt own spent S pr
      tsN) (e : own = own') :
    Tl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn ts' bt own' spent S pr
      tsN := e ▸ h

/-- **`deallocate`'s frame and the `used` store** keep the function's frame words. -/
theorem Vx.free_kf (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {lv : List Hole}
    {M : MachineState} {A v : Word} (hf : FrameW (StepW env lv (spOf R0)) m M) (hAd : A = allocW env) {c : Nat}
    (hc : c < 0x5d0) :
    (M.setMem A v).getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) := by
  have hst := env.stat_le_stack
  have hlay := env.layout
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  obtain ⟨i1, -⟩ := imgFacts V.hae
  have hs := V.sp_toNat
  have hlim := V.lim
  have hfA : FrameW (StepW env lv (spOf R0)) m (M.setMem A v) :=
    hf.setMem (by rw [hAd]; exact StepW.static (by simp [allocW, i1]) (by simp [allocW, i1]; omega))
  exact hfA _ (notStep_frame (by omega) (Nat.le_refl _) (by rw [V.frame_toNat hc]; omega))

/-- **`Tl` after one of its own blocks `b` is freed**: `deallocate`'s frame over the rest, then `used` lowered. -/
theorem Vx.tl_free (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fn : List (List Form)} {ts' : List E} {bt X : List Hole} {spent : Nat}
    {S : SideVals} {pr : E} {tsN : List E} {b : Hole}
    (h : Tl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn ts' bt (b :: X) spent
      S pr tsN) {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g live) {τ : Nat} (hτg : g.list.hi ≤ τ)
    (hτ : τ ≤ τ0 + spent) {l' : HoleList} (hdl : g.list.deallocate b.addr b.size = some l')
    {M : MachineState} {A v : Word} (hf : FrameW (StepW env (live.erase b) (spOf R0)) m M) (hAd : A = allocW env)
    (hA' : AllocAtS env (M.setMem A v) ⟨l', g.used - b.size⟩ (live.erase b)) {regs' : Reg → Word}
    (r2 : regs' .x2 = spOf R0) (r24 : regs' .x24 = regs .x24) (r26 : regs' .x26 = regs .x26)
    (r27 : regs' .x27 = regs .x27) :
    Tl env l t bs live0 R0 m0 τ0 (live.erase b) regs' (M.setMem A v) bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn ts'
      bt X spent S pr tsN := by
  have hst := env.stat_le_stack
  have hs0 : 0 < env.alloc.statSize := by
    have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
  obtain ⟨i1, -⟩ := imgFacts V.hae
  have hfA : FrameW (StepW env (live.erase b) (spOf R0)) m (M.setMem A v) :=
    hf.setMem (by rw [hAd]; exact StepW.static (by simp [allocW, i1]) (by simp [allocW, i1]; omega))
  have hb : b ∈ live := h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _
    (List.mem_cons_self ..)))
  have hH0 : HeapAt env live0 τ0 live m (b :: (sideOwn bL wb bp bm bk bb bfs bfm bt R0 m ++ X)) spent :=
    ⟨h.heap.perm.trans (List.Perm.append_right _ List.perm_middle), h.heap.allocator, h.heap.budget⟩
  have hH := HeapAt.free hH0 rfl ⟨τ, ⟨_, hA'.get, by simp, (free_hi hA.1 hb hdl).trans hτg⟩, hτ⟩
  have eS : sideOwn bL wb bp bm bk bb bfs bfm bt R0 (M.setMem A v) = sideOwn bL wb bp bm bk bb bfs bfm bt R0 m :=
    sideOwn_congr fun c hc => Vx.free_kf V hf hAd (by simp at hc; omega)
  rw [← eS] at hH
  have hP := sideOwn_parts (bL := bL) (wb := wb) (bp := bp) (bm := bm) (bk := bk) (bb := bb) (bfs := bfs)
    (bfm := bfm) (bt := bt) (R0 := R0) (m := m)
  have hin : ∀ x ∈ sideOwn bL wb bp bm bk bb bfs bfm bt R0 m, x ∈ live.erase b := fun x hx =>
    hH.perm.symm.subset (List.mem_append_left _ (List.mem_append_left _ (by rw [eS]; exact hx)))
  have ag : Agr R0 (live.erase b) (fun _ => False) m (M.setMem A v) :=
    Vx.blk_agr V hA (fun _ hx => List.erase_subset hx) (Nat.le_refl _) (hfA.mono fun x hx => .inl hx)
  exact Vx.tl_keep V h hin (fun x hx => hH.perm.symm.subset (List.mem_append_right _ hx))
    (fun _ hx => List.erase_subset hx) (wr := fun _ => False) (fun _ hc => hc.elim) (hfA.mono fun x hx => .inl hx)
    (fun _ hx => hx) (TotalsAt.keep h.totals ag ⟨id, id, id⟩ fun x hx => hin x (hP.2.2.2.2 x hx)) hH r2 r24 r26 r27
    id id

set_option maxRecDepth 4000 in
/-- **Labels 2794 to 2796**: from `Tl` with side `k`'s total pushed and nothing left to free, the side counter
raised; to `SInv (k + 1)` at 2797, or `SOut` at 3395 when `k = 2`. -/
theorem Vx.b37_exit (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fn : List (List Form)} {ts : List E} {spent : Nat} {S : SideVals} {pr : E}
    (h : Tl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn
      (ts ++ [sideTot B.mid.tv k S pr]) bt [] spent S pr ts) (hsp : spent ≤ spentTo l bc (18 + k))
    (hk1 : ∀ live' regs' m' bfs' bfm' bt' fs' ts', SInv env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb
      bfs' bfm' bt' B tb fp0 fp1 (k + 1) fs' ts' → Run p i Q ret top rest m0 5594 regs' m')
    (hk2 : ∀ live' regs' m' bfm' bt' fs' ts', SOut env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfm'
      bt' B tb fp0 fp1 fs' ts' → Run p i Q ret top rest m0 6790 regs' m') :
    Run p i Q ret top rest m0 5588 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hk3 := h.model.2.1
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x24 = BitVec.ofNat 64 k :=
    ⟨h.fr.sp.trans V.sp_eq, h.side⟩
  rv_introT hR
  rv_symTH hp stop [5594, 6790] with [hL]
  all_goals simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero] at *
  · have e2 : k = 2 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
    subst e2
    have hb0 : bfs = [] := List.eq_nil_of_length_eq_zero h.records.2.1
    subst hb0
    exact hk2 _ _ _ _ _ _ _ (sout_of_tl h hsp (Tactic.rf_get_x2 ..) (by rw [Tactic.rf_get_x24]; rfl)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)) hcd
  · have hk1' : k + 1 < 3 := by
      have : k + 1 ≠ 3 := fun e =>
        hc (by rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, e])
      omega
    exact hk1 _ _ _ _ _ _ _ _ (sinv_of_tl h hsp hk1' (Tactic.rf_get_x2 ..) (by rw [Tactic.rf_get_x24, BitVec.ofNat_add])
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)) hcd

open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)

set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 3375 to 3386**: record `k`'s buffer freed (skipped at capacity `0`); to 2794. -/
theorem Vx.b37_frc (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fn : List (List Form)} {ts' : List E} {bt : List Hole} {spent : Nat}
    {S : SideVals} {pr : E} {tsN : List E}
    (h : Tl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn ts' bt (rcB R0 m)
      spent S pr tsN)
    (hk : ∀ live' regs' m', Tl env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k
      fn ts' bt [] spent S pr tsN → Run p i Q ret top rest m0 5588 regs' m') :
    Run p i Q ret top rest m0 6750 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hae := V.hae
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hAW8 : allocW env + 8#64 = 0xa0002010#64 := by rw [hAW]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧ regs .x27 = 0xa0002010#64 :=
    ⟨h.fr.sp.trans V.sp_eq, h.sd.alloc.1.trans hAW, h.sd.alloc.2.trans hAW8⟩
  have hst := V.static h.fr.frame
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have e0 : spOf R0 + 0xe0#64 = top + 18446744073709550352#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e8 : spOf R0 + 0xd8#64 = top + 18446744073709550344#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  by_cases hz : m.getMem (top + 18446744073709550352#64) = 0#64
  · have eR : rcB R0 m = [] := by simp [rcB, eBuf, vBuf, e0, hz]
    rw [eR] at h
    rv_introT hR
    rv_symTH hp stop [5588] with [hL]
    · exact hk _ _ _ (h.at_regs (by rw [Tactic.rf_get_x2, V.sp_eq]) (Tactic.rf_get_x24 ..)
        (by rw [Tactic.rf_get_x26, hR_2]) (by rw [Tactic.rf_get_x27, hR_3])) hcd
    · exact absurd hz (by assumption)
  · have hz' : (m.getMem (top + 18446744073709550352#64)).toNat ≠ 0 := fun e =>
      hz (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have eR : rcB R0 m = [⟨(m.getMem (top + 18446744073709550344#64)).toNat,
        alignSize (16 * (m.getMem (top + 18446744073709550352#64)).toNat)⟩] := by
      simp only [rcB, e0, e8, eBuf, vBuf, hz', ite_false]
    rw [eR] at h
    have hb : (⟨(m.getMem (top + 18446744073709550344#64)).toNat,
        alignSize (16 * (m.getMem (top + 18446744073709550352#64)).toNat)⟩ : Hole) ∈ live :=
      h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
    have hsh : (m.getMem (top + 18446744073709550352#64) <<< 4).toNat =
        16 * (m.getMem (top + 18446744073709550352#64)).toNat := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have := le_alignSize (16 * (m.getMem (top + 18446744073709550352#64)).toNat)
      dsimp only at c1 c2
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hA' := AllocAtS.intro hA
    rv_introT hR
    rv_symTH hp stop [5588] with [hL, hnD] using [hgD]
    · exact absurd hc hz
    · rw [hsh]
    · exact hk _ _ _ (Vx.tl_free V h hA hτg hτ hd (by rw [V.sp_eq]; exact hret1_14) hAW.symm hret1_18
        (by rw [Tactic.rf_get_x2, V.sp_eq]) (Tactic.rf_get_x24 ..) (by rw [Tactic.rf_get_x26, hR_2])
        (by rw [Tactic.rf_get_x27, hR_3])) (MachineState.code_setMem.trans (hret1_19.trans hcd))

set_option maxRecDepth 4000 in
set_option rv_sym.heap true in
/-- **Labels 3365 to 3374**: the shifted fingerprints' buffer freed (skipped at capacity `0`, its capacity in `x13`);
to 3375. -/
theorem Vx.b37_fsh (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fn : List (List Form)} {ts' : List E} {bt : List Hole} {spent : Nat}
    {S : SideVals} {pr : E} {tsN : List E}
    (h : Tl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn ts' bt
      (shB R0 m ++ rcB R0 m) spent S pr tsN) (hx13 : regs .x13 = m.getMem (spOf R0 + 0x508#64))
    (hk : ∀ live' regs' m', Tl env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k
      fn ts' bt (rcB R0 m') spent S pr tsN → Run p i Q ret top rest m0 6750 regs' m') :
    Run p i Q ret top rest m0 6730 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hae := V.hae
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hAW8 : allocW env + 8#64 = 0xa0002010#64 := by rw [hAW]; rfl
  have e0 : spOf R0 + 0x508#64 = top + 18446744073709551416#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e8 : spOf R0 + 0xd0#64 = top + 18446744073709550336#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 ∧ regs .x27 = 0xa0002010#64 ∧
      regs .x13 = m.getMem (top + 18446744073709551416#64) :=
    ⟨h.fr.sp.trans V.sp_eq, h.sd.alloc.1.trans hAW, h.sd.alloc.2.trans hAW8, hx13.trans (by rw [e0])⟩
  have hst := V.static h.fr.frame
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  by_cases hz : m.getMem (top + 18446744073709551416#64) = 0#64
  · have eR : shB R0 m = [] := by simp [shB, eBuf, vBuf, e0, hz]
    rw [eR, List.nil_append] at h
    rv_introT hR
    rv_symTH hp stop [6750] with [hL]
    · exact hk _ _ _ (h.at_regs (by rw [Tactic.rf_get_x2, V.sp_eq]) (Tactic.rf_get_x24 ..)
        (by rw [Tactic.rf_get_x26, hR_2]) (by rw [Tactic.rf_get_x27, hR_3])) hcd
    · exact absurd hz (by assumption)
  · have hz' : (m.getMem (top + 18446744073709551416#64)).toNat ≠ 0 := fun e =>
      hz (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have eR : shB R0 m = [⟨(m.getMem (top + 18446744073709550336#64)).toNat,
        alignSize (16 * (m.getMem (top + 18446744073709551416#64)).toNat)⟩] := by
      simp only [shB, e0, e8, eBuf, vBuf, hz', ite_false]
    rw [eR, List.singleton_append] at h
    have hb : (⟨(m.getMem (top + 18446744073709550336#64)).toNat,
        alignSize (16 * (m.getMem (top + 18446744073709551416#64)).toNat)⟩ : Hole) ∈ live :=
      h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
    have hsh : (m.getMem (top + 18446744073709551416#64) <<< 4).toNat =
        16 * (m.getMem (top + 18446744073709551416#64)).toNat := by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hb
      have := le_alignSize (16 * (m.getMem (top + 18446744073709551416#64)).toNat)
      dsimp only at c1 c2
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hA' := AllocAtS.intro hA
    rv_introT hR
    rv_symTH hp stop [6750] with [hL, hnD] using [hgD]
    · exact absurd hc hz
    · rw [hsh]
    · have hf1 := hret1_14
      rw [← V.sp_eq] at hf1
      exact hk _ _ _ ((Vx.tl_free V h hA hτg hτ hd hf1 hAW.symm hret1_18 (by rw [Tactic.rf_get_x2, V.sp_eq])
        (Tactic.rf_get_x24 ..) (by rw [Tactic.rf_get_x26, hR_2]) (by rw [Tactic.rf_get_x27, hR_3])).own_eq
        (by rw [rcB, rcB, Vx.free_kf V hf1 hAW.symm (c := 0xd8) (by decide),
        Vx.free_kf V hf1 hAW.symm (c := 0xe0) (by decide)])) (MachineState.code_setMem.trans (hret1_19.trans hcd))

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.Vx.b37_exit' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Vx.b37_exit

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.Vx.b37_frc' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Vx.b37_frc

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.Vx.b37_fsh' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Vx.b37_fsh

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
