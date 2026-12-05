/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfInLoop

  **Part B33's coordinate loop** (wave B2, labels 2978 to 3006): from `Bk 0` to `Fe`, the block's form
  `constant(beta)` grown by `add_scaled(coordinate, side_weights[n])` for each coordinate `n`.

  Each step charges `add_scaled`'s peak at the form's capacity, the chain's next charge (`restP_succ`): its stop at
  3003 leaves no room for `vbbP` at `τ0`, its return grows the top by that peak within the rest of the chain. The
  panic at 3556 is the weights' bound, `BlockFail`'s third disjunct.

  ## Main results

  * `lenm1`, `x19_sub`, `x19_eq`, `x19_ne`, `x19_dec`: the code's counters
  * `Vx.in_enter`: labels 2978 to 2994
  * `Vx.in_post`: the form after coordinate `n`'s `add_scaled`
  * `Vx.in_iter`: labels 2995 to 3006, one coordinate
  * `Vx.in_loop`, `Vx.in_block`: the loop
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfInHead
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfShareV

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance Rv64mc.ProofF.Bus.VerifyBusBalance.Blk Rv64mc.ProofF.Bus.VerifyBusBalance.Bf
open Rv64mc.ProofF.Shared.Contracts (AddScaledC AddScaledPre)

/-- The code's `len - 1`, from `8 len - 8` shifted back. -/
theorem lenm1 {n : Nat} (h0 : 0 < n) (h1 : n < 2 ^ 60) :
    (BitVec.ofNat 64 n <<< 3 + 18446744073709551608#64) >>> 3 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  have e1 : (BitVec.ofNat 64 n <<< 3 + 18446744073709551608#64).toNat = 8 * n - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have : (18446744073709551608#64 : Word).toNat = 2 ^ 64 - 8 := rfl
    rw [this, Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (a := n * 2 ^ 3) (by omega)]
    omega
  rw [BitVec.toNat_ushiftRight, e1, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Two offsets added in turn, as one. -/
theorem add_ofNat2 (x : Word) (a c : Nat) : x + BitVec.ofNat 64 a + BitVec.ofNat 64 c = x + BitVec.ofNat 64 (a + c) :=
    by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- The code's `x19 - 1`: the weights left past coordinate `n`. -/
theorem x19_sub {s n : Nat} (hn : n ≤ s) :
    BitVec.ofNat 64 (s + 1 - n) + 18446744073709551615#64 = BitVec.ofNat 64 (s - n) := by
  rw [show s + 1 - n = s - n + 1 by omega, BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 by decide, BitVec.add_zero]

theorem x19_eq {s n : Nat} (hn : n ≤ s) (hs : s < 18446744073709551616)
    (h : BitVec.ofNat 64 (s + 1 - n) + 18446744073709551615#64 = 0#64) : s = n := by
  have := congrArg BitVec.toNat h
  rw [x19_sub hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have e : (0#64 : Word).toNat = 0 := rfl
  omega

theorem x19_ne {s n : Nat} (hn : n ≤ s)
    (h : ¬ BitVec.ofNat 64 (s + 1 - n) + 18446744073709551615#64 = 0#64) : n < s := by
  refine Nat.lt_of_not_le fun h1 => h ?_
  rw [x19_sub hn, show s - n = 0 by omega]

theorem x19_dec {s n : Nat} (hn : n < s) :
    BitVec.ofNat 64 (s + 1 - n) + 18446744073709551615#64 = BitVec.ofNat 64 (s + 1 - (n + 1)) := by
  rw [x19_sub hn.le, show s + 1 - (n + 1) = s - n by omega]

/-- A weight's first word, from its second's address. -/
theorem addr_a (x y : Word) : x + y + 18446744073709551608#64 = x - 8#64 + y := by
  bv_omega

/-- A weight's second word, from its first's address. -/
theorem addr_b (x y : Word) : x + y = x - 8#64 + y + 8#64 := by
  bv_omega

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

set_option maxRecDepth 16384 in
set_option rv_sym.heap true in
/-- **Labels 2978 to 2994**: from `Bk 0` to the loop's head `Cd 0`, or, the block having no coordinate, to its exit
`Fe`. -/
theorem Vx.in_enter (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {bfs : List (List Hole)}
    {bt : List Hole} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat} {bfm bfb : List Hole}
    {fj : List (List Form)} {pr : E} {b : BusBlock}
    (h : Bk env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k fs ts S j b fj pr
        0)
    (kC : ∀ regs', Cd env l t bs live0 R0 m0 τ0 live regs' m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k fs ts
      S j b fj pr 0 → Run p i Q ret top rest m0 5990 regs' m)
    (kF : ∀ regs', Fe env l t bs live0 R0 m0 τ0 live regs' m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k fs ts
      S j b fj pr → Run p i Q ret top rest m0 6014 regs' m) :
    Run p i Q ret top rest m0 5956 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hk3 : k < 3 := h.model.2.1
  obtain ⟨-, -, c8, c16, cw, ebs, -, hcov, -⟩ := Vx.in_bw V h.core.fr.frame hw hk3 h.block
  have hsw := sw_lt h.core.rest (fp0 := fp0) (fp1 := fp1) hk3
  obtain ⟨s120, -⟩ := h.core.loop.sw
  have s110 := h.core.loop.sw_end
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x8 = blkA R0 m0 k j :=
    ⟨h.core.fr.sp.trans V.sp_eq, h.bptr⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [5990, 6014] with [hL]
  all_goals subst hP
  all_goals simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero] at *
  all_goals try simp only [c16, s120, s110] at hc ⊢
  all_goals try simp only [c16] at hc_1
  all_goals try first
    | exact (cw 16 (by decide) (by decide)).1 | exact (cw 16 (by decide) (by decide)).2
    | exact (cw 8 (by decide) (by decide)).1 | exact (cw 8 (by decide) (by decide)).2
  all_goals have hlen : b.coordinates.length < 2 ^ 60 := by omega
  all_goals have hB := fun (regs' : Reg → Word) (r2 : regs' .x2 = spOf R0) (r8 : regs' .x8 = blkA R0 m0 k j)
    (r9 : regs' .x9 = regs .x9) (r23 : regs' .x23 = regs .x23) (r24 : regs' .x24 = regs .x24)
    (r25 : regs' .x25 = regs .x25) (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) =>
      Bk.withRegs h (r2.trans hR_1.symm) (r8.trans hR_2.symm) r9 r23 r24 r25 r26 r27
  · have h0 : b.coordinates.length = 0 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    refine kF _ ⟨?_, by omega⟩ hcd
    rw [h0]
    exact hB _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
  all_goals have hpos : 0 < b.coordinates.length := Nat.pos_of_ne_zero (fun h0 => hc_1 (by rw [h0]))
  all_goals rw [lenm1 hpos hlen] at hc
  all_goals try rw [lenm1 hpos hlen]
  all_goals first
    | rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsw,
        Nat.mod_eq_of_lt (by omega)] at hc
    | rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsw,
        Nat.mod_eq_of_lt (by omega)] at hc
  all_goals refine kC _ ⟨hB _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
    (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)
    (Tactic.rf_get_x27 ..), ⟨hpos, Nat.zero_le _⟩, ?_, ?_, ?_, ?_⟩ hcd
  all_goals simp only [Tactic.rf_get_x19, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x18]
  · rw [Nat.sub_zero, BitVec.ofNat_add]
  · simp only [Nat.mul_zero, BitVec.add_zero]
  · rw [c8]; simp only [Nat.mul_zero, BitVec.add_zero]
  · rw [c8, sh24, Nat.min_eq_left (by omega), add_ofNat2]
  · rw [Nat.sub_zero, BitVec.ofNat_add]
  · simp only [Nat.mul_zero, BitVec.add_zero]
  · rw [c8]; simp only [Nat.mul_zero, BitVec.add_zero]
  · rw [c8, sh24, Nat.min_eq_right (by omega), add_ofNat2]

/-- **Coordinate `n`'s `add_scaled` returned** (label 3004): the block's form at `sp + 0x520` is the next partial form,
owning the call's blocks, at the next capacity; the rest of `Core` kept (`Vx.core_call`, the forms off the call's
writes), the top grown by the call's peak within the rest of the chain (`restP_succ`). -/
theorem Vx.in_post (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {bfs : List (List Hole)}
    {bt : List Hole} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat} {bfm bfb : List Hole}
    {fj : List (List Form)} {pr : E} {b : BusBlock} {n : Nat} {c : Form}
    (h : Bk env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k fs ts S j b fj pr
        n)
    (hw : WindowsH env top m) (hc : b.coordinates[n]? = some c) (hn : n < b.coordinates.length) {τ : Nat}
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc m g live) (hτg : g.list.hi ≤ τ)
    (hbud : τ + (restP b n + asX l k j b) ≤ τ0 + spentTo l bc (18 + k))
    {rc rr : Reg → Word} (c2 : rc .x2 = spOf R0) (c10 : rc .x10 = spOf R0 + 0x520#64)
    (c12 : (rc .x12, rc .x13) = Model.limbs ((sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1.getD n 0))
    {m2 : MachineState} {g' : Rv64mc.Heap.Llff.LHeap} {live' : List Hole}
    (hf : ∀ a, ¬ HeapW env live bfb (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧
      a.toNat < (regs .x10).toNat + GenF.Layouts.Form.byteSize) rc m a → m2.getMem a = m.getMem a)
    (hA' : AllocAt env.alloc m2 g' live')
    (hPR : PostRel live bfb τ (Contracts.addScaledP (partialForm b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 n) c (memNat m (rc .x10).toNat)) live')
    (hQ : Contracts.AddScaledPost (partialForm b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 n) c live bfb τ rc m rr m2 live') :
    ∃ bfb', (∀ regs' : Reg → Word, regs' .x2 = spOf R0 → regs' .x8 = regs .x8 → regs' .x9 = regs .x9 →
      regs' .x23 = regs .x23 → regs' .x24 = regs .x24 → regs' .x25 = regs .x25 → regs' .x26 = regs .x26 →
      regs' .x27 = regs .x27 → Bk env l t bs live0 R0 m0 τ0 live' regs' m2 bc bL wb bp bm bk bb bfs bfm bt bfb' B tb
        fp0 fp1 k fs ts S j b fj pr (n + 1)) ∧ m2.getMem (spOf R0 + 0x118#64) = m.getMem (spOf R0 + 0x118#64) := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have htop : env.alloc.top = 0x78000000 := by rw [V.hae]; rfl
  have e1312 : (spOf R0 + 0x520#64).toNat = (spOf R0).toNat + 1312 := V.frame_toNat (c := 1312) (by decide)
  have hmem : memNat m (rc .x10).toNat = partialCap b n := by
    rw [c10]
    simp only [memNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, h.form.2.1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h.form.2.2
  obtain ⟨bufs, hpost, hlp, -, hcap⟩ := hQ
  rw [c12, Model.ofLimbsW_limbs] at hpost hcap
  rw [hmem, partialCap_succ hc _ _ _, c10] at hcap
  rw [hmem] at hPR
  rw [c10, ← partialForm_succ hc] at hpost
  have hlnd : live.Nodup := canon_nodup hA.1.2.2.1
  have hnd := h.core.perm.nodup_iff.1 hlnd
  have hlo_l : ∀ x ∈ loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m, x ∈ live :=
    fun x hx => h.core.perm.symm.subset (List.mem_append_left _ (List.mem_append_left _ hx))
  have hlo_nb : ∀ x ∈ loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m, x ∉ bfb :=
    fun x hx hx' => List.disjoint_of_nodup_append hnd.of_append_left hx hx'
  have h0_l : ∀ x ∈ live0, x ∈ live := fun x hx => h.core.perm.symm.subset (List.mem_append_right _ hx)
  have h0_nb : ∀ x ∈ live0, x ∉ bfb :=
    fun x hx hx' => List.disjoint_of_nodup_append hnd (List.mem_append_right _ hx') hx
  have inF : ∀ x ∈ live, x ∉ bfb → x ∈ live.filter (fun b => decide (b ∉ bfb ∧ b ∉ ([] : List Hole))) :=
    fun x hx h1 => List.mem_filter.2 ⟨hx, by simpa using h1⟩
  have hsub : ∀ x ∈ live.filter (fun b => decide (b ∉ bfb ∧ b ∉ ([] : List Hole))), x ∈ live :=
    fun x hx => (List.mem_filter.1 hx).1
  have hkeep : ∀ x ∈ live.filter (fun b => decide (b ∉ bfb ∧ b ∉ ([] : List Hole))), x ∈ live' := fun x hx =>
    hPR.1 x (List.mem_filter.1 hx).1 (by simpa using (List.mem_filter.1 hx).2)
  have F := call_frame (W := FSb R0 fun c => 0x520 ≤ c ∧ c < 0x538) hA (sp := spOf R0) (ex := []) c2 (by simp)
    (fun a ha => .inl (by
      simp only [c10, GenF.Layouts.Form.byteSize] at ha
      exact ⟨a.toNat - (spOf R0).toNat, ⟨by omega, by omega⟩, by omega, by omega⟩)) hf
  have ag : Agr R0 _ (fun c => 0x520 ≤ c ∧ c < 0x538) m m2 := Vx.blk_agr V hA hsub (Nat.le_refl _) F
  have w : ∀ c, c < 0x520 → m2.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
    fun c hc => ag.word (by omega) fun h => absurd h.1 (by omega)
  have hlens := chkd_lens h.model.1.1
  have hnd' : (loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m).Nodup := hnd.of_append_left.of_append_left
  refine ⟨bufs, fun regs' r2 r8 r9 r23 r24 r25 r26 r27 => ?_, w 0x118 (by decide)⟩
  obtain ⟨K, hlo⟩ := Vx.core_call V h.core (live' := live') (Nat.le_refl _) F
    (fun c hc => by unfold Wb; exact .inr hc.1) h.model.2.1 (by rw [hlens.1]) (by rw [hlens.2.1]) hsub
    (fun x hx => inF x (hlo_l x (loopOwn_nil hnd' hx).1) (hlo_nb x (loopOwn_nil hnd' hx).1))
    (fun x hx => inF x (h0_l x hx) (h0_nb x hx)) hkeep r2 r26 r27
  obtain ⟨hsf, hsj⟩ := bm_shp h.model
  have sc := shp_caps hsj (shp_capsTo l k j)
  have hbfm : ∀ x ∈ bfm, x ∈ loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m := fun x hx => by
    simp [loopOwn, sideOwn, hx]
  have hbfm' : ∀ x ∈ bfm, x ∈ live.filter (fun b => decide (b ∉ bfb ∧ b ∉ ([] : List Hole))) :=
    fun x hx => inF x (hlo_l x (hbfm x hx)) (hlo_nb x (hbfm x hx))
  have hFs : FormsAt l R0 live' m2 fj (capsTo l k j) bfm := forms_mono (forms_keep2 h.core.forms ag
    (fun c hc => Wb.wk (by unfold Wb; exact .inr hc.1)) hbfm' sc.1 sc.2) hkeep
  have hperm : live'.Perm (loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m2 ++ bufs ++ live0) := by
    rw [hlo]; exact call_perm h.core.perm hlnd hlp
  have hhi' := call_hi hA hτg hA' hPR
  have hsplit := restP_succ hc (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
    (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2
  -- the grow site at 3003: the call's peak is the chain's next charge
  have hX : τ + Contracts.addScaledP (partialForm b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 n) c (partialCap b n) + (restP b (n + 1) + asX l k j b) ≤
      τ0 + spentTo l bc (18 + k) := by
    rw [hsplit] at hbud; omega
  have hC := core_of_k K hFs hperm ⟨g', hA', by simp, hhi'⟩ hX
  have hol : b.owner < l.tables.length := by have := h.blk_owner; rw [hsf.1] at this; omega
  obtain ⟨-, -, -, -, -, -, -, ⟨rb, rbm, rba, rbs⟩⟩ := in_row hA hw h.core.forms hsj hol
  obtain ⟨-, rbt, -⟩ := allocAt_block hA (h.core.forms.forms.2.1 rb rbm)
  have rrow : m2.getMem (m2.getMem (spOf R0 + 0x3b0#64) + BitVec.ofNat 64 (24 * b.owner) + 8#64) =
      m.getMem (m.getMem (spOf R0 + 0x3b0#64) + BitVec.ofNat 64 (24 * b.owner) + 8#64) := by
    rw [w 0x3b0 (by decide)]
    simp only [Hole.stop] at rbs rbt
    have e8 : (m.getMem (spOf R0 + 0x3b0#64) + BitVec.ofNat 64 (24 * b.owner) + 8#64).toNat =
        (m.getMem (spOf R0 + 0x3b0#64) + BitVec.ofNat 64 (24 * b.owner)).toNat + 8 := toNat_add_ofNat (by omega)
    exact ag.2 rb (hbfm' rb rbm) _ (by omega) (by simp only [Hole.stop]; omega)
  refine ⟨hC, h.block, r8.trans h.bptr, r24.trans h.side, ⟨r23.trans h.blk.1, h.blk.2⟩, ?_, ?_, ?_,
    ⟨hpost, ?_, ?_⟩, by omega, h.model, h.early, h.sides_ok, h.blocks_ok, h.blk_owner, h.blk_side⟩
  · rw [r25, w 0x198 (by decide)]; exact h.part
  · rw [w 0x1a8 (by decide), w 0x1a0 (by decide)]; exact h.sel
  · rw [r9, h.row, rrow]
  · rw [← hcap]; simp only [memNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [← hcap]; simp only [memNat]; exact BitVec.isLt _

set_option maxHeartbeats 240000 in -- one executor run: the panic and `add_scaled`
set_option maxRecDepth 16384 in
set_option rv_sym.heap true in
/-- **Labels 2995 to 3006**: one coordinate, from `Cd n` to `Cd (n + 1)` or, at the last, to `Fe`. The weights'
bound (the panic at 3556, `|sw| < |coords|`), the weight's words, `add_scaled` on the block's form (its stop: the
call's peak is the chain's next charge, `restP_succ`, within the top), the form after (`Vx.in_post`). -/
theorem Vx.in_iter (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nA : Nat}
    (hAS : AddScaledC env p L.addScaled.idx nA) (hnA : 0x5d0 + nA ≤ need)
    (hPB : AbortsH env p L.panicBoundsCheck.idx 0)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {bfs : List (List Hole)}
    {bt : List Hole} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat} {bfm bfb : List Hole}
    {fj : List (List Form)} {pr : E} {b : BusBlock} {n : Nat}
    (h : Cd env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k fs ts S j b fj pr
        n)
    (kC : ∀ live' regs' m' bfb', Cd env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt bfb' B tb
      fp0 fp1 k fs ts S j b fj pr (n + 1) → Run p i Q ret top rest m0 5990 regs' m')
    (kF : ∀ live' regs' m' bfb', Fe env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt bfb' B tb
      fp0 fp1 k fs ts S j b fj pr → Run p i Q ret top rest m0 6014 regs' m') :
    Run p i Q ret top rest m0 5990 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hstk := V.stk
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have htop : env.alloc.top = 0x78000000 := by rw [V.hae]; rfl
  have e1312 : (spOf R0 + 1312#64).toNat = (spOf R0).toNat + 1312 := V.frame_toNat (c := 1312) (by decide)
  have hB := h.bk
  have hn := h.lt.1
  have hk3 : k < 3 := hB.model.2.1
  have hcn : b.coordinates[n]? = some (b.coordinates[n]'hn) := List.getElem?_eq_getElem hn
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hbud⟩ := hB.core.budget
  have hlnd : live.Nodup := canon_nodup hA.1.2.2.1
  have hnd := hB.core.perm.nodup_iff.1 hlnd
  have hbfb_l : ∀ x ∈ bfb, x ∈ live :=
    fun x hx => hB.core.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ hx))
  have h0_l : ∀ x ∈ live0, x ∈ live := fun x hx => hB.core.perm.symm.subset (List.mem_append_right _ hx)
  have h0_nb : ∀ x ∈ live0, x ∉ bfb :=
    fun x hx hx' => List.disjoint_of_nodup_append hnd (List.mem_append_right _ hx') hx
  have hbl := V.pre.2.2.2.2.2.1
  obtain ⟨-, -, c8, -, -, ebs, hel, hcov, hcb, hfe, hebl⟩ := Vx.in_bw V hB.core.fr.frame hw hk3 hB.block
  obtain ⟨cb, hcbl, hcba, hcbs⟩ := hcb (List.ne_nil_of_length_pos (by omega))
  obtain ⟨-, -, cba⟩ := allocAt_block hA (h0_l cb (hbl cb hcbl).1)
  have hsw := sw_lt hB.core.rest (fp0 := fp0) (fp1 := fp1) hk3
  have hes := hB.core.loop.sw.2
  have hlo_l : ∀ x ∈ loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m, x ∈ live :=
    fun x hx => hB.core.perm.symm.subset (List.mem_append_left _ (List.mem_append_left _ hx))
  have hwb : ∀ x ∈ wb, x ∈ live := fun x hx => hlo_l x (by simp [loopOwn, sideOwn, bpOwn, clOwn, hx])
  have hx11 : (m0.getMem (blkA R0 m0 k j + 8#64) + BitVec.ofNat 64 (24 * n)).toNat = cb.addr + 24 * n := by
    rw [toNat_add_ofNat (by rw [← c8]; omega), ← c8, hcba]
  have hmem : memNat m (spOf R0 + 1312#64).toNat = partialCap b n := by
    simp only [memNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, hB.form.2.1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hB.form.2.2
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x19 = BitVec.ofNat 64
      ((sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1.length + 1 - n) ∧
      regs .x10 = m.getMem (spOf R0 + 0x118#64) + BitVec.ofNat 64 (16 * n) ∧
      regs .x11 = m0.getMem (blkA R0 m0 k j + 8#64) + BitVec.ofNat 64 (24 * n) :=
    ⟨hB.core.fr.sp.trans V.sp_eq, h.x19, h.x10, h.x11⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [5990, 6014] with [hL, hnA] using [hPB, hAS (partialForm b
    (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1 (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 n)
    (b.coordinates[n]'hn) live bfb τ]
  all_goals subst hP
  all_goals simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero] at *
  · exact V.static hB.core.fr.frame
  · -- 3556: no weight left for coordinate `n`
    intro fr st r' m' h2 hacc
    have he := x19_eq h.lt.2 hsw hc
    exact V.hstop fr st r' m' ⟨h2, .inr (in_blk_fail hB.model hB.block (.inr (.inr (.inl (by omega)))))⟩ hacc
  · rw [addr_a]; exact (in_wts hA hw hB.core.rest hwb hB.core.loop hk3 (x19_ne h.lt.2 hc)).1
  · rw [addr_a]; exact (in_wts hA hw hB.core.rest hwb hB.core.loop hk3 (x19_ne h.lt.2 hc)).2.1
  · rw [addr_b (m.getMem (spOf R0 + 280#64)) (BitVec.ofNat 64 (16 * n))]
    exact (in_wts hA hw hB.core.rest hwb hB.core.loop hk3 (x19_ne h.lt.2 hc)).2.2.1
  · rw [addr_b (m.getMem (spOf R0 + 280#64)) (BitVec.ofNat 64 (16 * n))]
    exact (in_wts hA hw hB.core.rest hwb hB.core.loop hk3 (x19_ne h.lt.2 hc)).2.2.2
  · exact V.static hB.core.fr.frame
  · refine .inl ⟨by omega, ?_⟩
    rw [e1312]; simp only [GenF.Layouts.Form.byteSize]; omega
  · have e8 : spOf R0 + 1312#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = spOf R0 + 1320#64 := by
      rw [BitVec.add_assoc]; rfl
    have e16 : spOf R0 + 1312#64 + BitVec.ofNat 64 GenF.Layouts.Vec.len = spOf R0 + 1328#64 := by
      rw [BitVec.add_assoc]; rfl
    simpa [FormAtH, VecAtH, e8, e16] using hB.form.1
  · exact (hnd.of_append_left).of_append_right
  · rw [hx11]; have := (hbl cb hcbl).2; omega
  · refine .inr ⟨cb, h0_l cb (hbl cb hcbl).1, h0_nb cb (hbl cb hcbl).1, by rw [hx11]; omega, ?_⟩
    rw [hx11]; simp only [GenF.Layouts.Form.byteSize]; omega
  · refine ⟨ebs[n]'(by omega), by rw [← c8]; exact hfe n hn (by omega), fun x hx => ?_⟩
    have hxl : x ∈ bl := hebl x (List.mem_flatten.2 ⟨_, List.getElem_mem _, hx⟩)
    have hx0 := (hbl x hxl).1
    obtain ⟨-, xt, -⟩ := allocAt_block hA (h0_l x hx0)
    refine ⟨h0_l x hx0, h0_nb x hx0, .inr ?_⟩
    rw [e1312]; simp only [Hole.stop]; omega
  · exact ⟨g, hA, hbfb_l, hτg⟩
  · -- 3003: `add_scaled`'s stop, its peak the chain's next charge
    intro fr st r' m' hS hacc
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10] at hS
    rw [hmem] at hS
    refine V.hstop fr st r' m' ⟨hS.1, .inl ?_⟩ hacc
    have := hS.2
    have hsp := spentTo_le l bc (k := 18 + k) (by omega)
    rw [restP_succ hcn (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2] at hbud
    unfold Room at this ⊢
    omega
  all_goals
    obtain ⟨g', live', hA', hPR, hQ⟩ := hret2_16
    have hns : n < (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1.length := x19_ne h.lt.2 hc_1
    obtain ⟨bfb', hBk, h118⟩ := Vx.in_post V hB hw hcn hn hA hτg hbud
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x2])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x10])
      (by
        simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x12, Tactic.rf_get_x13]
        obtain ⟨e0, e1⟩ := hes n hns
        simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero] at e0 e1
        rw [List.getD_eq_getElem _ _ hns, addr_a, addr_b (m.getMem (spOf R0 + 280#64)) (BitVec.ofNat 64 (16 * n)), e0,
            e1])
      hret2_14 hA' hPR hQ
  · -- the next coordinate
    have hn1 : n + 1 < b.coordinates.length := by
      refine Nat.lt_of_not_le fun hge => hc ?_
      rw [h.x18, add_ofNat2, show 24 * n + 24 = 24 * min (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1.length
        (b.coordinates.length - 1) + 24 by omega]
    refine kC live' _ _ bfb' ⟨(hBk _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
        (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)),
      ⟨hn1, by omega⟩, ?_, ?_, ?_, ?_⟩ (hret2_17.trans hcd)
    · simp only [Tactic.rf_get_x19]; exact x19_dec hns
    · simp only [Tactic.rf_get_x10]
      rw [h118, add_ofNat2, show 16 * n + 16 = 16 * (n + 1) by omega]
    · simp only [Tactic.rf_get_x11]
      rw [add_ofNat2, show 24 * n + 24 = 24 * (n + 1) by omega]
    · simp only [Tactic.rf_get_x18]; exact h.x18
  · -- the last coordinate
    rw [h.x18, add_ofNat2] at hc
    have e1 : (m0.getMem (blkA R0 m0 k j + 8#64) + BitVec.ofNat 64 (24 * n + 24)).toNat =
        (m0.getMem (blkA R0 m0 k j + 8#64)).toNat + (24 * n + 24) := toNat_add_ofNat (by rw [← c8]; omega)
    have e2 : (m0.getMem (blkA R0 m0 k j + 8#64) + BitVec.ofNat 64 (24 * min
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1.length (b.coordinates.length - 1) + 24)).toNat =
        (m0.getMem (blkA R0 m0 k j + 8#64)).toNat + (24 * min (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1.length
          (b.coordinates.length - 1) + 24) := toNat_add_ofNat (by rw [← c8]; omega)
    have := congrArg BitVec.toNat hc
    rw [e1, e2] at this
    have hn1 : n + 1 = b.coordinates.length := by omega
    refine kF live' _ _ bfb' ⟨?_, by omega⟩ (hret2_17.trans hcd)
    rw [← hn1]
    exact (hBk _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..))

/-- **The coordinate loop**, from `Cd n` to `Fe`, by induction on the coordinates left. -/
theorem Vx.in_loop (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nA : Nat}
    (hAS : AddScaledC env p L.addScaled.idx nA) (hnA : 0x5d0 + nA ≤ need)
    (hPB : AbortsH env p L.panicBoundsCheck.idx 0)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {bfs : List (List Hole)}
    {bt : List Hole} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat} {bfm : List Hole}
    {fj : List (List Form)} {pr : E} {b : BusBlock}
    (kF : ∀ live' regs' m' bfb', Fe env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt bfb' B tb
      fp0 fp1 k fs ts S j b fj pr → Run p i Q ret top rest m0 6014 regs' m') :
    ∀ d n live regs m bfb, b.coordinates.length - n = d → Cd env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk
      bb bfs bfm bt bfb B tb fp0 fp1 k fs ts S j b fj pr n → Run p i Q ret top rest m0 5990 regs m := by
  intro d
  induction d with
  | zero => intro n _ _ _ _ hd h; exact absurd h.lt.1 (by omega)
  | succ d ih =>
    intro n _ _ _ _ hd h
    exact Vx.in_iter V hAS hnA hPB h (fun live' regs' m' bfb' h' => ih (n + 1) live' regs' m' bfb' (by omega) h') kF

/-- **Labels 2978 to 3006**: from `Bk 0`, the block's form `constant(beta)`, to `Fe`, the form built. -/
theorem Vx.in_block (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nA : Nat}
    (hAS : AddScaledC env p L.addScaled.idx nA) (hnA : 0x5d0 + nA ≤ need)
    (hPB : AbortsH env p L.panicBoundsCheck.idx 0)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {bfs : List (List Hole)}
    {bt : List Hole} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat} {bfm bfb : List Hole}
    {fj : List (List Form)} {pr : E} {b : BusBlock}
    (h : Bk env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k fs ts S j b fj pr
        0)
    (kF : ∀ live' regs' m' bfb', Fe env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt bfb' B tb
      fp0 fp1 k fs ts S j b fj pr → Run p i Q ret top rest m0 6014 regs' m') :
    Run p i Q ret top rest m0 5956 regs m :=
  Vx.in_enter V h (fun regs' hc => Vx.in_loop V hAS hnA hPB kF _ 0 live regs' m bfb rfl hc)
    (fun regs' hf => kF live regs' m bfb hf)

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn.Vx.in_enter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Vx.in_enter

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn.Vx.in_post' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Vx.in_post

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn.Vx.in_iter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Vx.in_iter

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn.Vx.in_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Vx.in_loop

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn.Vx.in_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Vx.in_block

end Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn
