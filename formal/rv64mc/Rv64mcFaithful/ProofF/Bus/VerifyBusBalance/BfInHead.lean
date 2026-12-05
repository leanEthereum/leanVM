/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfInHead

  **Part B33's head** (wave B2, labels 2930 to 2977): from `BInv j` to `Bk 0` at 2978. The block's owner and side
  bounded against the forms (the panics at 3574 and 3569), the partial total and the block's selector stored, the
  block's form allocated (the stop site at 2960, its halt at 3562) and set to `constant(beta)` at `sp + 0x520`.

  The allocation's stop: `BInv`'s budget is the top plus the side's blocks from `j` (`blocksP`), within the side's
  spent bound `spentTo (18 + k)`, at most `vbbP`. That charge begins with the form's 40 bytes (`blocksP_split`), so
  the allocator's `none` (no room for them at the top) leaves no room for `vbbP` at `τ0`.

  ## Main results

  * `cst_term`, `cst_form`: `constant(c)` in memory
  * `bm_shp`: the forms' shape from the Model
  * `Vx.in_head`: the head
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfInBk

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance Rv64mc.ProofF.Bus.VerifyBusBalance.Blk Rv64mc.ProofF.Bus.VerifyBusBalance.Bf
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts keepA_out allocAt_setMem)

theorem sh48 (a : Nat) : BitVec.ofNat 64 a <<< 5 + BitVec.ofNat 64 a <<< 4 = BitVec.ofNat 64 (48 * a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem sh24 (a : Nat) : BitVec.ofNat 64 a <<< 4 + BitVec.ofNat 64 a <<< 3 = BitVec.ofNat 64 (24 * a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem sh16 (a : Nat) : BitVec.ofNat 64 a <<< 4 = BitVec.ofNat 64 (16 * a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **`constant(c)`'s one term** at `q`: the empty monomial (capacity `0`, any pointer, length `0`) and `c`'s limbs. -/
theorem cst_term {M : MachineState} {q w : Word} {c : E} (h0 : M.getMem q = 0#64) (h8 : M.getMem (q + 8#64) = w)
    (h16 : M.getMem (q + 16#64) = 0#64) (h24 : M.getMem (q + 24#64) = (Model.limbs c).1)
    (h32 : M.getMem (q + 32#64) = (Model.limbs c).2) : TermAtH M q ([], c) [] := by
  refine ⟨⟨0, w, [], [], ?_, ?_, ?_, le_rfl, by decide, by simpa using w.isLt, .inl ⟨rfl, rfl⟩, rfl,
    fun k h => absurd h (by simp), rfl⟩, ?_, ?_⟩
  · simpa [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.cap] using h0
  · simpa [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.ptr] using h8
  · simpa [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.len] using h16
  · simpa [GenF.Layouts.VecUsizeE.f1, GenF.Layouts.E.c0] using h24
  · simpa [GenF.Layouts.VecUsizeE.f1, GenF.Layouts.E.c1, BitVec.add_assoc] using h32

/-- **`constant(c)` with its header `(1, q, 1)` at `a`** over its one term at `q`, owning the term's buffer. -/
theorem cst_form {M : MachineState} {a q : Word} {c : E} (ht : TermAtH M q ([], c) []) (hp : q.toNat + 40 < 2 ^ 64)
    (h0 : M.getMem a = 1#64) (h8 : M.getMem (a + 8#64) = q) (h16 : M.getMem (a + 16#64) = 1#64) :
    FormAtH M a (Model.constantRust c) [⟨q.toNat, 40⟩] := by
  refine ⟨1, q, [⟨q.toNat, 40⟩], [[]], ?_, ?_, ?_, by simp [Model.constantRust], by decide, by simpa using hp,
    .inr ⟨by decide, _, rfl, rfl, show 40 = alignSize 40 by decide⟩, by simp [Model.constantRust], fun k hk _ => ?_,
    by simp⟩
  · simpa [GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap] using h0
  · simpa [GenF.Layouts.Form.terms, GenF.Layouts.Vec.ptr] using h8
  · simpa [GenF.Layouts.Form.terms, GenF.Layouts.Vec.len, Model.constantRust] using h16
  · simp only [Model.constantRust, List.length_cons, List.length_nil] at hk
    obtain rfl : k = 0 := by omega
    simpa [Model.constantRust] using ht

/-- **The forms' shape from the Model**: the side's starting forms and the forms after `j` blocks, `|tables|` rows of
three. -/
theorem bm_shp {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {V : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat}
    {fj : List (List Form)} {pr : E} (hm : BlocksModel l bc t V tb fp0 fp1 k fs ts S j fj pr) :
    Shp l.tables.length fs ∧ Shp l.tables.length fj := by
  obtain ⟨hs, -, -, hb⟩ := hm
  have h1 := (shp_sidesTo hs.2.2.2).1
  refine ⟨h1, ?_⟩
  have hb' : (blocksTo l V.mid.pt k (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2 S (sideArgs l V.mid.w V.mid.b fp0 fp1 k).1 fs j).1 = fj :=
    congrArg Prod.fst hb
  rw [← hb']
  exact shp_blocksTo h1 j

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **A store into the frame keeps the allocator.** -/
theorem Vx.allocAt_stk (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {M : MachineState}
    {g : Rv64mc.Heap.Llff.LHeap} {lv : List Hole} (hA : AllocAt env.alloc M g lv) {c : Nat} (hc : c < 0x5d0)
    (v : Word) : AllocAt env.alloc (M.setMem (spOf R0 + BitVec.ofNat 64 c) v) g lv := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have e := V.frame_toNat (c := c) hc
  exact allocAt_setMem hA (keepA_out hA.1 ⟨by omega, by omega⟩)

/-- **`FormsAt` in a larger live set.** -/
theorem forms_mono {lv lv' : List Hole} {M : MachineState} {fs : List (List Form)} {caps : List (List Nat)}
    {bfm : List Hole} (h : FormsAt l R0 lv M fs caps bfm) (hs : ∀ x ∈ lv, x ∈ lv') : FormsAt l R0 lv' M fs caps bfm :=
  ⟨⟨h.forms.1, fun x hx => hs x (h.forms.2.1 x hx), h.forms.2.2⟩, h.caps⟩

set_option maxHeartbeats 470000 in -- one executor run: the form's stores and `core_call` over them
/-- **Label 2978's state from the head's run**: the stores of the partial total and the selector (`M1`), the
allocator's call (`m3`, its block `q`), the form's init and the `used` store. -/
theorem Vx.in_init (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {bfs : List (List Hole)}
    {bt : List Hole} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat} {bfm : List Hole}
    {fj : List (List Form)} {pr : E}
    (h : BInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts S j fj pr)
    {b : BusBlock} (hb : (sideBlocks l k)[j]? = some b) (hol : b.owner < l.tables.length)
    {g : Rv64mc.Heap.Llff.LHeap} {τ : Nat} (hA : AllocAt env.alloc m g live) (hw : WindowsH env top m)
    (hbud : τ + blocksP k ((sideBlocks l k).take j |>.foldl (blockStep k) (fcAt l k)) ((sideBlocks l k).drop j) +
      alignSize (4 * GenF.Layouts.E.byteSize) ≤ τ0 + spentTo l bc (18 + k))
    {tl th : Word} (htl : tl = (Model.limbs (S.tsel.getD j 0)).1) (hth : th = (Model.limbs (S.tsel.getD j 0)).2)
    {m3 : MachineState}
    (h14 : ∀ a : Word, ¬(StepW env live (spOf R0) a ∨ a = spOf R0 + 1312#64 ∨ a = spOf R0 + 1312#64 + 8 ∨
      a = spOf R0 + 1312#64 + 16) → m3.getMem a = (((m.setMem (spOf R0 + 408#64) (regs .x13)).setMem
        (spOf R0 + 424#64) tl).setMem (spOf R0 + 416#64) th).getMem a)
    {q : Nat} {g' : Rv64mc.Heap.Llff.LHeap}
    (hN : AllocNew env g live τ 40 8 q g' (m3.setMem 2684362760#64
      (m3.getMem 2684362760#64 + m3.getMem (spOf R0 + 1328#64))))
    (hq : (m3.getMem (spOf R0 + 1312#64)).toNat = q)
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r8 : regs' .x8 = blkA R0 m0 k j)
    (r9 : regs' .x9 = m.getMem (m.getMem (spOf R0 + 944#64) + BitVec.ofNat 64 (24 * b.owner) + 8#64))
    (r23 : regs' .x23 = BitVec.ofNat 64 j) (r24 : regs' .x24 = BitVec.ofNat 64 k) (r25 : regs' .x25 = regs .x25)
    (r26 : regs' .x26 = regs .x26) (r27 : regs' .x27 = regs .x27) :
    Bk env l t bs live0 R0 m0 τ0 (⟨q, 40⟩ :: live) regs'
      ((((((((((m3.setMem (m3.getMem (spOf R0 + 1312#64) + 32#64) (m.getMem (spOf R0 + 1232#64))).setMem
        2684362760#64 (m3.getMem 2684362760#64 + m3.getMem (spOf R0 + 1328#64))).setMem
        (m3.getMem (spOf R0 + 1312#64)) 0#64).setMem (m3.getMem (spOf R0 + 1312#64) + 8#64) 8#64).setMem
        (m3.getMem (spOf R0 + 1312#64) + 16#64) 0#64).setMem (m3.getMem (spOf R0 + 1312#64) + 24#64)
        (m.getMem (spOf R0 + 1224#64))).setMem (spOf R0 + 1312#64) 1#64).setMem (spOf R0 + 1320#64)
        (m3.getMem (spOf R0 + 1312#64))).setMem (spOf R0 + 1328#64) 1#64))
      bc bL wb bp bm bk bb bfs bfm bt [⟨q, 40⟩] B tb fp0 fp1 k fs ts S j b fj pr 0 := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hae := V.hae
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  have hbot : env.alloc.bottom = 0x20000000 := by rw [hae]; rfl
  have htop : env.alloc.top = 0x78000000 := by rw [hae]; rfl
  have hmod := h.model
  have hk3 : k < 3 := hmod.2.1
  obtain ⟨hsf, hsj⟩ := bm_shp hmod
  have hnd : live.Nodup := canon_nodup hA.1.2.2.1
  have hqlo := hN.lo
  have hqhi := hN.hi
  have e40 : alignSize 40 = 40 := by decide
  rw [e40] at hqhi
  generalize hQ : m3.getMem (spOf R0 + 1312#64) = Q0 at hq ⊢
  have s408 := V.frame_toNat (c := 408) (by decide)
  have s416 := V.frame_toNat (c := 416) (by decide)
  have s424 := V.frame_toNat (c := 424) (by decide)
  have s1312 := V.frame_toNat (c := 1312) (by decide)
  have s1320 := V.frame_toNat (c := 1320) (by decide)
  have s1328 := V.frame_toNat (c := 1328) (by decide)
  have q8 : (Q0 + 8#64).toNat = q + 8 := by rw [toNat_add_ofNat (by omega), hq]
  have q16 : (Q0 + 16#64).toNat = q + 16 := by rw [toNat_add_ofNat (by omega), hq]
  have q24 : (Q0 + 24#64).toNat = q + 24 := by rw [toNat_add_ofNat (by omega), hq]
  have q32 : (Q0 + 32#64).toNat = q + 32 := by rw [toNat_add_ofNat (by omega), hq]
  have eA : (2684362760#64 : Word).toNat = 2684362760 := rfl
  have t8 : (spOf R0 + 1312#64 + 8).toNat = (spOf R0).toNat + 1320 := by
    show (spOf R0 + 1312#64 + 8#64).toNat = _
    rw [toNat_add_ofNat (by omega), s1312]
  have t16 : (spOf R0 + 1312#64 + 16).toNat = (spOf R0).toNat + 1328 := by
    show (spOf R0 + 1312#64 + 16#64).toNat = _
    rw [toNat_add_ofNat (by omega), s1312]
  -- the writes
  have hblk : ∀ a : Word, q ≤ a.toNat → a.toNat + 8 ≤ q + 40 → StepW env live (spOf R0) a :=
    fun a h1 h2 => hN.stepW (by simp only [Hole.Mem, Hole.stop, e40]; omega)
  have hF1 : FrameW (FSb R0 fun c => c = 0x198 ∨ c = 0x1a8 ∨ c = 0x1a0) m
      (((m.setMem (spOf R0 + 408#64) (regs .x13)).setMem (spOf R0 + 424#64) tl).setMem (spOf R0 + 416#64) th) :=
    (((FrameW.refl _ m).setMem ⟨0x198, .inl rfl, by decide, s408⟩).setMem ⟨0x1a8, .inr (.inl rfl), by decide,
      s424⟩).setMem ⟨0x1a0, .inr (.inr rfl), by decide, s416⟩
  have hF2 : FrameW (fun a => StepW env live (spOf R0) a ∨ FSb R0 (fun c => c = 0x520 ∨ c = 0x528 ∨ c = 0x530) a)
      (((m.setMem (spOf R0 + 408#64) (regs .x13)).setMem (spOf R0 + 424#64) tl).setMem (spOf R0 + 416#64) th)
      ((((((((((m3.setMem (Q0 + 32#64) (m.getMem (spOf R0 + 1232#64))).setMem
        2684362760#64 (m3.getMem 2684362760#64 + m3.getMem (spOf R0 + 1328#64))).setMem
        Q0 0#64).setMem (Q0 + 8#64) 8#64).setMem (Q0 + 16#64) 0#64).setMem (Q0 + 24#64)
        (m.getMem (spOf R0 + 1224#64))).setMem (spOf R0 + 1312#64) 1#64).setMem (spOf R0 + 1320#64)
        Q0).setMem (spOf R0 + 1328#64) 1#64)) := by
    refine FrameW.trans (W := fun a => StepW env live (spOf R0) a ∨
      FSb R0 (fun c => c = 0x520 ∨ c = 0x528 ∨ c = 0x530) a) (FrameW.mono h14 ?_) ?_ fun _ h => h
    · rintro a (ha | rfl | rfl | rfl)
      · exact .inl ha
      · exact .inr ⟨0x520, .inl rfl, by decide, s1312⟩
      · exact .inr ⟨0x528, .inr (.inl rfl), by decide, t8⟩
      · exact .inr ⟨0x530, .inr (.inr rfl), by decide, t16⟩
    · refine ((((((((((FrameW.refl _ m3).setMem (.inl (hblk _ (by omega) (by omega)))).setMem
        (.inl (StepW.static (by rw [eA, i1]) (by rw [eA, i1, i2]; omega)))).setMem
        (.inl (hblk _ (by omega) (by omega)))).setMem (.inl (hblk _ (by omega) (by omega)))).setMem
        (.inl (hblk _ (by omega) (by omega)))).setMem (.inl (hblk _ (by omega) (by omega)))).setMem
        (.inr ⟨0x520, .inl rfl, by decide, s1312⟩)).setMem (.inr ⟨0x528, .inr (.inl rfl), by decide, s1320⟩)).setMem
        (.inr ⟨0x530, .inr (.inr rfl), by decide, s1328⟩))
  have hFW := (hF1.mono fun a (ha : FSb R0 _ a) => Or.inr (show FSb R0 (fun c => (c = 0x198 ∨ c = 0x1a8 ∨ c = 0x1a0) ∨
      (c = 0x520 ∨ c = 0x528 ∨ c = 0x530)) a from by obtain ⟨c, hc, h1, h2⟩ := ha; exact ⟨c, .inl hc, h1, h2⟩)).trans
    hF2 fun a ha => ha.imp_right fun ⟨c, hc, h1, h2⟩ => ⟨c, .inr hc, h1, h2⟩
  -- `Core`
  have hp0 := h.perm
  have hnd2 : (loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m).Nodup := (hp0.nodup_iff.1 hnd).of_append_left
  have hown : ∀ x ∈ loopOwn bL wb bp bm bk bb bfs [] bt k R0 m, x ∈ live :=
    fun x hx => hp0.symm.subset (List.mem_append_left _ (loopOwn_nil hnd2 hx).1)
  have h0 : ∀ b ∈ live0, b ∈ live := fun b hb => hp0.symm.subset (List.mem_append_right _ hb)
  obtain ⟨htv, hsl, -⟩ := chkd_lens hmod.1.1
  have hwr : ∀ c, ((c = 0x198 ∨ c = 0x1a8 ∨ c = 0x1a0) ∨ (c = 0x520 ∨ c = 0x528 ∨ c = 0x530)) → Wb c := by
    rintro c ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> decide
  obtain ⟨hK, hlo⟩ := Vx.core_call V (core_binv h) (lv := live) (live' := ⟨q, 40⟩ :: live) (Nat.le_refl _) hFW hwr
    hk3 htv.le hsl.le (fun b hb => hb) hown h0 (fun b hb => List.mem_cons_of_mem _ hb) r2 r26 r27
  have ag : Agr R0 live _ m _ := Vx.blk_agr V hA (fun _ h => h) (Nat.le_refl _) hFW
  have hFm := forms_mono (forms_keep2 h.forms ag (fun c hc => (hwr c hc).wk) h.forms.forms.2.1
    (shp_caps hsj (shp_capsTo l k j)).1 (shp_caps hsj (shp_capsTo l k j)).2)
    (fun x hx => List.mem_cons_of_mem ⟨q, 40⟩ hx)
  have hFA : FrameW (fun a => (q ≤ a.toNat ∧ a.toNat + 8 ≤ q + 40) ∨ a = spOf R0 + 1312#64 ∨
      a = spOf R0 + 1320#64 ∨ a = spOf R0 + 1328#64)
      (m3.setMem 2684362760#64 (m3.getMem 2684362760#64 + m3.getMem (spOf R0 + 1328#64)))
      ((((((((((m3.setMem (Q0 + 32#64) (m.getMem (spOf R0 + 1232#64))).setMem
        2684362760#64 (m3.getMem 2684362760#64 + m3.getMem (spOf R0 + 1328#64))).setMem
        Q0 0#64).setMem (Q0 + 8#64) 8#64).setMem (Q0 + 16#64) 0#64).setMem (Q0 + 24#64)
        (m.getMem (spOf R0 + 1224#64))).setMem (spOf R0 + 1312#64) 1#64).setMem (spOf R0 + 1320#64)
        Q0).setMem (spOf R0 + 1328#64) 1#64)) :=
    ((((((frameW_both ((FrameW.refl _ m3).setMem (.inl ⟨by omega, by omega⟩)) _ _).setMem
      (.inl ⟨by omega, by omega⟩)).setMem (.inl ⟨by omega, by omega⟩)).setMem (.inl ⟨by omega, by omega⟩)).setMem
      (.inl ⟨by omega, by omega⟩)).setMem (.inr (.inl rfl))).setMem (.inr (.inr (.inl rfl)))
      |>.setMem (.inr (.inr (.inr rfl)))
  have hNF := hN.keep hFA fun a ha => by
    rcases ha with ⟨h1, h2⟩ | rfl | rfl | rfl
    · exact hN.keepA (by simp only [Hole.Mem, Hole.stop, e40]; omega)
    · exact keepA_out hN.mem.1 ⟨by rw [s1312]; omega, by rw [s1312]; omega⟩
    · exact keepA_out hN.mem.1 ⟨by rw [s1320]; omega, by rw [s1320]; omega⟩
    · exact keepA_out hN.mem.1 ⟨by rw [s1328]; omega, by rw [s1328]; omega⟩
  have hmem := hNF.mem
  have htop' := hNF.top
  rw [e40] at hmem htop'
  have hX : τ + 40 + (restP b 0 + asX l k j b) ≤ τ0 + spentTo l bc (18 + k) := by
    rw [Nat.add_assoc, blocksP_split hb] at hbud
    have e40' : alignSize GenF.Layouts.VecUsizeE.byteSize = 40 := by decide
    rw [e40'] at hbud
    omega
  have hcore := core_of_k hK hFm (by
    rw [hlo bfm, List.append_assoc, List.singleton_append]; exact (hp0.cons _).trans List.perm_middle.symm)
    ⟨g', hmem, by simp, htop'⟩ hX
  -- the fields
  have nst : ∀ c, c < 0x5d0 → ¬ (c = 0x520 ∨ c = 0x528 ∨ c = 0x530) →
      ¬ (StepW env live (spOf R0) (spOf R0 + BitVec.ofNat 64 c) ∨
        FSb R0 (fun c => c = 0x520 ∨ c = 0x528 ∨ c = 0x530) (spOf R0 + BitVec.ofNat 64 c)) := by
    rintro c hc hn (hx | ⟨c', hc', -, he⟩)
    · exact notStep_frame (by omega) (Nat.le_refl _) (by rw [V.frame_toNat hc]; omega) hx
    · rw [V.frame_toNat hc] at he
      exact hn (by omega)
  obtain ⟨-, -, -, -, -, -, -, ⟨rb, rbm, rba, rbs⟩⟩ := in_row hA hw h.forms hsj hol
  obtain ⟨-, rbt, -⟩ := allocAt_block hA (h.forms.forms.2.1 rb rbm)
  simp only [Hole.stop] at rbs rbt
  refine ⟨hcore, hb, r8, r24, ⟨r23, h.n.2⟩, ?_, ?_, ?_, ⟨?_, ?_, by rw [partialCap_zero]; norm_num⟩, Nat.zero_le _,
      h.model, h.early, h.sides_ok,
    h.blocks_ok, by rw [hsf.1]; omega, by rw [List.getD_eq_getElem _ _ (by rw [hsf.1]; exact hol), hsf.2 _ _]; omega⟩
  · rw [hF2 _ (nst 0x198 (by decide) (by decide)), r25,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [s408, s416]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [s408, s424]; omega)), MachineState.getMem_setMem_eq]
    exact h.part
  · rw [hF2 _ (nst 0x1a8 (by decide) (by decide)), hF2 _ (nst 0x1a0 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [s424, s416]; omega)), MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_eq, htl, hth]
  · have e8 : (m.getMem (spOf R0 + 944#64) + BitVec.ofNat 64 (24 * b.owner) + 8#64).toNat =
        (m.getMem (spOf R0 + 944#64) + BitVec.ofNat 64 (24 * b.owner)).toNat + 8 := toNat_add_ofNat (by omega)
    rw [r9, ag.word (c := 0x3b0) (by decide) (by decide)]
    exact (ag.2 rb (h.forms.forms.2.1 rb rbm) _ (by omega) (by simp only [Hole.stop]; omega)).symm
  · rw [partialForm_zero, ← hq]
    have e8 : spOf R0 + 0x520#64 + 8#64 = spOf R0 + 1320#64 := by rw [BitVec.add_assoc]; rfl
    have e16 : spOf R0 + 0x520#64 + 16#64 = spOf R0 + 1328#64 := by rw [BitVec.add_assoc]; rfl
    refine cst_form (cst_term ?_ rfl ?_ ?_ ?_) (by omega) ?_ ?_ ?_
    all_goals try rw [e8]
    all_goals try rw [e16]
    all_goals simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_ne,
      MachineState.getMem_setMem_eq]
    · exact congrArg Prod.fst h.loop.sbeta
    · exact congrArg Prod.snd h.loop.sbeta
  · rw [partialCap_zero, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [s1312, s1328]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [s1312, s1320]; omega)), MachineState.getMem_setMem_eq]

set_option maxHeartbeats 540000 in -- one executor run: the stores, the allocator and its halt
set_option maxRecDepth 16384 in
set_option rv_sym.heap true in
/-- **Labels 2930 to 2977**: from `BInv j` to `Bk 0` at 2978, through the bounds checks (3574, 3569) and the block's
form's allocation (its stop site, the halt at 3562). -/
theorem Vx.in_head (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx)
    (hPB : AbortsH env p L.panicBoundsCheck.idx 0)
    {bL wb bp bm bk bb : List Hole} {B : Bcv} {tb : Model.TState} {fp0 fp1 : List E} {bfs : List (List Hole)}
    {bt : List Hole} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals}
    (j : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bfm : List Hole) (fj : List (List Form))
    (pr : E)
    (h : BInv env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt B tb fp0 fp1 k fs ts S j fj pr)
    (hk : ∀ live' regs' m' bfb b, Bk env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm bt bfb B tb
      fp0 fp1 k fs ts S j b fj pr 0 → Run p i Q ret top rest m0 5956 regs' m') :
    Run p i Q ret top rest m0 5860 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have h16 := V.al
  have hwt := V.win.top_le
  have hae := V.hae
  obtain ⟨i1, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hbud⟩ := h.budget
  have ha := hF.site hae (g := g) (lv := live) hτg (A := 0xa0002008#64) (by rw [i1]; rfl)
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hmod := h.model
  have hk3 : k < 3 := hmod.2.1
  have hjn := h.n.2
  have hjb : j < (sideBlocks l k).length := by omega
  obtain ⟨b, hb⟩ : ∃ b, (sideBlocks l k)[j]? = some b := ⟨_, List.getElem?_eq_getElem hjb⟩
  obtain ⟨ow, owlt, c8, c16, cw, -⟩ := Vx.in_bw V h.fr.frame hw hk3 hb
  obtain ⟨-, -, w158, w160, w168, w170⟩ := h.loop.words
  have e168 : m.getMem (spOf R0 + 0x168#64) + BitVec.ofNat 64 (48 * j) = blkA R0 m0 k j := by rw [w168]
  obtain ⟨hsf, hsj⟩ := bm_shp hmod
  have htl : l.tables.length < 2 ^ 64 := by
    obtain ⟨cap, -, -, -, -, -, -, hle, hcap, -⟩ := h.forms.forms.1
    rw [← hsj.1]; omega
  have hts : j < S.tsel.length := by omega
  have hnd : live.Nodup := canon_nodup hA.1.2.2.1
  have hlo : ∀ x ∈ loopOwn bL wb bp bm bk bb bfs bfm bt k R0 m, x ∈ live :=
    fun x hx => h.perm.symm.subset (List.mem_append_left _ hx)
  have htin : ∀ x ∈ eBuf (m.getMem (spOf R0 + 0x178#64)) (m.getMem (spOf R0 + 0x4f0#64)).toNat, x ∈ live :=
    fun x hx => hlo x (by simp only [loopOwn, List.mem_append]; exact .inl (.inr hx))
  have hew := ebuf_win hA hw htin (n := j) (by have := h.loop.tsel_cap; omega)
  have hes := (h.loop.tsel.2.resolve_left (by intro he; rw [he] at hts; simp at hts)) j hts
  have hbot : env.alloc.bottom = 0x20000000 := by rw [hae]; rfl
  have htop : env.alloc.top = 0x78000000 := by rw [hae]; rfl
  have e1320 : (spOf R0 + 1320#64).toNat = (spOf R0 + 1312#64).toNat + 8 := by
    rw [V.frame_toNat (c := 1320) (by decide), V.frame_toNat (c := 1312) (by decide)]
  have e1328 : (spOf R0 + 1328#64).toNat = (spOf R0 + 1312#64).toNat + 16 := by
    rw [V.frame_toNat (c := 1328) (by decide), V.frame_toNat (c := 1312) (by decide)]
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x23 = BitVec.ofNat 64 j ∧
      regs .x24 = BitVec.ofNat 64 k ∧ regs .x26 = 0xa0002008#64 ∧ regs .x27 = 0xa0002008#64 + 8#64 :=
    ⟨h.fr.sp.trans V.sp_eq, h.blk, h.side, h.sd.alloc.1.trans hAW, h.sd.alloc.2.trans (by rw [hAW])⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [5956] with [hL] using [ha, hH, hPB]
  all_goals subst hP
  all_goals simp (disch := decide) only [Vx.blk_top V, Nat.reducePow, Nat.reduceSub, BitVec.add_zero] at *
  all_goals simp only [sh48] at *
  all_goals simp only [e168, ow, w160, w158] at *
  all_goals try simp only [sh24] at *
  all_goals try simp only [sh16] at *
  -- the owner's word
  · exact (cw 40 (by norm_num) (by norm_num)).1
  · exact (cw 40 (by norm_num) (by norm_num)).2
  · exact V.static h.fr.frame
  · -- 3574: the owner past the tables
    intro fr st r' m' h2 hacc
    have hh : BitVec.ofNat 64 l.tables.length ≤ BitVec.ofNat 64 b.owner := by assumption
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt owlt, Nat.mod_eq_of_lt htl] at hh
    exact V.hstop fr st r' m' ⟨h2, .inr (in_blk_fail hmod hb (.inr (.inr (.inr (.inl hh)))))⟩ hacc
  all_goals
    have hol : b.owner < l.tables.length := by
      have hh : BitVec.ofNat 64 b.owner < BitVec.ofNat 64 l.tables.length := by assumption
      rwa [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt owlt, Nat.mod_eq_of_lt htl] at hh
  · exact (in_row hA hw h.forms hsj hol).2.2.2.2.2.1
  · exact (in_row hA hw h.forms hsj hol).2.2.2.2.2.2.1
  · exact V.static h.fr.frame
  · -- 3569: the side past the row, which has three
    intro fr st r' m' h2 hacc
    exfalso
    have hh : m.getMem (m.getMem (spOf R0 + 944#64) + BitVec.ofNat 64 (24 * b.owner) + 16#64) ≤
        BitVec.ofNat 64 k := by assumption
    rw [(in_row hA hw h.forms hsj hol).1, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hh
    omega
  · exact (in_row hA hw h.forms hsj hol).2.2.2.1
  · exact (in_row hA hw h.forms hsj hol).2.2.2.2.1
  -- the selector
  · exact hew.1
  · exact hew.2.1
  · exact hew.2.2.1
  · exact hew.2.2.2.1
  · exact V.static (V.fr_store (c := 0x1a0) (by norm_num) _ (V.fr_store (c := 0x1a8) (by norm_num) _
      (V.fr_store (c := 0x198) (by norm_num) _ h.fr hR_1) hR_1) hR_1).frame
  · exact ⟨Vx.allocAt_stk V (Vx.allocAt_stk V (Vx.allocAt_stk V hA (by norm_num) _) (by norm_num) _) (by norm_num) _⟩
  · -- 3562: the form's allocation failed
    intro fr st r' m' h2 hacc
    have hz : MachineState.getMem m3 (spOf R0 + 1320#64) = 0#64 := by assumption
    have hnr := galloc_none_not_room hA.1 hτg ⟨1, rfl⟩ (AffErr.of_eq hret3_16 (w := spOf R0 + 1320#64) e1320 hz)
    refine V.hstop fr st r' m' ⟨h2, .inl fun hr => hnr ?_⟩ hacc
    have hsp := spentTo_le l bc (k := 18 + k) (by omega)
    rw [Nat.add_assoc, blocksP_split hb] at hbud
    have e40 : alignSize GenF.Layouts.VecUsizeE.byteSize = 40 := by decide
    have e40' : alignSize (40#64).toNat = 40 := by decide
    rw [e40] at hbud
    rw [e40']
    unfold Room at hr ⊢
    omega
  all_goals
    have hnz : ¬ MachineState.getMem m3 (spOf R0 + 1320#64) = 0#64 := by assumption
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret3_16 (w := spOf R0 + 1320#64) e1320 hnz
    have hq := hN.ptr (spOf R0 + 1312#64) rfl
    have hN2 := hN.done (spOf R0 + 1328#64) e1328
    have hqlo := hN2.lo
    have hqhi := hN2.hi
    have hq8 := hN2.al8
    have e40' : alignSize (40#64).toNat = 40 := by decide
    rw [e40'] at hqhi
    have q0 : (MachineState.getMem m3 (spOf R0 + 1312#64)).toNat = q := hq
    have q8 : (MachineState.getMem m3 (spOf R0 + 1312#64) + 8#64).toNat = q + 8 := by
      rw [toNat_add_ofNat (by omega), hq]
    have q16 : (MachineState.getMem m3 (spOf R0 + 1312#64) + 16#64).toNat = q + 16 := by
      rw [toNat_add_ofNat (by omega), hq]
    have q24 : (MachineState.getMem m3 (spOf R0 + 1312#64) + 24#64).toNat = q + 24 := by
      rw [toNat_add_ofNat (by omega), hq]
    have q32 : (MachineState.getMem m3 (spOf R0 + 1312#64) + 32#64).toNat = q + 32 := by
      rw [toNat_add_ofNat (by omega), hq]
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by simp only [q0, q8, q16, q24, q32]; omega,
        by simp only [q0, q8, q16, q24, q32]; omega⟩)
    | (simp only [q0, q8, q16, q24, q32]; omega)
    | exact hw.noCodeAt_of_code (by simp only [MachineState.code_setMem, hret3_17]) (inWindow_iff.2 (.inl
        ⟨by simp only [q0, q8, q16, q24, q32]; omega, by simp only [q0, q8, q16, q24, q32]; omega⟩)) (by decide)
  -- the form's init: `Bk 0`
  have hsl := V.lim
  have hst := env.stat_le_stack
  have tne : ∀ c, c < 0x5d0 → ∀ x : Word, x.toNat + 8 ≤ env.alloc.top → x ≠ spOf R0 + BitVec.ofNat 64 c :=
    fun c hc x hx => Tactic.ne_of_toNat (by rw [V.frame_toNat hc]; omega)
  have rt0 : (m.setMem (spOf R0 + 408#64) (regs .x13)).getMem
      (m.getMem (spOf R0 + 376#64) + BitVec.ofNat 64 (16 * j)) = (Model.limbs (S.tsel.getD j 0)).1 := by
    rw [MachineState.getMem_setMem_ne (tne 408 (by decide) _ (by omega)), List.getD_eq_getElem _ _ hts]
    simpa [GenF.Layouts.E.c0] using hes.1
  have rt1 : (((m.setMem (spOf R0 + 408#64) (regs .x13)).setMem (spOf R0 + 424#64)
      ((m.setMem (spOf R0 + 408#64) (regs .x13)).getMem
        (m.getMem (spOf R0 + 376#64) + BitVec.ofNat 64 (16 * j)))).getMem
      (m.getMem (spOf R0 + 376#64) + BitVec.ofNat 64 (16 * j) + 8#64)) = (Model.limbs (S.tsel.getD j 0)).2 := by
    have e8 : (m.getMem (spOf R0 + 376#64) + BitVec.ofNat 64 (16 * j) + 8#64).toNat =
        (m.getMem (spOf R0 + 376#64) + BitVec.ofNat 64 (16 * j)).toNat + 8 := toNat_add_ofNat (by omega)
    rw [MachineState.getMem_setMem_ne (tne 424 (by decide) _ (by omega)),
      MachineState.getMem_setMem_ne (tne 408 (by decide) _ (by omega)), List.getD_eq_getElem _ _ hts]
    simpa [GenF.Layouts.E.c1] using hes.2
  obtain ⟨-, -, -, -, -, -, -, ⟨rb, rbm, rba, rbs⟩⟩ := in_row hA hw h.forms hsj hol
  obtain ⟨-, rbt, -⟩ := allocAt_block hA (h.forms.forms.2.1 rb rbm)
  have rrow : (m.setMem (spOf R0 + 408#64) (regs .x13)).getMem
      (m.getMem (spOf R0 + 944#64) + BitVec.ofNat 64 (24 * b.owner) + 8#64) =
      m.getMem (m.getMem (spOf R0 + 944#64) + BitVec.ofNat 64 (24 * b.owner) + 8#64) := by
    have e8 : (m.getMem (spOf R0 + 944#64) + BitVec.ofNat 64 (24 * b.owner) + 8#64).toNat =
        (m.getMem (spOf R0 + 944#64) + BitVec.ofNat 64 (24 * b.owner)).toNat + 8 := toNat_add_ofNat (by
      simp only [Hole.stop] at rbs rbt; omega)
    simp only [Hole.stop] at rbs rbt
    exact MachineState.getMem_setMem_ne (tne 408 (by decide) _ (by omega))
  exact hk _ _ _ _ b (Vx.in_init V h hb hol hA hw hbud rt0 rt1 hret3_14 hN2 hq (Tactic.rf_get_x2 ..)
    (Tactic.rf_get_x8 ..) ((Tactic.rf_get_x9 ..).trans rrow) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
    (Tactic.rf_get_x25 ..) ((Tactic.rf_get_x26 ..).trans hR_4.symm) ((Tactic.rf_get_x27 ..).trans hR_5.symm))
    (by simp only [MachineState.code_setMem, hret3_17]; exact hcd)

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn.Vx.in_head' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Vx.in_head

end Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn
