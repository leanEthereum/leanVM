/-
  Rv64mcFaithful.ProofF.Bus.FromElemForm

  **`<Form as SpecFromElem>::from_elem` meets `FromElemFormC`** (wave B2), over any program holding its template, on
  the image's allocator; and at the faithful image (`total_image`).

  The run: thirteen saves, the inlined `allocate_first_fit` of 72 bytes into `sp + 0x30` (`AffSpecT.site`, `halt` on
  `Err`, ruled out where there is `Room`), `used` raised, then the element's length, `0` by `FormAtH` (the branch for
  a nonzero length is dead: the allocation keeps the element, which lies on the caller's stack). The `Ok` path stops at
  label 166 and hands `tail` the facts there as hypotheses (the block's pointer `Qv` with its bounds from `AllocNew`, so
  that the executor separates the block's nine stores from the stack's words by `omega`; the saves; the element's
  words); then two empty forms, the element moved into the third, the header at `a0`, the restores and the return.

  ## Main results

  * `tail`: from label 166 to the return
  * `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Bus.FromElemForm.Defs
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.BytecodeNew.Cut
import Rv64mc.GenF.Tmpl.Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal
import Rv64mc.TacticH.SymTH
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mc.GenF.Link.Alloc.Vec
import Rv64mc.GenF.Needs
namespace Rv64mc.ProofF.Bus.FromElemForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts keepA_out)
open Rv64mc.GenF.Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal (Link tmpl)

/-- A bound on a word's `toNat`, its sums unfolded. -/
local macro "wnum" : tactic => `(tactic| ((try simp only [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- **The thirteen saves** in the frame below `top`: `ra`, then `s0` to `s11`. -/
def Sv (top ret : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    M.getMem (top + 18446744073709551560#64) = regs .x21 ∧ M.getMem (top + 18446744073709551552#64) = regs .x22 ∧
    M.getMem (top + 18446744073709551544#64) = regs .x23 ∧ M.getMem (top + 18446744073709551536#64) = regs .x24 ∧
    M.getMem (top + 18446744073709551528#64) = regs .x25 ∧ M.getMem (top + 18446744073709551520#64) = regs .x26 ∧
    M.getMem (top + 18446744073709551512#64) = regs .x27

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat}

set_option maxHeartbeats 900000 in -- one executor run: 31 instructions, then the frame and the heap post
set_option rv_sym.heap true in
/-- **From label 166 to the return**: the block `Qv` allocated and counted in `used`, the element of length `0`; two
empty forms, the element moved into the third, the header at `a0`, the restores; the contract's postcondition. -/
theorem tail (hp : p[i]? = some (tmpl L)) (_hL : L.WF p) {be live : List Hole} {τ : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ (fromElemFormP regs m)
        (FromElemFormPost be live [] τ regs m r' m') m') (HeapW env live [] FromElemFormOut) ret top regs m r' m' →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hw : WindowsH env top m) (hstk : env.stackLimit.toNat + 176 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hx2 : regs .x2 = top)
    (h10a : top.toNat ≤ (regs .x10).toNat) (h10b : (regs .x10).toNat + 24 ≤ 0xc0000000)
    (h11a : top.toNat ≤ (regs .x11).toNat) (h11b : (regs .x11).toNat + 24 ≤ 0xc0000000)
    (h10c : (regs .x10).toNat % 8 = 0) (h11c : (regs .x11).toNat % 8 = 0)
    (hfa : FormAtH m (regs .x11) {} be) {g g' : LHeap} {q : Nat} {R : Reg → Word} {M : MachineState} {Qv : Word}
    (hD : AllocNew env g live τ (72#64).toNat (8#64).toNat q g' M) (hq : Qv.toNat = q)
    (hf : FrameW (HeapW env live [] FromElemFormOut regs m) m M) (hst : env.Static M) (hc : M.code = m.code)
    (hsv : Sv top ret regs M) (e0 : M.getMem (regs .x11) = m.getMem (regs .x11))
    (e8 : M.getMem (regs .x11 + 8#64) = m.getMem (regs .x11 + 8#64)) (e16 : M.getMem (regs .x11 + 16#64) = 0#64)
    (h2 : R .x2 = top + 18446744073709551440#64) (h8 : R .x8 = regs .x10) (h9 : R .x9 = regs .x11)
    (h23 : R .x23 = Qv) (h24 : R .x24 = 0#64) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 332, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  obtain ⟨-, -, -, -, -, -, -, -, wf9, -⟩ := hw.winFacts
  have h72 : alignSize (72#64).toNat = 72 := by norm_num [alignSize, alignUp, minSize]
  have hqlo := hD.lo
  have hqhi : q + 72 ≤ env.alloc.top := hD.hi
  have hq8 := hD.al8
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27⟩ := hsv
  have hOut : ∀ a : Word, (regs .x10).toNat ≤ a.toNat → a.toNat < (regs .x10).toNat + 24 →
      HeapW env live [] FromElemFormOut regs m a := fun a h1 h2 => .inr (.inl ⟨h1, h2⟩)
  have hWq : ∀ a : Word, q ≤ a.toNat → a.toNat < q + 72 → HeapW env live [] FromElemFormOut regs m a :=
    fun a h1 h2 => StepW.heapW (hD.stepW (sp := top) ⟨h1, by simp only [Hole.stop, h72]; omega⟩)
      (fun b hb _ => hb) (by rw [hx2])
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h23 h24)))
  rv_introT hR
  rv_symTH hp with [_hL]
  -- the frame
  · change FrameW (HeapW env live [] FromElemFormOut regs m) m _
    iterate 12 refine FrameW.setMem ?_ ?_
    · exact hf
    all_goals first
      | exact hWq _ (by wnum) (by wnum)
      | exact hOut _ (by wnum) (by wnum)
  -- the post
  · refine AllocNew.heapPost (hD.keep (W := fun a => (q ≤ a.toNat ∧ a.toNat < q + 72) ∨
        ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24)) ?_ fun a ha => ?_) []
      ⟨_, rfl, hD.fresh, ?_, ?_, ?_⟩
    · iterate 12 refine FrameW.setMem ?_ ?_
      · exact FrameW.refl _ _
      all_goals first
        | exact .inl ⟨by wnum, by wnum⟩
        | exact .inr ⟨by wnum, by wnum⟩
    · rcases ha with h | h
      · exact hD.keepA ⟨h.1, by simp only [Hole.stop, h72]; omega⟩
      · exact keepA_out hD.mem.1 ⟨by omega, by omega⟩
    -- the element's words, kept from the entry
    obtain ⟨c0, p0, buf0, ebs0, hc0, hp0, -, -, hclt, hpb, hbuf, hebs, -, hbs⟩ := hfa
    · refine ⟨3, Qv, [⟨q, alignSize (72#64).toNat⟩], [[], [], be], ?_, ?_, ?_, by simp, by decide,
        by simp only [GenF.Layouts.Form.byteSize]; omega,
        .inr ⟨by decide, ⟨q, alignSize (72#64).toNat⟩, rfl, hq.symm, rfl⟩, rfl, ?_, by simp⟩
      · simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]
        rv_mem
        rfl
      · rv_mem
        rfl
      · rv_mem
        rfl
      · intro k hk _
        simp only [List.length_replicate] at hk
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · refine ⟨0, 8#64, [], [], ?_, ?_, ?_, le_refl _, by decide, by decide, .inl ⟨rfl, rfl⟩, rfl,
            fun j h => absurd h (by simp), rfl⟩
          all_goals simp only [GenF.Layouts.Form.byteSize, Nat.reduceMul, GenF.Layouts.Form.terms,
            GenF.Layouts.Vec.cap, BitVec.add_zero]
          all_goals rv_mem
          all_goals rfl
        · refine ⟨0, 8#64, [], [], ?_, ?_, ?_, le_refl _, by decide, by decide, .inl ⟨rfl, rfl⟩, rfl,
            fun j h => absurd h (by simp), rfl⟩
          all_goals simp only [GenF.Layouts.Form.byteSize, Nat.reduceMul, GenF.Layouts.Form.terms,
            GenF.Layouts.Vec.cap, BitVec.add_zero]
          all_goals rv_mem
          all_goals rfl
        · refine ⟨c0, p0, buf0, [], ?_, ?_, ?_, Nat.zero_le _, hclt, hpb, hbuf, rfl,
            fun j h => absurd h (by simp), by rw [hbs, List.length_eq_zero_iff.1 hebs]; rfl⟩
          all_goals simp only [GenF.Layouts.Form.byteSize, Nat.reduceMul, GenF.Layouts.Form.terms,
            GenF.Layouts.Vec.cap, BitVec.add_zero]
          all_goals rv_mem
          · rw [e0]; simpa using hc0
          · rw [e8]; simpa using hp0
          · exact e16
    · simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]
      rv_mem
      rfl
    · intro j hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      all_goals simp (disch := (apply Tactic.ne_of_toNat; wnum)) only [GenF.Layouts.Form.byteSize, Nat.reduceMul,
        GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, BitVec.add_zero, Nat.reduceAdd,
        MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]
      · rfl
      · rfl
      · exact e0

set_option maxHeartbeats 520000 in -- one executor run: 34 instructions, 1 inlined allocation, then the facts at 166
set_option rv_sym.heap true in
/-- **`from_elem::<Form>` meets `FromElemFormC`**, with its 176 bytes of frame. -/
theorem total (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (hn : 176 ≤ need) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) : FromElemFormC env p i need := by
  rintro be live own τ Q ret top rest regs m ⟨⟨⟨he1, he2⟩, hstk, hst, ⟨hpre, g, hA, -, hτ⟩, hal⟩, hw⟩
    hstop hk
  obtain ⟨rfl, h10a, h10b, h10c, h11a, h11b, h11c, -, hfa, -⟩ := hpre
  rw [he2] at h10a h11a
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  have hx2 : regs .x2 = top := he2
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have ha := hF.site hae (g := g) (lv := live) hτ eA
  have hA' := AllocAtS.intro hA
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  have e440 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have e488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have e496 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := toNat_neg rfl (by omega)
  have e504 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  have hR := And.intro he1 he2
  rv_introT hR
  rv_symTH hp stop [68, 332] with [hL] using [ha, hH]
  -- `Err`: no room
  · exact galloc_none_not_room hA.1 hτ ⟨1, rfl⟩
      (AffErr.of_eq hret1_16 (w := top + 18446744073709551496#64) (by rw [e496, e488]; omega)
        ‹MachineState.getMem m1 (top + 18446744073709551496#64) = 0#64›)
  -- the alloc's write set misses the caller's stack from `top - 104` up
  all_goals
    have nw : ∀ a : Word, top.toNat - 104 ≤ a.toNat → ¬(StepW env live (top + 18446744073709551440#64) a ∨
        a = top + 18446744073709551488#64 ∨ a = top + 18446744073709551488#64 + 8 ∨
        a = top + 18446744073709551488#64 + 16) := by
      rintro a h1 (h | h | h | h)
      · rcases h with h | h | h | h
        · rw [e440] at h; omega
        · exact h
        · omega
        · omega
      all_goals have := congrArg BitVec.toNat h
      · rw [e488] at this; omega
      all_goals rw [BitVec.toNat_add, e488] at this; simp at this; omega
  -- `Ok`, an empty element
  · obtain ⟨q, g', hNw⟩ :=
      AffNew.of_ne hret1_16 (w := top + 18446744073709551496#64) (by rw [e496, e488]; omega)
      ‹¬MachineState.getMem m1 (top + 18446744073709551496#64) = 0#64›
    have hsv := fun (c : Word) (h : 2 ^ 64 - 104 ≤ c.toNat) =>
      hret1_14 (top + c) (nw _ (by rw [toNat_neg (k := 2 ^ 64 - c.toNat) (by omega) (by omega)]; omega))
    have hSt : ∀ a : Word, env.stackLimit.toNat ≤ a.toNat → a.toNat < top.toNat →
        HeapW env live [] FromElemFormOut regs m a := fun a h1 h2 => .inl ⟨h1, by rw [hx2]; exact h2⟩
    have hSt' : ∀ c : Word, 2 ^ 64 - 104 ≤ c.toNat → HeapW env live [] FromElemFormOut regs m (top + c) :=
      fun c h => hSt _ (by rw [toNat_neg (k := 2 ^ 64 - c.toNat) (by omega) (by omega)]; omega)
        (by rw [toNat_neg (k := 2 ^ 64 - c.toNat) (by omega) (by omega)]; omega)
    refine tail hp hL hk hw (by omega) hal hx2 h10a h10b h11a h11b h10c h11c hfa
      (hNw.done (top + 18446744073709551504#64) (by rw [e504, e488]; omega))
      (hNw.ptr (top + 18446744073709551488#64) rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x23 ..)
      (by rw [Tactic.rf_get_x24]; exact ‹MachineState.getMem m1 (regs .x11 + 16#64) = 0#64›)
    -- the frame
    · refine FrameW.setMem ?_ (.inr (.inr (.inl ⟨by rw [eA], by rw [eA]; omega⟩)))
      refine FrameW.trans ?_ hret1_14 ?_
      · repeat' refine FrameW.setMem ?_ ?_
        · exact FrameW.refl _ _
        all_goals exact hSt' _ (by norm_num)
      · rintro a (h | rfl | rfl | rfl)
        · exact StepW.heapW h (fun b hb _ => hb) (by rw [hx2, e440]; omega)
        · exact hSt _ (by rw [e488]; omega) (by rw [e488]; omega)
        · rw [show top + 18446744073709551488#64 + 8 = top + 18446744073709551496#64 by rw [BitVec.add_assoc]; rfl]
          exact hSt _ (by rw [e496]; omega) (by rw [e496]; omega)
        · rw [show top + 18446744073709551488#64 + 16 = top + 18446744073709551504#64 by rw [BitVec.add_assoc]; rfl]
          exact hSt _ (by rw [e504]; omega) (by rw [e504]; omega)
    -- the static data, the code
    · exact EnvH.static_setMem hret1_15 (StepW.static_apart (StepW.static (lv := live) (sp := top) (by rw [eA])
        (by rw [eA]; omega)))
    · simp only [MachineState.code_setMem, hret1_17]
    -- the saves
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals rv_mem
      all_goals rw [hsv _ (by norm_num)]
      all_goals rv_mem
      all_goals rfl
    -- the element's words
    · rv_mem
      rw [hret1_14 _ (nw _ (by omega))]
      rv_mem
      rfl
    · rv_mem
      rw [hret1_14 _ (nw _ (by rw [toNat_add_ofNat (by omega)]; omega))]
      rv_mem
      rfl
    · rv_mem
      exact ‹MachineState.getMem m1 (regs .x11 + 16#64) = 0#64›
  -- the element's length is `0`
  · exfalso
    obtain ⟨-, -, -, -, -, -, hl0, -⟩ := hfa
    rw [show regs .x11 + BitVec.ofNat 64 GenF.Layouts.Form.terms + BitVec.ofNat 64 GenF.Layouts.Vec.len =
      regs .x11 + 16#64 by rw [BitVec.add_assoc]; rfl] at hl0
    refine ‹¬MachineState.getMem m1 (regs .x11 + 16#64) = 0#64› ?_
    rw [hret1_14 _ (nw _ (by rw [toNat_add_ofNat (by omega)]; omega))]
    rv_mem
    exact hl0

open MachineChecked.RiscV.Lift in
/-- **`from_elem::<Form>` of the faithful image meets `FromElemFormC`**, for every `need` at least its generated
need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal ≤ need) :
    FromElemFormC env (liftProg GenF.fns) GenF.Idx.Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal need :=
  total hae GenF.Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.tmpl_eq
    GenF.Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.wf rfl
    (by unfold GenF.Needs.Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal at hn; omega)
    (Alloc.AllocateFirstFit.total_image env) (Alloc.Halt.halt_image env)

end Rv64mc.ProofF.Bus.FromElemForm

/-- info: 'Rv64mc.ProofF.Bus.FromElemForm.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.FromElemForm.total

/--
info: 'Rv64mc.ProofF.Bus.FromElemForm.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.FromElemForm.total_image
