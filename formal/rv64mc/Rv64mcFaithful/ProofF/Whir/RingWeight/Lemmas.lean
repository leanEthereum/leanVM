/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.Lemmas

  **What the parts of `RingWeight::evaluate` share**: the numbers every part reads off `Hyp` (`SpOk`), the frame's
  slots as numbers (`at_toNat`, `at_inj`), and the cuts kept by stores into the iteration's temporaries
  (`keep_inner`, `keep_cur`).

  ## Main definitions

  * `Stash`, `SpOk`, `TmpW`

  ## Main results

  * `hyp_spOk`, `at_toNat`, `at_inj`, `slot_step`, `bf_top`, `elist_keep`, `inner_len`, `innerP_snoc`, `keep_inner`,
    `keep_cur`
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Parts
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mc.TacticH.SymTH
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Shared.Contracts (EListAtH)
open Rv64mc.GenF.Verifier.RingSwitch.RingWeight.Evaluate (Link tmpl)

/-- Facts an executor run does not read, kept out of its closers' context. -/
@[irreducible] def Stash (p : Prop) : Prop := p

theorem Stash.mk {p : Prop} (h : p) : Stash p := by unfold Stash; exact h

theorem Stash.out {p : Prop} (h : Stash p) : p := by unfold Stash at h; exact h

/-- **The numbers of a call**: the frame below the entry's `sp = top`, in the stack window, above the stack limit. -/
def SpOk (X : Ctx) (top : Word) : Prop :=
  X.env.stackLimit.toNat + 0x180 ≤ top.toNat ∧ X.sp.toNat + 0x180 = top.toNat ∧ X.regs .x2 = top ∧
    WinFacts X.env top

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

theorem hyp_spOk {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} (h : Hyp env p i L n need X Q ret top) :
    SpOk X top := by
  obtain ⟨hXe, F, hE, -⟩ := h
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hroom := F.room
  have hwf := F.win.winFacts
  unfold WinFacts at hwf
  subst hXe
  refine ⟨by omega, ?_, hx2, F.win.winFacts⟩
  unfold Ctx.sp; rw [hx2, toNat_neg (k := 0x180) rfl (by omega)]; omega

theorem at_toNat {X : Ctx} {top : Word} (hs : SpOk X top) {o : Nat} (ho : o < 0x180) :
    (X.at_ o).toNat = X.sp.toNat + o := by
  have := hs.2.1; have := top.isLt
  exact toNat_add_ofNat (by omega)

theorem at_inj {X : Ctx} {top : Word} (hs : SpOk X top) {o o' : Nat} (ho : o < 0x180) (ho' : o' < 0x180)
    (h : X.at_ o = X.at_ o') : o = o' := by
  have := congrArg BitVec.toNat h
  rw [at_toNat hs ho, at_toNat hs ho'] at this
  omega

/-- **Stores into the frame's slots from `lo` to `hi`.** -/
def TmpW (X : Ctx) (lo hi : Nat) (a : Word) : Prop := ∃ o, lo ≤ o ∧ o < hi ∧ a = X.at_ o

theorem tmpW_at {X : Ctx} {lo hi o : Nat} (h1 : lo ≤ o) (h2 : o < hi) : TmpW X lo hi (X.at_ o) := ⟨o, h1, h2, rfl⟩

/-- A slot in the frame is in the stack, below the entry's `sp`. -/
theorem tmpW_stack {X : Ctx} {top : Word} (hs : SpOk X top) {lo hi : Nat} (hh : hi ≤ 0x180) {a : Word}
    (h : TmpW X lo hi a) : X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat := by
  obtain ⟨o, -, h2, rfl⟩ := h
  rw [at_toNat hs (by omega)]
  have := hs.1; have := hs.2.1
  omega

/-- A slot outside `[lo, hi)` is kept. -/
theorem tmpW_slot {X : Ctx} {top : Word} (hs : SpOk X top) {lo hi : Nat} (hh : hi ≤ 0x180) {M M' : MachineState}
    (hW : FrameW (TmpW X lo hi) M M') {o : Nat} (ho : o < 0x180) (hn : o < lo ∨ hi ≤ o) :
    M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
  hW _ fun ⟨o', h1, h2, he⟩ => by have := at_inj hs ho (by omega) he; omega

/-- A frame slot is outside a callee's write set at `sp`. -/
theorem slot_step {X : Ctx} {top : Word} (hs : SpOk X top) {lv : List Hole} {o : Nat} (ho : o < 0x180) :
    ¬ StepW X.env lv X.sp (X.at_ o) := by
  have h1 := at_toNat hs ho
  have hwf := hs.2.2.2
  unfold WinFacts at hwf
  have := hs.2.1
  have := hs.1
  rintro (⟨-, h⟩ | h | ⟨h2, h3⟩ | ⟨h2, h3, -⟩)
  · omega
  · exact h
  · omega
  · omega

/-- `buf`'s block lies in the heap. -/
theorem bf_top {X : Ctx} {M : MachineState} {bB : List Hole} (hB : Bf X M bB) (hn : 0 < X.n) :
    X.env.alloc.bottom ≤ (M.getMem (X.at_ 0x8)).toNat ∧
      (M.getMem (X.at_ 0x8)).toNat + GenF.Layouts.E.byteSize * X.n ≤ X.env.alloc.top ∧
      (M.getMem (X.at_ 0x8)).toNat % 8 = 0 := by
  obtain ⟨hbuf, -, -, -, -, h, lv, hA, hperm, -, -⟩ := hB
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0; omega
  have hb := hA.1.2.2.1.block b (hperm.symm.subset (by simp))
  have hle := le_alignSize (GenF.Layouts.E.byteSize * X.n)
  have hbot := hA.1.1
  have htop := hA.1.2.1
  simp only [Hole.stop] at hb
  omega

/-- An `EListAtH` read through a memory that keeps its bytes. -/
theorem elist_keep {M M' : MachineState} {ptr : Word} {es : List (Word × Word)} (h : EListAtH M ptr es)
    (hk : ∀ a : Word, ptr.toNat ≤ a.toNat → a.toNat < ptr.toNat + GenF.Layouts.E.byteSize * es.length →
      M'.getMem a = M.getMem a) : EListAtH M' ptr es := by
  obtain ⟨hb, he⟩ := h
  refine ⟨hb, fun k hk' => ?_⟩
  obtain ⟨e0, e1⟩ := he k hk'
  have hk16 : GenF.Layouts.E.byteSize * k + 16 ≤ GenF.Layouts.E.byteSize * es.length := by
    simp only [GenF.Layouts.E.byteSize]; omega
  have ea : (ptr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k)).toNat =
      ptr.toNat + GenF.Layouts.E.byteSize * k := toNat_add_ofNat (by omega)
  have e8 : (ptr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) + 8#64).toNat =
      ptr.toNat + GenF.Layouts.E.byteSize * k + 8 := by rw [toNat_add_ofNat (by omega), ea]
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero] at e0 e1 ⊢
  exact ⟨by rw [hk _ (by omega) (by omega)]; exact e0, by rw [hk _ (by omega) (by omega)]; exact e1⟩

/-! ## The Model's lengths -/

theorem inner_len : ∀ (q : E) (vs cs : List E), (Model.ringWeightInner q vs cs).2.length = vs.length
  | _, _ :: vs, _ :: cs => by simp [Model.ringWeightInner, inner_len _ vs cs]
  | _, [], _ => by simp [Model.ringWeightInner]
  | _, _ :: _, [] => by simp [Model.ringWeightInner]

/-- The inner loop over one more coordinate. -/
theorem innerP_snoc : ∀ (q : E) (vs cs : List E) (v c : E), vs.length = cs.length →
    Model.ringWeightInner q (vs ++ [v]) (cs ++ [c]) =
      ((Model.ringWeightInner q vs cs).1 * (1 + v + c), (Model.ringWeightInner q vs cs).2 ++ [Model.squareE v])
  | _, [], [], _, _, _ => rfl
  | _, _ :: vs, _ :: cs, v, c, h => by
    simp only [List.cons_append, Model.ringWeightInner]
    rw [innerP_snoc _ vs cs v c (by simpa using h)]
  | _, [], _ :: _, _, _, h => by simp at h
  | _, _ :: _, [], _, _, h => by simp at h

theorem passes_len (X : Ctx) (k : Nat) : (X.passes k).2.length = X.n := by
  unfold Ctx.passes
  generalize X.w.coefficients.take k = cs
  suffices ∀ a : E × List E, (cs.foldl (Model.ringWeightPass X.x) a).2.length = a.2.length from this _
  induction cs with
  | nil => intro a; rfl
  | cons c cs ih => intro a; rw [List.foldl_cons, ih]; simp [Model.ringWeightPass, inner_len]

theorem frobAt_len (X : Ctx) (k j : Nat) : (X.frobAt k j).length = X.n := by
  simp only [Ctx.frobAt, Ctx.innerAt, List.length_append, inner_len, List.length_take, List.length_drop,
    passes_len]
  omega

/-- **`Fr` and `Ks` kept by stores into the frame's slots from `lo ≥ 0x80` to `hi ≤ 0xc0`** (the iteration's
temporaries and cursors). -/
theorem keep_inner {X : Ctx} {top : Word} (hs : SpOk X top) {lo hi k j : Nat} (hlo : 0x80 ≤ lo) (hhi : hi ≤ 0xc0)
    {r r' : Reg → Word} {M M' : MachineState} (hFr : Fr X r M) (hK : Ks X k j M) (hW : FrameW (TmpW X lo hi) M M')
    (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) : Fr X r' M' ∧ Ks X k j M' := by
  have sl : ∀ o, o < 0x180 → (o < 0x80 ∨ 0xc0 ≤ o) → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho hn =>
    tmpW_slot hs (by omega) hW ho (by omega)
  have hst : ∀ a, TmpW X lo hi a → X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat := fun a ha =>
    tmpW_stack hs (by omega) ha
  have hwf := hs.2.2.2
  unfold WinFacts at hwf
  have hlay := X.env.layout
  have low : ∀ a : Word, a.toNat < X.env.stackLimit.toNat → M'.getMem a = M.getMem a := fun a ha =>
    hW a fun hw => by have := (hst a hw).1; omega
  have slk : ∀ {o : Nat} {v : Word}, o < 0x180 → (o < 0x80 ∨ 0xc0 ≤ o) → M.getMem (X.at_ o) = v →
      M'.getMem (X.at_ o) = v := fun ho hn h => (sl _ ho hn).trans h
  obtain ⟨f2, f1, f8, f9, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, fW, fS, fC⟩ := hFr
  have fW' : FrameW X.Wr X.m M' := fW.trans hW fun a ha => by
    have := hst a ha; refine .inl ?_; rw [hs.2.2.1]; omega
  have fS' := X.env.static_frameW fS hW fun a ha => .inr (by have := hst a ha; omega)
  refine ⟨⟨h2, slk (by norm_num) (by norm_num) f1, slk (by norm_num) (by norm_num) f8,
    slk (by norm_num) (by norm_num) f9, slk (by norm_num) (by norm_num) f18, slk (by norm_num) (by norm_num) f19,
    slk (by norm_num) (by norm_num) f20, slk (by norm_num) (by norm_num) f21, slk (by norm_num) (by norm_num) f22,
    slk (by norm_num) (by norm_num) f23, slk (by norm_num) (by norm_num) f24, slk (by norm_num) (by norm_num) f25,
    slk (by norm_num) (by norm_num) f26, slk (by norm_num) (by norm_num) f27, fW', fS', by rw [hc, fC]⟩, ?_⟩
  obtain ⟨hl, hn, hk, hj, ⟨bB, hB⟩, hE, k28, k30, k38, k60, k48, k40, k50, k58, k68, k70, k78, kc0, kc8, kd0, kd8,
    ke0, ke8, kf0⟩ := hK
  have ht := (bf_top hB hn).2.1
  have h8 := sl 0x8 (by norm_num) (by norm_num)
  obtain ⟨hbuf, hb64, b10, b18, b20, h, lv, hA, hperm, hfr, hhi⟩ := hB
  refine ⟨hl, hn, hk, hj, ⟨bB, by rw [h8]; exact hbuf, by rw [h8]; exact hb64, slk (by norm_num) (by norm_num) b10,
    slk (by norm_num) (by norm_num) b18, slk (by norm_num) (by norm_num) b20, h, lv,
    allocAt_keep hA hW fun a ha => by have := hst a ha; constructor <;> omega, hperm, hfr, hhi⟩, ?_,
    by rw [h8]; exact slk (by norm_num) (by norm_num) k28, slk (by norm_num) (by norm_num) k30,
    slk (by norm_num) (by norm_num) k38, slk (by norm_num) (by norm_num) k60, slk (by norm_num) (by norm_num) k48,
    slk (by norm_num) (by norm_num) k40, slk (by norm_num) (by norm_num) k50, slk (by norm_num) (by norm_num) k58,
    slk (by norm_num) (by norm_num) k68, slk (by norm_num) (by norm_num) k70, slk (by norm_num) (by norm_num) k78,
    slk (by norm_num) (by norm_num) kc0, slk (by norm_num) (by norm_num) kc8, slk (by norm_num) (by norm_num) kd0,
    slk (by norm_num) (by norm_num) kd8, slk (by norm_num) (by norm_num) ke0, slk (by norm_num) (by norm_num) ke8,
    slk (by norm_num) (by norm_num) kf0⟩
  rw [h8]
  refine elist_keep hE fun a h1 h2 => low a ?_
  rw [List.length_map, frobAt_len] at h2
  omega

/-- **`Cur` kept by stores into the slots from `lo ≥ 0x80` to `hi ≤ 0xa0`.** -/
theorem keep_cur {X : Ctx} {top : Word} (hs : SpOk X top) {lo hi k j : Nat} (hlo : 0x80 ≤ lo) (hhi : hi ≤ 0xa0)
    {M M' : MachineState} (hC : Cur X k j M) (hW : FrameW (TmpW X lo hi) M M') : Cur X k j M' := by
  have sl : ∀ o, o < 0x180 → (o < 0x80 ∨ 0xa0 ≤ o) → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho hn =>
    tmpW_slot hs (by omega) hW ho (by omega)
  obtain ⟨ca8, cb8, ca0, cb0⟩ := hC
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sl 0xa8 (by norm_num) (by norm_num)]; exact ca8
  · rw [sl 0xb8 (by norm_num) (by norm_num), sl 0x8 (by norm_num) (by norm_num)]; exact cb8
  · rw [sl 0xa0 (by norm_num) (by norm_num)]; exact ca0
  · rw [sl 0xb0 (by norm_num) (by norm_num)]; exact cb0

/-! ## Bit facts of the inlined products -/

/-- A right shift drops the low bit `ONE` sets. -/
theorem shr_xor1 (w : Word) {k : Nat} (hk : 0 < k) : w >>> k = (w ^^^ 1#64) >>> k := by
  have : (1#64 : Word) >>> k = 0#64 := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega)))
  rw [BitVec.ushiftRight_xor_distrib, this, BitVec.xor_zero]

/-- A mask without bit 0 drops the low bit `ONE` sets. -/
theorem and_xor1 (w m : Word) (hm : m.getLsbD 0 = false) : w &&& m = (w ^^^ 1#64) &&& m := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  by_cases h : i = 0
  · subst h; simp [BitVec.getLsbD_eq_getElem] at hm; simp [hm]
  · simp [h]

/-- **An interior cut's first two parts** from the previous cut's, by `keep_inner`. -/
theorem fk_intro {X : Ctx} {top : Word} (hs : SpOk X top) {lo hi k j : Nat} (hlo : 0x80 ≤ lo) (hhi : hi ≤ 0xc0)
    {r r' : Reg → Word} {M M' : MachineState} {P : Prop} (hFr : Fr X r M) (hK : Ks X k j M)
    (hW : FrameW (TmpW X lo hi) M M') (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) (hP : P) :
    Fr X r' M' ∧ Ks X k j M' ∧ P :=
  ⟨(keep_inner hs hlo hhi hFr hK hW hc h2).1, (keep_inner hs hlo hhi hFr hK hW hc h2).2, hP⟩

/-- **`FrameW (TmpW …)` of a chain of stores into the frame's slots.** -/
macro "tmpw" : tactic => `(tactic| (
  repeat (first
    | exact FrameW.refl _ _
    | refine FrameW.setMem ?_ (tmpW_at (by norm_num) (by norm_num)))))

/-- **The masks of `Ks`**, at the addresses the executor reads. -/
theorem ks_masks {X : Ctx} {k j : Nat} {M : MachineState} (hK : Ks X k j M) :
    M.getMem (X.sp + 88#64) = 0x55555555#64 ∧ M.getMem (X.sp + 104#64) = 0xffffffff#64 ∧
      M.getMem (X.sp + 112#64) = 0x0000ffff0000ffff#64 ∧ M.getMem (X.sp + 120#64) = 0x00ff00ff00ff00ff#64 ∧
      M.getMem (X.sp + 192#64) = 0xff000000#64 ∧ M.getMem (X.sp + 200#64) = 0x0f0f0f0f0f0f0f0f#64 ∧
      M.getMem (X.sp + 208#64) = 0x1111111111111111#64 ∧ M.getMem (X.sp + 216#64) = 0x4444444444444444#64 ∧
      M.getMem (X.sp + 224#64) = 0x8888888888888888#64 ∧ M.getMem (X.sp + 232#64) = 0xff00#64 ∧
      M.getMem (X.sp + 240#64) = 0x2222222222222222#64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, k58, k68, k70, k78, kc0, kc8, kd0, kd8, ke0, ke8, kf0⟩ := hK
  exact ⟨k58, k68, k70, k78, kc0, kc8, kd0, kd8, ke0, ke8, kf0⟩

/-! ## The values an iteration reads -/

/-- The entry's facts of the point `x` and of the stack. -/
theorem entry_pre {X : Ctx} {need : Nat} {ret top : Word} (hE : Entry X need ret top) :
    RingEvalPre X.env X.w X.x X.live X.τ X.regs X.m ∧ HeapPre X.env.alloc X.live [] X.τ X.m :=
  ⟨hE.1.2.2.2.1.1.2, hE.1.2.2.2.1.2⟩

/-- **The point's coordinate `j`**, kept since the entry. -/
theorem x_val {X : Ctx} {need : Nat} {ret top : Word} {r : Reg → Word} {M : MachineState} (hE : Entry X need ret top)
    (hFr : Fr X r M) {j : Nat} (hj : j < X.x.length) :
    EAtH M (X.xp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j)) (Model.limbs (X.chAt j)) := by
  obtain ⟨⟨-, -, -, ⟨-, ⟨hb, hx⟩, -⟩, hK⟩, -⟩ := entry_pre hE
  have hl : j < (X.x.map Model.limbs).length := by simpa using hj
  have e := hx j hl
  simp only [List.getElem_map] at e
  have hc : X.chAt j = X.x[j] := by simp [Ctx.chAt, List.getD_eq_getElem?_getD, hj]
  rw [hc]
  unfold Ctx.xp at *
  have fW := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ea : (X.regs .x11 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j)).toNat =
      (X.regs .x11).toNat + GenF.Layouts.E.byteSize * j := by
    simp only [List.length_map] at hb
    exact toNat_add_ofNat (by simp only [GenF.Layouts.E.byteSize] at hb ⊢; omega)
  have keep : ∀ a : Word, (X.regs .x11).toNat ≤ a.toNat →
      a.toNat < (X.regs .x11).toNat + GenF.Layouts.E.byteSize * X.x.length →
      M.getMem a = X.m.getMem a := fun a h1 h2 => fW a (hK a h1 h2)
  simp only [List.length_map] at hb
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero] at e ⊢
  have e8 : (X.regs .x11 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) + 8#64).toNat =
      (X.regs .x11).toNat + GenF.Layouts.E.byteSize * j + 8 := by
    rw [toNat_add_ofNat (by simp only [GenF.Layouts.E.byteSize] at hb ea ⊢; omega), ea]
  have hj16 : GenF.Layouts.E.byteSize * j + 16 ≤ GenF.Layouts.E.byteSize * X.x.length := by
    simp only [GenF.Layouts.E.byteSize]; omega
  exact ⟨by rw [keep _ (by omega) (by omega)]; exact e.1, by rw [keep _ (by omega) (by omega)]; exact e.2⟩

theorem frobAt_get {X : Ctx} {k j : Nat} (hj : j < X.n) :
    (X.frobAt k j)[j]'(by rw [frobAt_len]; exact hj) = X.valAt k j := by
  have h1 : (X.innerAt k j).2.length = j := by
    simp only [Ctx.innerAt, inner_len, List.length_take, passes_len]; omega
  simp only [Ctx.frobAt]
  rw [List.getElem_append_right (by omega)]
  simp only [h1, Nat.sub_self, List.getElem_drop, Nat.add_zero, Ctx.valAt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [passes_len]; exact hj)]
  rfl

/-- **The point's bytes lie in a window**, 8-aligned. -/
theorem x_win {X : Ctx} {need : Nat} {ret top : Word} (hE : Entry X need ret top) (hl : X.x.length = X.n)
    (hn : 0 < X.n) : X.xp.toNat % 8 = 0 ∧ ((0x10000000 ≤ X.xp.toNat ∧ X.xp.toNat + 16 * X.n ≤ 0x78000000) ∨
      (0xa0000000 ≤ X.xp.toNat ∧ X.xp.toNat + 16 * X.n ≤ 0xc0000000)) ∧
      (X.xp.toNat + 16 * X.n ≤ X.env.stackLimit.toNat ∨ top.toNat ≤ X.xp.toNat) := by
  obtain ⟨⟨-, -, -, ⟨-, ⟨-, -⟩, hx3⟩, -⟩, -⟩ := entry_pre hE
  have hx2 : X.regs .x2 = top := hE.1.1.2
  unfold Ctx.xp
  rcases hx3 with h0 | ⟨ha, hw, hs⟩
  · rw [h0] at hl; simp at hl; omega
  · rw [hl] at hw hs; rw [hx2] at hs
    exact ⟨ha, by simpa [inWindow_iff, GenF.Layouts.E.byteSize] using hw, by
      simpa [GenF.Layouts.E.byteSize] using hs⟩

/-- **`frobenius[j]`** in `buf`. -/
theorem buf_val {X : Ctx} {k j : Nat} {M : MachineState} (hK : Ks X k j M) :
    EAtH M (M.getMem (X.at_ 0x8) + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j)) (Model.limbs (X.valAt k j)) := by
  obtain ⟨-, -, -, hj, -, ⟨-, he⟩, -⟩ := hK
  have hl : j < ((X.frobAt k j).map Model.limbs).length := by simpa [frobAt_len] using hj
  have e := he j hl
  simp only [List.getElem_map, frobAt_get hj] at e
  exact e

/-- A cursor `q + (8 + m)` as the executor reads it: the element at `q + m`, its second word at `+ 8`. -/
theorem off8 (q : Word) (m : Nat) : q + BitVec.ofNat 64 (8 + m) = q + BitVec.ofNat 64 m + 8#64 := by
  rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 8), ← BitVec.add_assoc]

/-- **`ONE + value + challenge`'s limbs.** -/
theorem sAt_limbs (X : Ctx) (k j : Nat) :
    Model.limbs (X.sAt k j) = (1#64 ^^^ e0 (X.valAt k j) ^^^ e0 (X.chAt j), e1 (X.valAt k j) ^^^ e1 (X.chAt j)) := by
  rw [Ctx.sAt, ← Model.eAdd_eq, ← Model.eAdd_eq, Model.limbs_one]
  simp [Model.eAdd, Model.eOne]

end Rv64mc.ProofF.Whir.RingWeight
