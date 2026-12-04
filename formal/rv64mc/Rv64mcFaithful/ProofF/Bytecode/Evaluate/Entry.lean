/-
  Rv64mcFaithful.ProofF.Bytecode.Evaluate.Entry

  **`Bytecode::evaluate`'s entry** (labels 0 to 93, 671 to 673): the saves and the size check (`entryA`; `Err` with
  nothing allocated), `eq_kernel` of the low coordinates (`entryB`) and of the high ones (`entryC`, both through
  `EqKernelC`), then `n = min(blocks.len, high.len)` and the frame's constants (`entryD`), to the outer head (`HO 0`)
  or, for `n = 0`, to the exit (`XC`). `hx_xc` turns the loops' exit (`HX`) into the exit's state.

  ## Main definitions

  * `C52`, `C68`, `C78`, `FBc`, `ExD`

  ## Main results

  * `entryA`, `entryB`, `entryC`, `entryD`, `hx_xc`
-/

import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Exit
import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Data
import Rv64mcFaithful.ProofF.Bus.FromElemForms.Basic
import Rv64mcFaithful.ProofF.Bus.Framework.Basic
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store
import Rv64mcFaithful.ProofF.Shared.Lemmas.MultilinearArgs
import Rv64mcFaithful.ProofF.Bus.BusLayout.Basic
import Rv64mcFaithful.ProofF.Multilinear.EqAbove.Cut

namespace Rv64mc.ProofF.Bytecode.Evaluate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Shared.Contracts (EqKernelC EqKernelPre EqKernelPost eqKernelP eqKernelD ESliceH)
open Rv64mc.ProofF.Bus.FromElemForms (Mm mem0)
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.ProofF.Bus.BusLayout (stop_le hi_le_of_postRel kept_notW)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.Evaluate (Link tmpl)

/-- **`Mm` survives a call** entered below the saves, writing its stack, `Out` below the saves, the static data and
the heap outside the blocks in use, and returning an allocator with `lv'` in use. -/
theorem Mm.call {env : EnvH} {live lv0 lv lv' : List Hole} {τ' τ'' : Nat} {top ret sp : Word}
    {regs : Reg → Word} {m M M' : MachineState} {Out : Word → Prop} {g' : LHeap}
    (h : Mm env live lv0 τ' top ret regs m M)
    (hx2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ lv)
    (hsp : sp.toNat ≤ top.toNat - 104)
    (hO : ∀ a, Out a → env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 104)
    (hf : FrameW (MayWriteH env.stackLimit env.alloc lv [] sp Out) M M') (hA : AllocAt env.alloc M' g' lv')
    (hhi : g'.list.hi ≤ τ'') (hs : env.Static M') (hc : M'.code = M.code) :
    Mm env live lv' τ'' top ret regs m M' := by
  obtain ⟨-, hFr, hSv, -, hWn, hcd⟩ := h
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  refine ⟨⟨g', hA, hhi⟩, fun y hy => ?_, fun y h1 h2 => ?_, hs, hWn.after (by rw [hc]), hc.trans hcd⟩
  · rw [hf y fun hw => ?_]
    · exact hFr y hy
    rcases hw with h | h | h | ⟨h1, h2, hp⟩
    · exact hy (.inl ⟨h.1, by rw [hx2]; omega⟩)
    · have := hO y h; exact hy (.inl ⟨this.1, by rw [hx2]; omega⟩)
    · exact hy (.inr (.inr (.inl h)))
    · exact hy (.inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, hbo, hm⟩ => hp ⟨b, hl b hb, by simp, hm⟩⟩)))
  · rw [hf y fun hw => ?_]
    · exact hSv y h1 h2
    rcases hw with h | h | h | ⟨h1, h2, hp⟩
    · omega
    · have := hO y h; omega
    · omega
    · omega

/-- **Label 26**: the size check passed, the slot's address stored, `a4 = min(len, 14)`. -/
def C52 (top : Word) (regs : Reg → Word) (bc : Model.BytecodeRust) (pt : List E) (r : Reg → Word) : Prop :=
  r .x2 = top + 18446744073709551152#64 ∧ r .x8 = regs .x11 ∧ r .x12 = regs .x12 ∧ r .x13 = regs .x13 ∧
    r .x14 = BitVec.ofNat 64 (lowLog pt.length) ∧ SizeOk bc pt.length

/-- A word at or above `sp` and outside `Out` is outside a call's write set. -/
theorem notW_stk {env : EnvH} {lv own : List Hole} {sp y : Word} {Out : Word → Prop}
    (f1 : env.alloc.heap + env.alloc.statSize ≤ env.stackLimit.toNat) (f3 : env.alloc.top ≤ env.stackLimit.toNat)
    (h1 : sp.toNat ≤ y.toNat) (h2 : env.stackLimit.toNat ≤ y.toNat) (hO : ¬ Out y) :
    ¬ MayWriteH env.stackLimit env.alloc lv own sp Out y := by
  rintro (h | h | h | h)
  · omega
  · exact hO h
  · omega
  · omega

/-- A block in use, in the heap, is outside a call's write set. -/
theorem notW_blk {env : EnvH} {lv : List Hole} {sp : Word} {Out : Word → Prop} {b : Hole}
    (f2 : env.alloc.heap + env.alloc.statSize ≤ env.alloc.bottom ∨ env.alloc.top ≤ env.alloc.heap)
    (f3 : env.alloc.top ≤ env.stackLimit.toNat) (hO : ∀ x, Out x → env.stackLimit.toNat ≤ x.toNat)
    (hb : b ∈ lv)
    (hlo : env.alloc.bottom ≤ b.addr) (hhi : b.addr + b.size ≤ env.alloc.top) :
    ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size →
      ¬ MayWriteH env.stackLimit env.alloc lv [] sp Out x := by
  rintro x h1 h2 (h | h | h | ⟨-, -, hp⟩)
  · omega
  · have := hO x h; omega
  · omega
  · exact hp ⟨b, hb, by simp, h1, by simp only [Hole.stop]; omega⟩

/-- **The point's slice on `M`**, kept since the entry (`KeptH`), seen from a lower `sp`. -/
theorem eslice_M {env : EnvH} {live lv : List Hole} {τ' : Nat} {top ret sp : Word} {regs : Reg → Word}
    {m M : MachineState} {pt : List E} (hM : Mm env live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hes : ESliceH env (regs .x2) (regs .x12) (regs .x13) pt m)
    (hkp : KeptH env live [] (regs .x2) (regs .x12) (GenF.Layouts.E.byteSize * pt.length))
    (hsp : sp.toNat ≤ top.toNat) : ESliceH env sp (regs .x12) (regs .x13) pt M := by
  obtain ⟨h1, h2, h3⟩ := hes
  refine ⟨h1, Rv64mc.ProofF.Bus.Selectors.elist_keep (fun y y1 y2 => hM.2.1 y (kept_notW hkp y1 (by
    simpa only [List.length_map, GenF.Layouts.E.byteSize] using y2))) h2, ?_⟩
  rcases h3 with h | ⟨a, b, c | c⟩
  · exact .inl h
  · exact .inr ⟨a, b, .inl c⟩
  · rw [hx2] at c; exact .inr ⟨a, b, .inr (by omega)⟩

/-- **Label 34**: the low table built at `0x138`, the high coordinates' slice in `s1`, `s2`. -/
def C68 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (pt : List E) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551152#64 ∧ r .x8 = regs .x11 ∧
    r .x9 = regs .x12 + BitVec.ofNat 64 (lowLog pt.length) <<< 4 ∧
    r .x18 = regs .x13 - BitVec.ofNat 64 (lowLog pt.length) ∧ SizeOk bc pt.length ∧
    M.getMem (top + 18446744073709551168#64) = regs .x10 ∧
    ∃ bL lv, FreshBufs live [] bL lv ∧ EVecAtH M (top + 18446744073709551464#64) ((lw pt).map Model.limbs) bL ∧
      Mm env live lv (τ + eqKernelD (lowLog pt.length)) top ret regs m M

set_option rv_sym.heap true in
/-- **Labels 26 to 33**: `eq_kernel` of the low coordinates, its table at `0x138`. -/
theorem entryB {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {bc : Model.BytecodeRust} {bbs : List Hole} {pt : List E} {needE : Nat}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hEK : EqKernelC env p L.eqKernel.idx needE)
    (hroom : env.stackLimit.toNat + 0x1d0 + needE ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hx2 : regs .x2 = top) (hpre : EvaluatePre env bc bbs pt live τ regs m)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room env.alloc τ (evaluateP bc pt.length) ∨ EvaluateFail bc pt) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h68 : ∀ r M, C68 env live τ top ret regs m bc pt r M → At p i Q ret top rest 68 r M)
    {r : Reg → Word} {M : MachineState} (hC : C52 top regs bc pt r) (hM : Mm env live live τ top ret regs m M)
    (hMs : M.getMem (top + 18446744073709551168#64) = regs .x10) :
    At p i Q ret top rest 52 r M := by
  obtain ⟨hsl, hrd, hbc, hlen, hbb, hes, hkp⟩ := hpre
  obtain ⟨h2, h8, h12, h13, h14, hsz⟩ := hC
  obtain ⟨g, hA, hgh⟩ := hM.1
  have hWM := hM.2.2.2.2.1
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWM
  have hlay := env.layout
  have t152 : (top + 18446744073709551152#64).toNat = top.toNat - 464 := toNat_neg rfl (by omega)
  have t464 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
  have t168 : (top + 18446744073709551168#64).toNat = top.toNat - 448 := toNat_neg rfl (by omega)
  have hW' := hWM.callee (top' := top + 18446744073709551152#64) (by omega)
  have hll : lowLog pt.length ≤ pt.length := Nat.min_le_left _ _
  have hlt : (pt.take (lowLog pt.length)).length = lowLog pt.length := by rw [List.length_take]; omega
  have hsT := Rv64mc.ProofF.Bus.Framework.eslice_take
    (eslice_M hM hx2 hes hkp (sp := top + 18446744073709551152#64) (by omega)) hll
  have hEP : evaluateP bc pt.length = eqKernelP (lowLog pt.length) + eqKernelP (pt.length - lowLog pt.length) := by
    unfold evaluateP
    split
    · rfl
    · exact absurd hsz ‹_›
  have hap : pt.take (lowLog pt.length) = [] ∨
      (top + 18446744073709551464#64).toNat + GenF.Layouts.Vec.byteSize ≤ (regs .x12).toNat ∨
      (regs .x12).toNat + GenF.Layouts.E.byteSize * lowLog pt.length ≤ (top + 18446744073709551464#64).toNat := by
    rcases hes.2.2 with h0 | ⟨-, -, h0 | h0⟩
    · exact .inl (by simp [h0])
    · right; right; rw [t464]; simp only [GenF.Layouts.E.byteSize] at h0 ⊢
      have := Nat.mul_le_mul_left 16 hll; omega
    · right; left; rw [t464]; rw [hx2] at h0; simp only [GenF.Layouts.Vec.byteSize]; omega
  have hR := And.intro h2 (And.intro h12 (And.intro h13 h14))
  unfold At
  rv_introT hR
  rv_symTH hp stop [68] with [hL] using [hEK (pt.take (lowLog pt.length)) live [] τ]
  all_goals try first
    | exact hM.2.2.2.1
    | (left; rw [t152, t464]; simp only [GenF.Layouts.Vec.byteSize]; omega)
    | (rw [hlt]; done)
    | (rw [hlt]; exact hap)
    | exact fun x h1 h2 => hkp.mono (fun b hb _ => ⟨hb, by simp⟩) (by rw [hx2, t152]; omega) x h1 (by
        simp only [GenF.Layouts.E.byteSize] at h2 ⊢; have := Nat.mul_le_mul_left 16 hll; omega)
    | (rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hsT.2.1.2)
    | exact hsT.2.2
    | exact ⟨g, hA, by simp, hgh⟩
    | (left; exact stop_le hs_2 (by rw [hlt, hEP]; omega))
  obtain ⟨h', live', hA', hr, ⟨bL, hfb, hev⟩, -⟩ := hret1_16
  rw [Tactic.rf_set_x1, Tactic.rf_get_x10] at hev
  rw [hlt] at hr
  have hO : ∀ a : Word, (top + 18446744073709551464#64).toNat ≤ a.toNat ∧
      a.toNat < (top + 18446744073709551464#64).toNat + GenF.Layouts.Vec.byteSize →
      env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 104 := fun a ha => by
    rw [t464] at ha; simp only [GenF.Layouts.Vec.byteSize] at ha; omega
  have hf : FrameW (MayWriteH env.stackLimit env.alloc live [] (top + 18446744073709551152#64)
      (fun a => (top + 18446744073709551464#64).toNat ≤ a.toNat ∧
        a.toNat < (top + 18446744073709551464#64).toNat + GenF.Layouts.Vec.byteSize)) M m1 := fun a ha =>
    hret1_14 a (by rw [Tactic.rf_set_x1]; unfold HeapW SlotOut; rw [Tactic.rf_get_x2, Tactic.rf_get_x10]; exact ha)
  have hM' := Mm.call hM hx2 (by omega) (fun b hb => hb) (by rw [t152]; omega) hO hf hA'
    (hi_le_of_postRel hA.1 hgh hA'.1 hr env.alloc_ok.2.1) hret1_15 hret1_17
  refine h68 _ _ ⟨Tactic.rf_get_x2 .., (Tactic.rf_get_x8 ..).trans h8, Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., hsz,
    (hf _ (notW_stk f1 f3 (by rw [t168, t152]; omega) (by rw [t168]; omega) (by rw [t168, t464]; omega))).trans hMs,
    bL, live', hfb, hev, hM'⟩

/-- **Label 39**: both tables built, the low one at `0x138`, the high one at `0x150`. -/
def C78 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (pt : List E) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551152#64 ∧ r .x8 = regs .x11 ∧ SizeOk bc pt.length ∧
    M.getMem (top + 18446744073709551168#64) = regs .x10 ∧
    ∃ bL bH lv, EVecAtH M (top + 18446744073709551464#64) ((lw pt).map Model.limbs) bL ∧
      EVecAtH M (top + 18446744073709551488#64) ((hw pt).map Model.limbs) bH ∧ lv.Perm (bH ++ bL ++ live) ∧
      Mm env live lv (τ + eqKernelD (lowLog pt.length) + eqKernelD (pt.length - lowLog pt.length)) top ret regs m M

/-- A table's drift is at most its peak. -/
theorem eqKernelD_le (n : Nat) : eqKernelD n ≤ eqKernelP n := Nat.le_add_right _ _

set_option rv_sym.heap true in
/-- **Labels 34 to 38**: `eq_kernel` of the high coordinates, its table at `0x150`. -/
theorem entryC {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {bc : Model.BytecodeRust} {bbs : List Hole} {pt : List E} {needE : Nat}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hEK : EqKernelC env p L.eqKernel.idx needE)
    (hroom : env.stackLimit.toNat + 0x1d0 + needE ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hx2 : regs .x2 = top) (hpre : EvaluatePre env bc bbs pt live τ regs m)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room env.alloc τ (evaluateP bc pt.length) ∨ EvaluateFail bc pt) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h78 : ∀ r M, C78 env live τ top ret regs m bc pt r M → At p i Q ret top rest 78 r M)
    {r : Reg → Word} {M : MachineState} (hC : C68 env live τ top ret regs m bc pt r M) :
    At p i Q ret top rest 68 r M := by
  obtain ⟨hsl, hrd, hbc, hlen, hbb, hes, hkp⟩ := hpre
  obtain ⟨h2, h8, h9, h18, hsz, hMs, bL, lv, hfb, hev, hM⟩ := hC
  obtain ⟨g, hA, hgh⟩ := hM.1
  have hWM := hM.2.2.2.2.1
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWM
  have hlay := env.layout
  have t152 : (top + 18446744073709551152#64).toNat = top.toNat - 464 := toNat_neg rfl (by omega)
  have t464 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
  have t488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have t168 : (top + 18446744073709551168#64).toNat = top.toNat - 448 := toNat_neg rfl (by omega)
  have hW' := hWM.callee (top' := top + 18446744073709551152#64) (by omega)
  have hll : lowLog pt.length ≤ pt.length := Nat.min_le_left _ _
  have hlt : (pt.drop (lowLog pt.length)).length = pt.length - lowLog pt.length := List.length_drop ..
  have hn64 := hsz.1
  have hl : ∀ b ∈ live, b ∈ lv := fun b hb => hfb.1.mem_iff.2 (List.mem_append_right _ (by simpa using hb))
  have hsM := eslice_M hM hx2 hes hkp (sp := top + 18446744073709551152#64) (by omega)
  have hx13 := hsM.1
  rw [hx13] at hsM
  have hsD := Rv64mc.ProofF.Multilinear.EqAbove.eslice_drop hsM hll (sp' := top + 18446744073709551152#64) le_rfl
  have e12 : regs .x13 - BitVec.ofNat 64 (lowLog pt.length) = BitVec.ofNat 64 (pt.length - lowLog pt.length) := by
    rw [hx13]; exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
  have hb := hes.2.1.1
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hb
  have es : BitVec.ofNat 64 (lowLog pt.length) <<< 4 = BitVec.ofNat 64 (16 * lowLog pt.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have e9 : (regs .x12 + BitVec.ofNat 64 (lowLog pt.length) <<< 4).toNat =
      (regs .x12).toNat + 16 * lowLog pt.length := by
    rw [es]; exact toNat_add_ofNat (by have := Nat.mul_le_mul_left 16 hll; omega)
  have hEP : evaluateP bc pt.length = eqKernelP (lowLog pt.length) + eqKernelP (pt.length - lowLog pt.length) := by
    unfold evaluateP
    split
    · rfl
    · exact absurd hsz ‹_›
  have hap : pt.drop (lowLog pt.length) = [] ∨
      (top + 18446744073709551488#64).toNat + GenF.Layouts.Vec.byteSize ≤
        (regs .x12 + BitVec.ofNat 64 (lowLog pt.length) <<< 4).toNat ∨
      (regs .x12 + BitVec.ofNat 64 (lowLog pt.length) <<< 4).toNat +
        GenF.Layouts.E.byteSize * (pt.drop (lowLog pt.length)).length ≤ (top + 18446744073709551488#64).toNat := by
    rw [e9, hlt]
    rcases hes.2.2 with h0 | ⟨-, -, h0 | h0⟩
    · exact .inl (by simp [h0])
    · right; right; rw [t488]; simp only [GenF.Layouts.E.byteSize] at h0 ⊢
      have := Nat.mul_le_mul_left 16 hll; omega
    · right; left; rw [t488]; rw [hx2] at h0; simp only [GenF.Layouts.Vec.byteSize]; omega
  have hR := And.intro h2 (And.intro h8 (And.intro h9 h18))
  unfold At
  rv_introT hR
  rv_symTH hp stop [78] with [hL] using [hEK (pt.drop (lowLog pt.length)) lv [] (τ + eqKernelD (lowLog pt.length))]
  all_goals try first
    | exact hM.2.2.2.1
    | (left; rw [t152, t488]; simp only [GenF.Layouts.Vec.byteSize]; omega)
    | (rw [hlt, e12])
    | (rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hsD.2.1.2)
    | exact hsD.2.2
    | exact fun x h1 h2 => hkp.mono (fun b hb _ => ⟨hl b hb, by simp⟩) (by rw [hx2, t152]; omega) x
        (by rw [e9] at h1; omega) (by
          rw [e9] at h2; simp only [GenF.Layouts.E.byteSize, hlt] at h2 ⊢; have := Nat.mul_le_mul_left 16 hll; omega)
    | exact ⟨g, hA, by simp, hgh⟩
    | (left; exact stop_le hs_2 (by have := eqKernelD_le (lowLog pt.length); rw [hlt, hEP]; omega))
  obtain ⟨h', lv2, hA', hr, ⟨bH, hfb2, hev2⟩, -⟩ := hret1_16
  rw [Tactic.rf_set_x1, Tactic.rf_get_x10] at hev2
  rw [hlt] at hr
  have hO : ∀ a : Word, (top + 18446744073709551488#64).toNat ≤ a.toNat ∧
      a.toNat < (top + 18446744073709551488#64).toNat + GenF.Layouts.Vec.byteSize →
      env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 104 := fun a ha => by
    rw [t488] at ha; simp only [GenF.Layouts.Vec.byteSize] at ha; omega
  have hf : FrameW (MayWriteH env.stackLimit env.alloc lv [] (top + 18446744073709551152#64)
      (fun a => (top + 18446744073709551488#64).toNat ≤ a.toNat ∧
        a.toNat < (top + 18446744073709551488#64).toNat + GenF.Layouts.Vec.byteSize)) M m1 := fun a ha =>
    hret1_14 a (by rw [Tactic.rf_set_x1]; unfold HeapW SlotOut; rw [Tactic.rf_get_x2, Tactic.rf_get_x10]; exact ha)
  have hM' := Mm.call hM hx2 (by omega) hl (by rw [t152]; omega) hO hf hA'
    (hi_le_of_postRel hA.1 hgh hA'.1 hr env.alloc_ok.2.1) hret1_15 hret1_17
  have hhd : ∀ o, o < 24 → ¬ MayWriteH env.stackLimit env.alloc lv [] (top + 18446744073709551152#64)
      (fun a => (top + 18446744073709551488#64).toNat ≤ a.toNat ∧
        a.toNat < (top + 18446744073709551488#64).toNat + GenF.Layouts.Vec.byteSize)
      (top + 18446744073709551464#64 + BitVec.ofNat 64 o) := fun o ho => by
    have e : (top + 18446744073709551464#64 + BitVec.ofNat 64 o).toNat = top.toNat - 152 + o := by
      rw [toNat_add_ofNat (by omega), t464]
    exact notW_stk f1 f3 (by rw [e, t152]; omega) (by rw [e]; omega)
      (by rw [e, t488]; simp only [GenF.Layouts.Vec.byteSize]; omega)
  have hev' := EVecAtH.keep hev hf ⟨hhd _ (by decide), hhd _ (by decide), hhd _ (by decide)⟩ fun b hb => by
    have hb' : b ∈ lv := hfb.1.mem_iff.2 (List.mem_append_left _ hb)
    obtain ⟨b1, b2, -⟩ := allocAt_block hA hb'
    exact notW_blk f2 f3 (fun x hx => (hO x hx).1) hb' b1 b2
  have hpm : lv2.Perm (bH ++ bL ++ live) := by
    have p1 := hfb.1
    have p2 := hfb2.1
    simp only [List.diff_nil] at p1 p2
    rw [List.append_assoc]; exact p2.trans (p1.append_left bH)
  refine h78 _ _ ⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., hsz,
    (hf _ (notW_stk f1 f3 (by rw [t168, t152]; omega) (by rw [t168]; omega) (by rw [t168, t488]; omega))).trans hMs,
    bL, bH, lv2, hev', hev2, hpm, hM'⟩

/-- **The bytecode's header words are read through `Fr`**: on the caller's stack or in a block in use. -/
theorem rd_hdr {env : EnvH} {live lv : List Hole} {g : LHeap} {top x : Word} {M : MachineState}
    (hW : WindowsH env top M) (hA : AllocAt env.alloc M g lv) (hl : ∀ b ∈ live, b ∈ lv)
    (hsl : env.stackLimit.toNat ≤ top.toNat) (h : ReadAtH live top x 64) {o : Nat} (ho : o + 8 ≤ 64)
    (h8 : o % 8 = 0) : (x + BitVec.ofNat 64 o).toNat = x.toNat + o ∧ Rd env top (x + BitVec.ofNat 64 o) := by
  have hlay := env.layout
  obtain ⟨ha8, ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩⟩ := h
  · have e : (x + BitVec.ofNat 64 o).toNat = x.toNat + o := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact ⟨e, hW.stackObj (by omega) (by omega), by omega, fun h => by omega⟩
  · obtain ⟨b1, b2, -⟩ := allocAt_block hA (hl b hb)
    have e : (x + BitVec.ofNat 64 o).toNat = x.toNat + o := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact ⟨e, hW.heap (by omega) (by omega), by omega, fun h => by omega⟩

/-- **A table's buffer by its words**: the pointer `ptr`, the capacity `cap` nonzero. -/
def FBc (cap ptr : Word) (b : Hole) : Prop :=
  ptr.toNat = b.addr ∧ cap.toNat ≠ 0 ∧ 16 * cap.toNat < 2 ^ 64 ∧ b.size = alignSize (16 * cap.toNat)

/-- **What the exit needs of the entry's memory `M1`**: the slot's address, the allocator with both tables'
buffers and the entry's blocks in use (`Mm`), the buffers by `c`'s words. -/
def ExD (env : EnvH) (live : List Hole) (top ret : Word) (regs : Reg → Word) (m : MachineState) (c : Cs)
    (M : MachineState) : Prop :=
  c.res = regs .x10 ∧ ∃ bH bL lv τ', lv.Perm (bH :: bL :: live) ∧ Mm env live lv τ' top ret regs m M ∧
    FBc c.hcap c.hptr bH ∧ FBc c.lcap c.lptr bL

/-- A word in a block of the entry's live set is outside the entry's write set. -/
theorem notHeapW_live {env : EnvH} {live : List Hole} {regs : Reg → Word} {m : MachineState} {b : Hole}
    (f2 : env.alloc.heap + env.alloc.statSize ≤ env.alloc.bottom ∨ env.alloc.top ≤ env.alloc.heap)
    (f3 : env.alloc.top ≤ env.stackLimit.toNat) (hb : b ∈ live) (hlo : env.alloc.bottom ≤ b.addr)
    (hhi : b.addr + b.size ≤ env.alloc.top) {y : Word} (h1 : b.addr ≤ y.toNat) (h2 : y.toNat < b.addr + b.size) :
    ¬ HeapW env live [] (fun _ _ _ => False) regs m y := by
  rintro (h | h | h | ⟨-, -, hp⟩)
  · omega
  · exact h
  · omega
  · exact hp ⟨b, hb, by simp, h1, by simp only [Hole.stop]; omega⟩

/-- The high table is not empty. -/
theorem hw_ne (pt : List E) (h : pt.length < 64) : (hw pt).map Model.limbs ≠ [] := by
  intro he
  have := congrArg List.length he
  rw [List.length_map, hw_length pt h] at this
  simp at this

/-- The low table is not empty. -/
theorem lw_ne (pt : List E) (h : pt.length < 64) : (lw pt).map Model.limbs ≠ [] := by
  intro he
  have := congrArg List.length he
  rw [List.length_map, lw_length pt h] at this
  simp at this

/-- **The loops' data and the exit's** from the memory after the entry's stores, `M'`, given its frame words. -/
theorem exit_data {env : EnvH} {live lv bL bH bbs : List Hole} {τ' : Nat} {top ret : Word} {regs : Reg → Word}
    {m M M' : MachineState} {bc : Model.BytecodeRust} {pt : List E} (hx2 : regs .x2 = top)
    (hroom : env.stackLimit.toNat + 0x1d0 ≤ top.toNat) (hM : Mm env live lv τ' top ret regs m M)
    (hpm : lv.Perm (bH ++ bL ++ live))
    (hevL : EVecAtH M (top + 18446744073709551464#64) ((lw pt).map Model.limbs) bL)
    (hevH : EVecAtH M (top + 18446744073709551488#64) ((hw pt).map Model.limbs) bH)
    (hbc : BytecodeNew.BytecodeAtH m (regs .x11) bc bbs) (hbb : ∀ b ∈ bbs, b ∈ live ∧ b.addr % 8 = 0)
    (hsz : SizeOk bc pt.length)
    (hF : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 104) M M')
    (hs : env.Static M') (hc : M'.code = M.code) (c : Cs) (c1 : c.res = regs .x10)
    (c2 : c.lcap = M.getMem (top + 18446744073709551464#64)) (c3 : c.lptr = M.getMem (top + 18446744073709551472#64))
    (c4 : c.llen = M.getMem (top + 18446744073709551480#64)) (c5 : c.hcap = M.getMem (top + 18446744073709551488#64))
    (c6 : c.hptr = M.getMem (top + 18446744073709551496#64)) (c7 : c.bptr = m.getMem (regs .x11 + 8#64))
    (c8 : c.nn = BitVec.ofNat 64 (nZ bc pt)) :
    Dt env top M' bc pt c ∧ ExD env live top ret regs m c M' := by
  have hWM := hM.2.2.2.2.1
  obtain ⟨g, hA, hgh⟩ := hM.1
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWM
  have hlay := env.layout
  have hn64 := hsz.1
  have hbL : ∀ b ∈ bL, b ∈ lv := fun b hb => hpm.mem_iff.2 (List.mem_append_left _ (List.mem_append_right _ hb))
  have hbH : ∀ b ∈ bH, b ∈ lv := fun b hb => hpm.mem_iff.2 (List.mem_append_left _ (List.mem_append_left _ hb))
  have hl : ∀ b ∈ live, b ∈ lv := fun b hb => hpm.mem_iff.2 (List.mem_append_right _ hb)
  have tk : ∀ {t : Word} {es : List E}, TabD env top M t es → TabD env top M' t es := fun h k hk =>
    ⟨⟨(h k hk).1.1, (hF _ (h k hk).1.1.2.2).trans (h k hk).1.2⟩,
      ⟨(h k hk).2.1, (hF _ (h k hk).2.1.2.2).trans (h k hk).2.2⟩⟩
  have tL := tab_of hWM hevL fun b hb => allocAt_block hA (hbL b hb)
  have tH := tab_of hWM hevH fun b hb => allocAt_block hA (hbH b hb)
  rw [show top + 18446744073709551464#64 + 8#64 = top + 18446744073709551472#64 by
      simp only [BitVec.add_assoc, BitVec.reduceAdd],
    ← c3] at tL
  rw [show top + 18446744073709551488#64 + 8#64 = top + 18446744073709551496#64 by
      simp only [BitVec.add_assoc, BitVec.reduceAdd],
    ← c6] at tH
  have hlen := VecAtH.len_eq (sz := GenF.Layouts.E.byteSize) (ElemAt := fun M a x eb => EAtH M a x ∧ eb = []) hevL
  rw [show top + 18446744073709551464#64 + BitVec.ofNat 64 GenF.Layouts.Vec.len = top + 18446744073709551480#64 by
    simp only [GenF.Layouts.Vec.len, BitVec.add_assoc, BitVec.reduceAdd], List.length_map, lw_length pt hn64] at hlen
  obtain ⟨hnb, hbl⟩ := blks_of (M1 := M') (hWM.after hc) (by omega)
    (fun b hb => (allocAt_block hA (hl b hb)).imp_right And.left)
    (fun b hb y h1 h2 => by
      obtain ⟨b1, b2, -⟩ := allocAt_block hA (hl b hb)
      rw [hF y (by omega)]
      exact hM.2.1 y (notHeapW_live f2 f3 hb b1 b2 h1 h2)) hbc hbb
  have hnz : nZ bc pt ≤ bc.blocks.length := by rw [nZ_eq]; omega
  obtain ⟨b, rfl, eb1, eb2, eb3, eb4⟩ := evec_one hevH (hw_ne pt hn64)
  obtain ⟨b', rfl, eb1', eb2', eb3', eb4'⟩ := evec_one hevL (lw_ne pt hn64)
  rw [show top + 18446744073709551488#64 + 8#64 = top + 18446744073709551496#64 by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    at eb1
  rw [show top + 18446744073709551464#64 + 8#64 = top + 18446744073709551472#64 by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    at eb1'
  refine ⟨⟨hsz, c4.trans hlen, tk tL, tk tH, c8, by omega, fun k h => by rw [c7]; exact hbl k (lt_blocks h)⟩,
    c1, b, b', lv, τ', by simpa using hpm, hM.keep hx2 (by omega) (fun y hy => hF y hy) hs hc,
    ⟨by rw [c6]; exact eb1, by rw [c5]; exact eb2, by rw [c5]; exact eb3, by rw [c5]; exact eb4⟩,
    ⟨by rw [c3]; exact eb1', by rw [c2]; exact eb2', by rw [c2]; exact eb3', by rw [c2]; exact eb4'⟩⟩

/-- **The exit for an empty zip**, from the memory after the entry's stores. -/
theorem xc_of {env : EnvH} {live lv bL bH : List Hole} {τ' : Nat} {top ret : Word} {regs : Reg → Word}
    {m M M' : MachineState} {pt : List E} {v : E} {r : Reg → Word} (hx2 : regs .x2 = top)
    (hroom : env.stackLimit.toNat + 0x1d0 ≤ top.toNat) (hM : Mm env live lv τ' top ret regs m M)
    (hpm : lv.Perm (bH ++ bL ++ live)) (hn64 : pt.length < 64)
    (hevL : EVecAtH M (top + 18446744073709551464#64) ((lw pt).map Model.limbs) bL)
    (hevH : EVecAtH M (top + 18446744073709551488#64) ((hw pt).map Model.limbs) bH)
    (hF : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 104) M M')
    (hs : env.Static M') (hc : M'.code = M.code)
    (h168 : M'.getMem (top + 18446744073709551168#64) = regs .x10)
    (h152 : M'.getMem (top + 18446744073709551152#64) = M.getMem (top + 18446744073709551488#64))
    (h192 : M'.getMem (top + 18446744073709551192#64) = M.getMem (top + 18446744073709551496#64))
    (h160 : M'.getMem (top + 18446744073709551160#64) = M.getMem (top + 18446744073709551464#64))
    (h248 : M'.getMem (top + 18446744073709551248#64) = M.getMem (top + 18446744073709551472#64))
    (hr2 : r .x2 = top + 18446744073709551152#64) (hr14 : r .x14 = (Model.limbs v).1)
    (hr13 : r .x13 = (Model.limbs v).2) : XC env live top ret regs m v r M' := by
  obtain ⟨b, rfl, eb1, eb2, eb3, eb4⟩ := evec_one hevH (hw_ne pt hn64)
  obtain ⟨b', rfl, eb1', eb2', eb3', eb4'⟩ := evec_one hevL (lw_ne pt hn64)
  rw [show top + 18446744073709551488#64 + 8#64 = top + 18446744073709551496#64 by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    at eb1
  rw [show top + 18446744073709551464#64 + 8#64 = top + 18446744073709551472#64 by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    at eb1'
  obtain ⟨g, hMx⟩ := Mx.of_mm (hM.keep hx2 (by omega) (fun y hy => hF y hy) hs hc)
  exact ⟨hr2, hr14, hr13, h168, b, b', lv, g,
    ⟨by rw [h192]; exact eb1, by rw [h152]; exact eb2, by rw [h152]; exact eb3, by rw [h152]; exact eb4⟩,
    ⟨by rw [h248]; exact eb1', by rw [h160]; exact eb2', by rw [h160]; exact eb3', by rw [h160]; exact eb4'⟩,
    by simpa using hpm, hMx⟩

/-- A slot of the frame below the saves. -/
theorem inFrm {env : EnvH} {top : Word} (hroom : env.stackLimit.toNat + 0x1d0 ≤ top.toNat) (c : Word)
    (h1 : 2 ^ 64 - 0x1d0 ≤ c.toNat) (h2 : c.toNat + 104 < 2 ^ 64) :
    env.stackLimit.toNat ≤ (top + c).toNat ∧ (top + c).toNat < top.toNat - 104 := by
  have := toNat_neg (t := top) (c := c) (k := 2 ^ 64 - c.toNat) (by have := c.isLt; omega) (by omega)
  omega

/-- **The bytecode's header word** at `x + o`, kept since the entry. -/
theorem hdr_keep {env : EnvH} {live lv : List Hole} {τ' : Nat} {top ret : Word} {regs : Reg → Word}
    {m M : MachineState} (hM : Mm env live lv τ' top ret regs m M) (hl : ∀ b ∈ live, b ∈ lv)
    (hx2 : regs .x2 = top) (hsl : env.stackLimit.toNat ≤ top.toNat) (h : ReadAtH live top (regs .x11) 64) {o : Nat}
    (ho : o + 8 ≤ 64) : M.getMem (regs .x11 + BitVec.ofNat 64 o) = m.getMem (regs .x11 + BitVec.ofNat 64 o) := by
  obtain ⟨g, hA, -⟩ := hM.1
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hM.2.2.2.2.1
  have hlay := env.layout
  apply hM.2.1
  obtain ⟨-, ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩⟩ := h
  · have e : (regs .x11 + BitVec.ofNat 64 o).toNat = (regs .x11).toNat + o := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rintro (h | h | h | h)
    · rw [hx2] at h; omega
    · exact h
    · omega
    · omega
  · obtain ⟨b1, b2, -⟩ := allocAt_block hA (hl b hb)
    have e : (regs .x11 + BitVec.ofNat 64 o).toNat = (regs .x11).toNat + o := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact notHeapW_live f2 f3 hb b1 b2 (by omega) (by omega)

set_option rv_sym.heap true in
/-- **Labels 39 to 93**: `n = min(blocks.len, high.len)`, the tables' words, the masks and `n` spilled; to the outer
head with nothing summed, or for `n = 0` to the exit. -/
theorem entryD {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {bc : Model.BytecodeRust} {bbs : List Hole} {pt : List E}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hroom : env.stackLimit.toNat + 0x1d0 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) (hx2 : regs .x2 = top) (hpre : EvaluatePre env bc bbs pt live τ regs m)
    (hdat : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data)
    (h320 : ∀ r M1 c, HO env top M1 bc pt c 0 r M1 → Dt env top M1 bc pt c → ExD env live top ret regs m c M1 →
      At p i Q ret top rest 320 r M1)
    (h1382 : ∀ r M, nZ bc pt = 0 → XC env live top ret regs m (accK bc pt (nZ bc pt)) r M →
      At p i Q ret top rest 1382 r M)
    {r : Reg → Word} {M : MachineState} (hC : C78 env live τ top ret regs m bc pt r M) :
    At p i Q ret top rest 78 r M := by
  obtain ⟨hsl, hrd, hbc, hlen, hbb, hes, hkp⟩ := hpre
  obtain ⟨h2, h8, hsz, hMs, bL, bH, lv, hevL, hevH, hpm, hM⟩ := hC
  have hWM := hM.2.2.2.2.1
  obtain ⟨g, hA, hgh⟩ := hM.1
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWM
  have hlay := env.layout
  have hn64 := hsz.1
  have hl : ∀ b ∈ live, b ∈ lv := fun b hb => hpm.mem_iff.2 (List.mem_append_right _ hb)
  rw [hx2] at hrd
  obtain ⟨-, r8⟩ := rd_hdr hWM hA hl (by omega) hrd (o := 8) (by omega) (by omega)
  obtain ⟨-, r16⟩ := rd_hdr hWM hA hl (by omega) hrd (o := 16) (by omega) (by omega)
  have hbw : M.getMem (regs .x11 + 16#64) = BitVec.ofNat 64 bc.blocks.length :=
    (hdr_keep hM hl hx2 (by omega) hrd (o := 16) (by omega)).trans hbc.nlen
  have hbp : M.getMem (regs .x11 + 8#64) = m.getMem (regs .x11 + 8#64) :=
    hdr_keep hM hl hx2 (by omega) hrd (o := 8) (by omega)
  have hhw := VecAtH.len_eq (sz := GenF.Layouts.E.byteSize) (ElemAt := fun M a x eb => EAtH M a x ∧ eb = []) hevH
  rw [show top + 18446744073709551488#64 + BitVec.ofNat 64 GenF.Layouts.Vec.len = top + 18446744073709551504#64 by
    simp only [GenF.Layouts.Vec.len, BitVec.add_assoc, BitVec.reduceAdd], List.length_map] at hhw
  have hH := hw_length pt hn64
  have hHp : 0 < (hw pt).length := by rw [hH]; exact Nat.two_pow_pos _
  have hH64 : (hw pt).length < 2 ^ 64 := by
    rw [hH]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  obtain ⟨hnb, -⟩ := blks_of (M1 := M) hWM (by omega) (fun b hb => (allocAt_block hA (hl b hb)).imp_right And.left)
    (fun b hb y h1 h2 => by
      obtain ⟨b1, b2, -⟩ := allocAt_block hA (hl b hb)
      exact hM.2.1 y (notHeapW_live f2 f3 hb b1 b2 h1 h2)) hbc hbb
  have hn1 : M.getMem (regs .x11 + 16#64) < M.getMem (top + 18446744073709551504#64) →
      nZ bc pt = bc.blocks.length := fun h => by
    rw [hbw, hhw, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hH64,
      Nat.mod_eq_of_lt (show bc.blocks.length < 2 ^ 64 by omega)] at h
    rw [nZ_eq]; omega
  have hn2 : M.getMem (top + 18446744073709551504#64) ≤ M.getMem (regs .x11 + 16#64) →
      nZ bc pt = (hw pt).length := fun h => by
    rw [hbw, hhw, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hH64,
      Nat.mod_eq_of_lt (show bc.blocks.length < 2 ^ 64 by omega)] at h
    rw [nZ_eq]; omega
  have e0 : ∀ n, n < 2 ^ 64 → (BitVec.ofNat 64 n = 0#64 ↔ n = 0) := fun n hn => by
    constructor
    · intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this; exact this
    · rintro rfl; rfl
  rw [← hL.d_c8_d07a1b83] at hdat
  have hd1 := hWM.data_ok _ hdat
  have hR := And.intro h2 h8
  unfold At
  rv_introT hR
  rv_symTH hp stop [320, 1382] with [hL]
  all_goals try first | exact r8.1 | exact r16.1 | exact hd1.1 | exact hd1.2
  · have hz : nZ bc pt = 0 := by rw [hn1 hc_1]; rw [hbw] at hc; exact (e0 _ (by omega)).1 hc
    refine h1382 _ _ hz (xc_of hx2 hroom hM hpm hn64 hevL hevH ?_ ?_ (by simp only [MachineState.code_setMem]) ?_ ?_
      ?_ ?_ ?_ (Tactic.rf_get_x2 ..) ?_ ?_)
    · repeat' refine FrameW.setMem ?_ (inFrm hroom _ (by decide) (by decide))
      exact FrameW.refl _ _
    · repeat' refine EnvH.static_setMem_stack ?_ (inFrm hroom _ (by decide) (by decide)).1
      exact hM.2.2.2.1
    all_goals simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, Tactic.rf_get_x14,
      Tactic.rf_get_x13]
    · exact hMs
    all_goals rw [hz, accK_zero]; rfl
  · have hnz : nZ bc pt = bc.blocks.length := hn1 hc_1
    have hpos : 0 < nZ bc pt := by
      rw [hnz]; rw [hbw] at hc; exact Nat.pos_of_ne_zero fun h => hc ((e0 _ (by omega)).2 h)
    apply h320 (c := ⟨regs .x10, M.getMem (top + 18446744073709551464#64), M.getMem (top + 18446744073709551472#64),
      M.getMem (top + 18446744073709551480#64), M.getMem (top + 18446744073709551488#64),
      M.getMem (top + 18446744073709551496#64), m.getMem (regs .x11 + 8#64), BitVec.ofNat 64 (nZ bc pt)⟩)
    · refine ⟨Tactic.rf_get_x2 .., Tactic.rf_get_x15 .., by rw [Tactic.rf_get_x14, accK_zero]; rfl,
        by rw [Tactic.rf_get_x13, accK_zero]; rfl, hpos, good_zero bc pt, ?_, Fr.refl env top ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
        · exact hMs
        · exact hbp
        · rw [hbw, hnz]
        · apply getMem_data hdat
          repeat' refine EnvH.static_setMem_stack ?_ (inFrm hroom _ (by decide) (by decide)).1
          exact hM.2.2.2.1
      · repeat' refine EnvH.static_setMem_stack ?_ (inFrm hroom _ (by decide) (by decide)).1
        exact hM.2.2.2.1
    · refine (exit_data hx2 hroom hM hpm hevL hevH hbc hbb hsz ?_ ?_ (by simp only [MachineState.code_setMem]) _
        rfl rfl rfl rfl rfl rfl rfl rfl).1
      · repeat' refine FrameW.setMem ?_ (inFrm hroom _ (by decide) (by decide))
        exact FrameW.refl _ _
      · repeat' refine EnvH.static_setMem_stack ?_ (inFrm hroom _ (by decide) (by decide)).1
        exact hM.2.2.2.1
    · refine (exit_data hx2 hroom hM hpm hevL hevH hbc hbb hsz ?_ ?_ (by simp only [MachineState.code_setMem]) _
        rfl rfl rfl rfl rfl rfl rfl rfl).2
      · repeat' refine FrameW.setMem ?_ (inFrm hroom _ (by decide) (by decide))
        exact FrameW.refl _ _
      · repeat' refine EnvH.static_setMem_stack ?_ (inFrm hroom _ (by decide) (by decide)).1
        exact hM.2.2.2.1
  · have hz : nZ bc pt = 0 := by rw [hn2 hc_1]; rw [hhw] at hc; exact (e0 _ hH64).1 hc
    refine h1382 _ _ hz (xc_of hx2 hroom hM hpm hn64 hevL hevH ?_ ?_ (by simp only [MachineState.code_setMem]) ?_ ?_
      ?_ ?_ ?_ (Tactic.rf_get_x2 ..) ?_ ?_)
    · repeat' refine FrameW.setMem ?_ (inFrm hroom _ (by decide) (by decide))
      exact FrameW.refl _ _
    · repeat' refine EnvH.static_setMem_stack ?_ (inFrm hroom _ (by decide) (by decide)).1
      exact hM.2.2.2.1
    all_goals simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, Tactic.rf_get_x14,
      Tactic.rf_get_x13]
    · exact hMs
    all_goals rw [hz, accK_zero]; rfl
  · have hnz : nZ bc pt = (hw pt).length := hn2 hc_1
    have hpos : 0 < nZ bc pt := by
      rw [hnz]; rw [hhw] at hc; exact Nat.pos_of_ne_zero fun h => hc ((e0 _ hH64).2 h)
    apply h320 (c := ⟨regs .x10, M.getMem (top + 18446744073709551464#64), M.getMem (top + 18446744073709551472#64),
      M.getMem (top + 18446744073709551480#64), M.getMem (top + 18446744073709551488#64),
      M.getMem (top + 18446744073709551496#64), m.getMem (regs .x11 + 8#64), BitVec.ofNat 64 (nZ bc pt)⟩)
    · refine ⟨Tactic.rf_get_x2 .., Tactic.rf_get_x15 .., by rw [Tactic.rf_get_x14, accK_zero]; rfl,
        by rw [Tactic.rf_get_x13, accK_zero]; rfl, hpos, good_zero bc pt, ?_, Fr.refl env top ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
        · exact hMs
        · exact hbp
        · rw [hhw, hnz]
        · apply getMem_data hdat
          repeat' refine EnvH.static_setMem_stack ?_ (inFrm hroom _ (by decide) (by decide)).1
          exact hM.2.2.2.1
      · repeat' refine EnvH.static_setMem_stack ?_ (inFrm hroom _ (by decide) (by decide)).1
        exact hM.2.2.2.1
    · refine (exit_data hx2 hroom hM hpm hevL hevH hbc hbb hsz ?_ ?_ (by simp only [MachineState.code_setMem]) _
        rfl rfl rfl rfl rfl rfl rfl rfl).1
      · repeat' refine FrameW.setMem ?_ (inFrm hroom _ (by decide) (by decide))
        exact FrameW.refl _ _
      · repeat' refine EnvH.static_setMem_stack ?_ (inFrm hroom _ (by decide) (by decide)).1
        exact hM.2.2.2.1
    · refine (exit_data hx2 hroom hM hpm hevL hevH hbc hbb hsz ?_ ?_ (by simp only [MachineState.code_setMem]) _
        rfl rfl rfl rfl rfl rfl rfl rfl).2
      · repeat' refine FrameW.setMem ?_ (inFrm hroom _ (by decide) (by decide))
        exact FrameW.refl _ _
      · repeat' refine EnvH.static_setMem_stack ?_ (inFrm hroom _ (by decide) (by decide)).1
        exact hM.2.2.2.1


/-- The size check's word `1 << n`. -/
theorem shl_len {n : Nat} (h : n < 64) :
    1#64 <<< (BitVec.ofNat 64 n &&& 63#64).toNat = BitVec.ofNat 64 (2 ^ n) := by
  have e : (BitVec.ofNat 64 n &&& 63#64).toNat = n := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (63#64).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.one_mul]

/-- The saves keep every word outside the stack's last 104 bytes. -/
theorem mem0_out {env : EnvH} {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (h : env.stackLimit.toNat + 104 ≤ top.toNat) {y : Word}
    (hy : y.toNat < top.toNat - 104 ∨ top.toNat ≤ y.toNat) :
    (mem0 m top ret regs).getMem y = m.getMem y :=
  Bus.FromElemForms.mem0_frame (env := env) (ret := ret) (regs := regs) (m := m) h y (by omega)

set_option rv_sym.heap true in
set_option linter.unusedVariables false in -- `hL`, read by the executor's `with`
/-- **Labels 0 to 25 and 671 to 673**: the saves, the slot's address spilled; the size check, to label 26, or
`Err(MultilinearSize)`, to the epilogue. -/
theorem entryA {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {bc : Model.BytecodeRust} {bbs : List Hole} {pt : List E}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hroom : env.stackLimit.toNat + 0x1d0 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : WindowsH env top m)
    (hx2 : regs .x2 = top) (hx1 : regs .x1 = ret)
    (hst : env.Static m) (hpre : EvaluatePre env bc bbs pt live τ regs m) {g : LHeap}
    (hA : AllocAt env.alloc m g live)
    (hE : ∀ r M, Ep env live top ret regs m bc pt r M → At p i Q ret top rest 1348 r M)
    (h52 : ∀ r, C52 top regs bc pt r →
      At p i Q ret top rest 52 r ((mem0 m top ret regs).setMem (top + 18446744073709551168#64) (regs .x10))) :
    At p i Q ret top rest 0 regs m := by
  obtain ⟨hsl, hrd, hbc, hlen, hbb, hes, hkp⟩ := hpre
  have hlay := env.layout
  have hl : ∀ b ∈ live, b ∈ live := fun _ h => h
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  obtain ⟨g0, hM0⟩ := Mx.of_mm (Bus.FromElemForms.Mm.mem0 (ret := ret) hA le_rfl hx2 hlim hst hW)
  rw [hx2] at hsl
  have hs := slotIn hsl hA hl
  have hsb : (regs .x10).toNat + 24 ≤ 2 ^ 64 := by
    rcases hs with h | ⟨b, -, -, h2, -, h4⟩ <;> omega
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hw24 := hsl.2.1
  rw [inWindow_iff] at hw24
  simp only [GenF.Layouts.ResultE.byteSize] at hw24
  have hcode0 : (mem0 m top ret regs).code = m.code := by
    unfold mem0; simp only [MachineState.code_setMem]
  have hM2 := (hM0.store hl hs hlim (y := regs .x10) le_rfl (by omega) 1#64).store hl hs hlim
    (y := regs .x10 + 8#64) (by omega) (by omega) 0#64
  have hx13 : regs .x13 = BitVec.ofNat 64 pt.length := hes.1
  have hpl : pt.length < 2 ^ 60 := by
    have := hes.2.1.1; simp only [List.length_map, GenF.Layouts.E.byteSize] at this; omega
  -- the bytecode's `len` word
  have hrd8 := hrd.1
  have hrdw : (top.toNat ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 64 ≤ 0xc0000000) ∨
      (env.alloc.bottom ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 64 ≤ env.alloc.top) := by
    rcases hrd.2 with h | ⟨b, hb, h1, h2⟩
    · rw [hx2] at h; exact .inl ⟨h.1, by simpa [GenF.Layouts.Bytecode.byteSize] using h.2⟩
    · obtain ⟨b1, b2, -⟩ := allocAt_block hA hb
      simp only [GenF.Layouts.Bytecode.byteSize] at h2
      exact .inr ⟨by omega, by omega⟩
  have e24 : (regs .x11 + 24#64).toNat = (regs .x11).toNat + 24 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
    rcases hrdw with h | h <;> omega
  have hlw : (mem0 m top ret regs).getMem (regs .x11 + 24#64) = BitVec.ofNat 64 bc.len := by
    rw [mem0_out hlim (by rcases hrdw with h | h <;> omega)]; exact hbc.len
  have hlen' := hbc.len
  have n08 : regs .x10 ≠ regs .x10 + 8#64 := Tactic.ne_of_toNat (by rw [e8]; omega)
  have hnone : ¬ SizeOk bc pt.length → Model.evaluateRust bc pt = none := fun h => by
    unfold Model.evaluateRust
    split
    · exact absurd ‹_› h
    · rfl
  have herr : ∀ (r : Reg → Word), r .x2 = top + 18446744073709551152#64 → ¬ SizeOk bc pt.length →
      Ep env live top ret regs m bc pt r (((mem0 m top ret regs).setMem (regs .x10) 1#64).setMem (regs .x10 + 8#64)
        0#64) := fun r hr hns => by
    refine ⟨hr, ⟨live, _, List.Perm.refl _, hM2⟩, fun h => hns h.1, ?_, fun _ => ?_⟩
    · rw [hnone hns]
      simp only [Spec.Transcript.ResultEAt, Layouts.ResultE.tagOffset, Layouts.ResultE.Err.tag,
        Layouts.ResultE.Err.f0, Layouts.ResultUnit.Ok.tag, BitVec.add_zero]
      refine ⟨?_, ?_⟩
      · rw [MachineState.getMem_setMem_ne n08, MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_eq]; decide
    · simp only [ErrWordOk, GenF.Layouts.ResultE.Err.f0]
      rw [MachineState.getMem_setMem_eq]; decide
  have hWm := hW.winFacts
  unfold WinFacts at hWm
  have hR := hx2
  unfold At
  rv_introT hR
  rv_symTH hp stop [1348, 52] with [hL]
  all_goals simp only [hx1]
  · refine hE _ _ (herr _ (Tactic.rf_get_x2 ..) fun h => ?_)
    rw [hx13, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
    have := h.1
    omega
  · refine hE _ _ (herr _ (Tactic.rf_get_x2 ..) fun h => hc ?_)
    rw [hbc.len, hx13, shl_len h.1, h.2]
  · rw [hx13, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
    rw [hx13, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc_1
    rw [hbc.len, hx13, shl_len (by omega)] at hc_2
    refine h52 _ ⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x12 .., Tactic.rf_get_x13 .., ?_, by omega,
      ?_⟩
    · rw [Tactic.rf_get_x14, hx13]; congr 1; unfold lowLog; simp only [Model.blockLog]; omega
    · have := congrArg BitVec.toNat hc_2
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))] at this
      exact this
  · rw [hx13, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc hc_1
    rw [hbc.len, hx13, shl_len (by omega)] at hc_2
    refine h52 _ ⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x12 .., Tactic.rf_get_x13 .., ?_, by omega,
      ?_⟩
    · rw [Tactic.rf_get_x14]; congr 1; unfold lowLog; simp only [Model.blockLog]; omega
    · have := congrArg BitVec.toNat hc_2
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))] at this
      exact this

/-- **The exit's state from the loops'**: `HX` and the entry's `ExD` give `XC` at the Model's value. -/
theorem hx_xc {env : EnvH} {live : List Hole} {top ret : Word} {regs : Reg → Word} {m M1 M : MachineState}
    {bc : Model.BytecodeRust} {pt : List E} {c : Cs} {r : Reg → Word} (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) (hX : HX env top M1 bc pt c r M)
    (hE : ExD env live top ret regs m c M1) : XC env live top ret regs m (accK bc pt (nZ bc pt)) r M := by
  obtain ⟨h2, h14, h13, -, ⟨c1, c2, c3, -, c5, c6, -⟩, hF⟩ := hX
  obtain ⟨hres, bH, bL, lv, τ', hpm, hM, ⟨f1, f2, f3, f4⟩, ⟨g1, g2, g3, g4⟩⟩ := hE
  obtain ⟨g, hMx⟩ := Mx.of_mm (hM.keep hx2 hlim (fun y hy => hF.1 y hy) hF.2.1 hF.2.2)
  refine ⟨h2, h14, h13, c1.trans hres, bH, bL, lv, g, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, hpm, hMx⟩
  · rw [c6]; exact f1
  · rw [c5]; exact f2
  · rw [c5]; exact f3
  · rw [c5]; exact f4
  · rw [c3]; exact g1
  · rw [c2]; exact g2
  · rw [c2]; exact g3
  · rw [c2]; exact g4

end Rv64mc.ProofF.Bytecode.Evaluate
