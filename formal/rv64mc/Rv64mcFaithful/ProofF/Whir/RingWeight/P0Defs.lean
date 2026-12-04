/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.P0Defs

  **P0's prologue and its facts**: the memory after the prologue, the header's words at the entry (the point's and
  the coefficients' pointers and lengths), the point's bytes in the heap outside the call's write set, the state at
  label 52 after `buf`'s allocation and copy, and the runs from label 0 to label 21.

  ## Main results

  * `proM`, `P42`, `S52`
  * `s0`, `s1a`, `s1b`, `s1`: labels 0 to 21.
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Tail
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Shared.Contracts (EListAtH)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts keepA_out)
open Rv64mc.GenF.Verifier.RingSwitch.RingWeight.Evaluate (Link tmpl)

namespace P0

/-- The memory after the prologue (labels 1 to 20): the saved registers, `a2`, the point's length. -/
def proM (X : Ctx) : MachineState :=
  ((((((((((((((X.m.setMem (X.sp + 376#64) (X.regs .x1)).setMem (X.sp + 368#64) (X.regs .x8)).setMem
    (X.sp + 360#64) (X.regs .x9)).setMem (X.sp + 352#64) (X.regs .x18)).setMem (X.sp + 344#64) (X.regs .x19)).setMem
    (X.sp + 336#64) (X.regs .x20)).setMem (X.sp + 328#64) (X.regs .x21)).setMem (X.sp + 320#64) (X.regs .x22)).setMem
    (X.sp + 312#64) (X.regs .x23)).setMem (X.sp + 304#64) (X.regs .x24)).setMem (X.sp + 296#64) (X.regs .x25)).setMem
    (X.sp + 288#64) (X.regs .x26)).setMem (X.sp + 280#64) (X.regs .x27)).setMem (X.sp + 248#64) (X.regs .x12)).setMem
    (X.sp + 256#64) (X.m.getMem (X.regs .x10 + 16#64))

theorem fws {P : Word → Prop} {M M' : MachineState} {q v : Word} (h : FrameW P M M') (hq : P q) :
    FrameW P M (M'.setMem q v) := fun a ha => by
  rw [MachineState.getMem_setMem_ne fun e => ha (by subst e; exact hq)]
  exact h a ha

/-- The stack below the entry's `sp`. -/
def StkT (X : Ctx) (top a : Word) : Prop := X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat

theorem stkT_at {X : Ctx} {top : Word} (hs : SpOk X top) {o : Nat} (ho : o < 0x180) :
    StkT X top (X.sp + BitVec.ofNat 64 o) := by
  have := at_toNat hs ho
  unfold Ctx.at_ at this
  have := hs.1
  have := hs.2.1
  unfold StkT
  omega

theorem pro_stk {X : Ctx} {top : Word} (hs : SpOk X top) : FrameW (StkT X top) X.m (proM X) := by
  unfold proM
  repeat refine fws ?_ (stkT_at hs (by norm_num))
  exact FrameW.refl _ _

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h (by
  have := congrArg BitVec.toNat e
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)

theorem sm_off {M : MachineState} {t v : Word} {c d : Nat} (hc : c < 2 ^ 64) (hd : d < 2 ^ 64) (h : c ≠ d) :
    (M.setMem (t + BitVec.ofNat 64 d) v).getMem (t + BitVec.ofNat 64 c) = M.getMem (t + BitVec.ofNat 64 c) :=
  MachineState.getMem_setMem_ne fun he => ofNat_ne hc hd h ((BitVec.add_right_inj t).1 he)

/-- **The frame after the prologue.** -/
theorem pro_fr {X : Ctx} {top : Word} (hs : SpOk X top) (hS : X.env.Static X.m) {r : Reg → Word}
    (h2 : r .x2 = X.sp) : Fr X r (proM X) := by
  have hk := pro_stk hs
  have hl := X.env.layout
  have hx2 := hs.2.2.1
  refine ⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 13
  · exact hk.mono fun a ha => .inl ⟨ha.1, by rw [hx2]; exact ha.2⟩
  · exact X.env.static_frameW hS hk fun a ha => .inr (by unfold StkT at ha; omega)
  · unfold proM; simp only [MachineState.code_setMem]
  all_goals unfold proM Ctx.at_; simp (disch := omega) only [sm_off, MachineState.getMem_setMem_eq]

variable {X : Ctx} {need : Nat} {ret top : Word}

/-- The weight's point's `Vec` at the entry, owning blocks in use in the heap. -/
theorem pt_vec (hE : Entry X need ret top) : ∃ bp, EVecAtH X.m (X.regs .x10 + BitVec.ofNat 64
    GenF.Layouts.RingWeight.point) (X.w.point.map Model.limbs) bp ∧ ∀ b ∈ bp, b ∈ X.live ∧ InHeapB X.env b := by
  obtain ⟨⟨-, -, ⟨bs, ⟨bp, bc, rfl, hp, -⟩, hb⟩, -⟩, -⟩ := entry_pre hE
  exact ⟨bp, hp, fun b h => hb b (List.mem_append_left _ h)⟩

/-- **The header's words**: the point's length, the coefficients' pointer and count, both lengths below `2^60`. -/
theorem hdr (hE : Entry X need ret top) :
    X.m.getMem (X.regs .x10 + 16#64) = BitVec.ofNat 64 X.n ∧ X.m.getMem (X.regs .x10 + 32#64) = X.cp ∧
      X.m.getMem (X.regs .x10 + 40#64) = BitVec.ofNat 64 X.nc ∧ X.n < 2 ^ 60 ∧ X.nc < 2 ^ 60 := by
  obtain ⟨bp, ⟨cap, ptr, buf, ebs, -, -, hlp, hcp, -, hpt, -⟩, -⟩ := pt_vec hE
  obtain ⟨bc, ⟨cap', ptr', buf', ebs', -, -, hlc, hcc, -, hct, -⟩, -⟩ := coef_vec hE
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hpt hct hcp hcc hlp hlc
  refine ⟨?_, rfl, ?_, by unfold Ctx.n; omega, by unfold Ctx.nc; omega⟩
  · refine Eq.trans ?_ hlp; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  · refine Eq.trans ?_ hlc; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

/-- The point's pointer, the header's word at `point + Vec.ptr`. -/
def pp (X : Ctx) : Word := X.m.getMem (X.regs .x10 + 8#64)

/-- **The point's elements** at the entry, from `pp`. -/
theorem pt_list (hE : Entry X need ret top) : EListAtH X.m (pp X) (X.w.point.map Model.limbs) := by
  obtain ⟨bp, ⟨cap, ptr, buf, ebs, -, hptr, -, hlc, -, hlt, -, hel, he, -⟩, -⟩ := pt_vec hE
  have hpp : pp X = ptr := by
    rw [← hptr, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  rw [hpp]
  simp only [List.length_map] at hlc hel
  refine ⟨by simp only [List.length_map, GenF.Layouts.E.byteSize] at hlt ⊢; omega, fun k hk => ?_⟩
  exact (he k hk (by simp at hk; omega)).1

/-- **The point's bytes**: in the heap, 8-aligned, outside the call's write set. -/
theorem pt_win (hE : Entry X need ret top) (hn : 0 < X.n) :
    X.env.alloc.bottom ≤ (pp X).toNat ∧ (pp X).toNat + 16 * X.n ≤ X.env.alloc.top ∧ (pp X).toNat % 8 = 0 ∧
      ∃ b ∈ X.live, b.addr = (pp X).toNat ∧ (pp X).toNat + 16 * X.n ≤ b.addr + b.size := by
  obtain ⟨bp, ⟨cap, ptr, buf, ebs, -, hptr, -, hlc, -, -, hB, -, -, rfl⟩, hb⟩ := pt_vec hE
  have hpp : pp X = ptr := by
    rw [← hptr, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  rw [hpp]
  simp only [List.length_map] at hlc
  unfold Ctx.n at *
  rcases hB with ⟨h0, -⟩ | ⟨-, b, rfl, ha, hs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0; omega
  obtain ⟨hbl, ⟨hb1, hb2, hb3⟩⟩ := hb b (by simp)
  have hle := le_alignSize (GenF.Layouts.E.byteSize * cap)
  simp only [GenF.Layouts.E.byteSize] at hle hs
  exact ⟨by omega, by omega, by omega, b, hbl, ha, by omega⟩

/-- **The opening point's slice**: `a2` its length, below `2^60`. -/
theorem x_len (hE : Entry X need ret top) : X.regs .x12 = BitVec.ofNat 64 X.x.length ∧ X.x.length < 2 ^ 60 := by
  obtain ⟨⟨-, -, -, ⟨h1, ⟨hb, -⟩, -⟩, -⟩, -⟩ := entry_pre hE
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hb
  exact ⟨h1, by omega⟩

theorem shl16 {k : Nat} (h : k < 2 ^ 60) : BitVec.ofNat 64 k <<< 4 = BitVec.ofNat 64 (16 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [shl4 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem passes_zero (X : Ctx) : X.passes 0 = (0, X.w.point) := rfl

theorem ringEvalP_pos {X : Ctx} (hn : 0 < X.n) : ringEvalP X.w = alignSize (16 * X.n) := by
  unfold ringEvalP allocP
  split_ifs with h0
  · simp only [GenF.Layouts.E.byteSize] at h0; unfold Ctx.n at hn; omega
  · rfl

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- The memory at the `used` store (labels 36 to 42): the allocator's static and its `HoleList` in `0x20`, `0x10`,
`used` raised by the size returned. -/
def M2 (X : Ctx) (m1 : MachineState) : MachineState :=
  ((m1.setMem (X.sp + 16#64) (BitVec.ofNat 64 X.env.alloc.heap + 8#64)).setMem (X.sp + 32#64)
    (BitVec.ofNat 64 X.env.alloc.heap)).setMem (BitVec.ofNat 64 X.env.alloc.heap)
    (m1.getMem (BitVec.ofNat 64 X.env.alloc.heap) + m1.getMem (X.sp + 272#64))

/-- The memory at label 52: after the copy, `buf`'s size and pointer in `0x18`, `0x8`. -/
def Mf (X : Ctx) (m1 m3 : MachineState) : MachineState :=
  (m3.setMem (X.sp + 24#64) (BitVec.ofNat 64 (16 * X.n))).setMem (X.sp + 8#64) (m1.getMem (X.sp + 256#64))

/-- **The state at label 52**: the frame, `buf` holding the point, the lengths agreeing and positive, the total
`0` in `x8`, `x19`, the coefficients' count and pointer, `16 n`, the opening point's pointer, `buf`'s pointer. -/
def S52 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ X.x.length = X.n ∧ 0 < X.n ∧ (∃ bB, Bf X M bB) ∧
    EListAtH M (M.getMem (X.at_ 0x8)) (X.w.point.map Model.limbs) ∧
    r .x8 = 0#64 ∧ r .x19 = 0#64 ∧ r .x9 = BitVec.ofNat 64 X.nc ∧ r .x18 = X.cp ∧
    r .x20 = BitVec.ofNat 64 (16 * X.n) ∧ r .x21 = X.xp ∧ r .x22 = M.getMem (X.at_ 0x8)

/-- The point's bytes are outside the call's write set. -/
theorem pt_nw (hE : Entry X need ret top) (hn : 0 < X.n) {a : Word} (h1 : (pp X).toNat ≤ a.toNat)
    (h2 : a.toNat < (pp X).toNat + 16 * X.n) : ¬ StepW X.env X.live (X.regs .x2) a := by
  obtain ⟨p1, p2, -, b, hbl, hba, hbs⟩ := pt_win hE hn
  have hly := X.env.layout
  have hok := X.env.alloc_ok
  obtain ⟨-, -, hok3, -⟩ := hok
  rintro (⟨hw1, -⟩ | hw | ⟨hw1, hw2⟩ | ⟨-, -, hw⟩)
  · omega
  · exact hw
  · omega
  · exact hw ⟨b, hbl, List.not_mem_nil, by unfold Hole.Mem Hole.stop; omega⟩

/-- **The memory at label 52**: the frame, `buf` (its block from the allocation, the allocator after the `used`
store), the point copied into it. -/
theorem s52_mem (hs : SpOk X top) (hE : Entry X need ret top) (hae : X.env.alloc = AllocEnv.image) {g : LHeap}
    (hn : 0 < X.n) {m1 m3 : MachineState} {q : Nat} {g' : LHeap}
    (h14 : ∀ a, ¬(StepW X.env X.live X.sp a ∨ a = X.sp + 256#64 ∨ a = X.sp + 256#64 + 8 ∨
      a = X.sp + 256#64 + 16) → m1.getMem a = (proM X).getMem a)
    (h17 : m1.code = (proM X).code)
    (hN : AffNew X.env g X.live X.τ (16 * X.n) 8 q g' (X.sp + 256#64).toNat (BitVec.ofNat 64 X.env.alloc.heap) m1)
    (k14 : ∀ a, ¬StackW X.env X.sp (fun a => (m1.getMem (X.sp + 256#64)).toNat / 8 * 8 ≤ a.toNat ∧
      a.toNat < (m1.getMem (X.sp + 256#64)).toNat + 16 * X.n) a → m3.getMem a = (M2 X m1).getMem a)
    (k15 : X.env.Static m3)
    (k16 : ∀ k < 16 * X.n, m3.getByte (m1.getMem (X.sp + 256#64) + BitVec.ofNat 64 k) =
      (M2 X m1).getByte (pp X + BitVec.ofNat 64 k))
    (k18 : m3.code = (M2 X m1).code) {r : Reg → Word} (h2 : r .x2 = X.sp) :
    Fr X r (Mf X m1 m3) ∧ (∃ bB, Bf X (Mf X m1 m3) bB) ∧
      EListAtH (Mf X m1 m3) ((Mf X m1 m3).getMem (X.at_ 0x8)) (X.w.point.map Model.limbs) := by
  have hsp := hs.2.1
  have hlo := hs.1
  have hx2 := hs.2.2.1
  have hwf := hs.2.2.2
  unfold WinFacts at hwf
  have hly := X.env.layout
  have hSt : X.env.Static X.m := hE.1.2.2.1
  have hA8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by rw [hae]; rfl
  have e : ∀ o, o < 0x180 → (X.sp + BitVec.ofNat 64 o).toNat = X.sp.toNat + o := fun o ho => at_toNat hs ho
  have e256 := e 256 (by omega)
  have e272 : (X.sp + 272#64).toNat = (X.sp + 256#64).toNat + 16 := by rw [e 272 (by omega), e256]
  have hq : (m1.getMem (X.sp + 256#64)).toNat = q := hN.ptr _ rfl
  have hD0 := hN.done (X.sp + 272#64) e272
  have hD : AllocNew X.env g X.live X.τ (16 * X.n) 8 q g' (M2 X m1) :=
    (hD0.under (s' := X.sp + 16#64) (w := BitVec.ofNat 64 X.env.alloc.heap + 8#64) (by rw [e 16 (by omega)]; omega)
      (by rw [e 16 (by omega)]; omega)).under (s' := X.sp + 32#64) (w := BitVec.ofNat 64 X.env.alloc.heap)
      (by rw [e 32 (by omega)]; omega) (by rw [e 32 (by omega)]; omega)
  have hql := hD.lo
  have hqh := hD.hi
  have hq8 := hD.al8
  have hal := le_alignSize (16 * X.n)
  obtain ⟨p1, p2, p3, b, hbl, hba, hbs⟩ := pt_win hE hn
  have hdj : q + alignSize (16 * X.n) ≤ b.addr ∨ b.addr + b.size ≤ q := by
    have := disj_head hD.mem.1.2.2.1 hbl
    simpa only [Disj, Hole.stop] using this
  have hst : ∀ o, o < 0x180 → StepW X.env X.live (X.regs .x2) (X.sp + BitVec.ofNat 64 o) := fun o ho =>
    StepW.stack (by rw [e o ho]; omega) (by rw [e o ho, hx2]; omega)
  -- the frame
  have F1 : FrameW (StepW X.env X.live (X.regs .x2)) X.m (proM X) :=
    (pro_stk hs).mono fun a ha => StepW.stack ha.1 (by rw [hx2]; exact ha.2)
  have F2 : FrameW (StepW X.env X.live (X.regs .x2)) (proM X) m1 := fun a ha => h14 a fun hw => ha (by
    rcases hw with hw | rfl | rfl | rfl
    · exact hw.mono (fun b hb => hb) (by rw [hx2]; omega)
    · exact hst 256 (by omega)
    · rw [BitVec.add_assoc]; exact hst 264 (by omega)
    · rw [BitVec.add_assoc]; exact hst 272 (by omega))
  have F3 : FrameW (StepW X.env X.live (X.regs .x2)) m1 (M2 X m1) :=
    (((FrameW.refl _ _).setMem (hst 16 (by omega))).setMem (hst 32 (by omega))).setMem
      (StepW.static (by rw [hA8]) (by rw [hA8]; omega))
  have hblk : ∀ a : Word, q ≤ a.toNat → a.toNat < q + 16 * X.n → StepW X.env X.live (X.regs .x2) a :=
    fun a h1 h2 => hD.stepW (by simp only [Hole.Mem, Hole.stop]; omega)
  have F4 : FrameW (StepW X.env X.live (X.regs .x2)) (M2 X m1) m3 := fun a ha => k14 a fun hw => ha (by
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact StepW.stack h1 (by rw [hx2]; omega)
    · exact hblk a (by omega) (by omega))
  have F5 : FrameW (StepW X.env X.live (X.regs .x2)) m3 (Mf X m1 m3) :=
    ((FrameW.refl _ _).setMem (hst 24 (by omega))).setMem (hst 8 (by omega))
  have FW : FrameW (StepW X.env X.live (X.regs .x2)) X.m (Mf X m1 m3) :=
    (((F1.trans F2 fun _ h => h).trans F3 fun _ h => h).trans F4 fun _ h => h).trans F5 fun _ h => h
  -- the slots
  have nA : ∀ o, o < 0x180 → X.sp + BitVec.ofNat 64 o ≠ BitVec.ofNat 64 X.env.alloc.heap := fun o ho h => by
    have := congrArg BitVec.toNat h; rw [e o ho, hA8] at this; omega
  have hm3 : ∀ o, o < 0x180 → m3.getMem (X.sp + BitVec.ofNat 64 o) = (M2 X m1).getMem (X.sp + BitVec.ofNat 64 o) :=
    fun o ho => k14 _ fun hw => by
      rcases hw with ⟨-, h2⟩ | ⟨-, h2⟩
      · rw [e o ho] at h2; omega
      · rw [e o ho] at h2; omega
  have hsl : ∀ o, o < 0x180 → o ≠ 8 → o ≠ 16 → o ≠ 24 → o ≠ 32 → o ≠ 256 → o ≠ 264 → o ≠ 272 →
      (Mf X m1 m3).getMem (X.sp + BitVec.ofNat 64 o) = (proM X).getMem (X.sp + BitVec.ofNat 64 o) := by
    intro o ho h8 h16 h24 h32 h256 h264 h272
    unfold Mf
    rw [sm_off (by omega) (by omega) h8, sm_off (by omega) (by omega) h24, hm3 o ho]
    unfold M2
    rw [MachineState.getMem_setMem_ne (nA o ho), sm_off (by omega) (by omega) h32, sm_off (by omega) (by omega) h16]
    refine h14 _ fun hw => ?_
    rcases hw with hw | hw | hw | hw
    · exact slot_step hs ho hw
    · exact h256 (at_inj hs ho (by omega) hw)
    · rw [BitVec.add_assoc] at hw; exact h264 (at_inj hs ho (o' := 264) (by omega) hw)
    · rw [BitVec.add_assoc] at hw; exact h272 (at_inj hs ho (o' := 272) (by omega) hw)
  have hs8 : (Mf X m1 m3).getMem (X.at_ 0x8) = m1.getMem (X.sp + 256#64) := by
    show (Mf X m1 m3).getMem (X.sp + 8#64) = _
    unfold Mf; rw [MachineState.getMem_setMem_eq]
  have hcode : (Mf X m1 m3).code = X.m.code := by
    unfold Mf M2 proM at *
    simp only [MachineState.code_setMem] at *
    rw [k18, h17]
  have sv : ∀ o, o < 0x180 → 0x118 ≤ o → (Mf X m1 m3).getMem (X.at_ o) = (proM X).getMem (X.at_ o) :=
    fun o h1 h2 => hsl o h1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, -⟩ := pro_fr hs hSt h2
  refine ⟨⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, FW, ?_, hcode⟩, ⟨[⟨q, alignSize (16 * X.n)⟩],
    ?_, ?_, ?_, ?_, ?_, g', ⟨q, alignSize (16 * X.n)⟩ :: X.live, ?_, List.Perm.refl _, ?_, ?_⟩, ?_⟩
  rotate_left 13
  · exact X.env.static_setMem_stack (X.env.static_setMem_stack k15 (by rw [e 24 (by omega)]; omega))
      (by rw [e 8 (by omega)]; omega)
  · rw [hs8]; exact .inr ⟨by simp only [GenF.Layouts.E.byteSize]; omega, _, rfl, hq.symm, rfl⟩
  · rw [hs8, hq]; simp only [GenF.Layouts.E.byteSize]; omega
  · show (Mf X m1 m3).getMem (X.sp + BitVec.ofNat 64 16) = _
    unfold Mf
    rw [sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega), hm3 16 (by omega)]
    unfold M2
    rw [MachineState.getMem_setMem_ne (nA 16 (by omega)), sm_off (by omega) (by omega) (by omega)]
    exact MachineState.getMem_setMem_eq ..
  · show (Mf X m1 m3).getMem (X.sp + BitVec.ofNat 64 24) = _
    unfold Mf
    rw [sm_off (by omega) (by omega) (by omega)]
    exact MachineState.getMem_setMem_eq ..
  · show (Mf X m1 m3).getMem (X.sp + BitVec.ofNat 64 32) = _
    unfold Mf
    rw [sm_off (by omega) (by omega) (by omega), sm_off (by omega) (by omega) (by omega), hm3 32 (by omega)]
    unfold M2
    rw [MachineState.getMem_setMem_ne (nA 32 (by omega))]
    exact MachineState.getMem_setMem_eq ..
  · have G : FrameW (fun a => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) ∨
        (q ≤ a.toNat ∧ a.toNat < q + 16 * X.n)) (M2 X m1) m3 := fun a ha => k14 a fun hw => ha (by
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by omega⟩
      · exact .inr ⟨by omega, by omega⟩)
    refine (hD.keep ((G.setMem (.inl ⟨by rw [e 24 (by omega)]; omega, by rw [e 24 (by omega)]; omega⟩)).setMem
      (.inl ⟨by rw [e 8 (by omega)]; omega, by rw [e 8 (by omega)]; omega⟩)) fun a ha => ?_).mem
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact keepA_out hD.mem.1 ⟨.inr (by omega), .inr (by omega)⟩
      · exact hD.keepA (by simp only [Hole.Mem, Hole.stop]; omega)
  · simpa using hD.fresh
  · have := hD.top
    unfold ringEvalP allocP
    split_ifs with h0
    · simp only [GenF.Layouts.E.byteSize] at h0; unfold Ctx.n at hn; omega
    · exact this
  · -- the point copied
    have hP := pt_list hE
    have hk2 : FrameW (StepW X.env X.live (X.regs .x2)) X.m (M2 X m1) :=
      ((F1.trans F2 fun _ h => h).trans F3 fun _ h => h)
    have hP2 : EListAtH (M2 X m1) (pp X) (X.w.point.map Model.limbs) := elist_keep hP fun a h1 h2 =>
      hk2 a (pt_nw hE hn h1 (by unfold Ctx.n; simpa [GenF.Layouts.E.byteSize] using h2))
    have hc := copy_elems (mS := M2 X m1) (mD := m3) (d := m1.getMem (X.sp + 256#64)) (s := pp X)
      (pt := X.w.point) (by rw [hq]; exact hq8) p3 (by rw [hq]; unfold Ctx.n at *; omega)
      (by unfold Ctx.n at *; omega) k16 (fun k hk => by
        have := hP2.2 k (by simpa using hk)
        simpa [List.getElem_map, GenF.Layouts.E.byteSize] using this)
    have hP3 : EListAtH m3 (m1.getMem (X.sp + 256#64)) (X.w.point.map Model.limbs) :=
      ⟨by simp only [List.length_map, GenF.Layouts.E.byteSize]; rw [hq]; unfold Ctx.n at *; omega,
        fun k hk => by
          have := hc k (by simpa using hk)
          simpa [List.getElem_map, GenF.Layouts.E.byteSize] using this⟩
    rw [hs8]
    refine elist_keep hP3 fun a h1 h2 => ?_
    simp only [List.length_map, GenF.Layouts.E.byteSize] at h2
    rw [hq] at h1 h2
    unfold Mf
    have hnn : X.n = X.w.point.length := rfl
    rw [MachineState.getMem_setMem_ne (fun h => by rw [h, e 8 (by omega)] at h2; omega),
      MachineState.getMem_setMem_ne (fun h => by rw [h, e 24 (by omega)] at h2; omega)]
  · exact (sv 0x178 (by norm_num) (by norm_num)).trans f1
  · exact (sv 0x170 (by norm_num) (by norm_num)).trans f2
  · exact (sv 0x168 (by norm_num) (by norm_num)).trans f3
  · exact (sv 0x160 (by norm_num) (by norm_num)).trans f4
  · exact (sv 0x158 (by norm_num) (by norm_num)).trans f5
  · exact (sv 0x150 (by norm_num) (by norm_num)).trans f6
  · exact (sv 0x148 (by norm_num) (by norm_num)).trans f7
  · exact (sv 0x140 (by norm_num) (by norm_num)).trans f8
  · exact (sv 0x138 (by norm_num) (by norm_num)).trans f9
  · exact (sv 0x130 (by norm_num) (by norm_num)).trans f10
  · exact (sv 0x128 (by norm_num) (by norm_num)).trans f11
  · exact (sv 0x120 (by norm_num) (by norm_num)).trans f12
  · exact (sv 0x118 (by norm_num) (by norm_num)).trans f13

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Nat}

theorem s0 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k2 : AtV p i Q ret top rest 2 (updReg X.regs .x2 X.sp) X.m) : AtV p i Q ret top rest 0 X.regs X.m := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  unfold AtV
  rv_symTH hp stop [2] with [hL]
  exact k2

/-- The registers at label 21: `sp`, the header's words, `a2`, the opening point's pointer in `x21`. -/
def P42 (X : Ctx) (r : Reg → Word) : Prop :=
  r .x2 = X.sp ∧ r .x8 = X.m.getMem (X.regs .x10 + 8#64) ∧ r .x11 = X.m.getMem (X.regs .x10 + 16#64) ∧
    r .x18 = X.m.getMem (X.regs .x10 + 32#64) ∧ r .x9 = X.m.getMem (X.regs .x10 + 40#64) ∧
    r .x12 = X.regs .x12 ∧ r .x21 = X.regs .x11

/-- The memory at label 14: the thirteen callee-saved registers stored. -/
def saveM (X : Ctx) : MachineState :=
  ((((((((((((X.m.setMem (X.sp + 376#64) (X.regs .x1)).setMem (X.sp + 368#64) (X.regs .x8)).setMem
    (X.sp + 360#64) (X.regs .x9)).setMem (X.sp + 352#64) (X.regs .x18)).setMem (X.sp + 344#64) (X.regs .x19)).setMem
    (X.sp + 336#64) (X.regs .x20)).setMem (X.sp + 328#64) (X.regs .x21)).setMem (X.sp + 320#64) (X.regs .x22)).setMem
    (X.sp + 312#64) (X.regs .x23)).setMem (X.sp + 304#64) (X.regs .x24)).setMem (X.sp + 296#64) (X.regs .x25)).setMem
    (X.sp + 288#64) (X.regs .x26)).setMem (X.sp + 280#64) (X.regs .x27)

/-- The registers at label 14 that the rest of the prologue reads. -/
def P28 (X : Ctx) (r : Reg → Word) : Prop :=
  r .x2 = X.sp ∧ r .x10 = X.regs .x10 ∧ r .x11 = X.regs .x11 ∧ r .x12 = X.regs .x12

set_option rv_sym.heap true in
/-- Labels 1 to 13: the register saves. -/
theorem s1a (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (k28 : ∀ r, P28 X r → AtV p i Q ret top rest 28 r (saveM X)) :
    AtV p i Q ret top rest 2 (updReg X.regs .x2 X.sp) X.m := by
  have hs := hyp_spOk hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hsp := hs.2.1
  have hlo := hs.1
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hal := F.al
  have hx2 : X.regs .x2 = top := hE.1.1.2
  unfold AtV
  rv_symTH hp stop [28] with [hL]
  exact k28 _ ⟨rfl, rfl, rfl, rfl⟩

-- the header loads read through the register saves, each disjointness discharged by the executor
set_option maxHeartbeats 830000 in
set_option rv_sym.heap true in
/-- Labels 14 to 20: `a1` kept, `a2` stored, the header loaded. -/
theorem s1b (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (hx10 : top.toNat ≤ (X.regs .x10).toNat ∨ (X.regs .x10).toNat + 48 ≤ X.env.stackLimit.toNat)
    (hxw : (0x10000000 ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 48 ≤ 0x78000000) ∨
      (0xa0000000 ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 48 ≤ 0xc0000000))
    (k42 : ∀ r, P42 X r → AtV p i Q ret top rest 42 r (proM X)) (r : Reg → Word) (hr : P28 X r) :
    AtV p i Q ret top rest 28 r (saveM X) := by
  have hs := hyp_spOk hH
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hp := F.hp
  have hL := F.hL
  have hsp := hs.2.1
  have hlo := hs.1
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hal := F.al
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have e : ∀ c, c < 48 → (X.regs .x10 + BitVec.ofNat 64 c).toNat = (X.regs .x10).toNat + c := fun c hc =>
    toNat_add_ofNat (by omega)
  have w8 : inWindow (X.regs .x10 + 8#64) 8 = true := inWindow_iff.2 (by rw [e 8 (by omega)]; omega)
  have w16 : inWindow (X.regs .x10 + 16#64) 8 = true := inWindow_iff.2 (by rw [e 16 (by omega)]; omega)
  have w32 : inWindow (X.regs .x10 + 32#64) 8 = true := inWindow_iff.2 (by rw [e 32 (by omega)]; omega)
  have w40 : inWindow (X.regs .x10 + 40#64) 8 = true := inWindow_iff.2 (by rw [e 40 (by omega)]; omega)
  have e8 := e 8 (by omega)
  have e16 := e 16 (by omega)
  have e32 := e 32 (by omega)
  have e40 := e 40 (by omega)
  have hR := hr
  unfold P28 at hR
  unfold AtV saveM
  rv_introT hR
  rv_symTH hp stop [42] with [hL]
  exact k42 _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Labels 1 to 20: the prologue, from the saves to the header's words. -/
theorem s1 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top)
    (hx10 : top.toNat ≤ (X.regs .x10).toNat ∨ (X.regs .x10).toNat + 48 ≤ X.env.stackLimit.toNat)
    (hxw : (0x10000000 ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 48 ≤ 0x78000000) ∨
      (0xa0000000 ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + 48 ≤ 0xc0000000))
    (k42 : ∀ r, P42 X r → AtV p i Q ret top rest 42 r (proM X)) :
    AtV p i Q ret top rest 2 (updReg X.regs .x2 X.sp) X.m :=
  s1a X Q ret top rest hH (s1b X Q ret top rest hH hx10 hxw k42)

end P0

end Rv64mc.ProofF.Whir.RingWeight
