module

public import X86.Pilot.DigHStep

/-!
# `hints::digit_hints`: the store's walk

`turnS`: from `St`, the walk `wS`: the element stored, to the groups' head (`OH (g + 1)`), or after the last group the
header moved to `out` and the return.
-/

namespace X86.Pilot.DigH

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.PushSiteKit (elem2 shl4)
open X86.Pilot.DigHWalks X86.Code.F.Hints_digit_hints_05ea7afd

@[expose] public section

theorem rem_test [Labels] (E : Env) {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) (h1 : E.regs .r15 = BitVec.ofNat 64 a)
    (h2 : E.regs .r14 = BitVec.ofNat 64 b) :
    (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .sub .W64 (.reg .r15) (.reg .r14))
      (.bin .sub .W64 (.reg .r15) (.reg .r14))) (.lit 0))).eval E = !decide (a - b = 0) ∧
      (Sym.bin .sub .W64 (.reg .r15) (.reg .r14)).eval E = BitVec.ofNat 64 (a - b) := by
  have hs : (Sym.bin .sub .W64 (.reg .r15) (.reg .r14)).eval E = BitVec.ofNat 64 (a - b) := by
    show BinOp.apply .sub .W64 (E.regs .r15) (E.regs .r14) = _
    rw [h1, h2, subN hb]
  refine ⟨?_, hs⟩
  show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.bin .sub .W64 (.reg .r15) (.reg .r14)).eval E)
    ((Sym.bin .sub .W64 (.reg .r15) (.reg .r14)).eval E)) (BitVec.ofNat 64 0)) = _
  rw [hs, andZ, eqN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rfl

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem gs_succ {m : MachineData} {g : Nat} (hgl : gl m g = szOf m) :
    BitVec.ofNat 64 (gl m g) + gs m g = gs m (g + 1) := by
  unfold gs
  rw [hgl, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.succ_mul]

theorem g64 {m : MachineData} (hpre : Pre m) {g : Nat} (hg : g < nG m) : g + 1 < 2 ^ 64 := by
  have := (ng_iff hpre.s1 g).mp hg; have := len_lt m
  have : g ≤ g * szOf m := Nat.le_mul_of_pos_right _ hpre.s1
  omega

omit [AllocModel] [XHostV] in
theorem hhv (m : MachineData) : hv m + BitVec.ofNat 64 16 = B m + BitVec.ofNat 64 24 := by
  unfold hv; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The store's environment: well formed, matching. -/
theorem ES_ok {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {st : MachineState} (hS : St k m g st) :
    (ES m st.data g).WF ∧ Match (ES m st.data g) SS st.data := by
  have hP := hS.pt
  have hM := hP.mem
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := B_ok hpre hM.kept
  obtain ⟨slM, slN, sBA, sOA, hs, hpN⟩ := sl_ok hpre hM hS.room
  have hBO : Apart (B m) 104 (outOf m) 24 := by
    have := hpre.oW; unfold Apart at this ⊢; omega
  have hrsp := hP.rsp
  refine ⟨Env.wf_of ⟨⟨hBm, hBn⟩, ⟨slM, slN⟩, ⟨hpre.oM.of_kept hM.kept, hpre.oN⟩, trivial⟩ (by simp [sBA, sOA, hBO]),
    ?_⟩
  match_with using [SS, slotS, ES] [hrsp] []
  · show BinOp.apply .add .W64 (reg st.data .r12) (BinOp.apply .shl .W64 (reg st.data .rbx) (BitVec.ofNat 64 4)) =
      (ES m st.data g).base 1 + BitVec.ofInt 64 0
    rw [hP.r12, hP.rbx, shl4 (by have := g64 hpre hP.lt; omega), Env.base_eq (r := 1) rfl,
      show BitVec.ofInt 64 0 = 0#64 by decide,
      BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  · show (ES m st.data g).load 0 32 8 = (ES m st.data g).base 2 + BitVec.ofInt 64 0
    rw [load_eq (r := 0) rfl hBm (by decide), Env.base_eq (r := 2) rfl, show BitVec.ofInt 64 0 = 0#64 by decide,
      BitVec.add_zero]
    exact hP.words (32, outOf m) (by simp [ws])

/-- A store leaf's frame. -/
theorem sfr {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {st : MachineState} (hS : St k m g st)
    {S : SState} {st' : MachineState} (hwf : (ES m st.data g).WF) (hm' : Match (ES m st.data g) S st'.data)
    {lim : List (Nat × Nat × Nat)} (hww : writesWithin S lim = true) {Z : BitVec 64 → Prop}
    (hl : ∀ q ∈ lim, q = (0, 24, 32) ∨ q = (1, 0, 16) ∨ (q = (2, 0, 24) ∧ ∀ a, InRange (outOf m) 24 a → Z a)) :
    SameOutside st.data.dmem st'.data.dmem fun q => InRange (hv m + BitVec.ofNat 64 16) 8 q ∨
      InRange (sl st.data.dmem m g) 16 q ∨ Z q := by
  have hM := hS.pt.mem
  obtain ⟨hBm, hBn⟩ := B_ok hpre hM.kept
  obtain ⟨slM, slN, -, -, -, -⟩ := sl_ok hpre hM hS.room
  refine (hm'.sameOutside_within hwf hww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
  have hBn' := hBn
  have oN := hpre.oN
  unfold NoWrap at hBn' oN
  rcases hl p hp with rfl | rfl | ⟨rfl, hZ⟩
  · simp only [ES, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    left
    rw [hhv, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    exact ⟨h1, by omega⟩
  · simp only [ES, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    right; left
    rw [inRange_iff slN]
    exact ⟨by omega, h2⟩
  · simp only [ES, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    right; right
    exact hZ _ (by rw [inRange_iff (by omega)]; exact ⟨by omega, h2⟩)

/-- A store leaf's length and element. -/
theorem slen {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {st : MachineState} (hS : St k m g st)
    {S : SState} {st' : MachineState} (hwf : (ES m st.data g).WF) (hm' : Match (ES m st.data g) S st'.data)
    (hok : stOk S = true) :
    lenAt st'.data.dmem (hv m) = g + 1 ∧ elem st'.data.dmem (ptrAt st.data.dmem (hv m)) 2 g = el m g ∧
      word st'.data.dmem (B m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (g + 1) := by
  have hP := hS.pt
  obtain ⟨hBm, hBn⟩ := B_ok hpre hP.mem.kept
  have hg := g64 hpre hP.lt
  simp only [stOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨h24, h0'⟩, h8⟩, hrg⟩ := hok
  have hw24 : word st'.data.dmem (B m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (g + 1) := by
    rw [hm'.word hwf (r := 0) (sz := 104) (by rw [hrg]; rfl) rfl (by decide), h24]
    show BinOp.apply .add .W64 (reg st.data .rbx) (BitVec.ofNat 64 1) = _
    rw [hP.rbx, addN]
  refine ⟨?_, ?_, hw24⟩
  · unfold lenAt
    rw [hhv, hw24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [elem2, show ptrAt st.data.dmem (hv m) + BitVec.ofNat 64 (16 * g) = sl st.data.dmem m g from rfl]
    have w0' := hm'.word hwf (r := 1) (sz := 16) (o := 0) (by rw [hrg]; rfl) rfl (by decide)
    rw [BitVec.add_zero] at w0'
    rw [w0', hm'.word hwf (r := 1) (sz := 16) (o := 8) (by rw [hrg]; rfl) rfl (by decide), h0', h8]
    show [reg st.data .rbp, BitVec.ofNat 64 0] = _
    rw [hS.rbp]
    rfl

end

end X86.Pilot.DigH
