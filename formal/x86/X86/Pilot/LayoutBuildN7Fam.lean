module

public import X86.Pilot.LayoutBuildFnIface
public import X86.Pilot.LayoutBuildFlKit
public import X86.Pilot.DispatchAllocRg
public import X86.Pilot.NC7Inv1

/-!
# `cpu::layout::build`: `run_blocks`' dispatch family

`dispatch(held, New_call_7, &closure)` (the closure at frame 264: `&depth`, `&inputs`, `&keep`, `T7`) as an allocating
family `n7F`: stack `NC7Inv1.WIN + 41712` (`New_call_7`'s frame and its callees' windows); inputs every byte of data
memory at the dispatch entry outside the dispatch's window, the registry and the slots; range `s..e`'s outputs its
slots (`n7Out`); its result each slot a `Vec` of `oLen` words in a block fresh at the task's entry holding
`run_block`'s output (`SlotOk`), the range's blocks pairwise apart. `N7D`: what the dispatch entry knows;
`Nc7Tasks`: `New_call_7`'s contract on every range keeping `RegInv`, the hypothesis `newCall7D` discharges.
`dwin7`: `dwinS` for a task stack up to `stack + 64000` bytes.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
  X86.Pilot.DispatchAllocRg X86.Pilot.NC7Model
open X86.End (stackWin)

@[expose] public section

/-- Slots `s..e` of `T7`. -/
def n7Out (T7 : BitVec 64) (s e : Nat) (p : BitVec 64) : Prop :=
  InRange (T7 + BitVec.ofNat 64 (24 * s)) (24 * (e - s)) p

/-- Slot `g`'s block. -/
def sp7 (T7 : BitVec 64) (d : DataMem) (g : Nat) : BitVec 64 := word d (T7 + BitVec.ofNat 64 (24 * g + 8))

section
variable [AllocModel]

/-- `run_blocks`' task stack. -/
def n7S : Nat := NC7Inv1.WIN + 41712

/-- **Slot `g` done at `d`**: `(oLen, block, oLen)`, the block of `8 oLen` bytes fresh at `d0`, live, holding
`run_block`'s output for block `g`. -/
structure SlotOk (V : Vals) (m : MachineData) (T7 : BitVec 64) (d0 d : DataMem) (g : Nat) : Prop where
  cap : word d (T7 + BitVec.ofNat 64 (24 * g)) = BitVec.ofNat 64 oLen
  len : word d (T7 + BitVec.ofNat 64 (24 * g + 16)) = BitVec.ofNat 64 oLen
  ne : sp7 T7 d g ≠ 0
  nw : NoWrap (sp7 T7 d g) (8 * oLen)
  map : Mapped d (sp7 T7 d g) (8 * oLen)
  rg : Apart (sp7 T7 d g) (8 * oLen) base size
  fresh : ∀ i < 8 * oLen, d0.get? (sp7 T7 d g + BitVec.ofNat 64 i) = none
  lv : live d (sp7 T7 d g) = some (8 * oLen)
  val : ∀ j < oLen, word d (sp7 T7 d g + BitVec.ofNat 64 (8 * j)) = outWord depth (inpL V m) g false j

/-- **`run_blocks`' dispatch family.** -/
noncomputable def n7F (D : Nat) (V : Vals) (m : MachineData) (T7 : BitVec 64) : Family where
  S := n7S
  ro := fun d p => (d.dmem.get? p).isSome ∧ ¬InRange (stackWin (D + n7S) d) (D + n7S + 8) p ∧
    ¬InRange base size p ∧ ¬n7Out T7 0 (nHeld m) p
  out := fun _ s e p => n7Out T7 s e p
  post := fun _ s e m1 m1' => (∀ g, s ≤ g → g < e → SlotOk V m T7 m1.dmem m1'.dmem g) ∧
    ∀ g1 g2, s ≤ g1 → g1 < g2 → g2 < e → Apart (sp7 T7 m1'.dmem g1) (8 * oLen) (sp7 T7 m1'.dmem g2) (8 * oLen)

variable [XHostV]

/-- **What `run_blocks`' dispatch entry knows**: RSP the frame's base less 8, the closure at frame 264, `held` tasks,
`New_call_7`, `At780`'s memory facts. -/
structure N7D (D : Nat) (V : Vals) (m : MachineData) (B : Bufs) (T7 : BitVec 64) (d : MachineData) : Prop where
  rsp : rspOf d = B0 m
  data : dataOf d = F m + BitVec.ofNat 64 264
  nn : nOf d = nHeld m
  call : callOf d = Labels.label X86.Code.F.New_call_d2ffa4e2.sym
  fw : WordsAt d.dmem (F m) (fws m B ++ LFn m B T7)
  keep : d.dmem.get? (F m + BitVec.ofNat 64 240) = some 0
  cols : ColsP (fun c => c < 4 ∨ DoneB 6 c) V m d.dmem B
  bd : BodyF D V m B d
  t7 : Own m d.dmem T7 (24 * nHeld m)
  t7d : Disj (B.listF m ++ [(T7, 24 * nHeld m)])

variable (D : Nat) (TP : MachineData → Prop) (V : Vals)

/-- **`run_blocks`' tasks' contract** (`New_call_7`'s, keeping `RegInv`) at its dispatch. -/
def Nc7Tasks : Prop := ∀ m B T7 d, Pre D TP m → N7D D V m B T7 d → TasksRg (n7F D V m T7) d

variable {D TP V}

/-- A slot byte: in `T7`, fresh at the entry, apart from the registry, data memory at the dispatch entry. -/
theorem n7_out {m : MachineData} {B : Bufs} {T7 : BitVec 64} {d : MachineData} (hD : N7D D V m B T7 d) {s e : Nat}
    (he : e ≤ nHeld m) {p : BitVec 64} (hp : n7Out T7 s e p) :
    InRange T7 (24 * nHeld m) p ∧ m.dmem.get? p = none ∧ ¬InRange base size p ∧ (d.dmem.get? p).isSome := by
  have tO := hD.t7
  have hlt : s < e := by unfold n7Out InRange at hp; omega
  have h0 : 24 * nHeld m ≠ 0 := by omega
  obtain ⟨-, -, tm, tnw, tg, -⟩ := tO.2 h0
  have tnw' := tnw
  unfold NoWrap at tnw'
  have hin : InRange T7 (24 * nHeld m) p := by
    unfold n7Out at hp
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hp
    rw [inRange_iff tnw]
    omega
  exact ⟨hin, tO.none hin, fun hx => apX tg tnw base_nw hin hx, mapAt tm hin⟩

/-- **Distinct ranges' slots are apart.** -/
theorem n7_disj {m : MachineData} {B : Bufs} {T7 : BitVec 64} {d : MachineData} (hD : N7D D V m B T7 d)
    {s1 e1 s2 e2 : Nat} (hle : e1 ≤ s2) (he : e2 ≤ nHeld m) {p : BitVec 64} (h1 : n7Out T7 s1 e1 p)
    (h2 : n7Out T7 s2 e2 p) : False := by
  have tO := hD.t7
  have l1 : s1 < e1 := by unfold n7Out InRange at h1; omega
  have l2 : s2 < e2 := by unfold n7Out InRange at h2; omega
  have h0 : 24 * nHeld m ≠ 0 := by omega
  obtain ⟨-, -, -, tnw, -, -⟩ := tO.2 h0
  unfold NoWrap at tnw
  unfold n7Out at h1 h2
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h1 h2
  omega

end

/-! ## The stack -/

section
variable [AllocModel]

/-- **The stack at a dispatch from the frame**, for a task of up to `stack + 64000` bytes. -/
theorem dwin7 {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {d : MachineData}
    (hsp : rspOf d = B0 m) (hk : Kept m.dmem d.dmem) {S : Nat} (hS : S ≤ stack + 64000) :
    StackOk d (D + S) ∧ (rspOf d).toNat % 16 = 8 ∧
      (∀ p, InRange (stackWin (D + S) d) (D + S + 8) p →
        InRange (W D m) (wN D + 8) p ∧ (m.dmem.get? p).isSome ∧ p.toNat < (F m).toNat) ∧
      (∀ p, InRange (stackWin (D + S) d) (D + S) p → InRange (W D m) (wN D) p) ∧
      (∀ o j, 16 ≤ o → o ≤ 744 → j < 8 → ¬InRange (stackWin (D + S) d) (D + S) (F m + BitVec.ofNat 64 o +
        BitVec.ofNat 64 j)) ∧
      Apart (stackWin (D + S) d) (D + S + 8) base size := by
  have hN := nums h
  have r0 := hN.r0
  have top := hN.top
  have hb := hN.b0
  have hf := hN.f
  have hw := hN.w
  have al := h.al
  have big : 752 + D + S + 8 ≤ wN D := by unfold wN; omega
  have hsw : (stackWin (D + S) d).toNat = (rspOf m).toNat - 752 - (D + S) := by
    unfold stackWin
    rw [hsp, toNat_below (by rw [hb]; omega), hb]
  have e : stackWin (D + S) d = W D m + BitVec.ofNat 64 (wN D - 752 - (D + S)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hsw, toNat_add_ofNat _ _ (by rw [hw]; omega), hw]
    omega
  have wnw := h.wNw
  unfold NoWrap at wnw
  rw [hw] at wnw
  refine ⟨⟨by rw [hsp, hb]; omega, by rw [hsp, hb]; omega, ?_⟩, by rw [hsp, hb]; omega, fun p hp => ?_,
    fun p hp => ?_, fun o j h1 h2 hj hx => ?_, ?_⟩
  · have := (h.wMap.shift (o := wN D - 752 - (D + S)) (n' := D + S + 8) (by omega)).of_kept hk
    rwa [← e] at this
  · have hp' := (inRange_iff (by rw [hsw]; omega)).mp hp
    rw [hsw] at hp'
    have hin : InRange (W D m) (wN D + 8) p := (inRange_iff (by rw [hw]; omega)).mpr (by rw [hw]; omega)
    exact ⟨hin, mapAt h.wMap hin, by rw [hf]; omega⟩
  · have hp' := (inRange_iff (by rw [hsw]; omega)).mp hp
    rw [hsw] at hp'
    exact (inRange_iff (by rw [hw]; omega)).mpr (by rw [hw]; omega)
  · have hx' := (inRange_iff (by rw [hsw]; omega)).mp hx
    rw [hsw, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by rw [hf]; omega), hf]; omega),
      toNat_add_ofNat _ _ (by rw [hf]; omega), hf] at hx'
    omega
  · have wg := h.wG
    unfold Apart at wg ⊢
    rw [hw] at wg
    rw [hsw]
    omega

theorem n7S_le : n7S ≤ stack + 64000 := by unfold n7S NC7Inv1.WIN; omega

end

end

end X86.Pilot.LayoutBuild
