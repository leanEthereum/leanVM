module

public import X86.Pilot.LayoutBuildN7Pre

/-!
# `cpu::layout::build`: `run_blocks`' tasks' contract (`Nc7Tasks`)

`nc7Tasks`: `New_call_7`'s contract with its blocks apart (`newCall7D`, at its label) gives `Nc7Tasks`, given the
`TP` item `N7Tab`: the precondition by `n7_pre`; the result read back through the closure in the task's view (each
slot `Done` is `SlotOk`, the rows read from the inputs' buffer are `V.inp`'s), the frame `XT` inside `TaskWA`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
  X86.Pilot.DispatchAllocRg X86.Pilot.NC7Model
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel] [XHost] {D : Nat} {TP : MachineData → Prop} {V : Vals}

/-- **`run_blocks`' tasks' contract** from `New_call_7`'s at its label. -/
theorem nc7Tasks
    (hspec : Spec (Labels.label X86.Code.F.New_call_7.sym)
      (fun m => NC7Img.PreRI m ∧
        Apart (NC7Inv1.slot m (NC7Inv1.sOf m)) (24 * (NC7Inv1.eOf m - NC7Inv1.sOf m)) (NC7Inv1.clo m) 32)
      (fun m m' => NC7Inv1.Post m m' ∧ DispatchAlloc.RegKept m m' ∧ (RegInv m.dmem → RegInv m'.dmem) ∧
        LBN7.ApB m m'.dmem (NC7Inv1.eOf m)))
    (htp : ∀ m, TP m → N7Tab D m) : Nc7Tasks D TP V := by
  intro m B T7 d h hD
  have hsp' : Spec (callOf d)
      (fun m1 => NC7Img.PreRI m1 ∧
        Apart (NC7Inv1.slot m1 (NC7Inv1.sOf m1)) (24 * (NC7Inv1.eOf m1 - NC7Inv1.sOf m1)) (NC7Inv1.clo m1) 32)
      (fun m1 m1' => (NC7Inv1.Post m1 m1' ∧ DispatchAlloc.RegKept m1 m1' ∧ LBN7.ApB m1 m1'.dmem (NC7Inv1.eOf m1)) ∧
        (RegInv m1.dmem → RegInv m1'.dmem)) := by
    rw [hD.call]
    exact Spec.post hspec fun _ _ _ ⟨a, b, c, e⟩ => ⟨⟨a, b, e⟩, c⟩
  refine tasksRg_of hsp' (fun s e m1 hs he hin => n7_pre h (htp m h.tp) hD hin hs he)
    fun s e m1 m1' hs he hin ⟨hpost, hrk, hap⟩ => ?_
  obtain ⟨hcl, hdp, hip, hkp, hop, hdep, hkb, hw0, hw1, hw2, hsO, heO, hlen⟩ := n7_view h hD hin.toIn hs he
  have hb := hD.bd
  have es : ∀ g, NC7Inv1.slot m1 g = T7 + BitVec.ofNat 64 (24 * g) := fun g => by unfold NC7Inv1.slot; rw [hop]
  have ep : ∀ g, word m1'.dmem (NC7Inv1.slot m1 g + BitVec.ofNat 64 8) = sp7 T7 m1'.dmem g := fun g => by
    rw [es, addr_add]
    rfl
  -- The rows read from the inputs' buffer.
  have iO := hb.own (B.I, 200 * nrows m) (by simp [Bufs.listF])
  have hinp : ∀ i l, l < 25 → NC7Inv1.inpOf m1 i l = inpL V m i l := fun i l hl => by
    unfold NC7Inv1.inpOf inpL
    simp only [hw0, ne_eq, not_true_eq_false, ite_false, hw1, hw2, rows]
    by_cases hi : i < nrows m
    · simp only [hi, ite_true]
      have i0 : 200 * nrows m ≠ 0 := by omega
      have t0 : 24 * nHeld m ≠ 0 → Apart B.I (200 * nrows m) T7 (24 * nHeld m) := fun t0 =>
        disj_idx hD.t7d (i := 4) (j := 5) (by simp [Bufs.listF]) (by simp [Bufs.listF]) (by decide) i0 t0
      have inw := (iO.2 i0).2.2.2.1
      rw [show (25 * i + l) / 25 = i by omega, show (25 * i + l) % 25 = l by omega,
        show 8 * (25 * i + l) = 200 * i + 8 * l by omega, ← hb.inp i hi l hl]
      refine word_congr fun j hj => ?_
      rw [addr_add]
      exact hin.toIn.shared _ (.inl (n7_roB h hD iO (fun _ => t0) (inRange_self inw (by omega))))
    · simp only [hi, ite_false]
  refine ⟨⟨fun g h1 h2 => ?_, fun g1 g2 h1 h12 h2 => ?_⟩, hpost.2.1.mono fun q hq => ?_, hrk, hpost.2.2⟩
  · have dn := hpost.1 g (by rw [hsO]; exact h1) (by rw [heO]; exact h2)
    have cap := dn.cap
    have len := dn.len
    have blk := dn.blk
    rw [es, hlen] at cap
    rw [es, addr_add, hlen] at len
    rw [ep, hlen] at blk
    refine ⟨cap, len, blk.ne, blk.nw, blk.map, blk.rg, blk.fresh, blk.lv, fun j hj => ?_⟩
    have v := dn.val j (by rw [hlen]; exact hj)
    rw [ep] at v
    rw [v]
    unfold NC7Inv1.outW
    rw [hdep, hkb]
    exact NC7Rg.outWord_congr hinp _ _ _ _
  · have a := hap g1 g2 (by rw [hsO]; exact h1) h12 (by rw [heO]; exact h2)
    unfold LBN7.bP at a
    rw [ep, ep, hlen] at a
    exact a
  · rcases hq with hq | hq | hq | hq
    · refine .inr (.inl ?_)
      show InRange (stackWin n7S m1) (n7S + 8) q
      unfold InRange NC7Inv1.WB at hq
      unfold InRange stackWin n7S
      omega
    · rw [hsO, heO, es] at hq
      exact .inl hq
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr hq))

end

end

end X86.Pilot.LayoutBuild
