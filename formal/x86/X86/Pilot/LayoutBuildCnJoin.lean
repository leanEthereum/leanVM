module

public import X86.Pilot.LayoutBuildCnPre

/-!
# `cpu::layout::build`: the bytecode counters' tasks' results

`cn_out`: `FillCounts.Post` as the range's return in `cnF`; `cnTasks`: the tasks' contracts from `New_call_11`'s;
`cnJoin`: on the join each slot of window 3 `g_pow` at its count; `cnCols`: the columns with column 3 written;
`BodyF.keepQ`: `BodyF` through a step that may also write `q` and `virt`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel] [XHostV] {D : Nat} {TP : MachineData → Prop} {V : Vals} {m d m1 : MachineData} {B : Bufs}
  {s e : Nat}

/-- **The task's postcondition is its return in the family.** -/
theorem cn_out (h : Pre D TP m) (hD : CnD D V m B d) (hi : TaskIn (cnF D m B) d s e m1) (hs : s < e)
    (he : e ≤ nOf d) {m1' : MachineData} (hq : FillCounts.Post m1 m1') : TaskOut (cnF D m B) d s e m1 m1' := by
  obtain ⟨-, -, hbase, -, -, -, -, -, -, hgp, -, hsO, heO, hbcAt⟩ := cn_view h hD hi hs he
  have he' := he
  rw [hD.nn] at he'
  have hT := hD.tab
  have gO := hD.bd.own (B.G, 8 * gpn m) (by simp [Bufs.listF])
  obtain ⟨hw, hf, hsv⟩ := hq
  refine ⟨fun t h1 h2 => ?_, hf.mono fun p hp => ?_, hsv⟩
  · have hix := hT.idx t (by omega)
    have g0 : 8 * gpn m ≠ 0 := by omega
    obtain ⟨-, -, -, gnw, -, -⟩ := gO.2 g0
    have := hw t (by rw [hsO]; exact h1) (by rw [heO]; exact h2)
    rw [hbase] at this
    rw [this]
    unfold FillCounts.valAt
    rw [hgp, hbcAt t (by have := hT.len; omega)]
    have hwg : word m1.dmem (B.G + BitVec.ofNat 64 (8 * bc m t)) =
        word d.dmem (B.G + BitVec.ofNat 64 (8 * bc m t)) := word_congr fun j hj => by
      rw [addr_add]
      exact hi.shared _ (.inl (cn_gB h hD (inRange_self gnw (by omega))))
    rw [hwg]
    exact hD.bd.gV (bc m t) hix
  · rcases hp with hp | hp
    · unfold FillCounts.outOf at hp
      rw [hbase, hsO, heO] at hp
      exact .inl hp
    · exact .inr hp

/-- **`Tasks` from `New_call_11`'s contract.** -/
theorem cnTasks (h11 : Spec (Labels.label X86.Code.F.New_call_10801be7.sym) FillCounts.Pre FillCounts.Post)
    (h : Pre D TP m) (hD : CnD D V m B d) : Tasks (cnF D m B) d := by
  have h' : Spec (callOf d) FillCounts.Pre FillCounts.Post := by rw [hD.call]; exact h11
  exact tasks_of h' (fun _ _ _ hs he hi => cn_pre h hD hi hs he) fun _ _ _ _ hs he hi hq => cn_out h hD hi hs he hq

/-- **Each slot of window 3 `g_pow` at its count** on the join. -/
theorem cnJoin {d' : MachineData} (hD : CnD D V m B d) (hj : Joined (cnF D m B) d d') :
    ∀ t < wl m 3, word d'.dmem (wptr m B 3 + BitVec.ofNat 64 (8 * t)) = gp m (bc m t) := by
  intro t ht
  exact hj.each (Res := fun i dd => word dd (wptr m B 3 + BitVec.ofNat 64 (8 * i)) = gp m (bc m i))
    (fun s e m1 m1' _ _ _ hout i h1 h2 => hout.1 i h1 h2)
    (fun s e i dd dd' h1 h2 he hag hr => by
      rw [← hr]
      exact word_congr fun j hj => hag _ (by
        show cnOut m B s e _
        unfold cnOut
        rw [addr_add]
        exact inOff (by omega) (by omega))) t (by rw [hD.nn]; exact ht)

/-- **`BodyF` through a step writing `q` and `virt`** besides data memory at the entry, the registry and fresh
bytes. -/
theorem BodyF.keepQ (h : Pre D TP m) {d d' : MachineData} (hb : BodyF D V m B d) (cf : CallFrame m (F m) (ws m) d')
    (hkd : Kept d.dmem d'.dmem) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hX : QPX m B d.dmem X)
    (hl : ∀ b ∈ B.listF m, b.2 ≠ 0 → live d'.dmem b.1 = live d.dmem b.1) (kp : Keep D m d'.dmem) :
    BodyF D V m B d' := by
  have nc := h.ck.nc
  have qO := hb.own (B.Q, 8 * qn m) (by simp [Bufs.listF])
  have pO := hb.own (B.P, 8 * B.Pc) (by simp [Bufs.listF])
  have ap : ∀ i j, i < 5 → j < 5 → i ≠ j → ((B.listF m)[i]!).2 ≠ 0 → ((B.listF m)[j]!).2 ≠ 0 →
      Apart ((B.listF m)[i]!).1 ((B.listF m)[i]!).2 ((B.listF m)[j]!).1 ((B.listF m)[j]!).2 := fun i j hi hj hij =>
    by
      rw [getElem!_pos _ _ (by simp [Bufs.listF]; omega), getElem!_pos _ _ (by simp [Bufs.listF]; omega)]
      exact disj_idx hb.dj (by simp [Bufs.listF]; omega) (by simp [Bufs.listF]; omega) hij
  have gO := hb.own (B.G, 8 * gpn m) (by simp [Bufs.listF])
  have wO := hb.own (B.Wp, 16 * ncol m) (by simp [Bufs.listF])
  have iO := hb.own (B.I, 200 * nrows m) (by simp [Bufs.listF])
  have wG := fun i (hi : 8 * i + 8 ≤ 8 * gpn m) => ownWordQP gO qO pO (ap 0 1 (by decide) (by decide) (by decide))
    (ap 0 3 (by decide) (by decide) (by decide)) hf hX hi
  have wW := fun i (hi : 8 * i + 8 ≤ 16 * ncol m) => ownWordQP wO qO pO (ap 2 1 (by decide) (by decide) (by decide))
    (ap 2 3 (by decide) (by decide) (by decide)) hf hX hi
  have wI := fun i (hi : 8 * i + 8 ≤ 200 * nrows m) => ownWordQP iO qO pO
    (ap 4 1 (by decide) (by decide) (by decide)) (ap 4 3 (by decide) (by decide) (by decide)) hf hX hi
  refine ⟨cf, fun b hb' => (hb.own b hb').keep (hl b hb') hkd, hb.dj, fun i hi => ?_, fun c hc => ?_,
    inAt_keep hb.inp fun i hi => wI i hi, kp, hb.pc⟩
  · rw [wG i (by omega)]
    exact hb.gV i hi
  · obtain ⟨h1, h2⟩ := hb.wins c hc
    have e0 := wW (2 * c) (by omega)
    have e8 := wW (2 * c + 1) (by omega)
    rw [show 8 * (2 * c) = 16 * c by omega] at e0
    rw [show 8 * (2 * c + 1) = 16 * c + 8 by omega] at e8
    exact ⟨e8.trans h1, fun hn => e0.trans (h2 hn)⟩

end

end

end X86.Pilot.LayoutBuild
