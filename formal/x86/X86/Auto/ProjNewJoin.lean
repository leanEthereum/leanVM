module

public import X86.Auto.ProjNewPm
public meta import X86.Auto.ProjNewPm
public meta import X86.Sym

/-!
# `Projection::new`: back from `posix_memalign` to the join
-/

namespace X86.Auto.ProjNew

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot X86.Code.F.New_354f5ef1

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

theorem coreLeaf (hp : PreV m) {J : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {st : MachineState} {c : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2H k m 96 (allocO m 96 cW ++ J) c P g st) (hP : Core m g st.data) {st' : MachineState} {S : SState}
    (hr0 : c.rs[0]? = some (17, 96 + 8)) (hm : Match (c.envAt k g st.data) S st'.data) (hok : wrOkR 96 [] S
        = true) (hg : g' 23 = g 23) (hg30 : g' 30 = g 30) (hg20 : g' 20 = g 20) (hg21 : g' 21 = g 21) :
    Core m g' st'.data := by
  obtain ⟨d1, h1, hnz, h30, h23, hF, hF1, hL, hAl, hEff, hLq⟩ := hP
  have hfr := At2H.leafFr hA hr0 hm hok
  have hl1 : live st'.data.dmem = live st.data.dmem := live_fr hp hfr
  have hwc := hp.sep.cell (c := (W m, stack + 400)) (by simp [own])
  refine ⟨d1, Inv1.congr hg20 hg21 h1, hnz, by rw [hg30]; exact h30, by rw [hg]; exact h23, ?_, ?_, ?_,
      by rw [hg]; exact hAl, ?_, ?_⟩
  · rw [hg]
    exact ⟨hF.1, hF.2.1, hF.2.2.1.of_kept (hm.kept hA.wf), hF.2.2.2⟩
  · rw [hg]
    exact ⟨hF1.1, hF1.2.1, hF1.2.2.1.of_kept (hm.kept hA.wf), hF1.2.2.2⟩
  · rw [hg, congrFun hl1]; exact hL
  · rw [hg]
    refine ⟨?_, hEff.kept.trans (hm.kept hA.wf)⟩
    intro a ha
    have h2 : st'.data.dmem.get? a = st.data.dmem.get? a := by
      refine hfr a fun ⟨c', hc', hin⟩ => ?_
      rw [List.mem_singleton] at hc'
      subst hc'
      exact ha (.inl ⟨(W m, stack + 400), by simp [Wc], in_wi (fb_wi hp) hwc.2.1 hin⟩)
    rw [h2]
    exact hEff.same a ha
  · intro q hq
    rw [hg] at hq
    rw [congrFun hl1 q]
    exact hLq q hq

theorem step3 (hpl : Placed code k) (hp : PreV m) {J : List (BitVec 64 × Nat)} (hJ : J1 m J)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 96 (allocO m 96 cW ++ J) c2 (Inv2 m) g st) :
    Eventually (stepX) (fun st2 => ∃ J' g', J1 m J' ∧
      At2H k m 96 (allocO m 96 cW ++ J') c4 (Core m) g' st2) st := by
  refine hA.walk hpl w2 (by walk_ret) ?_
  auto_leaves cut
    (auto_toH hA c4 (Core m) [Core] with idN
     case el =>
       intro q hq
       have : c4.hregs = [] := by decide +kernel
       rw [this] at hq
       cases hq
     case inv =>
       exact coreLeaf (g' := g) hp hA hA.p.1 (by decide +kernel) hm (by decide +kernel) rfl rfl rfl rfl)
    trap
    (obtain ⟨⟨d1, h1, hnz, h30, h23, -⟩, h25⟩ := hA.p
     auto_no [])

end

end

end X86.Auto.ProjNew
