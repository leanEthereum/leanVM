module

public import X86.Pilot.WhirCommitPDTKit5

/-!
# `commit_words`: the block loop's facts through a walk to a call and the callee

`LB.walk_lo`, `LN.walk_lo`: from a cut, a walk writing region 0 (to a call), then a callee writing `LoW` bytes of the
call's memory: the cut's facts at the callee's return.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

theorem limW_sub {l l' : List Nat} (hs : ∀ o ∈ l', o ∈ l) {lim : List (Nat × Nat × Nat)} (h : limW l lim = true) :
    limW l' lim = true := by
  unfold limW at h ⊢
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h ⊢
  exact fun r hr => ⟨(h r hr).1, fun o ho => (h r hr).2 o (hs o ho)⟩

section
variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
/-- `NotW` through a change of memory keeping the leaves' and the rows' frame words. -/
theorem NotW.of_fw {l : List Nat} {m : MachineData} {d d' : DataMem} {x : BitVec 64} (h : NotW l m d' x)
    (e176 : fw m d' 176 = fw m d 176) (e112 : fw m d' 112 = fw m d 112) (e120 : fw m d' 120 = fw m d 120) :
    NotW l m d x :=
  ⟨h.fws, by rw [← e176]; exact h.lb, fun h0 => by rw [← e120, ← e112]; exact h.rb (by rwa [e112])⟩

/-- **`LB` through a walk to a call and the callee.** -/
theorem LB.walk_lo [Labels] {SX : Nat} {m : MachineData} {p q : BitVec 64} {b len : Nat} {d : MachineData}
    (hpre : Pre SX m) (hSX : 16 ≤ SX) (h : LB SX m p q b len d) {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st : MachineState} {lim : List (Nat × Nat × Nat)}
    (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    (hww : writesWithin S lim = true) (hr : R[0]? = some (B0 m, 1168)) (hl : lim.all (fun p => p.1 == 0) = true)
    (hw : limW (tqW ++ lbW) lim = true) (hb1 : TB SX m p q st.data) {d' : MachineData}
    (hcf : CallFrame m (G m) (ws m) d') (hf : SameOutside st.data.dmem d'.dmem (LoW SX m st.data.dmem))
    (hk : Kept st.data.dmem d'.dmem) (hlv : ∀ x, (st.data.dmem.get? x).isSome → live d'.dmem x = live st.data.dmem x)
    (hrsp : rspOf d' = G m) (hlen : len ≤ (argsOf m).rc) (hrg : RegInv st.data.dmem → RegInv d'.dmem) :
    LB SX m p q b len d' := by
  have hf1 := frR hm hwf hww hr hl
  have hk1 := hm.kept hwf
  have hw0 : limW tq0W lim = true := limW_sub (fun o ho => List.mem_append_left _ (List.mem_append_left _ ho)) hw
  have e : ∀ o, o ∈ tq0W → fw m st.data.dmem o = fw m d.dmem o := fun o ho =>
    tq_fw hpre hSX (by decide) hf1 (fun x hx => (notTQ_lim hpre hSX h.tb.mf hw0 hx).2) (.inl ho)
  refine h.keep hpre hSX hcf (hf1.trans hf) (hk1.trans hk)
    (fun x hx => (hlv x (hk1 x hx)).trans (live_lim hpre hSX hw hf1 x)) hrsp hlen (fun x hx => ?_)
    (hrg ∘ rgOf (live_lim hpre hSX hw hf1) hk1)
  rcases hx with hx | hx
  · exact notB_lim hpre hSX h.tb hw hx
  · obtain ⟨h1, h2, h3, h4⟩ := notB_lo hpre hSX hb1 (l := tqW ++ lbW) (by decide) hx
    exact ⟨h1, h2.of_fw (e 176 (by simp [tq0W])) (e 112 (by simp [tq0W])) (e 120 (by simp [tq0W])), h3, h4⟩

/-- **`LN` through a walk to a call and the callee.** -/
theorem LN.walk_lo [Labels] {SX : Nat} {m : MachineData} {p q sb : BitVec 64} {b len : Nat} {d : MachineData}
    (hpre : Pre SX m) (hSX : 16 ≤ SX) (h : LN SX m p q b sb len d) {R : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} {st : MachineState} {lim : List (Nat × Nat × Nat)}
    (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    (hww : writesWithin S lim = true) (hr : R[0]? = some (B0 m, 1168)) (hl : lim.all (fun p => p.1 == 0) = true)
    (hw : limW (tqW ++ lbW ++ lnW) lim = true) (hb1 : TB SX m p q st.data) {d' : MachineData}
    (hcf : CallFrame m (G m) (ws m) d') (hf : SameOutside st.data.dmem d'.dmem (LoW SX m st.data.dmem))
    (hk : Kept st.data.dmem d'.dmem) (hlv : ∀ x, (st.data.dmem.get? x).isSome → live d'.dmem x = live st.data.dmem x)
    (hrsp : rspOf d' = G m) (hlen : len ≤ (argsOf m).rc) (hrg : RegInv st.data.dmem → RegInv d'.dmem) :
    LN SX m p q b sb len d' := by
  have hf1 := frR hm hwf hww hr hl
  have hk1 := hm.kept hwf
  have hw0 : limW tq0W lim = true :=
    limW_sub (fun o ho => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ho))) hw
  have e : ∀ o, o ∈ tq0W → fw m st.data.dmem o = fw m d.dmem o := fun o ho =>
    tq_fw hpre hSX (by decide) hf1 (fun x hx => (notTQ_lim hpre hSX h.lb.tb.mf hw0 hx).2) (.inl ho)
  refine h.keep hpre hSX hcf (hf1.trans hf) (hk1.trans hk)
    (fun x hx => (hlv x (hk1 x hx)).trans (live_lim hpre hSX hw hf1 x)) hrsp hlen (fun x hx => ?_)
    (hrg ∘ rgOf (live_lim hpre hSX hw hf1) hk1)
  rcases hx with hx | hx
  · exact notB_lim hpre hSX h.lb.tb hw hx
  · obtain ⟨h1, h2, h3, h4⟩ := notB_lo hpre hSX hb1 (l := tqW ++ lbW ++ lnW) (by decide) hx
    exact ⟨h1, h2.of_fw (e 176 (by simp [tq0W])) (e 112 (by simp [tq0W])) (e 120 (by simp [tq0W])), h3, h4⟩

end

end

end X86.Pilot.WhirCommit
