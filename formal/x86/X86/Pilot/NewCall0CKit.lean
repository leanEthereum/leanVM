module

public import X86.Pilot.NewCall0CComp
public import X86.Pilot.NewCall0XKit

/-!
# `New_call`: a child slot's frame through walks

`CB` (what every cut keeps) from one state to the next, as `NewCall0XKit` does for `XB`: the same memory (`cb_dmem`),
a change in the stack window, the registry or memory fresh since the head missing the frame's words (`cb_move`), a
walk writing region 0 away from them (`cb_walk`, its writes decided by `xbLim`).
-/

namespace X86.Pilot.NewCall0CKit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1
  X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0XKit

@[expose] public section

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- The frame's environment: region 0 the frame. -/
theorem env0 (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (ret : BitVec 64) :
    (Env.ofMachine d [(R m, 3392)] (fun _ => 0) ret).WF := by
  obtain ⟨hmR, hnR⟩ := mapR hpre hk
  exact Env.wf_of ⟨⟨hmR, hnR⟩, trivial⟩ (List.pairwise_singleton _ _)

/-- **The same memory**: `CB` kept. -/
theorem cb_dmem {st st' : MachineState} (h : CB m i d0 st) (he : st'.data.dmem = st.data.dmem)
    (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = SP m) : CB m i d0 st' := by
  obtain ⟨rng, -, cf, cst, c1176, fr, kp, lv, k0⟩ := h
  refine ⟨rng, hrsp, ⟨?_, hdf.trans cf.df, ?_⟩, ?_, ?_, ?_, ?_, ?_, k0⟩ <;> rw [he]
  · exact cf.words
  · exact cf.kept
  · exact cst
  · exact c1176
  · exact fr
  · exact kp
  · exact lv

/-- **A change outside the frame's words**, inside the stack window, the registry or memory fresh since the head. -/
theorem cb_move (hpre : Pre m) {st st' : MachineState} (h : CB m i d0 st) {Y : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem Y)
    (hY : ∀ q, Y q → InRange (Z m) (stack + KS + 8) q ∨ InRange base size q ∨ d0.get? q = none)
    (hP : ∀ q, Y q → ∀ o ∈ xbO, q.toNat < (R m).toNat + o ∨ (R m).toNat + o + 8 ≤ q.toNat)
    (hk : Kept d0 st'.data.dmem) (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = SP m)
    (hlv : ∀ q, (d0.get? q).isSome → live st'.data.dmem q = live st.data.dmem q) : CB m i d0 st' := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  have kw : ∀ o ∈ xbO, word st'.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => by
      have hlt : o + 8 ≤ 3392 := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      refine keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => ?_
      rw [r_off hpre (by omega)]
      have := hP q hq o ho
      omega
  have kf : ∀ o ∈ xbO, fwd m st'.data.dmem o = fwd m st.data.dmem o := kw
  obtain ⟨rng, -, cf, cst, c1176, fr, kp, lv, k0⟩ := h
  refine ⟨rng, hrsp, ⟨cf.words.keep hf fun p hp j hj hy => ?_, hdf.trans cf.df, k0.trans hk⟩, ?_,
    (kf 1176 (by simp [xbO])).trans c1176, (fr.trans hf).mono fun q hq => hq.elim id (hY q), hk,
    fun q hq => (hlv q hq).trans (lv q hq), k0⟩
  · obtain ⟨e, -⟩ := svWs_off hpre p hp j hj
    have := hP _ hy _ (svWs_xbO hp)
    omega
  · obtain ⟨c832, c1072, c1080, c1088, c1096, c1104, c1112, c1120, c1128, c1136, c1144, c1152, c1160, c1168⟩ := cst
    exact ⟨(kf 832 (by simp [xbO])).trans c832, (kf 1072 (by simp [xbO])).trans c1072,
      (kf 1080 (by simp [xbO])).trans c1080, (kf 1088 (by simp [xbO])).trans c1088,
      (kf 1096 (by simp [xbO])).trans c1096, (kf 1104 (by simp [xbO])).trans c1104,
      (kf 1112 (by simp [xbO])).trans c1112, (kf 1120 (by simp [xbO])).trans c1120,
      (kf 1128 (by simp [xbO])).trans c1128, (kf 1136 (by simp [xbO])).trans c1136,
      (kf 1144 (by simp [xbO])).trans c1144, (kf 1152 (by simp [xbO])).trans c1152,
      (kf 1160 (by simp [xbO])).trans c1160, (kf 1168 (by simp [xbO])).trans c1168⟩

/-- **Through a walk** writing region 0 (the frame at `R m`) away from `xbO`'s words. -/
theorem cb_walk [Labels] (hpre : Pre m) {st st' : MachineState} (h : CB m i d0 st) {Rs : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine st.data Rs vars ret) S st'.data)
    (hwf : (Env.ofMachine st.data Rs vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hr : Rs[0]? = some (R m, 3392)) (hl : xbLim lim = true) (hrsp : rspOf st'.data = SP m) : CB m i d0 st' := by
  have hl' : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 3392 ∧ ∀ o ∈ xbO, q.2.2 ≤ o ∨ o + 8 ≤ q.2.1 :=
      fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hf := frR hm hwf hw hr (List.all_eq_true.mpr fun q hq => beq_iff_eq.mpr (hl' q hq).1)
  refine cb_move hpre h hf
    (fun q ⟨p, hp, h1, h2⟩ => .inl (r_in_Z hpre (by omega) (by have := (hl' p hp).2.1; omega)))
    (fun q ⟨p, hp, h1, h2⟩ o ho => by have := (hl' p hp).2.2 o ho; omega) (h.kp.trans (hm.kept hwf)) hm.df hrsp
    fun q _ => congrFun (live_congr fun j hj => hf _ fun ⟨p, hp, h1, h2⟩ =>
      r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by have := (hl' p hp).2.1; omega) j hj rfl) q

end

end X86.Pilot.NewCall0CKit
