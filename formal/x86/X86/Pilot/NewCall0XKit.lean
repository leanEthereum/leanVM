module

public import X86.Pilot.NewCall0XComp
public import X86.Pilot.NewCall0Steps1
public import X86.Cfg.Tac2

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's frame through walks and calls

`XB` (what every cut keeps) from one state to the next: when the memory is the same (`xb_dmem`), through any change
whose bytes lie in the stack window, the registry or memory fresh since the head and miss the frame's words (`xb_move`),
through a walk writing region 0 away from those words (`xb_walk`, its writes decided by `xbLim`).
-/

namespace X86.Pilot.NewCall0XKit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1
  X86.Pilot.NewCall0XCuts

@[expose] public section

theorem sp_r (m : MachineData) (o : Nat) : SP m + BitVec.ofNat 64 o = R m + BitVec.ofNat 64 (16 + o) := by
  rw [SP, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The frame words `XB` keeps, as offsets from `R m`: the constants, the index, the saves and the return address. -/
def xbO : List Nat :=
  [832, 1072, 1080, 1088, 1096, 1104, 1112, 1120, 1128, 1136, 1144, 1152, 1160, 1168, 1176, 3336, 3344, 3352, 3360,
    3368, 3376, 3384]

/-- A walk's writes: region 0's ranges inside the frame, missing `xbO`'s words. -/
def xbLim (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ 3392) &&
    xbO.all fun o => decide (q.2.2 ≤ o) || decide (o + 8 ≤ q.2.1)

/-- A byte of a range is its base plus an offset. -/
theorem inRange_at (p q : BitVec 64) : p + BitVec.ofNat 64 (q - p).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- A byte of a block fresh in `d0` is not data memory of `d0`. -/
theorem fresh_at {d0 : DataMem} {p q : BitVec 64} {n : Nat} (hf : ∀ j < n, d0.get? (p + BitVec.ofNat 64 j) = none)
    (h : InRange p n q) : d0.get? q = none := by
  rw [← inRange_at p q]
  exact hf _ h

/-- A block fresh in `d0` is apart from data memory of `d0`. -/
theorem apart_fresh {d0 : DataMem} {p a : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n') (hp : NoWrap p n)
    (hf : ∀ j < n, d0.get? (p + BitVec.ofNat 64 j) = none) (hm : Mapped d0 a n') :
    Apart p n a n' := by
  unfold NoWrap at hp
  unfold Apart
  refine Classical.byContradiction fun hc => ?_
  simp only [not_or, Nat.not_le] at hc
  rcases Nat.lt_or_ge p.toNat a.toNat with h | h
  · have e : p + BitVec.ofNat 64 (a.toNat - p.toNat) = a + BitVec.ofNat 64 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    have h1 := hf (a.toNat - p.toNat) (by omega)
    have h2 := hm 0 hn'
    rw [e] at h1
    rw [h1] at h2
    exact absurd h2 (by decide)
  · have e : a + BitVec.ofNat 64 (p.toNat - a.toNat) = p + BitVec.ofNat 64 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    have h1 := hf 0 hn
    have h2 := hm (p.toNat - a.toNat) (by omega)
    rw [e, h1] at h2
    exact absurd h2 (by decide)

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- The stack window, data memory of the head's memory. -/
theorem z_d0 (hpre : Pre m) {st : MachineState} (h : XB m i d0 st) : Mapped d0 (Z m) (stack + KS + 8) :=
  hpre.kMap.of_kept h.k0

/-- A frame word's bytes: data memory of the head's memory. -/
theorem fw_d0 (hpre : Pre m) {st : MachineState} (h : XB m i d0 st) {o : Nat} (ho : o + 8 ≤ 3392) :
    Mapped d0 (R m + BitVec.ofNat 64 o) 8 ∧ NoWrap (R m + BitVec.ofNat 64 o) 8 := by
  obtain ⟨g0, -, g2, g3, g4, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  exact part_ok (z_d0 hpre h) hpre.kNw (Kept.refl _) (by rw [r_off hpre (by omega)]; omega)
    (by rw [r_off hpre (by omega)]; omega)

/-- A block fresh since the head misses the frame's words. -/
theorem fresh_xbO (hpre : Pre m) {st : MachineState} (h : XB m i d0 st) {p q : BitVec 64} {n : Nat}
    (hn : 0 < n) (hp : NoWrap p n) (hf : ∀ j < n, d0.get? (p + BitVec.ofNat 64 j) = none) (hq : InRange p n q) :
    ∀ o ∈ xbO, q.toNat < (R m).toNat + o ∨ (R m).toNat + o + 8 ≤ q.toNat := fun o ho => by
  have hlt : o + 8 ≤ 3392 := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  obtain ⟨hM, hN⟩ := fw_d0 hpre h hlt
  have hA := apart_fresh hn (by decide) hp hf hM
  have hp' := hp
  unfold NoWrap at hp'
  rw [inRange_iff hp'] at hq
  unfold Apart at hA
  rw [r_off hpre (by omega)] at hA
  omega

/-- **The same memory**: `XB` kept. -/
theorem xb_dmem {st st' : MachineState} (h : XB m i d0 st) (he : st'.data.dmem = st.data.dmem)
    (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = SP m) : XB m i d0 st' := by
  obtain ⟨rng, -, cf, cst, c1176, fr, kp, lv, k0⟩ := h
  refine ⟨rng, hrsp, ⟨?_, hdf.trans cf.df, ?_⟩, ?_, ?_, ?_, ?_, ?_, k0⟩ <;> rw [he]
  · exact cf.words
  · exact cf.kept
  · exact cst
  · exact c1176
  · exact fr
  · exact kp
  · exact lv

omit [AllocModel] in
theorem svWs_xbO {p : Nat × BitVec 64} (hp : p ∈ svWs m) : 3336 + p.1 ∈ xbO := by
  simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [xbO]

/-- **A change outside the frame's words**, inside the stack window, the registry or memory fresh since the head. -/
theorem xb_move (hpre : Pre m) {st st' : MachineState} (h : XB m i d0 st) {Y : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem Y)
    (hY : ∀ q, Y q → InRange (Z m) (stack + KS + 8) q ∨ InRange base size q ∨ d0.get? q = none)
    (hP : ∀ q, Y q → ∀ o ∈ xbO, q.toNat < (R m).toNat + o ∨ (R m).toNat + o + 8 ≤ q.toNat)
    (hk : Kept d0 st'.data.dmem) (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = SP m)
    (hlv : ∀ q, (d0.get? q).isSome → live st'.data.dmem q = live st.data.dmem q) : XB m i d0 st' := by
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

/-- A byte of the frame's region is not the registry's. -/
theorem r_not_reg (hpre : Pre m) {q : BitVec 64} (h : (R m).toNat ≤ q.toNat) (h' : q.toNat < (R m).toNat + 3392) :
    ∀ j < size, q ≠ base + BitVec.ofNat 64 j := by
  obtain ⟨g0, -, g2, g3, g4, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hg := hpre.kG
  have hb := base_nw (self := ‹AllocModel›)
  unfold Apart at hg
  unfold NoWrap at hb
  intro j hj e
  rw [e, toNat_add_ofNat _ _ (by omega)] at h h'
  omega

/-- **Through a walk** writing region 0 (the frame at `R m`) away from `xbO`'s words. -/
theorem xb_walk [Labels] (hpre : Pre m) {st st' : MachineState} (h : XB m i d0 st) {Rs : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine st.data Rs vars ret) S st'.data)
    (hwf : (Env.ofMachine st.data Rs vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hr : Rs[0]? = some (R m, 3392)) (hl : xbLim lim = true) (hrsp : rspOf st'.data = SP m) : XB m i d0 st' := by
  have hl' : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 3392 ∧ ∀ o ∈ xbO, q.2.2 ≤ o ∨ o + 8 ≤ q.2.1 :=
      fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hf := frR hm hwf hw hr (List.all_eq_true.mpr fun q hq => beq_iff_eq.mpr (hl' q hq).1)
  refine xb_move hpre h hf
    (fun q ⟨p, hp, h1, h2⟩ => .inl (r_in_Z hpre (by omega) (by have := (hl' p hp).2.1; omega)))
    (fun q ⟨p, hp, h1, h2⟩ o ho => by have := (hl' p hp).2.2 o ho; omega) (h.kp.trans (hm.kept hwf)) hm.df hrsp
    fun q _ => congrFun (live_congr fun j hj => hf _ fun ⟨p, hp, h1, h2⟩ =>
      r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by have := (hl' p hp).2.1; omega) j hj rfl) q

end

end X86.Pilot.NewCall0XKit
