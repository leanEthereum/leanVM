module

public import X86.Pilot.NewCall0SComp
public import X86.Pilot.NewCall0XKit2

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanSPHINCS slot's frame through walks and calls

`SB` (what every cut keeps) from one state to the next: the same memory (`sb_dmem`), a change inside the stack
window, the registry or memory fresh since the head missing the frame's words (`sb_move`), a walk writing the frame
away from them (`sb_walk`); the hints at `SP m + 96` through a walk's writes missing their header (`hat_walk`); `SH`
through both (`sh_walk`, `sh_dmem`). As `NewCall0XKit` and `NewCall0XKit2` for a leanXMSS cut's `XB`.
-/

namespace X86.Pilot.NewCall0SKit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2
  X86.Pilot.NewCall0SCuts

@[expose] public section

/-- The frame's environment: region 0 the frame. -/
theorem env0 [AllocModel] {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (ret : BitVec 64) : (Env.ofMachine d [(R m, 3392)] (fun _ => 0) ret).WF := by
  obtain ⟨hmR, hnR⟩ := mapR hpre hk
  exact Env.wf_of ⟨⟨hmR, hnR⟩, trivial⟩ (List.pairwise_singleton _ _)

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **The same memory**: `SB` kept. -/
theorem sb_dmem {st st' : MachineState} (h : SB m i d0 st) (he : st'.data.dmem = st.data.dmem)
    (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = SP m) : SB m i d0 st' := by
  obtain ⟨rng, -, cf, cst, c1176, fr, kp, lv, k0, m0⟩ := h
  refine ⟨rng, hrsp, ⟨?_, hdf.trans cf.df, ?_⟩, ?_, ?_, ?_, ?_, ?_, k0, m0⟩ <;> rw [he]
  · exact cf.words
  · exact cf.kept
  · exact cst
  · exact c1176
  · exact fr
  · exact kp
  · exact lv

/-- **A change outside the frame's words**, inside the stack window, the registry or memory fresh since the head. -/
theorem sb_move (hpre : Pre m) {st st' : MachineState} (h : SB m i d0 st) {Y : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem Y)
    (hY : ∀ q, Y q → InRange (Z m) (stack + KS + 8) q ∨ InRange base size q ∨ d0.get? q = none)
    (hP : ∀ q, Y q → ∀ o ∈ xbO, q.toNat < (R m).toNat + o ∨ (R m).toNat + o + 8 ≤ q.toNat)
    (hk : Kept d0 st'.data.dmem) (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = SP m)
    (hlv : ∀ q, (d0.get? q).isSome → live st'.data.dmem q = live st.data.dmem q) : SB m i d0 st' := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  have kw : ∀ o ∈ xbO, word st'.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => by
      have hlt : o + 8 ≤ 3392 := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      refine keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => ?_
      rw [r_off hpre (by omega)]
      have := hP q hq o ho
      omega
  have kf : ∀ o ∈ xbO, fwd m st'.data.dmem o = fwd m st.data.dmem o := kw
  obtain ⟨rng, -, cf, cst, c1176, fr, kp, lv, k0, m0⟩ := h
  refine ⟨rng, hrsp, ⟨cf.words.keep hf fun p hp j hj hy => ?_, hdf.trans cf.df, k0.trans hk⟩, ?_,
    (kf 1176 (by simp [xbO])).trans c1176, (fr.trans hf).mono fun q hq => hq.elim id (hY q), hk,
    fun q hq => (hlv q hq).trans (lv q hq), k0, m0⟩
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
theorem sb_walk [Labels] (hpre : Pre m) {st st' : MachineState} (h : SB m i d0 st) {Rs : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine st.data Rs vars ret) S st'.data)
    (hwf : (Env.ofMachine st.data Rs vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hr : Rs[0]? = some (R m, 3392)) (hl : xbLim lim = true) (hrsp : rspOf st'.data = SP m) : SB m i d0 st' := by
  have hl' : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 3392 ∧ ∀ o ∈ xbO, q.2.2 ≤ o ∨ o + 8 ≤ q.2.1 :=
      fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hf := frR hm hwf hw hr (List.all_eq_true.mpr fun q hq => beq_iff_eq.mpr (hl' q hq).1)
  refine sb_move hpre h hf
    (fun q ⟨p, hp, h1, h2⟩ => .inl (r_in_Z hpre (by omega) (by have := (hl' p hp).2.1; omega)))
    (fun q ⟨p, hp, h1, h2⟩ o ho => by have := (hl' p hp).2.2 o ho; omega) (h.kp.trans (hm.kept hwf)) hm.df hrsp
    fun q _ => congrFun (live_congr fun j hj => hf _ fun ⟨p, hp, h1, h2⟩ =>
      r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by have := (hl' p hp).2.1; omega) j hj rfl) q

/-- A walk's writes in the frame. -/
def WY (m : MachineData) (lim : List (Nat × Nat × Nat)) (q : BitVec 64) : Prop :=
  ∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2

/-- A walk's ranges miss `n` bytes at offset `o` from `SP m`. -/
def offLim (o n : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  decide (16 + o + n ≤ 3392) && lim.all fun q => decide (q.2.2 ≤ 16 + o) || decide (16 + o + n ≤ q.2.1)

/-- **Bytes a walk misses**. -/
theorem off_walk (hpre : Pre m) {o n : Nat} {lim : List (Nat × Nat × Nat)} (hl : offLim o n lim = true) :
    ∀ j < n, ¬WY m lim (SP m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  intro j hj ⟨p, hp, h1, h2⟩
  simp only [offLim, Bool.and_eq_true, decide_eq_true_eq] at hl
  have := List.all_eq_true.mp hl.2 p hp
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add, r_off hpre (by omega)] at h1 h2
  omega

/-- Bytes through a walk that misses them. -/
theorem bytes_walk (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (WY m lim))
    {o n : Nat} (hl : offLim o n lim = true) :
    bytesOf d' (SP m + BitVec.ofNat 64 o) n = bytesOf d (SP m + BitVec.ofNat 64 o) n :=
  List.map_congr_left fun j hj => by rw [hf _ (off_walk hpre hl j (List.mem_range.mp hj))]

/-- A hasher through a walk that misses it. -/
theorem hv_walk (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (WY m lim))
    {o : Nat} {inp : List UInt8} (h : HVs d (SP m + BitVec.ofNat 64 o) inp) (hl : offLim o 344 lim = true) :
    HVs d' (SP m + BitVec.ofNat 64 o) inp :=
  HasherModel.HasherVal.congr h hf (off_walk hpre hl)

/-- The stack window, data memory of the head's memory. -/
theorem z_d0 (hpre : Pre m) {st : MachineState} (h : SB m i d0 st) : Mapped d0 (Z m) (stack + KS + 8) :=
  hpre.kMap.of_kept h.k0

/-- **The hints at `SP m + 96` through a walk's writes** in the frame, missing the header. -/
theorem hat_walk (hpre : Pre m) {st : MachineState} (hB : SB m i d0 st) {d' : DataMem} {hs : List Strm}
    (h : HAt d0 st.data.dmem (SP m + BitVec.ofNat 64 96) hs) {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside st.data.dmem d' fun q =>
      ∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hl : lim.all (fun q => decide (q.2.2 ≤ 3392) && (decide (q.2.2 ≤ 112) || decide (136 ≤ q.2.1))) = true)
    (hlv : live d' = live st.data.dmem) : HAt d0 d' (SP m + BitVec.ofNat 64 96) hs := by
  obtain ⟨g0, -, g2, g3, g4, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hl' : ∀ q ∈ lim, q.2.2 ≤ 3392 ∧ (q.2.2 ≤ 112 ∨ 136 ≤ q.2.1) := fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at this
    exact this
  have hM := part_ok (z_d0 hpre hB) hpre.kNw (Kept.refl _) (b := R m) (n := 3392) (by omega) (by omega)
  refine hat_move h hf (fun k hk ⟨l, hl'', h1, h2⟩ => ?_) (fun q ⟨l, hl'', h1, h2⟩ => ?_) fun q _ => by rw [hlv]
  · rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add, r_off hpre (by omega)] at h1 h2
    have := hl' l hl''
    omega
  · have := hl' l hl''
    have e := inRange_at (R m) q
    have hq : (q - R m).toNat < 3392 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
      omega
    rw [← e]
    exact hM.1 _ hq

/-- Stack bytes a change may write keeping `SH`: inside the stack window up to the frame's end, missing the frame's
words and the hints' header. -/
def StkY (m : MachineData) (q : BitVec 64) : Prop :=
  (Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392 ∧
    (q.toNat < (R m).toNat + 112 ∨ (R m).toNat + 136 ≤ q.toNat) ∧
    ∀ o ∈ xbO, q.toNat < (R m).toNat + o ∨ (R m).toNat + o + 8 ≤ q.toNat

/-- A byte of the stack window is not the registry's. -/
theorem z_not_reg (hpre : Pre m) {q : BitVec 64} (h : (Z m).toNat ≤ q.toNat) (h' : q.toNat < (R m).toNat + 3392) :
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

/-- **`SH` through a change of stack bytes** (`StkY`). -/
theorem sh_stack (hpre : Pre m) {st st' : MachineState} {hs : List Strm} (h : SH m i d0 hs st)
    {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem Y) (hY : ∀ q, Y q → StkY m q)
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = SP m) :
    SH m i d0 hs st' := by
  obtain ⟨g0, -, g2, g3, g4, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hlv : live st'.data.dmem = live st.data.dmem := live_congr fun j hj => hf _ fun hy => by
    have := hY _ hy
    exact z_not_reg hpre this.1 this.2.1 j hj rfl
  have hZ := z_d0 hpre h.sb
  refine ⟨sb_move hpre h.sb hf (fun q hq => .inl (by
      obtain ⟨h1, h2, -, -⟩ := hY q hq
      rw [inRange_iff g4]
      omega)) (fun q hq => (hY q hq).2.2.2) (h.sb.kp.trans hk) hdf hrsp (fun q _ => congrFun hlv q),
    hat_move h.h hf (fun k hk hy => ?_) (fun q hq => ?_) fun q _ => by rw [hlv]⟩
  · have := (hY _ hy).2.2.1
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add, r_off hpre (by omega)] at this
    omega
  · obtain ⟨h1, h2, -, -⟩ := hY q hq
    have e := inRange_at (Z m) q
    have hq' : (q - Z m).toNat < stack + KS + 8 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
      omega
    rw [← e]
    exact hZ _ hq'

/-- **A table at `SP m` through a change** missing its words. -/
theorem ws_stack (hpre : Pre m) {d d' : DataMem} {tbl : List (Nat × BitVec 64)} (h : WordsAt d (SP m) tbl)
    {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y) (hb : ∀ p ∈ tbl, p.1 + 24 ≤ 3392)
    (hY : ∀ q, Y q → ∀ p ∈ tbl, q.toNat < (R m).toNat + 16 + p.1 ∨ (R m).toNat + 16 + p.1 + 8 ≤ q.toNat) :
    WordsAt d' (SP m) tbl := fun p hp => by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  have hb' := hb p hp
  have hw := h p hp
  rw [sp_r] at hw ⊢
  refine (keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => ?_).trans hw
  rw [r_off hpre (by omega)]
  have := hY q hq p hp
  omega

/-- The hints' header and the frame's words: what a walk keeping `SH` must miss. -/
def shLim (lim : List (Nat × Nat × Nat)) : Bool :=
  xbLim lim && lim.all fun q => decide (q.2.2 ≤ 112) || decide (136 ≤ q.2.1)

/-- **`SH` through a walk** writing the frame away from the frame's words and the hints' header. -/
theorem sh_walk [Labels] (hpre : Pre m) {st st' : MachineState} {hs : List Strm} (h : SH m i d0 hs st)
    {S : SState} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hm : Match (Env.ofMachine st.data [(R m, 3392)] vars ret) S st'.data)
    (hwf : (Env.ofMachine st.data [(R m, 3392)] vars ret).WF) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hl : shLim lim = true) (hrsp : rspOf st'.data = SP m) : SH m i d0 hs st' := by
  have hl' := hl
  simp only [shLim, Bool.and_eq_true] at hl'
  have hf := frR hm hwf hw (r := 0) rfl (List.all_eq_true.mpr fun q hq => by
    have := List.all_eq_true.mp hl'.1 q hq
    simp only [Bool.and_eq_true] at this
    exact this.1.1)
  have hin : inF lim = true := List.all_eq_true.mpr fun q hq => by
    have := List.all_eq_true.mp hl'.1 q hq
    simp only [Bool.and_eq_true] at this
    simp only [Bool.and_eq_true]
    exact this.1
  refine ⟨sb_walk hpre h.sb hm hwf hw rfl hl'.1 hrsp, hat_walk hpre h.sb h.h hf (List.all_eq_true.mpr fun q hq => ?_)
    (live_walk hpre hf hin)⟩
  have h1 := List.all_eq_true.mp hl'.1 q hq
  have h2 := List.all_eq_true.mp hl'.2 q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, h1.1.2, true_and]
  exact h2

/-- **`SH` through the same memory**. -/
theorem sh_dmem {st st' : MachineState} {hs : List Strm} (h : SH m i d0 hs st) (he : st'.data.dmem = st.data.dmem)
    (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = SP m) : SH m i d0 hs st' :=
  ⟨sb_dmem h.sb he hdf hrsp, by rw [he]; exact h.h⟩

end

end X86.Pilot.NewCall0SKit
