module

public import X86.Pilot.NewCall0CSteps29
public import X86.Pilot.NewCall0CRs0
public import X86.Pilot.NewCall0CW1773
import all X86.Pilot.NewCall0CW1773
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the tables' sumcheck (1773) and an error's heights (1798)

`s1773`: the heights' maximum (`hmxS_eval`: the binary's unsigned compares and `cmova` give `foldl max`), then
`replay_sumcheck(4, max, None)` (`rs_call0`), back at 1788. `s1798`: the heights to RDI, to their free (1615).
-/

namespace X86.Pilot.NewCall0CSteps30

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1773 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps23 X86.Pilot.PushKit

@[expose] public section

/-- `cmova` of two words below `2 ^ 64`: their maximum. -/
theorem cmova_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (!(BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) && !(BitVec.ofNat 64 a == BitVec.ofNat 64 b)) = true then
      BitVec.ofNat 64 a else BitVec.ofNat 64 b) = BitVec.ofNat 64 (max a b) := by
  have e1 : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
    rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have e2 : (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
    by_cases h : a = b
    · subst h
      simp
    · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h (by
        have := congrArg BitVec.toNat e
        rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)
      simp [h, this]
  rw [e1, e2]
  rcases Nat.lt_or_ge b a with h | h
  · have h1 : ¬a < b := by omega
    have h2 : ¬a = b := by omega
    simp only [h1, h2, decide_false, Bool.not_false, Bool.and_self, ↓reduceIte]
    rw [Nat.max_eq_left (by omega)]
  · rw [Nat.max_eq_right h]
    by_cases h1 : a < b
    · simp [h1]
    · have h2 : a = b := by omega
      simp [h2]

/-- **The heights' maximum** as the binary computes it. -/
theorem hmxS_eval [Labels] {E : Env} {h : Nat → Nat} : ∀ k, (∀ j ≤ k, h j < 2 ^ 64) →
    (∀ j ≤ k, (Sym.load 1 (8 * j) 8).eval E = BitVec.ofNat 64 (h j)) →
    (hmxS k).eval E = BitVec.ofNat 64 (((List.range (k + 1)).map h).foldl max 0) ∧
      ((List.range (k + 1)).map h).foldl max 0 < 2 ^ 64
  | 0, hb, hl => by
    have e : ((List.range 1).map h).foldl max 0 = h 0 := by simp
    rw [e]
    exact ⟨hl 0 (Nat.le_refl 0), hb 0 (Nat.le_refl 0)⟩
  | k + 1, hb, hl => by
    obtain ⟨ih, ihb⟩ := hmxS_eval k (fun j hj => hb j (by omega)) (fun j hj => hl j (by omega))
    have e : ((List.range (k + 1 + 1)).map h).foldl max 0 =
        max (((List.range (k + 1)).map h).foldl max 0) (h (k + 1)) := by
      rw [List.range_succ, List.map_append, List.foldl_append]
      rfl
    have hb1 := hb (k + 1) (Nat.le_refl _)
    rw [e]
    refine ⟨?_, by omega⟩
    show (if (SBool.and (.not (.cmp .ult .W64 (hmxS k) (.load 1 (8 * (k + 1)) 8)))
      (.not (.cmp .eq .W64 (hmxS k) (.load 1 (8 * (k + 1)) 8)))).eval E then (hmxS k).eval E
      else (Sym.load 1 (8 * (k + 1)) 8).eval E) = _
    simp only [SBool.eval, CmpOp.apply, low_W64]
    rw [ih, hl (k + 1) (Nat.le_refl _)]
    exact cmova_eq ihb hb1

variable [AllocModel] [XHost]

/-- The frame with R13 at 1247. -/
theorem m13 {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {st : MachineState} (hB : CB m i d0 st)
    (h13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247) (ret : BitVec 64) :
    Match (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret)
      ((init [3392] [(.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]).withAlign 0 4) st.data := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  have h0 : Match (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret)
      (init [3392] [(.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h13.trans (eval_ptr rfl 1247).symm, hB.rsp.trans (eval_ptr rfl 16).symm,
      trivial⟩ trivial trivial trivial
  exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])

/-- **An error's heights** (1798 to 1615). -/
theorem s1798 {k : Nat} (hp : Placed code k) : S1798 k := by
  intro m hpre hc i d0 _ st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1798c st.data := m13 hpre hX.cb hX.r13 _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  ok_split w1798c_ok with kp0 di0 r130 sp0 mem0 rg0
  walk_open hp w1798c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
  have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
  have hdi : st1.data.regs.get64 .rdi = word st.data.dmem (R m + BitVec.ofNat 64 32) :=
    (reg_of hm1 di0).trans (load_eq (r := 0) rfl hmR (by decide))
  exact .done _ ⟨hpc1, cb_dmem hX.cb he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16)),
    (reg_of hm1 r130).trans (eval_ptr rfl 1247), (reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp, hX.nr,
    by rw [he, hbx]; exact hX.blk, by rw [he, hdi]; exact hX.hb, by rw [hbx, hdi]; exact hX.ap⟩

/-- **Back from `sample`** (1773 to 1788): the tables' sumcheck over the heights' maximum. -/
theorem s1773 {k : Nat} (hp : Placed code k)
    (hrs : Spec (Labels.label X86.Code.F.Transcript_replay_sumcheck.sym) ReplaySc.PreImg fun m m' =>
      ReplaySc.Post m m' ∧ (ReplaySc.vOf m = 0 → ∀ q, live m'.dmem q = live m.dmem q)) : S1773 k := by
  intro m hpre hc i d0 t st h0 hX
  obtain ⟨g0, -, g2, g3, -, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hmR, hnR⟩ := mapR hpre hX.cb.cf.kept
  obtain ⟨r, w, hq, hns, hV, hT, h14, hbp, h56, h15⟩ := hX.ly
  have hH := hX.hs.hb
  have hnw := hH.nw
  unfold NoWrap at hnw
  have hnS : (st.data.regs.get64 .r15).toNat + 48 ≤ 2 ^ 64 := by rw [h15]; omega
  have hmS : Mapped st.data.dmem (st.data.regs.get64 .r15) 48 := by rw [h15]; exact hH.map
  have hfr : ∀ j < 48, d0.get? (st.data.regs.get64 .r15 + BitVec.ofNat 64 j) = none := fun j hj => by
    rw [h15]
    exact hH.fresh j hj
  have hpR := apart_fresh (by decide) (by decide) hnS hfr (mapR hpre hX.cb.k0).1
  unfold Apart at hpR
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .r15, 48)] (fun _ => 0)
    (Host.addrOf (k + 1788)).toBitVec
  have hwf : E.WF := by env_with [⟨hmR, hnR⟩, ⟨hmS, hnS⟩] [hpR]
  have hm : Match E S1773c st.data := by
    have h0' : Match E (init [3392, 48] [(.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.r13.trans (eval_ptr rfl 1247).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine ((h0'.withAlign (r := 0) (k := 4)
      (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias (r := 1) (o := 0) ?_).withAlias
      (r := 1) (o := 0) ?_
    · show st.data.regs.get64 .r15 = _
      rw [Env.base_eq (b := st.data.regs.get64 .r15) (n := 48) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
    · show E.load 0 32 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide), Env.base_eq (b := st.data.regs.get64 .r15) (n := 48) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h15]
  have hbd : ∀ j ≤ 5, hsM (cIn m i).z j < 2 ^ 64 := fun j hj => by
    have := hsM_le hX.hs.ck (k := j) (by omega)
    omega
  have hlh : ∀ j ≤ 5, (Sym.load 1 (8 * j) 8).eval E = BitVec.ofNat 64 (hsM (cIn m i).z j) := fun j hj => by
    refine (load_eq (r := 1) rfl hmS (by omega)).trans ?_
    rw [h15]
    exact hX.hs.hw j (by omega)
  obtain ⟨hmx, hmb⟩ := hmxS_eval (E := E) 5 hbd hlh
  ok_split w1773c_ok with kp0 ax0 r130 cx0 dx0 si0 di0 sp0 ra0 rg0 ww0
  walk_open hp w1773c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hT1 := hT.keep hpre hf1 fun q hq => .inl (by have := inLim1 hq; omega)
  have hbx1 : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
  refine rs_call0 hrs hpre hc h0 hX.cb (lim := [(0, 8, 16)]) (by decide) hf1 hk1 hm1.df hT1
    ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 1232))
    (c := 4) ((reg_of hm1 si0).trans rfl) (by decide) (by decide) (n := (szOf m i).hs.foldl max 0)
    ((reg_of hm1 dx0).trans hmx) hmb ((reg_of hm1 cx0).trans rfl) hpc1
    fun st2 hpc2 hB2 hcs hf2 hk2 hlv2 hok hno => ?_
  have hmR1 : Mapped st1.data.dmem (R m) 3392 := (mapR hpre (hX.cb.cf.kept.trans hk1)).1
  have hf := hf1.trans hf2
  have hcl : ∀ q, (InLim m [(0, 8, 16)] q ∨ ((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 16) ∨
      ((R m).toNat + 1232 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1560) ∨
      ((R m).toNat + 1568 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1576) ∨ InRange base size q) →
      ((Z m).toNat ≤ q.toNat ∧ (q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 1232 ≤ q.toNat ∧
        q.toNat < (R m).toNat + 1576)) ∨ InRange base size q := fun q hq => by
    rcases hq with hq | h | h | h | h
    · have := inLim1 hq
      exact .inl ⟨by omega, by omega⟩
    · exact .inl ⟨h.1, .inl h.2⟩
    · exact .inl ⟨by omega, .inr ⟨h.1, by omega⟩⟩
    · exact .inl ⟨by omega, .inr ⟨by omega, h.2⟩⟩
    · exact .inr h
  have kw : ∀ o, 16 ≤ o → o + 8 ≤ 1232 →
      word st2.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      rw [r_off hpre (by omega)]
      rcases hcl q hq with h | h
      · omega
      · have := nin_fr hpre hmR1 (.inl h)
        omega
  have hlv : live st2.data.dmem = live st.data.dmem :=
    hlv2.trans (fw_lv hpre (lim := [(0, 8, 16)]) (by decide) hf1)
  have hbx2 : st2.data.regs.get64 .rbx = st.data.regs.get64 .rbx := (hcs .rbx rfl).trans hbx1
  refine .done _ ⟨hpc2, hB2, (hcs .r13 rfl).trans ((reg_of hm1 r130).trans (eval_ptr rfl 1247)),
    ⟨r, w, hq, hns, ?_, ?_, ?_, ?_, hok, hno⟩, hX.y4, hX.dp, ?_⟩
  · exact hV.keep hpre (by decide) hf (fun q hq => by
      rcases hcl q hq with h | h
      · exact ⟨by omega, by omega, fun h0 hi => fresh_Z hpre hX.cb (hV.blk h0).fresh hi ⟨h.1, by omega⟩⟩
      · have := nin_fr hpre hmR1 (.inl h)
        exact ⟨by omega, by omega, fun h0 => nin_blk hpre hX.cb (hV.blk h0) (.inr (.inl h))⟩)
      (hk1.trans hk2) (fun q _ => congrFun hlv q) hbx2
  · rw [kw 480 (by decide) (by decide)]
    exact (hcs .r14 rfl).trans ((reg_all hm1 kp0 (q := .r14) (by simp)).trans h14)
  · exact (hcs .rbp rfl).trans ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans hbp)
  · rw [kw 56 (by decide) (by decide), kw 488 (by decide) (by decide)]
    exact h56
  · exact hX.hs.keep hpre hf (fun q hq => by
      rcases hcl q hq with h | h
      · exact ⟨nin_blk hpre hX.cb hX.hs.blk (.inl ⟨h.1, by omega⟩), nin_blk hpre hX.cb hX.hs.hb (.inl ⟨h.1, by omega⟩),
          by omega⟩
      · have := nin_fr hpre hmR1 (.inl h)
        exact ⟨nin_blk hpre hX.cb hX.hs.blk (.inr (.inl h)), nin_blk hpre hX.cb hX.hs.hb (.inr (.inl h)), by omega⟩)
      (hk1.trans hk2) (fun q _ => congrFun hlv q) hbx2
      ((hcs .r12 rfl).trans (reg_all hm1 kp0 (q := .r12) (by simp)))

end

end X86.Pilot.NewCall0CSteps30
