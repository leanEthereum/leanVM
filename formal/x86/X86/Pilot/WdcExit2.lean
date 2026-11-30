module

public import X86.Pilot.WdcExit

/-!
# `derive_config`: `Err(QueryCountLadder)`, both vectors freed
-/

namespace X86.Pilot.WdcExit2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_derive_config
open X86.Pilot.WdcWalks X86.Pilot.WdcWalks2 X86.Pilot.WdcWalks3 X86.Pilot.WdcModel X86.Pilot.WdcKit
open X86.Pilot.WdcEntryKit X86.Pilot.WdcKit2 X86.Pilot.WdcLoopKit X86.Pilot.WdcExit

@[expose] public section

section
variable [AllocModel] [Host]

/-- The callee's stack of a call from the frame's base is in `Wr`. -/
theorem winWr {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m + BitVec.ofNat 64 8) {q : BitVec 64}
    (h : InRange (win d) stack q) : Wr m q := by
  obtain ⟨hw, hs⟩ := winAt hpre hsp
  obtain ⟨hB, hW, h0, h8, -⟩ := geo hpre
  have n2 : NoWrap (W 408 m) (stack + 408) := hpre.stk.wNw.mono (by omega)
  rw [inRange_iff (by omega), hw] at h
  exact .inr (.inr (.inl ((inRange_iff n2).mpr (by omega))))

omit [AllocModel] [Host] in
/-- One fact as `AllOf`. -/
theorem allOf1 {α : Type} {f : α → Prop} {a : α} (ha : f a) : AllOf f [a] := by
  simp only [AllOf]
  exact ⟨ha, trivial⟩

/-- A frame byte misses a `free`'s frame from the frame's base. -/
theorem freeX {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m + BitVec.ofNat 64 8) {p : BitVec 64} {c : Nat}
    (hb : Blk m d.dmem p c) {j : Nat} (hj1 : 8 ≤ j) (hj2 : j < 208) :
    ¬(InRange p (c * 8) (B m + BitVec.ofNat 64 j) ∨ InRange base size (B m + BitVec.ofNat 64 j) ∨
      InRange (win d) stack (B m + BitVec.ofNat 64 j)) := by
  obtain ⟨hw, hs⟩ := winAt hpre hsp
  obtain ⟨hB, -, h0, h8, -⟩ := geo hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  have ej : (B m + BitVec.ofNat 64 j).toNat = (B m).toNat + j := toNat_add_ofNat _ _ (by omega)
  rintro (h | h | h)
  · have hn := hb.nw
    unfold NoWrap at hn
    rw [inRange_iff hn, ej] at h
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc; omega
    · have ap := blk_out hb fm fn (by decide) hc
      unfold Apart at ap
      omega
  · exact not_inRange_of_apart fg fn base_nw hj2 h
  · rw [inRange_iff (by omega), ej, hw] at h
    omega

/-- **A `free` of a block from the frame's base**: the frame's words, the block's bytes and registry entry gone. -/
theorem freeStep {k i : Nat} {env : Env} {m : MachineData} (hpre : Pre m)
    (hfree : Spec (Labels.label "free") FreePre FreePost) {st : MachineState} (hpc : Stop.Ok env k st (.call "free" i))
    {ws' : List (Nat × BitVec 64)} (hws : ∀ q ∈ ws', 8 ≤ q.1 ∧ q.1 + 8 ≤ 208) (hcf : CallFrame m (B m) ws' st.data)
    (hsp : rspOf st.data = B m + BitVec.ofNat 64 8) {p : BitVec 64} {c : Nat} (hb : Blk m st.data.dmem p c)
    (hc : 0 < c) (hdi : st.data.regs.get64 .rdi = p) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m + BitVec.ofNat 64 16 →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) → CallFrame m (B m) ws' st'.data →
      SameOutside st.data.dmem st'.data.dmem (fun q => InRange p (c * 8) q ∨ InRange base size q ∨
        InRange (win st.data) stack q) →
      (∀ q, q ≠ p → live st'.data.dmem q = live st.data.dmem q) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hP := freePre hpre hcf.kept hcf.df hsp hb hc hdi
  have hl0 : live st.data.dmem (reg st.data .rdi) = some (c * 8) := by
    rw [show reg st.data .rdi = p from hdi]; exact hb.live
  have hnz : reg st.data .rdi ≠ 0 := by rw [show reg st.data .rdi = p from hdi]; exact hb.nz
  refine CallFrame.free hcf hpc hfree hP (X := fun q => InRange p (c * 8) q ∨ InRange base size q ∨
      InRange (win st.data) stack q) (Rf := InRange p (c * 8)) (fun d' hq => ?_) (fun q hq j hj hx => ?_)
    fun st2 hpc2 hsp2 hq hcfo hcs => ?_
  · obtain ⟨-, -, -, hA, hS⟩ := hq.2 _ hl0 hnz
    rw [show reg st.data .rdi = p from hdi] at hA hS
    exact ⟨hA, hS⟩
  · obtain ⟨o1, o2⟩ := hws q hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact freeX hpre hsp hb (j := q.1 + j) (by omega) (by omega) hx
  · obtain ⟨-, -, hlv, hA, -⟩ := hq.2 _ hl0 hnz
    rw [show reg st.data .rdi = p from hdi] at hA hlv
    have hk2 : Kept m.dmem st2.data.dmem := fun q hq' => by
      by_cases hin : InRange p (c * 8) q
      · rw [fresh_byte hb.fr hin] at hq'
        exact absurd hq' (by decide)
      · exact hcfo.kept q hin hq'
    exact cont st2 hpc2 (rsp_back hsp hsp2) hcs (CallFrame.rebase hcfo rfl hk2) hA hlv

omit [Host] in
/-- A block through a `free` of another. -/
theorem blk_free {m : MachineData} {d d' : DataMem} {p q : BitVec 64} {c c' : Nat} (hb : Blk m d p c) (hc : 0 < c)
    (hq : Blk m d q c') (hc' : 0 < c') (hap : Apart p (c * 8) q (c' * 8)) {Y : BitVec 64 → Prop}
    (hfr : SameOutside d d' (fun x => InRange q (c' * 8) x ∨ Y x)) (hY : ∀ i < c * 8, ¬Y (p + BitVec.ofNat 64 i))
    (hl : ∀ x, x ≠ q → live d' x = live d x) :
    Blk m d' p c ∧ ∀ i < c * 8, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := by
  have hne : p ≠ q := by
    intro h
    have := not_inRange_of_apart hap hb.nw hq.nw (i := 0) (by omega)
    rw [h, BitVec.add_zero] at this
    have hn := hq.nw
    unfold NoWrap at hn
    exact this ((inRange_iff hn).mpr (by omega))
  have hkp : ∀ i < c * 8, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := fun i hi =>
    hfr _ fun h => h.elim (not_inRange_of_apart hap hb.nw hq.nw hi) (hY i hi)
  refine ⟨⟨hb.nz, (hl p hne).trans hb.live, fun i hi => ?_, hb.nw, hb.ag, hb.fr⟩, hkp⟩
  rw [hkp i hi]
  exact hb.map i hi

/-- Back from the first `free` (directive 137): `Err(QueryCountLadder)` written, `folds` still owned. -/
structure AtF1 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 137)
  sh : Shape m
  ql : (ql m).toNat ≠ rounds (nOf m) + 1
  body : ∃ cF pF, Blk m st.data.dmem pF cF ∧ 1 ≤ cF ∧ cF ≤ 16 ∧ reg st.data .r15 = pF ∧
    CallFrame m (B m) (ws m ++ [(16, BitVec.ofNat 64 cF)]) st.data
  err : Err m st.data 17
  fr : SameOutside m.dmem st.data.dmem (Wr m)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16

/-- Back from the second `free` (directive 142). -/
structure AtF2 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 142)
  sh : Shape m
  ql : (ql m).toNat ≠ rounds (nOf m) + 1
  cf : CallFrame m (B m) (ws m) st.data
  err : Err m st.data 17
  fr : SameOutside m.dmem st.data.dmem (Wr m)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16

/-- The words with the folds' capacity lie in `[8, 208)`. -/
theorem ws16 {m : MachineData} {c : Nat} : ∀ q ∈ ws m ++ [(16, BitVec.ofNat 64 c)], 8 ≤ q.1 ∧ q.1 + 8 ≤ 208 := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · have := ws_off (m := m) q h
    omega
  · rw [List.mem_singleton] at h
    subst h
    exact ⟨show 8 ≤ 16 by decide, show 16 + 8 ≤ 208 by decide⟩

/-- **The error's writes and the rates' `free`**. -/
theorem stepR {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) {m : MachineData}
    (hpre : Pre m) {st : MachineState} (hE : AtE k m st) : Eventually (step1 Host.exe) (AtF1 k m) st := by
  obtain ⟨hB, hW, h0, h8, hal⟩ := geo hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  obtain ⟨cF, pF, lF, cL, pL, lL, hb, hcF, hcL, hr15⟩ := hE.body
  have hk := hb.cf.kept
  have oW := hpre.oW
  have oN := hpre.oNw
  unfold Apart at oW
  unfold NoWrap at oN
  let E := Env.ofMachine st.data [(B m, 208), (outOf m, 64)] (fun _ => 0) (Host.addrOf (k + 137)).toBitVec
  have hwf : E.WF := by env_with [⟨fm.of_kept hk, fn⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩] [hB, hW, h0, h8, oW, oN]
  have hrs : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := hE.rsp
  obtain ⟨h16, -, -, h48, h56, -⟩ := hdr_at hb.hd
  obtain ⟨w40, -, -, -, -⟩ := ws_at hb.cf.words
  have ld : ∀ o, o + 8 ≤ 208 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl (fm.of_kept hk) ho
  have hm : Match E SR st.data := by
    match_with using [SR] [hrs] [hB, hal]
    all_goals
      show E.load 0 40 8 = _
      rw [Env.base_eq (b := outOf m) (n := 64) rfl, ld 40 (by decide), w40, ofInt_natLit, add_ofNat_zero]
  ok_split wR_ok with rdi rsp kp e0 e8 ra ww rg
  have hc16 := hb.cL16
  walk_keep hp wR hwf hE.pc hm as st1 hm1 hc1 hpc1
  · exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval] at h
    rw [ld 48 (by decide), h48, eqv _ 0 (by omega) (by decide)] at h
    simp only [decide_eq_true_eq] at h
    omega
  have aOB : Apart (outOf m) 16 (B m) 208 := by unfold Apart; omega
  have hcf1 : CallFrame m (B m) (ws m ++ [(16, BitVec.ofNat 64 cF)]) st1.data :=
    CallFrame.walkA ⟨WordsAt.append hb.cf.words (fun p hp => by rw [List.mem_singleton] at hp; subst hp; exact h16),
      hb.cf.df, hb.cf.kept⟩ hm1 hwf ww (r := 0) rfl rfl (allOf2 (.inl rfl) (.inr aOB))
  have hfw : SameOutside st.data.dmem st1.data.dmem
      (fun q => InRange (B m + BitVec.ofNat 64 8) 8 q ∨ InRange (outOf m) 16 q) := by
    refine walkFr hm1 hwf ww fun q hq b sz hb' a h1 h2 => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> cases hb' <;> simp -failIfUnchanged only at h1 h2
    · exact .inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
        ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
    · exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have ag16 : Apart (outOf m) 16 base size := hpre.oG.mono (by decide) (Nat.le_refl _)
  have hl1 := live_walk hm1 hwf ww (allOf2 (fg.mono (by decide) (Nat.le_refl _)) ag16)
  have bX : ∀ {p : BitVec 64} {c : Nat}, Blk m st.data.dmem p c → ∀ i < c * 8,
      ¬(InRange (B m + BitVec.ofNat 64 8) 8 (p + BitVec.ofNat 64 i) ∨ InRange (outOf m) 16 (p + BitVec.ofNat 64 i)) :=
    fun hp i hi h => h.elim (blk_nfrA hpre hp (a := 8) (n := 8) (by decide) hi) fun h =>
      not_inRange_of_apart ((blk_out hp hpre.oMap hpre.oNw (by decide) (by omega)).mono (Nat.le_refl _) (by decide))
        hp.nw (hpre.oNw.mono (by decide)) hi h
  have bL1 : Blk m st1.data.dmem pL cL := blk_keep hb.bL hk1 (hl1 _)
  have bF1 : Blk m st1.data.dmem pF cF := blk_keep hb.bF hk1 (hl1 _)
  have o0 := hm1.word hwf (r := 1) (o := 0) (by rw [rg]; rfl) rfl (by decide)
  have o8 := hm1.word hwf (r := 1) (o := 8) (by rw [rg]; rfl) rfl (by decide)
  rw [e0] at o0
  rw [e8] at o8
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := by reg_fast [] []
  have hdi1 : st1.data.regs.get64 .rdi = pL := (reg_of hm1 rdi).trans ((ld 56 (by decide)).trans h56)
  refine freeStep hpre hfree hpc1 ws16 hcf1 hsp1 bL1 (by omega) hdi1 fun st2 hpc2 hsp2 hcs hcf2 hX hlv => ?_
  have hoX : ∀ o, o + 8 ≤ 16 → ∀ i < 8, ¬(InRange pL (cL * 8) (outOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
      InRange base size (outOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
      InRange (win st1.data) stack (outOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) := by
    intro o ho i hi hx
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    obtain ⟨hw, hs⟩ := winAt hpre hsp1
    have ej : (outOf m + BitVec.ofNat 64 (o + i)).toNat = (outOf m).toNat + (o + i) := toNat_add_ofNat _ _ (by omega)
    have aO := blk_out hb.bL hpre.oMap hpre.oNw (by decide) (by omega)
    have oG := hpre.oG
    have b0 := base_nw (self := ‹AllocModel›)
    have bn := hb.bL.nw
    unfold Apart at aO oG
    unfold NoWrap at b0 bn
    rcases hx with hx | hx | hx
    · rw [inRange_iff bn, ej] at hx; omega
    · rw [inRange_iff b0, ej] at hx; omega
    · rw [inRange_iff (by omega), ej, hw] at hx; omega
  obtain ⟨wm, -, -⟩ := win_part hpre (b := win st1.data) (n := stack)
    (by obtain ⟨hw', hs⟩ := winAt hpre hsp1; omega) (by obtain ⟨hw', hs⟩ := winAt hpre hsp1; omega)
  have bF2 := (blk_free bF1 (by omega) bL1 (by omega) hb.ap hX (fun i hi h =>
    h.elim (not_inRange_of_apart hb.bF.ag hb.bF.nw base_nw hi) (notIn_mapped wm (hb.bF.fr i hi))) hlv).1
  refine .done _ ⟨hpc2, hE.sh, hE.ql, ⟨cF, pF, bF2, hcF, hb.cF16, ?_, hcf2⟩, ⟨?_, ?_⟩, ?_, hsp2⟩
  · exact (hcs .r15 rfl).trans ((reg_all hm1 kp (by simp [kpP])).trans hr15)
  · rw [← add_ofNat_zero (outOf m)]
    exact (hX.word (hoX 0 (by decide))).trans (o0.trans rfl)
  · exact (hX.word (hoX 8 (by decide))).trans o8
  · refine ((hb.fr.trans hfw).trans hX).mono fun q hq => ?_
    rcases hq with (hq | hq | hq) | hq | hq | hq
    · exact hq
    · exact frWr hpre (a := 8) (n := 8) (by decide) hq
    · exact .inl ((inRange_iff oN).mpr (by rw [inRange_iff (by omega)] at hq; omega))
    · exact .inr (.inr (.inr (fresh_byte hb.bL.fr hq)))
    · exact .inr (.inl hq)
    · exact winWr hpre hsp1 hq

/-- **The folds' `free`**. -/
theorem stepF1 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hF : AtF1 k m st) :
    Eventually (step1 Host.exe) (AtF2 k m) st := by
  obtain ⟨hB, hW, h0, h8, hal⟩ := geo hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  obtain ⟨cF, pF, hbF, hcF, hc16, hr15, hcf⟩ := hF.body
  have hk := hcf.kept
  have oW := hpre.oW
  have oN := hpre.oNw
  unfold Apart at oW
  unfold NoWrap at oN
  let E := Env.ofMachine st.data [(B m, 208)] (fun _ => 0) (Host.addrOf (k + 142)).toBitVec
  have hwf : E.WF := by env_with [⟨fm.of_kept hk, fn⟩] []
  have hrs : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := hF.rsp
  have hm : Match E SF st.data := by match_with using [SF] [hrs] [hB, hal]
  ok_split wF_ok with d1 sp1 kp1 ra1 ww1 rg1 p2 sp2 ww2 rg2
  have h16 : word st.data.dmem (B m + BitVec.ofNat 64 16) = BitVec.ofNat 64 cF :=
    hcf.words _ (List.mem_append_right _ (List.mem_singleton_self _))
  walk_keep hp wF12 hwf hF.pc hm as st1 hm1 hc1 hpc1
  · exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval] at h
    rw [show E.load 0 16 8 = _ from load_eq rfl (fm.of_kept hk) (by decide), h16, eqv _ 0 (by omega) (by decide)] at h
    simp only [decide_eq_true_eq] at h
    omega
  have hcf1 : CallFrame m (B m) (ws m ++ [(16, BitVec.ofNat 64 cF)]) st1.data :=
    CallFrame.walk1 hcf hm1 hwf ww1 (r := 0) rfl rfl rfl
  have hfw : SameOutside st.data.dmem st1.data.dmem (fun q => InRange (B m + BitVec.ofNat 64 8) 8 q) := by
    refine walkFr hm1 hwf ww1 fun q hq b sz hb' a h1 h2 => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    cases hb'
    simp -failIfUnchanged only at h1 h2
    exact (inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
      ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hl1 := live_walk hm1 hwf ww1 (allOf1 (fg.mono (by decide) (Nat.le_refl _)))
  have bF1 : Blk m st1.data.dmem pF cF := blk_keep hbF hk1 (hl1 _)
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := by reg_fast [] []
  have hdi1 : st1.data.regs.get64 .rdi = pF := (reg_of hm1 d1).trans hr15
  refine freeStep hpre hfree hpc1 ws16 hcf1 hsp1 bF1 (by omega) hdi1 fun st2 hpc2 hsp2 hcs hcf2 hX hlv => ?_
  have hoX : ∀ o, o + 8 ≤ 16 → ∀ i < 8, ¬(InRange (B m + BitVec.ofNat 64 8) 8
      (outOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨ InRange pF (cF * 8)
      (outOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨ InRange base size (outOf m + BitVec.ofNat 64 o +
      BitVec.ofNat 64 i) ∨ InRange (win st1.data) stack (outOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) := by
    intro o ho i hi hx
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    obtain ⟨hw, hs⟩ := winAt hpre hsp1
    have ej : (outOf m + BitVec.ofNat 64 (o + i)).toNat = (outOf m).toNat + (o + i) := toNat_add_ofNat _ _ (by omega)
    have aO := blk_out hbF hpre.oMap hpre.oNw (by decide) (by omega)
    have oG := hpre.oG
    have b0 := base_nw (self := ‹AllocModel›)
    have bn := hbF.nw
    unfold Apart at aO oG
    unfold NoWrap at b0 bn
    rcases hx with hx | hx | hx | hx
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), ej, toNat_add_ofNat _ _ (by omega)] at hx
      omega
    · rw [inRange_iff bn, ej] at hx; omega
    · rw [inRange_iff b0, ej] at hx; omega
    · rw [inRange_iff (by omega), ej, hw] at hx; omega
  have e0 := hF.err.1
  have e8 := hF.err.2
  refine .done _ ⟨hpc2, hF.sh, hF.ql,
    ⟨WordsAt.sub hcf2.words fun p hp => List.mem_append_left _ hp, hcf2.df, hcf2.kept⟩, ⟨?_, ?_⟩, ?_, hsp2⟩
  · rw [← add_ofNat_zero (outOf m)]
    rw [← add_ofNat_zero (outOf m)] at e0
    exact ((hfw.trans hX).word (hoX 0 (by decide))).trans e0
  · exact ((hfw.trans hX).word (hoX 8 (by decide))).trans e8
  · refine ((hF.fr.trans hfw).trans hX).mono fun q hq => ?_
    rcases hq with (hq | hq) | hq | hq | hq
    · exact hq
    · exact frWr hpre (a := 8) (n := 8) (by decide) hq
    · exact .inr (.inr (.inr (fresh_byte hbF.fr hq)))
    · exact .inr (.inl hq)
    · exact winWr hpre hsp1 hq

/-- **The return after the frees**: `Err(QueryCountLadder)`. -/
theorem stepF2 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hF : AtF2 k m st) : Eventually (step1 Host.exe) (Ret m) st := by
  obtain ⟨hB, hW, h0, h8, hal⟩ := geo hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  have hk := hF.cf.kept
  let E := Env.ofMachine st.data [(B m, 208)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fm.of_kept hk, fn⟩] []
  have hrs : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := hF.rsp
  have hm : Match E SF st.data := by match_with using [SF] [hrs] [hB, hal]
  ok_split wF_ok with d1 sp1 kp1 ra1 ww1 rg1 p2 sp2 ww2 rg2
  obtain ⟨-, -, -, -, w200⟩ := ws_at hF.cf.words
  walk_keep hp wF22 hwf hF.pc hm as st1 hm1 hc1 hpc1
  have hfw : SameOutside st.data.dmem st1.data.dmem fun _ => False :=
    (hm1.sameOutside_within hwf ww2).mono fun q ⟨p, hp, _⟩ => by simp at hp
  have e0 := hF.err.1
  have e8 := hF.err.2
  exact .done _ ⟨exit_ret (r := 0) rfl (fm.of_kept hk) (by decide) w200 hpc1,
    exit_rsp hm1 rfl sp2 (by rw [← r_add 200 m, BitVec.add_assoc]; rfl), fun h => absurd hF.sh h,
    fun _ _ => ⟨(hfw.word fun _ _ h => h).trans e0, (hfw.word fun _ _ h => h).trans e8⟩,
    fun _ h => absurd h hF.ql, (hF.fr.trans hfw).mono fun q hq => hq.elim id False.elim,
    exit_saved hm1 rfl (fm.of_kept hk) p2 (pops_at hF.cf.words) (fun q hq hn => (pops_all q hq hn).elim),
    hk.trans (hm1.kept hwf), hm1.df.trans hF.cf.df⟩

/-- **`Err(QueryCountLadder)`**: the error path to the return. -/
theorem stepE {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hE : AtE k m st) :
    Eventually (step1 Host.exe) (Ret m) st :=
  Eventually.bind (stepR hp hfree hpre hE) fun _ h1 =>
    Eventually.bind (stepF1 hp hfree hpre h1) fun _ h2 => stepF2 hp hpre h2

end

end

end X86.Pilot.WdcExit2
