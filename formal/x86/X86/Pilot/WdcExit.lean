module

public import X86.Pilot.WdcLoop2
public import X86.Pilot.WdcWalks3

/-!
# `derive_config`: the folds' push and the loop's test, the success copy

From the folds' push: the next turn's head, the error path (129) when the query count is not `rounds + 1`, or `Ok`.
-/

namespace X86.Pilot.WdcExit

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_derive_config_72b21fcd
open X86.Pilot.WdcWalks X86.Pilot.WdcWalks2 X86.Pilot.WdcWalks3 X86.Pilot.WdcModel X86.Pilot.WdcKit
open X86.Pilot.WdcEntryKit X86.Pilot.WdcKit2 X86.Pilot.WdcLoopKit X86.Pilot.WdcGrow X86.Pilot.WdcLoop
open X86.Pilot.WdcLoop2

@[expose] public section

/-- Four facts as `AllOf`. -/
theorem allOf4 {α : Type} {f : α → Prop} {a b c e : α} (ha : f a) (hb : f b) (hc : f c) (he : f e) :
    AllOf f [a, b, c, e] := by
  simp only [AllOf]
  exact ⟨ha, hb, hc, he, trivial⟩

section
variable [AllocModel] [XHostV]

/-- The error path (directive 129): the query count not `rounds + 1`, both vectors' blocks owned. -/
structure AtE (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 129)
  sh : Shape m
  ql : (ql m).toNat ≠ rounds (nOf m) + 1
  body : ∃ cF pF lF cL pL lL, Body m cF pF lF cL pL lL st.data ∧ 1 ≤ cF ∧ 1 ≤ cL ∧ reg st.data .r15 = pF
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16

omit [AllocModel] in
/-- The words the loop keeps, one by one. -/
theorem ws_at {m d : MachineData} (h : WordsAt d.dmem (B m) (ws m)) :
    word d.dmem (B m + BitVec.ofNat 64 40) = outOf m ∧ word d.dmem (B m + BitVec.ofNat 64 72) = qp m ∧
      word d.dmem (B m + BitVec.ofNat 64 80) = ql m ∧ word d.dmem (B m + BitVec.ofNat 64 88) = nx m ∧
      word d.dmem (B m + BitVec.ofNat 64 200) = word m.dmem (rspOf m) :=
  ⟨h (40, outOf m) (by simp [ws]), h (72, qp m) (by simp [ws]), h (80, ql m) (by simp [ws]),
    h (88, nx m) (by simp [ws]), h (200, word m.dmem (rspOf m)) (by simp [ws, ws0])⟩

omit [AllocModel] in
/-- The pops of the exit read the caller's registers. -/
theorem pops_at {m d : MachineData} (h : WordsAt d.dmem (B m) (ws m)) :
    ∀ p ∈ popsE, p.2 + 8 ≤ 208 ∧ word d.dmem (B m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := by
  intro p hp
  simp only [popsE, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, h (152, reg m .rbx) (by simp [ws, ws0])⟩
  · exact ⟨by decide, h (192, reg m .rbp) (by simp [ws, ws0])⟩
  · exact ⟨by decide, h (160, reg m .r12) (by simp [ws, ws0])⟩
  · exact ⟨by decide, h (168, reg m .r13) (by simp [ws, ws0])⟩
  · exact ⟨by decide, h (176, reg m .r14) (by simp [ws, ws0])⟩
  · exact ⟨by decide, h (184, reg m .r15) (by simp [ws, ws0])⟩

omit [AllocModel] [XHostV] in
/-- Every callee-saved register is popped. -/
theorem pops_all : ∀ q, calleeSaved q = true → q ∉ popsE.map Prod.fst → False := by
  intro q hq hn
  apply hn
  have := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [popsE]

/-- The success walk's writes. -/
def YS (m : MachineData) (pF : BitVec 64) (L : Nat) (q : BitVec 64) : Prop :=
  InRange (B m + BitVec.ofNat 64 32) 8 q ∨ InRange (B m + BitVec.ofNat 64 96) 48 q ∨
    InRange (pF + BitVec.ofNat 64 (8 * L)) 8 q ∨ InRange (outOf m) 64 q

/-- A block's byte, other than `folds[L]`, misses the success walk's writes. -/
theorem ys_blk {m : MachineData} (hpre : Pre m) {d : DataMem} {pF p : BitVec 64} {cF c L : Nat}
    (hF : Blk m d pF cF) (hL : L < cF) (hp : Blk m d p c) (hap : Apart p (c * 8) pF (cF * 8)) {i : Nat}
    (hi : i < c * 8) : ¬YS m pF L (p + BitVec.ofNat 64 i) := by
  have ho := blk_out hp hpre.oMap hpre.oNw (by decide) (by omega)
  rintro (h | h | h | h)
  · exact blk_nfrA hpre hp (a := 32) (n := 8) (by decide) hi h
  · exact blk_nfrA hpre hp (a := 96) (n := 48) (by decide) hi h
  · exact blk_nelem hF hp hap hL hi h
  · exact not_inRange_of_apart ho hp.nw hpre.oNw hi h

/-- The success walk's writes are in `Wr`. -/
theorem ys_wr {m : MachineData} (hpre : Pre m) {d : DataMem} {pF : BitVec 64} {cF L : Nat} (hF : Blk m d pF cF)
    (hL : L < cF) {q : BitVec 64} (h : YS m pF L q) : Wr m q := by
  rcases h with h | h | h | h
  · exact frWr hpre (by decide) h
  · exact frWr hpre (by decide) h
  · exact elemWr hF hL h
  · exact .inl h

omit [AllocModel] [XHostV] in
/-- A word of a small number. -/
theorem toNat_small {c : Nat} (h : c ≤ 16) : (BitVec.ofNat 64 c).toNat = c := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **The folds' push and the loop's test**: the next turn's head, the error path, or `Ok`. -/
theorem stepQ {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {L : Nat} {st : MachineState}
    (hQ : AtQ2 k m L st) :
    Eventually (stepX) (fun s => Ret m s ∨ (L < rounds (nOf m) ∧ AtH k m (L + 1) s) ∨ AtE k m s) st := by
  obtain ⟨hB, hW, h0, h8, hal⟩ := geo hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  obtain ⟨cF, pF, cL, pL, hb, hlt, hrbp, hr12⟩ := hQ.body
  have hk := hb.cf.kept
  have hL1 := hQ.L1
  have hLc := hQ.Lc
  obtain ⟨hL5, -, hq4, hrq⟩ := small hb.sh hQ.Lc
  obtain ⟨mF, nF, eF⟩ := blkPart hb.bF hlt
  have aFB := blk_out hb.bF fm fn (by decide) (by omega)
  have aOF := blk_out hb.bF hpre.oMap hpre.oNw (by decide) (by omega)
  have agF := hb.bF.ag
  have oW := hpre.oW
  have oN := hpre.oNw
  have bnF := hb.bF.nw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at aFB aOF oW agF
  unfold NoWrap at nF oN bnF b0
  let E := Env.ofMachine st.data [(B m, 208), (pF + BitVec.ofNat 64 (8 * L), 8), (outOf m, 64)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨fm.of_kept hk, fn⟩, ⟨mF, nF⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩]
      [hB, hW, h0, h8, eF, aFB, aOF, oW, oN, bnF, hlt]
  have hrs : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := hQ.rsp
  have h13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (L + 1) := hQ.r13
  obtain ⟨h16, h24, h32, h48, h56, h64⟩ := hdr_at hb.hd
  obtain ⟨w40, w72, w80, w88, w200⟩ := ws_at hb.cf.words
  have ld : ∀ o, o + 8 ≤ 208 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl (fm.of_kept hk) ho
  have hm : Match E SQ st.data := by
    match_with using [SQ] [hrs] [hB, hal]
    all_goals first
      | (show BinOp.apply .add .W64 (E.load 0 24 8) (BinOp.apply .mul .W64 (st.data.regs.get64 .r13)
          (BitVec.ofNat 64 8)) = _
         rw [Env.base_eq (b := pF + BitVec.ofNat 64 (8 * L)) (n := 8) rfl, ld 24 (by decide), h24, h13, ofInt_natLit]
         exact aliasv pF (L + 1) _ 8 (by omega))
      | (show E.load 0 40 8 = _
         rw [Env.base_eq (b := outOf m) (n := 64) rfl, ld 40 (by decide), w40, ofInt_natLit, add_ofNat_zero])
  ok_split wQ3_ok with a0 f0 s0 k0 y0 v0 w0 g0 f1 s1 y1 v1 w1 g1 p2 s2 o2 y2 v2 ww2 g2
  have hcL : ∀ b : Bool, (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r13) (.load 0 88 8))
      (.lit 1)) (.lit 2))).eval E = b → (b = true ↔ L ≠ rounds (nOf m)) := by
    intro b h
    simp only [SBool.eval, Sym.eval] at h
    rw [show E.regs .r13 = _ from h13, ld 88 (by decide), w88] at h
    unfold nx at h
    rw [loopv hL5 hq4, ← hrq] at h
    subst h
    simp
  have hcQ : ∀ b : Bool, (SBool.not (.cmp .eq .W64 (.load 0 80 8) (.reg .r13))).eval E = b →
      (b = true ↔ (ql m).toNat ≠ L + 1) := by
    intro b h
    simp only [SBool.eval, Sym.eval] at h
    rw [ld 80 (by decide), w80, show E.regs .r13 = _ from h13, eqv' _ _ (by omega)] at h
    subst h
    simp
  have hagp : Apart (pF + BitVec.ofNat 64 (8 * L)) 8 base size := by unfold Apart; omega
  have h4 : BitVec.ofNat 64 4 = BitVec.ofNat 64 (foldAt L) := by rw [foldAt_pos hL1]
  walk_keep hp wQ3 hwf hQ.pc hm as st1 hm1 hc1 hpc1
  · have hne := (hcL _ hc1.1).mp rfl
    have hfw : SameOutside st.data.dmem st1.data.dmem (PushX m 32 pF L) := by
      refine walkFr hm1 hwf w0 fun q hq b sz hb' a h1 h2 => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> cases hb' <;> simp -failIfUnchanged only at h1 h2
      · exact Or.inr (Or.inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩))
      · exact Or.inr (Or.inr ((inRange_iff nF).mpr ⟨by omega, by omega⟩))
    have h32' := words_walk hm1 hwf (r := 0) (sz' := 208) (by rw [g0]; rfl) rfl y0 (32, _) (List.mem_singleton_self _)
    have hv := hm1.word hwf (r := 1) (o := 0) (by rw [g0]; rfl) rfl (by decide)
    rw [v0, add_ofNat_zero] at hv
    have hb1 := bodyQ hpre hb hlt hfw hm1.df (hm1.kept hwf)
      (live_walk hm1 hwf w0 (allOf2 (fg.mono (by decide) (Nat.le_refl _)) hagp)) (h32'.trans h13) (hv.trans h4)
    have hax : st1.data.regs.get64 .rax = BitVec.ofNat 64 (L + 1 + 1) := by
      rw [reg_of hm1 a0]
      show BinOp.apply .add .W64 (E.regs .r13) (BitVec.ofNat 64 1) = _
      rw [show E.regs .r13 = _ from h13, addN]
    exact .done _ (.inr (.inl ⟨by omega, hpc1, by omega, by omega, ⟨cF, pF, cL, pL, hb1,
      (reg_all hm1 k0 (by simp [kpQ])).trans hrbp, (reg_all hm1 k0 (by simp [kpQ])).trans hr12,
      (reg_of hm1 f0).trans ((ld 24 (by decide)).trans h24)⟩, by reg_fast [] [], hax⟩))
  · have heq : L = rounds (nOf m) := by
      have := (hcL _ hc1.2.1)
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hql : (ql m).toNat ≠ L + 1 := (hcQ _ hc1.1).mp rfl
    have hfw : SameOutside st.data.dmem st1.data.dmem (PushX m 32 pF L) := by
      refine walkFr hm1 hwf w1 fun q hq b sz hb' a h1 h2 => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> cases hb' <;> simp -failIfUnchanged only at h1 h2
      · exact Or.inr (Or.inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩))
      · exact Or.inr (Or.inr ((inRange_iff nF).mpr ⟨by omega, by omega⟩))
    have h32' := words_walk hm1 hwf (r := 0) (sz' := 208) (by rw [g1]; rfl) rfl y1 (32, _) (List.mem_singleton_self _)
    have hv := hm1.word hwf (r := 1) (o := 0) (by rw [g1]; rfl) rfl (by decide)
    rw [v1, add_ofNat_zero] at hv
    have hb1 := bodyQ hpre hb hlt hfw hm1.df (hm1.kept hwf)
      (live_walk hm1 hwf w1 (allOf2 (fg.mono (by decide) (Nat.le_refl _)) hagp)) (h32'.trans h13) (hv.trans h4)
    exact .done _ (.inr (.inr ⟨hpc1, hb.sh, by omega, ⟨cF, pF, L + 1, cL, pL, L + 1, hb1, by omega,
      by have := hb.hlL; omega, (reg_of hm1 f1).trans ((ld 24 (by decide)).trans h24)⟩, by reg_fast [] []⟩))
  · have heq : L = rounds (nOf m) := by
      have := (hcL _ hc1.2.1)
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hql : (ql m).toNat = L + 1 := by
      have := (hcQ _ hc1.1)
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hfw : SameOutside st.data.dmem st1.data.dmem (YS m pF L) := by
      refine walkFr hm1 hwf ww2 fun q hq b sz hb' a h1 h2 => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> cases hb' <;> simp -failIfUnchanged only at h1 h2
      · exact Or.inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
      · exact Or.inr (Or.inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩))
      · exact Or.inr (Or.inr (Or.inl ((inRange_iff nF).mpr ⟨by omega, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr ((inRange_iff oN).mpr ⟨by omega, by omega⟩)))
    have hl1 := live_walk hm1 hwf ww2 (allOf4 (fg.mono (by decide) (Nat.le_refl _))
      (fg.mono (by decide) (Nat.le_refl _)) hagp hpre.oG)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hout := words_walk hm1 hwf (r := 2) (sz' := 64) (by rw [g2]; rfl) rfl o2
    have oat : ∀ o (sy : Sym), (o, sy) ∈ outS → word st1.data.dmem (outOf m + BitVec.ofNat 64 o) = sy.eval E :=
      fun o sy h => hout (o, sy.eval E) (List.mem_map.mpr ⟨(o, sy), h, rfl⟩)
    have o0 : word st1.data.dmem (outOf m + BitVec.ofNat 64 0) = BitVec.ofNat 64 cL :=
      (oat 0 (.load 0 48 8) (by simp [outS])).trans ((ld 48 (by decide)).trans h48)
    have o8 : word st1.data.dmem (outOf m + BitVec.ofNat 64 8) = pL :=
      (oat 8 (.load 0 56 8) (by simp [outS])).trans ((ld 56 (by decide)).trans h56)
    have o16 : word st1.data.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (L + 1) :=
      (oat 16 (.load 0 64 8) (by simp [outS])).trans ((ld 64 (by decide)).trans h64)
    have o24 : word st1.data.dmem (outOf m + BitVec.ofNat 64 24) = BitVec.ofNat 64 cF :=
      (oat 24 (.load 0 16 8) (by simp [outS])).trans ((ld 16 (by decide)).trans h16)
    have o32 : word st1.data.dmem (outOf m + BitVec.ofNat 64 32) = pF :=
      (oat 32 (.load 0 24 8) (by simp [outS])).trans ((ld 24 (by decide)).trans h24)
    have o40 : word st1.data.dmem (outOf m + BitVec.ofNat 64 40) = BitVec.ofNat 64 (L + 1) :=
      (oat 40 (.reg .r13) (by simp [outS])).trans h13
    have o48 : word st1.data.dmem (outOf m + BitVec.ofNat 64 48) = qp m :=
      (oat 48 (.load 0 72 8) (by simp [outS])).trans ((ld 72 (by decide)).trans w72)
    have o56 : word st1.data.dmem (outOf m + BitVec.ofNat 64 56) = ql m :=
      (oat 56 (.load 0 80 8) (by simp [outS])).trans ((ld 80 (by decide)).trans w80)
    have hv := hm1.word hwf (r := 1) (o := 0) (by rw [g2]; rfl) rfl (by decide)
    rw [v2, add_ofNat_zero] at hv
    have hc16 := hb.cL16
    have hf16 := hb.cF16
    have vF : ∀ i < L + 1, word st1.data.dmem (pF + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (foldAt i) := by
      intro i hi
      rcases Nat.lt_or_ge i L with hi' | hi'
      · refine (hfw.word fun j hj hx => ?_).trans (hb.vF i hi')
        rcases hx with hx | hx | hx | hx
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
          exact blk_nfrA hpre hb.bF (a := 32) (n := 8) (i := 8 * i + j) (by decide) (by omega) hx
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
          exact blk_nfrA hpre hb.bF (a := 96) (n := 48) (i := 8 * i + j) (by decide) (by omega) hx
        · exact elem_nelem hb.bF hlt (by omega) (by omega) hj hx
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
          exact not_inRange_of_apart (blk_out hb.bF hpre.oMap hpre.oNw (by decide) (by omega)) hb.bF.nw hpre.oNw
            (i := 8 * i + j) (by omega) hx
      · obtain rfl : i = L := by omega
        exact hv.trans h4
    have hfr := (hb.fr.trans hfw).mono fun q hq => hq.elim id (ys_wr hpre hb.bF hlt)
    refine .done _ (.inl ⟨exit_ret (r := 0) rfl (fm.of_kept hk) (by decide) w200 hpc1,
      exit_rsp hm1 rfl s2 (by rw [← r_add 200 m, BitVec.add_assoc]; rfl), fun h => absurd hb.sh h,
      fun _ h => absurd (by rw [← heq]; exact hql) h, fun _ _ => ?_, hfr,
      exit_saved hm1 rfl (fm.of_kept hk) p2 (pops_at hb.cf.words) (fun q hq hn => (pops_all q hq hn).elim),
      hk.trans hk1, hm1.df.trans hb.cf.df⟩)
    rw [← heq]
    have bL1 := blk_keep hb.bL hk1 (hl1 _)
    have bF1 := blk_keep hb.bF hk1 (hl1 _)
    have vL := vals_keep hb.hlL hb.vL hfw fun i hi => ys_blk hpre hb.bF hlt hb.bL (apart_symm hb.ap) hi
    refine ⟨⟨o16, by rw [o0, toNat_small hc16]; exact hb.hlL, ?_, ?_⟩,
      ⟨o40, by rw [o24, toNat_small hf16]; omega, ?_, ?_⟩, o48, o56⟩
    · show Blk m st1.data.dmem (word st1.data.dmem (outOf m + BitVec.ofNat 64 8))
        (word st1.data.dmem (outOf m + BitVec.ofNat 64 0)).toNat
      rw [o8, o0, toNat_small hc16]
      exact bL1
    · show ∀ i < L + 1, word st1.data.dmem (word st1.data.dmem (outOf m + BitVec.ofNat 64 8) +
        BitVec.ofNat 64 (8 * i)) = _
      rw [o8]
      exact vL
    · show Blk m st1.data.dmem (word st1.data.dmem (outOf m + BitVec.ofNat 64 32))
        (word st1.data.dmem (outOf m + BitVec.ofNat 64 24)).toNat
      rw [o32, o24, toNat_small hf16]
      exact bF1
    · show ∀ i < L + 1, word st1.data.dmem (word st1.data.dmem (outOf m + BitVec.ofNat 64 32) +
        BitVec.ofNat 64 (8 * i)) = _
      rw [o32]
      exact vF

end

end

end X86.Pilot.WdcExit
