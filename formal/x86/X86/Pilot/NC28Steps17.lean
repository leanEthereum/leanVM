module

public import X86.Pilot.NC28Steps16

/-!
# `Dense::table`'s pool task (`New_call_28`): a block's output

The block's partial stored to `out[b]`, then the next block's head or the return (`sstep`).
-/

namespace X86.Pilot.NC28Steps17

open X86.Sym X86.Code.F.New_call_28 X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps9

@[expose] public section

section
variable [Host]

/-- The output walk's writes: the frame's bytes `[1632, 1696)` and `out[b]`. -/
def XS (m : MachineData) (b : Nat) (p : BitVec 64) : Prop :=
  inF m 1632 1696 p ∨ ((slotA m b).toNat ≤ p.toNat ∧ p.toNat < (slotA m b).toNat + 64)

theorem slot0 {m : MachineData} (hpre : Pre m) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) :
    (slotA m b).toNat = (outS m).toNat + 64 * (b - sOf m) := by
  have := slot_nat hpre (o := 0) h1 h2 (by decide)
  rwa [add0] at this

/-- A slot apart from the stack. -/
theorem slA {m : MachineData} (hpre : Pre m) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) :
    (slotA m b).toNat + 64 ≤ (T0 m).toNat ∨ (T0 m).toNat + 3800 ≤ (slotA m b).toNat := by
  have oK := hpre.oK
  have o0 := hpre.oNw
  unfold Apart oN at oK
  unfold NoWrap oN at o0
  rw [slot0 hpre h1 h2]
  have : 64 * (b - sOf m) + 64 ≤ 64 * (eOf m - sOf m) := by omega
  omega

theorem xs_fw {m : MachineData} (hpre : Pre m) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) {o : Nat}
    (ho : o + 8 ≤ 1632) : ∀ p, XS m b p → p.toNat < (G m).toNat + o ∨ (G m).toNat + o + 8 ≤ p.toNat := by
  obtain ⟨-, g1, g2, g3, g4, g5⟩ := gp hpre
  have := slA hpre h1 h2
  rintro p (⟨a1, a2⟩ | ⟨a1, a2⟩) <;> omega

theorem xs_ws {m : MachineData} (hpre : Pre m) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) :
    ∀ q ∈ ws m, ∀ j < 8, ¬XS m b (SA m + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 j) := by
  obtain ⟨-, g1, g2, g3, g4, g5⟩ := gp hpre
  have := slA hpre h1 h2
  intro q hq j hj hx
  have hp8 : q.1 + 8 ≤ 56 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  have ha : (SA m + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 j).toNat = (SA m).toNat + q.1 + j := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  unfold XS inF at hx
  rw [ha] at hx
  omega

/-- **The blocks through `b` done**, from slot `b`'s words. -/
theorem dn_next {m : MachineData} (hpre : Pre m) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) {d d' : DataMem}
    (hD : Dn m b d) (hf : SameOutside d d' (XS m b))
    (hs : ∀ i < 4, ∀ cc < 2, word d' (slotA m b + BitVec.ofNat 64 (16 * i + 8 * cc)) = outV m b i cc) :
    Dn m (b + 1) d' := by
  obtain ⟨-, g1, g2, g3, g4, g5⟩ := gp hpre
  have o0 := hpre.oNw
  unfold NoWrap oN at o0
  have hs0 := slot0 hpre h1 h2
  refine ⟨fun b' h1' h2' i hi cc hc => ?_, (hD.frame.trans hf).mono fun p h => ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2') with hlt | rfl
    · rw [← hD.done b' h1' hlt i hi cc hc]
      refine hf.word fun j hj h => ?_
      have hsb := slA hpre h1' (by omega)
      have hs1 := slot0 hpre h1' (by omega)
      have hs' := slot_nat hpre (o := 16 * i + 8 * cc) h1' (by omega) (by omega)
      have : 64 * (b' - sOf m) + 64 ≤ 64 * (b - sOf m) := by omega
      unfold XS inF at h
      rw [toNat_add_ofNat _ _ (by omega), hs'] at h
      omega
    · exact hs i hi cc hc
  · have hb1 : 64 * (b + 1 - sOf m) ≤ 64 * (eOf m - sOf m) := by omega
    rcases h with (h | h) | h
    · left
      rw [inRange_iff (by omega)] at h ⊢
      omega
    · exact .inr h
    · rcases h with h | ⟨a1, a2⟩
      · refine .inr (f_stack hpre ?_)
        unfold inF at h ⊢
        omega
      · left
        rw [inRange_iff (by omega)]
        omega

/-- **A block's output**: the next block's head, or the return. -/
theorem sstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b : Nat} (st : MachineState)
    (hS : S370 k m b st) : Eventually (step1 Host.exe) (fun st' => H22 k m (b + 1) st' ∨ Ret m st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hS.bk
  have h1 := hB.ge
  have h2 := hB.lt
  have hk := hB.fx.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hs0 := slot0 hpre h1 h2
  have hsa := slA hpre h1 h2
  have o0 := hpre.oNw
  unfold NoWrap oN at o0
  have hsb : 64 * (b - sOf m) + 64 ≤ 64 * (eOf m - sOf m) := by omega
  obtain ⟨hmL, hnL⟩ := part_ok hpre.oMap hpre.oNw hk (b := slotA m b) (n := 64) (by omega) (by unfold oN; omega)
  have hwf0 : (Env.ofMachine st.data [(G m, 3712), (SA m, 56), (slotA m b, 64)] (fun _ => 0) 0).WF := by
    refine Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmS, hnS⟩, ⟨hmL, hnL⟩, trivial⟩ ?_
    unfold NoWrap at hnG hnS hnL
    simp only [Env.ofMachine_regions]
    pairwise_apart
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56), (slotA m b, 64)] (fun _ => 0) 0
  have hwf : E.WF := hwf0
  have hld : ∀ o, o + 8 ≤ 3712 → (Sym.load 0 o 8).eval E = fw m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hm : Match E SS st.data := by
    have h0 : Match E (init [3712, 56, 64] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hS.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (b := slotA m b) (n := 64) rfl]
    show BinOp.apply .add .W64 ((Sym.load 0 176 8).eval E)
      (BinOp.apply .shl .W64 ((Sym.load 0 208 8).eval E) (BitVec.ofNat 64 6)) = _
    rw [hld 176 (by decide), hld 208 (by decide), hB.fx.c176, hB.w208, shlN _ 6 rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold slotA
    simp
  have hE : eOf m < 2 ^ 64 := Nat.lt_of_le_of_lt hpre.eB (word m.dmem (bP m)).isLt
  have hb1 : b + 1 < 2 ^ 64 := by omega
  have hcS : cS.eval E = !decide (b + 1 = eOf m) := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 ((Sym.load 0 208 8).eval E) (BitVec.ofNat 64 1))
      ((Sym.load 0 200 8).eval E)) = _
    rw [hld 208 (by decide), hld 200 (by decide), hB.w208, hB.fx.c200, addB, toN (m.regs.get64 .rdx)]
    simp only [CmpOp.apply, low_W64]
    exact congrArg (!·) (eqN hb1 hE)
  have hX : ∀ (S : SState) (st' : MachineState), Match E S st'.data → S.regions = [3712, 56, 64] →
      slOk S = true → writesWithin S sLim = true → SameOutside st.data.dmem st'.data.dmem (XS m b) ∧
      ∀ i < 4, ∀ cc < 2, word st'.data.dmem (slotA m b + BitVec.ofNat 64 (16 * i + 8 * cc)) = outV m b i cc := by
    intro S st' hm' hr hsl hw
    refine ⟨(hm'.sameOutside_within hwf hw).mono fun q ⟨p, hp, b', sz', hbq, q1, q2⟩ => ?_,
      fun i hi cc hcc => ?_⟩
    · simp only [sLim, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · cases hbq
        exact .inl ⟨q1, q2⟩
      · cases hbq
        exact .inr ⟨q1, q2⟩
    · have hx := beq_iff_eq.mp (List.all_eq_true.mp hsl (2 * i + cc) (List.mem_range.mpr (by omega)))
      have hw2 : word st'.data.dmem (slotA m b + BitVec.ofNat 64 (8 * (2 * i + cc))) =
          (loadSym S.mem 2 (8 * (2 * i + cc)) 8).eval E :=
        hm'.word hwf (r := 2) (sz := 64) (by rw [hr]; rfl) rfl (by omega)
      rw [show 16 * i + 8 * cc = 8 * (2 * i + cc) by omega, hw2, hx, hld _ (by omega),
        show 320 + 8 * (2 * i + cc) = 320 + 16 * i + 8 * cc by omega]
      exact hS.pw i hi cc hcc
  ok_split wS_ok with r0 r1 f0 rcx sl0 ww0 ex1 sl1 ww1
  refine walk_then hp wS hwf (by walk_ret) hS.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hc : cS.eval E = true := hc1.1
    rw [hcS] at hc
    have hlt : b + 1 < eOf m := by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
      omega
    obtain ⟨hf, hsl⟩ := hX wS.S0 st1 hm1 r0 sl0 ww0
    unfold frOk at f0
    ok_split f0 with hsp hbp
    have hcf1 := hB.fx.cf.keep hf (xs_ws hpre h1 h2) hm1.df (hm1.kept hwf)
    have hfw : ∀ o, o + 8 ≤ 1632 → fw m st1.data.dmem o = fw m st.data.dmem o := fun o ho =>
      fw_keep hpre hf (by omega) (xs_fw hpre h1 h2 ho)
    refine ⟨hpc1, by omega, hlt, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128), ?_,
      ⟨(hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40), hcf1, (hfw 168 (by decide)).trans hB.fx.c168,
        (hfw 176 (by decide)).trans hB.fx.c176, (hfw 184 (by decide)).trans hB.fx.c184,
        (hfw 192 (by decide)).trans hB.fx.c192, (hfw 200 (by decide)).trans hB.fx.c200⟩,
      dn_next hpre h1 h2 hB.dn hf hsl⟩
    rw [hm1.regs .rcx _ rcx]
    show BinOp.apply .add .W64 ((Sym.load 0 208 8).eval E) (BitVec.ofNat 64 1) = _
    rw [hld 208 (by decide), hB.w208, addB]
  · have hc : cS.eval E = false := hc1.1
    rw [hcS] at hc
    have heq : b + 1 = eOf m := by
      simp only [Bool.not_eq_false', decide_eq_true_eq] at hc
      exact hc
    obtain ⟨hf, hsl⟩ := hX wS.S1 st1 hm1 r1 sl1 ww1
    have hcf1 := hB.fx.cf.keep hf (xs_ws hpre h1 h2) hm1.df (hm1.kept hwf)
    have hD := dn_next hpre h1 h2 hB.dn hf hsl
    rw [heq] at hD
    unfold exitOk at ex1
    ok_split ex1 with hsp hpop
    refine ⟨exit_ret (r := 1) rfl hmS (o := 48) (by decide) (hB.fx.cf.word_at (by simp [ws])) hpc1,
      exit_rsp hm1 rfl hsp (k := 56) (by rw [← sa48 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      hD.done, hD.frame, exit_saved hm1 rfl hmS hpop (fun p hp => ?_) (fun q hq hn => ?_), hcf1.kept, hcf1.df⟩
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, hB.fx.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.fx.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.fx.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.fx.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.fx.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.fx.cf.word_at (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hn

end

end

end X86.Pilot.NC28Steps17
