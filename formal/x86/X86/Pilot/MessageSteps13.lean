module

public import X86.Pilot.MessageSteps12

/-!
# The pool task of `constraints::message_joined`: a sum's term into its accumulator

Back from the second product: the term added to accumulator `e` (`acc_next`); the next sum's head, or after the third
sum the next vector's head or past the task's vectors (`fstep`).
-/

namespace X86.Pilot.MessageSteps13

open X86.Sym X86.Code.F.New_call_14 X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3 X86.Pilot.MessageSteps5 X86.Pilot.MessageSteps6
open X86.Pilot.MessageSteps7

@[expose] public section

theorem frL_sub {m : MachineData} {lim lim' : List (Nat × Nat)}
    (h : ∀ q ∈ lim, ∃ q' ∈ lim', q'.1 ≤ q.1 ∧ q.2 ≤ q'.2) {p : BitVec 64} (hp : FrL m lim p) : FrL m lim' p := by
  obtain ⟨q, hq, h1, h2⟩ := hp
  obtain ⟨q', hq', h3, h4⟩ := h q hq
  exact ⟨q', hq', by omega, by omega⟩

theorem map_pairs (lim : List (Nat × Nat)) :
    ((lim.map fun q => ((0 : Nat), q.1, q.2)).map fun p => (p.2.1, p.2.2)) = lim := by
  induction lim with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]

/-- **A term into accumulator `e`**: its word `w` the product's plus the old; the others kept. -/
theorem acc_next {m : MachineData} {t e b : Nat} {n n' : Nat → Nat} {d d' : DataMem} (hacc : AccAt m t n d)
    (he : e < 3) (hb1 : bS m t ≤ b) (hne : n e = b - bS m t) (hn' : n' e = b - bS m t + 1)
    (hoth : ∀ e' < 3, e' ≠ e → n' e' = n e')
    (hkeep : ∀ e' < 3, e' ≠ e → ∀ o, o + 8 ≤ 256 → word d' (G m + BitVec.ofNat 64 (1344 + 256 * e' + o)) =
      word d (G m + BitVec.ofNat 64 (1344 + 256 * e' + o)))
    (hnew : ∀ w < 32, word d' (G m + BitVec.ofNat 64 (1344 + 256 * e + 8 * w)) =
      word d (G m + BitVec.ofNat 64 (864 + 8 * w)) ^^^ word d (G m + BitVec.ofNat 64 (1344 + 256 * e + 8 * w)))
    (hterm : ∀ w < 32, word d (G m + BitVec.ofNat 64 (864 + 8 * w)) = term m e b (eOfW w) (w / 4 % 2) (w % 2)) :
    AccAt m t n' d' := by
  intro e' he' el hel c hc q hq
  have hlt := X86.Pilot.MessageSteps3.accOff_lt hel hc hq
  by_cases h : e' = e
  · subst h
    have ho : accOff el c q = 8 * (8 * (el / 2) + 4 * c + 2 * (el % 2) + q) := by unfold accOff; omega
    have hw : 8 * (el / 2) + 4 * c + 2 * (el % 2) + q < 32 := by omega
    rw [ho, hnew _ hw, hterm _ hw, ← ho, hacc e' he' el hel c hc q hq, hn', hne,
      show eOfW (8 * (el / 2) + 4 * c + 2 * (el % 2) + q) = el by unfold eOfW; omega,
      show (8 * (el / 2) + 4 * c + 2 * (el % 2) + q) / 4 % 2 = c by omega,
      show (8 * (el / 2) + 4 * c + 2 * (el % 2) + q) % 2 = q by omega, BitVec.xor_comm]
    simp only [accN, xs]
    rw [show bS m t + (b - bS m t) = b by omega]
  · rw [hkeep e' he' h _ (by omega), hacc e' he' el hel c hc q hq, hoth e' he' h]

section
variable [Host]

/-- **Back from the second product**: the term into accumulator `e`; the next sum, the next vector or past the task's
vectors. -/
theorem fstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t b e : Nat} (st : MachineState)
    (hD : D366 k m i t b e st) :
    Eventually (step1 Host.exe) (fun st' => E147 k m i t b (e + 1) st' ∨ B90 k m i t (b + 1) st' ∨ S402 k m i t st')
      st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hpr := hD.pr
  have hsb := hpr.sb
  have he := hsb.e3
  have hV := hsb.vb
  have hb1 := hV.b1
  obtain ⟨hmG, hnG⟩ := mapG hpre hV.tk.bs.cf.kept
  let E := Env.ofMachine st.data [(G m, 2144)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E (SFe e) st.data := by
    have h0 : Match E (init [2144] [(.rsp, .ptr 0 160), (.rbx, .lit (256 * e)), (.r12, .lit (e + 1))]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hD.rsp.trans (eval_ptr rfl 160).symm, hpr.rbx, hpr.r12, trivial⟩ trivial
        trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)).withKnownWords
      fun w hw => ?_
    simp only [List.mem_singleton] at hw
    subst hw
    exact ⟨rfl, G m, 2144, rfl, (frame_part hmG hnG (Kept.refl _) (o := 832) (n := 8) (by decide) (by decide)).1,
      hpr.w832⟩
  have hld : ∀ o, o + 8 ≤ 2144 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hdi : (Sym.load 0 192 8).eval E = widthW m := (hld 192 (by decide)).trans (hV.wk (192, widthW m) (by simp [wkW]))
  have hok := fw_ok e he
  unfold fwOk at hok
  rcases hw : wF e with _ | lv
  · rw [hw] at hok
    simp at hok
  rw [hw] at hok
  have hw' : run code jumps [147, 90, 402] 366 (SFe e) = some lv := hw
  have hret : ∀ lf ∈ lv, lf.stop.RetOk E k := fun lf hlf => by
    have hP := List.all_eq_true.mp hok lf hlf
    rcases lf with ⟨cs, S, stop⟩
    cases stop
    case call l j =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false, false_and, or_self] at hP
    all_goals trivial
  -- what both kinds of leaves share: the term into accumulator `e`
  have hcommon : ∀ (S : SState) (st1 : MachineState) (lim : List (Nat × Nat)), Match E S st1.data →
      writesWithin S (lim.map fun q => (0, q.1, q.2)) = true → S.regions = [2144] → accOk e S = true →
      (∀ q ∈ lim, q.2 ≤ 1344 ∨ (q.1 = 1344 + 256 * e ∧ q.2 = 1600 + 256 * e)) →
      ∀ n' : Nat → Nat, n' e = b - bS m t + 1 → (∀ e' < 3, e' ≠ e → n' e' = b - bS m t + if e' < e then 1 else 0) →
      SameOutside st.data.dmem st1.data.dmem (FrL m lim) ∧
        AccAt m t n' st1.data.dmem := by
    intro S st1 lim hm1 hww hrg hacc hdis n' hn' hoth
    have hf1 := frL_walk hm1 hwf hww (m := m) rfl (by simp)
    rw [map_pairs] at hf1
    have hf1' : SameOutside st.data.dmem st1.data.dmem (FrL m lim) := hf1
    refine ⟨hf1', acc_next hsb.acc he hb1 (by simp) hn' hoth (fun e' he' hne o ho => ?_)
      (fun w hw => ?_) hD.prod⟩
    · refine hf1'.word fun j hj ⟨q, hq, h1, h2⟩ => ?_
      have := hdis q hq
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h1 h2
      omega
    · rw [hm1.word hwf (r := 0) (o := 1344 + 256 * e + 8 * w) (sz := 2144) (by rw [hrg]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hacc w (List.mem_range.mpr hw)), ev_xor, hld _ (by omega),
        hld (1344 + 256 * e + 8 * w) (by omega)]
  refine walk_cases hp hw' hwf hret hD.pc hm fun lf hlf st1 ⟨hm1, hc, hpc1⟩ => ?_
  have hP := List.all_eq_true.mp hok lf hlf
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, decide_eq_true_eq] at hP
  have h368 : (Sym.load 0 368 8).eval E = BitVec.ofNat 64 (b + 1) :=
    (hld 368 (by decide)).trans (hsb.vw (368, BitVec.ofNat 64 (b + 1)) (by simp [vbW]))
  have h360 : (Sym.load 0 360 8).eval E = BitVec.ofNat 64 (bE m t) :=
    (hld 360 (by decide)).trans (hV.tw (360, BitVec.ofNat 64 (bE m t)) (by simp [tkW]))
  have hbE : bE m t < 2 ^ 64 := by
    have := (vecW m).isLt
    exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) this
  have hb2 := hV.b2
  rcases hP with ⟨⟨he2, hs⟩, hh⟩ | ⟨⟨rfl, hh⟩, hx⟩
  · -- the next sum
    rw [hs] at hpc1
    unfold fNext at hh
    ok_split hh with hbx hcx hdi1 hrk hsp hbp h256 hacc hww hrg
    have hreg : ∀ q ∈ [Reg64.r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hrk q hq))
    obtain ⟨hf0, hacc'⟩ := hcommon lf.S st1 [(256, 264), (1344 + 256 * e, 1600 + 256 * e)] hm1 hww hrg hacc
      (by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact .inl (by decide)
        · exact .inr ⟨rfl, rfl⟩)
      (fun e' => b - bS m t + if e' < e + 1 then 1 else 0) (by simp) (fun e' he' hne => by
        have : (e' < e + 1) ↔ (e' < e) := by omega
        simp only [this])
    have hf : SameOutside st.data.dmem st1.data.dmem (FrL m [(256, 264), (1344, 2112)]) := hf0.mono fun p hp =>
      frL_sub (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨(256, 264), by simp, Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨(1344, 2112), by simp, by simp, by simp; omega⟩) hp
    have hk := hm1.kept hwf
    refine .done _ (.inl ⟨hpc1, ⟨vb_keep hpre hV hf (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp))
        hm1.df hk, by omega, words_keepL (by omega) hsb.vw hf
        (by rw [show (vbW m b).map Prod.fst = [368, 224, 232] from rfl]; decide) (by simp [vbW]),
        eq_keep (by omega) hsb.eq hf (by decide), ends_keep (by omega) hsb.ends hf (by decide),
        (hreg .r15 (by simp)).trans hsb.r15, (hreg .r13 (by simp)).trans hsb.r13, hacc'⟩,
      (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), hm1.regs .rcx _ hcx, (hm1.regs .rdi _ hdi1).trans hdi, ?_⟩)
    rw [hm1.word hwf (r := 0) (o := 256) (sz := 2144) (by rw [hrg]; rfl) rfl (by decide), h256]
    rfl
  · -- past the third sum
    unfold fEnd at hh
    ok_split hh with hdi1 hcx hrk hsp hbp h240 h256 hacc hww hrg
    have hreg : ∀ q ∈ [Reg64.r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hrk q hq))
    obtain ⟨hf, hacc'⟩ := hcommon lf.S st1 [(240, 248), (256, 264), (1856, 2112)] hm1 hww hrg hacc
      (by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact .inl (by decide)
        · exact .inl (by decide)
        · exact .inr ⟨rfl, rfl⟩)
      (fun _ => b + 1 - bS m t) (by show b + 1 - bS m t = b - bS m t + 1; omega) (fun e' he' hne => by
        simp only [show e' < 2 by omega, ↓reduceIte]
        omega)
    have hk := hm1.kept hwf
    have hK1 := tkb_keep hpre hV.tk hf (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df hk
    have htw := words_keepL (by omega) hV.tw hf
      (by rw [show (tkW m t).map Prod.fst = [208, 336, 360] from rfl]; decide) (by simp [tkW])
    rcases hx with ⟨hs, hz⟩ | ⟨hs, hz⟩
    · -- the next vector
      rw [hs] at hpc1
      have hlt : b + 1 < bE m t := by
        have h := CondsOk.of_mem hc hz
        exact ult_lt h368 h360 (by omega) hbE h
      refine .done _ (.inr (.inl ⟨hpc1, ⟨hK1, by omega, hlt, htw, words_keepL (by omega) hV.wk hf
          (by rw [show (wkW m).map Prod.fst = [192, 344, 248, 352, 216] from rfl]; decide) (by simp [wkW]),
          fun p hp => ?_⟩, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160),
        (hm1.regs .rcx _ hcx).trans h368, (hm1.regs .rdi _ hdi1).trans hdi, hacc'⟩))
      simp only [w240, List.mem_singleton] at hp
      subst hp
      rw [hm1.word hwf (r := 0) (o := 240) (sz := 2144) (by rw [hrg]; rfl) rfl (by decide), h240, ev_add,
        hld 344 (by decide), hld 240 (by decide), hV.wk (344, BitVec.ofNat 64 (64 * wd m)) (by simp [wkW]),
        hV.r240 _ (List.mem_singleton_self _), addN]
      congr 1
      rw [Nat.mul_add_one]
      omega
    · -- past the task's vectors
      rw [hs] at hpc1
      have hge : bE m t ≤ b + 1 := by
        have h := CondsOk.of_mem hc hz
        simp only [cF, SBool.eval, CmpOp.apply, low_W64, h368, h360, BitVec.ult, ofN_lt hbE,
          ofN_lt (show b + 1 < 2 ^ 64 by omega), decide_eq_false_iff_not, Nat.not_lt] at h
        exact h
      have hbe : bE m t = b + 1 := by omega
      refine .done _ (.inr (.inr ⟨hpc1, hK1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), htw, ?_⟩))
      rw [hbe]
      exact hacc'

end

end

end X86.Pilot.MessageSteps13
