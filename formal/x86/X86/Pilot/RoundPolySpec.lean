module

public import X86.Pilot.RoundPolySteps

/-!
# `ProverState::add_round_poly`: the loop and the contract

`turnH`: the head to 21, through `add_scalar` unless the coefficient is the fixed one. `turnA`: 21 to the head or the
tail call of `grind(0)`. `spec`: the loop over the coefficients left.
-/

namespace X86.Pilot.RoundPoly

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
  X86.Pilot.RoundPolyWalks X86.Code.F.Add_round_poly_7884dce4

@[expose] public section

/-- `add_scalar`'s label. -/
def asL : Label := X86.Code.F.Add_scalar_364b598d.sym

theorem fix_le (m : MachineData) : fixOf m ≤ 1 := by unfold fixOf; split <;> omega

section
variable [AllocModel] [XHostV]

/-- Past coefficient `j`, at 21. -/
structure Mid (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 21)
  lt : j < nOf m
  r13 : reg st.data .r13 = BitVec.ofNat 64 (16 * j)
  r15 : reg st.data .r15 = xsP m
  r14 : reg st.data .r14 = selfOf m
  rbx : reg st.data .rbx = BitVec.ofNat 64 (16 * nOf m)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (16 * fixOf m)
  rbp : reg st.data .rbp = reg m .rbp
  rsp : rspOf st.data = B m
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  tr : Tr m st.data.dmem (doneL m (j + 1))

omit [AllocModel] [XHostV] in
theorem bR (m : MachineData) : B m = R 48 m + BitVec.ofNat 64 8 := by
  have := bofs m 0
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

omit [AllocModel] [XHostV] in
theorem eq16 {a b : Nat} (ha : 16 * a < 2 ^ 64) (hb : 16 * b < 2 ^ 64)
    (h : BitVec.ofNat 64 (16 * a) = BitVec.ofNat 64 (16 * b)) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- **The head to 21.** -/
theorem turnH {k : Nat} (hp : Placed code k) (has : Spec (Labels.label asL) AddScalar.Pre AddScalar.Post)
    {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState} (hH : Head k m j st) :
    Eventually (stepX) (Mid k m j) st := by
  have g := geo hpre
  obtain ⟨hW, h0, wn, wG, b0, s0, sW, sG, x0, xS, xW, xG, r0, rS, rW, rG, hv, hB⟩ := g
  have hj := hH.lt
  have htr := hH.tr
  obtain ⟨hRm, hRn, hR⟩ := fMap hpre htr
  have hxe : (xsP m + BitVec.ofNat 64 (16 * j)).toNat = (xsP m).toNat + 16 * j := add_nat (by omega_only [x0, hj])
  have hxB : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (xsP m) (16 * nOf m) := fun hc => (hpre.xB hc).symm
  have kx := keepIn hpre htr.fr hpre.xM hpre.xN hxB (by omega_only [xS]) (by omega_only [xG]) (by omega_only [xW])
  have hxm : Mapped st.data.dmem (xsP m + BitVec.ofNat 64 (16 * j)) 16 := fun i hi => by
    have e : (xsP m + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 i).toNat = (xsP m).toNat + 16 * j + i := by
      rw [add_nat (by omega_only [hxe, x0, hj, hi]), hxe]
    obtain ⟨hs, hp0⟩ := inMapped hpre (q := xsP m + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 i) hpre.xM hpre.xN
      hxB (by omega_only [e]) (by omega_only [e, hj, hi])
    exact htr.ko _ hp0 hs
  have hxn : NoWrap (xsP m + BitVec.ofNat 64 (16 * j)) 16 := by unfold NoWrap; omega_only [hxe, x0, hj]
  have hap : Apart (R 48 m) 56 (xsP m + BitVec.ofNat 64 (16 * j)) 16 := by
    unfold Apart; omega_only [hR, hW, h0, wn, xW, hxe, hj]
  let E := Env.ofMachine st.data [(R 48 m, 56), (xsP m + BitVec.ofNat 64 (16 * j), 16)] (fun _ => 0)
    (Host.addrOf (k + 21)).toBitVec
  have hwf : E.WF := by
    refine Env.wf_of ⟨⟨hRm, hRn⟩, ⟨hxm, hxn⟩, trivial⟩ (.cons (fun e he => ?_) (.cons (fun _ h => by cases h) .nil))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact hap
  have hrsp : rspOf st.data = R 48 m + BitVec.ofNat 64 8 := hH.rsp.trans (bR m)
  have hal : BinOp.apply .add .W64 (reg st.data .r15) (reg st.data .r13) = xsP m + BitVec.ofNat 64 (16 * j) := by
    rw [hH.r15, hH.r13]; rfl
  have hm : Match E SH st.data := by match_auto using [SH, elS] [hrsp, hal]
  have h16j : 16 * j < 2 ^ 64 := by omega_only [x0, hj]
  ok_split wH_ok with k0 hsp0 hww0 hsi1 hdx1 hdi1 hsp1 k1 hra1 hww1 hrg1
  walk_leaves hp wH hwf hH.pc hm [] as st1 hm1 hc1 hpc1
  · -- the fixed coefficient: nothing sent
    have hfix : j = fixOf m := by
      have h := hc1.1
      simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, beq_iff_eq] at h
      rw [show E.regs .r12 = reg st.data .r12 from rfl, show E.regs .r13 = reg st.data .r13 from rfl, hH.r12,
        hH.r13] at h
      exact (eq16 (by have := fix_le m; omega_only [this]) h16j h).symm
    have hf : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 0) :=
      (hm1.sameOutside_within hwf (lim := []) hww0).mono fun q ⟨_, h, _⟩ => by cases h
    have hBn : (B m).toNat = (rspOf m).toNat - 40 := hB
    refine .done _ ⟨hpc1, hj, (reg_all hm1 k0 (by simp)).trans hH.r13, (reg_all hm1 k0 (by simp)).trans hH.r15,
      (reg_all hm1 k0 (by simp)).trans hH.r14, (reg_all hm1 k0 (by simp)).trans hH.rbx,
      (reg_all hm1 k0 (by simp)).trans hH.r12, (reg_all hm1 k0 (by simp)).trans hH.rbp,
      (reg_of hm1 hsp0).trans ((eval_ptr rfl 8).trans (by rw [bR])),
      hH.words.keep hf fun p _ i _ h => by unfold InRange at h; omega_only [h], hm1.df.trans hH.df, ?_⟩
    have hite : (if j = fixOf m then ([] : List (List (BitVec 64))) else [elemAt m j]) = [] := by simp [hfix]
    rw [doneL_succ, hite, List.append_nil]
    exact trKeep hpre htr (a := B m) (len := 0) (by omega_only [hBn, hW, h0]) (by omega_only [hBn, h0]) hf
      (hm1.kept hwf)
  · -- `add_scalar(coeffs[j])`
    have hnf : j ≠ fixOf m := fun he => by
      have h := hc1.1
      simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, beq_eq_false_iff_ne] at h
      exact h (by rw [show E.regs .r12 = reg st.data .r12 from rfl, show E.regs .r13 = reg st.data .r13 from rfl,
        hH.r12, hH.r13, he])
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 48 m) 8) := by
      have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 56) (lo := 0) (hi := 8) rfl (hRn.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk1 := hm1.kept hwf
    have htr1 := trKeep hpre htr (a := R 48 m) (len := 8) (by omega_only [hR, hW, h0]) (by omega_only [hR, h0]) hf1
      hk1
    have hs1 : reg st1.data .rdi = selfOf m := (reg_of hm1 hdi1).trans hH.r14
    have hsp1' : rspOf st1.data = R 48 m := (reg_of hm1 hsp1).trans (ptr0 rfl)
    have hdf1 : st1.data.df = m.df := hm1.df.trans hH.df
    have hwx : ∀ o, o + 8 ≤ 16 → word st.data.dmem (xsP m + BitVec.ofNat 64 (16 * j + o)) =
        word m.dmem (xsP m + BitVec.ofNat 64 (16 * j + o)) := fun o ho => word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact kx _ (by omega_only [hj, ho, hi])
    have hc0 : reg st1.data .rsi = word m.dmem (xsP m + BitVec.ofNat 64 (16 * j)) := by
      rw [show reg st1.data .rsi = _ from reg_of hm1 hsi1]
      show E.load 1 0 8 = _
      rw [load_eq (r := 1) rfl hxm (by decide), BitVec.add_zero]
      have := hwx 0 (by decide)
      rwa [Nat.add_zero] at this
    have hc1' : reg st1.data .rdx = word m.dmem (xsP m + BitVec.ofNat 64 (16 * j + 8)) := by
      rw [show reg st1.data .rdx = _ from reg_of hm1 hdx1]
      show E.load 1 8 8 = _
      rw [load_eq (r := 1) rfl hxm (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hwx 8 (by decide)
    have hw1 : WordsAt st1.data.dmem (B m) (ws m) := hH.words.keep hf1 fun p hp i hi h => by
      have ho : p.1 ≤ 40 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 40 + p.1 + i := by
        rw [add_nat (by rw [add_nat (by omega_only [hB, h0, wn, hW, ho])]; omega_only [hB, h0, wn, hW, ho, hi]),
          add_nat (by omega_only [hB, h0, wn, hW, ho]), hB]
      rw [inRange_iff (by omega_only [hR, h0, hW, wn]), e, hR] at h
      omega_only [h, h0]
    have hl : (doneL m j).length < nOf m := Nat.lt_of_le_of_lt (doneL_len m j) hj
    refine call_leaf (env := E) (k := k) (i := 21) hpc1 has (callPre hpre hl htr1 hs1 hsp1' hdf1)
      fun st2 hpc2 hsp2 hq => ?_
    have htr2 := trStep hpre htr1 hs1 hsp1' hq
    have hw2 := wordsStep hpre htr1 hs1 hsp1' htr2.old hq.2.2.2.2.2.1 hw1
    have hS := hq.2.2.2.2.2.2
    have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hS.1
    have hk : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st2.data q = reg st.data q := fun q hq' => by
      have hc : calleeSaved q = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      exact (hcs q hc).trans (reg_all hm1 k1 hq')
    have hel : elemAt m j = [reg st1.data .rsi, reg st1.data .rdx] := by
      rw [hc0, hc1']
      unfold elemAt elem
      rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.map_cons, List.map_nil]
      rw [show 8 * (2 * j + 0) = 16 * j by omega, show 8 * (2 * j + 1) = 16 * j + 8 by omega]
    refine .done _ ⟨hpc2, hj, (hk .r13 (by simp)).trans hH.r13, (hk .r15 (by simp)).trans hH.r15,
      (hk .r14 (by simp)).trans hH.r14, (hk .rbx (by simp)).trans hH.rbx, (hk .r12 (by simp)).trans hH.r12,
      (hk .rbp (by simp)).trans hH.rbp, by rw [hsp2, hsp1', bR], hw2, hS.2.2.trans hdf1, ?_⟩
    have hite : (if j = fixOf m then ([] : List (List (BitVec 64))) else [elemAt m j]) = [elemAt m j] := by
      simp [hnf]
    rw [doneL_succ, hite, hel]
    exact htr2

/-- **From 21** to the head or the tail call. -/
theorem turnA {k : Nat} (hp : Placed code k) (hgr : Spec (Labels.label grL) GrindZero.Pre GrindZero.Post)
    {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState} (hM : Mid k m j st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ Head k m (j + 1) st') st := by
  have g := geo hpre
  obtain ⟨hW, h0, wn, wG, b0, s0, sW, sG, x0, xS, xW, xG, r0, rS, rW, rG, hv, hB⟩ := g
  have hj := hM.lt
  obtain ⟨hRm, hRn, hR⟩ := fMap hpre hM.tr
  let E := Env.ofMachine st.data [(R 48 m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (.cons (fun _ h => by cases h) .nil)
  have hrsp : rspOf st.data = R 48 m + BitVec.ofNat 64 8 := hM.rsp.trans (bR m)
  have hm : Match E SA st.data := by match_auto using [SA] [hrsp]
  have h16 : 16 * nOf m ≤ 2 ^ 64 := by omega_only [x0]
  have hc : (reg st.data .rbx == BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .r13)) =
      decide (j + 1 = nOf m) := by
    rw [hM.rbx, hM.r13]
    simp only [BinOp.apply, low_W64, ext_W64]
    by_cases he : j + 1 = nOf m
    · rw [decide_eq_true he, beq_iff_eq, ← BitVec.ofNat_add, ← he]
      congr 1
      omega
    · rw [decide_eq_false he, beq_eq_false_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega_only [this, he, hj, h16]
  have hBn : (B m).toNat = (rspOf m).toNat - 40 := hB
  ok_split wA_ok with h13 kA hspA hwwA popsA hspA1 hdiA1 hsiA1 hwwA1
  walk_leaves hp wA hwf hM.pc hm [] as st3 hm3 hc3 hpc3
  · -- back to the head
    have hlt : j + 1 < nOf m := by
      have h := hc3.1
      simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at h
      rw [show E.regs .rbx = reg st.data .rbx from rfl, show E.regs .r13 = reg st.data .r13 from rfl, hc] at h
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
      omega_only [h, hj]
    have hf : SameOutside st.data.dmem st3.data.dmem (InRange (B m) 0) :=
      (hm3.sameOutside_within hwf (lim := []) hwwA).mono fun q ⟨_, h, _⟩ => by cases h
    refine .done _ (.inr ⟨hpc3, hlt, ?_, (reg_all hm3 kA (by simp)).trans hM.r15,
      (reg_all hm3 kA (by simp)).trans hM.r14, (reg_all hm3 kA (by simp)).trans hM.rbx,
      (reg_all hm3 kA (by simp)).trans hM.r12, (reg_all hm3 kA (by simp)).trans hM.rbp,
      (reg_of hm3 hspA).trans ((eval_ptr rfl 8).trans (by rw [bR])),
      hM.words.keep hf fun p _ i _ h => by unfold InRange at h; omega_only [h], hm3.df.trans hM.df,
      trKeep hpre hM.tr (a := B m) (len := 0) (by omega_only [hBn, hW, h0]) (by omega_only [hBn, h0]) hf
        (hm3.kept hwf)⟩)
    show st3.data.regs.get64 .r13 = _
    rw [reg_of hm3 h13]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .r13) = _
    rw [hM.r13]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]
  · -- the tail call of `grind(0)`
    have hn : j + 1 = nOf m := by
      have h := hc3.1
      simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at h
      rw [show E.regs .rbx = reg st.data .rbx from rfl, show E.regs .r13 = reg st.data .r13 from rfl, hc] at h
      simpa using h
    have hf : SameOutside st.data.dmem st3.data.dmem (InRange (B m) 0) :=
      (hm3.sameOutside_within hwf (lim := []) hwwA1).mono fun q ⟨_, h, _⟩ => by cases h
    have htr3 := trKeep hpre hM.tr (a := B m) (len := 0) (by omega_only [hBn, hW, h0]) (by omega_only [hBn, h0]) hf
      (hm3.kept hwf)
    rw [hn] at htr3
    have wAt : ∀ p ∈ ws m, word st.data.dmem (R 48 m + BitVec.ofNat 64 (8 + p.1)) = p.2 := fun p hp => by
      rw [← bofs]; exact hM.words p hp
    have hrsp0 : rspOf m = R 48 m + BitVec.ofNat 64 48 := (below_add _ _).symm
    have hcs : ∀ r, calleeSaved r = true → reg st3.data r = reg m r := by
      refine exit_saved hm3 (r := 0) rfl hRm popsA (fun p hp => ?_) (fun q hq hn' => ?_)
      · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, wAt (0, reg m .rbx) (by simp [ws])⟩
        · exact ⟨by decide, wAt (8, reg m .r12) (by simp [ws])⟩
        · exact ⟨by decide, wAt (16, reg m .r13) (by simp [ws])⟩
        · exact ⟨by decide, wAt (24, reg m .r14) (by simp [ws])⟩
        · exact ⟨by decide, wAt (32, reg m .r15) (by simp [ws])⟩
      · have := calleeSaved_mem hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (by simp [pops]) hn'
        · exact hM.rbp
        · exact absurd (by simp [pops]) hn'
        · exact absurd (by simp [pops]) hn'
        · exact absurd (by simp [pops]) hn'
        · exact absurd (by simp [pops]) hn'
    have hret : word st3.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
      rw [show word st3.data.dmem (rspOf m) = word st.data.dmem (rspOf m) from
        hf.word fun i _ h => by unfold InRange at h; omega_only [h]]
      have := wAt (40, word m.dmem (rspOf m)) (by simp [ws])
      rw [hrsp0] at this ⊢
      exact this
    obtain ⟨d3, pc3⟩ := st3
    simp only at hpc3
    subst hpc3
    refine (outRet hgr hpre (d := d3) ?_ ((reg_of hm3 hsiA1).trans rfl) hcs hret (hm3.df.trans hM.df) htr3).mono
      fun _ h => .inl h
    exact (reg_of hm3 hspA1).trans ((eval_ptr rfl 48).trans hrsp0.symm)

/-- **The contract** of `ProverState::add_round_poly`, `add_scalar`'s and `grind`'s (at zero bits) at their labels. -/
theorem spec {k : Nat} (hp : Placed code k) (has : Spec (Labels.label asL) AddScalar.Pre AddScalar.Post)
    (hgr : Spec (Labels.label grL) GrindZero.Pre GrindZero.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st0 h0 => ?_
  exact loop (Q := Ret m) (fun n st => ∃ j, Head k m j st ∧ j + n = nOf m)
    (fun n st ⟨j, hH, hn⟩ => Eventually.bind (turnH hp has hpre hH) fun st1 hM =>
      (turnA hp hgr hpre hM).mono fun st' h => h.elim .inl fun h' =>
        .inr ⟨n - 1, by have := hH.lt; omega, j + 1, h', by have := hH.lt; omega⟩) ⟨0, h0, Nat.zero_add _⟩

end

end

end X86.Pilot.RoundPoly
