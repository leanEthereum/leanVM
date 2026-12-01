module

public import X86.Pilot.AddScalarsRg

/-!
# `ProverState::add_scalars` keeping the registry's invariant: a turn and the contract

`turnRg`: `turn` with `Alloc.RegInv` (the walks by `rgKeep`, `add_scalar` by `AddScalar.regInv`). `specRg`: the
contract with `PostRg`; an entry without `RegInv` by `spec`.
-/

namespace X86.Pilot.AddScalars

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
  X86.Pilot.AddScalarsWalks X86.Code.F.Add_scalars_7c6020c4

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **A turn** (`turn`) with `RegInv`. -/
theorem turnRg {k : Nat} (hp : Placed code k) (has : Spec (Labels.label asL) AddScalar.Pre AddScalar.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hH : Head k m i st) (hr : RegInv st.data.dmem) :
    Eventually (stepX) (fun st' => (Ret m st' ∨ Head k m (i + 1) st') ∧ RegInv st'.data.dmem) st := by
  have g := geo hpre
  obtain ⟨hW, h0, wn, wG, b0, s0, sW, sG, x0, xS, xW, xG, r0, rS, rW, rG, hv, hB⟩ := g
  have hi := hH.lt
  have htr := hH.tr
  have hR : (R 32 m).toNat = (rspOf m).toNat - 32 := toNat_below (by omega_only [h0])
  have hxe : (xsP m + BitVec.ofNat 64 (16 * i)).toNat = (xsP m).toNat + 16 * i := add_nat (by omega_only [x0, hi])
  have hRm : Mapped st.data.dmem (R 32 m) 40 := fun j hj => by
    have e : (R 32 m + BitVec.ofNat 64 j).toNat = (R 32 m).toNat + j := add_nat (by omega_only [hR, h0, hW, wn, hj])
    obtain ⟨hs, hp0⟩ := inW hpre (q := R 32 m + BitVec.ofNat 64 j) (by omega_only [e, hR, h0, hW])
      (by omega_only [e, hR, h0, hW, hj])
    exact htr.ko _ hp0 hs
  have hRn : NoWrap (R 32 m) 40 := by unfold NoWrap; omega_only [hR, h0, hW, wn]
  have hxB : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (xsP m) (16 * nOf m) := fun hc => (hpre.xB hc).symm
  have kx := keepIn hpre htr.fr hpre.xM hpre.xN hxB (by omega_only [xS]) (by omega_only [xG]) (by omega_only [xW])
  have hxm : Mapped st.data.dmem (xsP m + BitVec.ofNat 64 (16 * i)) 16 := fun j hj => by
    have e : (xsP m + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j).toNat = (xsP m).toNat + 16 * i + j := by
      rw [add_nat (by omega_only [hxe, x0, hi, hj]), hxe]
    obtain ⟨hs, hp0⟩ := inMapped hpre (q := xsP m + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) hpre.xM hpre.xN
      hxB (by omega_only [e]) (by omega_only [e, hi, hj])
    exact htr.ko _ hp0 hs
  have hxn : NoWrap (xsP m + BitVec.ofNat 64 (16 * i)) 16 := by unfold NoWrap; omega_only [hxe, x0, hi]
  have hap : Apart (R 32 m) 40 (xsP m + BitVec.ofNat 64 (16 * i)) 16 := by
    unfold Apart; omega_only [hR, hW, h0, wn, xW, hxe, hi]
  let E := Env.ofMachine st.data [(R 32 m, 40), (xsP m + BitVec.ofNat 64 (16 * i), 16)] (fun _ => 0)
    (Host.addrOf (k + 17)).toBitVec
  have hwf : E.WF := by
    refine Env.wf_of ⟨⟨hRm, hRn⟩, ⟨hxm, hxn⟩, trivial⟩ (.cons (fun e he => ?_) (.cons (fun _ h => by cases h) .nil))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact hap
  have hrsp : rspOf st.data = R 32 m + BitVec.ofNat 64 8 := hH.rsp.trans (r32 m)
  have hrsi := hH.rsi
  have hm : Match E SL st.data := by match_auto using [SL] [hrsp, hrsi]
  ok_split wL_ok with k1 hdi1 hsi1 hdx1 h151 hsp1 hra1 hww1 hrg1
  walk_leaves hp wL hwf hH.pc hm [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 32 m) 8) := by
    have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 40) (lo := 0) (hi := 8) rfl (hRn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 := hm1.kept hwf
  have htr1 := trKeep hpre htr (a := R 32 m) (len := 8) (by omega_only [hR, hW, h0]) (by omega_only [hR, h0]) hf1 hk1
  have hr1 := rgKeep hpre hr (a := R 32 m) (len := 8) (by omega_only [hR, hW, h0]) (by omega_only [hR, h0]) hf1 hk1
  have hs1 : reg st1.data .rdi = selfOf m := (reg_of hm1 hdi1).trans hH.r14
  have hsp1' : rspOf st1.data = R 32 m := (reg_of hm1 hsp1).trans (ptr0 rfl)
  have hdf1 : st1.data.df = m.df := hm1.df.trans hH.df
  have hwx : ∀ o, o + 8 ≤ 16 → word st.data.dmem (xsP m + BitVec.ofNat 64 (16 * i + o)) =
      word m.dmem (xsP m + BitVec.ofNat 64 (16 * i + o)) := fun o ho => word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact kx _ (by omega_only [hi, ho, hj])
  have hc0 : reg st1.data .rsi = word m.dmem (xsP m + BitVec.ofNat 64 (16 * i)) := by
    rw [show reg st1.data .rsi = _ from reg_of hm1 hsi1]
    show E.load 1 0 8 = _
    rw [load_eq (r := 1) rfl hxm (by decide), BitVec.add_zero]
    have := hwx 0 (by decide)
    rwa [Nat.add_zero] at this
  have hc1 : reg st1.data .rdx = word m.dmem (xsP m + BitVec.ofNat 64 (16 * i + 8)) := by
    rw [show reg st1.data .rdx = _ from reg_of hm1 hdx1]
    show E.load 1 8 8 = _
    rw [load_eq (r := 1) rfl hxm (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hwx 8 (by decide)
  have hw1 : WordsAt st1.data.dmem (B m) (ws m) := hH.words.keep hf1 fun p hp j hj h => by
    have ho : p.1 ≤ 24 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp
    have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 24 + p.1 + j := by
      rw [add_nat (by rw [add_nat (by omega_only [hB, h0, wn, hW, ho])]; omega_only [hB, h0, wn, hW, ho, hj]),
        add_nat (by omega_only [hB, h0, wn, hW, ho]), hB]
    rw [inRange_iff (by omega_only [hR, h0, hW, wn]), e, hR] at h
    omega_only [h, h0]
  refine call_leaf (env := E) (k := k) (i := 17) hpc1 has (callPre hpre hi htr1 hs1 hsp1' hdf1)
    fun st2 hpc2 hsp2 hq => ?_
  have htr2 := trStep hpre hi htr1 hs1 hsp1' hc0 hc1 hq
  have hr2 := AddScalar.regInv (callPre hpre hi htr1 hs1 hsp1' hdf1) hq hr1
  have hw2 := wordsStep hpre htr1 hs1 hsp1' htr2.old hq.2.2.2.2.2.1 hw1
  have hS := hq.2.2.2.2.2.2
  have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hS.1
  have hsp2' : rspOf st2.data = B m := by rw [hsp2, hsp1', r32]
  have hdf2 : st2.data.df = m.df := hS.2.2.trans hdf1
  have hk : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14], reg st2.data q = reg st.data q := fun q hq' => by
    have hc : calleeSaved q = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl <;> rfl
    exact (hcs q hc).trans (reg_all hm1 k1 hq')
  have h152 : reg st2.data .r15 = xsP m + BitVec.ofNat 64 (16 * (i + 1)) := by
    rw [hcs .r15 rfl, show reg st1.data .r15 = _ from reg_of hm1 h151]
    show E.base 1 + BitVec.ofInt 64 16 = _
    rw [Env.base_eq (r := 1) rfl, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.mul_succ]
  have hbx2 : reg st2.data .rbx = xsP m + BitVec.ofNat 64 (16 * nOf m) := (hk .rbx (by simp)).trans hH.rbx
  obtain ⟨hBm2, hBn⟩ := bMap hpre htr2
  let ER := Env.ofMachine st2.data [(B m, 32)] (fun _ => 0) 0
  have hwfR : ER.WF := Env.wf_of ⟨⟨hBm2, hBn⟩, trivial⟩ (.cons (fun _ h => by cases h) .nil)
  have hspR : rspOf st2.data = B m + BitVec.ofNat 64 0 := by rw [hsp2', BitVec.add_zero]
  have hmR : Match ER SR st2.data := by match_auto using [SR] [hspR]
  ok_split wR_ok with kR hsiR hspR0 hmemR popsR hspR1 hmemR1
  walk_leaves hp wR hwfR hpc2 hmR [] as st3 hm3 hc3 hpc3
  · -- back to the head
    have hne : reg st2.data .r15 ≠ reg st2.data .rbx := (ne_of hc3.1).mp rfl
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (B m) 0) :=
      (hm3.sameOutside_within hwfR (lim := []) wR_ww.1).mono fun q ⟨_, h, _⟩ => by cases h
    have hk3 := hm3.kept hwfR
    have hlt : i + 1 < nOf m := Nat.lt_of_le_of_ne hi fun he => hne (by rw [h152, hbx2, he])
    refine .done _ ⟨.inr ⟨hpc3, hlt, ?_, ?_, ?_, ?_, ?_, ?_, (reg_of hm3 hspR0).trans (ptr0 rfl),
      hw2.keep hf3 fun p _ j _ h => by unfold InRange at h; omega_only [h], hm3.df.trans hdf2,
      trKeep hpre htr2 (a := B m) (len := 0) (by omega_only [hB, hW, h0]) (by omega_only [hB, h0]) hf3 hk3⟩,
      rgKeep hpre hr2 (a := B m) (len := 0) (by omega_only [hB, hW, h0]) (by omega_only [hB, h0]) hf3 hk3⟩
    · exact (reg_of hm3 hsiR).trans h152
    · exact (reg_all hm3 kR (by simp)).trans ((hk .r14 (by simp)).trans hH.r14)
    · exact (reg_all hm3 kR (by simp)).trans hbx2
    · exact (reg_all hm3 kR (by simp)).trans ((hk .rbp (by simp)).trans hH.rbp)
    · exact (reg_all hm3 kR (by simp)).trans ((hk .r12 (by simp)).trans hH.r12)
    · exact (reg_all hm3 kR (by simp)).trans ((hk .r13 (by simp)).trans hH.r13)
  · -- the return
    have heq : reg st2.data .r15 = reg st2.data .rbx := by
      have h : ¬(ER.regs .r15 ≠ ER.regs .rbx) := fun h' => absurd ((ne_of hc3.1).mpr h') (by simp)
      exact Classical.byContradiction fun h'' => h h''
    have hn : i + 1 = nOf m := by
      have h := heq
      rw [h152, hbx2] at h
      have h' := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h'
      omega_only [h', hi, x0]
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (B m) 0) :=
      (hm3.sameOutside_within hwfR (lim := []) wR_ww.2).mono fun q ⟨_, h, _⟩ => by cases h
    have htr3 := trKeep hpre htr2 (a := B m) (len := 0) (by omega_only [hB, hW, h0]) (by omega_only [hB, h0]) hf3
      (hm3.kept hwfR)
    have hr3 := rgKeep hpre hr2 (a := B m) (len := 0) (by omega_only [hB, hW, h0]) (by omega_only [hB, h0]) hf3
      (hm3.kept hwfR)
    rw [hn] at htr3
    have hrsp0 : rspOf m = B m + BitVec.ofNat 64 24 := (below_add _ _).symm
    have hb32 : B m + BitVec.ofNat 64 32 = rspOf m + 8#64 := by rw [hrsp0, BitVec.add_assoc]; rfl
    refine .done _ ⟨.inl ⟨exit_ret (r := 0) rfl hBm2 (o := 24) (by decide)
      (hw2 (24, word m.dmem (rspOf m)) (by simp [ws])) hpc3,
      exit_rsp hm3 (k := 32) rfl hspR1 hb32, post_of htr3 ?_ (hm3.df.trans hdf2)⟩, hr3⟩
    refine exit_saved hm3 (r := 0) rfl hBm2 popsR (fun p hp => ?_) (fun q hq hn' => ?_)
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨by decide, hw2 (0, reg m .rbx) (by simp [ws])⟩
      · exact ⟨by decide, hw2 (8, reg m .r14) (by simp [ws])⟩
      · exact ⟨by decide, hw2 (16, reg m .r15) (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (by simp [pops]) hn'
      · exact (hk .rbp (by simp)).trans hH.rbp
      · exact (hk .r12 (by simp)).trans hH.r12
      · exact (hk .r13 (by simp)).trans hH.r13
      · exact absurd (by simp [pops]) hn'
      · exact absurd (by simp [pops]) hn'

/-- **The contract** of `ProverState::add_scalars` keeping `RegInv`, `add_scalar`'s at its label. -/
theorem specRg {k : Nat} (hp : Placed code k) (has : Spec (Labels.label asL) AddScalar.Pre AddScalar.Post) :
    Spec (Host.addrOf k) Pre PostRg := by
  intro m hpre
  by_cases hr : RegInv m.dmem
  · refine Eventually.bind (entryRg hp hpre hr) fun st0 h0 => ?_
    have fin : ∀ st, Ret m st ∧ RegInv st.data.dmem → RetRg m st := fun _ ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, fun _ => d⟩
    rcases h0 with ⟨h0 | h0, hr0⟩
    · exact .done _ (fin _ ⟨h0, hr0⟩)
    · exact loop (Q := RetRg m) (fun n st => ∃ i, Head k m i st ∧ RegInv st.data.dmem ∧ i + n = nOf m)
        (fun n st ⟨i, hH, hri, hn⟩ => (turnRg hp has hpre hH hri).mono fun st' ⟨h, hr'⟩ =>
          h.elim (fun h' => .inl (fin _ ⟨h', hr'⟩)) fun h' =>
          .inr ⟨n - 1, by have := hH.lt; omega, i + 1, h', hr', by have := hH.lt; omega⟩) ⟨0, h0, hr0, Nat.zero_add _⟩
  · exact (spec hp has m hpre).mono fun _ ⟨a, b, c⟩ => ⟨a, b, c, fun h => absurd h hr⟩

end

end

end X86.Pilot.AddScalars
