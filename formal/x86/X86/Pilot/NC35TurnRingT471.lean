module

public import X86.Pilot.NC35TurnRingTDefs
import all X86.Pilot.NC35TurnRingTW

/-!
# `Terms::project`'s pool task (`New_call_35`): the rings' loop head

From the rings' loop head (471, `L471`): `e_hi[h]` read (the bound check's trap excluded by `BP.eh`), to the merge
(588) when it is zero (the run kept), else past the test (484).
-/

namespace X86.Pilot.NC35TurnRingT471

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnRingTDefs
open X86.Pilot.NC35TurnRingTM X86.Pilot.NC35TurnRingTW

@[expose] public section

/-- Ring `b`'s address as 472 and 475 compute it. -/
theorem rng_eval (m : MachineData) (b : Nat) :
    BinOp.apply .add .W64 (rgP m) (BinOp.apply .mul .W64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 88)) = rng m b := by
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold rng
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- `SHL` by 4. -/
theorem shl16 (x : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x) := by
  have h4 : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, h4]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
  show x % 2 ^ 64 * 16 % 2 ^ 64 = 16 * x % 2 ^ 64
  omega_only []

/-- The `e_hi` test taken: both limbs zero. -/
theorem orT [Labels] {E : Env} {X Y : Sym} (h : (SBool.cmp .eq .W64 (.bin .or .W64 X Y) (.lit 0)).eval E = true) :
    X.eval E = 0 ∧ Y.eval E = 0 := by
  rw [show (SBool.cmp .eq .W64 (.bin .or .W64 X Y) (.lit 0)).eval E =
    CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (X.eval E) (Y.eval E)) (BitVec.ofNat 64 0) from rfl, eqN] at h
  simp only [BinOp.apply, low_W64, ext_W64, decide_eq_true_eq] at h
  exact BitVec.or_eq_zero_iff.mp (BitVec.eq_of_toNat_eq h)

/-- The `e_hi` test not taken: a limb nonzero. -/
theorem orF [Labels] {E : Env} {X Y : Sym} (h : (SBool.cmp .eq .W64 (.bin .or .W64 X Y) (.lit 0)).eval E = false) :
    ¬(X.eval E = 0 ∧ Y.eval E = 0) := fun ⟨a, b⟩ => by
  rw [show (SBool.cmp .eq .W64 (.bin .or .W64 X Y) (.lit 0)).eval E =
    CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (X.eval E) (Y.eval E)) (BitVec.ofNat 64 0) from rfl, eqN, a, b] at h
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.or_self] at h
  exact Bool.noConfusion h

variable [AllocModel] [XHost]

/-- `h` is inside ring `b`'s `e_hi`. -/
theorem h_eh {m : MachineData} (hP : BP m) {t h b : Nat} (hb : b < rgN m) (hh : h < bE m t) : h < ehN m b := by
  have e1 := hP.eh b hb
  have e2 : bE m t ≤ (nbW m).toNat := Nat.min_le_right _ _
  omega_only [e1, e2, hh]

/-- Ring `b`'s and its `e_hi[h]`'s regions: mapped, apart from the frame and each other. -/
theorem ringRegions {m : MachineData} (hpre : Pre m) (hP : BP m) {d : DataMem} (hk : Kept m.dmem d) {b h : Nat}
    (hb : b < rgN m) (hh : h < ehN m b) :
    (Mapped d (rng m b) 88 ∧ NoWrap (rng m b) 88) ∧
    (Mapped d (ehP m b + BitVec.ofNat 64 (16 * h)) 16 ∧ NoWrap (ehP m b + BitVec.ofNat 64 (16 * h)) 16) ∧
    Apart (F m) 5920 (rng m b) 88 ∧ Apart (F m) 5920 (ehP m b + BitVec.ofNat 64 (16 * h)) 16 ∧
    Apart (rng m b) 88 (ehP m b + BitVec.ofNat 64 (16 * h)) 16 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  obtain ⟨m1, n1⟩ := ro_map hP (o := .rings) trivial hk
  obtain ⟨m2, n2⟩ := ro_map hP (o := .ehi b) hb hk
  have p1 : 0 < (oAt m .rings).2 := (by simp only [oAt]; omega_only [hb])
  have p2 : 0 < (oAt m (.ehi b)).2 := (by simp only [oAt]; omega_only [hh])
  have z1 := (hP.ro .rings trivial p1).2.2.1
  have z2 := (hP.ro (.ehi b) hb p2).2.2.1
  have a12 := hP.ap .rings (.ehi b) trivial hb (fun h => by cases h) p1 p2
  dsimp only [oAt] at m1 n1 m2 n2 z1 z2 a12
  unfold Apart at z1 z2 a12
  have n1' := n1
  have n2' := n2
  unfold NoWrap at n1' n2'
  have e1 : (rng m b).toNat = (rgP m).toNat + 88 * b := toNat_add_ofNat _ _ (by omega_only [n1', hb])
  have e2 : (ehP m b + BitVec.ofNat 64 (16 * h)).toNat = (ehP m b).toNat + 16 * h :=
    toNat_add_ofNat _ _ (by omega_only [n2', hh])
  refine ⟨⟨mapped_sub m1 n1 (by omega_only [e1]) (by omega_only [e1, hb]), by unfold NoWrap; omega_only [e1, n1', hb]⟩,
    ⟨mapped_sub m2 n2 (by omega_only [e2]) (by omega_only [e2, hh]), by unfold NoWrap; omega_only [e2, n2', hh]⟩,
    ?_, ?_, ?_⟩
  · unfold Apart; omega_only [z1, e1, hb, f1, f2, g0, g1]
  · unfold Apart; omega_only [z2, e2, hh, f1, f2, g0, g1]
  · unfold Apart; omega_only [a12, e1, e2, hb, hh]

/-- A word of ring `b` at any cut. -/
theorem rng_w {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat} {d0 : DataMem} {A : Alc} {st : MachineState}
    (hB : Body m t d0 A st) {b o : Nat} (hb : b < rgN m) (ho : o + 8 ≤ 88) :
    word st.data.dmem (rng m b + BitVec.ofNat 64 o) = ew m (rng m b) o := by
  have := ro_w hpre hP (o := .rings) trivial hB (j := 88 * b + o) (by dsimp only [oAt]; omega_only [hb, ho])
  dsimp only [oAt] at this
  unfold ew rng
  rw [add_off]
  exact this

/-- A limb of `e_hi[h]` at any cut. -/
theorem eh_w {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat} {d0 : DataMem} {A : Alc} {st : MachineState}
    (hB : Body m t d0 A st) {b h c : Nat} (hb : b < rgN m) (hh : h < ehN m b) (hc : c < 2) :
    word st.data.dmem (ehP m b + BitVec.ofNat 64 (16 * h) + BitVec.ofNat 64 (8 * c)) = ehW m b h c := by
  have := ro_w hpre hP (o := .ehi b) hb hB (j := 16 * h + 8 * c) (by dsimp only [oAt]; omega_only [hh, hc])
  dsimp only [oAt] at this
  unfold ehW ew
  rw [add_off]
  exact this

/-- **The rings' loop head** (471 to 484 or 588). -/
theorem step471 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {b : Nat} (st : MachineState) (hL : L471 k m t h d0 A b st) :
    Eventually (stepX) (fun st' => R484 k m t h d0 A b st' ∨ R588 k m t h d0 A b st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hD := hL.fd
  have hB := hD.tk.bd
  have hk := hB.cf.kept
  have hb := hL.lt
  have hh := h_eh hP hb hD.tk.hi
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨⟨m1, n1⟩, ⟨m2, n2⟩, a01, a02, a12⟩ := ringRegions hpre hP hk hb hh
  let E := Env.ofMachine st.data [(F m, 5920), (rng m b, 88), (ehP m b + BitVec.ofNat 64 (16 * h), 16)]
    (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨m1, n1⟩, ⟨m2, n2⟩, trivial⟩
    (.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact a01
      · exact a02) (.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; exact a12) (.cons (fun _ h => absurd h List.not_mem_nil) .nil)))
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have l132 : E.load 1 32 8 = ehP m b := by
    rw [load_eq (r := 1) rfl m1 (by decide)]
    exact rng_w hpre hP hB hb (by decide)
  have l140 : E.load 1 40 8 = BitVec.ofNat 64 (ehN m b) := by
    rw [load_eq (r := 1) rfl m1 (by decide), rng_w hpre hP hB hb (by decide)]
    exact toN _
  have l2 : ∀ c < 2, E.load 2 (8 * c) 8 = ehW m b h c := fun c hc => by
    rw [load_eq (r := 2) rfl m2 (by omega_only [hc])]
    exact eh_w hpre hP hB hb hh hc
  have l20 : E.load 2 0 8 = ehW m b h 0 := l2 0 (by decide)
  have l28 : E.load 2 8 8 = ehW m b h 1 := l2 1 (by decide)
  have hr9 := hL.r9
  have hrbx := hL.rbx
  have hr12 := hD.tk.r12
  have hm : Match E S471 st.data := by
    match_with using [S471] [hrsp] [hal]
    · show BinOp.apply .add .W64 (E.regs .r9) (BinOp.apply .mul .W64 (E.regs .rbx) (BitVec.ofNat 64 88)) = _
      rw [show E.regs .r9 = _ from hr9, show E.regs .rbx = _ from hrbx, rng_eval, Env.base_eq rfl,
        BitVec.ofInt_ofNat, BitVec.add_zero]
    · show BinOp.apply .add .W64 (E.load 1 32 8) (BinOp.apply .shl .W64 (E.regs .r12) (BitVec.ofNat 64 4)) = _
      rw [l132, show E.regs .r12 = _ from hr12, shl16, Env.base_eq rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
  have he64 : ehN m b < 2 ^ 64 := (ew m (rng m b) 40).isLt
  ok_split w471_ok with aax acx a14 asp akp avk aww arg
  have hf1 := fun st1 (hm1 : Match E w471.S1 st1) => frR hm1 hwf aww (r := 0) rfl (by decide)
  have hX : ∀ q : BitVec 64, (∃ p ∈ ([] : List (Nat × Nat × Nat)), (F m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F m).toNat + p.2.2) → False := fun q ⟨p, hp, _⟩ => absurd hp (List.not_mem_nil)
  have hkr : ∀ st1 : MachineData, Match E w471.S1 st1 → ∀ q ∈ [Reg64.rbx, .rbp, .r8, .r9, .r11, .r12, .r15, .rdi,
      .rsi], st1.regs.get64 q = st.data.regs.get64 q := fun st1 hm1 q hq => reg_all hm1 akp hq
  have hfd : ∀ st1 : MachineState, Match E w471.S1 st1.data → Fd m t h d0 A st1 := fun st1 hm1 =>
    fd_stk hpre hD (hf1 st1.data hm1) (fun q h => (hX q h).elim) [] (fun q h => (hX q h).elim) (by decide +kernel)
      (by decide +kernel) (hm1.kept hwf) hm1.df ((reg_of hm1 asp).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((hkr _ hm1 .rbp (by simp)).trans hB.rbp) ((hkr _ hm1 .r15 (by simp)).trans hB.r15)
      ((hkr _ hm1 .r12 (by simp)).trans hr12)
  have hps : ∀ st1 : MachineState, Match E w471.S1 st1.data → PsMem m t st1.data.dmem A (pr m t h b) :=
    fun st1 hm1 => ps_stk hpre hB.k0 hB.heap (hf1 st1.data hm1) (fun q h => (hX q h).elim) hL.ps
  have hfw : ∀ st1 : MachineState, Match E w471.S1 st1.data → ∀ o, o + 8 ≤ 5888 →
      fwd m st1.data.dmem o = fwd m st.data.dmem o := fun st1 hm1 o ho =>
    fwd_keep hpre (hf1 st1.data hm1) (lo := 0) (hi := 5888) (by decide) (fun q h => (hX q h).elim)
      (Nat.zero_le _) ho
  have hrg : ∀ st1 : MachineState, Match E w471.S1 st1.data → Rg m t h d0 A b st1 := fun st1 hm1 =>
    ⟨Fd.fdR (hfd st1 hm1), hb, (hkr _ hm1 .rbx (by simp)).trans hrbx, (hfw st1 hm1 96 (by decide)).trans hL.w96,
      (hfw st1 hm1 128 (by decide)).trans hL.w128, (hfw st1 hm1 176 (by decide)).trans hL.w176⟩
  have hvk : ∀ st1 : MachineState, Match E w471.S1 st1.data → VK m st1 := fun st1 hm1 =>
    vk_keep hL.vk (fun r hr => hm1.vregs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp avk r hr)))
      (hkr _ hm1 .r11 (by simp))
  walk_open hp w471 hwf hL.pc hm [hr12, l140] [hh, he64] as st1 hm1 hc1 hpc1
  · -- `e_hi[h]` zero: the run kept.
    have hc := hc1
    simp only [CondsOk, AllOf] at hc
    obtain ⟨z0, z1⟩ := orT hc.1
    have h0 : ehW m b h 0 = 0 := l20.symm.trans z0
    have h1 : ehW m b h 1 = 0 := l28.symm.trans z1
    refine .done _ (.inr ⟨hpc1, hrg st1 hm1, (hkr _ hm1 .r12 (by simp)).trans hr12, hvk st1 hm1,
      (hkr _ hm1 .r8 (by simp)).trans hL.r8, (hkr _ hm1 .r9 (by simp)).trans hr9,
      (hkr _ hm1 .rdi (by simp)).trans hL.rdi, (hkr _ hm1 .rsi (by simp)).trans hL.rsi,
      ps_congr (hps st1 hm1) rfl (pr_succ_zero hb h0 h1)⟩)
  · -- `e_hi[h]` nonzero.
    have hc := hc1
    simp only [CondsOk, AllOf] at hc
    have hnz := orF hc.1
    rw [show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl, show (Sym.load 2 8 8).eval E = E.load 2 8 8 from rfl,
      l20, l28] at hnz
    refine .done _ (.inl ⟨hpc1, hrg st1 hm1, (hkr _ hm1 .r12 (by simp)).trans hr12, hvk st1 hm1,
      (hkr _ hm1 .r8 (by simp)).trans hL.r8, (hkr _ hm1 .r9 (by simp)).trans hr9,
      (hkr _ hm1 .rdi (by simp)).trans hL.rdi, (hkr _ hm1 .rsi (by simp)).trans hL.rsi,
      (reg_of hm1 aax).trans l20, (reg_of hm1 acx).trans l28, ?_, hnz,
      hps st1 hm1⟩)
    rw [reg_of hm1 a14]
    show BinOp.apply .add .W64 (E.regs .r9) (BinOp.apply .mul .W64 (E.regs .rbx) (BitVec.ofNat 64 88)) = _
    rw [show E.regs .r9 = _ from hr9, show E.regs .rbx = _ from hrbx, rng_eval]

end

end X86.Pilot.NC35TurnRingT471
