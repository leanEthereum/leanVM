module

public import X86.Pilot.NewCall0CW40
public import X86.Pilot.NewCall0CKit2
public import X86.Pilot.NewCall0CHsE
public import X86.Pilot.NewCall0CSteps6
import all X86.Pilot.NewCall0CW1296
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: a child slot's heights (1267) and the heights' free (1615)

`s1267`: back from `__rust_alloc(48, 8)` with a block (not null, `X1267.nz`), each height
`max(log2_ceil(rows[k]), floors[k])` stored in it, `log_memory` at frame 64, the stack's words started (`wsum`), to
the words' loop (1296). `s1615`: the heights freed, to the rows' free (1617).
-/

namespace X86.Pilot.NewCall0CSteps9

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1296 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit

@[expose] public section

variable [AllocModel] [XHost]

/-- **The heights' free** (1615 to 1617). -/
theorem s1615 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) : S1615 k := by
  intro m hpre _ i d0 _ st _ hX
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1617)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1615 st.data := by
    have h0 : Match E (init [3392] [(.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.r13.trans (eval_ptr rfl 1247).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1615_ok with kp0 sp0 r130 ra0 ww0 rg0
  walk_open hp w1615 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1 _ fun ⟨x, hx, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    dsimp only at h1 h2
    exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl
  have hblk1 := hX.blk.keep hk1 (congrFun hlv1 _)
  have hhb1 := hX.hb.keep hk1 (congrFun hlv1 _)
  have hbx1 : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
  exact fc_call hfree hpre hX.cb (lim := [(0, 8, 16)]) (by decide) hX.hb (hf1.mono fun _ h => .inl h) hk1
    hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) (reg_all hm1 kp0 (q := .rdi) (by simp)) hpc1
    fun st2 hpc2 hB2 hcs _ hs hlv => .done _ ⟨hpc2, hB2,
      (hcs .r13 rfl).trans ((reg_of hm1 r130).trans (eval_ptr rfl 1247)),
      (hcs .rbp rfl).trans ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp), hX.nr,
      by rw [show st2.data.regs.get64 .rbx = st.data.regs.get64 .rbx from (hcs .rbx rfl).trans hbx1]
         exact fb_free hblk1 hhb1 hX.ap hs hlv⟩

/-- **The heights** (1267 to 1296). -/
theorem s1267 {k : Nat} (hp : Placed code k) : S1267 k := by
  intro m hpre hc i d0 _ st h0 hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  obtain ⟨hmR, hnR⟩ := mapR hpre hX.cb.cf.kept
  have hFB := hX.blk
  have hHB := hX.hb
  have hpR := apart_fresh (by decide) (by decide) hFB.nw hFB.fresh (mapR hpre hX.cb.k0).1
  have hqR := apart_fresh (by decide) (by decide) hHB.nw hHB.fresh (mapR hpre hX.cb.k0).1
  have hap := hX.ap
  have hnw1 := hFB.nw
  have hnw2 := hHB.nw
  unfold Apart at hpR hqR hap
  unfold NoWrap at hnw1 hnw2
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rbx, 48), (st.data.regs.get64 .rax, 48)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hmR, hnR⟩, ⟨hFB.map, hFB.nw⟩, ⟨hHB.map, hHB.nw⟩] [hpR, hqR, hap]
  have hm : Match E S1267c st.data := by
    have h0 : Match E (init [3392, 48, 48] [(.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hX.r13.trans (eval_ptr rfl 1247).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias
      (r := 1) (o := 0) ?_).withAlias (r := 2) (o := 0) ?_
    · show st.data.regs.get64 .rbx = _
      rw [Env.base_eq (b := st.data.regs.get64 .rbx) (n := 48) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
    · show st.data.regs.get64 .rax = _
      rw [Env.base_eq (b := st.data.regs.get64 .rax) (n := 48) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
  have hz : (st.data.regs.get64 .rax).toNat ≠ 0 := fun h => hX.nz (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  have hts : ∀ k < 6, (htS k).eval E = BitVec.ofNat 64 (hsM (cIn m i).z k) := fun k hk => by
    rw [htS_eval, load_eq (r := 1) rfl hFB.map (by omega), hX.rw k hk, load_eq (r := 0) rfl hmR (by omega),
      hX.fl k hk, fl_word hc.img k hk, ofNat_lt (by have := floors_le k hk; omega)]
    rfl
  have l5 : E.load 1 40 8 = RVKc.c0 (cIn m i).z 6 := by
    rw [load_eq (r := 1) rfl hFB.map (by decide)]
    exact hX.rw 5 (by decide)
  have f5 : E.load 0 664 8 = BitVec.ofNat 64 9 := by
    rw [load_eq (r := 0) rfl hmR (by decide)]
    exact (hX.fl 5 (by decide)).trans (fl_word hc.img 5 (by decide))
  ok_split w1267c_ok with kp1 cx1 di1 sp1 r131 ax1 si1 q0 q1 q2 q3 q4 q5 f64 ww1 rg1
  walk_open hp w1267c hwf hX.pc hm [NewCall0CSteps6.andW] [hz] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      (∃ x ∈ [((0 : Nat), (64 : Nat), (72 : Nat))], (R m).toNat + x.2.1 ≤ q.toNat ∧
        q.toNat < (R m).toNat + x.2.2) ∨ InRange (st.data.regs.get64 .rax) 48 q :=
    fr_blk2 hm1 hwf (lim := [(0, 64, 72)]) ww1 (by decide) hnw2
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp1).trans (eval_ptr rfl 16)
  obtain ⟨hB1, hHB1, hlv1⟩ := cb_fresh_fr hpre hX.cb hHB (lim := [(0, 64, 72)]) (by decide) hf1 (hm1.kept hwf)
    hm1.df hsp
  have hY : ∀ q, ((∃ x ∈ [((0 : Nat), (64 : Nat), (72 : Nat))], (R m).toNat + x.2.1 ≤ q.toNat ∧
      q.toNat < (R m).toNat + x.2.2) ∨ InRange (st.data.regs.get64 .rax) 48 q) →
      ((R m).toNat + 64 ≤ q.toNat ∧ q.toNat < (R m).toNat + 72) ∨ ((q.toNat < (R m).toNat ∨
        (R m).toNat + 3392 ≤ q.toNat) ∧ (st.data.regs.get64 .rax).toNat ≤ q.toNat ∧
        q.toNat < (st.data.regs.get64 .rax).toNat + 48) := fun q hq => by
    rcases hq with ⟨x, hx, h1, h2⟩ | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact .inl ⟨h1, h2⟩
    · exact .inr ⟨fresh_out hpre hX.cb hHB.fresh hq, (inRange_iff hnw2).mp hq⟩
  have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp1 (q := .rbx) (by simp)
  have hdi : st1.data.regs.get64 .rdi = st.data.regs.get64 .rax := (reg_of hm1 di1).trans rfl
  have hr0 : w1267c.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
  have hr2 : w1267c.S1.regions[2]? = some 48 := by rw [rg1]; rfl
  have hlb := hX.lb
  have hlm := hX.lm
  have h6 : lc (annLo (cIn m i).z 6) ≤ 30 := lc_le (hX.ck 5 (by decide))
  refine .done _ ⟨hpc1, hB1, by decide, (reg_of hm1 r131).trans (eval_ptr rfl 1247),
    (reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp, by decide, (reg_of hm1 cx1).trans (by rfl),
    (reg_of hm1 ax1).trans ?_, (reg_of hm1 si1).trans (hts 5 (by decide)),
    (reg_all hm1 kp1 (q := .r15) (by simp)).trans hX.r15, hX.l8,
    hX.tm.keep hpre hf1 (fun q hq => by rcases hY q hq with h | ⟨h, -⟩ <;> omega),
    hX.an.keep hpre (by decide) hf1 (fun q hq => by rcases hY q hq with h | ⟨h, -⟩ <;> omega), hX.hi0, hX.rt,
    hX.pw, hX.lm, hX.lb, fun j hj => ?_, hX.ck, by rw [hbx]; exact hFB.keep (hm1.kept hwf) (congrFun hlv1 _),
    by rw [hdi]; exact hHB1, by rw [hbx, hdi]; exact hX.ap, fun j hj => ?_, ?_, ?_,
    (reg_all hm1 kp1 (q := .r12) (by simp)).trans hX.r12,
    (w40_keep hpre hf1 fun q hq => by rcases hY q hq with h | ⟨h, -⟩ <;> omega).trans hX.w40⟩
  · have hmx : max (lc (E.load 1 40 8).toNat) (E.load 0 664 8).toNat ≤ 40 := by
      rw [l5, f5, ofNat_lt (by decide)]
      show max (lc (annLo (cIn m i).z 6)) 9 ≤ 40
      omega
    rw [raxS0_eval (lm := annLo (cIn m i).z 0) (lb := Nat.log2 (cIn m i).bl - 4) (hX.r15.trans (toN _)) hX.rbp
      hX.r12 (by omega) (by omega) hmx, l5, f5]
    rfl
  · rw [hbx, ← hX.rw j hj]
    refine keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => ?_
    rw [toNat_add_ofNat _ _ (by omega)]
    rcases hY q hq with h | ⟨-, h⟩ <;> omega
  · rw [hdi, Sym.Match.word hm1 hwf hr2 rfl (by omega)]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · show (loadSym w1267c.S1.mem 2 0 8).eval E = _
      rw [q0]
      exact hts 0 (by decide)
    · show (loadSym w1267c.S1.mem 2 8 8).eval E = _
      rw [q1]
      exact hts 1 (by decide)
    · show (loadSym w1267c.S1.mem 2 16 8).eval E = _
      rw [q2]
      exact hts 2 (by decide)
    · show (loadSym w1267c.S1.mem 2 24 8).eval E = _
      rw [q3]
      exact hts 3 (by decide)
    · show (loadSym w1267c.S1.mem 2 32 8).eval E = _
      rw [q4]
      exact hts 4 (by decide)
    · show (loadSym w1267c.S1.mem 2 40 8).eval E = _
      rw [q5]
      exact hts 5 (by decide)
  · rw [Sym.Match.word hm1 hwf hr0 rfl (by decide), f64]
    exact hX.r15
  · rw [← hX.w72]
    refine keepW hf1 (by rw [r_off hpre (by decide)]; omega) fun q hq => ?_
    rw [r_off hpre (by decide)]
    rcases hY q hq with h | ⟨h, -⟩ <;> omega

end

end X86.Pilot.NewCall0CSteps9
