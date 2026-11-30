module

public import X86.Pilot.NewCall0CW40
public import X86.Pilot.NewCall0CFc
public import X86.Pilot.NewCall0CRpl
public import X86.Pilot.NewCall0CSteps
import all X86.Pilot.NewCall0W4
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: a child slot's rows (1193)

`s1193`: after `malloc(48)`, the six row counts copied into the block, then the rate (1 to 4), the bytecode length
(a power of two, `popcnt`) and `log_memory` (1 to 30) checked: on a failed check the block freed with the replay
failed (`rpl_rate`, `rpl_sizes`), else to the rows' bound loop (1218) with `log2` of the bytecode length in R12.
-/

namespace X86.Pilot.NewCall0CSteps6

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0W4 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit

@[expose] public section

/-- A walk's frame over the return address's slot (region 0) and a block (region 1). -/
theorem fr_blk [Labels] {d m' : MachineData} {B p : BitVec 64} {n : Nat} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (Env.ofMachine d [(B, 3392), (p, n)] vars ret) S m')
    (hwf : (Env.ofMachine d [(B, 3392), (p, n)] vars ret).WF) (hw : writesWithin S [(0, 8, 16), (1, 0, n)] = true)
    (hnw : p.toNat + n ≤ 2 ^ 64) :
    SameOutside d.dmem m'.dmem fun q =>
      (∃ x ∈ [((0 : Nat), (8 : Nat), (16 : Nat))], B.toNat + x.2.1 ≤ q.toNat ∧ q.toNat < B.toNat + x.2.2) ∨
        InRange p n q :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨x, hx, b', sz', hbq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have e : some (B, 3392) = some (b', sz') := hbq
      cases e
      exact .inl ⟨_, List.mem_singleton_self _, h1, h2⟩
    · have e : some (p, n) = some (b', sz') := hbq
      cases e
      dsimp only at h1 h2
      exact .inr (by rw [inRange_iff hnw]; omega)

/-- JA after `x - 1` against `c`, over an abstract modulus. -/
theorem ja_nat {x c N : Nat} (hx : x < N) (hc : c + 1 < N) :
    (¬(x + (N - 1)) % N < c ∧ ¬(x + (N - 1)) % N = c) ↔ (x = 0 ∨ c + 1 < x) := by
  rcases Nat.eq_zero_or_pos x with rfl | hp
  · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show x + (N - 1) = (x - 1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem addM (x : BitVec 64) (M : Nat) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 M)).toNat = (x.toNat + M % 2 ^ 64) % 2 ^ 64 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]

theorem m1 : (18446744073709551615 : Nat) % 2 ^ 64 = 2 ^ 64 - 1 := Nat.mod_eq_of_lt (by decide)

/-- `x + (2 ^ 64 - 1) > c` (unsigned), JA's two flags: `x` zero or above `c + 1`. -/
theorem ja_eval [Labels] {E : Env} {X : Sym} {c : Nat} (hc : c + 1 < 2 ^ 64) :
    (SBool.and (SBool.not (SBool.cmp .ult .W64 (.bin .add .W64 X (.lit 18446744073709551615)) (.lit c)))
      (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 X (.lit 18446744073709551615)) (.lit c)))).eval E =
      decide ((X.eval E).toNat = 0 ∨ c + 1 < (X.eval E).toNat) := by
  show (!(CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (X.eval E) (BitVec.ofNat 64 18446744073709551615))
    (BitVec.ofNat 64 c)) && !(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (X.eval E)
    (BitVec.ofNat 64 18446744073709551615)) (BitVec.ofNat 64 c))) = _
  generalize X.eval E = x
  have hy : (BinOp.apply .add .W64 x (BitVec.ofNat 64 18446744073709551615)).toNat =
      (x.toNat + (2 ^ 64 - 1)) % 2 ^ 64 := by
    rw [addM, m1]
  have hc' : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, CmpOp.apply, low_W64, BitVec.ult,
    decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, hy, hc']
  exact ja_nat x.isLt hc

theorem andW (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

theorem add48 (x : BitVec 64) : BinOp.apply .add .W64 (BitVec.ofNat 64 48) x = x + BitVec.ofNat 64 48 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact BitVec.add_comm _ _

variable [AllocModel] [XHost]

/-- **The rows copied and checked** (1193 to 1620 or 1218). -/
theorem s1193 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) : S1193 k := by
  intro m hpre _ i d0 _ st _ hX
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  obtain ⟨hmR, hnR⟩ := mapR hpre hX.cb.cf.kept
  have hFB := hX.blk
  have hnwp := hFB.nw
  unfold NoWrap at hnwp
  have hpR := apart_fresh (by decide) (by decide) hFB.nw hFB.fresh (mapR hpre hX.cb.k0).1
  unfold Apart at hpR
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rax, 48)] (fun _ => 0)
    (Host.addrOf (k + 1620)).toBitVec
  have hwf : E.WF := by env_with [⟨hmR, hnR⟩, ⟨hFB.map, hFB.nw⟩] [hpR]
  have hm : Match E S1193 st.data := by
    have h0 : Match E (init [3392, 48] [(.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.r12.trans (eval_ptr rfl 1232).symm,
        hX.r13.trans (eval_ptr rfl 1247).symm, hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias
      (r := 1) (o := 0) ?_
    show st.data.regs.get64 .rax = _
    rw [Env.base_eq (b := st.data.regs.get64 .rax) (n := 48) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  have hrate : E.load 0 2368 8 = BitVec.ofNat 64 (RVKc.c0 (cIn m i).z 7).toNat := by
    rw [load_eq (r := 0) rfl hmR (by decide), ← NewCall0Steps1.toN]
    exact (hX.an 7 (by decide)).1
  have h15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (RVKc.c0 (cIn m i).z 0).toNat := hX.r15.trans (toN _)
  have hz : (st.data.regs.get64 .rax).toNat ≠ 0 := fun h => hX.nz (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  have b7 := (RVKc.c0 (cIn m i).z 7).isLt
  have b0 := (RVKc.c0 (cIn m i).z 0).isLt
  ok_split w1193_ok with kp0 sp0 r120 r130 mem0 rg0 kp1 ax1 bx1 cx1 dx1 di1 sp1 r121 r131 ra1 q1a q1b q1c q1d q1e q1f
    ww1 rg1 kp2 ax2 bx2 cx2 dx2 di2 sp2 r122 r132 ra2 q2a q2b q2c q2d q2e q2f ww2 rg2 kp3 ax3 bx3 cx3 dx3 di3 sp3 r123
    r133 ra3 q3a q3b q3c q3d q3e q3f ww3 rg3 kp4 ax4 bx4 cx4 dx4 sp4 r124 r134 q40 q32 q24 q16 q8 q0 ww4 rg4
  walk_open hp w1193 hwf hX.pc hm [hrate, h15, andW, ↓ja_eval (c := 3) (by decide), ↓ja_eval (c := 29) (by decide)]
    [hz, b7, b0] as st1 hm1 hc1 hpc1
  · -- the rate outside 1 to 4
    have hr : ¬(1 ≤ (RVKc.c0 (cIn m i).z 7).toNat ∧ (RVKc.c0 (cIn m i).z 7).toNat ≤ 4) := by
      leaf_only hc1 [hrate, h15, andW, ↓ja_eval (c := 3) (by decide), ↓ja_eval (c := 29) (by decide)] [hz, b7, b0]
    exact fc_call hfree hpre hX.cb (lim := [(0, 8, 16)]) (by decide) hFB (fr_blk hm1 hwf ww1 hnwp) (hm1.kept hwf)
      hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans (by rfl)) hpc1
      fun st2 hpc2 hB2 hcs _ _ _ => .done _ (.inl ⟨hpc2, hB2,
        (hcs .r13 rfl).trans ((reg_of hm1 r131).trans (eval_ptr rfl 1247)),
        (hcs .rbp rfl).trans ((reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp),
        chRes_none (rpl_rate hX.l8 hX.hi0 hr)⟩)
  · -- the bytecode length not a power of two
    have hr : 1 ≤ (RVKc.c0 (cIn m i).z 7).toNat ∧ (RVKc.c0 (cIn m i).z 7).toNat ≤ 4 := by
      leaf_only hc1 [hrate, h15, andW, ↓ja_eval (c := 3) (by decide), ↓ja_eval (c := 29) (by decide)] [hz, b7, b0]
    have hpf : CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (st.data.regs.get64 .r14)) (BitVec.ofNat 64 1) =
        false := by
      have h := hc1.1
      change (!(CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (st.data.regs.get64 .r14)) (BitVec.ofNat 64 1))) =
        true at h
      simpa only [Bool.not_eq_true'] using h
    have hnp : ¬((cIn m i).bl ≠ 0 ∧ 2 ^ Nat.log2 (cIn m i).bl = (cIn m i).bl) := fun hpw => by
      obtain ⟨j, hj, e⟩ := (pow2_iff (x := word m.dmem (gA m + BitVec.ofNat 64 120))).mp hpw
      rw [hX.r14, pop_of_pow2 hj e] at hpf
      exact absurd hpf (by decide)
    exact fc_call hfree hpre hX.cb (lim := [(0, 8, 16)]) (by decide) hFB (fr_blk hm1 hwf ww2 hnwp) (hm1.kept hwf)
      hm1.df ((reg_of hm1 sp2).trans (eval_ptr rfl 8)) ((reg_of hm1 di2).trans (by rfl)) hpc1
      fun st2 hpc2 hB2 hcs _ _ _ => .done _ (.inl ⟨hpc2, hB2,
        (hcs .r13 rfl).trans ((reg_of hm1 r132).trans (eval_ptr rfl 1247)),
        (hcs .rbp rfl).trans ((reg_all hm1 kp2 (q := .rbp) (by simp)).trans hX.rbp),
        chRes_none (rpl_sizes hX.l8 hX.hi0 hr (sizes_pow hnp))⟩)
  · -- `log_memory` outside 1 to 30
    have hr : 1 ≤ (RVKc.c0 (cIn m i).z 7).toNat ∧ (RVKc.c0 (cIn m i).z 7).toNat ≤ 4 := by
      leaf_only hc1 [hrate, h15, andW, ↓ja_eval (c := 3) (by decide), ↓ja_eval (c := 29) (by decide)] [hz, b7, b0]
    have hl : ¬(1 ≤ (RVKc.c0 (cIn m i).z 0).toNat ∧ (RVKc.c0 (cIn m i).z 0).toNat ≤ 30) := by
      leaf_only hc1 [hrate, h15, andW, ↓ja_eval (c := 3) (by decide), ↓ja_eval (c := 29) (by decide)] [hz, b7, b0]
    have hpt : CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (st.data.regs.get64 .r14)) (BitVec.ofNat 64 1) =
        true := by
      have h := hc1.2.1
      change (!(CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (st.data.regs.get64 .r14)) (BitVec.ofNat 64 1))) =
        false at h
      simpa only [Bool.not_eq_false'] using h
    rw [hX.r14] at hpt
    have hpw := (pow2_iff (x := word m.dmem (gA m + BitVec.ofNat 64 120))).mpr (pow2_of_pop hpt)
    exact fc_call hfree hpre hX.cb (lim := [(0, 8, 16)]) (by decide) hFB (fr_blk hm1 hwf ww3 hnwp) (hm1.kept hwf)
      hm1.df ((reg_of hm1 sp3).trans (eval_ptr rfl 8)) ((reg_of hm1 di3).trans (by rfl)) hpc1
      fun st2 hpc2 hB2 hcs _ _ _ => .done _ (.inl ⟨hpc2, hB2,
        (hcs .r13 rfl).trans ((reg_of hm1 r133).trans (eval_ptr rfl 1247)),
        (hcs .rbp rfl).trans ((reg_all hm1 kp3 (q := .rbp) (by simp)).trans hX.rbp),
        chRes_none (rpl_sizes hX.l8 hX.hi0 hr (sizes_lm hpw hl))⟩)
  · -- every check passed: the rows' bound loop
    have hr : 1 ≤ (RVKc.c0 (cIn m i).z 7).toNat ∧ (RVKc.c0 (cIn m i).z 7).toNat ≤ 4 := by
      leaf_only hc1 [hrate, h15, andW, ↓ja_eval (c := 3) (by decide), ↓ja_eval (c := 29) (by decide)] [hz, b7, b0]
    have hl : 1 ≤ (RVKc.c0 (cIn m i).z 0).toNat ∧ (RVKc.c0 (cIn m i).z 0).toNat ≤ 30 := by
      leaf_only hc1 [hrate, h15, andW, ↓ja_eval (c := 3) (by decide), ↓ja_eval (c := 29) (by decide)] [hz, b7, b0]
    have hpt : CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (st.data.regs.get64 .r14)) (BitVec.ofNat 64 1) =
        true := by
      have h := hc1.2.1
      change (!(CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (st.data.regs.get64 .r14)) (BitVec.ofNat 64 1))) =
        false at h
      simpa only [Bool.not_eq_false'] using h
    rw [hX.r14] at hpt
    obtain ⟨j, hj, hbl⟩ := pow2_of_pop hpt
    have hpw := (pow2_iff (x := word m.dmem (gA m + BitVec.ofNat 64 120))).mpr ⟨j, hj, hbl⟩
    have hf4 : SameOutside st.data.dmem st1.data.dmem (InRange (st.data.regs.get64 .rax) 48) :=
      (frR hm1 hwf ww4 (r := 1) rfl (by decide)).mono fun q ⟨x, hx, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        dsimp only at h1 h2
        rw [inRange_iff hnwp]
        omega
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp4).trans (eval_ptr rfl 16)
    obtain ⟨hB1, hFB1⟩ := cb_fresh hpre hX.cb hFB hf4 (hm1.kept hwf) hm1.df hsp
    have hY : ∀ q, InRange (st.data.regs.get64 .rax) 48 q → q.toNat < (R m).toNat ∨ (R m).toNat + 3392 ≤ q.toNat :=
      fun q hq => fresh_out hpre hX.cb hFB.fresh hq
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rax := (reg_of hm1 bx4).trans rfl
    have hr1 : w1193.S4.regions[1]? = some 48 := by rw [rg4]; rfl
    have wq : ∀ o, o + 8 ≤ 48 → word st1.data.dmem (st.data.regs.get64 .rax + BitVec.ofNat 64 o) =
        (loadSym w1193.S4.mem 1 o 8).eval E := fun o ho => Sym.Match.word hm1 hwf hr1 rfl ho
    have ld : ∀ o, o + 8 ≤ 3392 → (Sym.load 0 o 8).eval E = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl hmR ho
    refine .done _ (.inr ⟨hpc1, hB1, by omega, (reg_of hm1 r134).trans (eval_ptr rfl 1247),
      (reg_all hm1 kp4 (q := .rbp) (by simp)).trans hX.rbp, by omega, (reg_of hm1 cx4).trans (by rfl),
      (reg_of hm1 ax4).trans (by rw [hbx]; exact add48 _), (reg_of hm1 dx4).trans (hrate.trans (toN _).symm),
      (reg_of hm1 r124).trans ?_, (reg_all hm1 kp4 (q := .r14) (by simp)).trans hX.r14,
      (reg_all hm1 kp4 (q := .r15) (by simp)).trans hX.r15, hX.l8,
      hX.tm.keep hpre hf4 (fun q hq => by have := hY q hq; omega),
      hX.an.keep hpre (by decide) hf4 (fun q hq => by have := hY q hq; omega), hX.hi0, hr, hpw, hl, fun c hc => ?_,
      fun c hc => absurd hc (Nat.not_lt_zero _), by rw [hbx]; exact hFB1,
      (w40_keep hpre hf4 fun q hq => by have := hY q hq; omega).trans hX.w40⟩)
    · show UnOp.apply .tzcnt .W64 (st.data.regs.get64 .r14) = _
      rw [hX.r14, toN (word m.dmem (gA m + BitVec.ofNat 64 120)), hbl, tz2 j hj]
      show _ = BitVec.ofNat 64 (Nat.log2 (word m.dmem (gA m + BitVec.ofNat 64 120)).toNat)
      rw [hbl, Nat.log2_two_pow]
    · rw [hbx, wq (8 * c) (by omega)]
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · show (loadSym w1193.S4.mem 1 0 8).eval E = _
        rw [q0, ld _ (by decide)]
        exact (hX.an 1 (by decide)).1
      · show (loadSym w1193.S4.mem 1 8 8).eval E = _
        rw [q8, ld _ (by decide)]
        exact (hX.an 2 (by decide)).1
      · show (loadSym w1193.S4.mem 1 16 8).eval E = _
        rw [q16, ld _ (by decide)]
        exact (hX.an 3 (by decide)).1
      · show (loadSym w1193.S4.mem 1 24 8).eval E = _
        rw [q24, ld _ (by decide)]
        exact (hX.an 4 (by decide)).1
      · show (loadSym w1193.S4.mem 1 32 8).eval E = _
        rw [q32, ld _ (by decide)]
        exact (hX.an 5 (by decide)).1
      · show (loadSym w1193.S4.mem 1 40 8).eval E = _
        rw [q40, ld _ (by decide)]
        exact (hX.an 6 (by decide)).1

end

end X86.Pilot.NewCall0CSteps6
