module

public import X86.Pilot.NewCall0CW40
public import X86.Pilot.NewCall0CSteps7
import all X86.Pilot.NewCall0CW1218
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: a child slot's rows' bound loop (1218), its exit

`s1218_6`: every row checked; `log_bytecode` outside 4 to 34, to 1617 with the replay failed (`sizes_lb`); else the
heights' iterator in the frame (the rows' block, its end, the floors' table) and `__rust_alloc(48, 8)`, to 1267.
`s1218`: the step by the iteration.
-/

namespace X86.Pilot.NewCall0CSteps8

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1218 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps7

@[expose] public section

/-- JA after `x - 4` against `c`, over an abstract modulus. -/
theorem ja4_nat {x c N : Nat} (hx : x < N) (hc : c + 4 < N) :
    (¬(N - 4 + x) % N < c ∧ ¬(N - 4 + x) % N = c) ↔ (x < 4 ∨ c + 4 < x) := by
  by_cases h4 : x < 4
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show N - 4 + x = (x - 4) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem addL (M : Nat) (x : BitVec 64) :
    (BinOp.apply .add .W64 (BitVec.ofNat 64 M) x).toNat = (M % 2 ^ 64 + x.toNat) % 2 ^ 64 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]

theorem m4 : (18446744073709551612 : Nat) % 2 ^ 64 = 2 ^ 64 - 4 := Nat.mod_eq_of_lt (by decide)

/-- `(2 ^ 64 - 4) + x > c` (unsigned), JA's two flags: `x` below 4 or above `c + 4`. -/
theorem ja4_eval [Labels] {E : Env} {X : Sym} {c : Nat} (hc : c + 4 < 2 ^ 64) :
    (SBool.and (SBool.not (SBool.cmp .ult .W64 (.bin .add .W64 (.lit 18446744073709551612) X) (.lit c)))
      (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551612) X) (.lit c)))).eval E =
      decide ((X.eval E).toNat < 4 ∨ c + 4 < (X.eval E).toNat) := by
  show (!(CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551612) (X.eval E))
    (BitVec.ofNat 64 c)) && !(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551612)
    (X.eval E)) (BitVec.ofNat 64 c))) = _
  generalize X.eval E = x
  have hy : (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551612) x).toNat =
      (2 ^ 64 - 4 + x.toNat) % 2 ^ 64 := by
    rw [addL, m4]
  have hc' : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, CmpOp.apply, low_W64, BitVec.ult,
    decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, hy, hc']
  exact ja4_nat x.isLt hc

theorem sub4_nat {x N : Nat} (h4 : 4 ≤ x) (hx : x < N) : (N - 4 + x) % N = x - 4 := by
  rw [show N - 4 + x = (x - 4) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `(2 ^ 64 - 4) + x` is `x - 4` for `x ≥ 4`. -/
theorem sub4 {x : Nat} (h4 : 4 ≤ x) (hx : x < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551612) (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x - 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [addL, m4, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le x 4) hx)]
  exact sub4_nat h4 hx

variable [AllocModel] [XHost]

/-- **Iteration 6**: the loop's exit. -/
theorem s1218_6 {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label "_RNvCseLJZi906U4A_7___rustc12___rust_alloc") RustAlloc.Pre
      (MallocKit.NonNull RustAlloc.Post))
    {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} {st : MachineState} (h0 : M0 m i d0)
    (hX : X1218 k m i d0 6 st) :
    Eventually (stepX) (fun st => X1617 k m i d0 st ∨ X1620 k m i d0 st ∨ X1267 k m i d0 st ∨
      X1218 k m i d0 (6 + 1) st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  have hFB := hX.blk
  obtain ⟨hmR, -⟩ := mapR hpre hX.cb.cf.kept
  have hkm : Kept m.dmem st.data.dmem := hX.cb.k0.trans hX.cb.kp
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rbx, 48), (KeccakF.tbl fL, 48)] (fun _ => 0)
    (Host.addrOf (k + 1267)).toBitVec
  have hwf : E.WF := env1218 hpre hc hX _
  have hm : Match E S1218_6 st.data := by
    have h0 : Match E (init [3392, 48, 48] [(.rcx, .lit 48), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]
        [(".Lanon.3825c34f5a8ce124acc549245dc313b3.127", 2)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hX.rcx.trans (by rfl), hX.r13.trans (eval_ptr rfl 1247).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ ⟨(Env.base_eq rfl).trans rfl, trivial⟩ trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias
      (r := 1) (o := 0) ?_
    show st.data.regs.get64 .rbx = _
    rw [Env.base_eq (b := st.data.regs.get64 .rbx) (n := 48) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  have hlg : Nat.log2 (cIn m i).bl < 64 := (Nat.log2_lt hX.pw.1).mpr (word m.dmem (gA m + BitVec.ofNat 64 120)).isLt
  have hr12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (Nat.log2 (cIn m i).bl) := hX.r12
  ok_split w1218_6_ok with kp0 cx0 sp0 r120 r130 mem0 rg0 kp1 cx1 si1 di1 sp1 r121 r131 ra1 f0 f1 f2 f3 f4 f5 z592
    z600 z608 z616 z672 z680 z72 ww1 rg1
  walk_open hp w1218_6 hwf hX.pc hm [hr12, ↓ja4_eval (c := 30) (by decide)] [hlg] as st1 hm1 hc1 hpc1
  · -- `log_bytecode` outside 4 to 34: to the block's `free`, the replay failed
    have hlb : ¬(4 ≤ Nat.log2 (cIn m i).bl ∧ Nat.log2 (cIn m i).bl ≤ 34) := by
      leaf_only hc1 [hr12, ↓ja4_eval (c := 30) (by decide)] [hlg]
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
    exact .done _ (.inl ⟨hpc1, cb_dmem hX.cb he hm1.df hsp, (reg_of hm1 r130).trans (eval_ptr rfl 1247),
      (reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp,
      chRes_none (rpl_sizes hX.l8 hX.hi0 hX.rt (sizes_lb hX.pw hlb)), by rw [he, hbx]; exact hFB⟩)
  · -- the heights' iterator and `__rust_alloc(48, 8)`
    have hlb : 4 ≤ Nat.log2 (cIn m i).bl ∧ Nat.log2 (cIn m i).bl ≤ 34 := by
      leaf_only hc1 [hr12, ↓ja4_eval (c := 30) (by decide)] [hlg]
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hlim : ∀ q : BitVec 64, (∃ x ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), ((0 : Nat), (72 : Nat), (80 : Nat)),
        ((0 : Nat), (592 : Nat), (688 : Nat))], (R m).toNat + x.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + x.2.2) →
        (R m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R m).toNat + 688 := fun q h => inLim (by decide) h
    have hlv1 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1 _ fun hw => by
      have := hlim _ hw
      exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl
    have hFB1 : FB d0 st1.data.dmem (st.data.regs.get64 .rbx) 48 := hFB.keep hk1 (congrFun hlv1 _)
    have hY : ∀ q, InRange (st.data.regs.get64 .rbx) 48 q → q.toNat < (R m).toNat ∨ (R m).toNat + 3392 ≤ q.toNat :=
      fun q hq => fresh_out hpre hX.cb hFB.fresh hq
    have hr0 : w1218_6.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
    have ww : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) =
        (loadSym w1218_6.S1.mem 0 o 8).eval E := fun o ho => Sym.Match.word hm1 hwf hr0 rfl ho
    refine ra_call hra hpre hX.cb (lim := [(0, 8, 16), (0, 72, 80), (0, 592, 688)]) (by decide) hf1 hk1 hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) (n := 48) (by decide) (by decide) ((reg_of hm1 di1).trans (by rfl))
      ((reg_of hm1 si1).trans (by rfl)) hpc1
      fun st2 hpc2 hB2 hcs hFB2 hnz hfa hlv hk2 hfine hco => .done _ (.inr (.inr (.inl ?_)))
    obtain ⟨hFBr, hbytes, hap⟩ := blk_ra hpre hX.cb.k0 hFB1 (by decide) hFB2.nw hfa hlv hfine hk2
    have hbx2 : st2.data.regs.get64 .rbx = st.data.regs.get64 .rbx :=
      (hcs .rbx rfl).trans (reg_all hm1 kp1 (q := .rbx) (by simp))
    have hw2 : ∀ o, 16 ≤ o → o + 8 ≤ 3392 →
        word st2.data.dmem (R m + BitVec.ofNat 64 o) = word st1.data.dmem (R m + BitVec.ofNat 64 o) :=
      fun o h1 h2 => keepW hco (by rw [r_off hpre (by omega)]; omega) fun q hq => by
        rw [r_off hpre (by omega)]
        omega
    have hrw2 : ∀ q, InRange (st.data.regs.get64 .rbx) 48 q → st2.data.dmem.get? q = st.data.dmem.get? q :=
      fun q hq => (hbytes q hq).trans (hf1 q fun hw => by
        have := hlim _ hw
        have := hY q hq
        omega)
    have hnw := hFB.nw
    unfold NoWrap at hnw
    refine ⟨hpc2, hB2, (hcs .r13 rfl).trans ((reg_of hm1 r131).trans (eval_ptr rfl 1247)),
      (hcs .rbp rfl).trans ((reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp),
      (hcs .r12 rfl).trans ((reg_of hm1 r121).trans ?_),
      (hcs .r14 rfl).trans ((reg_all hm1 kp1 (q := .r14) (by simp)).trans hX.r14),
      (hcs .r15 rfl).trans ((reg_all hm1 kp1 (q := .r15) (by simp)).trans hX.r15), hX.l8,
      (hX.tm.keep hpre hf1 fun q hq => by have := hlim q hq; omega).keep hpre hco fun q hq => by omega,
      (hX.an.keep hpre (by decide) hf1 fun q hq => by have := hlim q hq; omega).keep hpre (by decide) hco
        fun q hq => by omega,
      hX.hi0, hX.rt, hX.pw, hX.lm, hlb, fun j hj => ?_, hX.ck, by rw [hbx2]; exact hFBr, hFB2, hnz,
      by rw [hbx2]; exact hap, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, ?_,
      (hw2 40 (by decide) (by decide)).trans ((w40_keep hpre hf1 fun q ⟨p, hp, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega).trans hX.w40)⟩
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551612) (st.data.regs.get64 .r12) = _
      rw [hr12, sub4 hlb.1 (by omega)]
    · rw [hbx2, ← hX.rw j hj]
      refine word_congr fun t ht => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hrw2 _ (inRange_add hFB.nw (by omega))
    · rw [hw2 592 (by decide) (by decide), ww 592 (by decide), z592, hbx2]
      rfl
    · rw [hw2 600 (by decide) (by decide), ww 600 (by decide), z600, hbx2]
      exact hX.rax
    · rw [hw2 608 (by decide) (by decide), ww 608 (by decide), z608]
      rfl
    · rw [hw2 616 (by decide) (by decide), ww 616 (by decide), z616]
      rfl
    · rw [hw2 672 (by decide) (by decide), ww 672 (by decide), z672]
      rfl
    · rw [hw2 680 (by decide) (by decide), ww 680 (by decide), z680]
      rfl
    · rw [hw2 (624 + 8 * j) (by omega) (by omega), ww (624 + 8 * j) (by omega)]
      have hl : ∀ t, t + 8 ≤ 48 → (Sym.load 2 t 8).eval E = word m.dmem (KeccakF.tbl fL + BitVec.ofNat 64 t) :=
        fun t ht => (load_eq (r := 2) rfl (hc.fl.M.of_kept hkm) ht).trans (rc_word hpre hX.cb.fr h0.2 h0.1 hc.fl ht)
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · show (loadSym w1218_6.S1.mem 0 624 8).eval E = _
        rw [f0]
        exact hl 0 (by decide)
      · show (loadSym w1218_6.S1.mem 0 632 8).eval E = _
        rw [f1]
        exact hl 8 (by decide)
      · show (loadSym w1218_6.S1.mem 0 640 8).eval E = _
        rw [f2]
        exact hl 16 (by decide)
      · show (loadSym w1218_6.S1.mem 0 648 8).eval E = _
        rw [f3]
        exact hl 24 (by decide)
      · show (loadSym w1218_6.S1.mem 0 656 8).eval E = _
        rw [f4]
        exact hl 32 (by decide)
      · show (loadSym w1218_6.S1.mem 0 664 8).eval E = _
        rw [f5]
        exact hl 40 (by decide)
    · rw [hw2 72 (by decide) (by decide), ww 72 (by decide), z72]
      exact hX.rdx

/-- **From 1218**: the step by the iteration. -/
theorem s1218 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hra : Spec (Labels.label "_RNvCseLJZi906U4A_7___rustc12___rust_alloc") RustAlloc.Pre
      (MallocKit.NonNull RustAlloc.Post)) : S1218 k := by
  intro m hpre hc i d0 j st h0 hX
  have hj := hX.c6
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s1218_0 hp hfree hpre hc hX
  · exact s1218_1 hp hfree hpre hc hX
  · exact s1218_2 hp hfree hpre hc hX
  · exact s1218_3 hp hfree hpre hc hX
  · exact s1218_4 hp hfree hpre hc hX
  · exact s1218_5 hp hfree hpre hc hX
  · exact s1218_6 hp hra hpre hc h0 hX

end

end X86.Pilot.NewCall0CSteps8
