module

public import X86.Pilot.GPowExtGoi

/-!
# `GPow::extend`: a turn of the loop

From the head (`At23`): `w23` stores `pow[k] = mul_by_g(pow[k - 1])` (the bounds checks excluded), then the next
head, the return, or `coarse.get_or_insert(pow[k], k)` and `w43` to the next head or the return (`turn`).
-/

namespace X86.Pilot.GPowX

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit X86.Cfg X86.Code.F.Extend_3632611c
  X86.Pilot.GPowExtWalks

@[expose] public section

/-- `mul_by_g` as the binary computes it: `(x + x) ^ ((x >> 63 arithmetic) & 27)`. -/
theorem mulG_sym (x : BitVec 64) : BinOp.apply .xor .W64 (BinOp.apply .and .W32
    (BinOp.apply .sar .W64 x (BitVec.ofNat 64 63)) (BitVec.ofNat 64 27)) (BinOp.apply .add .W64 x x) =
    F128Inv.mulByG x := by
  rw [F128Inv.gmask]
  simp only [BinOp.apply, low_W64, ext_W64, F128Inv.mulByG]
  rw [ReduceMap.add_self_shl]
  exact BitVec.xor_comm _ _

/-- The turn's test `k & 63` on the low byte. -/
theorem tst [Labels] (E : Env) {K : Nat} (h : E.regs .r14 = BitVec.ofNat 64 K) :
    (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .r14) (.lit 63)) (.lit 0))).eval E = !decide (K % 64 = 0) := by
  show (!(low .W8 (BinOp.apply .and .W8 (E.regs .r14) (BitVec.ofNat 64 63)) == low .W8 (BitVec.ofNat 64 0))) = _
  rw [h]
  congr 1
  simp only [BinOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 63 % 2 ^ 64 % 2 ^ 8 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `K - 1` as the binary adds `2^64 - 1` (a proof by `omega` on the sum hits the kernel's recursion limit). -/
theorem sub1 {K : Nat} (h1 : 1 ≤ K) (h2 : K < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 K) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 (K - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  simp only [BinOp.apply, low_W64, ext_W64, Nat.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show j + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
    show 18446744073709551615 % 2 ^ 64 = 2 ^ 64 - 1 from rfl, show j + 1 + (2 ^ 64 - 1) = j + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]

section
variable [AllocModel] [XHostV]

/-- The turn's environment: the frame, the powers' header, `pow[K - 1]`, `pow[K]`. -/
abbrev ET (k : Nat) (m : MachineData) (K : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(F m, 56), (selfOf m, 24), (ptrW d.dmem (selfOf m) + BitVec.ofNat 64 (8 * (K - 1)), 8),
    (ptrW d.dmem (selfOf m) + BitVec.ofNat 64 (8 * K), 8)] (fun _ => 0) (Host.addrOf (k + 43)).toBitVec

theorem ET_wf {k : Nat} {m : MachineData} (hpre : Pre m) {K : Nat} {st : MachineState} (hA : At23 k m K st) :
    (ET k m K st.data).WF := by
  have hI := hA.inv
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hup := hpre.up
  have hl1 := hpre.gp.len1
  have hlo := hA.lo
  have hhi := hA.hi
  have hcap := hI.cap
  have hc0 : 0 < capW st.data.dmem (selfOf m) * 8 := by omega
  obtain ⟨wM, wN, wF⟩ := win_sub hpre (x := WE m) (n := stack + 288) (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨fM, fN, fF⟩ := win_sub hpre (x := F m) (n := 56) (by omega_only [gf, gw, glo])
    (by omega_only [gf, gw, glo, gtop])
  have fM' : Mapped st.data.dmem (F m) 56 := fun i hi => hI.gl.mp _ (fF i hi) (fM i hi)
  have sM : Mapped st.data.dmem (selfOf m) 24 := fun i hi => hI.gl.mp _ (f88 hpre i (by omega)) (m88 hpre i (by omega))
  have pn := hI.pNw
  unfold NoWrap at pn
  have hPW := hI.pNew.apart hc0 wM wN (by omega) wF
  have hPS := hI.pS hpre
  have sW := hpre.aw.hs
  have sn := hpre.gp.sNw
  unfold Apart at hPW hPS sW
  unfold NoWrap at sn
  have hK1 : 1 ≤ K := by unfold a0 at hlo; omega
  have e1 : (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * (K - 1))).toNat =
      (ptrW st.data.dmem (selfOf m)).toNat + 8 * (K - 1) := toNat_add_ofNat _ _ (by omega)
  have e2 : (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * K)).toNat =
      (ptrW st.data.dmem (selfOf m)).toNat + 8 * K := toNat_add_ofNat _ _ (by omega)
  have m1 : Mapped st.data.dmem (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * (K - 1))) 8 :=
    hI.pMap.shift (by omega)
  have m2 : Mapped st.data.dmem (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * K)) 8 := hI.pMap.shift (by omega)
  have n1 : NoWrap (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * (K - 1))) 8 := by
    unfold NoWrap; rw [e1]; omega
  have n2 : NoWrap (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * K)) 8 := by unfold NoWrap; rw [e2]; omega
  env_with [⟨fM', fN⟩, ⟨sM, hpre.gp.sNw.mono (by decide)⟩, ⟨m1, n1⟩, ⟨m2, n2⟩]
    [e1, e2, hPW, hPS, sW, gf, gw, glo, gtop, hcap, hhi, hK1]

theorem ET_match {k : Nat} {m : MachineData} (hpre : Pre m) {K : Nat} {st : MachineState} (hA : At23 k m K st) :
    Match (ET k m K st.data) S23 st.data := by
  have hI := hA.inv
  have hup := hpre.up
  have hl1 := hpre.gp.len1
  have hlo := hA.lo
  have hhi := hA.hi
  have hK1 : 1 ≤ K := by unfold a0 at hlo; omega
  have sM : Mapped st.data.dmem (selfOf m) 24 := fun i hi => hI.gl.mp _ (f88 hpre i (by omega)) (m88 hpre i (by omega))
  have hP : (ET k m K st.data).load 1 8 8 = ptrW st.data.dmem (selfOf m) := load_eq (r := 1) rfl sM (by decide)
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 K := hA.r14
  have hrsp : rspOf st.data = F m + BitVec.ofNat 64 8 := hA.rsp
  match_with using [S23] [hrsp] []
  · show st.data.regs.get64 .rbx = (ET k m K st.data).base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (show (ET k m K st.data).regions[1]? = some (selfOf m, 24) from rfl),
      show BitVec.ofInt 64 0 = 0 from rfl]
    exact hA.rbx.trans (BitVec.add_zero _).symm
  · show BinOp.apply .add .W64 ((ET k m K st.data).load 1 8 8) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8)) =
      (ET k m K st.data).base 2 + BitVec.ofInt 64 16
    rw [Env.base_eq (show (ET k m K st.data).regions[2]? =
      some (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * (K - 1)), 8) from rfl), hP, hr14]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, show (BitVec.ofInt 64 16).toNat = 16 from rfl,
      Width.bits]
    omega
  · show BinOp.apply .add .W64 ((ET k m K st.data).load 1 8 8) (BinOp.apply .mul .W64
      (st.data.regs.get64 .r14) (BitVec.ofNat 64 8)) = (ET k m K st.data).base 3 + BitVec.ofInt 64 0
    rw [Env.base_eq (show (ET k m K st.data).regions[3]? =
      some (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * K), 8) from rfl), hP, hr14]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, show (BitVec.ofInt 64 0).toNat = 0 from rfl,
      Width.bits]
    omega

/-- **The loop's return**: the pops from the frame's words, the postcondition from the invariant past `upto`. -/
theorem loopRet {m : MachineData} (hpre : Pre m) {R : List (BitVec 64 × Nat)} {ret : BitVec 64} {d : MachineData}
    {S : SState} {st : MachineState} (hr : R[0]? = some (F m, 56))
    (hm : Match (Env.ofMachine d R (fun _ => 0) ret) S st.data) (hfm : Mapped d.dmem (F m) 56)
    (hws : WordsAt d.dmem (F m) (ws m)) (hbp : reg d .rbp = reg m .rbp) (hsp : S.reg .rsp = some (.ptr 0 56))
    (hpops : popsOk S 0 pops = true)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval (Env.ofMachine d R (fun _ => 0) ret)))
    (hI : Inv m (upOf m + 1) (upOf m + 1) st.data.dmem) (hdf : st.data.df = m.df) : Ret m st := by
  have g := hpre.geo
  have gf := g.f
  have glo := g.lo
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, -⟩ := post_of_inv hpre hI
  refine ⟨exit_ret hr hfm (o := 48) (by decide) (hws (48, word m.dmem (rspOf m)) (by simp [ws])) hpc,
    exit_rsp hm hr hsp (k := 56) ?_,
    p1, p2, p3, p4, p5, p6, p7, exit_saved hm hr hfm hpops (fun p hp => ?_) (fun q hq hq' => ?_), hdf⟩
  · unfold F
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega_only [glo, (rspOf m).isLt]
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hws (8, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hws (16, reg m .r12) (by simp [ws])⟩
    · exact ⟨by decide, hws (24, reg m .r13) (by simp [ws])⟩
    · exact ⟨by decide, hws (32, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hws (40, reg m .r15) (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp [pops]) hq'
    · exact hbp
    all_goals exact absurd (by simp [pops]) hq'

/-- The stored power: `mul_by_g` of the previous one. -/
theorem wr_val {k : Nat} {m : MachineData} {K : Nat} {st : MachineState} (hA : At23 k m K st)
    {S : SState} {d : MachineData} (hm : Match (ET k m K st.data) S d) (hwf : (ET k m K st.data).WF)
    (hr : S.regions = [56, 24, 8, 8])
    (hS : loadSym S.mem 3 0 8 = .bin .xor .W64 (.bin .and .W32 (.bin .sar .W64 (.load 2 0 8) (.lit 63)) (.lit 27))
      (.bin .add .W64 (.load 2 0 8) (.load 2 0 8))) :
    word d.dmem (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * K)) =
      F128Inv.mulByG (pw st.data.dmem (selfOf m) (K - 1)) := by
  have hI := hA.inv
  have hcap := hI.cap
  have hhi := hA.hi
  have h := hm.word hwf (r := 3) (sz := 8) (o := 0) (by rw [hr]; rfl) rfl (by decide)
  rw [BitVec.add_zero, hS] at h
  rw [h]
  show BinOp.apply .xor .W64 (BinOp.apply .and .W32 (BinOp.apply .sar .W64 ((ET k m K st.data).load 2 0 8)
    (BitVec.ofNat 64 63)) (BitVec.ofNat 64 27)) (BinOp.apply .add .W64 ((ET k m K st.data).load 2 0 8)
    ((ET k m K st.data).load 2 0 8)) = _
  rw [mulG_sym, load_eq (r := 2) rfl (hI.pMap.shift (by omega)) (by decide), BitVec.add_zero]
  rfl

/-- **A turn**: from the head at `K`, the head at `K + 1` or the return. -/
theorem turn {k : Nat} (hp : Placed code k)
    (hgoi : Spec (Labels.label goiL) GetOrInsert.Pre GetOrInsert.PostNz) {m : MachineData} (hpre : Pre m) {K : Nat}
    {st : MachineState} (hA : At23 k m K st) :
    Eventually (stepX) (fun st' => At23 k m (K + 1) st' ∨ Ret m st') st := by
  have hI := hA.inv
  have hwf := ET_wf hpre hA
  have hm := ET_match hpre hA
  have hup := hpre.up
  have hl1 := hpre.gp.len1
  have hlo := hA.lo
  have hhi := hA.hi
  have hK1 : 1 ≤ K := by unfold a0 at hlo; omega
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 K := hA.r14
  have hr12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (upOf m + 1) := hA.r12
  have sM : Mapped st.data.dmem (selfOf m) 24 := fun i hi => hI.gl.mp _ (f88 hpre i (by omega)) (m88 hpre i (by omega))
  have hln : (ET k m K st.data).load 1 16 8 = BitVec.ofNat 64 (upOf m + 1) := by
    rw [load_eq (r := 1) rfl sM (by decide)]
    have e := hI.len
    unfold lenW at e
    rw [← e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsub := sub1 hK1 (by omega)
  ok_split w23_ok with a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hcap := hI.cap
  have hc0 : 0 < capW st.data.dmem (selfOf m) * 8 := by omega
  obtain ⟨wM, wN, wF⟩ := win_sub hpre (x := WE m) (n := stack + 288) (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨fM, fN, fF⟩ := win_sub hpre (x := F m) (n := 56) (by omega_only [gf, gw, glo])
    (by omega_only [gf, gw, glo, gtop])
  have fM' : Mapped st.data.dmem (F m) 56 := fun i hi => hI.gl.mp _ (fF i hi) (fM i hi)
  have pn := hI.pNw
  unfold NoWrap at pn
  have hPW := hI.pNew.apart hc0 wM wN (by omega) wF
  unfold Apart at hPW
  have e2 : (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * K)).toNat =
      (ptrW st.data.dmem (selfOf m)).toNat + 8 * K := toNat_add_ofNat _ _ (by omega)
  have n2 : NoWrap (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * K)) 8 := by unfold NoWrap; rw [e2]; omega
  -- The frame's words miss the stored power.
  have hwK : ∀ p ∈ ws m, ∀ i < 8,
      ¬InRange (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * K)) 8
        (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) :=
    fun p hp i hi hx => by
      have ho : p.1 ≤ 48 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have ef : (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (F m).toNat + p.1 + i := by
        have e1 : (F m + BitVec.ofNat 64 p.1).toNat = (F m).toNat + p.1 :=
          toNat_add_ofNat _ _ (by omega_only [gf, glo, gtop, ho])
        rw [toNat_add_ofNat _ _ (by rw [e1]; omega_only [gf, glo, gtop, ho, hi]), e1]
      rw [inRange_iff n2, e2, ef] at hx
      omega_only [hx, hPW, gf, gw, glo, ho, hi, hcap, hhi]
  walk_open hp w23 hwf hA.pc hm [hr14, hr12, hln, hsub] [hK1, hhi, hup] as st1 hm1 hc1 hpc1
  · have hK : K % 64 ≠ 0 := by
      have h : (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .r14) (.lit 63)) (.lit 0))).eval
        (ET k m K st.data) = true := hc1.2.1
      rw [tst (ET k m K st.data) hr14] at h
      simpa using h
    have hne : K + 1 ≠ upOf m + 1 := by leaf_only hc1 [hr14, hr12, hln, hsub] [hK1, hhi, hup]
    have hf3 : SameOutside st.data.dmem st1.data.dmem
        (InRange (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * K)) 8) :=
      (frR hm1 hwf c9 (r := 3) rfl rfl).mono fun q ⟨pr, hpr, h1, h2⟩ => by
        simp only [List.mem_singleton] at hpr
        subst hpr
        dsimp only at h1 h2
        rw [inRange_iff n2]
        omega
    have hI2 := Inv.skip (Inv.write hpre hK1 hlo hhi hI (hf3.mono fun q hq => .inl hq) (hm1.kept hwf)
      (wr_val hA hm1 hwf c10 c8)) hlo hK
    refine .done _ (.inl ⟨hpc1, (hm1.regs .rsp _ c5).trans (eval_ptr rfl 8),
      (reg_all hm1 c1 (q := .rbx) (by simp)).trans hA.rbx, (reg_all hm1 c1 (q := .r12) (by simp)).trans hA.r12,
      ?_, (reg_all hm1 c1 (q := .r15) (by simp)).trans hA.r15, (reg_all hm1 c1 (q := .rbp) (by simp)).trans hA.rbp,
      by omega, by omega, hA.words.keep hf3 hwK, hm1.df.trans hA.df, hI2⟩)
    refine (hm1.regs .r14 _ c7).trans ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
    rw [hr14]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    omega
  · have hK : K % 64 ≠ 0 := by
      have h : (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .r14) (.lit 63)) (.lit 0))).eval
        (ET k m K st.data) = true := hc1.2.1
      rw [tst (ET k m K st.data) hr14] at h
      simpa using h
    have heq : K = upOf m := by leaf_only hc1 [hr14, hr12, hln, hsub] [hK1, hhi, hup]
    have hf3 : SameOutside st.data.dmem st1.data.dmem
        (InRange (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * K)) 8) :=
      (frR hm1 hwf d12 (r := 3) rfl rfl).mono fun q ⟨pr, hpr, h1, h2⟩ => by
        simp only [List.mem_singleton] at hpr
        subst hpr
        dsimp only at h1 h2
        rw [inRange_iff n2]
        omega
    have hI2 := Inv.skip (Inv.write hpre hK1 hlo hhi hI (hf3.mono fun q hq => .inl hq) (hm1.kept hwf)
      (wr_val hA hm1 hwf d13 d11)) hlo hK
    rw [heq] at hI2
    exact .done _ (.inr (loopRet hpre rfl hm1 fM' hA.words hA.rbp d6 w23S3_pops hpc1 hI2 (hm1.df.trans hA.df)))
  · have hK0 : K % 64 = 0 := by
      have h : (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .r14) (.lit 63)) (.lit 0))).eval
        (ET k m K st.data) = false := hc1.1
      rw [tst (ET k m K st.data) hr14] at h
      simpa using h
    have hfw : SameOutside st.data.dmem st1.data.dmem (fun q =>
        InRange (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * K)) 8 q ∨ InRange (F m) 8 q) :=
      (hm1.sameOutside_within hwf e11).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        · right
          rw [inRange_iff (fN.mono (by decide))]
          dsimp only at h1 h2
          omega
        · left
          rw [inRange_iff n2]
          dsimp only at h1 h2
          omega
    have hI1 := Inv.write hpre hK1 hlo hhi hI (hfw.mono fun q hq => hq.elim .inl fun h =>
      .inr (frame_win hpre (h.mono (by decide)))) (hm1.kept hwf) (wr_val hA hm1 hwf e12 e10)
    have hws1 : WordsAt st1.data.dmem (F m) (ws m) := hA.words.keep hfw fun p hp i hi hx => hx.elim (hwK p hp i hi)
      fun hx => by
        have ho : 8 ≤ p.1 ∧ p.1 ≤ 48 := by
          simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        have e1 : (F m + BitVec.ofNat 64 p.1).toNat = (F m).toNat + p.1 :=
          toNat_add_ofNat _ _ (by omega_only [gf, glo, gtop, ho])
        rw [inRange_iff (fN.mono (by decide)), toNat_add_ofNat _ _ (by rw [e1]; omega_only [gf, glo, gtop, ho, hi]),
          e1] at hx
        omega_only [hx, ho]
    have hsp1 : rspOf st1.data = F m := by
      rw [show rspOf st1.data = _ from hm1.regs .rsp _ e7]
      exact (eval_ptr (env := ET k m K st.data) (sz := 56) rfl 0).trans (BitVec.add_zero _)
    have hs1 : GetOrInsert.selfOf st1.data = selfOf m + BitVec.ofNat 64 56 := (hm1.regs .rdi _ e6).trans hA.r15
    have hdf1 : st1.data.df = false := hm1.df.trans (hA.df.trans hpre.df)
    have hkey : GetOrInsert.keyOf st1.data = pw st1.data.dmem (selfOf m) K := by
      rw [hI1.pv K (by omega)]
      refine (hm1.regs .rsi _ e5).trans ?_
      show BinOp.apply .xor .W64 (BinOp.apply .and .W32 (BinOp.apply .sar .W64 ((ET k m K st.data).load 2 0 8)
        (BitVec.ofNat 64 63)) (BitVec.ofNat 64 27)) (BinOp.apply .add .W64 ((ET k m K st.data).load 2 0 8)
        ((ET k m K st.data).load 2 0 8)) = _
      rw [mulG_sym, load_eq (r := 2) rfl (hI.pMap.shift (by omega)) (by decide), BitVec.add_zero,
        show word st.data.dmem (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * (K - 1))) =
          pw st.data.dmem (selfOf m) (K - 1) from rfl, hI.pv (K - 1) (by omega)]
      obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      simp only [powM, show ¬(K' + 1 < a0 m) by omega, ↓reduceIte, Nat.add_sub_cancel]
    have hval : GetOrInsert.valOf st1.data = BitVec.ofNat 64 K := by
      unfold GetOrInsert.valOf
      rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ e4]
      show UnOp.apply .trunc .W32 (UnOp.apply .trunc .W32 (st.data.regs.get64 .r14)) = _
      rw [hr14]
      apply BitVec.eq_of_toNat_eq
      simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have hpre1 := goiPre hpre hI1 hs1 hsp1 hdf1
    have hcf : CallFrame st1.data (F m) (ws m) st1.data := ⟨hws1, rfl, fun _ h => h⟩
    obtain ⟨eW, eW2⟩ := wr_win hpre hsp1
    have sW := hpre.aw.hs
    have wG := hpre.wG
    unfold Apart at sW wG
    have hCW : mN st1.data.dmem (selfOf m + BitVec.ofNat 64 56) ≠ 0 →
        Apart (mP st1.data.dmem (selfOf m + BitVec.ofNat 64 56)) (24 * mN st1.data.dmem (selfOf m + BitVec.ofNat 64 56))
          (WE m) (stack + 288) := fun hn => hI1.cNew.apart (by omega) wM wN (by omega) wF
    have hk1 := hm1.kept hwf
    refine X86.Cfg.CallFrame.free hcf hpc1 hgoi hpre1
      (X := fun q => InRange (selfOf m + BitVec.ofNat 64 56) 32 q ∨
        InRange (mP st1.data.dmem (selfOf m + BitVec.ofNat 64 56))
          (24 * mN st1.data.dmem (selfOf m + BitVec.ofNat 64 56)) q ∨
        InRange base size q ∨ InRange (WR 160 st1.data) (stack + 192) q ∨ st1.data.dmem.get? q = none)
      (Rf := InRange (GetOrInsert.ptrW st1.data) (24 * GetOrInsert.nOf st1.data)) (fun d' hq => ?_)
      (fun p hp j hj hx => ?_) fun st2 hpc2 hsp2 hq hcfo hcs => ?_
    · obtain ⟨⟨-, -, -, -, -, -, -, -, hblk, hso, hsv⟩, -⟩ := hq
      have eC : GetOrInsert.ptrW st1.data = mP st1.data.dmem (selfOf m + BitVec.ofNat 64 56) := by
        unfold GetOrInsert.ptrW mP
        rw [hs1]
      have eN : GetOrInsert.nOf st1.data = mN st1.data.dmem (selfOf m + BitVec.ofNat 64 56) := by
        unfold GetOrInsert.nOf GetOrInsert.nW mN
        rw [hs1]
      refine ⟨hso.mono fun q hq => ?_, hsv⟩
      rcases hq with h | h | h | h | h
      · rw [hs1] at h
        exact .inl h
      · rw [eC, eN] at h
        exact .inr (.inl h)
      · by_cases hg : GetOrInsert.grOf st1.data
        · obtain ⟨e, hlt⟩ := inRange_at h
          rw [e]
          exact .inr (.inr (.inr (.inr ((hblk.1 hg).1.2.1 _ hlt))))
        · have hg' : ¬GetOrInsert.grows (GetOrInsert.nOf st1.data) (GetOrInsert.lenOf st1.data) := hg
          have e : GetOrInsert.nnOf st1.data = GetOrInsert.nOf st1.data := by
            unfold GetOrInsert.nnOf GetOrInsert.n1
            simp only [hg', ↓reduceIte]
          rw [(hblk.2 hg).1, e, eC, eN] at h
          exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    · have ho : 8 ≤ p.1 ∧ p.1 ≤ 48 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have e1 : (F m + BitVec.ofNat 64 p.1).toNat = (F m).toNat + p.1 :=
        toNat_add_ofNat _ _ (by omega_only [gf, glo, gtop, ho])
      have ef : (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (F m).toNat + p.1 + j := by
        rw [toNat_add_ofNat _ _ (by rw [e1]; omega_only [gf, glo, gtop, ho, hj]), e1]
      rcases hx with hx | hx | hx | hx | hx
      · rw [inRange_iff (hpre.gp.sNw.shift (by omega) (by omega)), ef,
          toNat_add_ofNat _ _ (by have := hpre.gp.sNw; unfold NoWrap at this; omega)] at hx
        omega_only [hx, sW, gf, gw, glo, ho, hj]
      · by_cases hn : mN st1.data.dmem (selfOf m + BitVec.ofNat 64 56) = 0
        · rw [hn] at hx
          unfold InRange at hx
          omega
        · have hA' := hCW hn
          unfold Apart at hA'
          rw [inRange_iff (hI1.crs.tbl hn).2.1, ef] at hx
          omega_only [hx, hA', gf, gw, glo, ho, hj]
      · rw [inRange_iff base_nw, ef] at hx
        omega_only [hx, wG, gf, gw, glo, ho, hj]
      · rw [inRange_iff ((win_sub hpre (x := WR 160 st1.data) (n := stack + 200) (by omega) (by omega)).2.1.mono
          (by omega)), ef, eW] at hx
        omega_only [hx, gf, gw, glo, ho, hj]
      · have h := (fM'.of_kept hk1) (p.1 + j) (by omega)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, hx] at h
        exact absurd h (by simp)
    have hI2 := Inv.goi hpre hlo hhi hK0 hI1 hs1 hsp1 hdf1 hkey hval hq
    have fM2 : Mapped st2.data.dmem (F m) 56 := hcfo.kept_of (fM'.of_kept hk1) fun i hi hx => by
      have hx' : InRange (mP st1.data.dmem (selfOf m + BitVec.ofNat 64 56))
          (24 * mN st1.data.dmem (selfOf m + BitVec.ofNat 64 56)) (F m + BitVec.ofNat 64 i) := by
        unfold GetOrInsert.ptrW GetOrInsert.nOf GetOrInsert.nW at hx
        rw [hs1] at hx
        exact hx
      by_cases hn : mN st1.data.dmem (selfOf m + BitVec.ofNat 64 56) = 0
      · rw [hn] at hx'
        unfold InRange at hx'
        omega
      · have hA' := hCW hn
        unfold Apart at hA'
        have ef : (F m + BitVec.ofNat 64 i).toNat = (F m).toNat + i :=
          toNat_add_ofNat _ _ (by omega_only [gf, glo, gtop, hi])
        rw [inRange_iff (hI1.crs.tbl hn).2.1, ef] at hx'
        omega_only [hx', hA', gf, gw, glo, hi]
    have hwf3 : (Env.ofMachine st2.data [(F m, 56)] (fun _ => 0) 0).WF :=
      Env.wf_of ⟨⟨fM2, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hsp2' : rspOf st2.data = F m + BitVec.ofNat 64 8 := by rw [hsp2, hsp1]
    have hm3 : Match (Env.ofMachine st2.data [(F m, 56)] (fun _ => 0) 0) S43 st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    have h12 : st2.data.regs.get64 .r12 = BitVec.ofNat 64 (upOf m + 1) :=
      (hcs .r12 rfl).trans ((reg_all hm1 e1 (q := .r12) (by simp)).trans hA.r12)
    have h13 : st2.data.regs.get64 .r13 = BitVec.ofNat 64 (K + 1) := by
      refine (hcs .r13 rfl).trans ((hm1.regs .r13 _ e8).trans ?_)
      show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
      rw [hr14]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      omega
    have hbx2 : st2.data.regs.get64 .rbx = selfOf m :=
      (hcs .rbx rfl).trans ((reg_all hm1 e1 (q := .rbx) (by simp)).trans hA.rbx)
    have h152 : st2.data.regs.get64 .r15 = selfOf m + BitVec.ofNat 64 56 :=
      (hcs .r15 rfl).trans ((reg_all hm1 e1 (q := .r15) (by simp)).trans hA.r15)
    have hbp2 : reg st2.data .rbp = reg m .rbp :=
      (hcs .rbp rfl).trans ((reg_all hm1 e1 (q := .rbp) (by simp)).trans hA.rbp)
    have hdf2 : st2.data.df = m.df := hcfo.df.trans (hm1.df.trans hA.df)
    ok_split w43_ok with f1 f2 f3 f4 f5 g1 g2 g3 g4 g5 g6 g7 g8 g9
    walk_open hp w43 hwf3 hpc2 hm3 [h12, h13] [hhi, hup] as st3 hm4 hc4 hpc4
    · have hne : K + 1 ≠ upOf m + 1 := by leaf_only hc4 [h12, h13] [hhi, hup]
      have hd4 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm4 hwf3 f4
      exact .done _ (.inl ⟨hpc4, (hm4.regs .rsp _ f2).trans (eval_ptr rfl 8),
        (reg_all hm4 f1 (q := .rbx) (by simp)).trans hbx2, (reg_all hm4 f1 (q := .r12) (by simp)).trans h12,
        (hm4.regs .r14 _ f3).trans h13, (reg_all hm4 f1 (q := .r15) (by simp)).trans h152,
        (reg_all hm4 f1 (q := .rbp) (by simp)).trans hbp2, by omega, by omega, hd4 ▸ hcfo.words,
        hm4.df.trans hdf2, hd4 ▸ hI2⟩)
    · have heq : K = upOf m := by leaf_only hc4 [h12, h13] [hhi, hup]
      have hd4 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm4 hwf3 g8
      rw [heq] at hI2
      exact .done _ (.inr (loopRet hpre rfl hm4 fM2 hcfo.words hbp2 g3 w43S1_pops hpc4 (hd4 ▸ hI2)
        (hm4.df.trans hdf2)))

end

end

end X86.Pilot.GPowX
