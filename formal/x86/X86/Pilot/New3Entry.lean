module

public import X86.Pilot.New3Cpy
public import X86.Sym.Gf2

/-!
# `BitFold::new`: the entry

The pushes, the stack probe, the size checks (a trap unless `n % 8 = 0` and `512 n <= 2^63 - 16`), then `out` the
empty vector when `n = 0`, else `malloc(512 n)` (a trap on null) and the chunk head at chunk 0.
-/

namespace X86.Pilot.New3

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.New3Model X86.Pilot.New3Walks
open X86.Code.F.New_3

@[expose] public section

theorem ultC (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp [CmpOp.apply, BitVec.ult]

/-- A 64-bit right shift of a number. -/
theorem shrN {a k : Nat} (hs : shiftCount .W64 (BitVec.ofNat 64 k) = k) (ha : a < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 k) = BitVec.ofNat 64 (a / 2 ^ k) := by
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 a >>> k).toNat = (BitVec.ofNat 64 (a / 2 ^ k)).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

/-- The low three bits' test, `n % 8 != 0`. -/
theorem lo7_false [Labels] {E : Env} {b : Bool} {n : Nat} (hx : E.regs .rdx = BitVec.ofNat 64 n) (h8 : n % 8 = 0)
    (h : lo7.eval E = b) : b = false := by
  have hz : low .W8 (BitVec.ofNat 64 n) &&& low .W8 (BitVec.ofNat 64 7) = 0 := by
    apply BitVec.eq_of_toNat_eq
    show (low .W8 (BitVec.ofNat 64 n) &&& low .W8 (BitVec.ofNat 64 7)).toNat = 0
    simp only [low, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    rw [show 7 % 2 ^ 64 % 2 ^ 8 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [lo7, SBool.eval, Sym.eval, hx, CmpOp.apply, BinOp.apply, hz] at h
  subst h
  decide

/-- The size test: `n < 2^55 - 7` and `512 n <= 2^63 - 16`. -/
theorem szC_true [Labels] {E : Env} {b : Bool} {n : Nat} (hx : E.regs .rdx = BitVec.ofNat 64 n)
    (hn : n * 512 < 2 ^ 63) (h : szC.eval E = b) : b = true := by
  have h9 : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 9) = BitVec.ofNat 64 (n * 2 ^ 9) :=
    shlN (by decide) (by omega)
  have c1 : n < 36028797018963961 := by omega
  have c2 : n * 2 ^ 9 < 9223372036854775792 := by omega
  have t1 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  have t2 : (BitVec.ofNat 64 (n * 2 ^ 9)).toNat = n * 2 ^ 9 := by rw [BitVec.toNat_ofNat]; omega
  have t3 : (BitVec.ofNat 64 36028797018963961).toNat = 36028797018963961 := rfl
  have t4 : (BitVec.ofNat 64 9223372036854775792).toNat = 9223372036854775792 := rfl
  simp only [szC, SBool.eval, Sym.eval, hx] at h
  simp only [h9] at h
  simp only [ultC, eqC, t1, t2, t3, t4, c1, c2, decide_true, Bool.true_or, ↓reduceIte] at h
  simp only [BinOp.apply, Gf2.low8_replaceLow] at h
  subst h
  decide

/-- The zero size test, `512 n = 0`. -/
theorem z9_iff [Labels] {E : Env} {b : Bool} {n : Nat} (hx : E.regs .rdx = BitVec.ofNat 64 n)
    (hn : n * 512 < 2 ^ 63) (h : z9.eval E = b) : b = true ↔ n = 0 := by
  have h9 : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 9) = BitVec.ofNat 64 (n * 2 ^ 9) :=
    shlN (by decide) (by omega)
  simp only [z9, SBool.eval, Sym.eval, hx] at h
  simp only [h9] at h
  simp only [eqC, BinOp.apply, low_W64, ext_W64, BitVec.and_self, BitVec.toNat_ofNat] at h
  rw [← h]
  simp only [decide_eq_true_eq]
  omega

theorem notZ_iff [Labels] {E : Env} {b : Bool} (x : Reg64)
    (h : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg x) (.reg x)) (.lit 0))).eval E = b) :
    b = true ↔ E.regs x ≠ 0 := by
  have h' : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg x) (.reg x)) (.lit 0)).eval E = !b := by
    rw [← h]
    simp only [SBool.eval, Bool.not_not]
  have := zero_test x _ h'
  cases b <;> simp_all

section
variable [AllocModel]

theorem Stk.mono {fr fr' : Nat} {m : MachineData} (h : Stk fr' m) (hle : fr ≤ fr') : Stk fr m := by
  have hs := h.sp
  have w0 := h.wNw
  unfold NoWrap at w0
  have hW : W fr m = W fr' m + BitVec.ofNat 64 (fr' - fr) := by
    unfold W
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [toNat_below (by omega)]; omega), toNat_below (by omega), toNat_below (by omega)]
    omega
  have hWn : (W fr' m).toNat = (rspOf m).toNat - (stack + fr') := toNat_below (by omega)
  refine ⟨by omega, ?_, ?_, ?_, h.df⟩
  · rw [hW]; exact (h.wMap.shift (by omega))
  · rw [hW]; exact h.wNw.shift (by omega) (by omega)
  · have g := h.wG
    unfold Apart at g ⊢
    rw [hW, toNat_add_ofNat _ _ (by omega)]
    omega

omit [AllocModel] in
theorem rdx_eq (m : MachineData) : reg m .rdx = BitVec.ofNat 64 (nOf m) := by
  unfold nOf; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Host]

/-- **Back from `malloc`**: the block, then the chunk head at chunk 0. -/
theorem back {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hn0 : nOf m ≠ 0)
    {st2 : MachineState} (hpc2 : st2.pc = Host.addrOf (k + 33)) (hsp2 : rspOf st2.data = B m + BitVec.ofNat 64 8)
    (hax0 : reg st2.data .rax ≠ 0) (hF : Fresh m.dmem st2.data.dmem (reg st2.data .rax) (4096 * cOf m))
    (hadd : Adds m.dmem st2.data.dmem (reg st2.data .rax) (4096 * cOf m))
    (hfr : SameOutside m.dmem st2.data.dmem (fun q => InRange (reg st2.data .rax) (4096 * cOf m) q ∨
      InRange base size q ∨ InRange (W 4192 m) (stack + 4192) q))
    (hcf2 : CallFrame m (B m) (ws m) st2.data) (hbx2 : reg st2.data .rbx = BitVec.ofNat 64 (nOf m))
    (hbp2 : reg st2.data .rbp = BitVec.ofNat 64 (cOf m)) (h132 : reg st2.data .r13 = 9223372036854775792)
    (h142 : reg st2.data .r14 = outOf m) (h32 : word st2.data.dmem (B m + BitVec.ofNat 64 32) = sOf m) :
    Eventually (step1 Host.exe) (fun st => ∃ p, Hd k m 0 p st) st2 := by
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  obtain ⟨hFm, hFn, hFg⟩ := hpre.frame
  obtain ⟨hn8, hc63⟩ := hpre.c
  have oW := hpre.oW
  have w0 := hpre.stk.wNw
  unfold NoWrap at w0
  unfold Apart at oW
  have hk2 := hcf2.kept
  have hRm : Mapped st2.data.dmem (B m) 4200 := hFm.of_kept hk2
  let E := Env.ofMachine st2.data [(B m, 4200), (outOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨hRm, hFn⟩, ⟨hpre.oMap.of_kept hk2, hpre.oNw⟩] [oW, hW, hB, hs0]
  have hm : Match E S33 st2.data := by
    have h0 : Match E (init [4200, 24] [(.rsp, .ptr 0 8)]) st2.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp2.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg st2.data .r14 = E.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := outOf m) (n := 24) rfl, h142, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  ok_split w33_ok with hsp3 hax3 h123 h143 h153 hkp3 h16 h24 hww3 hr3
  refine walk_then hp w33 hwf (by walk_ret) hpc2 hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, hc, hpc3⟩ => .done _ ⟨reg st2.data .rax, ?_⟩, trivial⟩
  · exact absurd ((zero_test .rax true hc.1).mp rfl) hax0
  · have h := (zero_test .rbx true hc.1).mp rfl
    rw [show E.regs .rbx = reg st2.data .rbx from rfl, hbx2] at h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat] at this
    have hl : nOf m < 2 ^ 64 := (reg m .rdx).isLt
    exact (hn0 (by simp at this; omega)).elim
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (B m + BitVec.ofNat 64 16) 16) :=
    hm3.sameOutside_range hwf hww3 (r := 0) (b := B m) (sz := 4200) (lo := 16) (hi := 32) rfl
      (hFn.mono (by decide)) (by decide)
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf
  have hZ : ∀ q, InRange (B m + BitVec.ofNat 64 16) 16 q → InRange (W 4232 m) (stack + 4232) q := fun q hq =>
    inW_of hpre (by rw [hpre.at (by decide)]; omega_only [hW, hB, hs0])
      (by rw [hpre.at (by decide)]; omega_only [hB, hs0]) hq
  have hc0 : 0 < 4096 * cOf m := by omega
  have hFn2 := hF.1
  unfold NoWrap at hFn2
  have hl3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_keep hf3 fun i hi hx => by
    have g := hpre.stk.wG
    have b0 := base_nw (self := ‹AllocModel›)
    unfold Apart at g
    unfold NoWrap at b0
    have := hZ _ hx
    rw [inRange_iff (hpre.stk.wNw.mono (by omega_only [])), toNat_add_ofNat _ _ (by omega_only [b0, hi])] at this
    omega_only [this, g, hi, b0]
  have hW3 : ∀ o, o + 8 ≤ 4200 → word st3.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym w33.S2.mem 0 o 8).eval E := fun o ho => hm3.word hwf (r := 0) (sz := 4200) (by rw [hr3]; rfl) rfl ho
  have hr : ∀ q ∈ [Reg64.rbp, .r13], reg st3.data q = reg st2.data q := fun q hq => hm3.regs q _ (keeps_reg hkp3 hq)
  refine ⟨hpc3, ⟨by omega, ?_, ?_, ?_, ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩,
    ⟨(hm3.regs .r12 _ h123).trans (eval_ptr rfl 40), (hr .r13 (by simp)).trans h132, hm3.regs .r14 _ h143,
      hm3.regs .r15 _ h153, (hr .rbp (by simp)).trans hbp2⟩, (hm3.regs .rsp _ hsp3).trans (eval_ptr rfl 8)⟩
  · refine hcf2.walk hm3 hwf hww3 (r := 0) (sz := 4200) rfl rfl fun q hq hne b sz' hb => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact absurd rfl hne
  · rw [hW3 16 (by decide), h16]; exact hbp2
  · rw [hW3 24 (by decide), h24]; exact h142
  · rw [← h32]
    have hF' := hFn
    unfold NoWrap at hF'
    refine hf3.word fun j hj hx => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [hpre.at (by decide)]; omega_only [hF']),
      hpre.at (o := 32 + j) (by omega), hpre.at (o := 16) (by decide)] at hx
    omega_only [hx, hj]
  · exact ⟨by omega, hax0, by rw [hl3]; exact hadd.1, hF.2.2.1.of_kept hk3, hF.1, hF.2.2.2, hF.2.1,
      fun q hq => (hl3 q).trans (hadd.2 q hq)⟩
  · refine (hfr.trans hf3).mono fun q hq => ?_
    rcases hq with (hq | hq | hq) | hq
    · exact .inl (born_get hF.2.1 hq)
    · exact .inr (.inl hq)
    · refine .inr (.inr ?_)
      rw [inRange_iff (hpre.stk.wNw.mono (by omega_only []))]
      have hW2 : (W 4192 m).toNat = (rspOf m).toNat - (stack + 4192) := toNat_below (by omega_only [hs0])
      rw [inRange_iff (by rw [hW2]; omega_only [hr8, hs0])] at hq
      omega_only [hq, hW2, hW, hs0]
    · exact .inr (.inr (hZ q hq))

/-- **The entry**: the size checks, then `out` the empty vector (`n = 0`) or `malloc(512 n)` and the chunk head. -/
theorem entry {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => Ret m st ∨ ∃ p, Hd k m 0 p st) ⟨m, Host.addrOf (k + 0)⟩ := by
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  obtain ⟨hFm, hFn, hFg⟩ := hpre.frame
  obtain ⟨hn8, hc63⟩ := hpre.c
  have oW := hpre.oW
  unfold Apart at oW
  let E := Env.ofMachine m [(B m, 4200), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 33)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hFm, hFn⟩, ⟨hpre.oMap, hpre.oNw⟩] [oW, hW, hB, hs0]
  have hm : Match E S0 m := by
    have h0 : Match E (init [4200, 24] [(.rsp, .ptr 0 4192)]) m :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 4192).trans (r_add 4192 m)).symm, trivial⟩ trivial trivial
        trivial
    refine h0.withAlias ?_
    show reg m .rdi = E.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := outOf m) (n := 24) rfl, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  have hx : E.regs .rdx = BitVec.ofNat 64 (nOf m) := rdx_eq m
  have hnl : nOf m < 2 ^ 64 := (reg m .rdx).isLt
  ok_split w0_ok with hsp2 hpops2 hO0 hO8 hO16 hww2 hr2 hsp3 hdi3 hbx3 hbp3 h133 h143 hkp3 hw4144 hw4152 hw4160
    hw4168 hw4176 hw4184 hw4192 hw32 hww3 hr3
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · exact absurd (lo7_false hx hpre.n8 hc.1) (by decide)
  · have hz : nOf m = 0 := (z9_iff hx hpre.nLt hc.2.1).mp rfl
    exact absurd (by rw [hx, hz]; rfl) ((notZ_iff .rdx hc.1).mp rfl)
  · -- `n = 0`: the empty vector.
    have hz : nOf m = 0 := (z9_iff hx hpre.nLt hc.2.1).mp rfl
    have hc0 : cOf m = 0 := by unfold cOf; rw [hz]
    have hWo : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym w0.S2.mem 1 o 8).eval E := fun o ho => hm1.word hwf (r := 1) (sz := 24) (by rw [hr2]; rfl) rfl ho
    have hf : SameOutside m.dmem st1.data.dmem (fun q => InRange (outOf m) 24 q ∨ Fr m q) :=
      (hm1.sameOutside_within hwf hww2).mono fun q ⟨pr, hpr, b, sz, hb, hlo, hhi⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb) <;>
          dsimp only at hlo hhi
        · refine .inr (.inr (.inr ?_))
          rw [inRange_iff (hpre.stk.wNw.mono (by omega_only []))]
          omega_only [hlo, hhi, hW, hB, hs0]
        · refine .inr (.inr (.inr ?_))
          rw [inRange_iff (hpre.stk.wNw.mono (by omega_only []))]
          omega_only [hlo, hhi, hW, hB, hs0]
        · exact .inl ((inRange_iff hpre.oNw).mpr ⟨by omega, hhi⟩)
    refine .done _ (.inl ⟨exit_ret (r := 0) rfl hFm (o := 4192) (by decide) (by rw [show B m + BitVec.ofNat 64 4192 =
      rspOf m from r_add 4192 m]) hpc1, exit_rsp hm1 rfl hsp2 (b4200 hpre), ?_, ?_, fun _ => ?_,
      fun h => absurd h (by omega), fun t ht => absurd ht (by omega), hf,
      ⟨exit_saved hm1 (r := 0) rfl hFm hpops2 (fun _ h => by simp at h) (fun _ _ _ => rfl), hm1.kept hwf,
        hm1.df⟩⟩)
    · have h := hWo 0 (by decide)
      rw [BitVec.add_zero, hO0] at h
      rw [h, hc0]; rfl
    · rw [hWo 16 (by decide), hO16, hc0]; rfl
    · exact (hWo 8 (by decide)).trans (by rw [hO8]; rfl)
  · -- `malloc(512 n)`.
    have hn0 : nOf m ≠ 0 := by
      have h := z9_iff hx hpre.nLt hc.1
      simp only [Bool.false_eq_true, false_iff] at h
      exact h
    have hs4 : Stk 4192 m := Stk.mono hpre.stk (by decide)
    have hsp1' : rspOf st1.data = R 4192 m := (hm1.regs .rsp _ hsp3).trans (ptr0 rfl)
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 4192 m) 4192) := by
      have h := hm1.sameOutside_range hwf hww3 (r := 0) (b := B m) (sz := 4200) (lo := 0) (hi := 4192) rfl
        (hFn.mono (by decide)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hW1 : ∀ o, o + 8 ≤ 4200 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym w0.S3.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 4200) (by rw [hr3]; rfl) rfl ho
    have hcf1 : CallFrame m (B m) (ws m) st1.data := by
      refine ⟨fun p hp => ?_, hm1.df, hk1⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hW1 4144 (by decide)).trans (by rw [hw4144]; rfl)
      · exact (hW1 4152 (by decide)).trans (by rw [hw4152]; rfl)
      · exact (hW1 4160 (by decide)).trans (by rw [hw4160]; rfl)
      · exact (hW1 4168 (by decide)).trans (by rw [hw4168]; rfl)
      · exact (hW1 4176 (by decide)).trans (by rw [hw4176]; rfl)
      · exact (hW1 4184 (by decide)).trans (by rw [hw4184]; rfl)
      · refine (hW1 4192 (by decide)).trans ?_
        rw [hw4192]
        show E.load 0 4192 8 = word m.dmem (rspOf m)
        rw [load_eq (r := 0) rfl hFm (by decide)]
        unfold B
        rw [r_add]
    have hpre1 : MallocPre st1.data := mallocPre hs4 hsp1' hk1 hm1.df
    refine call_leaf (env := E) (k := k) (i := 33) hpc1 hmal hpre1 fun st2 hpc2 hsp2 hq => ?_
    obtain ⟨hax0, hF, -, hadd, hfr, hfr1, hsv⟩ := afterMalloc hs4 hsp1' hk1 hf1 hq
    have hdi : (reg st1.data .rdi).toNat = 4096 * cOf m := by
      rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi3]
      show (BinOp.apply .shl .W64 (reg m .rdx) (BitVec.ofNat 64 9)).toNat = _
      rw [rdx_eq, shlN (by decide) (by omega), BitVec.toNat_ofNat]
      omega
    rw [hdi] at hF hadd hfr hfr1
    have hW2 : (W 4192 m).toNat = (rspOf m).toNat - (stack + 4192) := toNat_below (by omega_only [hs0])
    have hnX : ∀ o, 8 ≤ o → o < 4200 → ¬(InRange (reg st2.data .rax) (4096 * cOf m) (B m + BitVec.ofNat 64 o) ∨
        InRange base size (B m + BitVec.ofNat 64 o) ∨ InRange (W 4192 m) stack (B m + BitVec.ofNat 64 o)) :=
      fun o h1 h2 hx => by
        rcases hx with hx | hx | hx
        · exact born_not hF.2.1 (hFm o h2) hx
        · exact not_inRange_of_apart hFg hFn base_nw h2 hx
        · rw [inRange_iff (by rw [hW2]; omega_only [hr8, hs0]), hW2, hpre.at h2] at hx
          omega_only [hx, hB, hs0, h1]
    have hcf2 : CallFrame m (B m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp j hj hx => by
      have ho : 4144 ≤ p.1 ∧ p.1 ≤ 4192 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      exact hnX _ (by omega) (by omega) hx
    have hreg : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
    refine (back hp hpre hn0 hpc2 (hsp2.trans (by rw [hsp1']; rfl)) hax0 hF hadd hfr hcf2
      ((hreg .rbx rfl).trans ((hm1.regs .rbx _ hbx3).trans (rdx_eq m))) ?_
      ((hreg .r13 rfl).trans (hm1.regs .r13 _ h133)) ((hreg .r14 rfl).trans (hm1.regs .r14 _ h143)) ?_).mono
      fun _ h => .inr h
    · rw [hreg .rbp rfl, show reg st1.data .rbp = _ from hm1.regs .rbp _ hbp3]
      show BinOp.apply .shr .W64 (reg m .rdx) (BitVec.ofNat 64 3) = _
      rw [rdx_eq, shrN (by decide) hnl]
      rfl
    · rw [hfr1.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hnX _ (by omega) (by omega),
        hW1 32 (by decide), hw32]
      rfl
  · exact absurd (szC_true hx hpre.nLt hc.1) (by decide)

end

end

end

end X86.Pilot.New3
