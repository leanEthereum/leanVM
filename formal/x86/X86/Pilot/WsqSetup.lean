module

public import X86.Pilot.WsqEntry

/-!
# `sample_queries`' setup: `Vec::with_capacity(count)`, the empty return, the first head
-/

namespace X86.Pilot.WsqSetup

open X86.Sym X86.Model.Sponge X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_sample_queries_4a2092a6
open X86.Pilot.WsqWalks X86.Pilot.WsqModel X86.Pilot.WsqEntry
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr)

@[expose] public section

def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

/-- `with_capacity`'s size test: `count >> 61` or `8 count > isize::MAX - 7`, as a byte. -/
def ovfS : Sym := .bin .or .W8 (.bin .merge .W8 (.lit 9223372036854775800) (.ite (.and (.not (.cmp .ult .W64
  (.bin .mul .W64 (.reg .rcx) (.lit 8)) (.lit 9223372036854775800))) (.not (.cmp .eq .W64 (.bin .mul .W64 (.reg .rcx)
  (.lit 8)) (.lit 9223372036854775800)))) (.lit 1) (.lit 0))) (.bin .merge .W8 (.bin .shr .W64 (.reg .rcx) (.lit 61))
  (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 (.reg .rcx) (.lit 61)) (.lit 0))) (.lit 1) (.lit 0)))

theorem mul8 (x : BitVec 64) (h : 8 * x.toNat < 2 ^ 64) :
    (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)).toNat = 8 * x.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem ovf_ok [Labels] (env : Env) (h : 8 * (env.regs .rcx).toNat ≤ 9223372036854775800) :
    (SBool.cmp .eq .W8 ovfS (.lit 0)).eval env = true := by
  have hm := mul8 (env.regs .rcx) (by omega)
  have h61 : BinOp.apply .shr .W64 (env.regs .rcx) (BitVec.ofNat 64 61) = BitVec.ofNat 64 0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, Gf2.shiftCount_lit]
    rw [show (env.regs .rcx).ushiftRight (61 % 64) = env.regs .rcx >>> 61 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  have hc : (!decide ((BinOp.apply .mul .W64 (env.regs .rcx) (BitVec.ofNat 64 8)).toNat <
      (BitVec.ofNat 64 9223372036854775800).toNat) && !decide ((BinOp.apply .mul .W64 (env.regs .rcx)
      (BitVec.ofNat 64 8)).toNat = (BitVec.ofNat 64 9223372036854775800).toNat)) = false := by
    rw [hm, BitVec.toNat_ofNat]
    by_cases h' : 8 * (env.regs .rcx).toNat < 9223372036854775800 <;> simp [h']
    omega
  simp only [ovfS, SBool.eval, Sym.eval, h61, ultN, eqN, hc]
  decide

/-- **A walk's frame over two regions**, each write range bounded by `c₁` or `c₂` (decided). -/
theorem fr2 [Labels] {d st : MachineData} {S : SState} {b1 b2 : BitVec 64} {n1 n2 c1 c2 : Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64} (hm : Match (Env.ofMachine d [(b1, n1), (b2, n2)] vars ret) S st)
    (hwf : (Env.ofMachine d [(b1, n1), (b2, n2)] vars ret).WF) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (h1 : c1 ≤ n1) (h2 : c2 ≤ n2)
    (hl : lim.all (fun q => (q.1 == 0 && decide (q.2.2 ≤ c1)) || (q.1 == 1 && decide (q.2.2 ≤ c2))) = true) :
    SameOutside d.dmem st.dmem (fun a => InRange b1 c1 a ∨ InRange b2 c2 a) := by
  have n1w := hwf.noWrap 0 b1 n1 rfl
  have n2w := hwf.noWrap 1 b2 n2 rfl
  unfold NoWrap at n1w n2w
  refine (hm.sameOutside_within hwf hw).mono fun a ⟨q, hq, b, sz, hb, ha1, ha2⟩ => ?_
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rcases this with ⟨h0, hq2⟩ | ⟨h0, hq2⟩
  · rw [h0] at hb
    cases hb
    exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  · rw [h0] at hb
    cases hb
    exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)

theorem trunc_mod8 (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat % 2 ^ 8 = x.toNat % 2 ^ 8 := by
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

section
variable [AllocModel] [XHostV]

/-- At `__rust_alloc(8 count, 8)`. -/
structure AtAlloc (k : Nat) (m : MachineData) (d : Nat) (st : MachineState) : Prop where
  hd : blOf m = 2 ^ d
  d1 : 1 ≤ d
  d64 : d < 64
  pc : st.pc = Labels.label raL
  ret : retOf st.data = Host.addrOf (k + 42)
  c0 : cntOf m ≠ 0
  rdi : reg st.data .rdi = BitVec.ofNat 64 (8 * cntOf m)
  rsi : reg st.data .rsi = BitVec.ofNat 64 8
  rsp : rspOf st.data = B m
  rbx : (reg st.data .rbx).toNat % 2 ^ 8 = 128 / d
  r14 : reg st.data .r14 = reg m .rcx
  r15 : reg st.data .r15 = reg m .rdx
  cs : ∀ q ∈ [Reg64.rbp, .r12, .r13], reg st.data q = reg m q
  cf : CallFrame m (B m) (ws19 m ++ [(48, BitVec.ofNat 64 d)]) st.data
  frame : SameOutside m.dmem st.data.dmem (InRange (B m) 144)

/-- **After `divb`**: `count = 0` returns the empty vector; else the allocation's call. -/
theorem stepB {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {d : Nat} {st : MachineState}
    (hA : At19 k m d st) : Eventually (stepX) (fun st' => Ret m st' ∨ AtAlloc k m d st') st := by
  obtain ⟨hB, hW, hsp, hsp8, hBm⟩ := geo hpre
  pre_facts hpre
  have oW := hpre.oW
  rw [Apart] at oW
  have hc8 := hpre.c8
  have hBk : Mapped st.data.dmem (B m) 152 := hBm.of_kept hA.cf.kept
  have hok : Mapped st.data.dmem (outOf m) 24 := hpre.oMap.of_kept hA.cf.kept
  let E := Env.ofMachine st.data [(B m, 152), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 42)).toBitVec
  have hwf : E.WF := by env_auto
  have h56 : (Sym.load 0 56 8).eval E = outOf m := by
    show E.load 0 56 8 = _
    rw [load_eq (r := 0) rfl hBk (by decide)]
    exact hA.cf.word_at (by simp [ws19, outOf])
  have hm : Match E S19 st.data := by match_auto using [S19] [hA.rsp, h56]
  have hw : ∀ {S : SState} {st' : MachineState}, Match E S st'.data → S.regions = [152, 24] → ∀ r o sz b,
      E.regions[r]? = some (b, sz) → [152, 24][r]? = some sz → o + 8 ≤ sz →
      word st'.data.dmem (b + BitVec.ofNat 64 o) = (loadSym S.mem r o 8).eval E :=
    fun hm' hr r o sz b hb hs ho => hm'.word hwf (by rw [hr]; exact hs) hb ho
  have hrcx : E.regs .rcx = reg m .rcx := hA.rcx
  ok_split w19_ok0 with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
  ok_split w19_ok2 with c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  ok_split w19_ok3 with e0 e1 e2 e3 e4 e5 e6
  have hr14 : E.regs .r14 = reg m .rcx := hA.r14
  have hret : word st.data.dmem (B m + BitVec.ofNat 64 144) = word m.dmem (rspOf m) :=
    hA.cf.word_at (by simp [ws19, ws0])
  have hld : ∀ o, o + 8 ≤ 152 → (Sym.load 0 o 8).eval E = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hBk ho
  unfold WsqWalks.keeps at a0 c0 e0
  walk_leaves hp w19 hwf hA.pc hm []
  · -- `count = 0`: the empty vector
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)).eval E = true := hc.1
    simp only [SBool.eval, Sym.eval, andZ, eqN, decide_eq_true_eq, hr14, BitVec.toNat_ofNat] at h1
    have hc0 : cntOf m = 0 := by unfold cntOf; omega
    have hx0 : reg m .rcx = BitVec.ofNat 64 0 := BitVec.eq_of_toNat_eq (by rw [h1]; rfl)
    have hf := (hA.frame.trans (fr2 hm' hwf a19 (c1 := 144) (c2 := 24) (by decide) (by decide) (by decide)))
    have hsg : spongeOf st'.data.dmem (selfOf m) = spongeOf m.dmem (selfOf m) := by
      have sW := hpre.sW
      have sO := hpre.sO
      rw [Apart] at sW sO
      refine spongeOf_congr hpre.n4 fun i hi => hf _ ?_
      rintro (h | h | h) <;> revert h <;> range_omega
    have hlv : ∀ q, live st'.data.dmem q = live m.dmem q := live_eq hf fun i hi => by
      have g := hpre.stk.wG
      have oG := hpre.oG
      have b0 := base_nw (self := ‹AllocModel›)
      unfold Apart at g oG
      unfold NoWrap at b0
      rintro (h | h | h) <;> revert h <;> range_omega
    have w0 := hw hm' a20 1 0 24 (outOf m) rfl rfl (by decide)
    have w8 := hw hm' a20 1 8 24 (outOf m) rfl rfl (by decide)
    have w16 := hw hm' a20 1 16 24 (outOf m) rfl rfl (by decide)
    rw [a13, add_ofNat_zero] at w0
    rw [a12] at w8
    rw [a14] at w16
    refine .done _ (.inl ⟨exit_ret (r := 0) rfl hBk (by decide) hret hpc',
      exit_rsp hm' rfl a6 (by rw [← b_add m, BitVec.add_assoc]; rfl), fun h => absurd hA.hd (h d), fun d' hd' => ?_,
      ?_, fun q hq => ?_, hA.cf.kept.trans (hm'.kept hwf), hm'.df.trans hA.cf.df⟩)
    · obtain rfl : d' = d := by rw [← Nat.log2_two_pow (n := d'), ← hd', hA.hd, Nat.log2_two_pow]
      refine ⟨by rw [w0, hx0]; rfl, by rw [w16, hx0]; rfl, by unfold res queries; rw [hc0]; rfl,
        fun _ => ⟨w8, hlv⟩, fun h => absurd hc0 h, ?_⟩
      rw [hsg]
      unfold res queries
      rw [hc0]
      rfl
    · refine hf.mono fun p hp => ?_
      rcases hp with h | h | h
      · exact .inr (.inr (.inr (.inr (b_win hpre h))))
      · exact .inr (.inr (.inr (.inr (b_win hpre (h.mono (by decide))))))
      · exact .inl h
    · have h := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [reg_of hm' a2, hld 96 (by decide)]; exact hA.cf.word_at (by simp [ws19, ws0])
      · rw [reg_of hm' a5, hld 136 (by decide)]; exact hA.cf.word_at (by simp [ws19, ws0])
      · rw [reg_of hm' a8, hld 104 (by decide)]; exact hA.cf.word_at (by simp [ws19, ws0])
      · rw [reg_of hm' a9, hld 112 (by decide)]; exact hA.cf.word_at (by simp [ws19, ws0])
      · rw [reg_of hm' a10, hld 120 (by decide)]; exact hA.cf.word_at (by simp [ws19, ws0])
      · rw [reg_of hm' a11, hld 128 (by decide)]; exact hA.cf.word_at (by simp [ws19, ws0])
  · -- `8 count = 0` with `count ≠ 0`, refuted
    exfalso
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)).eval E = false := hc.1
    have h2 : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .mul .W64 (.reg .rcx) (.lit 8)) (.bin .mul .W64 (.reg .rcx)
      (.lit 8))) (.lit 0)).eval E = true := hc.2.1
    simp only [SBool.eval, Sym.eval, andZ, eqN, decide_eq_true_eq, decide_eq_false_iff_not, hr14, hrcx,
      BitVec.toNat_ofNat] at h1 h2
    rw [mul8 _ (by unfold cntOf at hc8; omega)] at h2
    unfold cntOf at hc8
    omega
  · -- the allocation
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .mul .W64 (.reg .rcx) (.lit 8)) (.bin .mul .W64 (.reg .rcx)
      (.lit 8))) (.lit 0)).eval E = false := hc.1
    simp only [SBool.eval, Sym.eval, andZ, eqN, decide_eq_false_iff_not, hrcx, BitVec.toNat_ofNat] at h1
    have h8 := mul8 (reg m .rcx) (by unfold cntOf at hc8; omega)
    rw [h8] at h1
    have hcf := CallFrame.walk1 hA.cf hm' hwf c9 (r := 0) rfl rfl rfl
    refine .done _ (.inr ⟨hA.hd, hA.d1, hA.d64, hpc'.1, hpc'.2, fun h => h1 (by unfold cntOf at h; omega), ?_,
      (reg_of hm' c3).trans rfl, by unfold rspOf; rw [reg_of hm' c5]; exact ptr0 rfl, ?_,
      by show st'.data.regs.get64 .r14 = _; reg_auto [hA.r14], (reg_of hm' c6).trans hA.rdx, ?_,
      ⟨fun p hp => ?_, hcf.df, hcf.kept⟩,
      (hA.frame.trans (fr2 hm' hwf c9 (c1 := 144) (c2 := 0) (by decide) (by decide) (by decide))).mono
        fun p hp => ?_⟩)
    · refine (reg_of hm' c4).trans ?_
      apply BitVec.eq_of_toNat_eq
      show (BinOp.apply .mul .W64 (E.regs .rcx) (BitVec.ofNat 64 8)).toNat = _
      rw [hrcx, h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold cntOf at hc8 ⊢; omega)]
      rfl
    · show (st'.data.regs.get64 .rbx).toNat % 2 ^ 8 = _
      rw [reg_of hm' c2]
      exact (trunc_mod8 _).trans hA.al
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> (rw [← hA.cs _ (by simp)]; show st'.data.regs.get64 _ = _; reg_auto [])
    · rcases List.mem_append.mp hp with hp | hp
      · exact hcf.words _ hp
      · simp only [List.mem_singleton] at hp
        subst hp
        rw [hw hm' c10 0 48 152 (B m) rfl rfl (by decide), c8]
        exact hA.rsi
    · rcases hp with h | h | h
      · exact h
      · exact h
      · exact absurd h (Nat.not_lt_zero _)
  · -- the size test's trap, refuted
    have h : (SBool.cmp .eq .W8 ovfS (.lit 0)).eval E = false := hc.1
    rw [ovf_ok E (by rw [hrcx]; exact hc8)] at h
    cases h

end

end

end X86.Pilot.WsqSetup
