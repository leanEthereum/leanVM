module

public import X86.Pilot.LayoutBuildCntStep

/-!
# `cpu::layout::build`: the tasks' vector (`CountOk`)

`wC7` from 366: the table's count against its height (`Checks.rows`), the width against `skip`'s start (never
failing), the width at 80, the count at 104, the filled columns' count at 432, `__rust_alloc(24 nT, 8)` (`TS.alloc`);
`LayoutBuildGenWalks.w393` from its return to 402 (the null trap refuted): the slice past `skip` at 224, the vector at
216. `countOk`: `cntAll` and `cntAlloc`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.LayoutBuildCWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

/-- The table's numbers in the walk. -/
theorem cnt_fin : ∀ t : Fin 6,
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 (twid t.val)) (BitVec.ofNat 64 (skipS t.val)) = false ∧
    (if (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 (skipE t.val)) (BitVec.ofNat 64 (skipS t.val))) = true then
      BinOp.apply .sub .W64 (BitVec.ofNat 64 (skipE t.val)) (BitVec.ofNat 64 (skipS t.val)) else BitVec.ofNat 64 0) =
      BitVec.ofNat 64 (skl t.val) ∧
    BinOp.apply .sub .W64 (BitVec.ofNat 64 (twid t.val)) (BitVec.ofNat 64 (skipS t.val)) =
      BitVec.ofNat 64 (twid t.val - skipS t.val) ∧
    BinOp.apply .sub .W64 (BitVec.ofNat 64 (twid t.val)) (BitVec.ofNat 64 (skl t.val)) = BitVec.ofNat 64 (tw t.val) ∧
    BinOp.apply .shl .W32 (BitVec.ofNat 64 (skipS t.val)) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * skipS t.val) := by
  decide +kernel

theorem shr12 (x : Nat) (hx : x + 4095 < 2 ^ 64) :
    BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 4095)) (BitVec.ofNat 64 12) =
      BitVec.ofNat 64 ((x + 4095) / 4096) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 12) = 12 := rfl
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  rw [show (BitVec.ofNat 64 x + BitVec.ofNat 64 4095).ushiftRight 12 =
    (BitVec.ofNat 64 x + BitVec.ofNat 64 4095) >>> 12 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 4095 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega)]

theorem mul24 (x : Nat) (hx : 24 * x < 2 ^ 64) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (24 * x) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show x * 8 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 2 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show x * 8 * 2 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show x * 8 + x * 8 * 2 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 24 * x < 2 ^ 64 by omega)]
  omega

theorem ultN {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- The count `RBX` selects. -/
theorem selR_eval [Labels] {E : Env} {t : Nat} (ht : t < 6) (hb : E.regs .rbx = BitVec.ofNat 64 t) :
    selR.eval E = E.load 0 (272 + 8 * t) 8 := by
  have e : ∀ j, j < 6 → CmpOp.apply .eq .W64 (E.regs .rbx) (BitVec.ofNat 64 j) = decide (t = j) := fun j hj => by
    rw [hb, eqW t j ht hj]
  unfold selR
  simp only [Sym.eval, SBool.eval, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide),
    e 4 (by decide)]
  obtain rfl | rfl | rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  all_goals rfl

theorem ht_le {m : MachineData} {t : Nat} : ht m t ≤ 2 ^ 63 := by
  unfold ht height
  exact Nat.pow_le_pow_right (by decide) (by omega)

section
variable [AllocModel] [XHost]

/-- The words at 366 on. -/
def L366 (m : MachineData) (B : Bufs) (t : Nat) : List (Nat × BitVec 64) :=
  LA B t ++ [(80, BitVec.ofNat 64 (twid t - skipS t)), (104, BitVec.ofNat 64 (nRows m t)),
    (432, BitVec.ofNat 64 (tw t))]

/-- **The tasks' vector allocated** (366 to 402). -/
theorem cntAlloc {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {st : MachineState} (h : Pre D TP m)
    (hA : AtR D V k m B t Pd pcap 366 6 5 st) :
    Eventually stepX (fun st' => ∃ T vp, AtT D V k m B t Pd pcap T vp 0 st') st := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  have t6 := hT.t6
  obtain ⟨fUlt, fSkl, fSub1, fSub2, fShl⟩ := cnt_fin ⟨t, t6⟩
  dsimp only at fUlt fSkl fSub1 fSub2 fShl
  obtain ⟨tsum, etb, etw, wpos, -, -⟩ := tab_facts t t6
  have hrows := h.ck.rows t t6
  have hht := ht_le (m := m) (t := t)
  have hwf : (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 393)).toBitVec).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 t := hA.rbx
  have hm : Match (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 393)).toBitVec) S366
      st.data := by
    match_with using [S366] [hrsp, hrbx] [t6]
    all_goals (show (st.data.regs.get64 .rbx).toNat < 6
               rw [hrbx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by first | omega | (simp only [Width.bits]; omega))]
               exact t6)
  -- The frame's loads.
  have fwA := hT.fw
  have ld : ∀ o v, (o, v) ∈ fws m B ++ LT m t Pd pcap ++ LA B t →
      (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 393)).toBitVec).load 0 (o + 8) 8 = v :=
    fun o v hv => by
      have ho : o ≤ 744 := by
        rcases List.mem_append.mp hv with hv | hv
        · exact (fwsLT_off _ hv).2
        · simp only [LA, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with hv | hv <;> rw [Prod.mk.injEq] at hv <;> omega
      rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by omega), ← f_b0]
      exact fwA (o, v) hv
  have l96 := ld 96 (BitVec.ofNat 64 (ht m t)) (by simp [LT])
  have l72 := ld 72 (BitVec.ofNat 64 (twid t)) (by simp [LA])
  have l48 := ld 48 (B.Wp + BitVec.ofNat 64 (16 * tbase t)) (by simp [LA])
  have hsel : selR.eval (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 393)).toBitVec) =
      BitVec.ofNat 64 (nRows m t) := by
    rw [selR_eval (E := Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0)
      (Host.addrOf (k + 393)).toBitVec) t6 hrbx, load_eq (r := 0) rfl (b0m.of_kept hk0) (by omega),
      show 272 + 8 * t = 264 + 8 * t + 8 by omega, ← f_b0]
    exact hA.nr t (by omega)
  have hnr : nRows m t < 2 ^ 64 := by omega
  ok_split wC7_ok with a_k a_bx a_di a_si a_sp a_14 a_ra a_112 a_88 a_440 a_ww a_rg
  walk_open hp wC7 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have c : (SBool.cmp .ult .W64 (.load 0 104 8) selR).eval
        (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 393)).toBitVec) = true := hc1.1
    change CmpOp.apply .ult .W64 _ (selR.eval _) = true at c
    rw [show (Sym.load 0 104 8).eval (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0)
      (Host.addrOf (k + 393)).toBitVec) = _ from l96, hsel, ultN (by omega) hnr] at c
    have := of_decide_eq_true c
    omega
  · exfalso
    have c : (SBool.cmp .ult .W64 (.load 0 80 8) (.reg .rbp)).eval
        (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 393)).toBitVec) = true := hc1.1
    change CmpOp.apply .ult .W64 _ (st.data.regs.get64 .rbp) = true at c
    rw [show (Sym.load 0 80 8).eval (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0)
      (Host.addrOf (k + 393)).toBitVec) = _ from l72, show st.data.regs.get64 .rbp = _ from hA.rbp, fUlt] at c
    exact absurd c (by decide)
  -- `__rust_alloc(24 nT, 8)`.
  have hrg : wC7.S2.regions[0]? = some 760 := by rw [a_rg]; rfl
  have hk01 := hm1.kept hwf
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans hk01
  have hsp1 : rspOf st1.data = R 752 m := (hm1.regs .rsp _ a_sp).trans (ptr0 rfl)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf a_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ LA B t)) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hT.bd.cf.words p) (hT.fw p), hT.bd.cf.df, hk0⟩
  have cf1 := cfW cfx hm1 hwf a_ww rfl (by simp [wordsAvoid, sh, ws, fws, LT, LA]) (by decide)
  have ord1 : OrdAt t st1.data.dmem (F m) :=
    ordWithin rfl b0n (by decide) (hm1.sameOutside_within hwf a_ww) hT.ordAt
  have fw1 : ∀ o v, o + 16 ≤ 760 → loadSym wC7.S2.mem 0 (o + 8) 8 = v →
      word st1.data.dmem (F m + BitVec.ofNat 64 o) =
        v.eval (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 393)).toBitVec) :=
    fun o v ho e => by rw [fword hm1 hwf rfl hrg ho, e]
  have hr14S : r14S.eval (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 393)).toBitVec) =
      BitVec.ofNat 64 (skl t) := by
    show (if (!CmpOp.apply .ult .W64 (st.data.regs.get64 .r12) (st.data.regs.get64 .rbp)) = true then
      BinOp.apply .sub .W64 (st.data.regs.get64 .r12) (st.data.regs.get64 .rbp) else BitVec.ofNat 64 0) = _
    rw [show st.data.regs.get64 .r12 = _ from hA.r12, show st.data.regs.get64 .rbp = _ from hA.rbp]
    exact fSkl
  have w104 := fw1 104 _ (by decide) a_112
  have w80 := fw1 80 _ (by decide) a_88
  have w432 := fw1 432 _ (by decide) a_440
  rw [hsel] at w104
  have e80 : (Sym.bin .sub .W64 (.load 0 80 8) (.reg .rbp)).eval
      (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 393)).toBitVec) =
      BitVec.ofNat 64 (twid t - skipS t) := by
    show BinOp.apply .sub .W64 (Sym.eval _ (.load 0 80 8)) (st.data.regs.get64 .rbp) = _
    rw [show (Sym.load 0 80 8).eval (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0)
      (Host.addrOf (k + 393)).toBitVec) = _ from l72, show st.data.regs.get64 .rbp = _ from hA.rbp, fSub1]
  have e432 : (Sym.bin .sub .W64 (.load 0 80 8) r14S).eval
      (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 393)).toBitVec) =
      BitVec.ofNat 64 (tw t) := by
    show BinOp.apply .sub .W64 (Sym.eval _ (.load 0 80 8)) (r14S.eval _) = _
    rw [show (Sym.load 0 80 8).eval (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0)
      (Host.addrOf (k + 393)).toBitVec) = _ from l72, hr14S, fSub2]
  rw [e80] at w80
  rw [e432] at w432
  have fwx : WordsAt st1.data.dmem (F m) (fws m B ++ LT m t Pd pcap ++ L366 m B t) := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact cf1.words p (List.mem_append_right _ (List.mem_append_left _ hp))
    · rcases List.mem_append.mp hp with hp | hp
      · exact cf1.words p (List.mem_append_right _ (List.mem_append_right _ hp))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact w80
        · exact w104
        · exact w432
  have ts1 := TS.frame h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1 fwx
    ord1
  -- The tasks' count.
  have hnT : nT m t = (ht m t + 4095) / 4096 := by
    unfold nT nChunks chunk
    rfl
  have hht1 : 1 ≤ ht m t := Nat.one_le_two_pow
  have hnT1 : 1 ≤ nT m t := by rw [hnT]; omega
  have hnT2 : 24 * nT m t < 2 ^ 64 := by rw [hnT]; omega
  have hbx1 : reg st1.data .rbx = BitVec.ofNat 64 (nT m t) := by
    refine (hm1.regs .rbx _ a_bx).trans ?_
    show BinOp.apply .shr .W64 (BinOp.apply .add .W64 (Sym.eval _ (.load 0 104 8)) (BitVec.ofNat 64 4095))
      (BitVec.ofNat 64 12) = _
    rw [show (Sym.load 0 104 8).eval (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0)
      (Host.addrOf (k + 393)).toBitVec) = _ from l96, shr12 _ (by omega), hnT]
  have hdi : RustAlloc.sizeOf st1.data = 24 * nT m t := by
    unfold RustAlloc.sizeOf
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ a_di]
    show (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (nTS.eval _) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (nTS.eval _) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2))).toNat = _
    rw [show nTS.eval (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 393)).toBitVec) =
      BitVec.ofNat 64 (nT m t) from (hm1.regs .rbx _ a_bx).symm.trans hbx1, mul24 _ hnT2, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hnT2
  have hal : RustAlloc.alignOf st1.data = 2 ^ (RustAlloc.alignOf st1.data).log2 := by
    unfold RustAlloc.alignOf
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ a_si]
    show (BitVec.ofNat 64 8).toNat = 2 ^ (BitVec.ofNat 64 8).toNat.log2
    decide +kernel
  have hpre1 := rustAllocPre (rstk h) hsp1 hk1 (hm1.df.trans hT.bd.cf.df) hal
  have h14 : reg st1.data .r14 = BitVec.ofNat 64 (skl t) := (hm1.regs .r14 _ a_14).trans hr14S
  have kr1 : ∀ q ∈ [Reg64.rbp, .r8, .r9, .r10, .r11, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => keepR' hm1 a_k hq
  refine call_leaf hpc1 hra hpre1 fun st2 hpc2 hsp2 hqq => ?_
  obtain ⟨ts2, hcs2⟩ := TS.alloc h ts1 (fun p hp => by
    simp only [L366, LA, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl) | rfl | rfl | rfl <;> simp) hsp1 hdi (by omega) hqq
  -- `w393` to 402.
  have hk2 : Kept m.dmem st2.data.dmem := ts2.bd.cf.kept
  have hwf2 : (Env.ofMachine st2.data [(B0 m, 760)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk2, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp2 : st2.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1]; rfl)
  have hm2 : Match (Env.ofMachine st2.data [(B0 m, 760)] (fun _ => 0) 0) LayoutBuildGenWalks.S393 st2.data := by
    match_with using [LayoutBuildGenWalks.S393] [hrsp2] []
  ok_split LayoutBuildGenWalks.w393_ok with c_cs c_k c_sp c_m c_rg d_k d_ax d_bp d_sp d_12 d_15 d_224 d_232 d_ww d_rg
  walk_open hp LayoutBuildGenWalks.w393 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  · exfalso
    have c : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      (Env.ofMachine st2.data [(B0 m, 760)] (fun _ => 0) 0) = true := hc3.1
    simp only [SBool.eval, Sym.eval, andz, beq_iff_eq] at c
    exact hqq.2 c
  have hrg3 : LayoutBuildGenWalks.w393.S1.regions[0]? = some 760 := by rw [d_rg]; rfl
  have hk23 := hm3.kept hwf2
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (B0 m) 752) := by
    have h' := hm3.sameOutside_range hwf2 d_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have fw2 := ts2.fw
  have cfx2 : CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ L366 m B t)) st2.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (ts2.bd.cf.words p) (fw2 p), ts2.bd.cf.df, hk2⟩
  have cf3 := cfW cfx2 hm3 hwf2 d_ww rfl (by simp [wordsAvoid, sh, ws, fws, LT, L366, LA]) (by decide)
  have ord3 : OrdAt t st3.data.dmem (F m) :=
    ordWithin rfl b0n (by decide) (hm3.sameOutside_within hwf2 d_ww) ts2.ordAt
  have fw3 : ∀ o v, o + 16 ≤ 760 → loadSym LayoutBuildGenWalks.w393.S1.mem 0 (o + 8) 8 = v →
      word st3.data.dmem (F m + BitVec.ofNat 64 o) = v.eval (Env.ofMachine st2.data [(B0 m, 760)] (fun _ => 0) 0) :=
    fun o v ho e => by rw [fword hm3 hwf2 rfl hrg3 ho, e]
  have w216 := fw3 216 _ (by decide) d_224
  have w224 := fw3 224 _ (by decide) d_232
  have hbp2 : st2.data.regs.get64 .rbp = BitVec.ofNat 64 (skipS t) :=
    (hcs2 .rbp rfl).trans ((kr1 .rbp (by simp)).trans hA.rbp)
  have l56 : (Env.ofMachine st2.data [(B0 m, 760)] (fun _ => 0) 0).load 0 56 8 =
      B.Wp + BitVec.ofNat 64 (16 * tbase t) := by
    rw [load_eq (r := 0) rfl (b0m.of_kept hk2) (by decide), show 56 = 48 + 8 from rfl, ← f_b0]
    exact fw2 (48, B.Wp + BitVec.ofNat 64 (16 * tbase t)) (by simp [L366, LA])
  have e224 : (Sym.bin .add .W64 (.load 0 56 8) (.bin .shl .W32 (.reg .rbp) (.lit 4))).eval
      (Env.ofMachine st2.data [(B0 m, 760)] (fun _ => 0) 0) =
      B.Wp + BitVec.ofNat 64 (16 * (tbase t + skipS t)) := by
    show BinOp.apply .add .W64 ((Env.ofMachine st2.data [(B0 m, 760)] (fun _ => 0) 0).load 0 56 8)
      (BinOp.apply .shl .W32 (st2.data.regs.get64 .rbp) (BitVec.ofNat 64 4)) = _
    rw [l56, hbp2, fShl]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  rw [e224] at w224
  have fwT : WordsAt st3.data.dmem (F m) (fws m B ++ LT m t Pd pcap ++ (LCt m B t (reg st2.data .rax) ++
      [(48, B.Wp + BitVec.ofNat 64 (16 * tbase t)), (72, BitVec.ofNat 64 (twid t)),
        (80, BitVec.ofNat 64 (twid t - skipS t))])) := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact cf3.words p (List.mem_append_right _ (List.mem_append_left _ hp))
    · have hc : ∀ q ∈ L366 m B t, word st3.data.dmem (F m + BitVec.ofNat 64 q.1) = q.2 := fun q hq =>
        cf3.words q (List.mem_append_right _ (List.mem_append_right _ hq))
      simp only [LCt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl
      · exact hc _ (by simp [L366])
      · exact hc _ (by simp [L366])
      · exact w224
      · exact w216
      · exact hc _ (by simp [L366, LA])
      · exact hc _ (by simp [L366, LA])
      · exact hc _ (by simp [L366])
  have ts3 := TS.frame h ts2 ⟨fun p hp => cf3.words p (List.mem_append_left _ hp), cf3.df, cf3.kept⟩ hk23 hf3
    fwT ord3
  have kr3 : ∀ q ∈ [Reg64.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14],
      st3.data.regs.get64 q = st2.data.regs.get64 q := fun q hq => keepR' hm3 d_k hq
  have e0 : ([] : List (BitVec 64 × Nat)) ++ [(reg st2.data .rax, 24 * nT m t)] =
      (reg st2.data .rax, 24 * nT m t) :: vecs (fun _ => 0#64) 0 (tw t) := rfl
  rw [e0] at ts3
  refine .done _ ⟨reg st2.data .rax, fun _ => 0#64, hpc3, hnT1, (hm3.regs .rsp _ d_sp).trans
    ((eval_ptr rfl 8).trans (fB hN)), hm3.regs .rax _ d_ax, hm3.regs .r15 _ d_15, ?_, ?_, ?_, ?_, ts3,
    fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · refine (hm3.regs .r12 _ d_12).trans ?_
    show BinOp.apply .add .W64 (st2.data.regs.get64 .rax) (BitVec.ofNat 64 16) = _
    simp only [BinOp.apply, low_W64, ext_W64]
  · exact (kr3 .rbx (by simp)).trans ((hcs2 .rbx rfl).trans hbx1)
  · exact (kr3 .r14 (by simp)).trans ((hcs2 .r14 rfl).trans h14)
  · exact (kr3 .r13 (by simp)).trans ((hcs2 .r13 rfl).trans ((kr1 .r13 (by simp)).trans hA.r13))

/-- **`CountOk`**. -/
theorem countOk {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) (htt : ∀ m, TP m → TT D m) :
    CountOk D TP V k := fun m _ _ _ _ _ h hA =>
  (cntAll hp h (htt m h.tp) hA).bind fun _ h1 => cntAlloc hp hra h h1

end

end

end X86.Pilot.LayoutBuild
