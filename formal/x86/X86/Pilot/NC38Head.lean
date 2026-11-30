module

public import X86.Pilot.NC38Model
public import X86.Pilot.Block

/-!
# `New_call_38`: an element's head, `high[i >> 10]` loaded, the `DIV` by `low.len()` at 64 or 32 bits
-/

namespace X86.Pilot.NC38

open X86 X86.Sym X86.Cfg X86.Code.F.New_call_38 X86.Pilot.NC38Walks
open X86.Pilot.LayerMulAdd (mulE tV tVal tV_val)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

theorem ofNatTo (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

theorem kept4_kH {r : Reg64} (h : r ∈ kept4) : r ∈ kH := by
  simp only [kept4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp only [kH, List.mem_cons, true_or, or_true]

theorem umodNN {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a % BitVec.ofNat 64 b = BitVec.ofNat 64 (a % b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)]

/-- The 32-bit remainder of operands below `2 ^ 32` is the 64-bit one. -/
theorem mod32L {x y : BitVec 64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    ext .W32 (low .W32 x % low .W32 y) = x % y := by
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_umod, Width.bits]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega))

section
variable [Host]

/-- The head's environment: the stack, the two headers, `high[i >> 10]`. -/
abbrev EH (d m : MachineData) (i : Nat) : Env :=
  Env.ofMachine d [(F m, 24), (aH m, 24), (bH m, 24), (aP m + BitVec.ofNat 64 (16 * (i / 1024)), 16)] (fun _ => 0) 0

/-- Past either `DIV`, the state the walk decided: the turn's registers. -/
theorem toAt7 {k : Nat} {m : MachineData} {i j : Nat} (hj : j = 20 ∨ j = 74) {st st2 : MachineState}
    (fx : Fx m i st.data) {D : SState} {rdxS : Sym} (hwf : (EH st.data m i).WF)
    (hm2 : Match (EH st.data m i) D st2.data)
    (hok : atOk D rdxS = true) (hpc : st2.pc = Host.addrOf (k + j))
    (hr : rdxS.eval (EH st.data m i) = BitVec.ofNat 64 (i % bLen m)) (l28 : (EH st.data m i).load 2 8 8 = bP m)
    (lA0 : (EH st.data m i).load 3 0 8 = aW m (i / 1024) 0) (lA8 : (EH st.data m i).load 3 8 8 = aW m (i / 1024) 1) :
    At7 k m i j st2 := by
  unfold atOk at hok
  ok_split hok with hk hdx h10 h11 hbx hsp hv0 hmem
  have hd : st2.data.dmem = st.data.dmem := Match.dmem_eq hm2 hwf hmem
  have kr : ∀ q ∈ kH, st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq => kreg hm2 hk hq
  refine ⟨hpc, hj, ⟨fx.ge, fx.lt, (kr .rcx (by simp only [kH, List.mem_cons, true_or])).trans fx.rcx,
    (kr .rsi (by simp only [kH, List.mem_cons, true_or, or_true])).trans fx.rsi,
    (kr .r8 (by simp only [kH, List.mem_cons, true_or, or_true])).trans fx.r8,
    (kr .rdi (by simp only [kH, List.mem_cons, true_or, or_true])).trans fx.rdi,
    (kr .r9 (by simp only [kH, List.mem_cons, true_or, or_true])).trans fx.r9,
    (hm2.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
    (hm2.vregs .mm0 _ hv0).trans (tV_val _), fun r hr => (kr r (kept4_kH hr)).trans (fx.cs r hr),
    ⟨fun p hp => hd ▸ fx.cf.words p hp, hm2.df.trans fx.cf.df, hd ▸ fx.cf.kept⟩,
    fun t h1 h2 => hd ▸ fx.done t h1 h2, hd ▸ fx.frame⟩, (hm2.regs .rdx _ hdx).trans hr,
    (hm2.regs .r10 _ h10).trans l28, (hm2.regs .r11 _ h11).trans lA0, (hm2.regs .rbx _ hbx).trans lA8⟩

/-- **An element's head**: the bounds check and `low`'s length, `high[i >> 10]`'s words, the remainder `i % |low|`. -/
theorem headStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : Head k m i st) : Eventually (step1 Host.exe) (fun st' => ∃ j, At7 k m i j st') st := by
  have fx := hH.fx
  have hs := fx.ge
  have hi := fx.lt
  have hia := hpre.aIdx i hs hi
  have hbz := hpre.bnz
  have hkp := fx.cf.kept
  have hk : Mapped st.data.dmem (F m) 24 := hpre.kMap.of_kept hkp
  have hah : Mapped st.data.dmem (aH m) 24 := hpre.ahMap.of_kept hkp
  have hbh : Mapped st.data.dmem (bH m) 24 := hpre.bhMap.of_kept hkp
  have a0 := hpre.aNw
  unfold NoWrap at a0
  have hA : (aP m + BitVec.ofNat 64 (16 * (i / 1024))).toNat = (aP m).toNat + 16 * (i / 1024) :=
    toNat_add_ofNat _ _ (by omega)
  have ham : Mapped st.data.dmem (aP m + BitVec.ofNat 64 (16 * (i / 1024))) 16 :=
    (hpre.aMap.shift (o := 16 * (i / 1024)) (n' := 16) (by omega)).of_kept hkp
  have han : NoWrap (aP m + BitVec.ofNat 64 (16 * (i / 1024))) 16 := hpre.aNw.shift (by omega) (by omega)
  have ahK := hpre.ahK
  have bhK := hpre.bhK
  have ab := hpre.ab
  have aK := hpre.aK
  have aA := hpre.aA
  have aB := hpre.aB
  unfold Apart at ahK bhK ab aK aA aB
  have hwf : (EH st.data m i).WF := by
    env_with [⟨hk, hpre.kNw⟩, ⟨hah, hpre.ahNw⟩, ⟨hbh, hpre.bhNw⟩, ⟨ham, han⟩]
      [ahK, bhK, ab, aK, aA, aB, hA, hia]
  have hn : 16 * (i - sOf m) ≤ 16 * (eOf m - sOf m) := by omega
  have l18 : (EH st.data m i).load 1 8 8 = aP m := by
    rw [load_eq (r := 1) rfl hah (by decide)]
    exact keepA hpre hn fx.frame hpre.ahNw hpre.oA.symm hpre.ahK (o := 8) (by decide)
  have l116 : (EH st.data m i).load 1 16 8 = BitVec.ofNat 64 (aLen m) := by
    rw [load_eq (r := 1) rfl hah (by decide), keepA hpre hn fx.frame hpre.ahNw hpre.oA.symm hpre.ahK (o := 16)
      (by decide)]
    exact ofNatTo _
  have l28 : (EH st.data m i).load 2 8 8 = bP m := by
    rw [load_eq (r := 2) rfl hbh (by decide)]
    exact keepA hpre hn fx.frame hpre.bhNw hpre.oB.symm hpre.bhK (o := 8) (by decide)
  have l216 : (EH st.data m i).load 2 16 8 = BitVec.ofNat 64 (bLen m) := by
    rw [load_eq (r := 2) rfl hbh (by decide), keepA hpre hn fx.frame hpre.bhNw hpre.oB.symm hpre.bhK (o := 16)
      (by decide)]
    exact ofNatTo _
  have lA : ∀ h < 2, (EH st.data m i).load 3 (8 * h) 8 = aW m (i / 1024) h := by
    intro h hh
    rw [load_eq (r := 3) rfl ham (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keepA hpre (by omega) fx.frame hpre.aNw hpre.oAd.symm hpre.aK (o := 16 * (i / 1024) + 8 * h) (by omega)
  have lA0 : (EH st.data m i).load 3 0 8 = aW m (i / 1024) 0 := lA 0 (by decide)
  have lA8 : (EH st.data m i).load 3 8 8 = aW m (i / 1024) 1 := lA 1 (by decide)
  have hi64 : i < 2 ^ 64 := Nat.lt_of_lt_of_le hi (Nat.le_of_lt (m.regs.get64 .rdx).isLt)
  have hbl : bLen m < 2 ^ 64 := BitVec.isLt _
  have hrsp0 : rspOf st.data = F m + BitVec.ofNat 64 0 := by rw [BitVec.add_zero]; exact fx.rsp
  have hm0 : Match (EH st.data m i) SH0 st.data := by
    match_with using [SH0] [hrsp0, fx.r8, fx.rdi] []
    show BinOp.apply .add .W64 ((EH st.data m i).load 1 8 8) (BinOp.apply .shl .W64 (BinOp.apply .shr .W64
      (st.data.regs.get64 .rsi) (BitVec.ofNat 64 10)) (BitVec.ofNat 64 4)) = (EH st.data m i).base 3 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := aP m + BitVec.ofNat 64 (16 * (i / 1024))) (n := 16) rfl, BitVec.ofInt_ofNat,
      BitVec.add_zero, l18, fx.rsi, shrB _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64,
      shlB _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show i / 2 ^ 10 * 2 ^ 4 = 16 * (i / 1024)
        by omega]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hm : Match (EH st.data m i) SH st.data := hm0.withVReg .mm0 (fx.v0.trans (tV_val _).symm)
  ok_split wH_ok with h2dx h3dx h2r14 h3r14 h2d h3d h2at h3at
  refine walk_then hp wH hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- An index past `high`: excluded.
    exfalso
    have h1 : (!CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 10))
      ((EH st.data m i).load 1 16 8)) = true := hc.1
    rw [fx.rsi, shrB _ (by decide), l116, ultN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    omega
  · -- An empty `low`: excluded.
    exfalso
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((EH st.data m i).load 2 16 8)
      ((EH st.data m i).load 2 16 8)) (BitVec.ofNat 64 0) = true := hc.1
    rw [andZ, l216, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbl] at h1
    simp only [decide_eq_true_eq] at h1
    omega
  · -- `DIV` at 64 bits.
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp h2d
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W64 .r14 :: code.drop 20).IsInfixAt Host.prog (k + 19) :=
      List.IsInfixAt.trans (show (divD .W64 .r14 :: code.drop 20).IsInfixAt code 19 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => .done _ ⟨20, ?_⟩
    · rw [hm1.getR h2dx]
      rfl
    · rw [get_low, hm1.regs .r14 _ h2r14, low_W64]
      show ((EH st.data m i).load 2 16 8).toNat ≠ 0
      rw [l216, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbl]
      exact hbz
    rw [hS', Option.getD_some] at h2at
    refine toAt7 (.inl rfl) fx hwf hm2 h2at hpc2 ?_ l28 lA0 lA8
    show BinOp.apply .umod .W64 (st.data.regs.get64 .rsi) ((EH st.data m i).load 2 16 8) = _
    rw [fx.rsi, l216, umodN hi64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbl]
  · -- `DIV` at 32 bits: `i` and `|low|` below `2^32`.
    have h1 : BinOp.apply .shr .W64 (BinOp.apply .or .W64 (st.data.regs.get64 .rsi) ((EH st.data m i).load 2 16 8))
        (BitVec.ofNat 64 32) = BitVec.ofNat 64 0 := by
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (st.data.regs.get64 .rsi)
          ((EH st.data m i).load 2 16 8)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0)) = false := hc1.1
      simpa only [CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] using h
    obtain ⟨hx, hy⟩ := Block.lt32 h1
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp h3d
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W32 .r14 :: code.drop 74).IsInfixAt Host.prog (k + 73) :=
      List.IsInfixAt.trans (show (divD .W32 .r14 :: code.drop 74).IsInfixAt code 73 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => .done _ ⟨74, ?_⟩
    · rw [hm1.getR h3dx]
      rfl
    · rw [get_low, hm1.regs .r14 _ h3r14]
      show (low .W32 ((EH st.data m i).load 2 16 8)).toNat ≠ 0
      simp only [low, BitVec.toNat_setWidth, Width.bits]
      rw [Nat.mod_eq_of_lt hy, l216, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbl]
      exact hbz
    rw [hS', Option.getD_some] at h3at
    refine toAt7 (.inr rfl) fx hwf hm2 h3at hpc2 ?_ l28 lA0 lA8
    show BinOp.apply .umod .W32 (UnOp.apply .trunc .W32 (st.data.regs.get64 .rsi)) ((EH st.data m i).load 2 16 8) = _
    simp only [BinOp.apply, UnOp.apply, low_ext]
    rw [mod32L hx hy, fx.rsi, l216, umodNN hi64 hbl]

end

end

end X86.Pilot.NC38
