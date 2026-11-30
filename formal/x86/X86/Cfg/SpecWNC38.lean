module

public import X86.Pilot.NC38
public import X86.Cfg.SpecWKit

/-!
# `New_call_38` (`eq_table`'s pool task), every step's writes confined

The pilot's `headStep`, `prodStep`, `entry` and `spec` over `wstep (Wt m)`, `Wt m` the task's frame: the range's
output elements and the pushes. The head and its `DIV`s write nothing; the entry writes the pushes (`wF`), the
product `out[i]` (`wO`).
-/

namespace X86.Pilot.NC38

open X86 X86.Sym X86.Cfg X86.Code.F.New_call_38 X86.Pilot.NC38Walks
open X86.Pilot.LayerMulAdd (mulE tV tVal tV_val)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-- What every step of the task may write: the range's output elements and the pushes. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := Xr m (16 * (eOf m - sOf m))

/-- The head writes nothing. -/
theorem wH_nil : allWithin (run code jumps [19, 54, 73] 54 SH) [] = true := by decide +kernel

theorem stores_ww {S : SState} (h : stores S = true) : writesWithin S [(2, 0, 16)] = true := by
  simp only [stores, Bool.and_eq_true] at h
  exact h.1.2

section
variable [XHost]

/-- A leaf writing only the pushes. -/
theorem wF {m : MachineData} (hpre : Pre m) {E : Env} (hE : E.regions[0]? = some (F m, 24)) {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : writesWithin S lim = true)
    (hlim : lim.all (fun p => p.1 == 0 && decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 16)) = true) :
    ∀ a, Written E S a → Wt m a :=
  written_box h hE hlim fun _ h1 h2 =>
    .inr (inRange_of_nat (by have := hpre.kNw; unfold NoWrap at this; omega) (by omega) (by omega))

/-- A product leaf writing only `out[i]`. -/
theorem wO {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) {d : MachineData}
    {S : SState} (h : writesWithin S [(2, 0, 16)] = true) : ∀ a, Written (EP d m i) S a → Wt m a :=
  written_box h (r := 2) (b := rowA m i) (sz := 16) (lo := 0) (hi := 16) rfl (by decide) fun _ ha1 ha2 => by
    have o0 := hpre.oNw
    unfold NoWrap at o0
    have ri := row_nat hpre h1 h2
    exact .inl (inRange_of_nat (by omega) (by omega) (by omega))

/-- **An element's head**: the bounds check and `low`'s length, `high[i >> 10]`'s words, the remainder `i % |low|`. -/
theorem headStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : Head k m i st) : Eventually (wstep (Wt m)) (fun st' => ∃ j, At7 k m i j st') st := by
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
  have hcov := allWithin_cov (env := EH st.data m i) (W := Wt m) wH wH_nil nofun
  refine walk_thenW hp wH hwf (by walk_ret) hcov hH.pc hm ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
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
    refine Eventually.bindW (div_okW rfl hdp hwf hm1 hS' ?_ ?_ hcov.2.2.1) fun st2 ⟨hm2, hpc2⟩ => .done _ ⟨20, ?_⟩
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
    refine Eventually.bindW (div_okW rfl hdp hwf hm1 hS' ?_ ?_ hcov.2.2.2.1) fun st2 ⟨hm2, hpc2⟩ => .done _ ⟨74, ?_⟩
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

/-- **A product**: `out[i]` written; the next head, or the return. -/
theorem prodStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (st : MachineState)
    (hA : At7 k m i j st) : Eventually (wstep (Wt m)) (fun st' => Ret m st' ∨ Head k m (i + 1) st') st := by
  have fx := hA.fx
  have hs := fx.ge
  have hi := fx.lt
  have hbz := hpre.bnz
  have hkp := fx.cf.kept
  obtain ⟨a, b, hfe, ha, hb⟩ := wP_some hA.j
  have hk : Mapped st.data.dmem (F m) 24 := hpre.kMap.of_kept hkp
  have b0 := hpre.bNw
  have o0 := hpre.oNw
  have bK := hpre.bK
  have oK := hpre.oK
  have oBd := hpre.oBd
  unfold NoWrap at b0 o0
  unfold Apart at bK oK oBd
  have ri := row_nat hpre hs hi
  have hmod : i % bLen m < bLen m := Nat.mod_lt _ (Nat.pos_of_ne_zero hbz)
  have hB : (bP m + BitVec.ofNat 64 (16 * (i % bLen m))).toNat = (bP m).toNat + 16 * (i % bLen m) :=
    toNat_add_ofNat _ _ (by omega)
  have hbm : Mapped st.data.dmem (bP m + BitVec.ofNat 64 (16 * (i % bLen m))) 16 :=
    (hpre.bMap.shift (o := 16 * (i % bLen m)) (n' := 16) (by omega)).of_kept hkp
  have hbn : NoWrap (bP m + BitVec.ofNat 64 (16 * (i % bLen m))) 16 := hpre.bNw.shift (by omega) (by omega)
  have hrm : Mapped st.data.dmem (rowA m i) 16 := by
    rw [row_eq hs]
    exact (hpre.oMap.shift (by omega)).of_kept hkp
  have hrn : NoWrap (rowA m i) 16 := by unfold NoWrap; omega
  have hwf : (EP st.data m i).WF := by
    env_with [⟨hk, hpre.kNw⟩, ⟨hbm, hbn⟩, ⟨hrm, hrn⟩] [bK, oK, oBd, hB, ri, hmod, hs, hi]
  have hi64 : i < 2 ^ 64 := Nat.lt_of_lt_of_le hi (Nat.le_of_lt (m.regs.get64 .rdx).isLt)
  have hi1 : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hi (m.regs.get64 .rdx).isLt
  have h0 : Match (EP st.data m i) (init [24, 16, 16] [(.rsp, .ptr 0 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨fx.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hm : Match (EP st.data m i) SP st.data := by
    refine ((h0.withAlias ?_).withAlias ?_).withVReg .mm0 (v := tV) (fx.v0.trans (tV_val _).symm)
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r10) (BinOp.apply .shl .W64 (st.data.regs.get64 .rdx)
        (BitVec.ofNat 64 4)) = _
      rw [Env.base_eq (b := bP m + BitVec.ofNat 64 (16 * (i % bLen m))) (n := 16) rfl, BitVec.ofInt_ofNat,
        BitVec.add_zero, hA.r10, hA.rdx, shlB _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show i % bLen m * 2 ^ 4 = 16 * (i % bLen m) by omega]
      simp only [BinOp.apply, low_W64, ext_W64]
    · show st.data.regs.get64 .r9 = _
      rw [Env.base_eq (b := rowA m i) (n := 16) rfl, fx.r9, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
  unfold pLeaf0 at ha
  unfold pLeaf1 at hb
  ok_split ha with a0 a1 aS asp apop
  ok_split hb with b0 b1 bS bsp bk bsi br9 bv0
  refine walk_thenW hp hfe hwf ⟨by simp only [a0, Stop.RetOk], by simp only [b0, Stop.RetOk], trivial⟩
      ⟨wO hpre hs hi (stores_ww aS), wO hpre hs hi (stores_ww bS), trivial⟩ hA.pc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · rw [a1] at hc
    have heq : i + 1 = eOf m := by
      have h1 : CmpOp.apply .eq .W64 (st.data.regs.get64 .rcx)
        (BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1)) = true := hc.1
      rw [fx.rcx, fx.rsi, addN, eqN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi1] at h1
      simp only [decide_eq_true_eq] at h1
      unfold eOf
      omega
    obtain ⟨hdone, hfr, hcf⟩ := afterP hpre hA hwf _ st' hm' aS
    rw [a0] at hpc'
    exact ⟨exit_ret (r := 0) rfl hk (o := 16) (by decide)
      (fx.cf.words (16, word m.dmem (rspOf m)) (by simp only [ws, List.mem_cons, true_or, or_true])) hpc',
      exit_rsp hm' rfl asp (k := 24) (by rw [← fk m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun t ht1 ht2 => hdone t ht1 (by omega), by rw [← heq]; exact hfr,
      exit_saved hm' rfl hk apop (popsW fx.cf) (keep_cs fx.cs), hcf.kept, hcf.df⟩
  · rw [b1] at hc
    have hne : i + 1 ≠ eOf m := by
      have h1 : CmpOp.apply .eq .W64 (st.data.regs.get64 .rcx)
        (BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1)) = false := hc.1
      rw [fx.rcx, fx.rsi, addN, eqN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi1] at h1
      simp only [decide_eq_false_iff_not] at h1
      unfold eOf
      omega
    obtain ⟨hdone, hfr, hcf⟩ := afterP hpre hA hwf _ st' hm' bS
    rw [b0] at hpc'
    have kr : ∀ q ∈ [Reg64.rcx, .rdi, .r8, .rbp, .r12, .r13, .r15],
        st'.data.regs.get64 q = st.data.regs.get64 q := fun q hq => kreg hm' bk hq
    refine ⟨hpc', ⟨by omega, by omega, (kr .rcx (by simp)).trans fx.rcx, ?_, (kr .r8 (by simp)).trans fx.r8,
      (kr .rdi (by simp)).trans fx.rdi, ?_, (hm'.regs .rsp _ bsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      (hm'.vregs .mm0 _ bv0).trans (tV_val _), fun r hr => ?_, hcf, hdone, hfr⟩⟩
    · rw [hm'.regs .rsi _ bsi]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
      rw [fx.rsi, addN]
    · rw [hm'.regs .r9 _ br9]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r9) = _
      rw [fx.r9]
      exact r9_next _ _
    · have hr' : r ∈ [Reg64.rcx, .rdi, .r8, .rbp, .r12, .r13, .r15] := by
        simp only [kept4, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> simp
      exact (kr r hr').trans (fx.cs r hr)

/-- **The entryW**: the return on an empty range, else element `s`'s head. -/
theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (fun st => Ret m st ∨ Head k m (sOf m) st) ⟨m, Host.addrOf k⟩ := by
  have cK := hpre.cK
  have kT := hpre.kT
  have cT := hpre.cT
  have k0 := hpre.kNw
  unfold Apart at cK kT cT
  unfold NoWrap at k0
  let E := Env.ofMachine m [(F m, 24), (T, 16), (clo m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.tMap, hpre.tNw⟩, ⟨hpre.cMap, hpre.cNw⟩] [cK, kT, cT]
  have h0 : Match E (init [24, 16, 24] [(.rsp, .ptr 0 16)] [(tblL, 1)]) m :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 16).trans (fk m)).symm, trivial⟩ ⟨rfl, trivial⟩
      trivial trivial
  have hm : Match E SE m := by
    refine ((h0.withAlign ?_).withKnownWords ?_).withAlias ?_
    · rw [Env.base_eq (b := T) (n := 16) rfl]
      exact hpre.tAl
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨rfl, T, 16, rfl, hpre.tMap.shift (by decide), by rw [BitVec.add_zero]; exact hpre.t0⟩
      · exact ⟨rfl, T, 16, rfl, hpre.tMap.shift (by decide), hpre.t1⟩
    · show m.regs.get64 .rdi = _
      rw [Env.base_eq (b := clo m) (n := 24) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      rfl
  have hL : ∀ o, o + 8 ≤ 24 → E.load 2 o 8 = cw m o := fun o ho => load_eq (r := 2) rfl hpre.cMap ho
  ok_split wE_ok with e0cs e0sp e0ww e0rg e1k e1cx e1di e1r8 e1r9 e1sp e1v0 e1w0 e1w8 e1w16 e1ww e1rg
  refine walk_thenW hp wE hwf (by walk_ret)
      ⟨wF hpre rfl e0ww (by decide), wF hpre rfl e1ww (by decide), trivial⟩ (by rw [Nat.add_zero]) hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hes : eOf m ≤ sOf m := by
      have h0 : (!CmpOp.apply .ult .W64 (m.regs.get64 .rsi) (m.regs.get64 .rdx)) = true := hc.1
      simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at h0
      exact h0
    refine ⟨exit_ret (r := 0) rfl hpre.kMap (o := 16) (by decide) (by rw [fk]) hpc',
      exit_rsp hm' rfl e0sp (k := 24) (by rw [← fk m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun t h1 h2 => absurd h2 (by omega), ?_, fun r hr => hm'.calleeSaved e0cs r hr, hm'.kept hwf, hm'.df⟩
    have h := hm'.sameOutside_range hwf e0ww (r := 0) (sz := 24) (lo := 0) (hi := 16) rfl
      (hpre.kNw.mono (by omega)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h.mono fun p h => .inr h
  · have hlt : sOf m < eOf m := by
      have h0 : (!CmpOp.apply .ult .W64 (m.regs.get64 .rsi) (m.regs.get64 .rdx)) = false := hc.1
      simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false', decide_eq_true_eq] at h0
      exact h0
    have hW : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym wE.S1.mem 0 o 8).eval E := fun o ho => hm'.word hwf (r := 0) (sz := 24) (by rw [e1rg]; rfl) rfl ho
    have hf : SameOutside m.dmem st'.data.dmem (InRange (F m) 16) := by
      have h := hm'.sameOutside_range hwf e1ww (r := 0) (sz := 24) (lo := 0) (hi := 16) rfl
        (hpre.kNw.mono (by omega)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hcf : CallFrame m (F m) (ws m) st'.data := by
      refine ⟨fun p hp => ?_, hm'.df, hm'.kept hwf⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · rw [hW 0 (by decide), e1w0]
        rfl
      · rw [hW 8 (by decide), e1w8]
        rfl
      · rw [hW 16 (by decide), e1w16]
        show E.load 0 16 8 = _
        rw [load_eq (r := 0) rfl hpre.kMap (by decide), fk]
    have kr : ∀ q ∈ [Reg64.rsi, .rbp, .r12, .r13, .r15], st'.data.regs.get64 q = m.regs.get64 q :=
      fun q hq => kreg hm' e1k hq
    refine ⟨hpc', ⟨Nat.le_refl _, hlt, hm'.regs .rcx _ e1cx, (kr .rsi (by simp)).trans (ofNatTo _),
      (hm'.regs .r8 _ e1r8).trans (hL 0 (by decide)), (hm'.regs .rdi _ e1di).trans (hL 8 (by decide)), ?_,
      (hm'.regs .rsp _ e1sp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      (hm'.vregs .mm0 _ e1v0).trans (tV_val _), fun r hr => ?_, hcf, fun t h1 h2 => absurd h2 (by omega),
      hf.mono fun p h => .inr h⟩⟩
    · rw [hm'.regs .r9 _ e1r9]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 (BinOp.apply .shl .W64
        (m.regs.get64 .rsi) (BitVec.ofNat 64 4)) (E.load 2 16 8)) = _
      rw [hL 16 (by decide), shlB _ (by decide)]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold rowA outP sOf
      rw [show (m.regs.get64 .rsi).toNat * 2 ^ 4 = 16 * (m.regs.get64 .rsi).toNat by omega]
      ac_rfl
    · have hr' : r ∈ [Reg64.rsi, .rbp, .r12, .r13, .r15] := by
        simp only [kept4, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> simp
      exact kr r hr'

/-- **The contract**: placed anywhere, the task writes `out[i] = high[i >> 10] * low[i % low.len()]` for each `i` of
its range. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entryW hp hpre) fun st h => ?_
  rcases h with h | h
  · exact .done _ h
  · exact Sym.loop (tr := wstep (Wt m)) (Q := Ret m) (fun n st => ∃ i, n = eOf m - i ∧ Head k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.monoW (Eventually.bindW (headStepW hp hpre st hH)
        fun st1 ⟨_, h1⟩ => prodStepW hp hpre st1 h1)
        fun st' h => h.elim .inl fun hH' => .inr ⟨eOf m - (i + 1), by have := hH.fx.lt; omega, i + 1, rfl, hH'⟩)
      ⟨sOf m, rfl, h⟩

end

end

end X86.Pilot.NC38
