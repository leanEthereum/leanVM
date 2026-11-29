module

public import X86.Pilot.NC28Steps5

/-!
# `Dense::table`'s pool task (`New_call_28`): the item's chunk count

Back from `memset`: the chunks' range `k * 4096 .. min((k + 1) * 4096, low)`, their count of eights (`cntS`, as
`cnt`), the weights' rows' pointers; to the first chunk's head or, with no chunk, to the item's sums (`cstep`).
-/

namespace X86.Pilot.NC28Steps6

open X86.Sym X86.Code.F.New_call_28 X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5

@[expose] public section

theorem shlN (x k : Nat) (hs : shiftCount .W64 (BitVec.ofNat 64 k) = k) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 k) = BitVec.ofNat 64 (2 ^ k * x) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  try rw [Nat.mul_comm x]

theorem shr3 {x : Nat} (hx : x < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (x / 8) := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [show (BitVec.ofNat 64 x).ushiftRight 3 = BitVec.ofNat 64 x >>> 3 from rfl, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show x / 8 < 2 ^ 64 by omega)]

theorem subM1 {y : Nat} (hy : y + 1 < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 y) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 (y + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, show (BitVec.ofNat 64 18446744073709551615).toNat = 2 ^ 64 - 1 from rfl, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show y < 2 ^ 64 by omega), Nat.mod_eq_of_lt hy,
    show 2 ^ 64 - (2 ^ 64 - 1) + y = y + 1 by omega, Nat.mod_eq_of_lt hy]

theorem and7 (h : Nat) :
    CmpOp.apply .ult .W64 (BinOp.apply .and .W32 (BitVec.ofNat 64 h) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 1) =
      decide (h % 8 = 0) := by
  have h7 : ∀ x : Nat, x &&& 7 = x % 8 := fun x => Nat.and_two_pow_sub_one_eq_mod x 3
  simp only [CmpOp.apply, BinOp.apply, Sym.low, ext, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.reduceMod, h7, decide_eq_decide]
  omega

theorem cnt_eval {H K : Nat} (hH : H < 2 ^ 64) (hK : K % 8 = 0) (hlt : K < H) :
    BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (BinOp.apply .sub .W64
      (BitVec.ofNat 64 H) (BitVec.ofNat 64 K)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.apply .ult .W64 (BinOp.apply .and .W32 (BitVec.ofNat 64 H) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 1)
        then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = BitVec.ofNat 64 ((H - K + 7) / 8) := by
  rw [subB hH (Nat.le_of_lt hlt), shr3 (by omega), subM1 (by omega), and7 H]
  by_cases h8 : H % 8 = 0
  · simp only [decide_eq_true h8, eq_self, ↓reduceIte]
    rw [subB (by omega) (by omega)]
    congr 1
    omega
  · simp only [decide_eq_false h8, Bool.false_eq_true, ↓reduceIte]
    rw [subB (by omega) (by omega)]
    congr 1
    omega

section
variable [Host]

theorem ac_keep {m : MachineData} (hpre : Pre m) {t n j : Nat} {d d' : DataMem} (h : Ac m t n j d)
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (limF m lim)) (hav : limAv lim 2656 3680 = true) :
    Ac m t n j d' := fun i hi e he cc hc h' hh => by
  have : accOff e cc h' + 8 ≤ 256 := by unfold accOff; omega
  rw [fwL hpre hf hav (by omega) (by omega) (by omega)]
  exact h i hi e he cc hc h' hh

/-- An item's chunk index and bounds as numbers. -/
theorem kB {m : MachineData} (hpre : Pre m) {b t : Nat} (hb : b < eOf m) (ht : t < hiB m b) :
    kk m t < nc m ∧ 4096 * (kk m t + 1) < 2 ^ 64 := by
  obtain ⟨-, hnT⟩ := tLt hpre hb ht
  have hc := hpre.ncPos hnT
  have h1 : kk m t < nc m := Nat.mod_lt _ (Nat.pos_of_ne_zero hc)
  have h2 := hpre.ncN
  exact ⟨h1, by omega⟩

/-- **The item's chunks**: the first chunk's head, or the item's sums when it has none. -/
theorem cstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b t : Nat} (st : MachineState)
    (hM : M99 k m b t st) : Eventually (step1 Host.exe) (fun st' => C119 k m b t 0 st' ∨ F279 k m b t st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hR := hM.rw
  have hV := hR.iv
  have hT := hV.it
  have hB := hT.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hB.lt
  have hk := hB.fx.cf.kept
  obtain ⟨hkn, hk4⟩ := kB hpre hB.lt hT.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmM := hpre.mMap.of_kept hk
  have hmW := hpre.lwMap.of_kept hk
  have nM := hpre.mNw
  have nW := hpre.lwNw
  have aM := hpre.mK
  have aW := hpre.lwK
  have aMW := hpre.mlw
  unfold NoWrap at hnG hnS nM nW
  unfold Apart at aM aW aMW
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56), (mP m, 40), (lowP m, 8)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hmw : ∀ o, o + 8 ≤ 40 →
      word st.data.dmem (mP m + BitVec.ofNat 64 o) = word m.dmem (mP m + BitVec.ofNat 64 o) :=
    fun o ho => rdW hpre hb hB.dn.frame hpre.mNw hpre.mK hpre.mO ho
  have hm : Match E SM st.data := by
    have h0 : Match E (init [3712, 56, 40, 8] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hM.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl hT.w160
    · exact alias_ld (r0 := 2) (r := 3) rfl hmM (by decide) rfl (hmw 32 (by decide))
  have hlow : (Sym.load 3 0 8).eval E = BitVec.ofNat 64 (low m) := by
    rw [show (Sym.load 3 0 8).eval E = E.load 3 0 8 from rfl, load_eq rfl hmW (by decide)]
    have h0 := rdW hpre hb hB.dn.frame hpre.lwNw hpre.lwK hpre.lwO (o := 0) (by decide)
    rw [add0] at h0 ⊢
    exact h0.trans (toN _)
  have hll : low m < 2 ^ 64 := (word m.dmem (lowP m)).isLt
  have hk12 : k12.eval E = BitVec.ofNat 64 (4096 * kk m t) := by
    show BinOp.apply .shl .W64 ((Sym.reg .r14).eval E) (BitVec.ofNat 64 12) = _
    rw [show (Sym.reg .r14).eval E = _ from hM.r14, shlN _ 12 rfl]
  have hk12e : k12e.eval E = BitVec.ofNat 64 (4096 * kk m t + 4096) := by
    show BinOp.apply .add .W64 (k12.eval E) (BitVec.ofNat 64 4096) = _
    rw [hk12]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.ofNat_add _ _).symm
  have hhi : hiS.eval E = BitVec.ofNat 64 (hiC m t) := by
    show (if CmpOp.apply .ult .W64 (k12e.eval E) ((Sym.load 3 0 8).eval E) then k12e.eval E
      else (Sym.load 3 0 8).eval E) = _
    rw [hk12e, hlow]
    simp only [CmpOp.apply, low_W64]
    rw [ult_ofNat (by omega) hll]
    unfold hiC
    by_cases hc : 4096 * kk m t + 4096 < low m
    · simp only [decide_eq_true hc, eq_self, ↓reduceIte]
      rw [Nat.min_eq_left (by omega)]
      rw [show 4096 * (kk m t + 1) = 4096 * kk m t + 4096 by omega]
    · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.min_eq_right (by omega)]
  have hcM : ∀ v : Bool, cM.eval E = v → (v = true ↔ hiC m t ≤ 4096 * kk m t) := by
    intro v hv
    have hhl : hiC m t < 2 ^ 64 := by unfold hiC; omega
    have hv' : (CmpOp.apply .ult .W64 (hiS.eval E) (k12.eval E) || CmpOp.apply .eq .W64 (hiS.eval E) (k12.eval E)) =
      v := hv
    rw [hhi, hk12] at hv'
    simp only [CmpOp.apply, low_W64] at hv'
    rw [ult_ofNat hhl (by omega), eqN hhl (by omega)] at hv'
    rw [← hv']
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  ok_split wM_ok with r0 r1 f0 mem0 f1 h14 hsi hkp s248 s240 ww1
  refine walk_then hp wM hwf (by walk_ret) hM.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · have hle := (hcM _ hc1.1).mp rfl
    unfold frOk at f0
    ok_split f0 with hsp hbp
    have hw0 : writesWithin wM.S0 [] = true := by unfold writesWithin; rw [mem0]; rfl
    have hf1 := frW hm1 hwf (lim := []) hw0 (m := m) (sz := 3712) rfl (by decide)
    have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
      ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
    have hc0 : cnt m t = 0 := by unfold cnt; omega
    refine ⟨hpc1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128),
      iv_keep hpre hf1 (by decide) hrbp1 hm1.df (hm1.kept hwf) hV (by decide) (by decide), ?_⟩
    rw [hc0]
    exact ac_keep hpre hM.ac hf1 (by decide)
  · have hlt : 4096 * kk m t < hiC m t := by
      have := hcM _ hc1.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    unfold frOk at f1
    ok_split f1 with hsp hbp
    have hf1 := frW hm1 hwf ww1 (m := m) (sz := 3712) rfl (by decide)
    have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
      ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
    have hw : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym wM.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [r1]; rfl) rfl ho
    have hhl : hiC m t < 2 ^ 64 := by unfold hiC; omega
    have hcnt : cntS.eval E = BitVec.ofNat 64 (cnt m t) := by
      show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (BinOp.apply .sub .W64 (hiS.eval E)
        (k12.eval E)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 18446744073709551615))
        (if CmpOp.apply .ult .W64 (BinOp.apply .and .W32 (hiS.eval E) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 1)
          then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
      rw [hhi, hk12, cnt_eval hhl (by omega) hlt]
      rfl
    have hR1 := rw_keep hpre hf1 (by decide) hrbp1 hm1.df (hm1.kept hwf) hR (by decide) (by decide) (by decide)
    refine ⟨hpc1, by unfold cnt; omega, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128),
      (kp_reg hm1 hkp (by simp)).trans hM.rbx, (hm1.regs .r14 _ h14).trans hk12, (hm1.regs .rsi _ hsi).trans hcnt,
      ⟨hR1, ?_, ?_⟩, ac_keep hpre hM.ac hf1 (by decide)⟩
    · rw [hw 248 (by decide), s248]
      show BinOp.apply .add .W64 ((Sym.reg .r13).eval E) (BinOp.apply .shl .W64 ((Sym.reg .r12).eval E)
        (BitVec.ofNat 64 4)) = _
      rw [show (Sym.reg .r13).eval E = _ from hM.r13, show (Sym.reg .r12).eval E = _ from hM.r12, shlN _ 4 rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    · rw [hw 240 (by decide), s240]
      show BinOp.apply .add .W64 ((Sym.reg .r13).eval E) (BinOp.apply .shl .W64 ((Sym.reg .r15).eval E)
        (BitVec.ofNat 64 4)) = _
      rw [show (Sym.reg .r13).eval E = _ from hM.r13, show (Sym.reg .r15).eval E = _ from hM.r15, shlN _ 4 rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl

end

end

end X86.Pilot.NC28Steps6
