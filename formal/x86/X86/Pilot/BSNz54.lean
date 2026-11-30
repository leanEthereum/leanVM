module

public import X86.Pilot.BSNz50

/-!
# `deferred::bytecode_sums`: to the division

The walk `w54` (the weights' length `13 ps` is nonzero; the table's length masked, `16384 ps` by the `bytecode_rows`
assert): to `D68` (`nz54`), `13312 ps / 13 ps` set up.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
theorem landM (n : Nat) (h : n < 2 ^ 60) (hs : n / 2 ^ 14 % 8 = 0) :
    n &&& 1152921504606715904 = 2 ^ 14 * (n / 2 ^ 14) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hq : 2 ^ 14 * (n / 2 ^ 14) = 2 ^ 17 * (n / 2 ^ 17) := by omega
  rw [hq, Nat.testBit_two_pow_mul]
  by_cases h1 : i < 17
  · have : ∀ i < 17, Nat.testBit 1152921504606715904 i = false := by decide
    rw [this i h1]; simp [show ¬ 17 ≤ i by omega]
  by_cases h2 : i < 60
  · have : ∀ j < 43, Nat.testBit 1152921504606715904 (j + 17) = true := by decide
    rw [show i = (i - 17) + 17 by omega, this (i - 17) (by omega), Nat.testBit_div_two_pow]
    simp
  · have hn : n < 2 ^ i := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hn, Bool.false_and, Nat.testBit_div_two_pow,
      show i - 17 + 17 = i by omega, Nat.testBit_lt_two_pow hn]
    simp

omit [XHost] [AllocModel] in
theorem andM {t : Nat} (ht : t < 2 ^ 60) (hs : t / 2 ^ 14 % 8 = 0) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 1152921504606715904) =
      BitVec.ofNat 64 (16384 * (t / 2 ^ 14)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 1152921504606715904 < 2 ^ 64 by decide),
    landM t ht hs, Nat.mod_eq_of_lt (show 16384 * (t / 2 ^ 14) < 2 ^ 64 by omega)]

omit [XHost] [AllocModel] in
theorem shl10 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 10) = BitVec.ofNat 64 (1024 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 10) = 10 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

/-- **To the division**: `D68`. -/
theorem nz54 {k D : Nat} : Nz54 k D := fun ⟨hp, _⟩ m hpre w st h => by
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.nf.cf.kept
  have hz := hpre.nz h.nz
  have hps := ps_lt hpre
  have ht60 := hpre.t60
  have hnw : 0 < nW m := by have := hz.ps0; unfold nW; omega_only [this]
  have hnw' : nW m < 2 ^ 64 := by unfold nW; omega_only [hps]
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.nf.rsp
  have hm : Match E S54 st.data := by match_with using [S54] [hrsp] [hal]
  have hl : ∀ o, o + 8 ≤ 240 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq rfl (hBm.of_kept hk) ho
  have hl168 : E.load 0 168 8 = BitVec.ofNat 64 (nW m) := (hl 168 (by decide)).trans h.wts.hd.2.2
  ok_split w54_ok with c0cs c0kp c0cx c0sp c0mem c0rg c1kp c1cx c1dx c1si c1di c1bp c1sp c1mem c1rg
  ok_split w54_x with x1 x2
  walk_open hp w54 hwf h.pc hm [hl168] [hnw, hnw'] as st1 hm1 hc1 hpc1
  have hww : writesWithin w54.S1 [] = true := by rw [writesWithin, c1mem]; rfl
  have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
    (hm1.sameOutside_within hwf hww).mono fun _ ⟨_, hp', _⟩ => absurd hp' List.not_mem_nil
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hwd : ∀ a, word st1.data.dmem a = word st.data.dmem a := fun a => hf.word fun _ _ h => h
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_frame hpre (hf.mono fun _ h => h.elim)
  have hr12 : E.regs .r12 = BitVec.ofNat 64 (tN m) := h.r12.trans (EqTableSerial.ofNatTo _)
  have hrbp : E.regs .rbp = BitVec.ofNat 64 (ps m) := h.rbp
  have hs1 : BinOp.apply .shl .W64 (E.regs .rbp) (BitVec.ofNat 64 10) = BitVec.ofNat 64 (1024 * ps m) := by
    rw [hrbp, shl10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hps])]
  have hq : q54.eval E = BitVec.ofNat 64 (13312 * ps m) := by
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 (E.regs .r12) (BitVec.ofNat 64 1152921504606715904))
      (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (E.regs .rbp) (BitVec.ofNat 64 10))
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (E.regs .rbp) (BitVec.ofNat 64 10)) (BitVec.ofNat 64 2))) = _
    rw [hs1, hr12, andM ht60 hz.s8, mulN, addN, subN (by unfold ps; omega_only [])]
    congr 1
    unfold ps
    omega_only []
  refine .done _ ⟨hpc1, ⟨(reg_of hm1 c1sp).trans (eval_ptr rfl 16),
    X86.Cfg.CallFrame.walk1 h.nf.cf hm1 hwf hww (r := 0) (sz := 240) rfl (ws_av m) rfl,
    (h.nf.fr.trans hf).mono fun q hq => hq.elim id False.elim, fun q hq => (hl1 q).trans (h.nf.lv q hq),
    (hwd _).trans h.nf.out⟩, h.nz,
    ⟨⟨(hwd _).trans h.wts.hd.1, (hwd _).trans h.wts.hd.2.1, (hwd _).trans h.wts.hd.2.2⟩,
      h.wts.bk.keep hk1 (hl1 w), fun i hi j hj => (hwd _).trans (h.wts.val i hi j hj)⟩,
    (reg_of hm1 x1).trans hq, (reg_of hm1 c1cx).trans hl168, reg_of hm1 c1dx,
    (reg_of hm1 c1di).trans ((hl 160 (by decide)).trans h.wts.hd.2.1), ?_, (reg_of hm1 x2).trans hq⟩
  rw [reg_of hm1 c1si]
  show BinOp.apply .add .W64 (E.regs .r15) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
    (BinOp.apply .shl .W64 (E.regs .rbp) (BitVec.ofNat 64 10)) (BinOp.apply .mul .W64
      (BinOp.apply .shl .W64 (E.regs .rbp) (BitVec.ofNat 64 10)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
  rw [hs1, mulN, addN, mulN, show E.regs .r15 = tP m from h.r15]
  unfold rowsP
  simp only [BinOp.apply, low_W64, ext_W64]
  congr 2
  omega

end

end X86.Pilot.BS
