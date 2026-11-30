module

public import X86.Pilot.WhirCommitA1
public import X86.Pilot.WhirCommitSpec
public import X86.Pilot.WhirCommitWalks
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the entry

The pushes, the arguments stored, the state zeroed, `zb` computed (`zbS_eval`); the assert `0 < row_words <=
leaf_words` passes. With no zero block (`8 leaf_words - 8 row_words < 136`) the walk ends at the hasher's copy
(`toH50`), else at the keccak loop's head (`K36` with no permutation done). `fx_entry`: `Fx` from the entry walk's
stores.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak X86.Code.F.Whir_commit_words
open X86.Pilot.WhirCommitWalks

@[expose] public section

theorem mulhi_toNat' (x y : BitVec 64) : (BinOp.apply .mulhi .W64 x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  simp only [BinOp.apply, low_W64, ext_W64, Width.bits, BitVec.unsigned]
  rw [BitVec.toNat_ofInt]
  have hx := x.isLt
  have hy := y.isLt
  have h1 : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hx hy
  rw [Int.shiftRight_eq_div_pow]
  have h2 : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul h1
  omega

/-- `8 x` of a register. -/
theorem mul8_eval [Labels] (E : Env) (r : Reg64) :
    (Sym.bin .mul .W64 (.reg r) (.lit 8)).eval E = BitVec.ofNat 64 (8 * (E.regs r).toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- `8 leaf_words - 8 row_words`. -/
theorem diffS_eval [Labels] (E : Env) (h1 : (E.regs .rcx).toNat ≤ (E.regs .r8).toNat) :
    (Sym.bin .sub .W64 (.bin .mul .W64 (.reg .r8) (.lit 8)) (.bin .mul .W64 (.reg .rcx) (.lit 8))).eval E =
      BitVec.ofNat 64 (8 * (E.regs .r8).toNat - 8 * (E.regs .rcx).toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The zero-block test. -/
theorem zbc_eval [Labels] (E : Env) (h1 : (E.regs .rcx).toNat ≤ (E.regs .r8).toNat)
    (h2 : 8 * (E.regs .r8).toNat < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.bin .sub .W64 (.bin .mul .W64 (.reg .r8) (.lit 8)) (.bin .mul .W64 (.reg .rcx) (.lit 8)))
      (.lit 136)).eval E = decide (8 * (E.regs .r8).toNat - 8 * (E.regs .rcx).toNat < 136) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [diffS_eval E h1]
  simp only [Sym.eval, BitVec.ult, BitVec.toNat_ofNat]
  have hx : 8 * (E.regs .r8).toNat - 8 * (E.regs .rcx).toNat < 2 ^ 64 := by omega
  show decide ((8 * (E.regs .r8).toNat - 8 * (E.regs .rcx).toNat) % 2 ^ 64 < 136 % 2 ^ 64) = _
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by decide : 136 < 2 ^ 64)]

/-- **`zb` from the walks' magic division.** -/
theorem zbS_eval [Labels] (E : Env) (h1 : (E.regs .rcx).toNat ≤ (E.regs .r8).toNat)
    (h2 : 8 * (E.regs .r8).toNat < 2 ^ 64) :
    zbS.eval E = BitVec.ofNat 64 ((8 * (E.regs .r8).toNat - 8 * (E.regs .rcx).toNat) / 136) := by
  have hd := diffS_eval E h1
  have hx : 8 * (E.regs .r8).toNat - 8 * (E.regs .rcx).toNat < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shr .W64 (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 17361641481138401521)
    ((Sym.bin .sub .W64 (.bin .mul .W64 (.reg .r8) (.lit 8)) (.bin .mul .W64 (.reg .rcx) (.lit 8))).eval E))
    (BitVec.ofNat 64 7)).toNat = _
  rw [hd]
  generalize hy : BinOp.apply .mulhi .W64 (BitVec.ofNat 64 17361641481138401521)
    (BitVec.ofNat 64 (8 * (E.regs .r8).toNat - 8 * (E.regs .rcx).toNat)) = y
  have hyn : y.toNat = 17361641481138401521 * (8 * (E.regs .r8).toNat - 8 * (E.regs .rcx).toNat) / 2 ^ 64 := by
    rw [← hy, mulhi_toNat', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt (by omega : (17361641481138401521 : Nat) < 2 ^ 64)]
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 7) = 7 from rfl]
  rw [show ∀ y : BitVec 64, y.ushiftRight 7 = y >>> 7 from fun _ => rfl, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, hyn, BitVec.toNat_ofNat]
  have hd136 := HashFromState.div136 _ hx
  rw [Nat.mul_comm] at hd136
  omega

/-- The assert `row_words - 1 < leaf_words` holds for `0 < row_words <= leaf_words`. -/
theorem assert_ok [Labels] (E : Env) {rw lw : Nat} (hc : E.regs .rcx = BitVec.ofNat 64 rw)
    (h8 : E.regs .r8 = BitVec.ofNat 64 lw) (h0 : 0 < rw) (hl : rw ≤ lw) (h64 : lw < 2 ^ 64) :
    (SBool.not (.cmp .ult .W64 (.bin .add .W64 (.reg .rcx) (.lit 18446744073709551615)) (.reg .r8))).eval E =
      false := by
  have e : (BitVec.ofNat 64 rw + BitVec.ofNat 64 18446744073709551615).toNat = rw - 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    show (rw % 2 ^ 64 + 18446744073709551615 % 2 ^ 64) % 2 ^ 64 = rw - 1
    rw [Nat.mod_eq_of_lt (by omega : rw < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 18446744073709551615 < 2 ^ 64),
      show rw + 18446744073709551615 = rw - 1 + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : rw - 1 < 2 ^ 64)]
  have e8 : (BitVec.ofNat 64 lw).toNat = lw := by
    rw [BitVec.toNat_ofNat]; show lw % 2 ^ 64 = lw; exact Nat.mod_eq_of_lt h64
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hc, h8, BitVec.ult, e, e8]
  simp only [Bool.not_eq_false', decide_eq_true_eq]
  omega

section
variable [XHost] [AllocModel]

/-- The arguments as numbers from the precondition. -/
structure ArgN (m : MachineData) : Prop where
  rw : (m.regs.get64 .rcx).toNat = (argsOf m).rw
  lw : (m.regs.get64 .r8).toNat = (argsOf m).lw
  rw0 : 0 < (argsOf m).rw
  rwl : (argsOf m).rw ≤ (argsOf m).lw
  lw8 : 8 * (argsOf m).lw < 2 ^ 61

theorem argN {SX : Nat} {m : MachineData} (hpre : Pre SX m) : ArgN m := by
  have hb := hpre.bnd
  have hp : 1 ≤ 2 ^ (argsOf m).ld := Nat.one_le_two_pow
  refine ⟨rfl, rfl, hpre.rw0, hpre.rwl, ?_⟩
  have : 64 * (argsOf m).lw ≤ 64 * (argsOf m).lw * 2 ^ (argsOf m).ld := Nat.le_mul_of_pos_right _ hp
  omega

omit [XHost] [AllocModel] in
/-- The zero state's lanes. -/
theorem lane_zero (l : Nat) : (lane Args.zeroSt l).toBitVec = 0 := by
  unfold lane Args.zeroSt
  rw [Vector.toArray_replicate, Array.getD_eq_getD_getElem?]
  by_cases h : l < 25
  · simp [h]
  · simp [h]

/-- **`Fx` from the entry walk's stores.** -/
theorem fx_entry [Labels] {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st : MachineState} {lim : List (Nat × Nat × Nat)}
    (hm : Match (Env.ofMachine m [(B0 m, 1168)] vars ret) S st.data)
    (hwf : (Env.ofMachine m [(B0 m, 1168)] vars ret).WF) (hww : writesWithin S lim = true)
    (hl : lim.all (fun p => p.1 == 0) = true) (hs : lim.all (fun p => decide (p.2.2 ≤ 1144)) = true)
    (he : entryMem S = true) : Fx SX m st.data ∧ StAt m st.data.dmem 336 Args.zeroSt := by
  have g := geo hpre h16
  obtain ⟨hBm, hBn⟩ := frame_ok hpre h16 (Kept.refl _)
  have hf := frR hm hwf hww (r := 0) rfl hl
  have hk := hm.kept hwf
  simp only [entryMem, Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨⟨hz, hst⟩, hret⟩, hrg⟩ := he
  have hW : ∀ o, o + 8 ≤ 1168 → word st.data.dmem (B0 m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (Env.ofMachine m [(B0 m, 1168)] vars ret) :=
    fun o ho => hm.word hwf (r := 0) (sz := 1168) (by rw [hrg]; rfl) rfl ho
  have hreg : ∀ o r, (o, r) ∈ ([(24, Reg64.r9), (72, .rsi), (88, .rdx), (208, .rcx), (296, .rdi), (1096, .rbx),
      (1104, .r12), (1112, .r13), (1120, .r14), (1128, .r15), (1136, .rbp)] : List (Nat × Reg64)) →
      word st.data.dmem (G m + BitVec.ofNat 64 (o - 16)) = m.regs.get64 r := fun o r hp => by
    have ho : 16 ≤ o ∧ o + 8 ≤ 1168 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
        ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    rw [G_off, Nat.sub_add_cancel ho.1, hW o ho.2, beq_iff_eq.mp (List.all_eq_true.mp hst (o, r) hp)]
    rfl
  have hxf : ∀ q, (∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2) → Xf SX m q :=
    fun q ⟨p, hp, h1, h2⟩ => by
      have := List.all_eq_true.mp hs p hp
      simp only [decide_eq_true_eq] at this
      exact xf_of_fr hpre h16 (by omega) (by omega)
  have hsame : ∀ q, live st.data.dmem q = live m.dmem q := MallocKit.live_eq hf fun j hj h => by
    have e : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := toNat_add_ofNat _ _ (by omega_only [g.b0, hj])
    obtain ⟨p, hp, h1, h2⟩ := h
    have := List.all_eq_true.mp hs p hp
    simp only [decide_eq_true_eq] at this
    rw [e] at h1 h2
    omega_only [h1, h2, this, g.hB, g.hW, g.sp, g.w0, g.wG, hj, h16]
  refine ⟨⟨⟨fun p hp => ?_, hm.df, hk⟩, fun p hp => ?_, hf.mono hxf, fun q _ => hsame q,
    fun r => Reg0Alloc.regInv_same r hsame hk⟩, fun l hl => ?_⟩
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hreg 1096 .rbx (by simp)
    · exact hreg 1104 .r12 (by simp)
    · exact hreg 1112 .r13 (by simp)
    · exact hreg 1120 .r14 (by simp)
    · exact hreg 1128 .r15 (by simp)
    · exact hreg 1136 .rbp (by simp)
    · show word st.data.dmem (G m + BitVec.ofNat 64 1128) = word m.dmem (rspOf m)
      rw [G_off, hW 1144 (by decide), hret]
      show (Env.ofMachine m [(B0 m, 1168)] vars ret).load 0 1144 8 = _
      rw [load_eq (r := 0) rfl hBm (by decide)]
      unfold B0
      rw [below_add]
  · simp only [etbl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hreg 24 .r9 (by simp)
    · exact hreg 72 .rsi (by simp)
    · exact hreg 88 .rdx (by simp)
    · exact hreg 208 .rcx (by simp)
    · exact hreg 296 .rdi (by simp)
  · unfold fw
    rw [G_off, show 336 + 8 * l + 16 = 352 + 8 * l by omega, hW _ (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp hz l (List.mem_range.mpr hl)), lane_zero]
    rfl

omit [XHost] [AllocModel] in
/-- A pointer into region 0 as a frame address. -/
theorem ptrG [Labels] {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} (o : Nat) :
    (Sym.ptr 0 ((o + 16 : Nat) : Int)).eval (Env.ofMachine m [(B0 m, 1168)] vars ret) = G m + BitVec.ofNat 64 o := by
  rw [eval_ptr (sz := 1168) rfl, G_off]

/-- **The entry**: the assert passes; the copy (no zero block) or the keccak loop's head. -/
theorem entry {SX k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hSX : 296 ≤ SX) : EntryOk SX k := by
  intro m hpre
  have g := geo hpre (by omega)
  have an := argN hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) (Kept.refl _)
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hrsp : rspOf m = B0 m + BitVec.ofNat 64 1144 := (below_add _ _).symm
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  let E := Env.ofMachine m [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 50)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E S0 m := by match_with using [S0] [hrsp] [hz0]
  have hc : m.regs.get64 .rcx = BitVec.ofNat 64 (argsOf m).rw := by rw [← an.rw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h8 : m.regs.get64 .r8 = BitVec.ofNat 64 (argsOf m).lw := by rw [← an.lw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have rw0 := an.rw0
  have rwl := an.rwl
  have lw8 := an.lw8
  have hzb : zbS.eval E = BitVec.ofNat 64 (argsOf m).zb :=
    zbS_eval E (show (m.regs.get64 .rcx).toNat ≤ (m.regs.get64 .r8).toNat by omega_only [an.rw, an.lw, rwl])
      (show 8 * (m.regs.get64 .r8).toNat < 2 ^ 64 by omega_only [an.lw, lw8])
  have hzc := zbc_eval E (show (m.regs.get64 .rcx).toNat ≤ (m.regs.get64 .r8).toNat by
    omega_only [an.rw, an.lw, rwl]) (show 8 * (m.regs.get64 .r8).toNat < 2 ^ 64 by omega_only [an.lw, lw8])
  have h14 : (Sym.bin .mul .W64 (.reg .rcx) (.lit 8)).eval E = BitVec.ofNat 64 (8 * (argsOf m).rw) := mul8_eval E _
  have h15 : (Sym.bin .mul .W64 (.reg .r8) (.lit 8)).eval E = BitVec.ofNat 64 (8 * (argsOf m).lw) := mul8_eval E _
  wc_open hp w0 hwf rfl hm [] as st1 hm1 hc1 hpc1
  · -- the assert: passes
    exfalso
    have h1 : (SBool.not (.cmp .ult .W64 (.bin .add .W64 (.reg .rcx) (.lit 18446744073709551615))
      (.reg .r8))).eval E = true := hc1.1
    rw [assert_ok E hc h8 rw0 rwl (by omega)] at h1
    exact absurd h1 (by decide)
  · -- no zero block: the copy
    ok_split w0_e1 with e1 ww1 rbx1 rdx1 rsi1 rdi1 rbp1 rsp1 r121 r131 r141 r151 ret1
    have hlt : 8 * (argsOf m).lw - 8 * (argsOf m).rw < 136 := by
      have h1 : (SBool.cmp .ult .W64 (.bin .sub .W64 (.bin .mul .W64 (.reg .r8) (.lit 8))
        (.bin .mul .W64 (.reg .rcx) (.lit 8))) (.lit 136)).eval E = true := hc1.1
      rw [hzc] at h1
      exact of_decide_eq_true h1
    have hzb0 : (argsOf m).zb = 0 := by unfold Args.zb; omega
    obtain ⟨hfx, hst⟩ := fx_entry hpre (by omega) hm1 hwf ww1 (by decide) (by decide) e1
    refine Eventually.mono (toH50 hmc hpre hSX hfx hpc1 ((reg_of hm1 rdi1).trans (ptrG 864))
      ((reg_of hm1 rsi1).trans (ptrG 336))
      ((reg_of hm1 rdx1).trans rfl) ((reg_of hm1 rsp1).trans (eval_ptr rfl 8)) ((reg_of hm1 r131).trans hzb)
      ((reg_of hm1 r141).trans h14) ((reg_of hm1 r151).trans h15) ((reg_of hm1 rbp1).trans rfl)
      ((reg_of hm1 rbx1).trans (ptrG 864)) ((reg_of hm1 r121).trans (ptrG 336)) ?_) fun _ h => .inr h
    unfold Args.hst
    rw [hzb0]
    exact hst
  · -- the keccak loop's head
    ok_split w0_e2 with e2 ww2 rbx2 rbp2 rsp2 r122 r132 r142 r152
    have hge : 136 ≤ 8 * (argsOf m).lw - 8 * (argsOf m).rw := by
      have h1 : (SBool.cmp .ult .W64 (.bin .sub .W64 (.bin .mul .W64 (.reg .r8) (.lit 8))
        (.bin .mul .W64 (.reg .rcx) (.lit 8))) (.lit 136)).eval E = false := hc1.1
      rw [hzc] at h1
      exact Nat.le_of_not_lt (of_decide_eq_false h1)
    have hzb1 : 0 < (argsOf m).zb := by unfold Args.zb; omega
    obtain ⟨hfx, hst⟩ := fx_entry hpre (by omega) hm1 hwf ww2 (by decide) (by decide) e2
    exact .done _ (.inl ⟨hpc1, hfx, ⟨(reg_of hm1 rsp2).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm),
      (reg_of hm1 r132).trans hzb,
      (reg_of hm1 r142).trans h14, (reg_of hm1 r152).trans h15, (reg_of hm1 rbp2).trans rfl⟩, hzb1,
      (reg_of hm1 rbx2).trans (ptrG 336), (reg_of hm1 r122).trans (by rw [hzb, Nat.sub_zero]), hst⟩)

end

end

end X86.Pilot.WhirCommit
