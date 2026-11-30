module

public import X86.Pilot.EqSumsS134
public meta import X86.Code.F.Multilinear_eq_sums
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: into the combine loop

`s142Ok`: walk `w142` (`rows ≤ hi.len()`: the skip of the loop refuted) to the head, block 0. `s152Ok`: walk `w152`
over block `b`'s header (its length `cols`, not zero) to the XOR loop's head, slot 0.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums
open X86.Pilot.NC39Model (xv)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **To the combine loop**: walk `w142`. -/
theorem s142Ok {D k : Nat} (hp : Placed code k) : S142 D k := by
  intro m hpre _ lo hi a s ps st hA
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm := frameM hs hA.fm.cf.kept
  have hal := hpre.al
  have e := fr_eq D
  have hn58 := hpre.n58
  let E := Env.ofMachine st.data [(B m, 336)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hBm] [hB, hW, hsp, hr8, e]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E EqSumsWalks.S142 st.data := by match_with using [EqSumsWalks.S142] [hrsp] [hB, hal, hsp, e]
  have hrl := rows_le m
  have hpw : 2 ^ nh m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by unfold nh lb; omega)
  have hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (rows m) := hA.rbx
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (2 ^ nh m) := hA.r12
  ok_split w142_ok with hcs0 hk0 hsp0 hmem0 hrg0 hk1 hbx1 hbp1 hsp1 hmem1 hrg1
  walk_open hp w142 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : (!(CmpOp.apply .ult .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .r12)) &&
      !(CmpOp.apply .eq .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .r12))) = true := hc1.1
    rw [hbx, h12, ultN] at h
    simp only [CmpOp.apply, low_W64, BitVec.toNat_ofNat, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at h
    rw [Nat.mod_eq_of_lt (by have := rows_pos m; omega : rows m < 2 ^ 64), Nat.mod_eq_of_lt hpw] at h
    exact h.2 (by rw [show rows m = 2 ^ nh m by omega])
  · have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem1
    have kr : ∀ q ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
        reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hk1 hq
    have l16 : E.load 0 16 8 = a :=
      (load_eq (r := 0) rfl hBm.1 (by decide)).trans (hA.w (16, a) (by simp [L134]))
    have hrbx : reg st1.data .rbx = sa a 0 := by
      refine (reg_of hm1 hbx1).trans ?_
      show E.load 0 16 8 = _
      rw [l16]
      unfold sa n64
      rw [Nat.mul_zero, add0]
    refine .done _ ⟨hpc1, ⟨(reg_of hm1 hsp1).trans (eval_ptr rfl 16), hA.fm.same hd hm1.df, hd ▸ hA.w,
      bk_pos m, hrbx, ?_, (kr .r12 (by simp)).trans hA.r12, (kr .r13 (by simp)).trans hA.r13,
      (kr .r14 (by simp)).trans hA.r14, (kr .r15 (by simp)).trans hA.r15, hd ▸ hA.tabs, hd ▸ hA.ab, hd ▸ hA.slots,
      hd ▸ hA.sb⟩, fun t ht => ?_⟩
    · refine (reg_of hm1 hbp1).trans ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (st.data.regs.get64 .rbp) = _
      rw [show st.data.regs.get64 .r13 = s from hA.r13, show st.data.regs.get64 .rbp = n64 (16 * cN m) from hA.rbp]
      simp only [BinOp.apply, low_W64, ext_W64]
    · rw [hd, hA.zero t ht]
      simp [sumAt, xv]

end

end

end X86.Pilot.EqSums
