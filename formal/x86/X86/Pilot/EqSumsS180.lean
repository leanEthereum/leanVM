module

public import X86.Pilot.EqSumsS152
public meta import X86.Code.F.Multilinear_eq_sums
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: the combine loop's next block

`s180Ok`: walk `w180` (`rbx += 24`) to the next block's head, or past the last block to 184 with the sums done
(`sumV`).
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums
open X86.Pilot.NC39Model (xv)

@[expose] public section

/-- The next header is the slots' end iff `b` is the last block. -/
theorem sa_end {a : BitVec 64} {b n : Nat} (hb : b < n) (hn : n ≤ 128) :
    sa a (b + 1) = a + n64 (24 * n) ↔ b + 1 = n := by
  unfold sa n64
  rw [BitVec.add_right_inj]
  constructor
  · intro h
    have h1 : 24 * (b + 1) < 2 ^ 64 := by omega_only [hb, hn]
    have h2 : 24 * n < 2 ^ 64 := by omega_only [hn]
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    omega_only [this]
  · intro h
    rw [h]

section
variable [XHost] [AllocModel]

/-- **The next block**: walk `w180`. -/
theorem s180Ok {D k : Nat} (hp : Placed code k) : S180 D k := by
  intro m hpre _ lo hi a s ps b st hA
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm := frameM hs hA.fm.cf.kept
  have hal := hpre.al
  have e := fr_eq D
  let E := Env.ofMachine st.data [(B m, 336)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hBm] [hB, hW, hsp, hr8, e]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E EqSumsWalks.S180 st.data := by match_with using [EqSumsWalks.S180] [hrsp] [hB, hal, hsp, e]
  have anw := hA.ab.blk.fresh.1
  unfold NoWrap at anw
  have hlt := hA.lt
  have hbk := bk_le m
  have hnext : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .rbx) = sa a (b + 1) := by
    rw [show st.data.regs.get64 .rbx = sa a b from hA.rbx]
    unfold sa n64
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have hend : (CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .rbx))
      (st.data.regs.get64 .r14) = true) ↔ b + 1 = bk m := by
    rw [hnext, show st.data.regs.get64 .r14 = a + n64 (24 * bk m) from hA.r14]
    simp only [CmpOp.apply, low_W64, beq_iff_eq]
    exact sa_end hlt hbk
  ok_split w180_ok with hk0 hbx0 hsp0 hmem0 hrg0
  walk_open hp w180 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have h1 : b + 1 = bk m := hend.mp hc1.1
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem0
    have kr : ∀ q ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
        reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hk0 hq
    refine .done _ (.inr ⟨hpc1, (reg_of hm1 hsp0).trans (eval_ptr rfl 16), ⟨hA.fm.same hd hm1.df,
      (kr .r13 (by simp)).trans hA.r13, (kr .r15 (by simp)).trans hA.r15, hd ▸ hA.tabs,
      fun _ => hd ▸ hA.sb.blk, fun _ => hA.sb.apLo, fun _ => hA.sb.apHi, fun t ht => ?_⟩, hd ▸ hA.w, hd ▸ hA.ab,
      fun _ => hA.sb.apA⟩)
    rw [hd, hA.sum t ht]
    simp only [sumAt, Nat.not_lt_zero, ↓reduceIte, sumV, h1]
  · have h1 : b + 1 ≠ bk m := fun h => by
      have := hend.mpr h
      have h2 : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .rbx))
        (st.data.regs.get64 .r14) = false := hc1.1
      rw [this] at h2
      exact absurd h2 (by decide)
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem0
    have kr : ∀ q ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
        reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hk0 hq
    refine .done _ (.inl ⟨hpc1, ⟨(reg_of hm1 hsp0).trans (eval_ptr rfl 16), hA.fm.same hd hm1.df, hd ▸ hA.w,
      by omega, (reg_of hm1 hbx0).trans hnext, (kr .rbp (by simp)).trans hA.rbp, (kr .r12 (by simp)).trans hA.r12,
      (kr .r13 (by simp)).trans hA.r13, (kr .r14 (by simp)).trans hA.r14, (kr .r15 (by simp)).trans hA.r15,
      hd ▸ hA.tabs, hd ▸ hA.ab, hd ▸ hA.slots, hd ▸ hA.sb⟩, fun t ht => by rw [hd]; exact hA.sum t ht⟩)

end

end

end X86.Pilot.EqSums
