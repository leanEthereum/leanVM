module

public import X86.Pilot.EqSumsS180
public meta import X86.Code.F.Multilinear_eq_sums
public meta import X86.Sym

/-!
# `multilinear::eq_sums` with no column

`vec![ZERO; 0]` allocates nothing: past `dispatch`, `w102` stores the dangling sums' vector (8) and reaches 134
(`s102Ok`). `z134Ok`: walk `w134` (`cols = 0`: `memset` skipped) to 181. `z181Ok`: walk `w181` (`rows ≤ hi.len()`)
to the skip loop's head, slot 0. `z221Ok`: walk `w221` over slot `b` (its capacity zero: the `free` refuted) to the
next slot, or past the last to 184 with nothing to sum.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **No column, `memset` skipped**: walk `w134`. -/
theorem z134Ok {D k : Nat} (hp : Placed code k) : Z134S D k := by
  intro m hpre lo hi a st hA
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm := frameM hs hA.fm.cf.kept
  have hal := hpre.al
  have e := fr_eq D
  let E := Env.ofMachine st.data [(B m, 336)] (fun _ => 0) (Host.addrOf (k + 142)).toBitVec
  have hwf : E.WF := by env_with [hBm] [hB, hW, hsp, hr8, e]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E EqSumsWalks.S134 st.data := by match_with using [EqSumsWalks.S134] [hrsp] [hB, hal, hsp, e]
  have hr15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 0 :=
    hA.r15.trans ((ofN _).trans (congrArg (BitVec.ofNat 64) hA.z))
  ok_split w134_ok with hk0 hsp0 h140 hmem0 hrg0 hk1 hdx1 hsi1 hdi1 hsp1 h141 hl8 hww1 hrg1
  walk_open hp w134 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem0
    have kr : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15],
        reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hk0 hq
    refine .done _ ⟨hpc1, hA.z, (reg_of hm1 hsp0).trans (eval_ptr rfl 16), hA.fm.same hd hm1.df, hd ▸ hA.w,
      (kr .rbx (by simp)).trans hA.rbx, (kr .r12 (by simp)).trans hA.r12, (kr .r13 (by simp)).trans hA.r13, ?_,
      (kr .r15 (by simp)).trans hA.r15, hd ▸ hA.tabs, hd ▸ hA.ab, hd ▸ hA.caps⟩
    refine (reg_of hm1 h140).trans ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .r14) = _
    rw [show st.data.regs.get64 .rax = a from hA.rax, show st.data.regs.get64 .r14 = n64 (24 * bk m) from hA.r14]
    simp only [BinOp.apply, low_W64, ext_W64]
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r15))
      (BitVec.ofNat 64 0) = false := hc1.1
    rw [hr15] at h
    exact absurd h (by decide)

/-- **No column, to the skip loop**: walk `w181`. -/
theorem z181Ok {D k : Nat} (hp : Placed code k) : Z181S D k := by
  intro m hpre lo hi a st hA
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm := frameM hs hA.fm.cf.kept
  have hal := hpre.al
  have e := fr_eq D
  have hn58 := hpre.n58
  let E := Env.ofMachine st.data [(B m, 336)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hBm] [hB, hW, hsp, hr8, e]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E EqSumsWalks.S181 st.data := by match_with using [EqSumsWalks.S181] [hrsp] [hB, hal, hsp, e]
  have hrl := rows_le m
  have hpw : 2 ^ nh m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by unfold nh lb; omega)
  have hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (rows m) := hA.rbx
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (2 ^ nh m) := hA.r12
  ok_split w181_ok with hk0 hbx0 hsp0 hmem0 hrg0 hcs1 hk1 hsp1 hmem1 hrg1
  walk_open hp w181 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem0
    have kr : ∀ q ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
        reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hk0 hq
    have l16 : E.load 0 16 8 = a :=
      (load_eq (r := 0) rfl hBm.1 (by decide)).trans (hA.w (16, a) (by simp [L134]))
    have hrbx : reg st1.data .rbx = sa a 0 := by
      refine (reg_of hm1 hbx0).trans ?_
      show E.load 0 16 8 = _
      rw [l16]
      unfold sa n64
      rw [Nat.mul_zero, add0]
    exact .done _ ⟨hpc1, hA.z, bk_pos m, (reg_of hm1 hsp0).trans (eval_ptr rfl 16), hA.fm.same hd hm1.df,
      hd ▸ hA.w, hrbx, (kr .r13 (by simp)).trans hA.r13, (kr .r14 (by simp)).trans hA.r14,
      (kr .r15 (by simp)).trans hA.r15, hd ▸ hA.tabs, hd ▸ hA.ab, hd ▸ hA.caps⟩
  · exfalso
    have h : (CmpOp.apply .ult .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .r12) ||
      CmpOp.apply .eq .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .r12)) = false := hc1.1
    rw [hbx, h12, ultN] at h
    simp only [CmpOp.apply, low_W64, BitVec.toNat_ofNat, Bool.or_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne] at h
    rw [Nat.mod_eq_of_lt (by have := rows_pos m; omega : rows m < 2 ^ 64), Nat.mod_eq_of_lt hpw] at h
    exact h.2 (by rw [show rows m = 2 ^ nh m by omega])

/-- **No column, slot `b` skipped**: walk `w221` (its capacity zero, the `free` refuted). -/
theorem z221Ok {D k : Nat} (hp : Placed code k) : Z221S D k := by
  intro m hpre lo hi a b st hA
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm := frameM hs hA.fm.cf.kept
  have hal := hpre.al
  have e := fr_eq D
  obtain ⟨hM, hN, -, hsB⟩ := hdr_ok hpre hA.ab hA.lt
  have hM16 : Mapped st.data.dmem (sa a b) 16 := hM.mono (by decide)
  have hN16 : NoWrap (sa a b) 16 := hN.mono (by decide)
  let E := Env.ofMachine st.data [(B m, 336), (sa a b, 16)] (fun _ => 0) (Host.addrOf (k + 226)).toBitVec
  have hwf : E.WF := by env_with [hBm, ⟨hM16, hN16⟩] [hB, hW, hsp, hr8, e, hsB]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E EqSumsWalks.S221 st.data := by
    match_with using [EqSumsWalks.S221] [hrsp] [hB, hal, hsp, e]
    show st.data.regs.get64 .rbx = _
    rw [Env.base_eq (b := sa a b) (n := 16) rfl, BitVec.ofInt_ofNat, add0]
    exact hA.rbx
  have l0 : E.load 1 0 8 = BitVec.ofNat 64 0 := by
    rw [load_eq (r := 1) rfl hM16 (by decide), add0]
    exact (hA.caps b hA.lt).trans ((ofN _).trans (congrArg (BitVec.ofNat 64) hA.z))
  have z0 : ¬0 < cN m := by rw [hA.z]; exact Nat.lt_irrefl 0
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
  ok_split w221_ok with hk0 hbx0 hsp0 hmem0 hrg0 hcs1 hk1 hdi1 hsp1 hra1 hww1 hrg1
  walk_open hp w221 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have h1 : b + 1 = bk m := hend.mp hc1.1
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem0
    have kr : ∀ q ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
        reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hk0 hq
    exact .done _ (.inr ⟨hpc1, (reg_of hm1 hsp0).trans (eval_ptr rfl 16), ⟨hA.fm.same hd hm1.df,
      (kr .r13 (by simp)).trans hA.r13, (kr .r15 (by simp)).trans hA.r15, hd ▸ hA.tabs, fun h => absurd h z0,
      fun h => absurd h z0, fun h => absurd h z0, fun t ht => absurd (Nat.lt_of_le_of_lt (Nat.zero_le t) ht) z0⟩,
      hd ▸ hA.w, hd ▸ hA.ab, fun h => absurd h z0⟩)
  · have h1 : b + 1 ≠ bk m := fun h => by
      have := hend.mpr h
      have h2 : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .rbx))
        (st.data.regs.get64 .r14) = false := hc1.1
      rw [this] at h2
      exact absurd h2 (by decide)
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem0
    have kr : ∀ q ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
        reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hk0 hq
    exact .done _ (.inl ⟨hpc1, hA.z, by omega, (reg_of hm1 hsp0).trans (eval_ptr rfl 16), hA.fm.same hd hm1.df,
      hd ▸ hA.w, (reg_of hm1 hbx0).trans hnext, (kr .r13 (by simp)).trans hA.r13, (kr .r14 (by simp)).trans hA.r14,
      (kr .r15 (by simp)).trans hA.r15, hd ▸ hA.tabs, hd ▸ hA.ab, hd ▸ hA.caps⟩)
  · exfalso
    have h : CmpOp.apply .eq .W64 (E.load 1 0 8) (BitVec.ofNat 64 0) = false := hc1.1
    rw [l0] at h
    exact absurd h (by decide)

end

end

end X86.Pilot.EqSums
