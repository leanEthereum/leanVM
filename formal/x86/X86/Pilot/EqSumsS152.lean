module

public import X86.Pilot.EqSumsS142
public meta import X86.Code.F.Multilinear_eq_sums
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: a block's header

`s152Ok`: walk `w152` over block `b`'s header (its length `cols`, not zero: the three other paths refuted) to the XOR
loop's head, slot 0. `hdrEnv`: the walks' environment with the header as region 1.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums
open X86.Pilot.NC39Model (xv)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- Slot `b`'s header: mapped, not wrapping, apart from the frame. -/
theorem hdr_ok {D : Nat} {m : MachineData} (hpre : Pre D m) {d : DataMem} {lo hi a : BitVec 64}
    (hab : Ab m d lo hi a) {b : Nat} (hb : b < bk m) :
    Mapped d (sa a b) 24 ∧ NoWrap (sa a b) 24 ∧ (sa a b).toNat = a.toNat + 24 * b ∧
      ((sa a b).toNat + 24 ≤ (B m).toNat ∨ (B m).toNat + 336 ≤ (sa a b).toNat) := by
  have anw := hab.blk.fresh.1
  unfold NoWrap at anw
  have e1 : (sa a b).toNat = a.toNat + 24 * b := toNat_add_ofNat _ _ (by omega)
  have hF0 := frameM hpre.stk (Kept.refl m.dmem)
  have aB : Apart a (24 * bk m) (B m) 336 :=
    AllocZeroed.fresh_apart hab.blk.fresh (by have := bk_pos m; omega) hF0.1 (by decide) hF0.2
  unfold Apart at aB
  refine ⟨hab.blk.fresh.2.2.1.shift (by omega), by unfold NoWrap; rw [e1]; omega, e1, by rw [e1]; omega⟩

/-- **A block's header**: walk `w152` to slot 0. -/
theorem s152Ok {D k : Nat} (hp : Placed code k) : S152 D k := by
  intro m hpre lo hi a s ps b st hH
  have hL := hH.lp
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm := frameM hs hL.fm.cf.kept
  have hal := hpre.al
  have e := fr_eq D
  have hc0 := hpre.c0
  have hc16 := hpre.c16
  obtain ⟨hM, hN, hsn, hsB⟩ := hdr_ok hpre hL.ab hL.lt
  let E := Env.ofMachine st.data [(B m, 336), (sa a b, 24)] (fun _ => 0) (Host.addrOf (k + 180)).toBitVec
  have hwf : E.WF := by env_with [hBm, ⟨hM, hN⟩] [hB, hW, hsp, hr8, e, hsB]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hL.rsp
  have hm : Match E EqSumsWalks.S152 st.data := by
    match_with using [EqSumsWalks.S152] [hrsp] [hB, hal, hsp, e]
    show st.data.regs.get64 .rbx = _
    rw [Env.base_eq (b := sa a b) (n := 24) rfl, BitVec.ofInt_ofNat, add0]
    exact hL.rbx
  have l0 : E.load 1 0 8 = reg m .r8 := by
    rw [load_eq (r := 1) rfl hM (by decide), add0]
    exact hL.slots.cap b hL.lt
  have l8 : E.load 1 8 8 = ps b := (load_eq (r := 1) rfl hM (by decide)).trans (hL.slots.ptr b hL.lt)
  have l16 : E.load 1 16 8 = reg m .r8 := (load_eq (r := 1) rfl hM (by decide)).trans (hL.slots.len b hL.lt)
  have h0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.load 1 16 8) (E.load 1 16 8)) (BitVec.ofNat 64 0) =
      false := by
    rw [l16]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne]
    intro h
    have : cN m = 0 := by unfold cN; rw [h]; rfl
    omega
  ok_split w152_ok with hk0 hax0 hbx0 hcx0 hdi0 hsp0 hmem0 hrg0 hcs1 hk1 hax1 hcx1 hdi1 hsp1 hl8 hww1 hrg1 hcs2
    hk2 hax2 hcx2 hdx2 hdi2 hsp2 hmem2 hrg2
  walk_open hp w152 hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.load 1 16 8) (E.load 1 16 8)) (BitVec.ofNat 64 0) =
      true := hc1.2.2.1
    rw [h0] at h
    exact absurd h (by decide)
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.load 1 16 8) (E.load 1 16 8)) (BitVec.ofNat 64 0) =
      true := hc1.2.2.1
    rw [h0] at h
    exact absurd h (by decide)
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.load 1 16 8) (E.load 1 16 8)) (BitVec.ofNat 64 0) =
      true := hc1.2.1
    rw [h0] at h
    exact absurd h (by decide)
  · have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem2
    have cs : ∀ q, calleeSaved q = true → reg st1.data q = reg st.data q := fun q hq => reg_cs hm1 hcs2 hq
    refine .done _ ⟨hpc1, ⟨(reg_of hm1 hsp2).trans (eval_ptr rfl 16), hL.fm.same hd hm1.df, hd ▸ hL.w, hL.lt,
      (cs .rbx rfl).trans hL.rbx, (cs .rbp rfl).trans hL.rbp, (cs .r12 rfl).trans hL.r12,
      (cs .r13 rfl).trans hL.r13, (cs .r14 rfl).trans hL.r14, (cs .r15 rfl).trans hL.r15, hd ▸ hL.tabs, hd ▸ hL.ab,
      hd ▸ hL.slots, hd ▸ hL.sb⟩, hc0, (reg_of hm1 hax2).trans l0, ?_, (reg_of hm1 hdx2).trans rfl,
      (reg_of hm1 hdi2).trans l8, fun t ht => by rw [hd]; exact hH.sum t ht⟩
    refine (reg_of hm1 hcx2).trans ?_
    show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .shl .W64 (E.load 1 16 8) (BitVec.ofNat 64 4)) = _
    rw [l8, l16, show reg m .r8 = BitVec.ofNat 64 (cN m) from ofN _, shl4N]
    simp only [BinOp.apply, low_W64, ext_W64, n64]

end

end

end X86.Pilot.EqSums
