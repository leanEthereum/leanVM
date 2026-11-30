module

public import X86.Pilot.EqSumsAlloc
public meta import X86.Code.F.Multilinear_eq_sums
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: the slots' block

`s81Ok`: walk `w81` and `malloc(24 blocks)`, the block `a` apart from `lo` and `hi`. `s84Ok`: walk `w84`, the null
trap refuted, the slots' capacity stored, to 88.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums

@[expose] public section

section
variable [AllocModel]

/-- A fresh block misses a table of frame words. -/
theorem fresh_offL {m : MachineData} {d d' : DataMem} {p : BitVec 64} {n : Nat} (hF : Fresh d d' p n)
    (hBm : Mapped d (B m) 336) {l : List (Nat × BitVec 64)} (hl : l.all (fun q => decide (q.1 + 8 ≤ 336)) = true) :
    ∀ q ∈ l, ∀ j < 8, ¬InRange p n (B m + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 j) := fun q hq _ hj =>
  fresh_off hF hBm (of_decide_eq_true (List.all_eq_true.mp hl q hq)) hj

end

section
variable [XHost] [AllocModel]

/-- **`malloc(24 blocks)`**: walk `w81` and the call. -/
theorem s81Ok {D k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) :
    S81 D k := by
  intro m hpre lo hi st hA
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm := frameM hs hA.fm.cf.kept
  have hal := hpre.al
  have e := fr_eq D
  let E := Env.ofMachine st.data [(B m, 336)] (fun _ => 0) (Host.addrOf (k + 84)).toBitVec
  have hwf : E.WF := by env_with [hBm] [hB, hW, hsp, hr8, e]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E EqSumsWalks.S81 st.data := by match_with using [EqSumsWalks.S81] [hrsp] [hB, hal, hsp, e]
  ok_split w81_ok with hcs hkp hdi hsp1 hl8 hww hrg
  walk_open hp w81 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hfm1 := fm_walk hs hA.fm hm1 hwf hww rfl (by simp [wordsAvoid, ws]) (by decide) (by decide)
  obtain ⟨hf1, hlv1⟩ := walk_fr hs hm1 hwf hww rfl (by decide) (by decide)
  have hW1 : WordsAt st1.data.dmem (B m) (L0 m ++ L28 m lo hi ++ L66 m) :=
    WordsAt.walk1 hA.w hm1 hwf hww (r := 0) (sz := 336) rfl (by simp [wordsAvoid, L0, L28, L66]) (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hfm1.cf.kept
  have hBm1 := frameM hs hk1
  have hbk := bk_le m
  have hbp := bk_pos m
  have hdi1 : (reg st1.data .rdi).toNat = 24 * bk m := by
    rw [show reg st1.data .rdi = st.data.regs.get64 .r14 from reg_of hm1 hdi,
      show st.data.regs.get64 .r14 = n64 (24 * bk m) from hA.r14, n64, BitVec.toNat_ofNat]
    omega
  have ht1 : Tabs m st1.data.dmem lo hi := hA.tabs.keepW hs hf1 (hm1.kept hwf) hlv1
  have hn : 0 < 24 * bk m := by omega
  have hpos : ∀ j, 0 < 16 * 2 ^ j := fun j => by have := Nat.two_pow_pos j; omega
  refine mallocCall hmal hpre hpc1 hfm1 ((reg_of hm1 hsp1).trans (eval_ptr rfl 8)) hdi1 hn
    fun st2 a hpc2 hsp2 hfm2 hcs2 hrax ha0 hal2 hF hX hlv hlvo hk2 => .done _ ⟨a, hpc2, hsp2, hfm2,
      frame_keep3 hs hk1 hX (by simp [L0, L28, L66]) (fresh_offL hF hBm1.1 (by simp [L0, L28, L66])) hW1, hrax,
      ?_, ?_, ?_, ?_, ht1.keepNew hs hF hn hX hk2 hlvo,
      ⟨⟨ha0, hal2, ⟨hF.1, fun j hj => none_of_kept hk1 (hF.2.1 j hj), hF.2.2.1, hF.2.2.2⟩, hlv⟩,
        Bk.apart hF hn ht1.lB (hpos _), Bk.apart hF hn ht1.hB (hpos _)⟩⟩
  · exact (hcs2 .rbx rfl).trans ((reg_cs hm1 hcs (q := .rbx) rfl).trans hA.rbx)
  · exact (hcs2 .r12 rfl).trans ((reg_cs hm1 hcs (q := .r12) rfl).trans hA.r12)
  · exact (hcs2 .r13 rfl).trans ((reg_cs hm1 hcs (q := .r13) rfl).trans hA.r13)
  · exact (hcs2 .r14 rfl).trans ((reg_cs hm1 hcs (q := .r14) rfl).trans hA.r14)

/-- **The null check, the slots' capacity**: walk `w84` to 88. -/
theorem s84Ok {D k : Nat} (hp : Placed code k) : S84 D k := by
  intro m hpre lo hi a st hA
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm := frameM hs hA.fm.cf.kept
  have hal := hpre.al
  have e := fr_eq D
  let E := Env.ofMachine st.data [(B m, 336)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hBm] [hB, hW, hsp, hr8, e]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E EqSumsWalks.S84 st.data := by match_with using [EqSumsWalks.S84] [hrsp] [hB, hal, hsp, e]
  ok_split w84_ok with hcs0 hkp0 hsp0 hmem0 hrg0 hkp1 hsp1 h151 hl40 hww1 hrg1
  walk_open hp w84 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = true := hc1.1
    rw [show st.data.regs.get64 .rax = a from hA.rax] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    exact hA.ab.blk.ne h
  · have hfm1 := fm_walk hs hA.fm hm1 hwf hww1 rfl (by simp [wordsAvoid, ws]) (by decide) (by decide)
    obtain ⟨hf1, hlv1⟩ := walk_fr hs hm1 hwf hww1 rfl (by decide) (by decide)
    have hW1 : WordsAt st1.data.dmem (B m) (L0 m ++ L28 m lo hi ++ L66 m) :=
      WordsAt.walk1 hA.w hm1 hwf hww1 (r := 0) (sz := 336) rfl (by simp [wordsAvoid, L0, L28, L66]) (by decide)
    have h40 : word st1.data.dmem (B m + BitVec.ofNat 64 40) = n64 (bk m) := by
      rw [hm1.word hwf (r := 0) (sz := 336) (by rw [hrg1]; rfl) rfl (by decide), hl40]
      exact hA.r13
    have kr : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14],
        reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hkp1 hq
    refine .done _ ⟨hpc1, (reg_of hm1 hsp1).trans (eval_ptr rfl 16), hfm1,
      WordsAt.append hW1 (fun p hp' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        subst hp'
        exact h40), (kr .rbx (by simp)).trans hA.rbx, (kr .r12 (by simp)).trans hA.r12,
      (kr .r13 (by simp)).trans hA.r13, (kr .r14 (by simp)).trans hA.r14,
      (reg_of hm1 h151).trans hA.rax, hA.tabs.keepW hs hf1 (hm1.kept hwf) hlv1,
      hA.ab.keepW (hm1.kept hwf) hlv1⟩

end

end

end X86.Pilot.EqSums
