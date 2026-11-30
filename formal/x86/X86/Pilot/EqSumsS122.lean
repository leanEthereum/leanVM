module

public import X86.Pilot.EqSumsS102
public import X86.Pilot.NC39AKit4
public meta import X86.Code.F.Multilinear_eq_sums
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: the sums zeroed, to the combine loop

`s122Ok`: walk `w122`, the null trap refuted, to 134. `s134Ok`: walk `w134` (`cols ≠ 0`, so the free-only path is
refuted) to `memset(s, 0, 16 cols)`, then `A142`. `s142Ok`: walk `w142` (`rows ≤ hi.len()`) to the combine loop's
head, block 0.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums
open X86.Pilot.NC39Model (xv)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The null check, the sums' capacity**: walk `w122` to 134. -/
theorem s122Ok {D k : Nat} (hp : Placed code k) : S122 D k := by
  intro m hpre lo hi a s ps st hA
  have hs := hpre.stk
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have hBm := frameM hs hA.fm.cf.kept
  have hal := hpre.al
  have e := fr_eq D
  let E := Env.ofMachine st.data [(B m, 336)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hBm] [hB, hW, hsp, hr8, e]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := hA.rsp
  have hm : Match E EqSumsWalks.S122 st.data := by match_with using [EqSumsWalks.S122] [hrsp] [hB, hal, hsp, e]
  have lw : ∀ o v, (o, v) ∈ L88 m lo hi a ++ [(16, a), (32, reg m .r8)] → o + 8 ≤ 336 → E.load 0 o 8 = v :=
    fun o v h ho => (load_eq (r := 0) rfl hBm.1 ho).trans (hA.w (o, v) h)
  ok_split w122_ok with hk0 hsp0 h150 hmem0 hrg0 hk1 hax1 hsp1 h131 h151 hl24 hww1 hrg1
  walk_open hp w122 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = true := hc1.1
    rw [show st.data.regs.get64 .rax = s from hA.rax] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    exact hA.sb.blk.ne h
  · have hfm1 := fm_walk hs hA.fm hm1 hwf hww1 rfl (by simp [wordsAvoid, ws]) (by decide) (by decide)
    obtain ⟨hf1, hlv1⟩ := walk_fr hs hm1 hwf hww1 rfl (by decide) (by decide)
    have hkm1 := hm1.kept hwf
    have hc0 := hpre.c0
    have hL0 := WordsAt.walk1 hA.w hm1 hwf hww1 (r := 0) (sz := 336) rfl
      (by simp [wordsAvoid, L88, L0, L28, L66, Lcl]) (by decide)
    have h24 : word st1.data.dmem (B m + BitVec.ofNat 64 24) = reg m .r8 := by
      rw [hm1.word hwf (r := 0) (sz := 336) (by rw [hrg1]; rfl) rfl (by decide), hl24]
      exact lw 32 _ (by simp) (by decide)
    have hL : WordsAt st1.data.dmem (B m) (L88 m lo hi a ++ L134 m a) := fun p hp' => by
      simp only [L134, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with h | rfl | rfl | rfl
      · exact hL0 p (List.mem_append_left _ h)
      · exact hL0 _ (by simp)
      · exact h24
      · exact hL0 _ (by simp)
    have kr : ∀ q ∈ [Reg64.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14],
        reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hk1 hq
    refine .done _ ⟨hpc1, (reg_of hm1 hsp1).trans (eval_ptr rfl 16), hfm1, hL,
      (reg_of hm1 hax1).trans (lw 16 a (by simp) (by decide)), (kr .rbx (by simp)).trans hA.rbx,
      (kr .rbp (by simp)).trans hA.rbp, (kr .r12 (by simp)).trans hA.r12, (reg_of hm1 h131).trans hA.rax,
      (kr .r14 (by simp)).trans hA.r14, (reg_of hm1 h151).trans (lw 32 _ (by simp) (by decide)),
      hA.tabs.keepX hf1 hkm1 (fun q _ => hlv1 q) (fun i hi => hA.tabs.lB.notW hs hi)
        (fun i hi => hA.tabs.hB.notW hs hi), hA.ab.keepX hkm1 (fun q _ => hlv1 q),
      hA.slots.keepX hf1 hkm1 (fun q _ => hlv1 q) (fun i hi => hA.ab.blk.notW hs hi)
        (fun b _ hb i hi => (hA.slots.blk b (Nat.zero_le _) hb).notW hs hi) hc0,
      hA.sb.keepX hkm1 (fun q _ => hlv1 q) hc0⟩

end

end

end X86.Pilot.EqSums
