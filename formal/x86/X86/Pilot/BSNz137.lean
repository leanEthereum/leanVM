module

public import X86.Pilot.BSNzFreeKit

/-!
# `deferred::bytecode_sums`: the next block, or `free(bb)`

The walk `w137` (`r14 + 24` against `bb + 24 blocks`): to the next block's head (`L113`), or after the last block
`free(bb)` by `free_cut`, the accumulator holding `accB m` (`A143`): `nz137`.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

/-- The blocks loop's step: `24 + (bb + 24 b)`. -/
theorem r24 (bb : BitVec 64) (b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 24) (bb + BitVec.ofNat 64 (24 * b)) =
      bb + BitVec.ofNat 64 (24 * (b + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add_one]

/-- The blocks loop's test: `24 + (bb + 24 b)` against `bb + 24 n`. -/
theorem c24 {bb : BitVec 64} {b n : Nat} (hn : bb.toNat + 24 * n ≤ 2 ^ 64) (hb : b < n) :
    CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (bb + BitVec.ofNat 64 (24 * b)))
      (bb + BitVec.ofNat 64 (24 * n)) = decide (b + 1 = n) := by
  rw [r24, eqN]
  apply decide_eq_decide.mpr
  rw [BitVec.toNat_inj, BitVec.add_right_inj, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega_only [hn, hb]), Nat.mod_eq_of_lt (by omega_only [hn, hb])]
  omega_only []

variable [XHost] [AllocModel]

/-- **The next block, or `free(bb)`**: to `L113` at `b + 1` or `A143`. -/
theorem nz137 {k D : Nat} : Nz137 k D := fun ⟨hp, hc⟩ m hpre w bb sp a b st h => by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.xf.nf.cf.kept
  have hk0 : stack + 1248 ≤ Kw D + 224 := by unfold Kw; omega
  have hz := hpre.nz h.xf.nz
  have hnb : 0 < nB m := by have := hz.ps0; unfold nB nW; omega_only [this]
  have hnw : 0 < nW m := by have := hz.ps0; unfold nW; omega_only [this]
  have hbn := h.xf.bk.fresh.1
  unfold NoWrap at hbn
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) (Host.addrOf (k + 143)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.xf.nf.rsp
  have hm : Match E S137 st.data := by match_with using [S137] [hrsp, h.xf.rbx] [hal]
  ok_split w137_ok with c0kp c0bx c0sp c0r14 c0mem c0rg c1kp c1bx c1di c1sp c1r14 c1ra c1ww c1rg
  walk_open hp w137 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hcd : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .r14))
        (st.data.regs.get64 .r13))) = true := hc1.1
    rw [h.r14, h.xf.r13, c24 hbn h.lt] at hcd
    have hlt : b + 1 < nB m := by have := h.lt; simp at hcd; omega
    have hww : writesWithin w137.S0 [] = true := by rw [writesWithin, c0mem]; rfl
    have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf hww).mono fun _ ⟨_, hp', _⟩ => absurd hp' List.not_mem_nil
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hwd : ∀ a, word st1.data.dmem a = word st.data.dmem a := fun a => hf.word fun _ _ h => h
    have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_frame hpre (hf.mono fun _ h => h.elim)
    refine .done _ (.inl ⟨hpc1, ⟨⟨(reg_of hm1 c0sp).trans (eval_ptr rfl 16),
      X86.Cfg.CallFrame.walk1 h.xf.nf.cf hm1 hwf hww (r := 0) (sz := 240) rfl (ws_av m) rfl,
      (h.xf.nf.fr.trans hf).mono fun q hq => hq.elim id False.elim,
      fun q hq => (hl1 q).trans (h.xf.nf.lv q hq), (hwd _).trans h.xf.nf.out⟩, h.xf.nz,
      h.xf.wts.same hwd hk1 hl1, h.xf.bk.keep hk1 (hl1 _), h.xf.ap, h.xf.hd.same hwd,
      (hwd _).trans h.xf.w72,
      (reg_all hm1 c0kp (by simp)).trans h.xf.rbp, (reg_all hm1 c0kp (by simp)).trans h.xf.r12,
      (reg_all hm1 c0kp (by simp)).trans h.xf.r13, (reg_all hm1 c0kp (by simp)).trans h.xf.r15,
      (reg_of hm1 c0bx).trans (eval_ptr rfl 96)⟩, hlt, h.sl.same hwd hk1 hl1, h.acc.same hk1 hl1,
      fun t ht j hj => (hwd _).trans (h.av t ht j hj), ?_⟩)
    rw [reg_of hm1 c0r14]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .r14) = _
    rw [h.r14, r24]
  · have hcd : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .r14))
        (st.data.regs.get64 .r13))) = false := hc1.1
    rw [h.r14, h.xf.r13, c24 hbn h.lt] at hcd
    have hlast : b + 1 = nB m := by simp at hcd; exact hcd
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) 8) :=
      hm1.sameOutside_range hwf c1ww (r := 0) (sz := 240) (lo := 8) (hi := 16) rfl (hBn.mono (by decide)) (by decide)
    have hcf1 : CallFrame m (B m) (ws m) st1.data :=
      X86.Cfg.CallFrame.walk1 h.xf.nf.cf hm1 hwf c1ww (r := 0) (sz := 240) rfl (ws_av8 m) rfl
    have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (reg_of hm1 c1sp).trans (eval_ptr rfl 8)
    have hdi1 : reg st1.data .rdi = bb := (reg_of hm1 c1di).trans h.xf.rbp
    refine free_cut hpre hc.fr h.xf.nf hk1 hf1 hcf1 hpc1 hsp1 hdi1 h.xf.bk (by omega_only [hnb])
      fun st2 hpc2 hcs2 fa => .done _ (.inr ?_)
    refine ⟨hpc2, ⟨fa.nf, h.xf.nz, h.xf.wts.free fa hnw h.xf.ap.symm,
      fa.blk a _ h.acc.bk (by decide) h.acc.apB, h.acc.apW, fun t ht j hj => ?_,
      (fa.fw 72 (by decide) (by decide)).trans h.xf.w72⟩,
      h.xf.hd.fw fa.fw (by decide) (by decide), ?_, ?_, ?_⟩
    · rw [h.av.free fa h.acc.bk h.acc.apB t ht j hj]
      unfold accP accB
      rw [hlast]
    · rw [hcs2 _ rfl, reg_all hm1 c1kp (by simp)]; exact h.xf.r12
    · rw [hcs2 _ rfl, reg_all hm1 c1kp (by simp)]; exact h.xf.r15
    · rw [hcs2 _ rfl, reg_of hm1 c1bx]; exact eval_ptr rfl 96

end

end X86.Pilot.BS
