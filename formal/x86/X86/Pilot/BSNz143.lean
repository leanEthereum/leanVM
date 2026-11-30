module

public import X86.Pilot.BSNzAllocKit

/-!
# `deferred::bytecode_sums`: the result's block

The walk `w143` (the width 1024 is nonzero, so its leaf to 189 is refuted; RBX the accumulator's capacity),
`__rust_alloc(16384, 8)` by `alloc_cut`: to `A150` (`nz143`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

variable [XHost] [AllocModel]

/-- **`__rust_alloc` of the result**: to `A150`. -/
theorem nz143 {k D : Nat} : Nz143 k D := fun ⟨hp, hc⟩ m hpre w a st h => by
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.rf.nf.cf.kept
  have hz := hpre.nz h.rf.nz
  have hnw : 0 < nW m := by have := hz.ps0; unfold nW; omega_only [this]
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) (Host.addrOf (k + 150)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.rf.nf.rsp
  have hm : Match E S143 st.data := by match_with using [S143] [hrsp, h.rbx] [hal]
  have hl16 : E.load 0 16 8 = BitVec.ofNat 64 1024 := (load_eq rfl (hBm.of_kept hk) (by decide)).trans h.hd.1
  have hcR : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r12) (.reg .r12)) (.lit 0)).eval E = true → False :=
    fun hc => by
      have hc' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .r12) (st.data.regs.get64 .r12))
        (BitVec.ofNat 64 0) = true := hc
      rw [andZ, h.r12, eqN] at hc'
      exact absurd hc' (by decide)
  ok_split w143_ok with c0kp c0bx c0sp c0mem c0rg c1kp c1bx c1si c1di c1sp c1ra c1ww c1rg
  walk_open hp w143 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exact (hcR hc1.1).elim
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hBn' := hBn
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) 8) :=
    hm1.sameOutside_range hwf c1ww (r := 0) (sz := 240) (lo := 8) (hi := 16) rfl (hBn'.mono (by decide)) (by decide)
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    X86.Cfg.CallFrame.walk1 h.rf.nf.cf hm1 hwf c1ww (r := 0) (sz := 240) rfl (ws_av8 m) rfl
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (reg_of hm1 c1sp).trans (eval_ptr rfl 8)
  have hdi1 : (reg st1.data .rdi).toNat = 16384 := by
    rw [show reg st1.data .rdi = _ from reg_of hm1 c1di]
    show (BinOp.apply .shl .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 4)).toNat = 16384
    rw [h.r12]
    decide +kernel
  refine alloc_cut hpre hc.ra h.rf.nf hk1 hf1 hcf1 hpc1 hsp1 hdi1 (reg_of hm1 c1si) (by decide)
    fun st2 hpc2 hcs2 aa => .done _ ⟨reg st2.data .rax, ?_⟩
  refine ⟨hpc2, ⟨aa.nf, h.rf.nz, h.rf.wts.alloc aa hnw, aa.blk a _ h.rf.bk (by decide), h.rf.apW,
    h.rf.av.alloc aa h.rf.bk, (aa.fw 72 (by decide) (by decide)).trans h.rf.w72⟩,
    ⟨aa.bk, aa.ap w _ h.rf.wts.bk (by omega_only [hnw]), aa.ap a _ h.rf.bk (by decide)⟩,
    rfl, ?_, ?_, ?_⟩
  · rw [hcs2 _ rfl, reg_of hm1 c1bx]; exact hl16
  · rw [hcs2 _ rfl, reg_all hm1 c1kp (by simp)]; exact h.r12
  · rw [hcs2 _ rfl, reg_all hm1 c1kp (by simp)]; exact h.r15

end

end X86.Pilot.BS
