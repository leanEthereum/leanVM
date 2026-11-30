module

public import X86.Pilot.BSZero2

/-!
# `deferred::bytecode_sums`: the zero point's branch, to the copy's head

`z169`: walk `w169` (RCX the block's first element plus 8, RAX `1024`, RDX zero), to `A177 0`. `ZFix` through a walk
that writes nothing (`ZFix.walk0`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

variable [XHost] [AllocModel]

/-- **`ZFix` through a walk that writes nothing**, with the frame as region 0, RSP at 16, R12, R13, R15 kept. -/
theorem ZFix.walk0 {D : Nat} {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st1 : MachineState} (h : ZFix D m d)
    (hm : Match (Env.ofMachine d R vars ret) S st1.data) (hwf : (Env.ofMachine d R vars ret).WF)
    (hr : R[0]? = some (B m, 240)) (hmem : S.mem = []) {qs : List Reg64} (hk : keeps S qs = true)
    (h12 : Reg64.r12 ∈ qs) (h13 : Reg64.r13 ∈ qs) (h15 : Reg64.r15 ∈ qs) (hsp : S.reg .rsp = some (.ptr 0 16)) :
    ZFix D m st1.data := by
  have hww : writesWithin S [] = true := by rw [writesWithin, hmem]; rfl
  have hf : SameOutside d.dmem st1.data.dmem (fun _ => False) :=
    (hm.sameOutside_within hwf hww).mono fun _ ⟨_, hp, _⟩ => absurd hp List.not_mem_nil
  refine ⟨(reg_of hm hsp).trans (eval_ptr hr 16), X86.Cfg.CallFrame.walk1 h.cf hm hwf hww hr (ws_av m) rfl,
    (h.fr.trans hf).mono fun q hq => hq.elim id False.elim, fun q hq => ?_, (reg_all hm hk h12).trans h.r12,
    (reg_all hm hk h13).trans h.r13, (reg_all hm hk h15).trans h.r15⟩
  rw [live_eq hf (fun _ _ h => h) q]
  exact h.lv q hq

/-- **To the copy's head.** -/
theorem z169 {k D : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre D m) {p : BitVec 64}
    (st : MachineState) (h : A169 k D m p st) : Eventually stepX (A177 k D m p 0) st := by
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.zf.cf.kept
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.zf.rsp
  have hr14 := h.r14
  have hm : Match E S169 st.data := by match_with using [S169] [hrsp, hr14] [hal]
  ok_split w169_ok with a0kp a0ax a0cx a0dx a0sp a0r14 a0mem a0rg
  have l32 : E.load 0 32 8 = 0 := (load_eq (r := 0) (off := 32) rfl (hBm.of_kept hk) (by decide)).trans h.hd.2.2
  have l24 : E.load 0 24 8 = p := (load_eq (r := 0) (off := 24) rfl (hBm.of_kept hk) (by decide)).trans h.hd.2.1
  walk_open hp w169 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hww : writesWithin w169.S0 [] = true := by rw [writesWithin, a0mem]; rfl
  have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
    (hm1.sameOutside_within hwf hww).mono fun _ ⟨_, hp, _⟩ => absurd hp List.not_mem_nil
  have hk1 := hm1.kept hwf
  refine .done _ ⟨hpc1, h.zf.walk0 hm1 hwf rfl a0mem a0kp (by simp) (by simp) (by simp) a0sp,
    ⟨h.bk.ne, ⟨h.bk.fresh.1, h.bk.fresh.2.1, h.bk.fresh.2.2.1.of_kept hk1, h.bk.fresh.2.2.2⟩,
      by rw [live_eq hf (fun _ _ h => h)]; exact h.bk.lv⟩,
    ⟨by rw [hf.word (fun _ _ h => h)]; exact h.hd.1, by rw [hf.word (fun _ _ h => h)]; exact h.hd.2.1,
      by rw [hf.word (fun _ _ h => h)]; exact h.hd.2.2⟩, by decide, fun s hs => absurd hs (Nat.not_lt_zero _),
    ?_, ?_, ?_, (reg_of hm1 a0r14).trans (eval_ptr rfl 16), h.z⟩
  · rw [reg_of hm1 a0ax]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (E.load 0 32 8) = _
    rw [l32, h.rbx]
    rfl
  · rw [reg_of hm1 a0cx]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64
      (BinOp.apply .shl .W64 (E.load 0 32 8) (BitVec.ofNat 64 4)) (E.load 0 24 8)) = _
    rw [l32, l24]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show (0 : BitVec 64) <<< shiftCount Width.W64 (BitVec.ofNat 64 4) = 0 by decide]
    show (8#64 : BitVec 64) + (0#64 + p) = p + 8#64
    rw [BitVec.zero_add, BitVec.add_comm]
  · rw [reg_of hm1 a0dx]
    rfl

end

end X86.Pilot.BS
