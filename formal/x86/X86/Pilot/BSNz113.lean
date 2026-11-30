module

public import X86.Pilot.BSNzFreeKit

/-!
# `deferred::bytecode_sums`: a block's head

The walk `w113` over block `b`'s `Vec` at `bb + 24 b` (region 1): `min(1024, len)` is 1024, so the three leaves of an
empty block (to 133) is refuted (`m113_eval`); to the XOR loop's head at slot 0 (`I123`): `nz113`.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

/-- `min(r12, len)`: the XOR loop's slot count. -/
def m113 : Sym := .ite (.cmp .ult .W64 (.reg .r12) (.load 1 16 8)) (.reg .r12) (.load 1 16 8)

theorem m113_eval [Labels] (E : Env) (hr : E.regs .r12 = BitVec.ofNat 64 1024)
    (hl : E.load 1 16 8 = BitVec.ofNat 64 1024) : m113.eval E = BitVec.ofNat 64 1024 := by
  show (if CmpOp.apply .ult .W64 (E.regs .r12) (E.load 1 16 8) = true then E.regs .r12 else E.load 1 16 8) = _
  rw [hr, hl]
  split <;> rfl

variable [XHost] [AllocModel]

/-- **A block's head**: to `I123` at slot 0. -/
theorem nz113 {k D : Nat} : Nz113 k D := fun ⟨hp, _⟩ m hpre w bb sp a b st h => by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.xf.nf.cf.kept
  have hlt := h.lt
  have hz := hpre.nz h.xf.nz
  have hnb : 0 < 24 * nB m := by have := hz.ps0; unfold nB nW; omega_only [this]
  have hbn := h.xf.bk.fresh.1
  have pB := fresh_apart h.xf.bk.fresh hnb hBm (by decide) hBn
  unfold NoWrap at hbn
  unfold Apart at pB
  have e1 : (bb + BitVec.ofNat 64 (24 * b)).toNat = bb.toNat + 24 * b :=
    toNat_add_ofNat _ _ (by omega_only [hbn, hlt])
  obtain ⟨r1m, r1n⟩ := part_ok h.xf.bk.fresh.2.2.1 h.xf.bk.fresh.1 (Kept.refl _) (b := bb + BitVec.ofNat 64 (24 * b))
    (n := 24) (by omega_only [e1]) (by omega_only [e1, hlt])
  let E := Env.ofMachine st.data [(B m, 240), (bb + BitVec.ofNat 64 (24 * b), 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, ⟨r1m, r1n⟩, trivial⟩ (List.pairwise_pair.mpr (by
    show Apart (B m) 240 (bb + BitVec.ofNat 64 (24 * b)) 24
    unfold Apart; rw [e1]; omega_only [pB, hlt]))
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.xf.nf.rsp
  have hm : Match E S113 st.data := by
    match_with using [S113] [hrsp, h.xf.rbx, h.r14] [hal]
    all_goals (show st.data.regs.get64 .r14 = _
               rw [h.r14, Env.base_eq (b := bb + BitVec.ofNat 64 (24 * b)) (n := 24) rfl,
                 show BitVec.ofInt 64 0 = 0 from rfl]
               exact (BitVec.add_zero _).symm)
  have hl0 : E.load 1 0 8 = BitVec.ofNat 64 1024 := by
    rw [load_eq (r := 1) (off := 0) rfl (hwf.mapped 1 _ _ rfl) (by decide), BitVec.add_zero]
    exact h.sl.cap b (Nat.le_refl b) hlt
  have hl8 : E.load 1 8 8 = sp b := by
    rw [load_eq (r := 1) (off := 8) rfl (hwf.mapped 1 _ _ rfl) (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.sl.ptr b (Nat.le_refl b) hlt
  have hl16 : E.load 1 16 8 = BitVec.ofNat 64 1024 := by
    rw [load_eq (r := 1) (off := 16) rfl (hwf.mapped 1 _ _ rfl) (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.sl.len b (Nat.le_refl b) hlt
  have hcE : (SBool.cmp .eq .W64 (.bin .and .W64 m113 m113) (.lit 0)).eval E = true → False := fun hc => by
    have hc' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (m113.eval E) (m113.eval E)) (BitVec.ofNat 64 0) = true :=
      hc
    rw [andZ, m113_eval E h.xf.r12 hl16, eqN] at hc'
    exact absurd hc' (by decide)
  ok_split w113_ok with a0kp a0ax a0bx a0cx a0di a0sp a0mem a0rg c3kp c3ax c3bx c3cx c3dx c3di c3sp c3mem c3rg
  walk_open hp w113 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exact (hcE hc1.1).elim
  have hww : writesWithin w113.S1 [] = true := by rw [writesWithin, c3mem]; rfl
  have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
    (hm1.sameOutside_within hwf hww).mono fun _ ⟨_, hp', _⟩ => absurd hp' List.not_mem_nil
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hwd : ∀ a, word st1.data.dmem a = word st.data.dmem a := fun a => hf.word fun _ _ h => h
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_frame hpre (hf.mono fun _ h => h.elim)
  refine .done _ ⟨hpc1, ⟨⟨(reg_of hm1 c3sp).trans (eval_ptr rfl 16),
    X86.Cfg.CallFrame.walk1 h.xf.nf.cf hm1 hwf hww (r := 0) (sz := 240) rfl (ws_av m) rfl,
    (h.xf.nf.fr.trans hf).mono fun q hq => hq.elim id False.elim,
    fun q hq => (hl1 q).trans (h.xf.nf.lv q hq), (hwd _).trans h.xf.nf.out⟩, h.xf.nz,
    h.xf.wts.same hwd hk1 hl1, h.xf.bk.keep hk1 (hl1 _), h.xf.ap, h.xf.hd.same hwd,
    (hwd _).trans h.xf.w72,
    (reg_all hm1 c3kp (by simp)).trans h.xf.rbp, (reg_all hm1 c3kp (by simp)).trans h.xf.r12,
    (reg_all hm1 c3kp (by simp)).trans h.xf.r13, (reg_all hm1 c3kp (by simp)).trans h.xf.r15,
    (reg_of hm1 c3bx).trans (eval_ptr rfl 96)⟩, hlt, by decide, h.sl.same hwd hk1 hl1, h.acc.same hk1 hl1,
    fun t ht j hj => ?_, (reg_all hm1 c3kp (by simp)).trans h.r14, (reg_of hm1 c3ax).trans hl0, ?_,
    reg_of hm1 c3dx, (reg_of hm1 c3di).trans hl8⟩
  · simp only [Nat.not_lt_zero, ↓reduceIte]
    exact (hwd _).trans (h.av t ht j hj)
  · rw [reg_of hm1 c3cx]
    show BinOp.apply .shl .W64 (m113.eval E) (BitVec.ofNat 64 5) = _
    rw [m113_eval E h.xf.r12 hl16]
    decide +kernel

end

end X86.Pilot.BS
