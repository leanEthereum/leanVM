module

public import X86.Pilot.BSNz88a
public import X86.Pilot.BSNzWalkKit

/-!
# `deferred::bytecode_sums`: `dispatch` of `combine_rows`' tasks

The walk `w88` (the null check of `bb`, the closure at 16, `dispatch(blocks, New_call_15, B + 16)`), what the caller
knows at the call (`AtC`), `dispatch`'s contract for allocating families over `famB` (`adispatch_step`, `apreB`), then
`after88`: every block's slots (`A104`): `nz88`.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc

@[expose] public section

variable [XHost] [AllocModel]

/-- **`dispatch` of `New_call_15`**: to `A104`. -/
theorem nz88 {k D : Nat} : Nz88 k D := fun hh m hpre w bb st h => by
  obtain ⟨hp, hc⟩ := hh
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.nf.cf.kept
  have hk0 : stack + 1248 ≤ Kw D + 224 := by unfold Kw; omega
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) (Host.addrOf (k + 104)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.nf.rsp
  have hm : Match E S88 st.data := by match_with using [S88] [hrsp] [hal]
  ok_split w88_ok with a0cs a0kp a0sp a0mem a0rg c1kp c1ax c1bx c1dx c1di c1bp c1sp c1ra c1o48 c1o40 c1o32
    c1o24 c1o16 c1ww c1rg
  walk_open hp w88 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = true := hc1.1
    rw [andZ, h.rax, eqN] at hc'
    exact h.bk.ne (BitVec.eq_of_toNat_eq (of_decide_eq_true hc'))
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hBn' := hBn
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) 48) :=
    hm1.sameOutside_range hwf c1ww (r := 0) (sz := 240) (lo := 8) (hi := 56) rfl (hBn'.mono (by decide)) (by decide)
  have e8 := fa0 hpre (o := 8) (by decide)
  have wn := hpre.wNw
  unfold NoWrap at wn
  have hfW : SameOutside st.data.dmem st1.data.dmem (InRange (W D m) (Kw D + 224)) := hf1.mono fun q hq => by
    rw [inRange_iff (by omega_only [wn]), hW]
    rw [inRange_iff (by rw [e8]; omega_only [h0, h1, hk0]), e8] at hq
    omega_only [hq, h0, hk0]
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_W hpre hfW
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    X86.Cfg.CallFrame.walk1 h.nf.cf hm1 hwf c1ww (r := 0) (sz := 240) rfl rfl rfl
  have fk : ∀ o, 56 ≤ o → o + 8 ≤ 240 →
      word st1.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o h1' h2' => by
    have e1 := fa0 hpre (o := o) (by omega)
    refine keepW hf1 (by omega_only [e1, h0, h1, h2', hk0]) fun q hq => ?_
    rw [inRange_iff (by rw [e8]; omega_only [h0, h1, hk0]), e8] at hq
    rw [e1]
    omega_only [hq, h1', h0, hk0]
  have wd : ∀ o, o + 8 ≤ 240 →
      word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w88.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 240) (by rw [c1rg]; rfl) rfl ho
  have hcl : WordsAt st1.data.dmem (B m) (cl88 m bb) := by
    intro p hp'
    simp only [cl88, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · exact (wd 16 (by decide)).trans (by rw [c1o16]; exact eval_ptr rfl 96)
    · exact (wd 24 (by decide)).trans (by rw [c1o24]; exact eval_ptr rfl 88)
    · exact (wd 32 (by decide)).trans (by rw [c1o32]; exact eval_ptr rfl 104)
    · exact (wd 40 (by decide)).trans (by rw [c1o40]; exact eval_ptr rfl 112)
    · exact (wd 48 (by decide)).trans (by rw [c1o48]; exact h.rax)
  have hwb := h.wts.bk
  have hz := hpre.nz h.nz
  have hnw0 : 0 < 16 * nW m := by have := hz.ps0; unfold nW; omega
  have hAt : AtC D m w bb st1.data := ⟨hcf1, (h.nf.fr.trans hfW).mono fun _ hq => hq.elim id .inl,
    fun q hq => (hl1 q).trans (h.nf.lv q hq), (fk 80 (by decide) (by decide)).trans h.nf.out, h.nz,
    ⟨⟨(fk 152 (by decide) (by decide)).trans h.wts.hd.1, (fk 160 (by decide) (by decide)).trans h.wts.hd.2.1,
      (fk 168 (by decide) (by decide)).trans h.wts.hd.2.2⟩, hwb.keep hk1 (hl1 _), fun i hi j hj =>
      (hwb.walkW hpre hnw0 hfW (i := 16 * i + 8 * j) (by omega)).trans (h.wts.val i hi j hj)⟩,
    WordsAt.walk1 h.clo hm1 hwf c1ww (r := 0) (sz := 240) rfl rfl rfl, hcl, h.bk.keep hk1 (hl1 _), h.ap,
    (reg_of hm1 c1sp).trans (eval_ptr rfl 8), (reg_of hm1 c1di).trans h.r15,
    (reg_of hm1 c1dx).trans (eval_ptr rfl 16)⟩
  have hrsi : w88.S1.reg .rsi = some (.un .trunc .W32 (.label X86.Code.F.New_call_15.sym)) := beq_iff_eq.mp w88_rsi
  have hcall : DispatchKit.callOf st1.data = Labels.label taskL := by
    unfold DispatchKit.callOf
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hrsi]
    have hz15 := hpre.z15
    have e1 : (Sym.un .trunc .W32 (.label X86.Code.F.New_call_15.sym)).eval E =
        (Labels.label X86.Code.F.New_call_15.sym).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      show (UnOp.apply .trunc .W32 (Labels.label X86.Code.F.New_call_15.sym).toBitVec).toNat = _
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
      omega
    rw [e1]
    rfl
  refine adispatch_step hc.dsp (famB m w bb) hcf1 hpc1 (apreB hpre hAt hc.task hcall) (ws88 hpre hAt)
    (wsM88 hpre hAt) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ⟨spJ st2.data bb,
      after88 hpre hAt hpc2 hsp2 hq hcf2 ?_ ?_ ?_⟩
  · rw [hcs2 .rbx rfl, reg_of hm1 c1bx]; exact eval_ptr rfl 96
  · rw [hcs2 .rbp rfl, reg_of hm1 c1bp]; exact h.rax
  · rw [hcs2 .r13 rfl, reg_all hm1 c1kp (by simp)]; exact h.r13

end

end X86.Pilot.BS
