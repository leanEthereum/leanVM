module

public import X86.Pilot.TransposeProgExit

/-!
# `Folded::transpose`: from the join to `dispatch`

From the join (`At49`): `w49` writes the closure and calls `dispatch`, whose contract (`DispatchSpec`, the bounded
family) runs the chunks; then `exitPart`.
-/

namespace X86.Pilot.TransposeProg

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.TransposeProgWalks X86.Pilot.TransposeDispatch
open X86.Code.F.Transpose
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **From the join**: the closure, `dispatch`, the result, the return. -/
theorem fromJ {D k : Nat} (hp : Placed code k) (hd : DispatchSpec D)
    (h32 : Spec (Labels.label taskL) NC32.Pre NC32.Post) {m : MachineData} (h : Pre D m) {p : BitVec 64}
    {st : MachineState} (hJ : At49 D k m p st) : Eventually (stepX) (Ret D m) st := by
  have hN := nums h
  have bN := hN.bN
  have zR := hN.zR
  have r8 := hN.r8
  have kN := hN.kN
  have sb := hN.sb
  have tb := hN.tb
  have ct := hN.ct
  unfold Z at zR kN
  obtain ⟨b0m, b0n, -, -, b0s⟩ := reg0 h
  have hk := hJ.cf.kept
  let E := Env.ofMachine st.data [(B0 m, 136)] (fun _ => 0) (Host.addrOf (k + 63)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S49 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hJ.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w49_ok with c_di c_si c_dx c_sp c_k c32 c40 c48 c56 c64 c72 c_ww c_rg
  refine walk_then hp w49 hwf (by walk_ret) hJ.pc hm ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
  have hW : ∀ o, o + 8 ≤ 136 → word st4.data.dmem (B0 m + BitVec.ofNat 64 o) =
      (loadSym w49.S0.mem 0 o 8).eval E := fun o ho ↦ hm4.word hwf (r := 0) (sz := 136) (by rw [c_rg]; rfl) rfl ho
  have hf4 : SameOutside st.data.dmem st4.data.dmem (InRange (B0 m) 80) := by
    have h' := hm4.sameOutside_range hwf c_ww (r := 0) (sz := 136) (lo := 0) (hi := 80) rfl (b0n.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hk4 : Kept st.data.dmem st4.data.dmem := hm4.kept hwf
  have hcf4 : CallFrame m (B0 m) (ws m) st4.data :=
    hJ.cf.walk hm4 hwf c_ww (r := 0) (sz := 136) rfl rfl fun q hq hne ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact absurd rfl hne
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st4.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq ↦ keepR hm4 c_k hq
  have b0s' := b0s
  have sg := h.sG
  have sw := h.sW
  have b0nw := b0n
  unfold Apart at b0s' sg sw
  unfold NoWrap at b0nw
  have bg := base_nw (self := ‹AllocModel›)
  unfold NoWrap at bg
  have hA4 : AtCall D m p st4.data := by
    refine ⟨(hm4.regs .rsp _ c_sp).trans (ptr0 rfl), (hm4.regs .rdi _ c_di).trans hJ.r12,
      (hm4.regs .rdx _ c_dx).trans (eval_ptr rfl 32), ?_, ?_, ?_, ?_, ?_, ?_, hcf4, fun h0 ↦ ?_, hJ.p8,
      fun q hq ↦ ?_, hm4.df.trans (hJ.cf.df.trans h.df)⟩
    · rw [hW 32 (by decide), c32]; exact eval_ptr rfl 16
    · rw [hW 40 (by decide), c40]; exact eval_ptr rfl 8
    · rw [hW 48 (by decide), c48]; exact hJ.rsi
    · rw [hW 56 (by decide), c56]; exact hJ.r15
    · rw [hW 64 (by decide), c64]; exact eval_ptr rfl 24
    · rw [hW 72 (by decide), c72]; exact hJ.rbp
    · obtain ⟨a, b, -⟩ := hJ.own h0
      exact ⟨a, b.1, b.2.1, b.2.2.1.of_kept hk4, b.2.2.2⟩
    · have hq' := inN sb hq
      refine (hf4 q fun hx ↦ ?_).trans (hJ.f q fun hx ↦ ?_)
      · have := inN (by omega) hx
        omega
      · rcases hx with hx | hx | hx
        · have := inN bg hx
          omega
        · have kw := h.wNw
          unfold NoWrap at kw
          have := inN (by omega) hx
          rw [kN] at this sw kw
          unfold Z at this sw kw
          omega_only [this, sw, hq', kw]
        · have := mapped_in h.sMap hq
          rw [hx] at this
          exact absurd this (by decide)
  have hcall : callOf st4.data = Labels.label taskL := by
    unfold callOf
    rw [show reg st4.data .rsi = _ from hm4.regs .rsi _ c_si]
    have hz := h.z32
    have e : (Sym.un .trunc .W32 (.label taskL)).eval E = (Labels.label taskL).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      show (UnOp.apply .trunc .W32 (Labels.label taskL).toBitVec).toNat = _
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
      omega
    rw [e]
    rfl
  have hV := vals h hA4
  have hWn : (stackWin (D + 320) st4.data).toNat = (B0 m).toNat - (D + 320) := by
    unfold stackWin; rw [hA4.rsp]; exact toNat_below (by omega)
  refine dispatch_step hd famB hcf4 hpc4 (preD h hA4 h32 hcall) (fun w hw j hj hx ↦ ?_)
    fun st5 hpc5 hsp5 hq5 hcf5 hcs5 ↦ ?_
  · have ho : 8 ≤ w.1 ∧ w.1 ≤ 128 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have hb : (B0 m + BitVec.ofNat 64 (w.1 + j)).toNat = (B0 m).toNat + (w.1 + j) :=
      toNat_add_ofNat _ _ (by omega_only [b0nw, ho, hj])
    rcases hx with hx | hx
    · obtain ⟨-, h2⟩ := outR h hA4 hx
      rw [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, hV.n, show 128 * chunks m = 16 * tot m by omega] at h2
      exact outNot hA4.own (mapped_in b0m (inRange_self b0n (by omega))) h2
    · change InRange (stackWin (D + 320) st4.data) (D + 320) _ at hx
      have hb1 : (B0 m).toNat + 128 = (rspOf m).toNat := by omega_only [bN, zR]
      have := inN (by rw [hWn]; omega_only [hb1, zR, r8]) hx
      rw [hWn, hb] at this
      have h1 := this.2
      omega_only [h1, hb1, zR, ho]
  · have hcsq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], calleeSaved q = true := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have r5 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st5.data q = reg st.data q := fun q hq ↦
      (hcs5 q (hcsq q hq)).trans (hkr q hq)
    exact exitPart hp h hJ hA4 hf4 hk4 hq5 hcf5 hpc5 (hsp5.trans (by rw [hA4.rsp]))
      ((r5 .rbx (by simp)).trans hJ.rbx) ((r5 .rbp (by simp)).trans hJ.rbp) ((r5 .r13 (by simp)).trans hJ.r13)
      ((r5 .r14 (by simp)).trans hJ.r14)

end

end

end X86.Pilot.TransposeProg
