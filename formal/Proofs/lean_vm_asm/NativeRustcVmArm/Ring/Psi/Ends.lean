module

public import NativeRustcVmArm.Ring.Psi.Steps

namespace NativeRustcVmArm.Ring.Psi

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring

public section

variable [Host] {m0 : MachineData}

theorem stepEntry (hp : RingPsiPre m0)
    (hs : Spec (Labels.label Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {i : Nat} (hk : Vm.RingPsi.b0.IsInfixAt Host.prog i) {R : MachineState → Prop}
    (cont : ∀ m', Mid m0 m' → NativeRustcVm.EWAt m'.dmem (val m0) (power m0 0) →
      NativeRustcVm.EWAt m'.dmem (tmp m0) (term m0 0) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (i+Vm.RingPsi.b0.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf i⟩ := by
  have hwf : (env0 m0).WF := Env.wf_of ⟨fb_ok hp, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (env0 m0) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hp.1 (by decide : 112 ≤ ringPsiStack) (by native_decide), trivial⟩
      (by change m0.regs.SP.toBitVec = fb m0 + BitVec.ofNat 64 112; exact base_add_eq.symm)
      trivial trivial trivial trivial
  refine exec_then hk run_b0 hwf hm fun st hm' hpc ↦ ?_
  have hf : PFr m0 st.data := Fr.ofPrologue (stack_le hp) (by native_decide) hm' hwf rfl (by native_decide)
    slots_le (by native_decide) (fun r hr ↦ by
      rcases (show r = .X28 ∨ r = .X29 by simpa [keep] using hr) with rfl | rfl <;> rfl)
  have ho : st.data.regs.X0.toBitVec = tmp m0 := rptr hm' (r := .X0) (v := .ptr 0 8) rfl
  have h1 : st.data.regs.X1.toBitVec = src m0 := rptr hm' (r := .X1) (v := .reg .X2) rfl
  have h2 : st.data.regs.X2.toBitVec = val m0 := rptr hm' (r := .X2) (v := .reg .X1) rfl
  have va : Readable st.data (val m0) 24 ∧ OffStack st.data (val m0) 24 ewMulStack := by
    simpa using ext_arg hp hf hp.2.2.1.1 hp.2.2.1.2 (o := 0) (n := 24) (by native_decide)
      (by decide : 112 + ewMulStack ≤ ringPsiStack) (by native_decide)
  have ga : Readable st.data (src m0) 24 ∧ OffStack st.data (src m0) 24 ewMulStack := by
    simpa using ext_arg hp hf (M := 192) hp.2.2.2.1.1 hp.2.2.2.1.2 (o := 0) (n := 24) (by native_decide)
      (by decide : 112 + ewMulStack ≤ ringPsiStack) (by native_decide)
  have hv : NativeRustcVm.EWAt st.data.dmem (val m0) (power m0 0) := by
    refine NativeRustcVm.BytesAt.of_sameOutside (NativeRustcVm.ewAt_of_mapped hp.2.2.1.1.1)
      (hm'.sameOutside hwf) fun j hj hw ↦ ?_
    rw [NativeRustcVm.length_ewBytes] at hj
    obtain ⟨w, hw, b, N, he, hlo, hhi⟩ := hw
    have hw' : ∀ w ∈ slots.reverse.map (fun p ↦ (⟨0, p.1, 8, .reg p.2⟩ : Write)),
        w.r = 0 ∧ w.off + w.n ≤ 112 := by native_decide
    obtain ⟨hr, hle⟩ := hw' _ hw
    rw [hr] at he
    cases he
    exact outs_off hp (NativeRustcVm.inRange_add hj (by native_decide))
      ((Sym.inRange_iff (fb_ok hp).2).2 ⟨by omega, by omega⟩)
  have hg : NativeRustcVm.EWAt st.data.dmem (src m0) (gE m0 0) := by
    simpa using g_at hp hf (j := 0) (by native_decide)
  refine callMul hp hs hf hpc ho h2 (h1 ▸ hg) (h2 ▸ hv) (h1 ▸ ga) (h2 ▸ va) fun m' hf' hq hv' hcs ↦ ?_
  have hr19 := reg hm' (r := .X19) (v := .reg .X0) rfl
  have hr20 := reg hm' (r := .X20) (v := .reg .X1) rfl
  have hr21 := reg hm' (r := .X21) (v := .reg .X2) rfl
  exact cont m' ⟨hf', (hcs _ rfl).trans hr19, (hcs _ rfl).trans hr20, (hcs _ rfl).trans hr21⟩ hv' hq

/-- The epilogue stores all three limbs and restores the original return address. -/
theorem stepExit (hp : RingPsiPre m0) {i : Nat} (hk : Vm.RingPsi.b16.IsInfixAt Host.prog i)
    {m : MachineData} (hf : PFr m0 m) (h19 : m.regs.getXReg .X19 = m0.regs.X0)
    (h21 : m.regs.getXReg .X21 = (ringPsi (vOf m0) (arr m0 m0.regs.X2 ringWidth)).c0)
    (h22 : m.regs.getXReg .X22 = (ringPsi (vOf m0) (arr m0 m0.regs.X2 ringWidth)).c1)
    (h23 : m.regs.getXReg .X23 = (ringPsi (vOf m0) (arr m0 m0.regs.X2 ringWidth)).c2) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RingPsiPost m0 st.data)
      ⟨m, Host.addrOf i⟩ := by
  have hwf : (envX m0 m).WF := Env.wf_of
    ⟨fb_wf hp hf, ⟨fun i hi ↦ hf.kept _ (hp.2.1.1.1 i hi), hp.2.1.1.2⟩, trivial⟩
    (List.pairwise_pair.mpr (apart_fb hp hp.2.1.2).symm)
  have hm : Match (envX m0 m) exitS m :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hp.1 (by decide : 112 ≤ ringPsiStack) (by native_decide),
      rfl, fun h ↦ False.elim (by contradiction), trivial⟩
      (by simpa [Sym.eval] using hf.sp) ⟨by simp [Sym.eval, h19], trivial⟩ trivial trivial trivial
  refine exec_then hk run_b16 hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨hr, hs⟩ := hf.exit hm' hwf (by native_decide)
  refine .done _ ⟨hpc.trans hr, ?_, ?_, hs⟩
  · have he := KeccakGkr.Match.ewAt_write hm' (r := 1) (o := 0) (b := dst m0) (sz := 24) rfl (by native_decide)
      (v0 := .reg .X21) (v1 := .reg .X22) (v2 := .reg .X23)
      (fun i hi ↦ by interval_cases i <;> rfl)
      (fun i hi ↦ by interval_cases i <;> rfl)
      (fun i hi ↦ by interval_cases i <;> rfl)
    simpa [Sym.eval, h21, h22, h23] using he
  · intro q hq
    rw [hm'.get?_mem0 hwf ?_]
    · exact hf.same q (fun h ↦ hq (h.elim (fun h ↦ .inr (.inr h)) (fun h ↦ .inr (.inl h))))
    ·
      rintro ⟨w, hw, b, sz, hb, h1, h2⟩
      have hw' : ∀ w ∈ ([⟨1, 0, 8, .reg .X21⟩, ⟨1, 16, 8, .reg .X23⟩,
          ⟨1, 8, 8, .reg .X22⟩] : List Write), w.r = 1 ∧ w.off + w.n ≤ 24 := by native_decide
      obtain ⟨hw1, hw2⟩ := hw' _ hw
      rw [hw1] at hb
      change some (dst m0, 24) = some (b, sz) at hb
      cases hb
      have hnw : NoWrap (dst m0) 24 := hp.2.1.1.2
      exact hq (.inl ((Sym.inRange_iff hnw).2 ⟨by omega, by omega⟩))

end

end NativeRustcVmArm.Ring.Psi
