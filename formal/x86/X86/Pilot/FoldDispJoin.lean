module

public import X86.Pilot.FoldDispExit

/-!
# `Lanes::fold`: from the join to `dispatch`, and the contract

From the join (`At63`): `w63` writes the closure and calls `dispatch`, whose contract (`DispatchSpec`, over
`FoldDispFam.famB`) runs the chunks; then `exitPart`. The contract `spec`.
-/

namespace X86.Pilot.FoldDisp

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldDispWalks X86.Pilot.FoldDispVal X86.Pilot.FoldDispFam
open X86.Pilot.TransposeProg (ofNatT mapped_in fresh_none inN)
open X86.Code.F.Fold
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **From the join**: the closure, `dispatch`, the result, the return. -/
theorem fromJ {D k : Nat} (hp : Placed code k) (hd : DispatchSpec D)
    (h33 : Spec (Labels.label taskL) NC33Model.Pre NC33Model.Post) {m : MachineData} (h : Pre D m) {p : BitVec 64}
    {st : MachineState} (hJ : At63 D k m p st) : Eventually (stepX) (Ret D m) st := by
  have hN := nums h
  have zR := hN.zR
  have r8 := hN.r8
  have kN := hN.kN
  have bL := hN.bLo
  have bH := hN.bHi
  have b32 := hN.b32
  have saN := hN.saN
  have tb := hN.tb
  have ct := hN.ct
  have lnb := hN.lnb
  have kN' : (K D m).toNat + Z D = (rspOf m).toNat := by rw [kN]; exact Nat.sub_add_cancel zR
  clear kN
  obtain ⟨b0m, b0n, -, -, -, -, -, -, -⟩ := reg0 h
  obtain ⟨sm, sn, -, -, -, -, -, -, -⟩ := regS h
  have b0nw := b0n
  have snw := sn
  unfold NoWrap at b0nw snw
  have hk := hJ.cfF.kept
  let E := Env.ofMachine st.data [(B m, 384)] (fun _ => 0) (Host.addrOf (k + 78)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S63 st.data := by
    have h0 : Match E (init [384] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hJ.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := B m) (n := 384) rfl]; omega)
  ok_split w63_ok with c_di c_si c_dx c_sp c_bx c_14 c_k c320 c328 c336 c344 c352 c_ww c_rg
  refine walk_then hp w63 hwf (by walk_ret) hJ.pc hm ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
  have hW : ∀ o, o + 8 ≤ 384 → word st4.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym w63.S0.mem 0 o 8).eval E := fun o ho ↦ hm4.word hwf (r := 0) (sz := 384) (by rw [c_rg]; rfl) rfl ho
  have hf4 : SameOutside st.data.dmem st4.data.dmem (InRange (B m + BitVec.ofNat 64 24) 336) :=
    hm4.sameOutside_range hwf c_ww (r := 0) (sz := 384) (lo := 24) (hi := 360) rfl (b0n.mono (by decide))
      (by decide)
  have hk4 : Kept st.data.dmem st4.data.dmem := hm4.kept hwf
  have hb24 : (B m + BitVec.ofNat 64 24).toNat = (B m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have cF4 : CallFrame m (B m) (wsB m) st4.data :=
    hJ.cfF.walk hm4 hwf c_ww (r := 0) (sz := 384) rfl rfl fun q hq hne ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact absurd rfl hne
  have cS4 : CallFrame m (SA m) (wsS m) st4.data := cf_keep hJ.cfS sn wsS_le hf4 (fun q hq hx ↦ by
    have := inN (by rw [hb24]; omega) hq
    have := (inRange_iff snw).mp hx
    rw [hb24] at *
    omega) hm4.df hk4
  have hkr : ∀ q ∈ [Reg64.r12, .r13, .r15, .rbp], st4.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq ↦ keepR hm4 c_k hq
  have bg := base_nw (self := ‹AllocModel›)
  unfold NoWrap at bg
  have hw := h.wNw
  unfold NoWrap at hw
  have hA4 : AtCall D m p st4.data := by
    refine ⟨(hm4.regs .rsp _ c_sp).trans (eval_ptr rfl 24), (hm4.regs .rdi _ c_di).trans hJ.r12,
      (hm4.regs .rdx _ c_dx).trans (eval_ptr rfl 320), ?_, ?_, ?_, ?_, ?_, cF4, fun h0 ↦ ?_, hJ.p8,
      fun q hq hb hK ↦ ?_, hm4.df.trans (hJ.cfF.df.trans h.df)⟩
    · rw [hW 320 (by decide), c320]; exact eval_ptr rfl 48
    · rw [hW 328 (by decide), c328]; exact hJ.r14
    · rw [hW 336 (by decide), c336]; exact eval_ptr rfl 64
    · rw [hW 344 (by decide), c344]; exact eval_ptr rfl 192
    · rw [hW 352 (by decide), c352]; exact hJ.rax
    · obtain ⟨a, b, -⟩ := hJ.own h0
      exact ⟨a, b.1, b.2.1, b.2.2.1.of_kept hk4, b.2.2.2⟩
    · refine (hf4 q fun hx ↦ hK ?_).trans (hJ.f q fun hx ↦ ?_)
      · have := inN (by rw [hb24]; omega) hx
        rw [hb24] at this
        refine (inRange_iff (x := K D m) (n := Z D) (by omega)).mpr ?_
        unfold Z at kN' zR ⊢
        lia
      · rcases hx with hx | hx | hx
        · exact hb hx
        · exact hK hx
        · rw [hx] at hq
          exact absurd hq (by decide)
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
  have hWn : (stackWin (D + 1376) st4.data).toNat + (D + 1376) = (B m).toNat + 24 := by
    have h24 : D + 1376 ≤ (B m + BitVec.ofNat 64 24).toNat := by rw [hb24]; unfold Z at zR; omega
    unfold stackWin
    rw [hA4.rsp, toNat_below h24, Nat.sub_add_cancel h24, hb24]
  refine dispatch_step hd famB cF4 hpc4 (preD h hA4 h33 hcall) (fun w hw' j hj hx ↦ ?_)
    fun st5 hpc5 hsp5 hq5 hcf5 hcs5 ↦ ?_
  · have ho := wsB_le w hw'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have hb : (B m + BitVec.ofNat 64 (w.1 + j)).toNat = (B m).toNat + (w.1 + j) :=
      toNat_add_ofNat _ _ (by omega)
    rcases hx with hx | hx
    · obtain ⟨-, h2⟩ := outR h hA4 hx
      rw [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, hV.n, show 128 * chunks m = 16 * tot m by omega] at h2
      exact outNot hA4.own (mapped_in b0m (DispatchKit.inRange_self b0n (by omega))) h2
    · change InRange (stackWin (D + 1376) st4.data) (D + 1376) _ at hx
      have := inN (by lia) hx
      rw [hb] at this
      lia
  · have hcsq : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp], calleeSaved q = true := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have r5 : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp], reg st5.data q = reg st4.data q := fun q hq ↦
      hcs5 q (hcsq q hq)
    have hbx : st5.data.regs.get64 .rbx = BitVec.ofNat 64 (ln m + 1) := by
      rw [show st5.data.regs.get64 .rbx = _ from r5 .rbx (by simp), show reg st4.data .rbx = _ from
        hm4.regs .rbx _ c_bx]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
      rw [show st.data.regs.get64 .rbx = _ from hJ.rbx, addN]
    exact exitPart hp h hJ hA4 hf4 hk4 cS4 hq5 hcf5 hpc5
      (hsp5.trans (by rw [hA4.rsp, BitVec.add_assoc]; rfl)) hbx
      ((r5 .r14 (by simp)).trans ((hm4.regs .r14 _ c_14).trans hJ.rax))
      ((r5 .r13 (by simp)).trans ((hkr .r13 (by simp)).trans hJ.r13))
      ((r5 .r15 (by simp)).trans ((hkr .r15 (by simp)).trans hJ.r15))
      ((r5 .rbp (by simp)).trans ((hkr .rbp (by simp)).trans hJ.rbp))

/-- **The contract**: placed anywhere, `Lanes::fold` with `Lanes::count`'s contract, `__rust_alloc`'s (a nonnull
block), `dispatch`'s (`DispatchSpec D`) and `New_call_33`'s at the task's label. -/
theorem spec {D k : Nat} (hp : Placed code k) (hc : Spec (Labels.label countL) LanesCount.Pre LanesCount.Post)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) (hd : DispatchSpec D)
    (h33 : Spec (Labels.label taskL) NC33Model.Pre NC33Model.Post) : Spec (Host.addrOf k) (Pre D) (Post D) :=
  fun _ h ↦ Eventually.bind (toA31 hp hc h) fun _ hA ↦
    Eventually.bind (toJoin hp hra h hA) fun _ ⟨_, hJ⟩ ↦ fromJ hp hd h33 h hJ

end

end

end X86.Pilot.FoldDisp
