module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.MultilinearEvalByOfMultilinearEval.Names
public import NativeRustcVmArm.Whir.FinalLevel.Core
public import NativeRustcVmArm.KeccakGkr.Common

/-! The terminal call evaluates the residual polynomial on the sumcheck tail. Its product
with the accumulated weight must match all three limbs of the claim. -/

namespace NativeRustcVmArm.Whir.FinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVmArm.Vm.FinalLevel
open NativeRustcVm (EWAt EWsAt WordAt)
open NativeRustcVmArm.Transcript (load_ofMachine wordAt_write)

public section

abbrev pointAddr (m0 : MachineData) := off (pA m0) 32
abbrev tailAddr (m0 : MachineData) (w : WhirStateW) := off (pointAddr m0) (24 * w.alphas.size)

/-- The suffix's data after assembling the point. In particular, the tail is a slice of the
original point in the workspace, not of the rotated stack buffer. -/
structure FinalData [Labels] (a : NativeRustcVm.Region) (m0 m : MachineData) (w : WhirStateW)
    (folded tail : Array EW) (claim : EW) (s5 : TState) : Prop where
  fr : FFr m0 m
  x19 : m.regs.X19 = m0.regs.X5
  x20 : m.regs.X20.toNat = 2 ^ mu m0
  x23 : m.regs.X23.toBitVec = tailAddr m0 w
  x28 : m.regs.X28 = claim.c0
  x27 : m.regs.X27 = claim.c1
  size : folded.size = 2 ^ mu m0
  tail_size : tail.size = mu m0
  fold : EWsAt m.dmem (loc m0 32) folded.toList
  point : EWsAt m.dmem (pointAddr m0) (w.alphas ++ tail).toList
  ptr : WordAt m.dmem (loc m0 16) (UInt64.ofBitVec (pointAddr m0))
  claimHigh : WordAt m.dmem (loc m0 24) claim.c2
  ts : TStateAt m.dmem (tA m0) a s5

/-- The registers kept through the entire suffix. -/
@[expose] def finalRegs : List XReg := [.X19, .X20, .X23, .X27, .X28]

theorem FinalData.saved [Labels] {a m0 m m' w folded tail claim s5}
    (h : FinalData a m0 m w folded tail claim s5) (hf : FFr m0 m')
    (hk : ∀ r ∈ finalRegs, m'.regs.getXReg r = m.regs.getXReg r)
    (hfold : EWsAt m'.dmem (loc m0 32) folded.toList)
    (hpoint : EWsAt m'.dmem (pointAddr m0) (w.alphas ++ tail).toList)
    (hptr : WordAt m'.dmem (loc m0 16) (UInt64.ofBitVec (pointAddr m0)))
    (hclaim : WordAt m'.dmem (loc m0 24) claim.c2) (hts : TStateAt m'.dmem (tA m0) a s5) :
    FinalData a m0 m' w folded tail claim s5 := by
  refine ⟨hf, ?_, ?_, ?_, ?_, ?_, h.size, h.tail_size, hfold, hpoint, hptr, hclaim, hts⟩
  · exact (hk .X19 (by simp [finalRegs])).trans h.x19
  · exact (congrArg UInt64.toNat (hk .X20 (by simp [finalRegs]))).trans h.x20
  · exact (congrArg UInt64.toBitVec (hk .X23 (by simp [finalRegs]))).trans h.x23
  · exact (hk .X28 (by simp [finalRegs])).trans h.x28
  · exact (hk .X27 (by simp [finalRegs])).trans h.x27

theorem FinalData.tail_at [Labels] {a m0 m w folded tail claim s5}
    (h : FinalData a m0 m w folded tail claim s5) : EWsAt m.dmem (tailAddr m0 w) tail.toList := by
  have ht := NativeRustcVm.EWsAt.drop h.point w.alphas.size
  rw [Array.toList_append, ← Array.length_toList (xs := w.alphas), List.drop_left] at ht
  rw [Array.length_toList] at ht
  exact ht

theorem slice_eq {m : MachineData} {u n : UInt64} {x : BitVec 64} {xs : Array EW}
    (hu : u.toBitVec = x) (hn : n.toNat = xs.size) (h : EWsAt m.dmem x xs.toList) :
    slice m u n = xs := by
  unfold slice
  rw [hu, hn, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt h, Array.toArray_toList]

/-- Copy the three writes of a stack block into an extension-word relation. -/
theorem frame_ew [Labels] {m0 m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (fenv m0 m rs) S m') {o : Nat} {e : EW} (hle : o + 24 ≤ 2256)
    {v0 v1 v2 : Sym}
    (h0 : ∀ i < 8, findWrite 0 (o + i) S.mem = some (v0, i))
    (h1 : ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (v1, i))
    (h2 : ∀ i < 8, findWrite 0 (o + 16 + i) S.mem = some (v2, i))
    (e0 : v0.eval (fenv m0 m rs) = e.c0.toBitVec) (e1 : v1.eval (fenv m0 m rs) = e.c1.toBitVec)
    (e2 : v2.eval (fenv m0 m rs) = e.c2.toBitVec) : EWAt m'.dmem (loc m0 o) e := by
  have hw := KeccakGkr.Match.ewAt_write hm (r := 0) rfl hle h0 h1 h2
  rw [e0, e1, e2, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at hw
  exact hw

theorem frame_load_ew [Labels] {m0 m : MachineData} {rs : List (BitVec 64 × Nat)} {o : Nat} {e : EW}
    (h : EWAt m.dmem (loc m0 o) e) :
    (fenv m0 m rs).load 0 o 8 = e.c0.toBitVec ∧ (fenv m0 m rs).load 0 (o + 8) 8 = e.c1.toBitVec ∧
      (fenv m0 m rs).load 0 (o + 16) 8 = e.c2.toBitVec :=
  KeccakGkr.load_ew (env := fenv m0 m rs) (r := 0) (o := o) h

/-- Cast a callee's indirect result footprint to the frame range at the call site. -/
theorem wordCall {m0 m m' : MachineData} {N o : Nat}
    (h : Changes m m' N (loc m0 o) 24) : SameOutside m.dmem m'.dmem (fun q ↦
      InRange (stackBelow m N) N q ∨ InRange (loc m0 o) 24 q ∨ outs m0 q) :=
  NativeRustcVm.SameOutside.mono h fun _ hq ↦ hq.elim (fun h ↦ .inr (.inl h)) .inl

/-- Cast a callee's indirect `Option<EW>` footprint to the frame range. -/
theorem optCall {m0 m m' : MachineData} {N o : Nat}
    (h : ChangesIn m m' N [⟨loc m0 o, 32⟩]) : SameOutside m.dmem m'.dmem (fun q ↦
      InRange (stackBelow m N) N q ∨ InRange (loc m0 o) 32 q ∨ outs m0 q) := by
  refine NativeRustcVm.SameOutside.mono h fun q hq ↦ hq.elim ?_ .inl
  rintro ⟨r, hr, hR⟩
  simp only [List.mem_singleton] at hr
  subst r
  exact .inr (.inl hR)

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {level : LeanVM.Parameters.Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {w : WhirStateW} {m0 : MachineData} {k : Nat}

/-- Stack-only writes of a suffix block stay below the saved slots. -/
theorem Ctx.suffix_stk (c : Ctx a s0 level ba b w m0) {m m' : MachineData} {rs : List (BitVec 64 × Nat)}
    {S : SState} (hm : Match (fenv m0 m rs) S m') (hwf : (fenv m0 m rs).WF)
    (hwr : ∀ v ∈ S.mem, v.r = 0 ∧ v.off + v.n ≤ 2160) :
    SameOutside m.dmem m'.dmem (Ctx.Stk m0) :=
  c.blk_stk hm hwf (fun v hv ↦ ⟨(hwr v hv).1, (hwr v hv).2.trans (by decide : 2160 ≤ frameBytes)⟩)

omit [Host] in
theorem word_same {d d' : DataMem} {p : BitVec 64} {v : UInt64}
    (h : WordAt d p v) (hs : NativeRustcVm.Layout.Same d d' p 8) : WordAt d' p v :=
  NativeRustcVm.Layout.BytesAt.of_same h hs (by rw [NativeRustcVm.length_wordBytes])

omit [Host] in
theorem ew_same {d d' : DataMem} {p : BitVec 64} {v : EW}
    (h : EWAt d p v) (hs : NativeRustcVm.Layout.Same d d' p 24) : EWAt d' p v :=
  ewAt_same h hs (Nat.le_refl _)

private theorem compare (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    {st : MachineState} {s5 : TState} {prod claim : EW}
    (hpc : st.pc = Host.addrOf (k + b39Offset)) (hf : FFr m0 st.data)
    (h28 : st.data.regs.X28 = claim.c0) (h27 : st.data.regs.X27 = claim.c1)
    (hcl : WordAt st.data.dmem (loc m0 24) claim.c2)
    (hprod : EWAt st.data.dmem (loc m0 2136) prod)
    (hts : TStateAt st.data.dmem (tA m0) a s5)
    (hrun : runF s0 level b w m0 = (require (prod == claim)).run s5) :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  rw [run_require, ew_beq] at hrun
  have quit : ∀ (st' : MachineState), st'.pc = Host.addrOf (k + b43Offset) → FFr m0 st'.data →
      st'.data.regs.X0 = 0 → (prod == claim) = false →
      Eventually (step1 Host.exe) (Goal a s0 level b w m0) st' := by
    intro st' hp' hf' hx hc
    have hn : runF s0 level b w m0 = none := by
      rw [ew_beq] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrun
      exact hrun
    exact exit3 hp c hp' hf' (by rw [hn]; exact hx) (by simp [hn, NextAt])
  refine c.fblock hp b39_in_code (by simp [b39]) run_b39 rfl rfl hpc hf fun u hu hpu hfu hdu hku ↦ ?_
  obtain ⟨ l0, _, _⟩ := frame_load_ew (rs := []) hprod
  simp only [PcOk] at hpu
  sym_simp at hpu
  have r28 : (fenv m0 st.data []).regs .X28 = claim.c0.toBitVec := congrArg UInt64.toBitVec h28
  rw [l0, r28] at hpu
  have hb := Arrays.pc_ne hpu
  by_cases he0 : prod.c0 = claim.c0
  · have hpc' := (hb.2 (congrArg UInt64.toBitVec he0)).trans (by rw [Nat.add_assoc, b39_next])
    refine c.fblock hp b40_in_code (by simp [b40]) run_b40 rfl rfl hpc' hfu fun v hv hpv hfv hdv hkv ↦ ?_
    have hp_u : EWAt u.data.dmem (loc m0 2136) prod := hdu ▸ hprod
    obtain ⟨_, l1, _⟩ := frame_load_ew (rs := []) hp_u
    have r27 : (fenv m0 u.data []).regs .X27 = claim.c1.toBitVec :=
      congrArg UInt64.toBitVec ((hku .X27 rfl).trans h27)
    simp only [PcOk] at hpv
    sym_simp at hpv
    rw [l1, r27] at hpv
    have hb' := Arrays.pc_ne hpv
    by_cases he1 : prod.c1 = claim.c1
    · have hpc'' := (hb'.2 (congrArg UInt64.toBitVec he1)).trans (by rw [Nat.add_assoc, b40_next])
      refine c.fblock hp b41_in_code (by simp [b41]) run_b41 rfl rfl hpc'' hfv fun t ht hpt hft hdt _ ↦ ?_
      have hp_v : EWAt v.data.dmem (loc m0 2136) prod := hdv ▸ hp_u
      obtain ⟨_, _, l2⟩ := frame_load_ew (rs := []) hp_v
      have lc : (fenv m0 v.data []).load 0 24 8 = claim.c2.toBitVec :=
        load_ofMachine (r := 0) (o := 24) rfl (hdv ▸ hdu ▸ hcl)
      have htest : t.data.regs.X0 = okWord (prod.c2 == claim.c2) := by
        apply UInt64.toBitVec_inj.mp
        change (t.data.regs.getXReg .X0).toBitVec = _
        rw [reg_val ht (r := .X0)
          (v := .ite (.not (.cmp .eq .W64 (.load 0 2152 8) (.load 0 24 8))) (.lit 0) (.lit 1)) rfl]
        sym_simp
        rw [l2, lc]
        by_cases he2 : prod.c2 = claim.c2 <;> simp [he2, okWord, UInt64.toBitVec_inj]
      have htstate : TStateAt t.data.dmem (tA m0) a s5 := hdt ▸ hdv ▸ hdu ▸ hts
      simp only [he0, he1, beq_self_eq_true, Bool.true_and] at hrun
      exact exit3 hp c (hpt.trans (hp.label label_26_at)) hft
        (by rw [hrun, htest]; cases prod.c2 == claim.c2 <;> rfl)
        (by rw [hrun]; intro x s' hs; split at hs <;> cases hs; exact htstate)
    · exact quit v ((hb'.1 (fun h ↦ he1 (UInt64.toBitVec_inj.mp h))).trans (hp.label label_26_at)) hfv
        ((hkv .X0 rfl).trans (reg_of hu (r := .X0) (v := .lit 0) rfl rfl)) (by simp [ew_beq, he1])
  · exact quit u ((hb.1 (fun h ↦ he0 (UInt64.toBitVec_inj.mp h))).trans (hp.label label_26_at)) hfu
      (reg_of hu (r := .X0) (v := .lit 0) rfl rfl) (by simp [ew_beq, he0])

/-- Evaluate the residual MLE and compare the weighted value with the sumcheck claim. -/
theorem finish (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hmle : Spec (Labels.label NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost)
    {st : MachineState} {folded tail : Array EW} {s5 : TState} {weight claim : EW}
    (hpc : st.pc = Host.addrOf (k + b37Offset)) (h : FinalData a m0 st.data w folded tail claim s5)
    (hlow : st.data.regs.X22 = weight.c0)
    (hmid : WordAt st.data.dmem (loc m0 2088) weight.c1)
    (hhigh : WordAt st.data.dmem (loc m0 2096) weight.c2)
    (hrun : runF s0 level b w m0 = (require (weight * multilinearEval folded tail == claim)).run s5) :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  have hwf := c.fwf h.fr
  have hm := c.fmatch h.fr
  refine exec_at (inf hp b37_in_code (by simp [b37])) run_b37 hwf hpc hm fun u hu hpu ↦ ?_
  have hwr : ∀ v ∈ (after b37 fS).mem, v.r = 0 ∧ v.off + v.n ≤ 2160 := by native_decide
  have hu' : Match (fenv m0 st.data []) (after b37 fS) u.data := after_eq run_b37 ▸ hu
  have hfu := c.fr_block h.fr hm hu' hwf rfl hwr
  have hle : 2256 + mleStack ≤ finalLevelStack := by native_decide
  have l0 : u.data.regs.X0.toBitVec = loc m0 2104 := reg_val hu (r := .X0) (v := .ptr 0 2104) rfl
  have l13 : u.data.regs.X1 = u.data.regs.X3 := by
    exact (reg_of hu (r := .X1) (v := .reg .X20) rfl rfl).trans
      (reg_of hu (r := .X3) (v := .reg .X20) rfl rfl).symm
  have l2 : u.data.regs.X2.toBitVec = loc m0 32 := reg_val hu (r := .X2) (v := .ptr 0 32) rfl
  have l3 : u.data.regs.X3.toNat = folded.size := by
    exact (congrArg UInt64.toNat (reg_of hu (r := .X3) (v := .reg .X20) rfl rfl)).trans (h.x20.trans h.size.symm)
  have l4 : u.data.regs.X4.toBitVec = tailAddr m0 w :=
    (reg_val hu (r := .X4) (v := .reg .X23) rfl).trans h.x23
  have l5 : u.data.regs.X5.toNat = mu m0 := by
    exact (congrArg UInt64.toNat (reg_of hu (r := .X5) (v := .reg .X19) rfl rfl)).trans
      (congrArg UInt64.toNat h.x19)
  have bnd := c.foldedCap
  have hpointIn : WhirIn m0 (tailAddr m0 w) (24 * mu m0) finalLevelStack := by
    have hcap : w.alphas.size + mu m0 ≤ 30 := c.alphas
    rw [show tailAddr m0 w = pA m0 + BitVec.ofNat 64 (32 + 24 * w.alphas.size) from
      NativeRustcVm.addr_add_add _ _ _]
    exact WhirLevels.whirIn_sub c.pIn (Nat.le_trans (show 32 + 24 * w.alphas.size + 24 * mu m0 ≤ 752 by omega) (by native_decide))
  have hstk := c.suffix_stk hu' hwf hwr
  have hfu_fold : EWsAt u.data.dmem (loc m0 32) folded.toList :=
    NativeRustcVm.Layout.BytesAt.of_same h.fold (Ctx.same_block hu' hwf (o := 32) (len := 768) (by native_decide) (by native_decide))
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.size]; omega)
  have hfu_tail : EWsAt u.data.dmem (tailAddr m0 w) tail.toList :=
    NativeRustcVm.Layout.BytesAt.of_same h.tail_at (c.same_in hstk hpointIn)
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.tail_size])
  have hpre : MleOfMultilinearEvalPre u.data := by
    refine ⟨c.stackOk' hfu hle, l13, l5.trans_le c.mu5, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold SliceOk
      rw [l2, l3, h.size]
      exact c.locIn hfu hle (by change 32 + 24 * 2 ^ mu m0 ≤ 2256; omega)
    · unfold SliceOk
      rw [l4, l5]
      exact c.whirIn' hfu hle hpointIn
    · rw [l0]; exact (c.locIn hfu hle (by native_decide)).1
    · rw [l0]; exact (c.locIn hfu hle (by native_decide)).2
    · rw [l0, l2, l3, h.size]
      exact NativeRustcVm.Apart.symm (c.apart_locs (by omega) (by native_decide))
    · rw [l0, l4, l5]
      exact NativeRustcVm.Apart.symm (c.apart_loc hpointIn (by native_decide))
  have hpu' : PcOk (fenv m0 st.data []) (.call NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      (Host.addrOf (k + b38Offset)) u := by
    simpa only [← b37_next, ← Nat.add_assoc] using hpu
  have effect : ∀ m', MleOfMultilinearEvalPost u.data m' →
      SameOutside u.data.dmem m'.dmem (fun q ↦ InRange (stackBelow u.data mleStack) mleStack q ∨
        InRange (loc m0 2104) 24 q ∨ outs m0 q) := fun _ hq ↦ wordCall (l0 ▸ hq.2.1)
  refine c.call hfu (lo := 2104) (n := 24) hle (by native_decide) hmle hpu' hpre
    (fun m' hq ↦ ⟨effect m' hq, hq.2.2⟩) fun v hfv hv hkv ↦ ?_
  have hval : EWAt v.dmem (loc m0 2104) (multilinearEval folded tail) := by
    have hv' := hv.1
    rw [l0, slice_eq l2 l3 hfu_fold, slice_eq l4 (l5.trans h.tail_size.symm) hfu_tail] at hv'
    exact hv'
  have hu_weight : EWAt u.data.dmem (loc m0 2080) weight := by
    have h0 := wordAt_write hu' (r := 0) (o := 2080) rfl (by decide : 2080 + 8 ≤ 2256)
      (v := .reg .X22) (by native_decide)
    change WordAt u.data.dmem (loc m0 2080) st.data.regs.X22 at h0
    rw [hlow] at h0
    rw [NativeRustcVm.ewAt_iff, show loc m0 2080 + 8#64 = loc m0 2088 from loc_off m0 2080 8,
      show loc m0 2080 + 16#64 = loc m0 2096 from loc_off m0 2080 16]
    exact ⟨h0, word_same hmid (Ctx.same_block hu' hwf (by native_decide) (by native_decide)),
      word_same hhigh (Ctx.same_block hu' hwf (by native_decide) (by native_decide))⟩
  have v_weight : EWAt v.dmem (loc m0 2080) weight :=
    ew_same hu_weight
      (c.same_call hfu hle (effect v hv) (o := 2080) (len := 24) (by native_decide) (by native_decide) (by native_decide))
  have u_claim : WordAt u.data.dmem (loc m0 24) claim.c2 :=
    word_same h.claimHigh (Ctx.same_block hu' hwf (by native_decide) (by native_decide))
  have v_claim : WordAt v.dmem (loc m0 24) claim.c2 :=
    word_same u_claim
      (c.same_call hfu hle (effect v hv) (o := 24) (len := 8) (by native_decide) (by native_decide) (by native_decide))
  have v_ts := c.ts_stk hv.2.2.2.2 (c.call_stk hfu hle (by native_decide)
    (NativeRustcVm.SameOutside.mono (l0 ▸ hv.2.1) fun _ q ↦ q.elim .inr .inl))
    (c.ts_stk (hu'.kept hwf) hstk h.ts)
  refine c.fblock hp b38_in_code (by simp [b38]) run_b38 rfl rfl rfl hfv fun p hm' hpc' hfp hdp hkp ↦ ?_
  have hle' : 2256 + ewMulStack ≤ finalLevelStack := by native_decide
  have x0 : p.data.regs.X0.toBitVec = loc m0 2136 := reg_val hm' (r := .X0) (v := .ptr 0 2136) rfl
  have x1 : p.data.regs.X1.toBitVec = loc m0 2080 := reg_val hm' (r := .X1) (v := .ptr 0 2080) rfl
  have x2 : p.data.regs.X2.toBitVec = loc m0 2104 := reg_val hm' (r := .X2) (v := .ptr 0 2104) rfl
  have hpre' : EWMulPre p.data := by
    unfold EWMulPre
    rw [x0, x1, x2]
    have a0 := c.locIn hfp hle' (o := 2136) (n := 24) (by native_decide)
    have a1 := c.locIn hfp hle' (o := 2080) (n := 24) (by native_decide)
    have a2 := c.locIn hfp hle' (o := 2104) (n := 24) (by native_decide)
    exact ⟨c.stackOk' hfp hle', a0.1, a0.2, a1.1, a1.2, a2.1, a2.2⟩
  have hpc'' : PcOk (fenv m0 v []) (.call NativeRustcVmArm.Vm.EWMul.entryLabel)
      (Host.addrOf (k + b39Offset)) p := by simpa only [← b38_next, ← Nat.add_assoc] using hpc'
  refine c.call hfp (lo := 2136) (n := 24) hle' (by native_decide) hmul hpc'' hpre'
    (fun m' hq ↦ ⟨wordCall (x0 ▸ hq.2.1), hq.2.2⟩) fun q hfq hq hkq ↦ ?_
  have hpv := hq.1
  rw [x0, x1, x2] at hpv
  have hprod := hpv _ _ (hdp ▸ v_weight) (hdp ▸ hval)
  have hq_cl : WordAt q.dmem (loc m0 24) claim.c2 :=
    word_same (hdp ▸ v_claim)
      (c.same_call hfp hle' (wordCall (x0 ▸ hq.2.1)) (o := 24) (len := 8) (by native_decide) (by native_decide) (by native_decide))
  have hqts := c.ts_stk hq.2.2.2.2 (c.call_stk hfp hle' (by native_decide)
    (NativeRustcVm.SameOutside.mono (x0 ▸ hq.2.1) fun _ y ↦ y.elim .inr .inl)) (hdp ▸ v_ts)
  exact compare hp c rfl hfq ((hkq .X28 rfl).trans ((hkp .X28 rfl).trans
    ((hkv .X28 rfl).trans (reg_of hu (r := .X28) (v := .reg .X28) rfl rfl |>.trans h.x28))))
    ((hkq .X27 rfl).trans ((hkp .X27 rfl).trans
    ((hkv .X27 rfl).trans (reg_of hu (r := .X27) (v := .reg .X27) rfl rfl |>.trans h.x27))))
    hq_cl hprod hqts hrun

end
end NativeRustcVmArm.Whir.FinalLevel
