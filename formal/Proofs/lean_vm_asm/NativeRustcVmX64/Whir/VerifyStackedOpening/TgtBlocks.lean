module

public import NativeRustcVmX64.Whir.VerifyStackedOpening.First

namespace NativeRustcVmX64.Whir.VerifyStackedOpening

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir NativeRustcVmX64.Vm.VerifyStackedOpening

@[expose] public section

/-- The state after processing one column claim, before advancing its pointer. -/
structure Done [Labels] (a : NativeRustcVm.Region) (s : TState) (layout : LayoutW) (target : EW)
    (cs : Array ColumnClaimW) (value : EW) (m0 : MachineData) (i : Nat) (st : MachineData) : Prop where
  acc : Acc a s layout target cs value m0 (i + 1) st
  place : NativeRustcVm.WordAt st.dmem (off (fb m0) 120) (UInt64.ofBitVec (off (layA m0) 128))
  hi : i < cs.size
  r14 : reg st .r14 = off (clA m0) (8 + 904 * i + 880)
  r13 : (reg st .r13).toNat = 904 * (cs.size - i)

/-- The frame and one column claim. -/
abbrev clEnv (m0 st : MachineData) (i : Nat) (ret : BitVec 64) : Env :=
  frameEnv m0 st 560 [(off (clA m0) (8 + 904 * i), 904)] (fun _ ↦ 0) ret

/-- The frame and the next scaling coefficient. -/
abbrev scEnv (m0 st : MachineData) (j : Nat) (ret : BitVec 64) : Env :=
  frameEnv m0 st 560 [(off (scA m0) (8 + 24 * j), 24)] (fun _ ↦ 0) ret

end

public section

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

/-- Changing the position without changing the count of placed claims leaves the accumulator unchanged. -/
theorem Acc.congr {i j : Nat} {st : MachineData} (hc : Acc a s layout target cs value m0 i st)
    (he : placedOf layout cs j = placedOf layout cs i) : Acc a s layout target cs value m0 j st :=
  ⟨hc.ok, hc.out, hc.fw, he ▸ hc.sum, he ▸ hc.r12, he ▸ hc.rbp, he ▸ hc.rbx, he ▸ hc.r15⟩

variable (h : Parts a s layout target coefficients point slices cs z value m0)
include h

/-- Claim `i` is mapped and disjoint from the frame. -/
theorem Ok.cl_wf {st : MachineData} {o : Nat} (hok : Ok m0 st o) {i : Nat} (hi : i < cs.size)
    {ret : BitVec 64} : (clEnv m0 st i ret).WF := by
  have hn := h.n_le
  obtain ⟨⟨hm, hnw⟩, ha⟩ := (h.ins _ mem_cl).1
  have hcn : (clA m0).toNat + 144648 ≤ 2 ^ 64 := hnw
  have ho : (off (clA m0) (8 + 904 * i)).toNat = (clA m0).toNat + (8 + 904 * i) := toNat_off (by omega)
  refine hok.wf1 h (mapped_off hm (by change 8 + 904 * i + 904 ≤ 144648; omega))
    (noWrap_off' hnw (by native_decide) (by change 8 + 904 * i + 904 ≤ 144648; omega)) ?_
  have hap : NativeRustcVm.Apart (clA m0) 144648 (stackBelow m0 verifyStackedOpeningStack)
      (verifyStackedOpeningStack + 8) := ha
  unfold NativeRustcVm.Apart at hap ⊢
  rw [ho]
  omega

/-- Claim `i`'s column from its machine representation. -/
theorem Ok.col_load {st : MachineData} {o : Nat} (hok : Ok m0 st o) {i : Nat} (hi : i < cs.size)
    {ret : BitVec 64} : ((clEnv m0 st i ret).load 1 0 8).toNat = cs[i].column := by
  rw [load_ofMachine (r := 1) (w := cs[i].column.toUInt64) rfl (by rw [off_zero]; exact hok.col h hi)]
  exact u64n ((hok.cl h).claims _ hi).column_lt

/-- The next scale is mapped and disjoint from the frame. -/
theorem Ok.sc_wf {st : MachineData} {o j : Nat} (hok : Ok m0 st o) (hj : j < cntOf layout cs)
    {ret : BitVec 64} : (scEnv m0 st j ret).WF := by
  have hl := h.sc8_le (layout := layout)
  have hn := h.sc_nw
  have hn' : (scA m0).toNat + scalesBytes ≤ 2 ^ 64 := hn
  have hs : NativeRustcVm.Apart (scA m0) scalesBytes (stackBelow m0 verifyStackedOpeningStack)
      (verifyStackedOpeningStack + 8) := h.so.1.2.2.2.2.1
  refine hok.wf1 h (mapped_off h.so.1.1 (by omega)) (noWrap_off' hn (by native_decide) (by omega)) ?_
  unfold NativeRustcVm.Apart at hs ⊢
  rw [toNat_off (by omega)]
  omega

omit h in
/-- A cubic scale is copied by three limb stores into the multiplication input. -/
theorem scale_spill {st st' : MachineData} {j : Nat} {ret : BitVec 64} {S : SState}
    (hm : Match (scEnv m0 st j ret) S st') (ho : Outs a s layout cs m0 st.dmem)
    (hj : j < (scalesOf s layout cs).toList.length)
    (h0 : ∀ i < 8, findWrite 0 (128 + i) S.mem = some (.load 1 0 8, i))
    (h1 : ∀ i < 8, findWrite 0 (136 + i) S.mem = some (.load 1 8 8, i))
    (h2 : ∀ i < 8, findWrite 0 (144 + i) S.mem = some (.load 1 16 8, i)) :
    NativeRustcVm.EWAt st'.dmem (off (fb m0) 128) (scalesOf s layout cs).toList[j] := by
  have hw := NativeRustcVm.ewsAt_getElem ho.scs hj
  rw [off_add] at hw
  have hw' : NativeRustcVm.EWAt st.dmem (off (off (scA m0) (8 + 24 * j)) 0)
      (scalesOf s layout cs).toList[j] := by rw [off_zero]; exact hw
  obtain ⟨w0,w1,w2⟩ := ew_loads (rs := [(fb m0, 568), (off (scA m0) (8 + 24 * j), 24)])
    (vs := fun _ ↦ 0) (ret := ret) (r := 1) (n := 24) (o := 0) rfl hw'
  have v0 := fw_write hm (by native_decide) h0
  have v1 := fw_write hm (by native_decide) h1
  have v2 := fw_write hm (by native_decide) h2
  change (scEnv m0 st j ret).load 1 0 8 = _ at w0
  change (scEnv m0 st j ret).load 1 8 8 = _ at w1
  change (scEnv m0 st j ret).load 1 16 8 = _ at w2
  change NativeRustcVm.WordAt st'.dmem (off (fb m0) 128) (.ofBitVec ((scEnv m0 st j ret).load 1 0 8)) at v0
  change NativeRustcVm.WordAt st'.dmem (off (fb m0) 136) (.ofBitVec ((scEnv m0 st j ret).load 1 8 8)) at v1
  change NativeRustcVm.WordAt st'.dmem (off (fb m0) 144) (.ofBitVec ((scEnv m0 st j ret).load 1 16 8)) at v2
  rw [w0, UInt64.ofBitVec_toBitVec] at v0
  rw [w1, UInt64.ofBitVec_toBitVec] at v1
  rw [w2, UInt64.ofBitVec_toBitVec] at v2
  exact fw_ew.mp (FW.cons v0 (FW.cons v1 (FW.one v2)))

/-- Carry the accumulator through a block that keeps its limbs, scale pointer and spills. -/
theorem Acc.blk {i : Nat} {st st' : MachineData} (hc : Acc a s layout target cs value m0 i st)
    {rest : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (frameEnv m0 st 560 rest vars ret).WF) (hm : Match (frameEnv m0 st 560 rest vars ret) S st')
    (hok : Ok m0 st' 8) (hs : NativeRustcVm.SameOutside st.dmem st'.dmem (NativeRustcVm.InRange (fb m0) 560))
    (hin : writesIn S = true) (hmiss : missAll [48, 56, 64, 80, 112, 72, 88, 96, 104, 24, 32, 40] S = true)
    (hk : keeps [.r12, .rbp, .rbx, .r15] S = true) : Acc a s layout target cs value m0 i st' := by
  have hf := FW.block_os hwf hm hin (hc.fw.append (fw_ew.mpr hc.sum))
    [48, 56, 64, 80, 112, 72, 88, 96, 104, 24, 32, 40] rfl hmiss
  exact ⟨hok, Outs.keep h hc.out (hm.kept hwf) (h.blk_stack hs), hf.left, fw_ew.mp hf.right,
    (kept_reg hm hk (by simp)).trans hc.r12, (kept_reg hm hk (by simp)).trans hc.rbp,
    (kept_reg hm hk (by simp)).trans hc.rbx, (kept_reg hm hk (by simp)).trans hc.r15⟩

end

/-- The symbolic read of a column claim uses the register pointing to its value. -/
theorem clMatch [Labels] {m0 st : MachineData} {i : Nat} {ret : BitVec 64}
    (hok : Ok m0 st 8) (hr : reg st .r14 = off (clA m0) (8 + 904 * i + 880)) :
    Match (clEnv m0 st i ret) claimS st :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hok.fr.rsp_eval, trivial⟩ trivial trivial
    ⟨by show reg st .r14 = off (clA m0) (8 + 904 * i) + 880#64; rw [off_add]; exact hr, trivial⟩

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

/-- Advance one claim, branching out of the loop exactly when the byte count becomes zero. -/
theorem mid_b33 (h : Parts a s layout target coefficients point slices cs z value m0)
    (hp : Placed code k) {i : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b33Offset))
    (hM : Done a s layout target cs value m0 i st.data) {R : MachineState → Prop}
    (cont1 : ∀ st', st'.pc = Host.addrOf (k + b34Offset) →
      Tgt a s layout target cs value m0 (i + 1) st'.data → Eventually (step1 Host.exe) R st')
    (cont2 : ∀ st', st'.pc = Host.addrOf (k + b39Offset) →
      Acc a s layout target cs value m0 cs.size st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hok := hM.acc.ok
  have hn := h.n_le
  have hi := hM.hi
  let E := frameEnv m0 st.data 560 [] (fun _ ↦ 0) (Host.addrOf (k + b33Offset + b33.length)).toBitVec
  have hwf : E.WF := hok.wf0 h
  refine h.run hp b33_in_code (List.cons_ne_nil _ _) hpc hok hwf hok.m_reg run_b33
    (o := 8) (by native_decide) (by native_decide) fun st1 hok1 hs1 hm1 hpc1 ↦ ?_
  have hacc := hM.acc.blk h hwf hm1 hok1 hs1 rfl (by native_decide) (by native_decide)
  have hd := hm1.dmem_eq hwf rfl
  let sub : Sym := .bin .add .W64 (.lit 18446744073709550712) (.reg .r13)
  have hsub : (sub.eval E).toNat = 904 * (cs.size - (i + 1)) := by
    change (18446744073709550712#64 + reg st.data .r13).toNat = _
    rw [BitVec.toNat_add, hM.r13]
    change (18446744073709550712 + 904 * (cs.size - i)) % 18446744073709551616 = _
    have he : 18446744073709550712 + 904 * (cs.size - i) =
        18446744073709551616 + 904 * (cs.size - (i + 1)) := by omega
    rw [he, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [PcOk] at hpc1
  rw [eval_eq64, hsub] at hpc1
  change st1.pc = (if decide (904 * (cs.size - (i + 1)) = 0) then _ else _) at hpc1
  by_cases he : i + 1 = cs.size
  · simp only [he, Nat.sub_self, Nat.mul_zero, decide_true, ↓reduceIte] at hpc1
    rw [hp.label NativeRustcVmX64.Vm.VerifyStackedOpening.label_32_at] at hpc1
    exact cont2 st1 hpc1 (he ▸ hacc)
  · simp only [show 904 * (cs.size - (i + 1)) ≠ 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    refine cont1 st1 (hpc1.trans (by rw [Nat.add_assoc, b33_next])) ⟨hacc, hd.symm ▸ hM.place, by omega, ?_, ?_⟩
    · rw [show reg st1.data .r14 = _ from hm1.regs .r14 _ rfl, eval_add64]
      change 904#64 + reg st.data .r14 = _
      rw [hM.r14, BitVec.add_comm, off_add]
      rw [show 8 + 904 * i + 880 + 904 = 8 + 904 * (i + 1) + 880 by omega]
    · exact congrArg BitVec.toNat (hm1.regs .r13 _ rfl) |>.trans hsub

end

end NativeRustcVmX64.Whir.VerifyStackedOpening
