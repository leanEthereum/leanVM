module

public import NativeRustcVmX64.Arrays.MultilinearEvalBy.Steps

/-! Prologue, empty input, zero-dimensional evaluation, and initialization of the stream. -/

namespace NativeRustcVmX64.Arrays.MleFrame
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Field NativeVm.Model
open NativeRustcVm (ewOf EWAt)
open NativeRustcVm.Mle (stream cont)
open NativeRustcVmX64.Arrays.MleOfMultilinearEval
open NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval
set_option linter.concreteInstances false


public section

private abbrev argRegs : List Reg64 := [.rsi, .rdx, .rcx, .r8, .r9]

private structure Ready (m s : MachineData) : Prop where
  body : MleBody m s
  rbx : reg s .rbx = out m
  regs : ∀ r ∈ argRegs, reg s r = reg m r
  flags : ∀ k < 64, s.dmem.get? (flag m k) = some 0

private theorem Ready.keep [Labels] {m s t : MachineData} {S : SState} (h : Ready m s)
    (hS : StackOk m mleStack) (ho : EWResultOk m mleStack)
    (hm : Match (Env.ofMachine s []) S t)
    (hmem : S.mem = []) (hregs : keepsRegs regsS S (.rsp :: .rbx :: argRegs) = true) : Ready m t := by
  have hwf := Env.wf_nil s
  have he := regs_eq_of (match_nil s) hm hregs
  have hd := hm.dmem_eq hwf hmem
  exact ⟨body_nowrite hS ho h.body hm hwf rfl (he .rsp (by simp)) hmem,
    (he .rbx (by simp)).trans h.rbx, fun r hr ↦ (he r (by simp [hr])).trans (h.regs r hr),
    fun k hk ↦ by rw [hd]; exact h.flags k hk⟩

private theorem test_nat (x : BitVec 64) : (x == 0#64) = decide (x.toNat = 0) := by
  simpa only [ofNat_toNat] using ofNat_beq x.isLt (by decide : 0 < 2 ^ 64)

variable [Host] {p : Nat}

private theorem setup (hp : Placed code p) {m : MachineData} {s : MachineState}
    (hS : StackOk m mleStack) (ho : EWResultOk m mleStack) (hs : Ready m s.data)
    (hn : 0 < nn m) (hm : 0 < mm m) (hk : mm m < 64)
    (hpc : s.pc = Host.addrOf (p + b2Offset)) :
    Eventually (step1 Host.exe) (fun t ↦ t.pc = Host.addrOf (p + b3Offset) ∧ Outer m 0 t.data) s := by
  let env := frameEnv m s.data 1760
  have hwf : env.WF := hs.body.wf hS frame_le
  have hm₀ : Match env mid s.data := hs.body.mid_match
  refine exec_at (place hp b2_in_code) run_setup hwf (by intro l h; cases h) hpc hm₀ fun t ht hpt ↦ ?_
  have hW : ∀ q, Written env (after b2 mid) q → (fb m).toNat + 40 ≤ q.toNat ∧ q.toNat < (fb m).toNat + 80 :=
    fun _ hq ↦ written_window (r := 0) (o := 40) (n := 40) rfl hq (by native_decide)
  have hb := body_of_effect hS ho hs.body ht hwf rfl (Match.reg_eq hm₀ ht (r := .rsp) rfl rfl)
    fun q hq ↦ by
      have he := hW q (by rwa [after_eq run_setup])
      unfold Covers
      exact ⟨((fb m).toNat + 8, 1704), by simp, by omega, by omega⟩
  have hflags : ∀ k < 64, t.data.dmem.get? (flag m k) = some 0 := by
    intro j hj
    rw [ht.get?_mem0 hwf ?_]
    · exact hs.flags j hj
    · intro hq
      have hh := hW _ (by rwa [after_eq run_setup])
      rw [frame_add_nat hS (by omega)] at hh
      omega
  have hargs : ValsAt t.data.dmem (fb m) (argVals m) := by
    have hword {o : Nat} {r : Reg64} (hr : r ∈ argRegs) (ho : o + 8 ≤ 1768)
        (hw : stored (after b2 mid) 0 o (.reg r)) :
        BytesAt t.data.dmem (atOff (fb m) o) ((List.range 8).map (byteOf (reg m r))) := by
      rw [← hs.regs r hr]
      exact val_of_write ht (r := 0) rfl ho (after_eq run_setup ▸ hw)
    intro x hx
    simp only [argVals, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hword (r := .rsi) (o := 40) (by simp [argRegs]) (by native_decide) (by native_decide)
    · exact hword (r := .r8) (o := 48) (by simp [argRegs]) (by native_decide) (by native_decide)
    · exact hword (r := .rcx) (o := 56) (by simp [argRegs]) (by native_decide) (by native_decide)
    · exact hword (r := .r9) (o := 64) (by simp [argRegs]) (by native_decide) (by native_decide)
    · exact hword (r := .rdx) (o := 72) (by simp [argRegs]) (by native_decide) (by native_decide)
  have hnone : pendOf t.data.dmem m = fun _ ↦ none := by
    funext j
    by_cases hj : j < 64
    · rw [pendOf, hflags j hj]; simp
    · simp [pendOf, hj]
  have hreg : ∀ r ∈ argRegs, reg t.data r = reg m r := fun r hr ↦
    (regs_eq_of hm₀ ht (rs := argRegs) (by native_decide) r hr).trans (hs.regs r hr)
  have hfr : Fr m t.data := ⟨hb, hargs, (Match.reg_eq hm₀ ht (r := .rbx) rfl rfl).trans hs.rbx,
    ht.regs .r12 _ rfl, fun j hj ↦ .inl (hflags j hj)⟩
  refine .done _ ⟨hpt.trans (by rw [Nat.add_assoc, b2_next]), ⟨hfr, hn, hm, hk,
    ht.regs .rdi _ rfl, hreg .rdx (by simp [argRegs]), hreg .rcx (by simp [argRegs]),
    hreg .r8 (by simp [argRegs]), hreg .r9 (by simp [argRegs]), ht.regs .r14 _ rfl, ht.regs .r15 _ rfl, ?_⟩⟩
  rw [hnone, List.drop_zero]

private theorem zero_point (hp : Placed code p) {m : MachineData} {s : MachineState}
    (hS : StackOk m mleStack) (ho : EWResultOk m mleStack) (hs : Ready m s.data)
    (hM : SliceOk m (reg m .rdx) (reg m .rcx) mleStack) (hA : EWResultApart m (reg m .rdx) (reg m .rcx))
    (hn : 0 < (reg m .rcx).toNat) (hz : mm m = 0) (hpc : s.pc = Host.addrOf (p + b16Offset)) :
    Eventually (step1 Host.exe) (fun t ↦ t.pc = Host.addrOf (p + b19Offset) ∧ AtEnd m t.data) s := by
  refine exec_at (place hp b16_in_code) run_zeroPointTest (Env.wf_nil _) (by intro l h; cases h)
    hpc (match_nil _) fun t ht hpt ↦ ?_
  have hs' := hs.keep hS ho ht rfl (by native_decide)
  simp only [PcOk, eval_test, eval_reg, Env.ofMachine_regs,
    show s.data.regs.get64 .rcx = reg m .rcx from hs.regs .rcx (by simp [argRegs]), test_nat] at hpt
  have hpt' : t.pc = Host.addrOf (p + b17Offset) :=
    ((pc_cond hpt).2 (by simp [Nat.ne_of_gt hn])).trans (by rw [Nat.add_assoc, b16_next])
  let env := copyEnv m t.data 0
  have h0 := out_read ho hs'.body.kept
  have h1 := elem_mapped hM.1 hs'.body.kept hn
  have hap := apart_piece hA hM.1.2 (o := 24 * 0) (w := 24) (by omega) (by native_decide)
  have hwf : env.WF := Env.wf_of ⟨h0, h1, trivial⟩ (List.pairwise_pair.mpr hap)
  have he : env.base 1 = reg m .rdx := by simpa only [atOff, Nat.mul_zero, add_ofNat_zero] using
    (Env.base_eq (env := env) (r := 1) (show env.regions[1]? = some (atOff (reg m .rdx) (24 * 0), 24) from rfl))
  have hm : Match env copyZeroPointS t.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hs'.rbx.trans (ptr0 (env := env) (r := 0) rfl).symm,
      (hs'.regs .rdx (by simp [argRegs])).trans (he.symm.trans (ptr0 (env := env) (r := 1) rfl).symm), trivial⟩
    trivial trivial trivial
  refine exec_at (place hp b17_in_code) run_zeroPointCopy hwf (by intro l h; cases h)
    hpt' hm fun u hu hpu ↦ .done _ ⟨hpu.trans (hp.label label_12_at), ?_⟩
  refine ⟨body_out (r := 0) hS ho hs'.body hu hwf rfl (Match.reg_eq hm hu (r := .rsp) rfl rfl) rfl (by native_decide), ?_⟩
  have hr := elem_of_apart hs'.body.same hS hM.1.2 hM.2 (apart_symm hA) ho.1.2 hn
  have hv := copy_value hu (r := 0) (r' := 1) rfl rfl (by native_decide) (by native_decide) (by native_decide)
  change EWAt u.data.dmem (out m) (ewOf t.data.dmem (atOff (reg m .rdx) (24 * 0))) at hv
  rw [hr] at hv
  have hlen : 0 < (ents m).length := by simpa only [NativeRustcVm.length_ewsOf] using hn
  have hdrop := List.drop_eq_getElem_cons (l := ents m) hlen
  rw [List.drop_zero] at hdrop
  rw [hdrop, NativeRustcVm.Mle.stream_cons, NativeRustcVm.Mle.cont_top _
    (by simpa only [NativeRustcVm.length_ewsOf, hz] using (Nat.le_refl 0))]
  exact hv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The prologue zeros flags and pending entries and dispatches to the appropriate path. -/
theorem entry_step (hp : Placed code p) {m : MachineData} (hpre : MleOfMultilinearEvalPre m) :
    Eventually (step1 Host.exe) (fun t ↦
      (t.pc = Host.addrOf (p + b3Offset) ∧ Outer m 0 t.data) ∨
      (t.pc = Host.addrOf (p + b19Offset) ∧ AtEnd m t.data))
      ⟨m, Host.addrOf (p + b0Offset)⟩ := by
  obtain ⟨hS, he, hk, hM, _, ho, hA, _⟩ := hpre
  let env := frameEnv m m 1760
  have hwf : env.WF := frame_wf (stackOk_mono hS frame_le) (fun _ h ↦ h)
  refine exec_at (place hp b0_in_code) run_entry hwf (by intro l h; cases h) rfl match_frame
    fun s hs hps ↦ ?_
  have hb : MleBody m s.data := Body.of_entry hS frame_le hs rfl (by native_decide)
    (by rw [free_slots]; nofun) (by native_decide)
  have hz : ∀ k < 64, s.data.dmem.get? (flag m k) = some 0 := by
    have hw : ∀ k < 64, findWrite 0 (112 + k) (after b0 entryS).mem = some (.lit 0, k % 8) := by native_decide
    intro j hj
    have hh := hs.mem 0 (fb m) 1768 rfl (112 + j) (by omega)
    change s.data.dmem.get? (flag m j) = _ at hh
    rw [hh]
    unfold memByte
    rw [← after_eq run_entry, hw j hj]
    simp [Sym.eval, byteOf]
  have hr : ∀ r ∈ argRegs, (after b0 entryS).reg r = some (.reg r) := by native_decide
  have hready : Ready m s.data := ⟨hb, hs.regs .rbx _ rfl, fun r h ↦ hs.regs r (.reg r)
    (after_eq run_entry ▸ hr r h), hz⟩
  simp only [PcOk, eval_test, eval_reg, test_nat] at hps
  change s.pc = (if decide (nn m = 0) then _ else _) at hps
  obtain ⟨ht, hf⟩ := pc_cond hps
  by_cases hn : nn m = 0
  · have hens : ents m = [] := List.eq_nil_of_length_eq_zero (by rw [NativeRustcVm.length_ewsOf, ← he]; exact hn)
    exact Eventually.mono (zero_step hp hS ho hb hready.rbx ((ht (by simp [hn])).trans (hp.label label_9_at))
      (by rw [hens]; rfl)) fun _ h ↦ .inr h
  · have hps' : s.pc = Host.addrOf (p + b1Offset) := (hf (by simp [hn])).trans
      (by rw [Nat.add_assoc, b0_next])
    refine exec_at (place hp b1_in_code) run_pointTest (Env.wf_nil _) (by intro l h; cases h)
      hps' (match_nil _) fun t ht' hpt ↦ ?_
    have hready' := hready.keep hS ho ht' rfl (by native_decide)
    simp only [PcOk, eval_test, eval_reg, Env.ofMachine_regs,
      show s.data.regs.get64 .r9 = reg m .r9 from hready.regs .r9 (by simp [argRegs]), test_nat] at hpt
    obtain ⟨hyes, hno⟩ := pc_cond hpt
    by_cases hm : mm m = 0
    · refine Eventually.mono (zero_point hp hS ho hready' hM hA (by rw [← he]; exact Nat.pos_of_ne_zero hn)
        hm ((hyes (by simp [hm])).trans (hp.label label_10_at))) fun _ h ↦ .inr h
    · exact Eventually.mono (setup hp hS ho hready' (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hm) hk
        ((hno (by simp [hm])).trans (by rw [Nat.add_assoc, b1_next]))) fun _ h ↦ .inl h

end
end NativeRustcVmX64.Arrays.MleFrame
