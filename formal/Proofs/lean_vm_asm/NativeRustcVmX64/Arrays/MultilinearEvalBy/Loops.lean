module

public import NativeRustcVmX64.Arrays.MultilinearEvalBy.Pair
public import NativeRustcVmX64.Arrays.MultilinearEvalBy.Init

/-! Stream the array through the outer loop and carry each entry through the inner loop. -/

namespace NativeRustcVmX64.Arrays.MleFrame
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Field NativeVm.Model
open NativeRustcVm (ewOf EWAt)
open NativeRustcVm.Mle (stream cont)
open NativeRustcVmX64.Arrays.MleOfMultilinearEval
set_option linter.concreteInstances false

open NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval

public section

variable [Host] {p : Nat}

private structure Entered (m : MachineData) (i : Nat) (s : MachineData) : Prop where
  fr : Fr m s
  hi : i < nn m
  pos : 0 < mm m
  lt : mm m < 64
  rdi : reg s .rdi = BitVec.ofNat 64 i
  r8 : reg s .r8 = reg m .r8
  r9 : reg s .r9 = reg m .r9
  r14 : reg s .r14 = flag m 0
  r15 : reg s .r15 = pending m 0
  val : stream (pts m) ((ents m).drop i) (pendOf s.dmem m) =
    stream (pts m) (ents m) (fun _ ↦ none)

private theorem enter (hp : Placed code p) {m : MachineData} {i : Nat} {s : MachineState}
    (hS : StackOk m mleStack) (ho : EWResultOk m mleStack)
    (hpc : s.pc = Host.addrOf (p + b7Offset)) (h : Entered m i s.data)
    (hlen : i < (ents m).length) (hv : EWAt s.data.dmem (out m) (ents m)[i]) :
    Eventually (step1 Host.exe) (fun t ↦ t.pc = Host.addrOf (p + b8Offset) ∧ Inner m i 0 t.data) s := by
  let env := frameEnv m s.data 1760
  have hwf : env.WF := h.fr.body.wf hS frame_le
  have hm : Match env mid s.data := h.fr.body.mid_match
  refine exec_at (place hp b7_in_code) run_enter hwf (by intro l h; cases h) hpc hm fun t ht hpt ↦ ?_
  have hW : ∀ q, Written env (after b7 mid) q → (fb m).toNat + 80 ≤ q.toNat ∧ q.toNat < (fb m).toNat + 88 :=
    fun _ hq ↦ written_window (r := 0) (o := 80) (n := 8) rfl hq (by native_decide)
  have hb := body_of_effect hS ho h.fr.body ht hwf rfl (Match.reg_eq hm ht (r := .rsp) rfl rfl)
    fun q hq ↦ by
      have he := hW q (by rwa [after_eq run_enter])
      unfold Covers
      exact ⟨((fb m).toNat + 8, 1704), by simp, by omega, by omega⟩
  have hkeep : ∀ j < 1768, j < 80 ∨ 88 ≤ j →
      t.data.dmem.get? (atOff (fb m) j) = s.data.dmem.get? (atOff (fb m) j) := by
    intro j hj hgap
    apply ht.get?_mem0 hwf
    intro hq
    have he := hW _ (by rwa [after_eq run_enter])
    rw [frame_add_nat hS hj] at he
    omega
  have hout : ewOf t.data.dmem (out m) = (ents m)[i] := by
    rw [← NativeRustcVm.ewOf_of_ewAt hv]
    have hbnd : Apart (atOff (fb m) 0) 1768 (out m) 24 :=
      frame_off hS (by native_decide) (by native_decide) ho.2
    simp only [atOff, add_ofNat_zero] at hbnd
    unfold Apart at hbnd
    refine NativeRustcVm.ewOf_congr fun j hj ↦ ht.get?_mem0 hwf fun hw ↦ ?_
    have he := hW _ (by rwa [after_eq run_enter])
    have hn : NoWrap (out m) 24 := ho.1.2
    unfold NoWrap at hn
    rw [toNat_add_ofNat _ _ (by omega)] at he
    omega
  have hwi : ValsAt t.data.dmem (fb m) [(80, BitVec.ofNat 64 (i + 1))] := by
    intro x hx
    have he := List.mem_singleton.mp hx
    subst x
    have hv := val_of_write ht (r := 0) (o := 80) rfl (by native_decide)
      (by decide : stored _ _ _ (.bin .add .W64 (.reg .rdi) (.lit 1)))
    rw [eval_add, eval_reg, Env.ofMachine_regs, eval_lit,
      show s.data.regs.get64 .rdi = _ from h.rdi, ← BitVec.ofNat_add] at hv
    exact hv
  have hfr : Fr m t.data := ⟨hb, args_keep h.fr.args fun j hl hh ↦ hkeep j (by omega) (.inl hh),
    (Match.reg_eq hm ht (r := .rbx) rfl rfl).trans h.fr.rbx,
    (Match.reg_eq hm ht (r := .r12) rfl rfl).trans h.fr.r12, fun k hk ↦ by
      rw [hkeep (112 + k) (by omega) (.inr (by omega))]; exact h.fr.flags k hk⟩
  have hpend := pend_keep (m := m) (d := s.data.dmem) (d' := t.data.dmem)
    fun j hl hh ↦ hkeep j (by omega) (.inr (by omega))
  refine .done _ ⟨hpt.trans (by rw [Nat.add_assoc, b7_next]), ⟨hfr, h.hi, h.pos, h.lt, hwi,
    (Match.reg_eq hm ht (r := .r14) rfl rfl).trans h.r14,
    (Match.reg_eq hm ht (r := .r15) rfl rfl).trans h.r15, (ht.regs .rbp _ rfl).trans
      (by
        change reg s.data .r8 = coord m 0
        simpa only [coord, Nat.mul_zero, atOff, add_ofNat_zero] using h.r8),
    (ht.regs .r13 _ rfl).trans (h.r9.trans (ofNat_toNat _).symm), ?_⟩⟩
  rw [hpend, hout, ← h.val, List.drop_eq_getElem_cons hlen, NativeRustcVm.Mle.stream_cons]

private theorem outer (hp : Placed code p) {m : MachineData} {i : Nat} {s : MachineState}
    (hS : StackOk m mleStack) (ho : EWResultOk m mleStack) (he : reg m .rsi = reg m .rcx)
    (hM : SliceOk m (reg m .rdx) (reg m .rcx) mleStack) (hA : EWResultApart m (reg m .rdx) (reg m .rcx))
    (hpc : s.pc = Host.addrOf (p + b3Offset)) (hO : Outer m i s.data) :
    Eventually (step1 Host.exe) (fun t ↦ t.pc = Host.addrOf (p + b8Offset) ∧ Inner m i 0 t.data) s := by
  have hi : i < (reg m .rcx).toNat := by rw [← he]; exact hO.hi
  have hin : i < 2 ^ 64 := Nat.lt_trans hi (reg m .rcx).isLt
  have hl : i < (ents m).length := by simpa only [NativeRustcVm.length_ewsOf] using hi
  refine exec_at (place hp b3_in_code) run_indexTest (Env.wf_nil _) (by intro l h; cases h)
    hpc (match_nil _) fun t ht hpt ↦ ?_
  have htmem : t.data.dmem = s.data.dmem := ht.dmem_eq (Env.wf_nil _) rfl
  have htreg := regs_eq_of (match_nil s.data) ht
    (rs := [.rbx, .r12, .rdi, .rdx, .rcx, .r8, .r9, .r14, .r15]) (by native_decide)
  have htb := body_nowrite hS ho hO.fr.body ht (Env.wf_nil _) rfl
    (Match.reg_eq (match_nil _) ht (r := .rsp) rfl rfl) rfl
  have hpt' : t.pc = Host.addrOf (p + b4Offset) := ((pc_cond hpt).2 (by
    show ¬(!(CmpOp.apply .ult .W64 (reg s.data .rdi) (reg s.data .rcx))) = true
    rw [hO.rdi, hO.rcx]
    have hlt : CmpOp.apply .ult .W64 (BitVec.ofNat 64 i) (reg m .rcx) = true := by
      show (low .W64 (BitVec.ofNat 64 i)).ult (low .W64 (reg m .rcx)) = true
      rw [low_W64, low_W64]
      exact BitVec.ult_iff_lt.mpr (BitVec.lt_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hin]; exact hi))
    rw [hlt]; native_decide)).trans (by rw [Nat.add_assoc, b3_next])
  let env := copyEnv m t.data i
  have h0 := out_read ho htb.kept
  have h1 := elem_mapped hM.1 htb.kept hi
  have hap := apart_piece hA hM.1.2 (o := 24 * i) (w := 24) (by omega) (by native_decide)
  have hwf : env.WF := Env.wf_of ⟨h0, h1, trivial⟩ (List.pairwise_pair.mpr hap)
  have hrdi := (htreg .rdi (by simp)).trans hO.rdi
  have hrdx := (htreg .rdx (by simp)).trans hO.rdx
  have hrbx := (htreg .rbx (by simp)).trans hO.fr.rbx
  have hm : Match env copyS t.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hrbx.trans (ptr0 (env := env) (r := 0) rfl).symm, trivial⟩ trivial trivial ⟨by
      change valueAddr.eval env = atOff (reg m .rdx) (24 * i) + BitVec.ofInt 64 0
      unfold valueAddr valueIndex
      rw [eval_add, eval_mul, eval_add, eval_mul, eval_reg, eval_reg, eval_lit, eval_lit]
      change reg t.data .rdx + (reg t.data .rdi + reg t.data .rdi * 2#64) * 8#64 =
        atOff (reg m .rdx) (24 * i) + BitVec.ofInt 64 0
      rw [hrdi, hrdx, ewBytesIndex, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hin]
      simp, trivial⟩
  refine exec_at (place hp b4_in_code) run_copy hwf (by intro l h; cases h) hpt' hm fun u hu hpu ↦ ?_
  have hsame : ∀ j < 1768, u.data.dmem.get? (atOff (fb m) j) = s.data.dmem.get? (atOff (fb m) j) :=
    fun j hj ↦ by rw [out_frame_keep (r := 0) hS ho hu hwf rfl rfl (by native_decide) hj, htmem]
  have hub := body_out (r := 0) hS ho htb hu hwf rfl (Match.reg_eq hm hu (r := .rsp) rfl rfl) rfl (by native_decide)
  have hreg := regs_eq_of hm hu (rs := [.rbx, .r12, .rdi, .rdx, .r8, .r9, .r14, .r15]) (by native_decide)
  have hpend := pend_keep (m := m) (d := s.data.dmem) (d' := u.data.dmem) fun j hl hh ↦ hsame j (by omega)
  have hargs : ValsAt u.data.dmem (fb m) (argVals m) := args_keep hO.fr.args fun j hl hh ↦ hsame j (by omega)
  have hflags : FlagsOk u.data.dmem m := fun j hj ↦ by rw [hsame (112 + j) (by omega)]; exact hO.fr.flags j hj
  have huval := copy_value hu (r := 0) (r' := 1) rfl rfl (by native_decide) (by native_decide) (by native_decide)
  have helem := elem_of_apart htb.same hS hM.1.2 hM.2 (apart_symm hA) ho.1.2 hi
  change EWAt u.data.dmem (out m) (ewOf t.data.dmem (reg m .rdx + BitVec.ofNat 64 (24 * i))) at huval
  rw [helem] at huval
  -- Entry's RCX has been used as a limb temporary; the outer guard is already behind us.
  refine enter hp hS ho (hpu.trans (hp.label label_6_at))
    ⟨⟨hub, hargs, (hreg .rbx (by simp)).trans hrbx,
        (hreg .r12 (by simp)).trans ((htreg .r12 (by simp)).trans hO.fr.r12), hflags⟩,
      hO.hi, hO.pos, hO.lt, (hreg .rdi (by simp)).trans hrdi,
      (hreg .r8 (by simp)).trans ((htreg .r8 (by simp)).trans hO.r8),
      (hreg .r9 (by simp)).trans ((htreg .r9 (by simp)).trans hO.r9),
      (hreg .r14 (by simp)).trans ((htreg .r14 (by simp)).trans hO.r14),
      (hreg .r15 (by simp)).trans ((htreg .r15 (by simp)).trans hO.r15), by rw [hpend]; exact hO.val⟩ hl huval

/-- The nested loops terminate by the remaining entries and, within each entry, remaining levels. -/
theorem loops (hp : Placed code p) (hmul : MulSpec) {m : MachineData} {s : MachineState}
    (hpre : MleOfMultilinearEvalPre m) (hpc : s.pc = Host.addrOf (p + b3Offset)) (hO : Outer m 0 s.data) :
    Eventually (step1 Host.exe) (fun t ↦ t.pc = Host.addrOf (p + b19Offset) ∧ AtEnd m t.data) s := by
  obtain ⟨hS, he, _, hM, hP, ho, hA, hAP⟩ := hpre
  have hn : (ents m).length = nn m := by rw [NativeRustcVm.length_ewsOf, ← he]
  refine Sym.loop (fun n t ↦ t.pc = Host.addrOf (p + b3Offset) ∧ ∃ i, nn m - i = n ∧ Outer m i t.data)
    (fun n t ⟨hpt, i, hi, hO'⟩ ↦ ?_) ⟨hpc, 0, rfl, hO⟩
  refine Eventually.bind (outer hp hS ho he hM hA hpt hO') fun u ⟨hpu, hI⟩ ↦ ?_
  refine Sym.loop (fun n' v ↦ v.pc = Host.addrOf (p + b8Offset) ∧ ∃ k, mm m - k = n' ∧ Inner m i k v.data)
    (fun n' v ⟨hpv, k, hk, hI'⟩ ↦ ?_) ⟨hpu, 0, rfl, hI⟩
  refine flag_step hp hS ho hpv hI' (fun w hpw hw hn' ↦ ?_) (fun w hpw hw hs' ↦ ?_)
  · refine Eventually.bind (push_step hp hS ho hn hpw hw hn') fun x hx ↦ ?_
    rcases hx with ⟨hpx, hOx⟩ | ⟨hpx, hbx, hrbx, hz⟩
    · exact .done _ (.inl (.inr ⟨nn m - (i + 1), by have := hO'.hi; omega, hpx, i + 1, rfl, hOx⟩))
    · exact Eventually.mono (zero_step hp hS ho hbx hrbx hpx hz) fun _ hx' ↦ .inl (.inl hx')
  · refine Eventually.mono (pair_step hp hmul hS ho hP hAP hpw hw hs') fun x hx ↦ ?_
    rcases hx with ⟨hpx, hIx⟩ | hdone
    · exact .inr ⟨mm m - (k + 1), by have := hI'.hk; omega, hpx, k + 1, rfl, hIx⟩
    · exact .inl (.inl hdone)

end
end NativeRustcVmX64.Arrays.MleFrame
