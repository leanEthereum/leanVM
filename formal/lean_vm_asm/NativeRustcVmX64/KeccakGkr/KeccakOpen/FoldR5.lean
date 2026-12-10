module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.FoldRounds
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.ExecR35

/-! # `keccak_open`: round 5, folding the last two rows into row `0` -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm.Transcript (off)

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW}
  {m0 : MachineData}

theorem inner_step5 (hp : Placed code k) (h : PreOk a s c m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {cx : Cx} (hA : cx.a = a) {rows : Array (Array EW)}
    (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {j : Nat} (hj : j < 64) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b97Offset))
    (hh : Inner cx m0 rows 5 0 j .r15 0 (varsOf m0 cx.sl 5 0) kS [] st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = (if j + 1 < 64 then Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b97Offset)
        else Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b99Offset)) ∧
      Inner cx m0 rows 5 0 (j + 1) .r15 0 (varsOf m0 cx.sl 5 0) kS [] st'.data) st := by
  have hsc' : reg st.data .r14 = scA m0 := hh.known.2.1.trans (by show varsOf m0 cx.sl 5 0 4 = _; simp [varsOf])
  refine (load_mul hp hmul h hA hj b97_in_code (by simp [b97]) x97 f97.1 hpc hh.mid
    hh.counter hsc' hh.sc hh.bufA hh.bufB).bind
    fun st1 ⟨hpc1, hm1, hp0, hp1, hl0, hl1, hregs, hlow⟩ ↦ ?_
  have hkeep (r : Reg64) (hr : r ∈ [.r15, .rbp, .r14]) (hc : calleeSaved r = true) :
      reg st1.data r = reg st.data r :=
    hregs r (.reg r) hc (atoms_reg (lOk_atoms f97.1) hr)
  have hk1 : KAt m0 (varsOf m0 cx.sl 5 0) kS st1.data :=
    ⟨(hkeep .rbp (by simp) rfl).trans hh.known.1,
      (hkeep .r14 (by simp) rfl).trans hh.known.2.1, trivial⟩
  have hib : reg st1.data .r15 = BitVec.ofNat 64 (0 + 16 * j) :=
    (hkeep .r15 (by simp) rfl).trans hh.counter
  have hnib : reg st1.data .rbx = BitVec.ofNat 64 (0 + 16 * (j + 1)) := by
    rw [show reg st1.data .rbx = _ from hregs .rbx _ rfl f97.2]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    change reg st.data .r15 + 16#64 = _
    rw [hh.counter, Nat.zero_add, Nat.zero_add, ← BitVec.ofNat_add]
    congr 1
  have hpc1' : st1.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b98Offset) := hpc1.trans (by
    rw [Nat.add_assoc]
    exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b97_next)
  have hmatch := store_match hm1 (n := 64 * 0 + j) (so := 0) (dr := .rbp) (ib := .r15) (by
    rw [show reg st1.data .rbp = off (rwA m0) 0 from hk1.1, hib]
    exact counter_addr _ (by omega))
  refine store_run hp h hA (by omega) b98_in_code (by simp [b98]) x98 nofun f98
    hpc1' hm1 hmatch hp0 hp1 hl0 hl1 fun st2 hpc2 hm2 hmid2 hv hstore ↦ ?_
  have hcnt2 : reg st2.data .r15 = BitVec.ofNat 64 (0 + 16 * (j + 1)) :=
    (hm2.regs .r15 (.reg .rbx) (sOk_counter f98)).trans hnib
  have htest := notEnd_eval (env := storeEnv m0 st1.data (64 * 0 + j)) (nib := .reg .rbx)
    (s0 := 0) hj (by decide) hnib
  have hpc2' : st2.pc = (if j + 1 < 64 then Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b97Offset)
      else Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b99Offset)) := by
    simpa only [PcOk, htest, decide_eq_true_eq, Nat.add_assoc, NativeRustcVmX64.Vm.KeccakOpen.b98_next,
      label_of_infix hp b97_in_code rfl] using hpc2
  have hk2 : KAt m0 (varsOf m0 cx.sl 5 0) kS st2.data := hk1.regs_keep fun r hr ↦
    hm2.regs r (.reg r) (atoms_reg (sOk_atoms f98) hr)
  have hn : 64 * 0 + j < 4096 := by omega
  have hso : NativeRustcVm.SameOutside st.data.dmem st2.data.dmem (FoldTouch m0 (64 * 0 + j)) := by
    intro q hq
    exact (hstore q fun hx ↦ hq (.inr hx)).trans (hlow q fun hx ↦ hq (.inl hx))
  have hv' : NativeRustcVm.EWAt st2.data.dmem (off (rwA m0) (16 * (64 * 0 + j)))
      (W cx.sl rows 6 0 j) := by
    have hc (a b : EW) : a + b = b + a := by
      change EW.mk (a.c0 ^^^ b.c0) (a.c1 ^^^ b.c1) = EW.mk (b.c0 ^^^ a.c0) (b.c1 ^^^ a.c1)
      congr 1 <;> exact UInt64.xor_comm _ _
    rw [W_succ hrsz hrow (by rw [hh.mid.sl_size]; decide) (by decide) hj, foldE,
      hc (W cx.sl rows 5 (2 * 0) j)]
    exact hv
  refine .done _ ⟨hpc2', hmid2, hk2, trivial, hcnt2,
    keep_buffer h hn (by decide) (by decide) hh.bufA hso,
    keep_buffer h hn (by decide) (by decide) hh.bufB hso,
    rows_step h (i := 0) (by decide) hj (rows_low h hh.rows hlow) hv' hstore,
    sc_keep h hh.sc hso fun q hq ↦ foldTouch_safe h hn hq⟩

/-- Round 5: its `Scaled` filled, the last two rows folded into row `0`. -/
theorem round5 (hp : Placed code k) (h : PreOk a s c m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hfill : Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    {cx : Cx} (hA : cx.a = a) {rows : Array (Array EW)}
    (hrsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b93Offset))
    (hm : Mid cx m0 24 st.data) (hk : KAt m0 (varsOf m0 cx.sl 5 0) K2 st.data)
    (hw : Words m0 (varsOf m0 cx.sl 5 0) W4 st.data)
    (hr : ElemsAt st.data.dmem (rwA m0) (Fr cx.sl rows 5) 4096) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b99Offset) ∧
      Mid cx m0 24 st'.data ∧ ElemsAt st'.data.dmem (rwA m0) (Fr cx.sl rows 6) 4096) st := by
  refine (fill_run hp hfill h hA (varsOf_ok cx (by decide)) (by decide) (by decide) b93_in_code
    (by simp [b93]) x93 f93 hpc hm hk hw hr).bind
    fun st1 ⟨hpc1, hm1, hk1, hw1, hr1, hsc1⟩ ↦ ?_
  have hpc1' : st1.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b94Offset) := hpc1.trans (by
    rw [Nat.add_assoc]
    exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b93_next)
  have hr' : ElemsAt st1.data.dmem (rwA m0) (F cx.sl rows 5 0 0) 4096 := by
    simpa only [F_zero] using hr1
  refine (row_start (t := 5) (i := 0) (vars := varsOf m0 cx.sl 5 0) (ks := kS) (ws := W4)
    hp hcpy h hA hrsz hrow (by decide) (by decide) (varsOf_ok cx (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    b94_in_code b95_in_code b96_in_code (by simp [b94]) (by simp [b95]) (by simp [b96])
    NativeRustcVmX64.Vm.KeccakOpen.b94_next NativeRustcVmX64.Vm.KeccakOpen.b95_next x94 x95 x96
    f94 f95 f96 rfl rfl hpc1' hm1 hk1 hw1 hr' hsc1).bind
    fun st2 ⟨hpc2, hh2⟩ ↦ ?_
  have hi2 : Inner cx m0 rows 5 0 0 .r15 0 (varsOf m0 cx.sl 5 0) kS [] st2.data :=
    ⟨hh2.mid, hh2.known, trivial, hh2.counter, hh2.bufA, hh2.bufB, hh2.rows, hh2.sc⟩
  have hpc2' : st2.pc = Host.addrOf (k + NativeRustcVmX64.Vm.KeccakOpen.b97Offset) := hpc2.trans (by
    rw [Nat.add_assoc]
    exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.KeccakOpen.b96_next)
  refine (inner_loop (fun j hj st' hp' hh' ↦ inner_step5 hp h hmul hA hrsz hrow hj hp' hh')
    (by decide) hpc2' hi2).mono fun st3 ⟨hp3, hh3⟩ ↦ ?_
  refine ⟨hp3, hh3.mid, ?_⟩
  have hr3 := hh3.rows
  rw [F_row] at hr3
  change ElemsAt st3.data.dmem (rwA m0) (F cx.sl rows 5 (half 5) 0) 4096 at hr3
  rwa [F_half] at hr3

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
