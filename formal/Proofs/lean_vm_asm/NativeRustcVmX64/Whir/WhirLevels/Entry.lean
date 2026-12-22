module

public import NativeRustcVmX64.Whir.WhirLevels.Exit

/-!
# `whir_levels`: the entry (x86-64)

`b0` (in `argEnv`: the frame, the return address, the state's address above it) pushes RBX, RBP,
R12 to R15 (`Frame.of_prologueA`) and spills the arguments. The loop starts with R14
pointing to the first level, RBP holding the byte count, RBX equal to -1, and R13
pointing to the work area.
-/

namespace NativeRustcVmX64.Whir.Levels.WL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.WhirLevels

public section

section
variable [Labels] (env : Env)

theorem v24_eval {n : Nat} (h : (env.regs .r9).toNat = n) (hn : 1 ≤ n) :
    v24.eval env = BitVec.ofNat 64 (n - 1) := by
  simp only [v24, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have : (env.regs .r9).ult (BitVec.ofNat 64 1) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not]; simp; omega
  simp only [this, Bool.not_false, ite_true]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
  simp
  omega

theorem v48_eval {n : Nat} (h : (env.regs .r9).toNat = n) (hn : 1 ≤ n) :
    v48.eval env = 1#64 - env.regs .r9 := by
  simp only [v48, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  have : (env.regs .r9).ult (BitVec.ofNat 64 1) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not]; simp; omega
  simp only [this, Bool.false_eq_true, ite_false]

theorem v12_eval {n : Nat} (h : (env.regs .r9).toNat = n) :
    v12.eval env = BitVec.ofNat 64 (levelBytes * n) := by
  simp only [v12, Sym.eval, BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, h,
    levelBytes, shiftCount, show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  rw [Nat.shiftLeft_eq, show (BitVec.toNat (low Width.W8 3#64) &&& shiftMask Width.W64) = 3 from
    by native_decide]
  omega

end

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat} {k0 : Nat}

/-- **The entry**: the prologue, then `Head 0` at the loop's head. -/
theorem entry (hp : Placed code k0) (c : Ctx a s0 levels ba b claim m0 rate) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k0 + NativeRustcVmX64.Vm.WhirLevels.b1Offset) ∧
      Head a s0 levels b claim m0 0 s0 ⟨claim, #[], #[]⟩ st.data) ⟨m0, Host.addrOf (k0 + NativeRustcVmX64.Vm.WhirLevels.b0Offset)⟩ := by
  have hl := c.len_le
  have hlen := c.len
  let env0 := argEnv m0 m0 144 8 []
  have hwf0 : env0.WF := argEnv_wf (c.region_ok fun _ h ↦ h) (by simp)
    (List.pairwise_singleton _ _)
  have hm0 : Match env0 entryS m0 :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨match_rspA, trivial⟩ trivial trivial trivial
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf0 nofun hm0
    fun st1 hm1 hpc1 ↦ .done _ ⟨?_, ?_⟩
  · simp only [PcOk] at hpc1
    exact hpc1
  obtain ⟨hpro, hw, ht, hi, hb, hlane, hn, hmu, hr14, hrbp, hrbx, hr13⟩ := ok_b0
  have hfr : Frame m0 144 slots 40 st1.data :=
    Frame.of_prologueA Frame.entry hwf0 hm1 hpro slots_le slots_cs
  have hs : NativeRustcVm.SameOutside m0.dmem st1.data.dmem (NativeRustcVm.InRange (fa m0) 144) :=
    sameOutside_low hwf0 hm1 (r := 0) rfl (by omega) hw
  have hf : Fr m0 40 st1.data :=
    ⟨hfr, NativeRustcVm.SameOutside.mono hs fun q hq ↦ Or.inl (c.frame_stack le_rfl hq)⟩
  have hr9 : (env0.regs .r9).toNat = levels.length := hlen.symm
  have hw' : ∀ (o : Nat) (v : Sym) (u : UInt64), o + 8 ≤ 144 → WordW 0 o v (after b0 entryS) →
      v.eval env0 = u.toBitVec → NativeRustcVm.WordAt st1.data.dmem (off (fa m0) o) u :=
    fun o v u ho hW hv ↦ wordAt_written hm1 (r := 0) rfl (by omega) hW hv
  refine ⟨⟨hf, ?_, ?_, ?_, ?_, hw' 48 _ _ (by omega) ht rfl, hw' 56 _ _ (by omega) hi ?_,
    hw' 64 _ _ (by omega) hb rfl, hw' 72 _ _ (by omega) hlane rfl,
    hw' 80 _ _ (by omega) hn ?_, hw' 88 _ _ (by omega) hmu rfl⟩,
    c.ts_frame (by omega) (hm1.kept hwf0) hs c.ts0,
    WhirStateAt.of_same c.ws0 fun j hj ↦ c.same_frame (by omega) hs j
      (by unfold stateBytes at hj; unfold whirBytes; omega), by omega, rfl, rfl, by simp,
    by have := c.roots0; omega, c.open0, by rw [List.drop_zero]⟩
  · rw [show reg st1.data .r14 = _ from hm1.regs .r14 _ hr14]
    simp only [Nat.mul_zero, NativeRustcVm.addr_add_zero]
    rfl
  · rw [show reg st1.data .rbp = _ from hm1.regs .rbp _ hrbp, v12_eval env0 hr9]
    simp
  · exact hm1.regs .rbx _ hrbx
  · rw [show reg st1.data .r13 = _ from hm1.regs .r13 _ hr13]
    obtain ⟨v, hv⟩ : ∃ v, NativeRustcVm.WordAt m0.dmem (rspOf m0 + 8#64) v :=
      ⟨_, NativeRustcVm.wordAt_of_mapped fun i hi ↦ c.args.1 i (by omega)⟩
    have hpv : pA m0 = v.toBitVec := by
      show (NativeRustcVm.wordOf m0.dmem (rspOf m0 + BitVec.ofNat 64 (8 + 8 * 0))).toBitVec = _
      rw [show rspOf m0 + BitVec.ofNat 64 (8 + 8 * 0) = rspOf m0 + 8#64 from rfl,
        NativeRustcVm.wordOf_of_wordAt hv]
    rw [hpv]
    exact load_argA (F := 144) (A := 8) (i := 0) hv
  · rw [v24_eval env0 hr9 (by omega)]
    rfl
  · rw [v48_eval env0 hr9 (by omega)]
    rfl

end

end NativeRustcVmX64.Whir.Levels.WL
