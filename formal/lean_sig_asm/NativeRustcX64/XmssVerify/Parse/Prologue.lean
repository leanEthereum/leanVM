module

public import NativeRustcX64.XmssVerify.Parse.Env
public import NativeRustcX64.XmssVerify.Parse.Exec

/-!
# The parse, part 1: the prologue (`b0`, x86-64)

`b0` pushes the callee-saved registers, probes and allocates the frame, keeps the signature's
address in RBX and the key's in R12, stores the message pointer at `8`, sets R15 to `90`, copies
the key to `72`, loads the leaf index into R14 and RBP (`movl`, `load_eReg`), and sets up the copy
loop: RDX the signature's chain values (`sigPtr + 22`), RCX `76`. Result: `LS r 0` at `b1`
(`prologue_spec`).
-/

namespace NativeRustcX64.XmssVerifyProof.Parse

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify LeanVM.Protocol.KeccakHash

@[expose] public section

/-- What the parse keeps from `b0` on: the message pointer at `8`, the public key at `72`. -/
def Keep (r : Run) (d : DataMem) : Prop :=
  BytesAt d (r.off 8) (wordBytes (UInt64.ofBitVec r.msgPtr)) ∧ BytesAt d (r.off 72) r.pkB

/-- The registers the parse keeps from `b0` on: RBX the signature's address, R12 the key's, R14
and RBP the leaf index, R15 `P`'s address. -/
def Regs (r : Run) (m : MachineData) : Prop :=
  Run.RegIs m .rbx r.sigPtr ∧ Run.RegIs m .r12 r.pkPtr ∧ Run.RegIs m .r14 r.eReg ∧
    Run.RegIs m .rbp r.eReg ∧ Run.RegIs m .r15 (r.off 90)

/-- **The copy loop at turn `j`** (`b1`): the first `72 j` bytes of the chain values at `2104`,
RDX the signature's `22 + 72 j`, RCX `76 + 72 j`, the registers `Regs`. -/
def LS (r : Run) (j : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ Keep r m.dmem ∧ BytesAt m.dmem (r.off 2104) (slice r.sigB 22 (72 * j)) ∧
    Run.RegIs m .rdx (r.sigPtr + BitVec.ofNat 64 (22 + 72 * j)) ∧
    Run.RegIs m .rcx (BitVec.ofNat 64 (76 + 72 * j)) ∧ Regs r m

/-- The writes are in region 0 below the return address, or in region 1. -/
def entryWrites (S : SState) : Bool :=
  S.mem.all fun w ↦ (w.r == 0 && decide (w.off + w.n ≤ 5688)) ||
    (w.r == 1 && decide (w.off + w.n ≤ 16))

end

public section

variable (r : Run) [Labels]

/-- **The leaf index as `movl (%rdx)` loads it**: `r.eReg`. -/
theorem load_eReg (hpre : r.Pre) {m : MachineData} (hS : SameOutside r.m0.dmem m.dmem r.StackArea)
    {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (Sym.load 5 0 4).eval (envIn r m vars ret) = r.eReg := by
  have hl : (r.sigB.take 4).length = 4 := by simp [r.hsig]
  show Env.load _ 5 0 4 = _
  rw [Env.load_of_bytesAt hl (bytesAt_add_zero (take_of_bytesAt (r.sig_at hpre hS) 4)),
    ofBytes_take4 hl]
  rfl

/-- The places the prologue's writes cover are in the stack area (`entryWrites`). -/
theorem written_stack (hpre : r.Pre) {env : Env}
    (h0 : env.regions[0]? = some (r.base, frameRegion))
    (h1 : env.regions[1]? = some (r.base - 16#64, 16)) {S : SState} (hw : entryWrites S = true) :
    ∀ p, Sym.Written env S p → r.StackArea p := by
  have hb := r.base_toNat hpre
  rintro p ⟨w, hwm, b, sz, hr, h1', h2⟩
  simp only [entryWrites, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hw
  rw [r.stackArea_iff hpre]
  rcases hw w hwm with ⟨hw0, hwn⟩ | ⟨hw1, hwn⟩
  · rw [hw0, h0] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    omega
  · rw [hw1, h1] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hlo : (r.base - 16#64).toNat = r.base.toNat - 16 := toNat_sub_ofNat (by omega)
    omega

end

public section

variable (r : Run) [Host]

/-- **`b0`**: the prologue, the message pointer at `8`, the key at `72`, the copy loop's
registers: `LS r 0` at `b1`. -/
theorem prologue_spec (hp : Placed code r.k) (hpre : r.Pre) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b1Offset ∧ LS r 0 st.data)
      ⟨r.m0, r.pc b0Offset⟩ := by
  have hk : b0.IsInfixAt Host.prog (r.k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hS0 : SameOutside r.m0.dmem r.m0.dmem r.StackArea := fun _ _ ↦ rfl
  have hwf := wfIn r hpre (fun _ h ↦ h) hS0 (fun _ ↦ 0) 0
  refine exec_then_ro hk run_b0 hwf (fun _ h ↦ nomatch h) (match_entry r hpre)
    fun st hm' hpc ↦ .done _ ?_
  have h0 : (envIn r r.m0).regions[0]? = some (r.base, frameRegion) := rfl
  have h4 : (envIn r r.m0).regions[4]? = some (r.pkPtr, 36) := rfl
  have h5 : (envIn r r.m0).regions[5]? = some (r.sigPtr, 1894) := rfl
  have hF : r.Frame st.data := by
    refine ⟨?_, ?_, SameOutside.mono (hm'.sameOutside_ro hwf)
      (written_stack r hpre h0 rfl (by decide)), hm'.kept_ro hwf⟩
    · rw [rspOf, hm'.regs .rsp _ rfl, eval_ptr h0]
      simp
    · refine bytesAt_words _ fun i hi ↦ ?_
      simp only [List.length_map, List.length_cons, List.length_nil] at hi
      rw [Run.off_add, Run.off]
      interval_cases i
      · exact bytesAt_reg hm' h0 (o := 5640) (x := .rbx) (by decide) (by decide) rfl
      · exact bytesAt_reg hm' h0 (o := 5648) (x := .r12) (by decide) (by decide) rfl
      · exact bytesAt_reg hm' h0 (o := 5656) (x := .r13) (by decide) (by decide) rfl
      · exact bytesAt_reg hm' h0 (o := 5664) (x := .r14) (by decide) (by decide) rfl
      · exact bytesAt_reg hm' h0 (o := 5672) (x := .r15) (by decide) (by decide) rfl
      · exact bytesAt_reg hm' h0 (o := 5680) (x := .rbp) (by decide) (by decide) rfl
  have hmp : BytesAt st.data.dmem (r.off 8) (wordBytes (UInt64.ofBitVec r.msgPtr)) :=
    bytesAt_reg hm' h0 (o := 8) (x := .rsi) (by decide) (by decide) rfl
  have hpk : BytesAt st.data.dmem (r.off 72) r.pkB :=
    bytesAt_copiesLoads hm' (r := 0) (o := 72) (r' := 4) (o' := 0) (n := 36) h0 (by decide) (by decide) r.hpk
      (bytesAt_add_zero (r.pk_pre hpre).1)
  have he := load_eReg r hpre hS0 (vars := fun _ ↦ 0) (ret := 0)
  refine ⟨pc_next r hpc rfl, hF, ⟨hmp, hpk⟩, fun i hi ↦ by simp [slice] at hi, ?_,
    regIs_lit hm' rfl, ?_, ?_, (hm'.regs .r14 _ rfl).trans he, (hm'.regs .rbp _ rfl).trans he,
    (hm'.regs .r15 _ rfl).trans (eval_base r h0 90)⟩
  · exact (hm'.regs .rdx _ rfl).trans (by rw [eval_ptr h5]; rfl)
  · exact (hm'.regs .rbx _ rfl).trans (by rw [eval_ptr h5]; simp)
  · exact (hm'.regs .r12 _ rfl).trans (by rw [eval_ptr h4]; simp)

end

end NativeRustcX64.XmssVerifyProof.Parse
