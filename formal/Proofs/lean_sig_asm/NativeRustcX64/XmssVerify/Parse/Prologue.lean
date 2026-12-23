module

public import NativeRustcX64.XmssVerify.Parse.Env
public import NativeRustcX64.XmssVerify.Parse.Exec
public import NativeRustc.Digest

/-!
# The parse, part 1: the prologue (`b0`, x86-64)

`b0` pushes the callee-saved registers, probes and allocates the frame, keeps the signature's
address in R13, the key's in R12 and the message's in RBX, stores the root's address (the key's
`20`) at `16`, copies the key to `160` in rustc's layout (the root at `160`, `P` at `180`), puts
`P`'s address in R15, stores the signature's first four bytes, `be32(e)`, at `12`, and sets RDX to
the first chain value (`24`) and RCX to `84` for the copy loop (`24 + 80 j`, `84 + 80 j`). Result:
`LS r 0` at `b1` (`prologue_spec`).
-/

namespace NativeRustcX64.XmssVerifyProof.Parse

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify LeanVM.Protocol.KeccakHash

@[expose] public section

/-- What the parse keeps from `b0` on: the public key at `160`, `be32(e)` at `12`, the root's
address at `16`. -/
def Keep (r : Run) (d : DataMem) : Prop :=
  BytesAt d (r.off 160) r.keyMem ∧ BytesAt d (r.off 12) (be32 r.e) ∧
    BytesAt d (r.off 16) (wordBytes (UInt64.ofBitVec (r.pkPtr + 20#64)))

/-- The registers the parse keeps from `b0` on: R13 the signature's address, R12 the key's, RBX
the message's, R15 `P`'s address. -/
def Regs (r : Run) (m : MachineData) : Prop :=
  Run.RegIs m .r13 r.sigPtr ∧ Run.RegIs m .r12 r.pkPtr ∧ Run.RegIs m .rbx r.msgPtr ∧
    Run.RegIs m .r15 (r.off 180)

/-- **The copy loop at turn `j`** (`b1`): the first `80 j` bytes of the chain values at `2736`,
RCX `84 + 80 j`, RDX the signature's `24 + 80 j`, the registers `Regs`. -/
def LS (r : Run) (j : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ Keep r m.dmem ∧ BytesAt m.dmem (r.off 2736) (slice r.sigB 24 (80 * j)) ∧
    Run.RegIs m .rcx (BitVec.ofNat 64 (84 + 80 * j)) ∧
    Run.RegIs m .rdx (r.sigPtr + BitVec.ofNat 64 (24 + 80 * j)) ∧ Regs r m

/-- The writes are in region 0 below the return address, or in region 1. -/
def entryWrites (S : SState) : Bool :=
  S.mem.all fun w ↦ (w.r == 0 && decide (w.off + w.n ≤ 6648)) ||
    (w.r == 1 && decide (w.off + w.n ≤ 16))

end

public section

variable (r : Run) [Labels]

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

/-- **`b0`**: the prologue, the key at `160`, `be32(e)` at `12`, the root's address at `16`, the
copy loop's registers: `LS r 0` at `b1`. -/
theorem prologue_spec (hp : Placed code r.k) (hpre : r.Pre) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b1Offset ∧ LS r 0 st.data)
      ⟨r.m0, r.pc b0Offset⟩ := by
  have hk : b0.IsInfixAt Host.prog (r.k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hS0 : SameOutside r.m0.dmem r.m0.dmem r.StackArea := fun _ _ ↦ rfl
  have hwf := wfIn r hpre (fun _ h ↦ h) hS0 (fun _ ↦ 0) 0
  refine exec_then_ro hk run_b0 hwf (fun _ h ↦ nomatch h) (match_entry r hpre)
    fun st hm' hpc ↦ .done _ ?_
  have h0 : (envIn r r.m0).regions[0]? = some (r.base, frameRegion) := rfl
  have h4 : (envIn r r.m0).regions[4]? = some (r.pkPtr, 40) := rfl
  have h5 : (envIn r r.m0).regions[5]? = some (r.sigPtr, 2264) := rfl
  have hF : r.Frame st.data := by
    refine ⟨?_, ?_, SameOutside.mono (hm'.sameOutside_ro hwf)
      (written_stack r hpre h0 rfl (by native_decide)), hm'.kept_ro hwf⟩
    · rw [rspOf, hm'.regs .rsp _ rfl, eval_ptr h0]
      simp
    · refine bytesAt_words _ fun i hi ↦ ?_
      simp only [List.length_map, List.length_cons, List.length_nil] at hi
      rw [Run.off_add, Run.off]
      interval_cases i
      · exact bytesAt_reg hm' h0 (o := 6600) (x := .rbx) (by native_decide) (by native_decide) rfl
      · exact bytesAt_reg hm' h0 (o := 6608) (x := .r12) (by native_decide) (by native_decide) rfl
      · exact bytesAt_reg hm' h0 (o := 6616) (x := .r13) (by native_decide) (by native_decide) rfl
      · exact bytesAt_reg hm' h0 (o := 6624) (x := .r14) (by native_decide) (by native_decide) rfl
      · exact bytesAt_reg hm' h0 (o := 6632) (x := .r15) (by native_decide) (by native_decide) rfl
      · exact bytesAt_reg hm' h0 (o := 6640) (x := .rbp) (by native_decide) (by native_decide) rfl
  have hpk := (r.pk_pre hpre).1
  have hroot : BytesAt st.data.dmem (r.off 160) r.pk.merkleRoot := by
    have := BytesAt.slice hpk 20 20
    rw [List.take_of_length_le (by simp [r.hpk])] at this
    exact bytesAt_copiesLoads hm' (r := 0) (o := 160) (r' := 4) (o' := 20) (n := 20) h0 (by native_decide)
      (by native_decide) (length_root r) this
  have hpp : BytesAt st.data.dmem (r.off 180) r.pp := by
    have := BytesAt.slice hpk 0 20
    rw [List.drop_zero] at this
    exact bytesAt_copiesLoads hm' (r := 0) (o := 180) (r' := 4) (o' := 0) (n := 20) h0 (by native_decide)
      (by native_decide) (length_pp r) this
  have hbe : BytesAt st.data.dmem (r.off 12) (be32 r.e) := by
    have := BytesAt.slice (r.sig_at hpre hS0) 0 4
    rw [List.drop_zero, ← be32_e] at this
    exact bytesAt_copiesLoads hm' (r := 0) (o := 12) (r' := 5) (o' := 0) (n := 4) h0 (by native_decide)
      (by native_decide) (by simp [be32, length_u32Bytes]) this
  have hrp : BytesAt st.data.dmem (r.off 16) (wordBytes (UInt64.ofBitVec (r.pkPtr + 20#64))) := by
    have := bytesAt_write_val hm' (r := 0) (b := r.base) (sz := frameRegion) h0 (o := 16) (n := 8)
      (by native_decide) (v := .ptr 4 20) (by native_decide)
    rwa [eval_ptr h4, show BitVec.ofInt 64 20 = 20#64 by native_decide, ← Hasher.wordBytes_ofBitVec] at this
  refine ⟨pc_next r hpc rfl, hF, ⟨BytesAt.cat hroot hpp (by rw [length_root]), hbe, hrp⟩,
    fun i hi ↦ by simp [slice] at hi, ?_,
    (hm'.regs .rdx _ rfl).trans (by rw [eval_ptr h5]; simp),
    (hm'.regs .r13 _ rfl).trans (by rw [eval_ptr h5]; simp),
    (hm'.regs .r12 _ rfl).trans (by rw [eval_ptr h4]; simp), (hm'.regs .rbx _ rfl),
    (hm'.regs .r15 _ rfl).trans (eval_base r h0 180)⟩
  exact regIs_lit hm' rfl

end

end NativeRustcX64.XmssVerifyProof.Parse
