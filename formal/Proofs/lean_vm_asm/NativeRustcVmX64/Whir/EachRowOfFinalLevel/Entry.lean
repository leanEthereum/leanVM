module

public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Basic
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names

/-! Save the entry arguments, initialize the row buffers, and snapshot the closure. -/

namespace NativeRustcVmX64.Whir.EachRowOfFinalLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.EachRowOfFinalLevel
open NativeRustcVm (Region WordAt)

set_option linter.concreteInstances false

public section

variable [Host] {a : Region} {q : BitVec 64} {rows : RowsW} {mu k : Nat} {m0 : MachineData}
open NativeRustcVmX64.Transcript (infix_of)

private theorem entry_env (h : EachRowFinalPre a q rows mu m0) {ret : BitVec 64} :
    (EachRow.envE m0 m0 F A [(gotAddr "memset", 8)] (fun _ ↦ 0) ret).WF ∧
      Match (EachRow.envE m0 m0 F A [(gotAddr "memset", 8)] (fun _ ↦ 0) ret) entryS m0 := by
  have hl := lay h
  have hg := pre_got h
  have hm : "memset" ∈ ["memcpy", "memset"] := by simp
  have hg0 := hg.1 "memset" hm
  have ha := hg0.2.2.2 (rspOf m0 + 8#64, A) (by simp [AllInputs, eachRowInputs, A])
  have hs := hg0.2.2.1
  have harg : (rspOf m0 + 8#64).toNat = (rspOf m0).toNat + 8 :=
    toNat_add_ofNat _ _ (by have := hl.top; change _ + 8 + 8 ≤ _ at this; omega)
  have hap : Apart (fb m0) (F + 8 + A) (gotAddr "memset") 8 := by
    change (gotAddr "memset").toNat + 8 ≤ (rspOf m0 + 8#64).toNat ∨
      (rspOf m0 + 8#64).toNat + A ≤ (gotAddr "memset").toNat at ha
    unfold Apart at hs ⊢
    change (gotAddr "memset").toNat + 8 ≤ (stackBelow m0 N).toNat ∨
      (stackBelow m0 N).toNat + (N + 8) ≤ (gotAddr "memset").toNat at hs
    rw [hl.baseN] at hs
    rw [harg] at ha
    rw [hl.base]
    have := hl.sp; have := hl.le; omega
  refine ⟨EachRow.envE_wf hl le_rfl (fun _ h ↦ h) ?_ (List.pairwise_pair.mpr hap), ?_⟩
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨hg.mapped hm, hg0.2.1⟩
  · have hm0 : Match (EachRow.envE m0 m0 F A [(gotAddr "memset", 8)] (fun _ ↦ 0) ret)
        (init [F + 8 + A, 8] [(.rsp, .ptr 0 F)] [] [] [(.gotSlot "memset", 1, 0)]) m0 :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨by
        show rspOf m0 = stackBelow m0 F + BitVec.ofInt 64 (F : Int)
        simpa using (NativeRustcVmX64.Field.frame_rsp (m0 := m0) F 0).symm, trivial⟩ trivial trivial
        ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm0.withKnownBytes
    intro i hi
    simpa [Env.base, Sym.eval] using hg.byte hm hi

private theorem start_locals (h : EachRowFinalPre a q rows mu m0) (hp : Placed code k)
    {m : MachineData} (hf : FR m0 8 m) (hs : FrameWords m0 m.dmem (entryWords m0))
    (hbx : reg m .rbx = stackArg m0 0) (h14 : reg m .r14 = reg m0 .rdx) (h15 : reg m .r15 = loc m0 1936)
    {R : MachineState → Prop}
    (cont : ∀ m', Iter rows mu m0 0 m' → Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b1Offset)⟩ := by
  have hl := lay h
  have hC := pre_closure h
  let rest : List (BitVec 64 × Nat) := [(stackArg m0 0, 24)]
  let env := EnvF m0 m rest (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  have hwf : env.WF := EachRow.envE_wf hl (Nat.zero_le _) hf.kept (by
    intro p hp; obtain rfl := List.mem_singleton.mp hp
    exact ⟨Mapped.keeps hC.1.1 hf.kept, hC.1.2⟩) (List.pairwise_pair.mpr (hl.apart0 hC.2))
  have hm : Match env closureS m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hf.match_rsp, by
      refine ⟨?_, trivial⟩
      show reg m .rbx = stackArg m0 0 + BitVec.ofInt 64 0
      rw [hbx]; simp⟩ trivial trivial trivial
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf nofun rfl hm fun st hm' hpc ↦ ?_
  have hcert : Match env (after b1 closureS) st.data := by rw [after_eq run_b1]; exact hm'
  obtain ⟨hsp, hmem, hstore, hnone⟩ := b1_ok
  have hk : SameOutside m.dmem st.data.dmem (EachRow.Hit m0 F N 8 1680) :=
    EachRow.hit_of_block (lo := 8) (hi := 1680) hl (by native_decide) (by native_decide) hcert hwf (by
      apply List.all_eq_true.mpr
      intro w hw
      have he := List.all_eq_true.mp hmem w hw
      simp only [Bool.and_eq_true] at he ⊢
      exact ⟨he.1.1, by simp [he.1.2, he.2]⟩)
  have hf' : FR m0 8 st.data := hf.step hl (by native_decide) (by native_decide)
    (reg_ptr hcert (r := .rsp) hsp) (hcert.kept hwf) hk (by native_decide)
  have harg (i : Nat) (hi : i < 3) : env.load 1 (8 * i) 8 = rowEnv m0 i := by
    rw [NativeRustcVmX64.Arrays.load8_eq]
    change (NativeRustcVm.wordOf m.dmem (off (stackArg m0 0) (8 * i))).toBitVec = _
    unfold rowEnv
    rw [NativeRustcVm.wordOf_congr (d := m0.dmem) fun j hj ↦ ?_]
    rw [off_add]
    exact same_input hl hf hC _ (by omega)
  have save (o : Nat) (ho : o + 8 ≤ F + 8) (v : Sym) (hw : StoreWord (after b1 closureS) (o, v)) :
      saved m0 st.data.dmem o (v.eval env) := NativeRustcVmX64.Transcript.wordAt_write hcert (r := 0) rfl ho hw
  have hlow : Low m0 st.data.dmem := by
    intro p hp'
    rcases List.mem_append.mp hp' with h | h
    · simp only [closureWords, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · have hv := save 8 (by native_decide) qBytesSym (hstore (8, qBytesSym) (by simp))
        have e : qBytesSym.eval env = qBytes (reg m0 .rdx).toNat := by
          have er : env.regs .r14 = reg m0 .rdx := h14
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, er]
          apply BitVec.eq_of_toNat_eq
          simp only [qBytes, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
          have : 2 ^ shiftCount .W64 (3#64) = 8 := by native_decide
          rw [this, Nat.mul_comm]
        rwa [e] at hv
      · have hv := save 16 (by native_decide) (.load 1 16 8) (hstore (16, .load 1 16 8) (by simp))
        rwa [show (Sym.load 1 16 8).eval env = rowEnv m0 2 from harg 2 (by native_decide)] at hv
      · have hv := save 24 (by native_decide) tabPtrSym (hstore (24, tabPtrSym) (by simp))
        have e : tabPtrSym.eval env = off (rowEnv m0 0) 8 := by
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, harg 0 (by native_decide)]
          exact BitVec.add_comm _ _
        rwa [e] at hv
      · have hv := save 32 (by native_decide) (.load 1 8 8) (hstore (32, .load 1 8 8) (by simp))
        rwa [show (Sym.load 1 8 8).eval env = rowEnv m0 1 from harg 1 (by native_decide)] at hv
      · have hv := save 40 (by native_decide) (.load 1 0 8) (hstore (40, .load 1 0 8) (by simp))
        rwa [show (Sym.load 1 0 8).eval env = rowEnv m0 0 from harg 0 (by native_decide)] at hv
    · have hpos : p.1 ∈ [48, 56, 64, 72, 80] := by
        simp only [entryWords, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
      have hlen : p.1 + 8 ≤ F + 8 := by have : F = 2496 := rfl; simp at hpos; omega
      exact NativeRustcVmX64.Arrays.wordAt_keep hcert (r := 0) rfl hlen (hnone _ hpos) (hs p h)
  have hpc' : st.pc = Host.addrOf (k + b2Offset) := by simpa only [PcOk, Nat.add_assoc, b1_next] using hpc
  obtain ⟨dm, pc⟩ := st
  change pc = _ at hpc'
  subst pc
  exact cont dm ⟨hf', hlow, Nat.zero_le _, fun _ _ h ↦ (Nat.not_lt_zero _ h).elim,
    rv hcert (r := .rax) (v := .lit 0) (by rw [after_eq run_b1]; rfl),
    (rv hcert (r := .r15) (v := .reg .r15) (by rw [after_eq run_b1]; rfl)).trans h15⟩

set_option maxHeartbeats 1400000 in

/-- The prologue's only callee clears the leaf array once, before the row loop. -/
theorem entry (hp : Placed code k) (h : EachRowFinalPre a q rows mu m0)
    (hms : Spec (label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost) {R : MachineState → Prop}
    (cont : ∀ m, Iter rows mu m0 0 m → Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hl := lay h
  obtain ⟨hwf, hm⟩ := entry_env (ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec) h
  refine exec_at (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf (fun _ _ ↦ rfl) rfl hm fun st hm' hpc ↦ ?_
  have hcert := after_eq run_b0 ▸ hm'
  obtain ⟨hsp, hslots, hmem, hstore⟩ := b0_ok
  have hf : FR m0 0 st.data := by
    refine ⟨?_, ?_, ?_, hm'.kept hwf⟩
    · exact (rv hcert hsp).trans (EachRow.eval_ptr0 0)
    · exact fun p hp ↦ hcert.bytesAt_write (r := 0) rfl (by have := (hslots p hp).1; omega) (hslots p hp).2
    · intro p hh
      refine hcert.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hh (.inl ?_)
      obtain ⟨hr, hn⟩ := hmem w hw
      rw [hr] at hb
      cases hb
      rw [hl.stack_iff]
      rw [hl.base] at h1 h2
      have := hl.sp; have := hl.le; omega
  have hdi : reg st.data .rdi = loc m0 1936 :=
    (rv hm' (v := .ptr 0 1936) rfl).trans (EachRow.eval_ptr0 1936)
  have hdx : (reg st.data .rdx).toNat = 512 := by rw [rv hm' (v := .lit 512) rfl]; rfl
  have hin := hf.whirIn_frame hl (o := 1936) (c := 512) (N' := 0) (by native_decide) (by native_decide) (by native_decide)
  have hP : MemsetPre st.data := by
    unfold MemsetPre
    rw [hdi, hdx]
    refine ⟨hf.stackOk hl (by native_decide), hin.1.1, hin.1.2, ?_⟩
    rw [hf.rsp0]
    simpa only [loc, off_zero] using
      local_apart hl (l := 1936) (n := 512) (r := 0) (c := 8) (by native_decide) (by native_decide) (.inr (by native_decide))
  have hbx : reg st.data .rbx = stackArg m0 0 :=
    (rv hm' (v := .load 0 2504 8) rfl).trans (EachRow.load_arg (F := F) 0 (fun _ _ ↦ rfl))
  refine call_then hpc hms hP fun u hpc' hsp' ⟨_, _, hso, hsv⟩ ↦ ?_
  have hs : SameOutside st.data.dmem u.data.dmem (EachRow.Hit m0 F N 1936 2448) :=
    EachRow.hit_of_call hl (by native_decide) (by native_decide) hf.rsp0 (N' := 0) (by native_decide) le_rfl (by decide : 1936 + 512 ≤ 2448)
      fun p hp ↦ hso p fun he ↦ hp (.inl ⟨⟨loc m0 1936, 512⟩, by simp, by rwa [hdi, hdx] at he⟩)
  have hf' : FR m0 8 u.data := hf.call hl (by native_decide) (by native_decide) hsp' hsv hs (by native_decide)
  have hl' : FrameWords m0 u.data.dmem (entryWords m0) := by
    intro p hp
    simp only [entryWords, List.mem_cons, List.not_mem_nil, or_false] at hp
    have save (o : Nat) (r : Reg64) (ho : 8 ≤ o) (hf : o + 8 ≤ 1936)
        (hw : StoreWord (after b0 entryS) (o, .reg r)) : saved m0 u.data.dmem o (reg m0 r) := by
      have hlen : o + 8 ≤ F + 8 + A := by have : F = 2496 := rfl; omega
      have hv : saved m0 st.data.dmem o (reg m0 r) :=
        NativeRustcVmX64.Transcript.wordAt_write hcert (r := 0) (o := o) (v := .reg r)
          (sz := F + 8 + A) (b := fb m0) rfl hlen hw
      exact EachRow.keep_frame hl (by native_decide) (by native_decide) hs ho (.inl (by rw [NativeRustcVm.length_wordBytes]; exact hf)) hv
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact save 48 .rdi (by native_decide) (by native_decide) (hstore _ (by simp))
    · exact save 56 .r8 (by native_decide) (by native_decide) (hstore _ (by simp))
    · exact save 64 .r9 (by native_decide) (by native_decide) (hstore _ (by simp))
    · exact save 72 .rsi (by native_decide) (by native_decide) (hstore _ (by simp))
    · exact save 80 .rcx (by native_decide) (by native_decide) (hstore _ (by simp))
  obtain ⟨dm, pc⟩ := u
  simp only [Nat.add_assoc, b0_next] at hpc'
  change pc = _ at hpc'
  subst pc
  exact start_locals h hp hf' hl' ((hsv.1 .rbx rfl).trans hbx)
    ((hsv.1 .r14 rfl).trans (rv hm' (v := .reg .rdx) rfl))
    ((hsv.1 .r15 rfl).trans ((rv hm' (v := .ptr 0 1936) rfl).trans (EachRow.eval_ptr0 1936))) cont

end
end NativeRustcVmX64.Whir.EachRowOfFinalLevel
