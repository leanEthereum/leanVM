module

public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Exec
public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Model
public import NativeRustcVmX64.Transcript.Glue
public import NativeRustcVm.Tables.Same

/-! Frame layout, saved inputs, and the common call/branch frames. -/

namespace NativeRustcVmX64.Whir.EachRowOfFinalLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.EachRowOfFinalLevel
open NativeRustcVm (WordAt WordsAt EWAt EWsAt Region)

set_option linter.concreteInstances false

@[expose] public section

abbrev fb (m0 : MachineData) := stackBelow m0 F
abbrev loc (m0 : MachineData) (o : Nat) := off (fb m0) o
abbrev FR (m0 : MachineData) (o : Nat) (m : MachineData) := EachRow.Fr m0 F N slots (fun _ ↦ False) o m
abbrev EnvF (m0 m : MachineData) (rs : List (BitVec 64 × Nat)) (ret : BitVec 64) := EachRow.envE m0 m F 0 rs (fun _ ↦ 0) ret
abbrev qsOf (m0 : MachineData) := (eachRowArgs m0).1
abbrev alphasOf (m0 : MachineData) := (eachRowArgs m0).2
abbrev foldedOf (m0 : MachineData) := slice m0 (rowEnv m0 1) (rowEnv m0 2)
abbrev okOf (rows : RowsW) (mu : Nat) (m0 : MachineData) :=
  EachRow.leafOk (reg m0 .rdi).toNat mu (alphasOf m0) (foldedOf m0) rows
abbrev qBytes (j : Nat) := BitVec.ofNat 64 (8 * j)
abbrev saved (m0 : MachineData) (d : DataMem) (o : Nat) (v : BitVec 64) := WordAt d (loc m0 o) (UInt64.ofBitVec v)

abbrev entryWords (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(48, reg m0 .rdi), (56, reg m0 .r8), (64, reg m0 .r9), (72, reg m0 .rsi), (80, reg m0 .rcx)]

abbrev closureWords (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(8, qBytes (reg m0 .rdx).toNat), (16, rowEnv m0 2), (24, off (rowEnv m0 0) 8),
    (32, rowEnv m0 1), (40, rowEnv m0 0)]

abbrev FrameWords (m0 : MachineData) (d : DataMem) (xs : List (Nat × BitVec 64)) :=
  ∀ p ∈ xs, saved m0 d p.1 p.2

abbrev Low (m0 : MachineData) (d : DataMem) := FrameWords m0 d (closureWords m0 ++ entryWords m0)

structure Iter (rows : RowsW) (mu : Nat) (m0 : MachineData) (j : Nat) (m : MachineData) : Prop where
  fr : FR m0 8 m
  low : Low m0 m.dmem
  bound : j ≤ (qsOf m0).size
  checked : ∀ i (h : i < (qsOf m0).size), i < j → okOf rows mu m0 (qsOf m0)[i] = true
  rax : reg m .rax = qBytes j
  r15 : reg m .r15 = loc m0 1936

abbrev Done (rows : RowsW) (mu : Nat) (m0 : MachineData) (st : MachineState) :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ EachRowFinalPost rows mu m0 st.data

end

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {mu : Nat} {m0 m d : MachineData}

theorem qs_size : (qsOf m0).size = (reg m0 .rdx).toNat := by simp [qsOf, eachRowArgs, wordSlice]

variable [Labels]

theorem lay (h : EachRowFinalPre a q rows mu m0) : EachRow.Lay m0 F A N :=
  ⟨h.1.1, by native_decide, by native_decide, h.1.2.1.1, h.1.2.1.2⟩

theorem pre_rows (h : EachRowFinalPre a q rows mu m0) : RowsAt m0.dmem (reg m0 .rcx) a q rows := h.1.2.2.1
theorem pre_rin (h : EachRowFinalPre a q rows mu m0) : WhirIn m0 (reg m0 .rcx) rowsBytes N := h.1.2.2.2.1
theorem pre_ain (h : EachRowFinalPre a q rows mu m0) : WhirIn m0 a.addr a.size N := h.1.2.2.2.2.1
theorem pre_qin (h : EachRowFinalPre a q rows mu m0) : WhirIn m0 q (8 * queryCap) N := h.1.2.2.2.2.2.1
theorem pre_sin (h : EachRowFinalPre a q rows mu m0) : WhirIn m0 (reg m0 .rsi) (8 * (reg m0 .rdx).toNat) N :=
  h.1.2.2.2.2.2.2.1
theorem pre_alphas (h : EachRowFinalPre a q rows mu m0) : SliceOk m0 (reg m0 .r8) (reg m0 .r9) N :=
  h.1.2.2.2.2.2.2.2.2.1
theorem pre_alpha_cap (h : EachRowFinalPre a q rows mu m0) : (reg m0 .r9).toNat ≤ NativeRustcVm.Whir.roundCap :=
  h.1.2.2.2.2.2.2.2.1
theorem pre_closure (h : EachRowFinalPre a q rows mu m0) : WhirIn m0 (stackArg m0 0) 24 N :=
  h.1.2.2.2.2.2.2.2.2.2
theorem pre_table (h : EachRowFinalPre a q rows mu m0) : WhirIn m0 (rowEnv m0 0) NativeRustcVm.Whir.tableBytes N :=
  h.2.2.2.1
theorem pre_folded (h : EachRowFinalPre a q rows mu m0) : SliceOk m0 (rowEnv m0 1) (rowEnv m0 2) N :=
  h.2.2.2.2.2.1

abbrev AllInputs (a : Region) (q : BitVec 64) (m0 : MachineData) := eachRowInputs a q m0 ++
  [(rowEnv m0 0, NativeRustcVm.Whir.tableBytes), (rowEnv m0 1, 24 * (rowEnv m0 2).toNat)]

theorem pre_got (h : EachRowFinalPre a q rows mu m0) : GotAt m0 N (AllInputs a q m0) ["memcpy", "memset"] :=
  h.2.2.2.2.2.2

theorem got_nw (h : EachRowFinalPre a q rows mu m0) : ∀ p ∈ AllInputs a q m0, NoWrap p.1 p.2 := by
  intro p hp
  simp only [AllInputs, eachRowInputs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pre_rin h).1.2
  · exact (pre_ain h).1.2
  · exact (pre_qin h).1.2
  · exact (pre_sin h).1.2
  · exact (pre_alphas h).1.2
  · have hh := (lay h).top
    unfold NoWrap
    have e : (rspOf m0 + 8#64).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by change _ + 8 + 8 ≤ _ at hh; omega)
    rw [e]; exact hh
  · exact (pre_closure h).1.2
  · exact (pre_table h).1.2
  · exact (pre_folded h).1.2

abbrev Scratch (m0 : MachineData) := EachRow.Hit m0 F N 88 2448

omit [Labels] in
/-- The spill words are all below the scratch buffers. -/
theorem Low.keep {d d' : DataMem} (hl : EachRow.Lay m0 F A N) (hs : SameOutside d d' (Scratch m0))
    (hp : Low m0 d) : Low m0 d' := by
  intro p hp'
  have he : 8 ≤ p.1 ∧ p.1 + 8 ≤ 88 := by
    simp only [closureWords, entryWords, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact EachRow.keep_frame hl (lo := 88) (hi := 2448) (by native_decide) (by native_decide) hs he.1
    (.inl (by rw [NativeRustcVm.length_wordBytes]; exact he.2)) (hp p hp')

theorem frame_env {ret : BitVec 64} (hl : EachRow.Lay m0 F A N) (hf : FR m0 8 m) :
    (EnvF m0 m [] ret).WF ∧ Match (EnvF m0 m [] ret) frameS m :=
  ⟨EachRow.envE_wf hl (Nat.zero_le _) hf.kept (by simp) (List.pairwise_singleton _ _),
    match_ofMachine ⟨rfl, trivial⟩ ⟨hf.match_rsp, trivial⟩ trivial trivial trivial⟩

theorem rv {env : Env} {T : SState} {r : Reg64} {v : Sym} (hm : Match env T m)
    (hr : T.reg r = some v) : reg m r = v.eval env := hm.regs _ _ hr

theorem reg_ptr {old : MachineData} {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {T : SState} {o : Nat}
    {r : Reg64} (hm : Match (EnvF m0 old rs ret) T m) (hr : T.reg r = some (.ptr 0 (o : Int))) :
    reg m r = loc m0 o := (rv hm hr).trans (EachRow.eval_ptr0 o)

theorem reg_word {old : MachineData} {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {T : SState}
    {o : Nat} {v : BitVec 64} {r : Reg64} (hm : Match (EnvF m0 old rs ret) T m)
    (hr : T.reg r = some (.load 0 o 8)) (hw : saved m0 old.dmem o v) : reg m r = v :=
  (rv hm hr).trans (NativeRustcVmX64.Arrays.load_word hw)

omit [Labels] in
theorem same_input (hl : EachRow.Lay m0 F A N) {o : Nat} (hf : FR m0 o m) {x : BitVec 64} {n : Nat}
    (hin : WhirIn m0 x n N) : NativeRustcVm.Layout.Same m0.dmem m.dmem x n :=
  hf.input_same hl hin fun _ _ h ↦ h

omit [Labels] in
theorem frame_apart (hl : EachRow.Lay m0 F A N) {x : BitVec 64} {n o c : Nat}
    (hin : WhirIn m0 x n N) (hoc : o + c ≤ F) : Apart (loc m0 o) c x n := by
  have h0 := hl.apart0 hin.2
  have e := hl.addr (o := o) (by omega)
  unfold Apart at h0 ⊢
  rw [hl.base] at h0
  rw [e]
  omega

omit [Labels] in
theorem local_apart (hl : EachRow.Lay m0 F A N) {l n r c : Nat}
    (hl' : l + n ≤ F) (hr : r + c ≤ F) (hd : l + n ≤ r ∨ r + c ≤ l) :
    Apart (loc m0 l) n (loc m0 r) c := by
  unfold Apart
  rw [hl.addr (o := l) (by omega), hl.addr (o := r) (by omega)]
  omega

/-- The GOT hypotheses at a call admit subregions of original inputs and local buffers. -/
theorem got_callee (h : EachRowFinalPre a q rows mu m0) {N' : Nat} (hf : FR m0 0 m)
    (hle : F + N' ≤ N) {areas : List (BitVec 64 × Nat)} {symbols : List Label}
    (hsy : List.Sublist symbols ["memcpy", "memset"])
    (ha : ∀ p ∈ areas, (∃ o, p.1 = loc m0 o ∧ o + p.2 ≤ F) ∨
      ∃ r ∈ AllInputs a q m0, r.1.toNat ≤ p.1.toNat ∧ p.1.toNat + p.2 ≤ r.1.toNat + r.2) : GotAt m N' areas symbols := by
  have hl := lay h
  apply hf.got_callee hl ((pre_got h).symbols hsy) (got_nw h) (by intro x h; cases h) hle
  intro p hp
  rcases ha p hp with ⟨o, ho, hb⟩ | he
  · refine ⟨(stackBelow m0 N, N + 8), by simp, ?_, ?_⟩
    · change (stackBelow m0 N).toNat ≤ p.1.toNat
      rw [ho, hl.addr (by omega), hl.baseN]
      have := hl.le; omega
    · change p.1.toNat + p.2 ≤ (stackBelow m0 N).toNat + (N + 8)
      rw [ho, hl.addr (by omega), hl.baseN]
      have := hl.le; have := hl.sp; omega
  · obtain ⟨r, hr, h0, h1⟩ := he
    exact ⟨r, List.mem_cons_of_mem _ hr, h0, h1⟩
omit [Labels] in

/-- Each specialized callee writes only its bounded local results and its own stack. -/
theorem call_scratch (hl : EachRow.Lay m0 F A N) (hf : FR m0 0 m) {N' : Nat} (hle : F + N' ≤ N)
    {rs : List Region} (hrs : ∀ r ∈ rs, ∃ o, r.addr = loc m0 o ∧ 88 ≤ o ∧ o + r.size ≤ 2448)
    (hs : ChangesIn m d N' rs) : SameOutside m.dmem d.dmem (Scratch m0) := by
  intro p hp
  refine hs p fun h ↦ hp ?_
  change EachRow.Hit m0 F N 88 2448 p
  rw [hl.hit_iff (by decide : 88 ≤ 2448) (by decide : 2448 ≤ F)]
  rcases h with ⟨r, hr, hR⟩ | h
  · obtain ⟨o, he, hlo, hhi⟩ := hrs r hr
    have hF : 2448 ≤ F := by native_decide
    have en := hl.addr (o := o) (by omega)
    change InRange r.addr r.size p at hR
    rw [he, Sym.inRange_iff (by rw [en]; have := hl.sp; have := (rspOf m0).isLt; omega), en] at hR
    exact .inl (by omega)
  · have en := hf.stackBelow_toNat hl hle
    have := hl.sp
    have := hl.le
    rw [Sym.inRange_iff (by rw [en]; have := (rspOf m0).isLt; omega), en] at h
    exact .inr (by omega)
end

public section

variable {m0 : MachineData}

/-- Run the argument block and its callee, keeping all the outer loop's spills. -/
theorem direct_call [Host] {k j Sc : Nat} {st : MachineState} {R : MachineState → Prop}
    {ds : List Directive} {l : Label} {B T : SState} {rest : List (BitVec 64 × Nat)}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hl : EachRow.Lay m0 F A N) (hf : FR m0 8 st.data) (low : Low m0 st.data.dmem) (_hle : F + Sc ≤ N)
    (hcode : ds.IsInfixAt Host.prog (k + j)) (hpc : st.pc = Host.addrOf (k + j))
    (hex : exec ds B = some (T, .call l)) (hsp : T.reg .rsp = some (.ptr 0 0))
    (hmem : onlyCallSlot T = true)
    (hwf : (EnvF m0 st.data rest (Host.addrOf (k + j + ds.length)).toBitVec).WF)
    (hm : Match (EnvF m0 st.data rest (Host.addrOf (k + j + ds.length)).toBitVec) B st.data)
    (hspec : Spec (label l) P Q)
    (hpre : ∀ mc, Match (EnvF m0 st.data rest (Host.addrOf (k + j + ds.length)).toBitVec) T mc →
      FR m0 0 mc → SameOutside st.data.dmem mc.dmem (EachRow.Hit m0 F N 88 88) → P mc)
    (hpost : ∀ mc d, Match (EnvF m0 st.data rest (Host.addrOf (k + j + ds.length)).toBitVec) T mc →
      FR m0 0 mc → Q mc d → Saved mc d ∧ SameOutside mc.dmem d.dmem (Scratch m0))
    (cont : ∀ mc d, d.pc = Host.addrOf (k + j + ds.length) → FR m0 8 d.data → Low m0 d.data.dmem →
      Match (EnvF m0 st.data rest (Host.addrOf (k + j + ds.length)).toBitVec) T mc → FR m0 0 mc → Saved mc d.data →
      Q mc d.data → SameOutside st.data.dmem mc.dmem (EachRow.Hit m0 F N 88 88) → Eventually (step1 Host.exe) R d) :
    Eventually (step1 Host.exe) R st := by
  refine exec_at hcode hex hwf (fun _ _ ↦ rfl) hpc hm fun mc hm' hpc' ↦ ?_
  have hs : SameOutside st.data.dmem mc.data.dmem (EachRow.Hit m0 F N 88 88) :=
    EachRow.hit_of_block (lo := 88) (hi := 88) hl (by native_decide) (by native_decide) hm' hwf (by
      apply List.all_eq_true.mpr
      intro w hw
      have he := List.all_eq_true.mp hmem w hw
      simp only [Bool.and_eq_true] at he ⊢
      exact ⟨he.1, by simp [he.2]⟩)
  have hf' : FR m0 0 mc.data := hf.step hl (by native_decide) (by native_decide) (reg_ptr hm' (r := .rsp) hsp)
    (hm'.kept hwf) hs (by native_decide)
  refine call_then hpc' hspec (hpre mc.data hm' hf' hs) fun m' hpc'' hsp' hq ↦ ?_
  obtain ⟨hsv, hs'⟩ := hpost mc.data m'.data hm' hf' hq
  have hkeep : SameOutside st.data.dmem m'.data.dmem (Scratch m0) := fun p hp ↦
    (hs' p hp).trans (hs p fun he ↦ hp (he.elim (fun h ↦ False.elim (Nat.not_lt_zero _ h)) .inr))
  exact cont mc.data m' hpc'' (hf'.call hl (by native_decide) (by native_decide) hsp' hsv hs' (by native_decide))
    (low.keep hl hkeep) hm' hf' hsv hq hs

end

end NativeRustcVmX64.Whir.EachRowOfFinalLevel
