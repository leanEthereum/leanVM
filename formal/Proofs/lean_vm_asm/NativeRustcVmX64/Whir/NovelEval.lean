module

public import NativeRustcVmX64.Whir.NovelEval.Sum
public import Bridge.NativeRustcVmX64.Code.Vm.Kmul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmX64.Code.Vm.NovelEval.Names

public meta import Bridge.NativeRustcVmX64.Code.Vm.NovelEval
public meta import NativeRustcVmX64.Whir.MathFrame
public meta import NativeRustcVmX64.Whir.NovelEval.Exec

/-! The exact x86-64 `novel_eval` contract, from the prologue to the tagged cubic result. -/

namespace NativeRustcVmX64.Whir.NovelEval

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.NovelEval NativeVm.Model
open NativeRustcVm.Whir NativeRustcVmX64.Whir.Leaf
open NativeRustcVm (Region WordAt WordsAt wordOf)
open NativeRustcVm.Transcript (off OptEWAt)
open NativeRustcVmX64.Field (midS frameS frameEnv frame_wf match_frame)
open NativeRustcVmX64.Arrays (stackOk_mono load8_eq wordAt_of_write ewAt_of_writes eval_reg
  eval_lit eval_load eval_add wf_two apart_symm not_inRange_of_apart)

open NativeRustcVmX64.Ring NativeRustcVmX64.Program
open NativeRustcVmX64.Transcript (after after_eq)
open NativeRustcVmX64.Arrays (keepsRegs freeRegs)

@[expose] public section

def b53a := b53.take 2
def b53b := b53.drop 2

def tagS := init [8] [(.r15, .ptr 0 0)]
def outS := init [F + 8, 32] [(.rsp, .ptr 0 8)] [] [] [(.load 0 120 8, 1, 0)]

end

set_option Elab.async false

sym_block run_b12 := exec b12 (init [])
sym_block run_b46 := exec b46 (init [])
sym_block run_b47 := exec b47 (midS F)
sym_block run_b52 := exec b52 outS
sym_block run_b53a := exec b53a tagS
sym_block run_b53b := exec b53b (midS F)

public section

theorem b47_write : keepsRegs ts (after b47 ts) (freeRegs slots) = true ∧
    (∀ w ∈ (after b47 ts).mem, w.r = 0 ∧ w.off + w.n ≤ 40) ∧
    (∀ i < 8, findWrite 0 (32 + i) (after b47 ts).mem = some (.reg .rbp, i)) := by native_decide

theorem b52_write : keepsRegs outS (after b52 outS) (freeRegs slots) = true ∧
    (∀ w ∈ (after b52 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 32) ∧
    (∀ i < 8, findWrite 1 (8 + i) (after b52 outS).mem = some (.reg .r15, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) (after b52 outS).mem = some (.reg .r13, i)) ∧
    (∀ i < 8, findWrite 1 (24 + i) (after b52 outS).mem = some (.reg .rbp, i)) := by native_decide

theorem b53a_write : keepsRegs tagS (after b53a tagS) (freeRegs slots) = true ∧
    (∀ w ∈ (after b53a tagS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (∀ i < 8, findWrite 0 i (after b53a tagS).mem = some (.reg .rbx, i)) := by native_decide

theorem b53b_restores : Arrays.restores slots F (after b53b ts) = true ∧ (after b53b ts).mem = [] := by
  native_decide

variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0a.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.NovelEval.b0Offset) ∧
    b0b.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.NovelEval.b0Offset + b0a.length) := by
  have h := b0_in_code.trans hp.1 (by simp [b0])
  rw [← List.take_append_drop 8 b0] at h
  exact h.append
theorem hb52 (hp : Placed code k) : b52.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.NovelEval.b52Offset) :=
  b52_in_code.trans hp.1 (by simp [b52])
theorem hb53 (hp : Placed code k) : b53a.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.NovelEval.b53Offset) ∧
    b53b.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.NovelEval.b53Offset + b53a.length) := by
  have h := b53_in_code.trans hp.1 (by simp [b53])
  rw [← List.take_append_drop 2 b53] at h
  exact h.append

/-- `novel_eval`'s postcondition, reached. -/
abbrev Post (m0 : MachineData) (s : MachineState) : Prop :=
  s.pc = retOf m0 ∧ rspOf s.data = rspOf m0 + 8#64 ∧ NovelEvalPost m0 s.data

/-- The output's frame. -/
abbrev OFrame (m0 st : MachineData) : Prop :=
  Frame m0 F novelEvalStack slots [⟨reg m0 .rdi, 32⟩] st

/-- **The tag and the epilogue** (`b53a`, `b53b`): RBX the tag, R15 the output, the value (for
`Some`) already stored. -/
theorem finish (hp : Placed code k) {m0 : MachineData} (hpre : NovelEvalPre m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.NovelEval.b53Offset)) (hfr : OFrame m0 st.data)
    (hr15 : reg st.data .r15 = reg m0 .rdi) {v : Option EW}
    (htag : reg st.data .rbx = BitVec.ofNat 64 (if v.isSome then 1 else 0))
    (hval : ∀ x, v = some x → NativeRustcVm.EWAt st.data.dmem (off (reg m0 .rdi) 8) x)
    (hv : v = if (reg m0 .rdx).toNat ≤ foldedCap then
      some (novelEval (slice m0 (reg m0 .rsi) (reg m0 .rdx))
        (wordSlice m0 (reg m0 .rcx) (reg m0 .r8).toNat)) else none) :
    Eventually (step1 Host.exe) (Post m0) st := by
  obtain ⟨hS, hcs, hwh, hout, _⟩ := hpre
  have hF : F ≤ novelEvalStack := by native_decide
  have hrd : Readable st.data (reg m0 .rdi) 8 := Readable.keep (Readable.mono hout.1 (by omega)) hfr.kept
  have hwf : (Env.ofMachine st.data [(reg m0 .rdi, 8)]).WF :=
    Env.wf_of ⟨⟨hrd.1, hrd.2⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine st.data [(reg m0 .rdi, 8)]) tagS st.data :=
    match_ofMachine ⟨rfl, trivial⟩
      ⟨show reg st.data .r15 = reg m0 .rdi + BitVec.ofInt 64 0 by
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hr15, trivial⟩
      trivial trivial trivial
  refine exec_at (hb53 hp).1 run_b53a hwf (by intro l h; cases h) hpc hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hk1, hw1, hv1⟩ := after_eq run_b53a ▸ b53a_write
  have hfr1 : OFrame m0 st1.data := hfr.of_write hm hm1 hwf rfl hk1 (r := 0) rfl le_rfl hw1
    (fun p h ↦ .inl (inAny_one (Arrays.inRange_sub hout.1.2 (c := 0) (m := 8) (by omega)
      (by rwa [NativeRustcVm.addr_add_zero]))))
    fun q hq i hi ↦ by
      rw [addr_add]
      exact not_inRange_of_apart (Arrays.apart_mono (apart_symm (apart_frame' hS hF hout.2))
        (n'' := 8) (by omega)) (frame_ok hS hF).2.1
        (NativeRustcVm.NoWrap.mono hout.1.2 (by omega)) (by have := slots_ok q hq; omega)
  have hso1 := same_region_le hm1 hwf (r := 0) rfl le_rfl hw1
  have htag1 : WordAt st1.data.dmem (reg m0 .rdi) (if v.isSome then 1 else 0) := by
    have := wordAt_of_write hm1 (r := 0) (o := 0) rfl (by native_decide) (v := .reg .rbx)
      (by simpa only [Nat.zero_add] using hv1)
    rw [NativeRustcVm.addr_add_zero, eval_reg, Env.ofMachine_regs,
      show st.data.regs.get64 .rbx = _ from htag] at this
    convert this using 1
    split <;> rfl
  -- `b53b`
  have hpc1' : st1.pc = Host.addrOf (k + NativeRustcVmX64.Vm.NovelEval.b53Offset + b53a.length) := hpc1
  have hwf2 := hfr1.wf (vars := fun _ ↦ 0) (ret := 0) hS hF
  refine exec_at (hb53 hp).2 run_b53b hwf2 (by intro l h; cases h) hpc1' hfr1.mid_match
    fun st2 hm2 hpc2 ↦ .done _ ?_
  obtain ⟨hpc', hrsp', hdm, hsaved⟩ := hfr1.done hS hF (out_one hout) hm2 hpc2
    (after_eq run_b53b ▸ b53b_restores).1 (after_eq run_b53b ▸ b53b_restores).2
  refine ⟨hpc', hrsp', ?_, fun p hp ↦ by rw [hdm]; exact hfr1.same p hp, hsaved⟩
  show OptEWAt st2.data.dmem (reg m0 .rdi) _
  rw [← hv, hdm]
  cases hvv : v with
  | none => rw [hvv] at htag1; exact htag1
  | some x =>
    rw [hvv] at htag1
    refine ⟨htag1, NativeRustcVm.BytesAt.of_sameOutside_apart (hval x hvv) hso1 ?_
      (NativeRustcVm.NoWrap.sub hout.1.2 (by rw [NativeRustcVm.length_ewBytes]))
      (NativeRustcVm.NoWrap.mono hout.1.2 (by omega))⟩
    rw [NativeRustcVm.length_ewBytes]
    have := hout.1.2
    unfold NoWrap at this
    unfold NativeRustcVm.Apart off
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- **The sum stored** (`b52`), then the tag and the epilogue. -/
theorem store (hp : Placed code k) {m0 : MachineData} (hpre : NovelEvalPre m0) (hc : cnt m0 ≤ 32)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.NovelEval.b52Offset)) (hD : Done m0 st.data) :
    Eventually (step1 Host.exe) (Post m0) st := by
  have hpre' := hpre
  obtain ⟨hS, hcs, hwh, hout, _⟩ := hpre'
  have hF : F ≤ novelEvalStack := by native_decide
  have hfr : OFrame m0 st.data := frame_mono hD.fr
  have hwf : (Env.ofMachine st.data [(stackBelow m0 F, F + 8), (reg m0 .rdi, 32)]).WF :=
    wf_two (stackOk_mono hS hF) hfr.kept (Readable.keep hout.1 hfr.kept)
      (apart_symm (apart_frame' hS hF hout.2))
  have hm : Match (Env.ofMachine st.data [(stackBelow m0 F, F + 8), (reg m0 .rdi, 32)]) outS
      st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hfr.rsp, trivial⟩ trivial trivial
      ⟨by
        show (Sym.load 0 120 8).eval (Env.ofMachine st.data [(stackBelow m0 F, F + 8),
          (reg m0 .rdi, 32)]) = reg m0 .rdi + BitVec.ofInt 64 0
        rw [eval_load, load8_eq]
        show (wordOf st.data.dmem (fbOf m0 + BitVec.ofNat 64 120)).toBitVec = _
        rw [NativeRustcVm.wordOf_of_wordAt hD.out, UInt64.toBitVec_ofBitVec,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩
  refine exec_at (hb52 hp) run_b52 hwf (by intro l h; cases h) hpc hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hk1, hw1, hv8, hv16, hv24⟩ := after_eq run_b52 ▸ b52_write
  have hfr1 : OFrame m0 st1.data := hfr.of_write hm hm1 hwf rfl hk1 (r := 1) rfl le_rfl hw1
    (fun p h ↦ .inl (inAny_one h))
    fun q hq i hi ↦ by
      rw [addr_add]
      exact not_inRange_of_apart (apart_symm (apart_frame' hS hF hout.2)) (frame_ok hS hF).2.1
        hout.1.2 (by have := slots_ok q hq; omega)
  have hval := ewAt_of_writes hm1 (r := 1) (o := 8) rfl (by native_decide) hv8 hv16 hv24
  rw [eval_reg, eval_reg, eval_reg, Env.ofMachine_regs, Env.ofMachine_regs, Env.ofMachine_regs,
    show st.data.regs.get64 .r15 = _ from hD.acc.c0, show st.data.regs.get64 .r13 = _ from hD.acc.c1,
    show st.data.regs.get64 .rbp = _ from hD.acc.c2] at hval
  have he : ewArg (accOf m0 (lenOf m0)).c0.toBitVec (accOf m0 (lenOf m0)).c1.toBitVec
      (accOf m0 (lenOf m0)).c2.toBitVec = accOf m0 (lenOf m0) := by cases accOf m0 (lenOf m0); rfl
  rw [he] at hval
  have hr15 : reg st1.data .r15 = reg m0 .rdi := by
    refine (hm1.regs .r15 _ rfl).trans ?_
    rw [eval_load, load8_eq]
    show (wordOf st.data.dmem (fbOf m0 + BitVec.ofNat 64 120)).toBitVec = _
    rw [NativeRustcVm.wordOf_of_wordAt hD.out, UInt64.toBitVec_ofBitVec]
  have hc' : (reg m0 .rdx).toNat ≤ foldedCap := hc
  refine finish hp hpre hpc1 hfr1 hr15 (v := some (accOf m0 (lenOf m0)))
    ((hm1.regs .rbx _ rfl).trans rfl) (fun x hx ↦ ?_) ?_
  · cases hx
    exact hval
  · rw [novelEval_eq']
    simp only [hc', ↓reduceIte]

section
variable {m0 : MachineData}

/-- Template names for the saved registers are their indices in the push-slot list. -/
abbrev savedVar (p : Nat × Reg64) : Sym := .var (slots.idxOf p)

omit [Host] in
theorem savedVal {p : Nat × Reg64} (hp : p ∈ slots) : vals m0 (slots.idxOf p) = reg m0 p.2 := by
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [Host] in
theorem savedFind (n : Nat) {p : Nat × Reg64} (hp : p ∈ slots) {i : Nat} (hi : i < 8) :
    findWrite 0 (p.1 + i) (basisW n) = some (savedVar p, i) := by
  have hw : ∀ p ∈ slots, ∀ i < 8, findWrite 0 (p.1 + i) (outW :: savedW) = some (savedVar p, i) := by
    native_decide
  change findWrite 0 (p.1 + i) ((outW :: savedW) ++ _) = _
  rw [findWrite_append, hw p hp i hi]; rfl

omit [Host] in
theorem baseFind {n i u : Nat} (hi : i < n) (hu : u < 8) :
    findWrite 0 (128 + 8 * i + u) ((List.range n).map baseW) = some (.var (32 + i), u) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, findWrite_append]
    by_cases h : i < n
    · rw [ih h]; rfl
    · have h' : i = n := by omega
      subst n
      have hn : findWrite 0 (128 + 8 * i + u) ((List.range i).map baseW) = none := by
        cases hh : findWrite 0 (128 + 8 * i + u) ((List.range i).map baseW) with
        | none => rfl
        | some z =>
          obtain ⟨w, hw, _, _, hlt, _, _⟩ := findWrite_spec (v := z.1) (t := z.2) hh
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
          simp only [List.mem_range] at hj
          change 128 + 8 * i + u < 128 + 8 * j + 8 at hlt
          omega
      rw [hn]
      change findWrite 0 (128 + 8 * i + u) [baseW i] = _
      rw [findWrite_cons]
      have ho : 128 + 8 * i ≤ 128 + 8 * i + u ∧ 128 + 8 * i + u < 128 + 8 * i + 8 := by omega
      simp [baseW, ho.1, ho.2]

omit [Host] in
theorem basisFind {n i u : Nat} (hn : n ≤ 32) (hi : i < n) (hu : u < 8) :
    findWrite 0 (128 + 8 * i + u) (basisW n) = some (.var (32 + i), u) := by
  have hs : findWrite 0 (128 + 8 * i + u) (outW :: savedW) = none := by
    simp only [outW, savedW, slots, List.zipIdx, List.map, findWrite_cons]
    repeat first | rw [ite_neg (by omega)] | rfl
  change findWrite 0 (128 + 8 * i + u) ((outW :: savedW) ++ _) = _
  rw [findWrite_append, hs]
  exact baseFind hi hu

omit [Host] in
theorem valsBasis {i : Nat} (hi : i < (basisOf m0 (wn m0)).size) (h32 : i < 32) :
    vals m0 (32 + i) = ((basisOf m0 (wn m0))[i]).toBitVec := by
  simp only [vals, show ¬32 + i < 6 by omega, show 32 + i ≠ 6 by omega, show 32 + i ≠ 7 by omega,
    show 32 + i ≠ 8 by omega, show 32 + i ≠ 9 by omega, show 32 + i ≠ 10 by omega,
    show 32 + i < 64 by omega, ite_true, ite_false, show 32 + i - 32 = i by omega,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]

/-- Read the completed basis back from a template without expanding the dynamically sized suffix. -/
theorem basisBnd {T : SState} {d : MachineData} {n : Nat} (hn : n ≤ 32)
    (hs : (basisOf m0 (wn m0)).size = n) (hm : Bnd m0 F N [] ro T (vals m0) d)
    (hw : T.mem = basisW n) : BasisAt m0 d := by
  unfold BasisAt
  rw [NativeRustcVm.wordsAt_iff]
  intro i hi
  rw [Array.getElem_toList, addr_add]
  have he := wordAt_of_write (hm.mt 0) (r := 0) (o := 128 + 8 * i) (sz := F + 8) rfl
    (by rw [Array.length_toList, hs] at hi; unfold F; omega)
    (v := .var (32 + i)) (by rw [hw]; exact fun u hu ↦ basisFind hn (by simpa [hs] using hi) hu)
  change WordAt d.dmem (fbOf m0 + BitVec.ofNat 64 (128 + 8 * i)) (.ofBitVec (vals m0 (32 + i))) at he
  rwa [valsBasis (by simpa using hi) (by rw [Array.length_toList, hs] at hi; omega), UInt64.ofBitVec_toBitVec] at he

theorem toFrame {T : SState} {d : MachineData} (hm : Bnd m0 F N [] ro T (vals m0) d)
    (hr : T.reg .rsp = some (.ptr 0 8))
    (hw : ∀ p ∈ slots, ∀ i < 8, findWrite 0 (p.1 + i) T.mem = some (savedVar p, i)) : NFrame m0 d := by
  refine ⟨(hm.mt 0).regs .rsp _ hr, ?_, ?_, ?_, hm.kept⟩
  · intro p hp
    have hb := (hm.mt 0).bytesAt_write (r := 0) (o := p.1) (sz := F + 8) rfl
      (by have := slots_ok p hp; omega) (hw p hp)
    change NativeRustcVm.BytesAt d.dmem (fbOf m0 + BitVec.ofNat 64 p.1)
      ((List.range 8).map (byteOf (vals m0 (slots.idxOf p)))) at hb
    rwa [savedVal hp] at hb
  · intro r hr hn
    have : r ∈ slots.map (·.2) := by cases r <;> simp_all [calleeSaved, slots]
    exact absurd this hn
  · intro p hp
    exact hm.same p (fun h ↦ h.elim (fun h ↦ hp (.inr h)) (fun h ↦ (noOut h).elim))

theorem asFrame {T : SState} {d : MachineData} {n : Nat} (hm : Bnd m0 F N [] ro T (vals m0) d)
    (hr : T.reg .rsp = some (.ptr 0 8)) (hw : T.mem = basisW n) : NFrame m0 d :=
  toFrame hm hr (fun _ hp _ hi ↦ hw ▸ savedFind n hp hi)

theorem outBnd {T : SState} {d : MachineData} {n : Nat} (hm : Bnd m0 F N [] ro T (vals m0) d)
    (hw : T.mem = basisW n) : OutPtr m0 d := by
  apply wordAt_of_write (hm.mt 0) (r := 0) (o := 120) (sz := F + 8) rfl (by native_decide) (v := .var 10)
  rw [hw]
  intro i hi
  have h : ∀ i < 8, findWrite 0 (120 + i) [outW] = some (.var 10, i) := by native_decide
  change findWrite 0 (120 + i) ([outW] ++ _) = _
  rw [findWrite_append, h i hi]; rfl

omit [Host] in
theorem acc_zero : accOf m0 0 = 0 := novelAcc_zero _ _

theorem from47 (hp : Placed code k) (hkmul : Spec (Labels.label scalarLabel) KmulPre KmulPost)
    (hpre : NovelEvalPre m0) (hn : (basisOf m0 (wn m0)).size ≤ 32) (hl : 0 < lenOf m0)
    {d : MachineState} (hpc : d.pc = Host.addrOf (k + b47Offset)) (hf : NFrame m0 d.data)
    (ho : OutPtr m0 d.data) (hb : BasisAt m0 d.data)
    (hcount : reg d.data .rbp = BitVec.ofNat 64 (lenOf m0)) (hcs : reg d.data .r14 = reg m0 .rsi) :
    Eventually (step1 Host.exe) (fun d' ↦ d'.pc = Host.addrOf (k + b52Offset) ∧ Done m0 d'.data) d := by
  have hS := hpre.1
  have hF : F ≤ N := by native_decide
  have hwf := hf.wf (vars := fun _ ↦ 0) (ret := 0) hS hF
  refine exec_at (b47_in_code.trans hp.1 (by native_decide)) run_b47 hwf (by intro l h; cases h) hpc
    hf.mid_match fun d' hm hpc' ↦ ?_
  obtain ⟨hk, hw, hlen⟩ := after_eq run_b47 ▸ b47_write
  have hf' : NFrame m0 d'.data := hf.of_write hf.mid_match hm hwf rfl hk (r := 0) rfl
    (len := 40) (by native_decide) hw (fun p h ↦ .inr (inRange_frame hS hF (by native_decide) h))
    fun p hp i hi ↦ by
      rw [addr_add]
      have hslot := slots_ok p hp
      have hn := (frame_ok hS hF).2.1
      unfold NoWrap at hn
      exact Arrays.not_inRange_above (by omega) (by omega)
  have keep {o : Nat} {bs : List UInt8} (h40 : 40 ≤ o) (hle : o + bs.length ≤ F + 8)
      (hs : NativeRustcVm.BytesAt d.data.dmem (fbOf m0 + BitVec.ofNat 64 o) bs) :
      NativeRustcVm.BytesAt d'.data.dmem (fbOf m0 + BitVec.ofNat 64 o) bs :=
    bytesAt_block hm hwf (r := 0) rfl hle (fun w h ↦ ⟨(hw w h).1, .inl ((hw w h).2.trans h40)⟩) hs
  have hlen' : LenAt m0 d'.data := by
    have h := wordAt_of_write hm (r := 0) (o := 32) rfl (by native_decide) hlen
    change WordAt d'.data.dmem (fbOf m0 + BitVec.ofNat 64 32) (.ofBitVec (reg d.data .rbp)) at h
    rw [hcount] at h
    exact h
  have h0 : LoopInv m0 0 d'.data :=
    ⟨hf', keep (by native_decide) (by rw [NativeRustcVm.length_wordBytes]; native_decide) ho,
      keep (by native_decide) (by rw [basisByteLen m0]; change 128 + 8 * (basisOf m0 (wn m0)).size ≤ 440; omega) hb,
      hlen', hm.regs .rbx _ rfl,
      by
        refine (hm.regs .r14 _ rfl).trans ?_
        rw [eval_add, eval_reg, eval_lit]
        change 16#64 + reg d.data .r14 = reg m0 .rsi + 0#64 + 16#64
        rw [hcs, BitVec.add_zero, BitVec.add_comm],
      by rw [acc_zero]; exact ⟨hm.regs .r15 _ rfl, hm.regs .r13 _ rfl, hm.regs .rbp _ rfl⟩, hl⟩
  have hpc48 : d'.pc = Host.addrOf (k + b48Offset) := by
    simpa only [PcOk, Nat.add_assoc, show b47Offset + b47.length = b48Offset by native_decide] using hpc'
  refine Sym.loop (tr := step1 Host.exe)
    (fun n (s : MachineState) ↦ ∃ t, n = lenOf m0 - t ∧ s.pc = Host.addrOf (k + b48Offset) ∧ LoopInv m0 t s.data)
    ?_ (n := lenOf m0) (s := d') ⟨0, by simp, hpc48, h0⟩
  intro n s hs
  obtain ⟨t, hnt, hpc, h⟩ := hs
  subst n
  exact (sumTurn hp hkmul hpre hn hpc h).mono fun _ hs ↦ hs.elim
    (fun ⟨hpc, hh⟩ ↦ .inr ⟨lenOf m0 - (t + 1), by have := h.lt; omega, t + 1, rfl, hpc, hh⟩) Or.inl

theorem runSum (hp : Placed code k) (hkmul : Spec (Labels.label scalarLabel) KmulPre KmulPost)
    (hpre : NovelEvalPre m0) {d : MachineState} (h : Ready m0 k d) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b52Offset) ∧ Done m0 s.data) d := by
  rcases h with ⟨n, hn, hcntPos, hs, hpc, hb, _⟩ | ⟨hs, h⟩
  · have hf := asFrame (n := n) hb rfl rfl
    have hbn := basisBnd hn hs hb rfl
    have hou := outBnd (n := n) hb rfl
    have hcnt : reg d.data .rbp = reg m0 .rdx := (hb.mt 0).regs .rbp _ rfl
    have hsize : reg d.data .rdx = BitVec.ofNat 64 n := (hb.mt 0).regs .rdx _ rfl
    have hcs : reg d.data .r14 = reg m0 .rsi := (hb.mt 0).regs .r14 _ rfl
    have hpos : 0 < lenOf m0 := by
      unfold lenOf
      have := basis_pos m0 (wn m0)
      omega
    refine exec_at (b46_in_code.trans hp.1 (by native_decide)) run_b46 (Env.wf_nil _) (by intro l h; cases h)
      hpc (match_nil _) fun d' hm hpc' ↦ ?_
    have he : d'.data.dmem = d.data.dmem := hm.dmem_eq (Env.wf_nil _) rfl
    refine from47 hp hkmul hpre (by omega) hpos hpc' (hf.of_block (match_nil _) hm (Env.wf_nil _) rfl (by native_decide))
      (by unfold OutPtr at *; rwa [he]) (by unfold BasisAt at *; rwa [he])
      ?_ ((Match.reg_eq (match_nil _) hm rfl rfl).trans hcs)
    refine (hm.regs .rbp _ rfl).trans ?_
    rw [Arrays.eval_min]
    change BitVec.ofNat 64 (min (reg d.data .rbp).toNat (reg d.data .rdx).toNat) = _
    rw [hcnt, hsize, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.min_comm]
    simp [lenOf, hs, cnt]
  · by_cases hc : cnt m0 = 0
    · refine (run11_false hp hpre (by simp [hc]) h).bind fun d' ⟨hpc, hb, _⟩ ↦ ?_
      have hf := asFrame (n := 1) hb rfl rfl
      have hou := outBnd (n := 1) hb rfl
      refine exec_at (b12_in_code.trans hp.1 (by native_decide)) run_b12 (Env.wf_nil _) (by intro l h; cases h)
        hpc (match_nil _) fun d'' hm hpc' ↦ ?_
      have he : d''.data.dmem = d'.data.dmem := hm.dmem_eq (Env.wf_nil _) rfl
      have hlen : lenOf m0 = 0 := by simp [lenOf, hc]
      exact .done _ ⟨hpc'.trans (hp.label label_18_at),
        hf.of_block (match_nil _) hm (Env.wf_nil _) rfl (by native_decide),
        by unfold OutPtr at *; rwa [he],
        by rw [hlen, acc_zero]; exact ⟨hm.regs .r15 _ rfl, hm.regs .r13 _ rfl, hm.regs .rbp _ rfl⟩⟩
    · refine (run11_true hp hpre (by simp [hc]) h).bind fun d' ⟨hpc, hb, _⟩ ↦ ?_
      have hlen : lenOf m0 = 1 := by unfold lenOf; omega
      exact from47 hp hkmul hpre (by omega) (by omega) hpc (asFrame (n := 1) hb rfl rfl)
        (outBnd (n := 1) hb rfl) (basisBnd (by native_decide) hs hb rfl)
        (by rw [hlen]; exact (hb.mt 0).regs .rbp _ rfl) ((hb.mt 0).regs .r14 _ rfl)

end

section
variable {m0 : MachineData}

theorem initBnd {d : MachineData} (hf : NFrame m0 d)
    (hrbp : reg d .rbp = reg m0 .rdx) (hr13 : reg d .r13 = reg m0 .r8)
    (hr14 : reg d .r14 = reg m0 .rsi) (hr12 : reg d .r12 = reg m0 .rcx)
    (hr15 : reg d .r15 = reg m0 .rdi) (hrbx : reg d .rbx = 0#64) :
    Bnd m0 F N [] ro t1 (vals m0) d := by
  refine ⟨fun ret ↦ ?_, fun q hq ↦ hf.same q (fun h ↦ h.elim (fun h ↦ ?_) (fun h ↦ hq (.inl h))), hf.kept⟩
  · refine match_tpl rfl rfl ?_ rfl (regions_envS rfl) rfl (by intro _ _ h; cases h) (noAl rfl) ?_
    · intro r v hv
      cases r <;> cases hv <;> first | exact hf.rsp | assumption | rfl
    · intro r b sz j v t hregion _ hw
      have hr : r = 0 := by
        cases r with
        | zero => rfl
        | succ r => simp [envS, Env.ofMachine] at hregion
      subst r
      change some (fbOf m0, F + 8) = some (b, sz) at hregion
      cases hregion
      obtain ⟨w, hw', _, hle, hlt, hv, ht⟩ := findWrite_spec hw
      have hws : ∀ w ∈ savedW, ∃ p ∈ slots, w = ⟨0, p.1, 8, savedVar p⟩ := by native_decide
      obtain ⟨p, hp, rfl⟩ := hws w hw'
      subst v t
      change p.1 ≤ j at hle
      change j < p.1 + 8 at hlt
      have ht' : j - p.1 < 8 := by omega
      have he := hf.frame p hp (j - p.1) (by simpa using ht')
      rw [addr_add, show p.1 + (j - p.1) = j by omega] at he
      change d.dmem.get? (fbOf m0 + BitVec.ofNat 64 j) = some (byteOf (vals m0 (slots.idxOf p)) (j - p.1))
      rw [savedVal hp]
      simpa only [fbOf, List.getElem_map, List.getElem_range] using he
  · rename_i h
    rcases h with ⟨p, hp, _⟩
    cases hp

end

/-- **`novel_eval` meets its contract.** -/
theorem novelEval_spec (hp : Placed code k)
    (hkmul : Spec (Labels.label NativeRustcVmX64.Vm.Kmul.entryLabel) KmulPre KmulPost)
    (hmemset : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.NovelEval.entryLabel) NovelEvalPre NovelEvalPost := by
  intro m0 hpre
  have hpre' := hpre
  obtain ⟨hS, hcs, hwh, hout, hgot⟩ := hpre'
  have hF : F ≤ N := by native_decide
  obtain ⟨hfmap, hfnw, hfe⟩ := frame_ok hS hF
  have hFnum : F = 432 := rfl
  have hNnum : N = novelEvalStack := rfl
  have hS1 := hS.1
  have hS2 := hS.2.1
  have hsl := slots_ok
  rw [show Labels.label NativeRustcVmX64.Vm.NovelEval.entryLabel = Host.addrOf (k + NativeRustcVmX64.Vm.NovelEval.b0Offset) from hp.label NativeRustcVmX64.Vm.NovelEval.entry_at]
  -- `b0a`: the prologue
  have hwf0 := frame_wf (m := m0) (vars := fun _ ↦ 0) (ret := 0) (stackOk_mono hS hF)
    fun _ h ↦ h
  refine exec_then (hb0 hp).1 run_b0a hwf0 (by intro l h; cases h) match_frame
    fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk, show b0a.length = 8 from rfl] at hpc1
  obtain ⟨hw0, hregs0, hmem0, hsp0, hargs0⟩ := after_eq run_b0a ▸ b0a_entry
  have hfr1 : NFrame m0 st1.data := Frame.of_entry hS hF hm1 hsp0 hw0 hregs0 hmem0
  have harg : ∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8], reg st1.data r = reg m0 r := fun r hr ↦
    hm1.regs r (.reg r) (hargs0 r hr)
  -- `b0b`: the arguments, `memset`
  have hwf2 := hfr1.got_wf (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.NovelEval.b1Offset)).toBitVec) hS hF hgot (by simp : "memset" ∈ _)
  have hm2start := hfr1.got_match (l := "memset") (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.NovelEval.b1Offset)).toBitVec)
    (fun i hi => hfr1.got_byte hS hgot
    (by
      intro ar har
      simp only [List.mem_cons, List.not_mem_nil, or_false] at har
      rcases har with rfl | rfl | rfl
      · exact hcs.1.2
      · exact hwh.1.2
      · exact hout.1.2)
    (by intro r hr; cases hr) (by simp) hi)
  refine exec_at (hb0 hp).2 run_b0b hwf2 (fun _ _ ↦ rfl) hpc1 hm2start fun st2 hm2 hpc2 ↦ ?_
  obtain ⟨hk2, hsp2, hw2⟩ := after_eq run_b0b ▸ b0b_call
  have hrsp2 := rsp_call hm2 hsp2
  have hkept2 : Kept m0.dmem st2.data.dmem := fun p h ↦ hm2.kept hwf2 p (hfr1.kept p h)
  have hrdi2 : reg st2.data .rdi = fbOf m0 + BitVec.ofNat 64 136 := hm2.regs .rdi _ rfl
  have hrdx2 : (reg st2.data .rdx).toNat = 248 := by
    rw [show reg st2.data .rdx = _ from hm2.regs .rdx _ rfl]; rfl
  have h136 : (fbOf m0 + BitVec.ofNat 64 136).toNat = (rspOf m0).toNat - F + 136 := by
    exact fb_toNat hS hF (by native_decide)
  have hpre2 : MemsetPre st2.data := by
    unfold MemsetPre
    simp only [hrdi2, hrdx2]
    refine ⟨stackOk_callee hS hkept2 hrsp2 (by omega), fun i hi ↦ ?_, ?_, ?_⟩
    · rw [fbOf, addr_add]; exact hkept2 _ (hfmap _ (by omega))
    · unfold NoWrap; rw [h136]; omega
    · unfold Apart; rw [hrsp2, hfe, h136]; omega
  refine Frame.call hmemset hfr1 hS (by decide : F + 0 ≤ novelEvalStack) (L := 384)
    (by native_decide) hsl out_nil hwf2 hm2start hm2 hpc2 hk2 hsp2
    (fun w hw ↦ ⟨(hw2 w hw).1, by have := (hw2 w hw).2; omega⟩) hpre2
    (fun m' ⟨_, _, hso, hsv⟩ ↦ ⟨hsv, fun p hp ↦ hso p fun h ↦ hp (.inr (.inl (by
      simp only [hrdi2, hrdx2] at h
      exact inRange_low_of hS hF (by omega) (by omega) h)))⟩)
    fun st3 hpc3 hfr3 ⟨_, _, _, hsv3⟩ ↦ ?_
  have hrbp3 : reg st3.data .rbp = reg m0 .rdx :=
    (hsv3.1 .rbp rfl).trans ((hm2.regs .rbp _ rfl).trans (harg .rdx (by simp)))
  have hr123 : reg st3.data .r12 = reg m0 .rcx :=
    (hsv3.1 .r12 rfl).trans ((hm2.regs .r12 _ rfl).trans (harg .rcx (by simp)))
  have hr133 : reg st3.data .r13 = reg m0 .r8 :=
    (hsv3.1 .r13 rfl).trans ((hm2.regs .r13 _ rfl).trans (harg .r8 (by simp)))
  have hr143 : reg st3.data .r14 = reg m0 .rsi :=
    (hsv3.1 .r14 rfl).trans ((hm2.regs .r14 _ rfl).trans (harg .rsi (by simp)))
  have hr153 : reg st3.data .r15 = reg m0 .rdi :=
    (hsv3.1 .r15 rfl).trans ((hm2.regs .r15 _ rfl).trans (harg .rdi (by simp)))
  have hrbx3 : reg st3.data .rbx = BitVec.ofNat 64 0 :=
    (hsv3.1 .rbx rfl).trans ((hm2.regs .rbx _ rfl).trans rfl)
  have hA : At0 m0 k b1Offset t1 st3 :=
    ⟨hpc3, initBnd hfr3 hrbp3 hr133 hr143 hr123 hr153 hrbx3, trivial⟩
  by_cases hbig : 32 < cnt m0
  · refine (run1_true hp hpre (by simp [hbig]) hA).bind fun s ⟨hpc, hb, _⟩ ↦ ?_
    have hf := toFrame hb rfl (by native_decide)
    have hr15 : reg s.data .r15 = reg m0 .rdi := (hb.mt 0).regs .r15 _ rfl
    have hrbx : reg s.data .rbx = 0#64 := (hb.mt 0).regs .rbx _ rfl
    refine finish hp hpre hpc (frame_mono hf) hr15 (v := none) hrbx (fun _ h ↦ by cases h) ?_
    have hnot : ¬(reg m0 .rdx).toNat ≤ foldedCap := by change ¬cnt m0 ≤ 32; omega
    simp [hnot]
  · have hc : cnt m0 ≤ 32 := by omega
    refine (run1_false hp hpre (by simp [hbig]) hA).bind fun d h ↦ ?_
    refine (basis hp hkmul hpre hc h).bind fun d' hh ↦ ?_
    exact (runSum hp hkmul hpre hh).bind fun _ ⟨hpc, hd⟩ ↦ store hp hpre hc hpc hd

end

end NativeRustcVmX64.Whir.NovelEval
