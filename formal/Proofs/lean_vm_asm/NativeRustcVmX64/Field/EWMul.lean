module

public import NativeRustcVmX64.Field.EWMul.Exec
public import NativeRustcVmX64.Field.PtrFrame
public import NativeRustcVm.Field.EW
public meta import NativeRustcVmX64.Field.EWMul.Exec

namespace NativeRustcVmX64.Field.EWMul

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.EWMul
open NativeRustcVm (EWAt ewOf ewAt_iff ewAt_of_mapped WordAt)
open NativeRustcVm.Field (clmul ewMul ewMul_eq reduce)
open NativeVm.Model (EW)

@[expose] public section

abbrev Frame (m0 m : MachineData) (o : Nat) := Live m0 m 128 ewMulStack o used slots
abbrev Spill (m0 m : MachineData) (o : Nat) (w : BitVec 64) :=
  WordAt m.dmem (stackBelow m0 128 + BitVec.ofNat 64 o) (.ofBitVec w)

/-- The spill words live above the call's return address and below the saved registers. -/
def Spills (m0 m : MachineData) : List (Nat × BitVec 64) → Prop
  | [] => True
  | (o, w) :: xs => Spill m0 m o w ∧ Spills m0 m xs

end

public section

variable {k : Nat} {m0 m m' : MachineData}

private theorem hb [Host] (hp : Placed code k) {ds : List Directive} {j : Nat} (h : ds.IsInfixAt code j)
    (hne : ds ≠ []) : ds.IsInfixAt Host.prog (k + j) := h.trans hp.1 hne

private theorem arg (g : Geo m0 128 ewMulStack) (f : Frame m0 m 8) {p : BitVec 64}
    (h : EWArgOk m0 p ewMulStack) : EWAt m.dmem p (ewOf m0.dmem p) := by
  have hw := ewAt_of_mapped (d := m.dmem) (a := p) (fun i hi ↦ f.1.kept _ (h.1 i hi))
  rwa [arg_ewOf g h f.1.same] at hw

private theorem savedLoad {E : Env} {o : Nat} {w : BitVec 64}
    (hb : E.base 0 = stackBelow m0 128) (hd : E.mem0 = m.dmem) (hw : Spill m0 m o w) :
    E.load 0 o 8 = w := by
  have hv : WordAt E.mem0 (E.base 0 + BitVec.ofNat 64 o) (.ofBitVec w) := by rwa [hb, hd]
  exact (loadWord hv).trans (UInt64.toBitVec_ofBitVec w)

private theorem spill [Labels] {E : Env} {S : SState} (h : Match E S m) {o : Nat} {v : Sym}
    {w : BitVec 64} (hb : E.regions[0]? = some (stackBelow m0 128, 136)) (ho : o + 8 ≤ 136)
    (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (v, i)) (hv : v.eval E = w) :
    Spill m0 m o w :=
  storeWord h hb ho hw (hv.trans (UInt64.toBitVec_ofBitVec w).symm)

private theorem Spills.block [Labels] {E : Env} {S : SState} (h : Match E S m')
    (hb : E.regions[0]? = some (stackBelow m0 128, 136)) (hd : E.mem0 = m.dmem)
    {xs : List (Nat × BitVec 64)} (hxs : Spills m0 m xs)
    (hkeep : ∀ o ∈ xs.map Prod.fst, o + 8 ≤ 136 ∧ ∀ i < 8, findWrite 0 (o + i) S.mem = none) :
    Spills m0 m' xs := by
  induction xs with
  | nil => trivial
  | cons p xs ih =>
    obtain ⟨o, w⟩ := p
    obtain ⟨h0, hx⟩ := hxs
    obtain ⟨ho, hno⟩ := hkeep o List.mem_cons_self
    refine ⟨fun i hi ↦ ?_, ih hx (fun o ho ↦ hkeep o (List.mem_cons_of_mem _ ho))⟩
    have hi8 : i < 8 := by simpa only [NativeRustcVm.length_wordBytes] using hi
    rw [addr_add, h.mem 0 _ _ hb (o + i) (by omega)]
    change memByte E S.mem 0 (stackBelow m0 128) (o + i) = _
    unfold memByte
    rw [hno i hi8, hd, ← addr_add]
    exact h0 i hi

private theorem Spills.call (g : Geo m0 128 ewMulStack) (f : Frame m0 m 0)
    (hs : SameOutside m.dmem m'.dmem (InRange (stackBelow m clmulStack) clmulStack))
    {xs : List (Nat × BitVec 64)} (hxs : Spills m0 m xs)
    (hkeep : ∀ o ∈ xs.map Prod.fst, 8 ≤ o ∧ o + 8 ≤ 128) : Spills m0 m' xs := by
  have hsp := f.1.sp_toNat g (o := 0) (by native_decide)
  have hN : 184 ≤ (rspOf m0).toNat := g.sp
  have hB : (stackBelow m clmulStack).toNat = (rspOf m0).toNat - 128 - clmulStack := by
    rw [stackBelow_toNat' (by unfold clmulStack; omega), hsp]
    omega
  induction xs with
  | nil => trivial
  | cons p xs ih =>
    obtain ⟨o, w⟩ := p
    obtain ⟨h0, hx⟩ := hxs
    obtain ⟨h8, ho⟩ := hkeep o List.mem_cons_self
    refine ⟨fun i hi ↦ ?_, ih hx (fun o ho ↦ hkeep o (List.mem_cons_of_mem _ ho))⟩
    have hi8 : i < 8 := by simpa only [NativeRustcVm.length_wordBytes] using hi
    rw [hs _ fun hin ↦ ?_]
    · exact h0 i hi
    · have hC : clmulStack = 56 := rfl
      rw [addr_add, inRange_iff (by rw [hB, hC]; have := g.top; omega), hB, hC, g.addr (by omega)] at hin
      omega

private theorem high63 (a b : BitVec 64) : (clmul a b).2 >>> 63 = 0#64 := by
  change ((NativeRustcVm.Field.clmulLow a.reverse b.reverse).reverse >>> 1) >>> 63 = 0
  rw [← BitVec.shiftRight_add, BitVec.ushiftRight_eq_zero (by decide : 64 ≤ 1 + 63)]
  rfl

private theorem eval_reduceShort [Labels] (E : Env) (lo hi : Sym) (h : hi.eval E >>> 63 = 0#64) :
    (reduceShort lo hi).eval E = reduce (lo.eval E) (hi.eval E) := by
  simp only [reduceShort, xorS, Sym.eval, Lin.xor_apply, eval_shrS E _ (show 61 < 64 by native_decide),
    eval_shrS E _ (show 60 < 64 by native_decide), eval_shlS E _ (show 1 < 64 by native_decide),
    eval_shlS E _ (show 3 < 64 by native_decide), eval_shlS E _ (show 4 < 64 by native_decide),
    reduce, h, BitVec.zero_xor]

private theorem squareSum0 (a b c d : BitVec 64) :
    a ^^^ b ^^^ c ^^^ d = a ^^^ (d ^^^ b ^^^ c) := by ac_rfl

private theorem squareSum1 (a b c d e : BitVec 64) :
    a ^^^ d ^^^ e = (e ^^^ a ^^^ b) ^^^ (d ^^^ b ^^^ c) ^^^ c := by
  calc
    a ^^^ d ^^^ e = a ^^^ d ^^^ e ^^^ (b ^^^ b) ^^^ (c ^^^ c) := by
      simp only [BitVec.xor_self, BitVec.xor_zero]
    _ = _ := by ac_rfl

private theorem squareSum2 (a b c d : BitVec 64) :
    a ^^^ b ^^^ d = d ^^^ a ^^^ c ^^^ b ^^^ c := by
  calc
    a ^^^ b ^^^ d = a ^^^ b ^^^ d ^^^ (c ^^^ c) := by
      simp only [BitVec.xor_self, BitVec.xor_zero]
    _ = _ := by ac_rfl

private theorem collectedProduct (a b : EW) :
    let p0 := clmul a.c0.toBitVec b.c0.toBitVec
    let p1 := clmul a.c1.toBitVec b.c1.toBitVec
    let p2 := clmul a.c2.toBitVec b.c2.toBitVec
    let e1 := clmul (a.c0.toBitVec ^^^ a.c1.toBitVec) (b.c0.toBitVec ^^^ b.c1.toBitVec)
    let e2 := clmul (a.c0.toBitVec ^^^ a.c2.toBitVec) (b.c0.toBitVec ^^^ b.c2.toBitVec)
    let e3 := clmul (a.c1.toBitVec ^^^ a.c2.toBitVec) (b.c1.toBitVec ^^^ b.c2.toBitVec)
    (reduce (p0.1 ^^^ p1.1 ^^^ p2.1 ^^^ e3.1) (p0.2 ^^^ p1.2 ^^^ p2.2 ^^^ e3.2),
     reduce (p0.1 ^^^ e3.1 ^^^ e1.1) (p0.2 ^^^ e3.2 ^^^ e1.2),
     reduce (p0.1 ^^^ p1.1 ^^^ e2.1) (p0.2 ^^^ p1.2 ^^^ e2.2)) =
      ((a.mul b).c0.toBitVec, (a.mul b).c1.toBitVec, (a.mul b).c2.toBitVec) := by
  have h := ewMul_eq a.c0.toBitVec a.c1.toBitVec a.c2.toBitVec b.c0.toBitVec b.c1.toBitVec b.c2.toBitVec
  simp only [UInt64.ofBitVec_toBitVec] at h
  rw [← h]
  refine Prod.ext (congrArg₂ reduce (squareSum0 _ _ _ _) (squareSum0 _ _ _ _)) ?_
  exact Prod.ext (congrArg₂ reduce (squareSum1 _ _ _ _ _) (squareSum1 _ _ _ _ _))
    (congrArg₂ reduce (squareSum2 _ _ _ _) (squareSum2 _ _ _ _))

variable [Host]

private theorem callClmul (hc : Spec (Labels.label NativeRustcVmX64.Vm.Clmul.entryLabel) ClmulPre ClmulPost)
    (g : Geo m0 128 ewMulStack) {st : MachineState} (hf : Frame m0 st.data 0)
    {E : Env} {next : Int64} (hpc : PcOk E (.call NativeRustcVmX64.Vm.Clmul.entryLabel) next st)
    {x y : BitVec 64} (hx : reg st.data .rdi = x) (hy : reg st.data .rsi = y)
    {R : MachineState → Prop}
    (cont : ∀ t, t.pc = next → Frame m0 t.data 8 →
      reg t.data .rax = (clmul x y).1 → reg t.data .rdx = (clmul x y).2 →
      Saved st.data t.data →
      (∀ xs, Spills m0 st.data xs → (∀ o ∈ xs.map Prod.fst, 8 ≤ o ∧ o + 8 ≤ 128) →
        Spills m0 t.data xs) → Eventually (step1 Host.exe) R t) : Eventually (step1 Host.exe) R st := by
  refine hf.invoke g hpc (C := clmulStack) (by native_decide) hc (fun _ _ h ↦ h.2.2) fun t hnext hq hF ↦ ?_
  refine cont t hnext hF ?_ ?_ hq.2.2.2 (fun xs hs hk ↦ Spills.call g hf hq.2.2.1 hs hk)
  · rw [hq.1, hx, hy]
  · rw [hq.2.1, hx, hy]

/-- **`EW::mul` writes the exact cubic field product.** -/
theorem ewMul_spec (hp : Placed code k)
    (hc : Spec (Labels.label NativeRustcVmX64.Vm.Clmul.entryLabel) ClmulPre ClmulPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost := by
  intro m0 ⟨hS, ho, ha, hb'⟩
  let out := reg m0 .rdi
  let pa := reg m0 .rsi
  let pb := reg m0 .rdx
  let a := ewOf m0.dmem pa
  let b := ewOf m0.dmem pb
  let p0 := clmul a.c0.toBitVec b.c0.toBitVec
  let p1 := clmul a.c1.toBitVec b.c1.toBitVec
  let p2 := clmul a.c2.toBitVec b.c2.toBitVec
  let e1 := clmul (a.c0.toBitVec ^^^ a.c1.toBitVec) (b.c0.toBitVec ^^^ b.c1.toBitVec)
  let e2 := clmul (a.c0.toBitVec ^^^ a.c2.toBitVec) (b.c0.toBitVec ^^^ b.c2.toBitVec)
  let e3 := clmul (a.c1.toBitVec ^^^ a.c2.toBitVec) (b.c1.toBitVec ^^^ b.c2.toBitVec)
  have g : Geo m0 128 ewMulStack := ⟨hS, by native_decide, by decide⟩
  rw [show Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel =
    Host.addrOf (k + b0Offset) from hp.label entry_at]
  let E0 := ptrEnv m0 m0 128 [(pa, 24), (pb, 24)] [1, 2] (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  have w0 : E0.WFRo := ptr_wf_two g (fun _ h ↦ h) ha hb'
  have hs0 : rspOf m0 = stackBelow m0 128 + BitVec.ofInt 64 128 := by
    simpa using (frame_rsp (m0 := m0) 128 0).symm
  have mE0 : Match E0 entryS m0 := match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩
    ⟨hs0, by change pa = pa + 0#64; rw [BitVec.add_zero],
      by change pb = pb + 0#64; rw [BitVec.add_zero], trivial⟩ trivial trivial trivial
  refine exec_then_ro (hb hp b0_in_code (List.cons_ne_nil _ _)) run_b0 w0 (fun _ _ ↦ rfl)
    mE0 fun c0 mC0 pc0 ↦ ?_
  have fC0 : Frame m0 c0.data 0 := Live.start g mC0 w0 rfl (by native_decide)
    (by native_decide) (by native_decide)
  have a0 : reg c0.data .rdi = a.c0.toBitVec :=
    (mC0.regs .rdi _ rfl).trans (loadEW (E := E0) (r := 1) (ewAt_of_mapped ha.1)).1
  have b0' : reg c0.data .rsi = b.c0.toBitVec :=
    (mC0.regs .rsi _ rfl).trans (loadEW (E := E0) (r := 2) (ewAt_of_mapped hb'.1)).1
  have hC0 : Spills m0 c0.data [(72, out)] :=
    ⟨spill (o := 72) mC0 rfl (by native_decide) (by native_decide) (show (Sym.reg .rdi).eval E0 = out from rfl), trivial⟩
  refine callClmul hc g fC0 pc0 a0 b0' fun m1 pc1 f1 lo0 hi0 cs1 sl1 ↦ ?_
  have h1 := sl1 _ hC0 (by change ∀ o ∈ [72], _; native_decide)
  have h1a : reg m1.data .r14 = pa := by
    change m1.data.regs.get64 .r14 = pa
    rw [cs1.1 .r14 rfl, mC0.regs .r14 _ (by rfl)]
    exact BitVec.add_zero pa
  have h1b : reg m1.data .rbx = pb := by
    change m1.data.regs.get64 .rbx = pb
    rw [cs1.1 .rbx rfl, mC0.regs .rbx _ (by rfl)]
    exact BitVec.add_zero pb
  have h1a0 : reg m1.data .r13 = a.c0.toBitVec := (cs1.1 .r13 rfl).trans ((mC0.regs .r13 _ rfl).trans
    (loadEW (E := E0) (r := 1) (ewAt_of_mapped ha.1)).1)
  have h1b0 : reg m1.data .r15 = b.c0.toBitVec := (cs1.1 .r15 rfl).trans ((mC0.regs .r15 _ rfl).trans
    (loadEW (E := E0) (r := 2) (ewAt_of_mapped hb'.1)).1)
  rw [Nat.add_assoc, b0_next] at pc1
  let E1 := ptrEnv m0 m1.data 128 [(pa, 24), (pb, 24)] [1, 2] (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  have w1 : E1.WFRo := ptr_wf_two g f1.1.kept ha hb'
  have mE1 : Match E1 limbsS m1.data := match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩
    ⟨f1.1.sp, by change reg m1.data .r14 = pa + 0#64; rwa [BitVec.add_zero],
      by change reg m1.data .rbx = pb + 0#64; rwa [BitVec.add_zero], trivial⟩ trivial trivial trivial
  refine exec_at_ptr (hb hp b1_in_code (List.cons_ne_nil _ _)) run_b1 w1 (fun _ _ ↦ rfl)
    pc1 mE1 fun c1 mC1 pcC1 ↦ ?_
  have fC1 : Frame m0 c1.data 0 := f1.frameBlock g mC1 w1 (L := 80) rfl
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  have a1 : E1.load 1 8 8 = a.c1.toBitVec := (loadEW (E := E1) (r := 1) (arg g f1 ha)).2.1
  have b1' : E1.load 2 8 8 = b.c1.toBitVec := (loadEW (E := E1) (r := 2) (arg g f1 hb')).2.1
  have hC1 : Spills m0 c1.data
      [(8, a.c1.toBitVec), (16, b.c1.toBitVec), (56, p0.1), (32, p0.2), (72, out)] := by
    refine ⟨spill (o := 8) (v := .load 1 8 8) mC1 rfl (by native_decide) (by native_decide) a1,
      spill (o := 16) (v := .load 2 8 8) mC1 rfl (by native_decide) (by native_decide) b1',
      spill (o := 56) (v := .reg .rax) mC1 rfl (by native_decide) (by native_decide) lo0,
      spill (o := 32) (v := .reg .rdx) mC1 rfl (by native_decide) (by native_decide) hi0, ?_⟩
    exact Spills.block mC1 rfl rfl h1 (by change ∀ o ∈ [72], _; native_decide)
  refine callClmul hc g fC1 pcC1 ((mC1.regs .rdi _ rfl).trans a1)
    ((mC1.regs .rsi _ rfl).trans b1') fun m2 pc2 f2 lo1 hi1 cs2 sl2 ↦ ?_
  have h2 := sl2 _ hC1 (by change ∀ o ∈ [8, 16, 56, 32, 72], _; native_decide)
  have h2a : reg m2.data .r14 = pa := by
    change m2.data.regs.get64 .r14 = pa
    rw [cs2.1 .r14 rfl, mC1.regs .r14 _ (by rfl)]
    exact BitVec.add_zero pa
  have h2b : reg m2.data .rbx = pb := by
    change m2.data.regs.get64 .rbx = pb
    rw [cs2.1 .rbx rfl, mC1.regs .rbx _ (by rfl)]
    exact BitVec.add_zero pb
  have h2a0 := (cs2.1 .r13 rfl).trans ((mC1.regs .r13 _ rfl).trans h1a0)
  have h2b0 := (cs2.1 .r15 rfl).trans ((mC1.regs .r15 _ rfl).trans h1b0)
  have h2b1 := (cs2.1 .rbp rfl).trans ((mC1.regs .rbp _ rfl).trans b1')
  rw [Nat.add_assoc, b1_next] at pc2
  let E2 := ptrEnv m0 m2.data 128 [(pa, 24), (pb, 24)] [1, 2] (Host.addrOf (k + b2Offset + b2.length)).toBitVec
  have w2 : E2.WFRo := ptr_wf_two g f2.1.kept ha hb'
  have mE2 : Match E2 limbsS m2.data := match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩
    ⟨f2.1.sp, by change reg m2.data .r14 = pa + 0#64; rwa [BitVec.add_zero],
      by change reg m2.data .rbx = pb + 0#64; rwa [BitVec.add_zero], trivial⟩ trivial trivial trivial
  refine exec_at_ptr (hb hp b2_in_code (List.cons_ne_nil _ _)) run_b2 w2 (fun _ _ ↦ rfl)
    pc2 mE2 fun c2 mC2 pcC2 ↦ ?_
  have fC2 : Frame m0 c2.data 0 := f2.frameBlock g mC2 w2 (L := 80) rfl
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  have a2 : E2.load 1 16 8 = a.c2.toBitVec := (loadEW (E := E2) (r := 1) (arg g f2 ha)).2.2
  have b2' : E2.load 2 16 8 = b.c2.toBitVec := (loadEW (E := E2) (r := 2) (arg g f2 hb')).2.2
  have hC2 : Spills m0 c2.data
      ([(48, p1.1), (24, p1.2)] ++
        [(8, a.c1.toBitVec), (16, b.c1.toBitVec), (56, p0.1), (32, p0.2), (72, out)]) := by
    refine ⟨spill (o := 48) (v := .reg .rax) mC2 rfl (by native_decide) (by native_decide) lo1,
      spill (o := 24) (v := .reg .rdx) mC2 rfl (by native_decide) (by native_decide) hi1, ?_⟩
    exact Spills.block mC2 rfl rfl h2 (by change ∀ o ∈ [8, 16, 56, 32, 72], _; native_decide)
  refine callClmul hc g fC2 pcC2 ((mC2.regs .rdi _ rfl).trans a2)
    ((mC2.regs .rsi _ rfl).trans b2') fun m3 pc3 f3 lo2 hi2 cs3 sl3 ↦ ?_
  have h3 := sl3 _ hC2 (by change ∀ o ∈ [48, 24, 8, 16, 56, 32, 72], _; native_decide)
  have h3a0 := (cs3.1 .r13 rfl).trans ((mC2.regs .r13 _ rfl).trans h2a0)
  have h3b0 := (cs3.1 .r15 rfl).trans ((mC2.regs .r15 _ rfl).trans h2b0)
  have h3b1 := (cs3.1 .rbp rfl).trans ((mC2.regs .rbp _ rfl).trans h2b1)
  have h3a2 := (cs3.1 .r14 rfl).trans ((mC2.regs .r14 _ rfl).trans a2)
  have h3b2 := (cs3.1 .r12 rfl).trans ((mC2.regs .r12 _ rfl).trans b2')
  rw [Nat.add_assoc, b2_next] at pc3
  let E3 := ptrEnv m0 m3.data 128 [] [] (Host.addrOf (k + b3Offset + b3.length)).toBitVec
  have w3 : E3.WF := g.wf f3.1.kept
  refine exec_at (hb hp b3_in_code (List.cons_ne_nil _ _)) run_b3 w3 (fun _ _ ↦ rfl)
    pc3 (match_mid f3.1) fun c3 mC3 pcC3 ↦ ?_
  have fC3 : Frame m0 c3.data 0 := f3.frameBlock g mC3 w3.toWFRo (L := 80) rfl
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  have hC3 : Spills m0 c3.data ([(40, p2.1), (48, p1.1), (24, p1.2), (8, a.c1.toBitVec),
      (16, b.c1.toBitVec), (56, p0.1), (32, p0.2), (72, out)]) := by
    refine ⟨spill (o := 40) (v := .reg .rax) mC3 rfl (by native_decide) (by native_decide) lo2, ?_⟩
    exact Spills.block mC3 rfl rfl h3 (by change ∀ o ∈ [48, 24, 8, 16, 56, 32, 72], _; native_decide)
  have hC3a : reg c3.data .rdi = a.c0.toBitVec ^^^ a.c1.toBitVec := by
    change c3.data.regs.get64 .rdi = _
    rw [mC3.regs .rdi _ (by rfl)]
    change BinOp.apply .xor .W64 (E3.load 0 8 8) (m3.data.regs.get64 .r13) = _
    rw [Lin.xor_apply, savedLoad (E := E3) rfl rfl h3.2.2.1, h3a0, BitVec.xor_comm]
  have hC3b : reg c3.data .rsi = b.c0.toBitVec ^^^ b.c1.toBitVec := by
    change c3.data.regs.get64 .rsi = _
    rw [mC3.regs .rsi _ (by rfl)]
    change BinOp.apply .xor .W64 (m3.data.regs.get64 .rbp) (m3.data.regs.get64 .r15) = _
    rw [Lin.xor_apply, h3b1, h3b0, BitVec.xor_comm]
  refine callClmul hc g fC3 pcC3 hC3a hC3b fun m4 pc4 f4 le1 he1 cs4 sl4 ↦ ?_
  have h4 := sl4 _ hC3 (by change ∀ o ∈ [40, 48, 24, 8, 16, 56, 32, 72], _; native_decide)
  have h4p2 := (cs4.1 .rbx rfl).trans ((mC3.regs .rbx _ rfl).trans hi2)
  have h4a0 := (cs4.1 .r13 rfl).trans ((mC3.regs .r13 _ rfl).trans h3a0)
  have h4b0 := (cs4.1 .r15 rfl).trans ((mC3.regs .r15 _ rfl).trans h3b0)
  have h4a2 := (cs4.1 .r14 rfl).trans ((mC3.regs .r14 _ rfl).trans h3a2)
  have h4b2 := (cs4.1 .r12 rfl).trans ((mC3.regs .r12 _ rfl).trans h3b2)
  rw [Nat.add_assoc, b3_next] at pc4
  let E4 := ptrEnv m0 m4.data 128 [] [] (Host.addrOf (k + b4Offset + b4.length)).toBitVec
  have w4 : E4.WF := g.wf f4.1.kept
  refine exec_at (hb hp b4_in_code (List.cons_ne_nil _ _)) run_b4 w4 (fun _ _ ↦ rfl)
    pc4 (match_mid f4.1) fun c4 mC4 pcC4 ↦ ?_
  have fC4 : Frame m0 c4.data 0 := f4.frameBlock g mC4 w4.toWFRo (L := 80) rfl
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  have hC4 : Spills m0 c4.data ([(64, e1.1), (40, p2.1), (48, p1.1), (24, p1.2),
      (8, a.c1.toBitVec), (16, b.c1.toBitVec), (56, p0.1), (32, p0.2), (72, out)]) := by
    refine ⟨spill (o := 64) (v := .reg .rax) mC4 rfl (by native_decide) (by native_decide) le1, ?_⟩
    exact Spills.block mC4 rfl rfl h4 (by change ∀ o ∈ [40, 48, 24, 8, 16, 56, 32, 72], _; native_decide)
  have hC4a : reg c4.data .rdi = a.c0.toBitVec ^^^ a.c2.toBitVec := by
    change c4.data.regs.get64 .rdi = _
    rw [mC4.regs .rdi _ (by rfl)]
    change BinOp.apply .xor .W64 (m4.data.regs.get64 .r13) (m4.data.regs.get64 .r14) = _
    rw [Lin.xor_apply, h4a0, h4a2]
  have hC4b : reg c4.data .rsi = b.c0.toBitVec ^^^ b.c2.toBitVec := by
    change c4.data.regs.get64 .rsi = _
    rw [mC4.regs .rsi _ (by rfl)]
    change BinOp.apply .xor .W64 (m4.data.regs.get64 .r15) (m4.data.regs.get64 .r12) = _
    rw [Lin.xor_apply, h4b0, h4b2]
  refine callClmul hc g fC4 pcC4 hC4a hC4b fun m5 pc5 f5 le2 he2 cs5 sl5 ↦ ?_
  have h5 := sl5 _ hC4 (by change ∀ o ∈ [64, 40, 48, 24, 8, 16, 56, 32, 72], _; native_decide)
  have h5p2 := (cs5.1 .rbx rfl).trans ((mC4.regs .rbx _ rfl).trans h4p2)
  have h5e1 := (cs5.1 .rbp rfl).trans ((mC4.regs .rbp _ rfl).trans he1)
  have h5a2 := (cs5.1 .r14 rfl).trans ((mC4.regs .r14 _ rfl).trans h4a2)
  have h5b2 := (cs5.1 .r12 rfl).trans ((mC4.regs .r12 _ rfl).trans h4b2)
  rw [Nat.add_assoc, b4_next] at pc5
  let E5 := ptrEnv m0 m5.data 128 [] [] (Host.addrOf (k + b5Offset + b5.length)).toBitVec
  have w5 : E5.WF := g.wf f5.1.kept
  refine exec_at (hb hp b5_in_code (List.cons_ne_nil _ _)) run_b5 w5 (fun _ _ ↦ rfl)
    pc5 (match_mid f5.1) fun c5 mC5 pcC5 ↦ ?_
  have fC5 : Frame m0 c5.data 0 := f5.frameBlock g mC5 w5.toWFRo (L := 80) rfl
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  have hC5 := Spills.block mC5 rfl rfl h5
    (by change ∀ o ∈ [64, 40, 48, 24, 8, 16, 56, 32, 72], _; native_decide)
  obtain ⟨_, _, _, _, v5a1, v5b1, _⟩ := h5
  have hC5a : reg c5.data .rdi = a.c1.toBitVec ^^^ a.c2.toBitVec := by
    change c5.data.regs.get64 .rdi = _
    rw [mC5.regs .rdi _ (by rfl)]
    change BinOp.apply .xor .W64 (m5.data.regs.get64 .r14) (E5.load 0 8 8) = _
    rw [Lin.xor_apply, h5a2, savedLoad (E := E5) rfl rfl v5a1, BitVec.xor_comm]
  have hC5b : reg c5.data .rsi = b.c1.toBitVec ^^^ b.c2.toBitVec := by
    change c5.data.regs.get64 .rsi = _
    rw [mC5.regs .rsi _ (by rfl)]
    change BinOp.apply .xor .W64 (m5.data.regs.get64 .r12) (E5.load 0 16 8) = _
    rw [Lin.xor_apply, h5b2, savedLoad (E := E5) rfl rfl v5b1, BitVec.xor_comm]
  refine callClmul hc g fC5 pcC5 hC5a hC5b fun m6 pc6 f6 le3 he3 cs6 sl6 ↦ ?_
  obtain ⟨v6e1, v6p2, v6p1l, v6p1h, _, _, v6p0l, v6p0h, v6out, _⟩ :=
    sl6 _ hC5 (by change ∀ o ∈ [64, 40, 48, 24, 8, 16, 56, 32, 72], _; native_decide)
  have h6p2 : reg m6.data .rbx = p2.2 := (cs6.1 .rbx rfl).trans ((mC5.regs .rbx _ rfl).trans h5p2)
  have h6e1 : reg m6.data .rbp = e1.2 := (cs6.1 .rbp rfl).trans ((mC5.regs .rbp _ rfl).trans h5e1)
  have h6e2l : reg m6.data .r15 = e2.1 := (cs6.1 .r15 rfl).trans ((mC5.regs .r15 _ rfl).trans le2)
  have h6e2h : reg m6.data .r13 = e2.2 := (cs6.1 .r13 rfl).trans ((mC5.regs .r13 _ rfl).trans he2)
  rw [Nat.add_assoc, b5_next] at pc6
  let vs : Nat → BitVec 64
    | 0 => p0.1
    | 1 => p0.2
    | 2 => p1.1
    | 3 => p1.2
    | 4 => p2.1
    | _ => e1.1
  let E6 := ptrEnv m0 m6.data 128 [(out, 24)] [] (Host.addrOf (k + b6Offset + b6.length)).toBitVec vs
  have w6 : E6.WF := ptr_wf_one g f6.1.kept ho
  have hOut : E6.load 0 72 8 = out + 0#64 := by
    rw [BitVec.add_zero]
    exact savedLoad (E := E6) rfl rfl v6out
  have mE6base : Match E6 reduceBase m6.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨f6.1.sp, trivial⟩ trivial trivial ⟨hOut, trivial⟩
  have mE6 : Match E6 reduceS0 m6.data :=
    knownWord (r := 0) (o := 64) (v := .var 5)
      (knownWord (r := 0) (o := 40) (v := .var 4)
        (knownWord (r := 0) (o := 24) (v := .var 3)
          (knownWord (r := 0) (o := 48) (v := .var 2)
            (knownWord (r := 0) (o := 32) (v := .var 1)
              (knownWord (r := 0) (o := 56) (v := .var 0) mE6base v6p0l) v6p0h) v6p1l) v6p1h) v6p2) v6e1
  refine exec_at (hb hp b6_in_code (List.cons_ne_nil _ _)) finish.run w6
    (by rw [finish_exit]; nofun) pc6 mE6 fun st hm hpc ↦ ?_
  rw [finish_exit] at hpc
  obtain ⟨hret, hsp, hsame, hsv⟩ := f6.finishIn g w6 hm hpc finish_rsp finish_restores finish_mem
  have z0 : (xorS (xorS (xorS p0h p1h) p2h) e3h).eval E6 >>> 63 = 0#64 := by
    change (BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .xor .W64
      p0.2 p1.2) (reg m6.data .rbx)) (reg m6.data .rdx)) >>> 63 = _
    rw [Lin.xor_apply, Lin.xor_apply, Lin.xor_apply, h6p2, he3]
    simp only [BitVec.ushiftRight_xor_distrib, p0, p1, p2, high63, BitVec.zero_xor]
  have z1 : (xorS (xorS p0h e3h) e1h).eval E6 >>> 63 = 0#64 := by
    change (BinOp.apply .xor .W64 (BinOp.apply .xor .W64 p0.2 (reg m6.data .rdx))
      (reg m6.data .rbp)) >>> 63 = _
    rw [Lin.xor_apply, Lin.xor_apply, he3, h6e1]
    simp only [BitVec.ushiftRight_xor_distrib, p0, e1, high63, BitVec.zero_xor]
  have z2 : (xorS (xorS p0h p1h) e2h).eval E6 >>> 63 = 0#64 := by
    change (BinOp.apply .xor .W64 (BinOp.apply .xor .W64 p0.2 p1.2)
      (reg m6.data .r13)) >>> 63 = _
    rw [Lin.xor_apply, Lin.xor_apply, h6e2h]
    simp only [BitVec.ushiftRight_xor_distrib, p0, p1, e2, high63, BitVec.zero_xor]
  have hresult : (result0.eval E6, result1.eval E6, result2.eval E6) =
      ((a.mul b).c0.toBitVec, (a.mul b).c1.toBitVec, (a.mul b).c2.toBitVec) := by
    rw [result0, result1, result2, eval_reduceShort _ _ _ z0, eval_reduceShort _ _ _ z1,
      eval_reduceShort _ _ _ z2]
    simp only [xorS, Sym.eval, Lin.xor_apply]
    change (reduce (p0.1 ^^^ p1.1 ^^^ p2.1 ^^^ reg m6.data .rax)
      (p0.2 ^^^ p1.2 ^^^ reg m6.data .rbx ^^^ reg m6.data .rdx),
      reduce (p0.1 ^^^ reg m6.data .rax ^^^ e1.1) (p0.2 ^^^ reg m6.data .rdx ^^^ reg m6.data .rbp),
      reduce (p0.1 ^^^ p1.1 ^^^ reg m6.data .r15) (p0.2 ^^^ p1.2 ^^^ reg m6.data .r13)) = _
    rw [h6p2, h6e1, h6e2l, h6e2h, le3, he3]
    exact collectedProduct a b
  refine .done _ ⟨hret, hsp, ewAt_iff.mpr ⟨?_, ?_, ?_⟩, hsame, hsv⟩
  · have hw := storeWord hm rfl (by decide : 0 + 8 ≤ 24) limb0_store
      ((Lin.eval_eq_of_check limb0_check E6).trans (congrArg Prod.fst hresult))
    change WordAt st.data.dmem (out + 0#64) (a.mul b).c0 at hw
    rw [BitVec.add_zero] at hw
    exact hw
  · exact storeWord (r := 1) (o := 8) (v := storeValue finish.out 8) hm rfl (by native_decide)
      limb1_store ((Lin.eval_eq_of_check limb1_check E6).trans (congrArg (·.2.1) hresult))
  · exact storeWord (r := 1) (o := 16) (v := storeValue finish.out 16) hm rfl (by native_decide)
      limb2_store ((Lin.eval_eq_of_check limb2_check E6).trans (congrArg (·.2.2) hresult))

end

end NativeRustcVmX64.Field.EWMul