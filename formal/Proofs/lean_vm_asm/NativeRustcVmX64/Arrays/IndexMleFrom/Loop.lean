module

public import NativeRustcVmX64.Arrays.IndexMleFrom.Frame
public import NativeRustcVm.Arrays.Folds
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWSquare.Names

namespace NativeRustcVmX64.Arrays.IndexMleFrom

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.IndexMleFrom
open NativeVm.Model
open NativeRustcVmX64.Bus.Gkr (Fr)
open NativeRustcVm.Transcript (off off_zero off_off off_add Mapped.keeps)
open NativeRustcVm (EWAt ewOf ewsOf)

@[expose] public section

abbrev pts (m : MachineData) := ewsOf m.dmem (point m) (len m)
abbrev seed (m : MachineData) := ewOf m.dmem (scratch m)
def f (x : EW × EW) (r : EW) : EW × EW := (x.1 * (1 + r * (1 + x.2)), x.2.square)
def fold (m : MachineData) (i : Nat) : EW × EW := ((pts m).take i).foldl f (1, seed m)

/-- The nonzero loop retains the two external pointers and a remaining byte count. -/
structure LoopRegs (m : MachineData) (d : MachineData) (n : Nat) : Prop where
  rbx : reg d .rbx = scratch m
  r14 : reg d .r14 = out m
  r12 : reg d .r12 = off (fb m) 16
  r15 : reg d .r15 = off (fb m) 40
  r13 : reg d .r13 = BitVec.ofNat 64 (24 * n)

structure Inv (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  fr : St m 8 d
  lt : i < len m
  regs : LoopRegs m d (len m - i)
  point : reg d .rdx = off (point m) (24 * i)
  acc : EWAt d.dmem (out m) (fold m i).1
  gen : EWAt d.dmem (scratch m) (fold m i).2

abbrev MulSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost
abbrev SquareSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost

end

public section

variable {m : MachineData}

theorem model_eq : indexMleFrom (seed m) (slice m (point m) (reg m .rcx)) = (fold m (len m)).1 := by
  unfold slice fold indexMleFrom
  rw [← Array.foldl_toList, List.take_of_length_le (by simp)]
  rfl

theorem len_lt_pts {i : Nat} (hi : i < len m) : i < (pts m).length := by simpa only [pts, NativeRustcVm.length_ewsOf]

theorem fold_succ {i : Nat} (hi : i < len m) :
    fold m (i + 1) = f (fold m i) ((pts m)[i]'(len_lt_pts hi)) :=
  NativeRustcVm.foldl_take_succ _ _ _ _

theorem LoopRegs.keep {d d' : MachineData} {n : Nat} (h : LoopRegs m d n)
    (hr : ∀ r ∈ [Reg64.rbx, .r14, .r12, .r15, .r13], reg d' r = reg d r) : LoopRegs m d' n :=
  ⟨(hr .rbx (by simp)).trans h.rbx, (hr .r14 (by simp)).trans h.r14,
    (hr .r12 (by simp)).trans h.r12, (hr .r15 (by simp)).trans h.r15, (hr .r13 (by simp)).trans h.r13⟩

private theorem keep_saved {d d' : MachineData}
    (h : ∀ r, calleeSaved r = true → reg d' r = reg d r) :
    ∀ r ∈ [Reg64.rbx, .r14, .r12, .r15, .r13], reg d' r = reg d r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact h _ rfl

private theorem regsFrom [Labels] {env : Env} {S : SState} {d d' : MachineData} {rs : List Reg64}
    (hm : Match env S d') (henv : env.regs = d.regs.get64)
    (hr : ∀ r ∈ rs, S.reg r = some (.reg r)) : ∀ r ∈ rs, reg d' r = reg d r := by
  intro r h
  have he := hm.regs r _ (hr r h)
  change reg d' r = env.regs r at he
  rwa [henv] at he

private theorem mulKeeps [Labels] {env : Env} {S : SState} {d d' : MachineData} {r : Reg64}
    (hm : Match env S d') (henv : env.regs = d.regs.get64) (hr : regsAre S (mulRegs r)) :
    ∀ r ∈ [Reg64.rbx, .r14, .r12, .r15, .r13], reg d' r = reg d r := by
  refine regsFrom hm henv fun r h ↦ hr (r, .reg r) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [mulRegs]

private theorem pointAt (g : Geo m) {d : MachineData} {i : Nat} (hi : i < len m)
    (hs : NativeRustcVm.SameOutside m.dmem d.dmem (fun p ↦ stk m p ∨ dsts m p)) :
    EWAt d.dmem (off (point m) (24 * i)) ((pts m)[i]'(len_lt_pts hi)) := by
  rw [NativeRustcVm.getElem_ewsOf]
  have hRd := g.pts.1.2
  refine NativeRustcVm.Transcript.bytesAt_congr (NativeRustcVm.ewAt_of_mapped (g.pointArg hi).1.1) fun j hj ↦ ?_
  rw [NativeRustcVm.length_ewBytes] at hj
  rw [off_add]
  refine hs _ fun hp ↦ ?_
  have hj' : 24 * i + j < 24 * (reg m .rcx).toNat := by change _ < 24 * len m; omega
  rcases hp with hp | hp | hp
  · exact NativeRustcVm.Apart.not_inRange_add g.pts.2 hRd (noWrap_stackBelow g.stack) hj'
      (inRange_mono hp (by omega))
  · exact NativeRustcVm.Apart.not_inRange_add (Apart.symm' g.dstPts) hRd g.dst.2.1 hj' hp
  · exact NativeRustcVm.Apart.not_inRange_add (Apart.symm' g.tmpPts) hRd g.tmp.2.1 hj' hp

private theorem loadLimb [Labels] {env : Env} {r o n : Nat} {b : BitVec 64}
    {w : UInt64} (hb : env.regions[r]? = some (b, n))
    (hw : NativeRustcVm.WordAt env.mem0 (off b o) w) : env.load r o 8 = w.toBitVec := by
  apply load_of_wordAt (env := env)
  rw [Env.base_eq hb]
  exact hw

private theorem loadLeft [Labels] {env : Env} {S : SState} {d : MachineData} {r o n : Nat}
    {b a : BitVec 64} {x : EW} (hm : Match env S d) (hb : env.regions[r]? = some (b, n))
    (ha : env.regions[0]? = some (a, 120)) (hx : EWAt env.mem0 (off b o) x)
    (hw : words S 0 (leftArg r o)) : EWAt d.dmem (off a 16) (1 + x) := by
  have ⟨h0, h1, h2⟩ := NativeRustcVm.Transcript.ewAt_iff.mp hx
  rw [off_off] at h1 h2
  have he := NativeRustcVmX64.Arrays.ewAt_of_writes hm (o := 16) ha (by native_decide)
    (hw (16, c0PlusOne r o) (by simp [leftArg]))
    (hw (24, .load r (o + 8) 8) (by simp [leftArg])) (hw (32, .load r (o + 16) 8) (by simp [leftArg]))
  simp only [c0PlusOne, Sym.eval, BinOp.apply, low_W64, ext_W64, loadLimb hb h0, loadLimb hb h1, loadLimb hb h2] at he
  rw [NativeRustcVmX64.Arrays.ewArg_xor_lo] at he
  exact he

private theorem copyEW [Labels] {env : Env} {S : SState} {d : MachineData} {r o n t j l : Nat}
    {b a : BitVec 64} {x : EW} (hm : Match env S d) (hb : env.regions[r]? = some (b, n))
    (ha : env.regions[t]? = some (a, l)) (hj : j + 24 ≤ l) (hx : EWAt env.mem0 (off b o) x)
    (hw : words S t [(j, .load r o 8), (j + 8, .load r (o + 8) 8), (j + 16, .load r (o + 16) 8)]) :
    EWAt d.dmem (off a j) x := by
  have ⟨h0, h1, h2⟩ := NativeRustcVm.Transcript.ewAt_iff.mp hx
  rw [off_off] at h1 h2
  have he := NativeRustcVmX64.Arrays.ewAt_of_writes hm (o := j) ha hj
    (hw (j, .load r o 8) (by simp))
    (hw (j + 8, .load r (o + 8) 8) (by simp))
    (hw (j + 16, .load r (o + 16) 8) (by simp))
  simp only [Sym.eval, loadLimb hb h0, loadLimb hb h1, loadLimb hb h2] at he
  simp only [ewArg, UInt64.ofBitVec_toBitVec] at he
  cases x
  exact he

variable [Host] {k : Nat}

private theorem localSetup (g : Geo m) {st : MachineState} (fr : St m 8 st.data)
    {D : List Directive} {kk : Nat} {S S' : SState} {rs : List (BitVec 64 × Nat)} {l : Label}
    (hk : D.IsInfixAt Host.prog kk) (hx : exec D S = some (S', .call l))
    (hmid : MidOk F 0 slots S' = true) (hw : writesLocal S' 40)
    (hwf : (frameEnv m st.data F rs (fun _ ↦ 0) (Host.addrOf (kk + D.length)).toBitVec).WF)
    (hm : Match (frameEnv m st.data F rs (fun _ ↦ 0) (Host.addrOf (kk + D.length)).toBitVec) S st.data)
    (hpc : st.pc = Host.addrOf kk) {R : MachineState → Prop}
    (cont : ∀ st1 : MachineState, St m 0 st1.data →
       Match (frameEnv m st.data F rs (fun _ ↦ 0) (Host.addrOf (kk + D.length)).toBitVec) S' st1.data →
       (st1.pc = Labels.label l ∧ retOf st1.data = Host.addrOf (kk + D.length)) →
       NativeRustcVm.SameOutside st.data.dmem st1.data.dmem (stk m) →
       Eventually (step1 Host.exe) R st1) : Eventually (step1 Host.exe) R st := by
  refine exec_at hk hx hwf (fun _ _ ↦ rfl) hpc hm fun st1 mm hp ↦ ?_
  obtain ⟨fr1, hs⟩ := fr.block0 g.stack frame_le hwf mm hmid slots_le (fun w h ↦ (hw w h).1)
  exact cont st1 fr1 mm hp (hs.mono fun _ hq ↦ g.frame_in hq)

private theorem mulLocal (g : Geo m) (hmul : MulSpec) {st : MachineState} (fr : St m 0 st.data)
    {a : BitVec 64} {x y : EW}
    (hRdi : reg st.data .rdi = off (fb m) 40) (hRsi : reg st.data .rsi = a)
    (hRdx : reg st.data .rdx = off (fb m) 16)
    (ha : Readable m a 24) (hsa : OffStack m a 24 N)
    (hx : EWAt st.data.dmem a x) (hy : EWAt st.data.dmem (off (fb m) 16) y)
    {next : Int64} (hp : st.pc = Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel ∧ retOf st.data = next)
    {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = next → St m 8 st2.data →
      EWAt st2.data.dmem (off (fb m) 40) (x * y) → NativeRustcVm.SameOutside st.data.dmem st2.data.dmem (stk m) →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) →
      Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hc : F + ewMulStack ≤ N := by native_decide
  have hsp : rspOf st.data = fb m := by rw [fr.frame.sp, off_zero]
  have hpre : EWMulPre st.data := by
    unfold EWMulPre
    rw [hRdi, hRsi, hRdx]
    exact ⟨stackOk_callee g.stack fr.frame.kept hsp hc,
      g.localArg fr hc (by native_decide) (by native_decide), g.inputArg fr hc ha hsa,
      g.localArg fr hc (by native_decide) (by native_decide)⟩
  refine callLocal g fr hc (by decide : 40 + 24 ≤ 64) hmul hp hpre
    (fun d' hq ↦ ⟨by rw [← hRdi]; exact hq.2.1, hq.2.2⟩) fun d' fr' hq hs hsv ↦ ?_
  have hv := hq.1
  rw [hRdi, hRsi, hRdx, NativeRustcVm.ewOf_of_ewAt hx, NativeRustcVm.ewOf_of_ewAt hy] at hv
  exact cont ⟨d', next⟩ rfl fr' hv hs hsv

/-- At the final loop edge the result is in RDI's entry slot, not the scratch slot. -/
abbrev Done (m : MachineData) (k : Nat) (s : MachineState) :=
  s.pc = Host.addrOf (k + b6Offset) ∧ St m 8 s.data ∧ EWAt s.data.dmem (out m) (fold m (len m)).1

omit [Host] in
private theorem count_lt (g : Geo m) : 24 * len m < 2 ^ 64 :=
  NativeRustcVmX64.Arrays.lt_of_offStack g.pts.1.2 g.pts.2

omit [Host] in
private theorem count_step {n : Nat} (hn : 0 < n) (hb : 24 * n < 2 ^ 64) :
    BinOp.apply .add .W64 18446744073709551592#64 (BitVec.ofNat 64 (24 * n)) = BitVec.ofNat 64 (24 * (n - 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : 24 * (n - 1) < 2 ^ 64)]
  omega

private theorem branch (hp : Placed code k) (g : Geo m) {i : Nat} (hi : i < len m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b5Offset)) (fr : St m 8 st.data)
    (hr : LoopRegs m st.data (len m - i)) (hpNext : reg st.data .rbp = off (point m) (24 * (i + 1)))
    (ha : EWAt st.data.dmem (out m) (fold m (i + 1)).1)
    (hs : EWAt st.data.dmem (scratch m) (fold m (i + 1)).2) :
    Eventually (step1 Host.exe) (fun s' ↦ Done m k s' ∨ (s'.pc = Host.addrOf (k + b2Offset) ∧ Inv m (i + 1) s'.data)) st := by
  have hwf := g.wf fr.frame.kept (ret := 0) (rs := []) (by simp) (by simp) (by simp)
  refine exec_at (infix_of b5_in_code (by simp [b5]) hp) exit_b5 hwf nofun hpc (matchMid fr)
    fun st1 hm1 hc ↦ .done _ ?_
  obtain ⟨hmid, hmem, hregs⟩ := after_eq run_b5 ▸ ok_b5
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem
  have fr1 : St m 8 st1.data := ⟨Frame.of_block fr.frame hwf hm1 hmid slots_le, by rw [hd]; exact fr.same⟩
  have bound := count_lt g
  have hcount : nextCount.eval (frameEnv m st.data F [] (fun _ ↦ 0) 0) = BitVec.ofNat 64 (24 * (len m - (i + 1))) := by
    show BinOp.apply .add .W64 18446744073709551592#64 (reg st.data .r13) = _
    rw [hr.r13, count_step (by omega) (by omega), show len m - i - 1 = len m - (i + 1) by omega]
  simp only [PcOk, SBool.eval, hcount, Sym.eval, CmpOp.apply, low_W64] at hc
  rw [count_beq_zero (by omega)] at hc
  by_cases hlast : i + 1 = len m
  · left
    have ht : 24 * (len m - (i + 1)) = 0 := by omega
    simp only [ht, decide_true, Bool.not_true, Bool.false_eq_true, ite_false] at hc
    refine ⟨hc.trans (by rw [Nat.add_assoc, b5_next]), fr1, ?_⟩
    rw [hd, ← hlast]; exact ha
  · right
    have ht : ¬24 * (len m - (i + 1)) = 0 := by omega
    simp only [decide_eq_false ht, Bool.not_false, ite_true] at hc
    refine ⟨hc.trans (hp.label label_2_at), fr1, by omega, ?_, ?_, by rwa [hd], by rwa [hd]⟩
    · exact ⟨(hm1.regs _ _ (hregs (.rbx, .reg .rbx) (by simp))).trans hr.rbx,
        (hm1.regs _ _ (hregs (.r14, .reg .r14) (by simp))).trans hr.r14,
        (hm1.regs _ _ (hregs (.r12, .reg .r12) (by simp))).trans hr.r12,
        (hm1.regs _ _ (hregs (.r15, .reg .r15) (by simp))).trans hr.r15,
        (hm1.regs _ _ (hregs (.r13, nextCount) (by simp))).trans hcount⟩
    · exact (hm1.regs _ _ (hregs (.rdx, .reg .rbp) (by simp))).trans hpNext

/-- Store the new accumulator, and square the generator into the independent scratch slot. -/
private theorem squareStep (hp : Placed code k) (g : Geo m) (hsq : SquareSpec) {i : Nat} (hi : i < len m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset)) (fr : St m 8 st.data)
    (hr : LoopRegs m st.data (len m - i)) (hpNext : reg st.data .rbp = off (point m) (24 * (i + 1)))
    (hacc : EWAt st.data.dmem (off (fb m) 40) (fold m (i + 1)).1)
    (hgen : EWAt st.data.dmem (scratch m) (fold m i).2) :
    Eventually (step1 Host.exe) (fun s' ↦ Done m k s' ∨ (s'.pc = Host.addrOf (k + b2Offset) ∧ Inv m (i + 1) s'.data)) st := by
  have wf := g.wfBoth fr.frame.kept (ret := (Host.addrOf (k + b4Offset + b4.length)).toBitVec)
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 wf (fun _ _ ↦ rfl) hpc
    (matchBoth fr hr.r14 hr.rbx) fun st1 mm hp1 ↦ ?_
  obtain ⟨hm, hw, hwriteGen, hwriteAcc, hregs⟩ := after_eq run_b4 ▸ ok_b4
  have hW : ∀ q, Written _ _ q → NativeRustcVm.InRange (fb m) F q ∨ dsts m q := fun q hq ↦ (g.writtenPair wf
    (fun w h ↦ (hw w h).imp (fun h' ↦ ⟨h'.1, h'.2.trans (by decide : 40 ≤ F)⟩) id) (q := q) hq).imp id Or.inl
  obtain ⟨fr1, _⟩ := fr.block g.stack frame_le wf mm hm slots_le hW
  have hwGen := copyEW mm (r := 2) (o := 0) (t := 0) (j := 16) rfl rfl (by native_decide)
    (by rw [off_zero]; exact hgen) hwriteGen
  have hwAcc := copyEW mm (r := 0) (o := 40) (t := 1) (j := 0) rfl rfl (by native_decide) hacc hwriteAcc
  have hwAcc' : EWAt st1.data.dmem (out m) (fold m (i + 1)).1 := by rwa [off_zero] at hwAcc
  have hdi : reg st1.data .rdi = scratch m := (mm.regs _ _ (hregs (.rdi, .reg .rbx) (by simp))).trans hr.rbx
  have hsi : reg st1.data .rsi = off (fb m) 16 := (mm.regs _ _ (hregs (.rsi, .reg .r12) (by simp))).trans hr.r12
  have hc : F + ewSquareStack ≤ N := by native_decide
  have hsp : rspOf st1.data = fb m := by rw [fr1.frame.sp, off_zero]
  have hpre : EWSquarePre st1.data := by
    unfold EWSquarePre
    rw [hdi, hsi]
    exact ⟨stackOk_callee g.stack fr1.frame.kept hsp hc,
      g.inputArg fr1 hc ⟨g.tmp.1, g.tmp.2.1⟩ g.tmp.2.2, g.localArg fr1 hc (by native_decide) (by native_decide)⟩
  refine Fr.call g.stack frame_le (c := 0) (lo := 0) (len := 0) (by omega) (by simpa using hc)
    (fun p hp ↦ ⟨Nat.zero_le _, Nat.zero_le _, slots_le p hp⟩) (by omega)
    (fun _ hq ↦ g.outside_frame hq) (X := NativeRustcVm.InRange (scratch m) 24)
    (fun _ hq ↦ .inl (.inr hq)) hsq fr1 hp1 hpre
    (fun d' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 (fun _ hq' ↦ by rw [hdi] at hq'; exact hq'.symm), hq.2.2⟩)
    fun d2 fr2 hpost hsame hsv ↦ ?_
  have hwAcc2 : EWAt d2.dmem (out m) (fold m (i + 1)).1 := by
    refine NativeRustcVm.Transcript.bytesAt_congr hwAcc' fun j hj ↦ hsame _ fun hq ↦ ?_
    rw [NativeRustcVm.length_ewBytes] at hj
    rcases hq with hq | hq
    · exact NativeRustcVm.Apart.not_inRange_add g.dst.2.2 g.dst.2.1 (noWrap_stackBelow g.stack) hj
        (inRange_mono (g.callee_in fr1 hc hq) (by omega))
    · exact NativeRustcVm.Apart.not_inRange_add g.dstTmp g.dst.2.1 g.tmp.2.1 hj hq
  have hsq2 := hpost.1
  rw [hdi, hsi, NativeRustcVm.ewOf_of_ewAt hwGen] at hsq2
  have hkeep := regsFrom mm rfl (rs := [Reg64.rbx, .r14, .r12, .r15, .r13]) (fun r hr' ↦ by
    apply hregs (r, .reg r)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl <;> simp)
  refine branch hp g hi (st := ⟨d2, _⟩) (by rw [Nat.add_assoc, b4_next]) fr2
    ((hr.keep hkeep).keep (keep_saved hsv)) ((hsv .rbp rfl).trans ((mm.regs _ _ (hregs (.rbp, .reg .rbp) (by simp))).trans hpNext))
    hwAcc2 ?_
  rw [fold_succ hi]; exact hsq2

/-- Two cubic multiplications and one square advance the fold by a coordinate. -/
theorem step (hp : Placed code k) (g : Geo m) (hmul : MulSpec) (hsq : SquareSpec) {i : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b2Offset)) (hI : Inv m i st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ Done m k s' ∨ (s'.pc = Host.addrOf (k + b2Offset) ∧ Inv m (i + 1) s'.data)) st := by
  let x := (pts m)[i]'(len_lt_pts hI.lt)
  let y := (fold m i).2
  let pr := x * (1 + y)
  have wf := g.wfGen hI.fr.frame.kept (ret := (Host.addrOf (k + b2Offset + b2.length)).toBitVec)
  obtain ⟨hm2, hw2, hl2, hr2⟩ := after_eq run_b2 ▸ ok_b2
  refine localSetup g hI.fr (infix_of b2_in_code (by simp [b2]) hp) run_b2 hm2 hw2 wf
    (matchGen hI.fr hI.regs.rbx) hpc fun st1 fr1 mm1 hp1 hs1 ↦ ?_
  have ea := loadLeft mm1 (r := 1) (o := 0) rfl rfl (by rw [off_zero]; exact hI.gen) hl2
  have hr2' : regsAre _ (mulRegs .rdx) := fun p hp ↦ hr2 p (List.mem_cons_of_mem _ hp)
  have e14 := mulKeeps mm1 rfl hr2'
  have pNext : reg st1.data .rbp = off (point m) (24 * (i + 1)) := by
    rw [show reg st1.data .rbp = _ from mm1.regs _ _ (hr2 (.rbp, .bin .add .W64 (.reg .rdx) (.lit 24)) (by simp))]
    show off (reg st.data .rdx) 24 = _
    rw [hI.point, off_off, show 24 * i + 24 = 24 * (i + 1) by omega]
  have hr1 := hI.regs.keep e14
  obtain ⟨hx, hxs⟩ := g.pointArg hI.lt
  refine mulLocal g hmul fr1 ((mm1.regs _ _ (hr2' (.rdi, .reg .r15) (by simp [mulRegs]))).trans hI.regs.r15)
    ((mm1.regs _ _ (hr2' (.rsi, .reg .rdx) (by simp [mulRegs]))).trans hI.point)
    ((mm1.regs _ _ (hr2' (.rdx, .reg .r12) (by simp [mulRegs]))).trans hI.regs.r12)
    hx hxs (pointAt g hI.lt fr1.same) ea hp1 fun st2 hp2 fr2 (hprod : EWAt _ _ pr) hs2 hsv2 ↦ ?_
  have hr2'' := hr1.keep (keep_saved hsv2)
  have pNext2 := (hsv2 .rbp rfl).trans pNext
  have wf2 := g.wf fr2.frame.kept (rs := []) (ret := (Host.addrOf (k + b3Offset + b3.length)).toBitVec)
    (by simp) (by simp) (by simp)
  obtain ⟨hm3, hw3, hl3, hr3⟩ := after_eq run_b3 ▸ ok_b3
  refine localSetup g fr2 (infix_of b3_in_code (by simp [b3]) hp) run_b3 hm3 hw3 wf2 (matchMid fr2)
    (hp2.trans (by rw [Nat.add_assoc, b2_next])) fun st3 fr3 mm3 hp3 hs3 ↦ ?_
  have harg := loadLeft mm3 (r := 0) (o := 40) rfl rfl hprod hl3
  have hr3' : regsAre _ (mulRegs .r14) := fun p hp ↦ hr3 p (List.mem_cons_of_mem _ hp)
  have hr3'' := hr2''.keep (mulKeeps mm3 rfl hr3')
  have hacc3 := g.keepEW g.dst.2.1 g.dst.2.2
    ((hs1.trans (hs2.trans hs3)).mono fun _ hq ↦ hq.elim id fun hq ↦ hq.elim id id) hI.acc
  have hgen3 := g.keepEW g.tmp.2.1 g.tmp.2.2
    ((hs1.trans (hs2.trans hs3)).mono fun _ hq ↦ hq.elim id fun hq ↦ hq.elim id id) hI.gen
  refine mulLocal g hmul fr3 ((mm3.regs _ _ (hr3' (.rdi, .reg .r15) (by simp [mulRegs]))).trans hr2''.r15)
    ((mm3.regs _ _ (hr3' (.rsi, .reg .r14) (by simp [mulRegs]))).trans hr2''.r14)
    ((mm3.regs _ _ (hr3' (.rdx, .reg .r12) (by simp [mulRegs]))).trans hr2''.r12)
    ⟨g.dst.1, g.dst.2.1⟩ g.dst.2.2 hacc3 harg hp3 fun st4 hp4 fr4 hprod4 hs4 hsv4 ↦ ?_
  have hpNext4 := (hsv4 .rbp rfl).trans ((mm3.regs _ _ (hr3 (.rbp, .reg .rbp) (by simp))).trans pNext2)
  refine squareStep hp g hsq hI.lt (hp4.trans (by rw [Nat.add_assoc, b3_next])) fr4
    (hr3''.keep (keep_saved hsv4)) hpNext4 ?_ (g.keepEW g.tmp.2.1 g.tmp.2.2 hs4 hgen3)
  rw [fold_succ hI.lt]; exact hprod4

end

end NativeRustcVmX64.Arrays.IndexMleFrom
