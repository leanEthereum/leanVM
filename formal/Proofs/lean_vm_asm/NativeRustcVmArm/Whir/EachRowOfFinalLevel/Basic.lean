module

public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.Exec
public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.Frame
public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.Model
public import NativeRustcVmArm.Whir.RowsMove

namespace NativeRustcVmArm.Whir.EachRowOfFinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.EachRowOfFinalLevel NativeVm.Model
open NativeRustcVm (Region WordAt WordsAt EWAt InAny ewOf wordOf)
open NativeRustcVm.Transcript (off off_add off_zero toNat_off RowsAt rowsBytes queryCap maxLeafWords)
open NativeRustcVm.Whir

@[expose] public section

abbrev fb (m : MachineData) := stackBelow m frameBytes
abbrev loc (m : MachineData) (o : Nat) := off (fb m) o
abbrev N := eachRowFinalStack
abbrev Fr (m : MachineData) := Frame m frameBytes N slots []
abbrev idx (m : MachineData) := m.regs.X0.toNat
abbrev n (m : MachineData) := m.regs.X2.toNat
abbrev qs (m : MachineData) := wordSlice m m.regs.X1.toBitVec (n m)
abbrev qp (m : MachineData) (j : Nat) := off m.regs.X1.toBitVec (8 * j)
abbrev remain (m : MachineData) (j : Nat) := BitVec.ofNat 64 (8 * (n m - j))
abbrev al (m : MachineData) := slice m m.regs.X4 m.regs.X5
abbrev coeffs (m : MachineData) := slice m (eachRowEnv m 1) (eachRowEnv m 2)
abbrev tabPtr (m : MachineData) := (eachRowEnv m 0).toBitVec
abbrev coeffPtr (m : MachineData) := (eachRowEnv m 1).toBitVec
abbrev coeffLen (m : MachineData) := eachRowEnv m 2
abbrev spills (m : MachineData) : List UInt64 := [m.regs.X0, m.regs.X4, m.regs.X5, m.regs.X3]
abbrev Spills (m d : MachineData) := WordsAt d.dmem (loc m 8) (spills m)
abbrev Done (m : MachineData) (rows : RowsW) (mu : Nat) (s : MachineState) :=
  s.pc = retOf m ∧ EachRowFinalPost rows mu m s.data

structure Stable (m d : MachineData) : Prop where
  fr : Fr m d
  spill : Spills m d
  tab : d.regs.X27.toBitVec = tabPtr m
  coeff : d.regs.X26.toBitVec = coeffPtr m
  len : d.regs.X25 = coeffLen m
  eight : d.regs.X19 = 8
  what : d.regs.X29.toBitVec = loc m 2120

structure Inv (m : MachineData) (rows : RowsW) (mu j : Nat) (d : MachineData) : Prop extends Stable m d where
  src : d.regs.X22.toBitVec = qp m j
  rem : d.regs.X8.toBitVec = remain m j
  bound : j ≤ n m
  passed : ∀ i (hi : i < (qs m).size), i < j → EachRow.leafOk (idx m) mu (al m) (coeffs m) rows (qs m)[i] = true

structure Live (m : MachineData) (j : Nat) (query : UInt64) (d : MachineData) : Prop extends Stable m d where
  queryReg : d.regs.X24 = query
  nextQ : d.regs.X22.toBitVec = qp m (j + 1)
  rem : d.regs.X20.toBitVec = remain m j

end

public section

variable {m d d' : MachineData} {a : Region} {q : BitVec 64} {rows : RowsW} {mu j : Nat}
variable {qv : UInt64}

@[simp] theorem query_size : (qs m).size = n m := by simp [wordSlice, NativeRustcVm.wordsOf]

theorem stackFrame : frameBytes ≤ N := by native_decide
theorem stackLeaf : frameBytes + rowsLeafStack ≤ N := by native_decide
theorem stackLanes : frameBytes + lanesOfStack ≤ N := stackFrame
theorem stackFold : frameBytes + foldRowStack ≤ N := by native_decide
theorem stackTable : frameBytes + subspaceAtTableStack ≤ N := by native_decide
theorem stackNovel : frameBytes + novelEvalStack ≤ N := by native_decide

theorem slots_hi : ∀ p ∈ slots, 2400 ≤ p.1 ∧ p.1 + 8 ≤ frameBytes := by native_decide

theorem queryBytes_lt (h : EachRowFinalPre a q rows mu m) : 8 * n m < 2 ^ 64 := by
  have hn : m.regs.X1.toBitVec.toNat + 8 * n m ≤ 2 ^ 64 := h.1.2.2.2.2.2.1.1.2
  have ha := h.1.2.2.2.2.2.1.2
  have hs : N ≤ m.regs.SP.toNat := h.1.1.2.1
  have hsp := m.regs.SP.toNat_lt
  have hF : 2496 ≤ N := stackFrame
  change Apart m.regs.X1.toBitVec (8 * n m) (stackBelow m N) N at ha
  unfold Apart at ha
  rw [toNat_stackBelow hs] at ha
  omega

theorem remZero (h : EachRowFinalPre a q rows mu m) (hj : j ≤ n m) :
    (remain m j == 0#64) = decide (j = n m) := by
  have hn := queryBytes_lt h
  rw [bv_beq_toNat]
  change decide (8 * (n m - j) % 2 ^ 64 = 0) = decide (j = n m)
  rw [Nat.mod_eq_of_lt (by omega)]
  by_cases he : j = n m
  · simp [he]
  · have hh : 8 * (n m - j) ≠ 0 := by omega
    simp [he, hh]

theorem remNext (hj : j < n m) : remain m j - 8#64 = remain m (j + 1) := by
  have he : 8 * (n m - j) = 8 * (n m - (j + 1)) + 8 := by omega
  unfold remain
  rw [he, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem wordSpill (h : Spills m d) (i : Nat) (hi : i < 4) :
    WordAt d.dmem (loc m (8 + 8 * i)) (spills m)[i] := by
  have hh := NativeRustcVm.wordsAt_getElem h (i := i) hi
  rwa [off_add] at hh

theorem argEq (h : Fr m d) (pre : EachRowFinalPre a q rows mu m) {b : BitVec 64} {l : Nat}
    (hin : WhirIn m b l N) : ∀ i < l,
    d.dmem.get? (off b i) = m.dmem.get? (off b i) :=
  h.get?_arg pre.1.1 hin (by simp)

theorem rowsAt (h : Fr m d) (pre : EachRowFinalPre a q rows mu m) :
    RowsAt d.dmem m.regs.X3.toBitVec a q rows := by
  apply Levels.rowsAt_move pre.1.2.1
  · intro i hi u hu t ht
    have hl := NativeRustcVm.length_wordBytes u
    rw [hl] at ht
    rw [off_add, argEq h pre pre.1.2.2.1 _ (by change 8 * i + t < 48; omega), ← off_add]
    exact hu t (by rwa [hl])
  · exact argEq h pre pre.1.2.2.2.1
  · exact argEq h pre pre.1.2.2.2.2.1

theorem queryAt (h : Fr m d) (pre : EachRowFinalPre a q rows mu m) (hj : j < (qs m).size) :
    wordOf d.dmem (qp m j) = (qs m)[j] := by
  have hj' : j < m.regs.X2.toNat := by simpa using hj
  rw [show (qs m)[j] = wordOf m.dmem (qp m j) from by simp [wordSlice, qp, off]]
  apply NativeRustcVm.wordOf_congr
  intro i hi
  rw [off_add]
  exact argEq h pre pre.1.2.2.2.2.2.1 _ (by omega)

theorem alphasEq (h : Fr m d) (pre : EachRowFinalPre a q rows mu m) :
    slice d m.regs.X4 m.regs.X5 = al m := by
  unfold slice
  rw [NativeRustcVm.ewsOf_congr (fun i hi ↦ argEq h pre pre.1.2.2.2.2.2.2.1 i hi)]
  rfl

theorem coeffsEq (h : Fr m d) (pre : EachRowFinalPre a q rows mu m) :
    slice d (eachRowEnv m 1) (coeffLen m) = coeffs m := by
  unfold slice
  rw [NativeRustcVm.ewsOf_congr (fun i hi ↦ argEq h pre pre.2.2.2.2.2 i hi)]
  rfl

theorem scratchSub (pre : EachRowFinalPre a q rows mu m) {o l : Nat} (ho : 40 ≤ o) (hl : o + l ≤ 2400)
    {p : BitVec 64} (hp : InRange (loc m o) l p) : InRange (loc m 40) 2360 p := by
  have hF : (fb m).toNat + 2496 ≤ 2 ^ 64 := (frame_ok pre.1.1 stackFrame).2.1
  have ht := toNat_off (b := fb m) (j := 40) (by omega)
  have ho' := toNat_off (b := fb m) (j := o) (by omega)
  have hn1 : NoWrap (loc m o) l := NativeRustcVm.NoWrap.sub hF (by omega : o + l ≤ 2496)
  have hn2 : NoWrap (loc m 40) 2360 := NativeRustcVm.NoWrap.sub hF (by decide : 40 + 2360 ≤ 2496)
  rw [Sym.inRange_iff hn1, ho'] at hp
  rw [Sym.inRange_iff hn2, ht]
  omega

private theorem keepScratch (pre : EachRowFinalPre a q rows mu m) (hf : Fr m d) {C : Nat} {rs : List Region}
    (hle : frameBytes + C ≤ N) (hs : ChangesIn d d' C rs)
    (hr : ∀ p, InAny rs p → InRange (loc m 40) 2360 p) (hsp : d'.regs.SP = d.regs.SP)
    (hk : Kept d.dmem d'.dmem) (hb : Spills m d) : Fr m d' ∧ Spills m d' := by
  let W := fun p ↦ InAny rs p ∨ InRange (stackBelow d C) C p
  have outside : ∀ o < frameBytes, o < 40 ∨ 2400 ≤ o → ¬ W (loc m o) := by
    intro o hot ho h
    rcases h with h | h
    · have hF : (fb m).toNat + 2496 ≤ 2 ^ 64 := (frame_ok pre.1.1 stackFrame).2.1
      have ho' : o < 2496 := hot
      have he := toNat_off (b := fb m) (j := o) (by omega)
      have ht := toNat_off (b := fb m) (j := 40) (by omega)
      have hn : NoWrap (loc m 40) 2360 := NativeRustcVm.NoWrap.sub hF (by decide : 40 + 2360 ≤ 2496)
      have hh := hr _ h
      rw [Sym.inRange_iff hn, he, ht] at hh
      omega
    · have hh : ¬ InRange (stackBelow d C) C (loc m o) := by
        unfold stackBelow loc off
        rw [hf.sp]
        have hSP := m.regs.SP.toNat_lt
        have hle' : frameBytes + C ≤ m.regs.SP.toNat := hle.trans pre.1.1.2.1
        exact not_inRange_below (by omega)
      exact hh h
  have hfr : Fr m d' := hf.change hs (fun p hw ↦ .inr (hw.elim
      (fun hw ↦ inRange_frame_sub pre.1.1 stackFrame (by decide : 40 + 2360 ≤ 2496) (hr _ hw))
      (fun hw ↦ inRange_stack_sub hw hf.sp hle pre.1.1.2.1))) (fun p hp i hi ↦ by
        rw [addr_add]
        obtain ⟨hl, hh⟩ := slots_hi p hp
        exact outside _ (by omega) (.inr (by omega)))
      (fun x hx hn ↦ by
        have he : freeRegs slots = [] := by native_decide
        have hx := mem_freeRegs hx hn
        rw [he] at hx
        exact absurd hx List.not_mem_nil) hsp hk
  refine ⟨hfr, NativeRustcVm.BytesAt.of_sameOutside hb hs fun i hi ↦ ?_⟩
  have hi' : i < 32 := by rw [NativeRustcVm.length_wordsBytes] at hi; exact hi
  rw [off_add]
  exact outside _ (by change 8 + i < 2496; omega) (.inl (by omega))

/-- Every byte of a scratch argument is apart from an external input. -/
theorem apartLoc (pre : EachRowFinalPre a q rows mu m) {b : BitVec 64} {l o s : Nat}
    (h : WhirIn m b l N) (hle : o + s ≤ 2496) :
    Apart (loc m o) s b l := by
  have ha := apart_frame h.2 stackFrame pre.1.1.2.1
  have hfn : (fb m).toNat = m.regs.SP.toNat - 2496 := (frame_ok pre.1.1 stackFrame).2.2
  have hSP := m.regs.SP.toNat_lt
  have hmin : 2496 ≤ m.regs.SP.toNat := stackFrame.trans pre.1.1.2.1
  have he := toNat_off (b := fb m) (j := o) (by omega)
  change Apart b l (fb m) 2496 at ha
  unfold Apart at ha ⊢
  rw [he]
  omega

theorem scratchRegion (pre : EachRowFinalPre a q rows mu m) {o s : Nat}
    (hlo : 40 ≤ o) (hhi : o + s ≤ 2400) :
    ∀ p, InAny [⟨loc m o, s⟩] p → InRange (loc m 40) 2360 p := by
  rintro p ⟨r, hr, hp⟩
  simp only [List.mem_singleton] at hr
  subst r
  exact scratchSub pre hlo hhi hp

theorem changesLocal {C : Nat} {b : BitVec 64} {s : Nat}
    (h : Changes d d' C b s) : ChangesIn d d' C [⟨b, s⟩] :=
  fun p hp ↦ h p fun hh ↦ hp (hh.elim (fun h ↦ .inl ⟨⟨b, s⟩, by simp, h⟩) .inr)

abbrev liveRegs : List XReg := [.X19, .X20, .X22, .X24, .X25, .X26, .X27, .X29]

theorem Stable.move (h : Stable m d) (hf : Fr m d') (hs : Spills m d')
    (hr : ∀ x, calleeSaved x = true → d'.regs.getXReg x = d.regs.getXReg x) : Stable m d' :=
  ⟨hf, hs, (congrArg UInt64.toBitVec (hr .X27 rfl)).trans h.tab,
    (congrArg UInt64.toBitVec (hr .X26 rfl)).trans h.coeff, (hr .X25 rfl).trans h.len,
    (hr .X19 rfl).trans h.eight, (congrArg UInt64.toBitVec (hr .X29 rfl)).trans h.what⟩

theorem Stable.call (h : Stable m d) (pre : EachRowFinalPre a q rows mu m) {C : Nat} {rs : List Region}
    (hle : frameBytes + C ≤ N) (hs : ChangesIn d d' C rs)
    (hr : ∀ p, InAny rs p → InRange (loc m 40) 2360 p) (hsv : Saved d d') : Stable m d' := by
  obtain ⟨hf, hsp⟩ := keepScratch pre h.fr hle hs hr hsv.2.1 hsv.2.2 h.spill
  exact h.move hf hsp hsv.1

theorem Live.move (h : Live m j qv d) (hf : Stable m d')
    (hr : ∀ x, calleeSaved x = true → d'.regs.getXReg x = d.regs.getXReg x) : Live m j qv d' :=
  ⟨hf, (hr .X24 rfl).trans h.queryReg, (congrArg UInt64.toBitVec (hr .X22 rfl)).trans h.nextQ,
    (congrArg UInt64.toBitVec (hr .X20 rfl)).trans h.rem⟩

/-- Preserve the environmental and loop registers across a block that writes nothing. -/
theorem Live.block [Labels] (h : Live m j qv d) {env : Env} {S S' : SState}
    (hm : Match env S d) (hm' : Match env S' d') (hwf : env.WF) (hd : env.mem0 = d.dmem)
    (hk : keepsRegs S S' liveRegs = true) (hmem : S'.mem = []) : Live m j qv d' := by
  have he : freeRegs slots = [] := by native_decide
  simp only [keepsRegs, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hk
  obtain ⟨hr, hsp⟩ := hk
  have hf := h.fr.of_regs hm hm' hwf hd.symm (by rw [keepsRegs, he]; simp [hsp]) hmem
  have hm'Eq := (hm'.dmem_eq hwf hmem).trans hd
  have hregs : ∀ x ∈ liveRegs, d'.regs.getXReg x = d.regs.getXReg x := by
    intro r hr'
    obtain ⟨hv, heq⟩ := hr r hr'
    obtain ⟨v, hve⟩ := Option.isSome_iff_exists.mp hv
    exact Match.reg_eq hm hm' hve (heq.trans hve)
  have hp : Spills m d' := fun i hi ↦ by rw [hm'Eq]; exact h.spill i hi
  exact ⟨⟨hf, hp, (congrArg UInt64.toBitVec (hregs .X27 (by simp [liveRegs]))).trans h.tab,
    (congrArg UInt64.toBitVec (hregs .X26 (by simp [liveRegs]))).trans h.coeff,
    (hregs .X25 (by simp [liveRegs])).trans h.len, (hregs .X19 (by simp [liveRegs])).trans h.eight,
    (congrArg UInt64.toBitVec (hregs .X29 (by simp [liveRegs]))).trans h.what⟩,
    (hregs .X24 (by simp [liveRegs])).trans h.queryReg,
    (congrArg UInt64.toBitVec (hregs .X22 (by simp [liveRegs]))).trans h.nextQ,
    (congrArg UInt64.toBitVec (hregs .X20 (by simp [liveRegs]))).trans h.rem⟩

theorem Live.call (h : Live m j qv d) (pre : EachRowFinalPre a q rows mu m) {C : Nat} {rs : List Region}
    (hle : frameBytes + C ≤ N) (hs : ChangesIn d d' C rs)
    (hr : ∀ p, InAny rs p → InRange (loc m 40) 2360 p) (hsv : Saved d d') : Live m j qv d' :=
  h.move (h.toStable.call pre hle hs hr hsv) hsv.1

theorem atPC [Host] {s : MachineState} {p : Int64} {Q : MachineState → Prop}
    (h : s.pc = p) (hr : Eventually (step1 Host.exe) Q ⟨s.data, p⟩) :
    Eventually (step1 Host.exe) Q s := by cases s; cases h; exact hr

end

end NativeRustcVmArm.Whir.EachRowOfFinalLevel
