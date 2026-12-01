module

public import X86.Pilot.ExecLogAtWalks
public import X86.Pilot.ExecDlogAtKit
public import X86.Pilot.LogBelowDefs

/-!
# `cpu::execute::log_at`: the contract

`log_at(m, g, fp, offset, what) -> Res<u32>`: `k_word_at(m, fp, offset, what)?`, then `g.log(p)`, which is
`log_below(p, MAX_CELLS)`, `None` giving `Err(fault(Fault::NotAGPower { what, value: p }))`. RDI the result's slot
(`sret`, 16 bytes: the `u32` tag, the value at 4 or the box at 8), the memory split in RSI and RDX, the `GPow` in RCX,
`fp` and `offset` in R8D and R9D, `what` on the stack. The cell's index, page and words are `dlog_at`'s
(`ExecDlogAt.cD`, `loD`, `hiD`). The window `W 536` holds the callees' stacks, the frame (`R 112`, region 0 of the
walks), the return address and `what`.
-/

namespace X86.Pilot.ExecLogAt

open X86.Sym X86.Code.F.Execute_log_at_8d4fe02a X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.GPowX X86.Pilot.ExtKit
open X86.Pilot.ExecDlogAt (cD segD offD pageD srcD loD hiD BoxD)

@[expose] public section

/-- The result's slot. -/
def outOf (m : MachineData) : BitVec 64 := reg m .rdi
/-- The `GPow`. -/
def gOf (m : MachineData) : BitVec 64 := reg m .rcx

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(72, reg m .rbx), (80, reg m .r12), (88, reg m .r13), (96, reg m .r14), (104, reg m .r15),
    (112, word m.dmem (rspOf m))]

section
variable [AllocModel]

/-- A box for the `GPow` at `g`: `BabyOk`, it and its table apart from the window `V`, the `GPow`'s 96 bytes and its
three blocks. -/
structure BoxL (d : DataMem) (g V B : BitVec 64) : Prop where
  ok : Dlog.BabyOk d B
  w : Dlog.Away d B V (stack + 560)
  s : Dlog.Away d B g 96
  p : Dlog.Away d B (ptrW d g) (capW d g * 8)
  i : mN d (g + BitVec.ofNat 64 24) ≠ 0 →
    Dlog.Away d B (mP d (g + BitVec.ofNat 64 24)) (24 * mN d (g + BitVec.ofNat 64 24))
  c : mN d (g + BitVec.ofNat 64 56) ≠ 0 →
    Dlog.Away d B (mP d (g + BitVec.ofNat 64 56)) (24 * mN d (g + BitVec.ofNat 64 56))

section
variable [XHostV]

/-- What `Mem::cell` needs of cell `c`, its page and the cell apart from the window. -/
structure CellL (m : MachineData) : Prop where
  lab32 : MemCell.lab.toNat + 24 ≤ 2 ^ 32
  page : segD m < (reg m .rdx).toNat → Mapped m.dmem (pageD m) 24 ∧ NoWrap (pageD m) 24 ∧
    Apart (pageD m) 24 (W 536 m) (stack + 560) ∧ offD m < (word m.dmem (pageD m + BitVec.ofNat 64 16)).toNat
  sMap : Mapped m.dmem (srcD m) 24
  sNw : NoWrap (srcD m) 24
  sW : Apart (srcD m) 24 (W 536 m) (stack + 560)

/-- The precondition: the window data memory, not wrapping, apart from the registry, RSP `8 mod 16`, DF clear; the
result data memory, not wrapping, apart from the registry and the window; `log_below`'s precondition on the `GPow`
(`LogBelow.Pre`) with the window in place of its own, the `GPow` and its blocks apart from the result; for a cell in
range, what `Mem::cell` needs. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 536 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W 536 m) (stack + 560)
  wNw : NoWrap (W 536 m) (stack + 560)
  wG : Apart (W 536 m) (stack + 560) base size
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 16
  oNw : NoWrap (outOf m) 16
  oG : Apart (outOf m) 16 base size
  oW : Apart (outOf m) 16 (W 536 m) (stack + 560)
  gp : GPowOk m.dmem (gOf m)
  aw : Away m.dmem (gOf m) (W 536 m) (stack + 560)
  a88 : Away m.dmem (gOf m) (gOf m + BitVec.ofNat 64 88) 8
  sMap : Mapped m.dmem (gOf m) 96
  sNw : NoWrap (gOf m) 96
  sG : Apart (gOf m) 96 base size
  sW : Apart (gOf m) 96 (W 536 m) (stack + 560)
  sO : Apart (gOf m) 96 (outOf m) 16
  ao : Away m.dmem (gOf m) (outOf m) 16
  cl : mL m.dmem (gOf m + BitVec.ofNat 64 56) < 2 ^ 36
  il : mL m.dmem (gOf m + BitVec.ofNat 64 24) < 2 ^ 37
  cH : mN m.dmem (gOf m + BitVec.ofNat 64 56) ≠ 0 → 2 ≤ mN m.dmem (gOf m + BitVec.ofNat 64 56) ∧
    mL m.dmem (gOf m + BitVec.ofNat 64 56) < mN m.dmem (gOf m + BitVec.ofNat 64 56)
  iH : mN m.dmem (gOf m + BitVec.ofNat 64 24) ≠ 0 → 2 ≤ mN m.dmem (gOf m + BitVec.ofNat 64 24) ∧
    mL m.dmem (gOf m + BitVec.ofNat 64 24) < mN m.dmem (gOf m + BitVec.ofNat 64 24)
  tAt : BytesAt m.dmem F64Inv.T F64Inv.stepBytes
  tNw : NoWrap F64Inv.T 128
  tG : Apart F64Inv.T 128 base size
  tW : Apart F64Inv.T 128 (W 536 m) (stack + 560)
  tS : Apart F64Inv.T 128 (gOf m) 96
  box : Dlog.boxOf m.dmem (gOf m) ≠ 0 → BoxL m.dmem (gOf m) (W 536 m) (Dlog.boxOf m.dmem (gOf m))
  cell : cD m < 2 ^ 28 → CellL m

/-- What the steps outside `log_below` change: the window below the return address, the result, the registry, bytes
that were not data memory. -/
def Y (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (W 536 m) (stack + 536) q ∨ InRange (outOf m) 16 q ∨ InRange base size q ∨ d.get? q = none

/-- `log_below`'s call `d` and its return `d'`: RDI the `GPow`, RSI the cell's word, RDX `MAX_CELLS`, RSP the frame's
base; memory the entry's outside the window below the return address; its contract. -/
structure Call (m d d' : MachineData) : Prop where
  rdi : reg d .rdi = gOf m
  rsi : reg d .rsi = loD m
  rdx : reg d .rdx = BitVec.ofNat 64 (2 ^ 28)
  rsp : rspOf d = R 112 m
  so : SameOutside m.dmem d.dmem (InRange (W 536 m) (stack + 536))
  kp : Kept m.dmem d.dmem
  pre : LogBelow.Pre d
  post : LogBelow.Post d d'

/-- After `log_below` (`d` its call, `d'` its return), the memory `e`: for `Some(k)`, `Ok(k)` (the tag 0, `k` at 4),
only the result's first 8 bytes changed; for `None`, `Err` and a box holding `Fault::NotAGPower` (tag 3), changes in
`Y` only. -/
def Fin (m d d' : MachineData) (e : DataMem) : Prop :=
  (∀ K, LogBelow.resM d = some K → wordN e (outOf m) 4 = 0 ∧
    wordN e (outOf m + BitVec.ofNat 64 4) 4 = BitVec.ofNat 64 K ∧ SameOutside d'.dmem e (InRange (outOf m) 8)) ∧
  (LogBelow.resM d = none → wordN e (outOf m) 4 = 1 ∧ BoxD d'.dmem e (word e (outOf m + BitVec.ofNat 64 8)) 3 ∧
    SameOutside d'.dmem e (Y m d'.dmem) ∧ Kept d'.dmem e ∧ ∀ q, (d'.dmem.get? q).isSome → live e q = live d'.dmem q)

/-- The postcondition: past `MAX_CELLS` `Err` and a box holding `Fault::OutOfMemory` (tag 6); a cell outside `K` `Err`
and `Fault::NotInK` (tag 2); on these paths changes in `Y` only. Else `log_below`'s call and `Fin`. The callee-saved
registers and DF kept (`log_below` may free the `GPow`'s blocks). -/
def Post (m m' : MachineData) : Prop :=
  (2 ^ 28 ≤ cD m → wordN m'.dmem (outOf m) 4 = 1 ∧ BoxD m.dmem m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8)) 6) ∧
  (cD m < 2 ^ 28 → hiD m ≠ 0 → wordN m'.dmem (outOf m) 4 = 1 ∧
    BoxD m.dmem m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8)) 2) ∧
  (¬(cD m < 2 ^ 28 ∧ hiD m = 0) → SameOutside m.dmem m'.dmem (Y m m.dmem) ∧ Kept m.dmem m'.dmem ∧
    ∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q) ∧
  (cD m < 2 ^ 28 → hiD m = 0 → ∃ d d' : MachineData, Call m d d' ∧ Fin m d d' m'.dmem) ∧
  (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ m'.df = m.df

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

/-! ## Geometry -/

/-- The frame and the window as numbers. -/
theorem geo {m : MachineData} (sp : stack + 536 ≤ (rspOf m).toNat) (w : NoWrap (W 536 m) (stack + 560)) :
    (R 112 m).toNat = (rspOf m).toNat - 112 ∧ (W 536 m).toNat = (rspOf m).toNat - (stack + 536) ∧
      (rspOf m).toNat + 24 ≤ 2 ^ 64 := by
  have hW : (W 536 m).toNat = (rspOf m).toNat - (stack + 536) := toNat_below sp
  refine ⟨toNat_below (by omega), hW, ?_⟩
  unfold NoWrap at w
  omega

section
variable [XHostV]

theorem frame_ok {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o n : Nat} (h : o + n ≤ 136)
    (ho : o < 136) : Mapped d (R 112 m + BitVec.ofNat 64 o) n ∧ NoWrap (R 112 m + BitVec.ofNat 64 o) n := by
  obtain ⟨hR, hW, ht⟩ := geo hpre.sp hpre.wNw
  have e : (R 112 m + BitVec.ofNat 64 o).toNat = (R 112 m).toNat + o := toNat_add_ofNat _ _ (by rw [hR]; omega)
  refine part_ok hpre.wMap hpre.wNw hk ?_ ?_
  · rw [e, hR, hW]; omega
  · rw [e, hR, hW]; omega

/-- A part of the frame apart from a range apart from the window. -/
theorem frame_apart {m : MachineData} (hpre : Pre m) {a : BitVec 64} {k : Nat}
    (hA : Apart (W 536 m) (stack + 560) a k) {o n : Nat} (h : o + n ≤ 136) (ho : o < 136) :
    Apart (R 112 m + BitVec.ofNat 64 o) n a k := by
  obtain ⟨hR, hW, ht⟩ := geo hpre.sp hpre.wNw
  have e : (R 112 m + BitVec.ofNat 64 o).toNat = (R 112 m).toNat + o := toNat_add_ofNat _ _ (by rw [hR]; omega)
  refine (ExecDlogAt.apart_in hA.symm (b' := R 112 m + BitVec.ofNat 64 o) (k' := n) ?_ ?_).symm
  · rw [e, hR, hW]; omega
  · rw [e, hR, hW]; omega

omit [XHostV] [AllocModel] in
theorem inWin_aux {B V q : BitVec 64} {r s o n : Nat} (hB : B.toNat = r - 112) (hV : V.toNat = r - (s + 536))
    (sp : s + 536 ≤ r) (top : r + 24 ≤ 2 ^ 64) (h : o + n ≤ 112) (hq : InRange (B + BitVec.ofNat 64 o) n q) :
    InRange V (s + 536) q := by
  have e : (B + BitVec.ofNat 64 o).toNat = r - 112 + o := by rw [toNat_add_ofNat _ _ (by omega), hB]
  have a1 : (B + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64 := by rw [e]; omega
  have a2 : V.toNat + (s + 536) ≤ 2 ^ 64 := by rw [hV, Nat.sub_add_cancel sp]; clear hq; omega
  rw [inRange_iff (x := B + BitVec.ofNat 64 o) (n := n) a1, e] at hq
  rw [inRange_iff (x := V) (n := s + 536) a2, hV]
  omega

/-- A byte of the frame below the return address is a byte of the window below it. -/
theorem inWin' {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 112) {q : BitVec 64}
    (hq : InRange (R 112 m + BitVec.ofNat 64 o) n q) : InRange (W 536 m) (stack + 536) q :=
  have e := geo hpre.sp hpre.wNw
  inWin_aux e.1 e.2.1 hpre.sp e.2.2 h hq

end

omit [AllocModel] in
/-- The exit's callee-saved registers: five popped from the caller's words, RBP kept. -/
theorem exit_regs {m d : MachineData} {B : BitVec 64} (hw : WordsAt d.dmem B (ws m)) (hbp : reg d .rbp = reg m .rbp) :
    (∀ p ∈ pushes, p.2 + 8 ≤ 136 ∧ word d.dmem (B + BitVec.ofNat 64 p.2) = reg m p.1) ∧
      ∀ q, calleeSaved q = true → q ∉ pushes.map Prod.fst → reg d q = reg m q := by
  refine ⟨fun p hp => ?_, fun q hq hn => ?_⟩
  · simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hw (72, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hw (80, reg m .r12) (by simp [ws])⟩
    · exact ⟨by decide, hw (88, reg m .r13) (by simp [ws])⟩
    · exact ⟨by decide, hw (96, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hw (104, reg m .r15) (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp [pushes]) hn
    · exact hbp
    all_goals exact absurd (by simp [pushes]) hn

omit [AllocModel] in
/-- A caller's word, its offset. -/
theorem ws_off {m : MachineData} {p : Nat × BitVec 64} (hp : p ∈ ws m) : 72 ≤ p.1 ∧ p.1 ≤ 112 := by
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end

end

end X86.Pilot.ExecLogAt
