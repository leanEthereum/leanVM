module

public import X86.Pilot.ExecDlogAtWalks
public import X86.Pilot.KWordAt
public import X86.Pilot.DlogAt

/-!
# `cpu::execute::dlog_at`: the contract

`dlog_at(m, g, fp, offset, nbits, what) -> Res<u128>`: `k_word_at(m, fp, offset, what)?`, then `g.dlog(x, nbits)`,
`None` giving `Err(fault(Fault::NotAGPower { what, value: x }))`. RDI the result's slot (`sret`, 32 bytes: the tag
word, then the box or a zero word and the value's halves), the memory split in RSI and RDX, the `GPow` in RCX, `fp`
and `offset` in R8D and R9D, `nbits` and `what` on the stack. The window `W 400` holds the callees' stacks, the frame
(`R 112`, region 0 of the walks) and the stack arguments.
-/

namespace X86.Pilot.ExecDlogAt

open X86.Sym X86.Code.F.Execute_dlog_at_8e8a41e6 X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

/-- The result's slot. -/
def outOf (m : MachineData) : BitVec 64 := reg m .rdi
/-- The `GPow`. -/
def gOf (m : MachineData) : BitVec 64 := reg m .rcx
/-- `fp + offset` as `u64`. -/
def cD (m : MachineData) : Nat := (reg m .r8).toNat % 2 ^ 32 + (reg m .r9).toNat % 2 ^ 32
def segD (m : MachineData) : Nat := cD m % 2 ^ 32 / 2 ^ 16
def offD (m : MachineData) : Nat := cD m % 2 ^ 16
def pageD (m : MachineData) : BitVec 64 := reg m .rsi + BitVec.ofNat 64 (24 * segD m)
/-- `nbits`, the `u32` stack argument. -/
def nbD (m : MachineData) : Nat := (wordN m.dmem (rspOf m + BitVec.ofNat 64 8) 4).toNat

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(64, reg m .rbx), (72, reg m .r12), (80, reg m .r13), (88, reg m .r14), (96, reg m .r15), (104, reg m .rbp),
    (112, word m.dmem (rspOf m))]

/-- A fault box at `b` with tag `t`: a fresh 16-byte aligned block of 56 bytes in the registry. -/
def BoxD [AllocModel] (d0 d : DataMem) (b : BitVec 64) (t : Nat) : Prop :=
  b ≠ 0 ∧ b.toNat % 16 = 0 ∧ Fresh d0 d b 56 ∧ live d b = some 56 ∧ wordN d b 4 = BitVec.ofNat 64 t

section
variable [XHostV]

/-- Cell `c`'s address: in its page, or the unwritten cell. -/
def srcD (m : MachineData) : BitVec 64 :=
  if segD m < (reg m .rdx).toNat then word m.dmem (pageD m + BitVec.ofNat 64 8) + BitVec.ofNat 64 (24 * offD m)
  else MemCell.lab

/-- The cell's word, `lo + hi y`. -/
def loD (m : MachineData) : BitVec 64 := word m.dmem (srcD m)
def hiD (m : MachineData) : BitVec 64 := word m.dmem (srcD m + BitVec.ofNat 64 8)

variable [AllocModel]

/-- What `Mem::cell` needs of cell `c`, its page and the cell apart from the window. -/
structure CellD (m : MachineData) : Prop where
  lab32 : MemCell.lab.toNat + 24 ≤ 2 ^ 32
  page : segD m < (reg m .rdx).toNat → Mapped m.dmem (pageD m) 24 ∧ NoWrap (pageD m) 24 ∧
    Apart (pageD m) 24 (W 400 m) (stack + 432) ∧ offD m < (word m.dmem (pageD m + BitVec.ofNat 64 16)).toNat
  sMap : Mapped m.dmem (srcD m) 24
  sNw : NoWrap (srcD m) 24
  sW : Apart (srcD m) 24 (W 400 m) (stack + 432)

/-- The precondition: the window (the callees' stacks, the frame, the return address, the stack arguments) data
memory, not wrapping, apart from the registry, RSP `8 mod 16`, DF clear; the result, the `GPow` and `inv`'s table
data memory, not wrapping, apart from the registry, the window and each other; a box, if any, `Dlog.BabyOk`, it and its
table apart from the window, the result and the `GPow`; for a cell in range, what `Mem::cell` needs. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 400 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W 400 m) (stack + 432)
  wNw : NoWrap (W 400 m) (stack + 432)
  wG : Apart (W 400 m) (stack + 432) base size
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 32
  oNw : NoWrap (outOf m) 32
  oG : Apart (outOf m) 32 base size
  oW : Apart (outOf m) 32 (W 400 m) (stack + 432)
  gMap : Mapped m.dmem (gOf m) 96
  gNw : NoWrap (gOf m) 96
  gG : Apart (gOf m) 96 base size
  gW : Apart (gOf m) 96 (W 400 m) (stack + 432)
  gO : Apart (gOf m) 96 (outOf m) 32
  tAt : BytesAt m.dmem F64Inv.T F64Inv.stepBytes
  tNw : NoWrap F64Inv.T 128
  tG : Apart F64Inv.T 128 base size
  tW : Apart F64Inv.T 128 (W 400 m) (stack + 432)
  tO : Apart F64Inv.T 128 (outOf m) 32
  tS : Apart F64Inv.T 128 (gOf m) 96
  box : Dlog.boxOf m.dmem (gOf m) ≠ 0 → Dlog.BabyOk m.dmem (Dlog.boxOf m.dmem (gOf m)) ∧
    Dlog.Away m.dmem (Dlog.boxOf m.dmem (gOf m)) (W 400 m) (stack + 432) ∧
    Dlog.Away m.dmem (Dlog.boxOf m.dmem (gOf m)) (outOf m) 32 ∧
    Dlog.Away m.dmem (Dlog.boxOf m.dmem (gOf m)) (gOf m) 96
  cell : cD m < 2 ^ 28 → CellD m

/-- What the steps outside `dlog` change: the window below the return address, the result, the registry, bytes that
were not data memory. -/
def Y (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (W 400 m) (stack + 400) q ∨ InRange (outOf m) 32 q ∨ InRange base size q ∨ d.get? q = none

/-- What `dlog_at` changes: `Y` and the `GPow`'s box word. -/
def Chg (m : MachineData) (q : BitVec 64) : Prop := Y m m.dmem q ∨ InRange (gOf m + BitVec.ofNat 64 88) 8 q

/-- The result: past `MAX_CELLS` `Err` and a box holding `Fault::OutOfMemory` (tag 6); a cell outside `K` `Err` and
`Fault::NotInK` (tag 2); then the model's discrete log (`Dlog.dlogM`), `Ok(a << 17 | j)` or `Err` and
`Fault::NotAGPower` (tag 3). -/
def ResD (m : MachineData) (d : DataMem) : Prop :=
  (2 ^ 28 ≤ cD m → word d (outOf m) = 1 ∧ BoxD m.dmem d (word d (outOf m + BitVec.ofNat 64 8)) 6) ∧
  (cD m < 2 ^ 28 → hiD m ≠ 0 → word d (outOf m) = 1 ∧
    BoxD m.dmem d (word d (outOf m + BitVec.ofNat 64 8)) 2) ∧
  (cD m < 2 ^ 28 → hiD m = 0 → ∀ a j, Dlog.dlogM (loD m) (nbD m) = some (a, j) →
    word d (outOf m) = 0 ∧
    word d (outOf m + BitVec.ofNat 64 16) = (BitVec.ofNat 64 a <<< 17) ||| j ∧
    word d (outOf m + BitVec.ofNat 64 24) = BitVec.ofNat 64 a >>> 47) ∧
  (cD m < 2 ^ 28 → hiD m = 0 → Dlog.dlogM (loD m) (nbD m) = none → word d (outOf m) = 1 ∧
    BoxD m.dmem d (word d (outOf m + BitVec.ofNat 64 8)) 3)

/-- The `GPow`'s box afterwards: `Dlog.BabyOk` if any, the old one if any, else new bytes. -/
def GPost (m : MachineData) (d : DataMem) : Prop :=
  (Dlog.boxOf d (gOf m) ≠ 0 → Dlog.BabyOk d (Dlog.boxOf d (gOf m))) ∧
  (Dlog.boxOf m.dmem (gOf m) ≠ 0 → Dlog.boxOf d (gOf m) = Dlog.boxOf m.dmem (gOf m)) ∧
  (Dlog.boxOf m.dmem (gOf m) = 0 → Dlog.boxOf d (gOf m) ≠ 0 → Dlog.NewIn m.dmem (Dlog.boxOf d (gOf m)) 40 ∧
    Dlog.NewIn m.dmem (GPowX.mP d (Dlog.boxOf d (gOf m))) (24 * GPowX.mN d (Dlog.boxOf d (gOf m))))

/-- The postcondition: `ResD`, `GPost`, memory outside `Chg` kept, the registry's old entries kept, `Saved`. -/
def Post (m m' : MachineData) : Prop :=
  ResD m m'.dmem ∧ GPost m m'.dmem ∧ SameOutside m.dmem m'.dmem (Chg m) ∧
    (∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

/-! ## Geometry -/

section
variable [AllocModel]

theorem nats {m : MachineData} (sp : stack + 400 ≤ (rspOf m).toNat) (w : NoWrap (W 400 m) (stack + 432)) :
    (R 112 m).toNat = (rspOf m).toNat - 112 ∧ (W 400 m).toNat = (rspOf m).toNat - (stack + 400) ∧
      (W 400 m).toNat + (stack + 432) ≤ 2 ^ 64 :=
  ⟨toNat_below (Nat.le_trans (Nat.le_add_left _ _) sp), toNat_below sp, w⟩

omit [AllocModel] in
theorem inWin_aux {B V q : BitVec 64} {r s o n k : Nat} (hB : B.toNat = r - 112) (hV : V.toNat = r - (s + 400))
    (sp : s + 400 ≤ r) (w : V.toNat + (s + 432) ≤ 2 ^ 64) (hk : k ≤ 432) (h : o + n ≤ k - 288) (ho : o < 144)
    (hq : InRange (B + BitVec.ofNat 64 o) n q) : InRange V (s + k) q := by
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq
  rw [inRange_iff (by omega)]
  omega

/-- A byte of the frame is a byte of the window. -/
theorem inWin {m : MachineData} (sp : stack + 400 ≤ (rspOf m).toNat) (w : NoWrap (W 400 m) (stack + 432)) {o n : Nat}
    (h : o + n ≤ 144) (ho : o < 144) {q : BitVec 64} (hq : InRange (R 112 m + BitVec.ofNat 64 o) n q) :
    InRange (W 400 m) (stack + 432) q :=
  have e := nats sp w
  inWin_aux e.1 e.2.1 sp e.2.2 (k := 432) (Nat.le_refl _) h ho hq

/-- A byte of the frame below the return address is a byte of the window below it. -/
theorem inWin' {m : MachineData} (sp : stack + 400 ≤ (rspOf m).toNat) (w : NoWrap (W 400 m) (stack + 432)) {o n : Nat}
    (h : o + n ≤ 112) (ho : o < 112) {q : BitVec 64} (hq : InRange (R 112 m + BitVec.ofNat 64 o) n q) :
    InRange (W 400 m) (stack + 400) q :=
  have e := nats sp w
  inWin_aux e.1 e.2.1 sp e.2.2 (k := 400) (by decide) h (by omega) hq

omit [AllocModel] in
/-- A byte of a range is outside a range apart from it. -/
theorem notIn_of {a b q : BitVec 64} {n n' : Nat} (h : Apart a n b n') (ha : NoWrap a n) (hb : NoWrap b n')
    (hq : InRange b n' q) : ¬InRange a n q := by
  unfold Apart NoWrap at *
  rw [inRange_iff hb] at hq
  rw [inRange_iff ha]
  omega

omit [AllocModel] in
/-- The exit's callee-saved registers: all six popped from the caller's words. -/
theorem exit_regs {m d : MachineData} {B : BitVec 64} (hcf : CallFrame m B (ws m) d) :
    (∀ p ∈ pushes, p.2 + 8 ≤ 144 ∧ word d.dmem (B + BitVec.ofNat 64 p.2) = reg m p.1) ∧
      ∀ q, calleeSaved q = true → q ∉ pushes.map Prod.fst → reg d q = reg m q := by
  refine ⟨fun p hp => ?_, fun q hq hn => ?_⟩
  · simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hcf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pushes]) hn

/-! ## What the steps keep -/

/-- What every point keeps of the entry, outside `X`. -/
structure G (m : MachineData) (X : BitVec 64 → Prop) (d : DataMem) : Prop where
  so : SameOutside m.dmem d X
  kp : Kept m.dmem d
  lv : ∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q

omit [AllocModel] in
theorem none_of_kept {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  rcases hq : d.get? q with _ | x
  · rfl
  · have := hk q (by rw [hq]; rfl)
    rw [h] at this
    exact absurd this (by decide)

theorem G.step {m : MachineData} {X : BitVec 64 → Prop} {d d' : DataMem} (hg : G m X d) {Z : BitVec 64 → Prop}
    (hf : SameOutside d d' Z) (hZ : ∀ q, Z q → X q ∨ d.get? q = none) (hX : ∀ q, m.dmem.get? q = none → X q)
    (hk : Kept d d') (hl : ∀ q, (d.get? q).isSome → live d' q = live d q) : G m X d' := by
  refine ⟨(hg.so.trans hf).mono fun q h => h.elim id fun hz => (hZ q hz).elim id fun hn =>
    hX q (none_of_kept hg.kp hn), hg.kp.trans hk, fun q hq => (hl q (hg.kp q hq)).trans (hg.lv q hq)⟩

/-- A box and its table kept by a change in the window, the result, the `GPow`'s box word, the registry and new
bytes. -/
theorem babyKeep {m : MachineData} (w : NoWrap (W 400 m) (stack + 432)) (onw : NoWrap (outOf m) 32)
    (gnw : NoWrap (gOf m) 96) {d d' : DataMem} {B : BitVec 64} (hb : Dlog.BabyOk d B)
    (hA : Dlog.Away d B (W 400 m) (stack + 432)) (hO : Dlog.Away d B (outOf m) 32) (hG : Dlog.Away d B (gOf m) 96)
    (hf : SameOutside d d' (fun q => Y m d q ∨ InRange (gOf m + BitVec.ofNat 64 88) 8 q))
    (hl : ∀ q, (d.get? q).isSome → live d' q = live d q) :
    Dlog.BabyOk d' B ∧ Dlog.Away d' B (W 400 m) (stack + 432) ∧ Dlog.Away d' B (outOf m) 32 ∧
      Dlog.Away d' B (gOf m) 96 ∧ GPowX.mP d' B = GPowX.mP d B ∧ GPowX.mN d' B = GPowX.mN d B := by
  have w' : NoWrap (W 400 m) (stack + 400) := w.mono (by omega)
  have g8 : NoWrap (gOf m + BitVec.ofNat 64 88) 8 := gnw.shift (by omega) (by omega)
  have hT := hb.ok.tbl hb.nz
  have hX : ∀ i < 40, ¬(Y m d (B + BitVec.ofNat 64 i) ∨ InRange (gOf m + BitVec.ofNat 64 88) 8
      (B + BitVec.ofNat 64 i)) := fun i hi h => by
    rcases h with (h | h | h | h) | h
    · exact not_inRange_of_apart (hA.b.mono (Nat.le_refl _) (by omega)) hb.nw w' hi h
    · exact not_inRange_of_apart hO.b hb.nw onw hi h
    · exact not_inRange_of_apart hb.bG hb.nw base_nw hi h
    · exact absurd (hb.map i hi) (by rw [h]; decide)
    · exact not_inRange_of_apart (hG.b.part hb.nw gnw (o := 88) (m := 8) (by omega) (by omega) (by omega)) hb.nw g8
        hi h
  have hXT : ∀ i < 24 * GPowX.mN d B, ¬(Y m d (GPowX.mP d B + BitVec.ofNat 64 i) ∨
      InRange (gOf m + BitVec.ofNat 64 88) 8 (GPowX.mP d B + BitVec.ofNat 64 i)) := fun i hi h => by
    have hpos : 0 < 24 * GPowX.mN d B := by have := hb.nz; omega
    rcases h with (h | h | h | h) | h
    · exact not_inRange_of_apart (hA.t.mono (Nat.le_refl _) (by omega)) hT.2.1 w' hi h
    · exact not_inRange_of_apart hO.t hT.2.1 onw hi h
    · exact not_inRange_of_apart hT.2.2.1 hT.2.1 base_nw hi h
    · exact absurd (hT.1 i hi) (by rw [h]; decide)
    · exact not_inRange_of_apart (hG.t.part hT.2.1 gnw (o := 88) (m := 8) (by omega) hpos (by omega)) hT.2.1 g8
        hi h
  obtain ⟨hb', hP, hN⟩ := hb.keep hf hX hXT fun hn => hl _ (by
    have := hT.1 0 (by have := hb.nz; omega)
    rwa [BitVec.add_zero] at this)
  exact ⟨hb', ⟨hA.b, by rw [hP, hN]; exact hA.t⟩, ⟨hO.b, by rw [hP, hN]; exact hO.t⟩,
    ⟨hG.b, by rw [hP, hN]; exact hG.t⟩, hP, hN⟩

end

end

end X86.Pilot.ExecDlogAt
