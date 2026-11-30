module

public import X86.Pilot.ExecAt
public import X86.Pilot.ExecFault
public import X86.Pilot.StoreWalks
public import X86.Cfg.Tac2Kit
import all Kraken.Mem

/-!
# `cpu::execute::Mem::store`: the contract

`store(&mut self, cell: u32, v: F128) -> Res<bool>` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`): the
result through RDI, the memory at RSI, the cell in EDX, `v` in RCX and R8. `at(cell)` grows the pages (`d`, the
memory `at` leaves); a cell already written with another word gives `Err(fault(Conflict { cell, had, new: v, hint:
None }))` and keeps the cell, else the cell takes `v`, its state `Written` (2), and the result is `Ok(state ==
Linked)`.
-/

namespace X86.Pilot.Store

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages

@[expose] public section

def atL : Label := "_RNvMs6_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7executeNtB5_3Mem2at"
def faultL : Label := "_RNvNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7execute5fault"

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def MOf (m : MachineData) : BitVec 64 := reg m .rsi
def cOf (m : MachineData) : Nat := (reg m .rdx).toNat % 2 ^ 32
def vlo (m : MachineData) : BitVec 64 := reg m .rcx
def vhi (m : MachineData) : BitVec 64 := reg m .r8

/-- The frame: 96 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := R 96 m
/-- The pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(64, reg m .rbx), (72, reg m .r14), (80, reg m .r15), (88, reg m .rbp), (96, word m.dmem (rspOf m))]

/-- Cell `c`'s address in `d`, its state byte. -/
def cA (m : MachineData) (d : DataMem) : BitVec 64 := cellAddr d (MOf m) (cOf m)
def stOf (m : MachineData) (d : DataMem) : BitVec 64 := wordN d (cA m d + BitVec.ofNat 64 20) 1

/-- The cell written with another word. -/
def Conflict (m : MachineData) (d : DataMem) : Prop :=
  stOf m d = BitVec.ofNat 64 2 ∧ ¬(word d (cA m d) = vlo m ∧ word d (cA m d + BitVec.ofNat 64 8) = vhi m)

section
variable [AllocModel]

/-- The precondition: `at`'s (`ExecAt.Pre`) with the stack this frame adds (`Stk 424`), and the result's 16 bytes
data memory, not wrapping, apart from the stack, the registry, the array and the pages. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 424 m
  al : (rspOf m).toNat % 16 = 8
  mM : Mapped m.dmem (MOf m) 144
  mN : NoWrap (MOf m) 144
  mG : Apart (MOf m) 144 base size
  mW : Apart (MOf m) 144 (W 424 m) (stack + 432)
  pg : PagesAt m.dmem (MOf m)
  used : UsedOk m.dmem (MOf m)
  aW : capAt m.dmem (MOf m) ≠ 0 → Apart (ptrAt m.dmem (MOf m)) (capAt m.dmem (MOf m) * 24) (W 424 m) (stack + 432)
  pW : ∀ j < lenAt m.dmem (MOf m), Apart (pptr m.dmem (MOf m) j) 1572864 (W 424 m) (stack + 432)
  oM : Mapped m.dmem (outOf m) 16
  oN : NoWrap (outOf m) 16
  oG : Apart (outOf m) 16 base size
  oW : Apart (outOf m) 16 (W 424 m) (stack + 432)
  oA : capAt m.dmem (MOf m) ≠ 0 → Apart (ptrAt m.dmem (MOf m)) (capAt m.dmem (MOf m) * 24) (outOf m) 16
  oP : ∀ j < lenAt m.dmem (MOf m), Apart (pptr m.dmem (MOf m) j) 1572864 (outOf m) 16

/-- The bytes `at` may change. -/
def Fr (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (MOf m) 24 q ∨ InRange (MOf m + BitVec.ofNat 64 128) 8 q ∨ InArr m.dmem (MOf m) q ∨ InRange base size q ∨
    InRange (W 424 m) (stack + 424) q

/-- `Ok(state == Linked)`: the cell's word `v`, its state 2; every other byte of `d` but the stack kept. -/
def Okd (m : MachineData) (d : DataMem) (m' : MachineData) : Prop :=
  wordN m'.dmem (outOf m) 1 = 0 ∧
    wordN m'.dmem (outOf m + BitVec.ofNat 64 1) 1 = (if stOf m d = 1#64 then 1#64 else 0#64) ∧
    word m'.dmem (cA m d) = vlo m ∧ word m'.dmem (cA m d + BitVec.ofNat 64 8) = vhi m ∧
    wordN m'.dmem (cA m d + BitVec.ofNat 64 20) 1 = BitVec.ofNat 64 2 ∧
    SameOutside d m'.dmem (fun q => InRange (cA m d) 21 q ∨ InRange (outOf m) 2 q ∨
      InRange (W 424 m) (stack + 424) q)

/-- `Err(Box<Fault::Conflict { cell, had, new: v, hint: None }>)`: a fresh 56-byte block, its first 48 bytes the
fault; every other byte of `d` but the result, the registry and the stack kept. -/
def Errd (m : MachineData) (d : DataMem) (m' : MachineData) : Prop :=
  wordN m'.dmem (outOf m) 1 = 1#64 ∧ word m'.dmem (outOf m + BitVec.ofNat 64 8) ≠ 0 ∧
    (word m'.dmem (outOf m + BitVec.ofNat 64 8)).toNat % 16 = 0 ∧
    Fresh d m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8)) 56 ∧
    Adds d m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8)) 56 ∧
    wordN m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8)) 4 = 0 ∧
    wordN m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8) + BitVec.ofNat 64 4) 4 = BitVec.ofNat 64 (cOf m) ∧
    word m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8) + BitVec.ofNat 64 8) = word d (cA m d) ∧
    word m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8) + BitVec.ofNat 64 16) =
      word d (cA m d + BitVec.ofNat 64 8) ∧
    word m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8) + BitVec.ofNat 64 24) = vlo m ∧
    word m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8) + BitVec.ofNat 64 32) = vhi m ∧
    word m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8) + BitVec.ofNat 64 40) = 0 ∧
    SameOutside d m'.dmem (fun q => InRange (outOf m) 16 q ∨
      InRange (word m'.dmem (outOf m + BitVec.ofNat 64 8)) 56 q ∨ InRange base size q ∨
      InRange (W 424 m) (stack + 424) q)

/-- The postcondition: some `d`, the pages grown as `at` leaves them (`used` at least `cell + 1`, data memory outside
`Fr` kept), then `Errd` on a conflict, else `Okd`; the callee-saved registers kept, data memory outside the old
array still data memory. -/
def Post (m m' : MachineData) : Prop :=
  ∃ d : DataMem, Grown m.dmem d (MOf m) ∧ usedAt d (MOf m) = max (usedAt m.dmem (MOf m)) (cOf m + 1) ∧
    UsedOk d (MOf m) ∧ cOf m / 65536 < lenAt d (MOf m) ∧ Ext m.dmem d (Fr m) ∧
    (Conflict m d → Errd m d m') ∧ (¬Conflict m d → Okd m d m') ∧ SavedOut m m' (InArr m.dmem (MOf m))

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-! ## Numbers -/

/-- The stack as numbers. -/
theorem geo {m : MachineData} (hpre : Pre m) :
    (W 424 m).toNat = (rspOf m).toNat - (stack + 424) ∧ (F m).toNat = (rspOf m).toNat - 96 ∧
      stack + 424 ≤ (rspOf m).toNat ∧ (W 424 m).toNat + (stack + 432) ≤ 2 ^ 64 := by
  have h := hpre.stk.sp
  have w := hpre.stk.wNw
  unfold NoWrap at w
  obtain ⟨h1, -⟩ := hpre.stk.nat
  exact ⟨h1, (toNat_below (x := rspOf m) (c := 96) (by omega) : (R 96 m).toNat = _), h, by omega⟩

omit [AllocModel] in
theorem f96 (m : MachineData) : F m + BitVec.ofNat 64 96 = rspOf m := below_add _ _

/-- A range apart from the old pages and array, data memory before, is apart from every page after `Grown`. -/
theorem page_apart {d0 d : DataMem} {M : BitVec 64} (h0 : PagesAt d0 M) (hg : Grown d0 d M) {j : Nat}
    (hj : j < lenAt d M)
    {b : BitVec 64} {n : Nat} (hn : 0 < n) (hb : Mapped d0 b n) (hbn : NoWrap b n)
    (hA : capAt d0 M ≠ 0 → Apart (ptrAt d0 M) (capAt d0 M * 24) b n)
    (hP : ∀ i < lenAt d0 M, Apart (pptr d0 M i) 1572864 b n) : Apart (pptr d M j) 1572864 b n := by
  rcases Nat.lt_or_ge j (lenAt d0 M) with h | h
  · rw [hg.ptr j h]; exact hP j h
  obtain ⟨-, -, -, hnw, -⟩ := hg.pages.own j hj
  refine apart_of_out hnw (by decide) hn fun i hi hin => ?_
  obtain ⟨ht, hq⟩ := inRange_eq hin
  have hnA : ¬InArr d0 M (pptr d M j + BitVec.ofNat 64 (b + BitVec.ofNat 64 i - pptr d M j).toNat) := by
    rw [hq]
    intro ha
    unfold InArr blkAt at ha
    by_cases hc : capAt d0 M = 0
    · simp only [hc, ↓reduceIte] at ha; unfold InRange at ha; omega
    · simp only [hc, ↓reduceIte] at ha
      exact not_inRange_of_apart (hA hc).symm hbn (h0.vec.own hc).2.2.2.1 hi ha
  have e := hg.fresh j h hj _ ht hnA
  rw [hq] at e
  have := hb i hi
  rw [e] at this
  exact absurd this (by decide)

end

/-! ## Values -/

theorem trunc32 (x : BitVec 64) : UnOp.apply .trunc .W32 x = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]

theorem merge_low (x y : BitVec 64) : low .W8 (BinOp.apply .merge .W8 x y) = low .W8 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj' : j < 8 := hj
  have h1 := replaceLow_bit x y .W8 (j := j) (by omega)
  show ((x.replaceLow (low .W8 y)).setWidth 8).getLsbD j = (y.setWidth 8).getLsbD j
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, h1]
  simp only [show j < Width.W8.bits from hj', ↓reduceIte]

theorem cmp8 (x y : BitVec 64) (hy : y.toNat < 256) (n : Nat) (hn : n < 256) :
    CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 y)) (BitVec.ofNat 64 n) =
      decide (y = BitVec.ofNat 64 n) := by
  have e : low .W8 (BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 y)) = low .W8 y := by
    rw [merge_low]
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
    omega
  simp only [CmpOp.apply, e]
  by_cases h : y = BitVec.ofNat 64 n
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro h2
    apply h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h2
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
    omega

theorem orxor (a b c d : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (BinOp.apply .xor .W64 a b) (BinOp.apply .xor .W64 c d))
      (BitVec.ofNat 64 0) = decide (a = b ∧ c = d) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  by_cases h : a = b ∧ c = d
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro h2
    apply h
    have h3 := BitVec.or_eq_zero_iff.mp h2
    exact ⟨BitVec.xor_eq_zero_iff.mp h3.1, BitVec.xor_eq_zero_iff.mp h3.2⟩

/-- The `Err` tag: the low byte of `movb $1, %al`. -/
theorem tag1 (x : BitVec 64) :
    UnOp.apply (.bytes 0 1) .W64 (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1))) = 1#64 := by
  simp only [UnOp.apply]
  rw [merge_low]; rfl

theorem loadInt_move {d d' : DataMem} {p p' : BitVec 64} {N : Nat}
    (hb : ∀ i < N, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) {o n : Nat} (ho : o + n ≤ N) :
    Mem.loadInt d' (p' + BitVec.ofNat 64 o) n = Mem.loadInt d (p + BitVec.ofNat 64 o) n := by
  unfold Mem.loadInt Mem.loadBytes
  rw [List.map_congr_left fun i hi => (show d'.get? (p' + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
    d.get? (p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) by
      rw [← add_ofNat_add, ← add_ofNat_add]; exact hb _ (by have := List.mem_range.mp hi; omega))]

theorem word_move {d d' : DataMem} {p p' : BitVec 64} {N : Nat}
    (hb : ∀ i < N, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) {o : Nat} (ho : o + 8 ≤ N) :
    word d' (p' + BitVec.ofNat 64 o) = word d (p + BitVec.ofNat 64 o) := by
  unfold word; rw [loadInt_move hb ho]

theorem wordN_move {d d' : DataMem} {p p' : BitVec 64} {N : Nat}
    (hb : ∀ i < N, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) {o n : Nat} (ho : o + n ≤ N) :
    wordN d' (p' + BitVec.ofNat 64 o) n = wordN d (p + BitVec.ofNat 64 o) n := by
  unfold wordN; rw [loadInt_move hb ho]

theorem match_wordN [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WF)
    {r o w sz sz' : Nat} {b : BitVec 64} (hr : S.regions[r]? = some sz) (hb : env.regions[r]? = some (b, sz'))
    (hle : o + w ≤ sz) (hw : w ≤ 8) : wordN m.dmem (b + BitVec.ofNat 64 o) w = (loadSym S.mem r o w).eval env := by
  have h := hm.read hwf hr hle hw
  rw [Env.base_eq hb] at h
  unfold wordN
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [AllocModel]

/-- A range apart from the array lies outside it. -/
theorem notArr_of {d : DataMem} {M : BitVec 64} (hpg : PagesAt d M) {b : BitVec 64} {n : Nat} (hb : NoWrap b n)
    (hA : capAt d M ≠ 0 → Apart (ptrAt d M) (capAt d M * 24) b n) {i : Nat} (hi : i < n) :
    ¬InArr d M (b + BitVec.ofNat 64 i) := by
  intro ha
  unfold InArr blkAt at ha
  by_cases hc : capAt d M = 0
  · simp only [hc, ↓reduceIte] at ha; unfold InRange at ha; omega
  · simp only [hc, ↓reduceIte] at ha
    exact not_inRange_of_apart (hA hc).symm hb (hpg.vec.own hc).2.2.2.1 hi ha

end

end

end X86.Pilot.Store
