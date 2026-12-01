module

public import X86.Pilot.ExpandModel
public import X86.Spec.CallFrame

/-!
# The invariants of `constraints::expand`'s pool task (`New_call_23`)

One structure per point between walks: the item head (25), past the division (34), the `Lin` chosen (49), the term
head (66), the block loaded (94), back from `partial` (103), back from `mul_base_unreduced` (109), back from `reduce`
(208), the odd path's block (160) and back from its `partial` (170), the exit (224). Each carries `Base`: the saves and
the return address (`Fix`), the frame's constants (`Cst`), what is written so far (`Fr`, `Prog`). At the term head the
accumulators are the walk's environment variables, equal to the dot's prefix over the terms done (`accV`).
-/

namespace X86.Pilot.ExpandInv

open X86.Sym X86.Pilot.ExpandWalks X86.Pilot.ExpandModel
open X86.Pilot.ReduceMap (red64)

@[expose] public section

/-- The pushes (6 words) and the return address, below the entry RSP. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
/-- The frame region's base: 896 below the 32-aligned base under the pushes (RSP sits at offset 96). -/
def FB (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 896
/-- Frame word at offset `o`. -/
def fwd (m : MachineData) (d : DataMem) (o : Nat) : BitVec 64 := word d (FB m + BitVec.ofNat 64 o)

def bOf (m : MachineData) (v : Nat) : Nat := v / widthOf m
def cOf (m : MachineData) (v : Nat) : Nat := v % widthOf m

/-- An accumulator word `w < 32`'s value, coefficient and half (`MulBaseUnreduced.outWord`'s layout). -/
def wEl (w : Nat) : Nat := 2 * (w / 8) + w / 2 % 2
def wCf (w : Nat) : Nat := w / 4 % 2
def wHf (w : Nat) : Nat := w % 2

/-- Term `t`'s product word `w`: `mul_base_unreduced`'s output for the term. -/
def termOut (m : MachineData) (L : BitVec 64 × Nat) (b t w : Nat) : BitVec 64 :=
  (BitVec.clmul (termW m L t (wCf w)) (ld m (termCol m L t) b (wEl w))).extractLsb' (64 * wHf w) 64

/-- The accumulator word `w` after `t` terms. -/
def accW (m : MachineData) (L : BitVec 64 × Nat) (b t w : Nat) : BitVec 64 :=
  (List.range t).foldl (fun a t' => a ^^^ termOut m L b t' w) 0

/-- The walk's environment variables at the term head: variable `4 r + l` is accumulator `r`'s lane `l`, which the
spill keeps as word `4 (7 - r) + l`. -/
def accV (m : MachineData) (v t : Nat) (i : Nat) : BitVec 64 :=
  accW m (linOf m (cOf m v)) (bOf m v) t (4 * (7 - i / 4) + i % 4)

/-- Item `v`'s slot written so far, or the stack. -/
def Fr (m : MachineData) (v : Nat) (p : BitVec 64) : Prop :=
  InRange (outV m (sOf m)) (128 * (v - sOf m)) p ∨ InRange (T m) 976 p

/-- Items `s..v` stored. -/
def Prog (m : MachineData) (d : DataMem) (v : Nat) : Prop :=
  ∀ v', sOf m ≤ v' → v' < v → ∀ w < 16, word d (outV m v' + BitVec.ofNat 64 (8 * w)) = expandW m v' w

section
variable [XHostV]

/-- RBP, the saves, the return address, DF, the kept memory. -/
structure Fix (m : MachineData) (st : MachineState) : Prop where
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  sv : ∀ i < 6, word st.data.dmem (SA m + BitVec.ofNat 64 (8 * i)) =
    m.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax)
  ret : word st.data.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
  df : st.data.df = m.df
  kept : Kept m.dmem st.data.dmem

/-- The frame's constants (the prologue's copies). -/
structure Cst (m : MachineData) (st : MachineState) : Prop where
  c104 : fwd m st.data.dmem 104 = formP m
  c112 : fwd m st.data.dmem 112 = rowsP m
  c120 : fwd m st.data.dmem 120 = cw m 16
  c128 : fwd m st.data.dmem 128 = m.regs.get64 .rdx
  c136 : fwd m st.data.dmem 136 = outP m
  c144 : fwd m st.data.dmem 144 = widthP m

/-- What every point after the prologue keeps, items `s..v` stored. -/
structure Base (m : MachineData) (v : Nat) (st : MachineState) : Prop where
  rsp : rspOf st.data = FB m + BitVec.ofNat 64 96
  rbx : st.data.regs.get64 .rbx = colsP m
  fix : Fix m st
  cst : Cst m st
  frame : SameOutside m.dmem st.data.dmem (Fr m v)
  done : Prog m st.data.dmem v

/-- At item `v`'s head. -/
structure OH (k : Nat) (m : MachineData) (v : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 25)
  ge : sOf m ≤ v
  lt : v < eOf m
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 v
  r12 : st.data.regs.get64 .r12 = m.regs.get64 .rdx
  r15 : st.data.regs.get64 .r15 = outP m
  base : Base m v st

/-- Past the division: block and column. -/
structure AtD (k : Nat) (m : MachineData) (v : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 34)
  ge : sOf m ≤ v
  lt : v < eOf m
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (bOf m v)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (cOf m v)
  r12 : st.data.regs.get64 .r12 = m.regs.get64 .rdx
  r15 : st.data.regs.get64 .r15 = outP m
  w96 : fwd m st.data.dmem 96 = BitVec.ofNat 64 v
  base : Base m v st

/-- An even column's `Lin` chosen: its header in RAX. -/
structure AtJ (k : Nat) (m : MachineData) (v : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 49)
  ge : sOf m ≤ v
  lt : v < eOf m
  even : cOf m v % 2 = 0
  rax : st.data.regs.get64 .rax = linHdr m (cOf m v)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (bOf m v)
  w96 : fwd m st.data.dmem 96 = BitVec.ofNat 64 v
  base : Base m v st

/-- The term loop's words: the item, `7 + 8 b`, the term pointer (16 past term `t`), the terms left. -/
structure TW (m : MachineData) (v t : Nat) (st : MachineState) : Prop where
  even : cOf m v % 2 = 0
  tl : t < (linOf m (cOf m v)).2
  w96 : fwd m st.data.dmem 96 = BitVec.ofNat 64 v
  w152 : fwd m st.data.dmem 152 = BitVec.ofNat 64 (8 * bOf m v + 7)
  r12 : st.data.regs.get64 .r12 = (linOf m (cOf m v)).1 + BitVec.ofNat 64 (24 * t + 16)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (8 * bOf m v)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 ((linOf m (cOf m v)).2 - t)

/-- At term `t`'s head: the accumulators the dot's prefix over `t` terms. -/
structure TH (k : Nat) (m : MachineData) (v t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 66)
  ge : sOf m ≤ v
  lt : v < eOf m
  tw : TW m v t st
  acc : ∀ r < 8, st.data.zmms.get512 (ymms.getD r .mm1) = (vz r).eval (Env.ofMachine st.data [] (accV m v t) 0)
  base : Base m v st

/-- The spill before a call: term `t`'s broadcast weight at 416..544, the accumulators (prefix `t`) at 544..800. -/
structure Spill (m : MachineData) (v t : Nat) (d : DataMem) : Prop where
  bc : ∀ j < 16, fwd m d (416 + 8 * j) = termW m (linOf m (cOf m v)) t (j % 2)
  acc : ∀ w < 32, fwd m d (544 + 8 * w) = accW m (linOf m (cOf m v)) (bOf m v) t w

/-- Term `t`'s block loaded from its column (eight words from `8 b`): RSI the column's data. -/
structure AtV (k : Nat) (m : MachineData) (v t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 94)
  ge : sOf m ≤ v
  lt : v < eOf m
  full : 8 ≤ rowsOf m - 8 * bOf m v
  tw : TW m v t st
  rsi : st.data.regs.get64 .rsi = colData m (termCol m (linOf m (cOf m v)) t)
  rdi : st.data.regs.get64 .rdi = FB m + BitVec.ofNat 64 160
  spill : Spill m v t st.data.dmem
  base : Base m v st

/-- Back from `partial` in the term loop: the block's words at 160..224. -/
structure AtQ (k : Nat) (m : MachineData) (v t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 103)
  ge : sOf m ≤ v
  lt : v < eOf m
  tw : TW m v t st
  r14 : st.data.regs.get64 .r14 = FB m + BitVec.ofNat 64 160
  ld8 : ∀ e < 8, fwd m st.data.dmem (160 + 8 * e) = ld m (termCol m (linOf m (cOf m v)) t) (bOf m v) e
  spill : Spill m v t st.data.dmem
  base : Base m v st

/-- Back from `mul_base_unreduced`: term `t`'s products at 160..416. -/
structure AtM (k : Nat) (m : MachineData) (v t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 109)
  ge : sOf m ≤ v
  lt : v < eOf m
  tw : TW m v t st
  r14 : st.data.regs.get64 .r14 = FB m + BitVec.ofNat 64 160
  out : ∀ w < 32, fwd m st.data.dmem (160 + 8 * w) = termOut m (linOf m (cOf m v)) (bOf m v) t w
  spill : Spill m v t st.data.dmem
  base : Base m v st

/-- Back from `reduce`: item `v`'s sixteen words at 416..544. -/
structure AtR (k : Nat) (m : MachineData) (v : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 208)
  ge : sOf m ≤ v
  lt : v < eOf m
  w96 : fwd m st.data.dmem 96 = BitVec.ofNat 64 v
  res : ∀ w < 16, fwd m st.data.dmem (416 + 8 * w) = expandW m v w
  r12 : st.data.regs.get64 .r12 = m.regs.get64 .rdx
  base : Base m v st

/-- The odd path's block in its column (eight words from `8 b`). -/
structure AtO (k : Nat) (m : MachineData) (v : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 160)
  ge : sOf m ≤ v
  lt : v < eOf m
  odd : cOf m v % 2 = 1
  full : 8 ≤ rowsOf m - 8 * bOf m v
  rsi : st.data.regs.get64 .rsi = colData m (grW m (cOf m v / 2) 0).toNat
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (8 * bOf m v)
  r12 : st.data.regs.get64 .r12 = m.regs.get64 .rdx
  r15 : st.data.regs.get64 .r15 = outP m
  w96 : fwd m st.data.dmem 96 = BitVec.ofNat 64 v
  base : Base m v st

/-- The odd path back from `partial`: the block's words at 160..224. -/
structure AtO3 (k : Nat) (m : MachineData) (v : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 170)
  ge : sOf m ≤ v
  lt : v < eOf m
  odd : cOf m v % 2 = 1
  ld8 : ∀ e < 8, fwd m st.data.dmem (160 + 8 * e) = ld m (grW m (cOf m v / 2) 0).toNat (bOf m v) e
  r12 : st.data.regs.get64 .r12 = m.regs.get64 .rdx
  r15 : st.data.regs.get64 .r15 = outP m
  w96 : fwd m st.data.dmem 96 = BitVec.ofNat 64 v
  base : Base m v st

/-- Past the last item. -/
structure EX (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 224)
  rsp : rspOf st.data = FB m + BitVec.ofNat 64 96
  fix : Fix m st
  frame : SameOutside m.dmem st.data.dmem (Fr m (eOf m))
  done : Prog m st.data.dmem (eOf m)

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

/-! ## The accumulator and the dot -/

theorem accW_succ (m : MachineData) (L : BitVec 64 × Nat) (b t w : Nat) :
    accW m L b (t + 1) w = accW m L b t w ^^^ termOut m L b t w := by
  simp only [accW, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem accW_zero (m : MachineData) (L : BitVec 64 × Nat) (b w : Nat) : accW m L b 0 w = 0 := rfl

/-- The dot's half `h` of coefficient `cf` of value `e` is the accumulator word `8 (e / 2) + 4 cf + 2 (e % 2) + h`
after all terms. -/
theorem dotW_eq (m : MachineData) (L : BitVec 64 × Nat) (b e cf h : Nat) (hc : cf < 2) (hh : h < 2) :
    dotW m L b e cf h = accW m L b L.2 (8 * (e / 2) + 4 * cf + 2 * (e % 2) + h) := by
  have hE : wEl (8 * (e / 2) + 4 * cf + 2 * (e % 2) + h) = e := by unfold wEl; omega
  have hC : wCf (8 * (e / 2) + 4 * cf + 2 * (e % 2) + h) = cf := by unfold wCf; omega
  have hH : wHf (8 * (e / 2) + 4 * cf + 2 * (e % 2) + h) = h := by unfold wHf; omega
  unfold dotW accW termOut
  rw [hE, hC, hH]

end

end X86.Pilot.ExpandInv
