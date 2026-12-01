module

public import X86.Pilot.LeavesModel
public import X86.Spec.CallStep

/-!
# The invariants of `leaf::Formula::leaves`

One structure per point between walks: the term head (41), a product's checks (78) and words (85), back from
`partial` on a column (216) or a product's columns (161, 176), from `g_pow` (119), from `try_map` (148), from
`mul_base_unreduced` (235), from `reduce` (291), from `memcpy` (312), the exit (320). Each carries `Base`: the pushes
and the return address (a `CallFrame` at `SA`), the frame's constants (a `CallFrame` at `FB`), every byte outside the
stack as at the entry. Within a term (`Ctx`) the accumulators' spill holds the prefix over the terms done (`Spill`).
-/

namespace X86.Pilot.LeavesInv

open X86.Sym X86.Pilot.LeavesWalks X86.Pilot.LeavesModel
open X86.Pilot.ReduceMap (red64)

@[expose] public section

variable [XHostV]

/-- The pushes (6 words) and the return address, below the entry RSP. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
/-- The frame region's base: 1024 below the 32-aligned base under the pushes (RSP sits at offset 128). -/
def FB (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 1024
/-- Frame word at offset `o`. -/
def fwd (m : MachineData) (d : DataMem) (o : Nat) : BitVec 64 := word d (FB m + BitVec.ofNat 64 o)

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, m.regs.get64 .rbx), (8, m.regs.get64 .r12), (16, m.regs.get64 .r13), (24, m.regs.get64 .r14),
    (32, m.regs.get64 .r15), (40, m.regs.get64 .rbp), (48, word m.dmem (rspOf m))]

/-- The frame's constants (the prologue's copies). -/
def cws (m : MachineData) : List (Nat × BitVec 64) :=
  [(144, zW m), (152, m.regs.get64 .rcx), (160, BinOp.apply .add .W64 (BitVec.ofNat 64 8) (zW m)), (168, sw m 16),
    (176, BinOp.apply .sub .W64 (sw m 40) (zW m)), (184, colsP m), (208, selfP m), (216, outP m), (232, termsP m)]

/-- The constants every path past the prologue writes. -/
def cws0 (m : MachineData) : List (Nat × BitVec 64) :=
  [(144, zW m), (152, m.regs.get64 .rcx), (168, sw m 16), (176, BinOp.apply .sub .W64 (sw m 40) (zW m)),
    (184, colsP m)]

/-- The variable `4 r + l` at the term head: accumulator `r`'s lane `l`, which the spill keeps as word
`4 (7 - r) + l`. -/
def accV (m : MachineData) (t i : Nat) : BitVec 64 := accW m t (4 * (7 - i / 4) + i % 4)


/-- What every point after the prologue keeps, with the frame's constants `L`. -/
structure BaseL (m : MachineData) (L : List (Nat × BitVec 64)) (st : MachineState) : Prop where
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  cf : CallFrame m (SA m) (ws m) st.data
  cc : CallFrame m (FB m) L st.data
  fr : SameOutside m.dmem st.data.dmem (InRange (T m) 1104)

/-- Within the term loop: every constant. -/
abbrev Base (m : MachineData) (st : MachineState) : Prop := BaseL m (cws m) st
/-- From `reduce` on: the constants every path writes. -/
abbrev Base0 (m : MachineData) (st : MachineState) : Prop := BaseL m (cws0 m) st

omit [XHostV] in
theorem BaseL.to0 {m : MachineData} {st : MachineState} (h : BaseL m (cws m) st) : BaseL m (cws0 m) st := by
  refine ⟨h.rbp, h.cf, ⟨fun p hp => h.cc.words p ?_, h.cc.df, h.cc.kept⟩, h.fr⟩
  simp only [cws0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [cws]

/-- The accumulators (prefix `t`) at 736..992. -/
def Spill (m : MachineData) (t : Nat) (d : DataMem) : Prop := ∀ w < 32, fwd m d (736 + 8 * w) = accW m t w

/-- Within term `t`. -/
structure Ctx (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  zr : zN m < rowsN m
  tl : t < termsN m
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 t
  spill : Spill m t st.data.dmem
  base : Base m st

/-- At term `t`'s head: the accumulators the prefix over `t` terms. -/
structure LH (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 41)
  zr : zN m < rowsN m
  tl : t < termsN m
  rsp : rspOf st.data = FB m + BitVec.ofNat 64 128
  rbx : st.data.regs.get64 .rbx = FB m + BitVec.ofNat 64 192
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 t
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (termsN m)
  acc : ∀ r < 8, st.data.zmms.get512 (ymms.getD r .mm0) = (vz r).eval (Env.ofMachine st.data [] (accV m t) 0)
  base : Base m st

/-- At `mul_base_unreduced`'s call for term `t` (`MulBaseUnreduced.Pre`'s arguments, the broadcast weight, the
factors). -/
structure MC (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  ctx : Ctx m t st
  rsp : rspOf st.data = FB m + BitVec.ofNat 64 120
  rdi : st.data.regs.get64 .rdi = FB m + BitVec.ofNat 64 256
  rsi : st.data.regs.get64 .rsi = FB m + BitVec.ofNat 64 544
  rbx : st.data.regs.get64 .rbx = FB m + BitVec.ofNat 64 192
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (termsN m)
  bc : ∀ j < 16, fwd m st.data.dmem (544 + 8 * j) = wT m t (j % 2)
  fac : ∀ e < 8, MulBaseUnreduced.factor st.data e = kT m t e

/-- Back from `mul_base_unreduced`: term `t`'s products at 256..512. -/
structure AM (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 235)
  ctx : Ctx m t st
  rsp : rspOf st.data = FB m + BitVec.ofNat 64 128
  rbx : st.data.regs.get64 .rbx = FB m + BitVec.ofNat 64 192
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (termsN m)
  out : ∀ w < 32, fwd m st.data.dmem (256 + 8 * w) = termOut m t w

/-- At `reduce`'s call: the accumulators over all terms at 256..512. -/
structure RC (m : MachineData) (st : MachineState) : Prop where
  zr : zN m < rowsN m
  rsp : rspOf st.data = FB m + BitVec.ofNat 64 120
  rdi : st.data.regs.get64 .rdi = FB m + BitVec.ofNat 64 544
  rsi : st.data.regs.get64 .rsi = FB m + BitVec.ofNat 64 256
  rbx : st.data.regs.get64 .rbx = FB m + BitVec.ofNat 64 544
  r14 : st.data.regs.get64 .r14 = outP m
  r15 : st.data.regs.get64 .r15 = selfP m
  acc : ∀ w < 32, fwd m st.data.dmem (256 + 8 * w) = accW m (termsN m) w
  base : Base0 m st

/-- Back from `reduce`: the reduced rows at 544..672. -/
structure AR (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 291)
  zr : zN m < rowsN m
  rsp : rspOf st.data = FB m + BitVec.ofNat 64 128
  rbx : st.data.regs.get64 .rbx = FB m + BitVec.ofNat 64 544
  r14 : st.data.regs.get64 .r14 = outP m
  r15 : st.data.regs.get64 .r15 = selfP m
  res : ∀ e < 8, ∀ c < 2, fwd m st.data.dmem (544 + 16 * e + 8 * c) =
    red64 (accW m (termsN m) (8 * (e / 2) + 4 * c + 2 * (e % 2))) (accW m (termsN m) (8 * (e / 2) + 4 * c + 2 *
        (e % 2) + 1))
  base : Base0 m st

/-- Back from `memcpy`: the leaves at 544..672. -/
structure AC (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 312)
  rsp : rspOf st.data = FB m + BitVec.ofNat 64 128
  rbx : st.data.regs.get64 .rbx = FB m + BitVec.ofNat 64 544
  r14 : st.data.regs.get64 .r14 = outP m
  res : ∀ e < 8, ∀ c < 2, fwd m st.data.dmem (544 + 16 * e + 8 * c) = leafW m e c
  base : Base0 m st

/-- At the exit's pops: the leaves at the result. -/
structure EX (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 320)
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  cf : CallFrame m (SA m) (ws m) st.data
  fr : SameOutside m.dmem st.data.dmem (fun p => InRange (outP m) 128 p ∨ InRange (T m) 1104 p)
  res : ∀ e < 8, ∀ c < 2, word st.data.dmem (outP m + BitVec.ofNat 64 (16 * e + 8 * c)) = leafW m e c

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- Back from `partial` on a column: its words at 256..320, the weight in R14 and RBX, `terms.len` in R15. -/
structure CQ (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 216)
  ctx : Ctx m t st
  kind : tag m t = 0
  rsp : rspOf st.data = FB m + BitVec.ofNat 64 128
  r12 : st.data.regs.get64 .r12 = FB m + BitVec.ofNat 64 256
  r14 : st.data.regs.get64 .r14 = tw m t 24
  rbx : st.data.regs.get64 .rbx = tw m t 32
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (termsN m)
  ld8 : ∀ e < 8, fwd m st.data.dmem (256 + 8 * e) = ld m (tI m t) e

/-- Back from `partial` on a product's first column: its words at 256..320, the weight's halves at 224 and in R15,
`j` in R12. -/
structure P1 (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 161)
  ctx : Ctx m t st
  kind : tag m t = 1
  small : nN m < 8
  rsp : rspOf st.data = FB m + BitVec.ofNat 64 128
  rbx : st.data.regs.get64 .rbx = FB m + BitVec.ofNat 64 192
  r12 : st.data.regs.get64 .r12 = tw m t 16
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (nN m)
  r15 : st.data.regs.get64 .r15 = tw m t 32
  w224 : fwd m st.data.dmem 224 = tw m t 24
  ld8 : ∀ e < 8, fwd m st.data.dmem (256 + 8 * e) = ld m (tI m t) e

/-- Back from `partial` on a product's second column: the first's words at 704..736 and 672..704, the second's at
256..320. -/
structure P2 (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 176)
  ctx : Ctx m t st
  kind : tag m t = 1
  rsp : rspOf st.data = FB m + BitVec.ofNat 64 128
  rbx : st.data.regs.get64 .rbx = FB m + BitVec.ofNat 64 192
  r15 : st.data.regs.get64 .r15 = tw m t 32
  w224 : fwd m st.data.dmem 224 = tw m t 24
  ldI0 : ∀ e < 4, fwd m st.data.dmem (704 + 8 * e) = ld m (tI m t) e
  ldI1 : ∀ e < 4, fwd m st.data.dmem (672 + 8 * e) = ld m (tI m t) (4 + e)
  ldJ : ∀ e < 8, fwd m st.data.dmem (256 + 8 * e) = ld m (tJ m t) e

/-- A product's checks (`n ≥ 8`): `cols` in RDI, column `i`'s data in RSI, `j` in R12, the weight in R9 and R15. -/
structure P78 (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 78)
  ctx : Ctx m t st
  kind : tag m t = 1
  big : 8 ≤ nN m
  rsp : rspOf st.data = FB m + BitVec.ofNat 64 128
  rbx : st.data.regs.get64 .rbx = FB m + BitVec.ofNat 64 192
  rdi : st.data.regs.get64 .rdi = colsP m
  rsi : st.data.regs.get64 .rsi = colData m (tI m t)
  r12 : st.data.regs.get64 .r12 = tw m t 16
  r9 : st.data.regs.get64 .r9 = tw m t 24
  r15 : st.data.regs.get64 .r15 = tw m t 32

/-- A product's first column loaded: its words in YMM3 and YMM6, `16 j` in R12, `z` in RCX. -/
structure P85 (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 85)
  ctx : Ctx m t st
  kind : tag m t = 1
  big : 8 ≤ nN m
  rsp : rspOf st.data = FB m + BitVec.ofNat 64 128
  rbx : st.data.regs.get64 .rbx = FB m + BitVec.ofNat 64 192
  rdi : st.data.regs.get64 .rdi = colsP m
  rcx : st.data.regs.get64 .rcx = zW m
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (16 * tJ m t)
  r9 : st.data.regs.get64 .r9 = tw m t 24
  r15 : st.data.regs.get64 .r15 = tw m t 32
  y3 : st.data.zmms.get512 .mm3 = (v4 0).eval (Env.ofMachine st.data [] (fun i => ld m (tI m t) i) 0)
  y6 : st.data.zmms.get512 .mm6 = (v4 4).eval (Env.ofMachine st.data [] (fun i => ld m (tI m t) i) 0)

/-- Back from `g_pow`: `g_pow(z)` in RAX, the weight in R14 and R15. -/
structure I2 (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 119)
  ctx : Ctx m t st
  kind : tag m t = 2
  rsp : rspOf st.data = FB m + BitVec.ofNat 64 128
  rbx : st.data.regs.get64 .rbx = FB m + BitVec.ofNat 64 192
  rax : st.data.regs.get64 .rax = gz m
  r14 : st.data.regs.get64 .r14 = tw m t 24
  r15 : st.data.regs.get64 .r15 = tw m t 32

/-- Back from `try_map`: the weight times `g_pow(z)` at 256 and 264. -/
structure I3 (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 148)
  ctx : Ctx m t st
  kind : tag m t = 2
  rsp : rspOf st.data = FB m + BitVec.ofNat 64 128
  rbx : st.data.regs.get64 .rbx = FB m + BitVec.ofNat 64 192
  r12 : st.data.regs.get64 .r12 = FB m + BitVec.ofNat 64 256
  wt : ∀ c < 2, fwd m st.data.dmem (256 + 8 * c) = wT m t c

/-! ## The accumulator -/

theorem accW_succ (m : MachineData) (t w : Nat) : accW m (t + 1) w = accW m t w ^^^ termOut m t w := by
  simp only [accW, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem accW_zero (m : MachineData) (w : Nat) : accW m 0 w = 0 := rfl

/-- The dot's half `h` of coefficient `c` of row `e` is the accumulator word `8 (e / 2) + 4 c + 2 (e % 2) + h` after
all terms. -/
theorem dotW_eq (m : MachineData) (e c h : Nat) (hc : c < 2) (hh : h < 2) :
    dotW m e c h = accW m (termsN m) (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) := by
  have hE : wEl (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) = e := by unfold wEl; omega
  have hC : wCf (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) = c := by unfold wCf; omega
  have hH : wHf (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) = h := by unfold wHf; omega
  unfold dotW accW termOut
  rw [hE, hC, hH]

end

end X86.Pilot.LeavesInv
