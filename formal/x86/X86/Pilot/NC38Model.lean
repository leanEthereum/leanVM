module

public import X86.Pilot.NC38Walks
public import X86.Cfg.Tac2

/-!
# `New_call_38`: `eq_table`'s pool task, the contract and the invariants

`eq_table(r)` (`crates/stable_prover/primitives/src/multilinear.rs`) fills `out[i] = high[i >> 10] * low[i % low.len()]`
by `parallel::map_collect`; the task runs `i` over its range `s..e` (RSI, RDX). The closure (RDI) holds `&high`,
`&low` (each a `Vec<F128>`: its pointer at 8, its length at 16) and the output's base. An index past `high` traps (its
bounds check), so does an empty `low` (the division).
-/

namespace X86.Pilot.NC38

open X86 X86.Sym X86.Cfg X86.Code.F.New_call_4da59e2b X86.Pilot.NC38Walks
open X86.Pilot.LayerMulAdd (mulE tV tVal tV_val)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-- The closure and its words: `&high`, `&low`, the output's base. -/
def clo (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clo m + BitVec.ofNat 64 o)
def aH (m : MachineData) : BitVec 64 := cw m 0
def bH (m : MachineData) : BitVec 64 := cw m 8
def outP (m : MachineData) : BitVec 64 := cw m 16
/-- The vectors' pointers and lengths. -/
def aP (m : MachineData) : BitVec 64 := word m.dmem (aH m + BitVec.ofNat 64 8)
def aLen (m : MachineData) : Nat := (word m.dmem (aH m + BitVec.ofNat 64 16)).toNat
def bP (m : MachineData) : BitVec 64 := word m.dmem (bH m + BitVec.ofNat 64 8)
def bLen (m : MachineData) : Nat := (word m.dmem (bH m + BitVec.ofNat 64 16)).toNat
/-- The task's range. -/
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- Word `h` of `high[j]`, of `low[t]`. -/
def aW (m : MachineData) (j h : Nat) : BitVec 64 := word m.dmem (aP m + BitVec.ofNat 64 (16 * j + 8 * h))
def bW (m : MachineData) (t h : Nat) : BitVec 64 := word m.dmem (bP m + BitVec.ofNat 64 (16 * t + 8 * h))
/-- Coefficient `h` of `out[i] = high[i >> 10] * low[i % low.len()]`. -/
def prod (m : MachineData) (i h : Nat) : BitVec 64 :=
  mulE (aW m (i / 1024) 0) (aW m (i / 1024) 1) (bW m (i % bLen m) 0) (bW m (i % bLen m) 1) h
/-- `out[i]`'s address; the range's first. -/
def rowA (m : MachineData) (i : Nat) : BitVec 64 := outP m + BitVec.ofNat 64 (16 * i)
def outOf (m : MachineData) : BitVec 64 := rowA m (sOf m)
/-- The stack, from 16 below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 16
/-- The bytes a point may have changed: the first `n` bytes of the range's elements, the pushes. -/
def Xr (m : MachineData) (n : Nat) (q : BitVec 64) : Prop := InRange (outOf m) n q ∨ InRange (F m) 16 q
/-- The frame's words: the pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, m.regs.get64 .rbx), (8, m.regs.get64 .r14), (16, word m.dmem (rspOf m))]
/-- `out[i]` written. -/
def RowOk (d : DataMem) (m : MachineData) (i : Nat) : Prop :=
  word d (rowA m i) = prod m i 0 ∧ word d (rowA m i + BitVec.ofNat 64 8) = prod m i 1
/-- The callee-saved registers the task never writes. -/
def kept4 : List Reg64 := [.rbp, .r12, .r13, .r15]

section
variable [XHostV]

/-- The reduction table's address. -/
def T : BitVec 64 := (Labels.label tblL).toBitVec

/-- The precondition: the stack (16 bytes below the return address), the closure, the two headers, both vectors, the
range's elements and the reduction table (16-byte aligned, its words) data memory, not wrapping, apart as the Rust's
borrows are; every index of the range within `high` (`i >> 10 < high.len()`); `low` not empty. -/
structure Pre (m : MachineData) : Prop where
  kLo : 16 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (F m) 24
  kNw : NoWrap (F m) 24
  cMap : Mapped m.dmem (clo m) 24
  cNw : NoWrap (clo m) 24
  cK : Apart (clo m) 24 (F m) 24
  tMap : Mapped m.dmem T 16
  tNw : NoWrap T 16
  t0 : word m.dmem T = BitVec.ofNat 64 G0
  t1 : word m.dmem (T + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1
  tAl : T.toNat % 16 = 0
  kT : Apart (F m) 24 T 16
  cT : Apart (clo m) 24 T 16
  ahMap : Mapped m.dmem (aH m) 24
  ahNw : NoWrap (aH m) 24
  ahK : Apart (aH m) 24 (F m) 24
  bhMap : Mapped m.dmem (bH m) 24
  bhNw : NoWrap (bH m) 24
  bhK : Apart (bH m) 24 (F m) 24
  ab : Apart (aH m) 24 (bH m) 24
  aMap : Mapped m.dmem (aP m) (16 * aLen m)
  aNw : NoWrap (aP m) (16 * aLen m)
  aK : Apart (aP m) (16 * aLen m) (F m) 24
  aA : Apart (aP m) (16 * aLen m) (aH m) 24
  aB : Apart (aP m) (16 * aLen m) (bH m) 24
  bMap : Mapped m.dmem (bP m) (16 * bLen m)
  bNw : NoWrap (bP m) (16 * bLen m)
  bK : Apart (bP m) (16 * bLen m) (F m) 24
  oMap : Mapped m.dmem (outOf m) (16 * (eOf m - sOf m))
  oNw : NoWrap (outOf m) (16 * (eOf m - sOf m))
  oK : Apart (outOf m) (16 * (eOf m - sOf m)) (F m) 24
  oA : Apart (outOf m) (16 * (eOf m - sOf m)) (aH m) 24
  oB : Apart (outOf m) (16 * (eOf m - sOf m)) (bH m) 24
  oAd : Apart (outOf m) (16 * (eOf m - sOf m)) (aP m) (16 * aLen m)
  oBd : Apart (outOf m) (16 * (eOf m - sOf m)) (bP m) (16 * bLen m)
  aIdx : ∀ i, sOf m ≤ i → i < eOf m → i / 1024 < aLen m
  bnz : bLen m ≠ 0

/-- The postcondition: `out[i]` written for each `i` of the range; every byte outside those elements and the pushes as
it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ i, sOf m ≤ i → i < eOf m → RowOk m'.dmem m i) ∧
    SameOutside m.dmem m'.dmem (Xr m (16 * (eOf m - sOf m))) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

/-- What every point of element `i`'s turn keeps: elements `s..i` written. -/
structure Fx (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  ge : sOf m ≤ i
  lt : i < eOf m
  rcx : d.regs.get64 .rcx = m.regs.get64 .rdx
  rsi : d.regs.get64 .rsi = BitVec.ofNat 64 i
  r8 : d.regs.get64 .r8 = aH m
  rdi : d.regs.get64 .rdi = bH m
  r9 : d.regs.get64 .r9 = rowA m i + BitVec.ofNat 64 8
  rsp : rspOf d = F m
  v0 : d.zmms.get512 .mm0 = tVal
  cs : ∀ r ∈ kept4, d.regs.get64 r = m.regs.get64 r
  cf : CallFrame m (F m) (ws m) d
  done : ∀ t, sOf m ≤ t → t < i → RowOk d.dmem m t
  frame : SameOutside m.dmem d.dmem (Xr m (16 * (i - sOf m)))

section
variable [XHostV]

/-- At element `i`'s head. -/
structure Head (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 54)
  fx : Fx m i st.data

/-- Past either `DIV`: the remainder, `low`'s pointer, `high[i >> 10]`'s words. -/
structure At7 (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  j : j = 20 ∨ j = 74
  fx : Fx m i st.data
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (i % bLen m)
  r10 : st.data.regs.get64 .r10 = bP m
  r11 : st.data.regs.get64 .r11 = aW m (i / 1024) 0
  rbx : st.data.regs.get64 .rbx = aW m (i / 1024) 1

end

theorem kreg [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = E.regs q :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

theorem shiftCnt {k : Nat} (hk : k < 64) : shiftCount .W64 (BitVec.ofNat 64 k) = k := by
  simp only [shiftCount, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits, shiftMask]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shlB (x : BitVec 64) {k : Nat} (hk : k < 64) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 k) = BitVec.ofNat 64 (x.toNat * 2 ^ k) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCnt hk]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]

theorem shrB (x : BitVec 64) {k : Nat} (hk : k < 64) :
    BinOp.apply .shr .W64 x (BitVec.ofNat 64 k) = BitVec.ofNat 64 (x.toNat / 2 ^ k) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCnt hk]
  apply BitVec.eq_of_toNat_eq
  rw [show x.ushiftRight k = x >>> k from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

theorem f_nat {m : MachineData} (h : 16 ≤ (rspOf m).toNat) : (F m).toNat = (rspOf m).toNat - 16 := toNat_below h

theorem fk (m : MachineData) : F m + BitVec.ofNat 64 16 = rspOf m := below_add _ _

theorem row_eq {m : MachineData} {t : Nat} (h : sOf m ≤ t) :
    rowA m t = outOf m + BitVec.ofNat 64 (16 * (t - sOf m)) := by
  unfold outOf rowA
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * sOf m + 16 * (t - sOf m) = 16 * t by omega]

section
variable [XHostV]

/-- Element `i`'s place as a number. -/
theorem row_nat {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    (rowA m i).toNat = (outOf m).toNat + 16 * (i - sOf m) := by
  have o0 := hpre.oNw
  unfold NoWrap at o0
  rw [row_eq h1, toNat_add_ofNat _ _ (by omega)]

/-- A range apart from the elements and the stack keeps its bytes through a point's frame. -/
theorem keepA {m : MachineData} (hpre : Pre m) {d : DataMem} {n : Nat} (hn : n ≤ 16 * (eOf m - sOf m))
    (hf : SameOutside m.dmem d (Xr m n)) {a : BitVec 64} {L : Nat} (hna : NoWrap a L)
    (ho : Apart a L (outOf m) (16 * (eOf m - sOf m))) (hk : Apart a L (F m) 24) {o : Nat} (ho8 : o + 8 ≤ L) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  refine hf.word fun j hj => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rintro (h | h)
  · exact not_inRange_of_apart (ho.mono (Nat.le_refl _) hn) hna (hpre.oNw.mono hn) (by omega) h
  · exact not_inRange_of_apart (hk.mono (Nat.le_refl _) (by omega)) hna (hpre.kNw.mono (by omega)) (by omega) h

end

end

end X86.Pilot.NC38
