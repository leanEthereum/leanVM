module

public import X86.Pilot.AHxWe205
public import X86.Pilot.AHxLimbPut
public import X86.Pilot.PBitsBit

/-!
# `apply_hint`, arm 12: the loop's cuts

The loop runs from a reference memory `e` where the `Mem` is the entry's (`LC`: for a stack destination the entry's
memory, for a heap one `log_at`'s return), with `C = base + at` (a `u32`). `LK`: what every cut keeps (the frame's
words, the run's `put`s so far as an effect from `e`). `I232`: the head of the outer loop at `i` (`sI m i`, the window's
start, in RBX); `I240`: the head of the window's loop at `j`; `LRet`: the return. `ix_eval`, `bitX_eval`, `win_eval`:
the window's step as the binary computes it.
-/

namespace X86.Pilot.AHxWe

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN putsF)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem)

@[expose] public section

theorem tlo_len : X86.Tables.gLow.data.toList.length = 524288 :=
  Array.length_toList.trans (ByteArray.size_data.trans X86.Tables.gLow_size)

theorem thi_len : X86.Tables.gHigh.data.toList.length = 524288 :=
  Array.length_toList.trans (ByteArray.size_data.trans X86.Tables.gHigh_size)

/-- Window `i`'s start, `start + i * width` as a `u32`. -/
def sI (m : MachineData) (i : Nat) : Nat := (stOf m + i * wdOf m) % 2 ^ 32

theorem ix_eval [Labels] {E : Env} {s j : Nat} (hbx : E.regs .rbx = BitVec.ofNat 64 s)
    (hax : E.regs .rax = BitVec.ofNat 64 j) :
    ixS.eval E = BitVec.ofNat 64 ((s + j) % 2 ^ 32) := by
  unfold ixS
  simp only [Sym.eval, hbx, hax]
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

/-- **The window's bit** at index `j < 2^32`. -/
theorem bitX_eval [Labels] {E : Env} {lo hi : BitVec 64} {j : Nat} (hx : ixS.eval E = BitVec.ofNat 64 j)
    (h14 : E.regs .r14 = hi) (h13 : E.regs .r13 = lo) (hj : j < 2 ^ 32) :
    bitS.eval E = BitVec.ofNat 64 (PBits.bitOf lo hi j) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 j) = j % 64 := by
    unfold shiftCount shiftMask low
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, show (0x3f : Nat) = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    simp only [Width.bits]
    omega
  have hb : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 j) (BitVec.ofNat 64 64))
      (BitVec.ofNat 64 0) = decide (j % 128 < 64) := by
    have e := PBits.and64 (j % 256) (Nat.mod_lt _ (by decide))
    rw [show j % 256 % 128 = j % 128 by omega] at e
    have hj64 : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
    unfold CmpOp.apply BinOp.apply low ext
    simp only [Width.bits]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← e, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, hj64, Nat.reducePow, Nat.reduceMod]
    have hlt : j % 256 &&& 64 < 256 := Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide))
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide)), Nat.mod_eq_of_lt hlt]
  show BinOp.apply .and .W32 (if (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (ixS.eval E) (BitVec.ofNat 64 64))
      (BitVec.ofNat 64 0)) = true then BinOp.apply .shr .W64 (E.regs .r14) (ixS.eval E)
      else BinOp.apply .shr .W64 (E.regs .r13) (ixS.eval E)) (BitVec.ofNat 64 1) = _
  rw [hx, h14, h13, hb]
  apply BitVec.eq_of_toNat_eq
  by_cases hl : j % 128 < 64
  · simp only [hl, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, PBits.bitOf_lo hl]
    simp only [BinOp.apply, low, ext, hs, Width.bits, BitVec.setWidth_eq, BitVec.ushiftRight_eq,
      BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    omega
  · simp only [hl, decide_false, Bool.not_false, ↓reduceIte, PBits.bitOf_hi (Nat.le_of_not_lt hl)]
    simp only [BinOp.apply, low, ext, hs, Width.bits, BitVec.setWidth_eq, BitVec.ushiftRight_eq,
      BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    omega

/-- **The window after one more bit.** -/
theorem win_eval [Labels] {E : Env} {lo hi : BitVec 64} {s j : Nat} (hbx : E.regs .rbx = BitVec.ofNat 64 s)
    (hax : E.regs .rax = BitVec.ofNat 64 j) (hdi : E.regs .rdi = winM lo hi s j) (h14 : E.regs .r14 = hi)
    (h13 : E.regs .r13 = lo) :
    winS.eval E = winM lo hi s (j + 1) := by
  have hb := bitX_eval (ix_eval hbx hax) h14 h13 (Nat.mod_lt _ (by decide))
  have hsc : shiftCount .W64 (BitVec.ofNat 64 j) = j % 64 := by
    unfold shiftCount shiftMask low
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, show (0x3f : Nat) = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    simp only [Width.bits]
    omega
  show BinOp.apply .or .W64 (E.regs .rdi) (BinOp.apply .shl .W64 (bitS.eval E) (E.regs .rax)) = _
  rw [hdi, hb, hax]
  simp only [BinOp.apply, low_W64, ext_W64, hsc, winM]

section
variable [XHostV]

/-- The `put`s of the loop from `C`. -/
def fWm (m : MachineData) (C : Nat) : Nat → Nat × W2 := fW (vE m).1 (vE m).2 (stOf m) (wdOf m) C

variable [AllocModel]

/-- `g_pow`'s tables at the reference memory `e`: their bytes, outside the `Mem`'s blocks there. -/
structure TabAt (m : MachineData) (e : DataMem) : Prop where
  pLo : BytesAt e GPow.loT X86.Tables.gLow.data.toList
  pHi : BytesAt e GPow.hiT X86.Tables.gHigh.data.toList
  pM : BytesAt e GPow.mT GPow.mBytes
  out : ∀ q, TabQ q → ¬InMem e (MOf m) q

/-- The loop's fixed facts: see the module doc. -/
structure LC (m : MachineData) (e : DataMem) (C : Nat) : Prop where
  mem : MemAt N (withMem m e) (MOf m)
  mo : memOf e (MOf m) = memOf m.dmem (MOf m)
  c32 : C < 2 ^ 32
  fit : (putsF (fWm m C) (memOf m.dmem (MOf m)) (cnOf m)).isSome
  tab : TabAt m e

/-- What every cut of the loop keeps at `i`: see the module doc. -/
structure LK (m : MachineData) (e : DataMem) (C i : Nat) (d : MachineData) : Prop where
  w16 : word d.dmem (R 208 m + BitVec.ofNat 64 16) = BitVec.ofNat 64 C
  w24 : word d.dmem (R 208 m + BitVec.ofNat 64 24) = MOf m
  w56 : wordN d.dmem (R 208 m + BitVec.ofNat 64 56) 4 = cnW m
  ws : WordsAt d.dmem (R 208 m) (ApplyHint.ws m)
  df : d.df = m.df
  le : i ≤ cnOf m
  eff : ∃ mw, putsF (fWm m C) (memOf m.dmem (MOf m)) i = some mw ∧ MemEff e d.dmem (MOf m) (WinN N m) mw

/-- The outer loop's head at `i`. -/
structure I232 (k : Nat) (m : MachineData) (e : DataMem) (C : Nat) (st : MachineState) (i : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + 232)
  rsp : rspOf st.data = R 208 m + BitVec.ofNat 64 8
  r15 : reg st.data .r15 = BitVec.ofNat 64 i
  rbx : reg st.data .rbx = BitVec.ofNat 64 (sI m i)
  r12 : reg st.data .r12 = wdW m
  r13 : reg st.data .r13 = (vE m).1
  r14 : reg st.data .r14 = (vE m).2
  lk : LK m e C i st.data

/-- The window's loop at bit `j` of window `i`. -/
structure I240 (k : Nat) (m : MachineData) (e : DataMem) (C : Nat) (st : MachineState) (i j : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + 240)
  rsp : rspOf st.data = R 208 m + BitVec.ofNat 64 8
  rax : reg st.data .rax = BitVec.ofNat 64 j
  rdi : reg st.data .rdi = winM (vE m).1 (vE m).2 (sI m i) j
  r8 : reg st.data .r8 = BitVec.ofNat 64 C
  r15 : reg st.data .r15 = BitVec.ofNat 64 i
  rbx : reg st.data .rbx = BitVec.ofNat 64 (sI m i)
  r12 : reg st.data .r12 = wdW m
  r13 : reg st.data .r13 = (vE m).1
  r14 : reg st.data .r14 = (vE m).2
  jlt : j < wdOf m
  ilt : i < cnOf m
  lk : LK m e C i st.data

/-- The loop's return: on the run's success `Ok` and its `Mem` as an effect from `e`. -/
def LRet (m : MachineData) (e : DataMem) (C : Nat) (s : MachineState) : Prop :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧
    (∀ mw, putsF (fWm m C) (memOf m.dmem (MOf m)) (cnOf m) = some mw →
      reg s.data .rax = 0 ∧ MemEff e s.data.dmem (MOf m) (WinN N m) mw) ∧ Regs m s.data

end

end

end X86.Pilot.AHxWe
