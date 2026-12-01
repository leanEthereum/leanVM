module

public import X86.Pilot.NewCall0CHsE
public import X86.Pilot.NewCall0CW1563
public import X86.Pilot.NewCall0CHb

/-!
# `New_call`: the bus's rows

`replay_bus`' push side's rows after `c` tables (`bsum`): `(1 << log_memory) + (1 << log_bytecode) + 1` and
`push_blocks[k] << heights[k]`, as the code adds them (`r15S_eval`, `acc2S_eval`); the push blocks' table from the
image (`pb_word`).
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Pilot.NewCall0CModel X86.Pilot.NewCall0CW1563

@[expose] public section

/-- The bus's rows after the first `c` tables. -/
def bsum (P : CP) (c : Nat) : Nat :=
  2 ^ annLo P.z 0 + 2 ^ (Nat.log2 P.bl - 4) + 1 + ((List.range c).map fun k => pushB.getD k 0 * 2 ^ hsM P.z k).sum

theorem bsum_succ (P : CP) (c : Nat) : bsum P (c + 1) = bsum P c + pushB.getD c 0 * 2 ^ hsM P.z c := by
  simp only [bsum, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, Nat.add_assoc]

theorem pushB_le : ∀ k < 6, pushB.getD k 0 ≤ 28 := by decide

/-- The rows stay below `2 ^ 40`. -/
theorem bsum_le {P : CP} (hlm : annLo P.z 0 ≤ 30) (hlb : Nat.log2 P.bl ≤ 34) (hck : ∀ k < 6, annLo P.z (k + 1) ≤ 2 ^ 30)
    {c : Nat} (hc : c ≤ 6) : bsum P c ≤ 2 ^ 30 + 2 ^ 30 + 1 + c * (28 * 2 ^ 30) := by
  induction c with
  | zero =>
    have e1 := Nat.pow_le_pow_right (n := 2) (by decide) hlm
    have e2 := Nat.pow_le_pow_right (n := 2) (by decide) (show Nat.log2 P.bl - 4 ≤ 30 by omega)
    simp only [bsum, List.range_zero, List.map_nil, List.sum_nil]
    omega
  | succ c ih =>
    rw [bsum_succ]
    have e := Nat.pow_le_pow_right (n := 2) (by decide) (hsM_le hck (k := c) (by omega))
    have := pushB_le c (by omega)
    have := Nat.mul_le_mul this e
    have := ih (by omega)
    rw [Nat.succ_mul]
    omega

section
variable [XHostV]

/-- The push blocks' bytes, eight a word. -/
def pbB : List UInt8 := [5, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0,
  0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0]

/-- **The push blocks' table**. -/
theorem pb_word {m : MachineData} (h : X86.Code.ImageLoaded m) :
    ∀ k < 6, word m.dmem (KeccakF.tbl pbL + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (pushB.getD k 0) :=
  words_of (bs := pbB) (Loaded.bytesAt h (by decide +kernel)) (by decide) (by decide)

end

variable [Labels] {E : Env}

/-- **The rows' start**: `(1 << log_memory) + (1 << log_bytecode) + 1`. -/
theorem r15S_eval {lm lb : Nat} (hbp : E.regs .rbp = BitVec.ofNat 64 1) (h64 : E.load 0 64 8 = BitVec.ofNat 64 lm)
    (h12 : E.regs .r12 = BitVec.ofNat 64 lb) (hlm : lm < 64) (hlb : lb < 64) :
    r15S.eval E = BitVec.ofNat 64 (2 ^ lm + 2 ^ lb + 1) := by
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (E.regs .rbp) (E.load 0 64 8))
    (BinOp.apply .shl .W64 (E.regs .rbp) (E.regs .r12))) (BitVec.ofNat 64 1) = _
  rw [hbp, h64, h12, shl_ofNat _ hlm, shl_ofNat _ hlb, add_ofNat, add_ofNat, Nat.one_mul, Nat.one_mul]

/-- **A rows term added**: the table's word shifted by the height's byte. -/
theorem acc2S_eval {o s w h : Nat} (h15 : E.regs .r15 = BitVec.ofNat 64 s) (hw : E.load 2 o 8 = BitVec.ofNat 64 w)
    (hh : E.load 1 o 1 = BitVec.ofNat 64 h) (h64 : h < 64) :
    (acc2S o).eval E = BitVec.ofNat 64 (s + w * 2 ^ h) := by
  show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (E.load 2 o 8) (BinOp.apply .merge .W8 (E.regs .rcx)
    (UnOp.apply .trunc .W8 (E.load 1 o 1)))) (E.regs .r15) = _
  have hc : shiftCount .W64 ((E.regs .rcx).replaceLow (low .W8 (UnOp.apply .trunc .W8 (BitVec.ofNat 64 h)))) =
      shiftCount .W64 (BitVec.ofNat 64 h) := by
    simp only [shiftCount, UnOp.apply, NewCall0XKit18.low_merge8, low_ext]
  have e : BinOp.apply .shl .W64 (BitVec.ofNat 64 w) (BinOp.apply .merge .W8 (E.regs .rcx)
      (UnOp.apply .trunc .W8 (BitVec.ofNat 64 h))) = BinOp.apply .shl .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 h) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hc]
  rw [hw, hh, h15, e, shl_ofNat _ h64, add_ofNat, Nat.add_comm]

end

end X86.Pilot.NewCall0CCuts
