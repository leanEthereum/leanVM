module

public import X86.Pilot.OSWLoopDefs
public import X86.Pilot.OSWWalksL

/-!
# `slot_weights`: the loop's invariants

`H78 s` at the outer head (78) before segment `s`, `H100 s j` at the inner head (100) before entry `j`, `A110 s j`
back from `field::mul` (110) with the product in RDX:RAX, `FreeAt` at the tail jump to `free(segments)`. Their
frame words beyond `Mem`'s: `weights.len()`, `L`, `segments`' pointer and length (`lw78`), and the outer loop's
`segment + 1` and `∓1600 (first + segment)` (`lw100`). The values of the outer head's registers: `r15_eval`,
`r13_eval`, `rbp_eval`.
-/

namespace X86.Pilot.OSW

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.OSWWalksL

@[expose] public section

/-- `1600 (first + segment)`, the segment's first entry. -/
def c16 (m : MachineData) (s : Nat) : Nat := 1600 * (fOf m + s)

/-- The outer loop's frame words: `weights.len()`, `L`, `segments`' pointer and length. -/
def lw78 (m : MachineData) (blk : BitVec 64) : List (Nat × BitVec 64) :=
  [(16, BitVec.ofNat 64 (wL m)), (24, BitVec.ofNat 64 (L m)), (32, blk), (40, BitVec.ofNat 64 (2 ^ nE m))]

/-- The inner loop's: `segment + 1`, `-1600 (first + segment)`, `1600 (first + segment)`. -/
def lw100 (m : MachineData) (s : Nat) : List (Nat × BitVec 64) :=
  [(48, BitVec.ofNat 64 (s + 1)), (56, BitVec.ofNat 64 (2 ^ 64 - c16 m s)), (64, BitVec.ofNat 64 (c16 m s))]

section
variable [XHostV] [AllocModel]

/-- **The outer head** (78), before segment `s`. -/
structure H78 (k D : Nat) (m : MachineData) (blk p : BitVec 64) (s : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 78)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  mem : Mem D m blk p (c16 m s) st.data
  out : Out m p st.data.dmem
  lw : WordsAt st.data.dmem (B m) (lw78 m blk)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 s
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (L m)
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (c16 m s)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (2 ^ 64 - c16 m s)
  r12 : st.data.regs.get64 .r12 = wP m
  r14 : st.data.regs.get64 .r14 = p + BitVec.ofNat 64 (16 * c16 m s)
  lt : s < cOf m

/-- What the inner loop keeps, before entry `j` of segment `s`. -/
structure HIn (D : Nat) (m : MachineData) (blk p : BitVec 64) (s j : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 8
  mem : Mem D m blk p (c16 m s + j) d
  out : Out m p d.dmem
  lw : WordsAt d.dmem (B m) (lw78 m blk ++ lw100 m s)
  rbx : d.regs.get64 .rbx = BitVec.ofNat 64 (16 * j + 8)
  rbp : d.regs.get64 .rbp = blk + BitVec.ofNat 64 (16 * s)
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 1599
  r15 : d.regs.get64 .r15 = BitVec.ofNat 64 (L m - c16 m s)
  r12 : d.regs.get64 .r12 = wP m
  r14 : d.regs.get64 .r14 = p + BitVec.ofNat 64 (16 * c16 m s)
  lt : s < cOf m
  jl : j < 1600

/-- **The inner head** (100). -/
structure H100 (k D : Nat) (m : MachineData) (blk p : BitVec 64) (s j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 100)
  h : HIn D m blk p s j st.data

/-- **Back from `field::mul`** (110): the product in RDX:RAX. -/
structure A110 (k D : Nat) (m : MachineData) (blk p : BitVec 64) (s j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 110)
  h : HIn D m blk p s j st.data
  rax : st.data.regs.get64 .rax = (mulW (eqV m s) (wV m j)).1
  rdx : st.data.regs.get64 .rdx = (mulW (eqV m s) (wV m j)).2

/-- **At the tail jump to `free(segments)`**, every segment written, the caller's registers restored. -/
structure FreeAt (D : Nat) (m : MachineData) (blk p : BitVec 64) (d : MachineData) : Prop where
  rsp : rspOf d = rspOf m
  rdi : reg d .rdi = blk
  cs : ∀ r, calleeSaved r = true → d.regs.get64 r = m.regs.get64 r
  mem : Mem D m blk p (c16 m (cOf m)) d
  out : Out m p d.dmem

end

/-! ## The outer head's values -/

section
variable [Labels]

omit [Labels] in
theorem eqN64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : a = b
  · subst h
    simp
  · have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun he => h (by
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact this)
    simp [hne, h]

theorem ev_load (env : Env) (r o n : Nat) : (Sym.load r o n).eval env = env.load r o n := rfl

/-- `len + -1600 (first + segment)`, the entries past the segment's start. -/
theorem r15_eval (E : Env) {l c : Nat} (hl : l < 2 ^ 64) (hc : c < l) (hbx : E.regs .rbx = BitVec.ofNat 64 l)
    (hcx : E.regs .rcx = BitVec.ofNat 64 c) (hdx : E.regs .rdx = BitVec.ofNat 64 (2 ^ 64 - c)) :
    r15S.eval E = BitVec.ofNat 64 (l - c) := by
  have hcm : cmx.eval E = true := by
    simp only [cmx, SBool.eval, ev_reg, hbx, hcx, ult_nat hl (by omega : c < 2 ^ 64), eqN64 hl (by omega : c < 2 ^ 64),
      decide_eq_false (by omega : ¬l < c), decide_eq_false (by omega : ¬l = c), Bool.not_false, Bool.and_self]
  simp only [r15S, ev_bin, ev_reg, ev_ite, hcm, ↓reduceIte, hdx, hbx, addN64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

/-- `min(min(weights.len(), len - start), 1599)` is 1599. -/
theorem r13_eval (E : Env) {w x : Nat} (hw : 1600 ≤ w) (hw' : w < 2 ^ 64) (hx : 1600 ≤ x) (hx' : x < 2 ^ 64)
    (h16 : E.load 0 16 8 = BitVec.ofNat 64 w) (h15 : r15S.eval E = BitVec.ofNat 64 x) :
    r13S.eval E = BitVec.ofNat 64 1599 := by
  have hmn : ∃ y, 1600 ≤ y ∧ y < 2 ^ 64 ∧ mnS.eval E = BitVec.ofNat 64 y := by
    rw [mnS, ev_ite]
    by_cases h : (SBool.cmp .ult .W64 (.load 0 16 8) r15S).eval E = true
    · simp only [h, ↓reduceIte, ev_load, h16]
      exact ⟨w, hw, hw', rfl⟩
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte, h15]
      exact ⟨x, hx, hx', rfl⟩
  obtain ⟨y, hy, hy', hmy⟩ := hmn
  rw [r13S, ev_ite]
  simp only [SBool.eval, hmy, ev_lit, ult_nat hy' (by decide : 1599 < 2 ^ 64), decide_eq_false (by omega : ¬y < 1599),
    Bool.not_false, ↓reduceIte]

/-- `segments + (segment << 4)`. -/
theorem rbp_eval (E : Env) {blk : BitVec 64} {s : Nat} (h32 : E.load 0 32 8 = blk)
    (hbp : E.regs .rbp = BitVec.ofNat 64 s) : rbpS.eval E = blk + BitVec.ofNat 64 (16 * s) := by
  rw [rbpS, ev_bin, ev_load, h32, ev_bin, ev_reg, hbp, ev_lit, shl4]
  rfl

end

end

end X86.Pilot.OSW
