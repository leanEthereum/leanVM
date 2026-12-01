module

public import X86.Pilot.WhirCommitRest
public import X86.Pilot.WhirCommitPCWalks
public import X86.Pilot.WhirCommitKit

/-!
# `stable_pcs::whir::commit_words`: a turn of `standard`'s outer loop, the cuts

Step `i` of `AdditiveNttF64::standard`: `inv = s[i]^-1`, then for `t < dim - 1 - i` (`j = i + 1 + t`)
`rows[at + t] = s[j] * inv` and `s[j] *= s[j] + s[i]`, `at = rowAt dim i`. The inner loop's head (`I138 i t`, `t`
turns done) and the turn's end (`A187 i`, at `.LWhir_commit_words_41efdcb8_12`). `redY_eval`: the first product's reduction.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ReduceMap X86.Pilot.XmulXAt
open X86.Pilot.WhirCommitPCWalks

@[expose] public section

theorem vY_eval [Labels] (E : Env) (hi : Sym) : (vY hi).eval E = (vS hi).eval E := by
  simp only [vY, vS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  ac_rfl

theorem redY_eval [Labels] (E : Env) (a b : Sym) : (redY a b).eval E = mulF64 (a.eval E) (b.eval E) := by
  rw [← redT_eval]
  simp only [redY, redT, redX, Sym.eval, vY_eval]

/-! ## The rows' layout -/

theorem tri_succ (i : Nat) : (i + 1) * (i + 1 + 1) / 2 = i * (i + 1) / 2 + (i + 1) := by
  have : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) := by
    rw [Nat.mul_comm i (i + 1), Nat.mul_comm 2 (i + 1), ← Nat.mul_add]
  rw [this, Nat.add_mul_div_left _ _ (by decide)]

theorem tri2 (n : Nat) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri_succ, Nat.mul_add, ih, Nat.mul_comm n (n + 1), Nat.mul_comm 2 (n + 1), ← Nat.mul_add]

theorem tri_le {i dim : Nat} (h : i ≤ dim) : i * (i + 1) / 2 ≤ i * dim := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [tri_succ, Nat.succ_mul]
    have := ih (by omega)
    omega

theorem rowAt_succ {dim i : Nat} (h : i < dim) : rowAt dim (i + 1) = rowAt dim i + (dim - 1 - i) := by
  unfold rowAt
  rw [tri_succ, Nat.succ_mul]
  have := tri_le (Nat.le_of_lt h)
  omega

theorem rowAt_le {dim a : Nat} : ∀ b, a ≤ b → b ≤ dim → rowAt dim a ≤ rowAt dim b
  | 0, h, _ => by rw [show a = 0 by omega]; exact Nat.le_refl _
  | b + 1, h, hb => by
    rcases Nat.lt_or_ge a (b + 1) with h1 | h1
    · have := rowAt_le (dim := dim) (a := a) b (by omega) (by omega)
      have := rowAt_succ (dim := dim) (i := b) (by omega)
      omega
    · rw [show a = b + 1 by omega]; exact Nat.le_refl _

theorem rowAt_dim (dim : Nat) : rowAt dim dim = nRows dim := by
  rcases dim with _ | d
  · rfl
  · unfold rowAt nRows
    rw [tri_succ, show d + 1 - 1 = d by omega, Nat.mul_comm (d + 1) d, Nat.succ_mul d]
    have := tri2 d
    omega

theorem rowAt_mono {dim i : Nat} (h : i ≤ dim) : rowAt dim i ≤ nRows dim :=
  rowAt_dim dim ▸ rowAt_le dim h (Nat.le_refl _)

/-- The rows' words below `2^60`. -/
theorem nRows_lt {ld : Nat} (h : ld ≤ 63) : nRows ld < 2 ^ 11 := by
  unfold nRows
  have : ld * (ld - 1) ≤ 63 * 63 := Nat.mul_le_mul h (by omega)
  omega

/-- A block not data memory in `d0` misses a range that is. -/
theorem fresh_apart {d0 : DataMem} {a p : BitVec 64} {N n : Nat} (hm : Mapped d0 a N) (ha : NoWrap a N)
    (hf : ∀ i < n, d0.get? (p + BitVec.ofNat 64 i) = none) (hN : 0 < N) (hn : 0 < n) :
    p.toNat + n ≤ a.toNat ∨ a.toNat + N ≤ p.toNat := by
  unfold NoWrap at ha
  have := p.isLt
  refine Classical.byContradiction fun hc => ?_
  rcases Nat.lt_or_ge a.toNat p.toNat with h | h
  · have hx := hm (p.toNat - a.toNat) (by omega)
    have e : a + BitVec.ofNat 64 (p.toNat - a.toNat) = p + BitVec.ofNat 64 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    rw [e, hf 0 hn] at hx
    exact absurd hx (by decide)
  · have hx := hm 0 hN
    have e : a + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 (a.toNat - p.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    rw [e, hf _ (by omega)] at hx
    exact absurd hx (by decide)

/-- XMM0 holding a word, as `invV` evaluates. -/
def x0 (v : BitVec 64) : BitVec 512 := ((0#64 ++ 0#64) ++ (0#64 ++ v)).zeroExtend 512

section
variable [XHostV] [AllocModel]

/-- **The inner loop's head**: step `i`, `t` turns done. -/
structure I138 (SX k : Nat) (m : MachineData) (i t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 138)
  fx : Fx SX m st.data
  nf : NFix m st.data.dmem
  lt : i + 1 + t < (argsOf m).ld
  rsp : rspOf st.data = G m
  rp : fw m st.data.dmem 40 = fw m st.data.dmem 24
  rn : fw m st.data.dmem 104 = BitVec.ofNat 64 (nRows (argsOf m).ld)
  s : ∀ j < 63, fw m st.data.dmem (336 + 8 * j) =
    if j < i + 1 + t then sSt (argsOf m).ld (i + 1) j else sSt (argsOf m).ld i j
  rows : ∀ i' < i, RowsAt (argsOf m).ld st.data.dmem (fw m st.data.dmem 24) i'
  row : ∀ t' < t, word st.data.dmem (fw m st.data.dmem 24 + BitVec.ofNat 64 (8 * (rowAt (argsOf m).ld i + t'))) =
    rowW (argsOf m).ld i (i + 1 + t')
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 t
  rbx : st.data.regs.get64 .rbx = sSt (argsOf m).ld i i
  rcx : st.data.regs.get64 .rcx = fw m st.data.dmem 24 + BitVec.ofNat 64 (8 * rowAt (argsOf m).ld i)
  mm0 : st.data.zmms.get512 .mm0 = x0 (F64Inv.invM (sSt (argsOf m).ld i i))
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (i + 1)
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 (344 + 8 * i)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).ld - BitVec.ofNat 64 (2 + i)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 ((argsOf m).ld - 1 - i)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (rowAt (argsOf m).ld i)
  r10 : st.data.regs.get64 .r10 = BitVec.ofNat 64 (argsOf m).ld

/-- **Step `i` done**, at `.LWhir_commit_words_41efdcb8_12`. -/
structure A187 (SX k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 187)
  fx : Fx SX m st.data
  nf : NFix m st.data.dmem
  lt : i < (argsOf m).ld
  rsp : rspOf st.data = G m
  rp : fw m st.data.dmem 40 = fw m st.data.dmem 24
  rn : fw m st.data.dmem 104 = BitVec.ofNat 64 (nRows (argsOf m).ld)
  s : ∀ j < 63, fw m st.data.dmem (336 + 8 * j) = sSt (argsOf m).ld (i + 1) j
  rows : ∀ i' < i + 1, RowsAt (argsOf m).ld st.data.dmem (fw m st.data.dmem 24) i'
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (i + 1)
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 (344 + 8 * i)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).ld - BitVec.ofNat 64 (2 + i)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 ((argsOf m).ld - 1 - i)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (rowAt (argsOf m).ld (i + 1))
  r10 : st.data.regs.get64 .r10 = BitVec.ofNat 64 (argsOf m).ld

/-- The bounds the precondition gives. -/
theorem ld_le {SX : Nat} {m : MachineData} (hpre : Pre SX m) : (argsOf m).ld ≤ 56 ∧ 1 ≤ (argsOf m).lw := by
  have hb := hpre.bnd
  have h0 := hpre.rw0
  have h1 := hpre.rwl
  refine ⟨Classical.byContradiction fun hc => ?_, by omega⟩
  have : 2 ^ 57 ≤ 2 ^ (argsOf m).ld := Nat.pow_le_pow_right (by decide) (by omega)
  have : 64 * 2 ^ 57 ≤ 64 * (argsOf m).lw * 2 ^ (argsOf m).ld := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_trans this (Nat.le_mul_of_pos_left _ (by omega)))
  omega

end

end

end X86.Pilot.WhirCommit
