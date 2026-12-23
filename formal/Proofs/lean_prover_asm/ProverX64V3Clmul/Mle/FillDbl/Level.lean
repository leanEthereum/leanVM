module

public import ProverX64V3Clmul.Mle.FillDbl.BlockLoop
public import ProverX64V3Clmul.Mle.FillDbl.Tail
public import ProverX64V3Clmul.Mle.EqEval.Facts

/-!
# A level of `fill_eq_doubling` on x86-64

**`level_step`**: from the level loop's head (`.LBB758_3`, directive 27) with `LevelAt r m0 i i`
(`out[x] = eq(r[..i], x)` for `x < 2^i`), the machine reaches `.LBB758_2` (directive 22) with
`LevelAt r m0 i (i + 1)`. The head (`wHead`) checks the bounds and spills `r_i`; then a level of
`half = 2^i ≥ 4` runs the block loop (`block_loop`) and the empty tail (`wSkip`), and a level of
`half ∈ {1, 2}` its tail (`tailA_step`, `tailB_step`). Either way `out[..2 half]` is
`levelPartial old r_i half half`, which `ProverAsm.Mle.levelPartial_weights` makes
`eq(r[..i + 1], ·)`.
-/

namespace ProverX64V3Clmul.Mle.FillDbl

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Mle
  ProverX64V3Clmul.Field.MultilinearFillEqDoubling
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.Calib (frameEnv frame_noWrap)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverAsm.Runtime (WordAt addrOf)

@[expose] public section

/-- The callee-saved register pushed `j`-th from the top of the frame, at its offset `104 + 8 j`. -/
def savedAt : Nat → Reg64
  | 0 => .rbx | 1 => .r12 | 2 => .r13 | 3 => .r14 | 4 => .r15 | _ => .rbp

/-- At the level loop with `w` levels' entries written, the head of level `i` (`w = i`) or its end
(`w = i + 1`): the registers the loop keeps, the table, `out[x] = eq(r[..w], x)` for `x < 2^w`, the
callee-saved registers in the frame, memory as at the entry outside `out` and the frame. -/
structure LevelAt [Kraken.Labels] (r : List E) (m0 : MachineData) (i w : Nat) (d : MachineData) :
    Prop where
  rsp : reg d .rsp = stackBelow m0 152
  rdx : reg d .rdx = reg m0 .rdx
  rcx : reg d .rcx = reg m0 .rcx
  rdi : reg d .rdi = reg m0 .rdi + BitVec.ofNat 64 (24 * i)
  rax : reg d .rax = reg m0 .rdi + BitVec.ofNat 64 (24 * r.length)
  r10 : reg d .r10 = BitVec.ofNat 64 i
  r11 : reg d .r11 = 2#64
  rbx : reg d .rbx = 1#64
  r8 : reg d .r8 = BitVec.ofNat 64 maskR8
  tab : TableReg d.zmms
  vals : ∀ x < 2 ^ w,
    EAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 (24 * x)) (eqWeight (r.take w) x)
  same : ∀ p, ¬ InRange (reg m0 .rdx) (24 * 2 ^ r.length) p →
    ¬ InRange (stackBelow m0 152) 152 p → d.dmem.get? p = m0.dmem.get? p
  saved : ∀ j < 6, WordAt d.dmem (stackBelow m0 152 + BitVec.ofNat 64 (104 + 8 * j)) 8
    (reg m0 (savedAt j)).toNat
  kept : Kept m0.dmem d.dmem

end

public section

/-! ## Arithmetic -/

theorem shiftCount_ofNat {i : Nat} (hi : i < 64) : shiftCount .W64 (BitVec.ofNat 64 i) = i := by
  unfold shiftCount shiftMask
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hi]

/-- `c << i` of a small `c` that does not overflow. -/
theorem shl_ofNat {c i : Nat} (hi : i < 64) (h : c * 2 ^ i < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 i) = BitVec.ofNat 64 (c * 2 ^ i) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_ofNat hi]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show c < 2 ^ 64 from lt_of_le_of_lt (Nat.le_mul_of_pos_right c
      (Nat.two_pow_pos i)) h)]

theorem shr2_ofNat {c : Nat} (h : c < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 2) = BitVec.ofNat 64 (c / 4) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_ofNat (show 2 < 64 by omega)]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 c >>> 2).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show c / 4 < 2 ^ 64 by omega)]

/-- `out`'s length bounds `n`: `24 · 2^n` bytes fit. -/
theorem length_lt {n : Nat} {O : BitVec 64} (h : NoWrap O (24 * 2 ^ n)) : n < 60 := by
  unfold NoWrap at h
  by_contra hc
  have : 2 ^ 60 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- An address in the `n` bytes from `a` is not in the `m` bytes from `b` apart from them. -/
theorem not_inRange_of_apart {a b p : BitVec 64} {n m : Nat} (hap : Apart a n b m)
    (hnwb : NoWrap b m) (hp : a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + n) : ¬ InRange b m p := by
  rw [inRange_iff hnwb]
  unfold Apart at hap
  omega

theorem inRange_mono {a p : BitVec 64} {n m : Nat} (h : InRange a n p) (hnm : n ≤ m) :
    InRange a m p := by
  unfold InRange at *
  omega

/-- The bytes of an entry `x < N` of an array at `O` of `N` entries. -/
theorem entry_byte {O : BitVec 64} {N x t : Nat} (hnw : NoWrap O (24 * N)) (hx : x < N)
    (ht : t < 24) : O.toNat ≤ (O + BitVec.ofNat 64 (24 * x + t)).toNat ∧
      (O + BitVec.ofNat 64 (24 * x + t)).toNat < O.toNat + 24 * N := by
  unfold NoWrap at hnw
  rw [toNat_add_ofNat (by omega)]
  omega

/-- `r[..i + 1]` is `r[..i]` and `r_i`. -/
theorem take_succ_eq {r : List E} {i : Nat} (hi : i < r.length) :
    r.take (i + 1) = r.take i ++ [r[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

end

@[expose] public section

/-- At `.LBB758_2` after level `i`, as the level's two paths leave it, before `LevelAt`: the
registers, the table, `out[..2 half]` the level's (`levelPartial`), memory as at the head `d27`
outside `out[..2 half]` and the head's spills. -/
structure LevelEnd [Kraken.Labels] (r : List E) (m0 : MachineData) (i : Nat) (d27 d : MachineData) :
    Prop where
  regs : ∀ q ∈ [Reg64.rsp, .rdx, .rcx, .rdi, .rax, .r10, .r11, .rbx, .r8], reg d q = reg d27 q
  tab : TableReg d.zmms
  part : ∀ x < 2 * 2 ^ i, EAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 (24 * x))
    (levelPartial (eqWeight (r.take i)) (r[i]?.getD 0) (2 ^ i) (2 ^ i) x)
  same : ∀ p, ¬ InRange (reg m0 .rdx) (48 * 2 ^ i) p → ¬ InRange (stackBelow m0 152) 96 p →
    d.dmem.get? p = d27.dmem.get? p
  kept : Kept d27.dmem d.dmem

end

public section

variable [Kraken.Labels] {r : List E} {m0 : MachineData}

/-- **A level's end is the next level's state.** -/
theorem LevelEnd.levelAt (hpre : FillDblPre r m0) {i : Nat} (hi : i < r.length) {d27 d : MachineData}
    (hL : LevelAt r m0 i i d27) (hE : LevelEnd r m0 i d27 d) : LevelAt r m0 i (i + 1) d := by
  have hn := length_lt hpre.nwO
  have h2 : 2 * 2 ^ i ≤ 2 ^ r.length := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) hi
  have hreg : ∀ q ∈ [Reg64.rsp, .rdx, .rcx, .rdi, .rax, .r10, .r11, .rbx, .r8], reg d q = reg d27 q :=
    hE.regs
  refine ⟨(hreg .rsp (by simp)).trans hL.rsp, (hreg .rdx (by simp)).trans hL.rdx,
    (hreg .rcx (by simp)).trans hL.rcx, (hreg .rdi (by simp)).trans hL.rdi,
    (hreg .rax (by simp)).trans hL.rax, (hreg .r10 (by simp)).trans hL.r10,
    (hreg .r11 (by simp)).trans hL.r11, (hreg .rbx (by simp)).trans hL.rbx,
    (hreg .r8 (by simp)).trans hL.r8, hE.tab, fun x hx ↦ ?_, fun p hO hF ↦ ?_, fun j hj ↦ ?_,
    fun p hp ↦ hE.kept p (hL.kept p hp)⟩
  · have hw := levelPartial_weights (eqWeight (r.take i)) (r[i]?.getD 0) 1 (r.take i)
      (fun x _ ↦ (one_mul _).symm) x (by
        rw [List.length_append, List.length_take, Nat.min_eq_left hi.le, List.length_singleton]
        exact hx)
    have ht : r.take (i + 1) = r.take i ++ [r[i]?.getD 0] := by
      rw [take_succ_eq hi, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [List.length_take, Nat.min_eq_left hi.le, one_mul, ← ht] at hw
    rw [← hw]
    exact hE.part x (by rwa [pow_succ'] at hx)
  · rw [hE.same p (fun h ↦ hO (inRange_mono h (by omega))) (fun h ↦ hF (inRange_mono h (by omega)))]
    exact hL.same p hO hF
  · refine (hL.saved j hj).of_agree fun t ht ↦ hE.same _ (fun h ↦ ?_) ?_
    · rw [addr_ofNat_add] at h
      have hap := hpre.apOF
      have hnwF := frame_noWrap hpre.stack
      refine not_inRange_of_apart (Or.symm hap) hpre.nwO ?_ (inRange_mono h (by omega))
      unfold NoWrap at hnwF
      rw [toNat_add_ofNat (by omega)]
      omega
    · rw [addr_ofNat_add, inRange_iff (by have := frame_noWrap hpre.stack; unfold NoWrap at *; omega)]
      have hnwF := frame_noWrap hpre.stack
      unfold NoWrap at hnwF
      rw [toNat_add_ofNat (by omega)]
      omega

end

end ProverX64V3Clmul.Mle.FillDbl
