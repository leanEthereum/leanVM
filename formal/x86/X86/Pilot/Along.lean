module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.Kernels_along
public meta import X86.Code.F.Kernels_along
public meta import X86.Sym

/-!
# Pilot: `keccak_gkr::kernels::along`, a Keccak position `k` columns along

`along(j, k) = 64 * ((lane % 5 + k) % 5 + 5 * (lane / 5)) + z`, `lane = j / 64`, `z = j % 64`
(`crates/verifier/src/keccak.rs`). The binary divides by 5 by multiplications by reciprocals, and adds `k` at 32 bits:
the link-time optimizer knows `k` from every call site, so the contract asks `k < 2 ^ 32 - 4`. One walk.
-/

namespace X86.Pilot.Along

open X86.Sym X86.Code.F.Kernels_along

@[expose] public section

def A0 : SState := init [8] [(.rsp, .ptr 0 0)]

sym_walk aA := run code jumps [] 0 A0

/-- The result, by its parts: the lane, its fifth, its residue, plus `k` at 32 bits and its residue, the row. -/
def laneS : Sym := .bin .shr .W64 (.reg .rdi) (.lit 6)
def qS : Sym := .bin .mulhi .W64 (.lit 3689348814741910324) laneS
def rS : Sym := .bin .sub .W32 laneS (.un .trunc .W32 (.bin .add .W64 qS (.bin .mul .W64 qS (.lit 4))))
def sS : Sym := .bin .add .W32 (.reg .rsi) rS
def q2S : Sym := .bin .shr .W64 (.bin .mul .W64 (.lit 3435973837) sS) (.lit 34)
def tS : Sym := .bin .sub .W32 sS (.un .trunc .W32 (.bin .add .W64 q2S (.bin .mul .W64 q2S (.lit 4))))
def q3S : Sym := .bin .shr .W64 (.bin .mulhi .W64 (.lit 14757395258967641293) (.reg .rdi)) (.lit 8)
def resS : Sym := .bin .or .W64 (.bin .shl .W64 (.bin .add .W64 tS (.bin .add .W64 q3S (.bin .mul .W64 q3S (.lit 4))))
  (.lit 6)) (.bin .and .W32 (.un .trunc .W32 (.reg .rdi)) (.lit 63))

theorem aA_ok : (aA.S0.reg .rax == some resS && aA.S0.reg .rsp == some (.ptr 0 8) && csOk aA.S0 &&
    aA.S0.mem == []) = true := by decide +kernel

/-- `along` as the Rust states it. -/
def along (j k : Nat) : Nat := 64 * ((j / 64 % 5 + k) % 5 + 5 * (j / 64 / 5)) + j % 64

def Pre (m : MachineData) : Prop :=
  (m.regs.get64 .rsi).toNat < 2 ^ 32 - 4 ∧ Mapped m.dmem (rspOf m) 8 ∧ NoWrap (rspOf m) 8

def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = BitVec.ofNat 64 (along (m.regs.get64 .rdi).toNat (m.regs.get64 .rsi).toNat) ∧
    m'.dmem = m.dmem ∧ Saved m m'

theorem mulhi_toNat (x y : BitVec 64) : (BinOp.apply .mulhi .W64 x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  simp only [BinOp.apply, low_W64, ext_W64, Width.bits, BitVec.unsigned]
  rw [BitVec.toNat_ofInt]
  have hx := x.isLt
  have hy := y.isLt
  have h1 : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hx hy
  rw [Int.shiftRight_eq_div_pow]
  have h2 : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul h1
  omega

/-- A 32-bit difference that does not wrap. -/
theorem sub32_apply (x y : BitVec 64) (h : y.toNat ≤ x.toNat) (h2 : x.toNat - y.toNat < 2 ^ 32) :
    (BinOp.apply .sub .W32 x (UnOp.apply .trunc .W32 y)).toNat = x.toNat - y.toNat := by
  simp only [BinOp.apply, UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_sub, Width.bits]
  omega

/-- A 32-bit sum that does not wrap. -/
theorem add32_apply (x y : BitVec 64) (h : x.toNat + y.toNat < 2 ^ 32) :
    (BinOp.apply .add .W32 x y).toNat = x.toNat + y.toNat := by
  simp only [BinOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_add, Width.bits]
  omega

/-- Five times a value: `x + 4 x`, not wrapping. -/
theorem five_apply (x : BitVec 64) (h : 5 * x.toNat < 2 ^ 64) :
    (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 4))).toNat = 5 * x.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- A shift right by a literal. -/
theorem shr_apply (x : BitVec 64) (n : Nat) (hs : shiftCount .W64 (BitVec.ofNat 64 n) = n) :
    (BinOp.apply .shr .W64 x (BitVec.ofNat 64 n)).toNat = x.toNat / 2 ^ n := by
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  rw [show x.ushiftRight n = x >>> n from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- The row's position: the sum shifted into place, the column in the low bits. -/
theorem place_apply (a j : BitVec 64) :
    (BinOp.apply .or .W64 (BinOp.apply .shl .W64 a (BitVec.ofNat 64 6))
      (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 j) (BitVec.ofNat 64 63))).toNat =
      a.toNat % 2 ^ 58 * 64 + j.toNat % 64 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 6) = 6 := rfl
  simp only [BinOp.apply, UnOp.apply, hs, low, ext, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits, Nat.shiftLeft_eq]
  rw [show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show a.toNat % 2 ^ 64 * 2 ^ 6 % 2 ^ 64 % 2 ^ 64 % 2 ^ 64 = (a.toNat % 2 ^ 58) <<< 6 by
      rw [Nat.shiftLeft_eq]; omega,
    show j.toNat % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 % 2 ^ 6 % 2 ^ 64 % 2 ^ 64 = j.toNat % 2 ^ 6 by omega,
    ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]
  have : j.toNat % 2 ^ 6 < 2 ^ 6 := Nat.mod_lt _ (by decide)
  omega

section
variable [Labels]

/-- **The value**: the result's parts, by their numbers. -/
theorem resS_eval (E : Env) (hk : (E.regs .rsi).toNat < 2 ^ 32 - 4) :
    resS.eval E = BitVec.ofNat 64 (along (E.regs .rdi).toNat (E.regs .rsi).toNat) := by
  have hj := (E.regs .rdi).isLt
  have hL : (laneS.eval E).toNat = (E.regs .rdi).toNat / 64 := shr_apply _ 6 rfl
  have hQ : (qS.eval E).toNat = (E.regs .rdi).toNat / 64 / 5 := by
    show (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 3689348814741910324) (laneS.eval E)).toNat = _
    rw [mulhi_toNat, hL, BitVec.toNat_ofNat]
    omega
  have hR : (rS.eval E).toNat = (E.regs .rdi).toNat / 64 % 5 := by
    show (BinOp.apply .sub .W32 (laneS.eval E) (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (qS.eval E)
      (BinOp.apply .mul .W64 (qS.eval E) (BitVec.ofNat 64 4))))).toNat = _
    rw [sub32_apply _ _ (by rw [five_apply _ (by omega), hQ, hL]; omega) (by rw [five_apply _ (by omega), hQ, hL]; omega),
      five_apply _ (by omega), hQ, hL]
    omega
  have hS : (sS.eval E).toNat = (E.regs .rsi).toNat + (E.regs .rdi).toNat / 64 % 5 := by
    show (BinOp.apply .add .W32 (E.regs .rsi) (rS.eval E)).toNat = _
    rw [add32_apply _ _ (by rw [hR]; omega), hR]
  have hQ2 : (q2S.eval E).toNat = ((E.regs .rsi).toNat + (E.regs .rdi).toNat / 64 % 5) / 5 := by
    show (BinOp.apply .shr .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 3435973837) (sS.eval E))
      (BitVec.ofNat 64 34)).toNat = _
    rw [shr_apply _ 34 rfl]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat, hS]
    generalize hSv : (E.regs .rsi).toNat + (E.regs .rdi).toNat / 64 % 5 = S at *
    have hS5 : S < 2 ^ 32 := by omega
    rw [show (3435973837 : Nat) % 2 ^ 64 = 3435973837 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  have hT : (tS.eval E).toNat = ((E.regs .rsi).toNat + (E.regs .rdi).toNat / 64 % 5) % 5 := by
    show (BinOp.apply .sub .W32 (sS.eval E) (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (q2S.eval E)
      (BinOp.apply .mul .W64 (q2S.eval E) (BitVec.ofNat 64 4))))).toNat = _
    rw [sub32_apply _ _ (by rw [five_apply _ (by omega), hQ2, hS]; omega) (by rw [five_apply _ (by omega), hQ2, hS]; omega),
      five_apply _ (by omega), hQ2, hS]
    omega
  have hQ3 : (q3S.eval E).toNat = (E.regs .rdi).toNat / 64 / 5 := by
    show (BinOp.apply .shr .W64 (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 14757395258967641293) (E.regs .rdi))
      (BitVec.ofNat 64 8)).toNat = _
    rw [shr_apply _ 8 rfl, mulhi_toNat, BitVec.toNat_ofNat]
    omega
  have hU : (BinOp.apply .add .W64 (q3S.eval E) (BinOp.apply .mul .W64 (q3S.eval E) (BitVec.ofNat 64 4))).toNat =
      5 * ((E.regs .rdi).toNat / 64 / 5) := by
    rw [five_apply _ (by omega), hQ3]
  have hsum : (BinOp.apply .add .W64 (tS.eval E) (BinOp.apply .add .W64 (q3S.eval E)
      (BinOp.apply .mul .W64 (q3S.eval E) (BitVec.ofNat 64 4)))).toNat =
      ((E.regs .rsi).toNat + (E.regs .rdi).toNat / 64 % 5) % 5 + 5 * ((E.regs .rdi).toNat / 64 / 5) := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add] at hU ⊢
    rw [hT, hU]
    omega
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .or .W64 (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (tS.eval E) (BinOp.apply .add .W64
    (q3S.eval E) (BinOp.apply .mul .W64 (q3S.eval E) (BitVec.ofNat 64 4)))) (BitVec.ofNat 64 6))
    (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (E.regs .rdi)) (BitVec.ofNat 64 63))).toNat = _
  rw [place_apply, hsum, BitVec.toNat_ofNat]
  unfold along
  omega

end

section
variable [Host]

/-- **The contract**: placed anywhere, `along` returns the position `k` columns along from `j`. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m ⟨hk, hmap, hnw⟩
  let E := Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E A0 m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hok := aA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hax, hsp⟩, hcs⟩, hmem⟩ := hok
  refine walk_then hp aA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hmem
  refine ⟨?_, ?_, (hm'.regs .rax _ hax).trans (resS_eval E hk), hd, hm'.calleeSaved hcs, hd ▸ Kept.refl _, hm'.df⟩
  · rw [hpc', show (Sym.load 0 0 8).eval E = E.load 0 0 8 from rfl, load_eq (r := 0) rfl hmap (by decide),
      BitVec.add_zero]
    rfl
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp,
      show (Sym.ptr 0 8).eval E = rspOf m + BitVec.ofNat 64 8 from eval_ptr rfl 8]

end

end

end X86.Pilot.Along
