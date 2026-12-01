module

public import X86.Pilot.ADRows5
public import X86.Pilot.ADRw
import all X86.Pilot.ADWalks
import all X86.Pilot.ADRw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the live rows' bounds and the division (360 to 378)

`bytecode_rows`: per slot `P = nW / 2^14` rows, the live ones `3 P..16 P`; the slice `table[3 P 1024..16 P 1024]` has
`13 P 1024` words, `13 P` rows of `low_eq.len() = 1024`. The walk `w360` (both traps refuted) to the division (`B377`),
the division (`B378`).
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

/-- The slice's mask keeps a power of two from `2^17` to `2^40`. -/
theorem mask_pow : ∀ v < 41, 17 ≤ v → 2 ^ v &&& 1152921504606715904 = 2 ^ v := by decide +kernel

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- Rows per slot, `nW / 2^14`. -/
def per (m : MachineData) : Nat := nW m / 2 ^ 14

/-- **The slots' numbers.** -/
theorem per_facts (hpre : Pre K Kc m) : nW m = 16384 * per m ∧ 8 ≤ per m ∧ per m ≤ 2 ^ 26 ∧
    nW m &&& 1152921504606715904 = nW m := by
  have hv17 := hpre.v17
  have hv40 := hpre.v40
  have hpw := hpre.pow2
  have e : nW m = 2 ^ 14 * 2 ^ (vars m - 14) := by rw [hpw, ← Nat.pow_add]; congr 1; omega
  have hp : per m = 2 ^ (vars m - 14) := by unfold per; rw [e, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨by rw [e, hp], ?_, ?_, by rw [hpw]; exact mask_pow _ (by omega) hv17⟩
  · rw [hp]; exact Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [hp]; exact Nat.pow_le_pow_right (by decide) (by omega)

omit [XHostV] [AllocModel] in
theorem shl10 (P : Nat) (h : P ≤ 2 ^ 26) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 P) (BitVec.ofNat 64 10) = BitVec.ofNat 64 (1024 * P) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 10) = 10 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : P < 2 ^ 64)]
  show P * 2 ^ 10 % 2 ^ 64 = 1024 * P % 2 ^ 64
  rw [Nat.mul_comm]

omit [XHostV] [AllocModel] in
/-- The slice's words and its start, as the walk computes them. -/
theorem e360 [Labels] (E : Env) {N P : Nat} (hN : N = 16384 * P) (hP : P ≤ 2 ^ 26)
    (hM : N &&& 1152921504606715904 = N) (h12 : E.regs .r12 = BitVec.ofNat 64 N)
    (hbp : E.regs .rbp = BitVec.ofNat 64 P) :
    (Sym.bin .and .W64 (.reg .r12) (.lit 1152921504606715904)).eval E = BitVec.ofNat 64 N ∧
    (Sym.bin .add .W64 (.bin .shl .W64 (.reg .rbp) (.lit 10))
      (.bin .mul .W64 (.bin .shl .W64 (.reg .rbp) (.lit 10)) (.lit 2))).eval E = BitVec.ofNat 64 (3072 * P) := by
  constructor
  · show BinOp.apply .and .W64 (E.regs .r12) (BitVec.ofNat 64 1152921504606715904) = _
    rw [h12]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : N < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 1152921504606715904 < 2 ^ 64), hM]
  · show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (E.regs .rbp) (BitVec.ofNat 64 10))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (E.regs .rbp) (BitVec.ofNat 64 10)) (BitVec.ofNat 64 2)) = _
    rw [hbp, shl10 P hP, mulN, addN]
    congr 1
    omega

/-- **At the division** (377): the slice's word count in RAX and R12, `low_eq.len()` in RCX, the slice's start in R15;
the closure's `width` (80) and the low `eq` slice (184). -/
structure B377 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 377)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs6 m) []
  le : vecV st.data.dmem (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1
  rw : vecV st.data.dmem (fa m 128) = List.replicate (nW m / 2 ^ 10) 0
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (13312 * per m)
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 1024
  rdx : st.data.regs.get64 .rdx = 0
  rdi : st.data.regs.get64 .rdi = ptrAt st.data.dmem (fa m 208)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (per m)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (13312 * per m)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (3072 * per m)
  ws : WordsAt st.data.dmem (G m) [(80, BitVec.ofNat 64 1024), (184, ptrAt st.data.dmem (fa m 208)),
    (192, BitVec.ofNat 64 1024)]

end

end

end X86.Pilot.ADRows
