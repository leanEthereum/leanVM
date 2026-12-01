module

public import X86.Pilot.VecLanes
public import X86.Code.F.Mul_unreduced_f67eb49f
public meta import X86.Code.F.Mul_unreduced_f67eb49f
public meta import X86.Sym
public meta import X86.Sym.Facts

/-!
# Pilot: `lanes::x86::F128x8::mul_unreduced`, eight Karatsuba products

`F128x8::mul_unreduced(self, rhs) -> Acc8` (`crates/stable_prover/primitives/src/field/lanes/x86.rs`, `karatsuba`):
element `e` of each operand is `[c0, c1]` in a 128-bit lane; its unreduced product is `d0 = p0 + p1`,
`d1 = p01 + d0 + x p1` with `p0 = a0 b0`, `p1 = a1 b1`, `p01 = (a0 + a1)(b0 + b1)` carry-less (`karD0`, `karD1`).
`self` at RSI, `rhs` at RDX, the accumulator at RDI, all 32-byte aligned (`VMOVDQA`). One walk; each stored lane is
decided equal to a template whose lanes are evaluated once (`lane_simp`).
-/

namespace X86.Pilot.MulUnreduced

open X86.Sym X86.Code.F.Mul_unreduced_f67eb49f
open X86.Pilot.VecLanes

@[expose] public section

/-- `self` (region 0), `rhs` (1), the accumulator (2), the return address (3). -/
def S0 : SState := (((init [128, 128, 256, 8] [(.rsi, .ptr 0 0), (.rdx, .ptr 1 0), (.rdi, .ptr 2 0), (.rsp, .ptr 3 0)]).withAlign
  0 5).withAlign 1 5).withAlign 2 5

sym_walk wA := run code jumps [] 0 S0

/-- Four words from offset `o` of region `r`. -/
def ldq (r o : Nat) : VSym := .lanes4 (.load r o 8) (.load r (o + 8) 8) (.load r (o + 16) 8) (.load r (o + 24) 8)
def aR (r : Nat) : VSym := ldq 0 (32 * r)
def bR (r : Nat) : VSym := ldq 1 (32 * r)
def p0R (r : Nat) : VSym := .bin (.clmul 0) .W256 (aR r) (bR r)
def p1R (r : Nat) : VSym := .bin (.clmul 17) .W256 (aR r) (bR r)
/-- `x + swap(x)` as the binary forms it: the high qword in both halves, XORed in. -/
def sumR (x : VSym) : VSym := .bin .xor .W256 (.un (.shuffleDwords 238) .W256 x) x
def p01R (r : Nat) : VSym := .bin (.clmul 0) .W256 (sumR (aR r)) (sumR (bR r))
def d0R (r : Nat) : VSym := .bin .xor .W256 (p1R r) (p0R r)
def slR (r : Nat) : VSym := .un (.shlBytes 8) .W256 (.un (.shrq 63) .W256 (p1R r))
def adR (r : Nat) : VSym := .bin .addq .W256 (p1R r) (p1R r)
/-- `d1`, its XORs and OR in the order register 0 (`first`) or the others have them. -/
def d1R (first : Bool) (r : Nat) : VSym :=
  if first then .bin .xor .W256 (.bin .xor .W256 (p01R r) (d0R r)) (.bin .or .W256 (slR r) (adR r))
  else .bin .xor .W256 (.bin .or .W256 (adR r) (slR r)) (.bin .xor .W256 (p01R r) (d0R r))

/-- Word `j` of the accumulator: register `j / 8`, its `d0` or `d1`, lane `j % 4`. -/
def stT (j : Nat) : VSym :=
  .un .low .W256 (if j % 8 < 4 then d0R (j / 8) else d1R (j / 8 == 0) (j / 8))

theorem wA_st : (List.range 32).all (fun j => loadSym wA.S0.mem 2 (8 * j) 8 == .vlane (stT j) (j % 4)) = true := by
  decide +kernel

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 3 8) && csOk wA.S0 && writesWithin wA.S0 [(2, 0, 256)] &&
    wA.S0.regions == [128, 128, 256, 8]) = true := by decide +kernel

/-- The unreduced product's `y^0` coefficient: `p0 + p1`. -/
def karD0 (a0 a1 b0 b1 : BitVec 64) : BitVec 128 := BitVec.clmul a0 b0 ^^^ BitVec.clmul a1 b1
/-- Its `y^1` coefficient: `p01 + p0 + p1 + x p1`. -/
def karD1 (a0 a1 b0 b1 : BitVec 64) : BitVec 128 :=
  BitVec.clmul (a0 ^^^ a1) (b0 ^^^ b1) ^^^ karD0 a0 a1 b0 b1 ^^^ BitVec.clmul a1 b1 <<< 1
def kar (c : Nat) (a0 a1 b0 b1 : BitVec 64) : BitVec 128 := if c = 0 then karD0 a0 a1 b0 b1 else karD1 a0 a1 b0 b1

theorem lo_shl1 (x : BitVec 128) : (x <<< 1).extractLsb' 0 64 = x.extractLsb' 0 64 <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h : i < 1
  · simp [h]
  · simp only [h, decide_false, Bool.not_false, Bool.true_and, show i < 128 by omega, decide_true]
    simp [show i - 1 < 64 by omega]

theorem hi_shl1 (x : BitVec 128) :
    (x <<< 1).extractLsb' 64 64 = x.extractLsb' 64 64 <<< 1 ||| x.extractLsb' 0 64 >>> 63 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, hi,
    decide_true, Bool.true_and]
  by_cases h : i < 1
  · obtain rfl : i = 0 := by omega
    simp
  · simp only [h, decide_false, Bool.not_false, Bool.true_and, show 64 + i < 128 by omega, decide_true,
      show 64 + i - 1 = 64 + (i - 1) by omega, show i - 1 < 64 by omega]
    simp [show ¬(64 + i < 1) by omega, show ¬(63 + i < 64) by omega]

section
variable [Labels] (env : Env)

/-- Word `i` of four from offset `o` of region `r`. -/
def wd (rg o i : Nat) : BitVec 64 :=
  ([Sym.load rg o 8, .load rg (o + 8) 8, .load rg (o + 16) 8, .load rg (o + 24) 8].getD i (.lit 0)).eval env

/-- **A stored lane**: the coefficient's half, over the element's words. -/
theorem lane_ok (r c L q : Nat) (b : Bool) (hc : c < 2) (hL : L < 2) (hq : q < 2) :
    ((VSym.un .low .W256 (if c = 0 then d0R r else d1R b r)).eval env).extractLsb' (64 * (2 * L + q)) 64 =
      (kar c (wd env 0 (32 * r) (2 * L)) (wd env 0 (32 * r) (2 * L + 1)) (wd env 1 (32 * r) (2 * L))
        (wd env 1 (32 * r) (2 * L + 1))).extractLsb' (64 * q) 64 := by
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  · simp only [↓reduceIte, kar, karD0, d0R, p0R, p1R, aR, bR, ldq, VSym.eval, VBin.apply, VUn.apply]
    obtain rfl | rfl : L = 0 ∨ L = 1 := by omega
    all_goals obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    all_goals simp only [wd, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero, Nat.mul_one, Nat.add_zero,
      Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, BitVec.extractLsb'_xor]
    all_goals lane_simp
    all_goals ac_rfl
  · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, kar, karD1, karD0]
    have e : ∀ b' : Bool, (VSym.un .low .W256 (d1R b' r)).eval env = (VSym.un .low .W256 (d1R true r)).eval env := by
      intro b'
      cases b'
      · simp only [d1R, Bool.false_eq_true, ↓reduceIte, VSym.eval, VBin.apply, VUn.apply]
        congr 2
        rw [BitVec.xor_comm, BitVec.or_comm]
      · rfl
    rw [e b]
    simp only [d1R, ↓reduceIte, p01R, sumR, d0R, slR, adR, p0R, p1R, aR, bR, ldq, VSym.eval, VBin.apply, VUn.apply]
    obtain rfl | rfl : L = 0 ∨ L = 1 := by omega
    all_goals obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    all_goals simp only [wd, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero, Nat.mul_one, Nat.add_zero,
      Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, BitVec.extractLsb'_xor, lo_shl1, hi_shl1]
    all_goals lane_simp
    all_goals rw [BitVec.xor_comm (Sym.eval env (.load 0 _ 8)), BitVec.xor_comm (Sym.eval env (.load 1 _ 8))]
    all_goals ac_rfl

theorem wd_eq (rg o L h : Nat) (hL : L < 2) (hh : h < 2) : wd env rg o (2 * L + h) = env.load rg (o + 16 * L + 8 * h) 8 := by
  obtain rfl | rfl : L = 0 ∨ L = 1 := by omega
  all_goals obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
  all_goals rfl

theorem wd_eq0 (rg o L : Nat) (hL : L < 2) : wd env rg o (2 * L) = env.load rg (o + 16 * L + 8 * 0) 8 := by
  obtain rfl | rfl : L = 0 ∨ L = 1 := by omega
  all_goals rfl

end

def selfOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def rhsOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
/-- Word `h` of element `e` of `self` and of `rhs`: `[c0, c1]` at `16 e`. -/
def aW (m : MachineData) (e h : Nat) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 (16 * e + 8 * h))
def bW (m : MachineData) (e h : Nat) : BitVec 64 := word m.dmem (rhsOf m + BitVec.ofNat 64 (16 * e + 8 * h))

section
variable [XHostV]

/-- The precondition: the operands' 128 bytes each and the accumulator's 256, 32-byte aligned (`VMOVDQA`), and the
return address data memory, apart, not wrapping. -/
structure Pre (m : MachineData) : Prop where
  sMap : Mapped m.dmem (selfOf m) 128
  sNw : NoWrap (selfOf m) 128
  rMap : Mapped m.dmem (rhsOf m) 128
  rNw : NoWrap (rhsOf m) 128
  oMap : Mapped m.dmem (outOf m) 256
  oNw : NoWrap (outOf m) 256
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  sAl : (selfOf m).toNat % 32 = 0
  rAl : (rhsOf m).toNat % 32 = 0
  oAl : (outOf m).toNat % 32 = 0
  sR : Apart (selfOf m) 128 (rhsOf m) 128
  sO : Apart (selfOf m) 128 (outOf m) 256
  sK : Apart (selfOf m) 128 (rspOf m) 8
  rO : Apart (rhsOf m) 128 (outOf m) 256
  rK : Apart (rhsOf m) 128 (rspOf m) 8
  oK : Apart (outOf m) 256 (rspOf m) 8

/-- The postcondition: element `e`'s coefficient `c` (register `e / 2`'s `d_c`, its 128-bit lane `e % 2`) is the
Karatsuba product's, half `q` a word; only the accumulator written; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ e < 8, ∀ c < 2, ∀ q < 2, word m'.dmem (outOf m + BitVec.ofNat 64 (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q)) =
    (kar c (aW m e 0) (aW m e 1) (bW m e 0) (bW m e 1)).extractLsb' (64 * q) 64) ∧
  SameOutside m.dmem m'.dmem (InRange (outOf m) 256) ∧ Saved m m'

theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  let E := Env.ofMachine m [(selfOf m, 128), (rhsOf m, 128), (outOf m, 256), (rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hpre.rMap, hpre.rNw⟩, ⟨hpre.oMap, hpre.oNw⟩,
    ⟨hpre.kMap, hpre.kNw⟩, trivial⟩ (by simp [E, hpre.sR, hpre.sO, hpre.sK, hpre.rO, hpre.rK, hpre.oK])
  have hm : Match E S0 m := by
    have h0 : Match E (init [128, 128, 256, 8] [(.rsi, .ptr 0 0), (.rdx, .ptr 1 0), (.rdi, .ptr 2 0), (.rsp, .ptr 3 0)])
        m :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign ?_).withAlign ?_).withAlign ?_
    · rw [Env.base_eq (b := selfOf m) (n := 128) rfl]; exact hpre.sAl
    · rw [Env.base_eq (b := rhsOf m) (n := 128) rfl]; exact hpre.rAl
    · rw [Env.base_eq (b := outOf m) (n := 256) rfl]; exact hpre.oAl
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hsp, hcs⟩, hww⟩, hr⟩ := hok
  have hst := List.all_eq_true.mp wA_st
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 3) (sz := 8) rfl hpre.kMap (by decide) rfl hsp hpc'
  have hf : SameOutside m.dmem st'.data.dmem (InRange (outOf m) 256) := by
    have h := hm'.sameOutside_range hwf hww (r := 2) (sz := 256) (lo := 0) (hi := 256) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  refine ⟨hpcR, hspR, fun e he c hc q hq => ?_, hf, hm'.calleeSaved hcs, hm'.kept hwf, hm'.df⟩
  have hL : e % 2 < 2 := Nat.mod_lt _ (by decide)
  have hj := beq_iff_eq.mp (hst (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) (List.mem_range.mpr (by omega)))
  rw [show 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) = 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q by omega,
    show (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) % 4 = 2 * (e % 2) + q by omega] at hj
  have hT : stT (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) =
      .un .low .W256 (if c = 0 then d0R (e / 2) else d1R (e / 2 == 0) (e / 2)) := by
    unfold stT
    rw [show (8 * (e / 2) + 4 * c + 2 * (e % 2) + q) / 8 = e / 2 by omega]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · simp only [show (8 * (e / 2) + 4 * 0 + 2 * (e % 2) + q) % 8 < 4 by omega, ↓reduceIte]
    · simp only [show ¬(8 * (e / 2) + 4 * 1 + 2 * (e % 2) + q) % 8 < 4 by omega, ↓reduceIte,
        show (1 : Nat) ≠ 0 by decide]
  rw [hm'.word hwf (r := 2) (sz := 256) (o := 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q) (by rw [hr]; rfl) rfl
    (by omega), hj, hT, show ∀ (v : VSym) (i : Nat), (Sym.vlane v i).eval E = (v.eval E).extractLsb' (64 * i) 64 from
    fun _ _ => rfl, lane_ok E _ _ _ _ _ hc hL hq, wd_eq E _ _ _ _ hL (by decide), wd_eq E _ _ _ _ hL (by decide),
    wd_eq0 E _ _ _ hL, wd_eq0 E _ _ _ hL]
  unfold aW bW
  rw [load_eq (r := 0) rfl hpre.sMap (by omega), load_eq (r := 0) rfl hpre.sMap (by omega),
    load_eq (r := 1) rfl hpre.rMap (by omega), load_eq (r := 1) rfl hpre.rMap (by omega),
    show 32 * (e / 2) + 16 * (e % 2) + 8 * 0 = 16 * e + 8 * 0 by omega,
    show 32 * (e / 2) + 16 * (e % 2) + 8 * 1 = 16 * e + 8 * 1 by omega]

end

end

end X86.Pilot.MulUnreduced
