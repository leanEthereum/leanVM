module

public import X86.Pilot.Memcpy
public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.Read
public meta import X86.Code.F.Read
public meta import X86.Sym

/-!
# Pilot: `lean_xmss::LayerSignature::read`, a signature decoded from a byte slice

`LayerSignature::read(rest)` (`crates/lean_xmss/src/scheme.rs`): the randomizer, the 58 chain values and the 16 path
nodes, 16 bytes each, taken from the front of `rest` (`take`, which panics past the end), `rest` advanced. The result
at RDI (the path at 0, the chain values at 256, the randomizer at 1184), the slice record `(ptr, len)` at RSI. The two
loops copy each chunk after a bounds check: their walks unroll, one trap leaf per check, refuted from `len ≥ 1200`
(`trapA`, `trapB`); `memcpy` moves the arrays into place.
-/

namespace X86.Pilot.LayerRead

open X86.Sym X86.Code.F.Read

@[expose] public section

def lenS : Sym := .load 1 8 8
/-- The first loop's count of chunks left, `k` turns in. -/
def chainA : Nat → Sym
  | 0 => .bin .shr .W64 (.bin .add .W64 lenS (.lit 18446744073709551600)) (.lit 4)
  | k + 1 => .bin .sub .W64 (chainA k) (.lit 1)
def trapA (k : Nat) : SBool := .cmp .ult .W64 (chainA k) (.lit 1)
def lenTrap : SBool := (SBool.cmp .ult .W64 lenS (.lit 15)).or (SBool.cmp .eq .W64 lenS (.lit 15))
/-- The second loop's length left, `k` turns in. -/
def remB : Nat → Sym
  | 0 => .bin .add .W64 (.lit 18446744073709551584) (.bin .sub .W64 lenS (.lit 928))
  | k + 1 => .bin .add .W64 (.lit 18446744073709551600) (remB k)
def trapB (k : Nat) : SBool :=
  (SBool.cmp .ult .W64 (.bin .add .W64 (remB k) (.lit 16)) (.lit 15)).or
    (SBool.cmp .eq .W64 (.bin .add .W64 (remB k) (.lit 16)) (.lit 15))

/-- The result (region 0), the slice record (region 1), the input (region 2, at the record's pointer), the frame
from the calls' return address up (region 3). -/
def SA : SState :=
  (init [1200, 16, 1200, 1912] [(.rdi, .ptr 0 0), (.rsi, .ptr 1 0), (.rsp, .ptr 3 1904)]).withAlias (.load 1 0 8) 2 0
/-- Back from the first `memcpy`. -/
def SB : SState := (init [1200, 16, 1200, 1912] [(.rbx, .ptr 0 0), (.r14, .ptr 1 0), (.r15, .ptr 2 0),
  (.rsp, .ptr 3 8), (.r13, .lit 928), (.r12, .load 1 8 8)]).withAlias (.load 1 0 8) 2 0
/-- Back from the second: the result, the input, the frame. -/
def SC : SState := init [1200, 1200, 1912] [(.rbx, .ptr 0 0), (.r15, .ptr 1 0), (.rsp, .ptr 2 8)]
def SD : SState := init [1912] [(.rsp, .ptr 0 8)]

def wA : Option (List Leaf) := run code jumps [] 0 SA
def wB : Option (List Leaf) := run code jumps [] 30 SB
sym_walk wC := run code jumps [] 53 SC
sym_walk wD := run code jumps [] 60 SD

def isTrapA (lf : Leaf) : Bool :=
  lf.stop == .stuck 68 && lf.conds.any fun c => c.2 && (c.1 == lenTrap || (List.range 59).any fun k => c.1 == trapA k)

def isCallA (lf : Leaf) : Bool :=
  lf.stop == .call "memcpy" 30 && lf.S.reg .rdi == some (.ptr 3 936) && lf.S.reg .rsi == some (.ptr 3 8) &&
    lf.S.reg .rdx == some (.lit 928) && lf.S.reg .rsp == some (.ptr 3 0) && lf.S.reg .rbx == some (.ptr 0 0) &&
    lf.S.reg .r12 == some lenS && lf.S.reg .r13 == some (.lit 928) && lf.S.reg .r14 == some (.ptr 1 0) &&
    lf.S.reg .r15 == some (.load 1 0 8) && lf.S.reg .rbp == some (.reg .rbp) &&
    (List.range 116).all (fun j => loadSym lf.S.mem 3 (8 + 8 * j) 8 == .load 2 (16 + 8 * j) 8) &&
    loadSym lf.S.mem 3 1864 8 == .reg .rbx && loadSym lf.S.mem 3 1872 8 == .reg .r12 &&
    loadSym lf.S.mem 3 1880 8 == .reg .r13 && loadSym lf.S.mem 3 1888 8 == .reg .r14 &&
    loadSym lf.S.mem 3 1896 8 == .reg .r15 && loadSym lf.S.mem 3 1904 8 == .load 3 1904 8 &&
    writesWithin lf.S [(3, 0, 936), (3, 1864, 1904)] && lf.S.regions == [1200, 16, 1200, 1912]

def okA : Bool := match wA with
  | some lv => lv.all fun lf => isTrapA lf || isCallA lf
  | none => false

theorem okA_ok : okA = true := by decide +kernel

def isTrapB (lf : Leaf) : Bool :=
  lf.stop == .stuck 68 && lf.conds.any fun c => c.2 && (List.range 16).any fun k => c.1 == trapB k

def isCallB (lf : Leaf) : Bool :=
  lf.stop == .call "memcpy" 53 && lf.S.reg .rdi == some (.ptr 0 0) && lf.S.reg .rsi == some (.ptr 3 8) &&
    lf.S.reg .rdx == some (.lit 256) && lf.S.reg .rsp == some (.ptr 3 0) && lf.S.reg .rbp == some (.reg .rbp) &&
    lf.S.reg .rbx == some (.ptr 0 0) && lf.S.reg .r15 == some (.ptr 2 0) &&
    loadSym lf.S.mem 1 0 8 == .ptr 2 1200 && loadSym lf.S.mem 1 8 8 == remB 15 &&
    (List.range 32).all (fun j => loadSym lf.S.mem 3 (8 + 8 * j) 8 == .load 2 (944 + 8 * j) 8) &&
    writesWithin lf.S [(1, 0, 16), (3, 0, 264)] && lf.S.regions == [1200, 16, 1200, 1912]

def okB : Bool := match wB with
  | some lv => lv.all fun lf => isTrapB lf || isCallB lf
  | none => false

theorem okB_ok : okB = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rdi == some (.ptr 0 256) && wC.S0.reg .rsi == some (.ptr 2 936) &&
    wC.S0.reg .rdx == some (.lit 928) && wC.S0.reg .rsp == some (.ptr 2 0) && wC.S0.reg .rbp == some (.reg .rbp) &&
    loadSym wC.S0.mem 0 1184 8 == .load 1 0 8 && loadSym wC.S0.mem 0 1192 8 == .load 1 8 8 &&
    writesWithin wC.S0 [(0, 1184, 1200), (2, 0, 8)] && wC.S0.regions == [1200, 1200, 1912]) = true := by
  decide +kernel

theorem wD_ok : (wD.S0.reg .rsp == some (.ptr 0 1912) && wD.S0.reg .rbx == some (.load 0 1864 8) &&
    wD.S0.reg .r12 == some (.load 0 1872 8) && wD.S0.reg .r13 == some (.load 0 1880 8) &&
    wD.S0.reg .r14 == some (.load 0 1888 8) && wD.S0.reg .r15 == some (.load 0 1896 8) &&
    wD.S0.reg .rbp == some (.reg .rbp) && wD.S0.mem == []) = true := by decide +kernel


theorem chainA_eval [Labels] (E : Env) (hl : 1200 ≤ (lenS.eval E).toNat) :
    ∀ k ≤ 58, (chainA k).eval E = BitVec.ofNat 64 (((lenS.eval E).toNat - 16) / 16 - k)
  | 0, _ => by
    have hx := (lenS.eval E).isLt
    show BinOp.apply .shr .W64 (BinOp.apply .add .W64 (lenS.eval E) (BitVec.ofNat 64 18446744073709551600))
      (BitVec.ofNat 64 4) = _
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [show ∀ y : BitVec 64, y.ushiftRight 4 = y >>> 4 from fun _ => rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Width.bits] at hx ⊢
    omega
  | k + 1, hk => by
    have ih := chainA_eval E hl k (by omega)
    show BinOp.apply .sub .W64 ((chainA k).eval E) (BitVec.ofNat 64 1) = _
    rw [ih]
    simp only [BinOp.apply, low_W64, ext_W64]
    have hx := (lenS.eval E).isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Width.bits] at hx ⊢
    omega

theorem trapA_false [Labels] (E : Env) (hl : 1200 ≤ (lenS.eval E).toNat) (k : Nat) (hk : k < 59) :
    (trapA k).eval E = false := by
  have hx := (lenS.eval E).isLt
  show CmpOp.apply .ult .W64 ((chainA k).eval E) (BitVec.ofNat 64 1) = false
  rw [chainA_eval E hl k (by omega)]
  simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
  simp only [Width.bits] at hx ⊢
  omega

theorem lenTrap_false [Labels] (E : Env) (hl : 1200 ≤ (lenS.eval E).toNat) : lenTrap.eval E = false := by
  show (CmpOp.apply .ult .W64 (lenS.eval E) (BitVec.ofNat 64 15) || CmpOp.apply .eq .W64 (lenS.eval E)
    (BitVec.ofNat 64 15)) = false
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  refine ⟨by simp only [BitVec.toNat_ofNat, Width.bits]; omega, fun h => ?_⟩
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem remB_eval [Labels] (E : Env) (hl : 1200 ≤ (lenS.eval E).toNat) :
    ∀ k ≤ 15, (remB k).eval E = BitVec.ofNat 64 ((lenS.eval E).toNat - 960 - 16 * k)
  | 0, _ => by
    have hx := (lenS.eval E).isLt
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (BinOp.apply .sub .W64 (lenS.eval E)
      (BitVec.ofNat 64 928)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Width.bits] at hx ⊢
    omega
  | k + 1, hk => by
    have ih := remB_eval E hl k (by omega)
    have hx := (lenS.eval E).isLt
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) ((remB k).eval E) = _
    rw [ih]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Width.bits] at hx ⊢
    omega

theorem trapB_false [Labels] (E : Env) (hl : 1200 ≤ (lenS.eval E).toNat) (k : Nat) (hk : k < 16) :
    (trapB k).eval E = false := by
  have hx := (lenS.eval E).isLt
  have hr : (Sym.bin .add .W64 (remB k) (.lit 16)).eval E = BitVec.ofNat 64 ((lenS.eval E).toNat - 944 - 16 * k) := by
    show BinOp.apply .add .W64 ((remB k).eval E) (BitVec.ofNat 64 16) = _
    rw [remB_eval E hl k (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Width.bits] at hx ⊢
    omega
  show (CmpOp.apply .ult .W64 ((Sym.bin .add .W64 (remB k) (.lit 16)).eval E) (BitVec.ofNat 64 15) ||
    CmpOp.apply .eq .W64 ((Sym.bin .add .W64 (remB k) (.lit 16)).eval E) (BitVec.ofNat 64 15)) = false
  rw [hr]
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  refine ⟨by simp only [BitVec.toNat_ofNat, Width.bits]; omega, fun h => ?_⟩
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

end

end X86.Pilot.LayerRead
