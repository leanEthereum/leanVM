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


def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
/-- The slice record `(ptr, len)`, its pointer and length. -/
def slOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def inOf (m : MachineData) : BitVec 64 := word m.dmem (slOf m)
def lenOf (m : MachineData) : Nat := (word m.dmem (slOf m + BitVec.ofNat 64 8)).toNat

/-- The stack the function and its callees use: 1944 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 1944
/-- The frame from the calls' return address up. -/
def Fr (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 40

section
variable [Host]

/-- The precondition: at least 1200 bytes left; the result, the slice record, the input and the stack data memory,
apart, not wrapping; the stack aligned and DF clear, as at a call. -/
structure Pre (m : MachineData) : Prop where
  len : 1200 ≤ lenOf m
  oMap : Mapped m.dmem (outOf m) 1200
  oNw : NoWrap (outOf m) 1200
  lMap : Mapped m.dmem (slOf m) 16
  lNw : NoWrap (slOf m) 16
  iMap : Mapped m.dmem (inOf m) 1200
  iNw : NoWrap (inOf m) 1200
  sp : 1944 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 1952
  fNw : NoWrap (F m) 1952
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  ol : Apart (outOf m) 1200 (slOf m) 16
  oi : Apart (outOf m) 1200 (inOf m) 1200
  oF : Apart (outOf m) 1200 (F m) 1952
  li : Apart (slOf m) 16 (inOf m) 1200
  lF : Apart (slOf m) 16 (F m) 1952
  iF : Apart (inOf m) 1200 (F m) 1952

/-- The postcondition: the path, the chain values and the randomizer the input's chunks; the slice advanced by 1200
bytes; every other byte as it was but the result, the slice record and the stack; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ j < 32, word m'.dmem (outOf m + BitVec.ofNat 64 (8 * j)) = word m.dmem (inOf m + BitVec.ofNat 64 (944 + 8 * j))) ∧
  (∀ j < 116, word m'.dmem (outOf m + BitVec.ofNat 64 (256 + 8 * j)) =
    word m.dmem (inOf m + BitVec.ofNat 64 (16 + 8 * j))) ∧
  (∀ j < 2, word m'.dmem (outOf m + BitVec.ofNat 64 (1184 + 8 * j)) = word m.dmem (inOf m + BitVec.ofNat 64 (8 * j))) ∧
  word m'.dmem (slOf m) = inOf m + BitVec.ofNat 64 1200 ∧
  word m'.dmem (slOf m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (lenOf m - 1200) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) 1200 p ∨ InRange (slOf m) 16 p ∨ InRange (F m) 1944 p) ∧
  Saved m m'

omit [Host] in
theorem fr_nat {m : MachineData} (hpre : Pre m) :
    (Fr m).toNat = (rspOf m).toNat - 1904 ∧ (F m).toNat = (rspOf m).toNat - 1944 ∧
    Fr m + BitVec.ofNat 64 1904 = rspOf m := by
  have f0 := hpre.fNw
  have hsp := hpre.sp
  unfold NoWrap at f0
  have hF : (F m).toNat = (rspOf m).toNat - 1944 := by
    unfold F
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  refine ⟨?_, hF, ?_⟩
  · unfold Fr; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · unfold Fr; rw [← add_ofNat_add]; exact BitVec.sub_add_cancel _ _

/-- At the first `memcpy`'s entry: the chain values copied to the frame. -/
structure AtM1 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Labels.label "memcpy"
  ret : retOf st.data = Host.addrOf (k + 30)
  rsp : rspOf st.data = Fr m
  rdi : st.data.regs.get64 .rdi = Fr m + BitVec.ofNat 64 936
  rsi : st.data.regs.get64 .rsi = Fr m + BitVec.ofNat 64 8
  rdx : st.data.regs.get64 .rdx = 928
  rbx : st.data.regs.get64 .rbx = outOf m
  r12 : st.data.regs.get64 .r12 = word m.dmem (slOf m + BitVec.ofNat 64 8)
  r13 : st.data.regs.get64 .r13 = 928
  r14 : st.data.regs.get64 .r14 = slOf m
  r15 : st.data.regs.get64 .r15 = inOf m
  rbp : st.data.regs.get64 .rbp = m.regs.get64 .rbp
  loc : ∀ j < 116, word st.data.dmem (Fr m + BitVec.ofNat 64 (8 + 8 * j)) =
    word m.dmem (inOf m + BitVec.ofNat 64 (16 + 8 * j))
  slots : ∀ p ∈ ([(.rbx, 1864), (.r12, 1872), (.r13, 1880), (.r14, 1888), (.r15, 1896)] : List (Reg64 × Nat)),
    word st.data.dmem (Fr m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1
  retS : word st.data.dmem (Fr m + BitVec.ofNat 64 1904) = word m.dmem (rspOf m)
  frame : SameOutside m.dmem st.data.dmem (InRange (Fr m) 1904)
  kptm : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

theorem toM1 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {R : MachineState → Prop}
    (cont : ∀ st1, AtM1 k m st1 → Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hFr, hF, hR⟩ := fr_nat hpre
  have o0 := hpre.oNw
  have l0 := hpre.lNw
  have i0 := hpre.iNw
  have f0 := hpre.fNw
  have ol := hpre.ol
  have oi := hpre.oi
  have oF := hpre.oF
  have li := hpre.li
  have lF := hpre.lF
  have iF := hpre.iF
  have hsp := hpre.sp
  unfold NoWrap at o0 l0 i0 f0
  unfold Apart at ol oi oF li lF iF
  have hmFr : Mapped m.dmem (Fr m) 1912 := hpre.fMap.shift (o := 40) (by omega)
  have hnFr : NoWrap (Fr m) 1912 := hpre.fNw.shift (o := 40) (by omega) (by omega)
  let EA := Env.ofMachine m [(outOf m, 1200), (slOf m, 16), (inOf m, 1200), (Fr m, 1912)] (fun _ => 0)
    (Host.addrOf (k + 30)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.lMap, hpre.lNw⟩, ⟨hpre.iMap, hpre.iNw⟩, ⟨hmFr, hnFr⟩,
    trivial⟩ (by simp only [EA, Env.ofMachine_regions]; unfold Apart; simp; omega)
  have hl0 : (Sym.load 1 0 8).eval EA = inOf m := (load_eq (r := 1) rfl hpre.lMap (by decide)).trans
    (by rw [BitVec.add_zero]; rfl)
  have hm : Match EA SA m := by
    have h0 : Match EA (init [1200, 16, 1200, 1912] [(.rdi, .ptr 0 0), (.rsi, .ptr 1 0), (.rsp, .ptr 3 1904)]) m :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, hR.symm.trans (eval_ptr rfl 1904).symm, trivial⟩
        trivial trivial trivial
    refine h0.withAlias ?_
    show (Sym.load 1 0 8).eval EA = EA.base 2 + BitVec.ofInt 64 0
    rw [hl0, Env.base_eq (b := inOf m) (n := 1200) rfl]
    exact (BitVec.add_zero _).symm
  have hlen : 1200 ≤ (lenS.eval EA).toNat :=
    (show lenS.eval EA = word m.dmem (slOf m + BitVec.ofNat 64 8) from load_eq (r := 1) rfl hpre.lMap (by decide)) ▸
      hpre.len
  have hok := okA_ok
  unfold okA at hok
  split at hok
  next lv hlv =>
    have hall := List.all_eq_true.mp hok
    refine walk_cases hp hlv hwf (fun lf hlf => ?_) rfl hm fun lf hlf st1 ⟨hm1, hc, hpc1⟩ => ?_
    · have h1 := hall lf hlf
      simp only [isTrapA, isCallA, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨h, -⟩ | h
      · rw [h]; trivial
      · rw [h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1]
        rfl
    · have h1 := hall lf hlf
      rcases Bool.or_eq_true _ _ ▸ h1 with ht | hcall
      · exfalso
        simp only [isTrapA, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at ht
        obtain ⟨-, c, hcm, hc2, hc1⟩ := ht
        have hv := CondsOk.of_mem hc hcm
        rw [hc2] at hv
        simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at hc1
        rcases hc1 with h | ⟨j, hj, h⟩
        · rw [h, lenTrap_false EA hlen] at hv; exact absurd hv (by decide)
        · rw [h, trapA_false EA hlen j hj] at hv; exact absurd hv (by decide)
      · simp only [isCallA, Bool.and_eq_true, beq_iff_eq] at hcall
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstop, hdi⟩, hsi⟩, hdx⟩, hsp1⟩, hbx⟩, h12⟩, h13⟩, h14⟩, h15⟩, hbp⟩, hloc⟩, s1⟩, s2⟩,
          s3⟩, s4⟩, s5⟩, sR⟩, hww⟩, hr⟩ := hcall
        rw [hstop] at hpc1
        have hpc1' : st1.pc = Labels.label "memcpy" ∧ retOf st1.data = Host.addrOf (k + 30) := hpc1
        apply cont
        have hw3 : ∀ o, o + 8 ≤ 1912 → word st1.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym lf.S.mem 3 o 8).eval EA :=
          fun o ho => hm1.word hwf (r := 3) (by rw [hr]; rfl) rfl ho
        have hf := hm1.sameOutside_range hwf hww (r := 3) (sz := 1912) (lo := 0) (hi := 1904) rfl (hnFr.mono (by omega))
          (by decide)
        simp only [BitVec.add_zero, Nat.sub_zero] at hf
        refine ⟨hpc1'.1, hpc1'.2, (hm1.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
          (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 936), (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 8),
          hm1.regs .rdx _ hdx, (hm1.regs .rbx _ hbx).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
          (hm1.regs .r12 _ h12).trans (load_eq (r := 1) rfl hpre.lMap (by decide)), hm1.regs .r13 _ h13,
          (hm1.regs .r14 _ h14).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), (hm1.regs .r15 _ h15).trans hl0,
          hm1.regs .rbp _ hbp, fun j hj => ?_, fun p hp => ?_, ?_, hf, hm1.kept hwf, hm1.df⟩
        · rw [hw3 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hloc j (List.mem_range.mpr hj))]
          exact load_eq (r := 2) rfl hpre.iMap (by omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · rw [hw3 _ (by decide), s1]; rfl
          · rw [hw3 _ (by decide), s2]; rfl
          · rw [hw3 _ (by decide), s3]; rfl
          · rw [hw3 _ (by decide), s4]; rfl
          · rw [hw3 _ (by decide), s5]; rfl
        · rw [hw3 _ (by decide), sR, ← hR]
          exact load_eq (r := 3) rfl hmFr (by decide)
  next => exact absurd hok Bool.false_ne_true


def slotL : List (Reg64 × Nat) := [(.rbx, 1864), (.r12, 1872), (.r13, 1880), (.r14, 1888), (.r15, 1896)]

/-- Back from the first `memcpy`: the chain values at 936 in the frame. -/
structure At30 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 30)
  rsp : rspOf st.data = Fr m + BitVec.ofNat 64 8
  rbx : st.data.regs.get64 .rbx = outOf m
  r12 : st.data.regs.get64 .r12 = word m.dmem (slOf m + BitVec.ofNat 64 8)
  r13 : st.data.regs.get64 .r13 = 928
  r14 : st.data.regs.get64 .r14 = slOf m
  r15 : st.data.regs.get64 .r15 = inOf m
  rbp : st.data.regs.get64 .rbp = m.regs.get64 .rbp
  cv : ∀ j < 116, word st.data.dmem (Fr m + BitVec.ofNat 64 (936 + 8 * j)) =
    word m.dmem (inOf m + BitVec.ofNat 64 (16 + 8 * j))
  slots : ∀ p ∈ slotL, word st.data.dmem (Fr m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1
  retS : word st.data.dmem (Fr m + BitVec.ofNat 64 1904) = word m.dmem (rspOf m)
  frame : SameOutside m.dmem st.data.dmem (InRange (F m) 1944)
  kptm : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

theorem m1Pre {k : Nat} {m : MachineData} (hpre : Pre m) {st1 : MachineState} (h : AtM1 k m st1) :
    Memcpy.Pre st1.data := by
  obtain ⟨hFr, hF, hR⟩ := fr_nat hpre
  have f0 := hpre.fNw
  have hsp := hpre.sp
  have hal := hpre.al
  unfold NoWrap at f0
  have hn : Memcpy.len st1.data = 928 := by unfold Memcpy.len reg; rw [h.rdx]; rfl
  have hz : Memcpy.zone st1.data = F m := by
    unfold Memcpy.zone; rw [h.rsp]; unfold Fr; exact BitVec.add_sub_cancel _ _
  have hd : Memcpy.dst st1.data = Fr m + BitVec.ofNat 64 936 := h.rdi
  have hs : Memcpy.src st1.data = Fr m + BitVec.ofNat 64 8 := h.rsi
  have hmFr : Mapped m.dmem (Fr m) 1912 := hpre.fMap.shift (o := 40) (by omega)
  have hnFr : NoWrap (Fr m) 1912 := hpre.fNw.shift (o := 40) (by omega) (by omega)
  have hnF : NoWrap (F m) 48 := hpre.fNw.mono (by omega)
  unfold NoWrap at hnFr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hn, hz, hd, hs]
  · exact (hmFr.shift (by omega)).of_kept h.kptm
  · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · exact (hmFr.shift (by omega)).of_kept h.kptm
  · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
  · exact (hpre.fMap.mono (by omega)).of_kept h.kptm
  · exact hnF
  · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [h.rsp]; omega
  · exact h.df.trans hpre.df


theorem at30_of {k : Nat} {m : MachineData} (hpre : Pre m) {st1 st2 : MachineState} (h : AtM1 k m st1)
    (hpc2 : st2.pc = Host.addrOf (k + 30)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hQ : Memcpy.Post st1.data st2.data) : At30 k m st2 := by
  obtain ⟨hFr, hF, hR⟩ := fr_nat hpre
  have f0 := hpre.fNw
  have hsp := hpre.sp
  unfold NoWrap at f0
  have hn : Memcpy.len st1.data = 928 := by unfold Memcpy.len reg; rw [h.rdx]; rfl
  have hz : Memcpy.zone st1.data = F m := by
    unfold Memcpy.zone; rw [h.rsp]; unfold Fr; exact BitVec.add_sub_cancel _ _
  have hd : Memcpy.dst st1.data = Fr m + BitVec.ofNat 64 936 := h.rdi
  have hs : Memcpy.src st1.data = Fr m + BitVec.ofNat 64 8 := h.rsi
  have hmFr : Mapped m.dmem (Fr m) 1912 := hpre.fMap.shift (o := 40) (by omega)
  obtain ⟨hbytes, _, hfC, hsvC⟩ := hQ
  simp only [hn, hz, hd, hs] at hbytes hfC
  have hk2 : Kept m.dmem st2.data.dmem := h.kptm.trans hsvC.2.1
  have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := hsvC.1
  refine ⟨hpc2, hsp2.trans (by rw [h.rsp]), (hcs .rbx rfl).trans h.rbx, (hcs .r12 rfl).trans h.r12,
    (hcs .r13 rfl).trans h.r13, (hcs .r14 rfl).trans h.r14, (hcs .r15 rfl).trans h.r15, (hcs .rbp rfl).trans h.rbp,
    fun j hj => ?_, fun p hp => ?_, ?_, ?_, hk2, hsvC.2.2.trans h.df⟩
  · rw [add_ofNat_add, word_of_bytesOf hbytes ((hmFr.shift (by omega)).of_kept h.kptm) ((hmFr.shift (by omega)).of_kept hk2)
      (by omega), ← add_ofNat_add]
    exact h.loc j hj
  · have hp' := hp
    simp only [slotL, List.mem_cons, List.not_mem_nil, or_false] at hp'
    have ho : 1864 ≤ p.2 ∧ p.2 + 8 ≤ 1904 := by rcases hp' with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hfC.word fun i hi => by range_omega]
    exact h.slots p hp
  · rw [hfC.word fun i hi => by range_omega]
    exact h.retS
  · refine (h.frame.trans hfC).mono fun p hp => ?_
    rcases hp with hp | hp | hp
    · exact (show InRange (F m + BitVec.ofNat 64 40) 1904 p from hp).widen (by omega) (hpre.fNw.mono (by omega)) (by omega)
    · rw [show Fr m + BitVec.ofNat 64 936 = F m + BitVec.ofNat 64 976 by unfold Fr; rw [← add_ofNat_add]] at hp
      exact hp.widen (by omega) (hpre.fNw.mono (by omega)) (by omega)
    · exact hp.mono (by omega)

theorem m1Step (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {k : Nat} {m : MachineData} (hpre : Pre m)
    (st1 : MachineState) (h : AtM1 k m st1) {R : MachineState → Prop}
    (cont : ∀ st2, At30 k m st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st1 :=
  call_leaf (env := Env.ofMachine st1.data [] (fun _ => 0) 0) (k := k) (i := 30) ⟨h.pc, h.ret⟩ hmc (m1Pre hpre h)
    fun st2 hpc2 hsp2 hQ => cont st2 (at30_of hpre h hpc2 hsp2 hQ)


/-- At the second `memcpy`'s entry: the path copied to the frame, the slice advanced. -/
structure AtM2 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Labels.label "memcpy"
  ret : retOf st.data = Host.addrOf (k + 53)
  rsp : rspOf st.data = Fr m
  rdi : st.data.regs.get64 .rdi = outOf m
  rsi : st.data.regs.get64 .rsi = Fr m + BitVec.ofNat 64 8
  rdx : st.data.regs.get64 .rdx = 256
  rbx : st.data.regs.get64 .rbx = outOf m
  r15 : st.data.regs.get64 .r15 = inOf m
  rbp : st.data.regs.get64 .rbp = m.regs.get64 .rbp
  path : ∀ j < 32, word st.data.dmem (Fr m + BitVec.ofNat 64 (8 + 8 * j)) =
    word m.dmem (inOf m + BitVec.ofNat 64 (944 + 8 * j))
  cv : ∀ j < 116, word st.data.dmem (Fr m + BitVec.ofNat 64 (936 + 8 * j)) =
    word m.dmem (inOf m + BitVec.ofNat 64 (16 + 8 * j))
  sl0 : word st.data.dmem (slOf m) = inOf m + BitVec.ofNat 64 1200
  sl8 : word st.data.dmem (slOf m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (lenOf m - 1200)
  slots : ∀ p ∈ slotL, word st.data.dmem (Fr m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1
  retS : word st.data.dmem (Fr m + BitVec.ofNat 64 1904) = word m.dmem (rspOf m)
  frame : SameOutside m.dmem st.data.dmem (fun p => InRange (slOf m) 16 p ∨ InRange (F m) 1944 p)
  kptm : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

theorem toM2 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st2 : MachineState) (h : At30 k m st2)
    {R : MachineState → Prop} (cont : ∀ st3, AtM2 k m st3 → Eventually (step1 Host.exe) R st3) :
    Eventually (step1 Host.exe) R st2 := by
  obtain ⟨hFr, hF, hR⟩ := fr_nat hpre
  have o0 := hpre.oNw
  have l0 := hpre.lNw
  have i0 := hpre.iNw
  have f0 := hpre.fNw
  have ol := hpre.ol
  have oi := hpre.oi
  have oF := hpre.oF
  have li := hpre.li
  have lF := hpre.lF
  have iF := hpre.iF
  have hsp := hpre.sp
  unfold NoWrap at o0 l0 i0 f0
  unfold Apart at ol oi oF li lF iF
  have hk := h.kptm
  have hmFr : Mapped m.dmem (Fr m) 1912 := hpre.fMap.shift (o := 40) (by omega)
  have hnFr : NoWrap (Fr m) 1912 := hpre.fNw.shift (o := 40) (by omega) (by omega)
  have hst : ∀ a : BitVec 64, (∀ i < 8, ¬InRange (F m) 1944 (a + BitVec.ofNat 64 i)) →
      word st2.data.dmem a = word m.dmem a := fun a ha => h.frame.word ha
  let EB := Env.ofMachine st2.data [(outOf m, 1200), (slOf m, 16), (inOf m, 1200), (Fr m, 1912)] (fun _ => 0)
    (Host.addrOf (k + 53)).toBitVec
  have hwf : EB.WF := Env.wf_of ⟨⟨hpre.oMap.of_kept hk, hpre.oNw⟩, ⟨hpre.lMap.of_kept hk, hpre.lNw⟩,
    ⟨hpre.iMap.of_kept hk, hpre.iNw⟩, ⟨hmFr.of_kept hk, hnFr⟩, trivial⟩
    (by simp only [EB, Env.ofMachine_regions]; unfold Apart; simp; omega)
  have hl0 : (Sym.load 1 0 8).eval EB = inOf m := (load_eq (r := 1) rfl (hpre.lMap.of_kept hk) (by decide)).trans
    (by rw [BitVec.add_zero]; exact hst _ fun i hi => by range_omega)
  have hl8 : lenS.eval EB = word m.dmem (slOf m + BitVec.ofNat 64 8) :=
    (load_eq (r := 1) rfl (hpre.lMap.of_kept hk) (by decide)).trans (hst _ fun i hi => by range_omega)
  have hm : Match EB SB st2.data := by
    have h0 : Match EB (init [1200, 16, 1200, 1912] [(.rbx, .ptr 0 0), (.r14, .ptr 1 0), (.r15, .ptr 2 0),
        (.rsp, .ptr 3 8), (.r13, .lit 928), (.r12, .load 1 8 8)]) st2.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨h.rbx.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        h.r14.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        h.r15.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, h.rsp.trans (eval_ptr rfl 8).symm, h.r13,
        h.r12.trans hl8.symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show (Sym.load 1 0 8).eval EB = EB.base 2 + BitVec.ofInt 64 0
    rw [hl0, Env.base_eq (b := inOf m) (n := 1200) rfl]
    exact (BitVec.add_zero _).symm
  have hlen : 1200 ≤ (lenS.eval EB).toNat := hl8 ▸ hpre.len
  have hok := okB_ok
  unfold okB at hok
  split at hok
  next lv hlv =>
    have hall := List.all_eq_true.mp hok
    refine walk_cases hp hlv hwf (fun lf hlf => ?_) h.pc hm fun lf hlf st3 ⟨hm3, hc, hpc3⟩ => ?_
    · have h1 := hall lf hlf
      simp only [isTrapB, isCallB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨h, -⟩ | h
      · rw [h]; trivial
      · rw [h.1.1.1.1.1.1.1.1.1.1.1.1]
        rfl
    · have h1 := hall lf hlf
      rcases Bool.or_eq_true _ _ ▸ h1 with ht | hcall
      · exfalso
        simp only [isTrapB, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at ht
        obtain ⟨-, c, hcm, hc2, hc1⟩ := ht
        have hv := CondsOk.of_mem hc hcm
        rw [hc2] at hv
        simp only [List.mem_range] at hc1
        obtain ⟨j, hj, hcj⟩ := hc1
        rw [hcj, trapB_false EB hlen j hj] at hv
        exact absurd hv (by decide)
      · simp only [isCallB, Bool.and_eq_true, beq_iff_eq] at hcall
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstop, hdi⟩, hsi⟩, hdx⟩, hsp3⟩, hbp⟩, hbx⟩, h15⟩, hs0⟩, hs8⟩, hpath⟩, hww⟩, hr⟩ := hcall
        rw [hstop] at hpc3
        have hpc3' : st3.pc = Labels.label "memcpy" ∧ retOf st3.data = Host.addrOf (k + 53) := hpc3
        apply cont
        have hw3 : ∀ o, o + 8 ≤ 1912 → word st3.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym lf.S.mem 3 o 8).eval EB :=
          fun o ho => hm3.word hwf (r := 3) (by rw [hr]; rfl) rfl ho
        have hw1 : ∀ o, o + 8 ≤ 16 → word st3.data.dmem (slOf m + BitVec.ofNat 64 o) = (loadSym lf.S.mem 1 o 8).eval EB :=
          fun o ho => hm3.word hwf (r := 1) (by rw [hr]; rfl) rfl ho
        have hf : SameOutside st2.data.dmem st3.data.dmem (fun q => InRange (slOf m) 16 q ∨ InRange (Fr m) 264 q) :=
          (hm3.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · simp only [EB, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Prod.mk.injEq] at hbq
              obtain ⟨rfl, rfl⟩ := hbq
              dsimp only at h1 h2
              exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
            · simp only [EB, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Prod.mk.injEq] at hbq
              obtain ⟨rfl, rfl⟩ := hbq
              dsimp only at h1 h2
              exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
        refine ⟨hpc3'.1, hpc3'.2, (hm3.regs .rsp _ hsp3).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
          (hm3.regs .rdi _ hdi).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), (hm3.regs .rsi _ hsi).trans
          (eval_ptr rfl 8), hm3.regs .rdx _ hdx, (hm3.regs .rbx _ hbx).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
          (hm3.regs .r15 _ h15).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), (hm3.regs .rbp _ hbp).trans h.rbp,
          fun j hj => ?_, fun j hj => ?_, ?_, ?_, fun p hp => ?_, ?_, ?_, hk.trans (hm3.kept hwf), hm3.df.trans h.df⟩
        · rw [hw3 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hpath j (List.mem_range.mpr hj)),
            show (Sym.load 2 (944 + 8 * j) 8).eval EB = word st2.data.dmem (inOf m + BitVec.ofNat 64 (944 + 8 * j)) from
              load_eq (r := 2) rfl (hpre.iMap.of_kept hk) (by omega), hst _ fun i hi => by range_omega]
        · rw [hf.word fun i hi => by range_omega]; exact h.cv j hj
        · rw [show slOf m = slOf m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hw1 0 (by decide), hs0]
          exact eval_ptr (env := EB) (r := 2) (b := inOf m) (sz := 1200) rfl 1200
        · rw [hw1 8 (by decide), hs8, remB_eval EB hlen 15 (by decide), hl8]
          unfold lenOf
          rw [show ∀ x : Nat, x - 960 - 16 * 15 = x - 1200 from fun x => by omega]
        · have hp' := hp
          simp only [slotL, List.mem_cons, List.not_mem_nil, or_false] at hp'
          have ho : 1864 ≤ p.2 ∧ p.2 + 8 ≤ 1904 := by rcases hp' with rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hf.word fun i hi => by range_omega]; exact h.slots p hp
        · rw [hf.word fun i hi => by range_omega]; exact h.retS
        · refine (h.frame.trans hf).mono fun p hp => ?_
          rcases hp with hp | hp | hp
          · exact .inr hp
          · exact .inl hp
          · exact .inr ((show InRange (F m + BitVec.ofNat 64 40) 264 p from hp).widen (by omega)
              (hpre.fNw.mono (by omega)) (by omega))
  next => exact absurd hok Bool.false_ne_true


/-- Back from the second `memcpy`: the path in place. -/
structure At53 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 53)
  rsp : rspOf st.data = Fr m + BitVec.ofNat 64 8
  rbx : st.data.regs.get64 .rbx = outOf m
  r15 : st.data.regs.get64 .r15 = inOf m
  rbp : st.data.regs.get64 .rbp = m.regs.get64 .rbp
  path : ∀ j < 32, word st.data.dmem (outOf m + BitVec.ofNat 64 (8 * j)) =
    word m.dmem (inOf m + BitVec.ofNat 64 (944 + 8 * j))
  cv : ∀ j < 116, word st.data.dmem (Fr m + BitVec.ofNat 64 (936 + 8 * j)) =
    word m.dmem (inOf m + BitVec.ofNat 64 (16 + 8 * j))
  sl0 : word st.data.dmem (slOf m) = inOf m + BitVec.ofNat 64 1200
  sl8 : word st.data.dmem (slOf m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (lenOf m - 1200)
  slots : ∀ p ∈ slotL, word st.data.dmem (Fr m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1
  retS : word st.data.dmem (Fr m + BitVec.ofNat 64 1904) = word m.dmem (rspOf m)
  frame : SameOutside m.dmem st.data.dmem (fun p => InRange (outOf m) 1200 p ∨ InRange (slOf m) 16 p ∨
    InRange (F m) 1944 p)
  kptm : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

theorem m2Pre {k : Nat} {m : MachineData} (hpre : Pre m) {st3 : MachineState} (h : AtM2 k m st3) :
    Memcpy.Pre st3.data := by
  obtain ⟨hFr, hF, hR⟩ := fr_nat hpre
  have o0 := hpre.oNw
  have f0 := hpre.fNw
  have oF := hpre.oF
  have hsp := hpre.sp
  have hal := hpre.al
  unfold NoWrap at o0 f0
  unfold Apart at oF
  have hn : Memcpy.len st3.data = 256 := by unfold Memcpy.len reg; rw [h.rdx]; rfl
  have hz : Memcpy.zone st3.data = F m := by
    unfold Memcpy.zone; rw [h.rsp]; unfold Fr; exact BitVec.add_sub_cancel _ _
  have hd : Memcpy.dst st3.data = outOf m := h.rdi
  have hs : Memcpy.src st3.data = Fr m + BitVec.ofNat 64 8 := h.rsi
  have hmFr : Mapped m.dmem (Fr m) 1912 := hpre.fMap.shift (o := 40) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hn, hz, hd, hs]
  · exact (hpre.oMap.mono (by omega)).of_kept h.kptm
  · exact hpre.oNw.mono (by omega)
  · exact (hmFr.shift (by omega)).of_kept h.kptm
  · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · exact (hpre.fMap.mono (by omega)).of_kept h.kptm
  · exact hpre.fNw.mono (by omega)
  · unfold Apart; omega
  · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [h.rsp]; omega
  · exact h.df.trans hpre.df

theorem at53_of {k : Nat} {m : MachineData} (hpre : Pre m) {st3 st4 : MachineState} (h : AtM2 k m st3)
    (hpc4 : st4.pc = Host.addrOf (k + 53)) (hsp4 : rspOf st4.data = rspOf st3.data + 8#64)
    (hQ : Memcpy.Post st3.data st4.data) : At53 k m st4 := by
  obtain ⟨hFr, hF, hR⟩ := fr_nat hpre
  have o0 := hpre.oNw
  have l0 := hpre.lNw
  have f0 := hpre.fNw
  have ol := hpre.ol
  have oF := hpre.oF
  have lF := hpre.lF
  have hsp := hpre.sp
  unfold NoWrap at o0 l0 f0
  unfold Apart at ol oF lF
  have hn : Memcpy.len st3.data = 256 := by unfold Memcpy.len reg; rw [h.rdx]; rfl
  have hz : Memcpy.zone st3.data = F m := by
    unfold Memcpy.zone; rw [h.rsp]; unfold Fr; exact BitVec.add_sub_cancel _ _
  have hd : Memcpy.dst st3.data = outOf m := h.rdi
  have hs : Memcpy.src st3.data = Fr m + BitVec.ofNat 64 8 := h.rsi
  have hmFr : Mapped m.dmem (Fr m) 1912 := hpre.fMap.shift (o := 40) (by omega)
  obtain ⟨hbytes, _, hfC, hsvC⟩ := hQ
  simp only [hn, hz, hd, hs] at hbytes hfC
  have hk4 : Kept m.dmem st4.data.dmem := h.kptm.trans hsvC.2.1
  have hcs : ∀ q, calleeSaved q = true → st4.data.regs.get64 q = st3.data.regs.get64 q := hsvC.1
  refine ⟨hpc4, hsp4.trans (by rw [h.rsp]), (hcs .rbx rfl).trans h.rbx, (hcs .r15 rfl).trans h.r15,
    (hcs .rbp rfl).trans h.rbp, fun j hj => ?_, fun j hj => ?_, ?_, ?_, fun p hp => ?_, ?_, ?_, hk4,
    hsvC.2.2.trans h.df⟩
  · rw [word_of_bytesOf hbytes ((hmFr.shift (by omega)).of_kept h.kptm) ((hpre.oMap.mono (by omega)).of_kept hk4)
      (by omega), ← add_ofNat_add]
    exact h.path j hj
  · rw [hfC.word fun i hi => by range_omega]; exact h.cv j hj
  · rw [hfC.word fun i hi => by range_omega]; exact h.sl0
  · rw [hfC.word fun i hi => by range_omega]; exact h.sl8
  · have hp' := hp
    simp only [slotL, List.mem_cons, List.not_mem_nil, or_false] at hp'
    have ho : 1864 ≤ p.2 ∧ p.2 + 8 ≤ 1904 := by rcases hp' with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hfC.word fun i hi => by range_omega]; exact h.slots p hp
  · rw [hfC.word fun i hi => by range_omega]; exact h.retS
  · refine (h.frame.trans hfC).mono fun p hp => ?_
    rcases hp with (hp | hp) | (hp | hp)
    · exact .inr (.inl hp)
    · exact .inr (.inr hp)
    · exact .inl (hp.mono (by omega))
    · exact .inr (.inr (hp.mono (by omega)))

theorem m2Step (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {k : Nat} {m : MachineData} (hpre : Pre m)
    (st3 : MachineState) (h : AtM2 k m st3) {R : MachineState → Prop}
    (cont : ∀ st4, At53 k m st4 → Eventually (step1 Host.exe) R st4) : Eventually (step1 Host.exe) R st3 :=
  call_leaf (env := Env.ofMachine st3.data [] (fun _ => 0) 0) (k := k) (i := 53) ⟨h.pc, h.ret⟩ hmc (m2Pre hpre h)
    fun st4 hpc4 hsp4 hQ => cont st4 (at53_of hpre h hpc4 hsp4 hQ)


/-- At the third `memcpy`'s entry: the randomizer in place. -/
structure AtM3 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Labels.label "memcpy"
  ret : retOf st.data = Host.addrOf (k + 60)
  rsp : rspOf st.data = Fr m
  rdi : st.data.regs.get64 .rdi = outOf m + BitVec.ofNat 64 256
  rsi : st.data.regs.get64 .rsi = Fr m + BitVec.ofNat 64 936
  rdx : st.data.regs.get64 .rdx = 928
  rbp : st.data.regs.get64 .rbp = m.regs.get64 .rbp
  path : ∀ j < 32, word st.data.dmem (outOf m + BitVec.ofNat 64 (8 * j)) =
    word m.dmem (inOf m + BitVec.ofNat 64 (944 + 8 * j))
  rand : ∀ j < 2, word st.data.dmem (outOf m + BitVec.ofNat 64 (1184 + 8 * j)) =
    word m.dmem (inOf m + BitVec.ofNat 64 (8 * j))
  cv : ∀ j < 116, word st.data.dmem (Fr m + BitVec.ofNat 64 (936 + 8 * j)) =
    word m.dmem (inOf m + BitVec.ofNat 64 (16 + 8 * j))
  sl0 : word st.data.dmem (slOf m) = inOf m + BitVec.ofNat 64 1200
  sl8 : word st.data.dmem (slOf m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (lenOf m - 1200)
  slots : ∀ p ∈ slotL, word st.data.dmem (Fr m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1
  retS : word st.data.dmem (Fr m + BitVec.ofNat 64 1904) = word m.dmem (rspOf m)
  frame : SameOutside m.dmem st.data.dmem (fun p => InRange (outOf m) 1200 p ∨ InRange (slOf m) 16 p ∨
    InRange (F m) 1944 p)
  kptm : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

theorem toM3 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st4 : MachineState) (h : At53 k m st4)
    {R : MachineState → Prop} (cont : ∀ st5, AtM3 k m st5 → Eventually (step1 Host.exe) R st5) :
    Eventually (step1 Host.exe) R st4 := by
  obtain ⟨hFr, hF, hR⟩ := fr_nat hpre
  have o0 := hpre.oNw
  have l0 := hpre.lNw
  have i0 := hpre.iNw
  have f0 := hpre.fNw
  have ol := hpre.ol
  have oi := hpre.oi
  have oF := hpre.oF
  have li := hpre.li
  have lF := hpre.lF
  have iF := hpre.iF
  have hsp := hpre.sp
  unfold NoWrap at o0 l0 i0 f0
  unfold Apart at ol oi oF li lF iF
  have hk := h.kptm
  have hmFr : Mapped m.dmem (Fr m) 1912 := hpre.fMap.shift (o := 40) (by omega)
  have hnFr : NoWrap (Fr m) 1912 := hpre.fNw.shift (o := 40) (by omega) (by omega)
  let EC := Env.ofMachine st4.data [(outOf m, 1200), (inOf m, 1200), (Fr m, 1912)] (fun _ => 0)
    (Host.addrOf (k + 60)).toBitVec
  have hwf : EC.WF := Env.wf_of ⟨⟨hpre.oMap.of_kept hk, hpre.oNw⟩, ⟨hpre.iMap.of_kept hk, hpre.iNw⟩,
    ⟨hmFr.of_kept hk, hnFr⟩, trivial⟩ (by simp only [EC, Env.ofMachine_regions]; unfold Apart; simp; omega)
  have hm : Match EC SC st4.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨h.rbx.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      h.r15.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, h.rsp.trans (eval_ptr rfl 8).symm, trivial⟩
      trivial trivial trivial
  have hok := wC_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp5⟩, hbp⟩, hr0⟩, hr1⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wC hwf (by walk_ret) h.pc hm ⟨fun st5 hh => ?_, trivial⟩
  obtain ⟨hm5, _, hpc5⟩ := hh
  have hpc5' : st5.pc = Labels.label "memcpy" ∧ retOf st5.data = Host.addrOf (k + 60) := hpc5
  apply cont
  have hw0 : ∀ o, o + 8 ≤ 1200 → word st5.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym wC.S0.mem 0 o 8).eval EC :=
    fun o ho => hm5.word hwf (r := 0) (by rw [hr]; rfl) rfl ho
  have hf : SameOutside st4.data.dmem st5.data.dmem
      (fun q => InRange (outOf m + BitVec.ofNat 64 1184) 16 q ∨ InRange (Fr m) 8 q) :=
    (hm5.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [EC, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        dsimp only at h1 h2
        exact .inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
      · simp only [EC, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        dsimp only at h1 h2
        exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  have hin : ∀ o, o + 8 ≤ 1200 → (Sym.load 1 o 8).eval EC = word m.dmem (inOf m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 1) rfl (hpre.iMap.of_kept hk) ho).trans (h.frame.word fun i hi => by range_omega)
  refine ⟨hpc5'.1, hpc5'.2, (hm5.regs .rsp _ hsp5).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
    (hm5.regs .rdi _ hdi).trans (eval_ptr rfl 256), (hm5.regs .rsi _ hsi).trans (eval_ptr rfl 936),
    hm5.regs .rdx _ hdx, (hm5.regs .rbp _ hbp).trans h.rbp, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    ?_, ?_, fun p hp => ?_, ?_, ?_, hk.trans (hm5.kept hwf), hm5.df.trans h.df⟩
  · rw [hf.word fun i hi => by range_omega]; exact h.path j hj
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [hw0 _ (by decide), hr0, hin 0 (by decide)]
    · rw [hw0 _ (by decide), hr1, hin 8 (by decide)]
  · rw [hf.word fun i hi => by range_omega]; exact h.cv j hj
  · rw [hf.word fun i hi => by range_omega]; exact h.sl0
  · rw [hf.word fun i hi => by range_omega]; exact h.sl8
  · have hp' := hp
    simp only [slotL, List.mem_cons, List.not_mem_nil, or_false] at hp'
    have ho : 1864 ≤ p.2 ∧ p.2 + 8 ≤ 1904 := by rcases hp' with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hf.word fun i hi => by range_omega]; exact h.slots p hp
  · rw [hf.word fun i hi => by range_omega]; exact h.retS
  · refine (h.frame.trans hf).mono fun p hp => ?_
    rcases hp with hp | (hp | hp)
    · exact hp
    · exact .inl (hp.widen (by omega) hpre.oNw (by omega))
    · exact .inr (.inr ((show InRange (F m + BitVec.ofNat 64 40) 8 p from hp).widen (by omega)
        (hpre.fNw.mono (by omega)) (by omega)))


/-- Back from the third `memcpy`: the result in place. -/
structure At60 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 60)
  rsp : rspOf st.data = Fr m + BitVec.ofNat 64 8
  rbp : st.data.regs.get64 .rbp = m.regs.get64 .rbp
  path : ∀ j < 32, word st.data.dmem (outOf m + BitVec.ofNat 64 (8 * j)) =
    word m.dmem (inOf m + BitVec.ofNat 64 (944 + 8 * j))
  cvo : ∀ j < 116, word st.data.dmem (outOf m + BitVec.ofNat 64 (256 + 8 * j)) =
    word m.dmem (inOf m + BitVec.ofNat 64 (16 + 8 * j))
  rand : ∀ j < 2, word st.data.dmem (outOf m + BitVec.ofNat 64 (1184 + 8 * j)) =
    word m.dmem (inOf m + BitVec.ofNat 64 (8 * j))
  sl0 : word st.data.dmem (slOf m) = inOf m + BitVec.ofNat 64 1200
  sl8 : word st.data.dmem (slOf m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (lenOf m - 1200)
  slots : ∀ p ∈ slotL, word st.data.dmem (Fr m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1
  retS : word st.data.dmem (Fr m + BitVec.ofNat 64 1904) = word m.dmem (rspOf m)
  frame : SameOutside m.dmem st.data.dmem (fun p => InRange (outOf m) 1200 p ∨ InRange (slOf m) 16 p ∨
    InRange (F m) 1944 p)
  kptm : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

theorem m3Pre {k : Nat} {m : MachineData} (hpre : Pre m) {st5 : MachineState} (h : AtM3 k m st5) :
    Memcpy.Pre st5.data := by
  obtain ⟨hFr, hF, hR⟩ := fr_nat hpre
  have o0 := hpre.oNw
  have f0 := hpre.fNw
  have oF := hpre.oF
  have hsp := hpre.sp
  have hal := hpre.al
  unfold NoWrap at o0 f0
  unfold Apart at oF
  have hn : Memcpy.len st5.data = 928 := by unfold Memcpy.len reg; rw [h.rdx]; rfl
  have hz : Memcpy.zone st5.data = F m := by
    unfold Memcpy.zone; rw [h.rsp]; unfold Fr; exact BitVec.add_sub_cancel _ _
  have hd : Memcpy.dst st5.data = outOf m + BitVec.ofNat 64 256 := h.rdi
  have hs : Memcpy.src st5.data = Fr m + BitVec.ofNat 64 936 := h.rsi
  have hmFr : Mapped m.dmem (Fr m) 1912 := hpre.fMap.shift (o := 40) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hn, hz, hd, hs]
  · exact (hpre.oMap.shift (by omega)).of_kept h.kptm
  · exact hpre.oNw.shift (by omega) (by omega)
  · exact (hmFr.shift (by omega)).of_kept h.kptm
  · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
  · exact (hpre.fMap.mono (by omega)).of_kept h.kptm
  · exact hpre.fNw.mono (by omega)
  · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [h.rsp]; omega
  · exact h.df.trans hpre.df

theorem at60_of {k : Nat} {m : MachineData} (hpre : Pre m) {st5 st6 : MachineState} (h : AtM3 k m st5)
    (hpc6 : st6.pc = Host.addrOf (k + 60)) (hsp6 : rspOf st6.data = rspOf st5.data + 8#64)
    (hQ : Memcpy.Post st5.data st6.data) : At60 k m st6 := by
  obtain ⟨hFr, hF, hR⟩ := fr_nat hpre
  have o0 := hpre.oNw
  have l0 := hpre.lNw
  have f0 := hpre.fNw
  have ol := hpre.ol
  have oF := hpre.oF
  have lF := hpre.lF
  have hsp := hpre.sp
  unfold NoWrap at o0 l0 f0
  unfold Apart at ol oF lF
  have hn : Memcpy.len st5.data = 928 := by unfold Memcpy.len reg; rw [h.rdx]; rfl
  have hz : Memcpy.zone st5.data = F m := by
    unfold Memcpy.zone; rw [h.rsp]; unfold Fr; exact BitVec.add_sub_cancel _ _
  have hd : Memcpy.dst st5.data = outOf m + BitVec.ofNat 64 256 := h.rdi
  have hs : Memcpy.src st5.data = Fr m + BitVec.ofNat 64 936 := h.rsi
  have hmFr : Mapped m.dmem (Fr m) 1912 := hpre.fMap.shift (o := 40) (by omega)
  obtain ⟨hbytes, _, hfC, hsvC⟩ := hQ
  simp only [hn, hz, hd, hs] at hbytes hfC
  have hk6 : Kept m.dmem st6.data.dmem := h.kptm.trans hsvC.2.1
  refine ⟨hpc6, hsp6.trans (by rw [h.rsp]), (hsvC.1 .rbp rfl).trans h.rbp, fun j hj => ?_, fun j hj => ?_,
    fun j hj => ?_, ?_, ?_, fun p hp => ?_, ?_, ?_, hk6, hsvC.2.2.trans h.df⟩
  · rw [hfC.word fun i hi => by range_omega]; exact h.path j hj
  · rw [add_ofNat_add, word_of_bytesOf hbytes ((hmFr.shift (by omega)).of_kept h.kptm)
      ((hpre.oMap.shift (by omega)).of_kept hk6) (by omega), ← add_ofNat_add]
    exact h.cv j hj
  · rw [hfC.word fun i hi => by range_omega]; exact h.rand j hj
  · rw [hfC.word fun i hi => by range_omega]; exact h.sl0
  · rw [hfC.word fun i hi => by range_omega]; exact h.sl8
  · have hp' := hp
    simp only [slotL, List.mem_cons, List.not_mem_nil, or_false] at hp'
    have ho : 1864 ≤ p.2 ∧ p.2 + 8 ≤ 1904 := by rcases hp' with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hfC.word fun i hi => by range_omega]; exact h.slots p hp
  · rw [hfC.word fun i hi => by range_omega]; exact h.retS
  · refine (h.frame.trans hfC).mono fun p hp => ?_
    rcases hp with hp | (hp | hp)
    · exact hp
    · exact .inl (hp.widen (by omega) hpre.oNw (by omega))
    · exact .inr (.inr (hp.mono (by omega)))

theorem m3Step (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {k : Nat} {m : MachineData} (hpre : Pre m)
    (st5 : MachineState) (h : AtM3 k m st5) : Eventually (step1 Host.exe) (At60 k m) st5 :=
  call_leaf (env := Env.ofMachine st5.data [] (fun _ => 0) 0) (k := k) (i := 60) ⟨h.pc, h.ret⟩ hmc (m3Pre hpre h)
    fun _ hpc6 hsp6 hQ => .done _ (at60_of hpre h hpc6 hsp6 hQ)

theorem finish {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st6 : MachineState)
    (h : At60 k m st6) :
    Eventually (step1 Host.exe) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data) st6 := by
  obtain ⟨hFr, hF, hR⟩ := fr_nat hpre
  have f0 := hpre.fNw
  have hsp := hpre.sp
  unfold NoWrap at f0
  have hmFr : Mapped st6.data.dmem (Fr m) 1912 := (hpre.fMap.shift (o := 40) (by omega)).of_kept h.kptm
  have hnFr : NoWrap (Fr m) 1912 := hpre.fNw.shift (o := 40) (by omega) (by omega)
  let ED := Env.ofMachine st6.data [(Fr m, 1912)] (fun _ => 0) 0
  have hwf : ED.WF := Env.wf_of ⟨⟨hmFr, hnFr⟩, trivial⟩ (by simp [ED])
  have hm : Match ED SD st6.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hL : ∀ o, o + 8 ≤ 1912 → (Sym.load 0 o 8).eval ED = word st6.data.dmem (Fr m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmFr ho
  have hok := wD_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hsp7, hbx⟩, h12⟩, h13⟩, h14⟩, h15⟩, hbp⟩, hmem⟩ := hok
  refine walk_then hp wD hwf (by walk_ret) h.pc hm ⟨fun st7 ⟨hm7, _, hpc7⟩ => .done _ ?_, trivial⟩
  have hd : st7.data.dmem = st6.data.dmem := Match.dmem_eq hm7 hwf hmem
  have hpc7' : st7.pc = Int64.ofBitVec ((Sym.load 0 1904 8).eval ED) := hpc7
  have hslot : ∀ (r : Reg64) (o : Nat), (r, o) ∈ slotL → (Sym.load 0 o 8).eval ED = m.regs.get64 r := by
    intro r o hro
    have ho : o + 8 ≤ 1912 := by
      simp only [slotL, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hro
      rcases hro with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    rw [hL o ho]
    exact h.slots (r, o) hro
  refine ⟨by rw [hpc7', hL 1904 (by decide), h.retS]; rfl, (hm7.regs .rsp _ hsp7).trans ((eval_ptr rfl 1912).trans
    (by rw [← hR, BitVec.add_assoc]; exact congrArg _ (by decide))), fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    by rw [hd]; exact h.sl0, by rw [hd]; exact h.sl8, fun p hp => by rw [hd]; exact h.frame p hp, fun r hr => ?_,
    hd ▸ h.kptm, hm7.df.trans h.df⟩
  · rw [hd]; exact h.path j hj
  · rw [hd]; exact h.cvo j hj
  · rw [hd]; exact h.rand j hj
  · have hcases : r = .rbx ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 ∨ r = .rbp := by
      cases r <;> simp_all [calleeSaved]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hm7.regs .rbx _ hbx).trans (hslot .rbx 1864 (by simp [slotL]))
    · exact (hm7.regs .r12 _ h12).trans (hslot .r12 1872 (by simp [slotL]))
    · exact (hm7.regs .r13 _ h13).trans (hslot .r13 1880 (by simp [slotL]))
    · exact (hm7.regs .r14 _ h14).trans (hslot .r14 1888 (by simp [slotL]))
    · exact (hm7.regs .r15 _ h15).trans (hslot .r15 1896 (by simp [slotL]))
    · exact (hm7.regs .rbp _ hbp).trans h.rbp

/-- **The contract**: placed anywhere, `LayerSignature::read` decodes a layer signature from the slice's front. -/
theorem spec {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    Spec (Host.addrOf k) Pre Post := fun _ hpre =>
  toM1 hp hpre fun st1 h1 => m1Step hmc hpre st1 h1 fun st2 h2 => toM2 hp hpre st2 h2 fun st3 h3 =>
    m2Step hmc hpre st3 h3 fun st4 h4 => toM3 hp hpre st4 h4 fun st5 h5 =>
      Eventually.bind (m3Step hmc hpre st5 h5) fun st6 h6 => finish hp hpre st6 h6

end

end

end X86.Pilot.LayerRead
