module

public import X86.Pilot.ReduceMap
public import X86.Sym.LaneSimp
public import X86.Code.F.Xmul_x_at_940e32ff
public meta import X86.Code.F.Xmul_x_at_940e32ff
public meta import X86.Sym

/-!
# Pilot: `xmul::x_at::<F64>`, two reads past a bound check and a scaled sum

`x_at(h, c)` (`crates/stable_prover/pcs/src/xmul.rs`): `0` at `c = 0`, `h[c - 1] + h[c]` at an odd `c`, and
`(h[c - 1] + h[c + 2^t - 1]) * A_t` at an even one, `t` the trailing zeros of `c` and `A_t` word `t` of the second
half of `CONSTANTS`; a read past the slice is zero. LTO passes the slice's address in RDI, its length in RSI and `c`
in RDX. Each element read is a region of its own, so a walk stops at each read's bound check (`w8`, `w17`, `w28`,
`w57` start at the reads); `CONSTANTS` is a region at its label, read at the trailing zeros, bounded by 64 once `c`
is known nonzero.
-/

namespace X86.Pilot.XmulXAt

open X86.Sym X86.Code.F.Xmul_x_at_940e32ff X86.Pilot.ReduceMap

@[expose] public section

def cL : Label := "_RNvNtCs7AEUeLLfiuW_10stable_pcs4xmul9CONSTANTS"

/-- `RDI + 8 RDX`, `RDI + 8 RAX`: the reads' addresses. -/
def aDx : Sym := .bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .rdx) (.lit 8))
def aAx : Sym := .bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .rax) (.lit 8))

/-- The trailing zeros of `c`. -/
def tzS : Sym := .un .tzcnt .W64 (.reg .rdx)

/-- At the entry: the return address (region 0). -/
def SA : SState := init [8] [(.rsp, .ptr 0 0)]
/-- At a read of `h[c - 1]`, `c` even: the element (region 0), `CONSTANTS` (1), the return address (2). -/
def S8 : SState := (init [8, 1536, 8] [(.rsp, .ptr 2 0)] [(cL, 1)] [(tzS, 64)]).withAlias aDx 0 8
/-- Past the read of `h[c - 1]`, `c` even: `CONSTANTS` (0), the return address (1). -/
def S21 : SState := init [1536, 8] [(.rsp, .ptr 1 0)] [(cL, 0)] [(tzS, 64)]
/-- At the read of `h[c + 2^t - 1]`: the element (0), `CONSTANTS` (1), the return address (2). -/
def S28 : SState := (init [8, 1536, 8] [(.rsp, .ptr 2 0)] [(cL, 1)] [(.reg .rdx, 64)]).withAlias aAx 0 0
/-- At the read of `h[c - 1]`, `c` odd: the element (0), the return address (1). -/
def S17 : SState := (init [8, 8] [(.rsp, .ptr 1 0)]).withAlias aDx 0 8
/-- At the read of `h[c]`: the element (0), the return address (1). -/
def S57 : SState := (init [8, 8] [(.rsp, .ptr 1 0)]).withAlias aDx 0 0

sym_walk wA := run code jumps [8, 17, 21, 57] 0 SA
sym_walk w8 := run code jumps [28] 8 S8
sym_walk w21 := run code jumps [28] 21 S21
sym_walk w28 := run code jumps [] 28 S28
sym_walk w17 := run code jumps [57] 17 S17
sym_walk w57 := run code jumps [] 57 S57

/-- `pclmulqdq` of two words. -/
def pS (a b : Sym) : VSym :=
  .bin (.clmul 0) .W128 (.lanes4 a (.lit 0) (.lit 0) (.lit 0)) (.lanes4 b (.lit 0) (.lit 0) (.lit 0))

/-- The reduction of `hi:lo`, as this binary computes it. -/
def redX (lo hi : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shl .W64 (vS hi) (.lit 4)) (.bin .mul .W64 (vS hi) (.lit 8)))
    (.bin .xor .W64 (.bin .add .W64 (vS hi) (vS hi)) lo)) (vS hi)

/-- The product `a * b` in `K`. -/
def redT (a b : Sym) : Sym := redX (.vlane (pS a b) 0) (.vlane (pS a b) 1)

/-- `A_t`, `t` the value of `x`. -/
def tabS (r : Nat) (x : Sym) : Sym := .loadx r 1024 (.bin .mul .W64 x (.lit 8)) 8

/-- `c + 2^t - 1`, as the binary computes it. -/
def idxS : Sym := .bin .add .W64 (.bin .shl .W64 (.lit 1) tzS) (.reg .rax)

/-- `c - 1`. -/
def m1S : Sym := .bin .add .W64 (.reg .rdx) (.lit 18446744073709551615)

theorem wA_ok : (([wA.S0, wA.S1].all fun S => S.reg .rax == some (.lit 0) && S.reg .rsp == some (.ptr 0 8) &&
      csOk S && S.mem == []) &&
    ([wA.S2, wA.S3, wA.S4].all fun S => S.reg .rdx == some (.reg .rdx) && S.reg .rdi == some (.reg .rdi) &&
      S.reg .rsi == some (.reg .rsi) && S.reg .rsp == some (.ptr 0 0) && csOk S && S.mem == []) &&
    wA.S2.reg .rax == some (.lit 0) && wA.S3.reg .rax == some m1S && wA.S4.reg .rax == some m1S &&
    wA.S4.reg .rcx == some (.lit 0)) = true := by decide +kernel

theorem w8_ok : (w8.S0.reg .rax == some (redT (.load 0 0 8) (tabS 1 tzS)) && w8.S0.reg .rsp == some (.ptr 2 8) &&
    csOk w8.S0 && w8.S0.mem == [] && w8.S1.reg .rax == some idxS && w8.S1.reg .rcx == some (.load 0 0 8) &&
    w8.S1.reg .rdx == some tzS && w8.S1.reg .rdi == some (.reg .rdi) && w8.S1.reg .rsi == some (.reg .rsi) &&
    w8.S1.reg .rsp == some (.ptr 2 0) && csOk w8.S1 && w8.S1.mem == []) = true := by decide +kernel

theorem w21_ok : (w21.S0.reg .rax == some (redT (.reg .rcx) (tabS 0 tzS)) && w21.S0.reg .rsp == some (.ptr 1 8) &&
    csOk w21.S0 && w21.S0.mem == [] && w21.S1.reg .rax == some idxS && w21.S1.reg .rcx == some (.reg .rcx) &&
    w21.S1.reg .rdx == some tzS && w21.S1.reg .rdi == some (.reg .rdi) && w21.S1.reg .rsi == some (.reg .rsi) &&
    w21.S1.reg .rsp == some (.ptr 1 0) && csOk w21.S1 && w21.S1.mem == []) = true := by decide +kernel

theorem w28_ok : (w28.S0.reg .rax == some (redT (.bin .xor .W64 (.reg .rcx) (.load 0 0 8)) (tabS 1 (.reg .rdx))) &&
    w28.S0.reg .rsp == some (.ptr 2 8) && csOk w28.S0 && w28.S0.mem == []) = true := by decide +kernel

theorem w17_ok : (([w17.S0, w17.S1].all fun S => S.reg .rax == some (.load 0 0 8) && csOk S && S.mem == []) &&
    w17.S0.reg .rsp == some (.ptr 1 8) && w17.S1.reg .rdx == some (.reg .rdx) && w17.S1.reg .rdi == some (.reg .rdi) &&
    w17.S1.reg .rsi == some (.reg .rsi) && w17.S1.reg .rsp == some (.ptr 1 0)) = true := by decide +kernel

theorem w57_ok : (w57.S0.reg .rax == some (.bin .xor .W64 (.reg .rax) (.load 0 0 8)) &&
    w57.S0.reg .rsp == some (.ptr 1 8) && csOk w57.S0 && w57.S0.mem == []) = true := by decide +kernel

/-! ## The model -/

/-- `a * b` in `K`: `reduce(mul_wide(a, b))`. -/
def mulF64 (a b : BitVec 64) : BitVec 64 :=
  red64 ((BitVec.clmul a b).extractLsb' 0 64) ((BitVec.clmul a b).extractLsb' 64 64)

/-- `h.get(i)`, zero past the end. -/
def hAt (d : DataMem) (P : BitVec 64) (len i : Nat) : BitVec 64 :=
  if i < len then word d (P + BitVec.ofNat 64 (8 * i)) else 0

/-- `c.trailing_zeros()`. -/
def tz (c : BitVec 64) : Nat := c.ctz.toNat

/-- `x_at(h, c)`, `CONSTANTS` at `T`; the index `c + 2^t - 1` wraps as the Rust's release build does. -/
def xAt (d : DataMem) (P : BitVec 64) (len : Nat) (T c : BitVec 64) : BitVec 64 :=
  if c = 0 then 0
  else if c.toNat % 2 = 1 then hAt d P len (c.toNat - 1) ^^^ hAt d P len c.toNat
  else mulF64 (hAt d P len (c.toNat - 1) ^^^ hAt d P len (c + (1#64 <<< tz c) - 1).toNat)
    (word d (T + BitVec.ofNat 64 (1024 + 8 * tz c)))

/-! ## The binary's values -/

theorem prod_lane0 [Labels] (E : Env) (a b : Sym) :
    (Sym.vlane (pS a b) 0).eval E = (BitVec.clmul (a.eval E) (b.eval E)).extractLsb' 0 64 := by
  simp (disch := decide) only [pS, Sym.eval, VSym.eval, VBin.apply, lane_vext, BitVec.extractLsb'_clmulLanes_at,
    BitVec.lane_eq_extractLsb', lane_vlow, BitVec.getLsbD_ofNat8_toNat, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
    Nat.reduceAdd]
  repeat (first | rw [BitVec.extractLsb'_lanes4_0] | rw [BitVec.extractLsb'_lanes4_64])

theorem prod_lane1 [Labels] (E : Env) (a b : Sym) :
    (Sym.vlane (pS a b) 1).eval E = (BitVec.clmul (a.eval E) (b.eval E)).extractLsb' 64 64 := by
  simp (disch := decide) only [pS, Sym.eval, VSym.eval, VBin.apply, lane_vext, BitVec.extractLsb'_clmulLanes_at,
    BitVec.lane_eq_extractLsb', lane_vlow, BitVec.getLsbD_ofNat8_toNat, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
    Nat.reduceAdd]
  repeat (first | rw [BitVec.extractLsb'_lanes4_0] | rw [BitVec.extractLsb'_lanes4_64])

theorem redX_eval [Labels] (E : Env) (lo hi : Sym) : (redX lo hi).eval E = red64 (lo.eval E) (hi.eval E) := by
  have hu : ∀ (x : BitVec 64) (n : Nat), x.ushiftRight n = x >>> n := fun _ _ => rfl
  simp only [redX, vS, Sym.eval, BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl,
    show shiftCount .W64 (BitVec.ofNat 64 61) = 61 from rfl, show shiftCount .W64 (BitVec.ofNat 64 63) = 63 from rfl,
    show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, hu]
  rw [add_self_shl, show BitVec.ofNat 64 8 = 8#64 from rfl, mul8_shl]
  simp only [red64]
  rw [show ∀ h : BitVec 64, h >>> 63 ^^^ h >>> 61 ^^^ h >>> 60 = h >>> 60 ^^^ (h >>> 61 ^^^ h >>> 63) from
    fun _ => by ac_rfl]
  ac_rfl

theorem redT_eval [Labels] (E : Env) (a b : Sym) : (redT a b).eval E = mulF64 (a.eval E) (b.eval E) := by
  rw [redT, redX_eval, prod_lane0, prod_lane1]
  rfl

theorem sc_eq : ∀ t < 64, shiftCount .W64 (BitVec.ofNat 64 t) = t := by decide +kernel

theorem one_toNat : (1 : BitVec 64).toNat = 1 := rfl

theorem m1_eq (c : BitVec 64) : BinOp.apply .add .W64 c (BitVec.ofNat 64 18446744073709551615) = c - 1 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, show (BitVec.ofNat 64 18446744073709551615).toNat = 2 ^ 64 - 1 from rfl,
    one_toNat]
  simp only [Width.bits]
  omega

theorem m1_toNat {c : BitVec 64} (hc : c ≠ 0) : (c - 1).toNat = c.toNat - 1 := by
  have h0 : c.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
  rw [BitVec.toNat_sub, one_toNat]
  omega

theorem idx_eq (c : BitVec 64) {t : Nat} (ht : t < 64) :
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 t)) (c - 1) =
      c + (1#64 <<< t) - 1 := by
  simp only [BinOp.apply, low_W64, ext_W64, sc_eq t ht]
  generalize 1#64 <<< t = s
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, one_toNat, Width.bits]
  omega

theorem ctz_lt {c : BitVec 64} (hc : c ≠ 0) : tz c < 64 := by
  have h := BitVec.ctz_lt_iff_ne_zero.mpr hc
  rw [BitVec.lt_def, show ((64 : Nat) : BitVec 64).toNat = 64 from rfl] at h
  unfold tz
  omega

theorem ctz_eq (c : BitVec 64) : c.ctz = BitVec.ofNat 64 (tz c) := by
  apply BitVec.eq_of_toNat_eq
  show c.ctz.toNat = (BitVec.ofNat 64 c.ctz.toNat).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.ctz.isLt]

theorem tz_eval [Labels] {E : Env} {c : BitVec 64} (h : (Sym.reg .rdx).eval E = c) :
    tzS.eval E = BitVec.ofNat 64 (tz c) := by
  show UnOp.apply .tzcnt .W64 ((Sym.reg .rdx).eval E) = _
  rw [h]
  simp only [UnOp.apply, low_W64, ext_W64, ctz_eq]

theorem odd_test (c : BitVec 64) :
    (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 c (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) =
      decide (c.toNat % 2 = 1) := by
  rw [Bool.eq_iff_iff]
  simp only [CmpOp.apply, BinOp.apply, low, ext, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq,
    ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits, Nat.reducePow,
    Nat.reduceMod, Nat.and_one_is_mod]
  omega

theorem zero_test (c : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 c c) (BitVec.ofNat 64 0) = decide (c = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rfl

theorem ult_test (x y : BitVec 64) : (!(CmpOp.apply .ult .W64 x y)) = !decide (x.toNat < y.toNat) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult]

theorem xAt_odd {d : DataMem} {P T c : BitVec 64} {len : Nat} (hc : c ≠ 0) (ho : c.toNat % 2 = 1) :
    xAt d P len T c = hAt d P len (c.toNat - 1) ^^^ hAt d P len c.toNat := by
  simp only [xAt, hc, ho, ↓reduceIte]

theorem xAt_even {d : DataMem} {P T c : BitVec 64} {len : Nat} (hc : c ≠ 0) (ho : ¬c.toNat % 2 = 1) :
    xAt d P len T c = mulF64 (hAt d P len (c.toNat - 1) ^^^ hAt d P len (c + (1#64 <<< tz c) - 1).toNat)
      (word d (T + BitVec.ofNat 64 (1024 + 8 * tz c))) := by
  simp only [xAt, hc, ho, ↓reduceIte]

theorem hAt_out {d : DataMem} {P : BitVec 64} {len i : Nat} (h : ¬i < len) : hAt d P len i = 0 := by
  simp only [hAt, h, ↓reduceIte]

/-! ## The contract -/

section
variable [XHostV]

def T : BitVec 64 := (Labels.label cL).toBitVec

def slOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def lenOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def cOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdx

/-- The precondition: the slice, `CONSTANTS` and the return address data memory, not wrapping; apart, the slice only
when nonempty (an empty one is never read). -/
structure Pre (m : MachineData) : Prop where
  sMap : Mapped m.dmem (slOf m) (8 * lenOf m)
  sNw : NoWrap (slOf m) (8 * lenOf m)
  tMap : Mapped m.dmem T 1536
  tNw : NoWrap T 1536
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  sT : 0 < lenOf m → Apart (slOf m) (8 * lenOf m) T 1536
  sK : 0 < lenOf m → Apart (slOf m) (8 * lenOf m) (rspOf m) 8
  tK : Apart T 1536 (rspOf m) 8

/-- The postcondition: `x_at(h, c)`; memory and the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = xAt m.dmem (slOf m) (lenOf m) T (cOf m) ∧ m'.dmem = m.dmem ∧ Saved m m'

/-- The return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What every walk's start keeps of the entry. -/
structure Fix (m d : MachineData) : Prop where
  rdi : d.regs.get64 .rdi = slOf m
  rsi : d.regs.get64 .rsi = m.regs.get64 .rsi
  rsp : rspOf d = rspOf m
  cs : ∀ r, calleeSaved r = true → d.regs.get64 r = m.regs.get64 r
  dmem : d.dmem = m.dmem
  df : d.df = m.df

/-- The environments: an element `i`, `CONSTANTS`, the return address; an element, the return address; `CONSTANTS`,
the return address. -/
abbrev E3 (m d : MachineData) (i : Nat) : Env :=
  Env.ofMachine d [(slOf m + BitVec.ofNat 64 (8 * i), 8), (T, 1536), (rspOf m, 8)] (fun _ => 0) 0
abbrev E2 (m d : MachineData) (i : Nat) : Env :=
  Env.ofMachine d [(slOf m + BitVec.ofNat 64 (8 * i), 8), (rspOf m, 8)] (fun _ => 0) 0
abbrev ET (m d : MachineData) : Env := Env.ofMachine d [(T, 1536), (rspOf m, 8)] (fun _ => 0) 0

theorem fix_of {m d d' : MachineData} {R : List (BitVec 64 × Nat)} {S : SState} (hF : Fix m d)
    (hm : Match (Env.ofMachine d R (fun _ => 0) 0) S d') (hwf : (Env.ofMachine d R (fun _ => 0) 0).WF)
    (hdi : S.reg .rdi = some (.reg .rdi)) (hsi : S.reg .rsi = some (.reg .rsi)) {r : Nat}
    (hsp : S.reg .rsp = some (.ptr r 0)) (hr : R[r]? = some (rspOf m, 8)) (hcs : csOk S = true)
    (hmem : S.mem = []) : Fix m d' :=
  ⟨(hm.regs .rdi _ hdi).trans hF.rdi, (hm.regs .rsi _ hsi).trans hF.rsi,
    (hm.regs .rsp _ hsp).trans ((eval_ptr (env := Env.ofMachine d R (fun _ => 0) 0) hr 0).trans (BitVec.add_zero _)),
    fun q hq => (hm.calleeSaved hcs q hq).trans (hF.cs q hq), (Match.dmem_eq hm hwf hmem).trans hF.dmem,
    hm.df.trans hF.df⟩

theorem ret_of {m d : MachineData} (hpre : Pre m) {R : List (BitVec 64 × Nat)} {S : SState} {st : MachineState}
    (hwf : (Env.ofMachine d R (fun _ => 0) 0).WF) (hm : Match (Env.ofMachine d R (fun _ => 0) 0) S st.data) {r : Nat}
    (hr : R[r]? = some (rspOf m, 8)) (hF : Fix m d)
    (hsp : S.reg .rsp = some (.ptr r 8)) (hcs : csOk S = true) (hmem : S.mem = [])
    (hpc : st.pc = Int64.ofBitVec ((Sym.load r 0 8).eval (Env.ofMachine d R (fun _ => 0) 0)))
    (hax : st.data.regs.get64 .rax = xAt m.dmem (slOf m) (lenOf m) T (cOf m)) : Ret m st := by
  have hd : st.data.dmem = m.dmem := (Match.dmem_eq hm hwf hmem).trans hF.dmem
  refine ⟨?_, ?_, hax, hd, fun q hq => (hm.calleeSaved hcs q hq).trans (hF.cs q hq), hd ▸ Kept.refl _,
    hm.df.trans hF.df⟩
  · rw [hpc, show (Sym.load r 0 8).eval (Env.ofMachine d R (fun _ => 0) 0) =
        (Env.ofMachine d R (fun _ => 0) 0).load r 0 8
      from rfl, load_eq hr (hF.dmem ▸ hpre.kMap) (by decide), BitVec.add_zero, hF.dmem]
    rfl
  · exact (hm.regs .rsp _ hsp).trans (eval_ptr (env := Env.ofMachine d R (fun _ => 0) 0) hr 8)

theorem nat_of {m : MachineData} (hpre : Pre m) (hl : 0 < lenOf m) :
    (slOf m).toNat + 8 * lenOf m ≤ 2 ^ 64 ∧ T.toNat + 1536 ≤ 2 ^ 64 ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧
    Apart (slOf m) (8 * lenOf m) T 1536 ∧ Apart (slOf m) (8 * lenOf m) (rspOf m) 8 ∧ Apart T 1536 (rspOf m) 8 :=
  ⟨hpre.sNw, hpre.tNw, hpre.kNw, hpre.sT hl, hpre.sK hl, hpre.tK⟩

omit [XHostV] in
theorem mapped_env {m d : MachineData} (hd : d.dmem = m.dmem) {R : List (BitVec 64 × Nat)} {a : BitVec 64} {n : Nat}
    (h : Mapped m.dmem a n) : Mapped (Env.ofMachine d R (fun _ => 0) 0).mem0 a n := by
  rw [show (Env.ofMachine d R (fun _ => 0) 0).mem0 = d.dmem from rfl, hd]
  exact h

theorem wf3 {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) {i : Nat} (hi : i < lenOf m) :
    (E3 m d i).WF := by
  obtain ⟨a0, t0, k0, sT, sK, tK⟩ := nat_of hpre (by omega)
  unfold Apart at sT sK tK
  have h1 : Apart (slOf m + BitVec.ofNat 64 (8 * i)) 8 T 1536 := by range_omega
  have h2 : Apart (slOf m + BitVec.ofNat 64 (8 * i)) 8 (rspOf m) 8 := by range_omega
  exact Env.wf_of ⟨⟨mapped_env hd (hpre.sMap.shift (by omega)), hpre.sNw.shift (by omega) (by omega)⟩,
    ⟨mapped_env hd hpre.tMap, hpre.tNw⟩, ⟨mapped_env hd hpre.kMap, hpre.kNw⟩, trivial⟩ (by simp [h1, h2, hpre.tK])

theorem wf2 {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) {i : Nat} (hi : i < lenOf m) :
    (E2 m d i).WF := by
  obtain ⟨a0, -, k0, -, sK, -⟩ := nat_of hpre (by omega)
  unfold Apart at sK
  have h2 : Apart (slOf m + BitVec.ofNat 64 (8 * i)) 8 (rspOf m) 8 := by range_omega
  exact Env.wf_of ⟨⟨mapped_env hd (hpre.sMap.shift (by omega)), hpre.sNw.shift (by omega) (by omega)⟩,
    ⟨mapped_env hd hpre.kMap, hpre.kNw⟩, trivial⟩ (by simp [h2])

theorem wfT {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) : (ET m d).WF :=
  Env.wf_of ⟨⟨mapped_env hd hpre.tMap, hpre.tNw⟩, ⟨mapped_env hd hpre.kMap, hpre.kNw⟩, trivial⟩ (by simp [hpre.tK])

/-- An element's word. -/
theorem elem_eq {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) {i : Nat} (hi : i < lenOf m)
    {R : List (BitVec 64 × Nat)} (hR : R[0]? = some (slOf m + BitVec.ofNat 64 (8 * i), 8)) :
    (Sym.load 0 0 8).eval (Env.ofMachine d R (fun _ => 0) 0) = hAt m.dmem (slOf m) (lenOf m) i := by
  have a0 := hpre.sNw
  unfold NoWrap at a0
  show (Env.ofMachine d R (fun _ => 0) 0).load 0 0 8 = _
  rw [load_eq hR (hd ▸ hpre.sMap.shift (by omega)) (by decide), BitVec.add_zero, hd]
  simp only [hAt, hi, ↓reduceIte]

theorem elem3 {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) {i : Nat} (hi : i < lenOf m) :
    (Sym.load 0 0 8).eval (E3 m d i) = hAt m.dmem (slOf m) (lenOf m) i := elem_eq hpre hd hi rfl

theorem elem2 {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) {i : Nat} (hi : i < lenOf m) :
    (Sym.load 0 0 8).eval (E2 m d i) = hAt m.dmem (slOf m) (lenOf m) i := elem_eq hpre hd hi rfl

/-- `A_t`. -/
theorem tab_eq {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) {R : List (BitVec 64 × Nat)} {r : Nat}
    (hR : R[r]? = some (T, 1536)) {x : Sym} {t : Nat} (ht : t < 64)
    (hx : x.eval (Env.ofMachine d R (fun _ => 0) 0) = BitVec.ofNat 64 t) :
    (tabS r x).eval (Env.ofMachine d R (fun _ => 0) 0) = word m.dmem (T + BitVec.ofNat 64 (1024 + 8 * t)) := by
  show (Env.ofMachine d R (fun _ => 0) 0).load r (1024 + (BinOp.apply .mul .W64
    (x.eval (Env.ofMachine d R (fun _ => 0) 0)) (BitVec.ofNat 64 8)).toNat) 8 = _
  have h8 : (BinOp.apply .mul .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 8)).toNat = 8 * t := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [hx, h8, load_eq hR (hd ▸ hpre.tMap) (by omega), hd]

theorem tab3 {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) {i : Nat} {x : Sym} {t : Nat} (ht : t < 64)
    (hx : x.eval (E3 m d i) = BitVec.ofNat 64 t) :
    (tabS 1 x).eval (E3 m d i) = word m.dmem (T + BitVec.ofNat 64 (1024 + 8 * t)) := tab_eq hpre hd rfl ht hx

theorem tabT {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) {x : Sym} {t : Nat} (ht : t < 64)
    (hx : x.eval (ET m d) = BitVec.ofNat 64 t) :
    (tabS 0 x).eval (ET m d) = word m.dmem (T + BitVec.ofNat 64 (1024 + 8 * t)) := tab_eq hpre hd rfl ht hx

omit [XHostV] in
theorem xor_z (x : BitVec 64) : x ^^^ 0 = x := BitVec.xor_zero

omit [XHostV] in
/-- The alias of an element at `RDI + 8 x - o`. -/
theorem alias_ok {P a : BitVec 64} {i o : Nat} (ha : a.toNat = i + o / 8) (ho : o % 8 = 0) :
    BinOp.apply .add .W64 P (BinOp.apply .mul .W64 a (BitVec.ofNat 64 8)) =
      P + BitVec.ofNat 64 (8 * i) + BitVec.ofInt 64 (o : Int) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits, ha]
  omega

/-! ### The paths -/

/-- **At the read of `h[c]`**: RAX the value so far. -/
theorem at57 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 57)) (hF : Fix m st.data) (hdx : st.data.regs.get64 .rdx = cOf m)
    (hlt : (cOf m).toNat < lenOf m)
    (hv : xAt m.dmem (slOf m) (lenOf m) T (cOf m) = st.data.regs.get64 .rax ^^^ hAt m.dmem (slOf m) (lenOf m)
      (cOf m).toNat) :
    Eventually (stepX) (Ret m) st := by
  have a0 := hpre.sNw
  unfold NoWrap at a0
  have hwf := wf2 hpre hF.dmem hlt
  have h0 : Match (E2 m st.data (cOf m).toNat) (init [8, 8] [(.rsp, .ptr 1 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hF.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      trivial trivial trivial
  have hm : Match (E2 m st.data (cOf m).toNat) S57 st.data := by
    refine h0.withAlias ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (st.data.regs.get64 .rdx)
      (BitVec.ofNat 64 8)) = _
    rw [Env.base_eq (b := slOf m + BitVec.ofNat 64 (8 * (cOf m).toNat)) (n := 8) rfl, hF.rdi, hdx]
    exact alias_ok (o := 0) rfl rfl
  have hok := w57_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hax, hsp⟩, hcs⟩, hmem⟩ := hok
  refine walk_then hp w57 hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  refine ret_of hpre hwf hm' (r := 1) rfl hF hsp hcs hmem hpc' ?_
  rw [hm'.regs .rax _ hax, hv]
  show st.data.regs.get64 .rax ^^^ (Sym.load 0 0 8).eval _ = _
  rw [elem2 hpre hF.dmem hlt]

/-- **At the read of `h[c - 1]`, `c` odd.** -/
theorem odd17 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 17)) (hF : Fix m st.data) (hdx : st.data.regs.get64 .rdx = cOf m)
    (hc : cOf m ≠ 0) (ho : (cOf m).toNat % 2 = 1) (hlt : (cOf m).toNat - 1 < lenOf m) :
    Eventually (stepX) (Ret m) st := by
  have a0 := hpre.sNw
  unfold NoWrap at a0
  have h0 : (cOf m).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
  have hwf := wf2 hpre hF.dmem hlt
  have hi0 : Match (E2 m st.data ((cOf m).toNat - 1)) (init [8, 8] [(.rsp, .ptr 1 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hF.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      trivial trivial trivial
  have hm : Match (E2 m st.data ((cOf m).toNat - 1)) S17 st.data := by
    refine hi0.withAlias ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (st.data.regs.get64 .rdx)
      (BitVec.ofNat 64 8)) = _
    rw [Env.base_eq (b := slOf m + BitVec.ofNat 64 (8 * ((cOf m).toNat - 1))) (n := 8) rfl, hF.rdi, hdx]
    exact alias_ok (o := 8) (by omega) rfl
  have he := elem2 hpre hF.dmem hlt (d := st.data)
  have hok := w17_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hax0, hcs0⟩, hm0⟩, ⟨⟨hax1, hcs1⟩, hm1⟩⟩, hsp0⟩, hdx1⟩, hdi1⟩, hsi1⟩, hsp1⟩ := hok
  have hcd : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rdx) (.reg .rsi))).eval
      (E2 m st.data ((cOf m).toNat - 1)) = b → (!decide ((cOf m).toNat < lenOf m)) = b := by
    intro b hb
    have h : (!(CmpOp.apply .ult .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .rsi))) = b := hb
    rw [ult_test, hdx, hF.rsi] at h
    exact h
  refine walk_then hp w17 hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ ?_,
    fun ⟨d1, pc1⟩ ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
  · refine ret_of hpre hwf hm' (r := 1) rfl hF hsp0 hcs0 hm0 hpc' ?_
    have hge : ¬(cOf m).toNat < lenOf m := by simpa using hcd _ hc'.1
    rw [hm'.regs .rax _ hax0, he, xAt_odd hc ho, hAt_out hge, xor_z]
  · have hlt' : (cOf m).toNat < lenOf m := by simpa using hcd _ hc'.1
    simp only [Stop.Ok] at hpc'
    subst hpc'
    refine at57 hp hpre ⟨d1, _⟩ rfl (fix_of hF hm' hwf hdi1 hsi1 hsp1 rfl hcs1 hm1)
      ((hm'.regs .rdx _ hdx1).trans hdx) hlt' ?_
    rw [xAt_odd hc ho]
    show _ = d1.regs.get64 .rax ^^^ _
    rw [hm'.regs .rax _ hax1, he]

/-- **At the read of `h[c + 2^t - 1]`**: RCX the sum so far, RDX `t`. -/
theorem at28 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 28)) (hF : Fix m st.data) {t : Nat} (ht : t < 64)
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 t) (hlt : (st.data.regs.get64 .rax).toNat < lenOf m)
    (hv : xAt m.dmem (slOf m) (lenOf m) T (cOf m) = mulF64 (st.data.regs.get64 .rcx ^^^
      hAt m.dmem (slOf m) (lenOf m) (st.data.regs.get64 .rax).toNat)
      (word m.dmem (T + BitVec.ofNat 64 (1024 + 8 * t)))) :
    Eventually (stepX) (Ret m) st := by
  have a0 := hpre.sNw
  unfold NoWrap at a0
  have hwf := wf3 hpre hF.dmem hlt
  have hi0 : Match (E3 m st.data (st.data.regs.get64 .rax).toNat)
      (init [8, 1536, 8] [(.rsp, .ptr 2 0)] [(cL, 1)] [(.reg .rdx, 64)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hF.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      ⟨rfl, trivial⟩ ⟨show (st.data.regs.get64 .rdx).toNat < 64 by
          rw [hdx, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ht,
        trivial⟩ trivial
  have hm : Match (E3 m st.data (st.data.regs.get64 .rax).toNat) S28 st.data := by
    refine hi0.withAlias ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (st.data.regs.get64 .rax)
      (BitVec.ofNat 64 8)) = _
    rw [Env.base_eq (b := slOf m + BitVec.ofNat 64 (8 * (st.data.regs.get64 .rax).toNat)) (n := 8) rfl, hF.rdi]
    exact alias_ok (o := 0) rfl rfl
  have hok := w28_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hax, hsp⟩, hcs⟩, hmem⟩ := hok
  refine walk_then hp w28 hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  refine ret_of hpre hwf hm' (r := 2) rfl hF hsp hcs hmem hpc' ?_
  rw [hm'.regs .rax _ hax, redT_eval, tab3 hpre hF.dmem (x := .reg .rdx) ht hdx, hv]
  show mulF64 (st.data.regs.get64 .rcx ^^^ (Sym.load 0 0 8).eval _) _ = _
  rw [elem3 hpre hF.dmem hlt]

/-- The index of the second read and its trailing zeros, at the read's bound check. -/
theorem idx_facts {d : MachineData} {E : Env} (hE : ∀ q, (Sym.reg q).eval E = d.regs.get64 q) {c : BitVec 64}
    (hc : c ≠ 0) (hdx : d.regs.get64 .rdx = c) (hax : d.regs.get64 .rax = c - 1) :
    tzS.eval E = BitVec.ofNat 64 (tz c) ∧ idxS.eval E = c + (1#64 <<< tz c) - 1 := by
  have htz : tzS.eval E = BitVec.ofNat 64 (tz c) := tz_eval ((hE _).trans hdx)
  refine ⟨htz, ?_⟩
  show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (tzS.eval E)) ((Sym.reg .rax).eval E) = _
  rw [htz, hE, hax, idx_eq c (ctz_lt hc)]

/-- **At the read of `h[c - 1]`, `c` even.** -/
theorem even8 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 8)) (hF : Fix m st.data) (hdx : st.data.regs.get64 .rdx = cOf m)
    (hax : st.data.regs.get64 .rax = cOf m - 1) (hc : cOf m ≠ 0) (ho : ¬(cOf m).toNat % 2 = 1)
    (hlt : (cOf m).toNat - 1 < lenOf m) :
    Eventually (stepX) (Ret m) st := by
  have a0 := hpre.sNw
  unfold NoWrap at a0
  have h0 : (cOf m).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
  have htl := ctz_lt hc
  have hwf := wf3 hpre hF.dmem hlt
  obtain ⟨htz, hidx⟩ := idx_facts (E := E3 m st.data ((cOf m).toNat - 1)) (fun _ => rfl) hc hdx hax
  have hi0 : Match (E3 m st.data ((cOf m).toNat - 1)) (init [8, 1536, 8] [(.rsp, .ptr 2 0)] [(cL, 1)] [(tzS, 64)])
      st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hF.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      ⟨rfl, trivial⟩ ⟨show (tzS.eval (E3 m st.data ((cOf m).toNat - 1))).toNat < 64 by
        rw [htz, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) htl, trivial⟩ trivial
  have hm : Match (E3 m st.data ((cOf m).toNat - 1)) S8 st.data := by
    refine hi0.withAlias ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (st.data.regs.get64 .rdx)
      (BitVec.ofNat 64 8)) = _
    rw [Env.base_eq (b := slOf m + BitVec.ofNat 64 (8 * ((cOf m).toNat - 1))) (n := 8) rfl, hF.rdi, hdx]
    exact alias_ok (o := 8) (by omega) rfl
  have he := elem3 hpre hF.dmem hlt (d := st.data)
  have hok := w8_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hsp0⟩, hcs0⟩, hm0⟩, hax1⟩, hcx1⟩, hdx1⟩, hdi1⟩, hsi1⟩, hsp1⟩, hcs1⟩, hm1⟩ := hok
  have hcd : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 idxS (.reg .rsi))).eval (E3 m st.data ((cOf m).toNat - 1)) =
      b → (!decide ((cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m)) = b := by
    intro b hb
    have h : (!(CmpOp.apply .ult .W64 (idxS.eval (E3 m st.data ((cOf m).toNat - 1))) (st.data.regs.get64 .rsi))) =
      b := hb
    rw [ult_test, hidx, hF.rsi] at h
    exact h
  refine walk_then hp w8 hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ ?_,
    fun ⟨d1, pc1⟩ ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
  · refine ret_of hpre hwf hm' (r := 2) rfl hF hsp0 hcs0 hm0 hpc' ?_
    have hge : ¬(cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m := by simpa using hcd _ hc'.1
    rw [hm'.regs .rax _ hax0, redT_eval, he, tab3 hpre hF.dmem htl htz, xAt_even hc ho, hAt_out hge, xor_z]
  · have hlt' : (cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m := by simpa using hcd _ hc'.1
    simp only [Stop.Ok] at hpc'
    subst hpc'
    have hax1' : d1.regs.get64 .rax = cOf m + (1#64 <<< tz (cOf m)) - 1 := (hm'.regs .rax _ hax1).trans hidx
    refine at28 hp hpre ⟨d1, _⟩ rfl (fix_of hF hm' hwf hdi1 hsi1 hsp1 rfl hcs1 hm1) htl
      ((hm'.regs .rdx _ hdx1).trans htz) (by rw [hax1']; exact hlt') ?_
    show _ = mulF64 (d1.regs.get64 .rcx ^^^ hAt _ _ _ (d1.regs.get64 .rax).toNat) _
    rw [xAt_even hc ho, hax1', hm'.regs .rcx _ hcx1, he]

/-- **Past the read of `h[c - 1]`, `c` even and `c - 1` past the end.** -/
theorem even21 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 21)) (hF : Fix m st.data) (hdx : st.data.regs.get64 .rdx = cOf m)
    (hax : st.data.regs.get64 .rax = cOf m - 1) (hcx : st.data.regs.get64 .rcx = 0) (hc : cOf m ≠ 0)
    (ho : ¬(cOf m).toNat % 2 = 1) (hge : ¬(cOf m).toNat - 1 < lenOf m) :
    Eventually (stepX) (Ret m) st := by
  have htl := ctz_lt hc
  have hwf := wfT hpre hF.dmem (d := st.data)
  obtain ⟨htz, hidx⟩ := idx_facts (E := ET m st.data) (fun _ => rfl) hc hdx hax
  have hm : Match (ET m st.data) S21 st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hF.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      ⟨rfl, trivial⟩ ⟨show (tzS.eval (ET m st.data)).toNat < 64 by
        rw [htz, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) htl, trivial⟩ trivial
  have hok := w21_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hsp0⟩, hcs0⟩, hm0⟩, hax1⟩, hcx1⟩, hdx1⟩, hdi1⟩, hsi1⟩, hsp1⟩, hcs1⟩, hm1⟩ := hok
  have hcd : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 idxS (.reg .rsi))).eval (ET m st.data) = b →
      (!decide ((cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m)) = b := by
    intro b hb
    have h : (!(CmpOp.apply .ult .W64 (idxS.eval (ET m st.data)) (st.data.regs.get64 .rsi))) = b := hb
    rw [ult_test, hidx, hF.rsi] at h
    exact h
  have hx : xAt m.dmem (slOf m) (lenOf m) T (cOf m) = mulF64 (0 ^^^ hAt m.dmem (slOf m) (lenOf m)
      (cOf m + (1#64 <<< tz (cOf m)) - 1).toNat) (word m.dmem (T + BitVec.ofNat 64 (1024 + 8 * tz (cOf m)))) := by
    rw [xAt_even hc ho, hAt_out hge]
  refine walk_then hp w21 hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ ?_,
    fun ⟨d1, pc1⟩ ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
  · refine ret_of hpre hwf hm' (r := 1) rfl hF hsp0 hcs0 hm0 hpc' ?_
    have hge' : ¬(cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m := by simpa using hcd _ hc'.1
    rw [hm'.regs .rax _ hax0, redT_eval, tabT hpre hF.dmem htl htz, hx, hAt_out hge', xor_z]
    show mulF64 (st.data.regs.get64 .rcx) _ = _
    rw [hcx]
  · have hlt' : (cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m := by simpa using hcd _ hc'.1
    simp only [Stop.Ok] at hpc'
    subst hpc'
    have hax1' : d1.regs.get64 .rax = cOf m + (1#64 <<< tz (cOf m)) - 1 := (hm'.regs .rax _ hax1).trans hidx
    refine at28 hp hpre ⟨d1, _⟩ rfl (fix_of hF hm' hwf hdi1 hsi1 hsp1 rfl hcs1 hm1) htl
      ((hm'.regs .rdx _ hdx1).trans htz) (by rw [hax1']; exact hlt') ?_
    show _ = mulF64 (d1.regs.get64 .rcx ^^^ hAt _ _ _ (d1.regs.get64 .rax).toNat) _
    rw [hx, hax1', hm'.regs .rcx _ hcx1]
    show _ = mulF64 (st.data.regs.get64 .rcx ^^^ _) _
    rw [hcx]

/-- **The contract**: placed anywhere, `x_at` returns `x_at(h, c)`. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hwf : (Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0) SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hF0 : Fix m m := ⟨rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hsp0⟩, hcs0⟩, hm0⟩, ⟨⟨⟨hax1, hsp1⟩, hcs1⟩, hm1⟩⟩, hR⟩, hax2⟩, hax3⟩, hax4⟩, hcx4⟩ := hok
  obtain ⟨⟨⟨⟨⟨⟨hdx2, hdi2⟩, hsi2⟩, hsp2⟩, hcs2⟩, hm2⟩, ⟨⟨⟨⟨⟨⟨hdx3, hdi3⟩, hsi3⟩, hsp3⟩, hcs3⟩, hm3⟩,
    ⟨⟨⟨⟨⟨hdx4, hdi4⟩, hsi4⟩, hsp4⟩, hcs4⟩, hm4⟩⟩⟩ := hR
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval
      (Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0) = b → decide (cOf m = 0) = b :=
    fun b hb => (zero_test (cOf m)).symm.trans hb
  have hodd : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rdx) (.lit 1)) (.lit 0))).eval
      (Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0) = b → decide ((cOf m).toNat % 2 = 1) = b :=
    fun b hb => (odd_test (cOf m)).symm.trans hb
  have hmo : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 m1S (.reg .rsi))).eval
      (Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0) = b →
      (cOf m ≠ 0 → (!decide ((cOf m).toNat - 1 < lenOf m)) = b) := by
    intro b hb hc
    have h : (!(CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (cOf m) (BitVec.ofNat 64 18446744073709551615))
      (m.regs.get64 .rsi))) = b := hb
    rw [ult_test, m1_eq, m1_toNat hc] at h
    exact h
  have hcc : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rdx) (.reg .rsi))).eval
      (Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0) = b → (!decide ((cOf m).toNat < lenOf m)) = b :=
    fun b hb => (ult_test _ _).symm.trans hb
  have hm1v : m1S.eval (Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0) = cOf m - 1 := m1_eq (cOf m)
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, fun ⟨d, pc⟩ ⟨hm', hc, hpc'⟩ => ?_, fun ⟨d, pc⟩ ⟨hm', hc, hpc'⟩ => ?_,
    fun ⟨d, pc⟩ ⟨hm', hc, hpc'⟩ => ?_, fun ⟨d, pc⟩ ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · -- `c = 0`.
    have h0 : cOf m = 0 := by simpa using hz _ hc.1
    refine ret_of hpre hwf hm' (r := 0) rfl hF0 hsp0 hcs0 hm0 hpc' ?_
    rw [hm'.regs .rax _ hax0]
    simp only [xAt, h0, ↓reduceIte]
    rfl
  · -- `c` odd, both reads past the end.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.2.1
    have ho : (cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.2.1
    have hge1 : ¬(cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.2.1 hc0
    have hge : ¬(cOf m).toNat < lenOf m := by simpa using hcc _ hc.1
    refine ret_of hpre hwf hm' (r := 0) rfl hF0 hsp1 hcs1 hm1 hpc' ?_
    rw [hm'.regs .rax _ hax1, xAt_odd hc0 ho, hAt_out hge1, hAt_out hge]
    rfl
  · -- `c` odd, `h[c - 1]` past the end, `h[c]` read.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.2.1
    have ho : (cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.2.1
    have hge1 : ¬(cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.2.1 hc0
    have hlt : (cOf m).toNat < lenOf m := by simpa using hcc _ hc.1
    simp only [Stop.Ok] at hpc'
    subst hpc'
    refine at57 hp hpre ⟨d, _⟩ rfl (fix_of hF0 hm' hwf hdi2 hsi2 hsp2 rfl hcs2 hm2) (hm'.regs .rdx _ hdx2) hlt ?_
    show _ = d.regs.get64 .rax ^^^ _
    rw [hm'.regs .rax _ hax2, xAt_odd hc0 ho, hAt_out hge1]
    rfl
  · -- `c` odd, `h[c - 1]` read.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.1
    have ho : (cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.1
    have hlt : (cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.1 hc0
    simp only [Stop.Ok] at hpc'
    subst hpc'
    exact odd17 hp hpre ⟨d, _⟩ rfl (fix_of hF0 hm' hwf hdi3 hsi3 hsp3 rfl hcs3 hm3) (hm'.regs .rdx _ hdx3) hc0 ho hlt
  · -- `c` even, `h[c - 1]` past the end.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.1
    have ho : ¬(cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.1
    have hge : ¬(cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.1 hc0
    simp only [Stop.Ok] at hpc'
    subst hpc'
    exact even21 hp hpre ⟨d, _⟩ rfl (fix_of hF0 hm' hwf hdi4 hsi4 hsp4 rfl hcs4 hm4) (hm'.regs .rdx _ hdx4)
      ((hm'.regs .rax _ hax4).trans hm1v) (hm'.regs .rcx _ hcx4) hc0 ho hge
  · -- `c` even, `h[c - 1]` read.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.1
    have ho : ¬(cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.1
    have hlt : (cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.1 hc0
    simp only [Stop.Ok] at hpc'
    subst hpc'
    exact even8 hp hpre ⟨d, _⟩ rfl (fix_of hF0 hm' hwf hdi3 hsi3 hsp3 rfl hcs3 hm3) (hm'.regs .rdx _ hdx3)
      ((hm'.regs .rax _ hax3).trans hm1v) hc0 ho hlt

end

end

end X86.Pilot.XmulXAt
