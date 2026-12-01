module

public import X86.Pilot.XmulXAt
public import X86.Code.F.Xmul_x_at_5fe99578
public meta import X86.Code.F.Xmul_x_at_5fe99578
public meta import X86.Sym

/-!
# Pilot: `xmul::x_at::<F128>`, two element reads, a base-field scale through `try_map`

`x_at(h, c)` (`crates/stable_prover/pcs/src/xmul.rs`) over `F128`: `0` at `c = 0`, `h[c - 1] + h[c]` at an odd `c`,
and `(h[c - 1] + h[c + 2^t - 1]).scale(A_t)` at an even one, `scale` the product by a base-field scalar limb by limb
(`F128::mul_base`); a read past the slice is zero. LTO passes the slice in RDI (16 bytes per element), its length in
RSI, `c` in RDX, and returns the two limbs in RAX:RDX. Walks stop at each element read (its region by alias) and at the
even path's tail (37): two products of the limbs by `A_t` staged in a 16-byte aligned frame, then `[u128; 2]::try_map`
(`ReduceMap`) reduces them. The tail's loop flag is a byte register; its spurious exit is refuted from the flag's bit.
-/

namespace X86.Pilot.XmulXAtF128

open X86.Sym X86.Code.F.Xmul_x_at_5fe99578 X86.Pilot.ReduceMap
open X86.Pilot.XmulXAt (cL tzS tabS pS mulF64 tz ctz_lt tz_eval idx_eq m1_eq m1_toNat odd_test zero_test ult_test
  Fix fix_of)

@[expose] public section

def tmL : Label :=
  "_RINvMsm_NtCseszRub6T7n2_4core5arrayAoj2_7try_mapINtNtNtB8_3ops9try_trait17NeverShortCircuityENCINvMBN_BK_\
  10wrap_mut_1oNvNtNtCsfbRHrTo4UN0_17stable_primitives5field6gf2_646reduceE0ECs7AEUeLLfiuW_10stable_pcs"

/-- `RDI + 16 r`: an element's address. -/
def aR (r : Reg64) : Sym := .bin .add .W64 (.reg .rdi) (.bin .shl .W64 (.reg r) (.lit 4))
/-- `c - 1`. -/
def m1S : Sym := .bin .add .W64 (.reg .rdx) (.lit 18446744073709551615)
/-- `c + 2^t - 1` from the entry and from a read of `h[c - 1]`. -/
def idxS : Sym := .bin .add .W64 (.bin .shl .W64 (.lit 1) tzS) m1S
def idx2S : Sym := .bin .add .W64 (.bin .shl .W64 (.lit 1) tzS) (.reg .rcx)

/-- A product of a limb by `A_t`, as the tail stages it. -/
def pL (a b : Sym) : VSym := .un .low .W128 (pS a b)

/-- At the entry: the return address (region 0). -/
def SA : SState := init [8] [(.rsp, .ptr 0 0)]
/-- At an element read: the element (0), the return address (1). -/
def SE : SState := (init [16, 8] [(.rsp, .ptr 1 0)]).withAlias (aR .rcx) 0 0
def S76 : SState := (init [16, 8] [(.rsp, .ptr 1 0)]).withAlias (aR .rdx) 0 0
/-- The tail: the frame from 120 below RSP, 16-byte aligned (0), `CONSTANTS` (1); `t` below 64. -/
def STl : SState := (init [128, 1536] [(.rsp, .ptr 0 120)] [(cL, 1)] [(.reg .rdx, 64)]).withAlign 0 4
/-- Back from `try_map`. -/
def SR : SState := init [128] [(.rsp, .ptr 0 32), (.rbx, .ptr 0 48)]

sym_walk wA := run code jumps [8, 20, 34, 37, 76] 0 SA
sym_walk w8 := run code jumps [34, 37] 8 SE
sym_walk w34 := run code jumps [37] 34 SE
sym_walk w20 := run code jumps [76] 20 SE
sym_walk w76 := run code jumps [] 76 S76
sym_walk wT := run code jumps [] 37 STl
sym_walk wR := run code jumps [] 65 SR

def kept5 : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

/-- A walk start's registers kept. -/
def keeps (S : SState) : Bool :=
  S.reg .rdi == some (.reg .rdi) && S.reg .rsi == some (.reg .rsi) && csOk S && S.mem == []

theorem wA0 : (wA.S0.reg .rax == some (.lit 0) && wA.S0.reg .rdx == some (.lit 0) &&
    wA.S0.reg .rsp == some (.ptr 0 8) && csOk wA.S0 && wA.S0.mem == []) = true := by decide +kernel
theorem wA1 : (wA.S1.reg .rax == some (.lit 0) && wA.S1.reg .rdx == some (.lit 0) &&
    wA.S1.reg .rsp == some (.ptr 0 8) && csOk wA.S1 && wA.S1.mem == []) = true := by decide +kernel
theorem wA2 : (keeps wA.S2 && wA.S2.reg .rsp == some (.ptr 0 0) && wA.S2.reg .rax == some (.lit 0) &&
    wA.S2.reg .rcx == some (.lit 0) && wA.S2.reg .rdx == some (.reg .rdx)) = true := by decide +kernel
theorem wA3 : (keeps wA.S3 && wA.S3.reg .rsp == some (.ptr 0 0) && wA.S3.reg .rcx == some m1S &&
    wA.S3.reg .rdx == some (.reg .rdx)) = true := by decide +kernel
theorem wA4 : (keeps wA.S4 && wA.S4.reg .rsp == some (.ptr 0 0) && wA.S4.reg .rax == some (.lit 0) &&
    wA.S4.reg .r8 == some (.lit 0) && wA.S4.reg .rcx == some idxS && wA.S4.reg .rdx == some tzS) = true := by
  decide +kernel

theorem w8_ok : (keeps w8.S0 && w8.S0.reg .rsp == some (.ptr 1 0) && w8.S0.reg .rax == some (.load 0 0 8) &&
    w8.S0.reg .r8 == some (.load 0 8 8) && w8.S0.reg .rdx == some tzS && w8.S0.reg .rcx == some idx2S) = true := by
  decide +kernel

theorem w34_ok : (keeps w34.S0 && w34.S0.reg .rsp == some (.ptr 1 0) &&
    w34.S0.reg .rax == some (.bin .xor .W64 (.reg .rax) (.load 0 0 8)) &&
    w34.S0.reg .r8 == some (.bin .xor .W64 (.reg .r8) (.load 0 8 8)) &&
    w34.S0.reg .rdx == some (.reg .rdx)) = true := by
  decide +kernel

theorem w20_ok : (w20.S0.reg .rax == some (.load 0 0 8) && w20.S0.reg .rdx == some (.load 0 8 8) &&
    w20.S0.reg .rsp == some (.ptr 1 8) && csOk w20.S0 && w20.S0.mem == [] &&
    keeps w20.S1 && w20.S1.reg .rsp == some (.ptr 1 0) && w20.S1.reg .rax == some (.load 0 0 8) &&
    w20.S1.reg .rcx == some (.load 0 8 8) && w20.S1.reg .rdx == some (.reg .rdx)) = true := by decide +kernel

theorem w76_ok : (w76.S0.reg .rax == some (.bin .xor .W64 (.reg .rax) (.load 0 0 8)) &&
    w76.S0.reg .rdx == some (.bin .xor .W64 (.reg .rcx) (.load 0 8 8)) && w76.S0.reg .rsp == some (.ptr 1 8) &&
    csOk w76.S0 && w76.S0.mem == []) = true := by decide +kernel

theorem wT_ok : (wT.S0.reg .rdi == some (.ptr 0 48) && wT.S0.reg .rsi == some (.ptr 0 80) &&
    wT.S0.reg .rsp == some (.ptr 0 24) && wT.S0.reg .rbx == some (.ptr 0 48) &&
    kept5.all (fun q => wT.S0.reg q == some (.reg q)) &&
    loadSym wT.S0.mem 0 80 8 == .vlane (pL (.reg .rax) (tabS 1 (.reg .rdx))) 0 &&
    loadSym wT.S0.mem 0 88 8 == .vlane (pL (.reg .rax) (tabS 1 (.reg .rdx))) 1 &&
    loadSym wT.S0.mem 0 96 8 == .vlane (pL (.reg .r8) (tabS 1 (.reg .rdx))) 0 &&
    loadSym wT.S0.mem 0 104 8 == .vlane (pL (.reg .r8) (tabS 1 (.reg .rdx))) 1 &&
    loadSym wT.S0.mem 0 112 8 == .reg .rbx && writesWithin wT.S0 [(0, 24, 120)] &&
    wT.S0.regions == [128, 1536]) = true := by decide +kernel

theorem wR_ok : (wR.S0.reg .rax == some (.load 0 48 8) && wR.S0.reg .rdx == some (.load 0 56 8) &&
    wR.S0.reg .rsp == some (.ptr 0 128) && wR.S0.reg .rbx == some (.load 0 112 8) &&
    kept5.all (fun q => wR.S0.reg q == some (.reg q)) && wR.S0.mem == []) = true := by decide +kernel

/-! ## The model -/

/-- `h.get(i)`, an element's two limbs, zero past the end. -/
def hAt2 (d : DataMem) (P : BitVec 64) (len i : Nat) : BitVec 64 × BitVec 64 :=
  if i < len then (word d (P + BitVec.ofNat 64 (16 * i)), word d (P + BitVec.ofNat 64 (16 * i + 8))) else (0, 0)

/-- `F128` addition. -/
def xor2 (a b : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 := (a.1 ^^^ b.1, a.2 ^^^ b.2)

/-- `x_at(h, c)` over `F128`, `CONSTANTS` at `T`; `scale` is `mul_base`, each limb times `A_t` in `K`. -/
def xAt2 (d : DataMem) (P : BitVec 64) (len : Nat) (T c : BitVec 64) : BitVec 64 × BitVec 64 :=
  if c = 0 then (0, 0)
  else if c.toNat % 2 = 1 then xor2 (hAt2 d P len (c.toNat - 1)) (hAt2 d P len c.toNat)
  else
    let s := xor2 (hAt2 d P len (c.toNat - 1)) (hAt2 d P len (c + (1#64 <<< tz c) - 1).toNat)
    let k := word d (T + BitVec.ofNat 64 (1024 + 8 * tz c))
    (mulF64 s.1 k, mulF64 s.2 k)

theorem pL_lane0 [Labels] (E : Env) (a b : Sym) :
    (Sym.vlane (pL a b) 0).eval E = (BitVec.clmul (a.eval E) (b.eval E)).extractLsb' 0 64 := by
  simp (disch := decide) only [pL, pS, Sym.eval, VSym.eval, VBin.apply, VUn.apply, vlow_vext, lane_vext,
    BitVec.extractLsb'_clmulLanes_at,
    BitVec.lane_eq_extractLsb', lane_vlow, BitVec.getLsbD_ofNat8_toNat, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
    Nat.reduceAdd]
  repeat (first | rw [BitVec.extractLsb'_lanes4_0] | rw [BitVec.extractLsb'_lanes4_64])

theorem pL_lane1 [Labels] (E : Env) (a b : Sym) :
    (Sym.vlane (pL a b) 1).eval E = (BitVec.clmul (a.eval E) (b.eval E)).extractLsb' 64 64 := by
  simp (disch := decide) only [pL, pS, Sym.eval, VSym.eval, VBin.apply, VUn.apply, vlow_vext, lane_vext,
    BitVec.extractLsb'_clmulLanes_at,
    BitVec.lane_eq_extractLsb', lane_vlow, BitVec.getLsbD_ofNat8_toNat, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
    Nat.reduceAdd]
  repeat (first | rw [BitVec.extractLsb'_lanes4_0] | rw [BitVec.extractLsb'_lanes4_64])

/-- The tail's flag test of its first turn's exit. -/
def flagS : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.bin .merge .W8 (.reg .rsi) (.lit 1))) (.lit 1)) (.lit 0)).not

theorem flagS_set [Labels] (E : Env) : flagS.eval E = true := by
  show (!(low .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (E.regs .rsi)
    (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0))) = true
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun v => v.getLsbD 0) h
  simp [BinOp.apply, UnOp.apply, low, ext, BitVec.replaceLow, Width.bits] at this
  rw [BitVec.getElem_append] at this
  simp at this


theorem hAt2_in {d : DataMem} {P : BitVec 64} {len i : Nat} (hi : i < len) :
    hAt2 d P len i = (word d (P + BitVec.ofNat 64 (16 * i)), word d (P + BitVec.ofNat 64 (16 * i + 8))) := by
  simp only [hAt2, hi, ↓reduceIte]

theorem hAt2_out {d : DataMem} {P : BitVec 64} {len i : Nat} (hi : ¬i < len) : hAt2 d P len i = (0, 0) := by
  simp only [hAt2, hi, ↓reduceIte]

theorem xAt2_odd {d : DataMem} {P T c : BitVec 64} {len : Nat} (hc : c ≠ 0) (ho : c.toNat % 2 = 1) :
    xAt2 d P len T c = xor2 (hAt2 d P len (c.toNat - 1)) (hAt2 d P len c.toNat) := by
  simp only [xAt2, hc, ho, ↓reduceIte]

theorem xAt2_even {d : DataMem} {P T c : BitVec 64} {len : Nat} (hc : c ≠ 0) (ho : ¬c.toNat % 2 = 1) :
    xAt2 d P len T c = (mulF64 (xor2 (hAt2 d P len (c.toNat - 1)) (hAt2 d P len (c + (1#64 <<< tz c) - 1).toNat)).1
      (word d (T + BitVec.ofNat 64 (1024 + 8 * tz c))),
      mulF64 (xor2 (hAt2 d P len (c.toNat - 1)) (hAt2 d P len (c + (1#64 <<< tz c) - 1).toNat)).2
      (word d (T + BitVec.ofNat 64 (1024 + 8 * tz c)))) := by
  simp only [xAt2, hc, ho, ↓reduceIte]

theorem ofn (c : BitVec 64) : c = BitVec.ofNat 64 c.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.isLt])

/-! ## The contract -/

section
variable [XHostV]

open X86.Pilot.XmulXAt (T mapped_env)

def slOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def lenOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def cOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
/-- The tail's frame: the 120 bytes below the return address, then it. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 120
/-- `A_t`. -/
def K (m : MachineData) (t : Nat) : BitVec 64 := word m.dmem (T + BitVec.ofNat 64 (1024 + 8 * t))

/-- The precondition: the slice, `CONSTANTS` and the frame data memory, not wrapping; apart, the slice only when
nonempty (an empty one is never read); RSP 8 modulo 16, as at a call, which aligns the frame's staging slots. -/
structure Pre (m : MachineData) : Prop where
  sMap : Mapped m.dmem (slOf m) (16 * lenOf m)
  sNw : NoWrap (slOf m) (16 * lenOf m)
  tMap : Mapped m.dmem T 1536
  tNw : NoWrap T 1536
  sp : 120 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  fMap : Mapped m.dmem (B m) 128
  fNw : NoWrap (B m) 128
  sT : 0 < lenOf m → Apart (slOf m) (16 * lenOf m) T 1536
  sF : 0 < lenOf m → Apart (slOf m) (16 * lenOf m) (B m) 128
  tF : Apart T 1536 (B m) 128

/-- The postcondition: `x_at(h, c)` in RAX:RDX; every byte but the frame's as it was; the callee-saved registers
kept. -/
def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = (xAt2 m.dmem (slOf m) (lenOf m) T (cOf m)).1 ∧
  m'.regs.get64 .rdx = (xAt2 m.dmem (slOf m) (lenOf m) T (cOf m)).2 ∧
  SameOutside m.dmem m'.dmem (InRange (B m) 120) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

omit [XHostV] in
theorem b120 (m : MachineData) : B m + BitVec.ofNat 64 120 = rspOf m := BitVec.sub_add_cancel _ _

theorem b_nat {m : MachineData} (hpre : Pre m) : (B m).toNat + 120 = (rspOf m).toNat := by
  have := hpre.sp
  unfold B
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem kMap {m : MachineData} (hpre : Pre m) : Mapped m.dmem (rspOf m) 8 := by
  rw [← b120]; exact hpre.fMap.shift (by decide)

theorem kNw {m : MachineData} (hpre : Pre m) : NoWrap (rspOf m) 8 := by
  rw [← b120]; exact hpre.fNw.shift (by decide) (by decide)

/-- The environment of element `i`: it, the return address. -/
abbrev E2 (m d : MachineData) (i : Nat) : Env :=
  Env.ofMachine d [(slOf m + BitVec.ofNat 64 (16 * i), 16), (rspOf m, 8)] (fun _ => 0) 0

theorem wf2 {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) {i : Nat} (hi : i < lenOf m) :
    (E2 m d i).WF := by
  have hap : Apart (slOf m + BitVec.ofNat 64 (16 * i)) 16 (rspOf m) 8 := by
    rw [← b120]; exact (hpre.sF (by omega)).shift hpre.sNw hpre.fNw (by omega) (by decide) (by decide) (by decide)
  exact Env.wf_of ⟨⟨mapped_env hd (hpre.sMap.shift (by omega)), hpre.sNw.shift (by omega) (by omega)⟩,
    ⟨mapped_env hd (kMap hpre), kNw hpre⟩, trivial⟩ (by simp [hap])

/-- An element's limbs. -/
theorem elem2 {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) {i : Nat} (hi : i < lenOf m) :
    (Sym.load 0 0 8).eval (E2 m d i) = (hAt2 m.dmem (slOf m) (lenOf m) i).1 ∧
      (Sym.load 0 8 8).eval (E2 m d i) = (hAt2 m.dmem (slOf m) (lenOf m) i).2 := by
  have a0 := hpre.sNw
  unfold NoWrap at a0
  have hm : Mapped d.dmem (slOf m + BitVec.ofNat 64 (16 * i)) 16 := hd ▸ hpre.sMap.shift (by omega)
  rw [hAt2_in hi]
  refine ⟨?_, ?_⟩
  · show (E2 m d i).load 0 0 8 = _
    rw [load_eq (r := 0) rfl hm (by decide), BitVec.add_zero, hd]
  · show (E2 m d i).load 0 8 8 = _
    rw [load_eq (r := 0) rfl hm (by decide), hd, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The alias of element `i` at `RDI + 16 r`. -/
theorem matchE {m d : MachineData} (hpre : Pre m) {i : Nat} (r : Reg64) (hsp : rspOf d = rspOf m)
    (hdi : d.regs.get64 .rdi = slOf m) (hr : d.regs.get64 r = BitVec.ofNat 64 i) :
    Match (E2 m d i) ((init [16, 8] [(.rsp, .ptr 1 0)]).withAlias (aR r) 0 0) d := by
  have a0 := hpre.sNw
  unfold NoWrap at a0
  have h0 : Match (E2 m d i) (init [16, 8] [(.rsp, .ptr 1 0)]) d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      trivial trivial trivial
  refine h0.withAlias ?_
  show BinOp.apply .add .W64 (d.regs.get64 .rdi) (BinOp.apply .shl .W64 (d.regs.get64 r) (BitVec.ofNat 64 4)) = _
  rw [Env.base_eq (b := slOf m + BitVec.ofNat 64 (16 * i)) (n := 16) rfl, hdi, hr]
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.shiftLeft_eq,
    Width.bits]
  omega

/-- A return from a walk that kept memory. -/
theorem retE {m d : MachineData} (hpre : Pre m) {R : List (BitVec 64 × Nat)} {S : SState} {st : MachineState}
    (hwf : (Env.ofMachine d R (fun _ => 0) 0).WF) (hm : Match (Env.ofMachine d R (fun _ => 0) 0) S st.data) {r : Nat}
    (hr : R[r]? = some (rspOf m, 8)) (hF : Fix m d) (hsp : S.reg .rsp = some (.ptr r 8)) (hcs : csOk S = true)
    (hmem : S.mem = []) (hpc : st.pc = Int64.ofBitVec ((Sym.load r 0 8).eval (Env.ofMachine d R (fun _ => 0) 0)))
    (hax : st.data.regs.get64 .rax = (xAt2 m.dmem (slOf m) (lenOf m) T (cOf m)).1)
    (hdx : st.data.regs.get64 .rdx = (xAt2 m.dmem (slOf m) (lenOf m) T (cOf m)).2) : Ret m st := by
  have hd : st.data.dmem = m.dmem := (Match.dmem_eq hm hwf hmem).trans hF.dmem
  refine ⟨?_, ?_, hax, hdx, fun p _ => by rw [hd], fun q hq => (hm.calleeSaved hcs q hq).trans (hF.cs q hq),
    hd ▸ Kept.refl _, hm.df.trans hF.df⟩
  · rw [hpc, show (Sym.load r 0 8).eval (Env.ofMachine d R (fun _ => 0) 0) =
        (Env.ofMachine d R (fun _ => 0) 0).load r 0 8
      from rfl, load_eq hr (hF.dmem ▸ kMap hpre) (by decide), BitVec.add_zero, hF.dmem]
    rfl
  · exact (hm.regs .rsp _ hsp).trans (eval_ptr (env := Env.ofMachine d R (fun _ => 0) 0) hr 8)

/-- `A_t` from a table read, over any return address. -/
theorem tab_eq' {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) {R : List (BitVec 64 × Nat)} {r : Nat}
    {ret : BitVec 64} (hR : R[r]? = some (T, 1536)) {x : Sym} {t : Nat} (ht : t < 64)
    (hx : x.eval (Env.ofMachine d R (fun _ => 0) ret) = BitVec.ofNat 64 t) :
    (tabS r x).eval (Env.ofMachine d R (fun _ => 0) ret) = K m t := by
  show (Env.ofMachine d R (fun _ => 0) ret).load r (1024 + (BinOp.apply .mul .W64
    (x.eval (Env.ofMachine d R (fun _ => 0) ret)) (BitVec.ofNat 64 8)).toNat) 8 = _
  have h8 : (BinOp.apply .mul .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 8)).toNat = 8 * t := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [hx, h8, load_eq hR (hd ▸ hpre.tMap) (by omega), hd]
  rfl


omit [XHostV] in
theorem xz (x : BitVec 64) : x ^^^ 0 = x := BitVec.xor_zero

omit [XHostV] in
theorem zx (x : BitVec 64) : 0 ^^^ x = x := BitVec.zero_xor

/-! ### The paths -/

/-- **At the read of `h[c]`**, `c` odd: RAX:RCX the sum so far. -/
theorem at76 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 76)) (hF : Fix m st.data) (hdx : st.data.regs.get64 .rdx = cOf m)
    (hlt : (cOf m).toNat < lenOf m)
    (hv : xAt2 m.dmem (slOf m) (lenOf m) T (cOf m) = xor2 (st.data.regs.get64 .rax, st.data.regs.get64 .rcx)
      (hAt2 m.dmem (slOf m) (lenOf m) (cOf m).toNat)) :
    Eventually (stepX) (Ret m) st := by
  have hwf := wf2 hpre hF.dmem hlt
  have hm : Match (E2 m st.data (cOf m).toNat) S76 st.data := matchE hpre .rdx hF.rsp hF.rdi (hdx.trans (ofn _))
  obtain ⟨he0, he1⟩ := elem2 hpre hF.dmem hlt (d := st.data)
  have hok := w76_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hax, hdx0⟩, hsp⟩, hcs⟩, hmem⟩ := hok
  refine walk_then hp w76 hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  refine retE hpre hwf hm' (r := 1) rfl hF hsp hcs hmem hpc' ?_ ?_
  · rw [hm'.regs .rax _ hax, hv]
    show st.data.regs.get64 .rax ^^^ (Sym.load 0 0 8).eval _ = _
    rw [he0]
    rfl
  · rw [hm'.regs .rdx _ hdx0, hv]
    show st.data.regs.get64 .rcx ^^^ (Sym.load 0 8 8).eval _ = _
    rw [he1]
    rfl

/-- **At the read of `h[c - 1]`, `c` odd.** -/
theorem odd20 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 20)) (hF : Fix m st.data) (hcx : st.data.regs.get64 .rcx = cOf m - 1)
    (hdx : st.data.regs.get64 .rdx = cOf m) (hc : cOf m ≠ 0) (ho : (cOf m).toNat % 2 = 1)
    (hlt : (cOf m).toNat - 1 < lenOf m) :
    Eventually (stepX) (Ret m) st := by
  have hwf := wf2 hpre hF.dmem hlt
  have hm : Match (E2 m st.data ((cOf m).toNat - 1)) SE st.data :=
    matchE hpre .rcx hF.rsp hF.rdi (hcx.trans ((ofn _).trans (by rw [m1_toNat hc])))
  obtain ⟨he0, he1⟩ := elem2 hpre hF.dmem hlt (d := st.data)
  have hok := w20_ok
  simp only [Bool.and_eq_true, beq_iff_eq, keeps] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hdx0⟩, hsp0⟩, hcs0⟩, hm0⟩, ⟨⟨⟨hdi1, hsi1⟩, hcs1⟩, hm1⟩⟩, hsp1⟩, hax1⟩, hcx1⟩, hdx1⟩ := hok
  have hcd : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rdx) (.reg .rsi))).eval
      (E2 m st.data ((cOf m).toNat - 1)) = b → (!decide ((cOf m).toNat < lenOf m)) = b := by
    intro b hb
    have h : (!(CmpOp.apply .ult .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .rsi))) = b := hb
    rw [ult_test, hdx, hF.rsi] at h
    exact h
  refine walk_then hp w20 hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ ?_,
    fun ⟨d1, pc1⟩ ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
  · have hge : ¬(cOf m).toNat < lenOf m := by simpa using hcd _ hc'.1
    refine retE hpre hwf hm' (r := 1) rfl hF hsp0 hcs0 hm0 hpc' ?_ ?_
    · rw [hm'.regs .rax _ hax0, he0, xAt2_odd hc ho, hAt2_out hge]
      exact (xz _).symm
    · rw [hm'.regs .rdx _ hdx0, he1, xAt2_odd hc ho, hAt2_out hge]
      exact (xz _).symm
  · have hlt' : (cOf m).toNat < lenOf m := by simpa using hcd _ hc'.1
    simp only [Stop.Ok] at hpc'
    subst hpc'
    refine at76 hp hpre ⟨d1, _⟩ rfl (fix_of hF hm' hwf hdi1 hsi1 hsp1 rfl hcs1 hm1)
      ((hm'.regs .rdx _ hdx1).trans hdx) hlt' ?_
    rw [xAt2_odd hc ho]
    show _ = xor2 (d1.regs.get64 .rax, d1.regs.get64 .rcx) _
    rw [hm'.regs .rax _ hax1, hm'.regs .rcx _ hcx1, he0, he1]

/-- Back from `try_map`: what the tail's return needs. -/
structure AtR (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 65)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 32
  rbx : st.data.regs.get64 .rbx = B m + BitVec.ofNat 64 48
  w48 : word st.data.dmem (B m + BitVec.ofNat 64 48) = (xAt2 m.dmem (slOf m) (lenOf m) T (cOf m)).1
  w56 : word st.data.dmem (B m + BitVec.ofNat 64 56) = (xAt2 m.dmem (slOf m) (lenOf m) T (cOf m)).2
  w112 : word st.data.dmem (B m + BitVec.ofNat 64 112) = m.regs.get64 .rbx
  w120 : word st.data.dmem (B m + BitVec.ofNat 64 120) = word m.dmem (rspOf m)
  cs : ∀ r ∈ kept5, st.data.regs.get64 r = m.regs.get64 r
  frame : SameOutside m.dmem st.data.dmem (InRange (B m) 120)
  kept : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

/-- **The return** after `try_map`. -/
theorem afterR {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : AtR k m st) :
    Eventually (stepX) (Ret m) st := by
  have f0 := hpre.fNw
  unfold NoWrap at f0
  have hB := b_nat hpre
  let ER := Env.ofMachine st.data [(B m, 128)] (fun _ => 0) 0
  have hmB : Mapped st.data.dmem (B m) 128 := hpre.fMap.of_kept hA.kept
  have hwf : ER.WF := Env.wf_of ⟨⟨hmB, hpre.fNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match ER SR st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 32).symm, hA.rbx.trans (eval_ptr rfl 48).symm, trivial⟩
      trivial trivial trivial
  have hok := wR_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hax, hdx⟩, hsp⟩, hbx⟩, hk5⟩, hmem⟩ := hok
  have hl : ∀ o, o + 8 ≤ 128 → (Sym.load 0 o 8).eval ER = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmB ho
  refine walk_then hp wR hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 120 8).eval ER) := hpc'
  refine ⟨by rw [hpc0, hl 120 (by decide), hA.w120]; rfl, ?_, ?_, ?_, by rw [hd]; exact hA.frame, fun r hr => ?_,
    hd ▸ hA.kept, hm'.df.trans hA.df⟩
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp]
    refine (eval_ptr (env := ER) (r := 0) (sz := 128) rfl 128).trans ?_
    rw [← b120 m, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [hm'.regs .rax _ hax, hl 48 (by decide), hA.w48]
  · rw [hm'.regs .rdx _ hdx, hl 56 (by decide), hA.w56]
  · have hcases : r = .rbx ∨ r ∈ kept5 := by cases r <;> simp_all [calleeSaved, kept5]
    rcases hcases with rfl | hmem'
    · rw [hm'.regs .rbx _ hbx, hl 112 (by decide), hA.w112]
    · exact (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 r hmem'))).trans (hA.cs r hmem')

omit [XHostV] in
theorem kept5_cs : ∀ r ∈ kept5, calleeSaved r = true := by
  intro r hr
  simp only [kept5, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The tail**: the limbs' products by `A_t` staged, `try_map` called. -/
theorem tail37 {k : Nat} (hp : Placed code k) (htm : Spec (Labels.label tmL) ReduceMap.Pre ReduceMap.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (hpc : st.pc = Host.addrOf (k + 37)) (hF : Fix m st.data)
    {t : Nat} (ht : t < 64) (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 t)
    (hv : xAt2 m.dmem (slOf m) (lenOf m) T (cOf m) =
      (mulF64 (st.data.regs.get64 .rax) (K m t), mulF64 (st.data.regs.get64 .r8) (K m t))) :
    Eventually (stepX) (Ret m) st := by
  have f0 := hpre.fNw
  unfold NoWrap at f0
  have hB := b_nat hpre
  have hal := hpre.al
  let ET := Env.ofMachine st.data [(B m, 128), (T, 1536)] (fun _ => 0) (Host.addrOf (k + 65)).toBitVec
  have hmB : Mapped st.data.dmem (B m) 128 := hF.dmem ▸ hpre.fMap
  have hmT : Mapped st.data.dmem T 1536 := hF.dmem ▸ hpre.tMap
  have hwf : ET.WF := Env.wf_of ⟨⟨hmB, hpre.fNw⟩, ⟨hmT, hpre.tNw⟩, trivial⟩ (by simp [ET, hpre.tF.symm])
  have hm : Match ET STl st.data := by
    have h0 : Match ET (init [128, 1536] [(.rsp, .ptr 0 120)] [(cL, 1)] [(.reg .rdx, 64)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hF.rsp.trans ((b120 m).symm.trans
        (eval_ptr (env := ET) (r := 0) (sz := 128) rfl 120).symm), trivial⟩
        ⟨rfl, trivial⟩ ⟨show (st.data.regs.get64 .rdx).toNat < 64 by
          rw [hdx, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ht, trivial⟩ trivial
    refine h0.withAlign (r := 0) (k := 4) ?_
    rw [Env.base_eq (b := B m) (n := 128) rfl]
    show (B m).toNat % 16 = 0
    omega
  have hok := wT_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hsp⟩, hbx⟩, hk5⟩, w80⟩, w88⟩, w96⟩, w104⟩, w112⟩, hww⟩, hrg⟩ := hok
  have htab : (tabS 1 (.reg .rdx)).eval ET = K m t := tab_eq' hpre hF.dmem rfl ht hdx
  refine walk_then hp wT hwf ⟨rfl, rfl, trivial⟩ hpc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    trivial⟩
  · have hk1 : Kept m.dmem d1.dmem := hF.dmem ▸ hm1.kept hwf
    have hf1 : SameOutside st.data.dmem d1.dmem (InRange (B m + BitVec.ofNat 64 24) (120 - 24)) :=
      hm1.sameOutside_range hwf hww (r := 0) (sz := 128) (lo := 24) (hi := 120) rfl (hpre.fNw.mono (by decide))
        (by decide)
    have hw1 : ∀ o, o + 8 ≤ 128 → word d1.dmem (B m + BitVec.ofNat 64 o) = (loadSym wT.S0.mem 0 o 8).eval ET :=
      fun o ho => hm1.word hwf (r := 0) (sz := 128) (by rw [hrg]; rfl) rfl ho
    have hsp1 : rspOf d1 = B m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
    have hdi1 : d1.regs.get64 .rdi = B m + BitVec.ofNat 64 48 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 48)
    have hsi1 : d1.regs.get64 .rsi = B m + BitVec.ofNat 64 80 := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 80)
    have hbx1 : d1.regs.get64 .rbx = B m + BitVec.ofNat 64 48 := (hm1.regs .rbx _ hbx).trans (eval_ptr rfl 48)
    have hfr : ∀ o n, o + n ≤ 128 → 0 < n → Mapped d1.dmem (B m + BitVec.ofNat 64 o) n ∧
        NoWrap (B m + BitVec.ofNat 64 o) n :=
      fun o n h1 h2 => ⟨(hpre.fMap.shift h1).of_kept hk1, hpre.fNw.shift h1 h2⟩
    have hz : ReduceMap.zOf d1 = B m + BitVec.ofNat 64 8 := by
      unfold ReduceMap.zOf
      rw [hsp1]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hpreR : ReduceMap.Pre d1 := by
      have ap : ∀ o n o' n', o + n ≤ 128 → o' + n' ≤ 128 → 0 < n → 0 < n' → (o + n ≤ o' ∨ o' + n' ≤ o) →
          Apart (B m + BitVec.ofNat 64 o) n (B m + BitVec.ofNat 64 o') n' := fun o n o' n' h1 h2 h4 h5 h3 => by
        unfold Apart
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold ReduceMap.outOf; rw [hdi1]; exact (hfr 48 16 (by decide) (by decide)).1
      · unfold ReduceMap.outOf; rw [hdi1]; exact (hfr 48 16 (by decide) (by decide)).2
      · unfold ReduceMap.inOf; rw [hsi1]; exact (hfr 80 32 (by decide) (by decide)).1
      · unfold ReduceMap.inOf; rw [hsi1]; exact (hfr 80 32 (by decide) (by decide)).2
      · rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
      · rw [hz]; exact (hfr 8 24 (by decide) (by decide)).1
      · rw [hz]; exact (hfr 8 24 (by decide) (by decide)).2
      · unfold ReduceMap.outOf ReduceMap.inOf; rw [hdi1, hsi1]
        exact ap 48 16 80 32 (by decide) (by decide) (by decide) (by decide) (by decide)
      · unfold ReduceMap.outOf; rw [hdi1, hz]
        exact ap 48 16 8 24 (by decide) (by decide) (by decide) (by decide) (by decide)
      · unfold ReduceMap.inOf; rw [hsi1, hz]
        exact ap 80 32 8 24 (by decide) (by decide) (by decide) (by decide) (by decide)
    refine call_leaf hpc1 htm hpreR fun st2 hpc2 hsp2 hQ => ?_
    obtain ⟨hout, hf2, hsv2⟩ := hQ
    unfold ReduceMap.outOf ReduceMap.inOf at hout
    rw [hdi1, hsi1] at hout
    rw [hz] at hf2
    unfold ReduceMap.outOf at hf2
    rw [hdi1] at hf2
    have hv0 : word st2.data.dmem (B m + BitVec.ofNat 64 48) = mulF64 (st.data.regs.get64 .rax) (K m t) := by
      have h := hout 0 (by decide)
      simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, ← BitVec.ofNat_add] at h
      rw [hw1 80 (by decide), hw1 88 (by decide), w80, w88, pL_lane0, pL_lane1, htab] at h
      exact h
    have hv1 : word st2.data.dmem (B m + BitVec.ofNat 64 56) = mulF64 (st.data.regs.get64 .r8) (K m t) := by
      have h := hout 1 (by decide)
      simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, ← BitVec.ofNat_add] at h
      rw [hw1 96 (by decide), hw1 104 (by decide), w96, w104, pL_lane0, pL_lane1, htab] at h
      exact h
    have hst : ∀ o, 112 ≤ o → o + 8 ≤ 128 → word st2.data.dmem (B m + BitVec.ofNat 64 o) =
        word d1.dmem (B m + BitVec.ofNat 64 o) := fun o h1 h2 => hf2.word fun i hi => by
      rintro (h | h) <;> revert h <;> range_omega
    refine afterR hp hpre st2 ⟨hpc2, hsp2.trans (by rw [hsp1, BitVec.add_assoc, ← BitVec.ofNat_add]),
      (hsv2.1 .rbx rfl).trans hbx1, by rw [hv0, hv], by rw [hv1, hv], ?_, ?_, fun r hr => ?_, ?_,
      hk1.trans hsv2.2.1, hsv2.2.2.trans (hm1.df.trans hF.df)⟩
    · rw [hst 112 (by decide) (by decide), hw1 112 (by decide), w112]
      exact hF.cs .rbx rfl
    · rw [hst 120 (by decide) (by decide), hf1.word fun i hi => by range_omega, hF.dmem, b120]
    · exact (hsv2.1 r (kept5_cs r hr)).trans ((hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 r hr))).trans
        (hF.cs r (kept5_cs r hr)))
    · refine ((hF.dmem ▸ hf1 : SameOutside m.dmem d1.dmem _).trans hf2).mono fun p h => ?_
      rcases h with h | h | h
      · exact h.widen (by decide) (hpre.fNw.mono (by decide)) (by decide)
      · exact h.widen (by decide) (hpre.fNw.mono (by decide)) (by decide)
      · exact h.widen (by decide) (hpre.fNw.mono (by decide)) (by decide)
  · exfalso
    have h : flagS.eval ET = false := hc.1
    rw [flagS_set] at h
    exact absurd h (by decide)

/-- **At the second read**, `c` even: RAX, R8 the sum so far, RCX the index, RDX `t`. -/
theorem at34 {k : Nat} (hp : Placed code k) (htm : Spec (Labels.label tmL) ReduceMap.Pre ReduceMap.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (hpc : st.pc = Host.addrOf (k + 34)) (hF : Fix m st.data)
    {i t : Nat} (hcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 i) (hlt : i < lenOf m) (ht : t < 64)
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 t)
    (hv : xAt2 m.dmem (slOf m) (lenOf m) T (cOf m) =
      (mulF64 (st.data.regs.get64 .rax ^^^ (hAt2 m.dmem (slOf m) (lenOf m) i).1) (K m t),
        mulF64 (st.data.regs.get64 .r8 ^^^ (hAt2 m.dmem (slOf m) (lenOf m) i).2) (K m t))) :
    Eventually (stepX) (Ret m) st := by
  have hwf := wf2 hpre hF.dmem hlt
  have hm : Match (E2 m st.data i) SE st.data := matchE hpre .rcx hF.rsp hF.rdi hcx
  obtain ⟨he0, he1⟩ := elem2 hpre hF.dmem hlt (d := st.data)
  have hok := w34_ok
  simp only [Bool.and_eq_true, beq_iff_eq, keeps] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hcs⟩, hmem⟩, hsp⟩, hax⟩, h8⟩, hdx1⟩ := hok
  refine walk_then hp w34 hwf (by walk_ret) hpc hm ⟨fun ⟨d1, pc1⟩ ⟨hm', _, hpc'⟩ => ?_, trivial⟩
  simp only [Stop.Ok] at hpc'
  subst hpc'
  refine tail37 hp htm hpre ⟨d1, _⟩ rfl (fix_of hF hm' hwf hdi hsi hsp rfl hcs hmem) ht
    ((hm'.regs .rdx _ hdx1).trans hdx) ?_
  rw [hv]
  show _ = (mulF64 (d1.regs.get64 .rax) _, mulF64 (d1.regs.get64 .r8) _)
  rw [hm'.regs .rax _ hax, hm'.regs .r8 _ h8]
  show _ = (mulF64 (st.data.regs.get64 .rax ^^^ (Sym.load 0 0 8).eval _) _,
    mulF64 (st.data.regs.get64 .r8 ^^^ (Sym.load 0 8 8).eval _) _)
  rw [he0, he1]

omit [XHostV] in
/-- The second read's index and `t`, from `c`. -/
theorem idx_val [Labels] {E : Env} {c : BitVec 64} (hc : c ≠ 0) (hdx : (Sym.reg .rdx).eval E = c)
    {a : Sym} (ha : a.eval E = c - 1) :
    tzS.eval E = BitVec.ofNat 64 (tz c) ∧
      (Sym.bin .add .W64 (.bin .shl .W64 (.lit 1) tzS) a).eval E = c + (1#64 <<< tz c) - 1 := by
  have htz : tzS.eval E = BitVec.ofNat 64 (tz c) := tz_eval hdx
  refine ⟨htz, ?_⟩
  show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (tzS.eval E)) (a.eval E) = _
  rw [htz, ha, idx_eq c (ctz_lt hc)]

/-- **At the read of `h[c - 1]`, `c` even.** -/
theorem even8 {k : Nat} (hp : Placed code k) (htm : Spec (Labels.label tmL) ReduceMap.Pre ReduceMap.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 8)) (hF : Fix m st.data) (hcx : st.data.regs.get64 .rcx = cOf m - 1)
    (hdx : st.data.regs.get64 .rdx = cOf m) (hc : cOf m ≠ 0) (ho : ¬(cOf m).toNat % 2 = 1)
    (hlt : (cOf m).toNat - 1 < lenOf m) :
    Eventually (stepX) (Ret m) st := by
  have htl := ctz_lt hc
  have hwf := wf2 hpre hF.dmem hlt
  have hm : Match (E2 m st.data ((cOf m).toNat - 1)) SE st.data :=
    matchE hpre .rcx hF.rsp hF.rdi (hcx.trans ((ofn _).trans (by rw [m1_toNat hc])))
  obtain ⟨he0, he1⟩ := elem2 hpre hF.dmem hlt (d := st.data)
  obtain ⟨htz, hidx⟩ := idx_val (E := E2 m st.data ((cOf m).toNat - 1)) hc hdx (a := .reg .rcx) hcx
  have hok := w8_ok
  simp only [Bool.and_eq_true, beq_iff_eq, keeps] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hcs⟩, hmem⟩, hsp⟩, hax⟩, h8⟩, hdx1⟩, hcx1⟩ := hok
  have hcd : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 idx2S (.reg .rsi))).eval (E2 m st.data ((cOf m).toNat - 1)) =
      b → (!decide ((cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m)) = b := by
    intro b hb
    have h : (!(CmpOp.apply .ult .W64 (idx2S.eval (E2 m st.data ((cOf m).toNat - 1))) (st.data.regs.get64 .rsi))) =
      b := hb
    rw [ult_test, show idx2S.eval (E2 m st.data ((cOf m).toNat - 1)) = _ from hidx, hF.rsi] at h
    exact h
  have hx := xAt2_even (d := m.dmem) (P := slOf m) (len := lenOf m) (T := T) hc ho
  refine walk_then hp w8 hwf (by walk_ret) hpc hm ⟨fun ⟨d1, pc1⟩ ⟨hm', hc', hpc'⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
  · have hge : ¬(cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m := by simpa using hcd _ hc'.1
    simp only [Stop.Ok] at hpc'
    subst hpc'
    refine tail37 hp htm hpre ⟨d1, _⟩ rfl (fix_of hF hm' hwf hdi hsi hsp rfl hcs hmem) htl
      ((hm'.regs .rdx _ hdx1).trans htz) ?_
    rw [hx, hAt2_out hge]
    show _ = (mulF64 (d1.regs.get64 .rax) _, mulF64 (d1.regs.get64 .r8) _)
    rw [hm'.regs .rax _ hax, hm'.regs .r8 _ h8, he0, he1]
    simp only [xor2, xz, K]
  · have hlt' : (cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m := by simpa using hcd _ hc'.1
    simp only [Stop.Ok] at hpc'
    subst hpc'
    refine at34 hp htm hpre ⟨d1, _⟩ rfl (fix_of hF hm' hwf hdi hsi hsp rfl hcs hmem)
      ((hm'.regs .rcx _ hcx1).trans (hidx.trans (ofn _))) hlt' htl ((hm'.regs .rdx _ hdx1).trans htz) ?_
    rw [hx]
    show _ = (mulF64 (d1.regs.get64 .rax ^^^ _) _, mulF64 (d1.regs.get64 .r8 ^^^ _) _)
    rw [hm'.regs .rax _ hax, hm'.regs .r8 _ h8, he0, he1]
    rfl

/-- **The contract**: placed anywhere, `x_at` returns `x_at(h, c)`, `try_map`'s contract a hypothesis. -/
theorem spec {k : Nat} (hp : Placed code k) (htm : Spec (Labels.label tmL) ReduceMap.Pre ReduceMap.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  let EA := Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0
  have hwf : EA.WF := Env.wf_of ⟨⟨kMap hpre, kNw hpre⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EA SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hF0 : Fix m m := ⟨rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
  have k0 := wA0; have k1 := wA1; have k2 := wA2; have k3 := wA3; have k4 := wA4
  simp only [Bool.and_eq_true, beq_iff_eq, keeps] at k0 k1 k2 k3 k4
  obtain ⟨⟨⟨⟨hax0, hdx0⟩, hsp0⟩, hcs0⟩, hm0⟩ := k0
  obtain ⟨⟨⟨⟨hax1, hdx1⟩, hsp1⟩, hcs1⟩, hm1⟩ := k1
  obtain ⟨⟨⟨⟨⟨⟨⟨hdi2, hsi2⟩, hcs2⟩, hm2⟩, hsp2⟩, hax2⟩, hcx2⟩, hdx2⟩ := k2
  obtain ⟨⟨⟨⟨⟨⟨hdi3, hsi3⟩, hcs3⟩, hm3⟩, hsp3⟩, hcx3⟩, hdx3⟩ := k3
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hdi4, hsi4⟩, hcs4⟩, hm4⟩, hsp4⟩, hax4⟩, h84⟩, hcx4⟩, hdx4⟩ := k4
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval EA = b →
      decide (cOf m = 0) = b := fun b hb => (zero_test (cOf m)).symm.trans hb
  have hodd : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rdx) (.lit 1)) (.lit 0))).eval EA = b →
      decide ((cOf m).toNat % 2 = 1) = b := fun b hb => (odd_test (cOf m)).symm.trans hb
  have hm1v : m1S.eval EA = cOf m - 1 := m1_eq (cOf m)
  have hmo : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 m1S (.reg .rsi))).eval EA = b →
      (cOf m ≠ 0 → (!decide ((cOf m).toNat - 1 < lenOf m)) = b) := by
    intro b hb hc
    have h : (!(CmpOp.apply .ult .W64 (m1S.eval EA) (m.regs.get64 .rsi))) = b := hb
    rw [ult_test, hm1v, m1_toNat hc] at h
    exact h
  have hcc : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rdx) (.reg .rsi))).eval EA = b →
      (!decide ((cOf m).toNat < lenOf m)) = b := fun b hb => (ult_test _ _).symm.trans hb
  have hix : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 idxS (.reg .rsi))).eval EA = b → cOf m ≠ 0 →
      (!decide ((cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m)) = b := by
    intro b hb hc
    have h : (!(CmpOp.apply .ult .W64 (idxS.eval EA) (m.regs.get64 .rsi))) = b := hb
    rw [ult_test, show idxS.eval EA = _ from (idx_val (E := EA) hc rfl hm1v).2] at h
    exact h
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, fun ⟨d, pc⟩ ⟨hm', hc, hpc'⟩ => ?_, fun ⟨d, pc⟩ ⟨hm', hc, hpc'⟩ => ?_,
    fun ⟨d, pc⟩ ⟨hm', hc, hpc'⟩ => ?_, fun ⟨d, pc⟩ ⟨hm', hc, hpc'⟩ => ?_, fun ⟨d, pc⟩ ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · -- `c = 0`.
    have h0 : cOf m = 0 := by simpa using hz _ hc.1
    refine retE hpre hwf hm' (r := 0) rfl hF0 hsp0 hcs0 hm0 hpc' ?_ ?_
    · rw [hm'.regs .rax _ hax0]; simp only [xAt2, h0, ↓reduceIte]; rfl
    · rw [hm'.regs .rdx _ hdx0]; simp only [xAt2, h0, ↓reduceIte]; rfl
  · -- `c` odd, both reads past the end.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.2.1
    have ho : (cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.2.1
    have hge1 : ¬(cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.2.1 hc0
    have hge : ¬(cOf m).toNat < lenOf m := by simpa using hcc _ hc.1
    refine retE hpre hwf hm' (r := 0) rfl hF0 hsp1 hcs1 hm1 hpc' ?_ ?_
    · rw [hm'.regs .rax _ hax1, xAt2_odd hc0 ho, hAt2_out hge1, hAt2_out hge]; simp only [xor2, xz]; rfl
    · rw [hm'.regs .rdx _ hdx1, xAt2_odd hc0 ho, hAt2_out hge1, hAt2_out hge]; simp only [xor2, xz]; rfl
  · -- `c` odd, `h[c - 1]` past the end, `h[c]` read.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.2.1
    have ho : (cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.2.1
    have hge1 : ¬(cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.2.1 hc0
    have hlt : (cOf m).toNat < lenOf m := by simpa using hcc _ hc.1
    simp only [Stop.Ok] at hpc'
    subst hpc'
    refine at76 hp hpre ⟨d, _⟩ rfl (fix_of hF0 hm' hwf hdi2 hsi2 hsp2 rfl hcs2 hm2) (hm'.regs .rdx _ hdx2) hlt ?_
    rw [xAt2_odd hc0 ho, hAt2_out hge1]
    show _ = xor2 (d.regs.get64 .rax, d.regs.get64 .rcx) _
    rw [hm'.regs .rax _ hax2, hm'.regs .rcx _ hcx2]
    rfl
  · -- `c` odd, `h[c - 1]` read.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.1
    have ho : (cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.1
    have hlt : (cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.1 hc0
    simp only [Stop.Ok] at hpc'
    subst hpc'
    exact odd20 hp hpre ⟨d, _⟩ rfl (fix_of hF0 hm' hwf hdi3 hsi3 hsp3 rfl hcs3 hm3)
      ((hm'.regs .rcx _ hcx3).trans hm1v) (hm'.regs .rdx _ hdx3) hc0 ho hlt
  · -- `c` even, both reads past the end.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.2.1
    have ho : ¬(cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.2.1
    have hge1 : ¬(cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.2.1 hc0
    have hge : ¬(cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m := by simpa using hix _ hc.1 hc0
    obtain ⟨htz, -⟩ := idx_val (E := EA) hc0 rfl hm1v
    simp only [Stop.Ok] at hpc'
    subst hpc'
    refine tail37 hp htm hpre ⟨d, _⟩ rfl (fix_of hF0 hm' hwf hdi4 hsi4 hsp4 rfl hcs4 hm4) (ctz_lt hc0)
      ((hm'.regs .rdx _ hdx4).trans htz) ?_
    rw [xAt2_even hc0 ho, hAt2_out hge1, hAt2_out hge]
    show _ = (mulF64 (d.regs.get64 .rax) _, mulF64 (d.regs.get64 .r8) _)
    rw [hm'.regs .rax _ hax4, hm'.regs .r8 _ h84]
    simp only [xor2, xz]
    rfl
  · -- `c` even, `h[c - 1]` past the end, the second read.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.2.1
    have ho : ¬(cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.2.1
    have hge1 : ¬(cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.2.1 hc0
    have hlt : (cOf m + (1#64 <<< tz (cOf m)) - 1).toNat < lenOf m := by simpa using hix _ hc.1 hc0
    obtain ⟨htz, hidx⟩ := idx_val (E := EA) hc0 rfl hm1v
    simp only [Stop.Ok] at hpc'
    subst hpc'
    refine at34 hp htm hpre ⟨d, _⟩ rfl (fix_of hF0 hm' hwf hdi4 hsi4 hsp4 rfl hcs4 hm4)
      ((hm'.regs .rcx _ hcx4).trans (hidx.trans (ofn _))) hlt (ctz_lt hc0) ((hm'.regs .rdx _ hdx4).trans htz) ?_
    rw [xAt2_even hc0 ho, hAt2_out hge1]
    show _ = (mulF64 (d.regs.get64 .rax ^^^ _) _, mulF64 (d.regs.get64 .r8 ^^^ _) _)
    rw [hm'.regs .rax _ hax4, hm'.regs .r8 _ h84]
    rfl
  · -- `c` even, `h[c - 1]` read.
    have hc0 : cOf m ≠ 0 := by simpa using hz _ hc.2.2.1
    have ho : ¬(cOf m).toNat % 2 = 1 := by simpa using hodd _ hc.2.1
    have hlt : (cOf m).toNat - 1 < lenOf m := by simpa using hmo _ hc.1 hc0
    simp only [Stop.Ok] at hpc'
    subst hpc'
    exact even8 hp htm hpre ⟨d, _⟩ rfl (fix_of hF0 hm' hwf hdi3 hsi3 hsp3 rfl hcs3 hm3)
      ((hm'.regs .rcx _ hcx3).trans hm1v) (hm'.regs .rdx _ hdx3) hc0 ho hlt

end

end

end X86.Pilot.XmulXAtF128
