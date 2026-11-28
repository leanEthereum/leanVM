module

public import X86.Sym
public import X86.Sym.LaneSimp
public import X86.Sym.XorNorm
public import X86.Spec.Mem
public import X86.Spec.Word
public import X86.Code.F.Multilinear_poly_eval
public meta import X86.Code.F.Multilinear_poly_eval
public meta import X86.Sym

/-!
# Pilot: `multilinear::poly_eval`, a loop

`poly_eval(coeffs, point)` (`crates/stable_prover/primitives/src/multilinear.rs`): Horner's rule over the
coefficients, constant first, in `F128`, its multiplication `lanes::mul` inlined.
-/

namespace X86.Pilot.PolyEval

open X86.Sym

@[expose] public section

/-! ## The model: the Rust, intrinsic by intrinsic -/

/-- An `__m128i`. -/
abbrev V := BitVec 128

/-- `_mm_clmulepi64_si128::<IMM>`. -/
def clmul (imm : Nat) (a b : V) : V := BitVec.clmulLanes a b (BitVec.ofNat 8 imm)
/-- `_mm_shuffle_epi32::<0x4E>`, the qwords swapped. -/
def shuffle4E (a : V) : V := a.shuffleDwords (BitVec.ofNat 8 0x4E)
/-- `_mm_slli_epi64::<N>`. -/
def slli64 (n : Nat) (a : V) : V := a.mapLanes 64 fun v => if n < 64 then v <<< n else 0#64
/-- `_mm_srli_epi64::<N>`. -/
def srli64 (n : Nat) (a : V) : V := a.mapLanes 64 fun v => if n < 64 then v >>> n else 0#64
/-- `_mm_slli_si128::<8>`. -/
def slli128_8 (a : V) : V := a.shiftBytesLeft 8
/-- `_mm_unpacklo_epi64`, `_mm_unpackhi_epi64`. -/
def unpacklo (a b : V) : V := BitVec.unpackLanes 64 false a b
def unpackhi (a b : V) : V := BitVec.unpackLanes 64 true a b
/-- `_mm_shuffle_epi8(t, m)`. -/
def shuffleEpi8 (t m : V) : V := t.shuffleBytes m

/-- `lanes::mul(a, b)` (`crates/stable_prover/primitives/src/field/lanes/x86.rs`), `g` the table `G_SPILL`. -/
def mulF128 (g a b : V) : V :=
  let sum := fun x => x ^^^ shuffle4E x
  let p0 := clmul 0x00 a b
  let p1 := clmul 0x11 a b
  let p01 := clmul 0x00 (sum a) (sum b)
  let timesX := slli64 1 p1 ||| slli128_8 (srli64 63 p1)
  let d0 := p0 ^^^ p1
  let d1 := (p01 ^^^ d0) ^^^ timesX
  let lo := unpacklo d0 d1
  let hi := unpackhi d0 d1
  let z := hi ^^^ slli64 1 hi
  let gSpill := shuffleEpi8 g (srli64 60 hi)
  (lo ^^^ z) ^^^ (slli64 3 z ^^^ gSpill)

/-- `poly_eval(coeffs, point)`: Horner's rule, constant first. -/
def polyEval (g : V) (coeffs : List V) (point : V) : V :=
  coeffs.foldr (fun c acc => mulF128 g acc point ^^^ c) 0

/-! ## The blocks -/

/-- The entry block's state: the constant table `G_SPILL` at its label, region 0. -/
def S0 : SState := (init [16] [] [(".LCPI319_0", 0)]).withAlign 0 4

sym_block entry := exec X86.Code.F.Multilinear_poly_eval.b0 S0

/-- The loop body's state: the coefficient it reads, 16 bytes ending at RDI + RSI, region 0. -/
def SL : SState := init [16] [] [] [] [(.bin .add .W64 (.reg .rdi) (.reg .rsi), 0, 16)]

sym_block body := exec X86.Code.F.Multilinear_poly_eval.b1 SL

/-- The `ret` block's state: the return address at RSP, region 0. -/
def SR : SState := init [8] [(.rsp, .ptr 0 0)]

sym_block exit := exec X86.Code.F.Multilinear_poly_eval.b2 SR

/-! ## One iteration -/

set_option hygiene false in
/-- The machine's value of one iteration as the model's: lanes to scalars, then XORs to a normal form. -/
macro "iteration" h:ident ht:ident : tactic => `(tactic| (
  rw [body] at $h:ident
  simp only [Option.some.injEq, Prod.mk.injEq] at $h:ident
  obtain ⟨h1, -⟩ := $h:ident
  subst h1
  simp only [SState.reg, Option.getD_some, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
    Reg64.idx] at $ht:ident
  subst $ht:ident
  simp only [Sym.eval, VSym.eval, VUn.apply, VBin.apply, BinOp.apply, low_W64, ext_W64, mulF128, clmul, shuffle4E,
    slli64, srli64, slli128_8, unpacklo, unpackhi, shuffleEpi8, vlow_vext, BitVec.zeroExtend_eq_setWidth]
  rw [hg]
  conv => lhs; rw [BitVec.shuffleBytes_lanes]
  conv => rhs; rw [BitVec.shuffleBytes_lanes]
  lane_simp
  rw [hA0, hA1, hx0, hx1, hs]
  simp only [BitVec.or_zero, BitVec.zero_or, xorNorm]))

section
variable [Labels] {env : Env} {S' : SState} {x : Exit} (G A X : V)
  (hA0 : env.regs .rax = A.extractLsb' 0 64) (hA1 : env.regs .rdx = A.extractLsb' 64 64)
  (hx0 : (env.zmms .mm0).extractLsb' 0 64 = X.extractLsb' 0 64)
  (hx1 : (env.zmms .mm0).extractLsb' 64 64 = X.extractLsb' 64 64)
  (hs : (env.zmms .mm1).extractLsb' 0 64 = X.extractLsb' 0 64 ^^^ X.extractLsb' 64 64)
  (hg : vlow .W128 (env.zmms .mm2) = G)
include hA0 hA1 hx0 hx1 hs hg

/-- **One iteration's RAX**: the low half of the accumulator times the point, plus the coefficient's. -/
theorem body_rax (h : exec X86.Code.F.Multilinear_poly_eval.b1 SL = some (S', x)) {t : Sym}
    (ht : S'.reg .rax = some t) : t.eval env = (mulF128 G A X).extractLsb' 0 64 ^^^ env.load 0 0 8 := by
  iteration h ht

/-- **One iteration's RDX**: the high half. -/
theorem body_rdx (h : exec X86.Code.F.Multilinear_poly_eval.b1 SL = some (S', x)) {t : Sym}
    (ht : S'.reg .rdx = some t) : t.eval env = (mulF128 G A X).extractLsb' 64 64 ^^^ env.load 0 8 8 := by
  iteration h ht

end


/-! ## The loop -/

/-- The 16 bytes at `a`, the low 8 first. -/
def word128 (d : DataMem) (a : BitVec 64) : V := word d (a + BitVec.ofNat 64 8) ++ word d a

open X86.Code.F.Multilinear_poly_eval

section
variable [Host]

/-- Where `G_SPILL` is. -/
def tableAddr : BitVec 64 := (Labels.label ".LCPI319_0").toBitVec

/-- The coefficients, RSI of them from RDI. -/
def coeffs (m : MachineData) : List V :=
  (List.range (reg m .rsi).toNat).map fun i => word128 m.dmem (reg m .rdi + BitVec.ofNat 64 (16 * i))

/-- The point, RDX then RCX. -/
def point (m : MachineData) : V := reg m .rcx ++ reg m .rdx

/-- The accumulator once the coefficients from `j` are read. -/
def acc (m : MachineData) (j : Nat) : V := polyEval (word128 m.dmem tableAddr) ((coeffs m).drop j) (point m)

/-- The precondition: `n ≥ 1` coefficients, mapped from RDI; `G_SPILL` mapped and 16-byte aligned; the return
address mapped; none wrapping around. -/
def Pre (m : MachineData) : Prop :=
  let n := (reg m .rsi).toNat
  1 ≤ n ∧ 16 * n < 2 ^ 64 ∧ Mapped m.dmem (reg m .rdi) (16 * n) ∧ NoWrap (reg m .rdi) (16 * n) ∧
  Mapped m.dmem tableAddr 16 ∧ NoWrap tableAddr 16 ∧ tableAddr.toNat % 2 ^ 4 = 0 ∧
  Mapped m.dmem (rspOf m) 8 ∧ NoWrap (rspOf m) 8

/-- The invariant at the loop's head, `j` coefficients still to read. -/
def Inv (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + b1Offset) ∧ 1 ≤ j ∧ j ≤ (reg m .rsi).toNat ∧
  reg st.data .rsi = BitVec.ofNat 64 (16 * j) ∧ reg st.data .rdi = reg m .rdi ∧ rspOf st.data = rspOf m ∧
  st.data.dmem = m.dmem ∧ reg st.data .rax = (acc m j).extractLsb' 0 64 ∧
  reg st.data .rdx = (acc m j).extractLsb' 64 64 ∧
  (st.data.zmms.get512 .mm0).extractLsb' 0 64 = (point m).extractLsb' 0 64 ∧
  (st.data.zmms.get512 .mm0).extractLsb' 64 64 = (point m).extractLsb' 64 64 ∧
  (st.data.zmms.get512 .mm1).extractLsb' 0 64 = (point m).extractLsb' 0 64 ^^^ (point m).extractLsb' 64 64 ∧
  vlow .W128 (st.data.zmms.get512 .mm2) = word128 m.dmem tableAddr

/-- Where the loop leaves: at `ret`, the result in RAX and RDX. -/
def AtRet (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + b2Offset) ∧ rspOf st.data = rspOf m ∧ st.data.dmem = m.dmem ∧
  reg st.data .rax = (acc m 0).extractLsb' 0 64 ∧ reg st.data .rdx = (acc m 0).extractLsb' 64 64

/-- One step of Horner's rule. -/
theorem acc_pred (m : MachineData) {j : Nat} (h1 : 1 ≤ j) (hj : j ≤ (reg m .rsi).toNat) :
    acc m (j - 1) = mulF128 (word128 m.dmem tableAddr) (acc m j) (point m) ^^^
      word128 m.dmem (reg m .rdi + BitVec.ofNat 64 (16 * (j - 1))) := by
  have hl : j - 1 < (coeffs m).length := by simp [coeffs]; omega
  unfold acc
  rw [List.drop_eq_getElem_cons hl, show j - 1 + 1 = j by omega]
  simp [polyEval, coeffs]

/-- The coefficient iteration `j` reads: mapped, apart from wrapping around. -/
theorem coeff_mapped {m : MachineData} (hpre : Pre m) {j : Nat} (h1 : 1 ≤ j) (hj : j ≤ (reg m .rsi).toNat) :
    Mapped m.dmem (reg m .rdi + BitVec.ofNat 64 (16 * (j - 1))) 16 ∧
      NoWrap (reg m .rdi + BitVec.ofNat 64 (16 * (j - 1))) 16 := by
  obtain ⟨-, hn, hmap, hnw, -⟩ := hpre
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [← add_ofNat_add]
    exact hmap _ (by omega)
  · unfold NoWrap at hnw ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- **One iteration**: from the loop's head with `j` coefficients to read, the machine reaches the head with
`j - 1`, or `ret` after the last. -/
theorem loop_step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (j : Nat) (st : MachineState)
    (hI : Inv k m j st) :
    Eventually (step1 Host.exe) (fun st' => AtRet k m st' ∨ ∃ j' < j, Inv k m j' st') st := by
  obtain ⟨hpc, hj1, hjn, hrsi, hrdi, hrsp, hmem, hrax, hrdx, hx0, hx1, hs, hg⟩ := hI
  obtain ⟨d, pc⟩ := st
  simp only at hpc hrsi hrdi hrsp hmem hrax hrdx hx0 hx1 hs hg
  subst hpc
  have hn : 16 * (reg m .rsi).toNat < 2 ^ 64 := hpre.2.1
  have hnw : (reg m .rdi).toNat + 16 * (reg m .rsi).toNat ≤ 2 ^ 64 := hpre.2.2.2.1
  let B := reg m .rdi + BitVec.ofNat 64 (16 * (j - 1))
  obtain ⟨hmapB, hnwB⟩ := coeff_mapped hpre hj1 hjn
  have hmapB' : Mapped d.dmem B 16 := hmem ▸ hmapB
  let R : List (BitVec 64 × Nat) := [(B, 16)]
  have hwf : (Env.ofMachine d R).WF := Env.wf_of ⟨⟨hmapB', hnwB⟩, trivial⟩ (by simp [R])
  have hm : Match (Env.ofMachine d R) SL d := by
    refine match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    show d.regs.get64 .rdi + d.regs.get64 .rsi = B + BitVec.ofInt 64 16
    rw [show d.regs.get64 .rdi = reg m .rdi from hrdi, show d.regs.get64 .rsi = _ from hrsi,
      show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 by decide]
    apply BitVec.eq_of_toNat_eq
    simp only [B, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    omega
  have hk : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk body hwf (fun l h => by cases h) hm fun st' hm' hpc' => .done _ ?_
  have hb1 : b1.length = 31 := by decide +kernel
  have hlen : k + b1Offset + b1.length = k + b2Offset := by rw [hb1]; show k + 10 + 31 = k + 41; omega
  have hlab : Labels.label ".LMultilinear_poly_eval_1" = Host.addrOf (k + b1Offset) := hp.label l_1_at
  have hdmem : st'.data.dmem = m.dmem := (Match.dmem_eq hm' hwf rfl).trans hmem
  have hcoef0 : (Env.ofMachine d R).load 0 0 8 = (word128 m.dmem B).extractLsb' 0 64 := by
    rw [load_eq rfl hmapB' (by decide), BitVec.add_zero, hmem]
    unfold word128
    rw [BitVec.extractLsb'_append64_lo]
  have hcoef8 : (Env.ofMachine d R).load 0 8 8 = (word128 m.dmem B).extractLsb' 64 64 := by
    rw [load_eq rfl hmapB' (by decide), hmem]
    unfold word128
    rw [BitVec.extractLsb'_append64_hi]
  have hacc := acc_pred m hj1 hjn
  have hax : reg st'.data .rax = (acc m (j - 1)).extractLsb' 0 64 := by
    rw [hacc, BitVec.extractLsb'_xor, ← hcoef0]
    exact (hm'.regs .rax _ rfl).trans
      (body_rax (env := Env.ofMachine d R) (word128 m.dmem tableAddr) (acc m j) (point m) hrax hrdx hx0 hx1 hs hg body rfl)
  have hdx : reg st'.data .rdx = (acc m (j - 1)).extractLsb' 64 64 := by
    rw [hacc, BitVec.extractLsb'_xor, ← hcoef8]
    exact (hm'.regs .rdx _ rfl).trans
      (body_rdx (env := Env.ofMachine d R) (word128 m.dmem tableAddr) (acc m j) (point m) hrax hrdx hx0 hx1 hs hg body rfl)
  have hsp : rspOf st'.data = rspOf m := (hm'.regs .rsp _ rfl).trans hrsp
  have hdi : reg st'.data .rdi = reg m .rdi := (hm'.regs .rdi _ rfl).trans hrdi
  have hsi : reg st'.data .rsi = BitVec.ofNat 64 (16 * (j - 1)) := by
    refine (hm'.regs .rsi _ rfl).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show d.regs.get64 .rsi = _ from hrsi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    omega
  have hv0 : st'.data.zmms.get512 .mm0 = d.zmms.get512 .mm0 := hm'.vregs .mm0 _ rfl
  have hv1 : st'.data.zmms.get512 .mm1 = d.zmms.get512 .mm1 := hm'.vregs .mm1 _ rfl
  have hv2 : st'.data.zmms.get512 .mm2 = d.zmms.get512 .mm2 := hm'.vregs .mm2 _ rfl
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at hpc'
  rw [show d.regs.get64 .rsi = _ from hrsi, hlab, hlen] at hpc'
  by_cases h1 : j = 1
  · subst h1
    left
    have hz : (BitVec.ofNat 64 18446744073709551600 + BitVec.ofNat 64 (16 * 1) == BitVec.ofNat 64 0) = true := by
      decide
    rw [hz] at hpc'
    exact ⟨hpc', hsp, hdmem, hax, hdx⟩
  · right
    have hz : (BitVec.ofNat 64 18446744073709551600 + BitVec.ofNat 64 (16 * j) == BitVec.ofNat 64 0) = false := by
      rw [beq_eq_false_iff_ne]
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    rw [hz] at hpc'
    refine ⟨j - 1, by omega, hpc', by omega, by omega, hsi, hdi, hsp, hdmem, hax, hdx, ?_, ?_, ?_, ?_⟩
    · exact (congrArg (BitVec.extractLsb' 0 64) hv0).trans hx0
    · exact (congrArg (BitVec.extractLsb' 64 64) hv0).trans hx1
    · exact (congrArg (BitVec.extractLsb' 0 64) hv1).trans hs
    · exact (congrArg (vlow .W128) hv2).trans hg

/-- The postcondition: RAX and RDX the halves of `poly_eval(coeffs, point)`. -/
def Post (m m' : MachineData) : Prop :=
  reg m' .rax = (acc m 0).extractLsb' 0 64 ∧ reg m' .rdx = (acc m 0).extractLsb' 64 64

/-- **The entry block**: from the entry, the machine reaches the loop's head with every coefficient to read. -/
theorem entry_step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => Inv k m (reg m .rsi).toNat st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨h1, hn, -, -, hmapT, hnwT, halT, -⟩ := hpre
  let R : List (BitVec 64 × Nat) := [(tableAddr, 16)]
  have hwf : (Env.ofMachine m R).WF := Env.wf_of ⟨⟨hmapT, hnwT⟩, trivial⟩ (by simp [R])
  have hm0 : Match (Env.ofMachine m R) (init [16] [] [(".LCPI319_0", 0)]) m :=
    match_ofMachine (by exact ⟨rfl, trivial⟩) trivial (by exact ⟨rfl, trivial⟩) trivial trivial
  have hm : Match (Env.ofMachine m R) S0 m := hm0.withAlign (r := 0) halT
  have hk : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hb0 : b0.length = 10 := by decide +kernel
  refine exec_then hk entry hwf (fun l h => by cases h) hm fun st hm' hpc => .done _ ?_
  simp only [PcOk] at hpc
  have hT0 : (Env.ofMachine m R).load 0 0 8 = word m.dmem tableAddr := by
    rw [load_eq rfl hmapT (by decide), BitVec.add_zero]
  have hT8 : (Env.ofMachine m R).load 0 8 8 = word m.dmem (tableAddr + BitVec.ofNat 64 8) :=
    load_eq rfl hmapT (by decide)
  have hdrop : (coeffs m).drop (reg m .rsi).toNat = [] := List.drop_eq_nil_of_le (by simp [coeffs])
  have hacc : acc m (reg m .rsi).toNat = 0 := by simp only [acc, hdrop, polyEval, List.foldr_nil]
  refine ⟨?_, h1, Nat.le_refl _, ?_, (hm'.regs .rdi _ rfl), (hm'.regs .rsp _ rfl), Match.dmem_eq hm' hwf rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc, hb0]
  · refine (hm'.regs .rsi _ rfl).trans ?_
    simp only [Sym.eval, BinOp.apply, Env.ofMachine_regs, shiftCount, low, ext]
    apply BitVec.eq_of_toNat_eq
    simp [Width.bits, shiftMask, Nat.shiftLeft_eq, reg]
    omega
  · rw [hacc]; exact (hm'.regs .rax _ rfl).trans (by simp [Sym.eval])
  · rw [hacc]; exact (hm'.regs .rdx _ rfl).trans (by simp [Sym.eval])
  · rw [hm'.vregs .mm0 _ rfl]
    simp only [VSym.eval, VBin.apply, Sym.eval, BitVec.zeroExtend_eq_setWidth, point]
    lane_simp
    rfl
  · rw [hm'.vregs .mm0 _ rfl]
    simp only [VSym.eval, VBin.apply, Sym.eval, BitVec.zeroExtend_eq_setWidth, point]
    lane_simp
    rfl
  · rw [hm'.vregs .mm1 _ rfl]
    simp only [VSym.eval, VBin.apply, Sym.eval, BitVec.zeroExtend_eq_setWidth, point]
    lane_simp
    rfl
  · rw [hm'.vregs .mm2 _ rfl]
    apply BitVec.eq_of_lanes128
    all_goals simp only [VSym.eval, VUn.apply, Sym.eval, BitVec.zeroExtend_eq_setWidth, word128]
    all_goals lane_simp
    · exact hT0
    · exact hT8

/-- **The `ret` block**: from it, the machine returns with the result. -/
theorem exit_step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hA : AtRet k m st) :
    Eventually (step1 Host.exe)
      (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) st := by
  obtain ⟨hpc, hsp, hmem, hax, hdx⟩ := hA
  obtain ⟨d, pc⟩ := st
  simp only at hpc hsp hmem hax hdx
  subst hpc
  have hmapS : Mapped d.dmem (rspOf d) 8 := hsp ▸ hmem ▸ hpre.2.2.2.2.2.2.2.1
  have hnwS : NoWrap (rspOf d) 8 := hsp ▸ hpre.2.2.2.2.2.2.2.2
  let R : List (BitVec 64 × Nat) := [(rspOf d, 8)]
  have hwf : (Env.ofMachine d R).WF := Env.wf_of ⟨⟨hmapS, hnwS⟩, trivial⟩ (by simp [R])
  have hm : Match (Env.ofMachine d R) SR d :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨(BitVec.add_zero _).symm.trans rfl, trivial⟩ trivial trivial trivial
  have hk : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk exit hwf (fun l h => by cases h) hm fun st' hm' hpc' => .done _ ⟨?_, ?_, ?_, ?_⟩
  · simp only [PcOk, Sym.eval] at hpc'
    rw [hpc', load_eq (r := 0) rfl hmapS (by decide), BitVec.add_zero, hmem, hsp]
    rfl
  · exact (hm'.regs .rsp _ rfl).trans (by show rspOf d + BitVec.ofInt 64 8 = _; rw [hsp]; rfl)
  · exact (hm'.regs .rax _ rfl).trans hax
  · exact (hm'.regs .rdx _ rfl).trans hdx

/-- **The contract**: placed anywhere, `poly_eval` returns with Horner's value of the coefficients at the point. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry_step hp hpre) fun st hI => ?_
  refine Eventually.bind (Sym.loop (Inv k m) (fun j st h => loop_step hp hpre j st h) hI) fun st hA => ?_
  exact exit_step hp hpre st hA

end

end

end X86.Pilot.PolyEval
