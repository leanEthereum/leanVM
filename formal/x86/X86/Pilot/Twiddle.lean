module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.Twiddle
public meta import X86.Code.F.Twiddle
public meta import X86.Sym

/-!
# Pilot: `AdditiveNttF64::twiddle`, an NTT twiddle

`twiddle(&self, layer, block)` (`crates/stable_prover/pcs/src/ntt.rs`): the XOR of the words of row
`i = dim - layer - 1` at the positions `j < layer` of `block`'s set bits. One walk to the loop's head (or the return
for `layer = 0`, or the bounds' trap), one walk per turn, the turn's word a region of its own.
-/

namespace X86.Pilot.Twiddle

open X86.Sym X86.Code.F.Twiddle

@[expose] public section

/-- At the entry: `self` (region 0), the return address (region 1). -/
def T0 : SState := init [32, 8] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 0)]

/-- The turn's load address, `RCX + 8 RDI`. -/
def adS : Sym := .bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rdi) (.lit 8))

/-- At the loop's head: the turn's word (region 0), the return address (region 1). -/
def TL : SState := (init [8, 8] [(.rsp, .ptr 1 0)]).withAlias adS 0 0

sym_walk tA := run code jumps [20] 0 T0
sym_walk tL := run code jumps [20] 20 TL

/-- The row's offset, as the entry computes it: `dim * i - (i + 1) * i / 2`, `i = dim - layer - 1`. -/
def subS : Sym := .bin .sub .W64 (.load 0 24 8) (.reg .rsi)
def iS : Sym := .bin .add .W64 subS (.lit 18446744073709551615)
def stS : Sym := .bin .sub .W64 (.bin .mul .W64 (.load 0 24 8) iS) (.bin .shr .W64 (.bin .mul .W64 subS iS) (.lit 1))
/-- The row's address. -/
def rowS : Sym := .bin .add .W64 (.load 0 8 8) (.bin .shl .W64 stS (.lit 3))
/-- What the row leaves from its offset. -/
def remS : Sym := .bin .sub .W64 (.load 0 16 8) stS

/-- The callee-saved registers as at the walk's start. -/
def csOk (S : SState) : Bool := ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64).all fun q => S.reg q == some (.reg q)

theorem tA_ok : (tA.S3.reg .rcx == some rowS && tA.S3.reg .rax == some (.lit 0) && tA.S3.reg .rdi == some (.lit 0) &&
    tA.S3.reg .rdx == some (.reg .rdx) && tA.S3.reg .rsi == some (.reg .rsi) && tA.S3.reg .rsp == some (.ptr 1 0) &&
    csOk tA.S3 && tA.S3.mem == [] && tA.S2.reg .rax == some (.lit 0) && tA.S2.reg .rsp == some (.ptr 1 8) &&
    csOk tA.S2 && tA.S2.mem == []) = true := by decide +kernel

theorem tL_ok : (([tL.S0, tL.S1, tL.S2, tL.S3].all fun S => S.reg .rcx == some (.reg .rcx) &&
      S.reg .rdx == some (.reg .rdx) && S.reg .rsi == some (.reg .rsi) &&
      S.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) && csOk S && S.mem == []) &&
    tL.S0.reg .rsp == some (.ptr 1 0) && tL.S2.reg .rsp == some (.ptr 1 0) && tL.S1.reg .rsp == some (.ptr 1 8) &&
    tL.S3.reg .rsp == some (.ptr 1 8) && tL.S0.reg .rax == some (.reg .rax) && tL.S1.reg .rax == some (.reg .rax) &&
    tL.S2.reg .rax == some (.bin .xor .W64 (.reg .rax) (.load 0 0 8)) &&
    tL.S3.reg .rax == some (.bin .xor .W64 (.reg .rax) (.load 0 0 8))) = true := by decide +kernel

/-- The arguments and `self`'s fields. -/
def selfOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def layerOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def blockOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def ptrOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 8)
def lenOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 16)
def dimOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 24)
/-- Row `i`'s offset, `i = dim - layer - 1`, wrapping as the binary computes it. -/
def startOf (m : MachineData) : BitVec 64 :=
  dimOf m * (dimOf m - m.regs.get64 .rsi + 18446744073709551615#64) -
    ((dimOf m - m.regs.get64 .rsi) * (dimOf m - m.regs.get64 .rsi + 18446744073709551615#64)).ushiftRight 1
/-- Row `i`'s address. -/
def rowOf (m : MachineData) : BitVec 64 := ptrOf m + startOf m <<< 3

/-- The XOR of the row's words at the positions `t < j` of `blk`'s set bits. -/
def acc (d : DataMem) (P blk : BitVec 64) : Nat → BitVec 64
  | 0 => 0
  | j + 1 => acc d P blk j ^^^ (if blk.getLsbD (j % 64) then word d (P + BitVec.ofNat 64 (8 * j)) else 0)

/-- The precondition: `self` and the return address data memory; the row within `self.rows` and data memory, apart
from the return address. -/
structure Pre (m : MachineData) : Prop where
  sMap : Mapped m.dmem (selfOf m) 32
  sNw : NoWrap (selfOf m) 32
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  st : (startOf m).toNat ≤ (lenOf m).toNat
  ly : layerOf m ≤ (lenOf m - startOf m).toNat
  rMap : Mapped m.dmem (rowOf m) (8 * layerOf m)
  rNw : NoWrap (rowOf m) (8 * layerOf m)
  rK : Apart (rowOf m) (8 * layerOf m) (rspOf m) 8
  sK : Apart (selfOf m) 32 (rspOf m) 8

/-- The postcondition: RAX the twiddle; memory and the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = acc m.dmem (rowOf m) (blockOf m) (layerOf m) ∧ m'.dmem = m.dmem ∧ Saved m m'

section
variable [Host]

theorem cs_of {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) (h : csOk S = true) :
    ∀ r, calleeSaved r = true → d.regs.get64 r = env.regs r := by
  intro r hr
  have hq : ∀ q ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), S.reg q = some (.reg q) := by
    simpa [csOk, List.all_eq_true] using h
  have hmem : r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64) := by
    cases r <;> simp [calleeSaved] at hr ⊢
  exact hm.regs r _ (hq r hmem)

/-- At the return: RAX the XOR of the row `R`'s words at `block`'s set bits below `layer`. -/
def Fin (m : MachineData) (R : BitVec 64) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ st.data.regs.get64 .rax = acc m.dmem R (blockOf m) (layerOf m) ∧
    st.data.dmem = m.dmem ∧ Saved m st.data

/-- At the loop's head, `j` positions done. -/
structure THead (k : Nat) (m : MachineData) (R : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 20)
  lt : j < layerOf m
  rax : st.data.regs.get64 .rax = acc m.dmem (R) (blockOf m) j
  rcx : st.data.regs.get64 .rcx = R
  rdx : st.data.regs.get64 .rdx = blockOf m
  rsi : st.data.regs.get64 .rsi = m.regs.get64 .rsi
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 j
  rsp : rspOf st.data = rspOf m
  cs : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r
  dmem : st.data.dmem = m.dmem
  df : st.data.df = m.df

/-- **A turn**: position `j` added if its bit is set; the head with `j + 1`, or the return. -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} {R : BitVec 64}
    (hrM : Mapped m.dmem R (8 * layerOf m)) (hrN : NoWrap R (8 * layerOf m)) (hrK : Apart R (8 * layerOf m) (rspOf m) 8)
    (hkM : Mapped m.dmem (rspOf m) 8) (hkN : NoWrap (rspOf m) 8) {j : Nat} (st : MachineState)
    (hT : THead k m R j st) : Eventually (step1 Host.exe) (fun st' => Fin m R st' ∨ THead k m R (j + 1) st') st := by
  have hlt := hT.lt
  have r0 := hrN
  have k0 := hkN
  have aK := hrK
  unfold NoWrap at r0 k0
  unfold Apart at aK
  have hl64 : layerOf m < 2 ^ 64 := (m.regs.get64 .rsi).isLt
  let E := Env.ofMachine st.data [(R + BitVec.ofNat 64 (8 * j), 8), (rspOf m, 8)] (fun _ => 0) 0
  have hap : Apart (R + BitVec.ofNat 64 (8 * j)) 8 (rspOf m) 8 := by range_omega
  have hmapW : Mapped st.data.dmem (R + BitVec.ofNat 64 (8 * j)) 8 := by
    rw [hT.dmem]; exact hrM.shift (by omega)
  have hmapK : Mapped st.data.dmem (rspOf m) 8 := by rw [hT.dmem]; exact hkM
  have hwf : E.WF := Env.wf_of ⟨⟨hmapW, hrN.shift (by omega) (by omega)⟩, ⟨hmapK, hkN⟩, trivial⟩
    (by simp [E, hap])
  have hm : Match E TL st.data := by
    have h0 : Match E (init [8, 8] [(.rsp, .ptr 1 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hT.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
        trivial trivial trivial
    refine h0.withAlias ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BinOp.apply .mul .W64 (st.data.regs.get64 .rdi)
      (BitVec.ofNat 64 8)) = E.base 0 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := R + BitVec.ofNat 64 (8 * j)) (n := 8) rfl, hT.rcx, hT.rdi]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
    omega
  have hok := tL_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hall, hsp0⟩, hsp2⟩, hsp1⟩, hsp3⟩, hax0⟩, hax1⟩, hax2⟩, hax3⟩ := hok
  obtain ⟨⟨⟨⟨⟨⟨hcx0, hdx0⟩, hsi0⟩, hdi0⟩, hcs0⟩, hm0⟩, ⟨⟨⟨⟨⟨hcx1, hdx1⟩, hsi1⟩, hdi1⟩, hcs1⟩, hm1⟩,
    ⟨⟨⟨⟨⟨hcx2, hdx2⟩, hsi2⟩, hdi2⟩, hcs2⟩, hm2⟩, ⟨⟨⟨⟨⟨hcx3, hdx3⟩, hsi3⟩, hdi3⟩, hcs3⟩, hm3⟩⟩ := hall
  have hbit : ∀ b : Bool, (SBool.not (SBool.cmp .bit .W64 (.reg .rdx) (.reg .rdi))).eval E = b →
      (blockOf m).getLsbD (j % 64) = !b := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64] at hb
    rw [show (Sym.reg .rdx).eval E = _ from hT.rdx, show (Sym.reg .rdi).eval E = _ from hT.rdi,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ Width.W64.bits by simp only [Width.bits]; omega)] at hb
    simp only [Width.bits] at hb
    rw [← hb, Bool.not_not]
  have hnext : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .rsi) (.bin .add .W64 (.reg .rdi) (.lit 1)))).eval E =
      b → (b = true ↔ j + 1 ≠ layerOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [show E.regs .rsi = _ from hT.rsi, show E.regs .rdi = _ from hT.rdi, ← BitVec.ofNat_add] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'
      apply h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Width.bits]; omega)]
      exact h'.symm
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Width.bits]; omega)] at this
      exact this.symm
  have hword : (Sym.load 0 0 8).eval E = word m.dmem (R + BitVec.ofNat 64 (8 * j)) := by
    show E.load 0 0 8 = _
    rw [load_eq (r := 0) rfl hmapW (by decide), BitVec.add_zero, hT.dmem]
  -- The head again.
  have nxt : ∀ (S : SState) (st' : MachineState), Match E S st'.data → S.reg .rcx = some (.reg .rcx) →
      S.reg .rdx = some (.reg .rdx) → S.reg .rsi = some (.reg .rsi) →
      S.reg .rdi = some (.bin .add .W64 (.reg .rdi) (.lit 1)) → csOk S = true → S.mem = [] →
      S.reg .rsp = some (.ptr 1 0) → st'.pc = Host.addrOf (k + 20) → j + 1 < layerOf m →
      st'.data.regs.get64 .rax = acc m.dmem (R) (blockOf m) (j + 1) → THead k m R (j + 1) st' := by
    intro S st' hm' hcx hdx hsi hdi hcs hmem hsp hpc' hlt' hax
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
    refine ⟨hpc', hlt', hax, (hm'.regs .rcx _ hcx).trans hT.rcx, (hm'.regs .rdx _ hdx).trans hT.rdx,
      (hm'.regs .rsi _ hsi).trans hT.rsi, ?_, (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      fun r hr => (cs_of hm' hcs r hr).trans (hT.cs r hr), hd.trans hT.dmem, hm'.df.trans hT.df⟩
    rw [hm'.regs .rdi _ hdi]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hT.rdi, ← BitVec.ofNat_add]
  -- The return.
  have fin : ∀ (S : SState) (st' : MachineState), Match E S st'.data → csOk S = true → S.mem = [] →
      S.reg .rsp = some (.ptr 1 8) → st'.pc = Int64.ofBitVec ((Sym.load 1 0 8).eval E) → j + 1 = layerOf m →
      st'.data.regs.get64 .rax = acc m.dmem (R) (blockOf m) (j + 1) →
      Fin m R st' := by
    intro S st' hm' hcs hmem hsp hpc' hj hax
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
    refine ⟨?_, ?_, hax.trans (by rw [hj]), hd.trans hT.dmem,
      fun r hr => (cs_of hm' hcs r hr).trans (hT.cs r hr), hd ▸ hT.dmem ▸ Kept.refl _, hm'.df.trans hT.df⟩
    · rw [hpc', show (Sym.load 1 0 8).eval E = E.load 1 0 8 from rfl,
        load_eq (r := 1) rfl hmapK (by decide), BitVec.add_zero, hT.dmem]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp,
        show (Sym.ptr 1 8).eval E = rspOf m + BitVec.ofNat 64 8 from eval_ptr rfl 8]
  refine walk_then hp tL hwf (by walk_ret) hT.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hb := hbit _ hc.2.1
    have hn := (hnext _ hc.1).mp rfl
    refine nxt _ st' hm' hcx0 hdx0 hsi0 hdi0 hcs0 hm0 hsp0 hpc' (by omega) ?_
    rw [hm'.regs .rax _ hax0, show (Sym.reg .rax).eval E = _ from hT.rax]
    simp only [acc, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ]
    exact BitVec.xor_zero.symm
  · have hb := hbit _ hc.2.1
    have hn : j + 1 = layerOf m := by
      have := hnext _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    refine fin _ st' hm' hcs1 hm1 hsp1 hpc' hn ?_
    rw [hm'.regs .rax _ hax1, show (Sym.reg .rax).eval E = _ from hT.rax]
    simp only [acc, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ]
    exact BitVec.xor_zero.symm
  · have hb := hbit _ hc.2.1
    have hn := (hnext _ hc.1).mp rfl
    refine nxt _ st' hm' hcx2 hdx2 hsi2 hdi2 hcs2 hm2 hsp2 hpc' (by omega) ?_
    rw [hm'.regs .rax _ hax2]
    show BinOp.apply .xor .W64 (st.data.regs.get64 .rax) ((Sym.load 0 0 8).eval E) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hword, hT.rax]
    simp only [acc, hb, Bool.not_false, ↓reduceIte]
  · have hb := hbit _ hc.2.1
    have hn : j + 1 = layerOf m := by
      have := hnext _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    refine fin _ st' hm' hcs3 hm3 hsp3 hpc' hn ?_
    rw [hm'.regs .rax _ hax3]
    show BinOp.apply .xor .W64 (st.data.regs.get64 .rax) ((Sym.load 0 0 8).eval E) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hword, hT.rax]
    simp only [acc, hb, Bool.not_false, ↓reduceIte]

/-- **The contract**: placed anywhere, `twiddle` returns the XOR of row `i`'s words at `block`'s set bits below
`layer`. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have s0 := hpre.sNw
  have k0 := hpre.kNw
  have aK := hpre.sK
  unfold NoWrap at s0 k0
  let E := Env.ofMachine m [(selfOf m, 32), (rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hpre.kMap, hpre.kNw⟩, trivial⟩ (by simp [E, hpre.sK])
  have hm : Match E T0 m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hL8 : E.load 0 8 8 = ptrOf m := load_eq (r := 0) rfl hpre.sMap (by decide)
  have hL16 : E.load 0 16 8 = lenOf m := load_eq (r := 0) rfl hpre.sMap (by decide)
  have hL24 : E.load 0 24 8 = dimOf m := load_eq (r := 0) rfl hpre.sMap (by decide)
  have hst : stS.eval E = startOf m := by
    show BinOp.apply .sub .W64 (BinOp.apply .mul .W64 (E.load 0 24 8) (BinOp.apply .add .W64
      (BinOp.apply .sub .W64 (E.load 0 24 8) (E.regs .rsi)) (BitVec.ofNat 64 18446744073709551615)))
      (BinOp.apply .shr .W64 (BinOp.apply .mul .W64 (BinOp.apply .sub .W64 (E.load 0 24 8) (E.regs .rsi))
      (BinOp.apply .add .W64 (BinOp.apply .sub .W64 (E.load 0 24 8) (E.regs .rsi))
      (BitVec.ofNat 64 18446744073709551615))) (BitVec.ofNat 64 1)) = _
    rw [hL24]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 1) = 1 from rfl]
    rfl
  have hrow : rowS.eval E = rowOf m := by
    show BinOp.apply .add .W64 (E.load 0 8 8) (BinOp.apply .shl .W64 (stS.eval E) (BitVec.ofNat 64 3)) = _
    rw [hL8, hst]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
    rfl
  have hrem : remS.eval E = lenOf m - startOf m := by
    show BinOp.apply .sub .W64 (E.load 0 16 8) (stS.eval E) = _
    rw [hL16, hst]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hok := tA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcx, hax⟩, hdi⟩, hdx⟩, hsi⟩, hsp⟩, hcs⟩, hmem⟩, hax2⟩, hsp2⟩, hcs2⟩, hmem2⟩ := hok
  refine walk_then hp tA hwf (by walk_ret) rfl hm ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · -- The row past `self.rows`: the trap, which the precondition excludes.
    have h1 : (SBool.cmp .ult .W64 (.load 0 16 8) stS).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq] at h1
    rw [show (Sym.load 0 16 8).eval E = lenOf m from hL16, hst] at h1
    exact absurd h1 (Nat.not_lt.mpr hpre.st)
  · -- `layer` past the row's end: the trap, which the precondition excludes.
    have h1 : (SBool.and (.not (.cmp .ult .W64 (.reg .rsi) remS)) (.not (.cmp .eq .W64 (.reg .rsi) remS))).eval E =
      true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Bool.and_eq_true, Bool.not_eq_true', BitVec.ult,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at h1
    rw [hrem, show (Sym.reg .rsi).eval E = m.regs.get64 .rsi from rfl] at h1
    obtain ⟨h1, h2⟩ := h1
    have hly := hpre.ly
    exact absurd (BitVec.eq_of_toNat_eq (by unfold layerOf at hly; omega)) h2
  · -- `layer = 0`: zero.
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, beq_iff_eq, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at h1
    have hl0 : layerOf m = 0 := by
      unfold layerOf
      rw [show E.regs .rsi = m.regs.get64 .rsi from rfl] at h1
      rw [h1]
      rfl
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hmem2
    refine ⟨?_, ?_, ?_, hd, fun r hr => cs_of hm' hcs2 r hr, hd ▸ Kept.refl _, hm'.df⟩
    · rw [show st'.pc = Int64.ofBitVec ((Sym.load 1 0 8).eval E) from hpc', show (Sym.load 1 0 8).eval E = E.load 1 0 8 from rfl,
        load_eq (r := 1) rfl hpre.kMap (by decide), BitVec.add_zero]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp2,
        show (Sym.ptr 1 8).eval E = rspOf m + BitVec.ofNat 64 8 from eval_ptr rfl 8]
    · rw [hm'.regs .rax _ hax2, hl0]
      rfl
  · -- The loop.
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval E = false := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, beq_eq_false_iff_ne, Sym.eval, BinOp.apply, ext_W64,
      BitVec.and_self] at h1
    rw [show E.regs .rsi = m.regs.get64 .rsi from rfl] at h1
    have hl0 : 0 < layerOf m := by
      unfold layerOf
      rcases Nat.eq_zero_or_pos (m.regs.get64 .rsi).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) h1
      · exact h
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hmem
    have hT : THead k m (rowOf m) 0 st' := ⟨hpc', hl0, (hm'.regs .rax _ hax).trans rfl,
      (hm'.regs .rcx _ hcx).trans hrow, hm'.regs .rdx _ hdx, hm'.regs .rsi _ hsi, (hm'.regs .rdi _ hdi).trans rfl,
      (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), cs_of hm' hcs, hd, hm'.df⟩
    exact Sym.loop (Q := Fin m (rowOf m)) (fun n st => ∃ j, n = layerOf m - j ∧ THead k m (rowOf m) j st)
      (fun _ st ⟨j, hj, hT⟩ => Eventually.mono (turn hp hpre.rMap hpre.rNw hpre.rK hpre.kMap hpre.kNw st hT)
        fun st' h => h.elim .inl fun hT' => .inr ⟨layerOf m - (j + 1), by have := hT.lt; have := hT'.lt; omega,
          j + 1, rfl, hT'⟩)
      ⟨0, rfl, hT⟩

end

end

end X86.Pilot.Twiddle
