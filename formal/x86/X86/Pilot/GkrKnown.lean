module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Sym.Gf2
public import X86.Code.F.Gkr_known_f997f556
public meta import X86.Code.F.Gkr_known_f997f556
public meta import X86.Sym

/-!
# Pilot: `gkr::known`, a binary search

`known(ones, first, n)` (`crates/stable_prover/lean_vm_core/src/gkr.rs`): whether `ones[i].start <= first` for `i`
the partition point of `ones` by `r.end < first + n` (`[T]::partition_point`, the standard library's halving
search). The contract states the search as it runs (`search`); that it is the partition point of a partitioned slice
is a fact about `search` alone. Each read of an element is a region of its own, reached by an alias of its address.
-/

namespace X86.Pilot.GkrKnown

open X86.Sym X86.Code.F.Gkr_known_f997f556

@[expose] public section

/-- At the entry: the return address (region 0). -/
def K0 : SState := init [8] [(.rsp, .ptr 0 0)]

/-- The element at `RAX + R8 / 2`, the loop's probe. -/
def midS : Sym := .bin .add .W64 (.reg .rdi) (.bin .shl .W64 (.bin .add .W64 (.bin .shr .W64 (.reg .r8) (.lit 1))
  (.reg .rax)) (.lit 4))

/-- The element at `RAX`. -/
def atS : Sym := .bin .add .W64 (.reg .rdi) (.bin .shl .W64 (.reg .rax) (.lit 4))

/-- An element (region 0), the return address (region 1). -/
def KL : SState := (init [16, 8] [(.rsp, .ptr 1 0)]).withAlias midS 0 0
def KF : SState := (init [16, 8] [(.rsp, .ptr 1 0)]).withAlias atS 0 0

-- To the loop's head, past it (one element) or the return (none).
sym_walk gA := run code jumps [8, 20] 0 K0
-- A halving.
sym_walk gL := run code jumps [8, 20] 8 KL
-- The last probe, then the bound check.
sym_walk gF := run code jumps [31] 20 KF
-- The element's start against `first`.
sym_walk gG := run code jumps [] 31 KF

theorem gA0_ok : (gA.S0.reg .rax == some (.lit 0) && gA.S0.reg .rsp == some (.ptr 0 8) && csOk gA.S0 &&
    gA.S0.mem == []) = true := by decide +kernel

theorem gA2_ok : (gA.S2.reg .rax == some (.lit 0) && gA.S2.reg .rcx == some (.bin .add .W64 (.reg .rdx) (.reg .rcx)) &&
    gA.S2.reg .rdx == some (.reg .rdx) && gA.S2.reg .rsi == some (.reg .rsi) && gA.S2.reg .rdi == some (.reg .rdi) &&
    gA.S2.reg .rsp == some (.ptr 0 0) && csOk gA.S2 && gA.S2.mem == []) = true := by decide +kernel

theorem gA3_ok : (gA.S3.reg .rax == some (.lit 0) && gA.S3.reg .rcx == some (.bin .add .W64 (.reg .rdx) (.reg .rcx)) &&
    gA.S3.reg .rdx == some (.reg .rdx) && gA.S3.reg .rsi == some (.reg .rsi) && gA.S3.reg .rdi == some (.reg .rdi) &&
    gA.S3.reg .r8 == some (.reg .rsi) && gA.S3.reg .rsp == some (.ptr 0 0) && csOk gA.S3 && gA.S3.mem == []) = true := by
  decide +kernel

/-- `R8 - R8 / 2`. -/
def restS : Sym := .bin .sub .W64 (.reg .r8) (.bin .shr .W64 (.reg .r8) (.lit 1))
/-- The loop's next base. -/
def baseS : Sym := .ite (SBool.cmp .ult .W64 (.load 0 8 8) (.reg .rcx)).not (.reg .rax)
  (.bin .add .W64 (.bin .shr .W64 (.reg .r8) (.lit 1)) (.reg .rax))

theorem gL_ok : ([gL.S0].all fun S => S.reg .rax == some baseS && S.reg .r8 == some restS &&
      S.reg .rcx == some (.reg .rcx) && S.reg .rdx == some (.reg .rdx) && S.reg .rsi == some (.reg .rsi) &&
      S.reg .rdi == some (.reg .rdi) && S.reg .rsp == some (.ptr 1 0) && csOk S && S.mem == []) = true := by
  decide +kernel

/-- The partition point from the last probe. -/
def iS : Sym := .bin .add .W64 (.reg .rax) (.ite (SBool.cmp .ult .W64 (.load 0 8 8) (.reg .rcx)) (.lit 1) (.lit 0))

theorem gF_ok : (gF.S0.reg .rax == some (.lit 0) && gF.S0.reg .rsp == some (.ptr 1 8) && csOk gF.S0 && gF.S0.mem == [] &&
    gF.S1.reg .rax == some iS && gF.S1.reg .rdx == some (.reg .rdx) && gF.S1.reg .rdi == some (.reg .rdi) &&
    gF.S1.reg .rsp == some (.ptr 1 0) && csOk gF.S1 && gF.S1.mem == []) = true := by decide +kernel

theorem gG_ok : (gG.S0.reg .rax == some (.bin .merge .W8 (.bin .shl .W64 (.reg .rax) (.lit 4))
      (.ite ((SBool.cmp .ult .W64 (.load 0 0 8) (.reg .rdx)).or (SBool.cmp .eq .W64 (.load 0 0 8) (.reg .rdx)))
        (.lit 1) (.lit 0))) &&
    gG.S0.reg .rsp == some (.ptr 1 8) && csOk gG.S0 && gG.S0.mem == []) = true := by decide +kernel

/-- The halving search as `partition_point` runs it, from `base` with `size` candidates: a probe at `base + size / 2`
moves the base there when its range ends below `key`. -/
def halve (d : DataMem) (P key : BitVec 64) (size base : Nat) : Nat :=
  if size ≤ 1 then base else
    halve d P key (size - size / 2)
      (if (word d (P + BitVec.ofNat 64 (16 * (base + size / 2) + 8))).toNat < key.toNat then base + size / 2 else base)
termination_by size
decreasing_by omega

/-- `partition_point` by `r.end < key` over the `len` ranges at `P`. -/
def search (d : DataMem) (P key : BitVec 64) (len : Nat) : Nat :=
  if len = 0 then 0 else
    halve d P key len 0 +
      if (word d (P + BitVec.ofNat 64 (16 * halve d P key len 0 + 8))).toNat < key.toNat then 1 else 0

/-- `known`: the range at the partition point exists and starts at or before `first`. -/
def known (d : DataMem) (P : BitVec 64) (len : Nat) (first n : BitVec 64) : Bool :=
  let i := search d P (first + n) len
  decide (i < len) && decide ((word d (P + BitVec.ofNat 64 (16 * i))).toNat ≤ first.toNat)

def lenOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def keyOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdx + m.regs.get64 .rcx

/-- The precondition: the ranges and the return address data memory, apart, not wrapping. -/
structure Pre (m : MachineData) : Prop where
  aMap : Mapped m.dmem (m.regs.get64 .rdi) (16 * lenOf m)
  aNw : NoWrap (m.regs.get64 .rdi) (16 * lenOf m)
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  /-- Only a nonempty slice is read. -/
  aK : lenOf m ≠ 0 → Apart (m.regs.get64 .rdi) (16 * lenOf m) (rspOf m) 8

/-- The postcondition: AL whether the rows are known; memory and the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  low .W8 (m'.regs.get64 .rax) = (if known m.dmem (m.regs.get64 .rdi) (lenOf m) (m.regs.get64 .rdx) (m.regs.get64 .rcx)
    then 1 else 0) ∧ m'.dmem = m.dmem ∧ Saved m m'

theorem ofNat_toNat_rsi (m : MachineData) : BitVec.ofNat 64 (lenOf m) = m.regs.get64 .rsi :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt)

section
variable [XHostV]

/-- At the loop's head: `size` candidates from `base`. -/
structure KHead (k : Nat) (m : MachineData) (size base : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 8)
  sz : 1 < size
  bnd : base + size ≤ lenOf m
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 size
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 base
  rcx : st.data.regs.get64 .rcx = keyOf m
  rdx : st.data.regs.get64 .rdx = m.regs.get64 .rdx
  rsi : st.data.regs.get64 .rsi = m.regs.get64 .rsi
  rdi : st.data.regs.get64 .rdi = m.regs.get64 .rdi
  rsp : rspOf st.data = rspOf m
  cs : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r
  dmem : st.data.dmem = m.dmem
  df : st.data.df = m.df
  eq : halve m.dmem (m.regs.get64 .rdi) (keyOf m) size base = halve m.dmem (m.regs.get64 .rdi) (keyOf m) (lenOf m) 0

/-- Past the loop: the last probe's base. -/
structure KTail (k : Nat) (m : MachineData) (base : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 20)
  lt : base < lenOf m
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 base
  rcx : st.data.regs.get64 .rcx = keyOf m
  rdx : st.data.regs.get64 .rdx = m.regs.get64 .rdx
  rsi : st.data.regs.get64 .rsi = m.regs.get64 .rsi
  rdi : st.data.regs.get64 .rdi = m.regs.get64 .rdi
  rsp : rspOf st.data = rspOf m
  cs : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r
  dmem : st.data.dmem = m.dmem
  df : st.data.df = m.df
  eq : base = halve m.dmem (m.regs.get64 .rdi) (keyOf m) (lenOf m) 0

/-- The environment of an element at `16 i`. -/
abbrev EK (m d : MachineData) (i : Nat) : Env :=
  Env.ofMachine d [(m.regs.get64 .rdi + BitVec.ofNat 64 (16 * i), 16), (rspOf m, 8)] (fun _ => 0) 0

omit [XHostV] in
theorem wf_EK {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) {i : Nat} (hi : i < lenOf m) : (EK m d i).WF := by
  have a0 := hpre.aNw
  have k0 := hpre.kNw
  have aK := hpre.aK (by omega)
  unfold NoWrap at a0 k0
  unfold Apart at aK
  have hap : Apart (m.regs.get64 .rdi + BitVec.ofNat 64 (16 * i)) 16 (rspOf m) 8 := by range_omega
  exact Env.wf_of ⟨⟨by rw [show (EK m d i).mem0 = d.dmem from rfl, hd]; exact hpre.aMap.shift (by omega),
    hpre.aNw.shift (by omega) (by omega)⟩, ⟨by rw [show (EK m d i).mem0 = d.dmem from rfl, hd]; exact hpre.kMap,
    hpre.kNw⟩, trivial⟩ (by simp [hap])

omit [XHostV] in
/-- An element's word at `o`, from its region. -/
theorem load_EK {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) {i o : Nat} (hi : i < lenOf m)
    (ho : o + 8 ≤ 16) : (EK m d i).load 0 o 8 = word m.dmem (m.regs.get64 .rdi + BitVec.ofNat 64 (16 * i + o)) := by
  have a0 := hpre.aNw
  unfold NoWrap at a0
  rw [load_eq (r := 0) rfl (hd ▸ hpre.aMap.shift (by omega)) ho, hd, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ret_EK {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) {i : Nat} {st : MachineState}
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 1 0 8).eval (EK m d i))) : st.pc = retOf m := by
  rw [hpc, show (Sym.load 1 0 8).eval (EK m d i) = (EK m d i).load 1 0 8 from rfl,
    load_eq (r := 1) rfl (hd ▸ hpre.kMap) (by decide), BitVec.add_zero, hd]
  rfl

/-- **A halving**: the probe at `base + size / 2`; the head with the rest, or past the loop. -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {size base : Nat} (st : MachineState)
    (hH : KHead k m size base st) :
    Eventually (stepX) (fun st' => (∃ b, KTail k m b st') ∨
      ∃ base', KHead k m (size - size / 2) base' st') st := by
  have hsz := hH.sz
  have hbnd := hH.bnd
  have a0 := hpre.aNw
  unfold NoWrap at a0
  have hl : lenOf m < 2 ^ 64 := (m.regs.get64 .rsi).isLt
  have hmid : base + size / 2 < lenOf m := by omega
  have hsh : ((BitVec.ofNat 64 size).ushiftRight 1).toNat = size / 2 := by
    rw [show (BitVec.ofNat 64 size).ushiftRight 1 = BitVec.ofNat 64 size >>> 1 from rfl, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega), Nat.pow_one]
  have hwf := wf_EK hpre hH.dmem hmid
  have hm : Match (EK m st.data (base + size / 2)) KL st.data := by
    have h0 : Match (EK m st.data (base + size / 2)) (init [16, 8] [(.rsp, .ptr 1 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
        trivial trivial trivial
    refine h0.withAlias ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .shl .W64 (BinOp.apply .add .W64
      (BinOp.apply .shr .W64 (st.data.regs.get64 .r8) (BitVec.ofNat 64 1)) (st.data.regs.get64 .rax))
      (BitVec.ofNat 64 4)) = _
    rw [Env.base_eq (b := m.regs.get64 .rdi + BitVec.ofNat 64 (16 * (base + size / 2))) (n := 16) rfl, hH.rdi, hH.r8,
      hH.rax]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 1) = 1 from rfl, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofInt, hsh, Nat.shiftLeft_eq,
      Width.bits]
    omega
  have hok := gL_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hax, h8⟩, hcx⟩, hdx⟩, hsi⟩, hdi⟩, hsp⟩, hcs⟩, hmem⟩ := hok
  have hw := load_EK hpre hH.dmem (d := st.data) (o := 8) hmid (by decide)
  obtain ⟨bn, hbn⟩ : ∃ bn, bn = if (word m.dmem (m.regs.get64 .rdi + BitVec.ofNat 64 (16 * (base + size / 2) + 8))).toNat <
      (keyOf m).toNat then base + size / 2 else base := ⟨_, rfl⟩
  have hbase : baseS.eval (EK m st.data (base + size / 2)) = BitVec.ofNat 64 bn := by
    show (if (SBool.not (SBool.cmp .ult .W64 (.load 0 8 8) (.reg .rcx))).eval (EK m st.data (base + size / 2)) then
      st.data.regs.get64 .rax else BinOp.apply .add .W64 (BinOp.apply .shr .W64 (st.data.regs.get64 .r8)
        (BitVec.ofNat 64 1)) (st.data.regs.get64 .rax)) = _
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [show (Sym.load 0 8 8).eval (EK m st.data (base + size / 2)) = _ from hw,
      show (Sym.reg .rcx).eval (EK m st.data (base + size / 2)) = _ from hH.rcx, hH.rax, hH.r8, hbn]
    by_cases h : (word m.dmem (m.regs.get64 .rdi + BitVec.ofNat 64 (16 * (base + size / 2) + 8))).toNat <
      (keyOf m).toNat
    · simp only [h, not_true_eq_false, ↓reduceIte, BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount .W64 (BitVec.ofNat 64 1) = 1 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsh, Width.bits]
      omega
    · simp only [h, not_false_eq_true, ↓reduceIte]
  have hrest : restS.eval (EK m st.data (base + size / 2)) = BitVec.ofNat 64 (size - size / 2) := by
    show BinOp.apply .sub .W64 (st.data.regs.get64 .r8) (BinOp.apply .shr .W64 (st.data.regs.get64 .r8)
      (BitVec.ofNat 64 1)) = _
    rw [hH.r8]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 1) = 1 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hsh, Width.bits]
    omega
  have heq : halve m.dmem (m.regs.get64 .rdi) (keyOf m) size base =
      halve m.dmem (m.regs.get64 .rdi) (keyOf m) (size - size / 2) bn := by
    rw [halve]
    simp only [show ¬size ≤ 1 by omega, ↓reduceIte, hbn]
  have hbn' : bn + (size - size / 2) ≤ lenOf m := by
    rw [hbn]; split <;> omega
  have hcond : ∀ b : Bool, ((SBool.cmp .ult .W64 restS (.lit 1)).not.and (SBool.cmp .eq .W64 restS (.lit 1)).not).eval
      (EK m st.data (base + size / 2)) = b → (b = true ↔ 1 < size - size / 2) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, hrest] at hb
    rw [← hb]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq,
      BitVec.toNat_ofNat, Width.bits]
    constructor
    · rintro ⟨h1, h2⟩
      rw [show (Sym.lit 1).eval (EK m st.data (base + size / 2)) = BitVec.ofNat 64 1 from rfl] at h1 h2
      simp only [BitVec.toNat_ofNat] at h1
      rcases Nat.lt_or_ge 1 (size - size / 2) with h | h
      · exact h
      · exact absurd (by congr 1; omega) h2
    · intro h
      rw [show (Sym.lit 1).eval (EK m st.data (base + size / 2)) = BitVec.ofNat 64 1 from rfl]
      refine ⟨by simp only [BitVec.toNat_ofNat]; omega, fun h' => ?_⟩
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_ofNat] at this
      omega
  have common : ∀ st' : MachineState, Match (EK m st.data (base + size / 2)) gL.S0 st'.data →
      st'.data.regs.get64 .rax = BitVec.ofNat 64 bn ∧ st'.data.regs.get64 .r8 = BitVec.ofNat 64 (size - size / 2) ∧
      st'.data.regs.get64 .rcx = keyOf m ∧ st'.data.regs.get64 .rdx = m.regs.get64 .rdx ∧
      st'.data.regs.get64 .rsi = m.regs.get64 .rsi ∧ st'.data.regs.get64 .rdi = m.regs.get64 .rdi ∧
      rspOf st'.data = rspOf m ∧ (∀ r, calleeSaved r = true → st'.data.regs.get64 r = m.regs.get64 r) ∧
      st'.data.dmem = m.dmem ∧ st'.data.df = m.df := fun st' hm' =>
    ⟨(hm'.regs .rax _ hax).trans hbase, (hm'.regs .r8 _ h8).trans hrest, (hm'.regs .rcx _ hcx).trans hH.rcx,
      (hm'.regs .rdx _ hdx).trans hH.rdx, (hm'.regs .rsi _ hsi).trans hH.rsi, (hm'.regs .rdi _ hdi).trans hH.rdi,
      (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      fun r hr => (hm'.calleeSaved hcs r hr).trans (hH.cs r hr), (Match.dmem_eq hm' hwf hmem).trans hH.dmem,
      hm'.df.trans hH.df⟩
  refine walk_then hp gL hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10⟩ := common st' hm'
    have hs := (hcond _ hc.1).mp rfl
    exact ⟨bn, hpc', hs, hbn', h2, h1, h3, h4, h5, h6, h7, h8', h9, h10, heq.symm.trans hH.eq⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, h10⟩ := common st' hm'
    have hs : ¬1 < size - size / 2 := fun h => absurd ((hcond _ hc.1).mpr h) (by decide)
    refine ⟨bn, hpc', by omega, h1, h3, h4, h5, h6, h7, h8', h9, h10, ?_⟩
    rw [← hH.eq, heq, halve]
    simp only [show size - size / 2 ≤ 1 by omega, ↓reduceIte]

/-- The alias of the element at `RAX`. -/
theorem match_KF {m d : MachineData} (hpre : Pre m) {i : Nat} (hdi : d.regs.get64 .rdi = m.regs.get64 .rdi)
    (hax : d.regs.get64 .rax = BitVec.ofNat 64 i) (hsp : rspOf d = rspOf m) : Match (EK m d i) KF d := by
  have a0 := hpre.aNw
  unfold NoWrap at a0
  have hl : lenOf m < 2 ^ 64 := (m.regs.get64 .rsi).isLt
  have h0 : Match (EK m d i) (init [16, 8] [(.rsp, .ptr 1 0)]) d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      trivial trivial trivial
  refine h0.withAlias ?_
  show BinOp.apply .add .W64 (d.regs.get64 .rdi) (BinOp.apply .shl .W64 (d.regs.get64 .rax) (BitVec.ofNat 64 4)) = _
  rw [Env.base_eq (b := m.regs.get64 .rdi + BitVec.ofNat 64 (16 * i)) (n := 16) rfl, hdi, hax]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.shiftLeft_eq,
    Width.bits]
  omega

/-- **The end**: the last probe, the partition point's bound check, its range's start against `first`. -/
theorem tail {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {base : Nat} (st : MachineState)
    (hT : KTail k m base st) :
    Eventually (stepX) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) st := by
  have hlt := hT.lt
  have hl : lenOf m < 2 ^ 64 := (m.regs.get64 .rsi).isLt
  have hwf := wf_EK hpre hT.dmem hlt
  have hm := match_KF hpre hT.rdi hT.rax hT.rsp
  have hw := load_EK hpre hT.dmem (d := st.data) (o := 8) hlt (by decide)
  obtain ⟨i, hi⟩ : ∃ i, i = base + if (word m.dmem (m.regs.get64 .rdi + BitVec.ofNat 64 (16 * base + 8))).toNat <
      (keyOf m).toNat then 1 else 0 := ⟨_, rfl⟩
  have hsearch : search m.dmem (m.regs.get64 .rdi) (keyOf m) (lenOf m) = i := by
    unfold search
    simp only [show ¬lenOf m = 0 by omega, ↓reduceIte]
    rw [← hT.eq, hi]
  have hiS : iS.eval (EK m st.data base) = BitVec.ofNat 64 i := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (if (SBool.cmp .ult .W64 (.load 0 8 8) (.reg .rcx)).eval
      (EK m st.data base) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]
    rw [show (Sym.load 0 8 8).eval (EK m st.data base) = _ from hw, show (Sym.reg .rcx).eval (EK m st.data base) = _
      from hT.rcx, hT.rax, hi]
    by_cases h : (word m.dmem (m.regs.get64 .rdi + BitVec.ofNat 64 (16 * base + 8))).toNat < (keyOf m).toNat <;>
      simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64,
        Nat.add_zero, BitVec.add_zero, ← BitVec.ofNat_add]
  have hi2 : i ≤ base + 1 := by rw [hi]; split <;> omega
  have hiN : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hsearch' : search m.dmem (m.regs.get64 .rdi) (m.regs.get64 .rdx + m.regs.get64 .rcx) (lenOf m) = i := hsearch
  have hok := gF_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hsp0⟩, hcs0⟩, hm0⟩, hax1⟩, hdx1⟩, hdi1⟩, hsp1⟩, hcs1⟩, hm1⟩ := hok
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 iS (.reg .rsi))).eval (EK m st.data base) = b →
      (b = true ↔ ¬i < lenOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, hiS] at hb
    rw [← hb, show (Sym.reg .rsi).eval (EK m st.data base) = _ from hT.rsi]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, hiN]
    rfl
  refine walk_then hp gF hwf (by walk_ret) hT.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun ⟨d1, pc1⟩ ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · -- Past the end: false.
    have hge := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = m.dmem := (Match.dmem_eq hm' hwf hm0).trans hT.dmem
    refine ⟨ret_EK hpre hT.dmem hpc', ?_, ?_, hd, fun r hr => (hm'.calleeSaved hcs0 r hr).trans (hT.cs r hr),
      hd ▸ Kept.refl _, hm'.df.trans hT.df⟩
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp0,
        show (Sym.ptr 1 8).eval (EK m st.data base) = rspOf m + BitVec.ofNat 64 8 from eval_ptr rfl 8]
    · rw [hm'.regs .rax _ hax0]
      simp only [known, hsearch', hge, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rfl
  · -- The range's start.
    have hlt' : i < lenOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Decidable.not_not] at this
      exact this
    simp only [Stop.Ok] at hpc'
    subst hpc'
    have hd1 : d1.dmem = m.dmem := (Match.dmem_eq hm' hwf hm1).trans hT.dmem
    have hdi : d1.regs.get64 .rdi = m.regs.get64 .rdi := (hm'.regs .rdi _ hdi1).trans hT.rdi
    have hax : d1.regs.get64 .rax = BitVec.ofNat 64 i := (hm'.regs .rax _ hax1).trans hiS
    have hsp : rspOf d1 = rspOf m := (hm'.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hdx : d1.regs.get64 .rdx = m.regs.get64 .rdx := (hm'.regs .rdx _ hdx1).trans hT.rdx
    have hwf2 := wf_EK hpre hd1 hlt'
    have hm2 := match_KF hpre hdi hax hsp
    have hw0 := load_EK hpre hd1 (d := d1) (o := 0) hlt' (by decide)
    have hok := gG_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hax2, hsp2⟩, hcs2⟩, hm2'⟩ := hok
    refine walk_then hp gG hwf2 (by walk_ret) rfl hm2 ⟨fun st' ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
    have hd : st'.data.dmem = m.dmem := (Match.dmem_eq hm3 hwf2 hm2').trans hd1
    refine ⟨ret_EK hpre hd1 hpc3, ?_, ?_, hd,
      fun r hr => (hm3.calleeSaved hcs2 r hr).trans ((hm'.calleeSaved hcs1 r hr).trans (hT.cs r hr)),
      hd ▸ Kept.refl _, hm3.df.trans (hm'.df.trans hT.df)⟩
    · rw [show rspOf st'.data = _ from hm3.regs .rsp _ hsp2,
        show (Sym.ptr 1 8).eval (EK m d1 i) = rspOf m + BitVec.ofNat 64 8 from eval_ptr rfl 8]
    · rw [hm3.regs .rax _ hax2]
      show low .W8 (BinOp.apply .merge .W8 _ (if ((SBool.cmp .ult .W64 (.load 0 0 8) (.reg .rdx)).or
        (SBool.cmp .eq .W64 (.load 0 0 8) (.reg .rdx))).eval (EK m d1 i) then BitVec.ofNat 64 1
        else BitVec.ofNat 64 0)) = _
      simp only [BinOp.apply, Gf2.low8_replaceLow, SBool.eval, CmpOp.apply, low_W64, BitVec.ult]
      rw [show (Sym.load 0 0 8).eval (EK m d1 i) = _ from hw0, show (Sym.reg .rdx).eval (EK m d1 i) = _ from hdx,
        Nat.add_zero]
      simp only [known, hsearch', hlt', decide_true, Bool.true_and]
      by_cases h : (word m.dmem (m.regs.get64 .rdi + BitVec.ofNat 64 (16 * i))).toNat < (m.regs.get64 .rdx).toNat
      · simp only [h, decide_true, Bool.true_or, ↓reduceIte, show (word m.dmem (m.regs.get64 .rdi +
          BitVec.ofNat 64 (16 * i))).toNat ≤ (m.regs.get64 .rdx).toNat by omega]
        rfl
      · by_cases h' : word m.dmem (m.regs.get64 .rdi + BitVec.ofNat 64 (16 * i)) = m.regs.get64 .rdx
        · simp only [h', beq_self_eq_true, Bool.or_true, ↓reduceIte, Nat.le_refl, decide_true]
          rfl
        · have h2 : ¬(word m.dmem (m.regs.get64 .rdi + BitVec.ofNat 64 (16 * i))).toNat ≤ (m.regs.get64 .rdx).toNat :=
            fun hle => h' (BitVec.eq_of_toNat_eq (by omega))
          simp only [h, h2, decide_false, Bool.false_or, ↓reduceIte, beq_eq_false_iff_ne.mpr h', Bool.false_eq_true]
          rfl

/-- **The contract**: placed anywhere, `known` returns whether the range at the partition point starts at or before
`first`. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hl : lenOf m < 2 ^ 64 := (m.regs.get64 .rsi).isLt
  let E := Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E K0 m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hsi : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval E = b →
      (b = true ↔ lenOf m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at hb
    rw [← hb, beq_iff_eq]
    unfold lenOf
    constructor
    · intro h; rw [show E.regs .rsi = m.regs.get64 .rsi from rfl] at h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [show E.regs .rsi = m.regs.get64 .rsi from rfl, h]; rfl)
  have hone : ∀ b : Bool, (SBool.cmp .eq .W64 (.reg .rsi) (.lit 1)).eval E = b → (b = true ↔ lenOf m = 1) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64] at hb
    rw [← hb, beq_iff_eq]
    unfold lenOf
    constructor
    · intro h; rw [show (Sym.reg .rsi).eval E = m.regs.get64 .rsi from rfl] at h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [show (Sym.reg .rsi).eval E = m.regs.get64 .rsi from rfl, h]; rfl)
  have done : ∀ st' : MachineState, (∃ b, KTail k m b st') →
      Eventually (stepX) (fun st'' => st''.pc = retOf m ∧ rspOf st''.data = rspOf m + 8#64 ∧
        Post m st''.data) st' := fun st' ⟨b, hT⟩ => tail hp hpre st' hT
  refine walk_then hp gA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => done st' ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · -- No ranges: false.
    have h0 := (hsi _ hc.2.1).mp rfl
    have hok := gA0_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hax, hsp⟩, hcs⟩, hmem⟩ := hok
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hmem
    refine ⟨?_, ?_, ?_, hd, hm'.calleeSaved hcs, hd ▸ Kept.refl _, hm'.df⟩
    · rw [hpc', show (Sym.load 0 0 8).eval E = E.load 0 0 8 from rfl, load_eq (r := 0) rfl hpre.kMap (by decide),
        BitVec.add_zero]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp,
        show (Sym.ptr 0 8).eval E = rspOf m + BitVec.ofNat 64 8 from eval_ptr rfl 8]
    · rw [hm'.regs .rax _ hax]
      simp only [known, search, h0, ↓reduceIte, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true]
      rfl
  · -- The trap past an empty search: impossible.
    have h0 := (hsi _ hc.2.1).mp rfl
    have h1 : (SBool.not (SBool.cmp .ult .W64 (.lit 0) (.reg .rsi))).eval E = false := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false', decide_eq_true_eq] at h1
    rw [show (Sym.reg .rsi).eval E = m.regs.get64 .rsi from rfl] at h1
    unfold lenOf at h0
    exact absurd h1 (by rw [h0]; exact Nat.lt_irrefl _)
  · -- One range.
    have h1 := (hone _ hc.1).mp rfl
    have hok := gA2_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨hax, hcx⟩, hdx⟩, hsi'⟩, hdi⟩, hsp⟩, hcs⟩, hmem⟩ := hok
    refine ⟨0, hpc', by omega, (hm'.regs .rax _ hax).trans rfl, hm'.regs .rcx _ hcx, hm'.regs .rdx _ hdx,
      hm'.regs .rsi _ hsi', hm'.regs .rdi _ hdi, (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      hm'.calleeSaved hcs, Match.dmem_eq hm' hwf hmem, hm'.df, ?_⟩
    rw [h1, halve]
    simp
  · -- The loop.
    have h1 : ¬lenOf m = 1 := fun h => absurd ((hone _ hc.1).mpr h) (by decide)
    have h0 : ¬lenOf m = 0 := fun h => absurd ((hsi _ hc.2.1).mpr h) (by decide)
    have hok := gA3_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hax, hcx⟩, hdx⟩, hsi'⟩, hdi⟩, h8⟩, hsp⟩, hcs⟩, hmem⟩ := hok
    have hH : KHead k m (lenOf m) 0 st' := ⟨hpc', by omega, by omega, (hm'.regs .r8 _ h8).trans (ofNat_toNat_rsi m).symm,
      (hm'.regs .rax _ hax).trans rfl, hm'.regs .rcx _ hcx, hm'.regs .rdx _ hdx, hm'.regs .rsi _ hsi',
      hm'.regs .rdi _ hdi, (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      hm'.calleeSaved hcs, Match.dmem_eq hm' hwf hmem, hm'.df, rfl⟩
    refine Eventually.bind (Sym.loop (Q := fun st => ∃ b, KTail k m b st)
      (fun n st => ∃ size base, n = size ∧ KHead k m size base st)
      (fun _ st ⟨size, base, hn, hH⟩ => Eventually.mono (turn hp hpre st hH) fun st' h =>
        h.elim .inl fun ⟨b', hH'⟩ => .inr ⟨size - size / 2, by have := hH.sz; omega, size - size / 2, b', rfl, hH'⟩)
      ⟨lenOf m, 0, rfl, hH⟩) done

end

end

end X86.Pilot.GkrKnown
