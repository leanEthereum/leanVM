module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.Slot_a08c5409
public meta import X86.Code.F.Slot_a08c5409
public meta import X86.Sym

/-!
# Pilot: `cpu::hints::WordMap::slot`, linear probing

`WordMap::slot(&self, key)` (`crates/stable_prover/lean_vm_core/src/cpu/hints.rs`): from the key's Fibonacci hash,
the first slot that is empty or holds the key. LTO passes the slots' address in RDI, their count (a power of two) in
RSI, the key in RDX. A slot is an `Option<(u64, u32)>` of 24 bytes, its tag a `u32` at 0 (`Some` is 1), its key at 8.
The probe ends only at such a slot, which the precondition asks for (the Rust keeps the table at most half full). The
contract states the probe as it runs (`probe`), with the count as fuel.
-/

namespace X86.Pilot.WordMapSlot

open X86.Sym X86.Code.F.Slot_a08c5409

@[expose] public section

/-- At the entry: the return address (region 0). -/
def SA : SState := init [8] [(.rsp, .ptr 0 0)]

/-- The slot at RAX. -/
def atS : Sym := .bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax)
  (.lit 2))) (.lit 8))

/-- A slot (region 0), the return address (region 1). -/
def KL : SState := (init [16, 8] [(.rsp, .ptr 1 0)]).withAlias atS 0 0

-- To the loop's head, or the index's bound check.
sym_walk wA := run code jumps [13] 0 SA
-- A probe.
sym_walk wL := run code jumps [13] 13 KL

/-- The shift count `64 - tzcnt(n)`, as the binary computes it. -/
def cntS : Sym := .bin .merge .W8 (.un .tzcnt .W64 (.reg .rsi)) (.un .neg .W8 (.un .tzcnt .W64 (.reg .rsi)))

/-- The hash's top bits. -/
def hashS : Sym := .bin .shr .W64 (.bin .mul .W64 (.lit 11400714819323198485) (.bin .xor .W64
  (.bin .shr .W64 (.reg .rdx) (.lit 32)) (.reg .rdx))) cntS

theorem wA_ok : (wA.S1.reg .rax == some hashS && wA.S1.reg .rsi == some (.bin .sub .W64 (.reg .rsi) (.lit 1)) &&
    wA.S1.reg .rdx == some (.reg .rdx) && wA.S1.reg .rdi == some (.reg .rdi) && wA.S1.reg .rsp == some (.ptr 0 0) &&
    csOk wA.S1 && wA.S1.mem == []) = true := by decide +kernel

theorem wL_ok : (([wL.S0, wL.S1].all fun S => S.reg .rax == some (.reg .rax) && S.reg .rsp == some (.ptr 1 8) &&
      csOk S && S.mem == []) &&
    wL.S2.reg .rax == some (.bin .and .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.reg .rsi)) &&
    wL.S2.reg .rsi == some (.reg .rsi) && wL.S2.reg .rdx == some (.reg .rdx) && wL.S2.reg .rdi == some (.reg .rdi) &&
    wL.S2.reg .rsp == some (.ptr 1 0) && csOk wL.S2 && wL.S2.mem == []) = true := by decide +kernel

theorem cnt_ok : ∀ t < 64, 1 ≤ t → shiftCount .W64 (BinOp.apply .merge .W8 (UnOp.apply .tzcnt .W64
    (BitVec.ofNat 64 (2 ^ t))) (UnOp.apply .neg .W8 (UnOp.apply .tzcnt .W64 (BitVec.ofNat 64 (2 ^ t))))) = 64 - t := by
  decide +kernel

/-- Slot `i`'s tag is `Some`'s. -/
def occ (d : DataMem) (P : BitVec 64) (i : Nat) : Bool := low .W32 (wordN d (P + BitVec.ofNat 64 (24 * i)) 4) == 1

/-- Slot `i`'s key. -/
def keyAt (d : DataMem) (P : BitVec 64) (i : Nat) : BitVec 64 := word d (P + BitVec.ofNat 64 (24 * i + 8))

/-- The probe stops at slot `i`: empty, or the key's. -/
def stops (d : DataMem) (P key : BitVec 64) (i : Nat) : Bool := !occ d P i || keyAt d P i == key

/-- The probe from slot `i`, at most `f` slots, over `n` slots. -/
def probe (d : DataMem) (P key : BitVec 64) (n : Nat) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i => if stops d P key i then i else probe d P key n f ((i + 1) % n)

/-- The first slot: the hash's top `log2 n` bits. -/
def hashOf (key : BitVec 64) (n : Nat) : Nat :=
  (((key ^^^ key.ushiftRight 32) * BitVec.ofNat 64 0x9E3779B97F4A7C15).ushiftRight (64 - n.log2)).toNat

def slotsOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def lenOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def keyOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdx

/-- The precondition: at least two slots, a power of two; the slots and the return address data memory, apart, not
wrapping; a slot that stops the probe within a turn of the table. -/
structure Pre (m : MachineData) : Prop where
  two : 2 ≤ lenOf m
  pow : lenOf m = 2 ^ (lenOf m).log2
  sMap : Mapped m.dmem (slotsOf m) (24 * lenOf m)
  sNw : NoWrap (slotsOf m) (24 * lenOf m)
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  sK : Apart (slotsOf m) (24 * lenOf m) (rspOf m) 8
  found : ∃ j < lenOf m, stops m.dmem (slotsOf m) (keyOf m) ((hashOf (keyOf m) (lenOf m) + j) % lenOf m) = true

/-- The postcondition: the probe's slot; memory and the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = BitVec.ofNat 64 (probe m.dmem (slotsOf m) (keyOf m) (lenOf m) (lenOf m)
    (hashOf (keyOf m) (lenOf m))) ∧ m'.dmem = m.dmem ∧ Saved m m'

theorem hash_lt {key : BitVec 64} {n : Nat} (hn : n = 2 ^ n.log2) (h0 : 0 < n) (hl : n < 2 ^ 64) :
    hashOf key n < n := by
  have ht : n.log2 < 64 := (Nat.log2_lt (by omega)).2 hl
  unfold hashOf
  rw [show ∀ (x : BitVec 64) (s : Nat), x.ushiftRight s = x >>> s from fun _ _ => rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  have h := (((key ^^^ key.ushiftRight 32) * BitVec.ofNat 64 0x9E3779B97F4A7C15)).isLt
  generalize n.log2 = t at hn ht ⊢
  rw [hn, ← Nat.pow_add, show t + (64 - t) = 64 by omega]
  exact h

theorem probe_succ {d : DataMem} {P key : BitVec 64} {n f i : Nat} :
    probe d P key n (f + 1) i = if stops d P key i then i else probe d P key n f ((i + 1) % n) := rfl

section
variable [XHostV]

/-- At the loop's head: slot `i`, at most `f` slots left. -/
structure LHead (k : Nat) (m : MachineData) (f i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 13)
  lt : i < lenOf m
  fuel : ∃ j < f, stops m.dmem (slotsOf m) (keyOf m) ((i + j) % lenOf m) = true
  eq : probe m.dmem (slotsOf m) (keyOf m) (lenOf m) f i =
    probe m.dmem (slotsOf m) (keyOf m) (lenOf m) (lenOf m) (hashOf (keyOf m) (lenOf m))
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 i
  rsi : st.data.regs.get64 .rsi = m.regs.get64 .rsi - 1
  rdx : st.data.regs.get64 .rdx = keyOf m
  rdi : st.data.regs.get64 .rdi = slotsOf m
  rsp : rspOf st.data = rspOf m
  cs : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r
  dmem : st.data.dmem = m.dmem
  df : st.data.df = m.df

/-- The return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- The environment of slot `i`. -/
abbrev EK (m d : MachineData) (i : Nat) : Env :=
  Env.ofMachine d [(slotsOf m + BitVec.ofNat 64 (24 * i), 16), (rspOf m, 8)] (fun _ => 0) 0

omit [XHostV] in
theorem wf_EK {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) {i : Nat} (hi : i < lenOf m) :
    (EK m d i).WF := by
  have a0 := hpre.sNw
  have k0 := hpre.kNw
  have aK := hpre.sK
  unfold NoWrap at a0 k0
  unfold Apart at aK
  have hap : Apart (slotsOf m + BitVec.ofNat 64 (24 * i)) 16 (rspOf m) 8 := by range_omega
  exact Env.wf_of ⟨⟨by rw [show (EK m d i).mem0 = d.dmem from rfl, hd]; exact hpre.sMap.shift (by omega),
    hpre.sNw.shift (by omega) (by omega)⟩, ⟨by rw [show (EK m d i).mem0 = d.dmem from rfl, hd]; exact hpre.kMap,
    hpre.kNw⟩, trivial⟩ (by simp [hap])

theorem match_KL {m d : MachineData} (hpre : Pre m) {i : Nat} (hdi : d.regs.get64 .rdi = slotsOf m)
    (hax : d.regs.get64 .rax = BitVec.ofNat 64 i) (hsp : rspOf d = rspOf m) : Match (EK m d i) KL d := by
  have a0 := hpre.sNw
  unfold NoWrap at a0
  have h0 : Match (EK m d i) (init [16, 8] [(.rsp, .ptr 1 0)]) d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      trivial trivial trivial
  refine h0.withAlias ?_
  show BinOp.apply .add .W64 (d.regs.get64 .rdi) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (d.regs.get64 .rax)
    (BinOp.apply .mul .W64 (d.regs.get64 .rax) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
  rw [Env.base_eq (b := slotsOf m + BitVec.ofNat 64 (24 * i)) (n := 16) rfl, hdi, hax]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
  omega

omit [XHostV] in
theorem load_EK {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) {i : Nat} (hi : i < lenOf m) :
    (EK m d i).load 0 8 8 = keyAt m.dmem (slotsOf m) i := by
  have a0 := hpre.sNw
  unfold NoWrap at a0
  rw [load_eq (r := 0) rfl (hd ▸ hpre.sMap.shift (by omega)) (by decide), hd, BitVec.add_assoc, ← BitVec.ofNat_add]
  rfl

omit [XHostV] in
theorem tag_EK {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) {i : Nat} (hi : i < lenOf m) :
    (EK m d i).load 0 0 4 = wordN m.dmem (slotsOf m + BitVec.ofNat 64 (24 * i)) 4 := by
  rw [load_eqN (r := 0) rfl (hd ▸ hpre.sMap.shift (by omega)) (by decide), hd, BitVec.add_zero]

theorem ret_EK {m d : MachineData} (hpre : Pre m) (hd : d.dmem = m.dmem) {i : Nat} {st : MachineState}
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 1 0 8).eval (EK m d i))) : st.pc = retOf m := by
  rw [hpc, show (Sym.load 1 0 8).eval (EK m d i) = (EK m d i).load 1 0 8 from rfl,
    load_eq (r := 1) rfl (hd ▸ hpre.kMap) (by decide), BitVec.add_zero, hd]
  rfl

omit [XHostV] in
theorem next_eq {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < lenOf m) :
    BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1)) (m.regs.get64 .rsi - 1) =
      BitVec.ofNat 64 ((i + 1) % lenOf m) := by
  have hl : lenOf m < 2 ^ 64 := (m.regs.get64 .rsi).isLt
  have h2 := hpre.two
  have hp := hpre.pow
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  have hs : (m.regs.get64 .rsi - 1).toNat = 2 ^ (lenOf m).log2 - 1 := by
    rw [BitVec.toNat_sub, h1, ← hp]
    unfold lenOf at h2 ⊢
    have hx := (m.regs.get64 .rsi).isLt
    simp only [Width.bits] at hx ⊢
    omega
  have hlt := Nat.mod_lt (i + 1) (show 0 < lenOf m by omega)
  rw [BitVec.toNat_and, hs, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, ← hp]
  simp only [BitVec.toNat_ofNat, Width.bits]
  rw [show (i % 2 ^ 64 + 1 % 2 ^ 64) % 2 ^ 64 = i + 1 by omega, Nat.mod_eq_of_lt (a := (i + 1) % lenOf m) (by omega)]

/-- **A probe**: slot `i` stops the probe and returns, or the head at the next slot. -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {f i : Nat} (st : MachineState)
    (hH : LHead k m f i st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ ∃ f' < f, ∃ i', LHead k m f' i' st') st := by
  have hi := hH.lt
  obtain ⟨j, hj, hjs⟩ := hH.fuel
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hwf := wf_EK hpre hH.dmem hi
  have hm := match_KL hpre hH.rdi hH.rax hH.rsp
  have hkey := load_EK hpre hH.dmem (d := st.data) hi
  have htag := tag_EK hpre hH.dmem (d := st.data) hi
  have hok := wL_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hsp0⟩, hcs0⟩, hm0⟩, ⟨⟨⟨hax1, hsp1⟩, hcs1⟩, hm1⟩⟩, hax2⟩, hsi2⟩, hdx2⟩, hdi2⟩, hsp2⟩,
    hcs2⟩, hm2⟩ := hok
  have hocc : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W32 (.load 0 0 4) (.lit 1))).eval (EK m st.data i) = b →
      (occ m.dmem (slotsOf m) i = !b) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply] at hb
    rw [show (Sym.load 0 0 4).eval (EK m st.data i) = _ from htag] at hb
    rw [← hb]
    simp only [occ, Bool.not_not]
    rfl
  have hk : ∀ b : Bool, (SBool.cmp .eq .W64 (.reg .rdx) (.load 0 8 8)).eval (EK m st.data i) = b →
      ((keyAt m.dmem (slotsOf m) i == keyOf m) = b) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64] at hb
    rw [show (Sym.load 0 8 8).eval (EK m st.data i) = _ from hkey,
      show (Sym.reg .rdx).eval (EK m st.data i) = _ from hH.rdx] at hb
    rw [← hb]
    exact Bool.beq_comm
  have ret : ∀ st' : MachineState, Match (EK m st.data i) wL.S0 st'.data ∨ Match (EK m st.data i) wL.S1 st'.data →
      st'.pc = Int64.ofBitVec ((Sym.load 1 0 8).eval (EK m st.data i)) → stops m.dmem (slotsOf m) (keyOf m) i = true →
      Ret m st' := by
    intro st' hm' hpc' hs
    have hpost : probe m.dmem (slotsOf m) (keyOf m) (lenOf m) (lenOf m) (hashOf (keyOf m) (lenOf m)) = i := by
      rw [← hH.eq, probe_succ, hs]
      rfl
    have key : ∀ S, Match (EK m st.data i) S st'.data → S.reg .rax = some (.reg .rax) →
        S.reg .rsp = some (.ptr 1 8) → csOk S = true → S.mem = [] → Ret m st' := by
      intro S h hax hsp hcs hmem
      have hd : st'.data.dmem = m.dmem := (Match.dmem_eq h hwf hmem).trans hH.dmem
      refine ⟨ret_EK hpre hH.dmem hpc', ?_, ?_, hd, fun r hr => (h.calleeSaved hcs r hr).trans (hH.cs r hr),
        hd ▸ Kept.refl _, h.df.trans hH.df⟩
      · rw [show rspOf st'.data = _ from h.regs .rsp _ hsp,
          show (Sym.ptr 1 8).eval (EK m st.data i) = rspOf m + BitVec.ofNat 64 8 from eval_ptr rfl 8]
      · rw [h.regs .rax _ hax, hpost]
        exact hH.rax
    rcases hm' with h | h
    · exact key _ h hax0 hsp0 hcs0 hm0
    · exact key _ h hax1 hsp1 hcs1 hm1
  refine walk_then hp wL hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · refine ret st' (.inl hm') hpc' ?_
    simp only [stops, hocc _ hc.1, Bool.not_true, Bool.not_false, Bool.true_or]
  · refine ret st' (.inr hm') hpc' ?_
    simp only [stops, hk _ hc.1, Bool.or_true]
  · have hs : stops m.dmem (slotsOf m) (keyOf m) i = false := by
      simp only [stops, hocc _ hc.2.1, hk _ hc.1, Bool.not_false, Bool.not_true, Bool.false_or]
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [Nat.add_zero, Nat.mod_eq_of_lt hi, hs] at hjs
      exact Bool.false_ne_true hjs
    have hd : st'.data.dmem = m.dmem := (Match.dmem_eq hm' hwf hm2).trans hH.dmem
    have hn : 0 < lenOf m := by omega
    refine ⟨f', by omega, (i + 1) % lenOf m, hpc', Nat.mod_lt _ hn, ⟨j - 1, by omega, ?_⟩, ?_, ?_,
      (hm'.regs .rsi _ hsi2).trans hH.rsi, (hm'.regs .rdx _ hdx2).trans hH.rdx, (hm'.regs .rdi _ hdi2).trans hH.rdi,
      (hm'.regs .rsp _ hsp2).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      fun r hr => (hm'.calleeSaved hcs2 r hr).trans (hH.cs r hr), hd, hm'.df.trans hH.df⟩
    · rw [Nat.mod_add_mod, show i + 1 + (j - 1) = i + j by omega]
      exact hjs
    · rw [← hH.eq, probe_succ, hs]
      rfl
    · rw [hm'.regs .rax _ hax2]
      show BinOp.apply .and .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1))
        (st.data.regs.get64 .rsi) = _
      rw [hH.rax, hH.rsi]
      exact next_eq hpre hi

/-- **The contract**: placed anywhere, `slot` returns the probe's slot. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hl : lenOf m < 2 ^ 64 := (m.regs.get64 .rsi).isLt
  have h2 := hpre.two
  have hpw := hpre.pow
  have hlt := hash_lt (key := keyOf m) hpw (by omega) hl
  have ht : (lenOf m).log2 < 64 := (Nat.log2_lt (by omega)).2 hl
  have ht1 : 1 ≤ (lenOf m).log2 := by
    rcases Nat.lt_or_ge (lenOf m).log2 1 with h | h
    · rw [show (lenOf m).log2 = 0 by omega] at hpw
      omega
    · exact h
  let E := Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hsi : m.regs.get64 .rsi = BitVec.ofNat 64 (2 ^ (lenOf m).log2) := by
    rw [← hpw]
    exact BitVec.eq_of_toNat_eq (by unfold lenOf at hl ⊢; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl])
  have hh : hashS.eval E = BitVec.ofNat 64 (hashOf (keyOf m) (lenOf m)) := by
    show BinOp.apply .shr .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 11400714819323198485) (BinOp.apply .xor .W64
      (BinOp.apply .shr .W64 (m.regs.get64 .rdx) (BitVec.ofNat 64 32)) (m.regs.get64 .rdx)))
      (BinOp.apply .merge .W8 (UnOp.apply .tzcnt .W64 (m.regs.get64 .rsi))
        (UnOp.apply .neg .W8 (UnOp.apply .tzcnt .W64 (m.regs.get64 .rsi)))) = _
    rw [hsi]
    have hc := cnt_ok _ ht ht1
    generalize BinOp.apply .merge .W8 _ _ = c at hc
    simp only [BinOp.apply, low_W64, ext_W64, hc, show shiftCount .W64 (BitVec.ofNat 64 32) = 32 from rfl]
    unfold hashOf keyOf
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.mul_comm, BitVec.xor_comm]
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
  · exfalso
    have h1 : (SBool.not (SBool.cmp .ult .W64 hashS (.reg .rsi))).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    rw [hh, show (Sym.reg .rsi).eval E = m.regs.get64 .rsi from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show hashOf (keyOf m) (lenOf m) < 2 ^ 64 by omega)] at h1
    exact h1 hlt
  · have hok := wA_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hax, hsi'⟩, hdx⟩, hdi⟩, hsp⟩, hcs⟩, hmem⟩ := hok
    have hH : LHead k m (lenOf m) (hashOf (keyOf m) (lenOf m)) st' :=
      ⟨hpc', hlt, by simpa using hpre.found, rfl, (hm'.regs .rax _ hax).trans hh, hm'.regs .rsi _ hsi',
        hm'.regs .rdx _ hdx, hm'.regs .rdi _ hdi,
        (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), hm'.calleeSaved hcs,
        Match.dmem_eq hm' hwf hmem, hm'.df⟩
    exact Sym.loop (Q := Ret m) (fun f st => ∃ i, LHead k m f i st)
      (fun _ st ⟨_, hH⟩ => turn hp hpre st hH) ⟨_, hH⟩

end

end

end X86.Pilot.WordMapSlot
