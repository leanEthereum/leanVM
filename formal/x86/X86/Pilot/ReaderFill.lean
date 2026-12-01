module

public import X86.Sym.Facts
public import X86.Sym.Copy
public import X86.Spec.Word
public import X86.Code.F.Fill_28bc93f7
public meta import X86.Code.F.Fill_28bc93f7
public meta import X86.Sym

/-!
# Pilot: `isa::bytes::Reader::fill`, little-endian words from a byte reader

`fill(&mut self, out)` (`crates/isa/src/bytes.rs`): for each of `out`'s `n` words, the next four bytes of the reader
as a `u32`, the reader advanced past them; `None` (AL zero) when fewer than four bytes are left. The binary assumes
`n` nonzero (its callers'), so the contract asks it. A turn is two walks, cut at its length test, so that a turn
past the reader's end owns no region there.
-/

namespace X86.Pilot.ReaderFill

open X86.Sym X86.Code.F.Fill_28bc93f7

@[expose] public section

/-- At the entry: the reader (region 0), the return address (region 1). -/
def R0 : SState := init [16, 8] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 0)]

/-- At the loop's head: the return address. -/
def RT : SState := init [8] [(.rsp, .ptr 0 0)]

/-- Past the length test: the reader (region 0), the input word (region 1, 4 below RAX), the output slot (region 2,
4 below RSI + RCX), the return address (region 3). -/
def RW : SState := ((init [16, 4, 4, 8] [(.rdi, .ptr 0 0), (.rsp, .ptr 3 0)]).withAlias (.reg .rax) 1 4).withAlias
  (.bin .add .W64 (.reg .rsi) (.reg .rcx)) 2 4

sym_walk rA := run code jumps [7] 0 R0
sym_walk rT := run code jumps [11] 7 RT
sym_walk rW := run code jumps [7] 11 RW

theorem rA_ok : (rA.S0.reg .rax == some (.bin .add .W64 (.lit 4) (.load 0 0 8)) && rA.S0.reg .rcx == some (.lit 4) &&
    rA.S0.reg .rdx == some (.un .neg .W64 (.bin .shl .W64 (.reg .rdx) (.lit 2))) && rA.S0.reg .rsi == some (.reg .rsi) &&
    rA.S0.reg .rdi == some (.ptr 0 0) && rA.S0.reg .r8 == some (.load 0 8 8) && rA.S0.reg .rsp == some (.ptr 1 0) &&
    csOk rA.S0 && rA.S0.mem == []) = true := by decide +kernel

theorem rT_ok : (rT.S0.reg .rax == some (.bin .merge .W8 (.reg .rax)
      (.ite (SBool.cmp .ult .W64 (.reg .r8) (.lit 4)).not (.lit 1) (.lit 0))) &&
    rT.S0.reg .rsp == some (.ptr 0 8) && csOk rT.S0 && rT.S0.mem == [] &&
    ([.rax, .rcx, .rdx, .rsi, .rdi, .r8] : List Reg64).all (fun q => rT.S1.reg q == some (.reg q)) &&
    rT.S1.reg .r9 == some (.reg .r8) && rT.S1.reg .rsp == some (.ptr 0 0) && csOk rT.S1 && rT.S1.mem == []) = true := by
  decide +kernel

/-- The reader's remaining length, four down. -/
def lenS : Sym := .bin .add .W64 (.reg .r9) (.lit 18446744073709551612)

theorem rW_ok : (([rW.S0, rW.S1].all fun S => S.reg .rcx == some (.bin .add .W64 (.lit 4) (.reg .rcx)) &&
      S.reg .rdx == some (.reg .rdx) && S.reg .rsi == some (.reg .rsi) && S.reg .rdi == some (.ptr 0 0) &&
      S.reg .r8 == some lenS && csOk S && copyOk S.mem 2 0 1 0 4 && loadSym S.mem 0 0 8 == .reg .rax &&
      loadSym S.mem 0 8 8 == lenS && writesWithin S [(0, 0, 16), (2, 0, 4)] && S.regions == [16, 4, 4, 8]) &&
    rW.S0.reg .rax == some (.bin .add .W64 (.lit 4) (.reg .rax)) && rW.S0.reg .rsp == some (.ptr 3 0) &&
    rW.S1.reg .rax == some (.bin .merge .W8 (.bin .add .W64 (.lit 4) (.reg .rax))
      (.ite (SBool.cmp .ult .W64 (.reg .r9) (.lit 4)).not (.lit 1) (.lit 0))) &&
    rW.S1.reg .rsp == some (.ptr 3 8)) = true := by decide +kernel

/-- The reader, its bytes and length; the output and its length. -/
def selfOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def inOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m)
def lenOf (m : MachineData) : Nat := (word m.dmem (selfOf m + BitVec.ofNat 64 8)).toNat
def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def nOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- The words read: `n`, or as many as the reader holds. -/
def kOf (m : MachineData) : Nat := min (nOf m) (lenOf m / 4)

/-- The precondition: a nonzero count; the reader, its bytes, the output and the return address data memory, apart,
not wrapping. -/
structure Pre (m : MachineData) : Prop where
  n0 : 0 < nOf m
  sMap : Mapped m.dmem (selfOf m) 16
  sNw : NoWrap (selfOf m) 16
  iMap : Mapped m.dmem (inOf m) (lenOf m)
  iNw : NoWrap (inOf m) (lenOf m)
  oMap : Mapped m.dmem (outOf m) (4 * nOf m)
  oNw : NoWrap (outOf m) (4 * nOf m)
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  si : Apart (selfOf m) 16 (inOf m) (lenOf m)
  so : Apart (selfOf m) 16 (outOf m) (4 * nOf m)
  sk : Apart (selfOf m) 16 (rspOf m) 8
  io : Apart (inOf m) (lenOf m) (outOf m) (4 * nOf m)
  ik : Apart (inOf m) (lenOf m) (rspOf m) 8
  ok : Apart (outOf m) (4 * nOf m) (rspOf m) 8

/-- The postcondition: the first `k` words of the output the reader's next bytes, byte for byte; the reader past them;
AL whether all `n` were there; every other byte as it was but the reader and those words; the callee-saved
registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ j < kOf m, ∀ t < 4, m'.dmem.get? (outOf m + BitVec.ofNat 64 (4 * j + t)) =
      some ((m.dmem.get? (inOf m + BitVec.ofNat 64 (4 * j + t))).getD 0)) ∧
    word m'.dmem (selfOf m) = inOf m + BitVec.ofNat 64 (4 * kOf m) ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (lenOf m - 4 * kOf m) ∧
    low .W8 (m'.regs.get64 .rax) = (if nOf m ≤ lenOf m / 4 then 1 else 0) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (selfOf m) 16 p ∨ InRange (outOf m) (4 * kOf m) p) ∧ Saved m m'

section
variable [XHostV]

/-- At the loop's head, `i` words read. -/
structure FHead (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 7)
  lt : i < nOf m
  le : 4 * i ≤ lenOf m
  rax : st.data.regs.get64 .rax = inOf m + BitVec.ofNat 64 (4 * i + 4)
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (4 * i + 4)
  rdx : st.data.regs.get64 .rdx = -BitVec.ofNat 64 (4 * nOf m)
  rsi : st.data.regs.get64 .rsi = outOf m
  rdi : st.data.regs.get64 .rdi = selfOf m
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (lenOf m - 4 * i)
  rsp : rspOf st.data = rspOf m
  cs : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = m.df
  done : ∀ j < i, ∀ t < 4, st.data.dmem.get? (outOf m + BitVec.ofNat 64 (4 * j + t)) =
    some ((m.dmem.get? (inOf m + BitVec.ofNat 64 (4 * j + t))).getD 0)
  w0 : word st.data.dmem (selfOf m) = inOf m + BitVec.ofNat 64 (4 * i)
  w8 : word st.data.dmem (selfOf m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (lenOf m - 4 * i)
  frame : SameOutside m.dmem st.data.dmem fun p => InRange (selfOf m) 16 p ∨ InRange (outOf m) (4 * i) p
  kept : Kept m.dmem st.data.dmem

/-- Past the length test: `i` words read, four bytes left. -/
structure ATest (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 11)
  lt : i < nOf m
  ge : 4 * i + 4 ≤ lenOf m
  rax : st.data.regs.get64 .rax = inOf m + BitVec.ofNat 64 (4 * i + 4)
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (4 * i + 4)
  rdx : st.data.regs.get64 .rdx = -BitVec.ofNat 64 (4 * nOf m)
  rsi : st.data.regs.get64 .rsi = outOf m
  rdi : st.data.regs.get64 .rdi = selfOf m
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (lenOf m - 4 * i)
  rsp : rspOf st.data = rspOf m
  cs : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = m.df
  done : ∀ j < i, ∀ t < 4, st.data.dmem.get? (outOf m + BitVec.ofNat 64 (4 * j + t)) =
    some ((m.dmem.get? (inOf m + BitVec.ofNat 64 (4 * j + t))).getD 0)
  frame : SameOutside m.dmem st.data.dmem fun p => InRange (selfOf m) 16 p ∨ InRange (outOf m) (4 * i) p
  kept : Kept m.dmem st.data.dmem

/-- What the contract's end needs. -/
abbrev Q (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- **A word**: the four bytes to the output slot, the reader advanced; the head with `i + 1`, or the return. -/
theorem part2 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hT : ATest k m i st) : Eventually (stepX) (fun st' => Q m st' ∨ FHead k m (i + 1) st') st := by
  have hlt := hT.lt
  have hge := hT.ge
  have s0 := hpre.sNw
  have i0 := hpre.iNw
  have o0 := hpre.oNw
  have k0 := hpre.kNw
  have asi := hpre.si
  have aso := hpre.so
  have ask := hpre.sk
  have aio := hpre.io
  have aik := hpre.ik
  have aok := hpre.ok
  unfold NoWrap at s0 i0 o0 k0
  unfold Apart at asi aso ask aio aik aok
  have hn64 : nOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hl64 : lenOf m < 2 ^ 64 := (word m.dmem (selfOf m + BitVec.ofNat 64 8)).isLt
  have hk := hT.kept
  have a1 : Apart (selfOf m) 16 (inOf m + BitVec.ofNat 64 (4 * i)) 4 := by range_omega
  have a2 : Apart (selfOf m) 16 (outOf m + BitVec.ofNat 64 (4 * i)) 4 := by range_omega
  have a3 : Apart (inOf m + BitVec.ofNat 64 (4 * i)) 4 (outOf m + BitVec.ofNat 64 (4 * i)) 4 := by range_omega
  have a4 : Apart (inOf m + BitVec.ofNat 64 (4 * i)) 4 (rspOf m) 8 := by range_omega
  have a5 : Apart (outOf m + BitVec.ofNat 64 (4 * i)) 4 (rspOf m) 8 := by range_omega
  let E := Env.ofMachine st.data [(selfOf m, 16), (inOf m + BitVec.ofNat 64 (4 * i), 4),
    (outOf m + BitVec.ofNat 64 (4 * i), 4), (rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.sMap.of_kept hk, hpre.sNw⟩, ⟨(hpre.iMap.shift (by omega)).of_kept hk,
    hpre.iNw.shift (by omega) (by omega)⟩, ⟨(hpre.oMap.shift (by omega)).of_kept hk, hpre.oNw.shift (by omega) (by omega)⟩,
    ⟨hpre.kMap.of_kept hk, hpre.kNw⟩, trivial⟩ (by simp [E, a1, a2, a3, a4, a5, hpre.sk])
  have hm : Match E RW st.data := by
    have h0 : Match E (init [16, 4, 4, 8] [(.rdi, .ptr 0 0), (.rsp, .ptr 3 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hT.rdi.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        hT.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show st.data.regs.get64 .rax = E.base 1 + BitVec.ofInt 64 4
      rw [Env.base_eq (b := inOf m + BitVec.ofNat 64 (4 * i)) (n := 4) rfl, hT.rax, BitVec.add_assoc,
        show BitVec.ofInt 64 4 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (st.data.regs.get64 .rcx) = E.base 2 + BitVec.ofInt 64 4
      rw [Env.base_eq (b := outOf m + BitVec.ofNat 64 (4 * i)) (n := 4) rfl, hT.rsi, hT.rcx, BitVec.add_assoc,
        show BitVec.ofInt 64 4 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
      simp only [BinOp.apply, low_W64, ext_W64]
  have hok := rW_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcx0, hdx0⟩, hsi0⟩, hdi0⟩, h80⟩, hcs0⟩, hcp0⟩, hw00⟩, hw80⟩, hww0⟩, hr0⟩,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcx1, hdx1⟩, hsi1⟩, hdi1⟩, h81⟩, hcs1⟩, hcp1⟩, hw01⟩, hw81⟩, hww1⟩, hr1⟩⟩, hax0⟩, hsp0⟩, hax1⟩, hsp1⟩ := hok
  have hlen : lenS.eval E = BitVec.ofNat 64 (lenOf m - 4 * (i + 1)) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .r9) (BitVec.ofNat 64 18446744073709551612) = _
    rw [hT.r9]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 18446744073709551612).toNat = 2 ^ 64 - 4 from rfl, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    simp only [Width.bits]
    omega
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 4) (.bin .add .W64 (.reg .rdx)
      (.reg .rcx))) (.lit 4))).eval E = b → (b = true ↔ i + 1 < nOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [← hb, show E.regs .rdx = _ from hT.rdx, show E.regs .rcx = _ from hT.rcx]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h
      rcases Nat.lt_or_ge (i + 1) (nOf m) with h' | h'
      · exact h'
      · exact absurd (BitVec.eq_of_toNat_eq (by
          simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat, Width.bits]; omega)) h
    · intro h h'
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat, Width.bits] at this
      omega
  have after : ∀ (S : SState) (st' : MachineState), Match E S st'.data → copyOk S.mem 2 0 1 0 4 = true →
      loadSym S.mem 0 0 8 = .reg .rax → loadSym S.mem 0 8 8 = lenS → writesWithin S [(0, 0, 16), (2, 0, 4)] = true →
      S.regions = [16, 4, 4, 8] →
      (∀ j < i + 1, ∀ t < 4, st'.data.dmem.get? (outOf m + BitVec.ofNat 64 (4 * j + t)) =
        some ((m.dmem.get? (inOf m + BitVec.ofNat 64 (4 * j + t))).getD 0)) ∧
      word st'.data.dmem (selfOf m) = inOf m + BitVec.ofNat 64 (4 * (i + 1)) ∧
      word st'.data.dmem (selfOf m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (lenOf m - 4 * (i + 1)) ∧
      (SameOutside m.dmem st'.data.dmem fun p => InRange (selfOf m) 16 p ∨ InRange (outOf m) (4 * (i + 1)) p) ∧
      Kept m.dmem st'.data.dmem := by
    intro S st' hm' hcp hw0 hw8 hww hr
    have hf : SameOutside st.data.dmem st'.data.dmem fun q => InRange (selfOf m) 16 q ∨
        InRange (outOf m + BitVec.ofNat 64 (4 * i)) 4 q := by
      refine (hm'.sameOutside_within hwf hww).mono fun q ⟨p, hp', b, sz, hbq, h1, h2⟩ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        exact .inl ((inRange_iff (by omega)).mpr ⟨by dsimp only at h1; omega, by dsimp only at h2; omega⟩)
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        exact .inr ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          ⟨by dsimp only at h1; omega, by dsimp only at h2; omega⟩)
    refine ⟨fun j hj t ht => ?_, ?_, ?_, (hT.frame.trans hf).mono fun q h => ?_, hk.trans (hm'.kept hwf)⟩
    · rcases Nat.lt_or_ge j i with h | h
      · rw [hf _ fun h' => by rcases h' with h' | h' <;> revert h' <;> range_omega]
        exact hT.done j h t ht
      · obtain rfl : j = i := by omega
        have hc := hm'.copy hcp (d := 2) (s := 1) (bd := outOf m + BitVec.ofNat 64 (4 * j))
          (bs := inOf m + BitVec.ofNat 64 (4 * j)) (szd := 4) (szs := 4) rfl (by decide) rfl ht
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.zero_add] at hc
        rw [hc, show E.mem0 = st.data.dmem from rfl,
          hT.frame _ fun h' => by rcases h' with h' | h' <;> revert h' <;> range_omega]
    · rw [show selfOf m = selfOf m + BitVec.ofNat 64 0 by rw [BitVec.add_zero],
        hm'.word hwf (r := 0) (sz := 16) (by rw [hr]; rfl) rfl (by decide), hw0]
      show st.data.regs.get64 .rax = _
      rw [hT.rax, show 4 * i + 4 = 4 * (i + 1) by omega]
    · rw [hm'.word hwf (r := 0) (sz := 16) (by rw [hr]; rfl) rfl (by decide), hw8]
      exact hlen
    · rcases h with (h | h) | (h | h)
      · exact .inl h
      · exact .inr (h.mono (by omega))
      · exact .inl h
      · exact .inr (h.widen (by omega) (hpre.oNw.mono (by omega)) (by decide))
  have hret : word st.data.dmem (rspOf m) = word m.dmem (rspOf m) :=
    hT.frame.word fun j hj h => by rcases h with h | h <;> revert h <;> range_omega
  refine walk_then hp rW hwf (by walk_ret) hT.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- The next word.
    have hn := (hcond _ hc.1).mp rfl
    obtain ⟨hdone, hw0', hw8', hframe, hkept⟩ := after _ st' hm' hcp0 hw00 hw80 hww0 hr0
    refine ⟨hpc', hn, by omega, ?_, ?_, (hm'.regs .rdx _ hdx0).trans hT.rdx, (hm'.regs .rsi _ hsi0).trans hT.rsi,
      (hm'.regs .rdi _ hdi0).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), (hm'.regs .r8 _ h80).trans hlen,
      (hm'.regs .rsp _ hsp0).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      fun r hr => (hm'.calleeSaved hcs0 r hr).trans (hT.cs r hr), hm'.df.trans hT.df, hdone, hw0', hw8', hframe, hkept⟩
    · rw [hm'.regs .rax _ hax0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (st.data.regs.get64 .rax) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hT.rax, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * i + 4 + 4 = 4 * (i + 1) + 4 by omega]
    · rw [hm'.regs .rcx _ hcx0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (st.data.regs.get64 .rcx) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hT.rcx, ← BitVec.ofNat_add, show 4 + (4 * i + 4) = 4 * (i + 1) + 4 by omega]
  · -- All `n` words: the return.
    have hn : ¬i + 1 < nOf m := fun h => absurd ((hcond _ hc.1).mpr h) (by decide)
    have hkO : kOf m = i + 1 := by unfold kOf; omega
    obtain ⟨hdone, hw0', hw8', hframe, hkept⟩ := after _ st' hm' hcp1 hw01 hw81 hww1 hr1
    obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 3) (sz := 8) rfl (hpre.kMap.of_kept hk) (by decide) hret hsp1 hpc'
    refine ⟨hpcR, hspR, fun j hj t ht => hdone j (by omega) t ht, by rw [hkO]; exact hw0', by rw [hkO]; exact hw8', ?_,
      by rw [hkO]; exact hframe, fun r hr => (hm'.calleeSaved hcs1 r hr).trans (hT.cs r hr), hkept,
      hm'.df.trans hT.df⟩
    rw [hm'.regs .rax _ hax1]
    show low .W8 (BinOp.apply .merge .W8 _ (if (SBool.not (SBool.cmp .ult .W64 (.reg .r9) (.lit 4))).eval E then
      BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) = _
    have h4 : (SBool.not (SBool.cmp .ult .W64 (.reg .r9) (.lit 4))).eval E = true := by
      simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not]
      rw [show (Sym.reg .r9).eval E = _ from hT.r9, show (Sym.lit 4).eval E = BitVec.ofNat 64 4 from rfl]
      simp only [BitVec.toNat_ofNat, Width.bits]
      omega
    rw [h4]
    simp only [↓reduceIte, BinOp.apply, X86.Sym.Gf2.low8_replaceLow, show nOf m ≤ lenOf m / 4 by omega]
    rfl

/-- **A turn**: the length test, then the word or the return. -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : FHead k m i st) : Eventually (stepX) (fun st' => Q m st' ∨ FHead k m (i + 1) st') st := by
  have hlt := hH.lt
  have hle := hH.le
  have s0 := hpre.sNw
  have o0 := hpre.oNw
  have k0 := hpre.kNw
  have ask := hpre.sk
  have aok := hpre.ok
  unfold NoWrap at s0 o0 k0
  unfold Apart at ask aok
  have hl64 : lenOf m < 2 ^ 64 := (word m.dmem (selfOf m + BitVec.ofNat 64 8)).isLt
  have hmapK : Mapped st.data.dmem (rspOf m) 8 := hpre.kMap.of_kept hH.kept
  let E := Env.ofMachine st.data [(rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmapK, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E RT st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial
      trivial trivial
  have hok := rT_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hax0, hsp0⟩, hcs0⟩, hm0⟩, hax1, hcx1, hdx1, hsi1, hdi1, h81⟩, h91⟩, hsp1⟩, hcs1⟩, hm1⟩ := hok
  have hcond : ∀ b : Bool, ((SBool.cmp .ult .W64 (.reg .r8) (.lit 3)).or (SBool.cmp .eq .W64 (.reg .r8) (.lit 3))).eval E =
      b → (b = true ↔ lenOf m - 4 * i ≤ 3) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .r8).eval E = _ from hH.r8, show (Sym.lit 3).eval E = BitVec.ofNat 64 3 from rfl]
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro (h | h)
      · simp only [BitVec.toNat_ofNat, Width.bits] at h
        omega
      · have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega
    · intro h
      rcases Nat.lt_or_ge (lenOf m - 4 * i) 3 with h' | h'
      · exact .inl (by simp only [BitVec.toNat_ofNat, Width.bits]; omega)
      · exact .inr (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
  refine walk_then hp rT hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · -- Fewer than four bytes left: the return.
    have h3 := (hcond _ hc.1).mp rfl
    have hkO : kOf m = i := by unfold kOf; omega
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    have hret : word st.data.dmem (rspOf m) = word m.dmem (rspOf m) :=
      hH.frame.word fun j hj h => by rcases h with h | h <;> revert h <;> range_omega
    obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 0) (sz := 8) rfl hmapK (by decide) hret hsp0 hpc'
    refine ⟨hpcR, hspR, fun j hj t ht => by rw [hd]; exact hH.done j (by omega) t ht, by rw [hd, hkO]; exact hH.w0,
      by rw [hd, hkO]; exact hH.w8, ?_, by rw [hd, hkO]; exact hH.frame,
      fun r hr => (hm'.calleeSaved hcs0 r hr).trans (hH.cs r hr), hd ▸ hH.kept, hm'.df.trans hH.df⟩
    rw [hm'.regs .rax _ hax0]
    show low .W8 (BinOp.apply .merge .W8 _ (if (SBool.not (SBool.cmp .ult .W64 (.reg .r8) (.lit 4))).eval E then
      BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) = _
    have h4 : (SBool.not (SBool.cmp .ult .W64 (.reg .r8) (.lit 4))).eval E = false := by
      simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false', decide_eq_true_eq]
      rw [show (Sym.reg .r8).eval E = _ from hH.r8, show (Sym.lit 4).eval E = BitVec.ofNat 64 4 from rfl]
      simp only [BitVec.toNat_ofNat, Width.bits]
      omega
    rw [h4]
    simp only [Bool.false_eq_true, ↓reduceIte, BinOp.apply, X86.Sym.Gf2.low8_replaceLow,
      show ¬nOf m ≤ lenOf m / 4 by omega]
    rfl
  · -- Four bytes or more: the word.
    have h3 : ¬lenOf m - 4 * i ≤ 3 := fun h => absurd ((hcond _ hc.1).mpr h) (by decide)
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm1
    exact part2 hp hpre st' ⟨hpc', hlt, by omega, (hm'.regs .rax _ hax1).trans hH.rax, (hm'.regs .rcx _ hcx1).trans hH.rcx,
      (hm'.regs .rdx _ hdx1).trans hH.rdx, (hm'.regs .rsi _ hsi1).trans hH.rsi, (hm'.regs .rdi _ hdi1).trans hH.rdi,
      (hm'.regs .r9 _ h91).trans hH.r8, (hm'.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      fun r hr => (hm'.calleeSaved hcs1 r hr).trans (hH.cs r hr), hm'.df.trans hH.df,
      fun j hj t ht => by rw [hd]; exact hH.done j hj t ht, hd ▸ hH.frame, hd ▸ hH.kept⟩

/-- **The contract**: placed anywhere, `fill` reads the reader's next words into the output, as many as it holds. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hn0 := hpre.n0
  have o0 := hpre.oNw
  unfold NoWrap at o0
  have hn64 : nOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  let E := Env.ofMachine m [(selfOf m, 16), (rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hpre.kMap, hpre.kNw⟩, trivial⟩ (by simp [E, hpre.sk])
  have hm : Match E R0 m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hok := rA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hax, hcx⟩, hdx⟩, hsi⟩, hdi⟩, h8⟩, hsp⟩, hcs⟩, hmem⟩ := hok
  refine walk_then hp rA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
  have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hmem
  have h0 : FHead k m 0 st' := by
    refine ⟨hpc', hn0, Nat.zero_le _, ?_, (hm'.regs .rcx _ hcx).trans rfl, ?_, hm'.regs .rsi _ hsi,
      (hm'.regs .rdi _ hdi).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), ?_,
      (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), hm'.calleeSaved hcs, hm'.df,
      fun j hj => absurd hj (Nat.not_lt_zero j), by rw [hd, Nat.mul_zero, BitVec.add_zero]; rfl, ?_,
      fun q _ => by rw [hd], hd ▸ Kept.refl _⟩
    · rw [hm'.regs .rax _ hax]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (E.load 0 0 8) = _
      rw [load_eq (r := 0) rfl hpre.sMap (by decide), BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm]
      rfl
    · rw [hm'.regs .rdx _ hdx]
      show UnOp.apply .neg .W64 (BinOp.apply .shl .W64 (m.regs.get64 .rdx) (BitVec.ofNat 64 2)) = _
      simp only [UnOp.apply, BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 2) = 2 from rfl]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [show (m.regs.get64 .rdx).toNat = nOf m from rfl]
      simp only [Width.bits]
      omega
    · rw [hm'.regs .r8 _ h8]
      show E.load 0 8 8 = _
      rw [load_eq (r := 0) rfl hpre.sMap (by decide), Nat.mul_zero, Nat.sub_zero]
      exact (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm))
    · rw [hd, Nat.mul_zero, Nat.sub_zero]
      exact (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm))
  exact Sym.loop (Q := Q m) (fun n st => ∃ i, n = nOf m - i ∧ FHead k m i st)
    (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (turn hp hpre st hH) fun st' h =>
      h.elim .inl fun hH' => .inr ⟨nOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
    ⟨0, rfl, h0⟩

end

end

end X86.Pilot.ReaderFill
