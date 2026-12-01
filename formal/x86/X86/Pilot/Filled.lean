module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.New_call_02b4ebba
public meta import X86.Code.F.New_call_02b4ebba
public meta import X86.Sym

/-!
# Pilot: `stable_parallel::filled::<F64>`'s pool task

The task of `filled(n, value)` (`map_collect(n, |_| value)`, `crates/stable_prover/parallel/src/lib.rs`) over its
range `s..e`: `value` into each slot. The entry walk reads the closure and the value; one walk per slot, the slot a
region of its own reached by an alias of its address.
-/

namespace X86.Pilot.Filled

open X86.Sym X86.Code.F.New_call_02b4ebba

@[expose] public section

/-- At the entry: the closure (region 0), the value (region 1, at the closure's first word), the return address
(region 2). -/
def F0 : SState := (init [16, 8, 8] [(.rdi, .ptr 0 0), (.rsp, .ptr 2 0)]).withAlias (.load 0 0 8) 1 0

/-- The slot's address, `RAX + 8 RSI`. -/
def slotS : Sym := .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rsi) (.lit 8))

/-- At the loop's head: the slot (region 0), the return address (region 1). -/
def FL : SState := (init [8, 8] [(.rsp, .ptr 1 0)]).withAlias slotS 0 0

sym_walk fA := run code jumps [6] 0 F0
sym_walk fL := run code jumps [6] 6 FL

theorem fA_ok : (fA.S0.reg .rsp == some (.ptr 2 8) && csOk fA.S0 && fA.S0.mem == [] &&
    fA.S1.reg .rax == some (.load 0 8 8) && fA.S1.reg .rcx == some (.load 1 0 8) && fA.S1.reg .rdx == some (.reg .rdx) &&
    fA.S1.reg .rsi == some (.reg .rsi) && fA.S1.reg .rsp == some (.ptr 2 0) && csOk fA.S1 && fA.S1.mem == []) = true := by
  decide +kernel

theorem fL_ok : (fL.S0.reg .rax == some (.reg .rax) && fL.S0.reg .rcx == some (.reg .rcx) &&
    fL.S0.reg .rdx == some (.reg .rdx) && fL.S0.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) &&
    fL.S0.reg .rsp == some (.ptr 1 0) && csOk fL.S0 && loadSym fL.S0.mem 0 0 8 == .reg .rcx &&
    writesWithin fL.S0 [(0, 0, 8)] && fL.S0.regions == [8, 8] &&
    fL.S1.reg .rsp == some (.ptr 1 8) && csOk fL.S1 && loadSym fL.S1.mem 0 0 8 == .reg .rcx &&
    writesWithin fL.S1 [(0, 0, 8)] && fL.S1.regions == [8, 8]) = true := by decide +kernel

/-- The task's range, the value, the output. -/
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def cellOf (m : MachineData) : BitVec 64 := word m.dmem (m.regs.get64 .rdi)
def valOf (m : MachineData) : BitVec 64 := word m.dmem (cellOf m)
def baseOf (m : MachineData) : BitVec 64 := word m.dmem (m.regs.get64 .rdi + BitVec.ofNat 64 8)
/-- The slots of the range. -/
def outOf (m : MachineData) : BitVec 64 := baseOf m + BitVec.ofNat 64 (8 * sOf m)

/-- The precondition: the closure, the value and the return address data memory, apart; the range's slots data
memory, apart from the return address. -/
structure Pre (m : MachineData) : Prop where
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  cMap : Mapped m.dmem (m.regs.get64 .rdi) 16
  cNw : NoWrap (m.regs.get64 .rdi) 16
  vMap : Mapped m.dmem (cellOf m) 8
  vNw : NoWrap (cellOf m) 8
  cK : Apart (m.regs.get64 .rdi) 16 (rspOf m) 8
  vK : Apart (cellOf m) 8 (rspOf m) 8
  cv : Apart (m.regs.get64 .rdi) 16 (cellOf m) 8
  oMap : Mapped m.dmem (outOf m) (8 * (eOf m - sOf m))
  oNw : NoWrap (outOf m) (8 * (eOf m - sOf m))
  oK : Apart (outOf m) (8 * (eOf m - sOf m)) (rspOf m) 8

/-- The postcondition: each slot of the range holds the value; every other byte as it was; the callee-saved
registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ t, sOf m ≤ t → t < eOf m → word m'.dmem (baseOf m + BitVec.ofNat 64 (8 * t)) = valOf m) ∧
    SameOutside m.dmem m'.dmem (InRange (outOf m) (8 * (eOf m - sOf m))) ∧ Saved m m'

section
variable [XHostV]

/-- At the loop's head, slots `s..i` filled. -/
structure FHead (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 6)
  ge : sOf m ≤ i
  lt : i < eOf m
  rax : st.data.regs.get64 .rax = baseOf m
  rcx : st.data.regs.get64 .rcx = valOf m
  rdx : st.data.regs.get64 .rdx = m.regs.get64 .rdx
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 i
  rsp : rspOf st.data = rspOf m
  cs : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = m.df
  done : ∀ t, sOf m ≤ t → t < i → word st.data.dmem (baseOf m + BitVec.ofNat 64 (8 * t)) = valOf m
  frame : SameOutside m.dmem st.data.dmem (InRange (outOf m) (8 * (i - sOf m)))
  kept : Kept m.dmem st.data.dmem

/-- **A slot**: the value into slot `i`; the head with `i + 1`, or the return. -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : FHead k m i st) :
    Eventually (stepX) (fun st' => (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) ∨
      FHead k m (i + 1) st') st := by
  have hge := hH.ge
  have hlt := hH.lt
  have o0 := hpre.oNw
  have k0 := hpre.kNw
  have aK := hpre.oK
  unfold NoWrap at o0 k0
  unfold Apart at aK
  have hl : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hslot : baseOf m + BitVec.ofNat 64 (8 * i) = outOf m + BitVec.ofNat 64 (8 * (i - sOf m)) := by
    unfold outOf
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * sOf m + 8 * (i - sOf m) = 8 * i by omega]
  have hmapW : Mapped st.data.dmem (baseOf m + BitVec.ofNat 64 (8 * i)) 8 :=
    hslot ▸ (hpre.oMap.shift (by omega)).of_kept hH.kept
  have hnwW : NoWrap (baseOf m + BitVec.ofNat 64 (8 * i)) 8 := hslot ▸ hpre.oNw.shift (by omega) (by omega)
  have hap : Apart (baseOf m + BitVec.ofNat 64 (8 * i)) 8 (rspOf m) 8 := by rw [hslot]; range_omega
  have hmapK : Mapped st.data.dmem (rspOf m) 8 := hpre.kMap.of_kept hH.kept
  let E := Env.ofMachine st.data [(baseOf m + BitVec.ofNat 64 (8 * i), 8), (rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmapW, hnwW⟩, ⟨hmapK, hpre.kNw⟩, trivial⟩ (by simp [E, hap])
  have hm : Match E FL st.data := by
    have h0 : Match E (init [8, 8] [(.rsp, .ptr 1 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
        trivial trivial trivial
    refine h0.withAlias ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BinOp.apply .mul .W64 (st.data.regs.get64 .rsi)
      (BitVec.ofNat 64 8)) = E.base 0 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := baseOf m + BitVec.ofNat 64 (8 * i)) (n := 8) rfl, hH.rax, hH.rsi]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
    omega
  have hok := fL_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax, hcx⟩, hdx⟩, hsi⟩, hsp0⟩, hcs0⟩, hw0⟩, hww0⟩, hr0⟩, hsp1⟩, hcs1⟩, hw1⟩, hww1⟩, hr1⟩ := hok
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .rdx) (.bin .add .W64 (.reg .rsi) (.lit 1)))).eval E =
      b → (b = true ↔ i + 1 ≠ eOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [← hb, show E.regs .rdx = _ from hH.rdx, show E.regs .rsi = _ from hH.rsi, ← BitVec.ofNat_add]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    unfold eOf
    constructor
    · intro h h'
      exact h (BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Width.bits]; omega)]; exact h'.symm))
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have h3 := hH.lt; unfold eOf at hl h3; simp only [Width.bits]; omega)] at this
      exact this.symm
  -- What the slot's write leaves.
  have after : ∀ (S : SState) (st' : MachineState), Match E S st'.data → loadSym S.mem 0 0 8 = .reg .rcx →
      writesWithin S [(0, 0, 8)] = true → S.regions = [8, 8] →
      (∀ t, sOf m ≤ t → t < i + 1 → word st'.data.dmem (baseOf m + BitVec.ofNat 64 (8 * t)) = valOf m) ∧
      SameOutside m.dmem st'.data.dmem (InRange (outOf m) (8 * (i + 1 - sOf m))) ∧ Kept m.dmem st'.data.dmem := by
    intro S st' hm' hw hww hr
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (baseOf m + BitVec.ofNat 64 (8 * i)) 8) := by
      have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 8) (lo := 0) (hi := 8) rfl hnwW (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hnw' : NoWrap (outOf m) (8 * (i + 1 - sOf m)) := by
      have := hpre.oNw
      unfold NoWrap at this ⊢
      omega
    refine ⟨fun t h1 h2 => ?_, (hH.frame.trans hf).mono fun q h => ?_, hH.kept.trans (hm'.kept hwf)⟩
    · rcases Nat.lt_or_ge t i with h | h
      · have e : baseOf m + BitVec.ofNat 64 (8 * t) = outOf m + BitVec.ofNat 64 (8 * (t - sOf m)) := by
          unfold outOf
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * sOf m + 8 * (t - sOf m) = 8 * t by omega]
        rw [e, hf.word fun j hj => by rw [hslot]; range_omega, ← e]
        exact hH.done t h1 h
      · obtain rfl : t = i := by omega
        rw [show baseOf m + BitVec.ofNat 64 (8 * t) = baseOf m + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 0 by
          rw [BitVec.add_zero], hm'.word hwf (r := 0) (sz := 8) (by rw [hr]; rfl) rfl (by decide), hw]
        exact hH.rcx
    · rcases h with h | h
      · exact h.mono (by omega)
      · rw [hslot] at h
        exact h.widen (by omega) hnw' (by decide)
  refine walk_then hp fL hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hn := (hcond _ hc.1).mp rfl
    obtain ⟨hdone, hframe, hkept⟩ := after _ st' hm' hw0 hww0 hr0
    refine ⟨hpc', by omega, by omega, (hm'.regs .rax _ hax).trans hH.rax, (hm'.regs .rcx _ hcx).trans hH.rcx,
      (hm'.regs .rdx _ hdx).trans hH.rdx, ?_, (hm'.regs .rsp _ hsp0).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      fun r hr => (hm'.calleeSaved hcs0 r hr).trans (hH.cs r hr), hm'.df.trans hH.df, hdone, hframe, hkept⟩
    rw [hm'.regs .rsi _ hsi]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hH.rsi, ← BitVec.ofNat_add]
  · have hn : i + 1 = eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hdone, hframe, hkept⟩ := after _ st' hm' hw1 hww1 hr1
    have hret : word st.data.dmem (rspOf m) = word m.dmem (rspOf m) :=
      hH.frame.word fun j hj => by range_omega
    obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 1) (sz := 8) rfl hmapK (by decide) hret hsp1 hpc'
    exact ⟨hpcR, hspR, fun t h1 h2 => hdone t h1 (by omega), by rw [← hn]; exact hframe,
      fun r hr => (hm'.calleeSaved hcs1 r hr).trans (hH.cs r hr), hkept, hm'.df.trans hH.df⟩

/-- **The contract**: placed anywhere, `filled`'s task writes the value into each slot of its range. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  let E := Env.ofMachine m [(m.regs.get64 .rdi, 16), (cellOf m, 8), (rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.cMap, hpre.cNw⟩, ⟨hpre.vMap, hpre.vNw⟩, ⟨hpre.kMap, hpre.kNw⟩, trivial⟩
    (by simp [E, hpre.cv, hpre.cK, hpre.vK])
  have hm : Match E F0 m := by
    have h0 : Match E (init [16, 8, 8] [(.rdi, .ptr 0 0), (.rsp, .ptr 2 0)]) m :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show E.load 0 0 8 = E.base 1 + BitVec.ofInt 64 0
    rw [load_eq (r := 0) rfl hpre.cMap (by decide), Env.base_eq (b := cellOf m) (n := 8) rfl, BitVec.add_zero]
    exact (BitVec.add_zero _).symm
  have hok := fA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hm0⟩, hax⟩, hcx⟩, hdx⟩, hsi⟩, hsp1⟩, hcs1⟩, hm1⟩ := hok
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_then hp fA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · -- An empty range.
    have hes := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hm0
    obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 2) (sz := 8) rfl hpre.kMap (by decide) rfl hsp0 hpc'
    exact ⟨hpcR, hspR, fun t h1 h2 => absurd h2 (by omega), fun q _ => by rw [hd], hm'.calleeSaved hcs0,
      hd ▸ Kept.refl _, hm'.df⟩
  · -- The slots.
    have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hm1
    have h0 : FHead k m (sOf m) st' :=
      ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rax _ hax).trans (load_eq (r := 0) rfl hpre.cMap (by decide)),
        (hm'.regs .rcx _ hcx).trans ((load_eq (r := 1) rfl hpre.vMap (by decide)).trans (by rw [BitVec.add_zero]; rfl)),
        hm'.regs .rdx _ hdx, (hm'.regs .rsi _ hsi).trans
          (BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)),
        (hm'.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), hm'.calleeSaved hcs1, hm'.df,
        fun t h1 h2 => absurd h2 (by omega), fun q _ => by rw [hd], hd ▸ Kept.refl _⟩
    exact Sym.loop (Q := fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data)
      (fun n st => ∃ i, n = eOf m - i ∧ FHead k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (turn hp hpre st hH) fun st' h =>
        h.elim .inl fun hH' => .inr ⟨eOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
      ⟨sOf m, rfl, h0⟩

end

end

end X86.Pilot.Filled
