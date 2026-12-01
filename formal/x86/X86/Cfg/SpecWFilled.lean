module

public import X86.Pilot.Filled
public import X86.Pilot.Filled16
public import X86.Cfg.SpecWKit

/-!
# `filled`'s pool tasks (`New_call_21`, `New_call_22`), every step's writes confined

The pilots' `turn` and `spec` over `wstep (Wt m)`, `Wt m` the range's slots: the entry writes nothing, each turn its
slot (`hcw`).
-/

namespace X86.Pilot.Filled

open X86.Sym X86.Code.F.New_call_02b4ebba

@[expose] public section

/-- What every step of the task may write: the range's slots. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := InRange (outOf m) (8 * (eOf m - sOf m))

section
variable [XHostV]

/-- **A slot**: the value into slot `i`; the head with `i + 1`, or the return. -/
theorem turnW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : FHead k m i st) :
    Eventually (wstep (Wt m)) (fun st' => (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) ∨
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
      rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have h3 := hH.lt; unfold eOf at hl h3; simp only [Width.bits]; omega)] at this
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
  have hcw : ∀ a : BitVec 64, (baseOf m + BitVec.ofNat 64 (8 * i)).toNat + 0 ≤ a.toNat →
      a.toNat < (baseOf m + BitVec.ofNat 64 (8 * i)).toNat + 8 → Wt m a := by
    intro a h1 h2
    have := hH.ge
    have := hH.lt
    have o1 := hpre.oNw
    unfold NoWrap at o1
    rw [hslot, toNat_add_ofNat _ _ (by omega)] at h1 h2
    exact inRange_of_nat (by omega) (by omega) (by omega)
  refine walk_thenW hp fL hwf (by walk_ret)
      ⟨written_box (r := 0) hww0 rfl (by decide) hcw, written_box (r := 0) hww1 rfl (by decide) hcw, trivial⟩
      hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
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
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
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
  refine walk_thenW hp fA hwf (by walk_ret)
      ⟨written_none hm0, written_none hm1, trivial⟩ rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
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
    exact Sym.loop (tr := wstep (Wt m)) (Q := fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m
      st.data)
      (fun n st => ∃ i, n = eOf m - i ∧ FHead k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.monoW (turnW hp hpre st hH) fun st' h =>
        h.elim .inl fun hH' => .inr ⟨eOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
      ⟨sOf m, rfl, h0⟩

end

end

end X86.Pilot.Filled

namespace X86.Pilot.Filled16

open X86.Sym

@[expose] public section

/-- What every step of the task may write: the range's slots. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := InRange (outOf m) (16 * (eOf m - sOf m))

section
variable [XHostV]

end

end

end X86.Pilot.Filled16
