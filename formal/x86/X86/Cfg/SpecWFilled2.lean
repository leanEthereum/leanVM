module

public import X86.Pilot.Filled16b
public import X86.Pilot.Filled32
public import X86.Cfg.SpecWKit

/-!
# `filled`'s pool tasks (`New_call_2`, `New_call_34`), every step's writes confined

The pilots' `turn` and `spec` over `wstep (Wt m)`, `Wt m` the range's slots: the entry writes nothing, each turn its
slot (`hcw`).
-/

namespace X86.Pilot.Filled16b

open X86.Sym X86.Code.F.New_call_bc1a32db

@[expose] public section

/-- What every step of the task may write: the range's slots. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := InRange (outOf m) (16 * (eOf m - sOf m))

section
variable [XHostV]

theorem turnW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : WHead k m i st) :
    Eventually (wstep (Wt m)) (fun st' => (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) ∨
      WHead k m (i + 1) st') st := by
  have hge := hH.ge
  have hlt := hH.lt
  have o0 := hpre.oNw
  have k0 := hpre.kNw
  have v0 := hpre.vNw
  have aK := hpre.oK
  have av := hpre.ov
  have avk := hpre.vK
  unfold NoWrap at o0 k0 v0
  unfold Apart at aK av avk
  have hl : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hpos : ∀ t, sOf m ≤ t → ∀ o, baseOf m + BitVec.ofNat 64 (16 * t + o) =
      outOf m + BitVec.ofNat 64 (16 * (t - sOf m) + o) := fun t ht o => by
    unfold outOf
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * sOf m + (16 * (t - sOf m) + o) = 16 * t + o by omega]
  have hslot : baseOf m + BitVec.ofNat 64 (16 * i) = outOf m + BitVec.ofNat 64 (16 * (i - sOf m)) := by
    simpa using hpos i hge 0
  have hmapW : Mapped st.data.dmem (baseOf m + BitVec.ofNat 64 (16 * i)) 16 :=
    hslot ▸ (hpre.oMap.shift (by omega)).of_kept hH.kept
  have hnwW : NoWrap (baseOf m + BitVec.ofNat 64 (16 * i)) 16 := hslot ▸ hpre.oNw.shift (by omega) (by omega)
  have hap1 : Apart (baseOf m + BitVec.ofNat 64 (16 * i)) 16 (cellOf m) 16 := by rw [hslot]; range_omega
  have hap2 : Apart (baseOf m + BitVec.ofNat 64 (16 * i)) 16 (rspOf m) 8 := by rw [hslot]; range_omega
  have hmapV : Mapped st.data.dmem (cellOf m) 16 := hpre.vMap.of_kept hH.kept
  have hmapK : Mapped st.data.dmem (rspOf m) 8 := hpre.kMap.of_kept hH.kept
  let E := Env.ofMachine st.data [(baseOf m + BitVec.ofNat 64 (16 * i), 16), (cellOf m, 16), (rspOf m,
    8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmapW, hnwW⟩, ⟨hmapV, hpre.vNw⟩, ⟨hmapK, hpre.kNw⟩, trivial⟩
    (by simp [E, hap1, hap2, hpre.vK])
  have hm : Match E WL st.data := by
    have h0 : Match E (init [16, 16, 8] [(.rsp, .ptr 2 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show st.data.regs.get64 .rcx = E.base 0 + BitVec.ofInt 64 8
      rw [Env.base_eq (b := baseOf m + BitVec.ofNat 64 (16 * i)) (n := 16) rfl, hH.rcx, BitVec.add_assoc,
        show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    · show st.data.regs.get64 .rax = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := cellOf m) (n := 16) rfl, hH.rax]
      exact (BitVec.add_zero _).symm
  have hok := wL_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hcx0⟩, hdx0⟩, hcs0⟩, hw00⟩, hw08⟩, hww0⟩, hr0⟩, ⟨⟨⟨⟨⟨⟨⟨hax1, hcx1⟩, hdx1⟩, hcs1⟩, hw10⟩,
    hw18⟩, hww1⟩, hr1⟩⟩, hsp0⟩, hsp1⟩ := hok
  have hcellW : ∀ o, o + 8 ≤ 16 → E.load 1 o 8 = word m.dmem (cellOf m + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq (r := 1) rfl hmapV ho]
    exact hH.frame.word fun j hj => by range_omega
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rdx) (.lit 1)) (.lit 0))).eval E = b →
      (b = true ↔ i + 1 < eOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [← hb, show E.regs .rdx = _ from hH.rdx]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h
      rcases Nat.lt_or_ge (i + 1) (eOf m) with h' | h'
      · exact h'
      · exact absurd (BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            BitVec.toNat_ofNat]; simp only [Width.bits]; omega)) h
    · intro h h'
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      simp only [Width.bits] at this
      omega
  have after : ∀ (S : SState) (st' : MachineState), Match E S st'.data → loadSym S.mem 0 0 8 = .load 1 0 8 →
      loadSym S.mem 0 8 8 = .load 1 8 8 → writesWithin S [(0, 0, 16)] = true → S.regions = [16, 16, 8] →
      (∀ t, sOf m ≤ t → t < i + 1 → word st'.data.dmem (baseOf m + BitVec.ofNat 64 (16 * t)) = word m.dmem (cellOf m) ∧
        word st'.data.dmem (baseOf m + BitVec.ofNat 64 (16 * t + 8)) = word m.dmem (cellOf m + BitVec.ofNat 64 8)) ∧
      SameOutside m.dmem st'.data.dmem (InRange (outOf m) (16 * (i + 1 - sOf m))) ∧ Kept m.dmem st'.data.dmem := by
    intro S st' hm' hw0 hw8 hww hr
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (baseOf m + BitVec.ofNat 64 (16 * i)) 16) := by
      have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 16) (lo := 0) (hi := 16) rfl hnwW (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hnw' : NoWrap (outOf m) (16 * (i + 1 - sOf m)) := by
      have := hpre.oNw
      unfold NoWrap at this ⊢
      omega
    refine ⟨fun t h1 h2 => ?_, (hH.frame.trans hf).mono fun q h => ?_, hH.kept.trans (hm'.kept hwf)⟩
    · rcases Nat.lt_or_ge t i with h | h
      · have e0 := hpos t h1 0
        have e8 := hpos t h1 8
        simp only [Nat.add_zero] at e0
        obtain ⟨d0, d8⟩ := hH.done t h1 h
        refine ⟨?_, ?_⟩
        · rw [e0, hf.word fun j hj => by rw [hslot]; range_omega, ← e0]
          exact d0
        · rw [e8, hf.word fun j hj => by rw [hslot]; range_omega, ← e8]
          exact d8
      · obtain rfl : t = i := by omega
        refine ⟨?_, ?_⟩
        · rw [show baseOf m + BitVec.ofNat 64 (16 * t) = baseOf m + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 0 by
            rw [BitVec.add_zero], hm'.word hwf (r := 0) (sz := 16) (by rw [hr]; rfl) rfl (by decide), hw0]
          show E.load 1 0 8 = _
          rw [hcellW 0 (by decide), BitVec.add_zero]
        · rw [show baseOf m + BitVec.ofNat 64 (16 * t + 8) = baseOf m + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 8 by
            rw [BitVec.add_assoc,
              ← BitVec.ofNat_add], hm'.word hwf (r := 0) (sz := 16) (by rw [hr]; rfl) rfl (by decide),
            hw8]
          exact hcellW 8 (by decide)
    · rcases h with h | h
      · exact h.mono (by omega)
      · rw [hslot] at h
        exact h.widen (by omega) hnw' (by decide)
  have hcw : ∀ a : BitVec 64, (baseOf m + BitVec.ofNat 64 (16 * i)).toNat + 0 ≤ a.toNat →
      a.toNat < (baseOf m + BitVec.ofNat 64 (16 * i)).toNat + 16 → Wt m a := by
    intro a h1 h2
    have := hH.ge
    have := hH.lt
    have o1 := hpre.oNw
    unfold NoWrap at o1
    rw [hslot, toNat_add_ofNat _ _ (by omega)] at h1 h2
    exact inRange_of_nat (by omega) (by omega) (by omega)
  refine walk_thenW hp wL hwf (by walk_ret)
      ⟨written_box (r := 0) hww0 rfl (by decide) hcw, written_box (r := 0) hww1 rfl (by decide) hcw, trivial⟩
      hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hn := (hcond _ hc.1).mp rfl
    obtain ⟨hdone, hframe, hkept⟩ := after _ st' hm' hw00 hw08 hww0 hr0
    refine ⟨hpc', by omega, hn, (hm'.regs .rax _ hax0).trans hH.rax, ?_, ?_,
      (hm'.regs .rsp _ hsp0).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      fun r hr => (hm'.calleeSaved hcs0 r hr).trans (hH.cs r hr), hm'.df.trans hH.df, hdone, hframe, hkept⟩
    · rw [hm'.regs .rcx _ hcx0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rcx) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rcx, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    · rw [hm'.regs .rdx _ hdx0]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rdx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
      omega
  · have hn : ¬i + 1 < eOf m := fun h => absurd ((hcond _ hc.1).mpr h) (by decide)
    obtain ⟨hdone, hframe, hkept⟩ := after _ st' hm' hw10 hw18 hww1 hr1
    have hret : word st.data.dmem (rspOf m) = word m.dmem (rspOf m) := hH.frame.word fun j hj => by range_omega
    obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 2) (sz := 8) rfl hmapK (by decide) hret hsp1 hpc'
    exact ⟨hpcR, hspR, fun t h1 h2 => hdone t h1 (by omega), by rw [show eOf m = i + 1 by omega]; exact hframe,
      fun r hr => (hm'.calleeSaved hcs1 r hr).trans (hH.cs r hr), hkept, hm'.df.trans hH.df⟩

/-- **The contract**: placed anywhere, `filled::<F128>`'s task writes the value into each slot of its range. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  let E := Env.ofMachine m [(m.regs.get64 .rdi, 16), (rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.cMap, hpre.cNw⟩, ⟨hpre.kMap, hpre.kNw⟩, trivial⟩ (by simp [E, hpre.cK])
  have hm : Match E W0 m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hm0⟩, hax⟩, hcx⟩, hdx⟩, hsp1⟩, hcs1⟩, hm1⟩ := hok
  have hl : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hcond : ∀ b : Bool, ((SBool.cmp .ult .W64 (.reg .rdx) (.reg .rsi)).or
      (SBool.cmp .eq .W64 (.reg .rdx) (.reg .rsi))).eval E = b → (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rdx).eval E = m.regs.get64 .rdx from rfl,
      show (Sym.reg .rsi).eval E = m.regs.get64 .rsi from rfl]
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    unfold eOf sOf
    constructor
    · rintro (h | h)
      · exact Nat.le_of_lt h
      · rw [h]
        exact Nat.le_refl _
    · intro h
      rcases Nat.lt_or_ge (m.regs.get64 .rdx).toNat (m.regs.get64 .rsi).toNat with h' | h'
      · exact .inl h'
      · exact .inr (BitVec.eq_of_toNat_eq (by omega))
  refine walk_thenW hp wA hwf (by walk_ret)
      ⟨written_none hm0, written_none hm1, trivial⟩ rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · have hes := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hm0
    obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 1) (sz := 8) rfl hpre.kMap (by decide) rfl hsp0 hpc'
    exact ⟨hpcR, hspR, fun t h1 h2 => absurd h2 (by omega), fun q _ => by rw [hd], hm'.calleeSaved hcs0,
      hd ▸ Kept.refl _, hm'.df⟩
  · have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hm1
    have h0 : WHead k m (sOf m) st' := by
      refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rax _ hax).trans ((load_eq (r := 0) rfl hpre.cMap (by decide)).trans
          (by rw [BitVec.add_zero]; rfl)), ?_, ?_,
        (hm'.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), hm'.calleeSaved hcs1, hm'.df,
        fun t h1 h2 => absurd h2 (by omega), fun q _ => by rw [hd], hd ▸ Kept.refl _⟩
      · rw [hm'.regs .rcx _ hcx]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (m.regs.get64 .rsi)
          (BitVec.ofNat 64 4)) (E.load 0 8 8)) = _
        rw [load_eq (r := 0) rfl hpre.cMap (by decide)]
        simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits, baseOf,
          sOf]
        omega
      · rw [hm'.regs .rdx _ hdx]
        show BinOp.apply .sub .W64 (m.regs.get64 .rdx) (m.regs.get64 .rsi) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
        unfold eOf sOf at *
        omega
    exact Sym.loop (tr := wstep (Wt m)) (Q := fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m
      st.data)
      (fun n st => ∃ i, n = eOf m - i ∧ WHead k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.monoW (turnW hp hpre st hH) fun st' h =>
        h.elim .inl fun hH' => .inr ⟨eOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
      ⟨sOf m, rfl, h0⟩

end

end

end X86.Pilot.Filled16b

namespace X86.Pilot.Filled32

open X86.Sym X86.Code.F.New_call_2d27f094

@[expose] public section

/-- What every step of the task may write: the range's slots. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := InRange (outOf m) (32 * (eOf m - sOf m))

section
variable [XHostV]

theorem turnW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : WHead k m i st) :
    Eventually (wstep (Wt m)) (fun st' => (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) ∨
      WHead k m (i + 1) st') st := by
  have hge := hH.ge
  have hlt := hH.lt
  have o0 := hpre.oNw
  have k0 := hpre.kNw
  have v0 := hpre.vNw
  have aK := hpre.oK
  have av := hpre.ov
  have avk := hpre.vK
  unfold NoWrap at o0 k0 v0
  unfold Apart at aK av avk
  have hl : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hpos : ∀ t, sOf m ≤ t → ∀ o, baseOf m + BitVec.ofNat 64 (32 * t + o) =
      outOf m + BitVec.ofNat 64 (32 * (t - sOf m) + o) := fun t ht o => by
    unfold outOf
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * sOf m + (32 * (t - sOf m) + o) = 32 * t + o by omega]
  have hslot : baseOf m + BitVec.ofNat 64 (32 * i) = outOf m + BitVec.ofNat 64 (32 * (i - sOf m)) := by
    simpa using hpos i hge 0
  have hmapW : Mapped st.data.dmem (baseOf m + BitVec.ofNat 64 (32 * i)) 32 :=
    hslot ▸ (hpre.oMap.shift (by omega)).of_kept hH.kept
  have hnwW : NoWrap (baseOf m + BitVec.ofNat 64 (32 * i)) 32 := hslot ▸ hpre.oNw.shift (by omega) (by omega)
  have hap1 : Apart (baseOf m + BitVec.ofNat 64 (32 * i)) 32 (cellOf m) 32 := by rw [hslot]; range_omega
  have hap2 : Apart (baseOf m + BitVec.ofNat 64 (32 * i)) 32 (rspOf m) 8 := by rw [hslot]; range_omega
  have hmapV : Mapped st.data.dmem (cellOf m) 32 := hpre.vMap.of_kept hH.kept
  have hmapK : Mapped st.data.dmem (rspOf m) 8 := hpre.kMap.of_kept hH.kept
  let E := Env.ofMachine st.data [(baseOf m + BitVec.ofNat 64 (32 * i), 32), (cellOf m, 32), (rspOf m,
    8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmapW, hnwW⟩, ⟨hmapV, hpre.vNw⟩, ⟨hmapK, hpre.kNw⟩, trivial⟩
    (by simp [E, hap1, hap2, hpre.vK])
  have hm : Match E WL st.data := by
    have h0 : Match E (init [32, 32, 8] [(.rsp, .ptr 2 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show st.data.regs.get64 .rsi = E.base 0 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := baseOf m + BitVec.ofNat 64 (32 * i)) (n := 32) rfl, hH.rsi]
      exact (BitVec.add_zero _).symm
    · show st.data.regs.get64 .rax = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := cellOf m) (n := 32) rfl, hH.rax]
      exact (BitVec.add_zero _).symm
  have hok := wL_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true,
    List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hsi0⟩, hdx0⟩, hcs0⟩, hw0⟩, hww0⟩, hr0⟩, ⟨⟨⟨⟨⟨⟨hax1, hsi1⟩, hdx1⟩, hcs1⟩, hw1⟩, hww1⟩, hr1⟩⟩,
    hsp0⟩, hsp1⟩ := hok
  have hcellW : ∀ j < 4, E.load 1 (8 * j) 8 = word m.dmem (cellOf m + BitVec.ofNat 64 (8 * j)) := fun j hj => by
    rw [load_eq (r := 1) rfl hmapV (by omega)]
    exact hH.frame.word fun q hq => by range_omega
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rdx) (.lit 1)) (.lit 0))).eval E = b →
      (b = true ↔ i + 1 < eOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [← hb, show E.regs .rdx = _ from hH.rdx]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h
      rcases Nat.lt_or_ge (i + 1) (eOf m) with h' | h'
      · exact h'
      · exact absurd (BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            BitVec.toNat_ofNat]; simp only [Width.bits]; omega)) h
    · intro h h'
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      simp only [Width.bits] at this
      omega
  have after : ∀ (S : SState) (st' : MachineState), Match E S st'.data →
      (∀ j, j < 4 → loadSym S.mem 0 (8 * j) 8 = .load 1 (8 * j) 8) → writesWithin S [(0, 0, 32)] = true →
      S.regions = [32, 32, 8] →
      (∀ t, sOf m ≤ t → t < i + 1 → ∀ j < 4, word st'.data.dmem (baseOf m + BitVec.ofNat 64 (32 * t + 8 * j)) =
        word m.dmem (cellOf m + BitVec.ofNat 64 (8 * j))) ∧
      SameOutside m.dmem st'.data.dmem (InRange (outOf m) (32 * (i + 1 - sOf m))) ∧ Kept m.dmem st'.data.dmem := by
    intro S st' hm' hw hww hr
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (baseOf m + BitVec.ofNat 64 (32 * i)) 32) := by
      have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 32) (lo := 0) (hi := 32) rfl hnwW (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hnw' : NoWrap (outOf m) (32 * (i + 1 - sOf m)) := by
      have := hpre.oNw
      unfold NoWrap at this ⊢
      omega
    refine ⟨fun t h1 h2 j hj => ?_, (hH.frame.trans hf).mono fun q h => ?_, hH.kept.trans (hm'.kept hwf)⟩
    · rcases Nat.lt_or_ge t i with h | h
      · have e := hpos t h1 (8 * j)
        rw [e, hf.word fun q hq => by rw [hslot]; range_omega, ← e]
        exact hH.done t h1 h j hj
      · obtain rfl : t = i := by omega
        rw [show baseOf m + BitVec.ofNat 64 (32 * t + 8 * j) = baseOf m + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64
          (8 * j)
          by rw [BitVec.add_assoc,
            ← BitVec.ofNat_add], hm'.word hwf (r := 0) (sz := 32) (by rw [hr]; rfl) rfl (by omega),
          hw j hj]
        exact hcellW j hj
    · rcases h with h | h
      · exact h.mono (by omega)
      · rw [hslot] at h
        exact h.widen (by omega) hnw' (by decide)
  have hcw : ∀ a : BitVec 64, (baseOf m + BitVec.ofNat 64 (32 * i)).toNat + 0 ≤ a.toNat →
      a.toNat < (baseOf m + BitVec.ofNat 64 (32 * i)).toNat + 32 → Wt m a := by
    intro a h1 h2
    have := hH.ge
    have := hH.lt
    have o1 := hpre.oNw
    unfold NoWrap at o1
    rw [hslot, toNat_add_ofNat _ _ (by omega)] at h1 h2
    exact inRange_of_nat (by omega) (by omega) (by omega)
  refine walk_thenW hp wL hwf (by walk_ret)
      ⟨written_box (r := 0) hww0 rfl (by decide) hcw, written_box (r := 0) hww1 rfl (by decide) hcw, trivial⟩
      hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hn := (hcond _ hc.1).mp rfl
    obtain ⟨hdone, hframe, hkept⟩ := after _ st' hm' hw0 hww0 hr0
    refine ⟨hpc', by omega, hn, (hm'.regs .rax _ hax0).trans hH.rax, ?_, ?_,
      (hm'.regs .rsp _ hsp0).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      fun r hr => (hm'.calleeSaved hcs0 r hr).trans (hH.cs r hr), hm'.df.trans hH.df, hdone, hframe, hkept⟩
    · rw [hm'.regs .rsi _ hsi0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (st.data.regs.get64 .rsi) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rsi, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * i + 32 = 32 * (i + 1) by omega]
    · rw [hm'.regs .rdx _ hdx0]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rdx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
      omega
  · have hn : ¬i + 1 < eOf m := fun h => absurd ((hcond _ hc.1).mpr h) (by decide)
    obtain ⟨hdone, hframe, hkept⟩ := after _ st' hm' hw1 hww1 hr1
    have hret : word st.data.dmem (rspOf m) = word m.dmem (rspOf m) := hH.frame.word fun j hj => by range_omega
    obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 2) (sz := 8) rfl hmapK (by decide) hret hsp1 hpc'
    exact ⟨hpcR, hspR, fun t h1 h2 => hdone t h1 (by omega), by rw [show eOf m = i + 1 by omega]; exact hframe,
      fun r hr => (hm'.calleeSaved hcs1 r hr).trans (hH.cs r hr), hkept, hm'.df.trans hH.df⟩

/-- **The contract**: placed anywhere, `filled::<[u8; 32]>`'s task writes the value into each slot of its range. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  let E := Env.ofMachine m [(m.regs.get64 .rdi, 16), (rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.cMap, hpre.cNw⟩, ⟨hpre.kMap, hpre.kNw⟩, trivial⟩ (by simp [E, hpre.cK])
  have hm : Match E W0 m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hm0⟩, hax⟩, hsi⟩, hdx⟩, hsp1⟩, hcs1⟩, hm1⟩ := hok
  have hl : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hcond : ∀ b : Bool, ((SBool.cmp .ult .W64 (.reg .rdx) (.reg .rsi)).or
      (SBool.cmp .eq .W64 (.reg .rdx) (.reg .rsi))).eval E = b → (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rdx).eval E = m.regs.get64 .rdx from rfl,
      show (Sym.reg .rsi).eval E = m.regs.get64 .rsi from rfl]
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    unfold eOf sOf
    constructor
    · rintro (h | h)
      · exact Nat.le_of_lt h
      · rw [h]
        exact Nat.le_refl _
    · intro h
      rcases Nat.lt_or_ge (m.regs.get64 .rdx).toNat (m.regs.get64 .rsi).toNat with h' | h'
      · exact .inl h'
      · exact .inr (BitVec.eq_of_toNat_eq (by omega))
  refine walk_thenW hp wA hwf (by walk_ret)
      ⟨written_none hm0, written_none hm1, trivial⟩ rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · have hes := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hm0
    obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 1) (sz := 8) rfl hpre.kMap (by decide) rfl hsp0 hpc'
    exact ⟨hpcR, hspR, fun t h1 h2 => absurd h2 (by omega), fun q _ => by rw [hd], hm'.calleeSaved hcs0,
      hd ▸ Kept.refl _, hm'.df⟩
  · have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hm1
    have h0 : WHead k m (sOf m) st' := by
      refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rax _ hax).trans ((load_eq (r := 0) rfl hpre.cMap (by decide)).trans
          (by rw [BitVec.add_zero]; rfl)), ?_, ?_,
        (hm'.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), hm'.calleeSaved hcs1, hm'.df,
        fun t h1 h2 => absurd h2 (by omega), fun q _ => by rw [hd], hd ▸ Kept.refl _⟩
      · rw [hm'.regs .rsi _ hsi]
        show BinOp.apply .add .W64 (E.load 0 8 8) (BinOp.apply .shl .W64 (m.regs.get64 .rsi) (BitVec.ofNat 64 5)) = _
        rw [load_eq (r := 0) rfl hpre.cMap (by decide)]
        simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits, baseOf,
          sOf]
        omega
      · rw [hm'.regs .rdx _ hdx]
        show BinOp.apply .sub .W64 (m.regs.get64 .rdx) (m.regs.get64 .rsi) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
        unfold eOf sOf at *
        omega
    exact Sym.loop (tr := wstep (Wt m)) (Q := fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m
      st.data)
      (fun n st => ∃ i, n = eOf m - i ∧ WHead k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.monoW (turnW hp hpre st hH) fun st' h =>
        h.elim .inl fun hH' => .inr ⟨eOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
      ⟨sOf m, rfl, h0⟩

end

end

end X86.Pilot.Filled32
