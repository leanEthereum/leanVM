module

public import X86.Pilot.FillCounts
public import X86.Cfg.SpecWKit

/-!
# `fill_counts`' pool task (`New_call_11`), every step's writes confined

The pilot's `turn` and `spec` over `wstep (Wt m)`, `Wt m` the task's frame: the range's slots and the pushes. The
entry writes the pushes (`hk`), each turn its slot (`hcw`).
-/

namespace X86.Pilot.FillCounts

open X86.Sym X86.Code.F.New_call_10801be7

@[expose] public section

/-- Every leaf of a turn writes only its slot. -/
theorem fL_w : allWithin (run code jumps [19] 19 FL) [(5, 0, 8)] = true := by decide +kernel

section
variable [XHostV]

/-- What every step of the task may write: the range's slots and the pushes. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop :=
  fun p => InRange (outOf m) (8 * (eOf m - sOf m)) p ∨ InRange (Fk m) 16 p

/-- **A slot**: `gpow` at count `i` into slot `i`; the head with `i + 1`, or the return. -/
theorem turnW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : NHead k m i st) : Eventually (wstep (Wt m)) (fun st' => Ret m st' ∨ NHead k m (i + 1) st') st := by
  have hge := hH.ge
  have hlt := hH.lt
  have hc := hpre.idx i hge hlt
  have eB := hpre.eB; have eL := hpre.eL
  have o0 := hpre.oNw; have k0 := hpre.kNw; have ko := hpre.ko
  unfold NoWrap at o0 k0
  unfold Apart at ko
  have hk := fk_nat hpre
  have hl : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hR := rd_of hpre hge hlt hH.frame
  have hwf := wf_EL hpre hge hlt hH.kept
  have hm := match_EL hpre hH hR
  let E := EL m st.data i
  have hout : baseOf m + BitVec.ofNat 64 (8 * i) = outOf m + BitVec.ofNat 64 (8 * (i - sOf m)) := by
    unfold outOf
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * sOf m + 8 * (i - sOf m) = 8 * i by omega]
  have hnwW : NoWrap (baseOf m + BitVec.ofNat 64 (8 * i)) 8 := hout ▸ hpre.oNw.shift (by omega) (by omega)
  have hok := fL_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax3, hcx3⟩, hdx3⟩, hsi3⟩, hdi3⟩, h83⟩, h93⟩, h103⟩, h113⟩, hsp3⟩, hcs3⟩, hw3⟩,
    hww3⟩, hr3⟩, hsp4⟩, hbx4⟩, h144⟩, hcs4⟩, hw4⟩, hww4⟩, hr4⟩ := hok
  have hgl : (Sym.load 3 16 8).eval E = gpLenOf m :=
    (load_eq (r := 3) rfl (hpre.gMap.of_kept hH.kept) (by decide)).trans hR.gv16
  have hbc : (Sym.load 2 0 4).eval E = bcAt m i := by
    show E.load 2 0 4 = _
    have b0 := hpre.bNw
    unfold NoWrap at b0
    rw [load_eqN (r := 2) rfl ((hpre.bMap.shift (by omega)).of_kept hH.kept) (by decide), BitVec.add_zero, hR.bc]
  -- What the slot's write leaves.
  have after : ∀ (S : SState) (st' : MachineState), Match E S st'.data → loadSym S.mem 5 0 8 = .load 4 0 8 →
      writesWithin S [(5, 0, 8)] = true → S.regions = [24, 168, 4, 24, 8, 8] →
      (∀ t, sOf m ≤ t → t < i + 1 → word st'.data.dmem (baseOf m + BitVec.ofNat 64 (8 * t)) = valAt m t) ∧
      SameOutside m.dmem st'.data.dmem
        (fun p => InRange (outOf m) (8 * (i + 1 - sOf m)) p ∨ InRange (Fk m) 16 p) ∧
      SameOutside st.data.dmem st'.data.dmem (InRange (baseOf m + BitVec.ofNat 64 (8 * i)) 8) ∧
      Kept m.dmem st'.data.dmem := by
    intro S st' hm' hw hww hr
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (baseOf m + BitVec.ofNat 64 (8 * i)) 8) := by
      have h := hm'.sameOutside_range hwf hww (r := 5) (sz := 8) (lo := 0) (hi := 8) rfl hnwW (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hnw' : NoWrap (outOf m) (8 * (i + 1 - sOf m)) := by
      unfold NoWrap
      omega
    refine ⟨fun t h1 h2 => ?_, (hH.frame.trans hf).mono fun q h => ?_, hf, hH.kept.trans (hm'.kept hwf)⟩
    · rcases Nat.lt_or_ge t i with h | h
      · have e : baseOf m + BitVec.ofNat 64 (8 * t) = outOf m + BitVec.ofNat 64 (8 * (t - sOf m)) := by
          unfold outOf
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * sOf m + 8 * (t - sOf m) = 8 * t by omega]
        rw [e, hf.word fun j hj => by rw [hout]; range_omega, ← e]
        exact hH.done t h1 h
      · obtain rfl : t = i := by omega
        rw [show baseOf m + BitVec.ofNat 64 (8 * t) = baseOf m + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 0 by
          rw [BitVec.add_zero], hm'.word hwf (r := 5) (sz := 8) (by rw [hr]; rfl) rfl (by decide), hw]
        show E.load 4 0 8 = _
        have q0 := hpre.qNw
        unfold NoWrap at q0
        rw [load_eq (r := 4) rfl ((hpre.qMap.shift (by omega)).of_kept hH.kept) (by decide), BitVec.add_zero, hR.gp]
    · rcases h with (h | h) | h
      · exact .inl (h.mono (by omega))
      · exact .inr h
      · rw [hout] at h
        exact .inl (h.widen (by omega) hnw' (by decide))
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
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold eOf at hl hlt; simp only [Width.bits]; omega)] at this
      exact this.symm
  have hcs : ∀ (S : SState) (st' : MachineState), Match E S st'.data → kept4.all (fun q => S.reg q == some (.reg q)) →
      ∀ r ∈ kept4, st'.data.regs.get64 r = m.regs.get64 r := fun S st' hm' hk4 r hr =>
    (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk4 r hr))).trans (hH.cs r hr)
  have hcw : ∀ a : BitVec 64, (baseOf m + BitVec.ofNat 64 (8 * i)).toNat + 0 ≤ a.toNat →
      a.toNat < (baseOf m + BitVec.ofNat 64 (8 * i)).toNat + 8 → Wt m a := by
    intro a h1 h2
    have := hH.ge
    have := hH.lt
    have o1 := hpre.oNw
    unfold NoWrap at o1
    rw [hout, toNat_add_ofNat _ _ (by omega)] at h1 h2
    exact .inl (inRange_of_nat (by omega) (by omega) (by omega))
  refine walk_thenW hp fL hwf (by walk_ret)
      (allWithin_box fL fL_w (r := 5) rfl (by decide) hcw) hH.pc hm ⟨fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc1, _⟩ => ?_,
    fun _ ⟨_, hc2, _⟩ => ?_, fun st' ⟨hm', hc3, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc4, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- Past the counts: impossible.
    exfalso
    have h : CmpOp.apply .eq .W64 (st.data.regs.get64 .r8) (st.data.regs.get64 .rsi) = true := hc0.1
    simp only [CmpOp.apply, low_W64, beq_iff_eq, hH.r8, hH.rsi] at h
    have h' := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)] at h'
    omega
  · -- A count past `gpow`: impossible.
    exfalso
    have h : ((SBool.cmp .ult .W64 (.load 3 16 8) (.load 2 0 4)).or
      (SBool.cmp .eq .W64 (.load 3 16 8) (.load 2 0 4))).eval E = true := hc1.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, hgl, hbc, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with h | h
    · omega
    · rw [h] at hc
      omega
  · -- An empty slot: impossible.
    exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (if (SBool.cmp .ult .W64 (.lit 1) (.reg .r9)).eval E then BitVec.ofNat 64 1 else st.data.regs.get64 .r9)
      (if (SBool.cmp .ult .W64 (.lit 1) (.reg .r9)).eval E then BitVec.ofNat 64 1 else st.data.regs.get64 .r9))
      (BitVec.ofNat 64 0) = true := hc2.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    split at h
    · exact absurd h (by decide)
    · rw [hH.r9] at h
      have h' := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (lenOf m).isLt; omega)] at h'
      omega
  · -- The next slot.
    have hn := (hcond _ hc3.1).mp rfl
    obtain ⟨hdone, hframe, hf, hkept⟩ := after _ st' hm' hw3 hww3 hr3
    have hstk : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (Fk m + BitVec.ofNat 64 o) =
        word st.data.dmem (Fk m + BitVec.ofNat 64 o) := fun o ho => hf.word fun j hj => by rw [hout]; range_omega
    refine ⟨hpc', by omega, by omega, (hm'.regs .rax _ hax3).trans rfl, (hm'.regs .rdi _ hdi3).trans rfl,
      (hm'.regs .rcx _ hcx3).trans hH.rcx, (hm'.regs .rdx _ hdx3).trans hH.rdx, ?_, (hm'.regs .r8 _ h83).trans hH.r8,
      ?_, (hm'.regs .r10 _ h103).trans hH.r10, ?_,
      (hm'.regs .rsp _ hsp3).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      by rw [show Fk m = Fk m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hstk 0 (by decide),
        BitVec.add_zero]; exact hH.sbx, (hstk 8 (by decide)).trans hH.s14, hcs _ st' hm' hcs3,
      hm'.df.trans hH.df, hdone, hframe, hkept⟩
    · rw [hm'.regs .rsi _ hsi3]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rsi, ← BitVec.ofNat_add]
    · rw [hm'.regs .r9 _ h93]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .r9) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.r9]
      apply BitVec.eq_of_toNat_eq
      have := (lenOf m).isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
      omega
    · rw [hm'.regs .r11 _ h113]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .r11) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.r11, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * i + 8 = 8 * (i + 1) by omega]
  · -- The return.
    have hn : i + 1 = eOf m := by
      have := hcond _ hc4.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hdone, hframe, hf, hkept⟩ := after _ st' hm' hw4 hww4 hr4
    obtain ⟨hpcR, hspR⟩ := ret_at (m := m) hm' rfl (hpre.kMap.of_kept hH.kept) hR.ret hsp4 hpc'
    refine ⟨hpcR, hspR, fun t h1 h2 => hdone t h1 (by omega), by rw [← hn]; exact hframe, fun r hr => ?_, hkept,
      hm'.df.trans hH.df⟩
    have hcases : r = .rbx ∨ r = .r14 ∨ r ∈ kept4 := by cases r <;> simp_all [calleeSaved, kept4]
    rcases hcases with rfl | rfl | hmem
    · rw [hm'.regs .rbx _ hbx4]
      show E.load 0 0 8 = _
      rw [load_eq (r := 0) rfl (hpre.kMap.of_kept hH.kept) (by decide), BitVec.add_zero]
      exact hH.sbx
    · rw [hm'.regs .r14 _ h144]
      show E.load 0 8 8 = _
      rw [load_eq (r := 0) rfl (hpre.kMap.of_kept hH.kept) (by decide)]
      exact hH.s14
    · exact hcs _ st' hm' hcs4 r hmem

/-- **The contract**: placed anywhere, the task writes `gpow` at each count into its slot. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  have hk := fk_nat hpre
  let E := Env.ofMachine m [(Fk m, 24), (clOf m, 32), (capsOf m, 16), (trOf m, 168)] (fun _ => 0) 0
  have hwf : E.WF := fA_wf hpre
  have hl1 : ∀ o, o + 8 ≤ 32 → E.load 1 o 8 = word m.dmem (clOf m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl hpre.cMap ho
  have hl2 : ∀ o, o + 8 ≤ 16 → E.load 2 o 8 = word m.dmem (capsOf m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 2) rfl hpre.pMap ho
  have hl3 : ∀ o, o + 8 ≤ 168 → E.load 3 o 8 = word m.dmem (trOf m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 3) rfl hpre.tMap ho
  have hm : Match E F0 m := by
    have h0 : Match E (init [24, 32, 16, 168] [(.rsp, .ptr 0 16), (.rdi, .ptr 1 0)]) m :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 16).trans (fk_add m)).symm,
        ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show E.load 1 0 8 = E.base 2 + BitVec.ofInt 64 0
      rw [hl1 0 (by decide), Env.base_eq (b := capsOf m) (n := 16) rfl, BitVec.add_zero]
      exact (BitVec.add_zero _).symm
    · show E.load 2 8 8 = E.base 3 + BitVec.ofInt 64 0
      rw [hl2 8 (by decide), Env.base_eq (b := trOf m) (n := 168) rfl]
      exact (BitVec.add_zero _).symm
  have hok := fA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hww0⟩, hr0⟩, hax⟩, hcx⟩, hdx⟩, hsi⟩, hdi⟩, h8⟩, h9⟩, h10⟩, h11⟩, hsp1⟩,
    hk4⟩, hwbx⟩, hw14⟩, hww1⟩, hr1⟩ := hok
  have hw : E.load 1 16 8 = BitVec.ofNat 64 1 := (hl1 16 (by decide)).trans hpre.w1
  have hstack : ∀ (S : SState) (st' : MachineState), Match E S st'.data → writesWithin S [(0, 0, 16)] = true →
      S.regions = [24, 32, 16, 168] → SameOutside m.dmem st'.data.dmem (InRange (Fk m) 16) := by
    intro S st' hm' hww hr
    have k0 := hpre.kNw
    unfold NoWrap at k0
    have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 24) (lo := 0) (hi := 16) rfl
      (by unfold NoWrap; omega) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  have hk : ∀ a : BitVec 64, (Fk m).toNat + 0 ≤ a.toNat → a.toNat < (Fk m).toNat + 16 → Wt m a := fun _ h1 h2 =>
    .inr (inRange_of_nat (by have := hpre.kNw; unfold NoWrap at this; omega) (by omega) (by omega))
  refine walk_thenW hp fA hwf (by walk_ret)
      ⟨written_box (r := 0) hww0 rfl (by decide) hk, written_box (r := 0) hww1 rfl (by decide) hk, trivial⟩
      rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · -- An empty range.
    have hes := (hcond _ hc.1).mp rfl
    have hf := hstack _ st' hm' hww0 hr0
    have hret : word m.dmem (Fk m + BitVec.ofNat 64 16) = word m.dmem (rspOf m) := by rw [fk_add]
    obtain ⟨hpcR, hspR⟩ := ret_at (m := m) hm' rfl hpre.kMap hret hsp0 hpc'
    exact ⟨hpcR, hspR, fun t h1 h2 => absurd h2 (by omega), hf.mono fun _ h => .inr h, hm'.calleeSaved hcs0,
      hm'.kept hwf, hm'.df⟩
  · -- The slots.
    have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have eB := hpre.eB; have eL := hpre.eL
    have hl : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
    have hf := hstack _ st' hm' hww1 hr1
    have hsi' : m.regs.get64 .rsi = BitVec.ofNat 64 (sOf m) :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)
    have hwd : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (Fk m + BitVec.ofNat 64 o) =
        (loadSym fA.S1.mem 0 o 8).eval E := fun o ho => hm'.word hwf (r := 0) (sz := 24) (by rw [hr1]; rfl) rfl
          (by omega)
    have h0 : NHead k m (sOf m) st' := by
      refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rax _ hax).trans hw, ?_, (hm'.regs .rcx _ hcx).trans
        ((hl2 8 (by decide)).trans rfl), hm'.regs .rdx _ hdx, (hm'.regs .rsi _ hsi).trans hsi', ?_, ?_,
        (hm'.regs .r10 _ h10).trans ((hl2 0 (by decide)).trans (by rw [BitVec.add_zero]; rfl)), ?_,
        (hm'.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), ?_, ?_,
        fun r hr => hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk4 r hr)), hm'.df,
        fun t h1 h2 => absurd h2 (by omega), hf.mono fun _ h => .inr h, hm'.kept hwf⟩
      · rw [hm'.regs .rdi _ hdi]
        show BinOp.apply .mul .W64 (E.load 1 16 8) (BitVec.ofNat 64 8) = _
        rw [hw]
        rfl
      · rw [hm'.regs .r8 _ h8]
        show (if ((SBool.cmp .ult .W64 (.load 3 160 8) (.reg .rsi)).or
          (SBool.cmp .eq .W64 (.load 3 160 8) (.reg .rsi))).eval E then m.regs.get64 .rsi else E.load 3 160 8) = _
        have h160 : E.load 3 160 8 = bcLenOf m := hl3 160 (by decide)
        simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, show (Sym.load 3 160 8).eval E = _ from h160,
          show (Sym.reg .rsi).eval E = m.regs.get64 .rsi from rfl, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
        have hne : ¬((bcLenOf m).toNat < (m.regs.get64 .rsi).toNat ∨ bcLenOf m = m.regs.get64 .rsi) := by
          rintro (h | h)
          · unfold sOf at hlt; omega
          · rw [h] at eB; unfold sOf at hlt; omega
        simp only [hne, ↓reduceIte, h160]
      · rw [hm'.regs .r9 _ h9]
        show BinOp.apply .sub .W64 (E.load 1 24 8) (BinOp.apply .mul .W64 (E.load 1 16 8) (m.regs.get64 .rsi)) = _
        rw [hw, hl1 24 (by decide), hsi']
        simp only [BinOp.apply, low_W64, ext_W64]
        apply BitVec.eq_of_toNat_eq
        have := (lenOf m).isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
        unfold lenOf at eL this ⊢
        omega
      · rw [hm'.regs .r11 _ h11]
        show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (E.load 1 16 8)
          (m.regs.get64 .rsi)) (BitVec.ofNat 64 8)) = _
        rw [hw, hl1 8 (by decide), hsi']
        simp only [BinOp.apply, low_W64, ext_W64]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
        unfold baseOf
        omega
      · rw [show Fk m = Fk m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hwd 0 (by decide), hwbx]
        rfl
      · rw [hwd 8 (by decide), hw14]
        rfl
    exact Sym.loop (tr := wstep (Wt m)) (Q := Ret m) (fun n st => ∃ i, n = eOf m - i ∧ NHead k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.monoW (turnW hp hpre st hH) fun st' h =>
        h.elim .inl fun hH' => .inr ⟨eOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
      ⟨sOf m, rfl, h0⟩

end

end

end X86.Pilot.FillCounts
