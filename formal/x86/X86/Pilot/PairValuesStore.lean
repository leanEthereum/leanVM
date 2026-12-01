module

public import X86.Pilot.PairValuesEntryDefs
public import X86.Pilot.PairSteps

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): a `Table` turn's stores and `Summand::pair`'s call

A turn writes its 128 bytes of rows (`rB`, region 1 of `w203`) as `l + reduce(challenge (l + h))` (`turn_rows`, the
walk's `rowsW`). The `Summand::pair` call (`pair_pre`): its precondition from ours, its frame (`PairModel.G`, 2400
bytes from 2336 below `F0`) and its output (frame 96) on our stack (`pair_wl`), its values `pairV` (`outV_eq`).
-/

namespace X86.Pilot.PairValuesStore

open X86.Sym X86.Code.F.Table_pair_values_4db91217 X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit
open X86.Pilot.PairValuesCongr (word_keepW Xo)

@[expose] public section

/-- A `Table` turn's rows: elements `1600 r + 8 i` to `1600 r + 8 i + 8`, 128 bytes. -/
def rB (m : MachineData) (r i : Nat) : BitVec 64 := rowsP m + BitVec.ofNat 64 (25600 * r + 128 * i)

theorem xs_eq : ∀ (n : Nat) (f : Nat → BitVec 64), PairModel.xs n f = xs n f
  | 0, _ => rfl
  | n + 1, f => by simp only [PairModel.xs, xs, xs_eq n f]

/-- **`Summand::pair`'s values** are `pairV` over its memory and arguments. -/
theorem outV_eq (d : MachineData) (k c : Nat) :
    PairModel.outV d k c = pairV d.dmem (PairModel.selfP d) (PairModel.lowP d) (PairModel.highP d) k c := by
  unfold PairModel.outV PairModel.accAt pairV
  simp only [xs_eq]
  rfl

theorem xor_eval [Labels] (E : Env) (a b : Sym) : (Sym.bin .xor .W64 a b).eval E = a.eval E ^^^ b.eval E := by
  show BinOp.apply .xor .W64 (a.eval E) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64]

theorem apart_sub {X Y X' Y' : BitVec 64} {n n' k k' : Nat} (h : Apart X n Y n') (h1 : X.toNat ≤ X'.toNat)
    (h2 : X'.toNat + k ≤ X.toNat + n) (h3 : Y.toNat ≤ Y'.toNat) (h4 : Y'.toNat + k' ≤ Y.toNat + n') :
    Apart X' k Y' k' := by
  unfold Apart at h ⊢
  omega

section
variable [XHostV]

theorem rB_ok {m : MachineData} (hpre : Pre m) {r i : Nat} (hr : r < nch m) (hi : i < 200) {d : DataMem}
    (hk : Kept m.dmem d) :
    Mapped d (rB m r i) 128 ∧ NoWrap (rB m r i) 128 ∧ Apart (F0 m) 5664 (rB m r i) 128 ∧
      (rB m r i).toNat = (rowsP m).toNat + (25600 * r + 128 * i) ∧ 25600 * r + 128 * i + 128 ≤ 16 * rowsN m := by
  have hle : 25600 * r + 128 * i + 128 ≤ 16 * rowsN m := by unfold nch at hr; omega
  have rn := hpre.rNw
  unfold NoWrap at rn
  have hv : (rB m r i).toNat = (rowsP m).toNat + (25600 * r + 128 * i) := by
    unfold rB
    rw [toNat_add_ofNat _ _ (by omega)]
  refine ⟨?_, ?_, ?_, hv, hle⟩
  · unfold rB
    exact (hpre.rMap.shift (o := 25600 * r + 128 * i) (n' := 128) hle).of_kept hk
  · unfold NoWrap
    omega
  · have rk := hpre.rK
    obtain ⟨g1, -, -, g4, -⟩ := geo hpre
    have := hpre.sp
    unfold Apart at rk ⊢
    rw [hv]
    omega

theorem rB_rows {m : MachineData} (hpre : Pre m) {r i : Nat} (hr : r < nch m) (hi : i < 200) {p : BitVec 64}
    (h : InRange (rB m r i) 128 p) : InRange (rowsP m) (16 * rowsN m) p := by
  obtain ⟨-, hn, -, hv, hle⟩ := rB_ok hpre hr hi (d := m.dmem) fun _ h => h
  rw [inRange_iff hn, hv] at h
  rw [inRange_iff hpre.rNw]
  omega

/-- A frame word, from region 0. -/
theorem ld0 {m d : MachineData} {R : List (BitVec 64 × Nat)} {ret : BitVec 64} (hR : R[0]? = some (F0 m, 5664))
    (hmap : Mapped d.dmem (F0 m) 5664) {o : Nat} (ho : 32 + o + 8 ≤ 5664) :
    (Sym.load 0 (32 + o) 8).eval (Env.ofMachine d R (fun _ => 0) ret) = fwd m d.dmem o := by
  show (Env.ofMachine d R (fun _ => 0) ret).load 0 (32 + o) 8 = _
  rw [load_eq hR hmap ho, f0_fwd]

/-- **A turn's walk writes** the frame and the turn's rows. -/
theorem turn_same {ret : BitVec 64} {m : MachineData} (hpre : Pre m) {r i : Nat} {d d' : MachineData} {S : SState}
    (hn1 : NoWrap (rB m r i) 128)
    (hm' : Match (Env.ofMachine d [(F0 m, 5664), (rB m r i, 128)] (fun _ => 0) ret) S d')
    (hwf : (Env.ofMachine d [(F0 m, 5664), (rB m r i, 128)] (fun _ => 0) ret).WF) {lim : List (Nat × Nat × Nat)}
    (hww : writesWithin S lim = true)
    (hlim : lim.all (fun p => (p.1 == 0 && decide (p.2.2 ≤ 5664)) || (p.1 == 1 && decide (p.2.2 ≤ 128))) = true) :
    SameOutside d.dmem d'.dmem (fun p => Wl m p ∨ InRange (rB m r i) 128 p) := by
  refine (hm'.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
  have hp' := List.all_eq_true.mp hlim p hp
  obtain ⟨pr, lo, hi⟩ := p
  dsimp only at h1 h2 hb hp'
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp'
  rcases hp' with ⟨rfl, hhi⟩ | ⟨rfl, hhi⟩
  · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inl (wl_f0 hpre (lo := lo) (hi := hi) hhi h1 h2)
  · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine .inr ?_
    unfold NoWrap at hn1
    rw [inRange_iff hn1]
    omega

/-- **A turn's rows**: the rows before as they were, the turn's eight `tabW`. -/
theorem turn_rows {ret : BitVec 64} {k : Nat} {m : MachineData} (hpre : Pre m) {r i : Nat} {st : MachineState}
    (hB : B203 k m r i st) {d' : MachineData} {S : SState}
    (hm' : Match (Env.ofMachine st.data [(F0 m, 5664), (rB m r i, 128)] (fun _ => 0) ret) S d')
    (hwf : (Env.ofMachine st.data [(F0 m, 5664), (rB m r i, 128)] (fun _ => 0) ret).WF)
    (hw : SameOutside st.data.dmem d'.dmem (fun p => Wl m p ∨ InRange (rB m r i) 128 p))
    (hrg : S.regions = [5664, 128]) (hrw : rowsW S = true) : TDone m d'.dmem (1600 * r + 8 * i + 8) := by
  have tb := hB.tb
  obtain ⟨m0, -⟩ := f0_map hpre hB.base.fix.kept
  obtain ⟨-, hn1, -, hv, hle⟩ := rB_ok hpre tb.rlt tb.ilt hB.base.fix.kept
  intro j hj h hh
  by_cases hlt : j < 1600 * r + 8 * i
  · refine (hw.word fun q hq hx => ?_).trans (tb.rows j hlt h hh)
    have rn := hpre.rNw
    have rk := hpre.rK
    obtain ⟨g1, -, -, g4, -⟩ := geo hpre
    have := hpre.sp
    unfold NoWrap at rn hn1
    unfold Apart at rk
    have hq' : (rowsP m + BitVec.ofNat 64 (16 * j + 8 * h) + BitVec.ofNat 64 q).toNat =
        (rowsP m).toNat + (16 * j + 8 * h + q) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    rcases hx with ⟨hx1, hx2⟩ | hx
    · rw [hq'] at hx1 hx2
      omega
    · rw [inRange_iff hn1, hq', hv] at hx
      omega
  · obtain ⟨e, rfl⟩ : ∃ e, j = 1600 * r + 8 * i + e := ⟨j - (1600 * r + 8 * i), by omega⟩
    have he : e < 8 := by omega
    have hx := beq_iff_eq.mp (List.all_eq_true.mp hrw (2 * e + h) (List.mem_range.mpr (by omega)))
    have ha : rowsP m + BitVec.ofNat 64 (16 * (1600 * r + 8 * i + e) + 8 * h) =
        rB m r i + BitVec.ofNat 64 (8 * (2 * e + h)) := by
      unfold rB
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    unfold el
    rw [ha, hm'.word hwf (r := 1) (sz := 128) (o := 8 * (2 * e + h)) (by rw [hrg]; rfl) rfl (by omega), hx]
    unfold rowW
    rw [show (2 * e + h) / 2 = e by omega, show (2 * e + h) % 2 = h by omega,
      show 32 + [64, 80, 128, 144, 192, 208, 160, 176].getD e 0 + 8 * h = 32 + (lOff e + 8 * h) by unfold lOff; omega,
      show 320 + 8 * (2 * e + h) = 32 + (288 + 16 * e + 8 * h) by omega, xor_eval]
    have hle' : lOff e ≤ 208 := by
      unfold lOff
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 := by omega
      all_goals decide
    rw [ld0 rfl m0 (o := lOff e + 8 * h) (by omega), ld0 rfl m0 (o := 288 + 16 * e + 8 * h) (by omega),
      hB.lsp e he h hh, hB.red e he h hh]
    rfl

/-- `Summand::pair`'s frame: 2336 below `F0`, RSP at `F0 + 24`. -/
theorem pairG {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = F0 m + BitVec.ofNat 64 24) :
    (PairModel.G d).toNat = (F0 m).toNat - 2336 := by
  obtain ⟨g1, g2, -, g4, g5⟩ := geo hpre
  have hsp' := hpre.sp
  have hal := f0_al hpre
  have hs : (rspOf d).toNat = (F0 m).toNat + 24 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have hsa : (PairModel.SA d).toNat = (F0 m).toNat - 24 := by
    unfold PairModel.SA
    rw [BitVec.toNat_sub, hs, BitVec.toNat_ofNat]
    omega
  unfold PairModel.G
  rw [BitVec.toNat_sub, and_m32, hsa, BitVec.toNat_ofNat]
  omega

/-- **`Summand::pair`'s writes** are on our stack. -/
theorem pair_wl {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = F0 m + BitVec.ofNat 64 24)
    (hdi : d.regs.get64 .rdi = FB m + BitVec.ofNat 64 96) {p : BitVec 64}
    (h : InRange (PairModel.outP d) 32 p ∨ InRange (PairModel.G d) 2400 p) : Wl m p := by
  have hG := pairG hpre hsp
  obtain ⟨g1, g2, -, g4, g5⟩ := geo hpre
  have hsp' := hpre.sp
  rcases h with h | h
  · exact range_wl hpre (lo := 96) (n := 32) (by decide) (by rw [← hdi]; exact h)
  · rw [inRange_iff (by omega), hG] at h
    exact ⟨by omega, by omega⟩

/-- **`Summand::pair`'s precondition** at the call: `self` the summand, `low` and `high` the two row halves, the
output at frame 96. -/
theorem pair_pre {m : MachineData} (hpre : Pre m) (hr : 3200 ≤ rowsN m) {d : MachineData}
    (hk : Kept m.dmem d.dmem) (hfr : SameOutside m.dmem d.dmem (Wr m)) (hdf : d.df = false)
    (hsp : rspOf d = F0 m + BitVec.ofNat 64 24) (hdi : d.regs.get64 .rdi = FB m + BitVec.ofNat 64 96)
    (hsi : d.regs.get64 .rsi = smP m) (hdx : d.regs.get64 .rdx = rowsP m)
    (hcx : d.regs.get64 .rcx = rowsP m + BitVec.ofNat 64 25600) (h8 : (d.regs.get64 .r8).toNat = rowsN m - 1600) :
    PairModel.Pre d ∧ PairSteps.Apt d := by
  have hG := pairG hpre hsp
  obtain ⟨g1, g2, -, g4, g5⟩ := geo hpre
  have hsp' := hpre.sp
  have hs : (rspOf d).toNat = (F0 m).toNat + 24 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have es : PairModel.selfP d = smP m := hsi
  have el' : PairModel.lowP d = rowsP m := hdx
  have eh : PairModel.highP d = rowsP m + BitVec.ofNat 64 25600 := hcx
  have eo : PairModel.outP d = FB m + BitVec.ofNat 64 96 := hdi
  have ew : PairModel.wP d = word m.dmem (smP m) := by
    unfold PairModel.wP
    rw [es]
    have := word_keepW (a := 0) hfr hpre hpre.sm (by decide)
    rwa [BitVec.add_zero] at this
  have ec : PairModel.cP d = smP m + BitVec.ofNat 64 16 := by unfold PairModel.cP; rw [es]
  have hT : PairModel.T = TG := rfl
  have snw := hpre.sm.nw
  have rn := hpre.rNw
  unfold NoWrap at snw rn
  have hc16 : (smP m + BitVec.ofNat 64 16).toNat = (smP m).toNat + 16 := toNat_add_ofNat _ _ (by omega)
  have hh : (rowsP m + BitVec.ofNat 64 25600).toNat = (rowsP m).toNat + 25600 := toNat_add_ofNat _ _ (by omega)
  have hfo : (FB m + BitVec.ofNat 64 96).toNat = (F0 m).toNat + 128 := by
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hgw : (Wb m).toNat ≤ (PairModel.G d).toNat := by rw [hG]; omega
  have hgw' : (PairModel.G d).toNat + 2400 ≤ (Wb m).toNat + 12248 := by rw [hG]; omega
  have hro : 16 * 1600 ≤ 16 * rowsN m := by omega
  refine ⟨⟨by rw [hs]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, hdf⟩, ?_, ?_, ?_⟩
  · exact (part_ok hpre.kMap hpre.kNw hk hgw hgw').1
  · exact (part_ok hpre.kMap hpre.kNw hk hgw hgw').2
  · rw [es]; exact (hpre.sm.part0 hk (n' := 16) (by decide) (by decide)).1
  · rw [es]; exact (hpre.sm.part0 hk (n' := 16) (by decide) (by decide)).2
  · unfold PairModel.wN
    rw [es, word_keepW hfr hpre hpre.sm (a := 8) (by decide)]
    exact hpre.wLo
  · rw [ew]; exact (hpre.wts.part0 hk (n' := 25600) (by decide) (by decide)).1
  · rw [ew]; exact (hpre.wts.part0 hk (n' := 25600) (by decide) (by decide)).2
  · rw [ec]; exact (hpre.sm.part hk (o := 16) (n' := 25600) (by decide) (by decide)).1
  · rw [ec]; exact (hpre.sm.part hk (o := 16) (n' := 25600) (by decide) (by decide)).2
  · rw [el']; exact (hpre.rMap.mono hro).of_kept hk
  · rw [el']; exact hpre.rNw.mono hro
  · unfold PairModel.highN; rw [h8]; omega
  · rw [eh]; exact (hpre.rMap.shift (o := 25600) (n' := 25600) (by omega)).of_kept hk
  · rw [eh]; exact hpre.rNw.shift (o := 25600) (n' := 25600) (by omega) (by decide)
  · rw [eo, ← f0_ptr]; exact (f0_map hpre hk).1.shift (by decide)
  · rw [eo, ← f0_ptr]; exact (f0_map hpre hk).2.shift (by decide) (by decide)
  · rw [hT]; exact (hpre.tg.part0 hk (n' := 16) (by decide) (by decide)).1
  · rw [hT]; exact (hpre.tg.part0 hk (n' := 16) (by decide) (by decide)).2
  · have := word_keepW hfr hpre hpre.tg (a := 0) (by decide)
    rw [BitVec.add_zero] at this
    rw [hT, this]
    exact hpre.tg0
  · rw [hT, word_keepW hfr hpre hpre.tg (a := 8) (by decide)]
    exact hpre.tg1
  · rw [es]; exact apart_sub hpre.sm.k (Nat.le_refl _) (by omega) hgw hgw'
  · rw [ew]; exact apart_sub hpre.wts.k (Nat.le_refl _) (by omega) hgw hgw'
  · rw [ec]; exact apart_sub hpre.sm.k (by omega) (by omega) hgw hgw'
  · rw [el']; exact apart_sub hpre.rK (Nat.le_refl _) (by omega) hgw hgw'
  · rw [eh]; exact apart_sub hpre.rK (by omega) (by omega) hgw hgw'
  · rw [eo]; unfold Apart; rw [hfo, hG]; omega
  · rw [hT]; exact apart_sub hpre.tg.k (Nat.le_refl _) (by omega) hgw hgw'
  · rw [el', eh]; unfold Apart; rw [hh]; omega
  · rw [ec, el']; exact apart_sub hpre.sm.r (by omega) (by omega) (Nat.le_refl _) (by omega)
  · rw [ec, eh]; exact apart_sub hpre.sm.r (by omega) (by omega) (by omega) (by omega)

end

end

end X86.Pilot.PairValuesStore
