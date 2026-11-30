module

public import X86.Pilot.PairValuesEntryDefs

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): a `Table` turn's loads and `mul_unreduced` (176 to 200)

`s176`: eight elements of the table's rows `4 p + 2 r` (`l`) and `4 p + 2 r + 1` (`h`), the turn's region 1; `l`
spilled (`lOff`), `l + h` at frame 416, `challenge * (l + h)` by `F128x8::mul_unreduced` into the accumulators at
frame 1504.
-/

namespace X86.Pilot.PairValuesTab

open X86.Sym X86.Code.F.Table_pair_values X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit
open X86.Pilot.PairValuesCongr (word_keepW rows_el Xo)

@[expose] public section

/-- `F128x8::mul_unreduced`'s label. -/
def muL : Label := "_RNvMs_NtNtNtCskB3gjX9qNab_17stable_primitives5field5lanes3x86NtB4_6F128x813mul_unreduced"

/-- The turn's table rows: `l`'s first element. -/
def rowB (m : MachineData) (r i : Nat) : BitVec 64 := tblP m + BitVec.ofNat 64 (102400 * pN m + 51200 * r + 128 * i)

theorem tidx {r i e : Nat} (hi : i < 200) (he : e < 8) :
    (1600 * r + 8 * i + e) / 1600 = r ∧ (1600 * r + 8 * i + e) % 1600 = 8 * i + e ∧
      (1600 * r + 8 * i + e) % 8 = e := by
  omega

section
variable [XHost]

theorem rowB_ok {m : MachineData} (hpre : Pre m) (ht : IsTab m) {r i : Nat} (hr : r < nch m) (hi : i < 200)
    {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (rowB m r i) 25728 ∧ NoWrap (rowB m r i) 25728 ∧ Apart (F0 m) 5664 (rowB m r i) 25728 ∧
      102400 * pN m + 51200 * r + 128 * i + 25728 ≤ 16 * tblN m := by
  have hT := hpre.tab ht
  have hb := hT.bound
  have hle : 102400 * pN m + 51200 * r + 128 * i + 25728 ≤ 16 * tblN m := by unfold nch at hr; omega
  obtain ⟨hm, hn⟩ := hT.tbl.part hk (o := 102400 * pN m + 51200 * r + 128 * i) (n' := 25728) hle (by decide)
  refine ⟨hm, hn, ?_, hle⟩
  have hf := hT.tbl.f0 hpre (n' := 16 * tblN m) (Nat.le_refl _)
  have hnw := hT.tbl.nw
  unfold Apart at hf ⊢
  unfold NoWrap at hnw
  unfold rowB
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- A frame word through `mul_unreduced`, which writes only the accumulators (frame 1504 to 1760). -/
theorem acc_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem}
    (hf : SameOutside d d' (InRange (FB m + BitVec.ofNat 64 1504) 256)) {o : Nat} (ho : o + 8 ≤ 1504) :
    fwd m d' o = fwd m d o := by
  obtain ⟨g1, g2, -, g4, -⟩ := geo hpre
  have := hpre.sp
  unfold fwd
  refine hf.word fun j hj h => ?_
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
  omega

theorem s176 {k : Nat} (hp : Placed code k) (hmu : Spec (Labels.label muL) MulUnreduced.Pre MulUnreduced.Post) :
    S176 k := by
  intro m hpre r i st hC
  have hb := hC.base
  have tb := hC.tb
  have hk := hb.fix.kept
  have hfr0 := hb.frame
  have hT := hpre.tab tb.tab
  obtain ⟨g1, g2, -, g4, -⟩ := geo hpre
  have hsp' := hpre.sp
  obtain ⟨m0, n0⟩ := f0_map hpre hk
  obtain ⟨m1, n1, a01, hle⟩ := rowB_ok hpre tb.tab tb.rlt tb.ilt hk
  let E := Env.ofMachine st.data [(F0 m, 5664), (rowB m r i, 25728)] (fun _ => 0) (Host.addrOf (k + 200)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, trivial⟩ (List.pairwise_pair.mpr a01)
  obtain ⟨hr0, hal⟩ := match0 (R := [(F0 m, 5664), (rowB m r i, 25728)])
    (ret := (Host.addrOf (k + 200)).toBitVec) hpre hb.rsp rfl
  have hm0 : Match E (init [5664, 25728] [(.r12, .ptr 0 1536), (.rbx, .ptr 0 448), (.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨tb.r12.trans ((f0_ptr m 1504).symm.trans (eval_ptr rfl 1536).symm),
      tb.rbx.trans ((f0_ptr m 416).symm.trans (eval_ptr rfl 448).symm), hr0, trivial⟩ trivial trivial trivial
  have hm : Match E S176 st.data := by
    refine (hm0.withAlign hal).withAlias ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .r15) =
      E.base 1 + BitVec.ofInt 64 25696
    rw [Env.base_eq (b := rowB m r i) (n := 25728) rfl, tb.r14, tb.r15]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold rowB
    rw [show BitVec.ofInt 64 25696 = BitVec.ofNat 64 25696 from rfl, BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega
  ok_split w176_ok with hsp hkp h12 hbx hdi hsi hdx hww hrg h48 hl hx hkw
  refine walk_then hp w176 hwf (by walk_ret) hC.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
  have hw := f0_same hpre hm' hwf rfl hww (by decide)
  have hrg0 : w176.S0.regions[0]? = some 5664 := by rw [hrg]; rfl
  have hk1 : Kept m.dmem st'.data.dmem := fun p h => hm'.kept hwf p (hk p h)
  have hsp1 : rspOf st'.data = F0 m + BitVec.ofNat 64 24 := (X86.Cfg.reg_of hm' hsp).trans (eval_ptr rfl 24)
  have h24 : (F0 m + BitVec.ofNat 64 24).toNat = (F0 m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have hfb : ∀ o, o ≤ 5632 → (FB m + BitVec.ofNat 64 o).toNat = (F0 m).toNat + 32 + o := fun o ho => by
    rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hsrc := hT.al
  have sk := hpre.src.k
  have snw := hpre.src.nw
  unfold Apart at sk
  unfold NoWrap at snw
  have hs32 : (srcP m + BitVec.ofNat 64 32).toNat = (srcP m).toNat + 32 := toNat_add_ofNat _ _ (by omega)
  have hdi' : MulUnreduced.outOf st'.data = FB m + BitVec.ofNat 64 1504 :=
    (X86.Cfg.reg_of hm' hdi).trans ((eval_ptr rfl 1536).trans (f0_ptr m 1504))
  have hdx' : MulUnreduced.rhsOf st'.data = FB m + BitVec.ofNat 64 416 :=
    (X86.Cfg.reg_of hm' hdx).trans ((eval_ptr rfl 448).trans (f0_ptr m 416))
  have hsi' : MulUnreduced.selfOf st'.data = srcP m + BitVec.ofNat 64 32 := (X86.Cfg.reg_of hm' hsi).trans hC.r10
  have hf0 := f0_map hpre hk1
  have hfp : ∀ o n, 32 + o + n ≤ 5664 → 0 < n → Mapped st'.data.dmem (FB m + BitVec.ofNat 64 o) n ∧
      NoWrap (FB m + BitVec.ofNat 64 o) n := fun o n ho hn => by
    rw [← f0_ptr]
    exact ⟨hf0.1.shift ho, hf0.2.shift ho hn⟩
  have hP : MulUnreduced.Pre st'.data := by
    have hs := hpre.src.part hk1 (o := 32) (n' := 128) (by decide) (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsi']; exact hs.1
    · rw [hsi']; exact hs.2
    · rw [hdx']; exact (hfp 416 128 (by decide) (by decide)).1
    · rw [hdx']; exact (hfp 416 128 (by decide) (by decide)).2
    · rw [hdi']; exact (hfp 1504 256 (by decide) (by decide)).1
    · rw [hdi']; exact (hfp 1504 256 (by decide) (by decide)).2
    · rw [hsp1]; exact hf0.1.shift (by decide)
    · rw [hsp1]; exact hf0.2.shift (by decide) (by decide)
    · rw [hsi', hs32]; omega
    · rw [hdx', hfb 416 (by decide)]; have := f0_al hpre; omega
    · rw [hdi', hfb 1504 (by decide)]; have := f0_al hpre; omega
    · rw [hsi', hdx']; unfold Apart; rw [hs32, hfb 416 (by decide)]; omega
    · rw [hsi', hdi']; unfold Apart; rw [hs32, hfb 1504 (by decide)]; omega
    · rw [hsi', hsp1]; unfold Apart; rw [hs32, h24]; omega
    · rw [hdx', hdi']; unfold Apart; rw [hfb 416 (by decide), hfb 1504 (by decide)]; omega
    · rw [hdx', hsp1]; unfold Apart; rw [hfb 416 (by decide), h24]; omega
    · rw [hdi', hsp1]; unfold Apart; rw [hfb 1504 (by decide), h24]; omega
  refine call_leaf (env := E) hpc' hmu hP fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hacc, hf2, hsv2⟩ := hq
  rw [hdi'] at hacc hf2
  have hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st'.data.regs.get64 r := hsv2.1
  have hsp3 : rspOf st2.data = FB m := by
    rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact f0_add m
  have hwA : ∀ p, InRange (FB m + BitVec.ofNat 64 1504) 256 p → Wl m p := fun p h => by
    rw [inRange_iff (by rw [hfb 1504 (by decide)]; omega), hfb 1504 (by decide)] at h
    exact ⟨by omega, by omega⟩
  have hw2 : SameOutside st.data.dmem st2.data.dmem (Wl m) :=
    (hw.trans hf2).mono fun p h => h.elim id (hwA p)
  have hxo : SameOutside st.data.dmem st2.data.dmem (Xo m) := hw2.mono fun _ h => .inr (wl_wb hpre h)
  have fw : ∀ o, 32 + o + 8 ≤ 5664 → fwd m st'.data.dmem o = (loadSym w176.S0.mem 0 (32 + o) 8).eval E :=
    fun o ho => fwd_walk hm' hwf rfl hrg0 ho
  have kp : ∀ o, 32 + o ∈ ([32, 64, 40, 56, 72, 80, 88] : List Nat) →
      fwd m st2.data.dmem o = fwd m st.data.dmem o :=
    fun o ho => (acc_keep hpre hf2 (by simp at ho; omega)).trans
      (fwd_keep hm' hwf rfl m0 hrg0 (by simp at ho; omega) (beq_iff_eq.mp (List.all_eq_true.mp hkw _ ho)))
  have hfr1 : SameOutside m.dmem st'.data.dmem (Wr m) :=
    (hfr0.trans hw).mono fun _ h => h.elim id fun h => wf_wr hpre (.inl h)
  have hL : ∀ e < 8, ∀ h < 2, (Sym.load 1 (16 * e + 8 * h) 8).eval E = tabLo m (1600 * r + 8 * i + e) h := by
    intro e he h hh
    obtain ⟨t1, t2, -⟩ := tidx (r := r) tb.ilt he
    rw [show (Sym.load 1 (16 * e + 8 * h) 8).eval E = E.load 1 (16 * e + 8 * h) 8 from rfl,
      load_eq (r := 1) rfl m1 (by omega)]
    unfold rowB
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, word_keepW hfr0 hpre hT.tbl (by omega)]
    unfold tabLo el tblP
    rw [t1, t2]
    congr 3
    omega
  have hH : ∀ e < 8, ∀ h < 2,
      (Sym.load 1 (25600 + 16 * e + 8 * h) 8).eval E = tabHi m (1600 * r + 8 * i + e) h := by
    intro e he h hh
    obtain ⟨t1, t2, -⟩ := tidx (r := r) tb.ilt he
    rw [show (Sym.load 1 (25600 + 16 * e + 8 * h) 8).eval E = E.load 1 (25600 + 16 * e + 8 * h) 8 from rfl,
      load_eq (r := 1) rfl m1 (by omega)]
    unfold rowB
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, word_keepW hfr0 hpre hT.tbl (by omega)]
    unfold tabHi el tblP
    rw [t1, t2]
    congr 3
    omega
  have hlh : ∀ e < 8, ∀ h < 2, fwd m st'.data.dmem (416 + 16 * e + 8 * h) =
      tabLo m (1600 * r + 8 * i + e) h ^^^ tabHi m (1600 * r + 8 * i + e) h := by
    intro e he h hh
    have hx1 := beq_iff_eq.mp (List.all_eq_true.mp hx (2 * e + h) (List.mem_range.mpr (by omega)))
    rw [fw _ (by omega), show 32 + (416 + 16 * e + 8 * h) = 448 + 8 * (2 * e + h) by omega, hx1]
    show BinOp.apply .xor .W64 ((Sym.load 1 (8 * (2 * e + h)) 8).eval E)
      ((Sym.load 1 (25600 + 8 * (2 * e + h)) 8).eval E) = _
    rw [show 8 * (2 * e + h) = 16 * e + 8 * h by omega, show 25600 + (16 * e + 8 * h) = 25600 + 16 * e + 8 * h by
      omega, hL e he h hh, hH e he h hh]
    simp only [BinOp.apply, low_W64, ext_W64]
  refine ⟨hpc2, Base.step hpre hb (hw2.mono fun _ h => .inl h) hsp3
    ((hcs .rbp rfl).trans (X86.Cfg.reg_all hm' hkp (by simp))) (fun p h => hsv2.2.1 p (hm'.kept hwf p h))
    (hsv2.2.2.trans hm'.df) (kp 0 (by decide)) (kp 32 (by decide)),
    ⟨tb.tab, tb.rlt, tb.ilt, (kp 8 (by decide)).trans tb.c8, (kp 24 (by decide)).trans tb.c24,
      (kp 40 (by decide)).trans tb.c40, (kp 48 (by decide)).trans tb.c48, (kp 56 (by decide)).trans tb.c56,
      (hcs .r12 rfl).trans ((X86.Cfg.reg_of hm' h12).trans ((eval_ptr rfl 1536).trans (f0_ptr m 1504))),
      (hcs .rbx rfl).trans ((X86.Cfg.reg_of hm' hbx).trans ((eval_ptr rfl 448).trans (f0_ptr m 416))),
      (hcs .r13 rfl).trans ((X86.Cfg.reg_all hm' hkp (by simp)).trans tb.r13),
      (hcs .r14 rfl).trans ((X86.Cfg.reg_all hm' hkp (by simp)).trans tb.r14),
      (hcs .r15 rfl).trans ((X86.Cfg.reg_all hm' hkp (by simp)).trans tb.r15),
      fun j hj h hh => (rows_el hpre hxo (by have h1 := tb.rlt; have h2 := tb.ilt; unfold nch at h1; omega)).trans
        (tb.rows j hj h hh)⟩,
    ?_, fun e he h hh => ?_, fun e he c hc q hq => ?_⟩
  · rw [acc_keep hpre hf2 (by decide), fw 16 (by decide), h48]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 128) = _
    rw [tb.r15]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.ofNat_add _ _).symm
  · have hl1 := beq_iff_eq.mp (List.all_eq_true.mp hl (2 * e + h) (List.mem_range.mpr (by omega)))
    have hle : lOff e ≤ 208 := by
      unfold lOff
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 := by omega
      all_goals decide
    rw [acc_keep hpre hf2 (by omega), fw _ (by omega), show (2 * e + h) / 2 = e by omega,
      show (2 * e + h) % 2 = h by omega] at *
    rw [show 32 + (lOff e + 8 * h) = 32 + [64, 80, 128, 144, 192, 208, 160, 176].getD e 0 + 8 * h by
      unfold lOff; omega, hl1,
      show 8 * (2 * e + h) = 16 * e + 8 * h by omega]
    exact hL e he h hh
  · obtain ⟨-, -, t3⟩ := tidx (r := r) tb.ilt he
    have ha := hacc e he c hc q hq
    unfold fwd
    rw [show FB m + BitVec.ofNat 64 (1504 + 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q) =
      FB m + BitVec.ofNat 64 1504 + BitVec.ofNat 64 (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega, ha]
    have hA : ∀ h < 2, MulUnreduced.aW st'.data e h = chW m (1600 * r + 8 * i + e) h := fun h hh => by
      unfold MulUnreduced.aW chW sw
      rw [hsi', BitVec.add_assoc, ← BitVec.ofNat_add, word_keepW hfr1 hpre hpre.src (by omega), t3, Nat.add_assoc]
    have hB : ∀ h < 2, MulUnreduced.bW st'.data e h =
        tabLo m (1600 * r + 8 * i + e) h ^^^ tabHi m (1600 * r + 8 * i + e) h := fun h hh => by
      unfold MulUnreduced.bW
      rw [hdx', BitVec.add_assoc, ← BitVec.ofNat_add]
      have := hlh e he h hh
      unfold fwd at this
      rw [Nat.add_assoc] at this
      exact this
    unfold tabAcc
    rw [hA 0 (by decide), hA 1 (by decide), hB 0 (by decide), hB 1 (by decide)]

end

end

end X86.Pilot.PairValuesTab
