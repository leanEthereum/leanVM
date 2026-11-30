module

public import X86.Pilot.NC3BodyS327Call

/-!
# `product::polynomial`'s pool task (`New_call_3`): a sums chunk's XOR

Back from `mul_unreduced` (346): the product XORed into the sums' chunk `g` (`sums[g] ^= ..`, the chunk region 2 at
`R15 + 2 R12`), on to chunk `g + 1`, or after the last to the next task's head (67, `j + 1` before the block's end)
or the fold's end (385) (`xstep`). The task's contribution `cF` is then in every word: `accV` of one more task.
-/

namespace X86.Pilot.NC3BodyS327Xor

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyS327Walks X86.Pilot.NC3BodyS327Call

@[expose] public section

theorem chS_eq : chS = .bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r12) (.lit 2)) := by decide +kernel

theorem r12_next {g : Nat} (_hg : g < 192) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 (128 * g)) (BitVec.ofNat 64 18446744073709551488) =
      BitVec.ofNat 64 (128 * (g + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
  omega

theorem r12_eq {g : Nat} (hg : g < 192) :
    (BitVec.ofNat 64 (128 * (g + 1)) == BitVec.ofNat 64 24576) = decide (g = 191) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.reducePow] at this
    omega
  · rintro rfl
    rfl

theorem iteT {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) : (if p then a else b) = a := by simp [h]
theorem iteF {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬p) : (if p then a else b) = b := by simp [h]

theorem acc_succ (c : Cf) (m : MachineData) (i n w : Nat) :
    accV c m i (n + 1) w = accV c m i n w ^^^ c m (loN m i + n) w := rfl

variable [AllocModel] [XHost]

/-- **Chunk `g`'s XOR**: on to chunk `g + 1`, or after the last to the next task or the fold's end. -/
theorem xstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} {d0 : DataMem}
    {sp bp : BitVec 64} {g : Nat} (st : MachineState) (hH : C346 k cF m i j d0 sp bp g st) :
    Eventually stepX (fun st' => H327 k cF m i j d0 sp bp (g + 1) st' ∨ (g = 191 ∧
      ((∃ bc' bp', T67 k cF m i (j + 1) d0 sp bc' bp' st') ∨ ∃ bc' bp', A385 k cF m i d0 sp bc' bp' st')))
      st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hH.kt.bk
  have hI := hB.it
  have hk := hI.fx.cf.kept
  have hg := hH.lg
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  have snw := hB.snb.nw
  rw [NoWrap] at snw
  have hsg : (sp + BitVec.ofNat 64 (256 * g)).toNat = sp.toNat + 256 * g := toNat_add_ofNat _ _ (by omega)
  have hmG : Mapped st.data.dmem (sp + BitVec.ofNat 64 (256 * g)) 256 :=
    mapped_sub hB.snb.map hB.snb.nw (by rw [hsg]; omega) (by rw [hsg]; omega)
  have hnG : (sp + BitVec.ofNat 64 (256 * g)).toNat + 256 ≤ 2 ^ 64 := by rw [hsg]; omega
  have hap := fresh_apart hB.snb.fresh hB.snb.nw (hpre.kMap.of_kept hI.k0) (by decide) (by unfold KN; omega)
  unfold Apart KN at hap
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56), (sp + BitVec.ofNat 64 (256 * g), 256)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm0 : Match E (fr [256]) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
  have hal : Match E ((fr [256]).withAlias chS 2 0) st.data := hm0.withAlias (by
    rw [chS_eq, Env.base_eq (b := sp + BitVec.ofNat 64 (256 * g)) (n := 256) rfl]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15)
      (BinOp.apply .mul .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 2)) = _
    rw [hH.r15, hH.r12]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega)
  have hm : Match E SD st.data := hal.withAlign (by
    rw [Env.base_eq (b := sp + BitVec.ofNat 64 (256 * g)) (n := 256) rfl, hsg]
    have := hB.sal
    omega)
  ok_split wD_ok with d0k h15 d1k hcx h15'
  -- What a leaf keeps: the frame, the sums outside chunk `g`.
  have kD : ∀ (S : SState) (st' : MachineState), Match E S st'.data → dOk S = true →
      SameOutside st.data.dmem st'.data.dmem (fun q => sp.toNat + 256 * g ≤ q.toNat ∧
        q.toNat < sp.toNat + 256 * g + 256) ∧
      (∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = fw m st.data.dmem o) ∧
      Bk cF m i j d0 sp bp st' ∧
      st'.data.regs.get64 .r12 = BitVec.ofNat 64 (128 * (g + 1)) ∧
      (∀ w < 6144, word st'.data.dmem (sp + BitVec.ofNat 64 (8 * w)) =
        if w / 32 < g + 1 then accV cF m i (j - loN m i) w ^^^ cF m j w else accV cF m i (j - loN m i) w) := by
    intro S st' hm' hok
    unfold dOk at hok
    ok_split hok with hfo hkp hr12 hxs hww hrg
    unfold frOk at hfo
    ok_split hfo with hsp hbp
    unfold kp at hkp
    have hf := frR hm' hwf hww (r := 2) rfl (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, Nat.add_zero, hsg] at hf
    have hXs : ∀ q, (sp.toNat + 256 * g ≤ q.toNat ∧ q.toNat < sp.toNat + 256 * g + 256) →
        ∃ b < 49152, q = sp + BitVec.ofNat 64 b := fun q hq => ⟨q.toNat - sp.toNat, by omega, by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
    have hnl : ∀ q, (sp.toNat + 256 * g ≤ q.toNat ∧ q.toNat < sp.toNat + 256 * g + 256) → ¬Lo m q :=
        fun q hq hl => by
      obtain ⟨b, hb, rfl⟩ := hXs q hq
      exact stk_some hpre hI.k0 hl (hB.snb.fresh b hb)
    have hfw : ∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = fw m st.data.dmem o := fun o ho =>
      fw_keep hpre hf ho fun q hq => by
        have := hnl q hq
        unfold Lo at this
        omega_only [this, g1, ho]
    have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hkp' : ∀ q ∈ [Reg64.rbx, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm' hkp hq
    have hbk := bk_keep hpre hB hf (fun q hq => by
        obtain ⟨b, hb, rfl⟩ := hXs q hq
        exact .inr (.inr (hB.snb.fresh b hb))) (fun q hq hl => absurd hl (hnl q hq))
      ((reg_of hm' hsp).trans (eval_ptr rfl 32)) ((reg_of hm' hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm))
      (hkp' .rbx (by simp)) (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm'.df hk'
    refine ⟨hf, hfw, hbk, ?_, fun w hw => ?_⟩
    · rw [reg_of hm' hr12]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 18446744073709551488) = _
      rw [hH.r12, r12_next hg]
    by_cases hin : w / 32 = g
    · have ht : w - 32 * g < 32 := by omega
      have e1 : sp + BitVec.ofNat 64 (8 * w) =
          sp + BitVec.ofNat 64 (256 * g) + BitVec.ofNat 64 (8 * (w - 32 * g)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 256 * g + 8 * (w - 32 * g) = 8 * w by omega]
      rw [e1, hm'.word hwf (r := 2) (sz := 256) (by rw [hrg]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hxs (w - 32 * g) (List.mem_range.mpr ht))]
      show E.load 0 (736 + 8 * (w - 32 * g)) 8 ^^^ E.load 2 (8 * (w - 32 * g)) 8 = _
      rw [load_eq rfl hmF (by omega), load_eq (r := 2) rfl hmG (by omega), ← e1,
        iteT (show w / 32 < g + 1 by omega)]
      have h1 := hH.out (w - 32 * g) ht
      have h2 := hH.acc w hw
      rw [iteF (show ¬w / 32 < g by omega)] at h2
      unfold fw at h1
      rw [h1, h2, show 32 * g + (w - 32 * g) = w by omega, BitVec.xor_comm]
      rfl
    · rw [hf.word fun b hb hx => by
        have ha : (sp + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 b).toNat = sp.toNat + 8 * w + b := by
          rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
        rw [ha] at hx
        omega, hH.acc w hw]
      by_cases hlt : w / 32 < g
      · rw [iteT hlt, iteT (by omega)]
      · rw [iteF hlt, iteF (by omega)]
  have hkt : ∀ st' : MachineState, (∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = fw m st.data.dmem o) →
      Bk cF m i j d0 sp bp st' → Kt cF m i j d0 sp bp st' := fun st' hfw hbk =>
    kt_of hH.kt hbk fun o ho => hfw o (by omega)
  have h152 : E.load 0 152 8 = BitVec.ofNat 64 (j + 1) := by rw [load_eq rfl hmF (by decide)]; exact hH.kt.w152
  have h144 : E.load 0 144 8 = hiV m i := by rw [load_eq rfl hmF (by decide)]; exact hB.w144
  have h160 : E.load 0 160 8 = 38400 := by rw [load_eq rfl hmF (by decide)]; exact hH.kt.w160
  have hgr : ∀ b : Bool, (cG.eval E = b) → (b = true ↔ g ≠ 191) := fun b h => by
    have e : cG.eval E = !(BitVec.ofNat 64 (128 * (g + 1)) == BitVec.ofNat 64 24576) := by
      show (!(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 .r12)
        (BitVec.ofNat 64 18446744073709551488)) (BitVec.ofNat 64 24576))) = _
      rw [hH.r12, r12_next hg]
      rfl
    rw [← h, e, r12_eq hg]
    simp
  have hlt := hB.lt
  have hge := hB.ge
  have hhi : hiV m i = BitVec.ofNat 64 (hiN m i) := by unfold hiN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hhn : hiN m i < 2 ^ 64 := (hiV m i).isLt
  have hjr : ∀ b : Bool, (cJ.eval E = b) → (b = true ↔ j + 1 ≠ hiN m i) := fun b h => by
    have e : cJ.eval E = !(BitVec.ofNat 64 (j + 1) == BitVec.ofNat 64 (hiN m i)) := by
      show (!(CmpOp.apply .eq .W64 (E.load 0 152 8) (E.load 0 144 8))) = _
      rw [h152, h144, hhi]
      rfl
    rw [← h, e]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro hne heq; exact hne (by rw [heq])
    · intro hne heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.reducePow] at this
      exact hne (by omega)
  have hsums : ∀ st' : MachineState, Bk cF m i j d0 sp bp st' →
      (∀ w < 6144, word st'.data.dmem (sp + BitVec.ofNat 64 (8 * w)) =
        if w / 32 < g + 1 then accV cF m i (j - loN m i) w ^^^ cF m j w else accV cF m i (j - loN m i) w) →
      g = 191 → Sums cF m i (j + 1 - loN m i) d0 st'.data.dmem sp := fun st' hbk hw h191 =>
    ⟨hbk.snb, hbk.sal, fun w hw' => by
      rw [hw w hw', iteT (by omega), show j + 1 - loN m i = j - loN m i + 1 by omega, acc_succ,
        show loN m i + (j - loN m i) = j by omega]⟩
  walk_leaves hp wD hwf hH.pc hm []
  · -- The next chunk.
    obtain ⟨hf, hfw, hbk, hr12, hacc⟩ := kD _ _ hm' d0k
    have hc1 := (hgr _ hc.1).mp rfl
    refine .done _ (.inl ⟨hpc', hkt st' hfw hbk, by omega, hr12, ?_,
      fun t ht => (hfw _ (by omega)).trans (hH.wt t ht),
      fun e he h hh => (hfw _ (by omega)).trans (hH.blk e he h hh), hacc⟩)
    rw [reg_of hm' h15]; exact hH.r15
  · -- The next task.
    obtain ⟨hf, hfw, hbk, hr12, hacc⟩ := kD _ _ hm' d1k
    have h191 : g = 191 := Classical.byContradiction fun hne => absurd ((hgr _ hc.2.1).mpr hne) (by decide)
    have hj1 := (hjr _ hc.1).mp rfl
    refine .done _ (.inr ⟨h191, .inl ⟨38400, bp, hpc', hbk.it, by omega, by omega, ?_, ?_, hbk.w56, hbk.w64,
      hbk.w80, hbk.w144, hsums st' hbk hacc h191, .inr ⟨rfl, hbk.bnb, hbk.bsp⟩⟩⟩)
    · rw [reg_of hm' hcx]; exact h152
    · rw [reg_of hm' h15']; exact h160
  · -- The fold's end.
    obtain ⟨hf, hfw, hbk, hr12, hacc⟩ := kD _ _ hm' d1k
    have h191 : g = 191 := Classical.byContradiction fun hne => absurd ((hgr _ hc.2.1).mpr hne) (by decide)
    have hj1 : j + 1 = hiN m i := Classical.byContradiction fun hne => absurd ((hjr _ hc.1).mpr hne) (by decide)
    refine .done _ (.inr ⟨h191, .inr ⟨38400, bp, hpc', hbk.it, ?_, hbk.w56, hbk.w64, hbk.w80, ?_,
      .inr ⟨by omega, rfl, hbk.bnb, hbk.bsp⟩⟩⟩)
    · rw [reg_of hm' h15']; exact h160
    · rw [← hj1]; exact hsums st' hbk hacc h191

end

end X86.Pilot.NC3BodyS327Xor
