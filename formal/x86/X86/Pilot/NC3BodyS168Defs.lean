module

public import X86.Pilot.NC3BodyS93Defs
public import X86.Pilot.NC3BodyCuts
public import X86.Pilot.VecBytes

/-!
# `product::polynomial`'s pool task (`New_call_3`): `embed_run`'s precondition, the run loop's constants

`B168`: the body's precondition for the `embed_run`s and the run loop's constants: `embed_run`'s tables at their
labels, read through the body (`Rd`), apart from each other; the constants `t3` (32 bytes, 32-byte aligned), `t5`,
`t6` (16) and `t7` (8) read through the body, apart from each other; for every task of every item `T168`, its
block (12800 words) read through the body, apart from the tables.

`er_pre`: `embed_run`'s precondition at number `e` of step `z` of row `r`; `erw`: its writes as frame bytes; `bc4`:
`vbroadcasti128` of a 128-bit pair.
-/

namespace X86.Pilot.NC3BodyS168Defs

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC3Model X86.Pilot.NC3BodyModel X86.Pilot.NC3Kit
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyS93Defs

@[expose] public section

/-- `vbroadcasti128` of the pair `a`, `b`. -/
theorem bc4 (a b : BitVec 64) : VUn.apply .broadcast128 .W256 (V4 a b 0 0) = V4 a b a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro p hp
  by_cases h : p < 256
  · rw [X86.Pilot.VecBytes.broadcast128_bit .W256 _ (by simp only [AvxWidth.bits]; omega)]
    simp only [V4, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    by_cases h1 : p < 128
    · rw [Nat.mod_eq_of_lt h1]
      by_cases h3 : p < 64 <;> simp [h1, h3] <;> omega
    · rw [show p % 128 = p - 128 by omega]
      simp [h1, show p - 128 < 512 by omega, show p - 128 < 128 by omega, hp]
  · simp only [VUn.apply, vext, V4, BitVec.getLsbD_setWidth]
    rw [BitVec.getLsbD_of_ge _ _ (by simp only [AvxWidth.bits]; omega), BitVec.getLsbD_of_ge _ _ (by omega)]

/-- A position's value as a number. -/
theorem js_toNat {r z e : Nat} (hr : r < 5) (hz : z < 8) (he : e < 5) :
    (BitVec.ofNat 64 (jsN r z e)).toNat = jsN r z e := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by unfold jsN; omega)

/-- A frame pointer at `embed_run` number `e`'s offset. -/
theorem ptr_e [Labels] {E : Env} {b : BitVec 64} {sz : Nat} (h : E.regions[0]? = some (b, sz)) (a e : Nat) :
    (Sym.ptr 0 ((a : Int) + 2048 * (e : Int))).eval E = b + BitVec.ofNat 64 (a + 2048 * e) := by
  rw [show (a : Int) + 2048 * (e : Int) = ((a + 2048 * e : Nat) : Int) by omega]
  exact eval_ptr h _

variable [AllocModel] [XHostV]

/-- Task `j`'s block: 12800 words read through the body, apart from `embed_run`'s tables. -/
structure T168 (m : MachineData) (j : Nat) : Prop where
  b : Rd m (blkT m j) 102400
  bT : ∀ e ∈ EmbedRun.allTabs, Apart e.1 e.2 (blkT m j) 102400

/-- The body's part for the `embed_run`s and the run loop's constants. -/
structure B168 (m : MachineData) : Prop where
  tAt : BytesAt m.dmem EmbedRun.t0A EmbedRunModel.t0B
  tabAt : ∀ i < 16, BytesAt m.dmem (EmbedRun.tabA i) (EmbedRunModel.tabB.getD i [])
  tR : ∀ e ∈ EmbedRun.allTabs, Rd m e.1 e.2
  tAp : EmbedRun.allTabs.Pairwise fun e e' => Apart e.1 e.2 e'.1 e'.2
  al0 : EmbedRun.t0A.toNat % 32 = 0
  al15 : (EmbedRun.tabA 14).toNat % 32 = 0
  al16 : (EmbedRun.tabA 15).toNat % 32 = 0
  c3 : Rd m t3 32
  c5 : Rd m t5 16
  c6 : Rd m t6 16
  c7 : Rd m t7 8
  a35 : Apart t3 32 t5 16
  a36 : Apart t3 32 t6 16
  a37 : Apart t3 32 t7 8
  a56 : Apart t5 16 t6 16
  a57 : Apart t5 16 t7 8
  a67 : Apart t6 16 t7 8
  al3 : t3.toNat % 32 = 0
  tp : ∀ i j, sOf m ≤ i → i < eOf m → loN m i ≤ j → j < hiN m i → T168 m j

/-- **The tables kept** through the item and writes below the aligned area. -/
theorem tabs_keep {c : Cf} {m : MachineData} (hpre : Pre m) (hb : B168 m) {i : Nat} {d0 : DataMem}
    {st : MachineState} (hI : It c m i d0 st) {d : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem d X) (hX : ∀ p, X p → Lo m p) :
    BytesAt d EmbedRun.t0A EmbedRunModel.t0B ∧
      ∀ l < 16, BytesAt d (EmbedRun.tabA l) (EmbedRunModel.tabB.getD l []) := by
  have t0 : (EmbedRun.t0A, 32) ∈ EmbedRun.allTabs := List.mem_cons_self
  have tl : ∀ l < 16, (EmbedRun.tabA l, (EmbedRunModel.tabB.getD l []).length) ∈ EmbedRun.allTabs := fun l hl =>
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)
  refine ⟨fun o ho => (rdB hpre hI (hb.tR _ t0) hf hX (o := o) ?_).trans (hb.tAt o ho),
    fun l hl o ho => (rdB hpre hI (hb.tR _ (tl l hl)) hf hX (o := o) ho).trans (hb.tabAt l hl o ho)⟩
  exact Nat.lt_of_lt_of_eq ho rfl

/-- **`embed_run`'s precondition** at number `e` of step `z` of row `r`. -/
theorem er_pre {c : Cf} {m : MachineData} (hpre : Pre m) (hb : B168 m) {i j r z e : Nat} (ht : T168 m j)
    {d0 : DataMem} {st : MachineState} (hI : It c m i d0 st) {d : MachineData} {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem d.dmem X) (hX : ∀ p, X p → Lo m p) (hk : Kept m.dmem d.dmem)
    (hr : r < 5) (hz : z < 8) (he : e < 5) (hdi : d.regs.get64 .rdi = blkT m j)
    (hsi : d.regs.get64 .rsi = BitVec.ofNat 64 (jsN r z e))
    (hdx : d.regs.get64 .rdx = F m + BitVec.ofNat 64 (736 + 2048 * e))
    (hsp : rspOf d = F m + BitVec.ofNat 64 24) (hdf : d.df = false) : EmbedRun.Pre d := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hjs : jsN r z e ≤ 1592 := by unfold jsN; omega
  have hj : EmbedRun.jOf d = jsN r z e := by
    unfold EmbedRun.jOf; rw [hsi]; exact js_toNat hr hz he
  have bN := ht.b.nw
  have bK := ht.b.k
  have k0 := hpre.kNw
  unfold NoWrap at bN
  unfold NoWrap KN at k0
  unfold Apart KN at bK
  have hsl : (EmbedRun.slice d).toNat = (blkT m j).toNat + 64 * jsN r z e := by
    unfold EmbedRun.slice EmbedRun.P; rw [hdi, hj, toNat_add_ofNat _ _ (by omega)]
  have hoa : (EmbedRun.outA d).toNat = (F m).toNat + (736 + 2048 * e) := by
    unfold EmbedRun.outA; rw [hdx, f_add hpre (by omega)]
  have hsp' : (rspOf d).toNat = (F m).toNat + 24 := by rw [hsp, f_add hpre (by omega)]
  have hT : (EmbedRun.T d).toNat = (F m).toNat - 1776 := by
    unfold EmbedRun.T; rw [BitVec.toNat_sub, hsp', BitVec.toNat_ofNat]; omega
  have hmT : Mapped d.dmem (T0 m) (KN + 8) := hpre.kMap.of_kept hk
  have hmB : Mapped d.dmem (blkT m j) 102400 := ht.b.map.of_kept hk
  obtain ⟨tA, tB⟩ := tabs_keep hpre hb hI hf hX
  have tab : ∀ e ∈ EmbedRun.allTabs, Apart e.1 e.2 (EmbedRun.slice d) 512 ∧
      Apart e.1 e.2 (EmbedRun.outA d) 2048 ∧ Apart e.1 e.2 (EmbedRun.T d) 1808 := fun e he => by
    have h1 := (hb.tR e he).k
    have h2 := ht.bT e he
    unfold Apart KN at h1
    unfold Apart at h2 ⊢
    rw [hsl, hoa, hT]
    omega
  refine ⟨?_, mapped_sub hmB ?_ ?_ ?_, ?_, mapped_sub hmT ?_ ?_ ?_, ?_, ?_, mapped_sub hmT ?_ ?_ ?_, ?_, ?_, ?_, ?_,
    tA, tB, fun e he => (hb.tR e he).nw, hb.tAp, tab, hb.al0, hb.al15, hb.al16, hdf⟩
  all_goals
    try simp only [NoWrap, Apart, KN, hj, hsl, hoa, hT, hsp']
    omega_only [g1, g2, g3, g4, g5, bN, bK, k0, hjs, he]

/-- `embed_run`'s writes at number `e`, as frame bytes. -/
theorem erw {m : MachineData} (hpre : Pre m) {e : Nat} (he : e < 5) {d : MachineData}
    (hdx : d.regs.get64 .rdx = F m + BitVec.ofNat 64 (736 + 2048 * e))
    (hsp : rspOf d = F m + BitVec.ofNat 64 24) {p : BitVec 64} (h : EmbedRun.Wr d p) :
    (F m).toNat + 736 + 2048 * e ≤ p.toNat ∧ p.toNat < (F m).toNat + 736 + 2048 * e + 2048 ∨
      (F m).toNat - 1776 ≤ p.toNat ∧ p.toNat < (F m).toNat + 24 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hoa : (EmbedRun.outA d).toNat = (F m).toNat + (736 + 2048 * e) := by
    unfold EmbedRun.outA; rw [hdx, f_add hpre (by omega)]
  have hsp' : (rspOf d).toNat = (F m).toNat + 24 := by rw [hsp, f_add hpre (by omega)]
  have hT : (EmbedRun.T d).toNat = (F m).toNat - 1776 := by
    unfold EmbedRun.T; rw [BitVec.toNat_sub, hsp', BitVec.toNat_ofNat]; omega
  rcases h with h | h
  · rw [inRange_iff (by rw [hoa]; omega), hoa] at h; omega
  · rw [inRange_iff (by rw [hT]; omega), hT] at h; omega

end

end X86.Pilot.NC3BodyS168Defs
