module

public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Kit
public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.A.Cuts

/-!
# `tables`' phase A: the entry

The entry cut `entA` (the frame, the result, an empty region, the label regions `labsEnt`, read-only) from
`TablesPreI` (`entA_at`), and the walk to directive 8 (`aE`, after the pushes), where A's facts hold with no records
(`entA_step`).

A label region's facts (`LabOk`): data memory, not wrapping, each byte the caller's (`Mine`), off the scratch stack
and outside the result. `TablesPreI` gives them for each of `labsEnt` (`labOk_ent`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

sym_walk wEntA := run code jt cutsA entA.i entA.S

/-- **The pushes**, from `entA` to `aE`. -/
theorem entA_edge : edgeOk2 σEnt entA aE aE.rs.length wEntA.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem entA_cov : (entA.dirty ++ [(0, 0, 2064)]).all (covered σEnt [] entA aE) = true := by decide +kernel

/-- `.LCPI1172_22`'s and `.Lanon….106`'s words, and `E::ONE`'s bytes, as `labWG` has them. -/
theorem labWG_bytes :
    ((List.range 4).all fun j => (List.range 8).all fun i =>
      (wordsLE [0, 0, 8, 0])[8 * j + i]? == some (byteOf (BitVec.ofNat 64 ([0, 0, 8, 0].getD j 0)) i)) = true ∧
    ((List.range 3).all fun j => (List.range 8).all fun i =>
      (wordsLE [8, 0, 0])[8 * j + i]? == some (byteOf (BitVec.ofNat 64 ([8, 0, 0].getD j 0)) i)) = true ∧
    ((List.range 3).all fun j => (List.range 8).all fun i =>
      ([eNew 1 0 0].flatMap E.toBytes)[8 * j + i]? ==
        some (byteOf (BitVec.ofNat 64 ([1, 0, 0].getD j 0)) i)) = true := by
  decide +kernel

/-- The entry's label regions in `tablesRodataI`, by label, after the GOT slots and `E::ONE`; `KECCAK_HEAD`'s table
(region 10) apart. -/
theorem labsEnt_rod : (List.range labsEnt.length).all (fun j => decide (j < 5) || j == 7 ||
    tablesRodataI.any fun t => t.1 == (labsEnt.getD j ("", 0)).1 && decide ((labsEnt.getD j ("", 0)).2 ≤ t.2.length)) =
      true := by
  decide +kernel

theorem labsEnt_got : (List.range 4).all (fun j => labsEnt.getD j ("", 0) == (gotLabel (gotSyms.getD j ""), 8) &&
    runtimeSyms.contains (gotSyms.getD j "")) = true := by
  decide +kernel

theorem labsEnt_len : labsEnt.length = 50 := by decide +kernel

theorem labsEnt_pos : (List.range labsEnt.length).all (fun j => decide (0 < (labsEnt.getD j ("", 0)).2)) = true := by
  decide +kernel

theorem labsEnt_4 : labsEnt.getD 4 ("", 0) = (oneLabel, 24) := by decide +kernel

theorem labsEnt_7 : labsEnt.getD 7 ("", 0) = (keccakHeadLabel, 16 * (strRefs keccakHeadNames).length) := by
  decide +kernel

/-- `labWG`'s words, each 8 bytes of a literal: those of `E::ONE` (region 7), `.LCPI1172_22` (8), `.Lanon….106` (9). -/
def labWGBytes : Nat → List UInt8
  | 7 => [eNew 1 0 0].flatMap E.toBytes
  | 8 => wordsLE [0, 0, 8, 0]
  | _ => wordsLE [8, 0, 0]

theorem labWG_ok : labWG.all (fun w => w.n == 8 && (w.r == 7 || w.r == 8 || w.r == 9) && match w.v with
    | .lit v => (List.range 8).all fun i => (labWGBytes w.r)[w.off + i]? == some (byteOf (BitVec.ofNat 64 v) i)
    | _ => false) = true := by
  decide +kernel

/-- The entry's regions: the frame, the result, the empty region, the label regions. -/
theorem entA_region (g : Nat → BitVec 64) (r : Nat) {b : BitVec 64} {n : Nat}
    (h : (entA0.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 2072) ∨ (r = 1 ∧ b = g 5 ∧ n = 24) ∨ (r = 2 ∧ b = g 99 ∧ n = 0) ∨
      ∃ j < labsEnt.length, r = 3 + j ∧ b = g (18 + j) ∧ n = (labsEnt.getD j ("", 0)).2 := by
  rw [Cut.regions_get] at h
  match r, h with
  | 0, h => exact .inl (by simp [entA0, Cut2.entry, Cut.entry] at h; exact ⟨rfl, h.1.symm, h.2.symm⟩)
  | 1, h => exact .inr (.inl (by simp [entA0, Cut2.entry, Cut.entry] at h; exact ⟨rfl, h.1.symm, h.2.symm⟩))
  | 2, h => exact .inr (.inr (.inl (by simp [entA0, Cut2.entry, Cut.entry] at h; exact ⟨rfl, h.1.symm, h.2.symm⟩)))
  | j + 3, h =>
    refine .inr (.inr (.inr ?_))
    simp only [entA0, Cut2.entry, Cut.entry, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_mapIdx] at h
    obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hq
    cases hqe
    have hj : j < labsEnt.length := (List.getElem?_eq_some_iff.mp hq').1
    refine ⟨j, hj, by omega, rfl, ?_⟩
    rw [List.getD_eq_getElem?_getD, hq', Option.getD_some]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev gEnt (m0 : MachineData) : Nat → BitVec 64 := entryG m0 2064 labsEnt

theorem gEnt_lab {j : Nat} (hj : j < labsEnt.length) :
    gEnt m0 (18 + j) = (Kraken.label! (labsEnt.getD j ("", 0)).1).toBitVec := by
  unfold gEnt entryG
  rw [dite_eq_left ⟨by omega, by omega⟩, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  simp only [show 18 + j - 18 = j by omega]

theorem gEnt_99 : gEnt m0 99 = 0 := by
  unfold gEnt entryG
  rw [dite_eq_right (fun h => absurd h.2 (by rw [labsEnt_len]; omega))]
  rfl

theorem gEnt_17 : gEnt m0 17 = rspOf m0 - BitVec.ofNat 64 2064 := by
  rw [gEnt, entryG_low (by decide)]
  rfl

theorem gEnt_5 : gEnt m0 5 = reg m0 .rdi := by
  rw [gEnt, entryG_low (by decide)]
  exact fixedG_reg m0 2064 .rdi

/-- **A label region's facts**: data memory, not wrapping, each byte the caller's, off the scratch stack and
outside the result. -/
def LabOk (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m0.dmem a n ∧ NoWrap a n ∧
    ∀ i < n, Mine σ0 S m0 (a + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (a + BitVec.ofNat 64 i) ∧
      ¬InRange (reg m0 .rdi) 24 (a + BitVec.ofNat 64 i)

theorem LabOk.of_apart (hpre : TablesPreI rt S σ0 m0) {a : BitVec 64} {n : Nat} (hmap : Mapped m0.dmem a n)
    (hnw : NoWrap a n) (hap : Apart a n (rspOf m0 - BitVec.ofNat 64 S) (S + 8))
    (hown : ∀ i < n, ¬σ0.own (off a i)) (hres : Apart (reg m0 .rdi) 24 a n) : LabOk σ0 S m0 a n := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨-, -, -, ⟨hall, -⟩, -⟩ := pre_parts hpre
  have hnwR := (hall _ List.mem_cons_self).1.1
  refine ⟨hmap, hnw, fun i hi => ⟨mine_of_region hpre hmap ⟨hnw, hap⟩ hown hi, fun h => ?_, fun h => ?_⟩⟩
  · unfold scratchRet at h
    unfold Apart NoWrap at *
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega)] at h
    rw [rsp_sub hS0] at hap
    omega
  · unfold Apart NoWrap at *
    rw [inRange_iff hnwR, toNat_add_ofNat _ _ (by omega)] at h
    dsimp only at h hnwR
    omega

omit [Host] in
theorem LabOk.mono {a : BitVec 64} {n n' : Nat} (h : LabOk σ0 S m0 a n) (hn : n' ≤ n) : LabOk σ0 S m0 a n' :=
  ⟨fun i hi => h.1 i (by omega), by unfold NoWrap; have := h.2.1; unfold NoWrap at this; omega,
    fun i hi => h.2.2 i (by omega)⟩

/-- **`TablesPreI`'s facts for each of the entry's label regions.** -/
theorem labOk_ent (hpre : TablesPreI rt S σ0 m0) (j : Nat) (hj : j < labsEnt.length) :
    LabOk σ0 S m0 (Kraken.label! (labsEnt.getD j ("", 0)).1).toBitVec (labsEnt.getD j ("", 0)).2 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hT : Statement.TablesAt m0 S tablesRodataI := hpre.2.2.2.2.2.2.2.2.2.1
  have hTo : ∀ t ∈ tablesRodataI, ∀ i < t.2.length, ¬σ0.own (off (Kraken.label! t.1).toBitVec i) :=
    hpre.2.2.2.2.2.2.2.2.2.2.1
  have hAp : Statement.ApartTables (reg m0 .rdi) 24 tablesRodataI := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAk : Apart (reg m0 .rdi) 24 (Kraken.label! keccakHeadLabel).toBitVec (16 * (strRefs keccakHeadNames).length) :=
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hj50 : j < 50 := labsEnt_len ▸ hj
  by_cases hg : j < 4
  · -- a GOT slot
    have hgj := List.all_eq_true.mp labsEnt_got j (List.mem_range.mpr hg)
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hgj
    rw [hgj.1]
    have hl := hgj.2
    obtain ⟨-, -, -, ⟨hall, -⟩, -⟩ := pre_parts hpre
    have hgs := (pre_rt hpre).2.2.2.2.1
    have hgo := (pre_rt hpre).2.2.2.2.2
    have hgA := (hall _ List.mem_cons_self).2.2
    refine ⟨(hgs.1 _ hl).1.1, (hgs.1 _ hl).2.1, fun i hi => ⟨got_mine hpre hl hi, hgo _ hl i hi,
      hgA _ hl i hi⟩⟩
  by_cases h4 : j = 4
  · -- `E::ONE`
    subst h4
    rw [labsEnt_4]
    obtain ⟨hes, ⟨hnw, hap⟩, hres, hown⟩ := hpre.2.2.2.2.2.2.1 (oneLabel, eNew 1 0 0) (by simp)
    exact LabOk.of_apart hpre (esAt_mapped hes) hnw hap hown
      (apart_symm (hres _ List.mem_cons_self))
  by_cases h7 : j = 7
  · -- `KECCAK_HEAD`'s table
    subst h7
    rw [labsEnt_7]
    obtain ⟨⟨hmap, hnw, hap⟩, -, hown, -⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.1
    exact LabOk.of_apart hpre hmap hnw hap hown hAk
  · -- a table of `tablesRodataI`
    have hr := List.all_eq_true.mp labsEnt_rod j (List.mem_range.mpr hj)
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at hr
    obtain ⟨t, ht, hl, hn⟩ := hr.resolve_left fun h => h.elim (fun h' => hg (by omega)) h7
    rw [← hl]
    obtain ⟨-, hmap, hnw, hap⟩ := hT t ht
    exact (LabOk.of_apart hpre hmap hnw hap (hTo t ht) (hAp t ht)).mono hn

/-- A frame byte is on the scratch stack. -/
theorem frame_scratchRet (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {i : Nat} (hi : i < 2072) :
    scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 2064 + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have := frame_toNat hpre hS hi
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, this]
  omega

/-- **The entry's environment is well formed.** -/
theorem entA_wf (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) : (entA0.envAt k (gEnt m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨-, -, hmapR, ⟨hall, -⟩, -⟩ := pre_parts hpre
  obtain ⟨⟨hnwR, hapR⟩, -, -⟩ := hall _ List.mem_cons_self
  have hlo := rsp_sub (x := rspOf m0) (n := 2064) (by omega)
  have hmapS := (pre_rt hpre).1.2.2
  have hreg := fun r {b n} (h : (entA0.envAt k (gEnt m0) m0).regions[r]? = some (b, n)) =>
    entA_region (gEnt m0) r (b := b) (n := n) h
  have hlab : ∀ j, j < labsEnt.length → 3 + j ∈ (entA0.envAt k (gEnt m0) m0).roRegions := fun j hj => by
    show 3 + j ∈ (List.range labsEnt.length).map (3 + ·)
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  have hpos : ∀ j, j < labsEnt.length → 0 < (labsEnt.getD j ("", 0)).2 := fun j hj =>
    have h := List.all_eq_true.mp labsEnt_pos j (List.mem_range.mpr hj)
    by simpa using h
  have hL : ∀ j, j < labsEnt.length →
      LabOk σ0 S m0 (gEnt m0 (18 + j)) (labsEnt.getD j ("", 0)).2 := fun j hj => by
    rw [gEnt_lab hj]
    exact labOk_ent hpre j hj
  have hfr : (gEnt m0 17).toNat = (rspOf m0).toNat - 2064 := by rw [gEnt_17]; exact hlo
  have h99 : (gEnt m0 99).toNat = 0 := by rw [gEnt_99]; rfl
  -- a frame or result byte is not a label region's
  have hfl : ∀ j, j < labsEnt.length → Apart (gEnt m0 17) 2072 (gEnt m0 (18 + j)) (labsEnt.getD j ("", 0)).2 :=
    fun j hj => apart_of_pt (by decide) (hpos j hj) fun i hi i' hi' he =>
      ((hL j hj).2.2 i' hi').2.1 (by rw [← he, gEnt_17]; exact frame_scratchRet hpre hS hi)
  have hrl : ∀ j, j < labsEnt.length → Apart (gEnt m0 5) 24 (gEnt m0 (18 + j)) (labsEnt.getD j ("", 0)).2 :=
    fun j hj => apart_of_pt (by decide) (hpos j hj) fun i hi i' hi' he =>
      ((hL j hj).2.2 i' hi').2.2 (by rw [← he, gEnt_5]; exact inRange_add hi)
  have hfrR : Apart (gEnt m0 17) 2072 (gEnt m0 5) 24 := by
    rw [gEnt_5]
    unfold Apart at hapR ⊢
    unfold NoWrap at hnwR
    dsimp only at hapR hnwR
    rw [hfr]
    rw [rsp_sub hS0] at hapR
    omega
  refine ⟨fun r b n hb => ?_, fun r b n hb i hi => ?_, fun r r' b b' n n' hr hne hb hb' => ?_⟩
  · rcases hreg r hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨j, hj, -, rfl, rfl⟩
    · rw [hfr]; omega
    · exact hnwR
    · rw [h99]; omega
    · exact (hL j hj).2.1
  · rcases hreg r hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨j, hj, -, rfl, rfl⟩
    · have := hmapS (S - 2064 + i) (by omega)
      rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 2064 + i) =
        gEnt m0 17 + BitVec.ofNat 64 i by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
            toNat_add_ofNat _ _ (by rw [hfr]; omega), hfr]
          omega] at this
    · exact hmapR i hi
    · omega
    · exact (hL j hj).1 i hi
  · have hap : Apart b n b' n' := by
      rcases hreg r hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨j, hj, rfl, rfl, rfl⟩
      · rcases hreg r' hb' with ⟨rfl, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨j', hj', -, rfl, rfl⟩
        · exact absurd rfl hne
        · exact hfrR
        · unfold Apart; rw [h99]; omega
        · exact hfl j' hj'
      · rcases hreg r' hb' with ⟨-, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨-, rfl, rfl⟩ | ⟨j', hj', -, rfl, rfl⟩
        · exact apart_symm hfrR
        · exact absurd rfl hne
        · unfold Apart; rw [h99]; omega
        · exact hrl j' hj'
      · unfold Apart; rw [h99]; omega
      · exact absurd (hlab j hj) hr
    exact hap

/-- The base of the entry's label region `3 + j`. -/
theorem entA_base {j : Nat} (hj : j < labsEnt.length) :
    (entA0.envAt k (gEnt m0) m0).base (3 + j) = (Kraken.label! (labsEnt.getD j ("", 0)).1).toBitVec := by
  have hb : (entA0.envAt k (gEnt m0) m0).regions[3 + j]? = some (gEnt m0 (18 + j), (labsEnt.getD j ("", 0)).2) := by
    show (entA0.regions (gEnt m0))[3 + j]? = _
    rw [Cut.regions_get]
    simp only [entA0, Cut2.entry, Cut.entry, List.cons_append, List.nil_append,
      show 3 + j = j + 1 + 1 + 1 by omega, List.getElem?_cons_succ, List.getElem?_mapIdx,
      List.getElem?_eq_getElem hj, Option.map_some, List.getD_eq_getElem?_getD, Option.getD_some]
  rw [Env.base_eq hb, gEnt_lab hj]

/-- **The entry's words** hold at the entry: the GOT slots' and `labWG`'s. -/
theorem entA_words (hpre : TablesPreI rt S σ0 m0) : ∀ w ∈ lwEnt, ∀ i < w.n,
    m0.dmem.get? ((entA0.envAt k (gEnt m0) m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (entA0.envAt k (gEnt m0) m0)) i) := by
  have hT : Statement.TablesAt m0 S tablesRodataI := hpre.2.2.2.2.2.2.2.2.2.1
  intro w hw i hi
  rcases List.mem_append.mp hw with hw | hw
  · simp only [gotWords, List.mem_mapIdx] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    have hj4 : j < 4 := by simpa [gotSyms] using hj
    have hgj := List.all_eq_true.mp labsEnt_got j (List.mem_range.mpr hj4)
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hgj
    have hb := entA_base (k := k) (m0 := m0) (j := j) (by rw [labsEnt_len]; omega)
    rw [hgj.1] at hb
    show m0.dmem.get? ((entA0.envAt k (gEnt m0) m0).base (1 + 2 + j) + BitVec.ofNat 64 (0 + i)) = _
    rw [show 1 + 2 + j = 3 + j by omega, hb, Nat.zero_add]
    have hi8 : i < 8 := by simpa using hi
    have hg := GotSlots.byte (pre_rt hpre).2.2.2.2.1 hgj.2 hi8
    interval_cases j <;> exact hg
  · have hok := List.all_eq_true.mp labWG_ok w hw
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hok
    obtain ⟨⟨hn, hr⟩, hv⟩ := hok
    obtain ⟨r, off, n, v⟩ := w
    simp only at hn hr hv hi ⊢
    subst hn
    cases v with
    | lit v =>
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hv
      -- the table holding region `r`'s bytes
      have hB : BytesAt m0.dmem ((entA0.envAt k (gEnt m0) m0).base r) (labWGBytes r) := by
        rcases hr with (rfl | rfl) | rfl
        · rw [show 7 = 3 + 4 from rfl, entA_base (by rw [labsEnt_len]; omega)]
          rw [show labsEnt.getD 4 ("", 0) = (oneLabel, 24) from labsEnt_4]
          exact (hpre.2.2.2.2.2.2.1 (oneLabel, eNew 1 0 0) (by simp)).1.2
        · rw [show 8 = 3 + 5 from rfl, entA_base (by rw [labsEnt_len]; omega)]
          rw [show (labsEnt.getD 5 ("", 0)).1 = constLabel by decide +kernel]
          exact (hT (constLabel, wordsLE [0, 0, 8, 0]) (by decide +kernel)).1.1
        · rw [show 9 = 3 + 6 from rfl, entA_base (by rw [labsEnt_len]; omega)]
          rw [show (labsEnt.getD 6 ("", 0)).1 = eightLabel by decide +kernel]
          exact (hT (eightLabel, wordsLE [8, 0, 0]) (by decide +kernel)).1.1
      have hvi := hv i hi
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hvi
      rw [hB (off + i) hlt, hget]
      rfl
    | _ => simp at hv

/-- **At the entry.** -/
theorem entA_at (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) :
    AtT k S σ0 m0 entA (fun _ d => d.df = false) (gEnt m0) ⟨m0, Host.addrOf k⟩ := by
  have hpos : ∀ j, j < labsEnt.length → LabOk σ0 S m0 (gEnt m0 (18 + j)) (labsEnt.getD j ("", 0)).2 :=
    fun j hj => by rw [gEnt_lab hj]; exact labOk_ent hpre j hj
  have h := At2.entry2 (k := k) (Out := Out σ0 S m0) (H := Hp σ0 m0) (P := fun _ d => d.df = false)
    (entA_wf hpre hS) (entA_words hpre) (fun r b n hr i hi => ?_) (pre_parts hpre).2.2.2.2
  · exact ⟨h.pc, h.fixed, h.wf, h.m, h.kept.toRel, h.frame, fun r b n hb _ => h.outer r b n hb (fun h => by cases h),
      fun r hr b n hb i hi => by
        obtain rfl : r = 2 := by simpa [entA] using hr
        rcases entA_region (gEnt m0) 2 hb with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, -, rfl⟩ | ⟨j, -, h0, -⟩
        · cases h0
        · cases h0
        · omega
        · omega,
      h.p⟩
  · rcases entA_region (gEnt m0) r hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, rfl⟩ | ⟨j, hj, -, rfl, rfl⟩
    · rw [gEnt_17]; exact (frame_mine hpre hS hi).2
    · rw [gEnt_5]; exact (res_mine hpre hi).2
    · omega
    · exact ((hpos j hj).2.2 i hi).1.2

/-- **From the entry to `aE`**, after the pushes: A's facts with no records. -/
theorem entA_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, AtT k S σ0 m0 aE (AFacts rt σ0 m0 { vec := false } []) g st) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hA := entA_at (k := k) hpre hS
  have hrt0 := pre_rt hpre
  have hb0 : (entA.envAt k (gEnt m0) m0).regions[0]? = some (gEnt m0 17, 2072) := rfl
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wEntA ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hw : writesWithin wEntA.S0 [(0, 0, 2064)] = true := edgeOk2_within entA_edge
  have hs1 := hm.sameOutside_within hA.wf hw
  have hk1 : Kept m0.dmem st'.data.dmem := hm.kept_ro hA.wf
  -- the leaf writes frame bytes only
  have hsafe : ∀ a, (∃ p ∈ [(0, 0, 2064)], ∃ b sz, (entA.envAt k (gEnt m0) m0).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) → Safe σ0 a := fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => by
    rw [List.mem_singleton] at hp
    subst hp
    rw [hb0] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have hfr : (gEnt m0 17).toNat = (rspOf m0).toNat - 2064 := by rw [gEnt_17]; exact rsp_sub (by omega)
    dsimp only at h1 h2
    obtain ⟨hmn, -, hg⟩ := frame_byte hpre hS (a := a) (by omega) (by omega)
    exact ⟨hmn.not_own0, hg⟩
  have hrt : RtOk rt σ0 m0 σ0 st'.data :=
    RtOk.write (d := m0) ⟨⟨hrt0.2.1, hrt0.2.2.1, hrt0.2.2.2.2.1⟩, fun a h => .inl h, HoleKept.refl m0,
        ⟨rfl, rfl⟩⟩ hs1 hk1
      (holeKept_of_match hm hA.wf rfl) hsafe
  have hstd : Std0 aE = true := by decide +kernel
  have hr10 : aE.rs.take 10 = rsGb false := by decide +kernel
  set E0 := entA.envAt k (gEnt m0) m0 with hE0
  have hsv : ∀ j v, sv σEnt j = .var v → gOf σEnt E0 j = gEnt m0 v := fun j v h => by
    unfold gOf; rw [h]; rfl
  have g17 : gOf σEnt E0 17 = gEnt m0 17 := hsv 17 17 (by decide +kernel)
  have g22 : gOf σEnt E0 22 = gEnt m0 99 := hsv 22 99 (by decide +kernel)
  have g46 : gOf σEnt E0 46 = gEnt m0 23 := hsv 46 23 (by decide +kernel)
  have h46 : gOf σEnt E0 46 = (Kraken.label! constLabel).toBitVec := by
    rw [g46, show 23 = 18 + 5 from rfl, gEnt_lab (by rw [labsEnt_len]; omega)]
    rw [show (labsEnt.getD 5 ("", 0)).1 = constLabel by decide +kernel]
  have hbd := alignedG_ok hpre hS (c := aE) (k := k) (d := st'.data) hstd hr10 (g17.trans gEnt_17) h46
  have hcov : ∀ a, InLim E0 (entA.dirty ++ [(0, 0, 2064)]) a ∨ Hp σ0 m0 (gEnt m0) a →
      InLim (aE.envAt k (gOf σEnt E0) st'.data) aE.dirty a ∨ Hp σ0 m0 (gOf σEnt E0) a :=
    fun a h => h.elim (fun h => .inl (covered_all (fun _ _ => rfl) entA_cov h)) .inr
  have hP : AFacts rt σ0 m0 { vec := false } [] (gOf σEnt E0) st'.data := by
    refine ⟨(hm.df).trans hA.p, g22.trans gEnt_99, σ0, ⟨⟨0, 0⟩, [], []⟩, hrt, ?_, fun x hx => ?_, ?_⟩
    · simp [AShape.blocks]
    · simp [AShape.blocks] at hx
    · exact ⟨fun h => absurd h (by decide), rfl, fun i h => absurd h (by simp), fun q h => absurd h (by simp)⟩
  exact .done _ ⟨_, hA.next (B := aE) hm hpc entA_edge (fresh2_none (le_refl _)) (fun q hq => by cases hq)
    hbd hcov hP⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
