module

public import ProverAsm.Bus.X64.LayoutTables.LL.W4
public import ProverAsm.Bus.X64.LayoutTables.Recs.Callee
public import ProverAsm.Bus.X64.LayoutTables.ContractBuild

/-!
# `layout_limb`: the entry state

The function's frame is 544 bytes (`Term`'s `Ctx` with `F = 544`). `LayoutLimbPre` unpacked: the result apart from the
stack (`res_off`), `missing`'s 16 bytes past the return address apart from the result (`miss_nw`), the frame's context
(`ctx`), the label regions and the result the function's to read or write (`lab_ok`, `res_mine`), `missing`'s bytes its
to read (`miss_mine`), the regions every cut has (`Std`, `std_cut`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- At a cut of `layout_limb`. -/
abbrev AtLL [Host] (k S : Nat) (σ0 : RtState) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 544 (Out 544 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)

/-- The label regions, as addresses and sizes. -/
def labRegs : List (BitVec 64 × Nat) := labs.map fun q => ((Kraken.Labels.label! q.1).toBitVec, q.2)

/-- A range the function only reads: data memory at the entry, off the stack, none of it the runtime's. -/
def LabOk (σ0 : RtState) (S : Nat) (m0 : MachineData) (r : BitVec 64 × Nat) : Prop :=
  Mapped m0.dmem r.1 r.2 ∧ OffStack m0 S r.1 r.2 ∧ ∀ i < r.2, ¬σ0.own (off r.1 i)

end

/-- A cut whose first regions are `rs0` and whose label regions are `labsAt`. -/
def Std (c : Cut2) : Bool := c.rs.take 7 == rs0 && c.labels == labsAt

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {e o miss : Option Nat} {m0 : MachineData}

/-! ## The precondition -/

theorem pre_rt (h : LayoutLimbPre rt S σ0 e o miss m0) : RtPre rt S σ0 m0 := h.1.1

theorem pre_df (h : LayoutLimbPre rt S σ0 e o miss m0) : m0.df = false := h.1.2.1

theorem pre_al (h : LayoutLimbPre rt S σ0 e o miss m0) : (rspOf m0).toNat % 16 = 8 := h.1.2.2.1

theorem pre_res (h : LayoutLimbPre rt S σ0 e o miss m0) :
    Mapped m0.dmem (reg m0 .rdi) 24 ∧ Regions σ0 m0 S [(reg m0 .rdi, 24)] :=
  ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

theorem pre_consts (h : LayoutLimbPre rt S σ0 e o miss m0) : FlushesConstsAt σ0 S [(reg m0 .rdi, 24)] m0 :=
  h.2.2.2.2.2.2.2.2

/-- The result: off the stack, none of it the runtime's, apart from the GOT slots. -/
theorem res_off (h : LayoutLimbPre rt S σ0 e o miss m0) :
    OffStack m0 S (reg m0 .rdi) 24 ∧ (∀ i < 24, ¬σ0.own (off (reg m0 .rdi) i)) ∧ GotApart (reg m0 .rdi) 24 :=
  (pre_res h).2.1 _ (List.mem_singleton_self _)

/-- `missing`'s two words: past the return address, not wrapping (RSP is 8 past a multiple of 16). -/
theorem miss_nw (h : LayoutLimbPre rt S σ0 e o miss m0) :
    NoWrap (off (rspOf m0) 8) 16 ∧ (∀ i < 16, ¬σ0.own (off (rspOf m0) (8 + i))) ∧
      Apart (off (rspOf m0) 8) 16 (reg m0 .rdi) 24 := by
  refine ⟨?_, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  have h1 := (pre_rt h).1.2.1
  have h2 := pre_al h
  unfold NoWrap
  rw [off, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide)]
  rcases Nat.lt_or_ge ((rspOf m0).toNat + 8) (2 ^ 64) with h3 | h3
  · rw [Nat.mod_eq_of_lt h3]
    omega
  · rw [show (rspOf m0).toNat + 8 = 2 ^ 64 by omega, Nat.mod_self]
    omega

/-- `missing`'s words: its tag and value, as the entry's memory holds them. -/
theorem miss_words (h : LayoutLimbPre rt S σ0 e o miss m0) :
    ∃ tag v : BitVec 64, UsizeAt m0.dmem (off (rspOf m0) 8) tag.toNat ∧ UsizeAt m0.dmem (off (rspOf m0) 16) v.toNat ∧
      OptIs tag v miss := h.2.2.2.1

/-! ## The frame's context -/

/-- **The frame's context.** -/
theorem ctx (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) : Ctx 544 S [] σ0 m0 :=
  Ctx.of_pre (pre_rt h) hS fun _ ha => (not_inRegions_nil ha).elim

/-! ## What the function only reads -/

/-- **The label regions are the function's to read.** -/
theorem lab_ok (h : LayoutLimbPre rt S σ0 e o miss m0) : ∀ r ∈ labRegs, LabOk σ0 S m0 r := by
  have hgs := (pre_rt h).2.2.2.2.1
  have hgo := (pre_rt h).2.2.2.2.2
  have hS0 := (pre_rt h).1.1
  have hS1 := (pre_rt h).1.2.1
  have hcon := pre_consts h
  have hgot : ∀ l ∈ runtimeSyms, LabOk σ0 S m0 (gotAddr l, 8) := fun l hl => by
    obtain ⟨hw, hnw, hown⟩ := hgs.1 l hl
    refine ⟨fun i hi => by rw [GotSlots.byte hgs hl hi]; rfl, ⟨hnw, ?_⟩, fun i hi ho => hown i hi (by
      rw [off] at ho; exact ho)⟩
    exact apart_of_pt (n := 8) (by decide) (by omega) fun i hi j hj he => hgo _ hl i hi (by
      rw [he]; unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj)
  intro r hr
  simp only [labRegs, labs, gotLabs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact hgot "malloc" (by simp [runtimeSyms])
  · exact hgot "free" (by simp [runtimeSyms])
  · obtain ⟨hes, hoff, -, hown⟩ := hcon.1 (oneLabel, eNew 1 0 0) (by simp)
    exact ⟨esAt_mapped hes, hoff, hown⟩
  · obtain ⟨hT, -, hown⟩ := hcon.2 flushesRodata (by simp)
    have hm : (lcpiLabel, wordsLE [0, 0, 8, 0]) ∈ flushesRodata := by decide
    obtain ⟨-, hmap, hnw, hap⟩ := hT _ hm
    have hlen : (wordsLE [0, 0, 8, 0]).length = 32 := by decide
    rw [hlen] at hmap hnw hap
    exact ⟨hmap, ⟨hnw, hap⟩, fun i hi => hown _ hm i (by rw [hlen]; exact hi)⟩

/-- A label region's byte is the function's to read. -/
theorem lab_mine (h : LayoutLimbPre rt S σ0 e o miss m0) (hC : Ctx 544 S [] σ0 m0) {r : BitVec 64 × Nat}
    (hr : r ∈ labRegs) {i : Nat} (hi : i < r.2) : Mine [] σ0 S m0 (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hmap, hoff, hown⟩ := lab_ok h r hr
  exact mine_of_region hC hmap hoff hown (fun _ _ => not_inRegions_nil) hi

/-- **The result's bytes are the function's.** -/
theorem res_mine (h : LayoutLimbPre rt S σ0 e o miss m0) (hC : Ctx 544 S [] σ0 m0) {i : Nat} (hi : i < 24) :
    Mine [] σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) :=
  mine_of_region hC (pre_res h).1 (res_off h).1 (res_off h).2.1 (fun _ _ => not_inRegions_nil) hi

/-- `missing`'s words are data memory. -/
theorem miss_mapped (h : LayoutLimbPre rt S σ0 e o miss m0) : Mapped m0.dmem (off (rspOf m0) 8) 16 := by
  obtain ⟨tag, v, ht, hv, -⟩ := miss_words h
  intro i hi
  rcases Nat.lt_or_ge i 8 with h8 | h8
  · rw [bytes_of_usizeAt ht i h8]; rfl
  · have := bytes_of_usizeAt hv (i - 8) (by omega)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (i - 8) = 8 + i by omega] at this
    rw [show off (rspOf m0) 8 + BitVec.ofNat 64 i = rspOf m0 + BitVec.ofNat 64 (8 + i) by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add], this]
    rfl

/-- **`missing`'s bytes are the function's to read**: past the return address, so on no stack the call uses. -/
theorem miss_mine (h : LayoutLimbPre rt S σ0 e o miss m0) (hC : Ctx 544 S [] σ0 m0) {i : Nat} (hi : i < 16) :
    Mine [] σ0 S m0 (off (rspOf m0) 8 + BitVec.ofNat 64 i) := by
  obtain ⟨hnw, hown, -⟩ := miss_nw h
  obtain ⟨hS0, hS1⟩ := hC.stack
  refine ⟨miss_mapped h i hi, by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hown i hi,
    fun hs => ?_, not_inRegions_nil⟩
  unfold scratchRet InRange at hs
  unfold NoWrap at hnw
  obtain ⟨hrnw, hrap⟩ := (res_off h).1
  unfold NoWrap at hrnw
  unfold Apart at hrap
  rw [rsp_sub hS0] at hrap
  have ho : (off (rspOf m0) 8).toNat = ((rspOf m0).toNat + 8) % 2 ^ 64 := by
    rw [off, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide)]
  have hb : (off (rspOf m0) 8 + BitVec.ofNat 64 i).toNat = (off (rspOf m0) 8).toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub, hb, rsp_sub hS0] at hs
  generalize hx : (off (rspOf m0) 8).toNat = x at ho hs
  rcases Nat.lt_or_ge ((rspOf m0).toNat + 8) (2 ^ 64) with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at ho
    subst ho
    rw [show 2 ^ 64 - ((rspOf m0).toNat - S) + ((rspOf m0).toNat + 8 + i) =
      (S + 8 + i) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hs
    omega
  · rw [show (rspOf m0).toNat + 8 = 2 ^ 64 by omega, Nat.mod_self] at ho
    subst ho
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hs
    omega

/-! ## The regions of a cut -/

omit [Host] in
set_option linter.deprecated false in
theorem rs_get {c : Cut2} (hc : Std c = true) {i : Nat} (hi : i < 7) : c.rs[i]? = rs0[i]? := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1, List.getElem?_take, if_pos hi]

omit [Host] in
theorem region_get {c : Cut2} (hc : Std c = true) {g : Nat → BitVec 64} {i : Nat} (hi : i < 7) :
    (c.regions g)[i]? = (rs0[i]?).map fun p => (g p.1, p.2) := by
  rw [Cut.regions_get, rs_get hc hi]

/-- **The bases of the label regions** at a cut: their labels' addresses. -/
theorem base_lab {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 c P g st) (hc : Std c = true) {j : Nat} (hj : j < 4) :
    g (18 + j) = (Kraken.Labels.label! (labs[j]'(by simp [labs, gotLabs]; omega)).1).toBitVec := by
  have hl : c.labels = labsAt := by simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
  have hlk : labsAt.lookup (labs[j]'(by simp [labs, gotLabs]; omega)).1 = some (3 + j) := by
    interval_cases j <;> rfl
  have h1 := hA.m.labels _ (3 + j) (by show c.S.labels.lookup _ = _; simp only [Cut2.S, init]; rw [hl]; exact hlk)
  rw [Env.base_eq (env := c.envAt k g st.data) (b := g (18 + j)) (n := (labs[j]'(by simp [labs, gotLabs]; omega)).2)
    (by show (c.regions g)[3 + j]? = _
        rw [region_get hc (by omega)]
        interval_cases j <;> rfl)] at h1
  exact h1

/-- The ghost of `missing`'s region at a cut: the entry's RSP plus 8. -/
def MissG (m0 : MachineData) (g : Nat → BitVec 64) : Prop := g 22 = off (rspOf m0) 8

/-- **A `Std` cut is standard**: `N = 7`, region 1 (the result) the only writable one besides the frame. -/
theorem std_cut (h : LayoutLimbPre rt S σ0 e o miss m0) (hC : Ctx 544 S [] σ0 m0)
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 c P g st) (hc : Std c = true) (h22 : MissG m0 g) :
    StdCut 544 7 [1] [] σ0 S m0 c g := by
  have hreg : ∀ r : Reg64, g r.idx = reg m0 r := fun r => hA.fixed.regs r
  refine ⟨(by rw [region_get hc (by decide), ← base17 hA]; rfl), fun i b n hi0 hi hb => ?_,
    fun i hi b n hb => ?_, fun i hi => ?_⟩
  · rw [region_get hc hi] at hb
    match i, hi0, hi with
    | 1, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [show g 5 = reg m0 .rdi from hreg .rdi]
      exact ⟨by decide, (res_off h).1.1, fun j hj => res_mine h hC hj⟩
    | 2, _, _ =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h22]
      exact ⟨by decide, (miss_nw h).1, fun j hj => miss_mine h hC hj⟩
    | j + 3, _, _ =>
      have hj : j < 4 := by omega
      have hbase := base_lab hA hc hj
      have hmem : ((Kraken.Labels.label! (labs[j]'(by simp [labs, gotLabs]; omega)).1).toBitVec,
          (labs[j]'(by simp [labs, gotLabs]; omega)).2) ∈ labRegs :=
        List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
      have hbn : b = g (18 + j) ∧ n = (labs[j]'(by simp [labs, gotLabs]; omega)).2 := by
        interval_cases j <;> simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hb <;> exact ⟨hb.1.symm, hb.2.symm⟩
      obtain ⟨rfl, rfl⟩ := hbn
      rw [hbase]
      obtain ⟨hmap, ⟨hnw, -⟩, -⟩ := lab_ok h _ hmem
      exact ⟨by interval_cases j <;> simp [labs, gotLabs], hnw, fun i hi => lab_mine h hC hmem hi⟩
  · rw [List.mem_singleton] at hi
    subst hi
    rw [region_get hc (by decide)] at hb
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [show g 5 = reg m0 .rdi from hreg .rdi]
    exact (res_off h).2.2
  · rw [List.mem_singleton] at hi
    subst hi
    decide

end

end

end ProverAsm.Bus.X64.LayoutTables.LL
