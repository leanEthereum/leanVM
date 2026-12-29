module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegE2
import ProverAsm.Heavy

/-!
# `layout_of`, directives 636 to 710: the copies of one table's height

- `RdE`: the state with the new block at ghost 127, which holds the copies;
- `step659`, `step636`: the tests after `calloc` and `malloc`; `step638`: the copies;
- `fill_run`: from the loop's head to 710.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Model.Layout
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks Al8 mal mal_ne null_test inRegions_one inRegions_nil inRegions_append
  inRegions_perm)
open ProverAsm.Bus.X64.LayoutOf.Fn

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The copies are in the new block** at `pv`. -/
def RdE (rows : Vector Nat 6) (lb lm : Nat) (P : (Nat → BitVec 64) → DataMem → Prop) (hT : List Blk) (q : BitVec 64)
    (cT : Nat) (p : BitVec 64) (c j : Nat) (pv : BitVec 64) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  HdE rows lb lm P hT q cT p c j g d ∧ g 123 = off q (104 * j) ∧ g 127 = pv ∧
    ∀ i < wdT j, UsizeAt d (off pv (8 * i)) (kaT rows j)

end

public section

variable {rows : Vector Nat 6} {lb lm j c cT : Nat} {q p : BitVec 64} {bl hT : List Blk}
  {P : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64}

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ0 : RtState} {m0 : MachineData}
  {st : MachineState}

theorem keepF : ∀ i ∈ gsE ++ [127], keepG σF [] [] i = true := by decide

/-- The ghosts after the table is closed. -/
theorem ghostsF {i : Nat} {d : MachineData} (h : g 123 = off q (104 * j)) :
    gOf σF ((e636 j i).envAt k g d) 123 = off q (104 * j) := by
  show ((e636 j i).envAt k g d).base 8 + BitVec.ofInt 64 0 = _
  rw [show ((e636 j i).envAt k g d).base 8 = g 123 from
    Env.base_eq (env := (e636 j i).envAt k g d) (n := 104) rfl, h]
  exact BitVec.add_zero _

/-- **After `calloc`.** -/
theorem step659 (e : TailEnv Stp rt S Sc σ0 m0 k) (hP : Keeps 42 bl P)
    (htau : ∀ g d, P g d → ∀ i < 6, (g (70 + i)).toNat = kaT rows i) (hj : j < 6)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] (e636 j 659) (fun _ ↦ mal (g 127) (8 * wdT j) ++ hdB hT q cT p c bl)
      (fun g' d ↦ OpT rows lb lm P hT q cT p c j bl g' d ∧ (g' (70 + j)).toNat = 0 ∧
        (g' 127 ≠ 0 → ∀ i < wdT j, UsizeAt d (off (g' 127) (8 * i)) 0)) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ pv g', AtO (lz rt S σ0 m0) k (nbT []) [1] (e710 j)
      (fun _ ↦ [(pv, 8 * wdT j)] ++ hdB hT q cT p c bl) (RdE rows lb lm P hT q cT p c j pv) g' st1) ∨ Stp st1) st := by
  refine At2.walk e.hp hA (cuts := [710]) (jt := J) (shape2 (uG j hj)) ⟨rfl, trivial, trivial⟩ ⟨fun st1 hh ↦ ?_,
    fun st1 hh ↦ ?_, trivial⟩
  · obtain ⟨hm, hpc⟩ := holds_get hh
    exact .done _ (.inr (e.stop _ (ProverAsm.Bus.X64.LayoutOf.Body.allocStop_of hm hpc (.inr ⟨rfl,
      regs_get (yF j hj).2 (q := (.rdi, .lit 8)) (by simp)⟩))))
  have hne : g 127 ≠ 0 := fun h ↦ Bool.noConfusion ((null_test (.var 127) hh.2.1.1).mp h)
  obtain ⟨hm, hpc⟩ := holds_get hh
  rw [mal_ne hne] at hA
  refine .done _ (.inl ⟨g 127, _, edgeN (B := e710 j) (op' := []) e.ok rfl hA hm hpc (vG j hj) .rfl rfl fun σ H ↦
    ⟨opIn_nil, fun d hd ↦ ?_⟩⟩)
  obtain ⟨h1, h2, h3⟩ := H.box _ fun _ _ _ ↦ rfl
  have hd0 : Agr ([(g 127, 8 * wdT j)] ++ hdB hT q cT p c bl) st1.data.dmem d := fun a ha ↦
    hd a ha fun h ↦ (inRegions_nil h).elim
  have h123 : g 123 = off q (104 * j) := by
    obtain ⟨-, -, h, -⟩ := h1
    exact h
  have hsub : Agr [(off q (104 * j), 104)] st1.data.dmem d := fun a ha ↦ by
    refine hd0 a (inRegions_append.mpr (.inr ?_))
    refine (inRegions_append.mp (H.op_byte (?_ : InRegions (blks (nbT []) (e636 j 659) g) a))).resolve_left fun h ↦ ?_
    · show InRegions [(g 123, 104)] a
      rwa [h123]
    · obtain ⟨d0, hF, -⟩ := h1
      have hqm : (q, 104 * cT) ∈ hdB hT q cT p c bl := by simp [hdB]
      exact H.off_other (l := [(g 127, 8 * wdT j)]) (r := hdB hT q cT p c bl) .rfl h
        ⟨_, hqm, (hF.place hj (H.wrap (List.mem_append_right _ hqm))).2.2 a (inRegions_one.mp ha)⟩
  obtain ⟨h4, -⟩ := h1.close hP (Nat.le_of_lt hj) (hd0.sub fun b hb ↦ List.mem_append_right _ hb)
    (open_words hm (wdF j hj).2 hj (b := off q (104 * j)) (by
      show some (g 123, 104) = _
      rw [h123]) hsub)
  have h0 : kaT rows j = 0 := (htau g d h4.keep j hj).symm.trans h2
  refine ⟨h4.move hP (Nat.le_of_lt hj) (gOf_kg (by decide)) (fun i hi ↦ gOf_other (keepF i (List.mem_append_left _ hi)))
    fun _ _ ↦ rfl, ghostsF h123, gOf_other (keepF 127 (by decide)), fun i hi ↦ ?_⟩
  rw [h0]
  refine ProverAsm.Bus.X64.UsizeAt.of_eq (h3 hne i hi) fun x hx ↦ hd0 _ (inRegions_append.mpr (.inl
    (inRegions_one.mpr ?_)))
  show InRange (g 127) (8 * wdT j) (off (off (g 127) (8 * i)) x)
  rw [ProverAsm.Bus.X64.LayoutOf.Body.off_off]
  exact inRange_base (by omega)

/-- **After `malloc`**: the table closed, the new block open. -/
theorem step636 (e : TailEnv Stp rt S Sc σ0 m0 k) (hP : Keeps 42 bl P) (hj : j < 6)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] (e636 j 636) (fun _ ↦ mal (g 127) (8 * wdT j) ++ hdB hT q cT p c bl)
      (OpT rows lb lm P hT q cT p c j bl) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ pv g', AtO (lz rt S σ0 m0) k (nbT []) [1] (e638 j)
      (fun _ ↦ [(pv, 8 * wdT j)] ++ hdB hT q cT p c bl) (fun g d ↦ HdE rows lb lm P hT q cT p c j g d ∧
        g 123 = off q (104 * j) ∧ g 127 = pv) g' st1) ∨ Stp st1) st := by
  refine At2.walk e.hp hA (cuts := [638]) (jt := J) (shape2 (uF j hj)) ⟨rfl, trivial, trivial⟩ ⟨fun st1 hh ↦ ?_,
    fun st1 hh ↦ ?_, trivial⟩
  · obtain ⟨hm, hpc⟩ := holds_get hh
    exact .done _ (.inr (e.stop _ (ProverAsm.Bus.X64.LayoutOf.Body.allocStop_of hm hpc (.inr ⟨rfl,
      regs_get (yF j hj).1 (q := (.rdi, .lit 8)) (by simp)⟩))))
  have hne : g 127 ≠ 0 := fun h ↦ Bool.noConfusion ((null_test (.var 127) hh.2.1.1).mp h)
  obtain ⟨hm, hpc⟩ := holds_get hh
  rw [mal_ne hne] at hA
  obtain ⟨-, hw0, -, hw1⟩ := ln_succ j hj
  have g127 : gOf σF ((e636 j 636).envAt k g st.data) 127 = g 127 := gOf_other (keepF 127 (by decide))
  refine .done _ (.inl ⟨g 127, _, edgeN (B := e638 j) (op' := [(g 127, 8 * wdT j)]) e.ok rfl hA hm hpc (vF j hj) .rfl
      (by
    show [(gOf σF ((e636 j 636).envAt k g st.data) 127, 8 * wdT j)] = _
    rw [g127]) fun σ H ↦ ⟨⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩, fun d hd ↦ ?_⟩⟩)
  · obtain rfl := List.mem_singleton.mp hr
    obtain ⟨-, hw, -⟩ := H.apart.2.2 _ (H.block (b := (g 127, 8 * wdT j)) (by simp))
    exact ⟨by show 0 < 8 * wdT j; omega, hw, fun a ha ↦ ⟨_, by simp, ha⟩⟩
  have h1 := H.box _ fun _ _ _ ↦ rfl
  have hd0 : Agr (hdB hT q cT p c bl) st1.data.dmem d := fun a ha ↦
    hd a (inRegions_append.mpr (.inr ha)) fun h ↦ H.off_other (l := [(g 127, 8 * wdT j)]) (r := hdB hT q cT p c bl)
      .rfl h ha
  have h123 : g 123 = off q (104 * j) := by
    obtain ⟨-, -, h, -⟩ := h1
    exact h
  have hsub : Agr [(off q (104 * j), 104)] st1.data.dmem d := fun a ha ↦ by
    obtain ⟨d0, hF, -⟩ := h1
    have hqm : (q, 104 * cT) ∈ hdB hT q cT p c bl := by simp [hdB]
    exact hd0 a ⟨_, hqm, (hF.place hj (H.wrap (List.mem_append_right _ hqm))).2.2 a (inRegions_one.mp ha)⟩
  obtain ⟨h4, -⟩ := h1.close hP (Nat.le_of_lt hj) hd0 (open_words hm (wdF j hj).1 hj (b := off q (104 * j)) (by
      show some (g 123, 104) = _
      rw [h123]) hsub)
  exact ⟨h4.move hP (Nat.le_of_lt hj) (gOf_kg (by decide)) (fun i hi ↦ gOf_other (keepF i (List.mem_append_left _ hi)))
    fun _ _ ↦ rfl, ghostsF h123, g127⟩

/-- **The copies.** -/
theorem step638 (e : TailEnv Stp rt S Sc σ0 m0 k) (hP : Keeps 42 bl P)
    (htau : ∀ g d, P g d → ∀ i < 6, (g (70 + i)).toNat = kaT rows i) (hj : j < 6) {pv : BitVec 64}
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] (e638 j) (fun _ ↦ [(pv, 8 * wdT j)] ++ hdB hT q cT p c bl)
      (fun g d ↦ HdE rows lb lm P hT q cT p c j g d ∧ g 123 = off q (104 * j) ∧ g 127 = pv) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ ∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] (e710 j)
      (fun _ ↦ [(pv, 8 * wdT j)] ++ hdB hT q cT p c bl) (RdE rows lb lm P hT q cT p c j pv) g' st1) st := by
  refine At2.walk e.hp hA (cuts := [710]) (jt := J) (shape1 (uH j hj)) ⟨trivial, trivial⟩ ⟨fun st1 hh ↦ ?_, trivial⟩
  obtain ⟨hm, hpc⟩ := holds_get hh
  refine .done _ ⟨_, edgeN (B := e710 j) (op' := []) e.ok rfl hA hm hpc (vH j hj) .rfl rfl fun σ H ↦
    ⟨opIn_nil, fun d hd ↦ ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := H.box _ fun _ _ _ ↦ rfl
  have hd0 : Agr ([(pv, 8 * wdT j)] ++ hdB hT q cT p c bl) st1.data.dmem d := fun a ha ↦
    hd a ha fun h ↦ (inRegions_nil h).elim
  have hks : ∀ i ∈ gsE ++ [123], gOf σHe ((e638 j).envAt k g st.data) i = g i := fun i hi ↦ by
    have : ∀ i ∈ gsE ++ [123], keepG σHe [] [] i = true := by decide
    exact gOf_other (this i hi)
  refine ⟨h1.move hP (Nat.le_of_lt hj) (gOf_kg (by decide)) (fun i hi ↦ hks i (List.mem_append_left _ hi))
    (hd0.sub fun b hb ↦ List.mem_append_right _ hb), (hks 123 (by decide)).trans h2, ?_, fun i hi ↦ ?_⟩
  · show ((e638 j).envAt k g st.data).base 8 + BitVec.ofInt 64 0 = _
    rw [show ((e638 j).envAt k g st.data).base 8 = g 127 from
      Env.base_eq (env := (e638 j).envAt k g st.data) (n := 8 * wdT j) rfl, h3]
    exact BitVec.add_zero _
  · rw [← htau g _ h1.keep j hj]
    refine openWord (v := .var (70 + j)) hm (wdH j hj) (b := pv) (n := 8 * wdT j) ?_
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩) (by omega) (hd0.sub fun b hb ↦ List.mem_append_left _ hb)
    show some (g 127, 8 * wdT j) = _
    rw [h3]

/-- **From the loop's head to 710.** -/
theorem fill_run (e : TailEnv Stp rt S Sc σ0 m0 k) (hmal : MallocSpec rt Sc) (hcal : CallocSpec rt Sc)
    (hP : Keeps 42 bl P) (htau : ∀ g d, P g d → ∀ i < 6, (g (70 + i)).toNat = kaT rows i) (hj : j < 6)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] (e622 j) (fun _ ↦ hdB hT q cT p c bl)
      (fun g d ↦ HdE rows lb lm P hT q cT p c j g d ∧ g 123 = off q (104 * j)) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ pv g', AtO (lz rt S σ0 m0) k (nbT []) [1] (e710 j)
      (fun _ ↦ [(pv, 8 * wdT j)] ++ hdB hT q cT p c bl) (RdE rows lb lm P hT q cT p c j pv) g' st1) ∨ Stp st1) st := by
  obtain ⟨g1, h1⟩ := open622 e hP hj hA
  refine Eventually.bind (step622 e hmal hcal hP hj h1) fun st1 h2 ↦ ?_
  rcases h2 with ⟨g2, h2⟩ | ⟨g2, h2⟩ | h2
  · exact step659 e hP htau hj h2
  · refine Eventually.bind (step636 e hP hj h2) fun st2 h3 ↦ ?_
    rcases h3 with ⟨pv, g3, h3⟩ | h3
    · exact (step638 e hP htau hj h3).mono fun _ ⟨g4, h4⟩ ↦ .inl ⟨pv, g4, h4⟩
    · exact .done _ (.inr h3)
  · exact .done _ (.inr h2)

end

#guard_axioms fill_run

end ProverAsm.Bus.X64.LayoutOf.Tail
