module

public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Lab

/-!
# `tables`' phase A: walks that read `.LCPI1172_0` to `.LCPI1172_2`

Phase A's chain words come from `.LCPI1172_0` to `.LCPI1172_2` (regions 50 to 52 of its cuts, `vmovaps`, 32-aligned).
A walk that reads them starts from the cut with their words (`labWA`) and alignment (`alignA`) besides B's
(`withRoA`, `walkA`): they hold at every cut whose label regions are A's (`LabsA`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- A cut's label regions are A's: B's, and `.LCPI1172_0` to `.LCPI1172_2` at regions 50 to 52. -/
def LabsA (c : Cut2) : Bool :=
  LabsB c && (tablesRodataI.take 3).zipIdx.all fun q => c.labels.lookup q.1.1 == some (50 + q.2)

theorem cutA_labs {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {bl : List (Nat × Nat)} {ret : Nat} :
    LabsA (cutA i regs words bl ret) = true :=
  (by decide +kernel : LabsA (cutA 0 [] [] [] 0) = true)

/-- `.LCPI1172_0` to `.LCPI1172_2` are 32-aligned. -/
theorem lcpiA_align : ((tablesRodataI.take 3).map (·.1)).all (fun l => Statement.tableAlign l == 32) = true := by
  decide +kernel

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`labWA`'s words hold** at a cut whose label regions are A's: the function never writes them. -/
theorem labWA_known (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) (hd : DirtyG c = true) (hl : LabsA c = true) {w : Write}
    (hw : w ∈ labWA) : ∀ i < w.n, st.data.dmem.get? ((c.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (c.envAt k g st.data)) i) := by
  simp only [LabsA, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hl
  obtain ⟨-, hlj⟩ := hl
  obtain ⟨⟨t, j⟩, htj, hw⟩ := List.mem_flatMap.mp hw
  have htj' := List.mem_zipIdx_iff_getElem?.mp htj
  simp only at htj'
  have ht : t ∈ tablesRodataI := List.mem_of_mem_take (List.mem_of_getElem? htj')
  have hb := hA.m.labels _ _ (hlj (t, j) htj)
  have hT := hpre.2.2.2.2.2.2.2.2.2.1 t ht
  have hown := hpre.2.2.2.2.2.2.2.2.2.2.1 t ht
  have hbyte : ∀ p (hp : p < t.2.length),
      st.data.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 p) = some t.2[p] := fun p hp =>
    (rod_same hpre hS hA hc hd (rod_of_buf hpre hT.2 hown hp)).trans (hT.1.1 p hp)
  dsimp only at hw
  unfold tabW at hw
  by_cases h8 : t.2.length % 8 = 0
  · simp only [h8, ↓reduceIte] at hw
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
    rw [List.mem_range] at hw'
    intro i hi
    simp only at hi ⊢
    have hlen : ((t.2.drop (8 * w')).take 8).length = 8 := by simp; omega
    rw [hb, hbyte _ (by omega)]
    show _ = some (byteOf (BitVec.ofNat 64 (leNat ((t.2.drop (8 * w')).take 8))) i)
    rw [byteOf_leNat (by omega) (by omega), List.getElem_take, List.getElem_drop]
  · simp only [h8, ↓reduceIte] at hw
    obtain ⟨⟨b, i1⟩, hbi, rfl⟩ := List.mem_map.mp hw
    have hbi' := List.mem_zipIdx_iff_getElem?.mp hbi
    simp only at hbi'
    have hi1 : i1 < t.2.length := (List.getElem?_eq_some_iff.mp hbi').1
    have hb1 : t.2[i1] = b := (List.getElem?_eq_some_iff.mp hbi').2
    intro i hi
    simp only at hi ⊢
    obtain rfl : i = 0 := by omega
    rw [Nat.add_zero, hb, hbyte _ hi1, hb1]
    show _ = some (byteOf (BitVec.ofNat 64 b.toNat) 0)
    rw [byteOf_byte]

/-- **`alignA`'s facts** at a cut whose label regions are A's. -/
theorem alignA_ok (hpre : TablesPreI rt S σ0 m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 c P g st) (hl : LabsA c = true) :
    ∀ q ∈ alignA, (q.1.eval (c.envAt k g st.data)).toNat < q.2 := by
  simp only [LabsA, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hl
  obtain ⟨-, hlj⟩ := hl
  intro q hq
  simp only [alignA, List.mem_map, List.mem_range] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  have hlen : (tablesRodataI.take 3).length = 3 := by decide +kernel
  have hjl : j < (tablesRodataI.take 3).length := by omega
  have hidx : ((tablesRodataI.take 3)[j], j) ∈ (tablesRodataI.take 3).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hjl)
  have hlk := hlj _ hidx
  have hmem : (tablesRodataI.take 3)[j] ∈ tablesRodataI := List.mem_of_mem_take (List.getElem_mem hjl)
  have hal := (hpre.2.2.2.2.2.2.2.2.2.1 _ hmem).1.2
  have h32 : Statement.tableAlign (tablesRodataI.take 3)[j].1 = 32 := by
    have := List.all_eq_true.mp lcpiA_align _ (List.mem_map.mpr ⟨_, List.getElem_mem hjl, rfl⟩)
    simpa using this
  have hb : (c.envAt k g st.data).base (50 + j) = (Kraken.label! (tablesRodataI.take 3)[j].1).toBitVec :=
    hA.m.labels _ _ hlk
  show (BinOp.apply .and .W64 ((c.envAt k g st.data).base (50 + j) + BitVec.ofInt 64 0)
    (BitVec.ofNat 64 31)).toNat < 1
  rw [and31_toNat, BitVec.ofInt_ofNat, BitVec.add_zero, hb]
  rw [h32] at hal
  omega

/-- **A walk of A that reads read-only data** (`withRoA c ws`, each of `ws` one of `labWB ++ labWA` or a word
memory holds at the cut): the walk's leaves, at the cut's environment. -/
theorem walkA {cs : List Nat} (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) (hd : DirtyG c = true) (hl : LabsA c = true)
    {ws : List Write} (hws : ∀ w ∈ ws, w ∈ labWB ∨ w ∈ labWA ∨ ∀ i < w.n,
      st.data.dmem.get? ((c.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (c.envAt k g st.data)) i)) {lv : List Leaf}
    (hw : run code jt cs c.i (withRoA c ws).S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (c.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (c.envAt k g st.data) k st' → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st := by
  have hlB : LabsB c = true := by
    simp only [LabsA, Bool.and_eq_true] at hl
    exact hl.1
  exact walk_then hp hw hA.wf hret hA.pc
    { hA.m with
      bounds := fun x n h => by
        rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · exact hA.m.bounds x n h
          · exact alignB_ok hpre hA hlB (x, n) h
        · exact alignA_ok hpre hA hl (x, n) h
      known := fun w h i hi => by
        rcases List.mem_append.mp h with h | h
        · exact hA.m.known w h i hi
        · rcases hws w h with h | h | h
          · exact labW_known hpre hS hA hc hd hlB h i hi
          · exact labWA_known hpre hS hA hc hd hl h i hi
          · exact h i hi } cont

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
