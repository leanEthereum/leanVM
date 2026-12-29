module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cols

/-!
# `tables`' phase B: the label regions' words, and walks that read them

B's cuts carry no words of their label regions. A walk that reads read-only data starts from the cut with the words
it reads, a part of `labWB`, and `alignB`'s alignment (`withRo`): they hold at every cut whose label regions are B's
(`LabsB`), for the function never writes those bytes (`labW_known`, `alignB_ok`; `walkB` runs such a walk).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## Little-endian words -/

theorem leNat_lt : ∀ L : List UInt8, leNat L < 256 ^ L.length
  | [] => by decide
  | b :: L => by
    have h1 := leNat_lt L
    have h2 : b.toNat < 256 := b.toBitVec.isLt
    show b.toNat + 256 * leNat L < 256 ^ (L.length + 1)
    rw [Nat.pow_succ]
    omega

theorem ofNat_leNat : ∀ (L : List UInt8) (i : Nat) (hi : i < L.length), UInt8.ofNat (leNat L / 256 ^ i) = L[i]
  | b :: L, 0, _ => by
    have h2 : b.toNat < 256 := b.toBitVec.isLt
    apply UInt8.toNat_inj.mp
    show (UInt8.ofNat ((b.toNat + 256 * leNat L) / 1)).toNat = b.toNat
    rw [UInt8.toNat_ofNat']
    omega
  | b :: L, i + 1, hi => by
    have h2 : b.toNat < 256 := b.toBitVec.isLt
    have hi' : i < L.length := by simp at hi; omega
    show UInt8.ofNat ((b.toNat + 256 * leNat L) / 256 ^ (i + 1)) = L[i]
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ i) 256, ← Nat.div_div_eq_div_mul,
      show (b.toNat + 256 * leNat L) / 256 = leNat L by omega]
    exact ofNat_leNat L i hi'

/-- **Byte `i` of a word of at most 8 bytes `L`, little-endian**, is `L[i]`. -/
theorem byteOf_leNat {L : List UInt8} (hL : L.length ≤ 8) {i : Nat} (hi : i < L.length) :
    byteOf (BitVec.ofNat 64 (leNat L)) i = L[i] := by
  have h := leNat_lt L
  have : 256 ^ L.length ≤ 2 ^ 64 :=
    calc 256 ^ L.length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hL
      _ = 2 ^ 64 := by decide
  unfold byteOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.pow_mul]
  exact ofNat_leNat L i hi

theorem byteOf_byte (b : UInt8) : byteOf (BitVec.ofNat 64 b.toNat) 0 = b := by
  have h2 : b.toNat < 256 := b.toBitVec.isLt
  apply UInt8.toNat_inj.mp
  unfold byteOf
  rw [UInt8.toNat_ofNat', BitVec.toNat_ofNat]
  omega

/-! ## The label regions' words -/

/-- `.LCPI1172_3` to `.LCPI1172_21` are 32-aligned. -/
theorem lcpiB_align : (lcpiB.map (·.1)).all (fun l => Statement.tableAlign l == 32) = true := by
  rw [lcpiB_labels]
  decide +kernel

/-- A cut's label regions are B's: `KECCAK_HEAD`'s table region 10, `bytesB`'s tables from 11 on. -/
def LabsB (c : Cut2) : Bool :=
  c.labels.lookup keccakHeadLabel == some 10 && bytesB.zipIdx.all fun q => c.labels.lookup q.1.1 == some (11 + q.2)

theorem cutB_labs {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {bl : List (Nat × Nat)} {ret : Nat} :
    LabsB (cutB i regs words bl ret) = true :=
  (by decide +kernel : LabsB (cutB 0 [] [] [] 0) = true)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The label regions' words hold** at a cut whose label regions are B's: the function never writes them. -/
theorem labW_known (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) (hd : DirtyG c = true) (hl : LabsB c = true) {w : Write}
    (hw : w ∈ labWB) : ∀ i < w.n, st.data.dmem.get? ((c.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (c.envAt k g st.data)) i) := by
  simp only [LabsB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hl
  obtain ⟨hl0, hlj⟩ := hl
  have hbase : ∀ l r, c.labels.lookup l = some r → (c.envAt k g st.data).base r = (Kraken.label! l).toBitVec :=
    fun l r h => hA.m.labels l r h
  rcases List.mem_append.mp hw with hw | hw
  · -- `KECCAK_HEAD`'s pairs: a name's address, its length
    obtain ⟨⟨t, i0⟩, hti, hw⟩ := List.mem_flatMap.mp hw
    have hti' := List.mem_zipIdx_iff_getElem?.mp hti
    simp only at hti'
    have hi0 : i0 < keccakHeadNames.length := (List.getElem?_eq_some_iff.mp hti').1
    have ht : keccakHeadNames[i0] = t := (List.getElem?_eq_some_iff.mp hti').2
    have hR := hpre.2.2.2.2.2.2.2.2.2.2.2.1
    have hlen : (strRefs keccakHeadNames).length = keccakHeadNames.length := List.length_map _
    obtain ⟨hu0, hu8⟩ := hR.2.2.2 i0 (by rw [hlen]; exact hi0)
    have hr : (strRefs keccakHeadNames)[i0]'(by rw [hlen]; exact hi0) = (t.1, t.2.length) := by
      simp only [strRefs, List.getElem_map, ht]
    rw [hr] at hu0 hu8
    have hb := hbase _ _ hl0
    have hrod : ∀ o < 16, st.data.dmem.get? ((Kraken.label! keccakHeadLabel).toBitVec + BitVec.ofNat 64 (16 * i0 + o)) =
        m0.dmem.get? ((Kraken.label! keccakHeadLabel).toBitVec + BitVec.ofNat 64 (16 * i0 + o)) := fun o ho =>
      rod_same hpre hS hA hc hd (rod_of_buf hpre (hlen ▸ hR.1) (hlen ▸ hR.2.2.1) (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> intro i hi <;> simp only at hi ⊢ <;> rw [hb]
    · rw [hrod i (by omega), ← addr_add]
      have := bytes_of_usizeAt hu0 i hi
      rw [off] at this
      rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rfl
    · rw [show 16 * i0 + 8 + i = 16 * i0 + (8 + i) by omega, hrod (8 + i) (by omega),
        show 16 * i0 + (8 + i) = 16 * i0 + 8 + i by omega, ← addr_add]
      have := bytes_of_usizeAt hu8 i hi
      rw [off] at this
      rw [this]
      rfl
  · -- a table's bytes
    obtain ⟨⟨t, j⟩, htj, hw⟩ := List.mem_flatMap.mp hw
    have htj' := List.mem_zipIdx_iff_getElem?.mp htj
    simp only at htj'
    have ht : t ∈ bytesB := List.mem_of_getElem? htj'
    have hb := hbase _ _ (hlj (t, j) htj)
    have hrod' := bytesB_sub t ht
    have hT := hpre.2.2.2.2.2.2.2.2.2.1 t hrod'
    have hown := hpre.2.2.2.2.2.2.2.2.2.2.1 t hrod'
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
      rw [Nat.add_zero]
      rw [hb, hbyte _ hi1, hb1]
      show _ = some (byteOf (BitVec.ofNat 64 b.toNat) 0)
      rw [byteOf_byte]

/-- **`alignB`'s facts** at a cut whose label regions are B's: `.LCPI1172_3` to `.LCPI1172_21` 32-aligned. -/
theorem alignB_ok (hpre : TablesPreI rt S σ0 m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 c P g st) (hl : LabsB c = true) :
    ∀ q ∈ alignB, (q.1.eval (c.envAt k g st.data)).toNat < q.2 := by
  simp only [LabsB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hl
  intro q hq
  simp only [alignB, List.mem_map, List.mem_range] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  have hlen : lcpiB.length = 19 := by simpa using congrArg List.length lcpiB_labels
  have hjl : j < lcpiB.length := by omega
  have hmem : lcpiB[j] ∈ bytesB := by
    simp only [bytesB, List.mem_append]
    exact .inl (.inl (.inr (List.getElem_mem _)))
  have hidx : (lcpiB[j], 18 + j) ∈ bytesB.zipIdx := by
    have h18 : keccakHeadNames.length = 18 := rfl
    apply List.mem_zipIdx_iff_getElem?.mpr
    show (keccakHeadNames ++ (lcpiB ++ (valueAtRodata ++ [(outputWindowsLabel, outputWindowsBytes)])))[18 + j]? = _
    rw [List.getElem?_append_right (by omega), h18, Nat.add_sub_cancel_left, List.getElem?_append_left hjl,
      List.getElem?_eq_getElem hjl]
  have hlk : c.labels.lookup lcpiB[j].1 = some (11 + (18 + j)) := hl.2 _ hidx
  have hal := (hpre.2.2.2.2.2.2.2.2.2.1 _ (bytesB_sub _ hmem)).1.2
  have h32 : Statement.tableAlign lcpiB[j].1 = 32 := by
    have := List.all_eq_true.mp lcpiB_align _ (List.mem_map.mpr ⟨_, List.getElem_mem hjl, rfl⟩)
    simpa using this
  have hb := hA.m.labels _ _ hlk
  show (BinOp.apply .and .W64 ((c.envAt k g st.data).base (29 + j) + BitVec.ofInt 64 0)
    (BitVec.ofNat 64 31)).toNat < 1
  rw [and31_toNat, BitVec.ofInt_ofNat, BitVec.add_zero, show 29 + j = 11 + (18 + j) by omega, hb]
  rw [h32] at hal
  omega

/-- **A walk of B that reads read-only data** (`withRo c ws`, `ws` a part of `labWB`): the walk's leaves, at the
cut's environment. -/
theorem walkB {cs : List Nat} (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) (hd : DirtyG c = true) (hl : LabsB c = true)
    {ws : List Write} (hws : ∀ w ∈ ws, w ∈ labWB) {lv : List Leaf} (hw : run code jt cs c.i (withRo c ws).S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (c.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (c.envAt k g st.data) k st' → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st :=
  walk_then hp hw hA.wf hret hA.pc
    { hA.m with
      bounds := fun x n h => (List.mem_append.mp h).elim (hA.m.bounds x n) (alignB_ok hpre hA hl (x, n))
      known := fun w h i hi => (List.mem_append.mp h).elim (fun h => hA.m.known w h i hi)
        fun h => labW_known hpre hS hA hc hd hl (hws w h) i hi } cont

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
