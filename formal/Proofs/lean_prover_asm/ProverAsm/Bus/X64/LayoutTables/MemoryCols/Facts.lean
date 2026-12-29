module

public import ProverAsm.Bus.X64.LayoutTables.MemoryCols.Cuts
public import ProverAsm.Bus.X64.LayoutTables.MemoryCols.W1
public import ProverAsm.Bus.X64.LayoutTables.Memory.Frame
public import ProverAsm.Bus.X64.LayoutTables.Memory.Own

/-!
# `Flushes::memory_cols`: the entry state

What `MemoryColsPre` gives: the frame's context (`ctxK`), the constants, the tail's arguments (`rwK_ok`), the columns
(`col_lab`, `col_word`); the entry cut (`entry_at`) and the edge to `s0` with the second and third column's regions
(`entry_step`); the regions of a cut (`regsK`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.MemoryCols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Memory
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs coveredP)
open ProverAsm.Bus.X64.LayoutTables.Arith (LabOk litsW litsW_bytes lits_one)
open ProverX64V3Clmul.Verifier.FlushesMemoryCols

set_option Elab.async false

@[expose] public section

/-- Limb `i`'s value. -/
def val (cs : List Nat) (i : Nat) : FormRs :=
  match cs[i]? with
  | some column => col column 0
  | none => constant 0

/-- The three values. -/
abbrev vals (cs : List Nat) : Vector FormRs 3 := Vector.ofFn fun limb : Fin 3 => val cs limb.val

theorem vals_toList (cs : List Nat) : (vals cs).toList = [val cs 0, val cs 1, val cs 2] := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < 3 := h2
  rw [Vector.getElem_toList, Vector.getElem_ofFn]
  interval_cases i <;> rfl

/-- The records of a cut: the forms `fs`, all of height `0`. -/
abbrev rK (fs : List (Nat × FormRs)) : GRecs :=
  { ts := [], cl := [], buf := false, hz := [24, 48, 72, 104, 128], fs := fs }

/-- The values built before limb `i`. -/
abbrev recs (cs : List Nat) (i : Nat) : List (Nat × FormRs) := [(104, val cs 0), (128, val cs 1)].take i

/-- A cut whose first regions are `rs0` and whose label regions are `labsAt`. -/
def Std (c : Cut2) : Bool := c.rs.take 8 == rs0 && c.labels == labsAt

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fA : FormRs}
  {tA : Option Node} {cs : List Nat} {m0 : MachineData}

/-- `RowsPost`'s arguments for `memory_cols`. -/
abbrev rwK (m0 : MachineData) (bP bL : Buf) (lP lL : Nat) (fA : FormRs) (tA : Option Node) (cs : List Nat) : Rw :=
  ⟨reg m0 .rdi, bP, bL, lP, lL, (rowOf (({} : FlushesRs).memory fA (reg m0 .rdx).toNat (vals cs))).1,
    (rowOf (({} : FlushesRs).memory fA (reg m0 .rdx).toNat (vals cs))).2, formBlocks tA⟩

/-- The frame's context. -/
theorem ctxK (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) (hS : 224 ≤ S) : Ctx 224 S [] σ0 m0 :=
  Ctx.of_pre h.1.1 hS fun _ ha => (not_inRegions_nil ha).elim

/-- The method's arguments. -/
theorem argsK (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) :
    ArgsOk σ0 S bP bL [(reg m0 .rdi, 48), (reg m0 .rsi, 24), (reg m0 .rcx, 8 * cs.length)] (formBlocks tA) m0 :=
  h.2.2.2.2.2.2.2.2.1

/-- The areas apart from the constants. -/
abbrev areasK (m0 : MachineData) (bP bL : Buf) (cs : List Nat) : List (BitVec 64 × Nat) :=
  [(reg m0 .rdi, 48), (reg m0 .rsi, 24), (reg m0 .rcx, 8 * cs.length)] ++ bP.block 24 ++ bL.block 24

/-- The constants. -/
theorem constsK (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) :
    FlushesConstsAt σ0 S (areasK m0 bP bL cs) m0 :=
  h.2.2.2.2.2.2.2.2.2

theorem rwK_ok (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) :
    (rwK m0 bP bL lP lL fA tA cs).Ok σ0 S m0 :=
  rw_ok h.1.1 h.2.1 (argsK h) (List.Sublist.refl _) fun _ hx => Tables.formBlocks_pos hx

/-! ## The columns -/

/-- The columns' number. -/
theorem cols_len (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) :
    (reg m0 .r8).toNat = cs.length ∧ 0 < cs.length ∧ cs.length ≤ 3 :=
  ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- The address of column `i`, or of the first when there is none. -/
def colA (cs : List Nat) (m0 : MachineData) (i : Nat) : BitVec 64 :=
  reg m0 .rcx + BitVec.ofNat 64 (8 * if i < cs.length then i else 0)

omit [Host] in
theorem colA_of {i : Nat} (hi : i < cs.length) : colA cs m0 i = reg m0 .rcx + BitVec.ofNat 64 (8 * i) := by
  rw [colA, ite_eq_left hi]

/-- **A column is the function's to read.** -/
theorem col_lab (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) (i : Nat) :
    LabOk σ0 S m0 (colA cs m0 i, 8) := by
  obtain ⟨-, h0, -⟩ := cols_len h
  unfold colA
  generalize hj : (if i < cs.length then i else 0) = j
  have hj : j < cs.length := by split at hj <;> omega
  obtain ⟨hmap, ⟨hnw, hap⟩, hown⟩ := args_lab (argsK h) (r := (reg m0 .rcx, 8 * cs.length)) (by simp)
  have hnw' : (reg m0 .rcx).toNat + 8 * cs.length ≤ 2 ^ 64 := hnw
  have e : (reg m0 .rcx + BitVec.ofNat 64 (8 * j)).toNat = (reg m0 .rcx).toNat + 8 * j :=
    toNat_add_ofNat _ _ (by omega)
  refine ⟨fun t ht => ?_, ⟨?_, ?_⟩, fun t ht => ?_⟩
  · have := hmap (8 * j + t) (by simp only at ht ⊢; omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · show (reg m0 .rcx + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ 2 ^ 64
    omega
  · unfold Apart at hap ⊢
    simp only at hap ⊢
    rw [e]
    omega
  · have := hown (8 * j + t) (by simp only at ht ⊢; omega)
    rwa [off, BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- The first column is the function's to read. -/
theorem col0_lab (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) : LabOk σ0 S m0 (reg m0 .rcx, 8) := by
  have e : colA cs m0 0 = reg m0 .rcx := by
    rw [colA_of (cols_len h).2.1]
    simp
  rw [← e]
  exact col_lab h 0

/-- Column `i`'s word. -/
theorem col_word (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) {i : Nat} (hi : i < cs.length) :
    word m0.dmem (colA cs m0 i) = BitVec.ofNat 64 cs[i] ∧ cs[i] < 2 ^ 64 := by
  rw [colA_of hi]
  exact ⟨word_of_usizeAt (h.2.2.2.2.1 i hi), (h.2.2.2.2.1 i hi).1⟩

/-- **The ghosts of the columns**: the second and third column's addresses, the slice's. -/
def PC (cs : List Nat) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 22 = colA cs m0 1 ∧ g 23 = colA cs m0 2 ∧ g 24 = reg m0 .rcx

/-! ## The entry -/

/-- **The label regions are the function's to read.** -/
theorem lab_ok (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) : ∀ q ∈ labs, LabOk σ0 S m0 (labR q) := by
  have hc := constsK h
  intro q hq
  simp only [labs, gotLabs, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact got_ok h.1.1 (by simp [runtimeSyms])
  · exact got_ok h.1.1 (by simp [runtimeSyms])
  · exact (tab_lab hc (t := (lcpi, wordsLE [0, 0, 8, 0])) (by decide)).2
  · exact one_ok hc

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 224 labs

/-- The label regions' bases at the entry. -/
theorem entry_base {j : Nat} (hj : j < labs.length) :
    (entry.envAt k (g0 m0) m0).base (2 + j) = (Kraken.Labels.label! labs[j].1).toBitVec := by
  have := entry_label_base (rest := [(2, 8)]) (k := k) (m0 := m0) (lw := labW) (ret := 0) (ro := [1, 2, 3, 4, 5])
    (bd := []) (fsz := 224) hj
  rw [show 1 + [(2, 8)].length + j = 2 + j by simp] at this
  exact this

/-- **The label regions' words are their bytes at the entry.** -/
theorem labW_bytes (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) :
    ∀ w ∈ labW, ∀ i < w.n,
      m0.dmem.get? ((entry.envAt k (g0 m0) m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (entry.envAt k (g0 m0) m0)) i) := by
  have hc := constsK h
  have hbase : ∀ j (hj : j < labs.length), (entry.envAt k (g0 m0) m0).base (2 + j) =
      (Kraken.Labels.label! labs[j].1).toBitVec := fun j hj => entry_base hj
  intro w hw i hi
  simp only [labW, List.mem_append] at hw
  rcases hw with ((hw | hw) | hw)
  · simp only [gotWords, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simp only at hi ⊢
      rw [hbase 0 (by decide), Nat.zero_add]
      exact GotSlots.byte h.1.1.2.2.2.2.1 (by simp [runtimeSyms]) hi
    · simp only at hi ⊢
      rw [hbase 1 (by decide), Nat.zero_add]
      exact GotSlots.byte h.1.1.2.2.2.2.1 (by simp [runtimeSyms]) hi
  · rw [show w.r = 2 + 2 from litsW_r hw, hbase 2 (by decide)]
    exact litsW_bytes (tab_lab hc (t := (lcpi, wordsLE [0, 0, 8, 0])) (by decide)).1.1.1 lits_one w hw i hi
  · obtain ⟨hes, -⟩ := hc.1 (oneLabel, eNew 1 0 0) (by simp)
    rw [show w.r = 2 + 3 from litsW_r hw, hbase 3 (by decide)]
    exact one_words hes w hw i hi

/-- **At the entry.** -/
theorem entry_at (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) (hC : Ctx 224 S [] σ0 m0) :
    AtF k 224 S σ0 m0 entry (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ :=
  entry_lab hC (by decide) (fun q hq => by
    rw [List.mem_singleton] at hq
    subst hq
    show LabOk σ0 S m0 (fixedG m0 224 Reg64.rcx.idx, 8)
    rw [fixedG_reg]
    exact col0_lab h) (lab_ok h) (fun i h0 h1 => by
      have h1 : i ≤ 5 := h1
      interval_cases i <;> simp) (labW_bytes h) h.1.2.1

/-! ## The regions of a cut -/

/-- The regions of a cut that are not its blocks are the function's to read, but the frame. -/
theorem labs_at (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 224 S σ0 m0 c P g st) (hc : Std c = true) (hg : PC cs m0 g) :
    ∀ q ∈ rs0.tail, LabOk σ0 S m0 (g q.1, q.2) := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  have hr : ∀ i < 8, c.rs[i]? = rs0[i]? := fun i hi => by rw [← hc.1, List.getElem?_take, ite_eq_left hi]
  have hl := lab_ok h
  have hb : ∀ {l : Label} {r q n : Nat}, labsAt.lookup l = some r → r < 8 → rs0[r]? = some (q, n) →
      g q = (Kraken.Labels.label! l).toBitVec := fun h1 h2 h3 =>
    lab_base hA (by rw [hc.2]; exact h1) ((hr _ h2).trans h3)
  intro q hq
  simp only [rs0, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show LabOk σ0 S m0 (g 2, 8)
    rw [show g 2 = reg m0 .rcx from hA.fixed.regs .rcx]
    exact col0_lab h
  · show LabOk σ0 S m0 (g 18, 8)
    rw [hb (l := gotLabel "malloc") (r := 2) (n := 8) rfl (by decide) rfl]
    exact hl (gotLabel "malloc", 8) (by decide)
  · show LabOk σ0 S m0 (g 19, 8)
    rw [hb (l := gotLabel "free") (r := 3) (n := 8) rfl (by decide) rfl]
    exact hl (gotLabel "free", 8) (by decide)
  · show LabOk σ0 S m0 (g 20, 32)
    rw [hb (l := lcpi) (r := 4) (n := 32) rfl (by decide) rfl]
    exact hl (lcpi, 32) (by decide)
  · show LabOk σ0 S m0 (g 21, 24)
    rw [hb (l := oneLabel) (r := 5) (n := 24) rfl (by decide) rfl]
    exact hl (oneLabel, 24) (by decide)
  · show LabOk σ0 S m0 (g 22, 8)
    rw [hg.1]
    exact col_lab h 1
  · show LabOk σ0 S m0 (g 23, 8)
    rw [hg.2.1]
    exact col_lab h 2

/-- **The regions of a `Std` cut** that are not its blocks. -/
theorem regsK (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) (hS : 224 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 224 S σ0 m0 c P g st) (hc : Std c = true) (hg : PC cs m0 g) : RegsOk 224 8 σ0 S m0 c g :=
  regs_of (ctxK h hS) hA (rs1 := rs0.tail) (by
    simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1) (labs_at h hA hc hg)

/-- **`.LCPI1194_0` 32-byte aligned** at a cut `c'` with the ghosts of a cut `c`. -/
theorem lcpi_al (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) {c c' : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 224 S σ0 m0 c P g st) (hc : Std c = true) (hc' : c'.rs[4]? = some (20, 32)) {d : MachineData} :
    ∀ q ∈ [alignFactAt 4 0 32], (q.1.eval (c'.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  have h20 : g 20 = (Kraken.Labels.label! lcpi).toBitVec := lab_base (r := 4) (n := 32) hA (by rw [hc.2]; rfl)
    (by have : (c.rs.take 8)[4]? = rs0[4]? := by rw [hc.1]
        rw [List.getElem?_take, ite_eq_left (by decide)] at this
        exact this)
  have hal := (tab_lab (constsK h) (t := (lcpi, wordsLE [0, 0, 8, 0])) (by decide)).1.1.2
  have hb : (c'.envAt k g d).base 4 = g 20 := by
    apply Env.base_eq (n := 32)
    show (c'.regions g)[4]? = _
    rw [Cut.regions_get, hc']
    rfl
  show (BinOp.apply .and .W64 ((c'.envAt k g d).base 4 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
  rw [Tables.and31_toNat, hb, h20, BitVec.ofInt_ofNat, BitVec.add_zero]
  have : Statement.tableAlign lcpi = 32 := by decide
  rw [this] at hal
  exact Nat.lt_one_iff.mpr hal

/-! ## To `s0` -/

/-- The columns' addresses that the entry's leaf computes. -/
theorem entry_cols (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 224 S σ0 m0 entry P g st) : PC cs m0 (gOf σS0 (entry.envAt k g st.data)) := by
  obtain ⟨hl, h0, h3⟩ := cols_len h
  have h2 : (entry.envAt k g st.data).vars 2 = reg m0 .rcx := hA.fixed.regs .rcx
  have h8 : (entry.envAt k g st.data).vars 8 = reg m0 .r8 := hA.fixed.regs .r8
  have hadd : ∀ n : Nat, BinOp.apply .add .W64 (BitVec.ofNat 64 n) (reg m0 .rcx) =
      reg m0 .rcx + BitVec.ofNat 64 n := fun n => by
    simp [BinOp.apply, low, ext, BitVec.add_comm]
  refine ⟨?_, ?_, ?_⟩
  · show (if CmpOp.apply .ult .W64 ((entry.envAt k g st.data).vars 8) (BitVec.ofNat 64 2) = true then
      (entry.envAt k g st.data).vars 2 else
        BinOp.apply .add .W64 (BitVec.ofNat 64 8) ((entry.envAt k g st.data).vars 2)) = _
    have hu : CmpOp.apply .ult .W64 (reg m0 .r8) (BitVec.ofNat 64 2) = decide (cs.length < 2) := by
      rw [← hl]
      simp [CmpOp.apply, low, BitVec.ult]
    rw [h2, h8, hadd, hu, colA]
    rcases Nat.lt_or_ge 1 cs.length with h1 | h1
    · rw [ite_eq_left h1, ite_eq_right (by simp; omega)]
    · rw [ite_eq_left (show decide (cs.length < 2) = true by simp; omega),
        ite_eq_right (show ¬1 < cs.length by omega)]
      simp
  · show (if CmpOp.apply .eq .W64 ((entry.envAt k g st.data).vars 8) (BitVec.ofNat 64 3) = true then
      BinOp.apply .add .W64 (BitVec.ofNat 64 16) ((entry.envAt k g st.data).vars 2) else
        (entry.envAt k g st.data).vars 2) = _
    have he : (reg m0 .r8 = BitVec.ofNat 64 3) ↔ 2 < cs.length := by
      rw [← BitVec.toNat_inj, hl, BitVec.toNat_ofNat]
      omega
    rw [h2, h8, hadd, eq64, colA]
    rcases Nat.lt_or_ge 2 cs.length with h1 | h1
    · rw [ite_eq_left h1, ite_eq_left (beq_iff_eq.mpr (he.mpr h1))]
    · have hb : ¬(reg m0 .r8 == BitVec.ofNat 64 3) = true := fun hb => absurd (he.mp (beq_iff_eq.mp hb)) (by omega)
      rw [ite_eq_right (show ¬2 < cs.length by omega), ite_eq_right hb]
      simp
  · show (Sym.ptr 1 0).eval (entry.envAt k g st.data) = _
    show (entry.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (b := g 2) (n := 8) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    exact hA.fixed.regs .rcx

/-- **To `s0`** after the entry's leaf: the second and third column are new regions. -/
theorem to_s0 (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) (hS : 224 ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : AtF k 224 S σ0 m0 entry (Held rt σ0 m0 224 (fun _ => True) (rK []) []) g st)
    (hstd : RegsOk 224 6 σ0 S m0 entry g) (hm : Match (entry.envAt k g st.data) wEntry.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + s0.i)) : AtF k 224 S σ0 m0 s0 (Held rt σ0 m0 224 (PC cs m0) (rK []) [])
      (gOf σS0 (entry.envAt k g st.data)) st' := by
  have hC := ctxK h hS
  have hg := entry_cols h hA
  have hbl : BlkIn 6 entry g [] := blkIn_none (by decide) rfl
  have hF : Held rt σ0 m0 224 (fun _ => True) (rK []) [] g st'.data :=
    Held.leaf hC hA hA.p hstd hbl hm entry_within (by decide) rfl nofun
  have hk : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrs : ∀ g', s0.regions g' = [(g' 17, 232), (g' 2, 8), (g' 18, 8), (g' 19, 8), (g' 20, 32), (g' 21, 24),
      (g' 22, 8), (g' 23, 8)] := fun _ => rfl
  have h17 : gOf σS0 (entry.envAt k g st.data) 17 = frB 224 m0 := by
    have h1 : gOf σS0 (entry.envAt k g st.data) 17 = g 17 := rfl
    exact h1.trans (base17 hA)
  refine hA.next (p := 6) (lim := [(0, 0, 224)]) hm hpc entry_edge (fun r hr b n hb => ?_) nofun nofun
    (fun a ha => ha.elim (fun ha => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide) ha)) .inr)
    ⟨hF.1, hg, hF.2.2⟩
  -- a new region is a column
  obtain ⟨i, rfl, rfl⟩ : ∃ i, b = colA cs m0 i ∧ n = 8 := by
    have := regions_lt (B := s0.toCut) hb
    have hl : s0.rs.length = 8 := rfl
    rw [hrs] at hb
    obtain rfl | rfl : r = 6 ∨ r = 7 := by omega
    all_goals
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
    exacts [⟨1, hg.1, rfl⟩, ⟨2, hg.2.1, rfl⟩]
  obtain ⟨hmap, hoff, hown⟩ := col_lab h i
  have hmine : ∀ j < 8, Mine [] σ0 S m0 (colA cs m0 i + BitVec.ofNat 64 j) := fun j hj =>
    mine_of_region hC hmap hoff hown (fun _ _ => not_inRegions_nil) hj
  refine ⟨fun j hj => hk.getRt (hmine j hj).2.1 (hmine j hj).1, hoff.1, fun r2 b2 n2 hne hb2 hro => ?_,
    fun _ j hj => (hmine j hj).not_out hC, fun hb => nomatch hb⟩
  have hr7 : r < 8 := regions_lt (B := s0.toCut) hb
  have hr2 : r2 = 0 := by
    have : r2 < 8 := regions_lt (B := s0.toCut) hb2
    have hin : ∀ j < 8, 0 < j → j ∈ s0.ro := by decide
    rcases hro with hro | hro
    · exact absurd (hin r hr7 (by omega)) hro
    · rcases Nat.eq_zero_or_pos r2 with h0 | h0
      · exact h0
      · exact absurd (hin r2 this h0) hro
  subst hr2
  rw [hrs, h17] at hb2
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
  obtain ⟨rfl, rfl⟩ := hb2
  exact apart_frame hC (F := 224) hoff.2

/-- **The arguments saved**, from the entry to `s0`. -/
theorem entry_step (hp : Placed code k) (h : MemoryColsPre rt S H σ0 bP bL lP lL fA tA cs m0) (hS : 224 ≤ S) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 224 S σ0 m0 s0
      (Held rt σ0 m0 224 (PC cs m0) (rK (recs cs 0)) []) g' st') ⟨m0, Host.addrOf k⟩ := by
  have hC := ctxK h hS
  have hA := (entry_at (k := k) h hC).reP (held_entry (F := 224) (hz := [24, 48, 72, 104, 128]) (P := fun _ => True)
    (g := g0 m0) h.1.1 h.1.2.1 trivial)
  have hstd : RegsOk 224 6 σ0 S m0 entry (g0 m0) := ⟨rfl, fun i b n h0 hi _ hb j hj => by
    rcases entry_reg (labs := labs) (rest := [(2, 8)]) (σ0 := σ0) (S := S) (by decide) (fun q hq => by
        rw [List.mem_singleton] at hq
        subst hq
        show LabOk σ0 S m0 (fixedG m0 224 Reg64.rcx.idx, 8)
        rw [fixedG_reg]
        exact col0_lab h) (lab_ok h) hb with ⟨rfl, -⟩ | ⟨-, -, h1, h2, h3⟩
    · exact absurd h0 (Nat.lt_irrefl 0)
    · exact mine_of_region hC h1 h2 h3 (fun _ _ => not_inRegions_nil) hj⟩
  exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, to_s0 h hS hA hstd hm hpc⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.MemoryCols
