module

public import ProverAsm.Bus.X64.LayoutTables.Bytecode.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Memory.Frame
public import ProverAsm.Bus.X64.LayoutTables.Memory.Own

/-!
# `Flushes::bytecode`: the entry state

What `BytecodePre` gives: the frame's context (`ctxB`), the constants, the tail's arguments (`rwB_ok`), the operands
(`opsBlk`); the entry cut (`entry_at`); the regions of a cut of the first part (`regsB`) and of the second (`regsC`, the
operands' blocks given to the runtime, `σC`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Bytecode

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Memory
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs)
open ProverAsm.Bus.X64.LayoutTables.Arith (LabOk litsW litsW_bytes lits_one)

set_option Elab.async false

@[expose] public section

/-- A cut of the first part: its first regions `rs0`, its label regions `labsAt 2`. -/
def Std (c : Cut2) : Bool := c.rs.take 8 == rs0 && c.labels == labsAt 2

/-- A cut of the second part: its first regions `rs1`, its label regions `labsAt 1`. -/
def Std2 (c : Cut2) : Bool := c.rs.take 7 == rs1 && c.labels == labsAt 1

/-- The forms of a call: `constant(gpow(opcode))`, the suffix, the prefix, the row with the counter `col(count, e)`. -/
abbrev cstB (m0 : MachineData) : FormRs := constant (gpowRs (reg m0 .rcx).toNat)
abbrev sufB (m0 : MachineData) (ops : List FormRs) : List FormRs := cstB m0 :: ops
abbrev preB (m0 : MachineData) : List FormRs := [constant (eNew 4 0 0), col (reg m0 .rsi).toNat 0]
abbrev rowB (m0 : MachineData) (ops : List FormRs) (e : Nat) : List FormRs :=
  preB m0 ++ col (reg m0 .rdx).toNat e :: sufB m0 ops

/-- `RowsPost`'s arguments for `bytecode`. -/
abbrev rwB (m0 : MachineData) (bP bL : Buf) (lP lL : Nat) (ops : List FormRs) (so : FormsShape) : Rw :=
  ⟨reg m0 .rdi, bP, bL, lP, lL, rowB m0 ops 1, rowB m0 ops 0, so.blocks⟩

/-- The entry's state with the operands' blocks given to the runtime. -/
abbrev σC (σ0 : RtState) (so : FormsShape) : RtState := give σ0 so.blocks

theorem blocks_pos (so : FormsShape) : ∀ x ∈ so.blocks, 0 < x.2 := fun x hx => by
  rcases List.mem_append.mp hx with hx | hx
  · exact Tables.Buf.block_pos (by decide) hx
  · obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hx
    exact Tables.formBlocks_pos ht

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 σ : RtState} {bP bL : Buf} {lP lL : Nat}
  {ops : List FormRs} {so : FormsShape} {m0 : MachineData}

/-- The frame's context. -/
theorem ctxB (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S) : Ctx 304 S [] σ0 m0 :=
  Ctx.of_pre h.1.1 hS fun _ ha => (not_inRegions_nil ha).elim

/-- The method's arguments. -/
theorem argsB (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) :
    ArgsOk σ0 S bP bL [(reg m0 .rdi, 48), (reg m0 .r8, 24)] so.blocks m0 :=
  h.2.2.2.2.2.2.1

theorem rwB_ok (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) : (rwB m0 bP bL lP lL ops so).Ok σ0 S m0 :=
  rw_ok h.1.1 h.2.1 (argsB h) (List.Sublist.refl _) (blocks_pos so)

/-- The areas apart from the constants. -/
abbrev areasB (m0 : MachineData) (bP bL : Buf) (so : FormsShape) : List (BitVec 64 × Nat) :=
  [(reg m0 .rdi, 48), (reg m0 .r8, 24)] ++ bP.block 24 ++ bL.block 24 ++ so.blocks

/-- The constants. -/
theorem constsB (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) :
    FlushesConstsAt σ0 S (areasB m0 bP bL so) m0 :=
  h.2.2.2.2.2.2.2

/-- An operands' block: live, data memory off the stack, none of it the runtime's. -/
theorem opsBlk (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {x : BitVec 64 × Nat} (hx : x ∈ so.blocks) :
    x ∈ σ0.live ∧ LabOk σ0 S m0 x :=
  args_blk h.1.1 h.2.1 (argsB h) (List.mem_append_right _ hx)

/-- The operands' blocks are pairwise apart. -/
theorem ops_pw (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) :
    so.blocks.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
  (argsB h).2.2.2.2.sublist ((List.sublist_append_right _ _).trans ((List.sublist_cons_self _ _).trans
    (List.sublist_append_right _ _)))

/-- The operands' header is the function's to read. -/
theorem hdr_ok (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) : LabOk σ0 S m0 (reg m0 .r8, 24) :=
  args_lab (argsB h) (by simp)

/-- The constants, the operands' blocks given to the runtime. -/
theorem constsC (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) :
    FlushesConstsAt (σC σ0 so) S (areasB m0 bP bL so) m0 :=
  consts_give (constsB h) fun _ hx => ⟨List.mem_append_right _ hx, (opsBlk h hx).2.2.1.1⟩

/-- **The rows are appended from the state `σC`**, which gave the operands' blocks. -/
theorem preC (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S) :
    (rwB m0 bP bL lP lL ops so).Pre σ0 (σC σ0 so) [] := by
  have hO := rwB_ok h
  refine ⟨fun _ h => .inl h, fun _ h => h, ?_, nofun, fun p hp ho => ?_, rfl, rfl⟩
  · have h1 : σ0.live.Perm ((bP.block 24 ++ bL.block 24 ++ so.blocks) ++
        ((rwB m0 bP bL lP lL ops so).X σ0).live) := hO.perm
    have h2 : σ0.live.Perm (so.blocks ++ (σC σ0 so).live) :=
      give_live (σ0 := σ0) (count_le_of_apart (ops_pw h) (blocks_pos so) fun x hx => (opsBlk h hx).1)
    refine List.perm_iff_count.mpr fun b => ?_
    have h1 := h1.count_eq b
    have h2 := h2.count_eq b
    simp only [List.count_append, List.count_nil] at h1 h2 ⊢
    omega
  · rw [List.append_nil] at hp
    obtain ⟨x, hx, hin⟩ := hp
    have hb := hO.blk_byte (ctxB h hS) (p := p) ⟨x, List.mem_append_left _ hx, hin⟩
    rcases ho with ho | ⟨y, hy, hiy⟩
    · exact hb.1.2.1 ho
    · have hap := (List.pairwise_append.mp (List.pairwise_cons.mp hO.pw).2).2.2 x hx y hy
      exact Tables.apart_ne hap (hO.blk x (List.mem_append_left _ hx)).2.1.1 (opsBlk h hy).2.2.1.1 hin hiy

/-- The frame's context, the operands' blocks given to the runtime. -/
theorem ctxC (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S) : Ctx 304 S [] (σC σ0 so) m0 :=
  (preC h hS).ctx (rwB_ok h) (ctxB h hS)

/-! ## The label regions -/

/-- **The label regions are the function's to read**, from the constants and the GOT slots at `σ`. -/
theorem labs_ok {areas : List (BitVec 64 × Nat)} (hc : FlushesConstsAt σ S areas m0)
    (hg : ∀ l ∈ ["malloc", "free"], LabOk σ S m0 (labR (gotLabel l, 8))) : ∀ q ∈ labs, LabOk σ S m0 (labR q) := by
  intro q hq
  simp only [labs, gotLabs, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hg "malloc" (by simp)
  · exact hg "free" (by simp)
  · exact (tab_lab hc (t := (lcpi, wordsLE [0, 0, 8, 0])) (by decide)).2
  · exact gen_ok hc
  · exact one_ok hc
  · exact (tab_lab hc (t := (sepLabel, wordsLE [4, 0, 0])) (by decide)).2

/-- The label regions at the entry's state. -/
theorem labsB (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) : ∀ q ∈ labs, LabOk σ0 S m0 (labR q) :=
  labs_ok (constsB h) fun l hl => got_ok h.1.1 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp [runtimeSyms])

/-- The label regions, the operands' blocks given to the runtime. -/
theorem labsC (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) : ∀ q ∈ labs, LabOk (σC σ0 so) S m0 (labR q) :=
  labs_ok (constsC h) fun l hl => by
    have hl : l ∈ runtimeSyms := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [runtimeSyms]
    obtain ⟨h1, h2, h3⟩ := got_ok h.1.1 hl
    exact ⟨h1, h2, fun i hi ho => ho.elim (h3 i hi) fun ⟨x, hx, hin⟩ =>
      h.1.1.2.2.2.2.1.2.1 x (opsBlk h hx).1 l hl i hi hin⟩

/-! ## The entry -/

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 304 labs

/-- The label regions' bases at the entry. -/
theorem entry_base {j : Nat} (hj : j < labs.length) :
    (entry.envAt k (g0 m0) m0).base (2 + j) = (Kraken.Labels.label! labs[j].1).toBitVec := by
  have := entry_label_base (rest := [(8, 24)]) (k := k) (m0 := m0) (lw := labW 2) (ret := 15)
    (ro := [1, 2, 3, 4, 5, 6, 7]) (bd := []) (fsz := 304) hj
  rw [show 1 + [(8, 24)].length + j = 2 + j by simp] at this
  exact this

/-- **The label regions' words are their bytes at the entry.** -/
theorem labW_bytes (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) :
    ∀ w ∈ labW 2, ∀ i < w.n,
      m0.dmem.get? ((entry.envAt k (g0 m0) m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (entry.envAt k (g0 m0) m0)) i) := by
  have hc := constsB h
  have hbase : ∀ j (hj : j < labs.length), (entry.envAt k (g0 m0) m0).base (2 + j) =
      (Kraken.Labels.label! labs[j].1).toBitVec := fun j hj => entry_base hj
  intro w hw i hi
  simp only [labW, List.mem_append] at hw
  rcases hw with ((((hw | hw) | hw) | hw) | hw)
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
  · obtain ⟨hes, -⟩ := hc.1 (genLabel, eGen) (by simp)
    rw [show w.r = 2 + 3 from litsW_r hw, hbase 3 (by decide)]
    exact gen_words hes w hw i hi
  · obtain ⟨hes, -⟩ := hc.1 (oneLabel, eNew 1 0 0) (by simp)
    rw [show w.r = 2 + 4 from litsW_r hw, hbase 4 (by decide)]
    exact one_words hes w hw i hi
  · rw [show w.r = 2 + 5 from litsW_r hw, hbase 5 (by decide)]
    exact litsW_bytes (tab_lab hc (t := (sepLabel, wordsLE [4, 0, 0])) (by decide)).1.1.1
      (by unfold Arith.LitsOk; decide) w hw i hi

/-- **At the entry.** -/
theorem entry_at (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hC : Ctx 304 S [] σ0 m0) :
    AtF k 304 S σ0 m0 entry (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ :=
  entry_lab hC (by decide) (fun q hq => by
    rw [List.mem_singleton] at hq
    subst hq
    show LabOk σ0 S m0 (fixedG m0 304 Reg64.r8.idx, 24)
    rw [fixedG_reg]
    exact hdr_ok h) (labsB h) (fun i h0 h1 => by
      have h1 : i ≤ 7 := h1
      interval_cases i <;> simp) (labW_bytes h) h.1.2.1

/-! ## The regions of a cut -/

/-- **A label region of a cut** whose label regions start at region `j`. -/
theorem labs_at {j N : Nat} {rs : List (Nat × Nat)} (hrs : ∀ i < 6, rs[j + i]? = rsL[i]?) (hN : j + 6 ≤ N) {c : Cut2}
    (hc1 : c.rs.take N = rs) (hc2 : c.labels = labsAt j) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k 304 S σ0 m0 c P g st)
    (hl : ∀ q ∈ labs, LabOk σ S m0 (labR q)) : ∀ q ∈ rsL, LabOk σ S m0 (g q.1, q.2) := by
  have hr : ∀ i < 6, c.rs[j + i]? = rsL[i]? := fun i hi => by
    rw [← hrs i hi, ← hc1, List.getElem?_take, ite_eq_left (by omega)]
  have hb : ∀ {l : Label} {i q n : Nat}, (labsAt j).lookup l = some (j + i) → i < 6 → rsL[i]? = some (q, n) →
      g q = (Kraken.Labels.label! l).toBitVec := fun h1 h2 h3 =>
    lab_base hA (by rw [hc2]; exact h1) ((hr _ h2).trans h3)
  have hq : ∀ {l : Label} {i q n : Nat}, (labsAt j).lookup l = some (j + i) → i < 6 → rsL[i]? = some (q, n) →
      (l, n) ∈ labs → LabOk σ S m0 (g q, n) := fun h1 h2 h3 h4 => by
    rw [hb h1 h2 h3]
    exact hl _ h4
  intro q hq'
  simp only [rsL, List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hq (l := gotLabel "malloc") (i := 0) rfl (by decide) rfl (by decide)
  · exact hq (l := gotLabel "free") (i := 1) rfl (by decide) rfl (by decide)
  · exact hq (l := lcpi) (i := 2) rfl (by decide) rfl (by decide)
  · exact hq (l := genLabel) (i := 3) rfl (by decide) rfl (by decide)
  · exact hq (l := oneLabel) (i := 4) rfl (by decide) rfl (by decide)
  · exact hq (l := sepLabel) (i := 5) rfl (by decide) rfl (by decide)

/-- **The regions of a cut of the first part** that are not its blocks. -/
theorem regsB (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S σ0 m0 c P g st) (hc : Std c = true) : RegsOk 304 8 σ0 S m0 c g := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  refine regs_of (ctxB h hS) hA (rs1 := rs0.tail) hc.1 fun q hq => ?_
  rcases List.mem_cons.mp hq with rfl | hq
  · show LabOk σ0 S m0 (g 8, 24)
    rw [show g 8 = reg m0 .r8 from hA.fixed.regs .r8]
    exact hdr_ok h
  · exact labs_at (j := 2) (N := 8) (rs := rs0) (by decide) (by decide) hc.1 hc.2 hA (labsB h) q hq

/-- **The regions of a cut of the second part** that are not its blocks, the operands' blocks given to the runtime. -/
theorem regsC (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S σ m0 c P g st) (hc : Std2 c = true) : RegsOk 304 7 (σC σ0 so) S m0 c g := by
  simp only [Std2, Bool.and_eq_true, beq_iff_eq] at hc
  exact regs_of (ctxC h hS) hA (rs1 := rs1.tail) hc.1
    (labs_at (j := 1) (N := 7) (rs := rs1) (by decide) (by decide) hc.1 hc.2 hA (labsC h))

/-- **`.LCPI1182_0` 32-byte aligned** at a cut `c'` of the second part with the ghosts of such a cut `c`. -/
theorem lcpi_ok (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {c c' : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S σ m0 c P g st) (hc : Std2 c = true) (hc' : c'.rs[3]? = some (20, 32)) {d : MachineData} :
    ∀ q ∈ [alignFactAt 3 0 32], (q.1.eval (c'.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  simp only [Std2, Bool.and_eq_true, beq_iff_eq] at hc
  have h20 : g 20 = (Kraken.Labels.label! lcpi).toBitVec := lab_base (r := 3) (n := 32) hA (by rw [hc.2]; rfl)
    (by have : (c.rs.take 7)[3]? = rs1[3]? := by rw [hc.1]
        rw [List.getElem?_take, ite_eq_left (by decide)] at this
        exact this)
  have hal := (tab_lab (constsB h) (t := (lcpi, wordsLE [0, 0, 8, 0])) (by decide)).1.1.2
  have hb : (c'.envAt k g d).base 3 = g 20 := by
    apply Env.base_eq (n := 32)
    show (c'.regions g)[3]? = _
    rw [Cut.regions_get, hc']
    rfl
  show (BinOp.apply .and .W64 ((c'.envAt k g d).base 3 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
  rw [Tables.and31_toNat, hb, h20, BitVec.ofInt_ofNat, BitVec.add_zero]
  have : Statement.tableAlign lcpi = 32 := by decide
  rw [this] at hal
  exact Nat.lt_one_iff.mpr hal

/-- The frame's offsets `os` 16-byte aligned at a cut. -/
theorem alignB (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S) {c : Cut2}
    {g : Nat → BitVec 64} (h17 : g 17 = frB 304 m0) (hc : c.rs[0]? = some (17, 312)) {os : List Nat}
    (hos : ∀ o ∈ os, o % 16 = 8 ∧ o ≤ 304) {d : MachineData} :
    ∀ q ∈ alignAt os, (q.1.eval (c.envAt k g d)).toNat < q.2 :=
  align_ok (ctxB h hS) h.1.2.2.1 (by decide) hos (by
    rw [Cut.regions_get, hc]; show some (g 17, 312) = _; rw [h17])

end

end

end ProverAsm.Bus.X64.LayoutTables.Bytecode
