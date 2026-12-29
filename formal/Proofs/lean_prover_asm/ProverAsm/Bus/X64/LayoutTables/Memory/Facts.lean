module

public import ProverAsm.Bus.X64.LayoutTables.Memory.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Arith.Entry
public import ProverAsm.Bus.X64.LayoutTables.Recs.Callee

/-!
# `Flushes::memory`: the entry state

What `MemoryPre` gives, unpacked: the frame's context (`ctx`), the address and the label regions the function's
to read (`LabOk`, `regs0_ok`), the regions every cut has (`Std`, `std_cut`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Memory

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Arith (LabOk LitsOk litsW litsW_bytes lits_one one_lits)

set_option Elab.async false

@[expose] public section

/-- The label regions, as addresses and sizes. -/
def labRegs [Kraken.Labels] : List (BitVec 64 × Nat) := labs.map fun q => ((Kraken.Labels.label! q.1).toBitVec, q.2)

/-- A cut whose first regions are `rs0` and whose label regions are `labsAt`. -/
def Std (c : Cut2) : Bool := c.rs.take 6 == rs0 && c.labels == labsAt

theorem lits_gen : LitsOk [2, 0, 0] := by unfold LitsOk; decide

/-- `E::GEN`'s words. -/
theorem gen_lits [Kraken.Labels] {d : DataMem} {a : BitVec 64} (hx : EsAt d a [eGen]) {env : Env} :
    ∀ w ∈ litsW 4 [2, 0, 0], ∀ i < w.n, d.get? (a + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i) := by
  intro w hw i hi
  simp only [Arith.litsW, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, Nat.zero_add] at hw
  rcases hw with rfl | rfl | rfl <;> simp only at hi ⊢
  · exact (esAt_byte hx (j := 0 + i) (by omega)).trans (gen_bytes 0 (by decide) i hi)
  · exact (esAt_byte hx (j := 8 + i) (by omega)).trans (gen_bytes 1 (by decide) i hi)
  · exact (esAt_byte hx (j := 16 + i) (by omega)).trans (gen_bytes 2 (by decide) i hi)

/-- `E::ONE`'s words, in region 5. -/
theorem one_lits5 [Kraken.Labels] {d : DataMem} {a : BitVec 64} (hx : EsAt d a [eNew 1 0 0]) {env : Env} :
    ∀ w ∈ litsW 5 [1, 0, 0], ∀ i < w.n, d.get? (a + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i) := by
  intro w hw i hi
  simp only [Arith.litsW, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, Nat.zero_add] at hw
  rcases hw with rfl | rfl | rfl <;> simp only at hi ⊢
  · exact (esAt_byte hx (j := 0 + i) (by omega)).trans (one_bytes 0 (by decide) i hi)
  · exact (esAt_byte hx (j := 8 + i) (by omega)).trans (one_bytes 1 (by decide) i hi)
  · exact (esAt_byte hx (j := 16 + i) (by omega)).trans (one_bytes 2 (by decide) i hi)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fA : FormRs}
  {tA : Option Node} {vs : Vector FormRs 3} {tv : List (Option Node)} {m0 : MachineData}

/-- The regions the function reads or writes, from RDI, RSI and RCX. -/
abbrev rsA (m0 : MachineData) : List (BitVec 64 × Nat) := [(reg m0 .rdi, 48), (reg m0 .rsi, 24), (reg m0 .rcx, 72)]

/-- The entry's blocks: the old buffers, the address's tree and the values' trees. -/
abbrev blks0 (bP bL : Buf) (tA : Option Node) (tv : List (Option Node)) : List (BitVec 64 × Nat) :=
  bP.block 24 ++ bL.block 24 ++ (formBlocks tA ++ tv.flatMap formBlocks)

theorem pre_rt (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) : RtPre rt S σ0 m0 := h.1.1

/-- The pairwise apart regions of the precondition. -/
theorem pre_disj (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) :
    Statement.TranscriptTier.Disjoint (rsA m0 ++ Statement.TranscriptTier.stackRegion m0 S :: blks0 bP bL tA tv) :=
  h.2.2.2.2.2.2.1.2.2.2

/-- **The frame's context.** -/
theorem ctx (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hS : 208 ≤ S) : Ctx 208 S [] σ0 m0 :=
  Ctx.of_pre (pre_rt h) hS fun _ ha => (not_inRegions_nil ha).elim

/-- **A region of `rsA` is off the stack**, mapped and none of it the runtime's. -/
theorem rsA_ok (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {r : BitVec 64 × Nat} (hr : r ∈ rsA m0) :
    LabOk σ0 S m0 r := by
  obtain ⟨hrs, hno, -, hd⟩ := h.2.2.2.2.2.2.1
  have hnw : NoWrap r.1 r.2 := hd.1 r (List.mem_append_left _ hr)
  have hd2 := hd.2
  simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons] at hd2
  obtain ⟨h1, ⟨h2, ⟨h3, -⟩⟩⟩ := hd2
  have hst : Apart r.1 r.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    simp only [rsA, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h1 _ (.inr (.inr (.inl rfl)))
    · exact h2 _ (.inr (.inl rfl))
    · exact h3 _ (.inl rfl)
  refine ⟨(hrs r hr).1, ⟨hnw, hst⟩, fun i hi => hno _ ⟨r, hr, ?_⟩⟩
  unfold NoWrap at hnw
  unfold InRange off
  rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- A table of the entry's read-only data. -/
theorem tab_ok (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {t : Label × List UInt8}
    (ht : t ∈ flushesRodata) :
    Statement.TableAt m0 S t ∧ ∀ i < t.2.length, ¬σ0.own (off (Kraken.label! t.1).toBitVec i) := by
  obtain ⟨hT, -, ho⟩ := h.2.2.2.2.2.2.2.2 flushesRodata (by simp)
  exact ⟨hT t ht, ho t ht⟩

/-- **The label regions are the function's to read.** -/
theorem lab_ok (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) : ∀ r ∈ labRegs, LabOk σ0 S m0 r := by
  have hgs := (pre_rt h).2.2.2.2.1
  have hgo := (pre_rt h).2.2.2.2.2
  intro r hr
  simp only [labRegs, labs, gotLabs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · have hl : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
    obtain ⟨hw, hnw, hown⟩ := hgs.1 "malloc" hl
    have hS0 := (pre_rt h).1.1
    have hS1 := (pre_rt h).1.2.1
    show LabOk σ0 S m0 (gotAddr "malloc", 8)
    refine ⟨fun i hi => by rw [GotSlots.byte hgs hl hi]; rfl, ⟨hnw, ?_⟩, fun i hi => hown i hi⟩
    exact apart_of_pt (n := 8) (by decide) (by omega) fun i hi j hj he => hgo _ hl i hi (by
      rw [he]; unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj)
  · obtain ⟨⟨-, hmap, hnw, hap⟩, hown⟩ := tab_ok h (t := (lcpi, wordsLE [0, 0, 8, 0])) (by decide)
    exact ⟨hmap, ⟨hnw, hap⟩, hown⟩
  · obtain ⟨hes, hoff, -, hown⟩ := h.2.2.2.2.2.2.2.1 (genLabel, eGen) (by simp)
    exact ⟨esAt_mapped hes, hoff, hown⟩
  · obtain ⟨hes, hoff, -, hown⟩ := h.2.2.2.2.2.2.2.1 (oneLabel, eNew 1 0 0) (by simp)
    exact ⟨esAt_mapped hes, hoff, hown⟩

/-- The regions 1 to 5 of every cut: the address, then the label regions. -/
abbrev regs0 [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) := (reg m0 .rsi, 24) :: labRegs

theorem regs0_ok (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) : ∀ r ∈ regs0 m0, LabOk σ0 S m0 r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact rsA_ok h (by simp [rsA])
  · exact lab_ok h r hr

/-- A byte of one of the regions 1 to 5 is the function's to read. -/
theorem regs0_mine (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hC : Ctx 208 S [] σ0 m0)
    {r : BitVec 64 × Nat} (hr : r ∈ regs0 m0) {i : Nat} (hi : i < r.2) : Mine [] σ0 S m0 (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hmap, hoff, hown⟩ := regs0_ok h r hr
  exact mine_of_region hC hmap hoff hown (fun _ _ => not_inRegions_nil) hi

omit [Host] in
set_option linter.deprecated false in
theorem rs_get {c : Cut2} (hc : Std c = true) {i : Nat} (hi : i < 6) : c.rs[i]? = rs0[i]? := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1, List.getElem?_take, if_pos hi]

omit [Host] in
theorem region_get {c : Cut2} (hc : Std c = true) {g : Nat → BitVec 64} {i : Nat} (hi : i < 6) :
    (c.regions g)[i]? = (rs0[i]?).map fun p => (g p.1, p.2) := by
  rw [Cut.regions_get, rs_get hc hi]

/-- **The bases of the label regions** at a cut: their labels' addresses. -/
theorem base_lab {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 208 (Out 208 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own))
    (hc : Std c = true) {j : Nat} (hj : j < 4) :
    g (18 + j) = (Kraken.Labels.label! (labs[j]'(by simp [labs, gotLabs]; omega)).1).toBitVec := by
  have hl : c.labels = labsAt := by simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
  have hlk : labsAt.lookup (labs[j]'(by simp [labs, gotLabs]; omega)).1 = some (2 + j) := by
    interval_cases j <;> rfl
  have h1 := hA.m.labels _ (2 + j) (by show c.S.labels.lookup _ = _; simp only [Cut2.S, init]; rw [hl]; exact hlk)
  rw [Env.base_eq (env := c.envAt k g st.data) (b := g (18 + j)) (n := (labs[j]'(by simp [labs, gotLabs]; omega)).2)
    (by show (c.regions g)[2 + j]? = _
        rw [region_get hc (by omega)]
        interval_cases j <;> rfl)] at h1
  exact h1

/-- **A `Std` cut is standard**: `N = 6`, no region writable but the frame and the blocks. -/
theorem std_cut (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hC : Ctx 208 S [] σ0 m0) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 208 (Out 208 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own))
    (hc : Std c = true) :
    StdCut 208 6 [] [] σ0 S m0 c g := by
  refine ⟨(by rw [region_get hc (by decide), ← base17 hA]; rfl), fun i b n hi0 hi hb => ?_, (fun i hi => nomatch hi),
    (fun i hi => nomatch hi)⟩
  rw [region_get hc hi] at hb
  have hmem : ∀ r ∈ regs0 m0, (b, n) = r → 0 < n ∧ NoWrap b n ∧ ∀ j < n, Mine [] σ0 S m0 (b + BitVec.ofNat 64 j) :=
    fun r hr he => by
      subst he
      obtain ⟨-, ⟨hnw, -⟩, -⟩ := regs0_ok h _ hr
      refine ⟨?_, hnw, fun j hj => regs0_mine h hC hr hj⟩
      simp only [regs0, labRegs, labs, gotLabs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h' | h' | h' | h' | h' <;> cases h' <;> decide
  match i, hi0, hi with
  | 1, _, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hmem _ (List.mem_cons_self ..) (by rw [show g 4 = reg m0 .rsi from hA.fixed.regs .rsi])
  | j + 2, _, hj =>
    have hj4 : j < 4 := by omega
    have hbase := base_lab hA hc hj4
    have hbn : b = g (18 + j) ∧ n = (labs[j]'(by simp [labs, gotLabs]; omega)).2 := by
      interval_cases j <;> simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb <;> exact ⟨hb.1.symm, hb.2.symm⟩
    obtain ⟨rfl, rfl⟩ := hbn
    exact hmem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨labs[j]'(by simp [labs, gotLabs]; omega),
      List.getElem_mem _, rfl⟩)) (by rw [hbase])

end

end

end ProverAsm.Bus.X64.LayoutTables.Memory
