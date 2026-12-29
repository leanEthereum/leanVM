module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Facts
public import ProverAsm.Bus.X64.LayoutTables.Tables.H343

/-!
# `tables`' phase G: what the function never writes

A byte that was data memory at the entry, not the runtime's and off the stack (`Rod`: the read-only tables
`tables` reads, `JUMP_COLUMNS` and its names) is the entry's at every cut whose dirty ranges are on the frame or
on blocks the function allocated (`DirtyG`, `rod_same`): those blocks were the runtime's or not data memory at the
entry. The `&str`s of a table of names `TablesPreI` states (`StrTab`: `JUMP_COLUMNS`, `DEREF_COLUMNS`) are
therefore at every cut what `TablesPreI` has at the entry (`strs_of`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- Ranges of a cut `c`: on the frame below the return address, or within a born region. -/
def LimG (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 && decide (q.2.2 ≤ 2064)) ||
    (c.born.contains q.1 && decide (q.2.2 ≤ sizeAt c.toCut q.1))

/-- A cut's dirty ranges: on the frame below the return address, or within a born region. -/
def DirtyG (c : Cut2) : Bool := LimG c c.dirty

/-- A byte the function never writes: data memory at the entry, not the runtime's, off the stack. -/
def Rod (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- A byte of the frame or the return address is on the stack. -/
theorem frame_scr (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 2064 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **A byte the function never writes is in no range of `LimG`.** -/
theorem rod_not_lim (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) {lim : List (Nat × Nat × Nat)} (hd : LimG c lim = true)
    {d : MachineData} {a : BitVec 64} (ha : Rod σ0 S m0 a) : ¬InLim (c.envAt k g d) lim a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hm, hown, hst⟩ := ha
  have hout : ¬Out σ0 S m0 a := fun h => h.elim hown fun h => hst (by unfold scratchRet; unfold InRange at h ⊢; omega)
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  · have hq' := List.all_eq_true.mp hd q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_eq_mem] at hq'
    rcases hq' with ⟨h0, hhi⟩ | ⟨hborn, hhi⟩
    · rw [h0, frame_region hA hc, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [rsp_sub (by omega)] at h1 h2
      exact hst (frame_scr hpre hS (by omega) (by omega))
    · have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
      have hnw := hA.wf.noWrap q.1 b sz hb'
      rw [sizeAt_of hb'] at hhi
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (n := sz) (a := a) (by omega) (by omega)
      rcases hA.born q.1 hborn b sz hb' i hi with h | h
      · exact hout h
      · rw [h] at hm
        cases hm

/-- **A byte the function never writes is the entry's** at a cut whose dirty ranges are on the frame or on born
regions. -/
theorem rod_same (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) (hd : DirtyG c = true) {a : BitVec 64}
    (ha : Rod σ0 S m0 a) : st.data.dmem.get? a = m0.dmem.get? a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hm, hown, hst⟩ := ha
  have hunm : ¬Unm m0 a := fun h => by
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm
  have hout : ¬Out σ0 S m0 a := fun h => h.elim hown fun h => hst (by unfold scratchRet; unfold InRange at h ⊢; omega)
  refine hA.frame a fun h => ?_
  rcases h with h | h | h | h
  · exact rod_not_lim hpre hS hA hc hd ⟨hm, hown, hst⟩ h
  · exact h.elim hown hunm
  · exact hout h
  · exact hunm h

/-- **A byte of a leaf's frame writes**: the caller's, on the stack, apart from the GOT slots. -/
theorem frame_write (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) {d : MachineData} {a : BitVec 64}
    (ha : InLim (c.envAt k g d) [(0, 0, 2064)] a) :
    Mine σ0 S m0 a ∧ scratchRet m0 S a ∧ ∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  rw [List.mem_singleton] at hq
  subst hq
  rw [frame_region hA hc, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp only at h1 h2
  rw [rsp_sub (by omega)] at h1 h2
  obtain ⟨hm, -, hg⟩ := frame_byte hpre hS (a := a) (by omega) (by omega)
  exact ⟨hm, frame_scr hpre hS (by omega) (by omega), hg⟩

/-- **A leaf from such a cut keeps the bytes never written**, its writes on the frame or on born regions. -/
theorem rod_leaf (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) (hd : DirtyG c = true) {Sy : SState} {d' : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d') {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : LimG c lim = true) : ∀ a, Rod σ0 S m0 a → d'.dmem.get? a = m0.dmem.get? a := fun a ha =>
  (hm.sameOutside_within hA.wf hw a fun h => rod_not_lim hpre hS hA hc hl ha h).trans
    (rod_same hpre hS hA hc hd ha)

/-- The bytes of a table of `TablesAt`'s, none of them the runtime's, are never written. -/
theorem rod_of_buf (hpre : TablesPreI rt S σ0 m0) {b : BitVec 64} {n : Nat} (hbuf : Statement.BufAt m0 S b n)
    (hown : ∀ i < n, ¬σ0.own (off b i)) {i : Nat} (hi : i < n) : Rod σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hmap, hnw, hap⟩ := hbuf
  refine ⟨hmap i hi, hown i hi, fun h => ?_⟩
  unfold scratchRet at h
  unfold NoWrap at hnw
  unfold Apart Statement.stackOf at hap
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega)] at h
  rw [rsp_sub hS0] at hap
  omega

omit [Host] in
/-- Bytes that are never written, carried from the entry to a memory `d` that keeps them. -/
theorem BytesAt.rod {d : DataMem} (hd : ∀ a, Rod σ0 S m0 a → d.get? a = m0.dmem.get? a) {a : BitVec 64}
    {bs : List UInt8} (h : BytesAt m0.dmem a bs) (hr : ∀ i < bs.length, Rod σ0 S m0 (a + BitVec.ofNat 64 i)) :
    BytesAt d a bs := fun i hi => (hd _ (hr i hi)).trans (h i hi)

/-- A table of names' addresses. -/
abbrev ptrsOf [Kraken.Labels] (tn : List (Label × List UInt8)) : List (BitVec 64) :=
  tn.map fun t => (Kraken.label! t.1).toBitVec

/-- `JUMP_COLUMNS`' names' addresses. -/
abbrev jumpPtrs [Kraken.Labels] : List (BitVec 64) := ptrsOf jumpColumnNames

/-- The read-only data the column names are in: `tablesRodataI`, and `flushes_arith`'s (`ARITH_COLUMNS`' names). -/
abbrev namesRod : List (Label × List UInt8) := tablesRodataI ++ flushesArithRodata

omit [Host] in
/-- **A table of `&str`s that `TablesPreI` states** at the label `l`: its pairs `RefTableAt`'s (`tn`: each name's
label and bytes), the names' bytes `namesRod`'s, the strings `rs`. -/
def StrTab [Kraken.Labels] (σ0 : RtState) (S : Nat) (m0 : MachineData) (l : Label) (tn : List (Label × List UInt8))
    (rs : List String) : Prop :=
  RefTableAt σ0 S l (strRefs tn) m0 ∧ (∀ t ∈ tn, t ∈ namesRod) ∧
    tn.map (·.2) = rs.map (·.toUTF8.toList) ∧ tn.map (·.2.length) = rs.map (·.utf8ByteSize)

theorem jumpTab (hpre : TablesPreI rt S σ0 m0) : StrTab σ0 S m0 jumpColumnsLabel jumpColumnNames jumpColumnsRs :=
  ⟨hpre.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun t h => List.mem_append_left _ (jumpColumnNames_rs.2.1 t h), jumpColumnNames_utf8⟩

theorem derefTab (hpre : TablesPreI rt S σ0 m0) : StrTab σ0 S m0 derefColumnsLabel derefColumnNames derefColumnsRs :=
  ⟨hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun t h => List.mem_append_left _ (derefColumnNames_rs.2.1 t h), derefColumnNames_utf8⟩

theorem setTab (hpre : TablesPreI rt S σ0 m0) : StrTab σ0 S m0 setColumnsLabel setColumnNames setColumnsRs :=
  ⟨hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun t h => List.mem_append_left _ (setColumnNames_rs.2.1 t h), setColumnNames_utf8⟩

/-- **`flushes_arith`'s read-only data at the entry**, as `FlushesArithPre` has it: `ARITH_COLUMNS`' names and
`TOWER_LANES`' slices, none of them the runtime's, and the two tables of references. -/
theorem arithRod (hpre : TablesPreI rt S σ0 m0) :
    Statement.TablesAt m0 S flushesArithRodata ∧
      (∀ t ∈ flushesArithRodata, ∀ i < t.2.length, ¬ σ0.own (off (Kraken.label! t.1).toBitVec i)) ∧
      RefTableAt σ0 S arithColumnsLabel (strRefs arithColumnNames) m0 ∧
      RefTableAt σ0 S towerLanesLabel (towerLanesSlices.map fun t ↦ (t.1, t.2.length / 16)) m0 :=
  ⟨fun t ht => hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (List.mem_append_right _ ht),
    fun t ht => hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (List.mem_append_right _ ht),
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **The names' read-only data at the entry** (`namesRod`), none of it the runtime's. -/
theorem namesRod_at (hpre : TablesPreI rt S σ0 m0) : Statement.TablesAt m0 S namesRod ∧
    ∀ t ∈ namesRod, ∀ i < t.2.length, ¬σ0.own (off (Kraken.label! t.1).toBitVec i) :=
  ⟨fun t ht => (List.mem_append.mp ht).elim (hpre.2.2.2.2.2.2.2.2.2.1 t) ((arithRod hpre).1 t),
    fun t ht => (List.mem_append.mp ht).elim (hpre.2.2.2.2.2.2.2.2.2.2.1 t) ((arithRod hpre).2.1 t)⟩

omit [Host] in
/-- `ARITH_COLUMNS`' names, as `named` reads them. -/
theorem arithColumnNames_utf8 :
    arithColumnNames.map (·.2) = arithColumnsRs.map (·.toUTF8.toList) ∧
      arithColumnNames.map (·.2.length) = arithColumnsRs.map (·.utf8ByteSize) := by
  decide +kernel

theorem arithTab (hpre : TablesPreI rt S σ0 m0) : StrTab σ0 S m0 arithColumnsLabel arithColumnNames arithColumnsRs :=
  ⟨(arithRod hpre).2.2.1, fun _ h => List.mem_append_right _ (List.mem_append_left _ h), arithColumnNames_utf8⟩

theorem StrTab.length {l : Label} {tn : List (Label × List UInt8)} {rs : List String}
    (ht : StrTab σ0 S m0 l tn rs) : tn.length = rs.length := by
  simpa using congrArg List.length ht.2.2.1

/-- The `i`th name's bytes are its string's. -/
theorem StrTab.len_get {l : Label} {tn : List (Label × List UInt8)} {rs : List String}
    (ht : StrTab σ0 S m0 l tn rs) {i : Nat} (hi : i < tn.length) (hi' : i < rs.length) :
    tn[i].2.length = rs[i].utf8ByteSize := by
  have := congrArg (fun L => L[i]?) ht.2.2.2
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at this
  simpa using this

/-- **A table of `&str`s in a memory `d` that keeps the bytes never written**: as at the entry. -/
theorem strs_of (hpre : TablesPreI rt S σ0 m0) {l : Label} {tn : List (Label × List UInt8)} {rs : List String}
    (ht : StrTab σ0 S m0 l tn rs) {d : DataMem} (hd : ∀ a, Rod σ0 S m0 a → d.get? a = m0.dmem.get? a) :
    StrsAt d (Kraken.label! l).toBitVec rs (ptrsOf tn) := by
  obtain ⟨hT, hown⟩ := namesRod_at hpre
  obtain ⟨hr, hsub, hb, hn⟩ := ht
  obtain ⟨hlen, h⟩ := strsAt_ref hr hT hsub hb hn
  refine ⟨hlen, fun i hi hi' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h i hi hi'
  have hn' : (strRefs tn).length = tn.length := by simp [strRefs]
  have htab : ∀ j < 16 * tn.length, Rod σ0 S m0 ((Kraken.label! l).toBitVec + BitVec.ofNat 64 j) :=
    fun j hj => rod_of_buf hpre (hn' ▸ hr.1) (hn' ▸ hr.2.2.1) hj
  have hit : i < tn.length := by simpa using hi'
  have hw : ∀ o, o + 8 ≤ 16 * tn.length → ∀ {v : Nat},
      UsizeAt m0.dmem (off (Kraken.label! l).toBitVec o) v →
      UsizeAt d (off (Kraken.label! l).toBitVec o) v := fun o ho v hv =>
    ⟨hv.1, BytesAt.rod hd hv.2 fun j hj => by
      rw [off, addr_add]
      have hl8 : ∀ w, (LeanVM.Protocol.KeccakHash.wordBytes w).length = 8 := fun _ => rfl
      rw [hl8] at hj
      exact htab _ (by omega)⟩
  refine ⟨hw _ (by omega) h1, hw _ (by omega) h2, BytesAt.rod hd h3 fun j hj => ?_⟩
  have hm : tn[i]'hit ∈ namesRod := hsub _ (List.getElem_mem _)
  have hT' := (hT _ hm).2
  have hlenb : rs[i].toUTF8.toList.length = (tn[i]'hit).2.length := by
    have := congrArg (fun L => L[i]?) hb
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem hit, List.getElem?_eq_getElem hi] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [this]
  simp only [ptrsOf, List.getElem_map]
  exact rod_of_buf hpre hT' (hown _ hm) (by omega)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
