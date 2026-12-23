module

public import ProverAsm.Layout.FillJob.Jump.Spec
public import ProverAsm.Layout.FillJob.Jump.Walks
public import ProverAsm.Layout.FillJob.Block.Next
public import ProverAsm.Layout.FillJob.Lookups
public import ProverAsm.Runtime.LibcWitness.OnceCall

/-!
# `JUMP`'s row loop: what its steps share

The row loop's cuts (`cR`, the cells' `cC`s, the lookups' `cG`, `cZ`, `cT`, `cM`, `cI`) keep the regions 0 to 12 and
the dirty ranges `dirtyAll`; a load cut adds its 8 loaded bytes as region 13 (and 14), new at each edge (`pOf` at
most 13). This module gives what each of their edges asks beyond its walk and its edge check:

- `reads_same`: a byte the claims read, off `TABLES`, holds the start's at every cut;
- `leaf_frame`: a leaf writing only in the frame above the return slot keeps the bytes outside the frame and
  the runtime (`Common`);
- `fresh_reads`, `fresh_born`: a new 8-byte region of bytes the claims read, or of a `TABLES` buffer's word;
- `row_next`: `At2.next` for an edge between two of the loop's cuts, given the new regions, aliases, bounds and
  facts.
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables
open ProverAsm.Contract.Layout.FillJobJump (code frameSize bufOff FrameAt)

@[expose] public section

/-- The start's facts a step uses: `FillBlockPre` with some `d0`, at least 8 bytes of stack. -/
structure Start [Kraken.Labels] (J : Job) : Prop where
  pre : ∃ d0, FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a d0 J.σ0 J.lines J.t J.m0
  s8 : 8 ≤ J.S

section
variable [Host] {k : Nat} {J : Job}

/-- The claims' reads: the environment's regions, the read-only data and the bytes `reads`. -/
abbrev Rd (J : Job) [Kraken.Labels] (p : BitVec 64) : Prop :=
  InRegions (fillEnvRegions .jump J.y ++ fillRodata) p ∨ J.a.reads p

theorem Rd.fillReads {p : BitVec 64} (h : Rd J p) : FillReads .jump J.y J.a p := h.elim .inl fun h => .inr (.inl h)

theorem Rd.not_t56 (hJ : Start J) {p : BitVec 64} (h : Rd J p) : ¬ T56 p := by
  obtain ⟨d0, hpre⟩ := hJ.pre
  exact hpre.2.1.2.2.2.2.2.2.2.2.2.2.2.1 p h

theorem Rd.isSome (hJ : Start J) {p : BitVec 64} (h : Rd J p) : (J.m0.dmem.get? p).isSome := by
  obtain ⟨d0, hpre⟩ := hJ.pre
  exact FillInv.isSome hpre.2.1 h.fillReads

theorem Rd.not_out (hJ : Start J) {p : BitVec 64} (h : Rd J p) : ¬ J.Out p := by
  obtain ⟨d0, hpre⟩ := hJ.pre
  exact not_outB_of_fillReads hpre h.fillReads

theorem Rd.not_frame (hJ : Start J) {p : BitVec 64} (h : Rd J p) : ¬ InFrameB J.m0 frameSize p := by
  obtain ⟨d0, hpre⟩ := hJ.pre
  exact fun hf => not_fillJ_of_frame hpre hJ.s8 hf (fillJ_of_reads h.fillReads)

theorem Start.frame_noWrap (hJ : Start J) : NoWrap (Fragment.fragBase J.m0) (frameSize + 8) := by
  obtain ⟨d0, hpre⟩ := hJ.pre
  exact Block.frame_noWrap hpre.2.2.2.2.1 hJ.s8 hpre.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Start.t56_noWrap (hJ : Start J) : NoWrap (addrOf gPowTablesLabel) 56 := by
  obtain ⟨d0, hpre⟩ := hJ.pre
  exact hpre.2.1.2.2.2.2.2.2.2.2.1.1.2.1

/-- A cut of the row loop: the frame and `TABLES` its regions 0 and 5, its dirty ranges `dirtyAll`. -/
structure RowCut (c : Cut2) : Prop where
  r0 : c.rs[0]? = some (17, frameSize + 8)
  r5 : c.rs[5]? = some (22, 56)
  dirty : c.dirty = dirtyAll
  ro0 : 0 ∉ c.ro
  ro5 : 5 ∉ c.ro

/-- **A byte the claims read holds the start's** at a cut of the row loop. -/
theorem reads_same (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st)
    (h22 : g 22 = addrOf gPowTablesLabel) {p : BitVec 64} (hp : Rd J p) :
    st.data.dmem.get? p = J.m0.dmem.get? p := by
  refine hA.frame p fun h => ?_
  rcases h with h | h | h | h
  · rcases dirty_cases hA hc.r0 hc.r5 hc.dirty h22 hJ.frame_noWrap hJ.t56_noWrap h with hf | hT
    · exact hp.not_frame hJ hf
    · exact hp.not_t56 hJ hT
  · exact h
  · exact hp.not_out hJ h
  · have hs := hp.isSome hJ
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hs
    cases hs

/-- **A byte of a region but the frame and `TABLES`**, not born and data memory at the start: the start's. -/
theorem reg_same {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) {r : Nat} {b : BitVec 64}
    {n : Nat} (hr : (c.regions g)[r]? = some (b, n)) (h0 : r ≠ 0) (h5 : r ≠ 5) (hnb : r ∉ c.born) {i : Nat}
    (hi : i < n) (hm0 : (J.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome) :
    st.data.dmem.get? (b + BitVec.ofNat 64 i) = J.m0.dmem.get? (b + BitVec.ofNat 64 i) := by
  refine hA.frame _ fun h => ?_
  have hnw := hA.wf.noWrap r b n hr
  have hp : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
  rcases h with h | h | h | h
  · rw [hc.dirty] at h
    obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := h
    simp only [dirtyAll, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have hr0 : (c.regions g)[0]? = some (g 17, frameSize + 8) := by
        rw [Cut.regions_get, hc.r0, Option.map_some]
      have hb0 : (c.regions g)[0]? = some (b', sz) := hb'
      rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb0
      obtain ⟨rfl, rfl⟩ := hb0
      have hd := hA.wf.disjointOf 0 r _ b _ n hc.ro0 (Ne.symm h0) hr0 hr
      simp only [frameSize] at h1 h2 hd
      rw [hp] at h1 h2
      omega
    · have hr5 : (c.regions g)[5]? = some (g 22, 56) := by
        rw [Cut.regions_get, hc.r5, Option.map_some]
      have hb5 : (c.regions g)[5]? = some (b', sz) := hb'
      rw [hr5, Option.some.injEq, Prod.mk.injEq] at hb5
      obtain ⟨rfl, rfl⟩ := hb5
      have hd := hA.wf.disjointOf 5 r _ b _ n hc.ro5 (Ne.symm h5) hr5 hr
      simp only at h1 h2
      rw [hp] at h1 h2
      omega
  · exact h
  · exact hA.outer r b n hr hnb i hi h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hm0
    cases hm0

/-- The `n` bytes from `b` are bytes the claims read: at a cut, the start's. -/
theorem bytes_same (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st)
    (h22 : g 22 = addrOf gPowTablesLabel) {b : BitVec 64} {bs : List UInt8} (hb : BytesAt J.m0.dmem b bs)
    (hr : ∀ i < bs.length, Rd J (b + BitVec.ofNat 64 i)) : BytesAt st.data.dmem b bs := fun i hi =>
  (reads_same hJ hc hA h22 (hr i hi)).trans (hb i hi)

/-- The frame proper, from RSP: `frameSize` bytes. -/
abbrev Fr (J : Job) (p : BitVec 64) : Prop := InRange (rspOf J.m0) frameSize p

/-- **A leaf writing only in the frame from RSP below `hi - 8`** (region 0's `[8, hi)`): every other byte as at the
cut. -/
theorem leaf_out (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) {hi : Nat} (hhi : hi ≤ frameSize + 8)
    (hw : writesWithin Sy [(0, 8, hi)] = true) :
    SameOutside st.data.dmem st'.data.dmem (InRange (rspOf J.m0) (hi - 8)) := by
  obtain ⟨d0, hpre⟩ := hJ.pre
  have hr0 := Fragment.region0 hA hc.r0 st.data
  have hS := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfb := Fragment.fragBase_toNat (m := J.m0) (by have := hS.1; have := hJ.s8; omega)
  refine (hm.sameOutside_within hA.wf hw).mono fun p h => ?_
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [inRange_iff (by unfold NoWrap at hnw; omega)]
  simp only at h1 h2
  rw [hfb] at h1 h2
  have := hS.1
  have := hJ.s8
  omega

/-- **A byte the claims read after a leaf** in the frame: the start's. -/
theorem rd_leaf (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 8, frameSize + 8)] = true)
    (h22 : g 22 = addrOf gPowTablesLabel) {p : BitVec 64} (hp : Rd J p) :
    st'.data.dmem.get? p = J.m0.dmem.get? p := by
  refine (leaf_out hJ hc hA hm le_rfl hw p fun h => hp.not_frame hJ ?_).trans (reads_same hJ hc hA h22 hp)
  obtain ⟨d0, hpre⟩ := hJ.pre
  have hS := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfb := Fragment.fragBase_toNat (m := J.m0) (by have := hS.1; have := hJ.s8; omega)
  have hfnw := hJ.frame_noWrap
  unfold InFrameB
  rw [show frameSize + 8 - 8 = frameSize from rfl, inRange_iff hnw] at h
  unfold NoWrap at hfnw
  rw [inRange_iff hfnw, hfb]
  have := hS.1
  have := hJ.s8
  omega

/-- **The buffer after a leaf** writing the frame below it (region 0's `[8, bufOff + 8)`). -/
theorem buf_leaf (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 8, bufOff + 8)] = true)
    {buf : Buf 14} (hb : J.BufIs st.data buf) : J.BufIs st'.data buf := by
  obtain ⟨d0, hpre⟩ := hJ.pre
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro cc hcc kk hkk u hu
  rw [leaf_out hJ hc hA hm (by decide) hw _ fun h => ?_]
  · exact hb cc hcc kk hkk u hu
  have hk32 : kk < 32 := hkk
  rw [inRange_iff (by unfold NoWrap at hnw; simp only [bufOff, frameSize] at hnw ⊢; omega)] at h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  unfold NoWrap at hnw
  simp only [bufOff, frameSize] at h hnw
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- **The runtime and the start's ghosts after a leaf** writing only in the frame proper. -/
theorem common_leaf (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 8, frameSize + 8)] = true)
    (hC : Common J g st.data) {g' : Nat → BitVec 64} (hkg : ∀ x ∈ keepG, g' x = g x) :
    Common J g' st'.data := by
  obtain ⟨d0, hpre⟩ := hJ.pre
  obtain ⟨⟨σ, hrt⟩, hdf, hk⟩ := hC
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmap : Mapped J.m0.dmem (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.1
  have hms : ∀ p, Fr J p → (J.m0.dmem.get? p).isSome := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hp
    exact hmap i hi
  have hoff : ∀ p, Fr J p → OffRt J.σ0 J.T J.tbs J.off J.lines p := fun p hp =>
    hpre.2.2.2.2.2.2.2.2.2.1 p (.inr (.inr hp))
  refine ⟨⟨σ, hrt.frame (hm.kept_ro hA.wf) (leaf_out hJ hc hA hm le_rfl hw) fun p hp => ⟨hrt.offRt (hoff p hp) (hms p hp),
    fun hT => hpre.2.2.2.2.2.2.2.2.2.2.1 p (.inr hp) (fillJ_of_reads (fillReads_of_T56 hT)),
    hrt.not_blocks (hoff p hp) (hms p hp) fun ⟨b, hb, hin⟩ => hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2 b hb p hin hp⟩⟩,
    hm.df.trans hdf, fun x hx => (hkg x hx).trans (hk x hx)⟩

/-! ## The ghosts an edge gives -/

/-- The ghosts an edge keeps: ghost 17 (the frame's base) and the start's (`keepG`). -/
def keepOk (σ : List (Nat × Sym)) : Bool := (17 :: keepG).all fun x => sv σ x == .var x

/-- The ghosts `σ` gives are the expressions `l` says. -/
def svIs (σ : List (Nat × Sym)) (l : List (Nat × Sym)) : Bool := l.all fun q => sv σ q.1 == q.2

omit [Host] in
theorem gOf_of_sv [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {x : Nat} {e : Sym} (h : sv σ x = e) :
    gOf σ env x = e.eval env := by
  unfold gOf
  rw [h]

omit [Host] in
theorem gOf_svIs [Kraken.Labels] {σ : List (Nat × Sym)} {l : List (Nat × Sym)} (h : svIs σ l = true) {env : Env}
    {x : Nat} {e : Sym} (hx : (x, e) ∈ l) : gOf σ env x = e.eval env :=
  gOf_of_sv (beq_iff_eq.mp (List.all_eq_true.mp h _ hx))

/-- **An edge keeps the start's ghosts.** -/
theorem gOf_keep {σ : List (Nat × Sym)} (h : keepOk σ = true) {c : Cut2} {kk : Nat}
    {g : Nat → BitVec 64} {d : MachineData} {x : Nat} (hx : x ∈ 17 :: keepG) :
    gOf σ (c.envAt kk g d) x = g x :=
  gOf_of_sv (beq_iff_eq.mp (List.all_eq_true.mp h x hx))

/-! ## New regions -/

omit [Host] in
/-- **`B`'s new regions** from 13 on: 8 bytes each, read-only, mapped and not wrapping, apart from the frame and
`TABLES` (`B`'s only regions not read-only), outer memory exactly when born (else maybe unmapped at the start). -/
theorem fresh_new {m0 d : MachineData} {Out : BitVec 64 → Prop} {B : Cut2} {g' : Nat → BitVec 64}
    (hB : RowCut B) (hro : ∀ r < B.rs.length, r ∉ B.ro → r = 0 ∨ r = 5)
    (hnew : ∀ r, 13 ≤ r → ∀ x n, B.rs[r]? = some (x, n) → n = 8 ∧ r ∈ B.ro ∧ Mapped d.dmem (g' x) 8 ∧
      NoWrap (g' x) 8 ∧ Apart (g' x) 8 (g' 17) (frameSize + 8) ∧ Apart (g' x) 8 (g' 22) 56 ∧
      (r ∉ B.born → ∀ i < 8, ¬Out (g' x + BitVec.ofNat 64 i)) ∧
      (r ∈ B.born → ∀ i < 8, Out (g' x + BitVec.ofNat 64 i) ∨ m0.dmem.get? (g' x + BitVec.ofNat 64 i) = none)) :
    Fresh2 m0 d Out B g' 13 := by
  intro r hr b n hb
  rw [Cut.regions_get] at hb
  cases hx : B.rs[r]? with
  | none => rw [hx] at hb; cases hb
  | some q =>
    rw [hx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨hn, hr13, hmap, hnw, ha0, ha5, hout, hborn⟩ := hnew r hr q.1 q.2 hx
    rw [hn]
    refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 hro2 => ?_, hout, hborn⟩
    have hlt : r2 < B.rs.length := by
      rw [Cut.regions_get] at hb2
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hb2
      cases hb2
    rcases hro r2 hlt (hro2.resolve_left (not_not.mpr hr13)) with rfl | rfl
    · rw [Cut.regions_get, hB.r0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      exact ha0
    · rw [Cut.regions_get, hB.r5, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      exact ha5

/-- **A new region of bytes the claims read**: mapped at a later state, apart from the frame and `TABLES`, no
outer memory. -/
theorem new_reads (hJ : Start J) {d : MachineData} (hk : Kept J.m0.dmem d.dmem) {b : BitVec 64}
    (hnw : NoWrap b 8) (hr : ∀ i < 8, Rd J (b + BitVec.ofNat 64 i)) :
    Mapped d.dmem b 8 ∧ Apart b 8 (Fragment.fragBase J.m0) (frameSize + 8) ∧
      Apart b 8 (addrOf gPowTablesLabel) 56 ∧ ∀ i < 8, ¬J.Out (b + BitVec.ofNat 64 i) := by
  obtain ⟨d0, hpre⟩ := hJ.pre
  refine ⟨fun i hi => hk _ ((hr i hi).isSome hJ), (frame_apart_reads hpre hJ.s8 (by decide) hnw
    fun i hi => (hr i hi).fillReads).symm, (t56_apart hpre.2.1 (by decide) hnw fun i hi => hr i hi).symm,
    fun i hi => (hr i hi).not_out hJ⟩

/-! ## `Memory::cell`'s address -/

/-- `Memory::cell`'s address of the cell `x` from its page's address, the 8 bytes of region 13: the zero cell when
the page is null, else the page plus `32 (x mod 2^16)`. -/
def cellS (x : Sym) : Sym :=
  .ite (.cmp .eq .W64 (.bin .and .W64 (.load 13 0 8) (.load 13 0 8)) (.lit 0))
    (.label ProverAsm.Statement.Build.X64.unwrittenCellLabel)
    (.bin .add .W64 (.load 13 0 8) (.bin .shl .W32 (.un (.zext .W16) .W32 x) (.lit 5)))

omit [Host] in
/-- **The cell's address** in a page at a nonzero address. -/
theorem eval_cellS [Kraken.Labels] {env : Env} {x : Sym} {page : BitVec 64} {c : Nat}
    (hp : env.load 13 0 8 = page) (hp0 : page ≠ 0) (hx : x.eval env = BitVec.ofNat 64 c) :
    (cellS x).eval env = page + BitVec.ofNat 64 (32 * (c % 2 ^ 16)) := by
  have hsh : BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 c)) (BitVec.ofNat 64 5) =
      BitVec.ofNat 64 (32 * (c % 2 ^ 16)) := by
    apply BitVec.eq_of_toNat_eq
    have h16 : c % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
    simp only [BinOp.apply, UnOp.apply, ext, low, shiftCount, shiftMask, Width.bits, BitVec.toNat_setWidth,
      BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [show (5 % 2 ^ 64 % 2 ^ 8 &&& 31) = 5 by decide]
    have e1 : c % 2 ^ 64 % 2 ^ 16 = c % 2 ^ 16 := by
      rw [Nat.mod_mod_of_dvd _ (by decide)]
    rw [e1, Nat.mod_eq_of_lt (a := c % 2 ^ 16) (by omega), Nat.mod_eq_of_lt (a := c % 2 ^ 16) (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hand : BinOp.apply .and .W64 page page = page := by
    simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, BitVec.and_self]
  have hne : CmpOp.apply .eq .W64 page (BitVec.ofNat 64 0) = false := by
    simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, beq_eq_false_iff_ne, ne_eq]
    exact hp0
  simp only [cellS, Sym.eval, SBool.eval, hp, hx, hand, hne, hsh, Bool.false_eq_true, ↓reduceIte]
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]

/-! ## `B`'s aliases and bounds from `A`'s -/

theorem eval_var_envAt (c : Cut2) (kk : Nat) (g : Nat → BitVec 64) (d : MachineData) (x : Nat) :
    (Sym.var x).eval (c.envAt kk g d) = g x := rfl

theorem base_envAt {c : Cut2} {r x n : Nat} (h : c.rs[r]? = some (x, n)) (kk : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : (c.envAt kk g d).base r = g x :=
  Env.base_eq (show (c.regions g)[r]? = _ by rw [Cut.regions_get, h, Option.map_some])

/-- **An alias of a new region** whose base ghost and key's value agree. -/
theorem alias_new {c : Cut2} {r x n : Nat} (h : c.rs[r]? = some (x, n)) {kk : Nat}
    {g : Nat → BitVec 64} {d : MachineData} {e : Sym} (he : e.eval (c.envAt kk g d) = g x) :
    e.eval (c.envAt kk g d) = (c.envAt kk g d).base r + BitVec.ofInt 64 0 := by
  rw [base_envAt h, he]
  exact (BitVec.add_zero _).symm


/-- **An alias of `A`** at `B`: the same region (base ghost kept) and a key of the same value. -/
theorem alias_keep {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {st : MachineState} {d : MachineData} (hA : At2 k J.m0 8 J.Out H0 A P g st) {e : Sym} {r : Nat} {o : Int}
    (hlk : A.S.aliases.lookup e = some (r, o)) {x nA nB : Nat} (hrA : A.rs[r]? = some (x, nA))
    (hrB : B.rs[r]? = some (x, nB)) (hx : g' x = g x)
    (he : e.eval (B.envAt k g' d) = e.eval (A.envAt k g st.data)) :
    e.eval (B.envAt k g' d) = (B.envAt k g' d).base r + BitVec.ofInt 64 o := by
  rw [he, hA.m.aliases e r o hlk]
  have hbA : (A.envAt k g st.data).base r = g x :=
    Env.base_eq (show (A.regions g)[r]? = _ by rw [Cut.regions_get, hrA, Option.map_some])
  have hbB : (B.envAt k g' d).base r = g' x :=
    Env.base_eq (show (B.regions g')[r]? = _ by rw [Cut.regions_get, hrB, Option.map_some])
  rw [hbA, hbB, hx]

/-- The bounds of the row loop's cuts: the row below 32, the frame and the product's spill table aligned. -/
def rowBounds : List (Sym × Nat) := [(.var 27, 32), alignFactAt 0 248 16, alignFact 9 16]

/-- **The row loop's bounds at `B`** from `A`'s: the row kept, the frame's and the spill table's bases kept. -/
theorem bounds_row {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {st : MachineState} {d : MachineData} (hA : At2 k J.m0 8 J.Out H0 A P g st) (hbA : A.bounds = rowBounds)
    (hbB : B.bounds = rowBounds) (h0A : A.rs[0]? = some (17, frameSize + 8)) (h0B : B.rs[0]? = some (17, frameSize + 8))
    (h9A : A.rs[9]? = some (26, 16)) (h9B : B.rs[9]? = some (26, 16)) (h27 : g' 27 = g 27) (h17 : g' 17 = g 17)
    (h26 : g' 26 = g 26) : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
  have hb := fun q (hq : q ∈ A.bounds) => hA.m.bounds q.1 q.2 hq
  have b0 : (B.envAt k g' d).base 0 = (A.envAt k g st.data).base 0 := by
    rw [Env.base_eq (show (B.regions g')[0]? = _ by rw [Cut.regions_get, h0B, Option.map_some]),
      Env.base_eq (show (A.regions g)[0]? = _ by rw [Cut.regions_get, h0A, Option.map_some]), h17]
  have b9 : (B.envAt k g' d).base 9 = (A.envAt k g st.data).base 9 := by
    rw [Env.base_eq (show (B.regions g')[9]? = _ by rw [Cut.regions_get, h9B, Option.map_some]),
      Env.base_eq (show (A.regions g)[9]? = _ by rw [Cut.regions_get, h9A, Option.map_some]), h26]
  rw [hbB]
  rw [hbA] at hb
  intro q hq
  simp only [rowBounds, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · have := hb _ (List.mem_cons_self ..)
    simp only [Sym.eval] at this ⊢
    exact (show (B.envAt k g' d).vars 27 = g' 27 from rfl) ▸ h27 ▸ this
  · have := hb _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [alignFactAt, Sym.eval] at this ⊢
    rwa [b0]
  · have := hb _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [alignFact, Sym.eval] at this ⊢
    rwa [b9]

/-! ## Kept ghosts, new regions, cells -/

/-- The ghosts `l` that `σ` keeps. -/
def svKeep (σ : List (Nat × Sym)) (l : List Nat) : Bool := l.all fun x => sv σ x == .var x

omit [Host] in
theorem svKeep_sub {σ : List (Nat × Sym)} {l l' : List Nat} (h : svKeep σ (l ++ l') = true) : svKeep σ l = true :=
  List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (List.mem_append_left _ hx)

/-- **The ghosts an edge keeps.** -/
theorem gOf_svKeep {σ : List (Nat × Sym)} {l : List Nat} (h : svKeep σ l = true) {c : Cut2} {kk : Nat}
    {g : Nat → BitVec 64} {d : MachineData} {x : Nat} (hx : x ∈ l) : gOf σ (c.envAt kk g d) x = g x :=
  gOf_of_sv (beq_iff_eq.mp (List.all_eq_true.mp h x hx))

/-- **A new region 13 of 8 bytes the claims read**, `B`'s only new one. -/
theorem fresh13 (hJ : Start J) {B : Cut2} (hB : RowCut B) (hro : ∀ r < B.rs.length, r ∉ B.ro → r = 0 ∨ r = 5)
    (hlen : B.rs.length = 14) (h13 : B.rs[13]? = some (35, 8)) (hro13 : 13 ∈ B.ro) (hnb : 13 ∉ B.born)
    {d : MachineData} (hk : Kept J.m0.dmem d.dmem) {g' : Nat → BitVec 64} (h17 : g' 17 = Fragment.fragBase J.m0)
    (h22 : g' 22 = addrOf gPowTablesLabel) (hnw : NoWrap (g' 35) 8) (hr : ∀ i < 8, Rd J (g' 35 + BitVec.ofNat 64 i)) :
    Fresh2 J.m0 d J.Out B g' 13 := by
  refine fresh_new hB hro fun r hr13 x n hx => ?_
  have hr : r = 13 := by
    have := (List.getElem?_eq_some_iff.mp hx).1
    omega
  subst hr
  rw [h13, Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  obtain ⟨hmp, ha0, ha5, hout⟩ := new_reads hJ hk hnw hr
  rw [h17, h22]
  exact ⟨rfl, hro13, hmp, hnw, ha0, ha5, fun _ => hout, fun h => absurd h hnb⟩

/-- **A page and its cell**: at a page of the memory, its address nonzero, the cell's 8 bytes bytes the claims read,
not wrapping, holding the cell's word's low limb. -/
theorem cell_facts (hJ : Start J) {c : Nat} (hpgs : c / 2 ^ 16 < J.a.mem.pages.size) :
    J.a.pages (c / 2 ^ 16) ≠ 0 ∧ NoWrap (J.a.pages (c / 2 ^ 16) + BitVec.ofNat 64 (32 * (c % 2 ^ 16))) 8 ∧
      (∀ i < 8, Rd J (J.a.pages (c / 2 ^ 16) + BitVec.ofNat 64 (32 * (c % 2 ^ 16)) + BitVec.ofNat 64 i)) ∧
      ∀ u < 8, J.m0.dmem.get? (J.a.pages (c / 2 ^ 16) + BitVec.ofNat 64 (32 * (c % 2 ^ 16)) + BitVec.ofNat 64 u) =
        some (Sym.byteOf (kWord ((jctx J.a).mem c |>.limb 0)) u) := by
  obtain ⟨d0, hpre⟩ := hJ.pre
  obtain ⟨-, -, ⟨ma, -, hcells⟩, -⟩ := FillInv.ctxAt_reads hpre.2.1
  obtain ⟨-, -, hnz, hpnw, -⟩ := hcells.2.2.2.2 _ hpgs
  obtain ⟨-, -, hby⟩ := CellsAt.cell hcells hpgs
  obtain ⟨hby, hrd⟩ := BytesAt.of_restrictTo hby
  rw [length_wordBytes8] at hrd
  refine ⟨fun h => hnz (by rw [h]; rfl), ?_, fun i hi => .inr (hrd i hi), fun u hu => ?_⟩
  · have h16 : c % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
    unfold NoWrap at hpnw ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 32 * (c % 2 ^ 16)) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [hby u (by rw [length_wordBytes8]; exact hu)]
    exact congrArg some (toBytes_getElem (J.a.mem.cell c).word.c0 (u := u) (by rw [length_toBytes]; exact hu))

/-- **The 8 bytes at a ghost after a leaf**: bytes the claims read, the start's. -/
theorem ld_leaf (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 8, frameSize + 8)] = true)
    (h22 : g 22 = addrOf gPowTablesLabel) {g' : Nat → BitVec 64} {x : Nat} {a w : BitVec 64} (hx : g' x = a)
    (hr : ∀ i < 8, Rd J (a + BitVec.ofNat 64 i))
    (hb : ∀ u < 8, J.m0.dmem.get? (a + BitVec.ofNat 64 u) = some (Sym.byteOf w u)) : Ld x w g' st'.data :=
  fun u hu => by rw [hx, rd_leaf hJ hc hA hm hw h22 (hr u hu), hb u hu]

/-- **The page at region 13** of a page's load cut: the 8 bytes `Ld` gives. -/
theorem load13 {c : Cut2} (h13 : c.rs[13]? = some (35, 8)) {g : Nat → BitVec 64} {d : MachineData} {w : BitVec 64}
    (hL : Ld 35 w g d) : (c.envAt k g d).load 13 0 8 = w :=
  load8_of_bytes fun u hu => by rw [base_envAt h13, Nat.zero_add]; exact hL u hu

/-- **A `u32` of the row's `Op`** (region 12, 48 bytes at ghost 34) at a row-loop cut: as at the start. -/
theorem op4 {c : Cut2} (hc : RowCut c) (h12 : c.rs[12]? = some (34, 48)) (hro : 12 ∉ c.born)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 c P g st) (hmap : Mapped J.m0.dmem (g 34) 48) {o : Nat} (ho : o + 4 ≤ 48) {v : Nat}
    (hv : U32At J.m0.dmem (off (g 34) o) v) : (Sym.load 12 o 4).eval (c.envAt k g st.data) = BitVec.ofNat 64 v := by
  have hr12 : (c.regions g)[12]? = some (g 34, 48) := by rw [Cut.regions_get, h12, Option.map_some]
  refine ProverAsm.Runtime.LibcWitness.load4_of_wordAt ?_
  rw [Env.base_eq hr12]
  refine wordAt_agree hv fun i hi => ?_
  rw [off_off]
  exact reg_same hc hA hr12 (by decide) (by decide) hro (by omega) (hmap _ (by omega))

/-- The ghosts a row-loop edge keeps for `RowIn`: the row, its regions' bases, the count, the product. -/
def rowG : List Nat := [27, 33, 34, 220, 225, 229]

/-- **`RowIn` after a leaf** that keeps `rowG` and the start's ghosts and writes the frame below the buffer. -/
theorem rowIn_leaf (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hwb : writesWithin Sy [(0, 8, bufOff + 8)] = true)
    {σ : List (Nat × Sym)} (hkp : keepOk σ = true) (hrg : svKeep σ rowG = true) {j : Nat}
    (h : RowIn J j g st.data) : RowIn J j (gOf σ (c.envAt k g st.data)) st'.data := by
  have hwf : writesWithin Sy [(0, 8, frameSize + 8)] = true := by
    simp only [writesWithin, List.all_eq_true, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hwb ⊢
    exact fun w hw => ⟨⟨(hwb w hw).1.1, (hwb w hw).1.2⟩, by have := (hwb w hw).2; simp only [bufOff, frameSize] at this ⊢; omega⟩
  have e : ∀ x ∈ rowG, gOf σ (c.envAt k g st.data) x = g x := fun x hx => gOf_svKeep hrg hx
  obtain ⟨⟨hC, h27, hjl, h220, h225, hbuf, hrow, hOp⟩, h229, hprog⟩ := h
  refine ⟨⟨common_leaf hJ hc hA hm hwf hC fun x hx => gOf_keep hkp (List.mem_cons_of_mem _ hx),
    by rw [e 27 (by decide)]; exact h27, hjl, by rw [e 220 (by decide)]; exact h220,
    by rw [e 225 (by decide)]; exact h225, buf_leaf hJ hc hA hm hwb hbuf, by rw [e 33 (by decide)]; exact hrow,
    by rw [e 34 (by decide)]; exact hOp⟩, by rw [e 229 (by decide)]; exact h229, hprog⟩

omit [Host] in
/-- **The measure falls** from a row-loop cut to a later one of the same row. -/
theorem mu_lt_row {n n' : Nat} (h0 : n ≠ 0) (h53 : n < 53) (h0' : n' ≠ 0) (h53' : n' < 53) {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h27 : g' 27 = g 27) (hr : rank n < rank n') (hr40 : rank n' ≤ 40) :
    μ J n' g' d' < μ J n g d := by
  simp only [μ, h0, h53, h0', h53', ↓reduceIte, h27]
  omega

/-! ## An edge of the loop -/

/-- **A leaf of a row-loop cut at another**, its regions to 12 inherited: `At2.next` given the new regions, `B`'s
aliases and bounds and facts. -/
theorem row_next {A B : Cut2} (hcA : RowCut A) (hcB : RowCut B) {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A B 13 S dirtyAll = true) (hkp : keepOk σ = true)
    (hfr : Fresh2 J.m0 st'.data J.Out B (gOf σ (A.envAt k g st.data)) 13)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k J.m0 8 J.Out H0 B P' (gOf σ (A.envAt k g st.data)) st' := by
  refine hA.next hm hpc hok hfr hal hbd (fun a h => .inl ?_) hP
  rcases h with h | h
  · rw [hcA.dirty] at h
    rw [hcB.dirty]
    refine inLim_same (fun q hq => ?_) h
    simp only [dirtyAll, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show (B.regions _)[0]? = (A.regions g)[0]?
      rw [Cut.regions_get, Cut.regions_get, hcB.r0, hcA.r0, Option.map_some, Option.map_some,
        gOf_keep hkp (by decide)]
    · show (B.regions _)[5]? = (A.regions g)[5]?
      rw [Cut.regions_get, Cut.regions_get, hcB.r5, hcA.r5, Option.map_some, Option.map_some,
        gOf_keep hkp (by decide)]
  · exact h.elim

end

end

end ProverAsm.Layout.FillJob.Jump
