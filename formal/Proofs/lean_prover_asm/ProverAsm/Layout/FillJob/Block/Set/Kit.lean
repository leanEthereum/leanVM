module

public import ProverAsm.Layout.FillJob.Block.Set.Facts
public import ProverAsm.Layout.FillJob.Block.Set.Walks
public import ProverAsm.Layout.FillJob.Block.InitCall

/-!
# `SET`'s block closure: what every cut past the start gives

A cut past the start (`SetCut`: the shared regions `baseRs`, the dirty ranges `dirtyAll`, `TABLES` the label
region 5), with no heap part:

- `inLim_dirty`: a byte of its dirty ranges is a frame byte (`InFrameB`, from the callees' return slot) or one of
  `TABLES`' 56;
- `reads_same`: the bytes `reads` are the start's;
- `ctx_at`: the context (`FillCtxAt`) holds of the cut's memory.
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Model.Witness.Tables (runRows)

@[expose] public section

/-- A cut past the start: the shared regions, the dirty ranges, `TABLES` region 5's label. -/
def SetCut (c : Cut2) : Bool := c.rs.take 6 == baseRs && c.dirty == dirtyAll && c.labels == [(tLabel, 5)]

theorem setCut_rs {c : Cut2} (hc : SetCut c = true) {r : Nat} (hr : r < 6) : c.rs[r]? = baseRs[r]? := by
  simp only [SetCut, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1.1, List.getElem?_take_of_lt hr]

section
variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **Region 0 is the frame region**, from the callees' return slot. -/
theorem frame_region (hc : SetCut c = true) (hA : At2 k m0 8 Out H c P g st) (d : MachineData) :
    (c.envAt k g d).regions[0]? = some (Fragment.fragBase m0, 2336) := by
  have h17 : g 17 = Fragment.fragBase m0 := by
    show g 17 = rspOf m0 - BitVec.ofNat 64 8
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  show (c.regions g)[0]? = _
  rw [Cut.regions_get, setCut_rs hc (by decide), ← h17]
  rfl

/-- **A byte of the frame region's range** is a frame byte. -/
theorem inLim_frame (hc : SetCut c = true) (hA : At2 k m0 8 Out H c P g st) {d : MachineData} {q : BitVec 64}
    (hq : InLim (c.envAt k g d) [(0, 0, 2336)] q) : Block.InFrameB m0 FillJobSet.frameSize q := by
  obtain ⟨⟨r, lo, hi⟩, hmem, b, sz, hb, h1, h2⟩ := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  obtain ⟨rfl, rfl, rfl⟩ := hmem
  rw [frame_region hc hA, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hnw : (Fragment.fragBase m0).toNat + 2336 ≤ 2 ^ 64 :=
    hA.wf.noWrap 0 _ _ (frame_region hc hA st.data)
  show InRange (Fragment.fragBase m0) 2336 q
  rw [inRange_iff hnw]
  exact ⟨by omega, h2⟩

/-- **The dirty ranges carried by an edge** between cuts of SET's shape whose ghosts keep the frame's and
`TABLES`' bases (17, 22): the source's and the leaf's ranges, each one of `dirtyAll`, are the target's. -/
theorem dirty_cov {c' : Cut2} (hc : SetCut c = true) (hc' : SetCut c' = true) {g' : Nat → BitVec 64}
    (h17 : g' 17 = g 17) (h22 : g' 22 = g 22) {d d' : MachineData} {l : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ l, q ∈ dirtyAll) (a : BitVec 64)
    (h : InLim (c.envAt k g d) (c.dirty ++ l) a ∨ H g a) (hH : ∀ a, ¬ H g a) :
    InLim (c'.envAt k g' d') c'.dirty a ∨ False := by
  have hd : c.dirty = dirtyAll := by
    simp only [SetCut, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1.2
  have hd' : c'.dirty = dirtyAll := by
    simp only [SetCut, Bool.and_eq_true, beq_iff_eq] at hc'
    exact hc'.1.2
  refine .inl ?_
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
  · rw [hd] at hq
    rw [hd']
    have hq' : q ∈ dirtyAll := (List.mem_append.mp hq).elim id (hl q)
    refine ⟨q, hq', b, sz, ?_, h1, h2⟩
    have hr : q.1 = 0 ∨ q.1 = 5 := by
      simp only [dirtyAll, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl <;> simp
    have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
    show (c'.regions g')[q.1]? = some (b, sz)
    rcases hr with h0 | h0 <;> rw [h0] at hb' ⊢ <;> rw [Cut.regions_get, setCut_rs hc (by decide)] at hb' <;>
      rw [Cut.regions_get, setCut_rs hc' (by decide)]
    · simpa [baseRs, h17] using hb'
    · simpa [baseRs, h22] using hb'
  · exact absurd h (hH a)

/-- **A byte of a cut's dirty ranges** is a frame byte or one of `TABLES`' 56. -/
theorem inLim_dirty (hc : SetCut c = true) (hA : At2 k m0 8 Out H c P g st) {q : BitVec 64}
    (hq : InLim (c.envAt k g st.data) dirtyAll q) :
    Block.InFrameB m0 FillJobSet.frameSize q ∨ T56 q := by
  obtain ⟨⟨r, lo, hi⟩, hmem, b, sz, hb, h1, h2⟩ := hq
  have hnw := hA.wf.noWrap _ _ _ hb
  simp only [dirtyAll, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact .inl (inLim_frame hc hA ⟨(0, 0, 2336), List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
  · have hb' : (c.regions g)[5]? = some (b, sz) := hb
    rw [Cut.regions_get, setCut_rs hc (by decide)] at hb'
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have hl : (c.envAt k g st.data).base 5 = (Kraken.Labels.label! tLabel).toBitVec := by
      refine hA.m.labels tLabel 5 ?_
      simp only [SetCut, Bool.and_eq_true, beq_iff_eq] at hc
      show c.labels.lookup tLabel = some 5
      rw [hc.2]
      rfl
    rw [Env.base_eq hb] at hl
    refine .inr ?_
    show InRange (addrOf gPowTablesLabel) 56 q
    rw [show addrOf gPowTablesLabel = (Kraken.Labels.label! tLabel).toBitVec from rfl, ← hl, inRange_iff hnw]
    exact ⟨by omega, h2⟩

end

section
variable [Host] {k : Nat} {B : Blk} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The bytes the claims read but `TABLES`' 56 are the start's** at a cut past the start with no heap part. -/
theorem reads_same (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hc : SetCut c = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) c P g st)
    {p : BitVec 64} (hp : FillReads .set B.y B.a p) (hT : ¬ T56 p) :
    st.data.dmem.get? p = B.m0.dmem.get? p := by
  refine hA.frame p fun h => ?_
  rcases h with h | h | h | h
  · have hd : c.dirty = dirtyAll := by
      simp only [SetCut, Bool.and_eq_true, beq_iff_eq] at hc
      exact hc.1.2
    rw [hd] at h
    rcases inLim_dirty hc hA h with h | h
    · exact not_fillJ_of_frame hpre hS8 h (fillJ_of_reads hp)
    · exact hT h
  · exact h
  · exact not_outB_of_fillReads hpre hp h
  · have := FillInv.isSome hpre.2.1 hp
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **A frame byte** (from the callees' return slot) is off the runtime, data memory at the start, none of `TABLES`'
56 and in none of its buffers at the start. -/
theorem frame_byte (hpre : B.Pre) (hS8 : 8 ≤ B.S) {p : BitVec 64}
    (hp : Block.InFrameB B.m0 FillJobSet.frameSize p) :
    OffRt B.σ0 B.T B.tbs B.off B.lines p ∧ (B.m0.dmem.get? p).isSome ∧ ¬ T56 p ∧
      ¬ InRegions (gPowBlocks B.m0.dmem) p := by
  obtain ⟨-, -, hfr⟩ := offs_of_pre hpre hS8
  obtain ⟨hoff, hsome⟩ := hfr p hp
  refine ⟨hoff, hsome, fun hT => not_fillJ_of_frame hpre hS8 hp (fillJ_of_reads (.inr (.inr hT))), ?_⟩
  rintro ⟨b, hb, hin⟩
  obtain ⟨-, -, -, -, hstk, -, -, -, ⟨-, hheap⟩, -, -, -, hnw, -, hblk⟩ := hpre
  rcases inFrameB_cases hS8 hstk hnw hp with h | h
  · exact hheap b hb p hin (scratchRet_of_scratch h)
  · exact hblk b hb p hin h

/-- **The facts every cut carries, at the start.** -/
theorem com_start (hpre : B.Pre) : Com B B.m0 :=
  ⟨hpre.2.2.2.2.2.1, ⟨B.σ0, BlockRtAt.of_pre hpre⟩, fun _ _ _ _ => rfl⟩

/-- **The facts every cut carries, after a leaf** whose writes lie in the frame region and miss the live slots. -/
theorem com_leaf (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hc : SetCut c = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) c P g st)
    (hcom : Com B st.data) {Sy : SState} {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) {buf : Bool}
    (hf : frameOk buf Sy = true) : Com B d := by
  simp only [frameOk, Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨⟨hww, hkeep⟩, -⟩ := hf
  obtain ⟨hdf, ⟨σ, hrt⟩, hk0⟩ := hcom
  have hso : SameOutside st.data.dmem d.dmem (InLim (c.envAt k g st.data) [(0, 0, 2336)]) :=
    hm.sameOutside_within hA.wf hww
  have hfr : (c.envAt k g st.data).regions[0]? = some (Fragment.fragBase B.m0, 2336) := frame_region hc hA _
  refine ⟨hm.df.trans hdf, ⟨σ, hrt.frame (hm.kept_ro hA.wf) hso fun p hp => ?_⟩, fun o ho i hi => ?_⟩
  · obtain ⟨hoff, hsome, hT, hb⟩ := frame_byte hpre hS8 (inLim_frame hc hA hp)
    exact ⟨hrt.offRt hoff hsome, hT, hrt.not_blocks hoff hsome hb⟩
  · have ho8 : o.1 + 8 + o.2 ≤ 2336 := by
      simp only [FillJobSet.keep, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hu := hkeep (o.1 + 8, o.2) (List.mem_map_of_mem ho)
    have hsame := ProverAsm.Bus.X64.LayoutTables.untouched_same hm hfr ho8 hu i hi
    have hstk : StackOk B.m0 B.S := hpre.2.2.2.2.1
    rw [Fragment.fragBase_add B.m0 (by omega), show o.1 + 8 - 8 = o.1 by omega, BitVec.add_assoc,
      ← BitVec.ofNat_add] at hsame
    exact hsame.trans (hk0 o ho i hi)

/-- **The buffer after a leaf** that leaves it alone. -/
theorem buf_leaf (hpre : B.Pre) (hc : SetCut c = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) c P g st)
    {buf : ProverAsm.Model.Witness.Tables.Buf 8}
    (hb : BufAt st.data.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) buf) {Sy : SState}
    {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) (hf : frameOk true Sy = true) :
    BufAt d.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) buf := by
  simp only [frameOk, Bool.and_eq_true, Bool.not_true, Bool.false_or] at hf
  have hu := hf.2
  have hstk : StackOk B.m0 B.S := hpre.2.2.2.2.1
  intro col hcol
  refine ksAt_agree (hb col hcol) fun i hi => ?_
  rw [Vector.length_toList] at hi
  have hi' : 256 * col + i < 2048 := by simp only [runRows] at hi; omega
  have hsame := ProverAsm.Bus.X64.LayoutTables.untouched_same hm (frame_region hc hA st.data) (by decide) hu
    (256 * col + i) hi'
  have e : Fragment.fragBase B.m0 + BitVec.ofNat 64 288 + BitVec.ofNat 64 (256 * col + i) =
      rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff + BitVec.ofNat 64 (8 * runRows * col) + BitVec.ofNat 64 i := by
    rw [Fragment.fragBase_add B.m0 (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [show 288 - 8 + (256 * col + i) = FillJobSet.bufOff + 8 * runRows * col + i by
      simp only [FillJobSet.bufOff, runRows]; omega]
  rw [e] at hsame
  exact hsame

/-- **The end**: `FillBlockPost` at a leaf from a cut past the start whose writes lie in the frame region and miss
the live slots, RSP the start's, the buffer the block's. -/
theorem post_leaf (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hc : SetCut c = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) c P g st)
    (hcom : Com B st.data) {Sy : SState} {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) {buf : Bool}
    (hf : frameOk buf Sy = true) (hrsp : Sy.reg .rsp = some (.ptr 0 8))
    (hbuf : BufAt d.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) (blockOut .set B.a B.t)) :
    FillBlockPost B.rt B.S FillJobSet.frameSize FillJobSet.bufOff FillJobSet.keep [] .set B.T B.tbs B.off B.a B.σ0
      B.lines B.t B.m0 d := by
  obtain ⟨hdf, ⟨σ, hrt⟩, hkeep⟩ := com_leaf hpre hS8 hc hA hcom hm hf
  have hww : writesWithin Sy [(0, 0, 2336)] = true := by
    simp only [frameOk, Bool.and_eq_true] at hf
    exact hf.1.1
  obtain ⟨hk, hs⟩ := Block.leaf_same hA hm hww
  have hd : c.dirty = dirtyAll := by
    simp only [SetCut, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1.2
  have hstk : StackOk B.m0 B.S := hpre.2.2.2.2.1
  refine Block.post_of hpre hS8 (W := Block.InFrameB B.m0 FillJobSet.frameSize) (Hp := T56)
    (hs.mono fun q h => ?_) (fun _ h => h) (fun _ h => h) hk ?_ hdf hrt hbuf hkeep (fun _ h => by cases h)
  · rcases h with h | h | h | h
    · rw [hd] at h
      rcases inLim_append.mp h with h | h
      · exact (inLim_dirty hc hA h).elim .inl (fun h => .inr (.inl h))
      · exact .inl (inLim_frame hc hA h)
    · exact h.elim
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · have h1 := hm.regs .rsp _ hrsp
    show d.regs.get64 .rsp = rspOf B.m0
    rw [h1]
    show (c.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = rspOf B.m0
    rw [Env.base_eq (frame_region hc hA st.data), show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
    exact BitVec.sub_add_cancel _ _

/-- **A cut's one new region of bytes the claims read** (read-only, not born; the cut's writable regions the frame
region and `TABLES`): mapped, not wrapping, apart from the writable regions, no outer memory. -/
theorem fresh_reads (hpre : B.Pre) (hS8 : 8 ≤ B.S) {Bc : Cut2} {g' : Nat → BitVec 64} {p : Nat} {d : MachineData}
    (hk : Kept B.m0.dmem d.dmem) (hlen : Bc.rs.length = p + 1) (hro : p ∈ Bc.ro) (hnb : p ∉ Bc.born)
    (hrw : ∀ r < Bc.rs.length, r ∉ Bc.ro → r = 0 ∨ r = 5)
    (h0 : (Bc.regions g')[0]? = some (Fragment.fragBase B.m0, 2336))
    (h5 : (Bc.regions g')[5]? = some (addrOf gPowTablesLabel, 56))
    (hrd : ∀ b n, (Bc.regions g')[p]? = some (b, n) → 0 < n ∧ NoWrap b n ∧
      ∀ i < n, InRegions (fillEnvRegions .set B.y ++ fillRodata) (b + BitVec.ofNat 64 i) ∨
        B.a.reads (b + BitVec.ofNat 64 i)) :
    Fresh2 B.m0 d (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) Bc g' p := by
  intro r hr b n hb
  have hrp : r = p := by
    have := regions_lt (B := Bc.toCut) hb
    omega
  subst hrp
  obtain ⟨hn, hnw, hR⟩ := hrd b n hb
  have hF : ∀ i < n, FillReads .set B.y B.a (b + BitVec.ofNat 64 i) := fun i hi =>
    (hR i hi).elim .inl fun h => .inr (.inl h)
  refine ⟨fun i hi => hk _ (FillInv.isSome hpre.2.1 (hF i hi)), hnw, fun r2 b2 n2 hne hb2 hro2 => ?_,
    fun _ i hi => not_outB_of_fillReads hpre (hF i hi), fun h => absurd h hnb⟩
  have hr2 : r2 ∉ Bc.ro := hro2.resolve_left (not_not.mpr hro)
  have hlt := regions_lt (B := Bc.toCut) hb2
  rcases hrw r2 hlt hr2 with rfl | rfl
  · rw [h0, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact apart_symm (Block.frame_apart_reads hpre hS8 hn hnw hF)
  · rw [h5, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact apart_symm (Block.t56_apart hpre.2.1 hn hnw hR)

/-- **A read byte at a leaf** from a cut past the start, the leaf's writes in the frame region: the start's. -/
theorem leaf_reads (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hc : SetCut c = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) c P g st)
    {Sy : SState} {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) {buf : Bool}
    (hf : frameOk buf Sy = true) {p : BitVec 64} (hp : B.a.reads p) :
    d.dmem.get? p = B.m0.dmem.get? p := by
  have hT : ¬ T56 p := hpre.2.1.2.2.2.2.2.2.2.2.2.2.2.1 p (.inr hp)
  have hww : writesWithin Sy [(0, 0, 2336)] = true := by
    simp only [frameOk, Bool.and_eq_true] at hf
    exact hf.1.1
  refine (hm.sameOutside_within hA.wf hww p fun h => ?_).trans
    (reads_same hpre hS8 hc hA (fillReads_of_reads hp) hT)
  exact not_fillJ_of_frame hpre hS8 (inLim_frame hc hA h) (fillJ_of_reads (fillReads_of_reads hp))

end

/-- **A `Vec`'s 24 bytes** in memory restricted to `R` are bytes of `R`. -/
theorem vecAt_restrict {d : DataMem} {R : BitVec 64 → Prop} {a p : BitVec 64} {n : Nat}
    (h : VecAt (restrictTo d R) a p n) {i : Nat} (hi : i < 24) : R (a + BitVec.ofNat 64 i) := by
  obtain ⟨cap, hc, hp, hl, -⟩ := h
  have hR : ∀ o, ∀ {v}, UsizeAt (restrictTo d R) (off a o) v → ∀ j < 8, R (a + BitVec.ofNat 64 (o + j)) :=
    fun o _ hu j hj => by
      have := (UsizeAt.of_restrictTo hu).2 j hj
      rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hz : off a 0 = a := by rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  rw [← hz] at hc
  rcases (by omega : i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i) with h0 | ⟨h0, h1⟩ | h0
  · have := hR 0 hc i h0
    rwa [Nat.zero_add] at this
  · have := hR 8 hp (i - 8) (by omega)
    rwa [show 8 + (i - 8) = i by omega] at this
  · have := hR 16 hl (i - 16) (by omega)
    rwa [show 16 + (i - 16) = i by omega] at this

/-- **A row's 16 bytes** in memory restricted to `R`: the row in memory, its bytes bytes of `R`. -/
theorem srowAt_restrict {d : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64}
    {r : ProverAsm.Model.Witness.Tables.Srow} (h : SrowAt (restrictTo d R) a r) :
    SrowAt d a r ∧ ∀ i < 16, R (a + BitVec.ofNat 64 i) := by
  obtain ⟨h0, h4, h8, h12⟩ := h
  have hz : a = off a 0 := by rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨w0, r0⟩ := WordAt.of_restrictTo h0
  obtain ⟨w4, r4⟩ := WordAt.of_restrictTo h4
  obtain ⟨w8, r8⟩ := WordAt.of_restrictTo h8
  obtain ⟨w12, r12⟩ := WordAt.of_restrictTo h12
  refine ⟨⟨w0, w4, w8, w12⟩, fun i hi => ?_⟩
  have e : ∀ o j, off a o + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (o + j) := fun o j => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  rcases (by omega : i < 4 ∨ 4 ≤ i ∧ i < 8 ∨ 8 ≤ i ∧ i < 12 ∨ 12 ≤ i) with h | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · exact r0 i h
  · have := r4 (i - 4) (by omega); rwa [e, show 4 + (i - 4) = i by omega] at this
  · have := r8 (i - 8) (by omega); rwa [e, show 8 + (i - 8) = i by omega] at this
  · have := r12 (i - 12) (by omega); rwa [e, show 12 + (i - 12) = i by omega] at this

section
variable [Host] {k : Nat} {B : Blk} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A stop call's cut**: from a state at one of `stopSites` whose 8 bytes below RSP are data memory, the run
is at a stop. -/
theorem stop_site (hp : Placed code k) {d : Nat} (hd : d ∈ stopSites) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) : Eventually (step1 Host.exe) AtStop st := by
  simp only [stopSites, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact stop_call hp wStop544 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop564 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop572 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap

/-- **A leaf at a stop call's cut**, RSP 8 into the frame region: the run is at a stop. -/
theorem stop_leaf (hp : Placed code k) (hc : SetCut c = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) c P g st)
    {S : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {d : Nat} (hd : d ∈ stopSites) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) AtStop st' :=
  hA.stop_leaf (frame_region hc hA st.data) (by decide) hm hrsp (fun _ => stop_site hp hd) hpc

/-- **A `usize` of the restricted memory, at a cut**: in the cut's memory. -/
theorem usize_cut (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hc : SetCut c = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) c P g st)
    {a : BitVec 64} {v : Nat} (h : UsizeAt (restrictTo B.m0.dmem B.a.reads) a v) : UsizeAt st.data.dmem a v := by
  obtain ⟨hu, hR⟩ := UsizeAt.of_restrictTo h
  exact usizeAt_agree hu fun i hi => reads_same hpre hS8 hc hA (fillReads_of_reads (hR i hi))
    (hpre.2.1.2.2.2.2.2.2.2.2.2.2.2.1 _ (.inr (hR i hi)))

/-- **A `usize` of the restricted memory, at a leaf** from a cut, its writes in the frame region. -/
theorem usize_leaf' (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hc : SetCut c = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) c P g st)
    {Sy : SState} {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) {buf : Bool}
    (hf : frameOk buf Sy = true) {a : BitVec 64} {v : Nat} (h : UsizeAt (restrictTo B.m0.dmem B.a.reads) a v) :
    UsizeAt d.dmem a v := by
  obtain ⟨hu, hR⟩ := UsizeAt.of_restrictTo h
  exact usizeAt_agree hu fun i hi => leaf_reads hpre hS8 hc hA hm hf (hR i hi)

/-- **A row of the restricted memory, at a leaf** from a cut, its writes in the frame region. -/
theorem srow_leaf (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hc : SetCut c = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) c P g st)
    {Sy : SState} {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) {buf : Bool}
    (hf : frameOk buf Sy = true) {a : BitVec 64} {r : ProverAsm.Model.Witness.Tables.Srow}
    (h : SrowAt (restrictTo B.m0.dmem B.a.reads) a r) : SrowAt d.dmem a r := by
  obtain ⟨⟨h0, h4, h8, h12⟩, hR⟩ := srowAt_restrict h
  have hag : ∀ o, o ≤ 12 → ∀ i < 4, d.dmem.get? (off a o + BitVec.ofNat 64 i) =
      B.m0.dmem.get? (off a o + BitVec.ofNat 64 i) := fun o ho i hi => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact leaf_reads hpre hS8 hc hA hm hf (hR _ (by omega))
  have hz : a = off a 0 := by rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨wordAt_agree h0 fun i hi => ?_, wordAt_agree h4 (hag 4 (by omega)), wordAt_agree h8 (hag 8 (by omega)),
    wordAt_agree h12 (hag 12 (by omega))⟩
  have := hag 0 (by omega) i hi
  rwa [← hz] at this

/-- **The context at a leaf** from a cut, its writes in the frame region. -/
theorem ctx_leaf (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hc : SetCut c = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) c P g st)
    {Sy : SState} {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) {buf : Bool}
    (hf : frameOk buf Sy = true) : FillCtxAt d.dmem B.y.ctx .set B.a :=
  hpre.2.1.2.2.1 _ fun _ hp => leaf_reads hpre hS8 hc hA hm hf hp

/-- **A read byte from a cut to a leaf**, its writes in the frame region: unchanged. -/
theorem reads_move (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hc : SetCut c = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) c P g st)
    {Sy : SState} {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) {buf : Bool}
    (hf : frameOk buf Sy = true) {p : BitVec 64} (hp : B.a.reads p) : d.dmem.get? p = st.data.dmem.get? p :=
  (leaf_reads hpre hS8 hc hA hm hf hp).trans
    (reads_same hpre hS8 hc hA (fillReads_of_reads hp) (hpre.2.1.2.2.2.2.2.2.2.2.2.2.2.1 p (.inr hp))).symm

omit [Host] in
/-- **A row in memories that agree on its 16 bytes.** -/
theorem srowAt_agree {d d' : DataMem} {a : BitVec 64} {r : ProverAsm.Model.Witness.Tables.Srow}
    (h : SrowAt d a r) (hag : ∀ i < 16, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    SrowAt d' a r := by
  obtain ⟨h0, h4, h8, h12⟩ := h
  have hag' : ∀ o, o ≤ 12 → ∀ i < 4, d'.get? (off a o + BitVec.ofNat 64 i) = d.get? (off a o + BitVec.ofNat 64 i) :=
    fun o ho i hi => by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hag _ (by omega)
  exact ⟨wordAt_agree h0 fun i hi => hag i (by omega), wordAt_agree h4 (hag' 4 (by omega)),
    wordAt_agree h8 (hag' 8 (by omega)), wordAt_agree h12 (hag' 12 (by omega))⟩

/-- **The row from a cut to a leaf**, its writes in the frame region. -/
theorem rowAt_move (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hc : SetCut c = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) c P g st)
    {Sy : SState} {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) {buf : Bool}
    (hf : frameOk buf Sy = true) {j : Nat} {a : BitVec 64} (h : RowAt B j a st.data) : RowAt B j a d :=
  ⟨srowAt_agree h.1 fun i hi => reads_move hpre hS8 hc hA hm hf (h.2.2 i hi), h.2.1, h.2.2⟩

/-- **The context at a cut past the start** with no heap part. -/
theorem ctx_at (hpre : B.Pre) (hS8 : 8 ≤ B.S) (hc : SetCut c = true)
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) c P g st) :
    FillCtxAt st.data.dmem B.y.ctx .set B.a :=
  hpre.2.1.2.2.1 _ fun p hp => reads_same hpre hS8 hc hA (fillReads_of_reads hp)
    (hpre.2.1.2.2.2.2.2.2.2.2.2.2.2.1 p (.inr hp))

end

end

end ProverAsm.Layout.FillJob.Block.Set
