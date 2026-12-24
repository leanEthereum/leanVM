module

public import ProverAsm.Layout.FillJob.Block.Reads
public import ProverAsm.Layout.FillJob.GAtCall

/-!
# The fills' block closures: the piece's start and end, for every table

- `start_of_pre`: from `FillBlockPre`, the piece's start is at its first cut `c`, given that region 0 is the frame
  (from the callees' return slot) and every other region is read-only, nonempty, not wrapping and made of bytes the
  claims read (`FillReads`, `Block.Reads`); `start_of_preG`, or one of the runtime's GOT slots (`not_outB_of_got`,
  `frame_apart_got`: `FillBlockPre`'s `OffRt` and `GotSlots`). The regions' well-formedness and their apartness from the outer memory
  (`OutB`) come from `FillBlockPre`.
- `leaf_same`: memory at a leaf from a cut is the start's but at the cut's dirty ranges and the leaf's, the heap
  part, the outer memory and the bytes unmapped at the start.
- `post_of`: `FillBlockPost` at the end, from what the cuts carry: the writes in the frame, the heap part in
  `TABLES`' 56 bytes, the runtime (`BlockRtAt`), RSP, the direction flag; the buffer, the live slots and registers
  being the table's to give.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Model.Witness.Tables (TableKind)

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S frameSize bufOff : Nat} {kind : TableKind}
  {FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {y : FillEnv} {a : FillArgs} {Fresh : BitVec 64 → Prop} {d0 : DataMem} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {t : Nat}
  {m0 : MachineData}

omit [Kraken.Labels] in
/-- **The frame region does not wrap.** -/
theorem frame_noWrap (hstk : StackOk m0 S) (hS8 : 8 ≤ S) (hnw : NoWrap (rspOf m0) frameSize) :
    NoWrap (Fragment.fragBase m0) (frameSize + 8) := by
  have hfb := Fragment.fragBase_toNat (m := m0) (by have := hstk.1; omega)
  unfold NoWrap at hnw ⊢
  rw [hfb]
  have := hstk.1
  omega

/-- **The frame region and a nonempty range of bytes the claims read are apart.** -/
theorem frame_apart_reads (h : FillBlockPre rt S frameSize bufOff kind FrameAt T tbs off y a Fresh d0 σ lines t m0)
    (hS8 : 8 ≤ S) {b : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap b n)
    (hr : ∀ i < n, FillReads kind y a (b + BitVec.ofNat 64 i)) :
    Apart (Fragment.fragBase m0) (frameSize + 8) b n :=
  Fragment.apart_of_disjoint (by omega) hn (frame_noWrap h.2.2.2.2.1 hS8 h.2.2.2.2.2.2.2.2.2.2.2.2.1) hnw
    fun p hf hp => by
      obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hp
      exact not_fillJ_of_frame h hS8 hf (fillJ_of_reads (hr i hi))

/-- **`TABLES`' 56 bytes and a nonempty range of the environment's, the read-only data's or the bytes `reads`
are apart.** -/
theorem t56_apart {d : DataMem} (hinv : FillInv kind y a Fresh d0 d) {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (hnw : NoWrap b n)
    (hr : ∀ i < n, InRegions (fillEnvRegions kind y ++ fillRodata) (b + BitVec.ofNat 64 i) ∨
      a.reads (b + BitVec.ofNat 64 i)) :
    Apart (addrOf gPowTablesLabel) 56 b n :=
  Fragment.apart_of_disjoint (by decide) hn hinv.2.2.2.2.2.2.2.2.1.1.2.1 hnw fun p hp hp' => by
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hp'
    exact hinv.2.2.2.2.2.2.2.2.2.2.2.1 _ (hr i hi) hp

/-- **The fills' read-only tables at the start** (`TablesAt`): `FillInv`'s data (`TableDataAt`), mapped, not
wrapping and, bytes the claims read, apart from the stack. -/
theorem tablesAt_of_pre (h : FillBlockPre rt S frameSize bufOff kind FrameAt T tbs off y a Fresh d0 σ lines t m0)
    {ts : List (Label × List UInt8)}
    (hts : ∀ t ∈ ts, t ∈ ProverAsm.Statement.Build.X64.tableFillTables ++
      ProverAsm.Statement.Build.X64.unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables)
    (hne : ∀ t ∈ ts, t.2 ≠ []) : ProverAsm.Statement.TablesAt m0 S ts := by
  intro t ht
  have hm := hts t ht
  have hinv : FillInv kind y a Fresh d0 m0.dmem := h.2.1
  have hstk : StackOk m0 S := h.2.2.2.2.1
  have hreg : (addrOf t.1, t.2.length) ∈ fillEnvRegions kind y ++ fillRodata :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, hm, rfl⟩))
  have hnw : NoWrap (addrOf t.1) t.2.length := hinv.2.2.2.2.2.2.2.2.2.1 _ hreg
  have hR : ∀ i < t.2.length, FillReads kind y a (addrOf t.1 + BitVec.ofNat 64 i) :=
    fun i hi => .inl ⟨_, hreg, inRange_off _ hi⟩
  have hlen : 0 < t.2.length := List.length_pos_iff.mpr (hne t ht)
  have hsub := Fragment.sub_toNat (x := rspOf m0) hstk.1
  refine ⟨hinv.2.2.2.2.2.1 t hm, fun i hi => FillInv.isSome hinv (hR i hi), hnw,
    Fragment.apart_of_disjoint hlen (by omega) hnw
      (by unfold NoWrap ProverAsm.Statement.stackOf; rw [hsub]; have := hstk.1; have := hstk.2.1; omega)
      fun p hp hs => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hp
  exact h.2.2.2.2.2.2.2.2.2.2.1 _ (.inl hs) (fillJ_of_reads (hR i hi))

end

/-! ## The runtime's GOT slots -/

section
variable [Kraken.Labels] {rt : Runtime} {S frameSize bufOff : Nat} {kind : TableKind}
  {FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {y : FillEnv} {a : FillArgs} {Fresh : BitVec 64 → Prop} {d0 : DataMem} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {t : Nat}
  {m0 : MachineData}

omit [Kraken.Labels] in
/-- A byte off the runtime (`OffRt`) is no byte of its GOT slots. -/
theorem ne_got_of_offRt [Kraken.Labels] {p : BitVec 64} (h : OffRt σ T tbs off lines p) {l : Label}
    (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) : p ≠ gotAddr l + BitVec.ofNat 64 i := by
  rintro rfl
  exact h.2.1 l hl i hi (by simp [InRange])

/-- **A byte of a runtime GOT slot is no outer memory**: off the stack and off the job's heap (`OffRt`), mapped, not
the runtime's, and apart from its live blocks (`GotSlots`), the workers' scratch lines among them. -/
theorem not_outB_of_got (h : FillBlockPre rt S frameSize bufOff kind FrameAt T tbs off y a Fresh d0 σ lines t m0)
    {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    ¬ OutB S frameSize σ T lines m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, ⟨-, -, hgot⟩, htls, ⟨hheap, -⟩, hoff, -⟩ := h
  rintro ⟨hs | (ho | hn | ⟨j, hj, hlj⟩) | ⟨b, hb, hin⟩, -⟩
  · exact ne_got_of_offRt (hoff _ (.inr (.inl (scratchRet_of_scratch hs)))) hl hi rfl
  · exact (hgot.1 l hl).2.2 i hi ho
  · have := (hgot.1 l hl).1.1 i hi
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this
  · rcases Nat.eq_zero_or_pos (lines j).2 with h0 | h0
    · simp [lineBlock, h0, InRange] at hlj
    · exact hgot.2.1 _ ((htls j hj).2.1 h0) l hl i hi hlj
  · exact hgot.2.1 b (hheap b hb).1 l hl i hi hin

/-- **The frame region and a runtime GOT slot are apart**: the frame's bytes are off the runtime (`OffRt`). -/
theorem frame_apart_got (h : FillBlockPre rt S frameSize bufOff kind FrameAt T tbs off y a Fresh d0 σ lines t m0)
    (hS8 : 8 ≤ S) {l : Label} (hl : l ∈ runtimeSyms) : Apart (Fragment.fragBase m0) (frameSize + 8) (gotAddr l) 8 := by
  have hstk : StackOk m0 S := h.2.2.2.2.1
  have hnw : NoWrap (rspOf m0) frameSize := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgw : NoWrap (gotAddr l) 8 := (h.2.2.2.2.2.2.1.2.2.1 l hl).2.1
  refine Fragment.apart_of_disjoint (by omega) (by decide) (frame_noWrap hstk hS8 hnw) hgw fun p hf hp => ?_
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hgw hp
  have hoff := h.2.2.2.2.2.2.2.2.2.1 (gotAddr l + BitVec.ofNat 64 i)
  rcases inFrameB_cases hS8 hstk hnw hf with hs | hs
  · exact ne_got_of_offRt (hoff (.inr (.inl (scratchRet_of_scratch hs)))) hl hi rfl
  · exact ne_got_of_offRt (hoff (.inr (.inr hs))) hl hi rfl

end

/-! ## The start -/

section
variable [Host] {rt : Runtime} {S frameSize bufOff : Nat} {kind : TableKind}
  {FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {y : FillEnv} {a : FillArgs} {Fresh : BitVec 64 → Prop} {d0 : DataMem} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {t : Nat}
  {m0 : MachineData}

/-- **The piece's start is at its first cut** `c`, ghosts `g` (below 18 the fixed ones): region 0 the frame region,
every other region nonempty, not wrapping and of bytes the claims read, or one of the runtime's GOT slots (`gotAddr`,
8 bytes); one that is not read-only apart from the others but the frame; the cut's registers, words, labels, aliases,
vector registers and bounds; no born region; the facts. -/
theorem start_of_preG (h : FillBlockPre rt S frameSize bufOff kind FrameAt T tbs off y a Fresh d0 σ lines t m0)
    (hS8 : 8 ≤ S) {k : Nat} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    (hg : ∀ j < 18, g j = fixedG m0 8 j) (h0 : c.rs[0]? = some (17, frameSize + 8))
    (hdis : ∀ r r' b b' n n', 0 < r → 0 < r' → r ∉ c.ro → r ≠ r' → (c.regions g)[r]? = some (b, n) →
      (c.regions g)[r']? = some (b', n') → b.toNat + n ≤ b'.toNat ∨ b'.toNat + n' ≤ b.toNat)
    (hrd : ∀ r b n, 0 < r → (c.regions g)[r]? = some (b, n) →
      (0 < n ∧ NoWrap b n ∧ ∀ i < n, FillReads kind y a (b + BitVec.ofNat 64 i)) ∨
        ∃ l ∈ runtimeSyms, b = gotAddr l ∧ n = 8)
    (hr : ∀ p ∈ c.regs, m0.regs.get64 p.1 = p.2.eval (c.envAt k g m0))
    (hk : ∀ w ∈ c.words, ∀ i < w.n,
      m0.dmem.get? ((c.envAt k g m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (c.envAt k g m0)) i))
    (hl : ∀ p ∈ c.labels, (c.envAt k g m0).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (ha : ∀ p ∈ c.aliases,
      p.1.eval (c.envAt k g m0) = (c.envAt k g m0).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ c.vregs, VecOk (c.envAt k g m0) p.2 (m0.zmms.get512 p.1))
    (hb : ∀ p ∈ c.bounds, (p.1.eval (c.envAt k g m0)).toNat < p.2)
    (hborn : c.born = []) (hP : P g m0) :
    At2 k m0 8 (OutB S frameSize σ T lines m0) H c P g ⟨m0, Host.addrOf (k + c.i)⟩ := by
  have hstk : StackOk m0 S := h.2.2.2.2.1
  have hmap : Mapped m0.dmem (rspOf m0) frameSize := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hnw : NoWrap (rspOf m0) frameSize := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hinv : FillInv kind y a Fresh d0 m0.dmem := h.2.1
  have hgot : GotSlots σ m0.dmem := h.2.2.2.2.2.2.1.2.2
  have hr0 : (c.regions g)[0]? = some (Fragment.fragBase m0, frameSize + 8) := by
    rw [Cut.regions_get, h0]
    simp only [Option.map_some, hg 17 (by decide)]
    rfl
  -- a region is the frame (`0`), bytes the claims read or a GOT slot
  have hcase : ∀ r b n, (c.regions g)[r]? = some (b, n) →
      (r = 0 ∧ b = Fragment.fragBase m0 ∧ n = frameSize + 8) ∨
        (0 < r ∧ 0 < n ∧ NoWrap b n ∧ ∀ i < n, FillReads kind y a (b + BitVec.ofNat 64 i)) ∨
        (0 < r ∧ ∃ l ∈ runtimeSyms, b = gotAddr l ∧ n = 8) := by
    intro r b n hrb
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · rw [hr0, Option.some.injEq, Prod.mk.injEq] at hrb
      exact .inl ⟨rfl, hrb.1.symm, hrb.2.symm⟩
    · exact .inr ((hrd r b n hpos hrb).imp (fun h => ⟨hpos, h⟩) fun h => ⟨hpos, h⟩)
  have hwf : (c.envAt k g m0).WFRo := by
    refine ⟨fun r b n hrb => ?_, fun r b n hrb i hi => ?_, fun r r' b b' n n' hnro hne hrb hrb' => ?_⟩
    · rcases hcase r b n hrb with ⟨-, rfl, rfl⟩ | ⟨-, -, hw, -⟩ | ⟨-, l, hl, rfl, rfl⟩
      · exact frame_noWrap hstk hS8 hnw
      · exact hw
      · exact (hgot.1 l hl).2.1
    · rcases hcase r b n hrb with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hrd'⟩ | ⟨-, l, hl, rfl, rfl⟩
      · exact frame_isSome hS8 hstk hnw hmap (inRange_off _ hi)
      · exact FillInv.isSome hinv (hrd' i hi)
      · exact (hgot.1 l hl).1.1 i hi
    · -- a region past the frame is apart from it
      have hfr : ∀ r b n, 0 < r → (c.regions g)[r]? = some (b, n) →
          Apart (Fragment.fragBase m0) (frameSize + 8) b n := fun r b n hpos hrb => by
        rcases hrd r b n hpos hrb with ⟨hn, hw, hrd'⟩ | ⟨l, hl, rfl, rfl⟩
        · exact frame_apart_reads h hS8 hn hw hrd'
        · exact frame_apart_got h hS8 hl
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · obtain ⟨-, rfl, rfl⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ := hcase 0 b n hrb
        · exact hfr r' b' n' (Nat.pos_of_ne_zero (Ne.symm hne)) hrb'
        all_goals exact absurd h0 (Nat.lt_irrefl 0)
      · rcases Nat.eq_zero_or_pos r' with rfl | hpos'
        · obtain ⟨-, rfl, rfl⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ := hcase 0 b' n' hrb'
          · have := hfr r b n hpos hrb
            unfold Apart at this
            omega
          all_goals exact absurd h0 (Nat.lt_irrefl 0)
        · exact hdis r r' b b' n n' hpos hpos' hnro hne hrb hrb'
  refine start_at hg hwf hr hk hl ha hv hb (fun r b n hrb i hi => ?_) hborn hP
  rcases hcase r b n hrb with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hrd'⟩ | ⟨-, l, hl, rfl, rfl⟩
  · exact outB_frame (inRange_off _ hi)
  · exact not_outB_of_fillReads h (hrd' i hi)
  · exact not_outB_of_got h hl hi

/-- **The piece's start is at its first cut** `c`, every region past the frame of bytes the claims read
(`start_of_preG`). -/
theorem start_of_pre (h : FillBlockPre rt S frameSize bufOff kind FrameAt T tbs off y a Fresh d0 σ lines t m0)
    (hS8 : 8 ≤ S) {k : Nat} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    (hg : ∀ j < 18, g j = fixedG m0 8 j) (h0 : c.rs[0]? = some (17, frameSize + 8))
    (hdis : ∀ r r' b b' n n', 0 < r → 0 < r' → r ∉ c.ro → r ≠ r' → (c.regions g)[r]? = some (b, n) →
      (c.regions g)[r']? = some (b', n') → b.toNat + n ≤ b'.toNat ∨ b'.toNat + n' ≤ b.toNat)
    (hrd : ∀ r b n, 0 < r → (c.regions g)[r]? = some (b, n) →
      0 < n ∧ NoWrap b n ∧ ∀ i < n, FillReads kind y a (b + BitVec.ofNat 64 i))
    (hr : ∀ p ∈ c.regs, m0.regs.get64 p.1 = p.2.eval (c.envAt k g m0))
    (hk : ∀ w ∈ c.words, ∀ i < w.n,
      m0.dmem.get? ((c.envAt k g m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (c.envAt k g m0)) i))
    (hl : ∀ p ∈ c.labels, (c.envAt k g m0).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (ha : ∀ p ∈ c.aliases,
      p.1.eval (c.envAt k g m0) = (c.envAt k g m0).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ c.vregs, VecOk (c.envAt k g m0) p.2 (m0.zmms.get512 p.1))
    (hb : ∀ p ∈ c.bounds, (p.1.eval (c.envAt k g m0)).toNat < p.2)
    (hborn : c.born = []) (hP : P g m0) :
    At2 k m0 8 (OutB S frameSize σ T lines m0) H c P g ⟨m0, Host.addrOf (k + c.i)⟩ :=
  start_of_preG h hS8 hg h0 hdis (fun r b n hr hrb => .inl (hrd r b n hr hrb)) hr hk hl ha hv hb hborn hP

end

/-! ## A leaf's memory -/

section
variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **Memory at a leaf** from cut `A` whose writes lie in `lim`: the start's, but at `A`'s dirty ranges and the
leaf's, the heap part, the outer memory and the bytes unmapped at the start. -/
theorem leaf_same (hA : At2 k m0 8 Out H A P g st) {Sy : SState} {d : MachineData}
    (hm : Match (A.envAt k g st.data) Sy d) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) :
    Kept m0.dmem d.dmem ∧ SameOutside m0.dmem d.dmem
      (fun q => InLim (A.envAt k g st.data) (A.dirty ++ lim) q ∨ H g q ∨ Out q ∨ Unm m0 q) := by
  refine ⟨hA.kept.trans (hm.kept_ro hA.wf), (hA.frame.trans (hm.sameOutside_within hA.wf hw)).mono fun q h => ?_⟩
  rcases h with (h | h | h | h) | h
  · exact .inl (inLim_append.mpr (.inl h))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact .inl (inLim_append.mpr (.inr h))

end

/-! ## The end -/

section
variable [Kraken.Labels] {rt : Runtime} {S frameSize bufOff : Nat} {kind : TableKind}
  {FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {y : FillEnv} {a : FillArgs} {Fresh : BitVec 64 → Prop} {d0 : DataMem} {σ σ' : RtState} {lines : Nat → BitVec 64 × Nat} {t : Nat}
  {m0 m : MachineData}

/-- **`FillBlockPost` at the end** `m`: memory changed only at `W`, in the frame region, at `Hp`, in `TABLES`' 56
bytes, in the outer memory and in bytes unmapped at the start; the runtime at `σ'` (`BlockRtAt`, the hole left alone
among it); RSP and the direction flag; the buffer, the live slots and the registers. -/
theorem post_of (h : FillBlockPre rt S frameSize bufOff kind FrameAt T tbs off y a Fresh d0 σ lines t m0) (hS8 : 8 ≤ S)
    {keep : List (Nat × Nat)} {regs : List Reg64} {W Hp : BitVec 64 → Prop}
    (hs : SameOutside m0.dmem m.dmem (fun q => W q ∨ Hp q ∨ OutB S frameSize σ T lines m0 q ∨ Unm m0 q))
    (hW : ∀ q, W q → InFrameB m0 frameSize q) (hH : ∀ q, Hp q → T56 q) (hk : Kept m0.dmem m.dmem)
    (hrsp : rspOf m = rspOf m0) (hdf : m.df = false) (hrt : BlockRtAt rt T tbs off σ lines m0.dmem σ' m.dmem)
    (hbuf : BufAt m.dmem (rspOf m0 + BitVec.ofNat 64 bufOff) (blockOut kind a t))
    (hkeep : ∀ o ∈ keep, ∀ i < o.2, m.dmem.get? (rspOf m0 + BitVec.ofNat 64 (o.1 + i)) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 (o.1 + i)))
    (hregs : ∀ r ∈ regs, reg m r = reg m0 r) :
    FillBlockPost rt S frameSize bufOff keep regs kind T tbs off a σ lines t m0 m := by
  have hstk : StackOk m0 S := h.2.2.2.2.1
  have hnw : NoWrap (rspOf m0) frameSize := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hrsp, hdf, hk, hbuf, hkeep, hregs, σ', hrt.rtStep rfl rfl, hrt.heap,
    gPowTablesMem_mono hrt.tables.2 fun _ _ => trivial, hrt.newLive, hrt.keep, fun h0 b hb i hi => ?_,
    fun q hq => ?_, hrt.kept56, hrt.hole⟩
  · rcases hrt.blocks b hb with hb0 | hnew
    · rw [h0] at hb0
      cases hb0
    · exact hnew _ (inRange_off _ hi)
  · by_cases hg : InRegions (gPowBlocks m0.dmem) q
    · exact hrt.same0 q hg
    refine hs q fun hc => hq ?_
    rcases hc with hc | hc | ⟨hc | hc | hc, -⟩ | hc
    · exact (inFrameB_cases hS8 hstk hnw (hW q hc)).imp_right .inl
    · exact .inr (.inr (.inl (hH q hc)))
    · exact .inl hc
    · exact .inr (.inr (.inr hc))
    · exact absurd hc hg
    · exact .inr (.inr (.inr (.inr (.inl hc))))

end

end

end ProverAsm.Layout.FillJob.Block
