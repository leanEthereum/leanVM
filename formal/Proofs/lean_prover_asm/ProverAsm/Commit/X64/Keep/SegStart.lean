module

public import ProverAsm.Contract.Commit.MerkleBuilderRep
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Commit.X64.Keep.Sink

/-!
# A sink call's first boundary: `absorb`'s precondition from the model's representation

At `absorb`'s entry in a sink call of the linearizable dispatch, other claims may be mid-block, so the
precondition `absorb`'s segments take is `AbsorbPreW` (the counters' `Stage` dropped), with the blocks
done read from the flags in memory (`flagsDone`). This module derives it from what the call's state
gives:

- `flagsAtW_of_rep`: memory that represents a configuration of the absorbs' run (`MerkleInst.Rep`)
  holds its flags as `FlagsAtW` states them, the blocks done those whose flag is set;
- `regions_of_rep`: the builder's regions, the flags, the rows, the tables and the `call_mut` slot are
  `Regions`, from the sink's invariant (`MerkleInv`: the builder's and the tables' regions apart, not
  wrapping), the flags in `Arena`, each byte of them off the stack, none of the runtime's and apart from
  its GOT slots (`Safe`), and the rows apart from the builder and the flags;
- `apreW_of_rep`: `AbsorbPreW` at a state whose memory meets the invariant and represents `x`, the
  builder `x`'s (`builderAt_of_rep`), the flags `flagsOf`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Absorb

@[expose] public section

open Classical in
/-- **The blocks the flags in `d` mark done**: once the `Once` word is complete, the flags below their
count whose byte is not `0`; none before. -/
noncomputable def flagsDone (p : BitVec 64) (d : DataMem) (g : Nat) : Bool :=
  decide (OnceDone p d ∧ g < flagsLen p d ∧ flagByte p d g ≠ 0)

section
variable {cx : Ctx} {p np up : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
  {Arena Free : BitVec 64 → Prop} {d0 d : DataMem} {f0 : Nat} {ls : Claim → MLoc} {x : MerkleConf}

open Classical in
/-- **The flags of a represented configuration**: memory that represents `x` holds its flags as
`FlagsAtW` states them for `x`'s builder, the flags `flagsOf`, the blocks done `flagsDone`. -/
theorem flagsAtW_of_rep (hL : Layout p np uptr N cut Arena Free)
    (hR : Rep cx p np uptr N cut d0 Arena Free f0 (d, ls) x) :
    FlagsAtW d x.1 (flagsOf p d) (flagsDone p d) := by
  obtain ⟨B0, C, B, φ, hrun⟩ := hR.2.2.2.2.2
  have hinv := hrun.inv
  refine ⟨hinv.cut ▸ cx.sh.c_le, ?_⟩
  unfold flagsOf
  by_cases ho : OnceDone p d
  · rw [ite_eq_left ho]
    have hlen : flagsLen p d = cx.G0 := (len_word hL.hdr hR ((onceDone_iff hL.hdr hR).mp ho)).2
    refine ⟨cx.sh.b, ?_, hinv.cut ▸ cx.sh.c_le_b, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
    · rw [hlen, G0_mul, hinv.numLeaves]
    · have e := (hR.2.2.2.1 ho).2.2 g hg
      simp only [OutFlags] at e
      have hb : flagByte p d g = if AtStart (x.2 g) then 0 else 1 := by
        simp only [flagByte]; rw [e]; rfl
      simp only [flagsDone, hb, off]
      rw [e]
      by_cases hs : AtStart (x.2 g) <;> simp [hs, ho, hg]
    · simp [flagsDone, Nat.not_lt.mpr hg]
  · rw [ite_eq_right ho]
    intro g
    simp [flagsDone, ho]

end

/-! ## The regions -/

/-- Two nonempty regions, the bytes of one all `P` and of the other none, are apart. -/
theorem apart_of_bytes {P : BitVec 64 → Prop} {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k)
    (ha : ∀ i < n, P (a + BitVec.ofNat 64 i)) (hb : ∀ i < k, ¬ P (b + BitVec.ofNat 64 i)) : Apart a n b k :=
  ProverAsm.Bus.X64.LayoutTables.apart_of_sep hn hk ha hb

section
variable [Kraken.Labels] {σ : RtState} {m : MachineData} {S : Nat}

/-- A byte a call's regions may hold: off its stack, none of the runtime's and apart from its GOT slots
(what `SinkCallAt` gives of the job's bytes `J`). -/
def Safe (σ : RtState) (m : MachineData) (S : Nat) (q : BitVec 64) : Prop :=
  ¬ scratchRet m S q ∧ ¬ σ.own q ∧ GotApart q 1

/-- A region of safe bytes that does not wrap is off the stack, none of the runtime's and apart from its
GOT slots. -/
theorem region_of_safe {a : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap a n)
    (h : ∀ i < n, Safe σ m S (a + BitVec.ofNat 64 i)) :
    OffStack m S a n ∧ (∀ i < n, ¬ σ.own (off a i)) ∧ GotApart a n := by
  have hap : Apart a n (rspOf m - BitVec.ofNat 64 S) (S + 8) :=
    apart_of_bytes (P := fun q ↦ ¬ scratchRet m S q) hn (Nat.succ_pos _) (fun i hi ↦ (h i hi).1)
      fun i hi h' ↦ h' (Runtime.inRange_add hi)
  refine ⟨⟨hnw, hap⟩, fun i hi ↦ (h i hi).2.1, fun l hl i hi hq ↦ ?_⟩
  have hq' := (Sym.inRange_iff hnw).mp hq
  obtain ⟨j, hj, e⟩ := NativeRustcX64.Sym.Cfg.addr_of_range hq'.1 hq'.2
  have hg := (h j hj).2.2 l hl i hi
  rw [← e] at hg
  exact hg (by simp [InRange])

end

/-! ## The builder's regions, byte by byte -/

/-- A byte of `n` slices of `w` bytes from `a` is in one of them. -/
theorem inRange_slice {a q : BitVec 64} {w n : Nat} (hw : 0 < w) (h : InRange a (w * n) q) :
    ∃ u < n, InRange (a + BitVec.ofNat 64 (w * u)) w q := by
  unfold InRange at h ⊢
  refine ⟨(q - a).toNat / w, Nat.div_lt_of_lt_mul h, ?_⟩
  have h1 := Nat.mod_lt (q - a).toNat hw
  have h2 := Nat.mod_add_div (q - a).toNat w
  have hk := (q - a).isLt
  generalize w * ((q - a).toNat / w) = v at *
  have := a.isLt; have := q.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at *
  omega

section
variable {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
  {tabs : List (BitVec 64 × List UInt8)}

/-- A byte of a region of the builder or the tables (`merkleRegions`) is in the header or the builder's own
memory. -/
theorem merkleRegions_own {r : BitVec 64 × Nat} (hr : r ∈ merkleRegions p base units uptr N cut tabs)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) : InRange p mbBytes q ∨ MerkleOwn p base units uptr N cut tabs q := by
  simp only [merkleRegions, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hr
  rcases hr with (rfl | rfl | rfl | ⟨j, hj, rfl⟩) | ⟨t, ht, rfl⟩
  · exact .inl hq
  · exact .inr (.inr (.inr (.inl hq)))
  · obtain ⟨j, hj, h⟩ := inRange_slice (by decide) hq
    exact .inr (.inr (.inl ⟨j, by omega, h⟩))
  · obtain ⟨u, hu, h⟩ := inRange_slice (by decide) hq
    exact .inr (.inr (.inr (.inr (.inl (.inr ⟨j, u, ⟨by omega, hu⟩, h⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨t, ht, hq⟩))))

/-- The builder's and the tables' regions are nonempty: the tree has `2^h` leaves cut at most at `h`, and
each table has a byte. -/
theorem merkleRegions_pos {d : DataMem} {lh : LeafHasher} (hM : MerkleAt d p base units uptr N cut lh)
    (htp : ∀ t ∈ tabs, 0 < t.2.length) {r : BitVec 64 × Nat}
    (hr : r ∈ merkleRegions p base units uptr N cut tabs) : 0 < r.2 := by
  obtain ⟨h, rfl, -⟩ := hM.pow
  have hc := hM.cut_le
  rw [Nat.log2_two_pow] at hc
  simp only [merkleRegions, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hr
  rcases hr with (rfl | rfl | rfl | ⟨j, hj, rfl⟩) | ⟨t, ht, rfl⟩
  · show 0 < mbBytes
    decide
  · show 0 < 32 * ((2 * 2 ^ h) >>> cut - 1)
    rw [Nat.shiftRight_eq_div_pow, show 2 * 2 ^ h = 2 ^ (h + 1) by rw [Nat.pow_succ, Nat.mul_comm],
      Nat.pow_div (by omega) (by decide)]
    have := Nat.one_lt_two_pow (n := h + 1 - cut) (by omega)
    omega
  · show 0 < 16 * (Nat.log2 (2 ^ h) + 1)
    omega
  · rw [Nat.log2_two_pow] at hj
    show 0 < 8 * ((2 ^ h >>> j + unitSize - 1) / unitSize)
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by decide)]
    have := Nat.two_pow_pos (h - j)
    simp only [unitSize]
    omega
  · exact htp t ht

/-- The builder's regions and the tables: the builder's (`merkleRegions` without tables), then the tables'. -/
theorem merkleRegions_append :
    merkleRegions p base units uptr N cut tabs =
      merkleRegions p base units uptr N cut [] ++ tabs.map fun t ↦ (t.1, t.2.length) := by
  simp [merkleRegions]

/-- **`absorb`'s builder's regions are the sink's**: for the builder `st` of `N` leaves cut at `cut`, level
`j`'s counters at `uptr j = ups[j]`, the builder's regions are `merkleRegions`' without tables, then the
flags'. -/
theorem builderRegions_eq {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)}
    {st : Builder} (hn : st.numLeaves = N) (hc : st.cut = cut) (hlen : ups.length = Nat.log2 N + 1)
    (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j]) :
    builderRegions p np up ups fp st = merkleRegions p np up uptr N cut [] ++ fp.toList := by
  have hm : ((List.range (Nat.log2 N + 1)).map fun j ↦ (ups.getD j 0, 8 * unitCount st j)) =
      (List.range (Nat.log2 N + 1)).map fun j ↦ (uptr j, 8 * unitsOf N j) := by
    refine List.map_congr_left fun j hj ↦ ?_
    have hj' : j < ups.length := by rw [hlen]; exact List.mem_range.mp hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some, ← huptr j hj']
    simp only [unitsOf, unitCount, Builder.width, show unitNodes = unitSize from rfl, hn]
  simp only [builderRegions, merkleRegions, hn, hc, hlen, nodesLen, List.map_nil, List.append_nil,
    List.cons_append, hm, show builderBytes = mbBytes from rfl]

end

/-! ## `absorb`'s regions from the call's -/

section
variable [Kraken.Labels] {σ : RtState} {m : MachineData} {S : Nat} {cx : Ctx} {p np up : BitVec 64}
  {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)}
  {Arena Free : BitVec 64 → Prop} {d0 : DataMem} {f0 : Nat} {ls : Claim → MLoc} {x : MerkleConf}
  {ups : List (BitVec 64)} {xs : List K} {sb : List UInt8}

/-- The tables the sink's invariant holds for `absorb`: `absorbTables` at their labels, then the bytes `sb`
of the `call_mut` slot `OnceLock::initialize` calls through. -/
def absorbTabs (sb : List UInt8) : List (BitVec 64 × List UInt8) :=
  absorbTables.map (fun t ↦ ((Kraken.label! t.1).toBitVec, t.2)) ++ [(claimOnceSlot.1, sb)]

theorem absorbTabs_regions (hsb : sb.length = 8) :
    (absorbTabs sb).map (fun t ↦ (t.1, t.2.length)) =
      ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot] := by
  simp [absorbTabs, ProverAsm.Statement.tableRegions, hsb, claimOnceSlot]

theorem absorbTabs_pos (hsb : sb.length = 8) : ∀ t ∈ absorbTabs sb, 0 < t.2.length := by
  have h : ∀ t ∈ absorbTables, 0 < t.2.length := by decide +kernel
  simp only [absorbTabs, List.mem_append, List.mem_map, List.mem_singleton]
  rintro t (⟨t', ht', rfl⟩ | rfl)
  · exact h t' ht'
  · rw [hsb]; decide

omit [Kraken.Labels] in
/-- The flags of `flagsOf` are `G0` bytes of `Arena`, not wrapping, when represented. -/
theorem flags_of_rep (hL : Layout p np uptr N cut Arena Free)
    (hR : Rep cx p np uptr N cut d0 Arena Free f0 (m.dmem, ls) x) {f : BitVec 64 × Nat}
    (hf : f ∈ (flagsOf p m.dmem).toList) :
    OnceDone p m.dmem ∧ f = (flagsPtr p m.dmem, flagsLen p m.dmem) ∧ 0 < f.2 ∧ NoWrap f.1 f.2 ∧
      ∀ i < f.2, Arena (f.1 + BitVec.ofNat 64 i) := by
  unfold flagsOf at hf
  by_cases ho : OnceDone p m.dmem
  · rw [ite_eq_left ho] at hf
    obtain rfl := List.mem_singleton.mp hf
    have hlen : flagsLen p m.dmem = cx.G0 := (len_word hL.hdr hR ((onceDone_iff hL.hdr hR).mp ho)).2
    obtain ⟨hnw, har, -⟩ := hR.2.2.2.1 ho
    exact ⟨ho, rfl, by rw [hlen]; exact Nat.two_pow_pos _, hnw, har⟩
  · rw [ite_eq_right ho] at hf
    simp at hf

/-- **`absorb`'s regions from the call's**: the rows (off the stack, none of the runtime's, apart from its
GOT slots, `hrows`, and none of their bytes the builder's or the flags', `hrb`), the builder's regions and the
flags (`flagsOf`), the tables and the `call_mut` slot (`absorbTabs`), for memory that meets the sink's
invariant and represents `x`, each byte of the builder's and the tables' regions (`hown`) and of the flags
(`hfl`) a byte the call's regions may hold (`Safe`). -/
theorem regions_of_rep (hL : Layout p np uptr N cut Arena Free)
    (hI : MerkleInv p np up uptr N cut lh (absorbTabs sb) Arena Free m.dmem)
    (hR : Rep cx p np uptr N cut d0 Arena Free f0 (m.dmem, ls) x) (hsb : sb.length = 8)
    (hlen : ups.length = Nat.log2 N + 1) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j])
    (hown : ∀ r ∈ merkleRegions p np up uptr N cut (absorbTabs sb), ∀ q, InRange r.1 r.2 q → Safe σ m S q)
    (hfl : OnceDone p m.dmem → ∀ i < flagsLen p m.dmem, Safe σ m S (flagsPtr p m.dmem + BitVec.ofNat 64 i))
    (hxs : 0 < xs.length)
    (hrows : OffStack m S (reg m .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ σ.own (off (reg m .rdx) i)) ∧
      GotApart (reg m .rdx) (8 * xs.length))
    (hrb : ∀ i < 8 * xs.length, ¬ (InRange p mbBytes (off (reg m .rdx) i) ∨
      MerkleOwn p np up uptr N cut (absorbTabs sb) (off (reg m .rdx) i)) ∧
      ¬ (OnceDone p m.dmem ∧ InRange (flagsPtr p m.dmem) (flagsLen p m.dmem) (off (reg m .rdx) i))) :
    Regions σ m S ((reg m .rdx, 8 * xs.length) :: builderRegions p np up ups (flagsOf p m.dmem) x.1 ++
      ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot]) := by
  have hrep := hR.1
  have hM := hI.2.1
  rw [builderRegions_eq hrep.numLeaves_eq hrep.cut_eq hlen huptr, List.append_assoc, ← absorbTabs_regions hsb]
  have hMR := merkleRegions_append (p := p) (base := np) (units := up) (uptr := uptr) (N := N) (cut := cut)
    (tabs := absorbTabs sb)
  set B0 := merkleRegions p np up uptr N cut []
  set Tm := (absorbTabs sb).map fun t ↦ (t.1, t.2.length)
  set fp := (flagsOf p m.dmem).toList
  have hl : (reg m .rdx, 8 * xs.length) :: (B0 ++ fp) ++ Tm = (reg m .rdx, 8 * xs.length) :: (B0 ++ fp ++ Tm) := by
    simp
  rw [hl]
  have hpos := absorbTabs_pos hsb
  -- the builder's and the tables' regions
  have hmem : ∀ r, r ∈ B0 ++ fp ++ Tm → r ∈ merkleRegions p np up uptr N cut (absorbTabs sb) ∨ r ∈ fp := by
    intro r hr
    rw [hMR]
    simp only [List.mem_append] at hr ⊢
    tauto
  have hreg : ∀ r ∈ merkleRegions p np up uptr N cut (absorbTabs sb),
      OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ GotApart r.1 r.2 := fun r hr ↦
    region_of_safe (merkleRegions_pos hM hpos hr) (hI.2.2.2.2.1 r hr) fun i hi ↦
      hown r hr _ (Runtime.inRange_add hi)
  have hfreg : ∀ f ∈ fp, OffStack m S f.1 f.2 ∧ (∀ i < f.2, ¬ σ.own (off f.1 i)) ∧ GotApart f.1 f.2 := by
    intro f hf
    obtain ⟨ho, rfl, hp, hnw, -⟩ := flags_of_rep hL hR hf
    exact region_of_safe hp hnw (hfl ho)
  -- a byte of a region of the builder or the tables is neither the rows' nor `Arena`'s
  have hnA : ∀ r ∈ merkleRegions p np up uptr N cut (absorbTabs sb), ∀ i < r.2,
      ¬ Arena (r.1 + BitVec.ofNat 64 i) := fun r hr i hi hA ↦ by
    rcases merkleRegions_own hr (Runtime.inRange_add hi) with h | h
    · rw [eq_add_of_inRange h] at hA
      exact (hL.hdr _ h).2.1 hA
    · exact (hI.1 _ h).1 hA
  have hsymm : ∀ {r r' : BitVec 64 × Nat}, Apart r.1 r.2 r'.1 r'.2 → Apart r'.1 r'.2 r.1 r.2 :=
    fun h ↦ h.symm
  refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, ?_⟩⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hrows
    · rcases hmem r hr with hr | hr
      · exact hreg r hr
      · exact hfreg r hr
  · -- the rows are apart from every other region
    rcases hmem r hr with hr | hr
    · exact apart_of_bytes (P := fun q ↦ ¬ (InRange p mbBytes q ∨ MerkleOwn p np up uptr N cut (absorbTabs sb) q))
        (by omega) (merkleRegions_pos hM hpos hr) (fun i hi ↦ (hrb i hi).1)
        fun i hi h ↦ h (merkleRegions_own hr (Runtime.inRange_add hi))
    · obtain ⟨ho, rfl, hp, -, -⟩ := flags_of_rep hL hR hr
      exact apart_of_bytes (P := fun q ↦ ¬ (OnceDone p m.dmem ∧ InRange (flagsPtr p m.dmem) (flagsLen p m.dmem) q))
        (by omega) hp (fun i hi ↦ (hrb i hi).2) fun i hi h ↦ h ⟨ho, Runtime.inRange_add hi⟩
  · -- the others: the flags, then the builder's and the tables' regions
    have hperm : (B0 ++ fp ++ Tm).Perm (fp ++ merkleRegions p np up uptr N cut (absorbTabs sb)) := by
      rw [hMR, ← List.append_assoc]
      exact List.perm_append_comm.append_right Tm
    refine (hperm.pairwise_iff hsymm).mpr (List.pairwise_append.mpr ⟨?_, hI.2.2.2.2.2, fun f hf r hr ↦ ?_⟩)
    · rcases h : flagsOf p m.dmem with _ | f <;> simp [fp, h]
    · obtain ⟨-, -, hp, -, har⟩ := flags_of_rep hL hR hf
      exact apart_of_bytes (P := Arena) hp (merkleRegions_pos hM hpos hr) har (hnA r hr)

/-- `RtPre` reads only RSP and memory. -/
theorem rtPre_congr {rt : Runtime} {m1 : MachineData} (h : RtPre rt S σ m) (hrsp : rspOf m1 = rspOf m)
    (hd : m1.dmem = m.dmem) : RtPre rt S σ m1 := by
  unfold RtPre StackOk GotOffStack scratchRet at *
  rw [hrsp, hd]
  exact h

/-- **`absorb`'s precondition at a sink call, from the model's representation**: at `absorb`'s entry `m1`
after the closure's tail jump from a call of the sink (`SinkCallAt`) whose environment holds the builder `p`,
memory that meets the sink's invariant (the tables `absorbTabs`, the `call_mut` slot's bytes `sb` holding the
closure, `hvt`) and represents `x` holds `AbsorbPreW` of `x`'s builder, the flags `flagsOf` and the blocks
done `flagsDone`, given: the builder's own bytes the job's (`hJ`), its buffers and the flags blocks of the
job's heap (`hHb`, `hHf`), the flags off the call's stack (`hfS`), the tables aligned (`halign`), the leaf
hasher one `new` builds, the counters below `2^64`, the rows nonempty, below `2^63` bytes, from a leaf at
most the leaf count, and the GOT slot of `__errno_location` in place (`herr`: no clause of the call or of the sink's
invariant speaks of it). -/
theorem apreW_of_call {rt : Runtime} {sink : Sink} {J : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} {first : Nat} {m1 : MachineData}
    (hc : SinkCallAt rt S sink J H σ first xs m) (ht : ProverAsm.Commit.X64.Keep.Sink.Tail m m1) (hp : reg m1 .rdi = p)
    (hL : Layout p np uptr N cut Arena Free)
    (hI : MerkleInv p np up uptr N cut lh (absorbTabs sb) Arena Free m.dmem)
    (hR : Rep cx p np uptr N cut d0 Arena Free f0 (m.dmem, ls) x) (hlh : cx.lh = lh) (hleaf : LeafOk lh)
    (hsb : sb.length = 8) (hvt : BytesAt m.dmem claimOnceSlot.1 sb → ClaimOnceVtableAt m.dmem)
    (halign : ∀ t ∈ absorbTables, (Kraken.label! t.1).toBitVec.toNat % ProverAsm.Statement.tableAlign t.1 = 0)
    (hlen : ups.length = Nat.log2 N + 1) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j])
    (hu : ∀ j u, InUnits N j u → x.1.units j u < 2 ^ 64)
    (hJ : ∀ q, InRange p mbBytes q ∨ MerkleOwn p np up uptr N cut (absorbTabs sb) q → J q)
    (hHb : ∀ r ∈ (merkleRegions p np up uptr N cut []).tail, r ∈ H m.dmem)
    (hHf : OnceDone p m.dmem → (flagsPtr p m.dmem, flagsLen p m.dmem) ∈ H m.dmem)
    (hfS : OnceDone p m.dmem → ∀ i < flagsLen p m.dmem, ¬ scratchRet m S (flagsPtr p m.dmem + BitVec.ofNat 64 i))
    (hfirst : first ≤ N) (hxs : 0 < xs.length) (hxs63 : 8 * xs.length < 2 ^ 63)
    (herr : OnceErrnoOk S m (off p 304) ∧ ∀ i < 8, ¬ σ.own (off (gotAddr "__errno_location") i)) :
    AbsorbPreW rt S cx.sh.lanes σ x.1 np up ups (flagsOf p m.dmem) (flagsDone p m.dmem) first xs m1 := by
  obtain ⟨hrt, -, hrsi, hrcx, hks, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH⟩ := hc
  obtain ⟨hd, hdf1, -, hregs⟩ := ht
  have hrsp : rspOf m1 = rspOf m := by unfold rspOf; exact hregs .rsp (by decide)
  have hrdx : reg m1 .rdx = reg m .rdx := hregs .rdx (by decide)
  have hsr : ∀ q, scratchRet m1 S q ↔ scratchRet m S q := fun q ↦ by unfold scratchRet; rw [hrsp]
  have hrep := hR.1
  obtain ⟨B0, C, B, φ, hrun⟩ := hR.2.2.2.2.2
  have hown := hI.1
  have hbytes := hI.2.2.2.1
  have hnw := hI.2.2.2.2.1
  have hrt1 := rtPre_congr hrt hrsp hd
  -- the call's bytes: the job's are off the stack, none of the runtime's, apart from its GOT slots
  have hsafeJ : ∀ q, J q → Safe σ m1 S q := fun q hq ↦
    ⟨fun h ↦ hsJ q ((hsr q).mp h) hq, (hJo q hq).1, (hJo q hq).2⟩
  have hsafe : ∀ r ∈ merkleRegions p np up uptr N cut (absorbTabs sb), ∀ q, InRange r.1 r.2 q → Safe σ m1 S q :=
    fun r hr q hq ↦ hsafeJ q (hJ q (merkleRegions_own hr hq))
  -- the flags: a live block, off the stack
  have hfl : OnceDone p m.dmem → ∀ i < flagsLen p m.dmem, Safe σ m1 S (flagsPtr p m.dmem + BitVec.ofNat 64 i) :=
    fun ho i hi ↦ by
      have hlive := hHl _ (hHf ho)
      refine ⟨fun h ↦ hfS ho i hi ((hsr _).mp h), hrt.2.2.1.1 _ hlive i hi, fun l hl k hk hq ↦ ?_⟩
      exact hrt.2.2.2.2.1.2.1 _ hlive l hl k hk (InRange.of_off (hrt.2.2.1.2.2 _ hlive).2.1 (by omega) hq)
  have hregs' := regions_of_rep (m := m1) (σ := σ) (S := S) (xs := xs) hL (by rw [hd]; exact hI)
    (by rw [hd]; exact hR) hsb hlen huptr hsafe (by rw [hd]; exact hfl) hxs
    ⟨by unfold OffStack; rw [hrsp, hrdx]; exact hoff, by rw [hrdx]; exact hrown, by rw [hrdx]; exact hrgot⟩
    fun i hi ↦ by
      rw [hrdx, hd]
      exact ⟨fun h ↦ hrJ i hi (hJ _ h), fun ⟨ho, h⟩ ↦ hrH.1 i hi _ (hHf ho) h⟩
  rw [hd] at hregs'
  subst hp
  have hT : ∀ t ∈ absorbTables, ((Kraken.label! t.1).toBitVec, t.2) ∈ absorbTabs sb := fun t ht ↦
    List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hTr : ∀ t ∈ absorbTabs sb, (t.1, t.2.length) ∈ merkleRegions (reg m1 .rdi) np up uptr N cut (absorbTabs sb) :=
    fun t ht ↦ by
      rw [merkleRegions_append]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  refine ⟨hrt1, hdf1.trans hdf, by rw [hrsp]; exact hal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hxs63, ?_, ?_, hregs',
    ⟨⟨by rw [hd]; exact herr.1.1.1, herr.1.1.2.1, fun i hi hs ↦ herr.1.1.2.2 i hi ((hsr _).mp hs)⟩, herr.1.2⟩, herr.2⟩
  · rw [hd]; exact builderAt_of_rep hL hI hR hlh hlen huptr hu
  · rw [hd]; exact hI.mapped_hdr
  · rw [hd]; exact flagsAtW_of_rep hL hR
  · rw [hrun.inv.leaves, hlh]; exact hleaf
  · intro r hr hr0
    refine hHl r ?_
    rw [builderRegions_eq hrep.numLeaves_eq hrep.cut_eq hlen huptr] at hr
    rw [show merkleRegions (reg m1 .rdi) np up uptr N cut [] = (reg m1 .rdi, mbBytes) ::
      (merkleRegions (reg m1 .rdi) np up uptr N cut []).tail from rfl, List.cons_append, List.tail_cons,
      List.mem_append] at hr
    rcases hr with hr | hr
    · exact hHb r hr
    · obtain ⟨ho, rfl, -⟩ := flags_of_rep (m := m) hL hR hr
      exact hHf ho
  · rw [show reg m1 .rsi = reg m .rsi from hregs .rsi (by decide)]; exact hrsi
  · rw [hrep.numLeaves_eq]; exact hfirst
  · rw [show reg m1 .rcx = reg m .rcx from hregs .rcx (by decide)]; exact hrcx
  · rw [hrdx, hd]; exact hks
  · intro t ht
    have hr := hTr _ (hT t ht)
    have hpos := absorbTabs_pos hsb _ (hT t ht)
    refine ⟨⟨by rw [hd]; exact hbytes _ (hT t ht), halign t ht⟩, fun i hi ↦ ?_, hnw _ hr,
      (region_of_safe hpos (hnw _ hr) fun i hi ↦ hsafe _ hr _ (Runtime.inRange_add hi)).1.2⟩
    rw [hd]
    exact (hown _ (.inr (.inr (.inr (.inr ⟨_, hT t ht, Runtime.inRange_add hi⟩))))).2.2.2
  · rw [hd]; exact hvt (hbytes _ (List.mem_append_right _ List.mem_cons_self))

end

end

end ProverAsm.Commit.X64.Keep
