module

public import ProverAsm.Commit.X64.Keep.JMerkle
public import ProverAsm.Commit.X64.Keep.Loop
public import ProverAsm.Contract.Commit.MerkleBuilderRep
public import ProverAsm.Contract.Commit.MerkleAdmissible

/-!
# `commit_keeping`'s windows: the Merkle model's part of `J` and its step

The model's part of `J` for the Merkle sink (`merkleModel`): memory represents a configuration of the absorbs'
run (`MerkleInst.Rep`, from itself, the claims' states canonical), meets the sink's invariant, holds its builder,
its flags `flagsOf`, every task at its first step or done, after `i` of the `nw` windows of `tw` tasks the tasks
from `tw · (nw - i)` on done (the windows run from the top down), and the flags `done` the tasks past their first
step.

`sinkStep`: `J` one window on (`SinkStep`). The window's calls represent the absorbs of its blocks
(`sinkRun_canon`), the job's renaming keeps that (`rep_of_same`), and the dispatch's frame misses the builder's
header (a frame slot, `frame_not_out`), its nodes and counters (its regions, live blocks made of what the runtime
could change at the start, `heap_not_dispatch`) and its flags' block (the job's heap: handed out in the dispatch,
or live before and then none of the frame's), so memory after the dispatch represents it too
(`rep_reanchor`). The builder (`builderAt_of_rep`), its flags (`flagsAt_absorbAll`) and its blocks
(`BlocksOk`, the flags' block live in the job's heap) follow.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters

@[expose] public section

/-! ## The model -/

/-- **The Merkle model's part of `J`**, after `i` of the `nw` windows of `tw` tasks each: memory represents, from
itself, a configuration `x` with the canonical claims' states, meets the sink's invariant, holds `x`'s builder and
the flags `flagsOf`; every task is at its first step or done, the tree's tasks from `tw · (nw - i)` on done and
the others at their first step, the flags `done` the tasks past their first step. -/
def merkleModel (cx : Ctx) (p base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (lh : LeafHasher)
    (tabs : List (BitVec 64 × List UInt8)) (Arena Free : BitVec 64 → Prop) (tw nw : Nat) : JModel :=
  fun i st fp done d ↦ ∃ x : MerkleConf, MerkleInst.Rep cx p base uptr N cut d Arena Free 0 (d, canonLs x.2) x ∧
    MerkleInv p base units uptr N cut lh tabs Arena Free d ∧ x.1 = st ∧ fp = flagsOf p d ∧
    (∀ t, MerkleInst.AtStart (x.2 t) ∨ x.2 t = .done) ∧
    (∀ t < cx.G0, MerkleInst.AtStart (x.2 t) ↔ t < tw * (nw - i)) ∧
    ∀ t < cx.G0, done t = true ↔ ¬ MerkleInst.AtStart (x.2 t)

/-- **The Merkle model's part with the caller's facts `X`** about the builder and the blocks done after `i`
windows (the assembly's: the builder is the windows' blocks absorbed in order). -/
def merkleModelX (cx : Ctx) (p base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (lh : LeafHasher)
    (tabs : List (BitVec 64 × List UInt8)) (Arena Free : BitVec 64 → Prop) (tw nw : Nat)
    (X : Nat → Builder → (Nat → Bool) → Prop) : JModel :=
  fun i st fp done d ↦ merkleModel cx p base units uptr N cut lh tabs Arena Free tw nw i st fp done d ∧ X i st done

/-! ## The builder's regions -/

/-- The builder's regions but its slot and its flags. -/
def commonRegions (np up : BitVec 64) (ups : List (BitVec 64)) (st : Builder) : List (BitVec 64 × Nat) :=
  (np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)) :: (up, 16 * ups.length) ::
    (List.range ups.length).map fun j ↦ (ups.getD j 0, 8 * unitCount st j)

theorem regions_tail (p np up : BitVec 64) (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat))
    (st : Builder) : (builderRegions p np up ups fp st).tail = commonRegions np up ups st ++ fp.toList := rfl

/-- The common regions read only the builder's leaves and cut. -/
theorem commonRegions_congr {np up : BitVec 64} {ups : List (BitVec 64)} {st st' : Builder}
    (hn : st'.numLeaves = st.numLeaves) (hc : st'.cut = st.cut) :
    commonRegions np up ups st' = commonRegions np up ups st := by
  simp only [commonRegions, unitCount, Builder.width, hn, hc]

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {d : DataMem}
  {ups : List (BitVec 64)} {st : Builder}

/-- **The builder's nodes and counters are bytes of its regions.** -/
theorem inBuilder_common (hI : MerkleInv p base units uptr N cut lh tabs Arena Free d) (hK : ∃ K, N = 2 ^ K)
    (hn : st.numLeaves = N) (hc : st.cut = cut) (hups : ups.length = Nat.log2 N + 1)
    (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j]) {q : BitVec 64}
    (hq : InBuilder base uptr N cut q) : ∃ r ∈ commonRegions base units ups st, InRange r.1 r.2 q := by
  obtain ⟨K, rfl⟩ := hK
  have hnw := hI.2.2.2.2.1
  rcases hq with ⟨j, i, ⟨hcj, hjl, hi⟩, hr⟩ | ⟨j, u, ⟨hjl, hu⟩, hr⟩
  · have hjK : j ≤ K := by rw [Nat.log2_two_pow] at hjl; exact hjl
    have hsl := ProverAsm.Commit.X64.Absorb.slot_lt (k := K) hcj hjK hi
    have hb : NoWrap base (32 * nodesLen (2 ^ K) cut) :=
      hnw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    unfold NoWrap nodesLen at hb
    rw [ProverAsm.Commit.X64.Absorb.nodeAddr_eq base hcj] at hr
    have hm : (q - (base + BitVec.ofNat 64 (32 * (flatStart (2 ^ K) j - flatStart (2 ^ K) cut + i)))).toNat < 32 := hr
    refine ⟨_, List.mem_cons_self, ?_⟩
    show InRange base (32 * ((2 * st.numLeaves) >>> st.cut - 1)) q
    rw [eq_add_of_inRange hr, off, add_ofNat_add, hn, hc]
    have := base.isLt
    exact ProverAsm.Runtime.inRange_add (by omega)
  · have hj : j < ups.length := by omega
    have hcnt : unitsOf (2 ^ K) j = unitCount st j := by
      simp only [unitsOf, unitCount, Builder.width, hn, show unitNodes = unitSize from rfl]
    have hb : NoWrap (uptr j) (8 * unitsOf (2 ^ K) j) :=
      hnw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)))))
    unfold NoWrap at hb
    refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)), ?_⟩
    have hu' : u < unitsOf (2 ^ K) j := hu
    have hm : (q - (uptr j + BitVec.ofNat 64 (8 * u))).toNat < 8 := hr
    show InRange (ups.getD j 0) (8 * unitCount st j) q
    rw [eq_add_of_inRange hr, unitAddr, add_ofNat_add, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some, ← huptr j hj, ← hcnt]
    have := (uptr j).isLt
    exact ProverAsm.Runtime.inRange_add (by omega)

/-- **The builder's own memory**, with no tables, is its header or a byte of its regions: the units' slices,
the nodes' buffer, the nodes and counters. -/
theorem merkleOwn_common (hI : MerkleInv p base units uptr N cut lh [] Arena Free d) (hK : ∃ K, N = 2 ^ K)
    (hn : st.numLeaves = N) (hc : st.cut = cut) (hups : ups.length = Nat.log2 N + 1)
    (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j]) {q : BitVec 64}
    (hq : MerkleOwn p base units uptr N cut [] q) :
    InRange p mbBytes q ∨ ∃ r ∈ commonRegions base units ups st, InRange r.1 r.2 q := by
  have hnw := hI.2.2.2.2.1
  rcases hq with h | ⟨j, hj, hr⟩ | h | h | ⟨t, ht, -⟩
  · exact .inl h.1
  · have hw : NoWrap units (16 * (Nat.log2 N + 1)) :=
      hnw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    show InRange units (16 * ups.length) q
    rw [hups]
    exact InRange.of_off hw (by omega) hr
  · refine .inr ⟨_, List.mem_cons_self, ?_⟩
    show InRange base (32 * ((2 * st.numLeaves) >>> st.cut - 1)) q
    rw [hn, hc]
    exact h
  · exact .inr (inBuilder_common hI hK hn hc hups huptr h)
  · exact absurd ht List.not_mem_nil

/-- **Each region but the slot and the flags has a byte**, for a tree of `2^K` leaves cut at most at `K`. -/
theorem common_pos {K : Nat} (hn : st.numLeaves = 2 ^ K) (hc : st.cut ≤ K) (hups : ups.length = K + 1)
    {np up : BitVec 64} : ∀ r ∈ commonRegions np up ups st, 0 < r.2 := by
  intro r hr
  simp only [commonRegions, List.mem_cons, List.mem_map, List.mem_range] at hr
  rcases hr with rfl | rfl | ⟨j, hj, rfl⟩
  · show 0 < 32 * ((2 * st.numLeaves) >>> st.cut - 1)
    rw [hn, Nat.shiftRight_eq_div_pow, show 2 * 2 ^ K = 2 ^ (K + 1) by rw [Nat.pow_succ]; omega,
      Nat.pow_div (by omega) (by decide)]
    have : 2 ≤ 2 ^ (K + 1 - st.cut) :=
      (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ K + 1 - st.cut)).trans_eq' rfl
    omega
  · show 0 < 16 * ups.length
    omega
  · show 0 < 8 * unitCount st j
    have hw : 1 ≤ st.width j := by
      simp only [Builder.width, hn, Nat.shiftRight_eq_div_pow]
      rw [Nat.pow_div (by omega) (by decide)]
      exact Nat.one_le_two_pow
    have : 1 ≤ unitCount st j := by
      unfold unitCount
      exact (Nat.le_div_iff_mul_le (by decide)).mpr (by simp only [unitNodes]; omega)
    omega

/-- **The first byte of each region but the slot and the flags is the builder's own**: none of `Arena`. -/
theorem common_not_arena (hL : MerkleInst.Layout p base uptr N cut Arena Free)
    (hI : MerkleInv p base units uptr N cut lh tabs Arena Free d)
    (hn : st.numLeaves = N) (hc : st.cut = cut) (hups : ups.length = Nat.log2 N + 1)
    (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j]) :
    ∀ r ∈ commonRegions base units ups st, 0 < r.2 → ¬ Arena r.1 := by
  have self : ∀ {a : BitVec 64} {n : Nat}, 0 < n → InRange a n a := fun h ↦ by
    unfold InRange; rw [BitVec.sub_self]; exact h
  intro r hr h0
  simp only [commonRegions, List.mem_cons, List.mem_map, List.mem_range] at hr
  rcases hr with rfl | rfl | ⟨j, hj, rfl⟩
  · refine (hI.1 _ (.inr (.inr (.inl ?_)))).1
    rw [← hn, ← hc]; exact self h0
  · refine (hI.1 units (.inr (.inl ⟨0, Nat.zero_le _, ?_⟩))).1
    simp [InRange]
  · show ¬ Arena (ups.getD j 0)
    intro ha
    refine hL.arena _ ha ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, ← huptr j hj]
    refine .inr ⟨j, 0, ⟨by omega, ?_⟩, ?_⟩
    · have : 0 < unitCount st j := by simpa using h0
      simpa [unitCount, Builder.width, hn, show unitNodes = unitSize from rfl] using this
    · simp [unitAddr, InRange]

/-- **The invariant in memory that keeps the bytes it reads** and maps the builder's own memory (no tables). -/
theorem inv_of_own {d' : DataMem} (hi : MerkleInv p base units uptr N cut lh [] Arena Free d)
    (hm : ∀ q, InRange p mbBytes q ∨ MerkleOwn p base units uptr N cut [] q → (d.get? q).isSome → (d'.get? q).isSome)
    (h : ∀ q, MerkleRead p units N [] q → d'.get? q = d.get? q) :
    MerkleInv p base units uptr N cut lh [] Arena Free d' := by
  obtain ⟨hown, hat, hptr, -, hnw, hap⟩ := hi
  have hle : mbFlagsPtr + 8 ≤ mbBytes := by decide
  exact ⟨fun q hq ↦ let ⟨h1, h2, h3, h4⟩ := hown q hq; ⟨h1, h2, h3, hm q (.inr hq) h4⟩,
    hat.congr fun q hq ↦ (h q hq).symm,
    fun i hi ↦ hm _ (.inl (ProverAsm.Runtime.inRange_add (by omega))) (hptr i hi),
    fun t ht ↦ absurd ht List.not_mem_nil, hnw, hap⟩

/-- **The Merkle model's part reads only the builder** (`ModelFrame`) at `p` over `base`, `units` and the
counters' boxes `ups` (level `j`'s at `uptr j`): memory that agrees on the slot, the nodes and counters and the
flags' block represents the same configuration from itself (`rep_reanchor`) and
meets the invariant (the bytes it reads: the slot and the units' slices). -/
theorem merkleModelX_frame {tw nw : Nat} {X : Nat → Builder → (Nat → Bool) → Prop}
    (hK : ∃ K, N = 2 ^ K) (hups : ups.length = Nat.log2 N + 1)
    (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j]) :
    ModelFrame p base units ups (merkleModelX cx p base units uptr N cut lh [] Arena Free tw nw X) := by
  intro i st done fp d d' ⟨⟨x, hR, hI, hxs, hfp, hq, hst, hdn⟩, hX⟩ ha
  subst hxs hfp
  have hhdr : ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := fun i hi ↦
    ha _ ⟨_, List.mem_cons_self, ProverAsm.Runtime.inRange_add (n := builderBytes)
      (by unfold mbBytes at hi; omega)⟩
  have htail : ∀ r ∈ (builderRegions p base units ups (flagsOf p d) x.1).tail, ∀ q, InRange r.1 r.2 q →
      d'.get? q = d.get? q := fun r hr q hq ↦ ha q ⟨r, List.mem_cons_of_mem _ hr, hq⟩
  have hcom : ∀ r ∈ commonRegions base units ups x.1, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q :=
    fun r hr ↦ htail r (by rw [regions_tail]; exact List.mem_append_left _ hr)
  have hb : ∀ q, InBuilder base uptr N cut q → d'.get? q = d.get? q := fun q hq ↦
    let ⟨r, hr, hrq⟩ := inBuilder_common hI hK hR.1.numLeaves_eq hR.1.cut_eq hups huptr hq
    hcom r hr q hrq
  have hf : OnceDone p d → ∀ i < flagsLen p d,
      d'.get? (flagsPtr p d + BitVec.ofNat 64 i) = d.get? (flagsPtr p d + BitVec.ofNat 64 i) := fun ho i hi ↦ by
    have hnw : (flagsPtr p d).toNat + flagsLen p d ≤ 2 ^ 64 := (hR.2.2.2.1 ho).1
    refine htail (flagsPtr p d, flagsLen p d) ?_ _ (ProverAsm.Runtime.inRange_add hi)
    rw [regions_tail]
    refine List.mem_append_right _ ?_
    unfold flagsOf
    rw [ite_eq_left ho]
    exact List.mem_singleton_self _
  have hR' := rep_reanchor hR hhdr hb hf
  have hI' : MerkleInv p base units uptr N cut lh [] Arena Free d' := inv_of_own hI (fun q hq hm ↦ by
      have hmb : ∀ q, InRange p mbBytes q → d'.get? q = d.get? q := fun q h ↦
        ha q ⟨_, List.mem_cons_self, Nat.lt_of_lt_of_le h (show mbBytes ≤ builderBytes by decide)⟩
      rwa [hq.elim (hmb q) fun h ↦ (merkleOwn_common hI hK hR.1.numLeaves_eq hR.1.cut_eq hups huptr h).elim
        (hmb q) fun ⟨r, hr, hrq⟩ ↦ hcom r hr q hrq])
    fun q hq ↦ by
    rcases hq with ⟨i, hi, -, rfl⟩ | ⟨j, hj, hq⟩ | ⟨t, ht, -⟩
    · exact hhdr i hi
    · refine hcom (units, 16 * ups.length) (List.mem_cons_of_mem _ List.mem_cons_self) q ?_
      have hnw : NoWrap units (16 * (Nat.log2 N + 1)) :=
        hI.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [hups]
      exact ProverAsm.Runtime.InRange.of_off hnw (by omega) hq
    · exact absurd ht List.not_mem_nil
  have hfo : flagsOf p d' = flagsOf p d := by
    have hO : OnceDone p d' ↔ OnceDone p d := by unfold OnceDone; rw [hdr_word hhdr (by decide)]
    have hP : flagsPtr p d' = flagsPtr p d := by unfold flagsPtr; rw [hdr_word hhdr (by decide)]
    have hN : flagsLen p d' = flagsLen p d := hdr_word hhdr (by decide)
    unfold flagsOf
    by_cases ho : OnceDone p d
    · rw [ite_eq_left ho, ite_eq_left (hO.mpr ho), hP, hN]
    · rw [ite_eq_right ho, ite_eq_right fun h ↦ ho (hO.mp h)]
  exact ⟨⟨x, hR', hI', rfl, hfo.symm, hq, hst, hdn⟩, hX⟩

end

/-! ## Arithmetic of the windows -/

/-- **A window's tasks**: the blocks of `2^cb` rows of the window `w` of `2^(h - pb)` rows (from row
`2^(h - pb) · (w - 1)`) are the tasks `tw · (w - 1), …, tw · w - 1`, `tw = 2^(h - cb - pb)`. -/
theorem window_tasks {h cb pb w : Nat} {bs : List Nat} (hbb : cb + pb ≤ h)
    (hbl : Blocks (2 ^ (h - pb) * (w - 1)) (2 ^ (h - pb)) cb bs) :
    (bs.map (· / 2 ^ cb)).Perm (List.range' (2 ^ (h - cb - pb) * (w - 1)) (2 ^ (h - cb - pb))) := by
  have e1 : 2 ^ (h - pb) = 2 ^ (h - cb - pb) * 2 ^ cb := by
    rw [← Nat.pow_add]; congr 1; omega
  have hp : 0 < 2 ^ cb := Nat.two_pow_pos _
  have hn : 2 ^ (h - pb) / 2 ^ cb = 2 ^ (h - cb - pb) := by rw [e1, Nat.mul_div_cancel _ hp]
  have h1 := hbl.1.map (· / 2 ^ cb)
  rw [List.map_map, hn] at h1
  refine h1.trans (List.Perm.of_eq ?_)
  rw [List.range'_eq_map_range]
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply]
  rw [e1, Nat.mul_right_comm, ← Nat.add_mul, Nat.mul_div_cancel _ hp]

/-- **The flags' block is smaller than the window's buffer**: `G0` bytes, fewer than `8 · winWords`. -/
theorem G0_lt_win {cx : Ctx} [Kraken.Labels] {m0 : MachineData} {b : Nat} (hb : b ≤ 1) (h1 : 1 ≤ cx.sh.h)
    (hh : codeLogOf m0 = cx.sh.h) (hrw : 0 < rwOf m0) : cx.G0 < 8 * winWords m0 b := by
  unfold winWords
  rw [hh]
  have e : 2 ^ (cx.sh.h - b) * 2 ^ b = 2 ^ cx.sh.h := by rw [← Nat.pow_add]; congr 1; omega
  have h2 : 2 ^ b ≤ 2 := Nat.pow_le_pow_right (by decide) hb |>.trans_eq (by rfl)
  have hG : cx.G0 ≤ 2 ^ cx.sh.h :=
    show 2 ^ (cx.sh.h - cx.sh.b) ≤ _ from Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have h3 : 2 ^ (cx.sh.h - b) ≤ 2 ^ (cx.sh.h - b) * rwOf m0 := Nat.le_mul_of_pos_right _ hrw
  have h4 : 2 ^ cx.sh.h ≤ 2 * 2 ^ (cx.sh.h - b) := by
    rw [← e, Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ h2
  have h5 : 0 < 2 ^ (cx.sh.h - b) := Nat.two_pow_pos _
  omega

/-- The window's words fix the by-halves flag. -/
theorem winWords_inj [Kraken.Labels] {m0 : MachineData} {b b' : Nat} (hb : b ≤ 1) (hb' : b' ≤ 1)
    (h1 : 1 ≤ codeLogOf m0) (hrw : 0 < rwOf m0) (h : winWords m0 b = winWords m0 b') : b = b' := by
  unfold winWords at h
  have := Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_right hrw h)
  omega

/-! ## Bytes the dispatch's frame misses -/

/-- Two disjoint non-wrapping ranges of a byte or more are apart. -/
theorem apart_of_disjoint {a b : BitVec 64} {n m : Nat} (ha : NoWrap a n) (hb : NoWrap b m) (hn : 0 < n)
    (hm : 0 < m) (h : ∀ q, InRange a n q → ¬ InRange b m q) : Apart a n b m := by
  unfold NoWrap at ha hb
  unfold Apart
  refine Classical.byContradiction fun hc ↦ ?_
  by_cases hab : a.toNat ≤ b.toNat
  · exact h b ((inRange_iff ha).mpr ⟨hab, by omega⟩) ((inRange_iff hb).mpr ⟨le_rfl, by omega⟩)
  · exact h a ((inRange_iff ha).mpr ⟨le_rfl, by omega⟩) ((inRange_iff hb).mpr ⟨by omega, by omega⟩)

/-- Distinct live blocks are apart. -/
theorem apart_of_live {σ : RtState} {d : DataMem} (hla : LiveApart σ d) {r r' : BitVec 64 × Nat}
    (hr : r ∈ σ.live) (hr' : r' ∈ σ.live) (hne : r ≠ r') : Apart r.1 r.2 r'.1 r'.2 :=
  pairwise_of_mem (fun _ _ h ↦ by unfold Apart at h ⊢; omega) hla.2.1 hr hr' hne

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- **A worker's scratch cell is none of what the runtime could change at the start**: not the runtime's,
data memory, and off every start line. -/
theorem cell_not_rtMem (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {i : Nat} (hi : i < T)
    {q : BitVec 64} (hq : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) :
    ¬ RtMem σ0 T sc.lines m0.dmem q := by
  have htls := h.2.2.2.2.1.1.2.2.2.1 i hi
  rintro (ho | hu | ⟨j, hj, hl⟩)
  · exact (htls.2.2.2.1 q hq).1 ho
  · have := mapped_at htls.1.2.2.2.2.2.2.2.2.1 hq
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this
  · by_cases e : i = j
    · subst e; exact (htls.2.2.2.1 q hq).2 hl
    · exact htls.2.2.1 j hj e q (.inl hq) (.inr hl)

/-- **A byte of a live block off the scratches' lines, made of what the runtime could change at the start, is
none of the dispatch's memory** at a call from the frame's base: not the callee's stack, the pool's or a scratch
cell (protected or none of the runtime's at the start), not the runtime's, mapped. -/
theorem heap_not_dispatch (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    (hla : LiveApart σ d.dmem) {r : BitVec 64 × Nat} (hr : r ∈ σ.live) (hoff : OffLines T lines r)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) (hm : RtMem σ0 T sc.lines m0.dmem q) :
    ¬ DispatchMem Sr σ pool wp T { sc with lines := lines } d q := by
  have hF := h.2.2.1
  have hmapped : ¬ (d.dmem.get? q).isNone := fun hu ↦ by
    have := live_mapped hla hr hq
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this
  rintro (hs | ho | hu | hpm | (⟨i, hi, hc | hl⟩ | ho | hu))
  · have hs' : scratchRet d Sr q := inRange_mono hs (Nat.le_add_right _ _)
    obtain ⟨h1, h2⟩ := callee_old h hSr hd hs'
    exact rtMem_not_prot hm ⟨h1, h2, hF.stackScratch (Fragment.callee_scratchRet h.2.2.2.1.1 hSr hd hs')⟩
  · exact live_not_own hla hr hq ho
  · exact hmapped hu
  · have hpm0 := pool_start hrt hpm
    have hR := hF.written hpm0
    exact rtMem_not_prot hm ⟨hR.2.1, used_mapped h (hpm0.imp .inl fun ⟨hT, hl⟩ => lateMem_worker hT hl),
      fun ⟨r', hr', hin⟩ ↦ hR.2.2.2 ⟨r', List.mem_append_left _ hr', hin⟩⟩
  · exact cell_not_rtMem h hi hc hm
  · exact hoff i hi q hl hq
  · exact live_not_own hla hr hq ho
  · exact hmapped hu

omit [Kraken.Labels] in
/-- What the runtime could change at `σ`, along the fragment, is what it could change at the start. -/
theorem rtMem_back {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    (hk0 : KeptOff (RtMem σ0 T sc.lines m0.dmem) m0.dmem d)
    (hown : ∀ a, σ.own a → RtMem σ0 T sc.lines m0.dmem a)
    (hlines : ∀ i < T, ∀ a, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 a → RtMem σ0 T sc.lines m0.dmem a)
    {a : BitVec 64} (h : RtMem σ T lines d a) : RtMem σ0 T sc.lines m0.dmem a := by
  rcases h with ho | hu | ⟨i, hi, hl⟩
  · exact hown a ho
  · exact rtMem_of_none hk0 hu
  · exact hlines i hi a hl

/-- **A block made of what the runtime could change at the start was not live then, or was a start line.** -/
theorem fresh_of_rtMem (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {r : BitVec 64 × Nat}
    (h0 : 0 < r.2) (hm : ∀ a, InRange r.1 r.2 a → RtMem σ0 T sc.lines m0.dmem a) :
    r ∉ σ0.live ∨ r ∈ sc.blocks T := by
  by_cases hr : r ∈ σ0.live
  · have hla : LiveApart σ0 m0.dmem := h.2.2.2.1.2.2.1
    have hself : InRange r.1 r.2 r.1 := by unfold InRange; rw [BitVec.sub_self]; exact h0
    rcases hm r.1 hself with ho | hu | ⟨i, hi, hl⟩
    · exact absurd ho (live_not_own hla hr hself)
    · have := live_mapped hla hr hself
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
    · have hL := (h.2.2.2.2.1.1.2.2.2.1 i hi).2.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) (line_pos hl))
      by_cases e : r = lineBlock (sc.lines i)
      · exact .inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e.symm⟩)
      · exact absurd (live_not_both hla hr hL e hself hl) id
  · exact .inl hr

/-- A block apart from each line of the scratches, live with them. -/
theorem offLines_of_live {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : DataMem} (hla : LiveApart σ d)
    (htls : TlsScratch σ T sc.tbs sc.off lines d) {r : BitVec 64 × Nat} (hr : r ∈ σ.live)
    (hne : ∀ i < T, r ≠ lineBlock (lines i)) : OffLines T lines r := fun i hi _ hl hq ↦
  live_not_both hla ((htls i hi).2.1 (line_pos hl)) hr (fun e ↦ hne i hi e.symm) hl hq

/-! ## `J` one window on -/

/-- **`J` one window on** (`SinkStep`) for the Merkle sink's job at the builder's slot `1344(%rsp)`, its nodes
at `pin.np`, its units' slices at `pin.up` and level `j`'s counters at `pin.ups[j]` laid out apart (`Layout`),
the model's flags placed at `fa` (`hfa`) inside `Arena`, which is of the memory
the runtime could change at the start and off the table's blocks (`hA`); the job's heap holding the flags'
block once allocated (`hH`); `J`'s model part `merkleModelX`, the windows `2^pin.b` of `2^(h - b - pin.b)`
tasks each, the caller's facts `X` kept by each window's absorbs (`hX`). -/
theorem sinkStep (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {cx : Ctx} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher} {Arena Free : BitVec 64 → Prop}
    {Pre : Nat → List K → DataMem → Prop} {H : DataMem → List (BitVec 64 × Nat)} {lanes : Nat} {pin : JPins}
    {X : Nat → Builder → (Nat → Bool) → Prop}
    (hL : MerkleInst.Layout (frameAt m0 1344) pin.np uptr N cut Arena Free)
    (hF : ∀ q, InBuilder pin.np uptr N cut q → ¬ Free q)
    {fa : BitVec 64} (hfa : NoWrap fa cx.G0 ∧ ∀ i < cx.G0, Arena (fa + BitVec.ofNat 64 i))
    (hA : ∀ q, Arena q → RtMem σ0 T sc.lines m0.dmem q ∧ ¬ InRegions (tableBlocks m0 pin.ev pin.tb) q)
    (hFR : ∀ q, MerkleInst.F (frameAt m0 1344) q → ¬ MerkleRead (frameAt m0 1344) pin.up N [] q)
    (hH : ∀ d, OnceDone (frameAt m0 1344) d →
      (flagsPtr (frameAt m0 1344) d, flagsLen (frameAt m0 1344) d) ∈ H d)
    (hlanes : cx.sh.lanes = lanes) (hlh : cx.lh = lh) (hh : codeLogOf m0 = cx.sh.h) (hN : N = 2 ^ cx.sh.h)
    (h1 : 1 ≤ cx.sh.h) (hrw : 0 < rwOf m0)
    (hk : ∀ b w buf, (keepArgs m0 msg b w buf).blockLog T = cx.sh.b) (hbb : cx.sh.b + pin.b ≤ cx.sh.h)
    (hpb : pin.b ≤ 1) (hups : pin.ups.length = Nat.log2 N + 1)
    (huptr : ∀ j (hj : j < pin.ups.length), uptr j = pin.ups[j])
    (hX : ∀ w bs st done, 0 < w → w ≤ 2 ^ pin.b → X (2 ^ pin.b - w) st done →
      Blocks (keepArgs m0 msg pin.b w pin.buf).firstRow (keepArgs m0 msg pin.b w pin.buf).windowRows
        ((keepArgs m0 msg pin.b w pin.buf).blockLog T) bs →
      X (2 ^ pin.b - w + 1) (Builder.absorbAll cx.π cx.sh.b cx.rows (bs.map (· / 2 ^ cx.sh.b)) st)
        (fun g ↦ done g || decide (g ∈ bs.map (· / 2 ^ cx.sh.b)))) :
    SinkStep rt Sr σ0 T pool wp cell sc m0 msg
      (merkleJob (frameAt m0 1344) pin.np pin.up uptr N cut lh [] Arena Free
        (merkleEff cx (frameAt m0 1344) pin.np uptr N cut Arena fa) Pre) H
      (JInst σ0 T sc lanes m0 (merkleModelX cx (frameAt m0 1344) pin.np pin.up uptr N cut lh [] Arena Free
        (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (2 ^ pin.b) X) pin) := by
  intro b w buf ev tb σ σ' lines lines' d d' bs dd hb1 hw0 hwb hrsp hrt hfb hlb hJ hbl hsame hD hso hk' hheap
  obtain ⟨hos, hnwo, ⟨hla, hk0, hown, hlines⟩, st, fp, done, hB, hF0, hO,
    ⟨x, hR, hI, rfl, rfl, hq, hst, hdn⟩, hXd⟩ := hJ
  have hS : 8 ≤ S := by omega
  -- the pins: the window's buffer and the by-halves flag
  have hos' : (buf, 8 * winWords m0 b) :: tableBlocks m0 ev tb =
      (pin.buf, 8 * winWords m0 pin.b) :: tableBlocks m0 pin.ev pin.tb := hos
  obtain ⟨hbp, htab⟩ := List.cons.inj hos'
  obtain ⟨rfl, hww⟩ := Prod.mk.inj hbp
  obtain rfl : b = pin.b := winWords_inj hb1 hpb (hh ▸ h1) hrw (Nat.eq_of_mul_eq_mul_left (by decide) hww)
  -- the window's tasks
  have hbl' : Blocks (2 ^ (cx.sh.h - pin.b) * (w - 1)) (2 ^ (cx.sh.h - pin.b)) cx.sh.b bs := by
    rw [← hh, ← hk pin.b w pin.buf]; exact hbl
  have hperm := window_tasks hbb hbl'
  have hmem : ∀ g, g ∈ bs.map (· / 2 ^ cx.sh.b) ↔ 2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) ≤ g ∧
      g < 2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) + 2 ^ (cx.sh.h - cx.sh.b - pin.b) := fun g ↦
    hperm.mem_iff.trans List.mem_range'_1
  have hnd : (bs.map (· / 2 ^ cx.sh.b)).Nodup := hperm.nodup_iff.mpr List.nodup_range'
  have htw : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * 2 ^ pin.b = cx.G0 := by
    show _ = 2 ^ (cx.sh.h - cx.sh.b)
    rw [← Nat.pow_add]; congr 1; omega
  have hww1 : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) + 2 ^ (cx.sh.h - cx.sh.b - pin.b) =
      2 ^ (cx.sh.h - cx.sh.b - pin.b) * w := by
    rw [← Nat.mul_succ]; congr 1; omega
  have hwG : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * w ≤ cx.G0 := htw ▸ Nat.mul_le_mul_left _ hwb
  have htw0 : 0 < 2 ^ (cx.sh.h - cx.sh.b - pin.b) := Nat.two_pow_pos _
  have hnw : 2 ^ pin.b - (2 ^ pin.b - w) = w := Nat.sub_sub_self hwb
  rw [hnw] at hst
  have hAt : ∀ f ∈ bs, MerkleInst.AtStart (x.2 (f / 2 ^ cx.sh.b)) := fun f hf ↦ by
    have := (hmem _).mp (List.mem_map_of_mem hf)
    exact (hst _ (by omega)).mpr (by omega)
  -- the window's calls, the job's renaming
  obtain ⟨hR1, hI1, hr1⟩ := sinkRun_canon (tabs := []) hL hfa hFR (codeLogOf m0) (proveCommitLoc.rate m0)
    (rwOf m0) ((keepArgs m0 msg pin.b w pin.buf).blockLog T) (keepArgs m0 msg pin.b w pin.buf).lane bs d.dmem x hR hI hnd hAt
  have hs2 : MerkleSame (frameAt m0 1344) Arena Free _ dd := MerkleSame.symm hsame
  have hR2 := rep_of_same hL hF hs2 hR1
  -- the dispatch's frame misses the builder's slot and regions
  have hslot : ∀ q, InRange (frameAt m0 1344) 328 q → d'.dmem.get? q = dd.get? q := fun q hq ↦ hso q fun hw ↦ by
    obtain ⟨hf, h480⟩ := slot_off h (o := 480) (n := 48) (o' := 1344) (n' := 328) (by decide) (by decide)
      (.inl (by decide)) hq
    have hno := frame_not_out h hSr hrt hk0 hrsp hfb hf (os := [])
    rcases hw with ⟨hdm, -⟩ | h4 | hbf | h2
    · exact hno (.inl hdm)
    · exact h480 h4
    · exact hno (.inr (.inl hbf))
    · exact (slot_off h (o := 240) (n := 32) (o' := 1344) (n' := 328) (by decide) (by decide)
        (.inl (by decide)) hq).2 h2
  have hcom : ∀ r ∈ commonRegions pin.np pin.up pin.ups x.1, ∀ q, InRange r.1 r.2 q →
      d'.dmem.get? q = dd.get? q := fun r hr q hq ↦ hso q fun hw ↦ by
    have hrt' : r ∈ (builderRegions (frameAt m0 1344) pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) d.dmem)
        x.1).tail := by rw [regions_tail]; exact List.mem_append_left _ hr
    obtain ⟨hrl, -, hrm, hoff, hap⟩ := hO.2 r hrt' (pos_of_inRange hq)
    rcases hw with ⟨hdm, -⟩ | h4 | hbf | h2
    · exact heap_not_dispatch h hSr hrt hrsp hla hrl hoff hq (hrm q hq) hdm
    · exact rtMem_not_prot (hrm q hq) (prot_frame h hS (h.2.2.1.inFrag_slot (show 480 + 48 ≤ 2888 by decide) h4))
    · exact not_both_of_apart (hap _ List.mem_cons_self (pos_of_inRange hbf)) (hla.2.2 r hrl).2.1
        hfb.2.2.2.1 hq hbf
    · exact rtMem_not_prot (hrm q hq) (prot_frame h hS (h.2.2.1.inFrag_slot (show 240 + 32 ≤ 2888 by decide) h2))
  have hhdr : ∀ i < mbBytes, d'.dmem.get? (frameAt m0 1344 + BitVec.ofNat 64 i) =
      dd.get? (frameAt m0 1344 + BitVec.ofNat 64 i) := fun i hi ↦
    hslot _ (ProverAsm.Runtime.inRange_add (by unfold mbBytes at hi; omega))
  have hbld : ∀ q, InBuilder pin.np uptr N cut q → d'.dmem.get? q = dd.get? q := fun q hq ↦
    let ⟨r, hr, hrq⟩ := inBuilder_common hI ⟨cx.sh.h, hN⟩ hR.1.numLeaves_eq hR.1.cut_eq hups huptr hq
    hcom r hr q hrq
  -- the header after the dispatch
  have hOd : OnceDone (frameAt m0 1344) d'.dmem ↔ OnceDone (frameAt m0 1344) dd := by
    unfold OnceDone; rw [hdr_word hhdr (by decide)]
  have hPd : flagsPtr (frameAt m0 1344) d'.dmem = flagsPtr (frameAt m0 1344) dd := by
    unfold flagsPtr; rw [hdr_word hhdr (by decide)]
  have hNd : flagsLen (frameAt m0 1344) d'.dmem = flagsLen (frameAt m0 1344) dd := hdr_word hhdr (by decide)
  have hlive' : LiveApart σ' d'.dmem := hD.1.2.1
  have hGw := G0_lt_win (cx := cx) hb1 h1 hh hrw
  have hbufl : (pin.buf, 8 * winWords m0 pin.b) ∈ σ'.live := live_step hD hfb.1 (by omega) hlb
  -- the flags' block after the calls: in the job's heap at `σ'`, of `Arena`
  have hflags : OnceDone (frameAt m0 1344) dd → ∀ i < flagsLen (frameAt m0 1344) dd,
      d'.dmem.get? (flagsPtr (frameAt m0 1344) dd + BitVec.ofNat 64 i) =
        dd.get? (flagsPtr (frameAt m0 1344) dd + BitVec.ofNat 64 i) := by
    intro ho i hi
    obtain ⟨-, hfar, -⟩ := hR2.2.2.2.1 ho
    have hlen : flagsLen (frameAt m0 1344) dd = cx.G0 :=
      (MerkleInst.len_word hL.hdr hR2 ((MerkleInst.onceDone_iff hL.hdr hR2).mp ho)).2
    have hfbH := hheap _ (hH _ (hOd.mpr ho))
    rw [hPd, hNd] at hfbH
    obtain ⟨hfbl, hoffrt⟩ := hfbH
    have hq : InRange (flagsPtr (frameAt m0 1344) dd) (flagsLen (frameAt m0 1344) dd)
        (flagsPtr (frameAt m0 1344) dd + BitVec.ofNat 64 i) :=
      ProverAsm.Runtime.inRange_add hi
    have hrm := (hA _ (hfar i hi)).1
    refine hso _ fun hw ↦ ?_
    rcases hw with ⟨hdm, hnl⟩ | h4 | hbf | h2
    · by_cases hnew : (flagsPtr (frameAt m0 1344) dd, flagsLen (frameAt m0 1344) dd) ∉ σ.live ∨ ∃ i < T, (flagsPtr (frameAt m0 1344) dd, flagsLen (frameAt m0 1344) dd) =
          lineBlock (lines i)
      · exact hnl ⟨_, hfbl, hnew, fun j hj e ↦ (hoffrt _ hq).2.2 j hj (.inr (e ▸ hq)), hq⟩
      · simp only [not_or, not_not, not_exists, not_and] at hnew
        exact heap_not_dispatch h hSr hrt hrsp hla hnew.1 (offLines_of_live hla hrt.2.2.1.1.2.2.2.1 hnew.1 hnew.2)
          hq hrm hdm
    · exact rtMem_not_prot hrm (prot_frame h hS (h.2.2.1.inFrag_slot (show 480 + 48 ≤ 2888 by decide) h4))
    · refine live_not_both hlive' hfbl hbufl (fun e ↦ ?_) hq hbf
      have := congrArg Prod.snd e
      simp only at this
      omega
    · exact rtMem_not_prot hrm (prot_frame h hS (h.2.2.1.inFrag_slot (show 240 + 32 ≤ 2888 by decide) h2))
  have hR3 := rep_reanchor hR2 hhdr hbld hflags
  -- the invariant after the dispatch: the bytes it reads are kept
  have hI3 : MerkleInv (frameAt m0 1344) pin.np pin.up uptr N cut lh [] Arena Free d'.dmem :=
    inv_of_own hI (fun q hq hm ↦ hk' q (fun hr ↦ by
        rcases hq.elim .inl (merkleOwn_common hI ⟨cx.sh.h, hN⟩ hR.1.numLeaves_eq hR.1.cut_eq hups huptr) with hq |
          ⟨r, hr', hq⟩
        · exact rtMem_not_prot (rtMem_back hk0 hown hlines hr) (prot_frame h hS
            (h.2.2.1.inFrag_slot (show 1344 + 328 ≤ 2888 by decide) (Nat.lt_of_lt_of_le hq (by decide))))
        · obtain ⟨hrl, -, -, hoff, -⟩ := hO.2 r (by rw [regions_tail]; exact List.mem_append_left _ hr')
            (pos_of_inRange hq)
          rcases hr with ho | hu | ⟨i, hi, hl⟩
          · exact live_not_own hla hrl hq ho
          · exact not_none_of_some hm hu
          · exact hoff i hi q hl hq) hm) fun q hq ↦ by
      obtain ⟨n1, n2, n3, -⟩ := hI.1 q (merkleRead_own hq)
      refine Eq.trans ?_ ((hs2.outside q n1 n2 n3).symm.trans (hr1 q hq))
      rcases hq with ⟨i, hi, -, rfl⟩ | ⟨j, hj, hq⟩ | ⟨t, ht, -⟩
      · exact hhdr i hi
      · refine hcom (pin.up, 16 * pin.ups.length) (List.mem_cons_of_mem _ List.mem_cons_self) q ?_
        have hnw : NoWrap pin.up (16 * (Nat.log2 N + 1)) :=
          hI.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        rw [hups]
        exact ProverAsm.Runtime.InRange.of_off hnw (by omega) hq
      · exact absurd ht List.not_mem_nil
  -- the run after the window
  obtain ⟨B0, C, B, φ, hrun⟩ := hR3.2.2.2.2.2
  obtain ⟨B0x, Cx, Bx, φx, hrunx⟩ := hR.2.2.2.2.2
  have hB3 : BuilderAt d'.dmem (frameAt m0 1344) lanes
      (Builder.absorbAll cx.π cx.sh.b cx.rows (bs.map (· / 2 ^ cx.sh.b)) x.1) pin.np pin.up pin.ups
      (flagsOf (frameAt m0 1344) d'.dmem) := by
    have := builderAt_of_rep hL hI3 hR3 hlh hups huptr fun j u _ ↦ units_lt_of_run hrun j u
    rwa [hlanes] at this
  -- the flags are allocated: a task of the window is past its first step
  have hfirst : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) ∈ bs.map (· / 2 ^ cx.sh.b) := (hmem _).mpr ⟨le_rfl, by omega⟩
  have hO3 : OnceDone (frameAt m0 1344) d'.dmem :=
    (MerkleInst.onceDone_iff hL.hdr hR3).mpr ⟨2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1), by omega,
      fun ⟨_, _, e⟩ ↦ by simp only [donePcs, hfirst, ↓reduceIte] at e; cases e⟩
  have hlen3 : flagsLen (frameAt m0 1344) d'.dmem = cx.G0 :=
    (MerkleInst.len_word hL.hdr hR3 ((MerkleInst.onceDone_iff hL.hdr hR3).mp hO3)).2
  have hfo : flagsOf (frameAt m0 1344) d'.dmem = some (flagsPtr (frameAt m0 1344) d'.dmem, cx.G0) := by
    unfold flagsOf; rw [ite_eq_left hO3, hlen3]
  obtain ⟨hfnw3, hfar3, hfby3⟩ := hR3.2.2.2.1 hO3
  rw [hlen3] at hfnw3 hfar3 hfby3
  have hfbl3 : (flagsPtr (frameAt m0 1344) d'.dmem, cx.G0) ∈ σ'.live := by
    have := (hheap _ (hH _ hO3)).1; rwa [hlen3] at this
  have hfoff : ∀ q, InRange (flagsPtr (frameAt m0 1344) d'.dmem) cx.G0 q →
      OffRt σ' T sc.tbs sc.off lines' q := by
    have := (hheap _ (hH _ hO3)).2; rwa [hlen3] at this
  have harena : ∀ q, InRange (flagsPtr (frameAt m0 1344) d'.dmem) cx.G0 q → Arena q := fun q hq ↦ by
    rw [eq_add_of_inRange hq]; exact hfar3 _ hq
  have hG0 : 0 < cx.G0 := Nat.two_pow_pos _
  -- the old flags, if any, are `G0` of them
  have hfp : ∀ f0 n0, flagsOf (frameAt m0 1344) d.dmem = some (f0, n0) → n0 = cx.G0 := fun f0 n0 e ↦ by
    unfold flagsOf at e
    split at e
    · rename_i ho
      cases e
      exact (MerkleInst.len_word hL.hdr hR ((MerkleInst.onceDone_iff hL.hdr hR).mp ho)).2
    · cases e
  have hstep := hX w bs x.1 done hw0 hwb hXd hbl
  have hcN := Builder.absorbAll_fields (π := cx.π) cx.sh.b cx.rows (bs.map (· / 2 ^ cx.sh.b)) x.1
  have hNx : x.1.numLeaves = 2 ^ cx.sh.h := hR.1.numLeaves_eq.trans hN
  refine ⟨hos, hnwo, ⟨hlive', hk0.step hk' fun q hq ↦ .inl (rtMem_back hk0 hown hlines hq), fun a ho ↦ ?_, fun i hi a
      ha ↦ ?_⟩,
    _, _, fun g ↦ done g || decide (g ∈ bs.map (· / 2 ^ cx.sh.b)), hB3, ?_, ?_,
    ⟨⟨_, hR3, hI3, rfl, rfl, fun t ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩, hstep⟩⟩
  · -- the runtime owns only what it could change at the start
    rcases hD.2.2.2.2.2.2.1 a ho with h1 | h1 | h1
    · exact hown a h1
    · exact rtMem_back hk0 hown hlines (.inr (.inl h1))
    · obtain ⟨i, hi, hl⟩ := line_of_blocks (sc := { sc with lines := lines }) h1
      exact hlines i hi a hl
  · -- the new lines: of what the runtime could change at the start
    rcases hD.2.2.2.2.1 i hi a ha with h1 | ⟨_, hr, _⟩
    · exact rtMem_back hk0 hown hlines h1
    · exact absurd hr List.not_mem_nil
  · -- the flags: the window's tasks done
    rw [hfo]
    refine flagsAt_absorbAll hF0 hfp hNx cx.sh.h_le (hrunx.inv.lanes ▸ cx.sh.lanes_pos)
      (hrunx.inv.lanes ▸ cx.sh.lanes_le) (by rw [hNx]; exact G0_mul cx) (hrunx.inv.cut ▸ cx.sh.c_le_b)
      cx.rows_len hnd (fun k hk ↦ ?_) fun g hg ↦ ?_
    · have := (hmem k).mp hk
      refine ⟨by omega, ?_⟩
      cases e : done k
      · rfl
      · exact absurd ((hst k (by omega)).mpr (by omega)) ((hdn k (by omega)).mp e)
    · rw [show off (flagsPtr (frameAt m0 1344) d'.dmem) g = _ from rfl, hfby3 g hg]
      simp only [MerkleInst.OutFlags, donePcs]
      by_cases hgl : g ∈ bs.map (· / 2 ^ cx.sh.b)
      · have hd : ¬ MerkleInst.AtStart (.done : AbsorbPc) := fun ⟨_, _, e⟩ ↦ by cases e
        simp [hgl, hd]
      · by_cases ha : MerkleInst.AtStart (x.2 g)
        · have : done g = false := by
            cases e : done g
            · rfl
            · exact absurd ha ((hdn g hg).mp e)
          simp [hgl, ha, this]
        · simp [hgl, ha, (hdn g hg).mpr ha]
  · -- the builder's blocks: the old ones still live and off the new lines, the flags' block the job's heap's
    rw [hfo, regions_tail, commonRegions_congr hcN.1 hcN.2.1]
    have hO1 := hO.1
    rw [regions_tail] at hO1
    have hcpos := common_pos (np := pin.np) (up := pin.up) hNx (hrunx.inv.cut ▸ cx.sh.c_le_b.trans
      (by omega)) (by rw [hups, hN, Nat.log2_two_pow])
    have hcom' : ∀ r ∈ commonRegions pin.np pin.up pin.ups x.1, r ∈ σ'.live ∧ (r ∉ σ0.live ∨ r ∈ sc.blocks T) ∧
        (∀ a, InRange r.1 r.2 a → RtMem σ0 T sc.lines m0.dmem a) ∧ OffLines T lines' r ∧
        ∀ o ∈ otherBlocks m0 (pin.buf, 8 * winWords m0 pin.b) ev tb, 0 < o.2 → Apart r.1 r.2 o.1 o.2 :=
      fun r hr ↦ by
        obtain ⟨hrl, h2, h3, hoff, h5⟩ := hO.2 r (by rw [regions_tail]; exact List.mem_append_left _ hr) (hcpos r hr)
        exact ⟨live_step hD hrl (hcpos r hr) hoff, h2, h3, offLines_step hD hla hrl hoff, h5⟩
    have hna := common_not_arena (st := x.1) hL hI hR.1.numLeaves_eq hR.1.cut_eq hups huptr
    have hfself : InRange (flagsPtr (frameAt m0 1344) d'.dmem) cx.G0 (flagsPtr (frameAt m0 1344) d'.dmem) := by
      unfold InRange; rw [BitVec.sub_self]; exact hG0
    refine ⟨List.pairwise_append.mpr ⟨hO1.sublist (List.sublist_append_left _ _), List.pairwise_singleton _ _,
      fun r hr r' hr' ↦ ?_⟩, fun r hr h0 ↦ ?_⟩
    · rw [List.mem_singleton.mp hr']
      exact apart_of_live hlive' (hcom' r hr).1 hfbl3 fun e ↦
        hna r hr (hcpos r hr) (by rw [e]; exact harena _ hfself)
    · rcases List.mem_append.mp hr with hr | hr
      · exact hcom' r hr
      · rw [List.mem_singleton.mp hr]
        refine ⟨hfbl3, fresh_of_rtMem h hG0 fun a ha ↦ (hA a (harena a ha)).1, fun a ha ↦ (hA a (harena a ha)).1,
          fun i hi a hl ha ↦ (hfoff a ha).2.2 i hi (.inr hl), fun o ho ho0 ↦ ?_⟩
        rcases List.mem_cons.mp ho with rfl | ho
        · exact apart_of_live hlive' hfbl3 hbufl fun e ↦ by
            have := congrArg Prod.snd e
            simp only at this
            omega
        · exact apart_of_disjoint hfnw3 (hnwo o (List.mem_cons_of_mem _ ho) ho0) hG0 ho0 fun q hq hqo ↦
            (hA q (harena q hq)).2 ⟨o, htab ▸ ho, hqo⟩
  · -- every task at its first step or done
    simp only [donePcs]
    split
    · exact .inr rfl
    · exact hq t
  · -- the tasks at their first step: those before the window's
    rw [show 2 ^ pin.b - (2 ^ pin.b - w + 1) = w - 1 by omega]
    simp only [donePcs]
    by_cases hgl : t ∈ bs.map (· / 2 ^ cx.sh.b)
    · have := (hmem t).mp hgl
      simp only [hgl, ↓reduceIte]
      exact ⟨fun ⟨_, _, e⟩ ↦ (by cases e), fun h ↦ by omega⟩
    · simp only [hgl, ↓reduceIte]
      rw [hst t ht]
      have := (hmem t).not.mp hgl
      constructor <;> intro h <;> omega
  · -- the flags: the tasks past their first step
    simp only [donePcs, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hgl : t ∈ bs.map (· / 2 ^ cx.sh.b)
    · simp only [hgl, ↓reduceIte, or_true, true_iff]
      exact fun ⟨_, _, e⟩ ↦ by cases e
    · simp only [hgl, ↓reduceIte, or_false]
      exact hdn t ht

end

end

end ProverAsm.Commit.X64.Keep
