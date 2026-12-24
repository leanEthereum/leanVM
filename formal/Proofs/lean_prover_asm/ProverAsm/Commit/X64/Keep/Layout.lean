module

public import ProverAsm.Commit.X64.Keep.JInst
public import ProverAsm.Runtime.MerkleInst.WitnessLayout
public import ProverAsm.Runtime.Hole

/-!
# The Merkle sink's layout at the windows' loop

At the loop's entry (`PinStart`) `new`'s builder at `1344(%rsp)` meets the steps' layout (`layout_of_pin`): its
nodes in the nodes' buffer `pin.np` (`node_toNat`) and its counters in the boxes `pin.ups` (`unit_toNat`), the
buffers pairwise apart and handed out along the fragment; the header a frame slot; the flags' bytes `keepArena`
what the runtime could change at the start, none of the builder's blocks, the table's or the window's buffer; the
scratch cells `keepFree`, none of the frame. `FlagsGap` is a gap of unmapped bytes the model's flags may sit at.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-! ## Where the nodes and counters are -/

/-- **Node `i` of level `j`'s slot**, from the cut up: at `32 · idx` bytes into the nodes' buffer, `idx` below the
buffer's length. -/
theorem node_toNat {np : BitVec 64} {N cut j i : Nat} (hnw : NoWrap np (32 * ((2 * N) >>> cut - 1)))
    (hin : InTree N cut j i) :
    (nodeAddr np N cut j i).toNat = np.toNat + 32 * ((2 * N) >>> cut - (2 * N) >>> j + i) ∧
      (2 * N) >>> cut - (2 * N) >>> j + i + 1 ≤ (2 * N) >>> cut - 1 := by
  have h2 : 2 * (N >>> j) ≤ (2 * N) >>> j := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.le_div_iff_mul_le (Nat.two_pow_pos j), Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self N _)
  have h3 := shr_anti N hin.1
  have h5 : i < N >>> j := hin.2.2
  have hlt : (2 * N) >>> cut - (2 * N) >>> j + i + 1 ≤ (2 * N) >>> cut - 1 := by omega
  unfold NoWrap at hnw
  exact ⟨MerkleInst.toNat_add_ofNat (by omega), hlt⟩

/-- **Unit `u`'s counter of level `j`**: in level `j`'s box of the builder `st` (`2^h` leaves `N`), at `8 · u`
bytes into it. -/
theorem unit_toNat {ups : List (BitVec 64)} {st : Builder} {N j u : Nat} (hn : st.numLeaves = N)
    (hups : ups.length = Nat.log2 N + 1)
    (hnw : ∀ j < ups.length, 0 < unitCount st j → NoWrap (ups.getD j 0) (8 * unitCount st j))
    (hin : InUnits N j u) :
    j < ups.length ∧ u < unitCount st j ∧ NoWrap (ups.getD j 0) (8 * unitCount st j) ∧
      (unitAddr (fun j => ups.getD j 0) j u).toNat = (ups.getD j 0).toNat + 8 * u := by
  have hj : j < ups.length := by have := hin.1; omega
  have hu : u < unitCount st j := by
    have := hin.2
    simp only [unitCount, Builder.width, hn, unitNodes]
    exact this
  have hb := hnw j hj (by omega)
  refine ⟨hj, hu, hb, ?_⟩
  unfold NoWrap at hb
  show (ups.getD j 0 + BitVec.ofNat 64 (8 * u)).toNat = _
  exact MerkleInst.toNat_add_ofNat (by omega)

/-! ## The loop's entry -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat}

/-- The flags' bytes the Merkle sink may use: what the runtime could change at the start (`RtMem`), none of the
builder's blocks, the table's or the window's buffer. -/
def keepArena (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData) (pin : JPins)
    (q : BitVec 64) : Prop :=
  RtMem σ0 T sc.lines m0.dmem q ∧ ¬ InRegions (builderBlocks lanes m0 pin.np pin.up pin.ups ++
    tableBlocks m0 pin.ev pin.tb ++ [(pin.buf, 8 * winWords m0 pin.b)]) q

omit [Host] in
/-- The window's buffer is none of the flags' bytes. -/
theorem window_not_keepArena {pin : JPins} {q : BitVec 64} (hq : InRange pin.buf (8 * winWords m0 pin.b) q) :
    ¬ keepArena σ0 T sc lanes m0 pin q :=
  fun ha => ha.2 ⟨_, List.mem_append_right _ List.mem_cons_self, hq⟩

/-- **A gap of `n` bytes at `a`** in `d`: not wrapping around, none of them data memory. -/
def FlagsGap (n : Nat) (d : DataMem) (a : BitVec 64) : Prop :=
  NoWrap a n ∧ ∀ i < n, (d.get? (a + BitVec.ofNat 64 i)).isNone

omit [Host] in
/-- **The flags' gap at `2^62`**: with the hole unmapped, the `n ≤ 2^62` bytes from `2^62` are a gap. -/
theorem flagsGap_of_hole {n : Nat} {d : DataMem} (h : HoleUnmapped d) (hn : n ≤ 2 ^ 62) :
    FlagsGap n d (BitVec.ofNat 64 (2 ^ 62)) := by
  refine ⟨by unfold NoWrap; rw [BitVec.toNat_ofNat]; omega, fun i hi => h _ ?_⟩
  unfold InHole
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ 62 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  omega

omit [Host] in
/-- A byte of a block handed out along the fragment is data memory. -/
theorem FreshK.mapped {σ : RtState} {r : BitVec 64 × Nat} {d : MachineData} (hf : FreshK σ0 σ m0 r d)
    {p : BitVec 64} (hp : InRange r.1 r.2 p) : (d.dmem.get? p).isSome := by
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hf.2.2.2.1 hp
  exact hf.2.2.1 i hi

/-- The thread-local memory the claims borrow: the workers' scratch cells. -/
def keepFree (T : Nat) (sc : Scratches) (q : BitVec 64) : Prop :=
  ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q

omit [Host] in
/-- The counters' boxes: the builder's blocks after the nodes' buffer and the outer box. -/
theorem mem_builderBlocks_ups {np up : BitVec 64} {ups : List (BitVec 64)} {j : Nat} (hj : j < ups.length) :
    (ups.getD j 0, 8 * unitCount (builder0 lanes m0) j) ∈ builderBlocks lanes m0 np up ups :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))

omit [Host] in
/-- Distinct levels' boxes are apart, when both hold a counter. -/
theorem ups_apart {np up : BitVec 64} {ups : List (BitVec 64)}
    (hpw : (builderBlocks lanes m0 np up ups).Pairwise (fun r r' => Apart r.1 r.2 r'.1 r'.2)) {j j' : Nat}
    (hj : j < ups.length) (hj' : j' < ups.length) (hne : j ≠ j') :
    Apart (ups.getD j 0) (8 * unitCount (builder0 lanes m0) j) (ups.getD j' 0)
      (8 * unitCount (builder0 lanes m0) j') := by
  have hp := (List.pairwise_append.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1
  rw [List.pairwise_map, List.pairwise_iff_getElem] at hp
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hp j j' (by simpa using hj) (by simpa using hj') h
    simpa using this
  · have := hp j' j (by simpa using hj') (by simpa using hj) h
    simp only [List.getElem_range] at this
    unfold Apart at this ⊢
    omega

omit [Host] in
/-- **A node or counter of `new`'s builder lies in one of its blocks** of a byte or more. -/
theorem inBuilder_blocks {np up : BitVec 64} {ups : List (BitVec 64)} {q : BitVec 64}
    (hnw : NoWrap np (32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 lanes m0).cut - 1)))
    (hups : ups.length = Nat.log2 (2 ^ codeLogOf m0) + 1)
    (hnwu : ∀ j < ups.length, 0 < unitCount (builder0 lanes m0) j →
      NoWrap (ups.getD j 0) (8 * unitCount (builder0 lanes m0) j))
    (hq : InBuilder np (fun j => ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut q) :
    ∃ r ∈ builderBlocks lanes m0 np up ups, 0 < r.2 ∧ InRange r.1 r.2 q := by
  rcases hq with ⟨j, i, hin, hr⟩ | ⟨j, u, hin, hr⟩
  · obtain ⟨e, hlt⟩ := node_toNat hnw hin
    have hb := hnw
    unfold NoWrap at hb
    rw [Sym.inRange_iff (by rw [e]; omega), e] at hr
    refine ⟨_, List.mem_cons_self, ?_, ?_⟩
    · show 0 < 32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 lanes m0).cut - 1)
      omega
    · show InRange np (32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 lanes m0).cut - 1)) q
      exact (Sym.inRange_iff hb).mpr (by omega)
  · obtain ⟨hj, hu, hb, e⟩ := unit_toNat rfl hups hnwu hin
    have hb' := hb
    unfold NoWrap at hb'
    rw [Sym.inRange_iff (by rw [e]; omega), e] at hr
    exact ⟨_, mem_builderBlocks_ups hj, by show 0 < 8 * _; omega, (Sym.inRange_iff hb).mpr (by omega)⟩

/-- **The builder's header is protected**: its bytes are a frame slot. -/
theorem hdr_prot (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {i : Nat}
    (hi : i < 328) : Prot σ0 T sc m0 (frameAt m0 1344 + BitVec.ofNat 64 i) := by
  have hin : InRange (frameAt m0 1344) 328 (frameAt m0 1344 + BitVec.ofNat 64 i) := by
    show ((frameAt m0 1344 + BitVec.ofNat 64 i) - frameAt m0 1344).toNat < 328
    rw [off_sub _ (by omega)]
    exact hi
  exact prot_frame h hS (h.2.2.1.inFrag_slot (show 1344 + 328 ≤ 2888 by decide) hin)

omit [Host] in
/-- A protected byte is no scratch cell's. -/
theorem not_free_of_prot {q : BitVec 64} (hp : Prot σ0 T sc m0 q) : ¬ keepFree T sc q :=
  fun ⟨k, hk, hc⟩ => hp.2.2 ⟨_, List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_cons_self⟩, hc⟩

/-- **A scratch cell's byte was data memory at the start, none of the runtime's.** -/
theorem cell_old (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {q : BitVec 64}
    (hq : keepFree T sc q) : ¬ σ0.own q ∧ (m0.dmem.get? q).isSome := by
  obtain ⟨i, hi, hc⟩ := hq
  obtain ⟨hsa, -, -, hcell⟩ := h.2.2.2.2.1.2.2.2.1 i hi
  obtain ⟨k, hk, rfl⟩ := Fragment.off_of_inRange hsa.2.2.2.2.2.2.2.2.2 hc
  exact ⟨(hcell _ hc).1, hsa.2.2.2.2.2.2.2.2.1 k hk⟩

/-- **The Merkle sink's layout at the loop's entry**: `new`'s builder at `1344(%rsp)`, its nodes at `pin.np` and
counters in `pin.ups` (`2^N` leaves, `new`'s cut), the flags' bytes `keepArena`, the scratch cells. -/
theorem layout_of_pin (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {pin : JPins}
    {σ : RtState} {d : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) :
    Layout (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) := by
  obtain ⟨-, -, ⟨hB, hfr, hpw⟩, -, -, -, -, -, -⟩ := hps
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hnw, -, -, -, -, hups, -⟩ := hB
  have hnl : (builder0 lanes m0).numLeaves = 2 ^ codeLogOf m0 := rfl
  rw [hnl] at hnw hups
  have hnwu : ∀ j < pin.ups.length, 0 < unitCount (builder0 lanes m0) j →
      NoWrap (pin.ups.getD j 0) (8 * unitCount (builder0 lanes m0) j) := fun j hj h0 =>
    (hfr _ (mem_builderBlocks_ups hj) (by show 0 < 8 * _; omega)).2.2.2.1
  -- a byte of the builder's blocks was the runtime's or not data memory at the start
  have hnew : ∀ q, InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut q →
      σ0.own q ∨ Unm m0 q := fun q hq => by
    obtain ⟨r, hr, h0, hq'⟩ := inBuilder_blocks hnw hups hnwu hq
    exact (hfr r hr h0).byte hq'
  -- the flags' bytes are none of the builder's blocks
  have harena : ∀ q, keepArena σ0 T sc lanes m0 pin q → ¬ InBuilder pin.np (fun j => pin.ups.getD j 0)
      (2 ^ codeLogOf m0) (builder0 lanes m0).cut q := fun q ha hq => by
    obtain ⟨r, hr, -, hq'⟩ := inBuilder_blocks hnw hups hnwu hq
    exact ha.2 ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hq'⟩
  refine ⟨fun j i j' i' hin hin' hne k hk hr => ?_, fun j u j' u' hin hin' hne k hk hr => ?_,
    fun j i j' u hin hin' k hk hr => ?_, fun j i j' u hin hin' k hk hr => ?_, fun i hi => ?_, harena⟩
  · obtain ⟨e, hlt⟩ := node_toNat hnw hin
    obtain ⟨e', hlt'⟩ := node_toNat hnw hin'
    have hs := slot_ne hin hin' hne
    unfold NoWrap at hnw
    rw [Sym.inRange_iff (by rw [e']; omega), MerkleInst.toNat_add_ofNat (by rw [e]; omega), e, e'] at hr
    omega
  · obtain ⟨hj, hu, hb, e⟩ := unit_toNat rfl hups hnwu hin
    obtain ⟨hj', hu', hb', e'⟩ := unit_toNat rfl hups hnwu hin'
    unfold NoWrap at hb hb'
    rw [Sym.inRange_iff (by rw [e']; omega), MerkleInst.toNat_add_ofNat (by rw [e]; omega), e, e'] at hr
    by_cases hjj : j = j'
    · subst hjj
      have : u ≠ u' := fun h => hne (by rw [h])
      omega
    · have := ups_apart hpw hj hj' hjj
      unfold Apart at this
      omega
  · -- a node's byte is in the nodes' buffer, a counter in its box
    obtain ⟨e, hlt⟩ := node_toNat hnw hin
    obtain ⟨hj, hu, hb, e'⟩ := unit_toNat rfl hups hnwu hin'
    have hap := (List.pairwise_cons.mp hpw).1 _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨j', List.mem_range.mpr hj, rfl⟩)))
    dsimp only at hap
    rw [hnl] at hap
    unfold NoWrap at hnw hb
    unfold Apart at hap
    rw [Sym.inRange_iff (by rw [e']; omega), MerkleInst.toNat_add_ofNat (by rw [e]; omega), e, e'] at hr
    omega
  · obtain ⟨e, hlt⟩ := node_toNat hnw hin
    obtain ⟨hj, hu, hb, e'⟩ := unit_toNat rfl hups hnwu hin'
    have hap := (List.pairwise_cons.mp hpw).1 _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨j', List.mem_range.mpr hj, rfl⟩)))
    dsimp only at hap
    rw [hnl] at hap
    unfold NoWrap at hnw hb
    unfold Apart at hap
    rw [Sym.inRange_iff (by rw [e]; omega), MerkleInst.toNat_add_ofNat (by rw [e']; omega), e, e'] at hr
    omega
  · -- the header is a frame slot: protected, so none of the builder's blocks, the flags' or a scratch cell
    have hp := hdr_prot h hS (show i < 328 from hi)
    exact ⟨fun hq => not_new_of hp.1 hp.2.1 (hnew _ hq), fun ha => hp.not_rtMem ha.1, not_free_of_prot hp⟩


omit [Host] in
/-- **`new`'s stores are the site's layout**: a builder `st` at `p` (`BuilderAt`) meets `MerkleAt` with its nodes'
buffer, counters' boxes (level `j`'s at `ups[j]`), leaf count, cut and leaf hasher. -/
theorem merkleAt_of_builderAt {d : DataMem} {p np up : BitVec 64} {ups : List (BitVec 64)}
    {fp : Option (BitVec 64 × Nat)} {st : Builder} (hB : BuilderAt d p lanes st np up ups fp) :
    MerkleAt d p np up (fun j => ups.getD j 0) st.numLeaves st.cut st.leaves := by
  obtain ⟨-, hpow, hcl, hlh, hvec, hb, hn, hc, hpn, hpc, -, -, -, hu, hul, hups, hlev, -⟩ := hB
  refine ⟨hpow, hcl, hlh, hvec, hb, hn, hc, hpn, hpc, hu, hups ▸ hul, fun j hj => ?_⟩
  have hj' : j < ups.length := by omega
  obtain ⟨h1, h2, -⟩ := hlev j hj'
  have hg : ups.getD j 0 = ups[j] := by simp [List.getD_eq_getElem?_getD, hj']
  refine ⟨by rw [hg]; exact h1, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h2

/-! ## `absorb`'s tables at the loop's entry

`absorb`'s tables (`absorbTabs`, with the `call_mut` slot's bytes at the start, `slotBytes`) are `CommitPre`'s
read-only data (`roK`): `commitTables` holds them but the round constants, which `CommitPre` holds apart. None
of their bytes is written along the fragment (`RoKept`, from `RodataSafe` and the regions' apartness). -/

omit [Host] in
/-- `absorb`'s tables but the round constants are `commitTables`' last. -/
theorem commitTables_absorb : absorbTables.filter (·.1 ≠ ProverAsm.Statement.Keccak.rcLabel) =
    zeroStateTable :: ProverAsm.Statement.Keccak.hashManyTables.tail := by decide +kernel

omit [Host] in
/-- A table of `absorb`'s is the round constants or one of `commitTables`. -/
theorem absorb_rc_or {t : Label × List UInt8} (ht : t ∈ absorbTables) :
    t = (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) ∨ t ∈ commitTables := by
  by_cases hl : t.1 = ProverAsm.Statement.Keccak.rcLabel
  · have h : ∀ t ∈ absorbTables, t.1 = ProverAsm.Statement.Keccak.rcLabel →
        t = (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) := by decide +kernel
    exact .inl (h t ht hl)
  · exact .inr (List.mem_append_right _ (List.mem_filter.mpr ⟨ht, by simpa using hl⟩))

omit [Host] in
theorem rcBytes_length : ProverAsm.Statement.Keccak.rcBytes.length = 192 := by decide +kernel

/-- **`absorb`'s tables' regions are `CommitPre`'s read-only data.** -/
theorem absorbTabs_roK (dm : DataMem) {r : BitVec 64 × Nat}
    (hr : r ∈ (absorbTabs (slotBytes dm)).map fun t ↦ (t.1, t.2.length)) : r ∈ roK := by
  rw [absorbTabs_regions (slotBytes_length dm)] at hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    rcases absorb_rc_or ht with rfl | hc
    · show ((Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec,
        ProverAsm.Statement.Keccak.rcBytes.length) ∈ roK
      rw [rcBytes_length]
      exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hc))
  · rw [List.mem_singleton] at hr
    subst hr
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- **`absorb`'s tables hold their bytes at the start**: `commitTables`' (`TablesAt`), the round constants
(`RcAt`) and the slot's own bytes, data memory by `RodataSafe`. -/
theorem absorbTabs_bytes (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    {t : BitVec 64 × List UInt8} (ht : t ∈ absorbTabs (slotBytes m0.dmem)) : BytesAt m0.dmem t.1 t.2 := by
  obtain ⟨-, -, -, -, -, -, hT, -, -, hrc, -, -, -, -, -, -, -, -, -, -, -, -, hro, -⟩ := id h
  simp only [absorbTabs, List.mem_append, List.mem_map, List.mem_singleton] at ht
  rcases ht with ⟨t', ht', rfl⟩ | rfl
  · rcases absorb_rc_or ht' with rfl | hc
    · exact hrc
    · exact (hT t' hc).1.1
  · exact bytesAt_slotBytes (hro claimOnceSlot (List.mem_append_left _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).1

/-- **A byte of `absorb`'s tables** is protected and none the fragment writes of the frame. -/
theorem absorbTabs_byte (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {t : BitVec 64 × List UInt8} (ht : t ∈ absorbTabs (slotBytes m0.dmem)) {q : BitVec 64}
    (hq : InRange t.1 t.2.length q) : Prot σ0 T sc m0 q ∧ ¬ SlotW m0 q := by
  have hr : (t.1, t.2.length) ∈ roK := absorbTabs_roK m0.dmem (List.mem_map_of_mem ht)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hro, -⟩ := id h
  exact ⟨prot_rs h (rsK0_mem (roK_rs hr)) (hro _ (roK_ro hr)).1 hq, slotW_not h hS (.inr (.inl hr)) hq⟩

/-- `absorb`'s tables' regions do not wrap around. -/
theorem absorbTabs_noWrap (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    {r : BitVec 64 × Nat} (hr : r ∈ (absorbTabs (slotBytes m0.dmem)).map fun t ↦ (t.1, t.2.length)) :
    NoWrap r.1 r.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, -⟩ := id h
  exact (hreg r (rsK0_mem (sc := sc) (roK_rs (msg := msg) (absorbTabs_roK m0.dmem hr)))).1.1

/-- **`absorb`'s tables' regions are pairwise apart**: up to moving the round constants after the others, a
sublist of `CommitPre`'s regions. -/
theorem absorbTabs_pairwise (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    ((absorbTabs (slotBytes m0.dmem)).map fun t ↦ (t.1, t.2.length)).Pairwise
      fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, hpw⟩, -⟩ := id h
  rw [absorbTabs_regions (slotBytes_length _)]
  let f : Label × List UInt8 → BitVec 64 × Nat := fun t ↦ ((Kraken.label! t.1).toBitVec, t.2.length)
  let R := ProverAsm.Statement.Keccak.hashManyTables.tail.map f
  let rrc : BitVec 64 × Nat := (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)
  have e1 : ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot] =
      f zeroStateTable :: rrc :: (R ++ [claimOnceSlot]) := by
    show List.map f (zeroStateTable :: (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) ::
      ProverAsm.Statement.Keccak.hashManyTables.tail) ++ [claimOnceSlot] = _
    simp only [List.map_cons, List.cons_append, f, rcBytes_length]
    rfl
  have e2 : ProverAsm.Statement.tableRegions commitTables =
      ProverAsm.Statement.tableRegions (standardTables ++ transformTables) ++ (f zeroStateTable :: R) := by
    show List.map f (standardTables ++ transformTables ++ _) = _
    rw [commitTables_absorb, List.map_append, List.map_cons]
    rfl
  rw [e2] at hpw
  rw [e1]
  have hsub : List.Sublist ((f zeroStateTable :: R) ++ [rrc, claimOnceSlot])
      ((proveCommitLoc.msg m0, 8 * msg.length) :: proveCommitLoc.results m0 ++
        (ProverAsm.Statement.tableRegions (standardTables ++ transformTables) ++ (f zeroStateTable :: R)) ++
        ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables)) ++
        [rrc, claimOnceSlot]) :=
    (((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_left _ _)).append (List.Sublist.refl _)
  replace hsub := hsub.trans ((List.sublist_append_left _ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]).trans
    (List.sublist_append_left _
      (ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel])))
  have hperm : List.Perm ((f zeroStateTable :: R) ++ [rrc, claimOnceSlot])
      (f zeroStateTable :: rrc :: (R ++ [claimOnceSlot])) :=
    List.Perm.cons _ List.perm_middle
  exact (hpw.sublist hsub).perm hperm fun h => apart_symm h

omit [Host] in
/-- The sink's regions with tables `tabs`: those without, then the tables'. -/
theorem merkleRegions_tabs {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    (tabs : List (BitVec 64 × List UInt8)) :
    merkleRegions p base units uptr N cut tabs =
      merkleRegions p base units uptr N cut [] ++ tabs.map fun t ↦ (t.1, t.2.length) := by
  simp only [merkleRegions, List.map_nil, List.append_nil, List.cons_append]

omit [Host] in
/-- **The sink's invariant with tables `tabs`** from the one without: the tables' bytes none of `Arena`, `Free`
or the flags' pointer and mapped, their bytes held, their regions not wrapping around, pairwise apart and apart
from the builder's. -/
theorem merkleInv_tabs {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
    {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {d : DataMem}
    (h0 : MerkleInv p base units uptr N cut lh [] Arena Free d)
    (hq : ∀ t ∈ tabs, ∀ q, InRange t.1 t.2.length q →
      ¬ Arena q ∧ ¬ Free q ∧ ¬ PtrWord p q ∧ (d.get? q).isSome)
    (hb : ∀ t ∈ tabs, BytesAt d t.1 t.2)
    (hnw : ∀ r ∈ tabs.map (fun t ↦ (t.1, t.2.length)), NoWrap r.1 r.2)
    (hpw : (tabs.map fun t ↦ (t.1, t.2.length)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)
    (hap : ∀ r ∈ merkleRegions p base units uptr N cut [], ∀ r' ∈ tabs.map (fun t ↦ (t.1, t.2.length)),
      Apart r.1 r.2 r'.1 r'.2) :
    MerkleInv p base units uptr N cut lh tabs Arena Free d := by
  obtain ⟨hown, hMA, hfl, -, hnw0, hpw0⟩ := h0
  refine ⟨fun q hq' => ?_, hMA, hfl, hb, ?_, ?_⟩
  · rcases hq' with h1 | h1 | h1 | h1 | ⟨t, ht, h1⟩
    · exact hown q (Or.inl h1)
    · exact hown q (Or.inr (Or.inl h1))
    · exact hown q (Or.inr (Or.inr (Or.inl h1)))
    · exact hown q (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    · exact hq t ht q h1
  · rw [merkleRegions_tabs]
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hnw0 r hr
    · exact hnw r hr
  · rw [merkleRegions_tabs, List.pairwise_append]
    exact ⟨hpw0, hpw, hap⟩

omit [Host] in
/-- **The sink's invariant with fewer tables** (a sublist `tabs'` of `tabs`). -/
theorem MerkleInv.of_sublist {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
    {tabs tabs' : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {d : DataMem}
    (hs : tabs'.Sublist tabs) (h : MerkleInv p base units uptr N cut lh tabs Arena Free d) :
    MerkleInv p base units uptr N cut lh tabs' Arena Free d := by
  obtain ⟨hown, hMA, hfl, hb, hnw, hpw⟩ := h
  have hsr : (merkleRegions p base units uptr N cut tabs').Sublist (merkleRegions p base units uptr N cut tabs) := by
    rw [merkleRegions_tabs tabs', merkleRegions_tabs tabs]
    exact (List.Sublist.refl _).append (hs.map _)
  refine ⟨fun q hq => hown q ?_, hMA, hfl, fun t ht => hb t (hs.subset ht), fun r hr => hnw r (hsr.subset hr),
    hpw.sublist hsr⟩
  rcases hq with h1 | h1 | h1 | h1 | ⟨t, ht, h1⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr (.inl h1)))
  · exact .inr (.inr (.inr (.inr ⟨t, hs.subset ht, h1⟩)))

/-- The builder's header does not wrap around. -/
theorem hdr_noWrap (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    NoWrap (frameAt m0 1344) 328 := by
  have hf : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.2.2.1.2.1
  unfold NoWrap
  rw [show frameAt m0 1344 = rspOf m0 + BitVec.ofNat 64 1344 from rfl, MerkleInst.toNat_add_ofNat (by omega)]
  omega

/-- The flags' pointer is a byte of a frame slot the fragment writes. -/
theorem ptrWord_slotW (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {q : BitVec 64}
    (hw : PtrWord (frameAt m0 1344) q) : SlotW m0 q := by
  have hnwp := hdr_noWrap h
  have e : (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsPtr).toNat = (frameAt m0 1344).toNat + 288 := by
    unfold NoWrap at hnwp; exact MerkleInst.toNat_add_ofNat (by unfold mbFlagsPtr; omega)
  unfold PtrWord at hw
  rw [Sym.inRange_iff (by rw [e]; unfold NoWrap at hnwp; omega), e] at hw
  exact slotW_frame (show (1344, 328) ∈ slotsW by decide) ((Sym.inRange_iff hnwp).mpr (by omega))

/-- Every block of the builder holds a byte at the loop's entry. -/
theorem pin_pos {pin : JPins} {σ : RtState} {d : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) :
    ∀ r ∈ builderBlocks lanes m0 pin.np pin.up pin.ups, 0 < r.2 := by
  obtain ⟨-, -, ⟨hB, -, -⟩, -⟩ := hps
  obtain ⟨-, -, hcl, -, -, -, -, -, -, -, -, -, -, -, -, hups, -⟩ := hB
  have hnl : (builder0 lanes m0).numLeaves = 2 ^ codeLogOf m0 := rfl
  rw [hnl] at hups hcl
  have hlog : Nat.log2 (2 ^ codeLogOf m0) = codeLogOf m0 := Nat.log2_two_pow
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · have hc' : (builder0 lanes m0).cut ≤ codeLogOf m0 := hlog ▸ hcl
    have h2 : 2 ≤ (2 * 2 ^ codeLogOf m0) >>> (builder0 lanes m0).cut := by
      rw [Nat.shiftRight_eq_div_pow, ← Nat.pow_succ', Nat.pow_div (by omega) (by decide)]
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ codeLogOf m0 + 1 - (builder0 lanes m0).cut by omega)
      simpa using this
    show 0 < 32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 lanes m0).cut - 1)
    omega
  rcases List.mem_cons.mp hr with rfl | hr
  · show 0 < 16 * pin.ups.length
    omega
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    have hj := List.mem_range.mp hj
    have h1 : 1 ≤ 2 ^ codeLogOf m0 >>> j := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by decide)]
      exact Nat.one_le_two_pow
    show 0 < 8 * ((2 ^ codeLogOf m0 >>> j + unitNodes - 1) / unitNodes)
    have : 1 ≤ (2 ^ codeLogOf m0 >>> j + unitNodes - 1) / unitNodes :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by simp only [unitNodes]; omega)
    omega
  · simp at hr

/-- The sink's regions at the loop's entry are the header and the builder's blocks. -/
theorem pin_regions {pin : JPins} {σ : RtState} {d : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) :
    merkleRegions (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut [] = (frameAt m0 1344, mbBytes) :: builderBlocks lanes m0 pin.np pin.up pin.ups := by
  obtain ⟨-, -, ⟨hB, -, -⟩, -⟩ := hps
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hups, -⟩ := hB
  have hnl : (builder0 lanes m0).numLeaves = 2 ^ codeLogOf m0 := rfl
  rw [hnl] at hups
  simp only [merkleRegions, builderBlocks, builderRegions, List.map_nil, List.append_nil, Option.toList,
    List.tail_cons, hups]
  rfl

/-- **The Merkle sink's invariant at the loop's entry, without tables**: `new`'s builder at `1344(%rsp)`, the
flags' bytes `keepArena`, the scratch cells. -/
theorem inv0_of_pin (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {pin : JPins}
    {σ : RtState} {d : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) :
    MerkleInv (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (builder0 lanes m0).leaves [] (keepArena σ0 T sc lanes m0 pin) (keepFree T sc)
      d.dmem := by
  have hpos := pin_pos hps
  have hreg := pin_regions hps
  obtain ⟨-, hk, ⟨hB, hfr, hpw⟩, -⟩ := hps
  have hMA := merkleAt_of_builderAt hB
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hnw, -, -, -, -, hups, -⟩ := hB
  have hnl : (builder0 lanes m0).numLeaves = 2 ^ codeLogOf m0 := rfl
  rw [hnl] at hnw hups
  have hnwu : ∀ j < pin.ups.length, 0 < unitCount (builder0 lanes m0) j →
      NoWrap (pin.ups.getD j 0) (8 * unitCount (builder0 lanes m0) j) := fun j hj h0 =>
    (hfr _ (mem_builderBlocks_ups hj) (by show 0 < 8 * _; omega)).2.2.2.1
  have hnwp := hdr_noWrap h
  -- a byte of the header is protected
  have hhdr : ∀ q, InRange (frameAt m0 1344) 328 q → Prot σ0 T sc m0 q := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnwp hq
    exact hdr_prot h hS hi
  -- the bytes of the builder's blocks: none of the flags', a scratch cell or the flags' pointer, mapped
  have hbox : ∀ r ∈ builderBlocks lanes m0 pin.np pin.up pin.ups, ∀ q, InRange r.1 r.2 q →
      ¬ keepArena σ0 T sc lanes m0 pin q ∧ ¬ keepFree T sc q ∧ ¬ PtrWord (frameAt m0 1344) q ∧
        (d.dmem.get? q).isSome := by
    intro r hr q hq
    have h0 := hpos r hr
    have hf := hfr r hr h0
    refine ⟨fun ha => ha.2 ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hq⟩,
      fun hc => not_new_of (cell_old h hc).1 (cell_old h hc).2 (hf.byte hq), fun hw => ?_, hf.mapped hq⟩
    · have hp := hhdr q (by
        rw [Sym.inRange_iff hnwp]
        have e : (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsPtr).toNat = (frameAt m0 1344).toNat + 288 := by
          unfold NoWrap at hnwp; exact MerkleInst.toNat_add_ofNat (by unfold mbFlagsPtr; omega)
        have hw' := hw
        unfold PtrWord at hw'
        rw [Sym.inRange_iff (by rw [e]; unfold NoWrap at hnwp; omega), e] at hw'
        omega)
      exact not_new_of hp.1 hp.2.1 (hf.byte hq)
  -- the up box: the units' slices
  have hup : (pin.up, 16 * pin.ups.length) ∈ builderBlocks lanes m0 pin.np pin.up pin.ups :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have hnwup : NoWrap pin.up (16 * pin.ups.length) := (hfr _ hup (hpos _ hup)).2.2.2.1
  refine ⟨fun q hq => ?_, hnl ▸ hMA, fun i hi => hk _ (hdr_prot h hS (by unfold mbFlagsPtr; omega)).2.1,
    fun t ht => absurd ht List.not_mem_nil, ?_, ?_⟩
  · rcases hq with ⟨hh, hnp⟩ | ⟨j, hj, hu⟩ | hnb | hib | ⟨t, ht, -⟩
    · have hp := hhdr q hh
      exact ⟨fun ha => hp.not_rtMem ha.1, not_free_of_prot hp, hnp, hk _ hp.2.1⟩
    · refine hbox _ hup q ?_
      unfold NoWrap at hnwup
      have e : (pin.up + BitVec.ofNat 64 (16 * j)).toNat = pin.up.toNat + 16 * j :=
        MerkleInst.toNat_add_ofNat (by omega)
      rw [Sym.inRange_iff (by rw [e]; omega), e] at hu
      exact (Sym.inRange_iff hnwup).mpr (by omega)
    · exact hbox _ List.mem_cons_self q hnb
    · obtain ⟨r, hr, -, hq'⟩ := inBuilder_blocks hnw (by rw [hups]) hnwu hib
      exact hbox r hr q hq'
    · exact absurd ht List.not_mem_nil
  · rw [hreg]
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hnwp
    · exact (hfr r hr (hpos r hr)).2.2.2.1
  · rw [hreg, List.pairwise_cons]
    refine ⟨fun r hr => Fragment.apart_of_disjoint (show 0 < mbBytes by decide) (hpos r hr) hnwp
      (hfr r hr (hpos r hr)).2.2.2.1 fun q h1 h2 => ?_, hpw⟩
    have hp := hhdr q h1
    exact not_new_of hp.1 hp.2.1 ((hfr r hr (hpos r hr)).byte h2)

/-- **`absorb`'s tables keep their bytes** from the start to `d` (`RoKept`). -/
theorem absorbTabs_kept (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {d : MachineData}
    (hro : RoKept m0 d) {t : BitVec 64 × List UInt8} (ht : t ∈ absorbTabs (slotBytes m0.dmem)) :
    BytesAt d.dmem t.1 t.2 := by
  intro i hi
  have hr : (t.1, t.2.length) ∈ roK := absorbTabs_roK m0.dmem (List.mem_map_of_mem ht)
  rw [hro _ hr i hi]
  exact absorbTabs_bytes h ht i hi

/-- **`absorb`'s tables are apart from the builder's header and blocks** at the loop's entry. -/
theorem absorbTabs_apart (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {pin : JPins} {σ : RtState} {d : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) :
    ∀ r ∈ (frameAt m0 1344, mbBytes) :: builderBlocks lanes m0 pin.np pin.up pin.ups,
      ∀ r' ∈ (absorbTabs (slotBytes m0.dmem)).map (fun t ↦ (t.1, t.2.length)), Apart r.1 r.2 r'.1 r'.2 := by
  have hpos := pin_pos hps
  obtain ⟨-, -, ⟨-, hfr, -⟩, -⟩ := hps
  intro r hr r' hr'
  have hnw' := absorbTabs_noWrap h hr'
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr'
  have hT : 0 < t.2.length := absorbTabs_pos (slotBytes_length _) t ht
  have hTb : ∀ q, InRange t.1 t.2.length q → Prot σ0 T sc m0 q ∧ ¬ SlotW m0 q := fun q hq =>
    absorbTabs_byte h hS ht hq
  rcases List.mem_cons.mp hr with rfl | hr
  · exact Fragment.apart_of_disjoint (show 0 < mbBytes by decide) hT (hdr_noWrap h) hnw'
      fun q h1 h2 => (hTb q h2).2 (slotW_frame (show (1344, 328) ∈ slotsW by decide) h1)
  · exact Fragment.apart_of_disjoint (hpos r hr) hT (hfr r hr (hpos r hr)).2.2.2.1 hnw'
      fun q h1 h2 => have hp := (hTb q h2).1
        not_new_of hp.1 hp.2.1 ((hfr r hr (hpos r hr)).byte h1)

/-- The sink's environment is a frame slot apart from the builder's header. -/
theorem envTab_apart_hdr (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {q : BitVec 64}
    (hq : InRange (envTab m0).1 (envTab m0).2.length q) : ¬ InRange (frameAt m0 1344) 328 q := fun h2 =>
  (slot_off h (o := 296) (n := 8) (o' := 1344) (n' := 328) (by decide) (by decide) (.inl (by decide)) h2).2
    (by rw [envTab_length] at hq; exact hq)

/-- **A byte of the sink's environment** is protected and in a frame slot the fragment writes. -/
theorem envTab_byte (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {q : BitVec 64}
    (hq : InRange (envTab m0).1 (envTab m0).2.length q) : Prot σ0 T sc m0 q ∧ SlotW m0 q := by
  rw [envTab_length] at hq
  exact ⟨prot_frame h hS (h.2.2.1.inFrag_slot (show 296 + 8 ≤ 2888 by decide) hq),
    slotW_frame (show (296, 8) ∈ slotsW by decide) hq⟩

/-- A byte of the flags' pointer is one of the builder's header. -/
theorem ptrWord_slot (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {q : BitVec 64}
    (hw : PtrWord (frameAt m0 1344) q) : InRange (frameAt m0 1344) 328 q := by
  have hnwp := hdr_noWrap h
  have e : (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsPtr).toNat = (frameAt m0 1344).toNat + 288 := by
    unfold NoWrap at hnwp; exact MerkleInst.toNat_add_ofNat (by unfold mbFlagsPtr; omega)
  unfold PtrWord at hw
  rw [Sym.inRange_iff (by rw [e]; unfold NoWrap at hnwp; omega), e] at hw
  rw [Sym.inRange_iff hnwp]
  omega

/-- **The Merkle sink's invariant with its tables `keepTabs`** from the one without, at memory `d` that keeps the
start's data memory, the read-only data's bytes (`RoKept`) and the sink's environment: the tables' bytes are
protected, so none of `Arena` (`hA`), of a scratch cell or of the builder's regions (`hreg`, nonempty). -/
theorem merkleInv_keep (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {np up : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher} {Arena : BitVec 64 → Prop}
    {d : MachineData}
    (h0 : MerkleInv (frameAt m0 1344) np up uptr N cut lh [] Arena (keepFree T sc) d.dmem)
    (hk0 : Kept m0.dmem d.dmem) (hro : RoKept m0 d) (henv : BytesAt d.dmem (envTab m0).1 (envTab m0).2)
    (hA : ∀ q, Prot σ0 T sc m0 q → ¬ Arena q)
    (hpos : ∀ r ∈ (merkleRegions (frameAt m0 1344) np up uptr N cut []).tail, 0 < r.2)
    (hreg : ∀ r ∈ (merkleRegions (frameAt m0 1344) np up uptr N cut []).tail, ∀ q, InRange r.1 r.2 q →
      ¬ Prot σ0 T sc m0 q) :
    MerkleInv (frameAt m0 1344) np up uptr N cut lh (keepTabs m0) Arena (keepFree T sc) d.dmem := by
  have hnw0 := h0.2.2.2.2.1
  have hnwe : NoWrap (envTab m0).1 (envTab m0).2.length := by
    rw [envTab_length]; exact noWrap_slot h (by decide) (by decide)
  have he0 : 0 < (envTab m0).2.length := by rw [envTab_length]; decide
  refine merkleInv_tabs h0 (fun t ht q hq => ?_) (fun t ht => ?_) (fun r hr => ?_) ?_ ?_
  · rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨hp, hw⟩ := absorbTabs_byte h hS ht hq
      exact ⟨hA q hp, not_free_of_prot hp, fun hw' => hw (ptrWord_slotW h hw'), hk0 _ hp.2.1⟩
    · rw [List.mem_singleton.mp ht] at hq
      have hp := (envTab_byte h hS hq).1
      exact ⟨hA q hp, not_free_of_prot hp, fun hw' => envTab_apart_hdr h hq (ptrWord_slot h hw'), hk0 _ hp.2.1⟩
  · rcases List.mem_append.mp ht with ht | ht
    · exact absorbTabs_kept h hro ht
    · rw [List.mem_singleton.mp ht]; exact henv
  · simp only [keepTabs, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact absorbTabs_noWrap h hr
    · exact hnwe
  · simp only [keepTabs, List.map_append, List.map_cons, List.map_nil]
    refine List.pairwise_append.mpr ⟨absorbTabs_pairwise h, List.pairwise_singleton _ _, fun r hr r' hr' => ?_⟩
    rw [List.mem_singleton.mp hr']
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact Fragment.apart_of_disjoint (absorbTabs_pos (slotBytes_length _) t ht) he0
      (absorbTabs_noWrap h (List.mem_map_of_mem ht)) hnwe
      fun q h1 h2 => (absorbTabs_byte h hS ht h1).2 (envTab_byte h hS h2).2
  · intro r hr r' hr'
    have hprot : ∀ q, InRange r'.1 r'.2 q → Prot σ0 T sc m0 q := by
      simp only [keepTabs, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at hr'
      rcases hr' with hr' | rfl
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr'
        exact fun q hq => (absorbTabs_byte h hS ht hq).1
      · exact fun q hq => (envTab_byte h hS hq).1
    have hpos' : 0 < r'.2 := by
      simp only [keepTabs, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at hr'
      rcases hr' with hr' | rfl
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr'
        exact absorbTabs_pos (slotBytes_length _) t ht
      · exact he0
    have hnw' : NoWrap r'.1 r'.2 := by
      simp only [keepTabs, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at hr'
      rcases hr' with hr' | rfl
      · exact absorbTabs_noWrap h hr'
      · exact hnwe
    have e : merkleRegions (frameAt m0 1344) np up uptr N cut [] =
        (frameAt m0 1344, mbBytes) :: (merkleRegions (frameAt m0 1344) np up uptr N cut []).tail := rfl
    rw [e] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · refine Fragment.apart_of_disjoint (show 0 < mbBytes by decide) hpos' (hdr_noWrap h) hnw'
        fun q h1 h2 => ?_
      simp only [keepTabs, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at hr'
      rcases hr' with hr' | rfl
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr'
        exact (absorbTabs_byte h hS ht h2).2 (slotW_frame (show (1344, 328) ∈ slotsW by decide) h1)
      · exact envTab_apart_hdr h h2 h1
    · exact Fragment.apart_of_disjoint (hpos r hr) hpos' (hnw0 r (by rw [e]; exact List.mem_cons_of_mem _ hr))
        hnw' fun q h1 h2 => hreg r hr q h1 (hprot q h2)

/-- **The Merkle sink's invariant at the loop's entry**: `new`'s builder at `1344(%rsp)`, its tables `keepTabs`
(`absorb`'s with the `call_mut` slot's bytes at the start, and the sink's environment), the flags' bytes
`keepArena`, the scratch cells. -/
theorem inv_of_pin (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {pin : JPins}
    {σ : RtState} {d : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) :
    MerkleInv (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (builder0 lanes m0).leaves (keepTabs m0)
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) d.dmem := by
  have hpos := pin_pos hps
  have hreg := pin_regions hps
  have hfr := hps.2.2.1.2.1
  refine merkleInv_keep h hS (inv0_of_pin h hS hps) hps.2.1 hps.2.2.2.2.2.2.2.2.2.1 hps.2.2.2.2.2.2.2.2.2.2.2
    (fun q hp ha => hp.not_rtMem ha.1) (fun r hr => ?_) (fun r hr q hq hp => ?_)
  · simp only [hreg, List.tail_cons] at hr; exact hpos r hr
  · simp only [hreg, List.tail_cons] at hr
    exact not_new_of hp.1 hp.2.1 ((hfr r hr (hpos r hr)).byte hq)

end

#guard_axioms node_toNat
#guard_axioms unit_toNat
#guard_axioms inBuilder_blocks
#guard_axioms window_not_keepArena
#guard_axioms FreshK.mapped
#guard_axioms layout_of_pin
#guard_axioms merkleAt_of_builderAt
#guard_axioms merkleInv_tabs
#guard_axioms inv_of_pin

end

end ProverAsm.Commit.X64.Keep
