module

public import ProverAsm.Layout.FillJob.Kit
public import ProverAsm.Bus.X64.Kit
public import NativeRustc.Bytes

/-!
# The fills' jobs' invariant and `Same`, framed

What the admissibility of the fills' jobs (`Admissible.lean`) needs of `FillInv`, `FillRel` and `FillSame`:

- the bytes each predicate reads: `FillEnvAt` its environment's regions (`fillEnvAt_agree`), the read-only data
  (`rodata_agree`), `GPowTablesMem` `TABLES`' 56 bytes and its buffers (`gPowTablesMem_agree`);
- `TABLES`' buffers in memory are the job's heap (`mem_gPowBlocks`), each one `GPowTablesMem` lets live
  (`gPowBlocks_live`), so a `FillRel` memory's buffers miss the job's bytes and the windows (`FillRel.not_blocks`);
- `FillInv` holds of a memory of the dispatch that agrees with an invariant one on what the claims read outside
  `TABLES`' 56 bytes and on the windows (`fillInv_transfer`).
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Commit (off UsizeAt KsAt)
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

/-! ## Bytes that agree -/

variable {d d' : DataMem}

theorem off_add_inRange (b : BitVec 64) {o i n : Nat} (h : o + i < n) :
    InRange b n (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_off b h

theorem bytesAt_agree {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hag : ∀ i < bs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : BytesAt d' a bs :=
  fun i hi ↦ (hag i hi).trans (h i hi)

theorem wordAt_agree {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hag : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WordAt d' a n v :=
  ⟨fun i hi ↦ by rw [hag i hi]; exact h.1 i hi, (wordOf_congr hag).trans h.2⟩

theorem length_wordBytes8 (w : UInt64) : (LeanVM.Protocol.KeccakHash.wordBytes w).length = 8 :=
  NativeRustc.length_wordBytes w

theorem usizeAt_agree {a : BitVec 64} {n : Nat} (h : UsizeAt d a n)
    (hag : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : UsizeAt d' a n :=
  ⟨h.1, bytesAt_agree h.2 fun i hi ↦ hag i (by rw [length_wordBytes8] at hi; exact hi)⟩

theorem length_ksBytes : ∀ xs : List LeanVM.Parameters.K, (xs.flatMap LeanVM.Parameters.K.toBytes).length = 8 * xs.length
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, length_ksBytes xs, List.length_cons,
      show x.toBytes.length = 8 from length_wordBytes8 _]
    omega

theorem ksAt_agree {a : BitVec 64} {xs : List LeanVM.Parameters.K} (h : KsAt d a xs)
    (hag : ∀ i < 8 * xs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : KsAt d' a xs :=
  ⟨h.1, bytesAt_agree h.2 fun i hi ↦ hag i (by rw [length_ksBytes] at hi; exact hi)⟩

/-- A `usize`'s word. -/
theorem wordOf_usizeAt {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : wordOf d a 8 = n :=
  (wordAt_of_digits (h.1.trans_eq (by decide)) fun i hi ↦ by
    rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i hi]
    simp only [NativeRustcX64.Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1, Nat.pow_mul]).2

/-- A byte of the `n` bytes from `b` is `b` plus its offset. -/
theorem eq_add_sub (b p : BitVec 64) : p = b + BitVec.ofNat 64 (p - b).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-! ## `TABLES` -/

section
variable [Kraken.Labels]

/-- `TABLES`' 56 bytes. -/
abbrev T56 (p : BitVec 64) : Prop := InRange (addrOf gPowTablesLabel) 56 p

/-- **`TABLES`' buffers, once built** (the `Once` word `0`): one block a `Vec`, its buffer and capacity's bytes. -/
theorem mem_gPowBlocks (hw : WordAt d (addrOf gPowTablesLabel + 48#64) 4 0) (b : BitVec 64 × Nat) :
    b ∈ gPowBlocks d ↔ ∃ k < 2, b = (BitVec.ofNat 64 (wordOf d (off (addrOf gPowTablesLabel) (24 * k + 8)) 8),
      8 * wordOf d (off (addrOf gPowTablesLabel) (24 * k)) 8) := by
  rw [gPowBlocks_eq]
  simp only [hw.2, ↓reduceIte, List.mem_map, List.mem_range]
  exact ⟨fun ⟨k, hk, e⟩ ↦ ⟨k, hk, e.symm⟩, fun ⟨k, hk, e⟩ ↦ ⟨k, hk, e.symm⟩⟩

/-- Unbuilt (the `Once` word `3`), `TABLES` has no buffers. -/
theorem gPowBlocks_nil (hw : WordAt d (addrOf gPowTablesLabel + 48#64) 4 3) : gPowBlocks d = [] := by
  rw [gPowBlocks_eq]
  simp only [hw.2]
  rfl

/-- The `k`th `Vec` of a built `TABLES` is its `k`th block. -/
theorem vec_mem_gPowBlocks (hw : WordAt d (addrOf gPowTablesLabel + 48#64) 4 0) {k : Nat} (hk : k < 2)
    {buf : BitVec 64} {cap : Nat} (hc : UsizeAt d (off (addrOf gPowTablesLabel) (24 * k)) cap)
    (hb : UsizeAt d (off (addrOf gPowTablesLabel) (24 * k + 8)) buf.toNat) : (buf, 8 * cap) ∈ gPowBlocks d :=
  (mem_gPowBlocks hw _).mpr ⟨k, hk, by rw [wordOf_usizeAt hc, wordOf_usizeAt hb, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]⟩

/-- **Every block of `TABLES` in memory is one `GPowTablesMem` lets live.** -/
theorem gPowBlocks_live {L : BitVec 64 × Nat → Prop} (h : GPowTablesMem L d) : ∀ b ∈ gPowBlocks d, L b := by
  intro b hb
  obtain ⟨-, -, -, h3 | ⟨h0, hk⟩⟩ := h
  · rw [gPowBlocks_nil h3] at hb; cases hb
  · obtain ⟨k, hk2, rfl⟩ := (mem_gPowBlocks h0 b).mp hb
    obtain ⟨buf, cap, hc, hbf, -, -, hl, -⟩ := hk k hk2
    rw [wordOf_usizeAt hc, wordOf_usizeAt hbf, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hl

/-- **`TABLES`' buffers are apart from what the live blocks are apart from**: a `BuildPre` producer with `TABLES`
built takes the stack, the regions `R` and the workers' scratches off its buffers. A buffer is a live block
(`gPowBlocks_live`); a scratch's line, nonempty, is a live block too (`TlsScratch`) and none of `TABLES`' (`hown`:
each is its own `Vec`'s allocation), so the two are apart (`LiveDisjoint`); a scratch's cell is in no live block
(`hcell`: it is thread-local storage, not heap). -/
theorem gPowBlocks_apart_of_live {σ : RtState} {m : MachineData} {S T : Nat} {R : List (BitVec 64 × Nat)}
    {sc : Scratches} (h : GPowTablesAt σ m.dmem) (hla : LiveApart σ m.dmem)
    (hst : ∀ b ∈ σ.live, OffStack m S b.1 b.2)
    (hR : ∀ p, (∃ b ∈ σ.live, InRange b.1 b.2 p) → ¬ InRegions R p)
    (hts : TlsScratch σ T sc.tbs sc.off sc.lines m.dmem)
    (hown : ∀ i < T, lineBlock (sc.lines i) ∉ gPowBlocks m.dmem)
    (hcell : ∀ i < T, ∀ b ∈ σ.live, ∀ p, InRange b.1 b.2 p →
      ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes p) :
    (∀ b ∈ gPowBlocks m.dmem, OffStack m S b.1 b.2) ∧ RegionsApart (gPowBlocks m.dmem) R ∧
      RegionsApart (sc.regions T) (gPowBlocks m.dmem) := by
  refine ⟨fun b hb ↦ hst b (gPowBlocks_live h.2 b hb), fun p ⟨b, hb, hin⟩ ↦ hR p ⟨b, gPowBlocks_live h.2 b hb, hin⟩,
    fun p ⟨r, hr, hc⟩ ⟨b, hb, hin⟩ ↦ ?_⟩
  have hbl := gPowBlocks_live h.2 b hb
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hi := List.mem_range.mp hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hcell i hi b hbl p hin hc
  have hpos : 0 < (sc.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
    have hc' : (p - (lineBlock (sc.lines i)).1).toNat < lineBytes * (sc.lines i).2 := hc
    rw [h0, Nat.mul_zero] at hc'
    exact Nat.not_lt_zero _ hc'
  have hl := (hts i hi).2.1 hpos
  have hd : σ.live.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := hla.2.1
  have hap : Apart (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 b.1 b.2 :=
    haveI : Std.Symm fun b b' : BitVec 64 × Nat ↦ Apart b.1 b.2 b'.1 b'.2 :=
      ⟨fun _ _ h ↦ by unfold Apart at h ⊢; omega⟩
    hd.forall hl hbl fun e ↦ hown i hi (by rw [e]; exact hb)
  have hx := (hla.2.2 _ hl).2.1
  have hy := (hla.2.2 _ hbl).2.1
  unfold NoWrap at hx hy
  rw [NativeRustcX64.Sym.inRange_iff hx] at hc
  rw [NativeRustcX64.Sym.inRange_iff hy] at hin
  unfold Apart at hap
  omega

/-- **`GPowTablesMem` reads `TABLES`' 56 bytes and its buffers.** -/
theorem gPowTablesMem_agree {L : BitVec 64 × Nat → Prop} (h : GPowTablesMem L d)
    (hag : ∀ p, T56 p ∨ InRegions (gPowBlocks d) p → d'.get? p = d.get? p) : GPowTablesMem L d' := by
  have hT : ∀ o i, o + i < 56 → d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o i h ↦ hag _ (.inl (off_add_inRange _ h))
  obtain ⟨hmap, hnw, hal, hcase⟩ := h
  refine ⟨fun i hi ↦ ?_, hnw, hal, ?_⟩
  · rw [hag _ (.inl (inRange_off _ hi))]; exact hmap i hi
  rcases hcase with h3 | ⟨h0, hk⟩
  · exact .inl (wordAt_agree h3 fun i hi ↦ hT 48 i (by omega))
  refine .inr ⟨wordAt_agree h0 fun i hi ↦ hT 48 i (by omega), fun k hk2 ↦ ?_⟩
  obtain ⟨buf, cap, hc, hbf, hl, hcap, hlive, hks⟩ := hk k hk2
  have hblk := vec_mem_gPowBlocks h0 hk2 hc hbf
  have hlen : ((List.range (2 ^ 16)).map fun i ↦ LeanVM.Parameters.g ^ (2 ^ (16 * k) * i)).length = 2 ^ 16 := by
    simp
  refine ⟨buf, cap, usizeAt_agree hc fun i hi ↦ hT _ i (by omega), usizeAt_agree hbf fun i hi ↦ hT _ i (by omega),
    usizeAt_agree hl fun i hi ↦ hT _ i (by omega), hcap, hlive, ksAt_agree hks fun i hi ↦ ?_⟩
  rw [hlen] at hi
  exact hag _ (.inr ⟨_, hblk, inRange_off buf (by omega)⟩)

/-- **`TABLES`' buffers are the job's heap**: `gPowBlocks` reads `TABLES`' 56 bytes alone. -/
theorem gPowBlocks_agree (hag : ∀ p, T56 p → d'.get? p = d.get? p) : gPowBlocks d' = gPowBlocks d :=
  gPowBlocks_congr fun p hp ↦ hag p hp

/-- **`GPowTablesMem` asks `Live` of `TABLES`' buffers alone.** -/
theorem _root_.ProverAsm.Statement.Build.X64.GPowTablesMem.of_blocks {L L' : BitVec 64 × Nat → Prop}
    (h : GPowTablesMem L d) (hL : ∀ b ∈ gPowBlocks d, L' b) : GPowTablesMem L' d := by
  obtain ⟨hmap, hnw, hal, h3 | ⟨h0, hk⟩⟩ := h
  · exact ⟨hmap, hnw, hal, .inl h3⟩
  refine ⟨hmap, hnw, hal, .inr ⟨h0, fun k hk2 ↦ ?_⟩⟩
  obtain ⟨buf, cap, hc, hbf, hl, hcap, -, hks⟩ := hk k hk2
  exact ⟨buf, cap, hc, hbf, hl, hcap, hL _ (vec_mem_gPowBlocks h0 hk2 hc hbf), hks⟩

/-- **`GPowTablesAt` across a change** that keeps `TABLES`' 56 bytes and its buffers, the runtime then owning no
byte of `TABLES` and its buffers live. -/
theorem _root_.ProverAsm.Statement.Build.X64.GPowTablesAt.transfer {σ σ' : RtState} (h : GPowTablesAt σ d)
    (hown : ∀ i < 56, ¬ σ'.own (addrOf gPowTablesLabel + BitVec.ofNat 64 i)) (hl : ∀ b ∈ gPowBlocks d, b ∈ σ'.live)
    (hag : ∀ p, T56 p ∨ InRegions (gPowBlocks d) p → d'.get? p = d.get? p) : GPowTablesAt σ' d' :=
  ⟨hown, (gPowTablesMem_agree h.2 hag).of_blocks fun b hb ↦
    hl b (by rwa [← gPowBlocks_agree fun p hp ↦ hag p (.inl hp)])⟩

variable {kind : TableKind} {y : FillEnv} {a : FillArgs} {Fresh : BitVec 64 → Prop} {d0 : DataMem}

/-- **A memory of the dispatch keeps its buffers off the job's bytes and the windows.** -/
theorem FillRel.not_blocks (h : FillRel kind y a Fresh d0 d) {p : BitVec 64} (hp : InRegions (gPowBlocks d) p) :
    ¬ FillJ kind y a p ∧ ¬ InRegions (fillColRegions kind a) p := by
  obtain ⟨b, hb, hin⟩ := hp
  have := gPowBlocks_live h.1 b hb _ hin
  rwa [← eq_add_sub b.1 p] at this

/-- **`FillRel` survives a change that keeps `TABLES`' 56 bytes and its buffers and stays `d0`'s elsewhere but at
the windows.** -/
theorem FillRel.transfer (h : FillRel kind y a Fresh d0 d)
    (hT : ∀ p, T56 p ∨ InRegions (gPowBlocks d) p → d'.get? p = d.get? p)
    (hout : ∀ q, ¬ T56 q → ¬ InRegions (gPowBlocks d) q → ¬ InRegions (fillColRegions kind a) q →
      d'.get? q = d.get? q) : FillRel kind y a Fresh d0 d' := by
  have hb : gPowBlocks d' = gPowBlocks d := gPowBlocks_agree fun p hp ↦ hT p (.inl hp)
  have hw : ∀ q, ¬ InRegions (fillColRegions kind a) q → d'.get? q = d.get? q := fun q h3 ↦ by
    by_cases h1 : T56 q
    · exact hT q (.inl h1)
    by_cases h2 : InRegions (gPowBlocks d) q
    · exact hT q (.inr h2)
    · exact hout q h1 h2 h3
  refine ⟨gPowTablesMem_agree h.1 hT, fun q h1 h2 h3 ↦ ?_, fun hd q h3 ↦ (hw q h3).trans (h.2.2.1 hd q h3),
    fun hd b hb' ↦ h.2.2.2 hd b (hb ▸ hb')⟩
  rw [hb] at h2
  rw [hw q h3]
  exact h.2.1 q h1 h2 h3

/-- Unbuilt, `TABLES` has no buffers. -/
theorem gPowBlocks_of_unbuilt {d : DataMem} (h : ¬ TablesBuilt d) : gPowBlocks d = [] := by
  unfold gPowBlocks
  simp only [h, ↓reduceIte]

/-- **A memory is one of the dispatch from itself**, `TABLES` in place with its buffers apart from the job's bytes
and the windows. -/
theorem FillRel.self {d : DataMem}
    (h : GPowTablesMem (fun b ↦ ∀ i < b.2, ¬ FillJ kind y a (b.1 + BitVec.ofNat 64 i) ∧
      ¬ InRegions (fillColRegions kind a) (b.1 + BitVec.ofNat 64 i)) d) : FillRel kind y a Fresh d d :=
  ⟨h, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun hb b hb' ↦ by rw [gPowBlocks_of_unbuilt hb] at hb'; cases hb'⟩

end

/-! ## `TABLES`' new buffers -/

section
variable [Kraken.Labels]

/-- **A claim's new `TABLES` buffers are `Fresh`**: from the claim's entry `m` (the runtime at `σ`, the scratches
holding `lines`) to its return `m'` (`σ'`, `lines'`), each buffer of `TABLES` at the return is one at the entry or
was not live then or was a scratch line then and is none after (`HeapOld` of `gPowBlocks`), is live at the return (`JobHeap`), so it is newly live, of the memory
the runtime could hand out at the entry (`RtStep`'s new blocks, `RtMem`), which is `Fresh` (the pool's `JobSpecIn`
precondition). `hold` is `HeapOld gPowBlocks σ T lines lines' m m'`, inline until the join: JOIN: HeapOld (a-absorbsegs b13f8b8011). -/
theorem gPow_fresh_of_claim {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {σ σ' : RtState}
    {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} {Fresh : BitVec 64 → Prop}
    (hst : RtStep rt T tbs off σ lines σ' lines' m m') (hheap : JobHeap σ' T tbs off lines' gPowBlocks m'.dmem)
    (hold : ∀ b ∈ gPowBlocks m'.dmem, b ∈ gPowBlocks m.dmem ∨ b ∉ σ.live ∨
      ∃ i < T, b = lineBlock (lines i) ∧ ∀ k < T, b ≠ lineBlock (lines' k))
    (hfresh : ∀ p, RtMem σ T lines m.dmem p → Fresh p) :
    ∀ b ∈ gPowBlocks m'.dmem, b ∈ gPowBlocks m.dmem ∨ ∀ i < b.2, Fresh (b.1 + BitVec.ofNat 64 i) := by
  intro b hb
  rcases hold b hb with h | hn | ⟨i, hi, rfl, -⟩
  · exact .inl h
  · exact .inr fun j hj ↦ hfresh _ (hst.2.2.2.2.2 b (hheap b hb).1 hn _ (inRange_off _ hj))
  · exact .inr fun j hj ↦ hfresh _ (.inr (.inr ⟨i, hi, inRange_off _ hj⟩))

end

/-! ## The environment and the read-only data -/

section
variable [Kraken.Labels] {kind : TableKind} {y : FillEnv} {a : FillArgs}

omit [Kraken.Labels] in
theorem envReg {r : BitVec 64 × Nat} (hr : r ∈ fillEnvRegions kind y) {o i : Nat} (h : o + i < r.2)
    {P : BitVec 64 → Prop} (hag : ∀ p, InRegions (fillEnvRegions kind y) p → P p) :
    P (r.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
  hag _ ⟨r, hr, off_add_inRange _ h⟩

omit [Kraken.Labels] in
theorem envReg0 {r : BitVec 64 × Nat} (hr : r ∈ fillEnvRegions kind y) {i : Nat} (h : i < r.2)
    {P : BitVec 64 → Prop} (hag : ∀ p, InRegions (fillEnvRegions kind y) p → P p) :
    P (r.1 + BitVec.ofNat 64 i) :=
  hag _ ⟨r, hr, inRange_off _ h⟩

omit [Kraken.Labels] in
/-- **The closure reads its bytes and the context's.** -/
theorem fillClosureAt_agree (h : FillClosureAt d kind y)
    (hag : ∀ p, InRegions (fillClosureRegions kind y) p → d'.get? p = d.get? p)
    (hctx : ∀ o < 96, d'.get? (y.ctx + BitVec.ofNat 64 o) = d.get? (y.ctx + BitVec.ofNat 64 o))
    (hhp : ∀ i < 8, d'.get? (y.hp + BitVec.ofNat 64 i) = d.get? (y.hp + BitVec.ofNat 64 i)) :
    FillClosureAt d' kind y := by
  have hc0 : ∀ r ∈ fillClosureRegions kind y, ∀ i < r.2, d'.get? (r.1 + BitVec.ofNat 64 i) =
      d.get? (r.1 + BitVec.ofNat 64 i) := fun r hr i hi ↦ hag _ ⟨r, hr, inRange_off _ hi⟩
  have hco : ∀ r ∈ fillClosureRegions kind y, ∀ o i, o + i < r.2 →
      d'.get? (r.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun r hr o i hi ↦ hag _ ⟨r, hr, off_add_inRange _ hi⟩
  cases kind with
  | jump =>
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h
    have hr1 : (y.clo, 32) ∈ fillClosureRegions .jump y := List.mem_cons_self
    have hr2 : (y.cs, 16) ∈ fillClosureRegions .jump y := List.mem_cons_of_mem _ List.mem_cons_self
    have hr3 : (y.ms, 8) ∈ fillClosureRegions .jump y :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨wordAt_agree c1 fun i hi ↦ hc0 _ hr1 i (by simp only; omega),
      wordAt_agree c2 fun i hi ↦ hco _ hr1 8 i (by simp only; omega),
      wordAt_agree c3 fun i hi ↦ hco _ hr1 16 i (by simp only; omega),
      wordAt_agree c4 fun i hi ↦ hco _ hr1 24 i (by simp only; omega), fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [show off y.cs i = y.cs + BitVec.ofNat 64 i from rfl, hc0 _ hr2 i (by simp only; omega),
        show off y.ctx (56 + i) = y.ctx + BitVec.ofNat 64 (56 + i) from rfl, hctx _ (by omega)]
      exact c5 i hi
    · rw [show off y.ms i = y.ms + BitVec.ofNat 64 i from rfl, hc0 _ hr3 i (by simp only; omega),
        show off y.ctx (32 + i) = y.ctx + BitVec.ofNat 64 (32 + i) from rfl, hctx _ (by omega)]
      exact c6 i hi
  | keccak =>
    obtain ⟨c1, c2, c3⟩ := h
    have hr2 : (y.cs, 8) ∈ fillClosureRegions .keccak y := List.mem_cons_of_mem _ List.mem_cons_self
    refine ⟨wordAt_agree c1 fun i hi ↦ hc0 _ List.mem_cons_self i (by simp only; omega),
      wordAt_agree c2 fun i hi ↦ hco _ List.mem_cons_self 8 i (by simp only; omega), fun i hi ↦ ?_⟩
    rw [show off y.cs i = y.cs + BitVec.ofNat 64 i from rfl, hc0 _ hr2 i (by simp only; omega),
      show off y.hp i = y.hp + BitVec.ofNat 64 i from rfl, hhp i hi]
    exact c3 i hi
  | arith _ | set | deref =>
    obtain ⟨c1, c2, c3⟩ := h
    exact ⟨wordAt_agree c1 fun i hi ↦ hc0 _ List.mem_cons_self i (by simp only; omega),
      wordAt_agree c2 fun i hi ↦ hc0 _ (List.mem_cons_of_mem _ List.mem_cons_self) i (by simp only; omega),
      wordAt_agree c3 fun i hi ↦ hco _ List.mem_cons_self 8 i (by simp only; omega)⟩

omit [Kraken.Labels] in
/-- **`FillEnvAt` reads its environment's bytes** (`fillEnvRegions`, the context's first 96 among them). -/
theorem fillEnvAt_agree (h : FillEnvAt d kind y a) (hlen : a.windows.length = kind.nCommittedColumns)
    (hag : ∀ p, InRegions (fillEnvRegions kind y) p → d'.get? p = d.get? p) :
    FillEnvAt d' kind y a := by
  have hm : ∀ {r}, r ∈ [(y.data, 40), (y.hp, 8), (y.pad, 8 * runRows * kind.nCommittedColumns), (y.np, 8),
      (y.wo, 16 * kind.nCommittedColumns), (y.ctx, 96)] → r ∈ fillEnvRegions kind y :=
    fun hr ↦ List.mem_append_left _ hr
  have hdata : (y.data, 40) ∈ fillEnvRegions kind y := hm List.mem_cons_self
  have hhp : (y.hp, 8) ∈ fillEnvRegions kind y := hm (List.mem_cons_of_mem _ List.mem_cons_self)
  have hpad : (y.pad, 8 * runRows * kind.nCommittedColumns) ∈ fillEnvRegions kind y :=
    hm (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hnp : (y.np, 8) ∈ fillEnvRegions kind y :=
    hm (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hwo : (y.wo, 16 * kind.nCommittedColumns) ∈ fillEnvRegions kind y :=
    hm (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))))
  have hctxm : (y.ctx, 96) ∈ fillEnvRegions kind y :=
    hm (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have hctx : ∀ o < 96, d'.get? (y.ctx + BitVec.ofNat 64 o) = d.get? (y.ctx + BitVec.ofNat 64 o) :=
    fun o ho ↦ envReg0 hctxm (by simp only; omega) hag
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have hd : ∀ o, o + 8 ≤ 40 → ∀ i < 8, d'.get? (y.data + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (y.data + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o ho i hi ↦ envReg hdata (by simp only; omega) hag
  refine ⟨wordAt_agree h1 fun i hi ↦ envReg0 hdata (by simp only; omega) hag,
    wordAt_agree h2 (hd 8 (by omega)), wordAt_agree h3 (hd 16 (by omega)), wordAt_agree h4 (hd 24 (by omega)),
    wordAt_agree h5 (hd 32 (by omega)), usizeAt_agree h6 fun i hi ↦ envReg0 hhp (by simp only; omega) hag,
    usizeAt_agree h7 fun i hi ↦ envReg0 hnp (by simp only; omega) hag,
    usizeAt_agree h8 fun i hi ↦ by
      rw [show off y.ctx 24 + BitVec.ofNat 64 i = y.ctx + BitVec.ofNat 64 (24 + i) by
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact hctx _ (by omega),
    fillClosureAt_agree h9 (fun p ⟨r, hr, hin⟩ ↦ hag p ⟨r, List.mem_append_right _ hr, hin⟩) hctx
      fun i hi ↦ envReg0 hhp (by simp only; omega) hag,
    fun c hc ↦ ksAt_agree (h10 c hc) fun i hi ↦ envReg hpad ?_ hag, fun i hi ↦ ?_⟩
  · simp only [List.length_replicate] at hi ⊢
    have : runRows * c + runRows ≤ runRows * kind.nCommittedColumns := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc
    have hr : runRows = 32 := rfl
    rw [hr] at hi this ⊢
    omega
  · have hi' : i < kind.nCommittedColumns := hlen ▸ hi
    obtain ⟨w1, w2⟩ := h11 i hi
    exact ⟨wordAt_agree w1 fun j hj ↦ envReg hwo (by simp only; omega) hag,
      fun hne ↦ usizeAt_agree (w2 hne) fun j hj ↦ envReg hwo (by simp only; omega) hag⟩

omit [Kraken.Labels] in
theorem length_rcBytes : ProverAsm.Statement.Keccak.rcBytes.length = 192 := by
  unfold ProverAsm.Statement.Keccak.rcBytes
  have h : ∀ l : List UInt64, (l.flatMap LeanVM.Protocol.KeccakHash.wordBytes).length = 8 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.flatMap_cons, List.length_append, ih, length_wordBytes8, List.length_cons]; omega
  rw [h]
  rfl

/-- **The read-only data's predicates read the read-only data** (`fillRodata`). -/
theorem rodata_agree (hag : ∀ p, InRegions fillRodata p → d'.get? p = d.get? p)
    (ht : ∀ t ∈ tableFillTables ++ unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables,
      ProverAsm.Statement.TableDataAt d t)
    (hrc : ProverAsm.Statement.TranscriptTier.RcAt d) (hv : GPowInitVtableAt d) :
    (∀ t ∈ tableFillTables ++ unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables,
      ProverAsm.Statement.TableDataAt d' t) ∧ ProverAsm.Statement.TranscriptTier.RcAt d' ∧
      GPowInitVtableAt d' := by
  refine ⟨fun t htm ↦ ⟨bytesAt_agree (ht t htm).1 fun i hi ↦ hag _ ⟨(addrOf t.1, t.2.length), ?_,
      inRange_off _ hi⟩, (ht t htm).2⟩,
    bytesAt_agree hrc fun i hi ↦ hag _ ⟨(ProverAsm.Statement.TranscriptTier.rcAddr,
      ProverAsm.Statement.TranscriptTier.rcSize), by simp [fillRodata], inRange_off _ (by rw [length_rcBytes] at hi; exact hi)⟩,
    wordAt_agree hv.1 fun i hi ↦ hag _ ⟨(addrOf gPowInitVtableLabel, 40), by simp [fillRodata],
      off_add_inRange _ (by omega)⟩, hv.2⟩
  exact List.mem_append_left _ (List.mem_map.mpr ⟨t, htm, rfl⟩)

/-! ## The invariant -/

variable {Fresh : BitVec 64 → Prop} {d0 : DataMem}

/-- **`FillInv` holds of a memory of a dispatch** (`FillRel`, from any start `d0'`) that agrees with an invariant
memory on what the claims read outside `TABLES`' 56 bytes and whose windows are mapped. -/
theorem fillInv_transfer {d0' : DataMem} (h : FillInv kind y a Fresh d0 d) (hrel : FillRel kind y a Fresh d0' d')
    (hag : ∀ p, ¬ T56 p → FillReads kind y a p → d'.get? p = d.get? p)
    (hwin : ∀ p, InRegions (fillColRegions kind a) p → (d'.get? p).isSome) : FillInv kind y a Fresh d0' d' := by
  obtain ⟨henv, hctx, hdet, hlen, hwins, ht, hrc, hv, -, hnw, hmap, hT, hcols, hlast, hin⟩ := h
  have hreg : ∀ p, InRegions (fillEnvRegions kind y ++ fillRodata) p ∨ a.reads p → d'.get? p = d.get? p :=
    fun p hp ↦ hag p (hT p hp) (by
      rcases hp with hp | hp
      · exact .inl hp
      · exact .inr (.inl hp))
  have henvR : ∀ p, InRegions (fillEnvRegions kind y) p → d'.get? p = d.get? p := fun p ⟨r, hr, hin⟩ ↦
    hreg p (.inl ⟨r, List.mem_append_left _ hr, hin⟩)
  have hroR : ∀ p, InRegions fillRodata p → d'.get? p = d.get? p := fun p ⟨r, hr, hin⟩ ↦
    hreg p (.inl ⟨r, List.mem_append_right _ hr, hin⟩)
  have hrd : ∀ p, a.reads p → d'.get? p = d.get? p := fun p hp ↦ hreg p (.inr hp)
  obtain ⟨ht', hrc', hv'⟩ := rodata_agree hroR ht hrc hv
  refine ⟨fillEnvAt_agree henv hlen henvR, hdet d' hrd, fun d'' h'' ↦ hdet d'' fun p hp ↦ (h'' p hp).trans
    (hrd p hp), hlen, hwins, ht', hrc', hv', hrel, hnw, fun p hp ↦ ?_, hT, ?_, hlast, hin⟩
  · by_cases h56 : T56 p
    · rw [eq_add_sub (addrOf gPowTablesLabel) p]; exact hrel.1.1 _ h56
    · rw [hag p h56 hp]; exact hmap p hp
  · obtain ⟨hcm, hap, hra, hrw⟩ := hcols
    refine ⟨fun c hc ↦ ⟨fun i hi ↦ hwin _ ⟨(c, 8 * a.height), ?_, inRange_off _ hi⟩, (hcm c hc).2⟩, hap, hra, hrw⟩
    simp only [fillColRegions]
    simp only [List.mem_map] at hc ⊢
    obtain ⟨x, hx, rfl⟩ := hc
    exact ⟨x, hx, rfl⟩

/-- The windows of the height are mapped in an invariant memory. -/
theorem FillInv.windows_mapped {d : DataMem} (h : FillInv kind y a Fresh d0 d) {p : BitVec 64}
    (hp : InRegions (fillColRegions kind a) p) : (d.get? p).isSome := by
  obtain ⟨r, hr, hin⟩ := hp
  have hc : r.1 ∈ fillAddrs kind a := by
    simp only [fillColRegions, List.mem_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  have hr2 : r.2 = 8 * a.height := by
    simp only [fillColRegions, List.mem_map] at hr
    obtain ⟨x, -, rfl⟩ := hr
    rfl
  rw [eq_add_sub r.1 p]
  exact (h.2.2.2.2.2.2.2.2.2.2.2.2.1.1 r.1 hc).1 _ (hr2 ▸ hin)

end

end

end ProverAsm.Contract.Layout
