module

public import ProverAsm.Bus.X64.LayoutTables.Counted.Facts
public import ProverAsm.Bus.X64.LayoutTables.Heap

/-!
# `counted`'s closure: the result as it grows

After pass `j` the result's `Vec` holds the forms of the first `j` slices (`Built`): a `Vec<Form>` (`FormsAt`)
whose buffer is below `2^63` bytes, whose buffer and trees are the live blocks the call added (`LiveSwap` with
nothing taken back), each handed out during the call (`NewBlk`), pairwise apart. A pass, `spec_extend` from the
`Vec`, appends a slice's clones (`built_step`): the old forms move with the buffer (their bytes copied, their trees
untouched), the clones are new.

A byte of a block handed out during the call was the runtime's or unmapped at the entry; a byte of the frame,
the stack or a region the function reads was data memory and not the runtime's: so the two are apart
(`apart_of_new`), the argument behind most of what follows.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Counted

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive LiveSwap NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-! ## Blocks -/

theorem Buf.block_pos {b : Buf} {size : Nat} (hs : 0 < size) : ∀ x ∈ b.block size, 0 < x.2 := by
  intro x hx
  unfold Buf.block at hx
  split at hx
  · cases hx
  · rename_i hc
    rw [List.mem_singleton.mp hx]
    exact Nat.mul_pos hs (Nat.pos_of_ne_zero hc)

/-- A subtree's blocks are nonempty. -/
theorem Node.blocks_pos : ∀ (n : Node), ∀ x ∈ n.blocks, 0 < x.2
  | .mk a keys edges => by
    intro x hx
    unfold Node.blocks at hx
    rcases List.mem_cons.mp hx with h | h
    · rw [h]
      exact Nat.lt_of_lt_of_le (by decide) (Node.size_ge edges)
    rcases List.mem_append.mp h with h | h
    · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp h
      exact Buf.block_pos (by decide) x hk
    · obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp h
      obtain ⟨⟨c, hc⟩, -, rfl⟩ := List.mem_map.mp hl
      exact Node.blocks_pos c x hx
termination_by n => n
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  simp only [Node.mk.sizeOf_spec]
  omega

theorem formBlocks_pos {t : Option Node} : ∀ x ∈ formBlocks t, 0 < x.2 := by
  cases t with
  | none => intro x hx; cases hx
  | some n => exact Node.blocks_pos n

/-- **Two bytes of apart ranges differ.** -/
theorem ne_of_apart {b c : BitVec 64} {n m i j : Nat} (h : Apart b n c m) (hb : NoWrap b n) (hc : NoWrap c m)
    (hi : i < n) (hj : j < m) : b + BitVec.ofNat 64 i ≠ c + BitVec.ofNat 64 j := fun he => by
  unfold NoWrap at hb hc
  have e1 := toNat_add_ofNat b i (by omega)
  have e2 := toNat_add_ofNat c j (by omega)
  rw [he] at e1
  unfold Apart at h
  omega

/-- A nonempty range is not apart from itself. -/
theorem not_apart_self {b : BitVec 64} {n : Nat} (hn : 0 < n) : ¬Apart b n b n := by
  unfold Apart
  omega

/-- A nonempty block in both halves of a pairwise apart list: none. -/
theorem not_mem_both {l1 l2 : List (BitVec 64 × Nat)} (h : (l1 ++ l2).Pairwise (fun x y => Apart x.1 x.2 y.1 y.2))
    {x : BitVec 64 × Nat} (h1 : x ∈ l1) (h2 : x ∈ l2) (hx : 0 < x.2) : False :=
  not_apart_self hx ((List.pairwise_append.mp h).2.2 x h1 x h2)

/-- A byte of a block apart from the blocks `bs` is none of theirs. -/
theorem not_inRegions_of_apart {bs : List (BitVec 64 × Nat)} {x : BitVec 64 × Nat} (hx : NoWrap x.1 x.2)
    (hap : ∀ y ∈ bs, Apart x.1 x.2 y.1 y.2) (hnw : ∀ y ∈ bs, NoWrap y.1 y.2) {i : Nat} (hi : i < x.2) :
    ¬InRegions bs (x.1 + BitVec.ofNat 64 i) := fun h => by
  obtain ⟨y, hy, j, hj, he⟩ := InRegions.cases h
  exact ne_of_apart (hap y hy) hx (hnw y hy) hi hj he

/-- **Two slices side by side** are one. -/
theorem formSlice_append {d : DataMem} {a : BitVec 64} {fs fs2 : List FormRs} {ts ts2 : List (Option Node)}
    (h1 : FormSliceAt d a fs ts) (h2 : FormSliceAt d (off a (24 * fs.length)) fs2 ts2) :
    FormSliceAt d a (fs ++ fs2) (ts ++ ts2) := by
  refine ⟨by simp only [List.length_append, h1.1, h2.1], fun i hi hi' => ?_⟩
  rcases Nat.lt_or_ge i fs.length with h | h
  · rw [List.getElem_append_left h, List.getElem_append_left (by rw [h1.1]; exact h)]
    exact h1.2 i h _
  · have hi2 : i - fs.length < fs2.length := by simp only [List.length_append] at hi; omega
    rw [List.getElem_append_right h, List.getElem_append_right (by rw [h1.1]; exact h)]
    have := h2.2 (i - fs.length) hi2 (by rw [h2.1]; exact hi2)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 24 * fs.length + 24 * (i - fs.length) = 24 * i by rw [← Nat.mul_add]; congr 1; omega] at this
    simp only [h1.1]
    exact this

/-! ## The `Vec` built so far -/

section
variable [Kraken.Labels]

/-- **The result so far**: at `a` in `d`, a `Vec<Form>` holding `fs` in the blocks `sh`, below `2^63` bytes; the
live blocks the entry's and `sh`'s, each handed out during the call, pairwise apart. -/
def Built (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : MachineData) (a : BitVec 64) (fs : List FormRs)
    (sh : FormsShape) : Prop :=
  FormsAt d.dmem a fs sh ∧ 24 * sh.buf.cap < 2 ^ 63 ∧ LiveSwap σ0 σ [] sh.blocks ∧
    (∀ x ∈ sh.blocks, NewBlk σ0 m0 σ d x.1 x.2) ∧ sh.blocks.Pairwise (fun x y => Apart x.1 x.2 y.1 y.2)

end

/-- A buffer's block: a nonempty `Vec`'s, its elements. -/
theorem buf_mem {b : Buf} {size l : Nat} (hl : l ≤ b.cap) (h0 : 0 < l) : (b.ptr, size * b.cap) ∈ b.block size := by
  unfold Buf.block
  split
  · omega
  · exact List.mem_singleton_self _

/-- The bytes a `Vec`'s first `l` elements of `24` bytes copied: as a `FormAt` moves. -/
theorem same_of_bytesOf {d d' : DataMem} {p q : BitVec 64} {n : Nat} (h : BytesAt d' q (bytesOf d p n))
    (hmap : Mapped d p n) {o m : Nat} (hom : o + m ≤ n) : Same d d' (off p o) (off q o) m := fun i hi => by
  have hl : (NativeRustcX64.bytesOf d p n).length = n := by simp [NativeRustcX64.bytesOf]
  have hget : ∀ j (hj : j < (NativeRustcX64.bytesOf d p n).length),
      (NativeRustcX64.bytesOf d p n)[j] = (d.get? (p + BitVec.ofNat 64 j)).getD 0 := by
    simp [NativeRustcX64.bytesOf]
  rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, h (o + i) (by rw [hl]; omega), hget]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap (o + i) (by omega))
  rw [hy]
  rfl

section
variable [Kraken.Labels] {rt : Runtime} {σ0 σ : RtState} {m0 d1 d2 : MachineData} {v : BitVec 64}
  {fs fs2 : List FormRs} {sh : FormsShape} {Sr : Nat}

/-- **A pass**: `spec_extend` from the `Vec` at `v` (RDI) appends `fs2`'s clones. The runtime at `σ` in `d1`
(`RtOk`), the entry's live blocks data memory and none of the runtime's, the `Vec` and `spec_extend`'s stack
data memory at the entry and none of the runtime's. -/
theorem built_step (hB : Built σ0 m0 σ d1 v fs sh) (hrt : RtOk rt σ0 m0 σ d1) (hk0 : Kept m0.dmem d1.dmem)
    (hL0 : ∀ x ∈ σ0.live, ∀ i < x.2, (m0.dmem.get? (x.1 + BitVec.ofNat 64 i)).isSome ∧
      ¬σ0.own (x.1 + BitVec.ofNat 64 i))
    (hfix : ∀ a, InRange v 24 a ∨ scratch d1 Sr a → (m0.dmem.get? a).isSome ∧ ¬σ0.own a)
    (hv : reg d1 .rdi = v)
    (hpost : SpecExtendPost rt Sr σ sh.buf fs.length fs2 d1 d2) :
    ∃ σ' sh', Built σ0 m0 σ' d2 v (fs ++ fs2) sh' ∧ RtOk rt σ0 m0 σ' d2 ∧
      RtPost rt Sr σ σ' (fun a => InRange v 24 a ∨ InRegions (sh.buf.block 24) a) d1 d2 ∧ d2.df = false := by
  obtain ⟨hF, hcap, hsw, hnb, hpw⟩ := hB
  obtain ⟨hvec, hlen, hfa⟩ := hF
  obtain ⟨σ', b', ts', hrp, hvec', hcap', hbytes, hsl, -, hsw', hb', hcl, hpw', hno, hdf⟩ := hpost
  rw [hv] at hrp hvec' hno
  have hla := hrp.2.2.1
  -- the bytes of a block handed out during the call are not the frame's or the stack's
  have hnew : ∀ {a : BitVec 64}, (σ0.own a ∨ Unm m0 a) → ¬(InRange v 24 a ∨ scratch d1 Sr a) := fun ho hf => by
    obtain ⟨hm, hn⟩ := hfix _ hf
    rcases ho with ho | ho
    · exact hn ho
    · unfold Unm at ho; rw [Option.isNone_iff_eq_none.mp ho] at hm; cases hm
  -- what the runtime owns after the pass was the entry's or unmapped then
  have hown : ∀ a, σ'.own a → σ0.own a ∨ Unm m0 a := fun a ho => by
    rcases hrp.2.2.2.2.1 a ho with h | h | h
    · exact hrt.2 a h
    · exact .inr (unm_of_kept hk0 h)
    · rcases h with h | h
      · exact absurd ho (hno a ⟨_, List.mem_singleton_self _, h⟩)
      · obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases h
        exact ((hnb x (List.mem_append_left _ hx)).2.2 i hi).1
  have hrt' : RtOk rt σ0 m0 σ' d2 := ⟨⟨hrp.2.1, hla, hrp.2.2.2.2.2⟩, hown⟩
  have hbpos : ∀ x ∈ sh.buf.block 24, 0 < x.2 := Buf.block_pos (by decide)
  -- the old trees are none of the old buffer's
  have htsb : ∀ x ∈ sh.forms.flatMap formBlocks, ∀ i < x.2,
      ¬InRegions (sh.buf.block 24) (x.1 + BitVec.ofNat 64 i) := fun x hx i hi =>
    not_inRegions_of_apart (hnb x (List.mem_append_right _ hx)).2.1
      (fun y hy => Or.symm ((List.pairwise_append.mp hpw).2.2 y hy x hx))
      (fun y hy => (hnb y (List.mem_append_left _ hy)).2.1) hi
  -- the old trees are as they were
  have hag : Agree d1.dmem d2.dmem (sh.forms.flatMap formBlocks) := fun a ha => by
    obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases ha
    have hn := hnb x (List.mem_append_right _ hx)
    refine hrp.2.2.2.1 _ fun h => ?_
    rcases h with h | h | h | h
    · exact (hn.2.2 i hi).2 h
    · exact hnew (hn.2.2 i hi).1 (.inr h)
    · rcases h with h | h
      · exact hnew (hn.2.2 i hi).1 (.inl h)
      · exact htsb x hx i hi h
    · have := hn.1 i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  -- the new shape
  -- the old forms, moved with their bytes
  have hmoved : FormSliceAt d2.dmem b'.ptr fs sh.forms := by
    refine ⟨hlen, fun i hi hi' => (hfa i hi hi').move ?_
      (hag.mono fun y hy => List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hy⟩)⟩
    have hm := hnb _ (List.mem_append_left _ (buf_mem (size := 24) hvec.2.2.2.1 (by omega : 0 < fs.length)))
    exact same_of_bytesOf hbytes (fun j hj => hm.1 j (show j < 24 * sh.buf.cap by
      have := hvec.2.2.2.1; omega)) (by omega)
  refine ⟨σ', ⟨b', sh.forms ++ ts'⟩, ⟨⟨by rw [List.length_append]; exact hvec',
      formSlice_append hmoved hsl⟩, hcap', fun x => ?_, fun x hx => ?_, ?_⟩, hrt', hrp, hdf⟩
  · -- the live blocks
    rw [hsw' x, hsw x]
    simp only [List.not_mem_nil, not_false_eq_true, and_true, FormsShape.blocks, List.mem_append,
      List.flatMap_append]
    constructor
    · rintro (⟨(h | h | h), hx⟩ | h | h)
      · exact .inl h
      · exact absurd h hx
      · exact .inr (.inr (.inl h))
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr h))
    · rintro (h | h | h | h)
      · refine .inl ⟨.inl h, fun hb => ?_⟩
        obtain ⟨-, -, hnbx⟩ := hnb x (List.mem_append_left _ hb)
        have hp := hbpos x hb
        rcases (hnbx 0 hp).1 with h' | h'
        · exact (hL0 x h 0 hp).2 h'
        · have := (hL0 x h 0 hp).1
          unfold Unm at h'
          rw [Option.isNone_iff_eq_none.mp h'] at this
          cases this
      · exact .inr (.inl h)
      · exact .inl ⟨.inr (.inr h), fun hb => not_mem_both hpw hb h (hbpos x hb)⟩
      · exact .inr (.inr h)
  · -- each block handed out during the call
    have hlive : x ∈ σ'.live := by
      rw [hsw' x]
      simp only [FormsShape.blocks, List.flatMap_append, List.mem_append] at hx
      rcases hx with h | h | h
      · exact .inr (List.mem_append_left _ h)
      · refine .inl ⟨(hsw x).mpr (.inr (List.mem_append_right _ h)), fun hb => ?_⟩
        exact not_mem_both hpw hb h (hbpos x hb)
      · exact .inr (List.mem_append_right _ h)
    obtain ⟨hmap, hnw, -⟩ := hla.2.2 x hlive
    refine ⟨hmap, hnw, fun i hi => ⟨?_, hla.1 x hlive i hi⟩⟩
    simp only [FormsShape.blocks, List.flatMap_append, List.mem_append] at hx
    rcases hx with h | h | h
    · rcases hb' with rfl | hH
      · exact ((hnb x (List.mem_append_left _ h)).2.2 i hi).1
      · rcases ((hH x h).2.2 i hi).1 with h' | h' | h'
        · exact hrt.2 _ h'
        · exact .inr (unm_of_kept hk0 h')
        · obtain ⟨y, hy, j, hj, he⟩ := InRegions.cases h'
          rw [he]
          exact ((hnb y (List.mem_append_left _ hy)).2.2 j hj).1
    · exact ((hnb x (List.mem_append_right _ h)).2.2 i hi).1
    · rcases ((hcl x h).2.2 i hi).1 with h' | h' | h'
      · exact hrt.2 _ h'
      · exact .inr (unm_of_kept hk0 h')
      · obtain ⟨y, hy, j, hj, he⟩ := InRegions.cases h'
        rw [he]
        exact ((hnb y (List.mem_append_left _ hy)).2.2 j hj).1
  · -- pairwise apart
    simp only [FormsShape.blocks, List.flatMap_append]
    have hpos : ∀ {ts : List (Option Node)}, ∀ x ∈ ts.flatMap formBlocks, 0 < x.2 := fun x hx => by
      obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hx
      exact formBlocks_pos x ht
    -- a byte of an old tree: mapped, none of the runtime's, none of the old buffer's before the pass
    have hold : ∀ x ∈ sh.forms.flatMap formBlocks, ∀ i < x.2,
        (d1.dmem.get? (x.1 + BitVec.ofNat 64 i)).isSome ∧ ¬σ.own (x.1 + BitVec.ofNat 64 i) ∧
          ¬InRegions (sh.buf.block 24) (x.1 + BitVec.ofNat 64 i) :=
      fun x hx i hi => ⟨(hnb x (List.mem_append_right _ hx)).1 i hi,
        ((hnb x (List.mem_append_right _ hx)).2.2 i hi).2, htsb x hx i hi⟩
    -- a byte of a block `spec_extend` handed out was the runtime's, unmapped or the old buffer's
    have hsep : ∀ {y : BitVec 64 × Nat} {x : BitVec 64 × Nat}, 0 < y.2 → x ∈ sh.forms.flatMap formBlocks →
        (∀ i < y.2, σ.own (y.1 + BitVec.ofNat 64 i) ∨ (d1.dmem.get? (y.1 + BitVec.ofNat 64 i)).isNone ∨
          InRegions (sh.buf.block 24) (y.1 + BitVec.ofNat 64 i)) → Apart y.1 y.2 x.1 x.2 :=
      fun {y x} hy hx hb => Or.symm (apart_of_sep (Q := fun a => (d1.dmem.get? a).isSome ∧ ¬σ.own a ∧
        ¬InRegions (sh.buf.block 24) a) (hpos x hx) hy (hold x hx) fun i hi hq => by
          rcases hb i hi with h | h | h
          · exact hq.2.1 h
          · rw [Option.isNone_iff_eq_none.mp h] at hq; exact absurd hq.1 (by simp)
          · exact hq.2.2 h)
    have hcl' : ∀ y ∈ ts'.flatMap formBlocks, ∀ x ∈ sh.forms.flatMap formBlocks, Apart y.1 y.2 x.1 x.2 :=
      fun y hy x hx => hsep (hpos y hy) hx fun i hi => ((hcl y hy).2.2 i hi).1
    have hbts : ∀ y ∈ b'.block 24, ∀ x ∈ sh.forms.flatMap formBlocks, Apart y.1 y.2 x.1 x.2 := by
      intro y hy x hx
      rcases hb' with rfl | hH
      · exact (List.pairwise_append.mp hpw).2.2 y hy x hx
      · exact hsep (Buf.block_pos (by decide) y hy) hx fun i hi => ((hH y hy).2.2 i hi).1
    obtain ⟨hp1, hp2, hp3⟩ := List.pairwise_append.mp hpw'
    refine List.pairwise_append.mpr ⟨hp1, List.pairwise_append.mpr ⟨(List.pairwise_append.mp hpw).2.1, hp2,
      fun x hx y hy => Or.symm (hcl' y hy x hx)⟩, fun y hy x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact hbts y hy x hx
    · exact hp3 y hy x hx
end

end

end ProverAsm.Bus.X64.LayoutTables.Counted
