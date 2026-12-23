module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Rt
public import NativeRustcX64.Hasher.Bytes
public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Runtime.LibcWitness.Common
public import ProverAsm.Runtime.X64.GotSlots
public import ProverAsm.Commit.X64.Mem

/-!
# Lemmas a cut proof of a prover function shares

Words and `usize`s from bytes, a leaf's written word, regions' well-formedness from a list, and the
runtime's state along a function that allocates (`RtAt`, `NewBlk`) or dispatches (`RtAtM`), shared by the cut proofs of
`gkr::coarsen` (`Coarsen/`) and `layout_of`'s `bytecode_block` closure (`LayoutOf/Bytecode`).
-/

namespace ProverAsm.Bus.X64

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

theorem add_ofNat_sub (b : BitVec 64) (i : Nat) :
    (b + BitVec.ofNat 64 i - b).toNat = i % 2 ^ 64 := by
  rw [show b + BitVec.ofNat 64 i - b = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]

/-- Regions that do not wrap, are data memory and are pairwise apart are well formed. -/
theorem wfro_of {env : Env} (hn : ∀ x ∈ env.regions, NoWrap x.1 x.2)
    (hm : ∀ x ∈ env.regions, Mapped env.mem0 x.1 x.2)
    (hp : env.regions.Pairwise fun x y => Apart x.1 x.2 y.1 y.2) : env.WFRo where
  noWrap r b n h := hn _ (List.mem_of_getElem? h)
  mapped r b n h := hm _ (List.mem_of_getElem? h)
  disjointOf r r' b b' n n' _ hne h h' := by
    obtain ⟨hr, hx⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨hr', hx'⟩ := List.getElem?_eq_some_iff.mp h'
    rw [List.pairwise_iff_getElem] at hp
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hp r r' hr hr' hlt
      rw [hx, hx'] at this
      exact this
    · have := hp r' r hr' hr hlt
      rw [hx, hx'] at this
      unfold Apart at this
      simp only at this
      omega

/-- What is not data memory after the entry was not then. -/
theorem unm_of_kept {m0 : MachineData} {d : DataMem} (hk : Kept m0.dmem d) {a : BitVec 64}
    (h : (d.get? a).isNone) : Unm m0 a := by
  unfold Unm
  cases h0 : m0.dmem.get? a with
  | none => rfl
  | some _ =>
    have := hk a (by rw [h0]; rfl)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- The word whose bytes are `x`'s is `x`. -/
theorem word_of_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : word d a = x := by
  unfold word
  rw [loadInt_of_get? d a 8 (byteOf x) h]
  have := ofBytes_byteOf x 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  simp only [Option.getD_some, this]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt x.isLt]

theorem toUInt64_eq (n : Nat) : n.toUInt64 = UInt64.ofBitVec (BitVec.ofNat 64 n) := rfl

/-- A `usize` from its bytes. -/
theorem usizeAt_of_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : UsizeAt d a x.toNat := by
  refine ⟨x.isLt, fun i hi => ?_⟩
  simp only [toUInt64_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map, List.length_range] at hi ⊢
  rw [List.getElem_map, List.getElem_range]
  exact h i hi

/-- A `usize`'s bytes. -/
theorem bytes_of_usizeAt {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 n) i) := by
  intro i hi
  have h2 := h.2
  simp only [toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, BytesAt, List.length_map,
    List.length_range, List.getElem_map, List.getElem_range] at h2
  exact h2 i hi

/-- A `usize` is its word. -/
theorem word_of_usizeAt {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) :
    word d a = BitVec.ofNat 64 n :=
  word_of_bytes (bytes_of_usizeAt h)

/-- A `usize` in memory that agrees on its bytes. -/
theorem UsizeAt.of_eq {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n)
    (he : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    UsizeAt d' a n :=
  ⟨h.1, fun i hi => by
    have hl : i < 8 := by
      simp only [toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map,
        List.length_range] at hi
      exact hi
    rw [he i hl]
    exact h.2 i hi⟩

/-- A byte of a word, as a digit in base `256`. -/
theorem byteOf_ofNat {v : Nat} (hv : v < 2 ^ 64) (i : Nat) :
    byteOf (BitVec.ofNat 64 v) i = UInt8.ofNat (v / 256 ^ i) := by
  unfold byteOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.pow_mul]

/-- A `usize` is the 8-byte word of its value. -/
theorem wordAt_of_usizeAt {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) :
    WordAt d a 8 n :=
  wordAt_of_digits h.1 fun i hi => by rw [bytes_of_usizeAt h i hi, byteOf_ofNat h.1]

/-- An 8-byte word below `2^64` is a `usize`. -/
theorem usizeAt_of_wordAt {d : DataMem} {a : BitVec 64} {n : Nat} (h : WordAt d a 8 n)
    (hn : n < 2 ^ 64) : UsizeAt d a n := by
  have := usizeAt_of_bytes (d := d) (a := a) (x := BitVec.ofNat 64 n) fun i hi => by
    rw [WordAt.get? h hi, byteOf_ofNat hn]
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this

/-- A word of a region the leaf's writes give. -/
theorem word_at [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r : Nat} {b : BitVec 64} {n off : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n))
    (hoff : off + 8 ≤ n) (hw : ∀ t < 8, findWrite r (off + t) S.mem = some (v, t)) :
    ∀ t < 8, m.dmem.get? (b + BitVec.ofNat 64 off + BitVec.ofNat 64 t) =
      some (byteOf (v.eval env) t) := by
  intro t ht
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (off + t) (by omega)]
  unfold memByte
  rw [hw t ht]

/-! ## The runtime along a function -/

/-- The runtime at `σ` in `d`: its invariant; its live blocks apart from its memory and from each
other, and mapped, and its GOT slots in place; its memory what it owned at the entry or was not data
memory then. -/
def RtAt [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (σ : RtState)
    (d : MachineData) : Prop :=
  rt.Inv σ d.dmem ∧ (LiveApart σ d.dmem ∧ GotSlots σ d.dmem) ∧ ∀ a, σ.own a → σ0.own a ∨ Unm m0 a

/-- `RtAt` along a function that dispatches on the pool, the workers' scratches holding `lines` at
the entry, and that may free the blocks `taken`: the runtime's memory also may be an entry line,
which a dispatch hands back to it (`RtStep`), or a byte of `taken`, which a `free` hands back. Its
memory is what a call may change at the entry (`RtMem`) or `taken`'s. -/
def RtAtM [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (lines : Nat → BitVec 64 × Nat) (taken : List (BitVec 64 × Nat)) (σ : RtState) (d : MachineData) : Prop :=
  rt.Inv σ d.dmem ∧ (LiveApart σ d.dmem ∧ GotSlots σ d.dmem) ∧
    ∀ a, σ.own a → RtMem σ0 T lines m0.dmem a ∨ InRegions taken a

/-- A block the runtime handed out during the call: data memory, not wrapping, each byte the
runtime's at the entry or not data memory then, and not the runtime's now. -/
def NewBlk (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : MachineData) (b : BitVec 64)
    (n : Nat) : Prop :=
  Mapped d.dmem b n ∧ NoWrap b n ∧
    ∀ i < n, (σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i)) ∧
      ¬σ.own (b + BitVec.ofNat 64 i)

/-- `NewBlk` along a function that dispatches and may free the blocks `taken` (`RtAtM`): each byte
memory a call may change at the entry (`RtMem`), an entry scratch line a dispatch hands back included,
or a byte of `taken`, which a `free` hands back; and not the runtime's now. -/
def NewBlkM (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (taken : List (BitVec 64 × Nat)) (σ : RtState) (d : MachineData) (b : BitVec 64) (n : Nat) : Prop :=
  Mapped d.dmem b n ∧ NoWrap b n ∧
    ∀ i < n, (RtMem σ0 T lines m0.dmem (b + BitVec.ofNat 64 i) ∨ InRegions taken (b + BitVec.ofNat 64 i)) ∧
      ¬σ.own (b + BitVec.ofNat 64 i)

/-- An 8-byte slot none of whose bytes is in a nonempty range is apart from it. -/
theorem slot_apart {g b : BitVec 64} {n : Nat} (hb : NoWrap b n) (hn : 0 < n)
    (h : ∀ i < 8, ¬InRange b n (g + BitVec.ofNat 64 i)) : Apart g 8 b n := by
  unfold Apart
  unfold NoWrap at hb
  have key : ∀ i < 8, ¬(b.toNat ≤ g.toNat + i ∧ g.toNat + i < b.toNat + n) := fun i hi hc =>
    h i hi (by rw [inRange_iff hb, toNat_add_ofNat g i (by omega)]; omega)
  rcases Nat.lt_or_ge g.toNat b.toNat with hlt | hge
  · have := key (b.toNat - g.toNat); omega
  · have := key 0; omega

/-- **The GOT slots of runtime functions, as the loader's** (`GotAt`): under `RtPre`, the slots of `syms`,
in `runtimeSyms`' order, hold their functions (`GotSlots`), off the stack (`GotOffStack`), apart from the
nonempty regions of `rs` that `Regions` places (`GotApart`), and none of the runtime's. -/
theorem gotAt_of_regions [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}
    {syms : List Label} {rs : List (BitVec 64 × Nat)} (hrt : RtPre rt S σ0 m0)
    (hr : Regions σ0 m0 S rs) (hs : syms.Sublist runtimeSyms) :
    GotAt m0 S (rs.filter fun r => 0 < r.2) syms ∧ ∀ l ∈ syms, ∀ i < 8, ¬σ0.own (off (gotAddr l) i) := by
  have hS0 : S ≤ (rspOf m0).toNat := hrt.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hrt.1.2.1
  obtain ⟨-, -, -, -, hgs, hgo⟩ := hrt
  refine ⟨⟨fun l hl => ?_, hgs.2.2.sublist hs⟩, fun l hl i hi => (hgs.1 l (hs.subset hl)).2.2 i hi⟩
  have hl' := hs.subset hl
  obtain ⟨hw, hnw, -⟩ := hgs.1 l hl'
  refine ⟨bytesAt_of_word hw, hnw, slot_apart ?_ (by omega) (hgo l hl'), fun a ha => ?_⟩
  · unfold NoWrap; rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega
  obtain ⟨ha, hpos⟩ := List.mem_filter.mp ha
  obtain ⟨⟨hnwa, -⟩, -, hga⟩ := hr.1 a ha
  exact slot_apart hnwa (of_decide_eq_true hpos) fun i hi => hga l hl' i hi

variable {rt : Runtime} {σ0 σ : RtState} {m0 d d' : MachineData}

/-- `RtAt` across writes that keep data memory, to bytes neither the runtime's nor its GOT slots'. -/
theorem RtAt.frame [Kraken.Labels] (h : RtAt rt σ0 m0 σ d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hR : ∀ a, R a → ¬σ.own a)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬R (gotAddr l + BitVec.ofNat 64 i)) : RtAt rt σ0 m0 σ d' :=
  ⟨rt.inv_frame σ _ _ h.1 fun a ha => hs a fun hr => hR a hr ha,
    ⟨LibcWitness.LiveApart.kept h.2.1.1 hk,
      LibcWitness.GotSlots.frame h.2.1.2 fun l hl i hi => hs _ (hg l hl i hi)⟩, h.2.2⟩

/-- `NewBlk` across writes that keep data memory. -/
theorem NewBlk.kept {b : BitVec 64} {n : Nat} (h : NewBlk σ0 m0 σ d b n)
    (hk : Kept d.dmem d'.dmem) : NewBlk σ0 m0 σ d' b n :=
  ⟨fun i hi => hk _ (h.1 i hi), h.2.1, h.2.2⟩

/-- A part of a block the runtime handed out. -/
theorem NewBlk.sub {b : BitVec 64} {n o n' : Nat} (h : NewBlk σ0 m0 σ d b n) (hle : o + n' ≤ n)
    (hn : 0 < n') : NewBlk σ0 m0 σ d (b + BitVec.ofNat 64 o) n' :=
  ⟨h.1.shift hle, h.2.1.shift hle hn, fun i hi => by rw [addr_add]; exact h.2.2 _ (by omega)⟩

/-- `NewBlk` in a state with the same memory. -/
theorem NewBlk.of_eq {b : BitVec 64} {n : Nat} (h : NewBlk σ0 m0 σ d b n)
    (he : ∀ a, d'.dmem.get? a = d.dmem.get? a) : NewBlk σ0 m0 σ d' b n :=
  ⟨fun i hi => by rw [he]; exact h.1 i hi, h.2.1, h.2.2⟩

/-- `RtAt` in a state with the same memory. -/
theorem RtAt.of_eq [Kraken.Labels] (h : RtAt rt σ0 m0 σ d) (he : ∀ a, d'.dmem.get? a = d.dmem.get? a) :
    RtAt rt σ0 m0 σ d' :=
  h.frame (R := fun _ => False) (fun a _ => he a) (fun a ha => by rw [he]; exact ha)
    (fun _ h => h.elim) fun _ _ _ _ h => h

/-- `RtAt` gives `RtAtM` for any lines and blocks taken. -/
theorem RtAt.toM [Kraken.Labels] (h : RtAt rt σ0 m0 σ d) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (taken : List (BitVec 64 × Nat)) : RtAtM rt σ0 m0 T lines taken σ d :=
  ⟨h.1, h.2.1, fun a ha => .inl ((h.2.2 a ha).imp_right .inl)⟩

/-- `NewBlk` gives `NewBlkM` for any lines and blocks taken. -/
theorem NewBlk.toM {b : BitVec 64} {n : Nat} (h : NewBlk σ0 m0 σ d b n) (T : Nat)
    (lines : Nat → BitVec 64 × Nat) (taken : List (BitVec 64 × Nat)) : NewBlkM σ0 m0 T lines taken σ d b n :=
  ⟨h.1, h.2.1, fun i hi => ⟨.inl ((h.2.2 i hi).1.imp_right .inl), (h.2.2 i hi).2⟩⟩

/-- `NewBlkM` across writes that keep data memory. -/
theorem NewBlkM.kept {T : Nat} {lines : Nat → BitVec 64 × Nat} {taken : List (BitVec 64 × Nat)} {b : BitVec 64}
    {n : Nat} (h : NewBlkM σ0 m0 T lines taken σ d b n) (hk : Kept d.dmem d'.dmem) :
    NewBlkM σ0 m0 T lines taken σ d' b n :=
  ⟨fun i hi => hk _ (h.1 i hi), h.2.1, h.2.2⟩

/-- `NewBlkM` of a sub-block. -/
theorem NewBlkM.sub {T : Nat} {lines : Nat → BitVec 64 × Nat} {taken : List (BitVec 64 × Nat)} {b : BitVec 64}
    {n o n' : Nat} (h : NewBlkM σ0 m0 T lines taken σ d b n) (hle : o + n' ≤ n) (hn : 0 < n') :
    NewBlkM σ0 m0 T lines taken σ d (b + BitVec.ofNat 64 o) n' :=
  ⟨h.1.shift hle, h.2.1.shift hle hn, fun i hi => by rw [addr_add]; exact h.2.2 _ (by omega)⟩

/-- `RtAtM` across writes that keep data memory, to bytes neither the runtime's nor its GOT slots'. -/
theorem RtAtM.frame [Kraken.Labels] {T : Nat} {lines : Nat → BitVec 64 × Nat} {taken : List (BitVec 64 × Nat)}
    (h : RtAtM rt σ0 m0 T lines taken σ d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hR : ∀ a, R a → ¬σ.own a)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬R (gotAddr l + BitVec.ofNat 64 i)) :
    RtAtM rt σ0 m0 T lines taken σ d' :=
  ⟨rt.inv_frame σ _ _ h.1 fun a ha => hs a fun hr => hR a hr ha,
    ⟨LibcWitness.LiveApart.kept h.2.1.1 hk,
      LibcWitness.GotSlots.frame h.2.1.2 fun l hl i hi => hs _ (hg l hl i hi)⟩, h.2.2⟩

end

end ProverAsm.Bus.X64
