module

public import X86.Spec.Alloc

/-!
# Drop glue: what freeing a list of owned blocks does

`Eff m m' bs WB WN`: the blocks `bs` (address, size) freed (their bytes no longer data memory, their registry entries
gone), every other registry entry kept, every byte outside the blocks, the registry and the stack range `WB`, `WN` as
it was, every other data byte still data memory, DF kept. The registers are a contract's own conjunct, entry to exit
(a function's intermediate machines hold its own values in the callee-saved registers). Effects compose (`Eff.trans`)
when the blocks are distinct and apart from each other, the registry and the stack range, so a drop glue's contract
is one `Eff` over the blocks its fields own.
-/

namespace X86.Pilot.DropKit

open X86 X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel]

/-- The blocks `bs` freed; the rest kept. -/
def Eff (m m' : MachineData) (bs : List (BitVec 64 × Nat)) (WB : BitVec 64) (WN : Nat) : Prop :=
  (∀ b ∈ bs, (∀ i < b.2, m'.dmem.get? (b.1 + BitVec.ofNat 64 i) = none) ∧ live m'.dmem b.1 = none) ∧
  (∀ q, (∀ b ∈ bs, q ≠ b.1) → live m'.dmem q = live m.dmem q) ∧
  SameOutside m.dmem m'.dmem (fun q => (∃ b ∈ bs, InRange b.1 b.2 q) ∨ InRange base size q ∨ InRange WB WN q) ∧
  (∀ q, ¬(∃ b ∈ bs, InRange b.1 b.2 q) → (m.dmem.get? q).isSome → (m'.dmem.get? q).isSome) ∧ m'.df = m.df

/-- A block apart from the registry and the stack range, not wrapping. -/
def Clear (b : BitVec 64 × Nat) (WB : BitVec 64) (WN : Nat) : Prop :=
  NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size ∧ Apart b.1 b.2 WB WN

omit [AllocModel] in
theorem notIn_of_apart {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') (ha : NoWrap a n) (hb : NoWrap b n')
    {i : Nat} (hi : i < n) : ¬InRange b n' (a + BitVec.ofNat 64 i) := by
  have h' := h.symm.notIn hb ha (n := n') (o := i) (w := 1) (j := 0) (Nat.le_refl _) (by omega) (by decide)
  rwa [BitVec.add_zero] at h'

/-- Nothing freed: a change within the stack range only, the registry untouched. -/
theorem Eff.none {m m' : MachineData} {WB : BitVec 64} {WN : Nat} (hw : NoWrap WB WN) (hg : Apart WB WN base size)
    (hs : SameOutside m.dmem m'.dmem (InRange WB WN)) (hk : Kept m.dmem m'.dmem) (hdf : m'.df = m.df) :
    Eff m m' [] WB WN := by
  have hl : live m'.dmem = live m.dmem := live_congr fun i hi => hs _ fun h => by
    have := notIn_of_apart hg.symm base_nw hw hi
    exact this h
  exact ⟨fun b hb => absurd hb (List.not_mem_nil), fun q _ => by rw [hl], hs.mono fun q h => .inr (.inr h),
    fun q _ hq => hk q hq, hdf⟩

/-- A wider stack range. -/
theorem Eff.widen {m m' : MachineData} {bs : List (BitVec 64 × Nat)} {WB WB' : BitVec 64} {WN WN' : Nat}
    (h : Eff m m' bs WB WN) (hw : ∀ q, InRange WB WN q → InRange WB' WN' q) : Eff m m' bs WB' WN' :=
  ⟨h.1, h.2.1, h.2.2.1.mono fun q hq => hq.elim .inl fun hq => hq.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ hw q), h.2.2.2⟩

/-- **Effects compose**, the blocks distinct, apart from each other, the registry and the stack range. -/
theorem Eff.trans {m m1 m2 : MachineData} {bs1 bs2 : List (BitVec 64 × Nat)} {WB : BitVec 64} {WN : Nat}
    (h1 : Eff m m1 bs1 WB WN) (h2 : Eff m1 m2 bs2 WB WN) (hwn : NoWrap WB WN) (hc : ∀ b ∈ bs1, Clear b WB WN)
    (hd : ∀ b1 ∈ bs1, ∀ b2 ∈ bs2, b1.1 ≠ b2.1 ∧ NoWrap b2.1 b2.2 ∧ Apart b1.1 b1.2 b2.1 b2.2) :
    Eff m m2 (bs1 ++ bs2) WB WN := by
  obtain ⟨f1, l1, s1, k1, d1⟩ := h1
  obtain ⟨f2, l2, s2, k2, d2⟩ := h2
  refine ⟨fun b hb => ?_, fun q hq => ?_, (s1.trans s2).mono fun q h => ?_, fun q hq hm => ?_, d2.trans d1⟩
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨hn, hg, hw⟩ := hc b hb
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [s2 _ fun h => ?_]
        · exact (f1 b hb).1 i hi
        · rcases h with ⟨b2, hb2, h⟩ | h | h
          · obtain ⟨_, hn2, hap⟩ := hd b hb b2 hb2
            exact notIn_of_apart hap hn hn2 hi h
          · exact notIn_of_apart hg hn base_nw hi h
          · exact notIn_of_apart hw hn hwn hi h
      · rw [l2 _ fun b2 hb2 => (hd b hb b2 hb2).1]
        exact (f1 b hb).2
    · exact f2 b hb
  · rw [l2 _ fun b hb => hq b (List.mem_append_right _ hb), l1 _ fun b hb => hq b (List.mem_append_left _ hb)]
  · rcases h with (⟨b, hb, h⟩ | h | h) | (⟨b, hb, h⟩ | h | h)
    · exact .inl ⟨b, List.mem_append_left _ hb, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl ⟨b, List.mem_append_right _ hb, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · exact k2 q (fun ⟨b, hb, h⟩ => hq ⟨b, List.mem_append_right _ hb, h⟩)
      (k1 q (fun ⟨b, hb, h⟩ => hq ⟨b, List.mem_append_left _ hb, h⟩) hm)

omit [AllocModel] in
theorem notIn_any {a : BitVec 64} {n : Nat} {bs : List (BitVec 64 × Nat)} (hn : NoWrap a n)
    (hd : ∀ b ∈ bs, NoWrap b.1 b.2 ∧ Apart a n b.1 b.2) {i : Nat} (hi : i < n) :
    ¬∃ b ∈ bs, InRange b.1 b.2 (a + BitVec.ofNat 64 i) := fun ⟨b, hb, h⟩ =>
  notIn_of_apart (hd b hb).2 hn (hd b hb).1 hi h

/-- Data memory apart from the freed blocks stays data memory. -/
theorem Eff.mapped {m m' : MachineData} {bs : List (BitVec 64 × Nat)} {WB : BitVec 64} {WN : Nat}
    (h : Eff m m' bs WB WN) {a : BitVec 64} {n : Nat} (hm : Mapped m.dmem a n) (hn : NoWrap a n)
    (hd : ∀ b ∈ bs, NoWrap b.1 b.2 ∧ Apart a n b.1 b.2) : Mapped m'.dmem a n := fun i hi =>
  h.2.2.2.1 _ (notIn_any hn hd hi) (hm i hi)

/-- **`free`'s contract as an effect**: a live nonnull block freed. -/
theorem Eff.ofFree {d d' : MachineData} {n : Nat} (hq : FreePost d d') (hl : live d.dmem (reg d .rdi) = some n)
    (h0 : reg d .rdi ≠ 0) : Eff d d' [(reg d .rdi, n)] (win d) stack := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := (hq.2 n hl h0)
  refine ⟨fun b hb => ?_, fun q hq' => f3 q (hq' _ (List.mem_singleton_self _)), f4.mono fun q h => ?_, ?_, ?_⟩
  · rw [List.mem_singleton] at hb
    subst hb
    exact ⟨f1, f2⟩
  · rcases h with h | h | h
    · exact .inl ⟨_, List.mem_singleton_self _, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · obtain ⟨_, r2, _⟩ := f5
    exact fun q hq' hm => r2 q (fun h => hq' ⟨_, List.mem_singleton_self _, h⟩) hm
  · exact f5.2.2

end

end X86.Pilot.DropKit
