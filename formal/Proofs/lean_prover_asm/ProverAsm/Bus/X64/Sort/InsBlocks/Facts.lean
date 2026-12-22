module

public import ProverAsm.Bus.X64.Sort.InsBlocks.Cuts
public import ProverAsm.Bus.X64.Sort.Kit
public import ProverAsm.Model.Sort.Insert

/-!
# `insertion_sort_shift_left<&LeafBlock>`: the facts its cuts carry

Over the slice `v` (RDI at the entry) of the `n` pointers `ps`, increasing, each block's `offset` `key p` at `p + 32`
(`OffsetsAt`). At step `i` (`Outer`) the slice holds `L`: its first `i` a permutation of `ps`' first `i`, sorted by
`KeyTie key (· < ·)`, the rest `ps`'; R8 (ghost 19) is `v + 8 i`, RDX (20) `v + 8 (i - 1)`, RCX (21) `8 i`, RAX (18)
the slice's end. The step takes `tmp = L[i]` (RSI, ghost 22) out; the inner loop (`Inner`) moves the hole left
(`holeAt`), every element it passed of a key above `tmp`'s.
-/

namespace ProverAsm.Bus.X64.Sort.InsBlocks

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort

set_option Elab.async false

@[expose] public section

/-- `insertion_sort_shift_left<&LeafBlock>`'s precondition (`InsertionBlocksSpec`'s). -/
abbrev Pre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (ps : List Nat) (key : Nat → Nat)
    (m : MachineData) : Prop :=
  SortPre rt S σ UsizeAt 8 2 ps m ∧ OffsetsAt σ S m (reg m .rdi) ps key

/-- The order the sort leaves. -/
abbrev R (key : Nat → Nat) : Nat → Nat → Prop := KeyTie key (· < ·)

/-- The outer memory and the heap part. -/
abbrev Out (S : Nat) (m0 : MachineData) := Sort.Out S 0 m0
abbrev Hs (m0 : MachineData) (n : Nat) := Sort.Hs m0 8 n

/-- The areas whose words are regions: the slice and the blocks' `offset`s. -/
def areas (ps : List Nat) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  (reg m0 .rdi, 8 * ps.length) :: ps.map fun p ↦ (off (BitVec.ofNat 64 p) 32, 8)

section
variable (rt : Runtime) (σ : RtState) (ps : List Nat) (key : Nat → Nat) (m0 : MachineData)

/-- What every cut keeps: the direction flag, the runtime's invariant, the slice's end. -/
def Base (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ rt.Inv σ d.dmem ∧ g 18 = reg m0 .rdi + BitVec.ofNat 64 (8 * ps.length)

/-- Step `i` of the outer loop over `L`. -/
def Outer (i : Nat) (L : List Nat) (g : Nat → BitVec 64) : Prop :=
  1 ≤ i ∧ i < ps.length ∧ g 19 = reg m0 .rdi + BitVec.ofNat 64 (8 * i) ∧
    g 20 = reg m0 .rdi + BitVec.ofNat 64 (8 * (i - 1)) ∧ g 21 = BitVec.ofNat 64 (8 * i) ∧
    L.length = ps.length ∧ L.drop i = ps.drop i ∧ (L.take i).Perm (ps.take i) ∧ (L.take i).Pairwise (R key)

/-- The inner loop down to `p`: `tmp`, every element from `p - 1` to `i` of a key above its. -/
def Inner (i : Nat) (L : List Nat) (p : Nat) (g : Nat → BitVec 64) : Prop :=
  Outer ps key m0 i L g ∧ 1 ≤ p ∧ p ≤ i ∧ (g 22).toNat = L.getD i 0 ∧
    ∀ r, p - 1 ≤ r → r < i → key (L.getD i 0) < key (L.getD r 0)

/-- The outer loop's head. -/
def PH (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ ps m0 g d ∧ ∃ i L, Outer ps key m0 i L g ∧ ElemsAt UsizeAt 8 d.dmem (reg m0 .rdi) L

/-- After the reads: `tmp` (ghost 22), `L[i - 1]` (23), their `offset`s' addresses (24, 25). -/
def PC (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ ps m0 g d ∧ ∃ i L, Outer ps key m0 i L g ∧ ElemsAt UsizeAt 8 d.dmem (reg m0 .rdi) L ∧
    (g 22).toNat = L.getD i 0 ∧ (g 23).toNat = L.getD (i - 1) 0 ∧ g 24 = off (g 22) 32 ∧ g 25 = off (g 23) 32

/-- The inner store: `L[p - 1]` (ghost 27) to store at `p` (ghost 26 `8 p`, 28 the address). -/
def PI (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ ps m0 g d ∧ ∃ i L p y, Inner ps key m0 i L p g ∧ g 26 = BitVec.ofNat 64 (8 * p) ∧
    ElemsAt UsizeAt 8 d.dmem (reg m0 .rdi) (holeAt L p i y) ∧ (g 27).toNat = L.getD (p - 1) 0 ∧
    g 28 = reg m0 .rdi + BitVec.ofNat 64 (8 * p)

/-- The inner read: the hole at `h ≥ 1`, `L[h - 1]` at ghost 30, `tmp`'s `offset` at 24. -/
def PK (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ ps m0 g d ∧ ∃ i L h, Inner ps key m0 i L (h + 1) g ∧ 1 ≤ h ∧ g 26 = BitVec.ofNat 64 (8 * (h + 1)) ∧
    ElemsAt UsizeAt 8 d.dmem (reg m0 .rdi) (holeAt L h i (L.getD h 0)) ∧
    g 30 = reg m0 .rdi + BitVec.ofNat 64 (8 * (h - 1)) ∧ g 24 = off (g 22) 32

/-- The inner compare: `L[h - 1]` (ghost 27), its `offset`'s address (25), `tmp`'s key (31). -/
def PJ (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ ps m0 g d ∧ ∃ i L h, Inner ps key m0 i L (h + 1) g ∧ 1 ≤ h ∧ g 26 = BitVec.ofNat 64 (8 * h) ∧
    ElemsAt UsizeAt 8 d.dmem (reg m0 .rdi) (holeAt L h i (L.getD h 0)) ∧
    (g 27).toNat = L.getD (h - 1) 0 ∧ g 25 = off (g 27) 32 ∧ (g 31).toNat = key (L.getD i 0)

/-- The insert: the hole at `h` (ghost 29), `L[h - 1]`'s key not above `tmp`'s, `L[h..i)`'s above. -/
def PT (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ ps m0 g d ∧ ∃ i L h y, Outer ps key m0 i L g ∧ h ≤ i ∧
    ElemsAt UsizeAt 8 d.dmem (reg m0 .rdi) (holeAt L h i y) ∧ (g 22).toNat = L.getD i 0 ∧
    g 29 = reg m0 .rdi + BitVec.ofNat 64 (8 * h) ∧ (0 < h → key (L.getD (h - 1) 0) ≤ key (L.getD i 0)) ∧
    ∀ r, h ≤ r → r < i → key (L.getD i 0) < key (L.getD r 0)

end

/-! ## Arithmetic -/

theorem mul8 (x : BitVec 64) : BinOp.apply .mul .W64 x (BitVec.ofNat 64 8) = x * BitVec.ofNat 64 8 := by
  simp [BinOp.apply, low, ext]

/-- A `usize`'s value as a word. -/
theorem ofNat_toNat_of {x : BitVec 64} {v : Nat} (h : v < 2 ^ 64) (hx : x = BitVec.ofNat 64 v) :
    x.toNat = v := by
  rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem eq_ofNat_of {x : BitVec 64} {v : Nat} (h : v < 2 ^ 64) (hx : x.toNat = v) : x = BitVec.ofNat 64 v :=
  BitVec.eq_of_toNat_eq (by rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h])

/-- `8` further. -/
theorem bump8 (b : BitVec 64) (x : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 8 = b + BitVec.ofNat 64 (x + 8) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A block's address, `32` below its `offset`'s. -/
theorem off32_back (x : BitVec 64) : x = off x 32 + BitVec.ofInt 64 (-32) := by
  rw [off, BitVec.add_assoc, show BitVec.ofNat 64 32 + BitVec.ofInt 64 (-32) = 0#64 by decide, BitVec.add_zero]

theorem getD0 {L : List Nat} {r : Nat} (h : r < L.length) : L.getD r 0 = L[r] := getD_eq (α := Nat) h

theorem holeAt_self0 {L : List Nat} {i : Nat} (hi : i < L.length) : holeAt L i i (L.getD i 0) = L :=
  holeAt_self (α := Nat) hi

theorem holeAt_shift0 {L : List Nat} {h i : Nat} (hh0 : 0 < h) (hh : h ≤ i) (hi : i < L.length) :
    holeAt L h i (L.getD (h - 1) 0) = holeAt L (h - 1) i (L.getD (h - 1) 0) :=
  holeAt_shift (α := Nat) hh0 hh hi

theorem holeAt_get_lt0 {L : List Nat} {h i r : Nat} {y : Nat} (hr : r < h) (hh : h ≤ i) (hi : i < L.length) :
    (holeAt L h i y).getD r 0 = L.getD r 0 :=
  holeAt_get_lt (α := Nat) hr hh hi

/-- **A word stored** among `usize`s, the others kept. -/
theorem elemsAt_set {d d' : DataMem} {b : BitVec 64} {l : List Nat} {i v : Nat}
    (h : ElemsAt UsizeAt 8 d b l) (hw : UsizeAt d' (b + BitVec.ofNat 64 (8 * i)) v)
    (he : ∀ t < 8 * l.length, (t < 8 * i ∨ 8 * i + 8 ≤ t) →
      d'.get? (b + BitVec.ofNat 64 t) = d.get? (b + BitVec.ofNat 64 t)) :
    ElemsAt UsizeAt 8 d' b (l.set i v) := by
  intro i' hi'
  rw [List.length_set] at hi'
  by_cases hii : i' = i
  · subst hii
    rw [List.getElem_set_self]
    exact hw
  · rw [List.getElem_set_ne (fun h => hii h.symm)]
    refine UsizeAt.of_eq (h i' hi') fun t ht => ?_
    rw [off, addr_add]
    exact he _ (by omega) (by omega)

/-! ## The model's steps -/

/-- The first step: `ps` itself, its first element sorted. -/
theorem outer_one {ps : List Nat} (key : Nat → Nat) :
    ps.drop 1 = ps.drop 1 ∧ (ps.take 1).Perm (ps.take 1) ∧ (ps.take 1).Pairwise (R key) :=
  ⟨rfl, .refl _, pairwise_take_one ps⟩

/-- The last step: a permutation of `ps`, sorted. -/
theorem outer_last {ps L : List Nat} {key : Nat → Nat} (hlen : L.length = ps.length)
    (hp : (L.take ps.length).Perm (ps.take ps.length)) (hs : (L.take ps.length).Pairwise (R key)) :
    L.Perm ps ∧ L.Pairwise (R key) := by
  rw [List.take_of_length_le (by omega), List.take_of_length_le le_rfl] at hp
  rw [List.take_of_length_le (by omega)] at hs
  exact ⟨hp, hs⟩

/-- **A step's end**: the hole filled with `tmp`, the outer loop one further. -/
theorem outer_next {ps L : List Nat} {key : Nat → Nat} {i h : Nat} (hps : ps.Pairwise (· < ·))
    (hlen : L.length = ps.length) (hi : i < L.length) (hdrop : L.drop i = ps.drop i)
    (hperm : (L.take i).Perm (ps.take i)) (hs : (L.take i).Pairwise (R key)) (hh : h ≤ i)
    (hlo : 0 < h → key (L.getD (h - 1) 0) ≤ key (L.getD i 0))
    (hhi : ∀ r, h ≤ r → r < i → key (L.getD i 0) < key (L.getD r 0)) :
    (holeAt L h i (L.getD i 0)).length = ps.length ∧
      (holeAt L h i (L.getD i 0)).drop (i + 1) = ps.drop (i + 1) ∧
      ((holeAt L h i (L.getD i 0)).take (i + 1)).Perm (ps.take (i + 1)) ∧
      ((holeAt L h i (L.getD i 0)).take (i + 1)).Pairwise (R key) := by
  obtain ⟨h1, h2, h3, h4⟩ := holeAt_stable (key := key) (T := (· < ·)) (fun h1 h2 ↦ Nat.lt_trans h1 h2) hps hlen
    hi hdrop hperm hs hh hlo hhi
  exact ⟨h4, h1, h2, h3⟩

/-- `L`'s elements are `ps`'. -/
theorem mem_of_outer {ps L : List Nat} {i : Nat} (hdrop : L.drop i = ps.drop i)
    (hperm : (L.take i).Perm (ps.take i)) {r : Nat} (hr : r < L.length) : L.getD r 0 ∈ ps := by
  have hp : L.Perm ps := by
    rw [← List.take_append_drop i L, ← List.take_append_drop i ps, hdrop]
    exact hperm.append_right _
  rw [getD0 hr]
  exact hp.subset (List.getElem_mem hr)

/-- **The outer loop's end test**: `v + 8 i + 8` against the slice's end `v + 8 n`. -/
theorem end_cond [Kraken.Labels] {env : Env} {v : BitVec 64} {i n : Nat}
    (h19 : env.vars 19 = v + BitVec.ofNat 64 (8 * i)) (h18 : env.vars 18 = v + BitVec.ofNat 64 (8 * n))
    (hn : 8 * n < 2 ^ 64) (hi : i < n) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.var 19) (.lit 8)) (.var 18)).eval env = decide (i + 1 = n) := by
  simp only [SBool.eval, Sym.eval, Coarsen.eq64, Coarsen.add64]
  rw [h19, h18, bump8]
  by_cases he : i + 1 = n
  · subst he
    rw [show 8 * i + 8 = 8 * (i + 1) by omega]
    simp
  · rw [decide_eq_false he]
    simp only [beq_eq_false_iff_ne, ne_eq, BitVec.add_right_inj]
    intro hb
    have := congrArg BitVec.toNat hb
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {ps : List Nat} {key : Nat → Nat} {m0 : MachineData}

/-! ## The precondition -/

theorem sortPre (hpre : Pre rt S σ ps key m0) : SortPre rt S σ UsizeAt 8 2 ps m0 := hpre.1

theorem ps_lt (hpre : Pre rt S σ ps key m0) : ps.Pairwise (· < ·) := hpre.2.1

/-- A block's `offset` word: its value, off the stack, none of it the runtime's, apart from the slice. -/
theorem key_facts (hpre : Pre rt S σ ps key m0) {p : Nat} (hp : p ∈ ps) :
    UsizeAt m0.dmem (off (BitVec.ofNat 64 p) 32) (key p) ∧ OffStack m0 S (off (BitVec.ofNat 64 p) 32) 8 ∧
      Apart (reg m0 .rdi) (8 * ps.length) (off (BitVec.ofNat 64 p) 32) 8 := by
  obtain ⟨hu, ⟨hall, hpw⟩⟩ := hpre.2.2 p hp
  refine ⟨hu, (hall (off (BitVec.ofNat 64 p) 32, 8) (by simp)).1, ?_⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil,
    and_true] at hpw
  exact hpw.1

/-- The areas: off the stack, data memory at the entry. -/
theorem areas_ok (hpre : Pre rt S σ ps key m0) :
    ∀ x ∈ areas ps m0, OffStack m0 S x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 := by
  intro x hx
  simp only [areas, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | ⟨p, hp, rfl⟩
  · refine ⟨(slice_facts (sortPre hpre)).1, fun i hi => ?_⟩
    have := (sortPre hpre).2.1 (i / 8) (by omega)
    have hb := bytes_of_usizeAt this (i % 8) (by omega)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at hb
    rw [hb]; rfl
  · obtain ⟨hu, hoff, -⟩ := key_facts hpre hp
    refine ⟨hoff, fun i hi => ?_⟩
    rw [bytes_of_usizeAt hu i hi]; rfl

variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **An element stored in the slice** by a leaf whose only write is region 1, element `p` of the slice. -/
theorem leaf_store (hpre : Pre rt S σ ps key m0)
    (hA : At2 k m0 0 (Out S m0) (Hs m0 ps.length) c P g st) {p : Nat} {L : List Nat}
    (hb1 : (c.envAt k g st.data).regions[1]? = some (reg m0 .rdi + BitVec.ofNat 64 (8 * p), 8))
    (hp : p < L.length) (hL : L.length = ps.length) {st' : MachineState} {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(1, 0, 8)] = true)
    {v : Nat} (hwr : ∀ t < 8, findWrite 1 (0 + t) Sy.mem = some (.var v, t))
    (hinv : rt.Inv σ st.data.dmem) (hv : ElemsAt UsizeAt 8 st.data.dmem (reg m0 .rdi) L) :
    rt.Inv σ st'.data.dmem ∧ ElemsAt UsizeAt 8 st'.data.dmem (reg m0 .rdi) (L.set p (g v).toNat) := by
  have hend := slice_end (sortPre hpre)
  have hso := hm.sameOutside_within hA.wf hw
  have hin : ∀ a, InLim (c.envAt k g st.data) [(1, 0, 8)] a →
      ∃ t < 8, a = reg m0 .rdi + BitVec.ofNat 64 (8 * p + t) := fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => by
    rw [List.mem_singleton] at hq
    subst hq
    rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    obtain ⟨t, ht, rfl⟩ := addr_of_range (by omega) h2
    exact ⟨t, ht, by rw [addr_add]⟩
  refine ⟨rt.inv_frame σ _ _ hinv fun a ho => hso a fun ha => ?_, elemsAt_set hv ?_ ?_⟩
  · obtain ⟨t, ht, rfl⟩ := hin a ha
    exact slice_not_own (sortPre hpre) (by omega) ho
  · have := Coarsen.usize_leaf (off := 0) (v := .var v) hm hb1 (by omega) hwr
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · intro t ht hout
    refine hso _ fun ha => ?_
    obtain ⟨t', ht', he⟩ := hin _ ha
    have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega

/-- A slice element's 8 bytes are the heap part. -/
theorem slice_blk (hpre : Pre rt S σ ps key m0) {p : Nat} (hp : p < ps.length) (g' : Nat → BitVec 64) :
    ∀ j < 8, Hs m0 ps.length g' (reg m0 .rdi + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 j) := by
  intro j hj
  have hend := slice_end (sortPre hpre)
  show InRange (reg m0 .rdi) (8 * ps.length) _
  rw [inRange_iff (by omega), addr_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A block's `offset` at a cut**: as at the entry, the cut writing only the slice. -/
theorem key_at (hpre : Pre rt S σ ps key m0)
    (hA : At2 k m0 0 (Out S m0) (Hs m0 ps.length) c P g st) (hd : c.dirty = []) {p : Nat} (hp : p ∈ ps) :
    UsizeAt st.data.dmem (off (BitVec.ofNat 64 p) 32) (key p) := by
  obtain ⟨hu, hoff, hap⟩ := key_facts hpre hp
  have hend := slice_end (sortPre hpre)
  have hnw := hoff.1
  unfold NoWrap at hnw
  unfold Apart at hap
  refine UsizeAt.of_eq hu fun i hi => hA.frame _ fun h => ?_
  rcases h with h | h | h | h
  · rw [hd] at h
    obtain ⟨q, hq, -⟩ := h
    cases hq
  · unfold Hs Sort.Hs at h
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  · exact (off_frame (sortPre hpre) (Nat.zero_le S) hoff hi).2 h
  · have hm : (m0.dmem.get? (off (BitVec.ofNat 64 p) 32 + BitVec.ofNat 64 i)).isSome := by
      rw [bytes_of_usizeAt hu i hi]; rfl
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm

end

end

end ProverAsm.Bus.X64.Sort.InsBlocks
