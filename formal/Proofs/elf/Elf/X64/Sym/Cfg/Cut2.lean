module

public import Elf.X64.Sym.Cfg.At

/-!
# Symbolic cuts, phase 2: dirty ranges, born regions, label regions

`Cut2` is a `Cut` with its frame: the dirty ranges (`Cut2.dirty`, `(r, lo, hi)` in the cut's own
regions' coordinates: where memory may differ from the function's entry), the born regions (`born`,
allocated inside the function, not data memory at the entry) and the label regions (`labels`, a
region whose base is a label's address: read-only data the code reaches RIP-relative).

`At2 k m0 fsz Out c P g st` (`Elf.X64.Sym.Cfg.At2`) is `At` with the frame decided: memory differs
from the entry's only in the cut's dirty ranges, in the function's outer memory `Out` (a predicate
fixed from the entry: the stack below the frame, the runtime's memory) or where it was not data
memory at the entry. Every region that is not born is apart from `Out`.

An edge (`edgeOk2`) is `edgeOk` and: the source's dirty ranges and the leaf's writes lie in the
target's (`covered`), the born regions carry over (`bornOk`), the label regions carry over
(`labelsOk`). A region from index `p` on is new at the edge (`Fresh2`).

Ported from `X86.Cfg.Sim2` of Tom Wambsgans's pull request 909, with `Out` a predicate (so that an
allocator's memory, which is no list of ranges, is an outer memory), the unmapped bytes of the entry
outside the frame's claim (the runtime may map memory), the vector registers and bounds of `Cut`,
and the ghosts of an edge given by `σ` alone (no `infer`).
-/

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A cut with its frame: dirty ranges `(r, lo, hi)` in its regions, born regions, label regions. -/
structure Cut2 extends Cut where
  dirty : List (Nat × Nat × Nat) := []
  born : List Nat := []
  labels : List (Label × Nat) := []

/-- The cut's symbolic state, its label regions placed. -/
def Cut2.S (c : Cut2) : SState :=
  { init (c.rs.map (·.2)) c.regs c.labels c.bounds c.aliases with
    known := c.words, vregs := c.vregs, roRegions := c.ro }

/-- The bytes of `m0` that are not data memory. -/
def Unm (m0 : MachineData) (a : BitVec 64) : Prop := (m0.dmem.get? a).isNone

theorem Cut2.match_of [Kraken.Labels] {c : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64}
    (hr : ∀ p ∈ c.regs, d.regs.get64 p.1 = p.2.eval (c.env g d ret))
    (hk : ∀ w ∈ c.words, ∀ i < w.n,
      d.dmem.get? ((c.env g d ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (c.env g d ret)) i))
    (hl : ∀ p ∈ c.labels, (c.env g d ret).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (ha : ∀ p ∈ c.aliases,
      p.1.eval (c.env g d ret) = (c.env g d ret).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ c.vregs, VecOk (c.env g d ret) p.2 (d.zmms.get512 p.1))
    (hb : ∀ p ∈ c.bounds, (p.1.eval (c.env g d ret)).toNat < p.2) :
    Match (c.env g d ret) c.S d :=
  { match_ofMachine_ro (ro := c.ro) (regionsOk_map c.rs g) (allOf_of_forall hr) (allOf_of_forall hl)
      (allOf_of_forall hb) (allOf_of_forall ha) with
    known := hk
    vregs := fun r ls h => hv (r, ls) (vlookup_mem h) }

/-- The template without its labels. -/
theorem Cut2.match_cut [Kraken.Labels] {c : Cut2} {env : Env} {d : MachineData}
    (h : Match env c.S d) : Match env c.toCut.S d :=
  { h with labels := fun _ _ hl => by cases hl }

/-! ## The checks -/

/-- `A`'s range `q` is empty or lies in a dirty range of `B` over the region `B` inherits from
`q`'s. -/
def covered (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut2) (q : Nat × Nat × Nat) : Bool :=
  decide (q.2.2 ≤ q.2.1) || B.dirty.any fun d => rmap σ ex A.toCut B.toCut d.1 == some q.1 &&
    decide (d.2.1 ≤ q.2.1) && decide (q.2.2 ≤ d.2.2)

/-- `B`'s born regions: below `p`, born exactly where the region they inherit from is; from `p` on,
new. -/
def bornOk (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut2) (p : Nat) : Bool :=
  (List.range p).all fun r => match rmap σ ex A.toCut B.toCut r with
    | some r' => A.born.contains r' == B.born.contains r
    | none => false

/-- `B`'s label regions, inherited from the same label's. -/
def labelsOk (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut2) : Bool :=
  B.labels.all fun q => match rmap σ ex A.toCut B.toCut q.2 with
    | some r' => A.labels.lookup q.1 == some r'
    | none => false

/-- A walk's leaf `S` at `B` under `σ`: registers, vector registers, words, inherited regions, the
writes' ranges `lim`, the born and label regions. (That the frame grows to `B`'s is `covered_cov`'s
or the proof's: `At2.next`'s `hcov`.) -/
def edgeOk2 (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState)
    (lim : List (Nat × Nat × Nat)) : Bool :=
  σ.all (fun q => decide (18 ≤ q.1)) && B.regs.all (regOk σ [] A.toCut B.toCut S) &&
    B.vregs.all (vregOk σ [] A.toCut B.toCut S) &&
    B.words.all (wordOk σ [] A.toCut B.toCut S) && inherits σ [] A.toCut B.toCut p &&
    roOk σ [] A.toCut B.toCut p && writesWithin S lim && bornOk σ [] A B p && labelsOk σ [] A B

/-- `B`'s regions from `p` on, new at the edge: data memory now, not wrapping, apart from `B`'s
others unless both are read-only; a region that is not born apart from the outer memory, a born one outer memory or not data
memory at the entry. -/
def Fresh2 (m0 d : MachineData) (Out : BitVec 64 → Prop) (B : Cut2) (g' : Nat → BitVec 64)
    (p : Nat) : Prop :=
  ∀ r, p ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) →
    Mapped d.dmem b n ∧ NoWrap b n ∧
    (∀ r2 b2 n2, r2 ≠ r → (B.regions g')[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) →
      Apart b n b2 n2) ∧
    (r ∉ B.born → ∀ i < n, ¬Out (b + BitVec.ofNat 64 i)) ∧
    (r ∈ B.born → ∀ i < n, Out (b + BitVec.ofNat 64 i) ∨ m0.dmem.get? (b + BitVec.ofNat 64 i) = none)

theorem fresh2_none {m0 d : MachineData} {Out : BitVec 64 → Prop} {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} (h : B.rs.length ≤ p) : Fresh2 m0 d Out B g' p := by
  intro r hr b n hb
  rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb
  cases hb

/-! ## Lemmas on ranges -/

theorem inLim_append {env : Env} {l1 l2 : List (Nat × Nat × Nat)} {a : BitVec 64} :
    InLim env (l1 ++ l2) a ↔ InLim env l1 a ∨ InLim env l2 a := by
  unfold InLim
  simp only [List.mem_append]
  constructor
  · rintro ⟨q, hq | hq, h⟩
    · exact .inl ⟨q, hq, h⟩
    · exact .inr ⟨q, hq, h⟩
  · rintro (⟨q, hq, h⟩ | ⟨q, hq, h⟩)
    · exact ⟨q, .inl hq, h⟩
    · exact ⟨q, .inr hq, h⟩

section
variable [Kraken.Labels] {σ : List (Nat × Sym)} {ex : List Nat} {A B : Cut2}
  {g g' : Nat → BitVec 64} {d d' : MachineData} {ret ret' : BitVec 64}

/-- A covered range's bytes are in `B`'s dirty ranges. -/
theorem covered_spec (hv : GOk σ ex (A.env g d ret) g') {q : Nat × Nat × Nat}
    (h : covered σ ex A B q = true) {a : BitVec 64} (ha : InLim (A.env g d ret) [q] a) :
    InLim (B.env g' d' ret') B.dirty a := by
  obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := ha
  rw [List.mem_singleton] at hq'
  subst hq'
  simp only [covered, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h
  rcases h with h | ⟨dd, hd, ⟨hr, hlo⟩, hhi⟩
  · omega
  · obtain ⟨b', nB, nA, hB, hA⟩ := rmap_spec hv hr
    have hA' : (A.regions g)[q'.1]? = some (b, sz) := hb
    rw [hA', Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨rfl, -⟩ := hA
    exact ⟨dd, hd, b, nB, hB, by omega, by omega⟩

theorem covered_all (hv : GOk σ ex (A.env g d ret) g') {l : List (Nat × Nat × Nat)}
    (h : l.all (covered σ ex A B) = true) {a : BitVec 64} (ha : InLim (A.env g d ret) l a) :
    InLim (B.env g' d' ret') B.dirty a := by
  obtain ⟨q, hq, hrest⟩ := ha
  exact covered_spec hv (List.all_eq_true.mp h q hq) ⟨q, List.mem_singleton_self _, hrest⟩

/-- An inherited region of `B` is a region of `A` at the same base, no larger. -/
theorem inherited (hv : GOk σ ex (A.env g d ret) g') {p : Nat}
    (hinh : inherits σ ex A.toCut B.toCut p = true) {r : Nat} (hr : r < p) {b : BitVec 64}
    {n : Nat} (hb : (B.regions g')[r]? = some (b, n)) :
    ∃ r' nA, rmap σ ex A.toCut B.toCut r = some r' ∧ (A.regions g)[r']? = some (b, nA) ∧
      n ≤ nA := by
  obtain ⟨h1, -⟩ := inherits_spec hinh
  obtain ⟨r', hr', hs⟩ := h1 r hr
  obtain ⟨b', nB, nA, hB, hA⟩ := rmap_spec hv hr'
  rw [hB, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [sizeAt_of hB, sizeAt_of hA] at hs
  exact ⟨r', nA, hr', hA, hs⟩

/-- **`B`'s environment is well formed** when its inherited regions are data memory in `d'`. -/
theorem wf_inherit2 (hv : GOk σ ex (A.env g d ret) g') (hwf : (A.env g d ret).WFRo)
    {m0 : MachineData} {Out : BitVec 64 → Prop} {p : Nat}
    (hinh : inherits σ ex A.toCut B.toCut p = true) (hro : roOk σ ex A.toCut B.toCut p = true)
    (hmap : ∀ r' b nA, (A.regions g)[r']? = some (b, nA) →
      (∀ r < p, rmap σ ex A.toCut B.toCut r ≠ some r') ∨ Mapped d'.dmem b nA)
    (hf : Fresh2 m0 d' Out B g' p) : (B.env g' d' ret').WFRo := by
  obtain ⟨-, h2⟩ := inherits_spec hinh
  refine ⟨fun r b n hb => ?_, fun r b n hb i hi => ?_,
    fun r r' b b' n n' hr hne hb hb' => ?_⟩
  · by_cases hr : r < p
    · obtain ⟨r', nA, -, hA, hs⟩ := inherited hv hinh hr hb
      have := hwf.noWrap r' b nA hA
      omega
    · exact (hf r (by omega) b n hb).2.1
  · by_cases hr : r < p
    · obtain ⟨r', nA, hm, hA, hs⟩ := inherited hv hinh hr hb
      rcases hmap r' b nA hA with h | h
      · exact absurd hm (h r hr)
      · exact h i (by omega)
    · exact (hf r (by omega) b n hb).1 i hi
  · have hr : r ∉ B.ro := hr
    by_cases hr1 : r < p
    · by_cases hr2 : r' < p
      · obtain ⟨r1', nA1, hm1, hA1, hs1⟩ := inherited hv hinh hr1 hb
        obtain ⟨r2', nA2, hm2, hA2, hs2⟩ := inherited hv hinh hr2 hb'
        have hne' : r1' ≠ r2' := fun he => h2 r hr1 r' hr2 hne (by rw [hm1, hm2, he])
        have := hwf.disjointOf r1' r2' b b' nA1 nA2 (roOk_spec hro hr1 hm1 hr) hne' hA1 hA2
        omega
      · have := (hf r' (by omega) b' n' hb').2.2.1 r b n hne hb (.inr hr)
        unfold Apart at this
        omega
    · exact (hf r (by omega) b n hb).2.2.1 r' b' n' (Ne.symm hne) hb' (.inl hr)

/-- `B`'s regions that are not born are apart from the outer memory. -/
theorem outer_inherit (hv : GOk σ ex (A.env g d ret) g') {Out : BitVec 64 → Prop}
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      r ∉ A.born → ∀ i < n, ¬Out (b + BitVec.ofNat 64 i))
    {m0 d2 : MachineData} {p : Nat} (hinh : inherits σ ex A.toCut B.toCut p = true)
    (hbo : bornOk σ ex A B p = true) (hf : Fresh2 m0 d2 Out B g' p) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.regions g')[r]? = some (b, n) →
      r ∉ B.born → ∀ i < n, ¬Out (b + BitVec.ofNat 64 i) := by
  intro r b n hb hrb i hi
  by_cases hr : r < p
  · obtain ⟨r', nA, hm, hA, hs⟩ := inherited hv hinh hr hb
    have h := List.all_eq_true.mp hbo r (List.mem_range.mpr hr)
    rw [hm] at h
    simp only [beq_iff_eq] at h
    have hnb : r' ∉ A.born := by
      intro hc
      have : B.born.contains r = true := by rw [← h]; simpa using hc
      exact hrb (by simpa using this)
    exact hout r' b nA hA hnb i (by omega)
  · exact (hf r (by omega) b n hb).2.2.2.1 hrb i hi

/-- `B`'s born regions are outer memory or were not data memory at the entry. -/
theorem born_inherit (hv : GOk σ ex (A.env g d ret) g') {m0 d2 : MachineData}
    {Out : BitVec 64 → Prop}
    (hborn : ∀ r ∈ A.born, ∀ b n, (A.regions g)[r]? = some (b, n) → ∀ i < n,
      Out (b + BitVec.ofNat 64 i) ∨ m0.dmem.get? (b + BitVec.ofNat 64 i) = none) {p : Nat}
    (hinh : inherits σ ex A.toCut B.toCut p = true) (hb : bornOk σ ex A B p = true)
    (hf : Fresh2 m0 d2 Out B g' p) :
    ∀ r ∈ B.born, ∀ b n, (B.regions g')[r]? = some (b, n) → ∀ i < n,
      Out (b + BitVec.ofNat 64 i) ∨ m0.dmem.get? (b + BitVec.ofNat 64 i) = none := by
  intro r hr b n hbr i hi
  by_cases hp : p ≤ r
  · exact (hf r hp b n hbr).2.2.2.2 hr i hi
  · obtain ⟨r', nA, hm, hA, hs⟩ := inherited hv hinh (by omega) hbr
    have h := List.all_eq_true.mp hb r (List.mem_range.mpr (by omega))
    rw [hm] at h
    simp only [beq_iff_eq] at h
    have : A.born.contains r' = true := by rw [h]; simpa using hr
    exact hborn r' (by simpa using this) b nA hA i (by omega)

/-- `B`'s labels at their regions' bases. -/
theorem labels_inherit (hv : GOk σ ex (A.env g d ret) g')
    (hl : ∀ l r, A.labels.lookup l = some r →
      (A.env g d ret).base r = (Kraken.Labels.label! l).toBitVec)
    (h : labelsOk σ ex A B = true) :
    ∀ p ∈ B.labels, (B.env g' d' ret').base p.2 = (Kraken.Labels.label! p.1).toBitVec := by
  intro q hq
  have h1 := List.all_eq_true.mp h q hq
  split at h1
  · rename_i r' hr
    obtain ⟨b, nB, nA, hB, hA⟩ := rmap_spec hv hr
    rw [Env.base_eq (env := B.env g' d' ret') hB, ← Env.base_eq (env := A.env g d ret) hA]
    exact hl q.1 r' (beq_iff_eq.mp h1)
  · cases h1

/-- **The frame grows**, when each range of `l` is covered by `B`'s dirty ranges and the heap part by
the heap part. -/
theorem covered_cov (hv : GOk σ ex (A.env g d ret) g') {l : List (Nat × Nat × Nat)}
    (h : l.all (covered σ ex A B) = true) {H H' : BitVec 64 → Prop}
    (hH : ∀ a, H a → H' a) :
    ∀ a, InLim (A.env g d ret) l a ∨ H a → InLim (B.env g' d' ret') B.dirty a ∨ H' a :=
  fun _ ha => ha.elim (fun ha => .inl (covered_all hv h ha)) fun ha => .inr (hH _ ha)

end

end

end NativeRustcX64.Sym.Cfg
