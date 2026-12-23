module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge.Walks
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge.Model
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.Sem

/-!
# `bidirectional_merge`: the entry, the memory it reads and writes

`bidirectional_merge` writes its frame (the 72 bytes below the return address) and the `8 len`
bytes at RDX (`Dst`): every byte of `v`, `sizes` and the closure's reference (`Mine`) is at every
cut as at the entry (`keeps_at`). A cut's regions are the frame, read-only regions of the
function's own bytes and words of the destination (`fresh_of`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

/-- The function's outer memory: the runtime's and the stack below the frame. -/
def Out (σ : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 72) a

/-- The destination's `8 n` bytes at the entry's RDX. -/
abbrev Dst (m0 : MachineData) (n : Nat) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a => InRange (reg m0 .rdx) (8 * n) a

/-- A byte the function only reads: data memory at the entry, not the runtime's, not the stack's,
not the destination's. -/
def Mine (σ : RtState) (S : Nat) (m0 : MachineData) (n : Nat) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ.own a ∧ ¬scratchRet m0 S a ∧ ¬InRange (reg m0 .rdx) (8 * n) a

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 72 []

/-- A cut whose frame is its first region, 80 bytes, and whose dirty ranges are the frame's 72 bytes
below the return address. -/
def FrameCut (c : Cut2) : Prop := c.rs[0]? = some (17, 80) ∧ ∀ q ∈ c.dirty, q = (0, 0, 72)

/-- The regions the function reads: `v`, `sizes`, the closure's reference. -/
def rsPre (n slen : Nat) (v sp c : BitVec 64) : List (BitVec 64 × Nat) :=
  [(v, 8 * n), (sp, 8 * slen), (c, 16)]

/-- A word of the destination: the `j`th of `n`. -/
def DstWord (m0 : MachineData) (n : Nat) (b : BitVec 64) : Prop :=
  ∃ j < n, b = off (reg m0 .rdx) (8 * j)

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {sizes l r : List Nat} {sp : BitVec 64}
  {m0 : MachineData} {k : Nat}

omit [Host] in
/-- The entry state, unpacked. -/
theorem pre_parts [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) :
    RtPre rt S σ m0 ∧ UsizesAt m0.dmem (reg m0 .rdi) (l ++ r) ∧
      (reg m0 .rsi).toNat = (l ++ r).length ∧ l.length = (l ++ r).length / 2 ∧
      2 ≤ (l ++ r).length ∧ l.Pairwise (KeyLe sizes) ∧ r.Pairwise (KeyLe sizes) ∧ (l ++ r).Nodup ∧
      (∀ x ∈ l ++ r, x < sizes.length) ∧ Mapped m0.dmem (reg m0 .rdx) (8 * (l ++ r).length) ∧
      SizesRefAt m0.dmem (reg m0 .rcx) sp sizes ∧
      Regions σ m0 S ((reg m0 .rdx, 8 * (l ++ r).length) ::
        rsPre (l ++ r).length sizes.length (reg m0 .rdi) sp (reg m0 .rcx)) ∧
      m0.df = false := hpre

omit [Host] in
/-- The stack's bounds at the entry. -/
theorem stack_facts [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hpre.1.1.1, hpre.1.1.2.1⟩

omit [Host] in
/-- A byte from 72 below the entry's RSP to its return address: on the stack, data memory, not the
runtime's. -/
theorem frame_ok [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) (hS : 72 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 72 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a ∧ (m0.dmem.get? a).isSome ∧ ¬σ.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hsr : scratchRet m0 S a := by
    unfold scratchRet
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    omega
  refine ⟨hsr, ?_, hpre.1.2.2.2.1 a hsr⟩
  unfold scratchRet at hsr
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hsr
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega) (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)
  exact hpre.1.1.2.2 i hi

omit [Host] in
/-- A range off the stack is apart from the frame. -/
theorem apart_frame [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) (hS : 72 ≤ S) {b : BitVec 64}
    {n : Nat} (h : OffStack m0 S b n) : Apart (rspOf m0 - BitVec.ofNat 64 72) 80 b n := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h2 := h.2
  unfold Apart at h2 ⊢
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at h2
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
  omega

omit [Host] in
/-- The destination: off the stack, none of it the runtime's. -/
theorem dst_ok [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) :
    OffStack m0 S (reg m0 .rdx) (8 * (l ++ r).length) ∧
      ∀ i < 8 * (l ++ r).length, ¬σ.own (off (reg m0 .rdx) i) :=
  ((pre_parts hpre).2.2.2.2.2.2.2.2.2.2.2.1.1 _ (List.mem_cons_self ..)).imp_right And.left

omit [Host] in
/-- A byte of a range apart from the destination is not the destination's. -/
theorem not_dst {b d : BitVec 64} {n nd i : Nat} (hnw : NoWrap b n) (hnd : NoWrap d nd)
    (hap : Apart d nd b n) (hi : i < n) : ¬InRange d nd (b + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw hnd
  unfold Apart at hap
  rw [inRange_iff hnd, toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] in
/-- **The function's own bytes**: `v`'s words, `sizes`, the closure's reference. -/
theorem mine_pre [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) {x : BitVec 64 × Nat}
    (hx : x ∈ rsPre (l ++ r).length sizes.length (reg m0 .rdi) sp (reg m0 .rcx)) {i : Nat}
    (hi : i < x.2) : Mine σ S m0 (l ++ r).length (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, hv, -, -, -, -, -, -, -, -, ⟨hcs, hcl, hsz⟩, ⟨hreg, hpw⟩, -⟩ := pre_parts hpre
  obtain ⟨S0, S1⟩ := stack_facts hpre
  obtain ⟨⟨hnw, hap⟩, hown, -⟩ := hreg x (List.mem_cons_of_mem _ hx)
  have hD := (dst_ok hpre).1.1
  have hmap : (m0.dmem.get? (x.1 + BitVec.ofNat 64 i)).isSome := by
    simp only [rsPre, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact StackOffsets.usizes_mapped hv i hi
    · exact StackOffsets.usizes_mapped hsz i hi
    · rcases Nat.lt_or_ge i 8 with h | h
      · rw [ProverAsm.Bus.X64.bytes_of_usizeAt hcs i h]; rfl
      · have := ProverAsm.Bus.X64.bytes_of_usizeAt hcl (i - 8) (by simp only at hi; omega)
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
        rw [this]; rfl
  refine ⟨hmap, hown i hi, fun hs => ?_, not_dst hnw hD (List.rel_of_pairwise_cons hpw hx) hi⟩
  unfold scratchRet at hs
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat S0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat S0,
    toNat_add_ofNat _ _ (by omega)] at hs
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat S0] at hap
  omega

omit [Host] in
theorem Mine.not_unm {n : Nat} {a : BitVec 64} (h : Mine σ S m0 n a) : ¬Unm m0 a := fun hu => by
  have := h.1; unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at this; cases this

omit [Host] in
theorem Mine.not_out [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) {n : Nat} {a : BitVec 64}
    (h : Mine σ S m0 n a) : ¬Out σ S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rintro (h' | h')
  · exact h.2.1 h'
  · refine h.2.2.1 ?_
    unfold scratchRet
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)] at h' ⊢
    omega

/-- The bytes `[lo, hi)` of the frame's region at a cut: its first, from 72 below the entry's RSP. -/
theorem frame_region' {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 72 (Out σ S m0) H c P g st) (hc : c.rs[0]? = some (17, 80)) {b : BitVec 64}
    {sz : Nat} {d : MachineData} (hb : (c.envAt k g d).regions[0]? = some (b, sz)) {lo hi : Nat}
    {a : BitVec 64} (h1 : b.toNat + lo ≤ a.toNat) (h2 : a.toNat < b.toNat + hi) :
    72 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat - 72 + lo ≤ a.toNat ∧
      a.toNat < (rspOf m0).toNat - 72 + hi := by
  have hb' : (c.regions g)[0]? = some (g 17, 80) := by rw [Cut.regions_get, hc]; rfl
  have : (b, sz) = (g 17, 80) := Option.some.inj (hb.symm.trans hb')
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 72 := by rw [← hA.fixed.base]; simp
  have hlo : 72 ≤ (rspOf m0).toNat := by
    by_contra hlt
    have := (hA.wf.noWrap 0 _ _ hb')
    rw [e17, BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    omega
  rw [e17, ProverAsm.Commit.X64.toNat_sub_ofNat hlo] at h1 h2
  exact ⟨hlo, h1, h2⟩

/-- The frame's region at a cut: its first, from 72 below the entry's RSP. -/
theorem frame_region {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 72 (Out σ S m0) H c P g st) (hc : c.rs[0]? = some (17, 80)) {b : BitVec 64}
    {sz : Nat} {d : MachineData} (hb : (c.envAt k g d).regions[0]? = some (b, sz)) {lo hi : Nat}
    (hhi : hi ≤ 80) {a : BitVec 64} (h1 : b.toNat + lo ≤ a.toNat) (h2 : a.toNat < b.toNat + hi) :
    (rspOf m0).toNat - 72 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  obtain ⟨h0, h3, h4⟩ := frame_region' hA hc hb h1 h2
  omega

/-- Memory that holds the function's own bytes as at the entry. -/
def Keeps (σ : RtState) (S : Nat) (m0 : MachineData) (n : Nat) (d : DataMem) : Prop :=
  ∀ a, Mine σ S m0 n a → d.get? a = m0.dmem.get? a

/-- **The function's own bytes are as at the entry** at a cut that dirties the frame only. -/
theorem keeps_at (hpre : MergePre rt S σ sizes l r sp m0) (hS : 72 ≤ S) {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 72 (Out σ S m0) (Dst m0 (l ++ r).length) B P g st) (hc : FrameCut B) :
    Keeps σ S m0 (l ++ r).length st.data.dmem :=
  fun a ha => hA.frame a fun h => by
    rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h | h
    · obtain rfl := hc.2 q hq
      obtain ⟨h3, h4⟩ := frame_region hA hc.1 hb (by decide) h1 h2
      exact ha.2.2.1 (frame_ok hpre hS h3 h4).1
    · exact ha.2.2.2 h
    · exact ha.not_out hpre h
    · exact ha.not_unm h

omit [Host] in
/-- **`v`'s words**, where the function's own bytes are kept. -/
theorem src_of [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) {d : DataMem}
    (hk : Keeps σ S m0 (l ++ r).length d) : UsizesAt d (reg m0 .rdi) (l ++ r) :=
  StackOffsets.UsizesAt.of_eq (pre_parts hpre).2.1 fun i hi =>
    hk _ (mine_pre hpre (x := (reg m0 .rdi, 8 * (l ++ r).length)) (by simp [rsPre]) hi)

omit [Host] in
/-- **The closure's reference to `sizes`**, where the function's own bytes are kept. -/
theorem ref_of [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) {d : DataMem}
    (hk : Keeps σ S m0 (l ++ r).length d) : SizesRefAt d (reg m0 .rcx) sp sizes := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨hcs, hcl, hsz⟩, -, -⟩ := pre_parts hpre
  have hk' := fun (x : BitVec 64 × Nat)
    (hx : x ∈ rsPre (l ++ r).length sizes.length (reg m0 .rdi) sp (reg m0 .rcx)) i (hi : i < x.2) =>
    hk _ (mine_pre hpre hx hi)
  refine ⟨ProverAsm.Bus.X64.UsizeAt.of_eq hcs fun i hi => hk' (reg m0 .rcx, 16) (by simp [rsPre]) i (by omega),
    ProverAsm.Bus.X64.UsizeAt.of_eq hcl fun i hi => ?_,
    StackOffsets.UsizesAt.of_eq hsz fun i hi => hk' (sp, 8 * sizes.length) (by simp [rsPre]) i hi⟩
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk' (reg m0 .rcx, 16) (by simp [rsPre]) (8 + i) (by omega)

omit [Host] in
/-- A word of the destination: off the stack, none of it the runtime's, not wrapping, mapped. -/
theorem dstWord_ok [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) {b : BitVec 64}
    (h : DstWord m0 (l ++ r).length b) :
    NoWrap b 8 ∧ Mapped m0.dmem b 8 ∧ ∀ i < 8, ¬σ.own (b + BitVec.ofNat 64 i) ∧
      InRange (reg m0 .rdx) (8 * (l ++ r).length) (b + BitVec.ofNat 64 i) ∧
      ¬scratchRet m0 S (b + BitVec.ofNat 64 i) := by
  obtain ⟨j, hj, rfl⟩ := h
  obtain ⟨⟨hnw, hap⟩, hown⟩ := dst_ok hpre
  have hmap := (pre_parts hpre).2.2.2.2.2.2.2.2.2.1
  obtain ⟨S0, S1⟩ := stack_facts hpre
  unfold NoWrap at hnw
  have ht : ∀ i < 8, (off (reg m0 .rdx) (8 * j) + BitVec.ofNat 64 i).toNat =
      (reg m0 .rdx).toNat + (8 * j + i) := fun i hi => by
    rw [off, addr_add, toNat_add_ofNat _ _ (by omega)]
  refine ⟨by unfold NoWrap; have := ht 0 (by decide); rw [off, toNat_add_ofNat _ _ (by omega)]; omega,
    fun i hi => by rw [off, addr_add]; exact hmap _ (by omega), fun i hi => ⟨?_, ?_, ?_⟩⟩
  · rw [off, addr_add]; exact hown _ (by omega)
  · rw [inRange_iff hnw, ht i hi]; omega
  · intro hs
    unfold scratchRet at hs
    unfold Apart at hap
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat S0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat S0, ht i hi] at hs
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat S0] at hap
    omega

omit [Host] in
/-- Two different words of the destination are apart. -/
theorem dstWord_apart [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) {j j2 : Nat}
    (hj : j < (l ++ r).length) (hj2 : j2 < (l ++ r).length) (hne : j ≠ j2) :
    Apart (off (reg m0 .rdx) (8 * j)) 8 (off (reg m0 .rdx) (8 * j2)) 8 := by
  have hnw := (dst_ok hpre).1.1
  unfold NoWrap at hnw
  unfold Apart
  rw [off, off, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- A region of a cut: read only and the function's own bytes; or the frame (region 0); or a word of
the destination. -/
def RegionOk (σ : RtState) (S : Nat) (m0 : MachineData) (n : Nat) (B : Cut2) (r : Nat)
    (bb : BitVec 64) (sz : Nat) : Prop :=
  (r ∈ B.ro ∧ 0 < sz ∧ NoWrap bb sz ∧ ∀ i < sz, Mine σ S m0 n (bb + BitVec.ofNat 64 i)) ∨
    (r ∉ B.ro ∧ ((r = 0 ∧ (bb, sz) = (rspOf m0 - BitVec.ofNat 64 72, 80)) ∨
      (sz = 8 ∧ DstWord m0 n bb)))

omit [Host] in
/-- **A cut's new regions**, from `p ≥ 1` on: its regions are `RegionOk`, two different words of the
destination apart; none born. -/
theorem fresh_of [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) (hS : 72 ≤ S) {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} {d : MachineData} (hk : Kept m0.dmem d.dmem)
    (hborn : B.born = []) (hp : 1 ≤ p)
    (hall : ∀ (q : Nat) bb n, (B.regions g')[q]? = some (bb, n) →
      RegionOk σ S m0 (l ++ r).length B q bb n)
    (hww : ∀ (q q2 : Nat) b b2, q ≠ q2 → (B.regions g')[q]? = some (b, 8) →
      (B.regions g')[q2]? = some (b2, 8) → q ∉ B.ro → q2 ∉ B.ro → DstWord m0 (l ++ r).length b →
      DstWord m0 (l ++ r).length b2 → Apart b 8 b2 8) :
    Fresh2 m0 d (Out σ S m0) B g' p := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  -- the bytes of the frame's region are the stack's
  have frame_byte : ∀ {a : BitVec 64}, (rspOf m0 - BitVec.ofNat 64 72).toNat ≤ a.toNat →
      a.toNat < (rspOf m0 - BitVec.ofNat 64 72).toNat + 80 → scratchRet m0 S a := fun h1 h2 => by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at h1 h2
    exact (frame_ok hpre hS (by omega) (by omega)).1
  -- two ranges whose bytes a predicate tells apart
  have sep : ∀ {b b2 : BitVec 64} {n n2 : Nat} (Q : BitVec 64 → Prop), 0 < n → 0 < n2 →
      (∀ i < n, Q (b + BitVec.ofNat 64 i)) →
      (∀ a, b2.toNat ≤ a.toNat → a.toNat < b2.toNat + n2 → ¬Q a) → Apart b n b2 n2 :=
    fun Q hn hn2 hQ hnQ => Classical.byContradiction fun hap => by
      obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
      obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
      exact hnQ _ h3 h4 (hQ i hi)
  intro q hr bb n hb
  rcases hall q bb n hb with ⟨hro, hn, hnw, hmine⟩ | ⟨hro, ⟨rfl, -⟩ | ⟨rfl, hw⟩⟩
  · refine ⟨fun i hi => hk _ (hmine i hi).1, hnw, fun q2 b2 n2 hne hb2 hro2 => ?_,
      fun _ i hi => (hmine i hi).not_out hpre, fun h => by rw [hborn] at h; cases h⟩
    have hro2 : q2 ∉ B.ro := hro2.resolve_left (not_not.mpr hro)
    rcases hall q2 b2 n2 hb2 with ⟨hro2', -⟩ | ⟨-, ⟨-, he⟩ | ⟨rfl, hw2⟩⟩
    · exact absurd hro2' hro2
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact sep (fun a => Mine σ S m0 (l ++ r).length a) hn (by decide) hmine
        fun a h1 h2 hm => hm.2.2.1 (frame_byte h1 h2)
    · obtain ⟨-, -, hd2⟩ := dstWord_ok hpre hw2
      exact sep (fun a => Mine σ S m0 (l ++ r).length a) hn (by decide) hmine
        fun a h1 h2 hm => by
          obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
          exact hm.2.2.2 (hd2 i hi).2.1
  · omega
  · obtain ⟨hnw, hmap, hd⟩ := dstWord_ok hpre hw
    refine ⟨fun i hi => hk _ (hmap i hi), hnw, fun q2 b2 n2 hne hb2 _ => ?_,
      fun _ i hi h => ?_, fun h => by rw [hborn] at h; cases h⟩
    · rcases hall q2 b2 n2 hb2 with ⟨-, hn2, -, hmine2⟩ | ⟨hro2, ⟨-, he⟩ | ⟨rfl, hw2⟩⟩
      · exact sep (fun a => InRange (reg m0 .rdx) (8 * (l ++ r).length) a) (by decide) hn2
          (fun i hi => (hd i hi).2.1) fun a h1 h2 hin => by
            obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
            exact (hmine2 i hi).2.2.2 hin
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact sep (fun a => ¬scratchRet m0 S a) (by decide) (by decide) (fun i hi => (hd i hi).2.2)
          fun a h1 h2 hs => hs (frame_byte h1 h2)
      · exact hww q q2 bb b2 (Ne.symm hne) hb hb2 hro hro2 hw hw2
    · rcases h with h | h
      · exact (hd i hi).1 h
      · refine (hd i hi).2.2 ?_
        unfold scratchRet
        rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)] at h ⊢
        omega

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge
