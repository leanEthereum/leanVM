module

public import ProverAsm.Commit.X64.Finish.FinFacts
public import ProverAsm.Commit.X64.Absorb.Cuts

/-!
# `MerkleBuilder::absorb`: what its entry state gives

From `AbsorbPre`: the regions (`aRs`: the rows, the builder, its buffers), apart, off the stack and none of
the runtime's; the outer memory's part `Xa`, the builder's buffers, which `absorb`'s callees write; the bytes
`absorb` only reads (`MineF`): the builder, the rows, the GOT slots.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish

open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- The regions of `absorb`'s entry state: the rows, then the builder's. -/
abbrev aRs (m : MachineData) (st : Builder) (np up : BitVec 64) (ups : List (BitVec 64))
    (fp : Option (BitVec 64 × Nat)) (xs : List K) : List (BitVec 64 × Nat) :=
  (reg m .rdx, 8 * xs.length) :: builderRegions (reg m .rdi) np up ups fp st

/-- The nonempty regions of `absorb`'s entry state, which its GOT slots are apart from. -/
abbrev aRsP (m : MachineData) (st : Builder) (np up : BitVec 64) (ups : List (BitVec 64))
    (fp : Option (BitVec 64 × Nat)) (xs : List K) : List (BitVec 64 × Nat) :=
  (aRs m st np up ups fp xs).filter fun r => 0 < r.2

/-- The functions `absorb` and its callees `LeafHasher::hash` and `hash_many_from_state_uninit` call through
the GOT. -/
def absorbGot : List Label := ["memcpy", "memset"]

/-- `absorb`'s GOT slots are the runtime's. -/
theorem absorbGot_runtime : ∀ l ∈ absorbGot, l ∈ runtimeSyms := by decide

/-- `FlagsAt` but the `Stage` of the counters: the cut at most `8`, and no block done without flags, else the
flags' bytes the blocks done. What `absorb`'s run to its call of `complete` reads of the flags. -/
def FlagsAtW (d : DataMem) (st : Builder) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) : Prop :=
  st.cut ≤ 8 ∧
    match fp with
    | none => ∀ g, done g = false
    | some (f, n) => ∃ b, n * 2 ^ b = st.numLeaves ∧ st.cut ≤ b ∧
        (∀ g < n, d.get? (off f g) = some (if done g then 1 else 0)) ∧ ∀ g, n ≤ g → done g = false

theorem FlagsAt.weak {d : DataMem} {st : Builder} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
    (h : FlagsAt d st fp done) : FlagsAtW d st fp done := by
  refine ⟨h.1, ?_⟩
  obtain ⟨-, h⟩ := h
  match fp, h with
  | none, h => exact h.1
  | some _, ⟨b, h1, h2, h3, h4, _⟩ => exact ⟨b, h1, h2, h3, h4⟩

/-- **`AbsorbPre` but the counters' `Stage`** (`FlagsAtW` for `FlagsAt`): what `absorb`'s run to its call of
`complete` needs, which holds also while other claims are mid-block. -/
def AbsorbPreW [Kraken.Labels] (rt : Runtime) (S lanes : Nat) (σ : RtState) (st : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K)
    (m : MachineData) : Prop :=
  let rs := (reg m .rdx, 8 * xs.length) :: builderRegions (reg m .rdi) np up ups fp st
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    BuilderAt m.dmem (reg m .rdi) lanes st np up ups fp ∧ Mapped m.dmem (reg m .rdi) builderBytes ∧
    FlagsAtW m.dmem st fp done ∧ LeafOk st.leaves ∧
    (∀ r ∈ (builderRegions (reg m .rdi) np up ups fp st).tail, 0 < r.2 → r ∈ σ.live) ∧
    (reg m .rsi).toNat = first ∧ first ≤ st.numLeaves ∧ (reg m .rcx).toNat = xs.length ∧
    KsAt m.dmem (reg m .rdx) xs ∧
    8 * xs.length < 2 ^ 63 ∧
    ProverAsm.Statement.TablesAt m S absorbTables ∧ ClaimOnceVtableAt m.dmem ∧
    Regions σ m S (rs ++ ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot]) ∧
    OnceErrnoOk S m (off (reg m .rdi) 304) ∧ ∀ i < 8, ¬ σ.own (off (gotAddr "__errno_location") i)

theorem AbsorbPre.weak [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ : RtState} {st : Builder}
    {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
    {first : Nat} {xs : List K} {m : MachineData} (h : AbsorbPre rt S lanes σ st np up ups fp done first xs m) :
    AbsorbPreW rt S lanes σ st np up ups fp done first xs m :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, FlagsAt.weak h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- The builder's buffers (its regions but itself), which `absorb`'s callees write. -/
abbrev Xa (m : MachineData) (st : Builder) (np up : BitVec 64) (ups : List (BitVec 64))
    (fp : Option (BitVec 64 × Nat)) : BitVec 64 → Prop :=
  InRegions (builderRegions (reg m .rdi) np up ups fp st).tail

section
variable {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m0 : MachineData}

section
variable [Kraken.Labels]

theorem apre_rt (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) : RtPre rt S σ0 m0 := h.1
theorem apre_df (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) : m0.df = false := h.2.1
theorem apre_align (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    (rspOf m0).toNat % 16 = 8 := h.2.2.1
theorem apre_b (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    BuilderAt m0.dmem (reg m0 .rdi) lanes st np up ups fp := h.2.2.2.1
theorem apre_pmap (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    Mapped m0.dmem (reg m0 .rdi) builderBytes := h.2.2.2.2.1
theorem apre_flags (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    FlagsAtW m0.dmem st fp done := h.2.2.2.2.2.1
theorem apre_leaf (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) : LeafOk st.leaves :=
  h.2.2.2.2.2.2.1
theorem apre_live (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    ∀ r ∈ (builderRegions (reg m0 .rdi) np up ups fp st).tail, 0 < r.2 → r ∈ σ0.live :=
  h.2.2.2.2.2.2.2.1
theorem apre_first (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    (reg m0 .rsi).toNat = first := h.2.2.2.2.2.2.2.2.1
theorem apre_firstN (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    first ≤ st.numLeaves := h.2.2.2.2.2.2.2.2.2.1
theorem apre_len (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    (reg m0 .rcx).toNat = xs.length := h.2.2.2.2.2.2.2.2.2.2.1
theorem apre_xs (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    KsAt m0.dmem (reg m0 .rdx) xs := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem apre_lenB (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    8 * xs.length < 2 ^ 63 := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem apre_tables (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    ProverAsm.Statement.TablesAt m0 S absorbTables := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem apre_vtable (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) : ClaimOnceVtableAt m0.dmem :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- The regions, with the `call_mut` slot `OnceLock::initialize`'s `Once::call` calls through. -/
theorem apre_regionsV (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    Regions σ0 m0 S (aRs m0 st np up ups fp xs ++ ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot]) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- The GOT slot of `__errno_location`, which `Once::call` loads. -/
theorem apre_errno (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    OnceErrnoOk S m0 (off (reg m0 .rdi) 304) ∧ ∀ i < 8, ¬ σ0.own (off (gotAddr "__errno_location") i) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem apre_regions (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    Regions σ0 m0 S (aRs m0 st np up ups fp xs ++ ProverAsm.Statement.tableRegions absorbTables) := by
  obtain ⟨h1, h2⟩ := apre_regionsV h
  have hs : (aRs m0 st np up ups fp xs ++ ProverAsm.Statement.tableRegions absorbTables).Sublist
      (aRs m0 st np up ups fp xs ++ ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot]) :=
    List.sublist_append_left _ _
  exact ⟨fun r hr => h1 r (hs.subset hr), h2.sublist hs⟩

/-- The nodes' buffer is a live heap block, below `2^63` bytes (`LiveMapped`). -/
theorem apre_nodes (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) : NodesBound st := by
  unfold NodesBound
  rcases Nat.eq_zero_or_pos (32 * ((2 * st.numLeaves) >>> st.cut - 1)) with h0 | hpos
  · rw [h0]; decide
  · exact ((apre_rt h).2.2.1.2.2 _ (apre_live h (np, 32 * ((2 * st.numLeaves) >>> st.cut - 1))
      (by simp [builderRegions]) hpos)).2.2.2.1

/-- The GOT slots of `absorbGot` (`gotAt_of_regions`). -/
theorem apre_got (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    GotAt m0 S (aRsP m0 st np up ups fp xs) absorbGot ∧
      ∀ l ∈ absorbGot, ∀ i < 8, ¬σ0.own (off (gotAddr l) i) := by
  obtain ⟨hg, ho⟩ := ProverAsm.Bus.X64.gotAt_of_regions (syms := absorbGot) (apre_rt h) (apre_regions h)
    (by decide)
  refine ⟨hg.areas fun a ha => ?_, ho⟩
  obtain ⟨ha, hpos⟩ := List.mem_filter.mp ha
  exact List.mem_filter.mpr ⟨List.mem_append_left _ ha, hpos⟩

end

/-- The builder's buffers but its flags: its nodes and its counters, which `absorb` leaves as they were until
it hashes the block. -/
abbrev Xn (m : MachineData) (st : Builder) (np up : BitVec 64) (ups : List (BitVec 64)) :
    BitVec 64 → Prop :=
  Xa m st np up ups none

/-- The nodes' and the counters' regions are among the buffers'. -/
theorem mem_tail_of_none {r : BitVec 64 × Nat}
    (hr : r ∈ (builderRegions (reg m0 .rdi) np up ups none st).tail) :
    r ∈ (builderRegions (reg m0 .rdi) np up ups fp st).tail := by
  simp only [builderRegions, List.cons_append, List.tail_cons, List.mem_cons, List.mem_append,
    Option.toList_none, List.not_mem_nil, or_false] at hr ⊢
  tauto

theorem xn_xa {a : BitVec 64} (ha : Xn m0 st np up ups a) : Xa m0 st np up ups fp a :=
  let ⟨r, hr, hin⟩ := ha
  ⟨r, mem_tail_of_none hr, hin⟩

/-- A region of the builder's buffers is one of `aRs`. -/
theorem mem_aRs_of_tail {r : BitVec 64 × Nat} (hr : r ∈ (builderRegions (reg m0 .rdi) np up ups fp st).tail) :
    r ∈ aRs m0 st np up ups fp xs :=
  List.mem_cons_of_mem _ (List.mem_of_mem_tail hr)

/-- Bytes `o` to `o + m` of a region apart from the GOT slots are apart from them. -/
theorem gotApart_off [Kraken.Labels] {a : BitVec 64} {n o m : Nat} (h : GotApart a n) (hom : o + m ≤ n)
    (hn : n ≤ 2 ^ 64) : GotApart (off a o) m := fun l hl i hi hin => h l hl i hi (by
  unfold InRange at hin ⊢
  have e : gotAddr l + BitVec.ofNat 64 i - a =
      (gotAddr l + BitVec.ofNat 64 i - off a o) + BitVec.ofNat 64 o := by
    rw [off]; abel
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega)

/-- A nonempty region of `aRs` is one of `aRsP`. -/
theorem mem_aRsP {r : BitVec 64 × Nat} (hr : r ∈ aRs m0 st np up ups fp xs) (hpos : 0 < r.2) :
    r ∈ aRsP m0 st np up ups fp xs :=
  List.mem_filter.mpr ⟨hr, decide_eq_true hpos⟩

/-- A byte of a region off the stack is not the stack's. -/
theorem off_not_scratch [Kraken.Labels] (hrt : RtPre rt S σ0 m0) {b : BitVec 64} {n : Nat} (hoff : OffStack m0 S b n)
    {a : BitVec 64} (ha : InRange b n a) : ¬scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨hnw, hap⟩ := hoff
  intro hs
  unfold scratchRet at hs
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at hs
  rw [inRange_iff hnw] at ha
  rw [toNat_sub_ofNat hS0] at hap
  omega

section
variable [Kraken.Labels]

/-- Each region of `aRs` is off the stack and none of the runtime's. -/
theorem aRs_off (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {r : BitVec 64 × Nat}
    (hr : r ∈ aRs m0 st np up ups fp xs) : OffStack m0 S r.1 r.2 ∧ ∀ i < r.2, ¬ σ0.own (off r.1 i) :=
  let h' := (apre_regions h).1 r (List.mem_append_left _ hr)
  ⟨h'.1, h'.2.1⟩

/-- The builder's buffers are off the stack. -/
theorem xa_off (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {a : BitVec 64}
    (ha : Xa m0 st np up ups fp a) : ¬scratchRet m0 S a := by
  obtain ⟨r, hr, hin⟩ := ha
  exact off_not_scratch (apre_rt h) (aRs_off h (mem_aRs_of_tail hr)).1 hin

/-- The `call_mut` slot `OnceLock::initialize`'s `Once::call` calls through (`claimOnceSlot`): off the stack,
none of the runtime's, apart from its GOT slots and from `absorb`'s regions. -/
theorem slot_regions (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    (OffStack m0 S claimOnceSlot.1 8 ∧ (∀ i < 8, ¬σ0.own (off claimOnceSlot.1 i)) ∧ GotApart claimOnceSlot.1 8) ∧
      ∀ r ∈ aRs m0 st np up ups fp xs, Apart r.1 r.2 claimOnceSlot.1 8 := by
  obtain ⟨h1, h2⟩ := apre_regionsV h
  exact ⟨h1 _ (List.mem_append_right _ (List.mem_singleton_self _)), fun r hr =>
    (List.pairwise_append.mp h2).2.2 r (List.mem_append_left _ hr) _ (List.mem_singleton_self _)⟩

/-- The slot's bytes are the function's to read. -/
theorem slot_mine (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {i : Nat} (hi : i < 8) :
    MineF σ0 S m0 (Xa m0 st np up ups fp) (claimOnceSlot.1 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hoff, hown, -⟩, hap⟩ := slot_regions h
  exact mineF_of_region (apre_rt h) (apre_vtable h).1.1 hoff hown (fun j hj ⟨x, hx, hin⟩ =>
    not_inRange_of_apart hoff.1 (aRs_off h (mem_aRs_of_tail hx)).1.1
      (apart_symm (hap x (mem_aRs_of_tail hx))) hj hin) hi

/-- The pairwise facts of `aRs`: the rows apart from the builder's regions, the builder apart from its
buffers. -/
theorem aRs_pw (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    (∀ x ∈ builderRegions (reg m0 .rdi) np up ups fp st, Apart (reg m0 .rdx) (8 * xs.length) x.1 x.2) ∧
      ∀ x ∈ (builderRegions (reg m0 .rdi) np up ups fp st).tail, Apart (reg m0 .rdi) builderBytes x.1 x.2 := by
  have hpw := (List.pairwise_append.mp (apre_regions h).2).1
  simp only [aRs, builderRegions, List.cons_append, List.pairwise_cons] at hpw
  simp only [builderRegions, List.cons_append, List.tail_cons]
  exact ⟨hpw.1, hpw.2.1⟩

/-- A region of `aRs` apart from the builder's buffers is the function's to read. -/
theorem amine (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {r : BitVec 64 × Nat}
    (hr : r ∈ aRs m0 st np up ups fp xs) (hmap : Mapped m0.dmem r.1 r.2)
    (hap : ∀ x ∈ (builderRegions (reg m0 .rdi) np up ups fp st).tail, Apart r.1 r.2 x.1 x.2) {i : Nat}
    (hi : i < r.2) : MineF σ0 S m0 (Xa m0 st np up ups fp) (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hoff, hown⟩ := aRs_off h hr
  exact mineF_of_region (apre_rt h) hmap hoff hown (fun j hj ⟨x, hx, hin⟩ =>
    not_inRange_of_apart hoff.1 (aRs_off h (mem_aRs_of_tail hx)).1.1 (hap x hx) hj hin) hi

/-- A byte of the builder is not one of the nodes or the counters. -/
theorem xn_not_builder (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {i : Nat} (hi : i < 328) :
    ¬Xn m0 st np up ups (reg m0 .rdi + BitVec.ofNat 64 i) := by
  rintro ⟨r, hr, hin⟩
  have hr' := mem_tail_of_none (fp := fp) hr
  have hnr := (aRs_off h (mem_aRs_of_tail (xs := xs) hr')).1.1
  have hnp := (aRs_off h (r := (reg m0 .rdi, builderBytes)) (List.mem_cons_of_mem _ List.mem_cons_self)).1.1
  exact not_inRange_of_apart hnp hnr ((aRs_pw h).2 r hr') hi hin

/-- The builder's bytes are the function's to read. -/
theorem p_mine (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {i : Nat} (hi : i < 328) :
    MineF σ0 S m0 (Xa m0 st np up ups fp) (reg m0 .rdi + BitVec.ofNat 64 i) :=
  amine h (r := (reg m0 .rdi, builderBytes)) (List.mem_cons_of_mem _ List.mem_cons_self) (apre_pmap h)
    (aRs_pw h).2 hi

/-- The bytes of a word of the builder. -/
theorem p_mine8 (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {o : Nat} (ho : o + 8 ≤ 328) :
    ∀ i < 8, MineF σ0 S m0 (Xa m0 st np up ups fp) (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
  fun i hi => by rw [addr_add]; exact p_mine h (by omega)

/-- A byte of the nodes or the counters is not the runtime's at the entry. -/
theorem xn_not_own (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {a : BitVec 64}
    (ha : Xn m0 st np up ups a) : ¬σ0.own a := by
  obtain ⟨r, hr, hin⟩ := ha
  have he : a = off r.1 (a - r.1).toNat := by
    simp only [off, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  rw [he]
  exact (aRs_off h (mem_aRs_of_tail (xs := xs) (mem_tail_of_none hr))).2 _ hin

/-- A byte of the nodes or the counters is none of the runtime's GOT slots. -/
theorem xn_not_got (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {l : Label}
    (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) : ¬Xn m0 st np up ups (gotAddr l + BitVec.ofNat 64 i) := by
  rintro ⟨r, hr, hin⟩
  exact ((apre_regions h).1 r (List.mem_append_left _
    (mem_aRs_of_tail (xs := xs) (mem_tail_of_none (fp := fp) hr)))).2.2 l hl i hi hin

/-- A byte of the flags `fp` is not one of the nodes or the counters. -/
theorem xn_not_fp (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {f : BitVec 64} {n i : Nat}
    (hf : fp = some (f, n)) (hi : i < n) : ¬Xn m0 st np up ups (off f i) := by
  subst hf
  rintro ⟨r, hr, hin⟩
  have hpw : List.Pairwise (fun r r' => Apart r.1 r.2 r'.1 r'.2)
      (((reg m0 .rdx, 8 * xs.length) :: (reg m0 .rdi, builderBytes) ::
        (np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)) :: (up, 16 * ups.length) ::
        (List.range ups.length).map fun j ↦ (ups.getD j 0, 8 * unitCount st j)) ++ [(f, n)]) := by
    have := (List.pairwise_append.mp (apre_regions h).2).1
    simpa only [aRs, builderRegions, List.cons_append, Option.toList_some] using this
  have hr' := hr
  simp only [builderRegions, List.tail_cons, Option.toList_none, List.append_nil, List.mem_cons] at hr'
  have hap := (List.pairwise_append.mp hpw).2.2 r (by simp only [List.mem_cons]; tauto) (f, n)
    List.mem_cons_self
  have hnf := (aRs_off h (r := (f, n)) (by simp [aRs, builderRegions])).1.1
  exact not_inRange_of_apart hnf (aRs_off h (mem_aRs_of_tail (xs := xs) (mem_tail_of_none hr))).1.1
    (apart_symm hap) hi hin

/-- **A flag is none of the nodes and the counters** that were data memory: the flags are `fp`'s, or fresh. -/
theorem xn_not_flag (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {σ : RtState} {d : MachineData}
    {fl : BitVec 64 × Nat} (hnone : fp = none → Fresh S σ0 σ m0 d fl.1 fl.2) (hsome : ∀ f, fp = some f → fl = f)
    {a : BitVec 64} (ha : Xn m0 st np up ups a) (hm0 : (m0.dmem.get? a).isSome) {i : Nat} (hi : i < fl.2) :
    a ≠ off fl.1 i := by
  rintro rfl
  rcases hfp : fp with _ | ⟨f0, n0⟩
  · rcases ((hnone hfp).1.2.2 _ hi).1 with h0 | h0 | h0
    · exact xn_not_own h ha h0
    · rw [Option.isNone_iff_eq_none.mp h0] at hm0; cases hm0
    · exact h0
  · obtain rfl := hsome _ hfp
    exact xn_not_fp h hfp hi ha

/-- A GOT slot of the runtime's is the function's to read. -/
theorem got_mine (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {l : Label}
    (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    MineF σ0 S m0 (Xa m0 st np up ups fp) (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hgot, hown⟩ := ProverAsm.Bus.X64.gotAt_of_regions (syms := [l]) (apre_rt h) (apre_regions h)
    (List.singleton_sublist.mpr hl)
  have hl' : l ∈ [l] := List.mem_singleton_self _
  obtain ⟨-, hnw, hap, hareas⟩ := hgot.1 l hl'
  exact mineF_of_region (apre_rt h) (GotAt.mapped hgot hl') ⟨hnw, hap⟩ (hown l hl')
    (fun j hj ⟨x, hx, hin⟩ => not_inRange_of_apart hnw (aRs_off h (mem_aRs_of_tail hx)).1.1
      (hareas x (List.mem_filter.mpr ⟨List.mem_append_left _ (mem_aRs_of_tail hx),
        decide_eq_true (Nat.lt_of_le_of_lt (Nat.zero_le _) hin)⟩)) hj hin) hi

end

end

end

end ProverAsm.Commit.X64.Absorb
