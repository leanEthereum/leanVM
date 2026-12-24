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

/-- **`AbsorbPre` but the counters' `Stage`** (`FlagsAtW` for `FlagsAt`), and of its buffers' liveness only the
bound it gives the nodes' buffer (`NodesBound`): what `absorb`'s run to its call of `complete` needs, which holds
also while other claims are mid-block, from memory that represents the model (no claim of the job's heap keeps the
builder's buffers live). -/
def AbsorbPreW [Kraken.Labels] (rt : Runtime) (S lanes : Nat) (σ : RtState) (st : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K)
    (m : MachineData) : Prop :=
  let rs := (reg m .rdx, 8 * xs.length) :: builderRegions (reg m .rdi) np up ups fp st
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    BuilderAt m.dmem (reg m .rdi) lanes st np up ups fp ∧ Mapped m.dmem (reg m .rdi) builderBytes ∧
    FlagsAtW m.dmem st fp done ∧ LeafOk st.leaves ∧ NodesBound st ∧
    (reg m .rsi).toNat = first ∧ first ≤ st.numLeaves ∧ (reg m .rcx).toNat = xs.length ∧
    KsAt m.dmem (reg m .rdx) xs ∧
    8 * xs.length < 2 ^ 63 ∧
    ProverAsm.Statement.TablesAt m S absorbTables ∧ ClaimOnceVtableAt m.dmem ∧
    Regions σ m S (rs ++ ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot])

theorem AbsorbPre.weak [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ : RtState} {st : Builder}
    {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
    {first : Nat} {xs : List K} {m : MachineData} (h : AbsorbPre rt S lanes σ st np up ups fp done first xs m) :
    AbsorbPreW rt S lanes σ st np up ups fp done first xs m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hlive, h9, h10, h11, h12, h13, h14, h15, h16, -⟩ := h
  refine ⟨h1, h2, h3, h4, h5, FlagsAt.weak h6, h7, ?_, h9, h10, h11, h12, h13, h14, h15, h16⟩
  -- the nodes' buffer is a live heap block, below `2^63` bytes (`LiveMapped`)
  unfold NodesBound
  rcases Nat.eq_zero_or_pos (32 * ((2 * st.numLeaves) >>> st.cut - 1)) with h0 | hpos
  · rw [h0]; decide
  · exact (h1.2.2.1.2.2 _ (hlive (np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)) (by simp [builderRegions])
      hpos)).2.2.2.1

/-- The builder's buffers (its regions but itself), which `absorb`'s callees write. -/
abbrev Xa (m : MachineData) (st : Builder) (np up : BitVec 64) (ups : List (BitVec 64))
    (fp : Option (BitVec 64 × Nat)) : BitVec 64 → Prop :=
  InRegions (builderRegions (reg m .rdi) np up ups fp st).tail

/-- **A walk leaves the hole alone**: a byte that is not data memory in `d`, the walk's start, is not
data memory after it, since the walk writes only its regions, which are data memory (`Env.WFRo`). -/
theorem holeKept_of_match [Kraken.Labels] {env : Env} {Sy : SState} {d m : MachineData}
    (hm : Match env Sy m) (hwf : env.WFRo) (he : env.mem0 = d.dmem) : HoleKept d m := by
  intro a _ ha
  rw [← he] at ha
  by_cases hin : ∃ (r : Nat) (b : BitVec 64) (sz : Nat), env.regions[r]? = some (b, sz) ∧
      b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + sz
  · obtain ⟨r, b, sz, hb, h1, h2⟩ := hin
    have hs := hwf.mapped r b sz hb (a.toNat - b.toNat) (by omega)
    rw [← Env.addr_in_ro hwf hb h1, Option.isNone_iff_eq_none.mp ha] at hs
    cases hs
  · rw [hm.outside a fun r b sz hb hc => hin ⟨r, b, sz, hb, hc⟩]
    exact ha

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
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem apre_regions (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    Regions σ0 m0 S (aRs m0 st np up ups fp xs ++ ProverAsm.Statement.tableRegions absorbTables) := by
  obtain ⟨h1, h2⟩ := apre_regionsV h
  have hs : (aRs m0 st np up ups fp xs ++ ProverAsm.Statement.tableRegions absorbTables).Sublist
      (aRs m0 st np up ups fp xs ++ ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot]) :=
    List.sublist_append_left _ _
  exact ⟨fun r hr => h1 r (hs.subset hr), h2.sublist hs⟩

theorem apre_nodes (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) : NodesBound st :=
  h.2.2.2.2.2.2.2.1

/-- **A block that fits, on the builder `absorb` is handed** (`MerkleFits` read through `BuilderAt`): `2^k` whole
rows, aligned, inside the tree, of the flags' blocks' size, whole leaf groups of a cut tree. -/
theorem fits_facts (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {k : Nat}
    (hfit : MerkleFits (reg m0 .rdi) k first xs.length m0.dmem) :
    8 * xs.length = 2 ^ k * st.leaves.rowBytes ∧ 2 ^ k ∣ first ∧ first + 2 ^ k ≤ st.numLeaves ∧
      (∀ f n, fp = some (f, n) → n = st.numLeaves / 2 ^ k) ∧ (st.cut ≠ 0 → st.cut ≤ k) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hfit
  obtain ⟨-, -, -, ⟨u8, -⟩, -, -, -, -, u312, u320, -, -, -, -, -, -, -, hfp⟩ := apre_b h
  have w : ∀ {o v : Nat}, UsizeAt m0.dmem (off (reg m0 .rdi) o) v →
      wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 = v :=
    fun hu => (ProverAsm.Bus.X64.wordAt_of_usizeAt hu).2
  have eL : mbLeaves (reg m0 .rdi) m0.dmem = st.numLeaves := w u312
  rw [show mbRows (reg m0 .rdi) m0.dmem = st.leaves.rowBytes from w u8] at h1
  rw [eL] at h3 h4
  rw [show mbCutW (reg m0 .rdi) m0.dmem = st.cut from w u320] at h5
  refine ⟨h1, h2, h3, fun f n hf => ?_, h5⟩
  subst hf
  obtain ⟨hw304, -, u296, -⟩ := hfp
  rw [← h4 hw304.2]
  exact (w u296).symm

/-- The block's rows `n = 8 · len / row` are `2^k` for a block that fits. -/
theorem fits_rows (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {k : Nat}
    (hfit : MerkleFits (reg m0 .rdi) k first xs.length m0.dmem) :
    8 * xs.length / st.leaves.rowBytes = 2 ^ k := by
  rw [(fits_facts h hfit).1, Nat.mul_div_cancel _ (apre_leaf h).1]

omit [Kraken.Labels] in
/-- `2^k` is whole chunks of `min(2^k, 256)`. -/
theorem pow_mod_chunk (k : Nat) : 2 ^ k % min (2 ^ k) 256 = 0 := by
  rcases Nat.lt_or_ge 8 k with hk | hk
  · rw [Nat.min_eq_right (by calc 256 = 2 ^ 8 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk.le)]
    exact Nat.mod_eq_zero_of_dvd (show 2 ^ 8 ∣ 2 ^ k from Nat.pow_dvd_pow 2 hk.le)
  · rw [Nat.min_eq_left (by calc 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hk
      _ = 256 := rfl), Nat.mod_self]

/-- **A block not done is clear in the flags** `absorb` is handed: `MerkleDone` read through `BuilderAt` and
`FlagsAtW`, for a block that fits (`fits_facts`). -/
theorem done_of_fits (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {k : Nat}
    (hfit : MerkleFits (reg m0 .rdi) k first xs.length m0.dmem)
    (hnd : ¬ MerkleDone (reg m0 .rdi) m0.dmem first) : done (first >>> k) = false := by
  obtain ⟨-, -, h3, h4, -⟩ := fits_facts h hfit
  obtain ⟨-, hF⟩ := apre_flags h
  obtain ⟨-, ⟨K, hK, -⟩, -, -, -, -, -, -, u312, -, -, -, -, -, -, -, -, hfp⟩ := apre_b h
  rw [Nat.shiftRight_eq_div_pow]
  match fp, hF, hfp, h4 with
  | none, hF, _, _ => exact hF _
  | some (f, n), ⟨_, _, _, hbytes, _⟩, ⟨hw304, u288, u296, _⟩, h4 =>
    have hn : n = st.numLeaves / 2 ^ k := h4 f n rfl
    have hkK : k ≤ K := by
      by_contra hc
      have : 2 ^ K < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    have hNk : st.numLeaves = 2 ^ (K - k) * 2 ^ k := by rw [hK, ← Nat.pow_add, Nat.sub_add_cancel hkK]
    have hidx : first / 2 ^ k < n := by
      rw [hn, hNk, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by rw [← hNk]; have := Nat.two_pow_pos k; omega)
    cases hd : done (first / 2 ^ k)
    · rfl
    · refine absurd ⟨hw304.2, ?_⟩ hnd
      have eL : mbLeaves (reg m0 .rdi) m0.dmem = st.numLeaves := (ProverAsm.Bus.X64.wordAt_of_usizeAt u312).2
      have eN : flagsLen (reg m0 .rdi) m0.dmem = n := (ProverAsm.Bus.X64.wordAt_of_usizeAt u296).2
      have eF : flagsPtr (reg m0 .rdi) m0.dmem = f := by
        have e : wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 mbFlagsPtr) 8 = f.toNat :=
          (ProverAsm.Bus.X64.wordAt_of_usizeAt u288).2
        unfold flagsPtr
        rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have eI : flagIndex (reg m0 .rdi) m0.dmem first = first / 2 ^ k := by
        unfold flagIndex
        rw [eL, eN, hn, hNk, Nat.mul_div_cancel _ (Nat.two_pow_pos k),
          Nat.mul_div_cancel_left _ (Nat.two_pow_pos (K - k))]
      rw [eI, eN, eF]
      refine ⟨hidx, ?_⟩
      have hb := hbytes _ hidx
      rw [hd] at hb
      simp only [off] at hb
      rw [hb]
      decide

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

/-- `absorb`'s contract's block: it fits and is not done (`AbsorbPre`'s last clause). -/
theorem AbsorbPre.fits {rt : Runtime} {S lanes : Nat} {σ : RtState} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
    {m : MachineData} [Kraken.Labels] (h : AbsorbPre rt S lanes σ st np up ups fp done first xs m) :
    ∃ k, MerkleFits (reg m .rdi) k first xs.length m.dmem ∧ ¬ MerkleDone (reg m .rdi) m.dmem first :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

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
