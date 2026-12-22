module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.InsCuts
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.InsertMath
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Calloc

/-!
# `insertion_sort_shift_left`: the memory its cuts share

The function's frame is 48 bytes below its return address (five pushes and the return slot of the
`panic_bounds_check` it may call); its outer memory `Out` the stack below. The slice it sorts is its
heap part (`Hs`): the bytes it writes, besides the frame. Its regions beyond the frame and the
closure are words of the slice or of `sizes` (`InArea`), each found apart from the rest
(`fresh_ins`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

/-- `insertion_sort_shift_left`'s precondition (`InsertionSpec`'s). -/
abbrev Pre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sizes xs : List Nat)
    (sp : BitVec 64) (m : MachineData) : Prop :=
  SortPre rt S σ (fun d e ↦ SizesRefAt d e sp sizes) 16 sizes xs sp m ∧ 2 ≤ xs.length

/-- The outer memory: the stack below the frame. -/
def Out (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) a

/-- The heap part: the slice. -/
def Hs (m0 : MachineData) (n : Nat) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a => InRange (reg m0 .rdi) (8 * n) a

/-- The areas whose words are regions: the slice and `sizes`. -/
def areas (sp : BitVec 64) (sizes xs : List Nat) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m0 .rdi, 8 * xs.length), (sp, 8 * sizes.length)]

/-- `n` bytes at `b`, inside an area. -/
def InArea (sp : BitVec 64) (sizes xs : List Nat) (m0 : MachineData) (b : BitVec 64) (n : Nat) :
    Prop :=
  ∃ x ∈ areas sp sizes xs m0, ∃ o, o + n ≤ x.2 ∧ b = x.1 + BitVec.ofNat 64 o

theorem addW (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low, ext]

theorem mulW (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply, low, ext]

theorem mul8_ofNat' {x : Nat} (h : 8 * x < 2 ^ 64) :
    BitVec.ofNat 64 x * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem ultW (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp [CmpOp.apply, low, BitVec.ult]

theorem eqW' (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by
  simp [CmpOp.apply, low]

/-- A `usize`'s value as a word. -/
theorem ofNat_toNat_of {x : BitVec 64} {v : Nat} (h : v < 2 ^ 64) (hx : x = BitVec.ofNat 64 v) :
    x.toNat = v := by
  rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- A list's first element alone is sorted. -/
theorem pairwise_take_one {α : Type} {R : α → α → Prop} (l : List α) : (l.take 1).Pairwise R := by
  have hl : (l.take 1).length ≤ 1 := by simp
  generalize l.take 1 = l' at hl
  match l', hl with
  | [], _ => exact List.Pairwise.nil
  | [_], _ => exact List.pairwise_singleton _ _

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {sizes xs : List Nat} {sp : BitVec 64}
  {m0 : MachineData}

/-- The precondition, unpacked. -/
theorem pre_parts (hpre : Pre rt S σ sizes xs sp m0) :
    RtPre rt S σ m0 ∧ UsizesAt m0.dmem (reg m0 .rdi) xs ∧ (reg m0 .rsi).toNat = xs.length ∧
      (∀ x ∈ xs, x < sizes.length) ∧ SizesRefAt m0.dmem (reg m0 .rdx) sp sizes ∧
      UsizesAt m0.dmem sp sizes ∧
      Regions σ m0 S [(reg m0 .rdi, 8 * xs.length), (sp, 8 * sizes.length), (reg m0 .rdx, 16)] ∧
      m0.df = false ∧ 2 ≤ xs.length := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h9⟩, h10⟩ := hpre
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h9, h10⟩

/-- The stack's bounds. -/
theorem stack_bounds (hpre : Pre rt S σ sizes xs sp m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨(pre_parts hpre).1.1.1, (pre_parts hpre).1.1.2.1⟩

/-- The three areas: off the stack, none the runtime's; pairwise apart. -/
theorem area_facts (hpre : Pre rt S σ sizes xs sp m0) :
    (∀ x ∈ [(reg m0 .rdi, 8 * xs.length), (sp, 8 * sizes.length), (reg m0 .rdx, 16)],
      OffStack m0 S x.1 x.2 ∧ ∀ i < x.2, ¬σ.own (off x.1 i)) ∧
    Apart (reg m0 .rdi) (8 * xs.length) sp (8 * sizes.length) ∧
    Apart (reg m0 .rdi) (8 * xs.length) (reg m0 .rdx) 16 ∧
    Apart sp (8 * sizes.length) (reg m0 .rdx) 16 := by
  obtain ⟨-, -, -, -, -, -, ⟨h1, h2⟩, -⟩ := pre_parts hpre
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at h2
  exact ⟨fun x hx => ⟨(h1 x hx).1, (h1 x hx).2.1⟩, h2.1.1, h2.1.2, h2.2.1⟩

/-- An area's bytes are data memory at the entry. -/
theorem area_mapped (hpre : Pre rt S σ sizes xs sp m0) {x : BitVec 64 × Nat}
    (hx : x ∈ areas sp sizes xs m0) : Mapped m0.dmem x.1 x.2 := by
  obtain ⟨-, hxs, -, -, -, hsz, -⟩ := pre_parts hpre
  simp only [areas, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact StackOffsets.usizes_mapped hxs
  · exact StackOffsets.usizes_mapped hsz

/-- An area's facts. -/
theorem area_off (hpre : Pre rt S σ sizes xs sp m0) {x : BitVec 64 × Nat}
    (hx : x ∈ areas sp sizes xs m0) : OffStack m0 S x.1 x.2 ∧ ∀ i < x.2, ¬σ.own (off x.1 i) :=
  (area_facts hpre).1 x (by simp only [areas, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
                            rcases hx with h | h <;> simp [h])

/-- An area apart from the closure. -/
theorem area_apart_closure (hpre : Pre rt S σ sizes xs sp m0) {x : BitVec 64 × Nat}
    (hx : x ∈ areas sp sizes xs m0) : Apart x.1 x.2 (reg m0 .rdx) 16 := by
  obtain ⟨-, -, h2, h3⟩ := area_facts hpre
  simp only [areas, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact h2
  · exact h3

/-- **The regions beyond the frame and the closure are new at an edge**: words of an area,
apart from the frame and the closure, and from each other unless both read-only. -/
theorem fresh_ins (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S) {B : Cut2}
    {g' : Nat → BitVec 64} {d : MachineData} (hk : Kept m0.dmem d.dmem)
    (h0 : (B.regions g')[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56))
    (h1 : (B.regions g')[1]? = some (reg m0 .rdx, 16)) (hborn : B.born = [])
    (hx : ∀ r b n, 2 ≤ r → (B.regions g')[r]? = some (b, n) → 0 < n ∧ InArea sp sizes xs m0 b n)
    (hro : ∀ r r2 b n b2 n2, 2 ≤ r → 2 ≤ r2 → r ≠ r2 → (B.regions g')[r]? = some (b, n) →
      (B.regions g')[r2]? = some (b2, n2) → r ∈ B.ro ∧ r2 ∈ B.ro) :
    Fresh2 m0 d (Out S m0) B g' 2 := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  intro r hr b n hb
  obtain ⟨hn, x, hxm, o, ho, rfl⟩ := hx r b n hr hb
  obtain ⟨⟨hnw, hapS⟩, -⟩ := area_off hpre hxm
  have hmapx := area_mapped hpre hxm
  unfold NoWrap at hnw
  unfold Apart at hapS
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hapS
  have hb' : (x.1 + BitVec.ofNat 64 o).toNat = x.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨fun i hi => hk _ (by rw [addr_add]; exact hmapx _ (by omega)),
    by unfold NoWrap; rw [hb']; omega, fun r2 b2 n2 hne hb2 hro' => ?_, fun _ i hi hout => ?_,
    fun h => by rw [hborn] at h; cases h⟩
  · by_cases h2 : 2 ≤ r2
    · obtain ⟨hr1, hr2⟩ := hro r r2 _ _ b2 n2 hr h2 (Ne.symm hne) hb hb2
      exact absurd hro' (by simp [hr1, hr2])
    · have : r2 = 0 ∨ r2 = 1 := by omega
      rcases this with rfl | rfl
      · rw [h0, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        unfold Apart
        rw [hb', ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
        omega
      · rw [h1, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        have := area_apart_closure hpre hxm
        unfold Apart at this ⊢
        rw [hb']
        omega
  · unfold Out at hout
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0, addr_add,
      toNat_add_ofNat _ _ (by omega)] at hout
    omega

/-- The closure's bytes are data memory at the entry. -/
theorem closure_mapped (hpre : Pre rt S σ sizes xs sp m0) : Mapped m0.dmem (reg m0 .rdx) 16 := by
  obtain ⟨-, -, -, -, ⟨h1, h2, -⟩, -⟩ := pre_parts hpre
  intro i hi
  by_cases h8 : i < 8
  · rw [ProverAsm.Bus.X64.bytes_of_usizeAt h1 i h8]; rfl
  · have := ProverAsm.Bus.X64.bytes_of_usizeAt h2 (i - 8) (by omega)
    rw [off, addr_add, show 8 + (i - 8) = i by omega] at this
    rw [this]; rfl

/-- A frame byte: on the stack, not the runtime's. -/
theorem frame_not_own (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 48 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : ¬σ.own a := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  refine (pre_parts hpre).1.2.2.2.1 a ?_
  unfold scratchRet
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
  omega

/-- A slice byte is not the runtime's. -/
theorem slice_not_own (hpre : Pre rt S σ sizes xs sp m0) {i : Nat} (hi : i < 8 * xs.length) :
    ¬σ.own (reg m0 .rdi + BitVec.ofNat 64 i) :=
  ((area_facts hpre).1 (reg m0 .rdi, 8 * xs.length) (by simp)).2 i hi

/-- The slice does not wrap. -/
theorem slice_nw (hpre : Pre rt S σ sizes xs sp m0) : NoWrap (reg m0 .rdi) (8 * xs.length) :=
  ((area_facts hpre).1 (reg m0 .rdi, 8 * xs.length) (by simp)).1.1

variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- The frame's base. -/
theorem base17 (hA : At2 k m0 48 (Out S m0) (Hs m0 xs.length) c P g st) :
    g 17 = rspOf m0 - BitVec.ofNat 64 48 := by
  rw [← hA.fixed.base, BitVec.add_sub_cancel]

/-- **`sizes` and the closure are as at the entry.** -/
theorem other_kept (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Out S m0) (Hs m0 xs.length) c P g st) (hrs0 : c.rs[0]? = some (17, 56))
    (hd : c.dirty = [(0, 0, 48)]) {x : BitVec 64 × Nat}
    (hx : x = (sp, 8 * sizes.length) ∨ x = (reg m0 .rdx, 16)) {i : Nat} (hi : i < x.2) :
    st.data.dmem.get? (x.1 + BitVec.ofNat 64 i) = m0.dmem.get? (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  obtain ⟨hall, h12, h13, -⟩ := area_facts hpre
  have hxm : x ∈ [(reg m0 .rdi, 8 * xs.length), (sp, 8 * sizes.length), (reg m0 .rdx, 16)] := by
    rcases hx with rfl | rfl <;> simp
  obtain ⟨⟨hnw, hap⟩, -⟩ := hall x hxm
  have hapv : Apart (reg m0 .rdi) (8 * xs.length) x.1 x.2 := by rcases hx with rfl | rfl <;> assumption
  have hnwv := slice_nw hpre
  unfold NoWrap at hnw hnwv
  unfold Apart at hap hapv
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hap
  have ha : (x.1 + BitVec.ofNat 64 i).toNat = x.1.toNat + i := toNat_add_ofNat _ _ (by omega)
  refine hA.frame _ fun h => ?_
  rcases h with h | h | h | h
  · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    rw [hd, List.mem_singleton] at hq
    subst hq
    have hb' : (c.regions g)[0]? = some (b, sz) := hb
    rw [Cut.regions_get, hrs0] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [base17 hA, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at h1 h2
    simp only at h1 h2
    omega
  · unfold Hs at h
    rw [inRange_iff hnwv, ha] at h
    omega
  · unfold Out at h
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0, ha] at h
    omega
  · have hm : (m0.dmem.get? (x.1 + BitVec.ofNat 64 i)).isSome := by
      rcases hx with rfl | rfl
      · exact StackOffsets.usizes_mapped (pre_parts hpre).2.2.2.2.2.1 i hi
      · exact closure_mapped hpre i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm

/-- **The closure at a cut**: `sizes`' pointer and length. -/
theorem closure_at (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Out S m0) (Hs m0 xs.length) c P g st) (hrs0 : c.rs[0]? = some (17, 56))
    (hd : c.dirty = [(0, 0, 48)]) :
    UsizeAt st.data.dmem (reg m0 .rdx) sp.toNat ∧
      UsizeAt st.data.dmem (reg m0 .rdx + BitVec.ofNat 64 8) sizes.length := by
  obtain ⟨-, -, -, -, ⟨h1, h2, -⟩, -⟩ := pre_parts hpre
  refine ⟨ProverAsm.Bus.X64.UsizeAt.of_eq h1 fun i hi => ?_, ProverAsm.Bus.X64.UsizeAt.of_eq h2 fun i hi => ?_⟩
  · exact other_kept (x := (reg m0 .rdx, 16)) hpre hS hA hrs0 hd (.inr rfl) (by simp; omega)
  · rw [addr_add]
    exact other_kept (x := (reg m0 .rdx, 16)) hpre hS hA hrs0 hd (.inr rfl) (by simp; omega)

/-- A leaf's writes: region 0, within its 56 bytes. -/
def Fr (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ 56)

/-- **A byte of a frame range.** -/
theorem inLim_fr (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Out S m0) (Hs m0 xs.length) c P g st) (hrs0 : c.rs[0]? = some (17, 56))
    {lim : List (Nat × Nat × Nat)} (hl : Fr lim = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) lim a) :
    (rspOf m0).toNat - 48 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  simp only [Fr, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  obtain ⟨hq0, hq56⟩ := hl q hq
  rw [hq0, Cut.regions_get, hrs0] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [base17 hA, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at h1 h2
  exact ⟨by omega, by omega⟩

/-- A slice byte is off the frame. -/
theorem slice_off_frame (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S) {i : Nat}
    (hi : i < 8 * xs.length) :
    ¬((rspOf m0).toNat - 48 ≤ (reg m0 .rdi + BitVec.ofNat 64 i).toNat ∧
      (reg m0 .rdi + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat + 8) := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  obtain ⟨⟨hnw, hap⟩, -⟩ := (area_facts hpre).1 (reg m0 .rdi, 8 * xs.length) (by simp)
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hap
  rw [toNat_add_ofNat _ _ (by simp only at hnw; omega)]
  simp only at hnw hap
  omega

/-- **The runtime and the slice across a leaf** that writes the frame only. -/
theorem leaf_fr (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Out S m0) (Hs m0 xs.length) c P g st) (hrs0 : c.rs[0]? = some (17, 56))
    {st' : MachineState} {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : Fr lim = true)
    (hinv : rt.Inv σ st.data.dmem) {L : List Nat} (hL : L.length = xs.length)
    (hv : UsizesAt st.data.dmem (reg m0 .rdi) L) :
    rt.Inv σ st'.data.dmem ∧ UsizesAt st'.data.dmem (reg m0 .rdi) L := by
  have hso := hm.sameOutside_within hA.wf hw
  refine ⟨rt.inv_frame σ _ _ hinv fun a ho => hso a fun ha => ?_, UsizesAt.of_eq hv fun i hi =>
    hso _ fun ha => slice_off_frame hpre hS (by omega) (inLim_fr hpre hS hA hrs0 hl ha)⟩
  obtain ⟨h1, h2⟩ := inLim_fr hpre hS hA hrs0 hl ha
  exact frame_not_own hpre hS h1 h2 ho

/-- **`sizes` at a cut.** -/
theorem sizes_at (hpre : Pre rt S σ sizes xs sp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Out S m0) (Hs m0 xs.length) c P g st) (hrs0 : c.rs[0]? = some (17, 56))
    (hd : c.dirty = [(0, 0, 48)]) : UsizesAt st.data.dmem sp sizes :=
  UsizesAt.of_eq (pre_parts hpre).2.2.2.2.2.1 fun _ hi =>
    other_kept (x := (sp, 8 * sizes.length)) hpre hS hA hrs0 hd (.inl rfl) hi

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Ins
