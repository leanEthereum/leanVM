module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain.Cuts
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort.Facts

/-!
# `driftsort_main`: the memory its cuts share

The frame is the 4160 bytes below the return address. The function's outer memory `Out` is the
runtime's memory at the entry, the stack below the frame and the slice `v`, which `drift::sort`
writes. A byte it only reads (`Mine`: `sizes`, the closure, the captured `sizes`' pointer and length,
the GOT slots) is data memory at the entry, not the runtime's, not the stack's, not the slice's.

A callee entered 4160 bytes below the entry's RSP sees four kinds of bytes (`Kind`), pairwise apart:
the frame above its return slot, the function's own bytes, a block the function allocated, the
slice.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-- **`driftsort_main`'s precondition** (`DriftsortSpec`'s). -/
def Pre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sizes xs : List Nat) (sp c : BitVec 64)
    (m : MachineData) : Prop :=
  SortPre rt S σ (fun d e ↦ UsizeAt d e c.toNat ∧ SizesRefAt d c sp sizes) 8 sizes xs sp m ∧
    Regions σ m S [(c, 16), (reg m .rdi, 8 * xs.length), (sp, 8 * sizes.length), (reg m .rdx, 8)] ∧
    xs.Nodup ∧ 0 < xs.length ∧ (reg m .rdi).toNat + 8 * xs.length < 2 ^ 64

/-- The slice's bytes. -/
def InV (m0 : MachineData) (a : BitVec 64) : Prop := InRange (reg m0 .rdi) (8 * (reg m0 .rsi).toNat) a

/-- The function's outer memory: the runtime's at the entry, the stack below the frame, the slice. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 4160) a ∨ InV m0 a

/-- The heap part of the frame: none, the outer memory holds what the callees write. -/
def Hp : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- A byte the function only reads: data memory at the entry, not the runtime's, not the stack's,
not the slice's. -/
def Mine (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a ∧ ¬InV m0 a

/-- A byte of the frame above a callee's return slot. -/
def FrHi (m0 : MachineData) (a : BitVec 64) : Prop :=
  (rspOf m0).toNat - 4152 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8

/-- A byte of a block the function allocated, not the runtime's at `σ`. -/
def InBuf (σ0 : RtState) (m0 : MachineData) (σ : RtState) (a : BitVec 64) : Prop :=
  (σ0.own a ∨ Unm m0 a) ∧ ¬σ.own a

/-- The ranges of a leaf's writes in the frame: region 0, within its 4168 bytes. -/
def FrOnly (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ 4168)

/-- The four kinds of bytes a callee sees. -/
def Kind (σ0 : RtState) (S : Nat) (m0 : MachineData) (σ : RtState) (a : BitVec 64) : Nat → Prop
  | 0 => FrHi m0 a
  | 1 => Mine σ0 S m0 a
  | 2 => InBuf σ0 m0 σ a
  | _ => InV m0 a

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {sizes xs : List Nat} {sp c : BitVec 64}
  {m0 : MachineData}

theorem pre_rt (hpre : Pre rt S σ0 sizes xs sp c m0) : RtPre rt S σ0 m0 := hpre.1.1

theorem pre_n (hpre : Pre rt S σ0 sizes xs sp c m0) : (reg m0 .rsi).toNat = xs.length := hpre.1.2.2.1

theorem pre_regions (hpre : Pre rt S σ0 sizes xs sp c m0) :
    Regions σ0 m0 S [(c, 16), (reg m0 .rdi, 8 * xs.length), (sp, 8 * sizes.length), (reg m0 .rdx, 8)] :=
  hpre.2.1

/-- The stack's bounds at the entry. -/
theorem stack_facts (hpre : Pre rt S σ0 sizes xs sp c m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨(pre_rt hpre).1.1, (pre_rt hpre).1.2.1⟩

/-- The slice: `8 len` bytes off the stack, none the runtime's, ending below `2^64`. -/
theorem v_facts (hpre : Pre rt S σ0 sizes xs sp c m0) :
    OffStack m0 S (reg m0 .rdi) (8 * xs.length) ∧
      (∀ i < 8 * xs.length, ¬σ0.own (off (reg m0 .rdi) i)) ∧ GotApart (reg m0 .rdi) (8 * xs.length) :=
  (pre_regions hpre).1 _ (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl rfl)))

/-- A byte of the stack: data memory at the entry, not the runtime's. -/
theorem stack_ok (hpre : Pre rt S σ0 sizes xs sp c m0) {a : BitVec 64} (h : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine ⟨?_, (pre_rt hpre).2.2.2.1 a h⟩
  unfold scratchRet at h
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by rw [toNat_sub_ofNat hS0]; omega) (by rw [toNat_sub_ofNat hS0]; omega)
  exact (pre_rt hpre).1.2.2 i hi

/-- The slice's bytes, as numbers. -/
theorem inV_iff (hpre : Pre rt S σ0 sizes xs sp c m0) {a : BitVec 64} :
    InV m0 a ↔ (reg m0 .rdi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 8 * xs.length := by
  unfold InV
  rw [pre_n hpre, inRange_iff (by have := hpre.2.2.2.2; omega)]

/-- A byte of the slice: data memory at the entry, not the runtime's, not the stack's. -/
theorem v_ok (hpre : Pre rt S σ0 sizes xs sp c m0) {a : BitVec 64} (h : InV m0 a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨⟨hnw, hap⟩, hown, -⟩ := v_facts hpre
  rw [inV_iff hpre] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
  refine ⟨StackOffsets.usizes_mapped hpre.1.2.1 i hi, hown i hi, fun hs => ?_⟩
  unfold scratchRet at hs
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
    toNat_add_ofNat _ _ (by omega)] at hs
  rw [toNat_sub_ofNat hS0] at hap
  omega

/-- The frame's bytes, from 4160 below the entry's RSP to its return address, are the stack's. -/
theorem frame_stack (hpre : Pre rt S σ0 sizes xs sp c m0) (hS : 4160 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 4160 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- A frame byte: data memory at the entry, not the runtime's, not outer memory. -/
theorem frame_ok (hpre : Pre rt S σ0 sizes xs sp c m0) (hS : 4160 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 4160 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬Out σ0 S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hs := frame_stack hpre hS h1 h2
  obtain ⟨hm, ho⟩ := stack_ok hpre hs
  refine ⟨hm, ho, fun h => ?_⟩
  rcases h with h | h | h
  · exact ho h
  · rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at h
    omega
  · exact (v_ok hpre h).2.2 hs

/-- The outer memory is the runtime's, the scratch stack or the slice. -/
theorem out_cases (hpre : Pre rt S σ0 sizes xs sp c m0) {a : BitVec 64} (h : Out σ0 S m0 a) :
    σ0.own a ∨ scratch m0 S a ∨ InV m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine h.imp id (Or.imp_left fun h => ?_)
  unfold scratch
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega)] at h ⊢
  omega

omit [Host] in
theorem Mine.not_unm {a : BitVec 64} (h : Mine σ0 S m0 a) : ¬Unm m0 a := fun hu => by
  have := h.1; unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at this; cases this

theorem Mine.not_out (hpre : Pre rt S σ0 sizes xs sp c m0) {a : BitVec 64} (h : Mine σ0 S m0 a) :
    ¬Out σ0 S m0 a := fun ho => by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rcases out_cases hpre ho with h' | h' | h'
  · exact h.2.1 h'
  · refine h.2.2.1 ?_
    unfold scratch at h'; unfold scratchRet
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega)] at h' ⊢
    omega
  · exact h.2.2.2 h'

/-- A range at the entry, data memory, off the stack, none the runtime's, apart from the slice: the
function's own. -/
theorem mine_of_region (hpre : Pre rt S σ0 sizes xs sp c m0) {b : BitVec 64} {n : Nat}
    (hmap : Mapped m0.dmem b n) (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ0.own (off b i))
    (hv : Apart b n (reg m0 .rdi) (8 * xs.length)) {i : Nat} (hi : i < n) :
    Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hnw, hap⟩ := hoff
  unfold NoWrap at hnw
  unfold Apart at hap hv
  have ht : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
  refine ⟨hmap i hi, hown i hi, fun hs => ?_, fun h => ?_⟩
  · unfold scratchRet at hs
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0, ht] at hs
    rw [toNat_sub_ofNat hS0] at hap
    omega
  · rw [inV_iff hpre, ht] at h
    omega

/-- The precondition's regions but the slice are the function's own: `c`, `sizes`, the closure. -/
theorem rest_mine (hpre : Pre rt S σ0 sizes xs sp c m0) {x : BitVec 64 × Nat}
    (hx : x ∈ [(c, 16), (sp, 8 * sizes.length), (reg m0 .rdx, 8)]) (hmap : Mapped m0.dmem x.1 x.2)
    {i : Nat} (hi : i < x.2) : Mine σ0 S m0 (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hall, hpw⟩ := pre_regions hpre
  have hmem : x ∈ [(c, 16), (reg m0 .rdi, 8 * xs.length), (sp, 8 * sizes.length), (reg m0 .rdx, 8)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
  obtain ⟨hoff, hown, -⟩ := hall x hmem
  refine mine_of_region hpre hmap hoff hown ?_ hi
  obtain ⟨h1, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨h2, -⟩ := List.pairwise_cons.mp hpw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact h1 _ (List.mem_cons.mpr (.inl rfl))
  · have := h2 _ (List.mem_cons.mpr (.inl rfl)); unfold Apart at this ⊢; simp only at this ⊢; omega
  · have := h2 _ (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl rfl)))
    unfold Apart at this ⊢; simp only at this ⊢; omega

/-- The closure's word and the captured `sizes`' pointer and length, at the entry. -/
theorem clos_pre (hpre : Pre rt S σ0 sizes xs sp c m0) :
    UsizeAt m0.dmem (reg m0 .rdx) c.toNat ∧ SizesRefAt m0.dmem c sp sizes := hpre.1.2.2.2.2.1

/-- **The closure and `sizes` are the function's own.** -/
theorem clos_mine (hpre : Pre rt S σ0 sizes xs sp c m0) :
    (∀ i < 8, Mine σ0 S m0 (reg m0 .rdx + BitVec.ofNat 64 i)) ∧
      (∀ i < 16, Mine σ0 S m0 (c + BitVec.ofNat 64 i)) ∧
      ∀ i < 8 * sizes.length, Mine σ0 S m0 (sp + BitVec.ofNat 64 i) := by
  obtain ⟨he, hcs, hcl, hsz⟩ := clos_pre hpre
  refine ⟨fun i hi => rest_mine hpre (x := (reg m0 .rdx, 8)) (by simp) (fun j hj => ?_) hi,
    fun i hi => rest_mine hpre (x := (c, 16)) (by simp) (fun j hj => ?_) hi,
    fun i hi => rest_mine hpre (x := (sp, 8 * sizes.length)) (by simp) (StackOffsets.usizes_mapped hsz) hi⟩
  · rw [ProverAsm.Bus.X64.bytes_of_usizeAt he j hj]; rfl
  · rcases Nat.lt_or_ge j 8 with h | h
    · rw [ProverAsm.Bus.X64.bytes_of_usizeAt hcs j h]; rfl
    · have := ProverAsm.Bus.X64.bytes_of_usizeAt hcl (j - 8) (by simp only at hj; omega)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega] at this
      rw [this]; rfl

/-- **A GOT slot of the runtime is the function's own.** -/
theorem got_mine (hpre : Pre rt S σ0 sizes xs sp c m0) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat}
    (hi : i < 8) : Mine σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  have hrt := pre_rt hpre
  refine ⟨(hrt.2.2.2.2.1.1 l hl).1.1 i hi, (hrt.2.2.2.2.1.1 l hl).2.2 i hi, hrt.2.2.2.2.2 l hl i hi,
    fun h => (v_facts hpre).2.2 l hl i hi ?_⟩
  unfold InV at h; rwa [pre_n hpre] at h

/-! ## The kinds of bytes a callee sees -/

/-- **Bytes of different kinds differ.** -/
theorem kind_disj (hpre : Pre rt S σ0 sizes xs sp c m0) (hS : 4160 ≤ S) {σ : RtState}
    {p q : Nat} (hpq : p ≠ q) (hp : p < 4) (hq : q < 4) (a : BitVec 64)
    (h1 : Kind σ0 S m0 σ a p) (h2 : Kind σ0 S m0 σ a q) : False := by
  have fr_ok : FrHi m0 a → (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬Out σ0 S m0 a := fun hf =>
    frame_ok hpre hS (by unfold FrHi at hf; omega) hf.2
  have fr_mine : FrHi m0 a → Mine σ0 S m0 a → False := fun hf hm =>
    hm.2.2.1 (frame_stack hpre hS (by unfold FrHi at hf; omega) hf.2)
  have fr_buf : FrHi m0 a → InBuf σ0 m0 σ a → False := fun hf hb => by
    obtain ⟨hm, ho, -⟩ := fr_ok hf
    rcases hb.1 with h | h
    · exact ho h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  have fr_v : FrHi m0 a → InV m0 a → False := fun hf hv =>
    (fr_ok hf).2.2 (.inr (.inr hv))
  have mine_buf : Mine σ0 S m0 a → InBuf σ0 m0 σ a → False := fun hm hb => by
    rcases hb.1 with h | h
    · exact hm.2.1 h
    · exact hm.not_unm h
  have mine_v : Mine σ0 S m0 a → InV m0 a → False := fun hm hv => hm.2.2.2 hv
  have buf_v : InBuf σ0 m0 σ a → InV m0 a → False := fun hb hv => by
    obtain ⟨hm, ho, -⟩ := v_ok hpre hv
    rcases hb.1 with h | h
    · exact ho h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq
    | exact fr_mine h1 h2 | exact fr_mine h2 h1 | exact fr_buf h1 h2 | exact fr_buf h2 h1
    | exact fr_v h1 h2 | exact fr_v h2 h1 | exact mine_buf h1 h2 | exact mine_buf h2 h1
    | exact mine_v h1 h2 | exact mine_v h2 h1 | exact buf_v h1 h2 | exact buf_v h2 h1

/-! ## The runtime along the function -/

/-- The runtime owns no byte the function only reads. -/
theorem mine_not_own {σ : RtState} {d : MachineData} (hrt : RtAt rt σ0 m0 σ d) {a : BitVec 64}
    (h : Mine σ0 S m0 a) : ¬σ.own a := fun ho =>
  (hrt.2.2 a ho).elim h.2.1 h.not_unm

/-- The runtime owns no frame byte. -/
theorem frame_not_own (hpre : Pre rt S σ0 sizes xs sp c m0) (hS : 4160 ≤ S) {σ : RtState}
    {d : MachineData} (hrt : RtAt rt σ0 m0 σ d) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 4160 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : ¬σ.own a :=
  fun ho => by
    obtain ⟨hm, hn, -⟩ := frame_ok hpre hS h1 h2
    rcases hrt.2.2 a ho with h | h
    · exact hn h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- The runtime owns no byte of the slice. -/
theorem v_not_own (hpre : Pre rt S σ0 sizes xs sp c m0) {σ : RtState} {d : MachineData}
    (hrt : RtAt rt σ0 m0 σ d) {a : BitVec 64} (h : InV m0 a) : ¬σ.own a := fun ho => by
  obtain ⟨hm, hn, -⟩ := v_ok hpre h
  rcases hrt.2.2 a ho with h | h
  · exact hn h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-! ## The cuts -/

variable {k : Nat} {cc : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- The frame's base. -/
theorem base17 (hA : At2 k m0 4160 (Out σ0 S m0) Hp cc P g st (rtRel σ0.own)) :
    g 17 = rspOf m0 - BitVec.ofNat 64 4160 := by
  rw [← hA.fixed.base]; bv_omega

/-- **A byte of a range of the frame's region** (region 0, 4168 bytes). -/
theorem inLim_frame (hpre : Pre rt S σ0 sizes xs sp c m0) (hS : 4160 ≤ S)
    (hA : At2 k m0 4160 (Out σ0 S m0) Hp cc P g st (rtRel σ0.own)) (hrs0 : cc.rs[0]? = some (17, 4168))
    {lim : List (Nat × Nat × Nat)} (hl : FrOnly lim = true) {d : MachineData}
    {a : BitVec 64} (h : InLim (cc.envAt k g d) lim a) :
    (rspOf m0).toNat - 4160 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (cc.regions g)[q.1]? = some (b, sz) := hb
  simp only [FrOnly, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hl
  obtain ⟨hq0, hq88⟩ := hl q hq
  rw [hq0, Cut.regions_get, hrs0] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [base17 hA, toNat_sub_ofNat (by omega)] at h1 h2
  exact ⟨by omega, by omega⟩

/-- A cut whose frame is its first region and whose dirty ranges are in it. -/
def FrCut (cc : Cut2) : Prop :=
  cc.rs[0]? = some (17, 4168) ∧ FrOnly cc.dirty = true ∧ cc.born = []

/-- **A byte the function only reads is as at the entry**, at a cut. -/
theorem mine_kept (hpre : Pre rt S σ0 sizes xs sp c m0) (hS : 4160 ≤ S)
    (hA : At2 k m0 4160 (Out σ0 S m0) Hp cc P g st (rtRel σ0.own)) (hc : FrCut cc) {a : BitVec 64}
    (ha : Mine σ0 S m0 a) : st.data.dmem.get? a = m0.dmem.get? a := by
  refine hA.frame a fun h => ?_
  rcases h with h | h | h | h
  · obtain ⟨h1, h2⟩ := inLim_frame hpre hS hA hc.1 hc.2.1 h
    exact ha.2.2.1 (frame_stack hpre hS h1 h2)
  · exact h
  · exact ha.not_out hpre h
  · exact ha.not_unm h

/-- **A byte the function only reads is kept by a leaf** that writes the frame only. -/
theorem mine_leaf (hpre : Pre rt S σ0 sizes xs sp c m0) (hS : 4160 ≤ S)
    (hA : At2 k m0 4160 (Out σ0 S m0) Hp cc P g st (rtRel σ0.own)) (hc : FrCut cc) {st' : MachineState}
    {Sy : SState} (hm : Match (cc.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : FrOnly lim = true) {a : BitVec 64}
    (ha : Mine σ0 S m0 a) : st'.data.dmem.get? a = m0.dmem.get? a :=
  (hm.sameOutside_within hA.wf hw a fun h => by
    obtain ⟨h1, h2⟩ := inLim_frame hpre hS hA hc.1 hl h
    exact ha.2.2.1 (frame_stack hpre hS h1 h2)).trans (mine_kept hpre hS hA hc ha)

/-- **A byte of the slice is kept by a leaf** that writes the frame only. -/
theorem v_leaf (hpre : Pre rt S σ0 sizes xs sp c m0) (hS : 4160 ≤ S)
    (hA : At2 k m0 4160 (Out σ0 S m0) Hp cc P g st (rtRel σ0.own)) (hrs0 : cc.rs[0]? = some (17, 4168))
    {st' : MachineState} {Sy : SState} (hm : Match (cc.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : FrOnly lim = true) {ys : List Nat} (hlen : ys.length = xs.length)
    (hv : UsizesAt st.data.dmem (reg m0 .rdi) ys) : UsizesAt st'.data.dmem (reg m0 .rdi) ys := by
  have hend := hpre.2.2.2.2
  refine UsizesAt.of_eq hv fun i hi => hm.sameOutside_within hA.wf hw _ fun h => ?_
  obtain ⟨h1, h2⟩ := inLim_frame hpre hS hA hrs0 hl h
  refine (v_ok hpre ((inV_iff hpre).mpr ?_)).2.2 (frame_stack hpre hS h1 h2)
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The runtime across a leaf** that writes the frame only. -/
theorem rtAt_leaf (hpre : Pre rt S σ0 sizes xs sp c m0) (hS : 4160 ≤ S)
    (hA : At2 k m0 4160 (Out σ0 S m0) Hp cc P g st (rtRel σ0.own)) (hrs0 : cc.rs[0]? = some (17, 4168))
    {st' : MachineState} {Sy : SState} (hm : Match (cc.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : FrOnly lim = true) {σ : RtState} (hrt : RtAt rt σ0 m0 σ st.data) :
    RtAt rt σ0 m0 σ st'.data :=
  hrt.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) (fun a ha => by
    obtain ⟨h1, h2⟩ := inLim_frame hpre hS hA hrs0 hl ha
    exact frame_not_own hpre hS hrt h1 h2) fun l hl' i hi ha => by
    obtain ⟨h1, h2⟩ := inLim_frame hpre hS hA hrs0 hl ha
    exact (pre_rt hpre).2.2.2.2.2 l hl' i hi (frame_stack hpre hS h1 h2)

/-! ## The stack of a callee -/

variable {Sr : Nat}

/-- A callee's stack, entered 4160 bytes below the entry's RSP with `Sr` bytes, is the function's. -/
theorem callee_stack (hpre : Pre rt S σ0 sizes xs sp c m0) (hSr : Sr + 4160 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 4160) {a : BitVec 64} (ha : scratchRet d Sr a) :
    scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - 4152 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hF := toNat_sub_ofNat (x := rspOf m0) (n := 4160) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 4160 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 4160 - Sr :=
    by rw [toNat_sub_ofNat (by omega), hF]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- A callee's scratch stack: below the frame, the function's outer memory. -/
theorem callee_scratch (hpre : Pre rt S σ0 sizes xs sp c m0) (hSr : Sr + 4160 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 4160) {a : BitVec 64} (ha : scratch d Sr a) :
    Out σ0 S m0 a ∧ a.toNat < (rspOf m0).toNat - 4160 ∧ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hF := toNat_sub_ofNat (x := rspOf m0) (n := 4160) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 4160 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 4160 - Sr :=
    by rw [toNat_sub_ofNat (by omega), hF]
  rw [inRange_iff (by omega), h3] at ha
  refine ⟨.inr (.inl ?_), by omega, ?_⟩
  · rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega
  · unfold scratchRet
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega

/-- **A callee's runtime precondition**, entered 4160 bytes below the entry's RSP. -/
theorem callee_rtPre (hpre : Pre rt S σ0 sizes xs sp c m0) (hSr : Sr + 4160 ≤ S) {σ : RtState}
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 4160)
    (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) (hrt : RtAt rt σ0 m0 σ d) : RtPre rt Sr σ d := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hF := toNat_sub_ofNat (x := rspOf m0) (n := 4160) (by omega)
  refine ⟨⟨by rw [hd, hF]; omega, by rw [hd, hF]; omega, fun i hi => ?_⟩, hrt.1, hrt.2.1.1,
    fun a ha ho => ?_, hrt.got,
    fun l hl i hi h => (pre_rt hpre).2.2.2.2.2 l hl i hi (callee_stack hpre hSr hd h).1⟩
  · have hmap := (pre_rt hpre).1.2.2 (S - 4160 - Sr + i) (by omega)
    have hsc : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 4160 - Sr + i)) := by
      unfold scratchRet InRange
      have hcan : ∀ x y : BitVec 64, x + y - x = y := fun x y => by bv_omega
      rw [hcan, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show S - 4160 - Sr + i < 2 ^ 64 by omega)]
      omega
    have := hk.getRt (stack_ok hpre hsc).2 hmap
    have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 4160 - Sr + i) =
        rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [hd, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
        toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega), hF]; omega),
        toNat_sub_ofNat (by omega), hF]
      omega
    rwa [he] at this
  · obtain ⟨hs, -⟩ := callee_stack hpre hSr hd ha
    obtain ⟨hm, hn⟩ := stack_ok hpre hs
    rcases hrt.2.2 a ho with h | h
    · exact hn h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- **A callee's regions**: of one kind each, off its stack, none the runtime's. -/
theorem kind_offStack (hpre : Pre rt S σ0 sizes xs sp c m0) (hS : 4160 ≤ S) (hSr : Sr + 4160 ≤ S)
    {σ : RtState} {d : MachineData} (hrt : RtAt rt σ0 m0 σ d)
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 4160) {b : BitVec 64} {n p : Nat} (hp : p < 4)
    (hn : 0 < n) (hnw : NoWrap b n) (hk : ∀ i < n, Kind σ0 S m0 σ (b + BitVec.ofNat 64 i) p) :
    OffStack d Sr b n ∧ ∀ i < n, ¬σ.own (off b i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hF := toNat_sub_ofNat (x := rspOf m0) (n := 4160) (by omega)
  refine ⟨⟨hnw, ?_⟩, fun i hi ho => ?_⟩
  · have hsr : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 4160 - Sr := by
      rw [hrsp, toNat_sub_ofNat (by rw [hF]; omega), hF]
    refine StackOffsets.apart_of_disj (P := fun a => Kind σ0 S m0 σ a p)
      (Q := fun a => scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - 4152) hn
      (by omega) hk (fun i hi => ?_) fun a h1 h2 => ?_
    · have ht : (rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i).toNat =
          (rspOf m0).toNat - 4160 - Sr + i := by rw [toNat_add_ofNat _ _ (by omega), hsr]
      refine ⟨?_, by rw [ht]; omega⟩
      unfold scratchRet
      rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0, ht]
      omega
    · match p, hp, h1 with
      | 0, _, h => have h : FrHi m0 a := h; unfold FrHi at h; omega
      | 1, _, h => have h : Mine σ0 S m0 a := h; exact h.2.2.1 h2.1
      | 2, _, h =>
        have h : InBuf σ0 m0 σ a := h
        obtain ⟨hm, ho⟩ := stack_ok hpre h2.1
        rcases h.1 with h | h
        · exact ho h
        · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
      | 3, _, h => have h : InV m0 a := h; exact (v_ok hpre h).2.2 h2.1
  · match p, hp, hk i hi with
    | 0, _, h =>
      have h : FrHi m0 _ := h
      exact frame_not_own hpre hS hrt (by unfold FrHi at h; omega) h.2 ho
    | 1, _, h => have h : Mine σ0 S m0 _ := h; exact mine_not_own hrt h ho
    | 2, _, h => have h : InBuf σ0 m0 σ _ := h; exact h.2 ho
    | 3, _, h => have h : InV m0 _ := h; exact v_not_own hpre hrt h ho

/-- **A range of frame or buffer bytes holds no byte of the runtime's GOT slots.** -/
theorem kind_gotApart (hpre : Pre rt S σ0 sizes xs sp c m0) (hS : 4160 ≤ S) {σ : RtState}
    {b : BitVec 64} {n p : Nat} (hp : p = 0 ∨ p = 2)
    (hk : ∀ i < n, Kind σ0 S m0 σ (b + BitVec.ofNat 64 i) p) : GotApart b n := by
  intro l hl i hi hin
  obtain ⟨j, hj, he⟩ := StackOffsets.inRange_elim hin
  have hgs := (pre_rt hpre).2.2.2.2.1.1 l hl
  rcases hp with rfl | rfl
  · have h : FrHi m0 _ := hk j hj
    rw [← he] at h
    exact (pre_rt hpre).2.2.2.2.2 l hl i hi (frame_stack hpre hS (by unfold FrHi at h; omega) h.2)
  · have h : InBuf σ0 m0 σ _ := hk j hj
    rw [← he] at h
    rcases h.1 with h' | h'
    · exact hgs.2.2 i hi h'
    · have hm := hgs.1.1 i hi
      unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain
