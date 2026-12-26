module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3.Walks
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.Sem
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# `median3_rec`: the entry, the memory it reads, its calls

`median3_rec` writes only its frame (the 64 bytes below the return address, the callee's return
slot included), and its calls only the stack below it and the runtime's memory (`Out`): every byte
of `v`, `sizes`, the closure and the captured `sizes`' pointer and length (`Mine`) is at every cut
as at the entry (`mine_kept`). A call is entered 64 bytes below the entry's RSP, with the runtime
as at the entry (`callee_rtPre`, `callee_regions`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

/-- The function's outer memory: the runtime's and the stack below the frame. -/
def Out (σ : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 64) a

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- A byte the function only reads: data memory at the entry, not the runtime's, not the stack's. -/
def Mine (σ : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ.own a ∧ ¬scratchRet m0 S a

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 64 []

/-- A cut whose frame is its first region, 72 bytes, and whose dirty ranges are the frame's 64 bytes
below the return address. -/
def FrameCut (c : Cut2) : Prop := c.rs[0]? = some (17, 72) ∧ ∀ q ∈ c.dirty, q = (0, 0, 64)

/-- The regions of `median3_rec`'s precondition. -/
def rsPre (xs sizes : List Nat) (v sp e c : BitVec 64) : List (BitVec 64 × Nat) :=
  [(v, 8 * xs.length), (sp, 8 * sizes.length), (e, 8), (c, 16)]

/-- A run's start: `n` words of `xs` from it. -/
def RunAt (v : BitVec 64) (len n : Nat) (p : BitVec 64) : Prop := ∃ i, i + n ≤ len ∧ p = off v (8 * i)

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {sizes xs : List Nat} {v c sp : BitVec 64}
  {m0 : MachineData} {k : Nat}

omit [Host] in
/-- The entry state, unpacked. -/
theorem pre_parts [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) :
    RtPre rt S σ m0 ∧ UsizesAt m0.dmem v xs ∧ (∀ x ∈ xs, x < sizes.length) ∧
      1 ≤ (reg m0 .rcx).toNat ∧
      (∀ p ∈ [reg m0 .rdi, reg m0 .rsi, reg m0 .rdx], RunAt v xs.length (reg m0 .rcx).toNat p) ∧
      ClosAt m0.dmem (reg m0 .r8) c sp sizes ∧ UsizesAt m0.dmem sp sizes ∧
      Regions σ m0 S (rsPre xs sizes v sp (reg m0 .r8) c) ∧ m0.df = false := hpre

omit [Host] in
/-- The stack's bounds at the entry. -/
theorem stack_facts [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hpre.1.1.1, hpre.1.1.2.1⟩

omit [Host] in
/-- A byte from 64 below the entry's RSP to its return address: on the stack, data memory, not the
runtime's. -/
theorem frame_ok [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) (hS : 64 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 64 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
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
theorem apart_frame [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) (hS : 64 ≤ S) {b : BitVec 64}
    {n : Nat} (h : OffStack m0 S b n) : Apart (rspOf m0 - BitVec.ofNat 64 64) 72 b n := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h2 := h.2
  unfold Apart at h2 ⊢
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at h2
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
  omega

omit [Host] in
/-- A byte of a range off the stack, none the runtime's, that is data memory: the function's own. -/
theorem mine_of [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) {b : BitVec 64} {n i : Nat}
    (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ.own (off b i)) (hm : Mapped m0.dmem b n)
    (hi : i < n) : Mine σ S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine ⟨hm i hi, hown i hi, fun hs => ?_⟩
  obtain ⟨hnw, hap⟩ := hoff
  unfold scratchRet at hs
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0,
    toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)] at hs
  unfold Apart at hap
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hap
  unfold NoWrap at hnw
  omega

omit [Host] in
/-- **The function's own bytes**: `v`'s words, `sizes`, the closure, the captured pointer and
length. -/
theorem mine_pre [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) {x : BitVec 64 × Nat}
    (hx : x ∈ rsPre xs sizes v sp (reg m0 .r8) c) {i : Nat} (hi : i < x.2) :
    Mine σ S m0 (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, hv, -, -, -, ⟨he, hcs, hcl, -⟩, hsz, ⟨hreg, -⟩, -⟩ := pre_parts hpre
  obtain ⟨hoff, hown, -⟩ := hreg x hx
  refine mine_of hpre hoff hown ?_ hi
  simp only [rsPre, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact StackOffsets.usizes_mapped hv
  · exact StackOffsets.usizes_mapped hsz
  · exact fun j hj => by rw [ProverAsm.Bus.X64.bytes_of_usizeAt he j hj]; rfl
  · intro j hj
    rcases Nat.lt_or_ge j 8 with h | h
    · rw [ProverAsm.Bus.X64.bytes_of_usizeAt hcs j h]; rfl
    · have := ProverAsm.Bus.X64.bytes_of_usizeAt hcl (j - 8) (by omega)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega] at this
      rw [this]; rfl

omit [Host] in
theorem Mine.not_unm {a : BitVec 64} (h : Mine σ S m0 a) : ¬Unm m0 a := fun hu => by
  have := h.1; unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at this; cases this

omit [Host] in
theorem Mine.not_out [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) {a : BitVec 64}
    (h : Mine σ S m0 a) : ¬Out σ S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rintro (h' | h')
  · exact h.2.1 h'
  · refine h.2.2 ?_
    unfold scratchRet
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)] at h' ⊢
    omega

/-- The frame's region at a cut: its first, from 64 below the entry's RSP. -/
theorem frame_region {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 64 (Out σ S m0) NoH c P g st (rtRel σ.own))
    (hc : c.rs[0]? = some (17, 72)) {b : BitVec 64} {sz : Nat} {d : MachineData}
    (hb : (c.envAt k g d).regions[0]? = some (b, sz)) {lo hi : Nat} (hhi : hi ≤ 72) {a : BitVec 64}
    (h1 : b.toNat + lo ≤ a.toNat) (h2 : a.toNat < b.toNat + hi) :
    (rspOf m0).toNat - 64 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  have hb' : (c.regions g)[0]? = some (g 17, 72) := by rw [Cut.regions_get, hc]; rfl
  have : (b, sz) = (g 17, 72) := Option.some.inj (hb.symm.trans hb')
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 64 := by rw [← hA.fixed.base]; simp
  have hlo : 64 ≤ (rspOf m0).toNat := by
    by_contra hlt
    have := (hA.wf.noWrap 0 _ _ hb')
    rw [e17, BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    omega
  rw [e17, ProverAsm.Commit.X64.toNat_sub_ofNat hlo] at h1 h2
  omega

/-- Memory that holds the function's own bytes as at the entry. -/
def Keeps (σ : RtState) (S : Nat) (m0 : MachineData) (d : DataMem) : Prop :=
  ∀ a, Mine σ S m0 a → d.get? a = m0.dmem.get? a

omit [Host] in
/-- **The runtime's GOT slots are the function's to read.** -/
theorem got_mine [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) {l : Label}
    (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) : Mine σ S m0 (gotAddr l + BitVec.ofNat 64 i) :=
  ⟨(hpre.1.2.2.2.2.1.1 l hl).1.1 i hi, (hpre.1.2.2.2.2.1.1 l hl).2.2 i hi,
    hpre.1.2.2.2.2.2 l hl i hi⟩

/-- **The function's own bytes are as at the entry** at a cut that dirties the frame only. -/
theorem keeps_at (hpre : Median3Pre rt S σ sizes xs v c sp m0) (hS : 64 ≤ S) {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out σ S m0) NoH B P g st (rtRel σ.own)) (hc : FrameCut B) : Keeps σ S m0 st.data.dmem :=
  fun a ha => hA.frame a fun h => by
    rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h | h
    · obtain rfl := hc.2 q hq
      obtain ⟨h3, h4⟩ := frame_region hA hc.1 hb (by decide) h1 h2
      exact ha.2.2 (frame_ok hpre hS h3 h4).1
    · exact h
    · exact ha.not_out hpre h
    · exact ha.not_unm h

/-- **The function's own bytes are as at the entry** after a leaf from such a cut that writes the
frame only. -/
theorem keeps_leaf (hpre : Median3Pre rt S σ sizes xs v c sp m0) (hS : 64 ≤ S) {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 64 (Out σ S m0) NoH B P g st (rtRel σ.own)) (hc : FrameCut B)
    (hm : Match (B.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 0, 64)] = true) :
    Keeps σ S m0 st'.data.dmem := fun a ha =>
  (hm.sameOutside_within hA.wf hw a fun ⟨q, hq, b, sz, hb, h1, h2⟩ => by
    simp only [List.mem_singleton] at hq; subst hq
    obtain ⟨h3, h4⟩ := frame_region hA hc.1 hb (by decide) h1 h2
    exact ha.2.2 (frame_ok hpre hS h3 h4).1).trans (keeps_at hpre hS hA hc a ha)

omit [Host] in
/-- **`v`'s words**, where the function's own bytes are kept. -/
theorem src_of [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) {d : DataMem}
    (hk : Keeps σ S m0 d) : UsizesAt d v xs :=
  StackOffsets.UsizesAt.of_eq (pre_parts hpre).2.1 fun i hi =>
    hk _ (mine_pre hpre (x := (v, 8 * xs.length)) (by simp [rsPre]) hi)

omit [Host] in
/-- **`sizes`**, where the function's own bytes are kept. -/
theorem sizes_of [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) {d : DataMem}
    (hk : Keeps σ S m0 d) : UsizesAt d sp sizes :=
  StackOffsets.UsizesAt.of_eq (pre_parts hpre).2.2.2.2.2.2.1 fun i hi =>
    hk _ (mine_pre hpre (x := (sp, 8 * sizes.length)) (by simp [rsPre]) hi)

omit [Host] in
/-- **The closure**, where the function's own bytes are kept. -/
theorem clos_of [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) {d : DataMem}
    (hk : Keeps σ S m0 d) : ClosAt d (reg m0 .r8) c sp sizes := by
  obtain ⟨-, -, -, -, -, ⟨he, hcs, hcl, -⟩, -, -, -⟩ := pre_parts hpre
  have hk' := fun (x : BitVec 64 × Nat) (hx : x ∈ rsPre xs sizes v sp (reg m0 .r8) c) i
    (hi : i < x.2) => hk _ (mine_pre hpre hx hi)
  refine ⟨ProverAsm.Bus.X64.UsizeAt.of_eq he fun i hi => hk' (reg m0 .r8, 8) (by simp [rsPre]) i hi,
    ProverAsm.Bus.X64.UsizeAt.of_eq hcs fun i hi => hk' (c, 16) (by simp [rsPre]) i (by omega),
    ProverAsm.Bus.X64.UsizeAt.of_eq hcl fun i hi => ?_, sizes_of hpre hk⟩
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk' (c, 16) (by simp [rsPre]) (8 + i) (by omega)

/-- **The runtime's invariant across a leaf** that writes the frame only. -/
theorem inv_leaf (hpre : Median3Pre rt S σ sizes xs v c sp m0) (hS : 64 ≤ S) {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 64 (Out σ S m0) NoH B P g st (rtRel σ.own)) (hc : B.rs[0]? = some (17, 72))
    (hm : Match (B.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 0, 64)] = true)
    (hinv : rt.Inv σ st.data.dmem) : rt.Inv σ st'.data.dmem :=
  Sort4.inv_leaf hA.wf hm hw (fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => by
    simp only [List.mem_singleton] at hq; subst hq
    obtain ⟨h3, h4⟩ := frame_region hA hc hb (by decide) h1 h2
    exact (frame_ok hpre hS h3 h4).2.2) hinv

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3
