module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.WalksI
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.WalksS
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sorts
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.Sem
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# `quicksort`: the memory it reads and writes

`quicksort` writes its frame (the 128 bytes below the return address), `v` and the scratch (`VS`).
Its outer memory (`Out`) is the runtime's, the stack below the frame, `v` and the scratch: the
callees write the last two. Every byte of `sizes`, the closure, the captured `sizes`' pointer and
length, the stack argument and the GOT slot (`Mine`) is at every cut as at the entry (`keeps_at`).

A cut's born regions lie in `v` or the scratch (`BornVS`, a fact every cut carries): a walk writes
the frame and those (`writable`), so the runtime's memory and the function's own bytes stay
(`inv_leaf`, `keeps_leaf`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

/-- `v`'s and the scratch's bytes, as the entry has them. -/
def VS (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (reg m0 .rdi) (8 * (reg m0 .rsi).toNat) a ∨ InRange (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) a

/-- The function's outer memory: the runtime's, the stack below the frame, `v` and the scratch. -/
def Out (σ : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 128) a ∨ VS m0 a

/-- The heap part of the frame: `v` and the scratch, which the walks write. -/
abbrev Hv (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ => VS m0

/-- A byte the function only reads: data memory at the entry, not the runtime's, not the stack's,
not `v`'s or the scratch's. -/
def Mine (σ : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ.own a ∧ ¬scratchRet m0 S a ∧ ¬VS m0 a

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 128 (gotLabs syms)

/-- A cut whose frame is its first region, 136 bytes, and whose dirty ranges are the frame's 128 bytes
below the return address. -/
def FrameCut (c : Cut2) : Prop := c.rs[0]? = some (17, 136) ∧ ∀ q ∈ c.dirty, q = (0, 0, 128)

/-- A byte of the frame below the return address. -/
def FrameByte (m0 : MachineData) (a : BitVec 64) : Prop :=
  (rspOf m0).toNat - 128 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat

/-- A cut's born regions lie in `v` or the scratch. -/
def BornVS (m0 : MachineData) (c : Cut2) (g : Nat → BitVec 64) : Prop :=
  ∀ r ∈ c.born, ∀ b n, (c.regions g)[r]? = some (b, n) → ∀ i < n, VS m0 (b + BitVec.ofNat 64 i)

/-- The regions of `quicksort`'s precondition that it only reads: `sizes`, the closure, the captured
`sizes`' pointer and length, the stack argument. -/
def rsMine (sizes : List Nat) (sp e c : BitVec 64) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(sp, 8 * sizes.length), (e, 8), (c, 16), (rspOf m0 + 8#64, 8)]

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat} {e c sp : BitVec 64}
  {rel : Option (BitVec 64 → Prop)}
  {m0 : MachineData} {k : Nat}

/-- The entry state, unpacked. -/
theorem pre_parts (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) :
    RtPre rt S σ m0 ∧ UsizesAt m0.dmem (reg m0 .rdi) xs ∧ (reg m0 .rsi).toNat = xs.length ∧
      (∀ x ∈ xs, x < sizes.length) ∧ xs.Nodup ∧ Mapped m0.dmem (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) ∧
      xs.length ≤ (reg m0 .rcx).toNat ∧ 48 ≤ (reg m0 .rcx).toNat ∧ (reg m0 .r8).toNat % 2 ^ 32 ≤ L ∧
      UsizeAt m0.dmem (rspOf m0 + 8#64) e.toNat ∧ ClosAt m0.dmem e c sp sizes ∧
      AncAt m0.dmem (reg m0 .r9) sizes xs ∧
      Regions σ m0 S ((reg m0 .rdi, 8 * xs.length) :: (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) ::
        (rsMine sizes sp e c m0 ++ ancRegion (reg m0 .r9))) ∧ m0.df = false :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩ := hpre
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- `memcpy`'s GOT slot, the runtime's (`RtPre`'s `GotSlots`): apart from the stack, not the
runtime's. -/
theorem pre_got (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) :
    GotAt m0 S (((reg m0 .rdi, 8 * xs.length) :: (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) ::
        (rsMine sizes sp e c m0 ++ ancRegion (reg m0 .r9))).filter fun r => 0 < r.2) syms ∧
      ∀ l ∈ syms, ∀ i < 8, ¬σ.own (off (gotAddr l) i) :=
  gotAt_of_regions hpre.1 (pre_parts hpre).2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- `v`'s end, below `2^64`. -/
theorem v_end (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) :
    (reg m0 .rdi).toNat + 8 * xs.length < 2 ^ 64 :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The stack's bounds at the entry. -/
theorem stack_facts (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hpre.1.1.1, hpre.1.1.2.1⟩

/-- A byte from 128 below the entry's RSP to its return address: on the stack, data memory, not the
runtime's. -/
theorem frame_ok (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 128 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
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

/-- `v`: off the stack, none of its bytes the runtime's. -/
theorem v_region (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) :
    OffStack m0 S (reg m0 .rdi) (8 * (reg m0 .rsi).toNat) ∧
      ∀ i < 8 * (reg m0 .rsi).toNat, ¬σ.own (off (reg m0 .rdi) i) := by
  obtain ⟨-, -, hn, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, -⟩ := pre_parts hpre
  rw [hn]
  exact (hreg _ (List.mem_cons_self ..)).imp_right And.left

/-- The scratch: off the stack, none of its bytes the runtime's. -/
theorem s_region (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) :
    OffStack m0 S (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) ∧
      ∀ i < 8 * (reg m0 .rcx).toNat, ¬σ.own (off (reg m0 .rdx) i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, -⟩ := pre_parts hpre
  exact (hreg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).imp_right And.left

/-- A byte of a range off the stack, none of whose bytes the runtime's: not the runtime's, not the
stack's. -/
theorem offStack_byte (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {b a : BitVec 64} {n : Nat}
    (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ.own (off b i)) (ha : InRange b n a) :
    ¬σ.own a ∧ ¬scratchRet m0 S a ∧ ¬InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 128) a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hnw, hap⟩ := hoff
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hap
  rw [inRange_iff hnw] at ha
  obtain ⟨i, hi, rfl⟩ := addr_of_range ha.1 ha.2
  refine ⟨hown i hi, fun hs => ?_, fun hs => ?_⟩
  · unfold scratchRet at hs
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0,
      toNat_add_ofNat _ _ (by omega)] at hs
    omega
  · rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0,
      toNat_add_ofNat _ _ (by omega)] at hs
    omega

/-- A byte of `v` or the scratch: off the stack, not the runtime's. -/
theorem VS.ok (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {a : BitVec 64} (h : VS m0 a) :
    ¬σ.own a ∧ ¬scratchRet m0 S a ∧ ¬InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 128) a :=
  h.elim (offStack_byte hpre (v_region hpre).1 (v_region hpre).2)
    (offStack_byte hpre (s_region hpre).1 (s_region hpre).2)

/-- A byte of a range off the stack, none the runtime's, apart from `v` and the scratch, that is data
memory: the function's own. -/
theorem mine_of (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {b : BitVec 64} {n i : Nat}
    (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ.own (off b i)) (hm : Mapped m0.dmem b n)
    (hv : Apart b n (reg m0 .rdi) (8 * (reg m0 .rsi).toNat))
    (hs : Apart b n (reg m0 .rdx) (8 * (reg m0 .rcx).toNat)) (hi : i < n) :
    Mine σ S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hnw, hap⟩ := hoff
  unfold NoWrap at hnw
  have ht : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
  refine ⟨hm i hi, hown i hi, fun hs' => ?_, fun h => ?_⟩
  · unfold scratchRet at hs'
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0, ht] at hs'
    unfold Apart at hap
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hap
    omega
  · have hnwv := (v_region hpre).1.1
    have hnws := (s_region hpre).1.1
    unfold NoWrap at hnwv hnws
    unfold Apart at hv hs
    rcases h with h | h
    · rw [inRange_iff hnwv, ht] at h; omega
    · rw [inRange_iff hnws, ht] at h; omega

/-- **The function's own bytes**: `sizes`, the closure, the captured pointer and length, the stack
argument. -/
theorem mine_pre (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {x : BitVec 64 × Nat}
    (hx : x ∈ rsMine sizes sp e c m0) {i : Nat} (hi : i < x.2) :
    Mine σ S m0 (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, hn, -, -, -, -, -, -, hsa, ⟨he, hcs, hcl, hsz⟩, -, ⟨hreg, hpw⟩, -⟩ := pre_parts hpre
  have hmem : x ∈ (reg m0 .rdi, 8 * xs.length) :: (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) ::
      (rsMine sizes sp e c m0 ++ ancRegion (reg m0 .r9)) := by simp [hx]
  obtain ⟨hoff, hown, -⟩ := hreg x hmem
  have hpw' := List.pairwise_cons.mp hpw
  have hpw'' := List.pairwise_cons.mp hpw'.2
  have hv : Apart x.1 x.2 (reg m0 .rdi) (8 * (reg m0 .rsi).toNat) := by
    have := hpw'.1 x (by simp [hx]); unfold Apart at this ⊢; rw [hn]; simp only at this; omega
  have hs : Apart x.1 x.2 (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) := by
    have := hpw''.1 x (by simp [hx]); unfold Apart at this ⊢; simp only at this; omega
  refine mine_of hpre hoff hown ?_ hv hs hi
  simp only [rsMine, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact StackOffsets.usizes_mapped hsz
  · exact fun j hj => by rw [ProverAsm.Bus.X64.bytes_of_usizeAt he j hj]; rfl
  · intro j hj
    rcases Nat.lt_or_ge j 8 with h | h
    · rw [ProverAsm.Bus.X64.bytes_of_usizeAt hcs j h]; rfl
    · have := ProverAsm.Bus.X64.bytes_of_usizeAt hcl (j - 8) (by omega)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega] at this
      rw [this]; rfl
  · exact fun j hj => by rw [ProverAsm.Bus.X64.bytes_of_usizeAt hsa j hj]; rfl

/-- **The runtime's GOT slots are the function's own.** -/
theorem got_mine (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {l : Label} (hl : l ∈ runtimeSyms)
    {i : Nat} (hi : i < 8) : Mine σ S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, hn, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, -⟩ := pre_parts hpre
  have hv := (hreg _ (List.mem_cons_self ..)).2.2 l hl i hi
  have hs := (hreg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.2 l hl i hi
  rw [← hn] at hv
  exact ⟨(hpre.1.2.2.2.2.1.1 l hl).1.1 i hi, (hpre.1.2.2.2.2.1.1 l hl).2.2 i hi,
    hpre.1.2.2.2.2.2 l hl i hi, fun h => h.elim hv hs⟩

omit [Host] in
theorem Mine.not_unm {a : BitVec 64} (h : Mine σ S m0 a) : ¬Unm m0 a := fun hu => by
  have := h.1; unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at this; cases this

theorem Mine.not_out (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {a : BitVec 64}
    (h : Mine σ S m0 a) : ¬Out σ S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rintro (h' | h' | h')
  · exact h.2.1 h'
  · refine h.2.2.1 ?_
    unfold scratchRet
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)] at h' ⊢
    omega
  · exact h.2.2.2 h'

/-- A byte of the frame is not outer memory. -/
theorem frame_not_out (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S)
    {a : BitVec 64} (h1 : (rspOf m0).toNat - 128 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    ¬Out σ S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hsr, -, hown⟩ := frame_ok hpre hS h1 h2
  rintro (h | h | h)
  · exact hown h
  · rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at h
    omega
  · exact (VS.ok hpre h).2.1 hsr

/-! ## The frame and the dirty bytes -/

/-- The frame's base. -/
theorem base17 {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) H c P g st rel) : g 17 = rspOf m0 - BitVec.ofNat 64 128 := by
  rw [← hA.fixed.base]; simp

/-- The bytes `[lo, hi)` of the frame's region at a cut: from `128 - lo` below the entry's RSP. -/
theorem frame_region {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) H c P g st rel) (hc : c.rs[0]? = some (17, 136)) {b : BitVec 64}
    {sz : Nat} {d : MachineData} (hb : (c.envAt k g d).regions[0]? = some (b, sz)) {lo hi : Nat}
    {a : BitVec 64} (h1 : b.toNat + lo ≤ a.toNat) (h2 : a.toNat < b.toNat + hi) :
    128 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat - 128 + lo ≤ a.toNat ∧
      a.toNat < (rspOf m0).toNat - 128 + hi := by
  have hb' : (c.regions g)[0]? = some (g 17, 136) := by rw [Cut.regions_get, hc]; rfl
  have : (b, sz) = (g 17, 136) := Option.some.inj (hb.symm.trans hb')
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  have hlo : 128 ≤ (rspOf m0).toNat := by
    by_contra hlt
    have := (hA.wf.noWrap 0 _ _ hb')
    rw [base17 hA, BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    omega
  rw [base17 hA, ProverAsm.Commit.X64.toNat_sub_ofNat hlo] at h1 h2
  exact ⟨hlo, h1, h2⟩

/-- A byte of the frame below the return address: on the stack, data memory, not the runtime's,
not outer memory. -/
theorem FrameByte.ok (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {a : BitVec 64}
    (h : FrameByte m0 a) :
    scratchRet m0 S a ∧ (m0.dmem.get? a).isSome ∧ ¬σ.own a ∧ ¬Out σ S m0 a :=
  ⟨(frame_ok hpre hS h.1 (by have := h.2; omega)).1, (frame_ok hpre hS h.1 (by have := h.2; omega)).2.1,
    (frame_ok hpre hS h.1 (by have := h.2; omega)).2.2, frame_not_out hpre hS h.1 (by have := h.2; omega)⟩

/-- A dirty byte of a cut: in the frame below the return address. -/
theorem dirty_frame {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) H c P g st rel) (hc : FrameCut c) {d : MachineData} {a : BitVec 64}
    (h : InLim (c.envAt k g d) [(0, 0, 128)] a) : FrameByte m0 a := by
  obtain ⟨q, hq, b, sz, hbq, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  simp only at h1 h2
  obtain ⟨h0, h3, h4⟩ := frame_region hA hc.1 hbq h1 h2
  unfold FrameByte
  omega

/-- **A byte a walk from a cut may write**: in the frame or in `v` or the scratch. -/
theorem writable_cases {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) H c P g st rel) (hc : FrameCut c) (hb : BornVS m0 c g)
    {a : BitVec 64} (h : InLim (c.envAt k g st.data) (writable c) a) :
    FrameByte m0 a ∨ VS m0 a := by
  obtain ⟨q, hq, b, sz, hbq, h1, h2⟩ := h
  simp only [writable, List.mem_cons, List.mem_map] at hq
  rcases hq with rfl | ⟨r, hr, rfl⟩
  · exact .inl (dirty_frame hA hc ⟨_, List.mem_singleton_self _, b, sz, hbq, h1, h2⟩)
  · have hbq' : (c.regions g)[r]? = some (b, sz) := hbq
    have hsz : Cfg.sizeAt c.toCut r = sz := sizeAt_of hbq'
    simp only at h1 h2
    rw [hsz] at h2
    have hnw := hA.wf.noWrap r b sz hbq
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (n := sz) (by omega) h2
    exact .inr (hb r hr b sz hbq' i hi)

/-- **The runtime's invariant across a leaf** that writes where it may. -/
theorem inv_leaf (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) H A P g st rel) (hc : FrameCut A) (hb : BornVS m0 A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy (writable A) = true)
    (hinv : rt.Inv σ st.data.dmem) : rt.Inv σ st'.data.dmem :=
  Sort4.inv_leaf hA.wf hm hw (fun a ha => by
    rcases writable_cases hA hc hb ha with h | h
    · exact (h.ok hpre hS).2.2.1
    · exact (VS.ok hpre h).1) hinv

/-- Memory that holds the function's own bytes as at the entry. -/
def Keeps (σ : RtState) (S : Nat) (m0 : MachineData) (d : DataMem) : Prop :=
  ∀ a, Mine σ S m0 a → d.get? a = m0.dmem.get? a

/-- **The function's own bytes are as at the entry** at a cut. -/
theorem keeps_at (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) B P g st rel) (hc : FrameCut B) :
    Keeps σ S m0 st.data.dmem :=
  fun a ha => hA.frame a fun h => by
    rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h | h
    · obtain rfl := hc.2 q hq
      exact ha.2.2.1 (dirty_frame hA hc ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
        |>.ok hpre hS).1
    · exact ha.2.2.2 h
    · exact ha.not_out hpre h
    · exact ha.not_unm h

/-- **The function's own bytes are as at the entry** after a leaf that writes where it may. -/
theorem keeps_leaf (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A P g st rel) (hc : FrameCut A)
    (hb : BornVS m0 A g) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (writable A) = true) : Keeps σ S m0 st'.data.dmem := fun a ha =>
  (hm.sameOutside_within hA.wf hw a fun h => by
    rcases writable_cases hA hc hb h with h | h
    · exact ha.2.2.1 (h.ok hpre hS).1
    · exact ha.2.2.2 h).trans (keeps_at hpre hS hA hc a ha)

/-- **`sizes`**, where the function's own bytes are kept. -/
theorem sizes_of (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {d : DataMem}
    (hk : Keeps σ S m0 d) : UsizesAt d sp sizes :=
  StackOffsets.UsizesAt.of_eq (pre_parts hpre).2.2.2.2.2.2.2.2.2.2.1.2.2.2 fun i hi =>
    hk _ (mine_pre hpre (x := (sp, 8 * sizes.length)) (by simp [rsMine]) hi)

/-- **The closure**, where the function's own bytes are kept. -/
theorem clos_of (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {d : DataMem}
    (hk : Keeps σ S m0 d) : ClosAt d e c sp sizes := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨he, hcs, hcl, -⟩, -⟩ := pre_parts hpre
  have hk' := fun (x : BitVec 64 × Nat) (hx : x ∈ rsMine sizes sp e c m0) i (hi : i < x.2) =>
    hk _ (mine_pre hpre hx hi)
  refine ⟨ProverAsm.Bus.X64.UsizeAt.of_eq he fun i hi => hk' (e, 8) (by simp [rsMine]) i hi,
    ProverAsm.Bus.X64.UsizeAt.of_eq hcs fun i hi => hk' (c, 16) (by simp [rsMine]) i (by omega),
    ProverAsm.Bus.X64.UsizeAt.of_eq hcl fun i hi => ?_, sizes_of hpre hk⟩
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk' (c, 16) (by simp [rsMine]) (8 + i) (by omega)

/-- **The stack argument**, where the function's own bytes are kept. -/
theorem stackArg_of (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {d : DataMem}
    (hk : Keeps σ S m0 d) : UsizeAt d (rspOf m0 + 8#64) e.toNat :=
  ProverAsm.Bus.X64.UsizeAt.of_eq (pre_parts hpre).2.2.2.2.2.2.2.2.2.1 fun i hi =>
    hk _ (mine_pre hpre (x := (rspOf m0 + 8#64, 8)) (by simp [rsMine]) hi)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
