module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.SortSpecs
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.Sem
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# A sort of `v` with a scratch: the memory it reads and writes

`quicksort` and `drift::sort` sort the `len` (RSI) words at RDI with the `k` (RCX) words of scratch
at RDX, and read the ranges `rm` (`sizes`, the closure, the captured `sizes`' pointer and length):
`Base`, which both preconditions give. Each writes its frame (the `F` bytes below the return
address), `v` and the scratch (`VS`). Its outer memory (`Out F`) is the runtime's, the stack below
the frame, `v` and the scratch: the callees write the last two. Every byte of `rm` and of the GOT
slots (`Mine`) is at every cut as at the entry (`keeps_at`).

A cut's born regions lie in `v` or the scratch (`BornVS`, a fact every cut carries): a walk writes
the frame and those (`writable F`), so the runtime's memory and the function's own bytes stay
(`inv_leaf`, `keeps_leaf`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

/-- **What a sort of `v` with a scratch has at its entry**: the runtime; `xs` at RDI, its length in
RSI; the scratch's `k` (RCX) words at RDX, data memory; the ranges `rm` it only reads, data memory;
`v`, the scratch and `rm` apart, off the stack, none the runtime's; the direction flag clear; `v`'s
end below `2^64`. -/
def Base [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List Nat)
    (rm : List (BitVec 64 × Nat)) (m0 : MachineData) : Prop :=
  RtPre rt S σ m0 ∧ UsizesAt m0.dmem (reg m0 .rdi) xs ∧ (reg m0 .rsi).toNat = xs.length ∧
    Mapped m0.dmem (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) ∧ (∀ x ∈ rm, Mapped m0.dmem x.1 x.2) ∧
    Regions σ m0 S ((reg m0 .rdi, 8 * xs.length) :: (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) :: rm) ∧
    m0.df = false ∧ (reg m0 .rdi).toNat + 8 * xs.length < 2 ^ 64

/-- `v`'s and the scratch's bytes, as the entry has them. -/
def VS (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (reg m0 .rdi) (8 * (reg m0 .rsi).toNat) a ∨ InRange (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) a

/-- The function's outer memory, its frame `F` bytes: the runtime's, the stack below the frame, `v`
and the scratch. -/
def Out (F : Nat) (σ : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - F) a ∨ VS m0 a

/-- The heap part of the frame: `v` and the scratch, which the walks write. -/
abbrev Hv (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ => VS m0

/-- A byte the function only reads: data memory at the entry, not the runtime's, not the stack's,
not `v`'s or the scratch's. -/
def Mine (σ : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ.own a ∧ ¬scratchRet m0 S a ∧ ¬VS m0 a

/-- A cut whose frame is its first region, `F + 8` bytes, and whose dirty ranges are the frame's `F`
bytes below the return address. -/
def FrameCut (F : Nat) (c : Cut2) : Prop := c.rs[0]? = some (17, F + 8) ∧ ∀ q ∈ c.dirty, q = (0, 0, F)

/-- A byte of the frame below the return address. -/
def FrameByte (F : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (rspOf m0).toNat - F ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat

/-- A cut's born regions lie in `v` or the scratch. -/
def BornVS (m0 : MachineData) (c : Cut2) (g : Nat → BitVec 64) : Prop :=
  ∀ r ∈ c.born, ∀ b n, (c.regions g)[r]? = some (b, n) → ∀ i < n, VS m0 (b + BitVec.ofNat 64 i)

/-- Where a walk from a cut may write: the frame below the return address and the cut's born regions,
whole. -/
def writable (F : Nat) (A : Cut2) : List (Nat × Nat × Nat) :=
  (0, 0, F) :: A.born.map fun r => (r, 0, Cfg.sizeAt A.toCut r)

/-- Memory that holds the function's own bytes as at the entry. -/
def Keeps (σ : RtState) (S : Nat) (m0 : MachineData) (d : DataMem) : Prop :=
  ∀ a, Mine σ S m0 a → d.get? a = m0.dmem.get? a

section
variable [Host] {rt : Runtime} {S F : Nat} {σ : RtState} {xs : List Nat}
  {rm : List (BitVec 64 × Nat)} {m0 : MachineData} {k : Nat}

/-- The precondition's regions: `v`, the scratch, `rm`. -/
theorem Base.regions (hb : Base rt S σ xs rm m0) :
    Regions σ m0 S ((reg m0 .rdi, 8 * xs.length) :: (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) :: rm) :=
  hb.2.2.2.2.2.1

/-- The GOT slots `syms`, the runtime's (`RtPre`'s `GotSlots`): apart from the stack, not the
runtime's. -/
theorem Base.got (hb : Base rt S σ xs rm m0) {syms : List Label} (hs : syms.Sublist runtimeSyms) :
    GotAt m0 S (((reg m0 .rdi, 8 * xs.length) :: (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) :: rm).filter
      fun r => 0 < r.2) syms ∧ ∀ l ∈ syms, ∀ i < 8, ¬σ.own (off (gotAddr l) i) :=
  gotAt_of_regions hb.1 hb.regions hs

/-- `v`'s end, below `2^64`. -/
theorem Base.v_end (hb : Base rt S σ xs rm m0) : (reg m0 .rdi).toNat + 8 * xs.length < 2 ^ 64 :=
  hb.2.2.2.2.2.2.2

/-- The stack's bounds at the entry. -/
theorem Base.stack (hb : Base rt S σ xs rm m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hb.1.1.1, hb.1.1.2.1⟩

/-- A byte from `F` below the entry's RSP to its return address: on the stack, data memory, not the
runtime's. -/
theorem Base.frame_ok (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - F ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a ∧ (m0.dmem.get? a).isSome ∧ ¬σ.own a := by
  obtain ⟨hS0, hS1⟩ := hb.stack
  have hsr : scratchRet m0 S a := by
    unfold scratchRet
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega),
      ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    omega
  refine ⟨hsr, ?_, hb.1.2.2.2.1 a hsr⟩
  unfold scratchRet at hsr
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega),
    ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hsr
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)
    (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)
  exact hb.1.1.2.2 i hi

/-- `v`: off the stack, none of its bytes the runtime's. -/
theorem Base.v_region (hb : Base rt S σ xs rm m0) :
    OffStack m0 S (reg m0 .rdi) (8 * (reg m0 .rsi).toNat) ∧
      ∀ i < 8 * (reg m0 .rsi).toNat, ¬σ.own (off (reg m0 .rdi) i) := by
  rw [hb.2.2.1]
  exact (hb.regions.1 _ (List.mem_cons_self ..)).imp_right And.left

/-- The scratch: off the stack, none of its bytes the runtime's. -/
theorem Base.s_region (hb : Base rt S σ xs rm m0) :
    OffStack m0 S (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) ∧
      ∀ i < 8 * (reg m0 .rcx).toNat, ¬σ.own (off (reg m0 .rdx) i) :=
  (hb.regions.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).imp_right And.left

/-- A byte of a range off the stack, none of whose bytes the runtime's: not the runtime's, not the
stack's. -/
theorem Base.offStack_byte (hb : Base rt S σ xs rm m0) {b a : BitVec 64} {n : Nat}
    (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ.own (off b i)) (ha : InRange b n a) :
    ¬σ.own a ∧ ¬scratchRet m0 S a ∧ ¬InRange (rspOf m0 - BitVec.ofNat 64 S) (S - F) a := by
  obtain ⟨hS0, hS1⟩ := hb.stack
  obtain ⟨hnw, hap⟩ := hoff
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hap
  rw [inRange_iff hnw] at ha
  obtain ⟨i, hi, rfl⟩ := addr_of_range ha.1 ha.2
  refine ⟨hown i hi, fun hs => ?_, fun hs => ?_⟩
  · unfold scratchRet at hs
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega),
      ProverAsm.Commit.X64.toNat_sub_ofNat hS0, toNat_add_ofNat _ _ (by omega)] at hs
    omega
  · rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega),
      ProverAsm.Commit.X64.toNat_sub_ofNat hS0, toNat_add_ofNat _ _ (by omega)] at hs
    omega

/-- A byte of `v` or the scratch: off the stack, not the runtime's. -/
theorem VS.ok (hb : Base rt S σ xs rm m0) {a : BitVec 64} (h : VS m0 a) :
    ¬σ.own a ∧ ¬scratchRet m0 S a ∧ ¬InRange (rspOf m0 - BitVec.ofNat 64 S) (S - F) a :=
  h.elim (hb.offStack_byte hb.v_region.1 hb.v_region.2) (hb.offStack_byte hb.s_region.1 hb.s_region.2)

/-- A byte of `v` or the scratch is data memory at the entry. -/
theorem VS.mapped (hb : Base rt S σ xs rm m0) {a : BitVec 64} (h : VS m0 a) :
    (m0.dmem.get? a).isSome := by
  obtain ⟨-, hv, hn, hms, -⟩ := id hb
  rcases h with h | h
  · have hnw := hb.v_region.1.1
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at h
    obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
    exact StackOffsets.usizes_mapped hv i (by rw [← hn]; exact hi)
  · have hnw := hb.s_region.1.1
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at h
    obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
    exact hms i hi

/-- A byte of a range off the stack, none the runtime's, apart from `v` and the scratch, that is data
memory: the function's own. -/
theorem Base.mine_of (hb : Base rt S σ xs rm m0) {b : BitVec 64} {n i : Nat}
    (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ.own (off b i)) (hm : Mapped m0.dmem b n)
    (hv : Apart b n (reg m0 .rdi) (8 * (reg m0 .rsi).toNat))
    (hs : Apart b n (reg m0 .rdx) (8 * (reg m0 .rcx).toNat)) (hi : i < n) :
    Mine σ S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := hb.stack
  obtain ⟨hnw, hap⟩ := hoff
  unfold NoWrap at hnw
  have ht : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
  refine ⟨hm i hi, hown i hi, fun hs' => ?_, fun h => ?_⟩
  · unfold scratchRet at hs'
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega),
      ProverAsm.Commit.X64.toNat_sub_ofNat hS0, ht] at hs'
    unfold Apart at hap
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hap
    omega
  · have hnwv := hb.v_region.1.1
    have hnws := hb.s_region.1.1
    unfold NoWrap at hnwv hnws
    unfold Apart at hv hs
    rcases h with h | h
    · rw [inRange_iff hnwv, ht] at h; omega
    · rw [inRange_iff hnws, ht] at h; omega

/-- **The function's own bytes**: those of the ranges it only reads. -/
theorem Base.mine (hb : Base rt S σ xs rm m0) {x : BitVec 64 × Nat} (hx : x ∈ rm) {i : Nat}
    (hi : i < x.2) : Mine σ S m0 (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, hn, -, hrm, ⟨hreg, hpw⟩, -⟩ := id hb
  have hmem : x ∈ (reg m0 .rdi, 8 * xs.length) :: (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) :: rm :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  obtain ⟨hoff, hown, -⟩ := hreg x hmem
  have hpw' := List.pairwise_cons.mp hpw
  have hpw'' := List.pairwise_cons.mp hpw'.2
  have hv : Apart x.1 x.2 (reg m0 .rdi) (8 * (reg m0 .rsi).toNat) := by
    have := hpw'.1 x (List.mem_cons_of_mem _ hx); unfold Apart at this ⊢; rw [hn]; simp only at this; omega
  have hs : Apart x.1 x.2 (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) := by
    have := hpw''.1 x hx; unfold Apart at this ⊢; simp only at this; omega
  exact hb.mine_of hoff hown (hrm x hx) hv hs hi

/-- **The runtime's GOT slots are the function's own.** -/
theorem Base.got_mine (hb : Base rt S σ xs rm m0) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat}
    (hi : i < 8) : Mine σ S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  have hn := hb.2.2.1
  have hv := (hb.regions.1 _ (List.mem_cons_self ..)).2.2 l hl i hi
  have hs := (hb.regions.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.2 l hl i hi
  rw [← hn] at hv
  exact ⟨(hb.1.2.2.2.2.1.1 l hl).1.1 i hi, (hb.1.2.2.2.2.1.1 l hl).2.2 i hi,
    hb.1.2.2.2.2.2 l hl i hi, fun h => h.elim hv hs⟩

omit [Host] in
theorem Mine.not_unm {a : BitVec 64} (h : Mine σ S m0 a) : ¬Unm m0 a := fun hu => by
  have := h.1; unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at this; cases this

theorem Mine.not_out (hb : Base rt S σ xs rm m0) {a : BitVec 64} (h : Mine σ S m0 a) :
    ¬Out F σ S m0 a := by
  obtain ⟨hS0, hS1⟩ := hb.stack
  rintro (h' | h' | h')
  · exact h.2.1 h'
  · refine h.2.2.1 ?_
    unfold scratchRet
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)] at h' ⊢
    omega
  · exact h.2.2.2 h'

/-- A byte of the frame is not outer memory. -/
theorem Base.frame_not_out (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - F ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    ¬Out F σ S m0 a := by
  obtain ⟨hS0, hS1⟩ := hb.stack
  obtain ⟨hsr, -, hown⟩ := hb.frame_ok hS h1 h2
  rintro (h | h | h)
  · exact hown h
  · rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega),
      ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at h
    omega
  · exact (VS.ok (F := F) hb h).2.1 hsr

end

/-! ## The frame and the dirty bytes -/

section
variable [Host] {rt : Runtime} {S F : Nat} {σ : RtState} {xs : List Nat}
  {rm : List (BitVec 64 × Nat)} {m0 : MachineData} {k : Nat}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
  {rel : Option (BitVec 64 → Prop)}

/-- The frame's base. -/
theorem base17 (hA : At2 k m0 F (Out F σ S m0) H c P g st rel) : g 17 = rspOf m0 - BitVec.ofNat 64 F := by
  rw [← hA.fixed.base]; simp

/-- The bytes `[lo, hi)` of the frame's region at a cut: from `F - lo` below the entry's RSP. -/
theorem frame_region (hA : At2 k m0 F (Out F σ S m0) H c P g st rel) (hc : c.rs[0]? = some (17, F + 8))
    {b : BitVec 64} {sz : Nat} {d : MachineData} (hb : (c.envAt k g d).regions[0]? = some (b, sz))
    {lo hi : Nat} {a : BitVec 64} (h1 : b.toNat + lo ≤ a.toNat) (h2 : a.toNat < b.toNat + hi) :
    F ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat - F + lo ≤ a.toNat ∧
      a.toNat < (rspOf m0).toNat - F + hi := by
  have hb' : (c.regions g)[0]? = some (g 17, F + 8) := by rw [Cut.regions_get, hc]; rfl
  have : (b, sz) = (g 17, F + 8) := Option.some.inj (hb.symm.trans hb')
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  have hlo : F ≤ (rspOf m0).toNat := by
    by_contra hlt
    have := (hA.wf.noWrap 0 _ _ hb')
    rw [base17 hA, BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    have h64 := (rspOf m0).isLt
    have hF : F < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hF] at this
    omega
  rw [base17 hA, ProverAsm.Commit.X64.toNat_sub_ofNat hlo] at h1 h2
  exact ⟨hlo, h1, h2⟩

/-- A byte of the frame below the return address: on the stack, data memory, not the runtime's,
not outer memory. -/
theorem FrameByte.ok (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {a : BitVec 64} (h : FrameByte F m0 a) :
    scratchRet m0 S a ∧ (m0.dmem.get? a).isSome ∧ ¬σ.own a ∧ ¬Out F σ S m0 a :=
  ⟨(hb.frame_ok hS h.1 (by have := h.2; omega)).1, (hb.frame_ok hS h.1 (by have := h.2; omega)).2.1,
    (hb.frame_ok hS h.1 (by have := h.2; omega)).2.2, hb.frame_not_out hS h.1 (by have := h.2; omega)⟩

/-- A dirty byte of a cut: in the frame below the return address. -/
theorem dirty_frame (hA : At2 k m0 F (Out F σ S m0) H c P g st rel) (hc : FrameCut F c) {d : MachineData}
    {a : BitVec 64} (h : InLim (c.envAt k g d) [(0, 0, F)] a) : FrameByte F m0 a := by
  obtain ⟨q, hq, b, sz, hbq, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  simp only at h1 h2
  obtain ⟨h0, h3, h4⟩ := frame_region hA hc.1 hbq h1 h2
  unfold FrameByte
  omega

/-- **A byte a walk from a cut may write**: in the frame or in `v` or the scratch. -/
theorem writable_cases (hA : At2 k m0 F (Out F σ S m0) H c P g st rel) (hc : FrameCut F c)
    (hb : BornVS m0 c g) {a : BitVec 64} (h : InLim (c.envAt k g st.data) (writable F c) a) :
    FrameByte F m0 a ∨ VS m0 a := by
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
theorem inv_leaf (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {A : Cut2} {st' : MachineState}
    {Sy : SState} (hA : At2 k m0 F (Out F σ S m0) H A P g st rel) (hc : FrameCut F A) (hbv : BornVS m0 A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy (writable F A) = true)
    (hinv : rt.Inv σ st.data.dmem) : rt.Inv σ st'.data.dmem :=
  Sort4.inv_leaf hA.wf hm hw (fun a ha => by
    rcases writable_cases hA hc hbv ha with h | h
    · exact (h.ok hb hS).2.2.1
    · exact (VS.ok (F := F) hb h).1) hinv

/-- **The function's own bytes are as at the entry** at a cut. -/
theorem keeps_at (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {B : Cut2}
    (hA : At2 k m0 F (Out F σ S m0) (Hv m0) B P g st rel) (hc : FrameCut F B) :
    Keeps σ S m0 st.data.dmem :=
  fun a ha => hA.frame a fun h => by
    rcases h with ⟨q, hq, b, sz, hbq, h1, h2⟩ | h | h | h
    · obtain rfl := hc.2 q hq
      exact ha.2.2.1 (dirty_frame hA hc ⟨_, List.mem_singleton_self _, b, sz, hbq, h1, h2⟩
        |>.ok hb hS).1
    · exact ha.2.2.2 h
    · exact ha.not_out hb h
    · exact ha.not_unm h

/-- **The function's own bytes are as at the entry** after a leaf that writes where it may. -/
theorem keeps_leaf (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {A : Cut2} {st' : MachineState}
    {Sy : SState} (hA : At2 k m0 F (Out F σ S m0) (Hv m0) A P g st rel) (hc : FrameCut F A)
    (hbv : BornVS m0 A g) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (writable F A) = true) : Keeps σ S m0 st'.data.dmem := fun a ha =>
  (hm.sameOutside_within hA.wf hw a fun h => by
    rcases writable_cases hA hc hbv h with h | h
    · exact ha.2.2.1 (h.ok hb hS).1
    · exact ha.2.2.2 h).trans (keeps_at hb hS hA hc a ha)

/-- **A range the function only reads**, where its own bytes are kept. -/
theorem Keeps.mem (hb : Base rt S σ xs rm m0) {d : DataMem} (hk : Keeps σ S m0 d)
    {x : BitVec 64 × Nat} (hx : x ∈ rm) {i : Nat} (hi : i < x.2) :
    d.get? (x.1 + BitVec.ofNat 64 i) = m0.dmem.get? (x.1 + BitVec.ofNat 64 i) :=
  hk _ (hb.mine hx hi)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort
