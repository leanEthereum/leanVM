module

public import ProverAsm.Runtime.RtTail
public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Runtime.X64.RustAlloc
public meta import ProverAsm.Runtime.X64.RustAlloc
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAllocZeroed
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAllocZeroed
public import ProverAsm.Heavy
import Elf.X64.Sym.Cfg.RtPost

/-!
# `__rust_alloc_zeroed` (x86-64)

`__rust_alloc_zeroed(size, align)` (RDI, RSI), Rust's `GlobalAlloc::alloc_zeroed` for the `System`
allocator, is code of the pinned prover (`ProverX64V3Clmul.Isa.RustcRustAllocZeroed`). It pushes
R14, RBX and a slot (a frame of 32 bytes with the callee's return slot), then:
- for an alignment of at most the size (`cmpq %rdi, %rsi`, `jbe`) it pops the frame and jumps to
  `calloc(size, 1)` (a tail call through `calloc`'s GOT slot);
- otherwise it calls `posix_memalign(&out, max(align, 8), size)`, with `out` its pushed slot; when
  that fails or `out` is null it returns `0`, else it calls `memset(out, 0, size)` and returns
  `out`.

`rust_alloc_zeroed_spec`: `RustAllocZeroedSpec` (`Bridge/ProverAsm/Statement/Runtime/Alloc.lean`)
from the C library's contracts, `CallocSpec` with the same stack, `PosixMemalignSpec` and
`MemsetSpec` with 32 bytes less (the frame and the return address). The code tests `align ≤ size`
alone before the tail call, and `calloc`'s block is aligned only to each power of two up to `16` and
at most the size (`MallocAligned`), so `RustAllocZeroedSpec` takes `align` at most `16` when
`align ≤ size` (`entry_step`'s `h16`, issue #17). The callees take the size unchanged (`calloc` with
`size · 1`), so `RustAllocZeroedSpec`'s `0 < size` is their positive size. The walks write only
their frame, data memory at the entry, `memset` writes the block and its scratch stack, and the C
library's contracts state `HoleKept`, so the function leaves the hole alone.

The proof follows `RustAlloc.lean`: the cuts `entry` (the frame, the GOT slots of `calloc`,
`posix_memalign` and `memset`), `post`, after the call of `posix_memalign`, and `post2`, after the
call of `memset`.
-/

namespace ProverAsm.Runtime.X64.RustAllocZeroed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Isa.RustcRustAllocZeroed
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat toNat_off unm_of_kept
  wfro_of)
open ProverAsm.Runtime.X64.RustAlloc (aligned_of_malloc palign word_of_wordAt alignS alignS_spec
  NoH)

set_option Elab.async false

public section

@[expose] public section

/-- The callees' labels, in their GOT slots' regions `1`, `2`, `3`. -/
abbrev syms : List Label := ["calloc", "posix_memalign", "memset"]

/-- The entry: the frame (R14, RBX, the slot `out` and the callee's return slot, 32 bytes), regions
1 to 3 the GOT slots of `calloc`, `posix_memalign` and `memset`; the call of `posix_memalign`
returns to directive 15. -/
def entry : Cut2 := Cut2.entryGot 32 [] syms 15

/-- After the call of `posix_memalign`: RAX its result (ghost 21), `out` (the frame at 8) the block
it stored (ghost 22), RBX the size; the call of `memset` returns to directive 36. -/
def post : Cut2 where
  i := 15
  rs := [(17, 40), (18, 8), (19, 8), (20, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 21), (.rbx, .var 5), (.rbp, .var 7), (.r12, .var 12),
    (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]
  words := [⟨0, 32, 8, .var 16⟩, ⟨0, 24, 8, .var 14⟩, ⟨0, 16, 8, .var 1⟩, ⟨0, 8, 8, .var 22⟩,
    ⟨1, 0, 8, .label "calloc"⟩, ⟨2, 0, 8, .label "posix_memalign"⟩, ⟨3, 0, 8, .label "memset"⟩]
  dirty := [(0, 0, 32)]
  labels := [(gotLabel "calloc", 1), (gotLabel "posix_memalign", 2), (gotLabel "memset", 3)]
  ro := [1, 2, 3]
  ret := 36

/-- After the call of `memset`: R14 the block (ghost 22), RBX the size. -/
def post2 : Cut2 where
  i := 36
  rs := [(17, 40), (18, 8), (19, 8), (20, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 5), (.rbp, .var 7), (.r12, .var 12),
    (.r13, .var 13), (.r14, .var 22), (.r15, .var 15)]
  words := [⟨0, 32, 8, .var 16⟩, ⟨0, 24, 8, .var 14⟩, ⟨0, 16, 8, .var 1⟩,
    ⟨1, 0, 8, .label "calloc"⟩, ⟨2, 0, 8, .label "posix_memalign"⟩, ⟨3, 0, 8, .label "memset"⟩]
  dirty := [(0, 0, 32)]
  labels := [(gotLabel "calloc", 1), (gotLabel "posix_memalign", 2), (gotLabel "memset", 3)]
  ro := [1, 2, 3]

sym_walk wEntry := run code (jumpTable code) [] entry.i entry.S

sym_walk wPost := run code (jumpTable code) [] post.i post.S

sym_walk wPost2 := run code (jumpTable code) [] post2.i post2.S

/-- `align ≤ size`: the tail call of `calloc`. -/
def cA : SBool := .or (.cmp .ult .W64 (.var 4) (.var 5)) (.cmp .eq .W64 (.var 4) (.var 5))

/-- The block (ghost 22) is null: `testq %r14, %r14`. -/
def zA : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 22) (.var 22)) (.lit 0)

/-- `posix_memalign` returned `0` (ghost 21): `testl %eax, %eax`. -/
def zB : SBool := .cmp .eq .W32 (.bin .and .W32 (.var 21) (.var 21)) (.lit 0)

/-- The test after `posix_memalign` (`setne %al; sete %cl; orb %al, %cl`): zero when its result is
`0` and the block is not null. -/
def cZ : SBool :=
  .cmp .eq .W8
    (.bin .or .W8 (.bin .merge .W8 (.reg .rcx) (Sym.ite zA (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.var 21) (Sym.ite zB.not (.lit 1) (.lit 0))))
    (.lit 0)

end

/-! ## The leaves' conditions -/

theorem cA_spec [Kraken.Labels] {env : Env} {b : Bool} (h : cA.eval env = b) :
    b = decide ((env.vars 4).toNat ≤ (env.vars 5).toNat) := by
  subst h
  simp only [cA, SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
    BitVec.ult]
  by_cases h : (env.vars 4).toNat < (env.vars 5).toNat
  · simp [h, show (env.vars 4).toNat ≤ (env.vars 5).toNat by omega]
  · by_cases h' : env.vars 4 = env.vars 5
    · simp [h']
    · have : ¬(env.vars 4).toNat ≤ (env.vars 5).toNat := fun hh =>
        h' (BitVec.eq_of_toNat_eq (by omega))
      simp [h, h', this]

theorem ite01 (c : Bool) :
    BitVec.setWidth 8 (if c = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) =
      if c = true then 1#8 else 0#8 := by
  cases c <;> rfl

theorem cZ_spec [Kraken.Labels] {env : Env} {b : Bool} (h : cZ.eval env = b) :
    b = (!decide (env.vars 22 = 0) && decide ((env.vars 21).setWidth 32 = 0)) := by
  subst h
  have e1 : zA.eval env = decide (env.vars 22 = 0) := by
    simp only [zA, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, Width.bits,
      BitVec.setWidth_eq, BitVec.and_self]
    rw [Bool.eq_iff_iff]
    simp
  have e2 : zB.eval env = decide ((env.vars 21).setWidth 32 = 0) := by
    simp only [zB, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, Width.bits,
      BitVec.and_self]
    rw [show ∀ y : BitVec 32, BitVec.setWidth 32 (ext Width.W32 y) = y from fun y => low_ext .W32 y]
    by_cases hy : BitVec.setWidth 32 (env.vars 21) = 0#32 <;> simp [hy]
  simp only [cZ, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits,
    setWidth_replaceLow, e1, e2]
  generalize decide (env.vars 22 = 0) = x
  generalize decide ((env.vars 21).setWidth 32 = 0) = y
  cases x <;> cases y <;> decide

/-! ## The function's memory -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sp : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The function's outer memory: the runtime's at the entry, the stack below the frame. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 32) a

/-- A byte the function owns at the entry: data memory, not outer memory. -/
def Ent (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬Out σ0 S m0 a

/-- The regions of every cut: the frame, the GOT slots. -/
def frameRs (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m0 - BitVec.ofNat 64 32, 40), (gotAddr "calloc", 8), (gotAddr "posix_memalign", 8),
    (gotAddr "memset", 8)]

omit [Host] in
theorem got_sub : syms.Sublist runtimeSyms := by decide

/-- The GOT slots of the callees (`RtPre.gotAt`). -/
theorem got (hpre : RtPre rt S σ0 m0) :
    GotAt m0 S [] syms ∧ ∀ l ∈ syms, ∀ i < 8, ¬σ0.own (gotAddr l + BitVec.ofNat 64 i) :=
  hpre.gotAt got_sub fun x hx => by cases hx

/-- The stack's bytes, the return address's included, are data memory and not the runtime's. -/
theorem stack_ok (hpre : RtPre rt S σ0 m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a :=
  RustAlloc.stack_ok hpre h1 h2

/-- **A byte is the function's** when it is data memory, not the runtime's and not in the stack
below the frame. -/
theorem ent_of (hpre : RtPre rt S σ0 m0) {a : BitVec 64} (hmap : (m0.dmem.get? a).isSome)
    (hown : ¬σ0.own a)
    (hst : ¬((rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 32)) :
    Ent σ0 S m0 a := by
  have hS0 := hpre.1.1
  refine ⟨hmap, fun h => h.elim hown fun hb => hst ?_⟩
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hb
  omega

/-- The GOT slots' bytes are the function's. -/
theorem slot_ent (hpre : RtPre rt S σ0 m0) {l : Label} (hl : l ∈ syms) {i : Nat} (hi : i < 8) :
    Ent σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hgot, hgown⟩ := got hpre
  have hS0 := hpre.1.1
  obtain ⟨-, hnw, hap, -⟩ := hgot.1 l hl
  have ht := toNat_off hnw hi
  unfold Apart at hap
  rw [rsp_sub hS0] at hap
  exact ent_of hpre (GotAt.mapped hgot hl i hi) (hgown l hl i hi) (by omega)

/-- **The regions of the cuts are the function's**, do not wrap and are pairwise apart. -/
theorem frame_facts (hpre : RtPre rt S σ0 m0) (hS : 32 ≤ S) :
    (∀ x ∈ frameRs m0, NoWrap x.1 x.2 ∧ ∀ i < x.2, Ent σ0 S m0 (x.1 + BitVec.ofNat 64 i)) ∧
      (frameRs m0).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre
  obtain ⟨hgot, -⟩ := got hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hlo32 := rsp_sub (x := rspOf m0) (n := 32) (by omega)
  obtain ⟨-, hnwc, hapc, -⟩ := hgot.1 "calloc" (by simp)
  obtain ⟨-, hnwp, happ, -⟩ := hgot.1 "posix_memalign" (by simp)
  obtain ⟨-, hnwm, hapm, -⟩ := hgot.1 "memset" (by simp)
  have hmr := hgot.2
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hmr
  unfold Apart at hapc happ hapm hmr
  unfold NoWrap at hnwc hnwp hnwm
  rw [hlo] at hapc happ hapm
  refine ⟨?_, ?_⟩
  · simp only [frameRs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by unfold NoWrap; rw [hlo32]; omega, fun i hi => ?_⟩,
      ⟨hnwc, fun i hi => slot_ent hpre (by simp) hi⟩,
      ⟨hnwp, fun i hi => slot_ent hpre (by simp) hi⟩,
      ⟨hnwm, fun i hi => slot_ent hpre (by simp) hi⟩⟩
    have ht : (rspOf m0 - BitVec.ofNat 64 32 + BitVec.ofNat 64 i).toNat =
        (rspOf m0).toNat - 32 + i := by
      rw [toNat_add_ofNat _ _ (by omega), hlo32]
    obtain ⟨hm, ho⟩ := stack_ok hpre (a := rspOf m0 - BitVec.ofNat 64 32 + BitVec.ofNat 64 i)
      (by omega) (by omega)
    exact ent_of hpre hm ho (by omega)
  · simp only [frameRs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Apart, List.Pairwise.nil, and_true, false_implies,
      implies_true]
    rw [hlo32]
    omega

/-! ## The cuts' regions -/

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 :=
  entryG m0 32 (gotLabs syms)

/-- The entry's regions are `frameRs`. -/
theorem entry_regions (m0 : MachineData) : entry.regions (g0 m0) = frameRs m0 := by
  show [(g0 m0 17, 40), (g0 m0 18, 8), (g0 m0 19, 8), (g0 m0 20, 8)] = _
  have h18 : g0 m0 18 = gotAddr "calloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  have h19 : g0 m0 19 = gotAddr "posix_memalign" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  have h20 : g0 m0 20 = gotAddr "memset" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  rw [h18, h19, h20, g0, entryG_low (by decide)]
  rfl

/-- **The regions of `post`** are `frameRs`. -/
theorem post_regions {O : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 32 O H post P g st rel) : post.regions g = frameRs m0 := by
  have h18 := hA.m.labels (gotLabel "calloc") 1 rfl
  have h19 := hA.m.labels (gotLabel "posix_memalign") 2 rfl
  have h20 := hA.m.labels (gotLabel "memset") 3 rfl
  have hb1 : (post.envAt k g st.data).base 1 = g 18 :=
    Env.base_eq (env := post.envAt k g st.data) (b := g 18) (n := 8) rfl
  have hb2 : (post.envAt k g st.data).base 2 = g 19 :=
    Env.base_eq (env := post.envAt k g st.data) (b := g 19) (n := 8) rfl
  have hb3 : (post.envAt k g st.data).base 3 = g 20 :=
    Env.base_eq (env := post.envAt k g st.data) (b := g 20) (n := 8) rfl
  rw [hb1] at h18
  rw [hb2] at h19
  rw [hb3] at h20
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 32 := by rw [← hA.fixed.base]; bv_omega
  show [(g 17, 40), (g 18, 8), (g 19, 8), (g 20, 8)] = _
  rw [h17, h18, h19, h20]
  rfl

/-- **The regions of `post2`** are `frameRs`. -/
theorem post2_regions {O : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 32 O H post2 P g st rel) : post2.regions g = frameRs m0 := by
  have h18 := hA.m.labels (gotLabel "calloc") 1 rfl
  have h19 := hA.m.labels (gotLabel "posix_memalign") 2 rfl
  have h20 := hA.m.labels (gotLabel "memset") 3 rfl
  have hb1 : (post2.envAt k g st.data).base 1 = g 18 :=
    Env.base_eq (env := post2.envAt k g st.data) (b := g 18) (n := 8) rfl
  have hb2 : (post2.envAt k g st.data).base 2 = g 19 :=
    Env.base_eq (env := post2.envAt k g st.data) (b := g 19) (n := 8) rfl
  have hb3 : (post2.envAt k g st.data).base 3 = g 20 :=
    Env.base_eq (env := post2.envAt k g st.data) (b := g 20) (n := 8) rfl
  rw [hb1] at h18
  rw [hb2] at h19
  rw [hb3] at h20
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 32 := by rw [← hA.fixed.base]; bv_omega
  show [(g 17, 40), (g 18, 8), (g 19, 8), (g 20, 8)] = _
  rw [h17, h18, h19, h20]
  rfl


/-- The regions of an environment that are `frameRs` are the function's bytes. -/
theorem regions_ent (hpre : RtPre rt S σ0 m0) (hS : 32 ≤ S) {rs : List (BitVec 64 × Nat)}
    (he : rs = frameRs m0) {r : Nat} {b : BitVec 64} {n : Nat} (h : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, Ent σ0 S m0 (b + BitVec.ofNat 64 i) := by
  rw [he] at h
  exact (frame_facts hpre hS).1 _ (List.mem_of_getElem? h)

/-- The entry is well formed. -/
theorem entry_wf (hpre : RtPre rt S σ0 m0) (hS : 32 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  have he : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨h1, h2⟩ := frame_facts hpre hS
  exact wfro_of (by rw [he]; exact fun x hx => (h1 x hx).1)
    (by rw [he]; exact fun x hx i hi => ((h1 x hx).2 i hi).1) (by rw [he]; exact h2)

/-- **The entry.** -/
theorem entry_at (hpre : RtPre rt S σ0 m0) (hdf : m0.df = false) (hS : 32 ≤ S) :
    At2 k m0 32 (Out σ0 S m0) NoH entry (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ :=
  At2.entry2 (rest := []) (labs := gotLabs syms) (lw := gotWords 0 syms) (ret := 15)
    (ro := gotRo 0 3) (entry_wf hpre hS)
    (entryGot_words (rest := []) (syms := syms) (ret := 15) (k := k)
      (fun _ hl _ hi => (got hpre).1.byte hl hi))
    (fun _ _ _ hr i hi => (regions_ent hpre hS (entry_regions m0) hr).2 i hi |>.2) hdf

/-! ## Facts across the cuts -/

/-- A byte in the frame's first 32 bytes is on the scratch stack, and in the stack. -/
theorem inLim_scratch (hS0 : S ≤ (rspOf m0).toNat) (hS : 32 ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 32)) = true)
    {a : BitVec 64} (h : InLim env L a) :
    scratch m0 S a ∧ (rspOf m0).toNat - 32 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have h32 := rsp_sub (x := rspOf m0) (n := 32) (by omega)
  rw [he] at hb
  rcases q with ⟨_ | r, lo, hi⟩ <;> simp at hq' <;> simp [frameRs] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp only at h1 h2
  rw [h32] at h1 h2
  refine ⟨?_, by omega, by omega⟩
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A byte the walk wrote, in the frame's first 32 bytes, is the function's. -/
theorem inLim_ent (hpre : RtPre rt S σ0 m0) (hS : 32 ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 32)) = true)
    {a : BitVec 64} (h : InLim env L a) : Ent σ0 S m0 a := by
  have hS0 := hpre.1.1
  obtain ⟨-, h1, h2⟩ := inLim_scratch hS0 hS he hL h
  obtain ⟨hm, ho⟩ := stack_ok hpre (a := a) (by omega) (by omega)
  exact ent_of hpre hm ho (by omega)

/-- A byte the walk wrote is no byte of the runtime's GOT slots. -/
theorem inLim_not_got (hpre : RtPre rt S σ0 m0) (hS : 32 ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 32)) = true) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env L (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi h
  obtain ⟨⟨hS0, hS1, -⟩, -, -, -, -, hoff⟩ := hpre
  obtain ⟨-, h1, h2⟩ := inLim_scratch hS0 hS he hL h
  refine hoff l hl i hi ?_
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- The stack of a callee entered with RSP 32 bytes below the entry's: its `n` bytes below RSP and
its return address. -/
theorem stackOk_callee (hpre : RtPre rt S σ0 m0) {n : Nat} (hS : n + 32 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 32) (hk : ∀ a : BitVec 64, (rspOf m0).toNat - S ≤ a.toNat → a.toNat < (rspOf m0).toNat + 8 → (d.dmem.get? a).isSome) : StackOk d n := by
  have hS0 := hpre.1.1
  have h32 := rsp_sub (x := rspOf m0) (n := 32) (by omega)
  have h3 : (rspOf m0 - BitVec.ofNat 64 32 - BitVec.ofNat 64 n).toNat =
      (rspOf m0).toNat - 32 - n := by rw [rsp_sub (by omega), h32]
  refine ⟨by rw [hd, h32]; omega, by rw [hd, h32]; omega, fun i hi => ?_⟩
  rw [hd]
  have ht : (rspOf m0 - BitVec.ofNat 64 32 - BitVec.ofNat 64 n + BitVec.ofNat 64 i).toNat =
      (rspOf m0).toNat - 32 - n + i := by rw [toNat_add_ofNat _ _ (by omega), h3]
  exact hk _ (by omega) (by omega)

/-- A callee's scratch stack (entered with RSP 32 bytes below the entry's) is in the entry's stack
below the frame. -/
theorem scratch_low (hpre : RtPre rt S σ0 m0) (hS : Sp + 32 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 32) {a : BitVec 64} (ha : scratch d Sp a) :
    (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 32 := by
  have hS0 := hpre.1.1
  have h32 := rsp_sub (x := rspOf m0) (n := 32) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 32 - BitVec.ofNat 64 Sp).toNat =
      (rspOf m0).toNat - 32 - Sp := by rw [rsp_sub (by omega), h32]
  rw [inRange_iff (by omega), h3] at ha
  omega

/-- A callee's scratch stack is the function's outer memory. -/
theorem scratch_out (hpre : RtPre rt S σ0 m0) (hS : Sp + 32 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 32) {a : BitVec 64} (ha : scratch d Sp a) :
    Out σ0 S m0 a := by
  have hS0 := hpre.1.1
  have := scratch_low hpre hS hd ha
  refine .inr ?_
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **A callee's runtime precondition**: entered with RSP 32 bytes below the entry's. -/
theorem rtpre_callee (hpre : RtPre rt S σ0 m0) (hS : Sp + 32 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 32) (hk : Kept m0.dmem d.dmem)
    (hinv : rt.Inv σ0 d.dmem) (hgs : GotSlots σ0 d.dmem) : RtPre rt Sp σ0 d := by
  obtain ⟨⟨hS0, hS1, -⟩, -, hla, -, -, hoff⟩ := id hpre
  have h32 := rsp_sub (x := rspOf m0) (n := 32) (by omega)
  have h3 : (rspOf m0 - BitVec.ofNat 64 32 - BitVec.ofNat 64 Sp).toNat =
      (rspOf m0).toNat - 32 - Sp := by rw [rsp_sub (by omega), h32]
  have hin : ∀ a, scratchRet d Sp a → scratchRet m0 S a := fun a ha => by
    unfold scratchRet at ha ⊢
    rw [hd] at ha
    rw [inRange_iff (by omega), h3] at ha
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  refine ⟨stackOk_callee hpre hS hd (fun _ h1 h2 => hk _ (stack_ok hpre h1 h2).1), hinv,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun a ha ho => ?_, hgs,
    fun l hl i hi h => hoff l hl i hi (hin _ h)⟩
  unfold scratchRet at ha
  rw [hd] at ha
  rw [inRange_iff (by omega), h3] at ha
  exact (stack_ok hpre (a := a) (by omega) (by omega)).2 ho

/-- A byte of a block handed out from `m0` is not in the stack from the entry's scratch to its
return address. -/
theorem handed_not_stack (hpre : RtPre rt S σ0 m0) {σ1 : RtState} {d : MachineData} {p : BitVec 64}
    {n : Nat} (hH : Handed S σ0 σ1 (fun _ ↦ False) m0 d p n) {i : Nat} (hi : i < n)
    (h1 : (rspOf m0).toNat - S ≤ (p + BitVec.ofNat 64 i).toNat)
    (h2 : (p + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat + 8) : False := by
  obtain ⟨hm, ho⟩ := stack_ok hpre h1 h2
  rcases (hH.2.2 i hi).1 with h | h | h
  · exact ho h
  · rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · exact h

omit [Host] in
/-- An address of a block that does not wrap is one of its bytes. -/
theorem byte_of_inRange {p a : BitVec 64} {n : Nat} (hnw : NoWrap p n) (h : InRange p n a) :
    ∃ i < n, a = p + BitVec.ofNat 64 i := by
  rw [inRange_nat hnw] at h
  exact addr_of_range h.1 h.2

/-- The runtime at `σ1` in `d`: its invariant, its live blocks apart from its memory and mapped,
its GOT slots, its memory what it owned at the entry or what was not data memory then. -/
def RtAt (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (σ1 : RtState) (d : MachineData) :
    Prop :=
  rt.Inv σ1 d.dmem ∧ LiveApart σ1 d.dmem ∧ RtTail σ0 σ1 m0.dmem d.dmem ∧ ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a

/-- The runtime at `σ1` survives a change of memory outside its memory and its GOT slots. -/
theorem rtAt_of_same {σ1 : RtState} {d d' : MachineData} {W : BitVec 64 → Prop}
    (h : RtAt rt σ0 m0 σ1 d) (hk : Kept d.dmem d'.dmem) (hw : SameOutside d.dmem d'.dmem W)
    (hown : ∀ a, W a → ¬σ1.own a)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬W (gotAddr l + BitVec.ofNat 64 i)) :
    RtAt rt σ0 m0 σ1 d' :=
  ⟨rt.inv_frame σ1 _ _ h.1 fun a ha => hw a fun hW => hown a hW ha,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept h.2.1 hk,
    RtTail.frame h.2.2.1 hw hgot, h.2.2.2⟩

/-- After `posix_memalign`: DF clear, the hole as at the entry, the runtime at some `σ1`; RAX's low
half (ghost 21) is `0` and `out` (ghost 22) a block of `size` bytes handed out, aligned to `align`
and live, or it is not `0` and the live blocks are as they were. -/
def PostP (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ ∃ σ1, RtAt rt σ0 m0 σ1 d ∧
    (((g 21).setWidth 32 = 0 ∧ Handed S σ0 σ1 (fun _ ↦ False) m0 d (g 22) (reg m0 .rdi).toNat ∧
        (g 22).toNat % (reg m0 .rsi).toNat = 0 ∧
        σ1.live = (g 22, (reg m0 .rdi).toNat) :: σ0.live) ∨
      ((g 21).setWidth 32 ≠ 0 ∧ σ1.live = σ0.live))

/-- After `memset`: DF clear, the hole as at the entry, the block (ghost 22) handed out, aligned,
live and zero. -/
def Post2P (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ g 22 ≠ 0 ∧ BytesAt d.dmem (g 22) (List.replicate (reg m0 .rdi).toNat 0) ∧
    ∃ σ1, RtAt rt σ0 m0 σ1 d ∧ Handed S σ0 σ1 (fun _ ↦ False) m0 d (g 22) (reg m0 .rdi).toNat ∧
      (g 22).toNat % (reg m0 .rsi).toNat = 0 ∧ σ1.live = (g 22, (reg m0 .rdi).toNat) :: σ0.live

/-- The function's return, its contract's. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    (∃ σ', Allocated rt S σ0 σ' m0 st.data (reg st.data .rax) (reg m0 .rdi).toNat
      (fun p ↦ p.toNat % (reg m0 .rsi).toNat = 0) ∧
      (reg st.data .rax ≠ 0 →
        BytesAt st.data.dmem (reg st.data .rax) (List.replicate (reg m0 .rdi).toNat 0))) ∧
    st.data.df = false

/-- `Allocated` from a state with the same RSP and callee-saved registers, whose memory differs
from `m`'s only on the scratch stack, and which left the hole alone. -/
theorem allocated_of_scratch {d m m' : MachineData} {σ σ' : RtState} {p : BitVec 64} {n : Nat}
    {A A' : BitVec 64 → Prop} (hw : SameOutside m.dmem d.dmem (scratch m S))
    (hr : rspOf d = rspOf m) (hs : Saved m d) (hhk : HoleKept m d)
    (hA : A p → A' p) (h : Allocated rt S σ σ' d m' p n A) : Allocated rt S σ σ' m m' p n A' := by
  obtain ⟨⟨hsv, hinv, hla, hso, hown, hgs⟩, hres, hhk'⟩ := h
  have hsc : scratch d S = scratch m S := ProverX64V3Clmul.Runtime.scratch_congr hr
  have hk := hs.2
  have hun : ∀ a, (d.dmem.get? a).isNone → (m.dmem.get? a).isNone := fun a ha =>
    unm_of_kept hk ha
  refine ⟨⟨⟨fun r hr => (hsv.1 r hr).trans (hs.1 r hr), fun p hp h => hsv.2 p hp (hs.2 p h)⟩, hinv, hla, ?_, ?_, hgs⟩, ?_, hhk.trans hhk'⟩
  · refine (hw.trans hso).mono fun a ha => ?_
    rcases ha with ha | ha | ha | ha | ha
    · exact .inr (.inl ha)
    · exact .inl ha
    · rw [hsc] at ha; exact .inr (.inl ha)
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr (hun a ha)))
  · intro a ha
    rcases hown a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl (hun a h))
    · exact .inr (.inr h)
  · rcases hres with h | ⟨h0, hH, ha, hl⟩
    · exact .inl h
    · refine .inr ⟨h0, ⟨hH.1, hH.2.1, fun i hi => ?_⟩, hA ha, hl⟩
      obtain ⟨h1, h2, h3⟩ := hH.2.2 i hi
      refine ⟨h1.imp_right (Or.imp_left (hun _)), h2, ?_⟩
      unfold scratchRet at h3 ⊢
      rw [hr] at h3
      exact h3


/-! ## The walks -/

/-- **After `memset`**: the return, with the zeroed block. -/
theorem post2_step (hp : NativeRustcX64.Placed code k) (hpre : RtPre rt S σ0 m0) (hS : 32 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 32 (Out σ0 S m0) NoH post2 (Post2P rt σ0 S m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) st := by
  have hreg : (post2.envAt k g st.data).regions = frameRs m0 := post2_regions hA
  obtain ⟨hdf, hhk, hne, hz, σ1, ⟨hinv1, hla1, hgs1, hown1⟩, hH, hal, hl⟩ := hA.p
  have hS0 := hpre.1.1
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPost2 ⟨trivial, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  rintro st' ⟨hm, -, hpc⟩
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := []) (by decide +kernel)
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf rfl
  have hhk' : HoleKept m0 st'.data := fun a ha hn => by rw [hd]; exact hhk a ha hn
  have hrax : reg st'.data .rax = g 22 := hm.regs .rax (.var 22) rfl
  refine .done _ ⟨h1, h2, ⟨σ1, ⟨⟨rtPost_saved h3 fun _ h => h, by rw [hd]; exact hinv1, by rw [hd]; exact hla1,
    h4.mono fun a h => ?_, fun a ha => ?_, by rw [hd]; exact hgs1⟩,
    .inr ⟨by rw [hrax]; exact hne, ?_, by rw [hrax]; exact hal, by rw [hrax]; exact hl⟩, hhk'⟩,
    fun _ => by rw [hrax, hd]; exact hz⟩, hm.df.trans hdf⟩
  · rcases h with h | h | h | h
    · exact .inr (.inl (inLim_scratch hS0 hS hreg (L := post2.dirty ++ []) rfl h).1)
    · exact h.elim
    · rcases h with h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h ⊢
        omega
    · exact .inr (.inr (.inr h))
  · rcases hown1 a ha with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rw [hrax]
    exact ⟨by rw [hd]; exact hH.1, hH.2⟩

/-- **After `posix_memalign`**: the return of `0`, or `memset` of the block and the return. -/
theorem post_step (hp : NativeRustcX64.Placed code k) (hms : MemsetSpec Sp) (hS : Sp + 32 ≤ S)
    (hpre : RtPre rt S σ0 m0) (hn : 0 < (reg m0 .rdi).toNat) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 32 (Out σ0 S m0) NoH post (PostP rt σ0 S m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) st := by
  have hS32 : 32 ≤ S := by omega
  have hreg : (post.envAt k g st.data).regions = frameRs m0 := post_regions hA
  obtain ⟨hdf, hhk, σ1, hrt1, hcase⟩ := hA.p
  obtain ⟨hinv1, hla1, hgs1, hown1⟩ := hrt1
  have hS0 := hpre.1.1
  have h32 := rsp_sub (x := rspOf m0) (n := 32) (by omega)
  have hb0 : (post.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 32 :=
    Env.base_eq (env := post.envAt k g st.data) (n := 40) (by rw [hreg]; rfl)
  have hv22 : (post.envAt k g st.data).vars 22 = g 22 := rfl
  have hv21 : (post.envAt k g st.data).vars 21 = g 21 := rfl
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPost ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · -- the block: `memset(out, 0, size)`
    rintro st1 ⟨hm, hc, hpc⟩
    have hz : cZ.eval (post.envAt k g st.data) = true := by
      have := hc.1
      simp only [SBool.eval] at this
      exact this
    have hcz := (cZ_spec hz).symm
    rw [hv22, hv21] at hcz
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hcz
    obtain ⟨hne, h21⟩ := hcz
    obtain ⟨-, hH, hal, hlv⟩ := hcase.resolve_right fun h => h.1 h21
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 32 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (post.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]
      exact BitVec.add_zero _
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 32)]) (by decide +kernel)
    have hhk1 : HoleKept st.data st1.data := HoleKept.of_sameOutside hso1 fun _ h =>
      have he := inLim_ent hpre hS32 hreg (L := [(0, 0, 32)]) rfl h
      hA.kept.getRt (fun h => he.2 (.inl h)) he.1
    have hrdi : reg st1.data .rdi = g 22 := hm.regs .rdi (.var 22) rfl
    have hrsi : reg st1.data .rsi = 0 := hm.regs .rsi (.lit 0) rfl
    have hrdx : reg st1.data .rdx = reg m0 .rdi :=
      (hm.regs .rdx (.var 5) rfl).trans (hA.fixed.regs .rdi)
    have hkm : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hst : ∀ a : BitVec 64, (rspOf m0).toNat - S ≤ a.toNat → a.toNat < (rspOf m0).toNat + 8 → (st1.data.dmem.get? a).isSome :=
      fun a h1 h2 => hkm.getRt (stack_ok hpre h1 h2).2 (stack_ok hpre h1 h2).1
    -- the block is apart from the stack
    have hbs : ∀ i < (reg m0 .rdi).toNat, ¬((rspOf m0).toNat - S ≤ (g 22 + BitVec.ofNat 64 i).toNat ∧
        (g 22 + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat + 8) :=
      fun i hi h => handed_not_stack hpre hH hi h.1 h.2
    have hnw : NoWrap (g 22) (reg m0 .rdi).toNat := hH.2.1
    have hPc : (fun m ↦ MemsetPre m ∧ StackOk m Sp ∧ m.df = false) st1.data := by
      refine ⟨⟨stackOk_callee hpre (n := 0) (by omega) hrsp hst, ?_, ?_, ?_⟩,
        stackOk_callee hpre (by omega) hrsp hst, hm.df.trans hdf⟩
      · rw [hrdi, hrdx]; exact fun i hi => hk1 _ (hH.1 i hi)
      · rw [hrdi, hrdx]; exact hnw
      · rw [hrdi, hrdx]
        unfold Apart
        rw [hrsp, h32]
        refine Classical.byContradiction fun hc => ?_
        simp only [not_or, Nat.not_le] at hc
        have : ∃ i < (reg m0 .rdi).toNat, (rspOf m0).toNat - 32 ≤ (g 22).toNat + i ∧
            (g 22).toNat + i < (rspOf m0).toNat - 24 := by
          by_cases hg : (rspOf m0).toNat - 32 ≤ (g 22).toNat
          · exact ⟨0, hn, by omega, by omega⟩
          · exact ⟨(rspOf m0).toNat - 32 - (g 22).toNat, by omega, by omega, by omega⟩
        obtain ⟨i, hi, hi1, hi2⟩ := this
        exact hbs i hi (by rw [toNat_off hnw hi]; omega)
    -- what `memset` writes: the block and its scratch stack
    have hRc : ∀ a, (InRange (g 22) (reg m0 .rdi).toNat a ∨ scratch st1.data Sp a) → Out σ0 S m0 a ∨ Unm m0 a := by
      rintro a (ha | ha)
      · obtain ⟨i, hi, rfl⟩ := byte_of_inRange hnw ha
        rcases (hH.2.2 i hi).1 with h | h | h
        · exact .inl (.inl h)
        · exact .inr h
        · exact h.elim
      · exact .inl (scratch_out hpre hS hrsp ha)
    have hrt1 : RtAt rt σ0 m0 σ1 st1.data := by
      refine rtAt_of_same ⟨hinv1, hla1, hgs1, hown1⟩ hk1 hso1 (fun a ha ho => ?_)
        (inLim_not_got hpre hS32 hreg (L := [(0, 0, 32)]) rfl)
      have he := inLim_ent hpre hS32 hreg (L := [(0, 0, 32)]) rfl ha
      rcases hown1 a ho with h | h
      · exact he.2 (.inl h)
      · unfold Unm at h; have := he.1; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
    refine Eventually.bind (At2.call hA hm hpc hms hPc rfl (B := post2) (H' := NoH)
      (P' := Post2P rt σ0 S m0) (σ := []) (res := []) (resM := []) (p := 4)
      (lim := [(0, 0, 32)]) (clim := []) (cp := [])
      (Rc := fun a => InRange (g 22) (reg m0 .rdi).toNat a ∨ scratch st1.data Sp a)
      (by decide +kernel) ?_) fun st2 hA2 => post2_step hp hpre hS32 hA2
    rintro st2 ⟨⟨⟨dm, ⟨-, hbytes, hsoA, hsv⟩, hso2⟩, hk2⟩, hdf2⟩
    have hg22 : gC [] [] [] (post.envAt k g st.data) st2.data 22 = g 22 := rfl
    have hso : SameOutside st1.data.dmem st2.data.dmem
        (fun a => InRange (g 22) (reg m0 .rdi).toNat a ∨ scratch st1.data Sp a) := by
      have := hsoA.trans hso2
      rw [hrdi, hrdx] at this
      exact this
    -- `memset` writes the block and its scratch stack, both data memory at the call
    have hhk2 : HoleKept st1.data st2.data := HoleKept.of_sameOutside hso fun a ha => by
      rcases ha with ha | ha
      · obtain ⟨i, hi, rfl⟩ := byte_of_inRange hnw ha
        exact hk1 _ (hH.1 i hi)
      · have := scratch_low hpre hS hrsp ha
        exact hst _ (by omega) (by omega)
    rw [hrdi, hrdx, hrsi] at hbytes
    refine ⟨⟨hso.mono fun a ha => .inr (.inl ha), hRc, fun r b n' hr i hi ha => ?_, Kept.toRel hk2, hsv.1⟩,
      (fun c hc => by cases hc), fresh2_none (by decide : post2.rs.length ≤ 4),
      (fun q hq => by cases hq), (fun q hq => by cases hq),
      fun a hh => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) (hh.elim id False.elim)), ?_⟩
    · have he := (regions_ent hpre hS32 hreg hr).2 i hi
      rcases hRc _ ha with h | h
      · exact he.2 h
      · have := he.1
        unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    · -- `Post2P`
      refine ⟨hdf2, (hhk.trans hhk1).trans hhk2, ?_⟩
      rw [hg22]
      refine ⟨hne, fun i hi => ?_, σ1, rtAt_of_same hrt1 hk2 hso ?_ ?_,
        ⟨fun i hi => hk2 _ (hk1 _ (hH.1 i hi)), hH.2⟩, hal, hlv⟩
      · have hi' : i < (reg m0 .rdi).toNat := by simpa using hi
        rw [hso2 _ fun h => hbs i hi' (by have := scratch_low hpre hS hrsp h; omega)]
        have := hbytes i (by simpa using hi')
        simpa using this
      · rintro a (ha | ha) ho
        · obtain ⟨i, hi, rfl⟩ := byte_of_inRange hnw ha
          exact (hH.2.2 i hi).2.1 ho
        · have hsl := scratch_low hpre hS hrsp ha
          obtain ⟨hm0, ho0⟩ := stack_ok hpre (a := a) (by omega) (by omega)
          rcases hown1 a ho with h | h
          · exact ho0 h
          · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm0; cases hm0
      · rintro l hl i hi (ha | ha)
        · exact hgs1.1.2.1 _ (by rw [hlv]; exact List.mem_cons_self ..) l hl i hi ha
        · obtain ⟨hlo1, hlo2⟩ := scratch_low hpre hS hrsp ha
          refine hpre.2.2.2.2.2 l hl i hi ?_
          have hS1 := hpre.1.2.1
          unfold scratchRet
          rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
          have := Nat.sub_add_cancel hS0
          have := Nat.sub_add_cancel (show 32 ≤ (rspOf m0).toNat by omega)
          omega
  · -- the failure: RAX `0`
    intro st' ⟨hm, hc, hpc⟩
    obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := []) (by decide +kernel)
    have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf rfl
    have hhk' : HoleKept m0 st'.data := fun a ha hn => by rw [hd]; exact hhk a ha hn
    have hz : cZ.eval (post.envAt k g st.data) = false := by
      have := hc.1
      simp only [SBool.eval] at this
      exact this
    have hcz := (cZ_spec hz).symm
    rw [hv22, hv21] at hcz
    have hrax : reg st'.data .rax = 0 := hm.regs .rax (.lit 0) rfl
    have hl : σ1.live = σ0.live := by
      rcases hcase with ⟨h0, -, -, hl⟩ | ⟨-, hl⟩
      · have hne : g 22 ≠ 0 := (hla1.2.2 _ (by rw [hl]; exact List.mem_cons_self ..)).2.2.1
        rw [decide_eq_false hne, decide_eq_true h0] at hcz
        exact absurd hcz (by decide)
      · exact hl
    refine .done _ ⟨h1, h2, ⟨σ1, ⟨⟨rtPost_saved h3 fun _ h => h, by rw [hd]; exact hinv1, by rw [hd]; exact hla1,
      h4.mono fun a h => ?_, fun a ha => ?_, by rw [hd]; exact hgs1⟩, .inl ⟨hrax, hl⟩, hhk'⟩,
      fun h => absurd hrax h⟩, hm.df.trans hdf⟩
    · rcases h with h | h | h | h
      · exact .inr (.inl (inLim_scratch hS0 hS32 hreg (L := post.dirty ++ []) rfl h).1)
      · exact h.elim
      · rcases h with h | h
        · exact .inl h
        · refine .inr (.inl ?_)
          unfold scratch
          rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h ⊢
          omega
      · exact .inr (.inr (.inr h))
    · rcases hown1 a ha with h | h
      · exact .inl h
      · exact .inr (.inl h)

omit [Host] in
/-- A byte of the scratch stack is on the stack with the return address. -/
theorem scratch_ret {m : MachineData} {S : Nat} {a : BitVec 64} (h : scratch m S a) :
    scratchRet m S a := by
  unfold scratchRet
  unfold scratch InRange at h
  unfold InRange
  omega

/-- **The entry's walk**: the tail call of `calloc`, or the call of `posix_memalign` and what
follows it. -/
theorem entry_step (hp : NativeRustcX64.Placed code k) (hcal : CallocSpec rt S) (hpm : PosixMemalignSpec rt Sp)
    (hms : MemsetSpec Sp) (hS : Sp + 32 ≤ S) (hpre : RtPre rt S σ0 m0)
    (hn : 0 < (reg m0 .rdi).toNat) (hdf : m0.df = false) {j : Nat} (hj : (reg m0 .rsi).toNat = 2 ^ j)
    (h16 : (reg m0 .rsi).toNat ≤ (reg m0 .rdi).toNat → (reg m0 .rsi).toNat ≤ 16) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hS32 : 32 ≤ S := by omega
  have hA := entry_at (k := k) hpre hdf hS32
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨⟨hS0, hS1, -⟩, hinv0, -, -, hgs0, hoff⟩ := id hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h32 := rsp_sub (x := rspOf m0) (n := 32) (by omega)
  have hb0 : (entry.envAt k (g0 m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 32 :=
    Env.base_eq (env := entry.envAt k (g0 m0) m0) (n := 40) (by rw [hreg]; rfl)
  have hv4 : (entry.envAt k (g0 m0) m0).vars 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hv5 : (entry.envAt k (g0 m0) m0).vars 5 = reg m0 .rdi := hA.fixed.regs .rdi
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wEntry ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · -- the tail call of `calloc(size, 1)`
    intro st ⟨hm, hc, hpc⟩
    have hcA := (cA_spec hc.1).symm
    rw [hv4, hv5] at hcA
    simp only [decide_eq_true_eq] at hcA
    have h16 := h16 hcA
    have hk : Kept m0.dmem st.data.dmem := hm.kept_ro hA.wf
    have hw : SameOutside m0.dmem st.data.dmem (scratch m0 S) :=
      (hm.sameOutside_within hA.wf (lim := [(0, 0, 32)]) (by decide +kernel)).mono fun a h =>
        (inLim_scratch hS0 hS32 hreg (L := [(0, 0, 32)]) rfl h).1
    have hrsp : rspOf st.data = rspOf m0 := by
      rw [show rspOf st.data = _ from hm.regs .rsp (.ptr 0 32) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 32 = _
      rw [hb0]
      show rspOf m0 - BitVec.ofNat 64 32 + BitVec.ofNat 64 32 = _
      exact BitVec.sub_add_cancel _ _
    have hrdi : reg st.data .rdi = reg m0 .rdi := (hm.regs .rdi (.var 5) rfl).trans hv5
    have hrsi : reg st.data .rsi = BitVec.ofNat 64 1 := hm.regs .rsi (.lit 1) rfl
    have hsv : Saved m0 st.data := by
      refine ⟨fun r hr => ?_, hk⟩
      cases r <;> first
        | exact (hm.regs _ (.var _) rfl).trans (hA.fixed.regs _)
        | cases hr
    have hPc : RtPre rt S σ0 st.data :=
      ProverX64V3Clmul.Runtime.RtPre.of_same hpre hrsp hk hw
        (fun a ha ho => hpre.2.2.2.1 a (scratch_ret ha) ho)
        (fun l hl i hi h => hoff l hl i hi (scratch_ret h))
    have hnp : (reg st.data .rdi).toNat * (reg st.data .rsi).toNat = (reg m0 .rdi).toNat := by
      rw [hrdi, hrsi]; simp
    -- the walk writes only its frame, data memory at the entry
    have hhk0 : HoleKept m0 st.data := HoleKept.of_sameOutside
      (hm.sameOutside_within hA.wf (lim := [(0, 0, 32)]) (by decide +kernel)) fun _ h =>
        (inLim_ent hpre hS32 hreg (L := [(0, 0, 32)]) rfl h).1
    have hret : ∀ i < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) =
        m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) := fun i hi => hw _ fun h => by
      unfold scratch at h
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
        toNat_add_ofNat _ _ (by omega)] at h
      omega
    obtain ⟨d, pc⟩ := st
    simp only [Stop.Ok] at hpc
    subst hpc
    refine Eventually.mono (hcal σ0 d ⟨hPc, by rw [hnp]; exact hn, hm.df.trans hdf⟩)
      fun st' ⟨h1, h2, ⟨σ', hal, hz⟩, hdf'⟩ =>
        ⟨h1.trans (ProverX64V3Clmul.Runtime.retOf_congr hrsp hret), by rw [h2, hrsp], ⟨σ', ?_, ?_⟩,
          hdf'⟩
    · rw [hnp] at hal
      exact allocated_of_scratch hw hrsp hsv hhk0
        (fun ha => hj ▸ aligned_of_malloc ha (by omega) (hj ▸ hcA)) hal
    · intro hp0
      have := (hz hp0).2
      rw [hnp] at this
      exact this
  · -- the call of `posix_memalign`
    rintro st1 ⟨hm, -, hpc⟩
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 32 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]
      exact BitVec.add_zero _
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 32)]) (by decide +kernel)
    have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hinv0 fun a ha =>
      hso1 a fun h => (inLim_ent hpre hS32 hreg (L := [(0, 0, 32)]) rfl h).2 (.inl ha)
    have hgs := ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs0 hso1
      (inLim_not_got hpre hS32 hreg (L := [(0, 0, 32)]) rfl)
    have hPc := rtpre_callee hpre hS hrsp hk1 hinv hgs
    -- the arguments
    have hout : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 32 + BitVec.ofNat 64 8 := by
      show st1.data.regs.get64 .rdi = _
      rw [hm.regs .rdi (.ptr 0 8) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 8 = _
      rw [hb0]
      rfl
    have hout' : (reg st1.data .rdi).toNat = (rspOf m0).toNat - 24 := by
      rw [hout, toNat_add_ofNat _ _ (by rw [h32]; omega), h32]
      omega
    have hrsi : (reg st1.data .rsi).toNat = if 9 ≤ 2 ^ j then 2 ^ j else 8 := by
      show (st1.data.regs.get64 .rsi).toNat = _
      rw [hm.regs .rsi alignS rfl, alignS_spec, hv4, hj]
    have hrdx : reg st1.data .rdx = reg m0 .rdi := (hm.regs .rdx (.var 5) rfl).trans hv5
    have hob : ∀ i < 8, (rspOf m0).toNat - 24 ≤ (reg st1.data .rdi + BitVec.ofNat 64 i).toNat ∧
        (reg st1.data .rdi + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat - 16 := fun i hi => by
      rw [toNat_add_ofNat _ _ (by omega), hout']
      omega
    have hPre : PosixMemalignPre rt Sp σ0 st1.data ∧ st1.data.df = false := by
      refine ⟨⟨hPc, by rw [hrsi]; exact palign.1, fun i hi => ?_, by unfold NoWrap; omega,
        fun i hi => ⟨?_, ?_⟩, fun l hl i hi hin => ?_, by rw [hrdx]; exact hn⟩, hm.df.trans hdf⟩
      · exact hk1 _ (stack_ok hpre (a := reg st1.data .rdi + BitVec.ofNat 64 i)
          (by have := hob i hi; omega) (by have := hob i hi; omega)).1
      · exact (stack_ok hpre (a := reg st1.data .rdi + BitVec.ofNat 64 i) (by have := hob i hi; omega)
          (by have := hob i hi; omega)).2
      · unfold scratchRet
        rw [hrsp]
        have h3 : (rspOf m0 - BitVec.ofNat 64 32 - BitVec.ofNat 64 Sp).toNat =
            (rspOf m0).toNat - 32 - Sp := by rw [rsp_sub (by omega), h32]
        rw [inRange_iff (by omega), h3]
        have := hob i hi
        omega
      · rw [inRange_nat (by unfold NoWrap; omega), hout'] at hin
        refine hoff l hl i hi ?_
        unfold scratchRet
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
        omega
    have hb0' : (entry.envAt k (g0 m0) m0).regions[0]? =
        some (rspOf m0 - BitVec.ofNat 64 32, 40) := by rw [hreg]; rfl
    have hnwo : NoWrap (reg st1.data .rdi) 8 := by unfold NoWrap; omega
    refine Eventually.bind (At2.call hA.toRel hm hpc (hpm σ0) hPre rfl (B := post) (H' := NoH)
      (P' := PostP rt σ0 S m0) (σ := []) (res := [(.rax, 21)]) (resM := [(0, 8, 22)]) (p := 4)
      (lim := [(0, 0, 32)]) (clim := [(0, 8, 16)]) (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sp a ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 hA2 => post_step hp hms hS hpre hn hA2
    rintro st2 ⟨⟨σ', hres, hhk2⟩, hdf2⟩
    have hhk1 : HoleKept m0 st1.data := HoleKept.of_sameOutside hso1 fun _ h =>
      (inLim_ent hpre hS32 hreg (L := [(0, 0, 32)]) rfl h).1
    have hpost : RtPost rt Sp σ0 σ' (InRange (reg st1.data .rdi) 8) st1.data st2.data := by
      rcases hres with ⟨-, q, h, -⟩ | ⟨-, h, -⟩
      · exact h
      · exact ProverAsm.Runtime.X64.FinishGrow.rtpost_mono h fun _ h => h.elim
    have hown2 : ∀ a, σ'.own a → σ0.own a ∨ Unm m0 a := by
      intro a ha
      rcases hres with ⟨-, q, -, hng, -⟩ | ⟨-, h, -⟩
      · exact (hng a ha).imp_right (unm_of_kept hk1)
      · rcases h.2.2.2.2.1 a ha with h | h | h
        · exact .inl h
        · exact .inr (unm_of_kept hk1 h)
        · exact h.elim
    have hg22 : gC [] [(.rax, 21)] [(0, 8, 22)] (entry.envAt k (g0 m0) m0) st2.data 22 =
        word st2.data.dmem (reg st1.data .rdi) := by
      show word _ ((entry.envAt k (g0 m0) m0).base 0 + BitVec.ofNat 64 8) = _
      rw [hb0, hout]
    have hg21 : gC [] [(.rax, 21)] [(0, 8, 22)] (entry.envAt k (g0 m0) m0) st2.data 21 =
        reg st2.data .rax := rfl
    refine ⟨⟨hpost.2.2.2.1.mono fun a ha => ?_, fun a ha => ?_, fun r b n hr i hi ha => ?_,
        hpost.keep.map_rt (f := fun R a => (σ0.own a ∨ scratch st1.data Sp a ∨ (st1.data.dmem.get? a).isNone) ∧
          (R a ∨ Unm m0 a)) fun a h => ⟨.inl h, .inl h⟩, hpost.regs⟩,
      (fun c hc => by cases hc), fresh2_none (by decide : post.rs.length ≤ 4),
      (fun q hq => by cases hq), (fun q hq => by cases hq),
      fun a hh => .inl (covered_all (ex := exOf [(.rax, 21)] [(0, 8, 22)]) (gC_gok _ _ _ _ _)
        (by decide +kernel) (hh.elim id False.elim)), ?_⟩
    · -- the callee's footprint
      rcases ha with ha | ha | ha | ha
      · exact .inr (.inl (.inl ha))
      · exact .inr (.inl (.inr (.inl ha)))
      · refine .inl ⟨(0, 8, 16), List.mem_singleton_self _, _, 40, hb0', ?_, ?_⟩ <;>
        · rw [inRange_nat hnwo, hout'] at ha
          simp only
          rw [h32]
          omega
      · exact .inr (.inl (.inr (.inr ha)))
    · rcases ha with ha | ha | ha
      · exact .inl (.inl ha)
      · exact .inl (scratch_out hpre hS hrsp ha)
      · exact .inr (unm_of_kept hk1 ha)
    · have he := (regions_ent hpre hS32 hreg hr).2 i hi
      rcases ha with ha | ha | ha
      · exact he.2 (.inl ha)
      · exact he.2 (scratch_out hpre hS hrsp ha)
      · have := hk1 _ he.1
        rw [Option.isNone_iff_eq_none.mp ha] at this
        cases this
    · -- `PostP`
      refine ⟨hdf2, hhk1.trans hhk2, σ', ⟨hpost.2.1, hpost.2.2.1, hpost.tail, hown2⟩, ?_⟩
      rw [hg21, hg22]
      rcases hres with ⟨h0, q, -, -, hw, hH, hal, hlv⟩ | ⟨h0, -, hlv⟩
      · have hq : word st2.data.dmem (reg st1.data .rdi) = q := by
          rw [word_of_wordAt hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [hq]
        rw [hrdx] at hH hlv
        rw [hrsi] at hal
        refine .inl ⟨h0, ⟨hH.1, hH.2.1, fun i hi => ?_⟩, ?_, hlv⟩
        · obtain ⟨h1, h2, -⟩ := hH.2.2 i hi
          have h1' : σ0.own (q + BitVec.ofNat 64 i) ∨ Unm m0 (q + BitVec.ofNat 64 i) := by
            rcases h1 with h | h | h
            · exact .inl h
            · exact .inr (unm_of_kept hk1 h)
            · exact h.elim
          refine ⟨h1'.elim .inl fun h => .inr (.inl h), h2, fun hs => ?_⟩
          unfold scratchRet at hs
          rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hs
          exact RustAlloc.not_stack hpre h1' (by omega) (by omega)
        · rw [hj]
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans palign.2 (Nat.dvd_of_mod_eq_zero hal))
      · exact .inr ⟨h0, hlv⟩

end

/-- **`__rust_alloc_zeroed` meets `RustAllocZeroedSpec`**, from `calloc`'s contract with the same
stack, and `posix_memalign`'s and `memset`'s with 32 bytes less. -/
theorem rust_alloc_zeroed_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S Sp : Nat}
    (hcal : CallocSpec rt S) (hpm : PosixMemalignSpec rt Sp) (hms : MemsetSpec Sp)
    (hS : Sp + 32 ≤ S) : RustAllocZeroedSpec rt S := by
  rintro σ0 m0 ⟨hpre, hn, ⟨j, hj⟩, h16, hdf⟩
  rw [show Kraken.label! rustAllocZeroedLabel = Host.addrOf k from hp.label (j := 0) rfl]
  exact Eventually.mono (entry_step hp hcal hpm hms hS hpre hn hdf hj h16) fun _ h => h

end

#guard_axioms entry_step
#guard_axioms rust_alloc_zeroed_spec

end ProverAsm.Runtime.X64.RustAllocZeroed
