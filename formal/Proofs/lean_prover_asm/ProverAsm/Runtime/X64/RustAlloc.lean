module

public import ProverAsm.Runtime.RtTail
public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Runtime.X64.FinishGrow
public meta import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Runtime.LibcWitness.Bcmp
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
import Elf.X64.Sym.Cfg.RtPost
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc

/-!
# `__rust_alloc` (x86-64)

`__rust_alloc(size, align)` (RDI, RSI), Rust's `GlobalAlloc::alloc` for the `System` allocator,
is code of the pinned prover (`ProverX64V3Clmul.Isa.RustcRustAlloc`): for an alignment of at most
`16` and at most the size it jumps to `malloc(size)` (a tail call through `malloc`'s GOT slot);
otherwise it calls `posix_memalign(&out, max(align, 8), size)`, with `out` its own stack slot, and
returns `out`, or `0` when `posix_memalign` fails.

`rust_alloc_spec`: `RustAllocSpec` (`Bridge/ProverAsm/Statement/Runtime/Alloc.lean`) from the C
library's contracts, `MallocSpec` with the same stack and `PosixMemalignSpec` with 16 bytes less
(the pushed slot and the return address). `malloc`'s block is aligned to each power of two up to
`16` and at most the size (`MallocAligned`), so to `align`; `posix_memalign`'s to `max(align, 8)`,
a multiple of `align`. Both callees take the size unchanged, so `RustAllocSpec`'s `0 < size` is
their positive size. No instruction sets the direction flag, so the clear flag at the call is the
callees' and the one they leave is the return's.

The proof follows `FinishGrow.lean`: the cuts `entry` (the frame of 16 bytes, the GOT slots of
`malloc` and `posix_memalign`) and `post`, after the call of `posix_memalign`.
-/

namespace ProverAsm.Runtime.X64.RustAlloc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Isa.RustcRustAlloc
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat toNat_off unm_of_kept
  wfro_of word_at)

set_option Elab.async false

public section

@[expose] public section

/-- The entry: the frame (the pushed slot and the callee's return slot, 16 bytes), regions 1 and 2
the GOT slots of `malloc` and `posix_memalign`; the call of `posix_memalign` returns to directive
19. -/
def entry : Cut2 := Cut2.entryGot 16 [] ["malloc", "posix_memalign"] 19

/-- After the call of `posix_memalign`: RAX its result (ghost 20), `out` (the frame at 8) the block
it stored (ghost 21). -/
def post : Cut2 where
  i := 19
  rs := [(17, 24), (18, 8), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12),
    (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]
  words := [⟨0, 16, 8, .var 16⟩, ⟨0, 8, 8, .var 21⟩, ⟨1, 0, 8, .label "malloc"⟩,
    ⟨2, 0, 8, .label "posix_memalign"⟩]
  dirty := [(0, 0, 16)]
  labels := [(gotLabel "malloc", 1), (gotLabel "posix_memalign", 2)]
  ro := [1, 2]

sym_walk wEntry := run code (jumpTable code) [] entry.i entry.S

sym_walk wPost := run code (jumpTable code) [] post.i post.S

/-- The alignment test: `align < 17 ∧ align ≤ size` takes `malloc`. -/
def c1 : SBool := .cmp .ult .W64 (.var 4) (.lit 17)

/-- `align ≤ size`. -/
def c2 : SBool := .or (.cmp .ult .W64 (.var 4) (.var 5)) (.cmp .eq .W64 (.var 4) (.var 5))

/-- The branch's condition, `testb %cl, %al` of `setb` and `setbe`: zero when `posix_memalign` is
called. -/
def cA : SBool :=
  .cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 (.var 0) (.ite c1 (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.var 2) (.ite c2 (.lit 1) (.lit 0)))) (.lit 0)

/-- `posix_memalign`'s alignment (RSI at its call): `align`, at least `8`. -/
def alignS : Sym := .ite (.not (.cmp .ult .W64 (.var 4) (.lit 9))) (.var 4) (.lit 8)

/-- The test of `posix_memalign`'s result, `testl %eax, %eax`. -/
def cZ : SBool := .cmp .eq .W32 (.bin .and .W32 (.var 20) (.var 20)) (.lit 0)

end

/-! ## The leaves' conditions -/

theorem ite01 (c : Bool) :
    BitVec.setWidth 8 (if c = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) =
      if c = true then 1#8 else 0#8 := by
  cases c <;> rfl

theorem cA_spec [Kraken.Labels] {env : Env} {b : Bool} (h : cA.eval env = b) :
    b = !(decide ((env.vars 4).toNat < 17) && decide ((env.vars 4).toNat ≤ (env.vars 5).toNat)) := by
  subst h
  have e1 : c1.eval env = decide ((env.vars 4).toNat < 17) := by
    simp only [c1, SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
      BitVec.ult, BitVec.toNat_ofNat]
  have e2 : c2.eval env = decide ((env.vars 4).toNat ≤ (env.vars 5).toNat) := by
    simp only [c2, SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
      BitVec.ult]
    by_cases h : (env.vars 4).toNat < (env.vars 5).toNat
    · simp [h, show (env.vars 4).toNat ≤ (env.vars 5).toNat by omega]
    · by_cases h' : env.vars 4 = env.vars 5
      · simp [h']
      · have : ¬(env.vars 4).toNat ≤ (env.vars 5).toNat := fun hh =>
          h' (BitVec.eq_of_toNat_eq (by omega))
        simp [h, h', this]
  simp only [cA, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits,
    setWidth_replaceLow, e1, e2]
  generalize decide ((env.vars 4).toNat < 17) = x
  generalize decide ((env.vars 4).toNat ≤ (env.vars 5).toNat) = y
  cases x <;> cases y <;> decide

theorem cZ_spec [Kraken.Labels] {env : Env} {b : Bool} (h : cZ.eval env = b) :
    b = decide ((env.vars 20).setWidth 32 = 0) := by
  subst h
  simp only [cZ, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, Width.bits,
    BitVec.and_self]
  rw [show ∀ y : BitVec 32, BitVec.setWidth 32 (ext Width.W32 y) = y from fun y => low_ext .W32 y]
  by_cases hy : BitVec.setWidth 32 (env.vars 20) = 0#32 <;> simp [hy]

theorem alignS_spec [Kraken.Labels] {env : Env} :
    (alignS.eval env).toNat = if 9 ≤ (env.vars 4).toNat then (env.vars 4).toNat else 8 := by
  simp only [alignS, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
    BitVec.ult]
  by_cases h : 9 ≤ (env.vars 4).toNat
  · simp [h, show ¬(env.vars 4).toNat < 9 by omega]
  · simp [h, show (env.vars 4).toNat < 9 by omega]

/-- A power of two below `17` that is at most `n` is one of `MallocAligned`'s. -/
theorem aligned_of_malloc {n j : Nat} {p : BitVec 64} (h : MallocAligned n p) (h17 : 2 ^ j < 17)
    (hn : 2 ^ j ≤ n) : p.toNat % 2 ^ j = 0 := by
  have hj : j ≤ 4 := by
    apply Classical.byContradiction
    intro hj
    have : 2 ^ 5 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact h j hj hn

/-- `posix_memalign`'s alignment is a power of two of at least `8`, a multiple of `align`. -/
theorem palign {j : Nat} :
    (∃ k, 3 ≤ k ∧ (if 9 ≤ 2 ^ j then 2 ^ j else 8) = 2 ^ k) ∧
      2 ^ j ∣ (if 9 ≤ 2 ^ j then 2 ^ j else 8) := by
  by_cases h : 9 ≤ 2 ^ j
  · simp only [h, ↓reduceIte]
    refine ⟨⟨j, ?_, rfl⟩, Nat.dvd_refl _⟩
    apply Classical.byContradiction
    intro hj
    have : 2 ^ j ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · simp only [h, ↓reduceIte]
    refine ⟨⟨3, Nat.le_refl _, rfl⟩, ?_⟩
    have hj : j ≤ 3 := by
      apply Classical.byContradiction
      intro hj
      have : 2 ^ 4 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact Nat.pow_dvd_pow 2 hj

/-- A word of mapped memory holding `v`. -/
theorem word_of_wordAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    word d a = BitVec.ofNat 64 v := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := fun i hi ↦ by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h.1 i hi)
    rw [hy]
    rfl
  unfold word
  rw [loadInt_of_get? d a 8 _ hget, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast,
    ← ProverAsm.Runtime.LibcWitness.wordOf_eq_ofBytes, h.2]

/-! ## The function's memory -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sp : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The function's outer memory: the runtime's at the entry, the stack below the frame. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 16) a

/-- A byte the function owns at the entry: data memory, not outer memory. -/
def Ent (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬Out σ0 S m0 a

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The regions of every cut: the frame, the GOT slots of `malloc` and `posix_memalign`. -/
def frameRs (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m0 - BitVec.ofNat 64 16, 24), (gotAddr "malloc", 8), (gotAddr "posix_memalign", 8)]

omit [Host] in
theorem raGot_sub : ["malloc", "posix_memalign"].Sublist runtimeSyms := by decide

/-- The GOT slots of `malloc` and `posix_memalign` (`RtPre.gotAt`). -/
theorem got (hpre : RtPre rt S σ0 m0) :
    GotAt m0 S [] ["malloc", "posix_memalign"] ∧
      ∀ l ∈ ["malloc", "posix_memalign"], ∀ i < 8, ¬σ0.own (gotAddr l + BitVec.ofNat 64 i) :=
  hpre.gotAt raGot_sub fun x hx => by cases hx

/-- The stack's bytes, the return address's included, are data memory and not the runtime's. -/
theorem stack_ok (hpre : RtPre rt S σ0 m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, hscr, -⟩ := hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  refine ⟨hmap i hi, hscr _ ?_⟩
  unfold scratchRet InRange
  rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- **A byte is the function's** when it is data memory, not the runtime's and not in the stack
below the frame. -/
theorem ent_of (hpre : RtPre rt S σ0 m0) {a : BitVec 64} (hmap : (m0.dmem.get? a).isSome)
    (hown : ¬σ0.own a)
    (hst : ¬((rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 16)) :
    Ent σ0 S m0 a := by
  have hS0 := hpre.1.1
  refine ⟨hmap, fun h => h.elim hown fun hb => hst ?_⟩
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hb
  omega

/-- A byte the runtime owned or that was not data memory is not on the stack. -/
theorem not_stack (hpre : RtPre rt S σ0 m0) {a : BitVec 64} (h : σ0.own a ∨ Unm m0 a)
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : False := by
  obtain ⟨hm, ho⟩ := stack_ok hpre h1 h2
  rcases h with h | h
  · exact ho h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- **The regions of the cuts are the function's**, do not wrap and are pairwise apart. -/
theorem frame_facts (hpre : RtPre rt S σ0 m0) (hS : 16 ≤ S) :
    (∀ x ∈ frameRs m0, NoWrap x.1 x.2 ∧ ∀ i < x.2, Ent σ0 S m0 (x.1 + BitVec.ofNat 64 i)) ∧
      (frameRs m0).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre
  obtain ⟨hgot, hgown⟩ := got hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hlo16 := rsp_sub (x := rspOf m0) (n := 16) (by omega)
  obtain ⟨-, hnwm, hapm, -⟩ := hgot.1 "malloc" (by simp)
  obtain ⟨-, hnwr, hapr, -⟩ := hgot.1 "posix_memalign" (by simp)
  have hmr := hgot.2
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, List.Pairwise.nil, and_true] at hmr
  unfold Apart at hapm hapr hmr
  unfold NoWrap at hnwm hnwr
  rw [hlo] at hapm hapr
  have hslot : ∀ l ∈ ["malloc", "posix_memalign"], ∀ i < 8,
      Ent σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
    intro l hl i hi
    obtain ⟨-, hnw, hap, -⟩ := hgot.1 l hl
    have ht := toNat_off hnw hi
    unfold Apart at hap
    rw [hlo] at hap
    exact ent_of hpre (GotAt.mapped hgot hl i hi) (hgown l hl i hi) (by omega)
  refine ⟨?_, ?_⟩
  · simp only [frameRs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by unfold NoWrap; rw [hlo16]; omega, fun i hi => ?_⟩,
      ⟨hnwm, hslot "malloc" (by simp)⟩, ⟨hnwr, hslot "posix_memalign" (by simp)⟩⟩
    have ht : (rspOf m0 - BitVec.ofNat 64 16 + BitVec.ofNat 64 i).toNat =
        (rspOf m0).toNat - 16 + i := by
      rw [toNat_add_ofNat _ _ (by omega), hlo16]
    obtain ⟨hm, ho⟩ := stack_ok hpre (a := rspOf m0 - BitVec.ofNat 64 16 + BitVec.ofNat 64 i)
      (by omega) (by omega)
    exact ent_of hpre hm ho (by omega)
  · simp only [frameRs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Apart, List.Pairwise.nil, and_true, false_implies,
      implies_true]
    rw [hlo16]
    omega

/-! ## The cuts' regions -/

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 :=
  entryG m0 16 (gotLabs ["malloc", "posix_memalign"])

/-- The entry's regions are `frameRs`. -/
theorem entry_regions (m0 : MachineData) : entry.regions (g0 m0) = frameRs m0 := by
  show [(g0 m0 17, 24), (g0 m0 18, 8), (g0 m0 19, 8)] = _
  have h18 : g0 m0 18 = gotAddr "malloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  have h19 : g0 m0 19 = gotAddr "posix_memalign" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  rw [h18, h19, g0, entryG_low (by decide)]
  rfl

/-- **The regions of `post`** are `frameRs`. -/
theorem post_regions {O : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 16 O H post P g st rel) : post.regions g = frameRs m0 := by
  have h18 := hA.m.labels (gotLabel "malloc") 1 rfl
  have h19 := hA.m.labels (gotLabel "posix_memalign") 2 rfl
  have hb1 : (post.envAt k g st.data).base 1 = g 18 :=
    Env.base_eq (env := post.envAt k g st.data) (b := g 18) (n := 8) rfl
  have hb2 : (post.envAt k g st.data).base 2 = g 19 :=
    Env.base_eq (env := post.envAt k g st.data) (b := g 19) (n := 8) rfl
  rw [hb1] at h18
  rw [hb2] at h19
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 16 := by rw [← hA.fixed.base]; bv_omega
  show [(g 17, 24), (g 18, 8), (g 19, 8)] = _
  rw [h17, h18, h19]
  rfl

/-- The regions of an environment that are `frameRs` are the function's bytes. -/
theorem regions_ent (hpre : RtPre rt S σ0 m0) (hS : 16 ≤ S) {rs : List (BitVec 64 × Nat)}
    (he : rs = frameRs m0) {r : Nat} {b : BitVec 64} {n : Nat} (h : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, Ent σ0 S m0 (b + BitVec.ofNat 64 i) := by
  rw [he] at h
  exact (frame_facts hpre hS).1 _ (List.mem_of_getElem? h)

/-- The entry is well formed. -/
theorem entry_wf (hpre : RtPre rt S σ0 m0) (hS : 16 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  have he : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨h1, h2⟩ := frame_facts hpre hS
  exact wfro_of (by rw [he]; exact fun x hx => (h1 x hx).1)
    (by rw [he]; exact fun x hx i hi => ((h1 x hx).2 i hi).1) (by rw [he]; exact h2)

/-- **The entry.** -/
theorem entry_at (hpre : RtPre rt S σ0 m0) (hdf : m0.df = false) (hS : 16 ≤ S) :
    At2 k m0 16 (Out σ0 S m0) NoH entry (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ :=
  At2.entry2 (rest := []) (labs := gotLabs ["malloc", "posix_memalign"])
    (lw := gotWords 0 ["malloc", "posix_memalign"]) (ret := 19) (ro := gotRo 0 2)
    (entry_wf hpre hS)
    (entryGot_words (rest := []) (syms := ["malloc", "posix_memalign"]) (ret := 19) (k := k)
      (fun _ hl _ hi => (got hpre).1.byte hl hi))
    (fun _ _ _ hr i hi => (regions_ent hpre hS (entry_regions m0) hr).2 i hi |>.2) hdf

/-! ## Facts across the cuts -/

/-- The ranges a cut's walk may write: the frame's 24 bytes. -/
def okq (q : Nat × Nat × Nat) : Bool := q.1 == 0 && decide (q.2.2 ≤ 24)

/-- A byte a walk wrote is the function's. -/
theorem inLim_ent (hpre : RtPre rt S σ0 m0) (hS : 16 ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)} (hL : L.all okq = true)
    {a : BitVec 64} (h : InLim env L a) : Ent σ0 S m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have hsz : q.2.2 ≤ sz := by
    rw [he] at hb
    rcases q with ⟨_ | r, lo, hi⟩ <;> dsimp only at hq' ⊢ <;> simp [okq] at hq' <;>
      simp [frameRs] at hb <;> omega
  obtain ⟨hnw, hent⟩ := regions_ent hpre hS he hb
  unfold NoWrap at hnw
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  exact hent i hi

/-- A byte the walk wrote, in the frame's first 16 bytes, is on the scratch stack. -/
theorem inLim_scratch (hS0 : S ≤ (rspOf m0).toNat) (hS : 16 ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 16)) = true)
    {a : BitVec 64} (h : InLim env L a) :
    scratch m0 S a ∧ (rspOf m0).toNat - 16 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have h16 := rsp_sub (x := rspOf m0) (n := 16) (by omega)
  rw [he] at hb
  rcases q with ⟨_ | r, lo, hi⟩ <;> simp at hq' <;> simp [frameRs] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp only at h1 h2
  rw [h16] at h1 h2
  refine ⟨?_, by omega, by omega⟩
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A byte a walk wrote is no byte of the runtime's GOT slots. -/
theorem inLim_not_got (hpre : RtPre rt S σ0 m0) (hS : 16 ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 16)) = true) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env L (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi h
  obtain ⟨⟨hS0, hS1, -⟩, -, -, -, -, hoff⟩ := hpre
  obtain ⟨-, h1, h2⟩ := inLim_scratch hS0 hS he hL h
  refine hoff l hl i hi ?_
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **A callee's stack**: entered with RSP 16 bytes below the entry's. -/
theorem rtpre_callee (hpre : RtPre rt S σ0 m0) (hS : Sp + 16 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 16) (hk : Kept m0.dmem d.dmem)
    (hinv : rt.Inv σ0 d.dmem) (hgs : GotSlots σ0 d.dmem) : RtPre rt Sp σ0 d := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, hla, -, -, hoff⟩ := id hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h16 := rsp_sub (x := rspOf m0) (n := 16) (by omega)
  have h3 : (rspOf m0 - BitVec.ofNat 64 16 - BitVec.ofNat 64 Sp).toNat =
      (rspOf m0).toNat - 16 - Sp := by rw [rsp_sub (by omega), h16]
  have hin : ∀ a, scratchRet d Sp a → scratchRet m0 S a := fun a ha => by
    unfold scratchRet at ha ⊢
    rw [hd] at ha
    rw [inRange_iff (by omega), h3] at ha
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  refine ⟨⟨by rw [hd, h16]; omega, by rw [hd, h16]; omega, fun i hi => ?_⟩, hinv,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun a ha ho => ?_, hgs,
    fun l hl i hi h => hoff l hl i hi (hin _ h)⟩
  · have := hk _ (hmap (S - 16 - Sp + i) (by omega))
    have he : rspOf m0 - BitVec.ofNat 64 16 - BitVec.ofNat 64 Sp + BitVec.ofNat 64 i =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 16 - Sp + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [h3]; omega), h3, toNat_add_ofNat _ _ (by omega), hlo]
      omega
    rw [hd, he]
    exact this
  · unfold scratchRet at ha
    rw [hd] at ha
    rw [inRange_iff (by omega), h3] at ha
    exact (stack_ok hpre (a := a) (by omega) (by omega)).2 ho

/-- A callee's scratch stack is the function's outer memory. -/
theorem scratch_out (hpre : RtPre rt S σ0 m0) (hS : Sp + 16 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 16) {a : BitVec 64} (ha : scratch d Sp a) :
    Out σ0 S m0 a := by
  have hS0 := hpre.1.1
  have h16 := rsp_sub (x := rspOf m0) (n := 16) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 16 - BitVec.ofNat 64 Sp).toNat =
      (rspOf m0).toNat - 16 - Sp := by rw [rsp_sub (by omega), h16]
  rw [inRange_iff (by omega), h3] at ha
  refine .inr ?_
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- The runtime at `σ1` in `d`: its invariant, its live blocks apart from its memory and mapped,
its GOT slots, its memory what it owned at the entry or what was not data memory then. -/
def RtAt (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (σ1 : RtState) (d : MachineData) :
    Prop :=
  rt.Inv σ1 d.dmem ∧ LiveApart σ1 d.dmem ∧ RtTail σ0 σ1 m0.dmem d.dmem ∧ ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a

/-- After `posix_memalign`: DF clear, the hole as at the entry, the runtime at some `σ1`; RAX's low
half (ghost 20) is `0` and `out` (ghost 21) a block of `size` bytes handed out, aligned to `align`
and live, or it is not `0` and the live blocks are as they were. -/
def PostP (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ ∃ σ1, RtAt rt σ0 m0 σ1 d ∧
    (((g 20).setWidth 32 = 0 ∧ Handed S σ0 σ1 (fun _ ↦ False) m0 d (g 21) (reg m0 .rdi).toNat ∧
        (g 21).toNat % (reg m0 .rsi).toNat = 0 ∧
        σ1.live = (g 21, (reg m0 .rdi).toNat) :: σ0.live) ∨
      ((g 20).setWidth 32 ≠ 0 ∧ σ1.live = σ0.live))

/-- The function's return, its contract's. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    (∃ σ', Allocated rt S σ0 σ' m0 st.data (reg st.data .rax) (reg m0 .rdi).toNat
      (fun p ↦ p.toNat % (reg m0 .rsi).toNat = 0)) ∧ st.data.df = false

/-- `Allocated` from a state with the same memory, RSP and callee-saved registers. -/
theorem allocated_of_same {d m m' : MachineData} {σ σ' : RtState} {p : BitVec 64} {n : Nat}
    {A A' : BitVec 64 → Prop} (hd : d.dmem = m.dmem) (hr : rspOf d = rspOf m) (hs : Saved m d)
    (hA : A p → A' p) (h : Allocated rt S σ σ' d m' p n A) : Allocated rt S σ σ' m m' p n A' := by
  obtain ⟨⟨hsv, hinv, hla, hso, hown, hgs⟩, hres, hhk⟩ := h
  have hsc : scratch d S = scratch m S := ProverX64V3Clmul.Runtime.scratch_congr hr
  refine ⟨⟨⟨fun r hr => (hsv.1 r hr).trans (hs.1 r hr), fun p hp h => hsv.2 p hp (hs.2 p h)⟩, hinv, hla, ?_, ?_, hgs⟩, ?_, fun p hp hn => hhk p hp (by rw [hd]; exact hn)⟩
  · rw [hd, hsc] at hso
    exact hso
  · rw [hd] at hown
    exact hown
  · rcases hres with h | ⟨h0, hH, ha, hl⟩
    · exact .inl h
    · refine .inr ⟨h0, ?_, hA ha, hl⟩
      unfold Handed scratchRet at hH ⊢
      rw [hd, hr] at hH
      exact hH

/-! ## The walks -/

/-- **After `posix_memalign`**: the return, with its block or `0`. -/
theorem post_step (hp : NativeRustcX64.Placed code k) (hpre : RtPre rt S σ0 m0) (hS : 16 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 16 (Out σ0 S m0) NoH post (PostP rt σ0 S m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) st := by
  have hreg : (post.envAt k g st.data).regions = frameRs m0 := post_regions hA
  obtain ⟨hdf, hhk, σ1, ⟨hinv1, hla1, hgs1, hown1⟩, hcase⟩ := hA.p
  have hS0 := hpre.1.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  -- the return, either leaf: no write, the frame and the outer memory as `RtPost` allows
  have hret : ∀ {S' : SState} {st' : MachineState},
      Match (post.envAt k g st.data) S' st'.data →
      st'.pc = Int64.ofBitVec ((Sym.var 16).eval (post.envAt k g st.data)) →
      exitOk 16 post.toCut S' (.var 16) [] = true → S'.mem = [] →
      st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ st'.data.df = false ∧
        RtPost rt S σ0 σ1 (fun _ ↦ False) m0 st'.data ∧ Kept st.data.dmem st'.data.dmem ∧
        HoleKept m0 st'.data := by
    intro S' st' hm hpc hok hmem
    obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
    have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
    have hk : Kept st.data.dmem st'.data.dmem := by rw [hd]; exact fun _ h => h
    have hhk' : HoleKept m0 st'.data := fun p hp hn => by rw [hd]; exact hhk p hp hn
    refine ⟨h1, h2, hm.df.trans hdf, ⟨rtPost_saved h3 fun _ h => h, by rw [hd]; exact hinv1, by rw [hd]; exact hla1,
      h4.mono fun a h => ?_, fun a ha => ?_, by rw [hd]; exact hgs1⟩, hk, hhk'⟩
    · rcases h with h | h | h | h
      · exact .inr (.inl (inLim_scratch hS0 hS hreg (L := [(0, 0, 16)]) rfl
          (by simpa [post] using h)).1)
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
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPost ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · -- the failure: RAX `0`
    intro st' ⟨hm, hc, hpc⟩
    obtain ⟨h1, h2, hdf', hpost, -, hhk'⟩ := hret hm hpc (by decide +kernel) rfl
    have hz : cZ.eval (post.envAt k g st.data) = false := by
      have := hc.1
      simp only [SBool.eval, Bool.not_eq_true'] at this
      exact this
    have h20 : (g 20).setWidth 32 ≠ 0 := of_decide_eq_false (cZ_spec hz).symm
    have hrax : reg st'.data .rax = 0 := hm.regs .rax (.lit 0) rfl
    rcases hcase with ⟨h0, -⟩ | ⟨-, hl⟩
    · exact absurd h0 h20
    exact .done _ ⟨h1, h2, ⟨σ1, hpost, .inl ⟨hrax, hl⟩, hhk'⟩, hdf'⟩
  · -- the block
    intro st' ⟨hm, hc, hpc⟩
    obtain ⟨h1, h2, hdf', hpost, hk, hhk'⟩ := hret hm hpc (by decide +kernel) rfl
    have hz : cZ.eval (post.envAt k g st.data) = true := by
      have := hc.1
      simp only [SBool.eval, Bool.not_eq_false'] at this
      exact this
    have h20 : (g 20).setWidth 32 = 0 := of_decide_eq_true (cZ_spec hz).symm
    have hrax : reg st'.data .rax = g 21 := hm.regs .rax (.var 21) rfl
    rcases hcase with ⟨-, hH, hal, hl⟩ | ⟨h0, -⟩
    · have hne : g 21 ≠ 0 := (hla1.2.2 _ (by rw [hl]; exact List.mem_cons_self ..)).2.2.1
      refine .done _ ⟨h1, h2, ⟨σ1, hpost, .inr ⟨by rw [hrax]; exact hne, ?_, ?_, ?_⟩, hhk'⟩, hdf'⟩
      · rw [hrax]
        exact ⟨fun i hi => hk _ (hH.1 i hi), hH.2.1, hH.2.2⟩
      · rw [hrax]; exact hal
      · rw [hrax]; exact hl
    · exact absurd h20 h0

/-- **The entry's walk**: the tail call of `malloc`, or the call of `posix_memalign` and the
return after it. -/
theorem entry_step (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt S) (hpm : PosixMemalignSpec rt Sp)
    (hS : Sp + 16 ≤ S) (hpre : RtPre rt S σ0 m0) (hpos : 0 < (reg m0 .rdi).toNat)
    (hdf : m0.df = false) {j : Nat}
    (hj : (reg m0 .rsi).toNat = 2 ^ j) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hS16 : 16 ≤ S := by omega
  have hA := entry_at (k := k) hpre hdf hS16
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨⟨hS0, hS1, -⟩, hinv0, -, -, hgs0, hoff⟩ := id hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h16 := rsp_sub (x := rspOf m0) (n := 16) (by omega)
  have hb0 : (entry.envAt k (g0 m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 16 :=
    Env.base_eq (env := entry.envAt k (g0 m0) m0) (n := 24) (by rw [hreg]; rfl)
  have hv4 : (entry.envAt k (g0 m0) m0).vars 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hv5 : (entry.envAt k (g0 m0) m0).vars 5 = reg m0 .rdi := hA.fixed.regs .rdi
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wEntry ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · -- the call of `posix_memalign`
    rintro st1 ⟨hm, -, hpc⟩
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 16 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]
      exact BitVec.add_zero _
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 16)]) (by decide +kernel)
    have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hinv0 fun a ha =>
      hso1 a fun h => (inLim_ent hpre hS16 hreg (L := [(0, 0, 16)]) rfl h).2 (.inl ha)
    have hgs := ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs0 hso1
      (inLim_not_got hpre hS16 hreg (L := [(0, 0, 16)]) rfl)
    have hPc := rtpre_callee hpre hS hrsp hk1 hinv hgs
    -- the arguments
    have hout : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 16 + BitVec.ofNat 64 8 := by
      show st1.data.regs.get64 .rdi = _
      rw [hm.regs .rdi (.ptr 0 8) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 8 = _
      rw [hb0]
      rfl
    have hout' : (reg st1.data .rdi).toNat = (rspOf m0).toNat - 8 := by
      rw [hout, toNat_add_ofNat _ _ (by rw [h16]; omega), h16]
      omega
    have hrsi : (reg st1.data .rsi).toNat = if 9 ≤ 2 ^ j then 2 ^ j else 8 := by
      show (st1.data.regs.get64 .rsi).toNat = _
      rw [hm.regs .rsi alignS rfl, alignS_spec, hv4, hj]
    have hrdx : reg st1.data .rdx = reg m0 .rdi := (hm.regs .rdx (.var 5) rfl).trans hv5
    have hob : ∀ i < 8, (rspOf m0).toNat - 8 ≤ (reg st1.data .rdi + BitVec.ofNat 64 i).toNat ∧
        (reg st1.data .rdi + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat := fun i hi => by
      rw [toNat_add_ofNat _ _ (by omega), hout']
      omega
    have hPre : PosixMemalignPre rt Sp σ0 st1.data ∧ st1.data.df = false := by
      refine ⟨⟨hPc, by rw [hrsi]; exact palign.1, fun i hi => ?_, by unfold NoWrap; omega,
        fun i hi => ⟨?_, ?_⟩, fun l hl i hi hin => ?_, by rw [hrdx]; exact hpos⟩, hm.df.trans hdf⟩
      · exact hk1 _ (stack_ok hpre (a := reg st1.data .rdi + BitVec.ofNat 64 i)
          (by have := hob i hi; omega) (by have := hob i hi; omega)).1
      · exact (stack_ok hpre (a := reg st1.data .rdi + BitVec.ofNat 64 i) (by have := hob i hi; omega)
          (by have := hob i hi; omega)).2
      · unfold scratchRet
        rw [hrsp]
        have h3 : (rspOf m0 - BitVec.ofNat 64 16 - BitVec.ofNat 64 Sp).toNat =
            (rspOf m0).toNat - 16 - Sp := by rw [rsp_sub (by omega), h16]
        rw [inRange_iff (by omega), h3]
        have := hob i hi
        omega
      · rw [inRange_nat (by unfold NoWrap; omega), hout'] at hin
        refine hoff l hl i hi ?_
        unfold scratchRet
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
        omega
    have hb0' : (entry.envAt k (g0 m0) m0).regions[0]? =
        some (rspOf m0 - BitVec.ofNat 64 16, 24) := by rw [hreg]; rfl
    have hnwo : NoWrap (reg st1.data .rdi) 8 := by unfold NoWrap; omega
    refine Eventually.bind (At2.call hA.toRel hm hpc (hpm σ0) hPre rfl (B := post) (H' := NoH)
      (P' := PostP rt σ0 S m0) (σ := []) (res := [(.rax, 20)]) (resM := [(0, 8, 21)]) (p := 3)
      (lim := [(0, 0, 16)]) (clim := [(0, 8, 16)]) (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sp a ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 hA2 => post_step hp hpre hS16 hA2
    rintro st2 ⟨⟨σ', hres, hhk2⟩, hdf2⟩
    have hhk1 : HoleKept m0 st1.data := HoleKept.of_sameOutside hso1 fun _ h =>
      (inLim_ent hpre hS16 hreg (L := [(0, 0, 16)]) rfl h).1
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
    have hg21 : gC [] [(.rax, 20)] [(0, 8, 21)] (entry.envAt k (g0 m0) m0) st2.data 21 =
        word st2.data.dmem (reg st1.data .rdi) := by
      show word _ ((entry.envAt k (g0 m0) m0).base 0 + BitVec.ofNat 64 8) = _
      rw [hb0, hout]
    have hg20 : gC [] [(.rax, 20)] [(0, 8, 21)] (entry.envAt k (g0 m0) m0) st2.data 20 =
        reg st2.data .rax := rfl
    refine ⟨⟨hpost.2.2.2.1.mono fun a ha => ?_, fun a ha => ?_, fun r b n hr i hi ha => ?_,
        hpost.keep.map_rt (f := fun R a => (σ0.own a ∨ scratch st1.data Sp a ∨ (st1.data.dmem.get? a).isNone) ∧
          (R a ∨ Unm m0 a)) fun a h => ⟨.inl h, .inl h⟩, hpost.regs⟩,
      (fun c hc => by cases hc), fresh2_none (by decide : post.rs.length ≤ 3),
      (fun q hq => by cases hq), (fun q hq => by cases hq),
      fun a hh => .inl (covered_all (ex := exOf [(.rax, 20)] [(0, 8, 21)]) (gC_gok _ _ _ _ _)
        (by decide +kernel) (hh.elim id False.elim)), ?_⟩
    · -- the callee's footprint
      rcases ha with ha | ha | ha | ha
      · exact .inr (.inl (.inl ha))
      · exact .inr (.inl (.inr (.inl ha)))
      · refine .inl ⟨(0, 8, 16), List.mem_singleton_self _, _, 24, hb0', ?_, ?_⟩ <;>
        · rw [inRange_nat hnwo, hout'] at ha
          simp only
          rw [h16]
          omega
      · exact .inr (.inl (.inr (.inr ha)))
    · rcases ha with ha | ha | ha
      · exact .inl (.inl ha)
      · exact .inl (scratch_out hpre hS hrsp ha)
      · exact .inr (unm_of_kept hk1 ha)
    · have he := (regions_ent hpre hS16 hreg hr).2 i hi
      rcases ha with ha | ha | ha
      · exact he.2 (.inl ha)
      · exact he.2 (scratch_out hpre hS hrsp ha)
      · have := hk1 _ he.1
        rw [Option.isNone_iff_eq_none.mp ha] at this
        cases this
    · -- `PostP`
      refine ⟨hdf2, hhk1.trans hhk2, σ', ⟨hpost.2.1, hpost.2.2.1, hpost.tail, hown2⟩, ?_⟩
      rw [hg20, hg21]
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
          exact not_stack hpre h1' (by omega) (by omega)
        · rw [hj]
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans palign.2 (Nat.dvd_of_mod_eq_zero hal))
      · exact .inr ⟨h0, hlv⟩
  · -- the tail call of `malloc`
    intro st ⟨hm, hc, hpc⟩
    have hcA := (cA_spec hc.1).symm
    rw [hv4, hv5] at hcA
    simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hcA
    have hd : st.data.dmem = m0.dmem := hm.dmem_eq_ro hA.wf rfl
    have hrsp : rspOf st.data = rspOf m0 := by
      rw [show rspOf st.data = _ from hm.regs .rsp (.ptr 0 16) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 16 = _
      rw [hb0]
      show rspOf m0 - BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = _
      exact BitVec.sub_add_cancel _ _
    have hrdi : reg st.data .rdi = reg m0 .rdi := (hm.regs .rdi (.var 5) rfl).trans hv5
    have hsv : Saved m0 st.data := by
      refine ⟨fun r hr => ?_, by rw [hd]; exact fun _ h => h⟩
      cases r <;> first
        | exact (hm.regs _ (.var _) rfl).trans (hA.fixed.regs _)
        | cases hr
    have hPc : RtPre rt S σ0 st.data :=
      ProverX64V3Clmul.Runtime.RtPre.of_same hpre hrsp (by rw [hd]; exact fun _ h => h)
        (W := fun _ => False) (by rw [hd]; exact fun _ _ => rfl) (fun _ h => h.elim)
        (fun _ _ _ _ h => h)
    have hpos' : 0 < (reg st.data .rdi).toNat := by rw [hrdi]; exact hpos
    obtain ⟨d, pc⟩ := st
    simp only [Stop.Ok] at hpc
    subst hpc
    refine Eventually.mono (hmal σ0 d ⟨hPc, hpos', hm.df.trans hdf⟩)
      fun st' ⟨h1, h2, ⟨σ', hal⟩, hdf'⟩ =>
      ⟨h1.trans (ProverX64V3Clmul.Runtime.retOf_congr hrsp fun i _ => by rw [hd]), by
        rw [h2, hrsp], ⟨σ', ?_⟩, hdf'⟩
    rw [hrdi] at hal
    exact allocated_of_same hd hrsp hsv
      (fun ha => hj ▸ aligned_of_malloc ha (hj ▸ hcA.1) (hj ▸ hcA.2)) hal

end

/-- **`__rust_alloc` meets `RustAllocSpec`**, from `malloc`'s contract with the same stack and
`posix_memalign`'s with 16 bytes less. -/
theorem rust_alloc_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S Sp : Nat}
    (hmal : MallocSpec rt S) (hpm : PosixMemalignSpec rt Sp) (hS : Sp + 16 ≤ S) :
    RustAllocSpec rt S := by
  rintro σ0 m0 ⟨hpre, hpos, ⟨j, hj⟩, hdf⟩
  rw [show Kraken.label! rustAllocLabel = Host.addrOf k from hp.label (j := 0) rfl]
  exact Eventually.mono (entry_step hp hmal hpm hS hpre hpos hdf hj) fun _ h => h

end

#guard_axioms rust_alloc_spec

end ProverAsm.Runtime.X64.RustAlloc
