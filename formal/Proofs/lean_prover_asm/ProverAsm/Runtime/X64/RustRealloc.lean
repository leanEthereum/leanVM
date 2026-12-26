module

public import ProverAsm.Runtime.RtTail
public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Runtime.X64.FinishGrow
public meta import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Runtime.LibcWitness.Bcmp
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustRealloc
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustRealloc
public import ProverAsm.Heavy
import Elf.X64.Sym.Cfg.RtPost

/-!
# `__rust_realloc` (x86-64)

`__rust_realloc(p, old, align, n)` (RDI, RSI, RDX, RCX), Rust's `GlobalAlloc::realloc` for the
`System` allocator, is code of the pinned prover (`ProverX64V3Clmul.Isa.RustcRustRealloc`). It
pushes R15, R14, R12, RBX and a slot `out` (a frame of 48 bytes with the callee's return slot),
then:
- for an alignment below `17` and at most `n` it pops the frame and jumps to `realloc(p, n)` (a
  tail call through `realloc`'s GOT slot);
- otherwise it calls `posix_memalign(&out, max(align, 8), n)`; when that fails or `out` is null it
  returns `0`, else it calls `memcpy(out, p, min(old, n))` and `free(p)` and returns `out`.

`rust_realloc_spec`: `RustReallocSpec` (`Bridge/ProverAsm/Statement/Runtime/Alloc.lean`) from the C
library's contracts, `ReallocSpec` with the same stack, `PosixMemalignSpec`, `MemcpySpec` and
`FreeSpec` with 48 bytes less (the frame and the return address). `realloc`'s block is aligned to
each power of two up to `16` and at most `n` (`MallocAligned`), so to `align`; `posix_memalign`'s
to `max(align, 8)`, a multiple of `align`.

The proof follows `FinishGrow.lean`'s cuts: `entry` (the frame, the GOT slots of `realloc`,
`posix_memalign`, `memcpy` and `free`), `post` after the call of `posix_memalign`, `post2` after
the call of `memcpy` and `post3` after the call of `free`. The function's outer memory (`Out`) is
the runtime's at the entry, the stack below the frame and the old block, which `free` gives back.
It uses no proof of the other allocation entries: only the C library's contracts. The hole is left
alone (`HoleKept`): the walks write only their frame, data memory at the entry, `memcpy` writes the
new block and its scratch stack, and the C library's contracts state `HoleKept`.
-/

namespace ProverAsm.Runtime.X64.RustRealloc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Isa.RustcRustRealloc
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat toNat_off unm_of_kept
  wfro_of)

set_option Elab.async false

public section

@[expose] public section

/-- The callees' labels, in their GOT slots' regions `1` to `4`. -/
abbrev syms : List Label := ["realloc", "posix_memalign", "free", "memcpy"]

/-- The entry: the frame (R15, R14, R12, RBX, the slot `out` and the callee's return slot, 48
bytes), regions 1 to 4 the GOT slots of `realloc`, `posix_memalign`, `free` and `memcpy`; the call
of `posix_memalign` returns to directive 30. -/
def entry : Cut2 := Cut2.entryGot 48 [] syms 30

/-- After the call of `posix_memalign`: RAX its result (ghost 22), `out` (the frame at 8) the block
it stored (ghost 23), R12 the old block, R14 its size, RBX the new size; the call of `memcpy`
returns to directive 46. -/
def post : Cut2 where
  i := 30
  rs := [(17, 56), (18, 8), (19, 8), (20, 8), (21, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 22), (.rbx, .var 2), (.rbp, .var 7), (.r12, .var 5),
    (.r13, .var 13), (.r14, .var 4), (.r15, .var 15)]
  words := [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 15⟩, ⟨0, 32, 8, .var 14⟩, ⟨0, 24, 8, .var 12⟩,
    ⟨0, 16, 8, .var 1⟩, ⟨0, 8, 8, .var 23⟩, ⟨1, 0, 8, .label "realloc"⟩,
    ⟨2, 0, 8, .label "posix_memalign"⟩, ⟨3, 0, 8, .label "free"⟩, ⟨4, 0, 8, .label "memcpy"⟩]
  dirty := [(0, 0, 48)]
  labels := [(gotLabel "realloc", 1), (gotLabel "posix_memalign", 2), (gotLabel "free", 3),
    (gotLabel "memcpy", 4)]
  ro := [1, 2, 3, 4]
  ret := 46

/-- After the call of `memcpy`: R15 the new block (ghost 23), R12 the old block, RBX the new size;
the call of `free` returns to directive 48. -/
def post2 : Cut2 where
  i := 46
  rs := [(17, 56), (18, 8), (19, 8), (20, 8), (21, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 2), (.rbp, .var 7), (.r12, .var 5), (.r13, .var 13),
    (.r15, .var 23)]
  words := [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 15⟩, ⟨0, 32, 8, .var 14⟩, ⟨0, 24, 8, .var 12⟩,
    ⟨0, 16, 8, .var 1⟩, ⟨1, 0, 8, .label "realloc"⟩, ⟨2, 0, 8, .label "posix_memalign"⟩,
    ⟨3, 0, 8, .label "free"⟩, ⟨4, 0, 8, .label "memcpy"⟩]
  dirty := [(0, 0, 48)]
  labels := [(gotLabel "realloc", 1), (gotLabel "posix_memalign", 2), (gotLabel "free", 3),
    (gotLabel "memcpy", 4)]
  ro := [1, 2, 3, 4]
  ret := 48

/-- After the call of `free`: R15 the new block (ghost 23). -/
def post3 : Cut2 where
  i := 48
  rs := [(17, 56), (18, 8), (19, 8), (20, 8), (21, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 2), (.rbp, .var 7), (.r12, .var 5), (.r13, .var 13),
    (.r15, .var 23)]
  words := [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 15⟩, ⟨0, 32, 8, .var 14⟩, ⟨0, 24, 8, .var 12⟩,
    ⟨0, 16, 8, .var 1⟩, ⟨1, 0, 8, .label "realloc"⟩, ⟨2, 0, 8, .label "posix_memalign"⟩,
    ⟨3, 0, 8, .label "free"⟩, ⟨4, 0, 8, .label "memcpy"⟩]
  dirty := [(0, 0, 48)]
  labels := [(gotLabel "realloc", 1), (gotLabel "posix_memalign", 2), (gotLabel "free", 3),
    (gotLabel "memcpy", 4)]
  ro := [1, 2, 3, 4]

sym_walk wEntry := run code (jumpTable code) [] entry.i entry.S

sym_walk wPost := run code (jumpTable code) [] post.i post.S

sym_walk wPost2 := run code (jumpTable code) [] post2.i post2.S

sym_walk wPost3 := run code (jumpTable code) [] post3.i post3.S

/-- `align < 17` (RDX, ghost 3). -/
def c1 : SBool := .cmp .ult .W64 (.var 3) (.lit 17)

/-- `align ≤ n` (RDX, RCX: ghosts 3, 2). -/
def c2 : SBool := .or (.cmp .ult .W64 (.var 3) (.var 2)) (.cmp .eq .W64 (.var 3) (.var 2))

/-- The branch's condition, `testb %cl, %al` of `setb` and `setbe`: zero when `posix_memalign` is
called. -/
def cA : SBool :=
  .cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 (.var 0) (.ite c1 (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.var 2) (.ite c2 (.lit 1) (.lit 0)))) (.lit 0)

/-- `posix_memalign`'s alignment (RSI at its call): `align`, at least `8`. -/
def alignS : Sym := .ite (.not (.cmp .ult .W64 (.var 3) (.lit 9))) (.var 3) (.lit 8)

/-- The block (ghost 23) is null: `testq %r15, %r15`. -/
def zA : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 23) (.var 23)) (.lit 0)

/-- `posix_memalign` returned `0` (ghost 22): `testl %eax, %eax`. -/
def zB : SBool := .cmp .eq .W32 (.bin .and .W32 (.var 22) (.var 22)) (.lit 0)

/-- The test after `posix_memalign` (`setne %al; sete %cl; orb %al, %cl`): zero when its result is
`0` and the block is not null. -/
def cZ : SBool :=
  .cmp .eq .W8
    (.bin .or .W8 (.bin .merge .W8 (.reg .rcx) (Sym.ite zA (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.var 22) (Sym.ite zB.not (.lit 1) (.lit 0))))
    (.lit 0)

/-- The bytes `memcpy` copies (`cmpq %r14, %rbx; cmovbq %rbx, %r14`): `min(old, n)`. -/
def minS : Sym := .ite (.cmp .ult .W64 (.var 2) (.var 4)) (.var 2) (.var 4)

end

/-! ## The leaves' conditions -/

theorem cA_spec [Kraken.Labels] {env : Env} {b : Bool} (h : cA.eval env = b) :
    b = !(decide ((env.vars 3).toNat < 17) && decide ((env.vars 3).toNat ≤ (env.vars 2).toNat)) := by
  subst h
  have e1 : c1.eval env = decide ((env.vars 3).toNat < 17) := by
    simp only [c1, SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
      BitVec.ult, BitVec.toNat_ofNat]
  have e2 : c2.eval env = decide ((env.vars 3).toNat ≤ (env.vars 2).toNat) := by
    simp only [c2, SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
      BitVec.ult]
    by_cases h : (env.vars 3).toNat < (env.vars 2).toNat
    · simp [h, show (env.vars 3).toNat ≤ (env.vars 2).toNat by omega]
    · by_cases h' : env.vars 3 = env.vars 2
      · simp [h']
      · have : ¬(env.vars 3).toNat ≤ (env.vars 2).toNat := fun hh =>
          h' (BitVec.eq_of_toNat_eq (by omega))
        simp [h, h', this]
  simp only [cA, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits,
    setWidth_replaceLow, e1, e2]
  generalize decide ((env.vars 3).toNat < 17) = x
  generalize decide ((env.vars 3).toNat ≤ (env.vars 2).toNat) = y
  cases x <;> cases y <;> decide

theorem cZ_spec [Kraken.Labels] {env : Env} {b : Bool} (h : cZ.eval env = b) :
    b = (!decide (env.vars 23 = 0) && decide ((env.vars 22).setWidth 32 = 0)) := by
  subst h
  have e1 : zA.eval env = decide (env.vars 23 = 0) := by
    simp only [zA, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, Width.bits,
      BitVec.setWidth_eq, BitVec.and_self]
    rw [Bool.eq_iff_iff]
    simp
  have e2 : zB.eval env = decide ((env.vars 22).setWidth 32 = 0) := by
    simp only [zB, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, Width.bits,
      BitVec.and_self]
    rw [show ∀ y : BitVec 32, BitVec.setWidth 32 (ext Width.W32 y) = y from fun y => low_ext .W32 y]
    by_cases hy : BitVec.setWidth 32 (env.vars 22) = 0#32 <;> simp [hy]
  simp only [cZ, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits,
    setWidth_replaceLow, e1, e2]
  generalize decide (env.vars 23 = 0) = x
  generalize decide ((env.vars 22).setWidth 32 = 0) = y
  cases x <;> cases y <;> decide

theorem alignS_spec [Kraken.Labels] {env : Env} :
    (alignS.eval env).toNat = if 9 ≤ (env.vars 3).toNat then (env.vars 3).toNat else 8 := by
  simp only [alignS, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
    BitVec.ult]
  by_cases h : 9 ≤ (env.vars 3).toNat
  · simp [h, show ¬(env.vars 3).toNat < 9 by omega]
  · simp [h, show (env.vars 3).toNat < 9 by omega]

theorem minS_spec [Kraken.Labels] {env : Env} :
    (minS.eval env).toNat = min (env.vars 4).toNat (env.vars 2).toNat := by
  simp only [minS, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
    BitVec.ult]
  by_cases h : (env.vars 2).toNat < (env.vars 4).toNat
  · simp [h]; omega
  · simp [h]; omega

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

/-- The bytes `n` from `p` of two memories that agree on them. -/
theorem bytesOf_congr {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    NativeRustcX64.bytesOf d' p n = NativeRustcX64.bytesOf d p n := by
  unfold NativeRustcX64.bytesOf
  exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi)]

/-- An address of a block that does not wrap is one of its bytes. -/
theorem byte_of_inRange {p a : BitVec 64} {n : Nat} (hnw : NoWrap p n) (h : InRange p n a) :
    ∃ i < n, a = p + BitVec.ofNat 64 i := by
  rw [inRange_nat hnw] at h
  exact addr_of_range h.1 h.2

/-- A byte of a block that does not wrap is in it. -/
theorem inRange_byte {p : BitVec 64} {n i : Nat} (hnw : NoWrap p n) (hi : i < n) :
    InRange p n (p + BitVec.ofNat 64 i) := by
  rw [inRange_nat hnw, toNat_off hnw hi]
  omega

/-! ## The function's memory -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sp : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The old block: `old` bytes from `p` (RSI, RDI). -/
abbrev blk (m0 : MachineData) : BitVec 64 → Prop := InRange (reg m0 .rdi) (reg m0 .rsi).toNat

/-- The old block's facts at the entry: live, not wrapping, off the stack. -/
def Old (σ0 : RtState) (S : Nat) (m0 : MachineData) : Prop :=
  (reg m0 .rdi, (reg m0 .rsi).toNat) ∈ σ0.live ∧ NoWrap (reg m0 .rdi) (reg m0 .rsi).toNat ∧
    ∀ i < (reg m0 .rsi).toNat, ¬scratchRet m0 S (reg m0 .rdi + BitVec.ofNat 64 i)

/-- The function's outer memory: the runtime's at the entry, the stack below the frame, the old
block. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) a ∨ blk m0 a

/-- A byte the function owns at the entry: data memory, not outer memory. -/
def Ent (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬Out σ0 S m0 a

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The regions of every cut: the frame, the GOT slots. -/
def frameRs (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m0 - BitVec.ofNat 64 48, 56), (gotAddr "realloc", 8), (gotAddr "posix_memalign", 8),
    (gotAddr "free", 8), (gotAddr "memcpy", 8)]

omit [Host] in
theorem got_sub : syms.Sublist runtimeSyms := by decide

/-- The GOT slots of the callees (`RtPre.gotAt`). -/
theorem got (hpre : RtPre rt S σ0 m0) :
    GotAt m0 S [] syms ∧ ∀ l ∈ syms, ∀ i < 8, ¬σ0.own (gotAddr l + BitVec.ofNat 64 i) :=
  hpre.gotAt got_sub fun x hx => by cases hx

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

/-- A byte the runtime owned or that was not data memory is not on the stack. -/
theorem not_stack (hpre : RtPre rt S σ0 m0) {a : BitVec 64} (h : σ0.own a ∨ Unm m0 a)
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : False := by
  obtain ⟨hm, ho⟩ := stack_ok hpre h1 h2
  rcases h with h | h
  · exact ho h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- A byte of the old block is not on the stack. -/
theorem blk_stack (hpre : RtPre rt S σ0 m0) (hold : Old σ0 S m0) {a : BitVec 64} (ha : blk m0 a)
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : False := by
  have hS0 := hpre.1.1
  obtain ⟨i, hi, rfl⟩ := byte_of_inRange hold.2.1 ha
  refine hold.2.2 i hi ?_
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; have := hpre.1.2.1; omega), rsp_sub hS0]
  omega

/-- The old block's bytes are not the runtime's. -/
theorem blk_not_own (hpre : RtPre rt S σ0 m0) (hold : Old σ0 S m0) {a : BitVec 64}
    (ha : blk m0 a) : ¬σ0.own a := by
  obtain ⟨i, hi, rfl⟩ := byte_of_inRange hold.2.1 ha
  exact hpre.2.2.1.1 _ hold.1 i hi

/-- **A byte is the function's** when it is data memory, not the runtime's, not the old block's and
not in the stack below the frame. -/
theorem ent_of (hpre : RtPre rt S σ0 m0) {a : BitVec 64} (hmap : (m0.dmem.get? a).isSome)
    (hown : ¬σ0.own a) (hb : ¬blk m0 a)
    (hst : ¬((rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 48)) :
    Ent σ0 S m0 a := by
  have hS0 := hpre.1.1
  refine ⟨hmap, fun h => h.elim hown fun h => h.elim (fun hb' => hst ?_) hb⟩
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hb'
  omega

/-- The GOT slots' bytes are the function's. -/
theorem slot_ent (hpre : RtPre rt S σ0 m0) (hold : Old σ0 S m0) {l : Label} (hl : l ∈ syms)
    {i : Nat} (hi : i < 8) : Ent σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hgot, hgown⟩ := got hpre
  have hS0 := hpre.1.1
  obtain ⟨-, hnw, hap, -⟩ := hgot.1 l hl
  have ht := toNat_off hnw hi
  unfold Apart at hap
  rw [rsp_sub hS0] at hap
  exact ent_of hpre (GotAt.mapped hgot hl i hi) (hgown l hl i hi)
    (hpre.2.2.2.2.1.2.1 _ hold.1 l (got_sub.subset hl) i hi) (by omega)

/-- **The regions of the cuts are the function's**, do not wrap and are pairwise apart. -/
theorem frame_facts (hpre : RtPre rt S σ0 m0) (hold : Old σ0 S m0) (hS : 48 ≤ S) :
    (∀ x ∈ frameRs m0, NoWrap x.1 x.2 ∧ ∀ i < x.2, Ent σ0 S m0 (x.1 + BitVec.ofNat 64 i)) ∧
      (frameRs m0).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre
  obtain ⟨hgot, -⟩ := got hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hlo48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  obtain ⟨-, hnwr, hapr, -⟩ := hgot.1 "realloc" (by simp)
  obtain ⟨-, hnwp, happ, -⟩ := hgot.1 "posix_memalign" (by simp)
  obtain ⟨-, hnwc, hapc, -⟩ := hgot.1 "memcpy" (by simp)
  obtain ⟨-, hnwf, hapf, -⟩ := hgot.1 "free" (by simp)
  have hmr := hgot.2
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hmr
  unfold Apart at hapr happ hapc hapf hmr
  unfold NoWrap at hnwr hnwp hnwc hnwf
  rw [hlo] at hapr happ hapc hapf
  refine ⟨?_, ?_⟩
  · simp only [frameRs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by unfold NoWrap; rw [hlo48]; omega, fun i hi => ?_⟩,
      ⟨hnwr, fun i hi => slot_ent hpre hold (by simp) hi⟩,
      ⟨hnwp, fun i hi => slot_ent hpre hold (by simp) hi⟩,
      ⟨hnwf, fun i hi => slot_ent hpre hold (by simp) hi⟩,
      ⟨hnwc, fun i hi => slot_ent hpre hold (by simp) hi⟩⟩
    have ht : (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i).toNat =
        (rspOf m0).toNat - 48 + i := by
      rw [toNat_add_ofNat _ _ (by omega), hlo48]
    obtain ⟨hm, ho⟩ := stack_ok hpre (a := rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i)
      (by omega) (by omega)
    exact ent_of hpre hm ho (fun hb => blk_stack hpre hold hb (by omega) (by omega)) (by omega)
  · simp only [frameRs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Apart, List.Pairwise.nil, and_true, false_implies,
      implies_true]
    rw [hlo48]
    omega

/-! ## The cuts' regions -/

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 :=
  entryG m0 48 (gotLabs syms)

/-- The entry's regions are `frameRs`. -/
theorem entry_regions (m0 : MachineData) : entry.regions (g0 m0) = frameRs m0 := by
  show [(g0 m0 17, 56), (g0 m0 18, 8), (g0 m0 19, 8), (g0 m0 20, 8), (g0 m0 21, 8)] = _
  have h18 : g0 m0 18 = gotAddr "realloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  have h19 : g0 m0 19 = gotAddr "posix_memalign" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  have h20 : g0 m0 20 = gotAddr "free" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  have h21 : g0 m0 21 = gotAddr "memcpy" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  rw [h18, h19, h20, h21, g0, entryG_low (by decide)]
  rfl

/-- **The regions of a later cut** (`post`, `post2`, `post3`: the same regions and labels) are
`frameRs`. -/
theorem cut_regions {c : Cut2} (hrs : c.rs = [(17, 56), (18, 8), (19, 8), (20, 8), (21, 8)])
    (hl : c.labels = [(gotLabel "realloc", 1), (gotLabel "posix_memalign", 2),
      (gotLabel "free", 3), (gotLabel "memcpy", 4)])
    {O : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 48 O H c P g st rel) : c.regions g = frameRs m0 := by
  have h18 := hA.m.labels (gotLabel "realloc") 1 (by rw [Cut2.S, hl]; rfl)
  have h19 := hA.m.labels (gotLabel "posix_memalign") 2 (by rw [Cut2.S, hl]; rfl)
  have h20 := hA.m.labels (gotLabel "free") 3 (by rw [Cut2.S, hl]; rfl)
  have h21 := hA.m.labels (gotLabel "memcpy") 4 (by rw [Cut2.S, hl]; rfl)
  have hreg : c.regions g = [(g 17, 56), (g 18, 8), (g 19, 8), (g 20, 8), (g 21, 8)] := by
    unfold Cut.regions; rw [hrs]; rfl
  have hb1 : (c.envAt k g st.data).base 1 = g 18 :=
    Env.base_eq (env := c.envAt k g st.data) (b := g 18) (n := 8) (by
      show (c.regions g)[1]? = _; rw [hreg]; rfl)
  have hb2 : (c.envAt k g st.data).base 2 = g 19 :=
    Env.base_eq (env := c.envAt k g st.data) (b := g 19) (n := 8) (by
      show (c.regions g)[2]? = _; rw [hreg]; rfl)
  have hb3 : (c.envAt k g st.data).base 3 = g 20 :=
    Env.base_eq (env := c.envAt k g st.data) (b := g 20) (n := 8) (by
      show (c.regions g)[3]? = _; rw [hreg]; rfl)
  have hb4 : (c.envAt k g st.data).base 4 = g 21 :=
    Env.base_eq (env := c.envAt k g st.data) (b := g 21) (n := 8) (by
      show (c.regions g)[4]? = _; rw [hreg]; rfl)
  rw [hb1] at h18
  rw [hb2] at h19
  rw [hb3] at h20
  rw [hb4] at h21
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := by rw [← hA.fixed.base]; bv_omega
  rw [hreg, h17, h18, h19, h20, h21]
  rfl

/-- The regions of an environment that are `frameRs` are the function's bytes. -/
theorem regions_ent (hpre : RtPre rt S σ0 m0) (hold : Old σ0 S m0) (hS : 48 ≤ S)
    {rs : List (BitVec 64 × Nat)} (he : rs = frameRs m0) {r : Nat} {b : BitVec 64} {n : Nat}
    (h : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, Ent σ0 S m0 (b + BitVec.ofNat 64 i) := by
  rw [he] at h
  exact (frame_facts hpre hold hS).1 _ (List.mem_of_getElem? h)

/-- The entry is well formed. -/
theorem entry_wf (hpre : RtPre rt S σ0 m0) (hold : Old σ0 S m0) (hS : 48 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  have he : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨h1, h2⟩ := frame_facts hpre hold hS
  exact wfro_of (by rw [he]; exact fun x hx => (h1 x hx).1)
    (by rw [he]; exact fun x hx i hi => ((h1 x hx).2 i hi).1) (by rw [he]; exact h2)

/-- **The entry.** -/
theorem entry_at (hpre : RtPre rt S σ0 m0) (hold : Old σ0 S m0) (hdf : m0.df = false)
    (hS : 48 ≤ S) :
    At2 k m0 48 (Out σ0 S m0) NoH entry (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ :=
  At2.entry2 (rest := []) (labs := gotLabs syms) (lw := gotWords 0 syms) (ret := 30)
    (ro := gotRo 0 4) (entry_wf hpre hold hS)
    (entryGot_words (rest := []) (syms := syms) (ret := 30) (k := k)
      (fun _ hl _ hi => (got hpre).1.byte hl hi))
    (fun _ _ _ hr i hi => (regions_ent hpre hold hS (entry_regions m0) hr).2 i hi |>.2) hdf

/-! ## Facts across the cuts -/

/-- A byte in the frame's first 48 bytes is on the scratch stack, and in the stack. -/
theorem inLim_scratch (hS0 : S ≤ (rspOf m0).toNat) (hS : 48 ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 48)) = true)
    {a : BitVec 64} (h : InLim env L a) :
    scratch m0 S a ∧ (rspOf m0).toNat - 48 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  rw [he] at hb
  rcases q with ⟨_ | r, lo, hi⟩ <;> simp at hq' <;> simp [frameRs] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp only at h1 h2
  rw [h48] at h1 h2
  refine ⟨?_, by omega, by omega⟩
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A byte the walk wrote, in the frame's first 48 bytes, is the function's. -/
theorem inLim_ent (hpre : RtPre rt S σ0 m0) (hold : Old σ0 S m0) (hS : 48 ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 48)) = true)
    {a : BitVec 64} (h : InLim env L a) : Ent σ0 S m0 a := by
  have hS0 := hpre.1.1
  obtain ⟨-, h1, h2⟩ := inLim_scratch hS0 hS he hL h
  obtain ⟨hm, ho⟩ := stack_ok hpre (a := a) (by omega) (by omega)
  exact ent_of hpre hm ho (fun hb => blk_stack hpre hold hb (by omega) (by omega)) (by omega)

/-- A byte the walk wrote is no byte of the runtime's GOT slots. -/
theorem inLim_not_got (hpre : RtPre rt S σ0 m0) (hS : 48 ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 48)) = true) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env L (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi h
  obtain ⟨⟨hS0, hS1, -⟩, -, -, -, -, hoff⟩ := hpre
  obtain ⟨-, h1, h2⟩ := inLim_scratch hS0 hS he hL h
  refine hoff l hl i hi ?_
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- The stack of a callee entered with RSP 48 bytes below the entry's: its `n` bytes below RSP and
its return address. -/
theorem stackOk_callee (hpre : RtPre rt S σ0 m0) {n : Nat} (hS : n + 48 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48) (hk : ∀ a : BitVec 64, (rspOf m0).toNat - S ≤ a.toNat → a.toNat < (rspOf m0).toNat + 8 → (d.dmem.get? a).isSome) : StackOk d n := by
  have hS0 := hpre.1.1
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 n).toNat =
      (rspOf m0).toNat - 48 - n := by rw [rsp_sub (by omega), h48]
  refine ⟨by rw [hd, h48]; omega, by rw [hd, h48]; omega, fun i hi => ?_⟩
  rw [hd]
  have ht : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 n + BitVec.ofNat 64 i).toNat =
      (rspOf m0).toNat - 48 - n + i := by rw [toNat_add_ofNat _ _ (by omega), h3]
  exact hk _ (by omega) (by omega)

/-- A callee's scratch stack (entered with RSP 48 bytes below the entry's) is in the entry's stack
below the frame. -/
theorem scratch_low (hpre : RtPre rt S σ0 m0) (hS : Sp + 48 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48) {a : BitVec 64} (ha : scratch d Sp a) :
    (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 48 := by
  have hS0 := hpre.1.1
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sp).toNat =
      (rspOf m0).toNat - 48 - Sp := by rw [rsp_sub (by omega), h48]
  rw [inRange_iff (by omega), h3] at ha
  omega

/-- A callee's scratch stack is the function's outer memory. -/
theorem scratch_out (hpre : RtPre rt S σ0 m0) (hS : Sp + 48 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48) {a : BitVec 64} (ha : scratch d Sp a) :
    Out σ0 S m0 a := by
  have hS0 := hpre.1.1
  have := scratch_low hpre hS hd ha
  refine .inr (.inl ?_)
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **A callee's runtime precondition**: entered with RSP 48 bytes below the entry's, the runtime at
`σ1`, which owns only what it owned at the entry or what was not data memory then. -/
theorem rtpre_callee (hpre : RtPre rt S σ0 m0) (hS : Sp + 48 ≤ S) {d : MachineData} {σ1 : RtState}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48) (hk : ∀ a : BitVec 64, (rspOf m0).toNat - S ≤ a.toNat → a.toNat < (rspOf m0).toNat + 8 → (d.dmem.get? a).isSome)
    (hinv : rt.Inv σ1 d.dmem) (hla : LiveApart σ1 d.dmem)
    (hown : ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a) (hgs : GotSlots σ1 d.dmem) : RtPre rt Sp σ1 d := by
  obtain ⟨⟨hS0, hS1, -⟩, -, -, -, -, hoff⟩ := id hpre
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sp).toNat =
      (rspOf m0).toNat - 48 - Sp := by rw [rsp_sub (by omega), h48]
  have hin : ∀ a, scratchRet d Sp a → scratchRet m0 S a := fun a ha => by
    unfold scratchRet at ha ⊢
    rw [hd] at ha
    rw [inRange_iff (by omega), h3] at ha
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  refine ⟨stackOk_callee hpre hS hd hk, hinv, hla, fun a ha ho => ?_, hgs,
    fun l hl i hi h => hoff l hl i hi (hin _ h)⟩
  unfold scratchRet at ha
  rw [hd] at ha
  rw [inRange_iff (by omega), h3] at ha
  exact not_stack hpre (hown a ho) (by omega) (by omega)

/-- A byte of a block handed out from `m0` is not in the stack from the entry's scratch to its
return address. -/
theorem handed_not_stack (hpre : RtPre rt S σ0 m0) {σ1 : RtState} {d : MachineData} {p : BitVec 64}
    {n : Nat} (hH : Handed S σ0 σ1 (fun _ ↦ False) m0 d p n) {i : Nat} (hi : i < n)
    (h1 : (rspOf m0).toNat - S ≤ (p + BitVec.ofNat 64 i).toNat)
    (h2 : (p + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat + 8) : False := by
  rcases (hH.2.2 i hi).1 with h | h | h
  · exact not_stack hpre (.inl h) h1 h2
  · exact not_stack hpre (.inr h) h1 h2
  · exact h

/-- The runtime at `σ1` in `d`: its invariant, its live blocks apart from its memory and mapped,
its GOT slots, its memory what it owned at the entry, what was not data memory then, or `G`. -/
def RtAt (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (G : BitVec 64 → Prop) (σ1 : RtState)
    (d : MachineData) : Prop :=
  rt.Inv σ1 d.dmem ∧ LiveApart σ1 d.dmem ∧ RtTail σ0 σ1 m0.dmem d.dmem ∧
    ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a ∨ G a

/-- The runtime at `σ1` survives a change of memory outside its memory and its GOT slots. -/
theorem rtAt_of_same {G : BitVec 64 → Prop} {σ1 : RtState} {d d' : MachineData}
    {W : BitVec 64 → Prop} (h : RtAt rt σ0 m0 G σ1 d) (hk : Kept d.dmem d'.dmem)
    (hw : SameOutside d.dmem d'.dmem W) (hown : ∀ a, W a → ¬σ1.own a)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬W (gotAddr l + BitVec.ofNat 64 i)) :
    RtAt rt σ0 m0 G σ1 d' :=
  ⟨rt.inv_frame σ1 _ _ h.1 fun a ha => hw a fun hW => hown a hW ha,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept h.2.1 hk,
    RtTail.frame h.2.2.1 hw hgot, h.2.2.2⟩

/-- After `posix_memalign`: DF clear, the hole as at the entry, the old block's bytes as at the
entry, the runtime at some `σ1`; RAX's low half (ghost 22) is `0` and `out` (ghost 23) a block of
`n` bytes handed out, aligned to `align` and live, or it is not `0` and the live blocks are as they
were. -/
def PostP (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧
    (∀ i < (reg m0 .rsi).toNat, d.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) =
      m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i)) ∧
    ∃ σ1, RtAt rt σ0 m0 (fun _ ↦ False) σ1 d ∧
      (((g 22).setWidth 32 = 0 ∧ Handed S σ0 σ1 (fun _ ↦ False) m0 d (g 23) (reg m0 .rcx).toNat ∧
          (g 23).toNat % (reg m0 .rdx).toNat = 0 ∧
          σ1.live = (g 23, (reg m0 .rcx).toNat) :: σ0.live) ∨
        ((g 22).setWidth 32 ≠ 0 ∧ σ1.live = σ0.live))

/-- After `memcpy`: DF clear, the hole as at the entry, the new block (ghost 23) handed out,
aligned, live and holding the old block's first `min(old, n)` bytes. -/
def Post2P (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ g 23 ≠ 0 ∧
    BytesAt d.dmem (g 23) (bytesOf m0.dmem (reg m0 .rdi)
      (min (reg m0 .rsi).toNat (reg m0 .rcx).toNat)) ∧
    ∃ σ1, RtAt rt σ0 m0 (fun _ ↦ False) σ1 d ∧
      Handed S σ0 σ1 (fun _ ↦ False) m0 d (g 23) (reg m0 .rcx).toNat ∧
      (g 23).toNat % (reg m0 .rdx).toNat = 0 ∧ σ1.live = (g 23, (reg m0 .rcx).toNat) :: σ0.live

/-- After `free`: as after `memcpy`, the old block given back to the runtime. -/
def Post3P (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ g 23 ≠ 0 ∧
    BytesAt d.dmem (g 23) (bytesOf m0.dmem (reg m0 .rdi)
      (min (reg m0 .rsi).toNat (reg m0 .rcx).toNat)) ∧
    ∃ σ1, RtAt rt σ0 m0 (blk m0) σ1 d ∧ Handed S σ0 σ1 (blk m0) m0 d (g 23) (reg m0 .rcx).toNat ∧
      (g 23).toNat % (reg m0 .rdx).toNat = 0 ∧
      σ1.live = (g 23, (reg m0 .rcx).toNat) :: σ0.live.erase (reg m0 .rdi, (reg m0 .rsi).toNat)

/-- The function's return, its contract's. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    (let p := reg m0 .rdi; let n0 := (reg m0 .rsi).toNat; let n := (reg m0 .rcx).toNat
      let q := reg st.data .rax
      ∃ σ', ((q = 0 ∧ RtPost rt S σ0 σ' (fun _ ↦ False) m0 st.data ∧ σ'.live = σ0.live) ∨
        (q ≠ 0 ∧ RtPostRel rt S σ0 σ' (InRange p n0) (InRange p n0) m0 st.data ∧
          Handed S σ0 σ' (InRange p n0) m0 st.data q n ∧
          q.toNat % (reg m0 .rdx).toNat = 0 ∧
          BytesAt st.data.dmem q (bytesOf m0.dmem p (min n0 n)) ∧
          σ'.live = (q, n) :: σ0.live.erase (p, n0))) ∧ HoleKept m0 st.data) ∧
      st.data.df = false

/-- `RtPostRel` from a state with the same RSP and callee-saved registers, whose memory differs from
`m`'s only on the scratch stack. -/
theorem rtpost_of_scratch {G Gr : BitVec 64 → Prop} {d m m' : MachineData} {σ σ' : RtState}
    (hw : SameOutside m.dmem d.dmem (scratch m S)) (hr : rspOf d = rspOf m) (hs : Saved m d)
    (h : RtPostRel rt S σ σ' G Gr d m') : RtPostRel rt S σ σ' G Gr m m' := by
  obtain ⟨hsv, hinv, hla, hso, hown, hgs⟩ := h
  have hsc : scratch d S = scratch m S := ProverX64V3Clmul.Runtime.scratch_congr hr
  have hun : ∀ a, (d.dmem.get? a).isNone → (m.dmem.get? a).isNone := fun a ha =>
    unm_of_kept hs.2 ha
  refine ⟨⟨fun r hr => (hsv.1 r hr).trans (hs.1 r hr), fun p hp h => hsv.2 p hp (hs.2 p h)⟩, hinv, hla, ?_, ?_, hgs⟩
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

omit [Host] in
/-- `Handed` from a state with the same RSP whose memory keeps `m`'s. -/
theorem handed_of_scratch {G : BitVec 64 → Prop} {d m m' : MachineData} {σ σ' : RtState}
    {q : BitVec 64} {n : Nat} (hk : Kept m.dmem d.dmem) (hr : rspOf d = rspOf m)
    (h : Handed S σ σ' G d m' q n) : Handed S σ σ' G m m' q n := by
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2.2 i hi
  refine ⟨h1.imp_right (Or.imp_left (unm_of_kept hk)), h2, ?_⟩
  unfold scratchRet at h3 ⊢
  rw [hr] at h3
  exact h3

/-! ## The walks -/

/-- **After `free`**: the return of the new block. -/
theorem post3_step (hp : NativeRustcX64.Placed code k) (hpre : RtPre rt S σ0 m0) (hS : 48 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0) NoH post3 (Post3P rt σ0 S m0) g st (rtRel fun a => σ0.own a ∨ blk m0 a)) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) st := by
  have hreg : (post3.envAt k g st.data).regions = frameRs m0 := cut_regions rfl rfl hA
  obtain ⟨hdf, hhk, hne, hby, σ1, ⟨hinv1, hla1, hgs1, hown1⟩, hH, hal, hl⟩ := hA.p
  have hS0 := hpre.1.1
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPost3 ⟨trivial, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  rintro st' ⟨hm, -, hpc⟩
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := []) (by decide +kernel)
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf rfl
  have hrax : reg st'.data .rax = g 23 := hm.regs .rax (.var 23) rfl
  have hhk' : HoleKept m0 st'.data := fun a ha hn => by rw [hd]; exact hhk a ha hn
  refine .done _ ⟨h1, h2, ⟨σ1, .inr ⟨by rw [hrax]; exact hne, ⟨rtPostFree_saved h3 fun _ h => h, by rw [hd]; exact hinv1,
    by rw [hd]; exact hla1, h4.mono fun a h => ?_, fun a ha => ?_, by rw [hd]; exact hgs1⟩,
    ?_, by rw [hrax]; exact hal, by rw [hrax, hd]; exact hby, by rw [hrax]; exact hl⟩, hhk'⟩,
    hm.df.trans hdf⟩
  · rcases h with h | h | h | h
    · exact .inr (.inl (inLim_scratch hS0 hS hreg (L := post3.dirty ++ []) rfl h).1)
    · exact h.elim
    · rcases h with h | h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h ⊢
        omega
      · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rcases hown1 a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rw [hrax]
    exact ⟨by rw [hd]; exact hH.1, hH.2⟩

/-- **After `memcpy`**: `free` of the old block, then the return. -/
theorem post2_step (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt Sp) (hS : Sp + 48 ≤ S)
    (hpre : RtPre rt S σ0 m0) (hold : Old σ0 S m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0) NoH post2 (Post2P rt σ0 S m0) g st (rtRel fun a => σ0.own a ∨ blk m0 a)) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) st := by
  have hS48 : 48 ≤ S := by omega
  have hreg : (post2.envAt k g st.data).regions = frameRs m0 := cut_regions rfl rfl hA
  obtain ⟨hdf, hhk, hne, hby, σ1, hrt1, hH, hal, hl⟩ := hA.p
  obtain ⟨hinv1, hla1, hgs1, hown1⟩ := hrt1
  have hS0 := hpre.1.1
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPost2 ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  have hb0 : (post2.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 48 :=
    Env.base_eq (env := post2.envAt k g st.data) (n := 56) (by rw [hreg]; rfl)
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (post2.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel)
  have hhk1 : HoleKept st.data st1.data := HoleKept.of_sameOutside hso1 fun _ h =>
    have he := inLim_ent hpre hold hS48 hreg (L := [(0, 0, 48)]) rfl h
    hA.kept.getRt (fun h => he.2 (h.elim .inl fun h => .inr (.inr h))) he.1
  have hrdi : reg st1.data .rdi = reg m0 .rdi :=
    (hm.regs .rdi (.var 5) rfl).trans (hA.fixed.regs .rdi)
  have hkm : KeptRel (rtRel fun a => σ0.own a ∨ blk m0 a) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hst : ∀ a : BitVec 64, (rspOf m0).toNat - S ≤ a.toNat → a.toNat < (rspOf m0).toNat + 8 → (st1.data.dmem.get? a).isSome :=
    fun a h1 h2 => hkm.getRt (fun h => h.elim (stack_ok hpre h1 h2).2 fun hb => blk_stack hpre hold hb h1 h2) (stack_ok hpre h1 h2).1
  have hnw := hold.2.1
  -- the old and the new block: live, apart
  have hlive : (reg m0 .rdi, (reg m0 .rsi).toNat) ∈ σ1.live := by
    rw [hl]; exact List.mem_cons_of_mem _ hold.1
  have hqlive : (g 23, (reg m0 .rcx).toNat) ∈ σ1.live := by rw [hl]; exact List.mem_cons_self ..
  have hpne : reg m0 .rdi ≠ 0 := (hla1.2.2 _ hlive).2.2.1
  have hap : Apart (g 23) (reg m0 .rcx).toNat (reg m0 .rdi) (reg m0 .rsi).toNat := by
    have h := hla1.2.1
    unfold LiveDisjoint at h
    rw [hl, List.pairwise_cons] at h
    exact h.1 _ hold.1
  have hqp : (g 23, (reg m0 .rcx).toNat) ≠ (reg m0 .rdi, (reg m0 .rsi).toNat) := by
    intro h
    have h1 := (hla1.2.2 _ hqlive).2.2.2.2.1
    have h2 := (hla1.2.2 _ hlive).2.2.2.2.1
    rw [(Prod.mk.inj h).1] at hap
    unfold Apart at hap
    simp only at h1 h2
    omega
  have hrt1 : RtAt rt σ0 m0 (fun _ ↦ False) σ1 st1.data := by
    refine rtAt_of_same ⟨hinv1, hla1, hgs1, hown1⟩ hk1 hso1 (fun a ha ho => ?_)
      (inLim_not_got hpre hS48 hreg (L := [(0, 0, 48)]) rfl)
    have he := inLim_ent hpre hold hS48 hreg (L := [(0, 0, 48)]) rfl ha
    rcases hown1 a ho with h | h | h
    · exact he.2 (.inl h)
    · unfold Unm at h; have := he.1; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
    · exact h
  obtain ⟨hinv1', hla1', hgs1', hown1'⟩ := hrt1
  have hPc : (fun m ↦ FreePre rt Sp σ1 (reg m0 .rsi).toNat m ∧ m.df = false) st1.data := by
    refine ⟨⟨rtpre_callee hpre hS hrsp hst hinv1' hla1' (fun a ha => ?_) hgs1'.1, .inr ?_⟩,
      hm.df.trans hdf⟩
    · rcases hown1' a ha with h | h | h
      · exact .inl h
      · exact .inr h
      · exact h.elim
    · rw [hrdi]
      refine ⟨hlive, (hla1'.2.2 _ hlive).1, hnw, fun i hi hs => ?_⟩
      have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
      have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sp).toNat = (rspOf m0).toNat - 48 - Sp := by
        rw [rsp_sub (by omega), h48]
      unfold scratchRet at hs
      rw [hrsp, inRange_iff (by omega), h3] at hs
      exact blk_stack hpre hold (inRange_byte hnw hi) (by omega) (by omega)
  -- what `free` writes: the runtime's memory, its scratch stack, the old block
  have hRc : ∀ a, (σ1.own a ∨ scratch st1.data Sp a ∨ blk m0 a ∨
      (st1.data.dmem.get? a).isNone) → Out σ0 S m0 a ∨ Unm m0 a := by
    rintro a (ha | ha | ha | ha)
    · rcases hown1' a ha with h | h | h
      · exact .inl (.inl h)
      · exact .inr h
      · exact h.elim
    · exact .inl (scratch_out hpre hS hrsp ha)
    · exact .inl (.inr (.inr ha))
    · exact (hkm.isNoneRt ha).elim (fun h => .inl (h.elim .inl fun h => .inr (.inr h))) .inr
  refine Eventually.bind (At2.call hA hm hpc (hfr σ1 (reg m0 .rsi).toNat) hPc rfl (B := post3)
    (H' := NoH) (P' := Post3P rt σ0 S m0) (σ := []) (res := []) (resM := []) (p := 5)
    (lim := [(0, 0, 48)]) (clim := []) (cp := [])
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sp a ∨ blk m0 a ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 hA2 => post3_step hp hpre hS48 hA2
  rintro st2 ⟨⟨σ', hres, hhk2⟩, hdf2⟩
  rcases hres with ⟨h0, -⟩ | ⟨-, hpost, hlv⟩
  · rw [hrdi] at h0; exact absurd h0 hpne
  rw [hrdi] at hpost hlv
  have hso : SameOutside st1.data.dmem st2.data.dmem
      (fun a => σ1.own a ∨ scratch st1.data Sp a ∨ blk m0 a ∨ (st1.data.dmem.get? a).isNone) :=
    hpost.2.2.2.1
  have hk2 : ∀ i < (reg m0 .rcx).toNat, (st1.data.dmem.get? (g 23 + BitVec.ofNat 64 i)).isSome →
      (st2.data.dmem.get? (g 23 + BitVec.ofNat 64 i)).isSome := fun i hi hs =>
    hpost.keepFree.getRt (fun h => h.elim (hla1'.1 _ hqlive i hi) fun h => by
      rw [inRange_nat hnw, toNat_off hH.2.1 hi] at h
      unfold Apart at hap
      omega) hs
  have hg23 : gC [] [] [] (post2.envAt k g st.data) st2.data 23 = g 23 := rfl
  have hlv' : σ'.live = (g 23, (reg m0 .rcx).toNat) :: σ0.live.erase
      (reg m0 .rdi, (reg m0 .rsi).toNat) := by
    rw [hlv, hl, List.erase_cons_tail (by simpa using hqp)]
  have hqnw : NoWrap (g 23) (reg m0 .rcx).toNat := hH.2.1
  refine ⟨⟨hso.mono fun a ha => .inr (.inl ha), hRc, fun r b n' hr i hi ha => ?_,
      hpost.keepFree.map_rt (f := fun R a => (σ1.own a ∨ scratch st1.data Sp a ∨ blk m0 a ∨ (st1.data.dmem.get? a).isNone) ∧
        (R a ∨ Unm m0 a)) fun a h => h.elim (fun h => ⟨.inl h, (hown1' a h).elim (fun h => .inl (.inl h)) fun h => h.elim .inr False.elim⟩)
        fun h => ⟨.inr (.inr (.inl h)), .inl (.inr h)⟩, hpost.regs⟩,
    (fun c hc => by cases hc), fresh2_none (by decide : post3.rs.length ≤ 5),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a hh => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) (hh.elim id False.elim)), ?_⟩
  · have he := (regions_ent hpre hold hS48 hreg hr).2 i hi
    rcases hRc _ ha with h | h
    · exact he.2 h
    · have := he.1
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · -- `Post3P`
    refine ⟨hdf2, (hhk.trans hhk1).trans hhk2, ?_⟩
    rw [hg23]
    refine ⟨hne, fun i hi => ?_, σ', ⟨hpost.2.1, hpost.2.2.1, hgs1'.trans hpost.tail, fun a ha => ?_⟩,
      ⟨fun i hi => hk2 i hi (hk1 _ (hH.1 i hi)), hqnw, fun i hi => ?_⟩, hal, hlv'⟩
    · -- the new block's bytes: `free` does not write them
      have hi' : i < (reg m0 .rcx).toNat := by
        have : i < min (reg m0 .rsi).toNat (reg m0 .rcx).toNat := by
          simpa [NativeRustcX64.bytesOf] using hi
        omega
      have hns : ∀ h1 : (rspOf m0).toNat - S ≤ (g 23 + BitVec.ofNat 64 i).toNat,
          ¬(g 23 + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat + 8 :=
        fun h1 h2 => handed_not_stack hpre hH hi' h1 h2
      rw [hso _ ?_, hso1 _ ?_]
      · exact hby i hi
      · intro h
        obtain ⟨-, h1, h2⟩ := inLim_scratch hS0 hS48 hreg (L := [(0, 0, 48)]) rfl h
        exact hns (by omega) (by omega)
      · rintro (h | h | h | h)
        · exact hla1'.1 _ hqlive i hi' h
        · have := scratch_low hpre hS hrsp h
          exact hns (by omega) (by omega)
        · rw [blk, inRange_nat hnw, toNat_off hqnw hi'] at h
          unfold Apart at hap
          omega
        · have := hk1 _ (hH.1 i hi')
          rw [Option.isNone_iff_eq_none.mp h] at this
          cases this
    · rcases hpost.2.2.2.2.1 a ha with h | h | h
      · rcases hown1' a h with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact h.elim
      · exact (hkm.isNoneRt h).elim (fun h => h.elim .inl fun h => .inr (.inr h)) fun h => .inr (.inl h)
      · exact .inr (.inr h)
    · obtain ⟨h1, -, h3⟩ := hH.2.2 i hi
      refine ⟨h1.imp_right (Or.imp_right False.elim), fun ho => ?_, h3⟩
      exact hpost.2.2.1.1 _ (by rw [hlv']; exact List.mem_cons_self ..) i hi ho

/-- **After `posix_memalign`**: the return of `0`, or `memcpy` of the old block's bytes into the
new block, then `free`. -/
theorem post_step (hp : NativeRustcX64.Placed code k) (hmc : MemcpySpec Sp) (hfr : FreeSpec rt Sp)
    (hS : Sp + 48 ≤ S) (hpre : RtPre rt S σ0 m0) (hold : Old σ0 S m0)
    (hn : 0 < (reg m0 .rcx).toNat) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0) NoH post (PostP rt σ0 S m0) g st (rtRel fun a => σ0.own a ∨ blk m0 a)) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) st := by
  have hS48 : 48 ≤ S := by omega
  have hreg : (post.envAt k g st.data).regions = frameRs m0 := cut_regions rfl rfl hA
  obtain ⟨hdf, hhk, hpb, σ1, hrt1, hcase⟩ := hA.p
  obtain ⟨hinv1, hla1, hgs1, hown1⟩ := hrt1
  have hS0 := hpre.1.1
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have hb0 : (post.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 48 :=
    Env.base_eq (env := post.envAt k g st.data) (n := 56) (by rw [hreg]; rfl)
  have hv23 : (post.envAt k g st.data).vars 23 = g 23 := rfl
  have hv22 : (post.envAt k g st.data).vars 22 = g 22 := rfl
  have hnw := hold.2.1
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPost ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · -- the new block: `memcpy(out, p, min(old, n))`
    rintro st1 ⟨hm, hc, hpc⟩
    have hz : cZ.eval (post.envAt k g st.data) = true := by
      have := hc.1
      simp only [SBool.eval] at this
      exact this
    have hcz := (cZ_spec hz).symm
    rw [hv23, hv22] at hcz
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hcz
    obtain ⟨hne, h22⟩ := hcz
    obtain ⟨-, hH, hal, hlv⟩ := hcase.resolve_right fun h => h.1 h22
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (post.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]
      exact BitVec.add_zero _
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel)
    have hhk1 : HoleKept st.data st1.data := HoleKept.of_sameOutside hso1 fun _ h =>
      have he := inLim_ent hpre hold hS48 hreg (L := [(0, 0, 48)]) rfl h
      hA.kept.getRt (fun h => he.2 (h.elim .inl fun h => .inr (.inr h))) he.1
    have hrdi : reg st1.data .rdi = g 23 := hm.regs .rdi (.var 23) rfl
    have hrsi : reg st1.data .rsi = reg m0 .rdi :=
      (hm.regs .rsi (.var 5) rfl).trans (hA.fixed.regs .rdi)
    -- the bytes `memcpy` copies, `c`
    obtain ⟨c, hc⟩ : ∃ c, min (reg m0 .rsi).toNat (reg m0 .rcx).toNat = c := ⟨_, rfl⟩
    have hv4 : (post.envAt k g st.data).vars 4 = reg m0 .rsi := hA.fixed.regs .rsi
    have hv2 : (post.envAt k g st.data).vars 2 = reg m0 .rcx := hA.fixed.regs .rcx
    have hrdx : (reg st1.data .rdx).toNat = c := by
      show (st1.data.regs.get64 .rdx).toNat = _
      rw [hm.regs .rdx minS rfl, minS_spec, hv4, hv2, ← hc]
    have hkm : KeptRel (rtRel fun a => σ0.own a ∨ blk m0 a) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hst : ∀ a : BitVec 64, (rspOf m0).toNat - S ≤ a.toNat → a.toNat < (rspOf m0).toNat + 8 → (st1.data.dmem.get? a).isSome :=
      fun a h1 h2 => hkm.getRt (fun h => h.elim (stack_ok hpre h1 h2).2 fun hb => blk_stack hpre hold hb h1 h2) (stack_ok hpre h1 h2).1
    have hlive : (reg m0 .rdi, (reg m0 .rsi).toNat) ∈ σ1.live := by
      rw [hlv]; exact List.mem_cons_of_mem _ hold.1
    have hqlive : (g 23, (reg m0 .rcx).toNat) ∈ σ1.live := by
      rw [hlv]; exact List.mem_cons_self ..
    have hn0 : 0 < (reg m0 .rsi).toNat := (hla1.2.2 _ hlive).2.2.2.2.1
    have hap : Apart (g 23) (reg m0 .rcx).toNat (reg m0 .rdi) (reg m0 .rsi).toNat := by
      have h := hla1.2.1
      unfold LiveDisjoint at h
      rw [hlv, List.pairwise_cons] at h
      exact h.1 _ hold.1
    have hqnw : NoWrap (g 23) (reg m0 .rcx).toNat := hH.2.1
    -- the new block is apart from the stack
    have hbs : ∀ i < (reg m0 .rcx).toNat, ¬((rspOf m0).toNat - S ≤ (g 23 + BitVec.ofNat 64 i).toNat ∧
        (g 23 + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat + 8) :=
      fun i hi h => handed_not_stack hpre hH hi h.1 h.2
    -- the old block's bytes at the call are the entry's
    have hpb1 : ∀ i < (reg m0 .rsi).toNat, st1.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) =
        m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi => by
      rw [hso1 _ fun h => ?_]
      · exact hpb i hi
      obtain ⟨-, h1, h2⟩ := inLim_scratch hS0 hS48 hreg (L := [(0, 0, 48)]) rfl h
      exact blk_stack hpre hold (inRange_byte hnw hi) (by omega) (by omega)
    have hPc : (fun m ↦ MemcpyPre m ∧ StackOk m Sp ∧ m.df = false) st1.data := by
      refine ⟨⟨stackOk_callee hpre (n := 0) (by omega) hrsp hst, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        stackOk_callee hpre (by omega) hrsp hst, hm.df.trans hdf⟩
      · rw [hrdi, hrdx]; exact fun i hi => hk1 _ (hH.1 i (by omega))
      · rw [hrsi, hrdx]; exact fun i hi => hk1 _ ((hla1.2.2 _ hlive).1 i (by omega))
      · rw [hrdi, hrdx]; unfold NoWrap at hqnw ⊢; omega
      · rw [hrsi, hrdx]; unfold NoWrap at hnw ⊢; omega
      · rw [hrdi, hrsi, hrdx]; unfold Apart at hap ⊢; omega
      · rw [hrdi, hrdx]
        unfold Apart
        rw [hrsp, h48]
        refine Classical.byContradiction fun hc' => ?_
        simp only [not_or, Nat.not_le] at hc'
        have : ∃ i < (reg m0 .rcx).toNat, (rspOf m0).toNat - 48 ≤ (g 23).toNat + i ∧
            (g 23).toNat + i < (rspOf m0).toNat - 40 := by
          by_cases hg : (rspOf m0).toNat - 48 ≤ (g 23).toNat
          · exact ⟨0, hn, by omega, by omega⟩
          · exact ⟨(rspOf m0).toNat - 48 - (g 23).toNat, by omega, by omega, by omega⟩
        obtain ⟨i, hi, hi1, hi2⟩ := this
        exact hbs i hi (by rw [toNat_off hqnw hi]; omega)
    -- what `memcpy` writes: the new block's first `c` bytes and its scratch stack
    have hRc : ∀ a, (InRange (g 23) c a ∨ scratch st1.data Sp a) → Out σ0 S m0 a ∨ Unm m0 a := by
      rintro a (ha | ha)
      · obtain ⟨i, hi, rfl⟩ := byte_of_inRange (by unfold NoWrap at hqnw ⊢; omega) ha
        rcases (hH.2.2 i (by omega)).1 with h | h | h
        · exact .inl (.inl h)
        · exact .inr h
        · exact h.elim
      · exact .inl (scratch_out hpre hS hrsp ha)
    have hrt1 : RtAt rt σ0 m0 (fun _ ↦ False) σ1 st1.data := by
      refine rtAt_of_same ⟨hinv1, hla1, hgs1, hown1⟩ hk1 hso1 (fun a ha ho => ?_)
        (inLim_not_got hpre hS48 hreg (L := [(0, 0, 48)]) rfl)
      have he := inLim_ent hpre hold hS48 hreg (L := [(0, 0, 48)]) rfl ha
      rcases hown1 a ho with h | h | h
      · exact he.2 (.inl h)
      · unfold Unm at h; have := he.1; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
      · exact h
    refine Eventually.bind (At2.call hA hm hpc hmc hPc rfl (B := post2) (H' := NoH)
      (P' := Post2P rt σ0 S m0) (σ := []) (res := []) (resM := []) (p := 5)
      (lim := [(0, 0, 48)]) (clim := []) (cp := [])
      (Rc := fun a => InRange (g 23) c a ∨ scratch st1.data Sp a)
      (by decide +kernel) ?_) fun st2 hA2 => post2_step hp hfr hS hpre hold hA2
    rintro st2 ⟨⟨⟨dm, ⟨-, hbytes, hsoA, hsv⟩, hso2⟩, hk2⟩, hdf2⟩
    have hg23 : gC [] [] [] (post.envAt k g st.data) st2.data 23 = g 23 := rfl
    have hso : SameOutside st1.data.dmem st2.data.dmem
        (fun a => InRange (g 23) c a ∨ scratch st1.data Sp a) := by
      have := hsoA.trans hso2
      rw [hrdi, hrdx] at this
      exact this
    -- `memcpy` writes the new block and its scratch stack, both data memory at the call
    have hhk2 : HoleKept st1.data st2.data := HoleKept.of_sameOutside hso fun a ha => by
      rcases ha with ha | ha
      · obtain ⟨i, hi, rfl⟩ := byte_of_inRange (by unfold NoWrap at hqnw ⊢; omega) ha
        exact hk1 _ (hH.1 i (by omega))
      · have := scratch_low hpre hS hrsp ha
        exact hst _ (by omega) (by omega)
    rw [hrdi, hrsi, hrdx, bytesOf_congr fun i hi => hpb1 i (by omega)] at hbytes
    refine ⟨⟨hso.mono fun a ha => .inr (.inl ha), hRc, fun r b n' hr i hi ha => ?_, Kept.toRel hk2, hsv.1⟩,
      (fun c hc => by cases hc), fresh2_none (by decide : post2.rs.length ≤ 5),
      (fun q hq => by cases hq), (fun q hq => by cases hq),
      fun a hh => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) (hh.elim id False.elim)), ?_⟩
    · have he := (regions_ent hpre hold hS48 hreg hr).2 i hi
      rcases hRc _ ha with h | h
      · exact he.2 h
      · have := he.1
        unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    · -- `Post2P`
      refine ⟨hdf2, (hhk.trans hhk1).trans hhk2, ?_⟩
      rw [hg23]
      refine ⟨hne, ?_, σ1, rtAt_of_same hrt1 hk2 hso ?_ ?_,
        ⟨fun i hi => hk2 _ (hk1 _ (hH.1 i hi)), hH.2⟩, hal, hlv⟩
      · rw [hc]
        intro i hi
        have hi' : i < c := by simpa [NativeRustcX64.bytesOf] using hi
        rw [hso2 _ fun h => hbs i (by omega) (by have := scratch_low hpre hS hrsp h; omega)]
        exact hbytes i hi
      · rintro a (ha | ha) ho
        · obtain ⟨i, hi, rfl⟩ := byte_of_inRange (by unfold NoWrap at hqnw ⊢; omega) ha
          exact (hH.2.2 i (by omega)).2.1 ho
        · have hsl := scratch_low hpre hS hrsp ha
          rcases hrt1.2.2.2 a ho with h | h | h
          · exact not_stack hpre (.inl h) (by omega) (by omega)
          · exact not_stack hpre (.inr h) (by omega) (by omega)
          · exact h
      · rintro l hl i hi (ha | ha)
        · refine hgs1.1.2.1 _ hqlive l hl i hi ?_
          show InRange (g 23) (reg m0 .rcx).toNat _
          unfold InRange at ha ⊢
          omega
        · obtain ⟨hlo1, hlo2⟩ := scratch_low hpre hS hrsp ha
          refine hpre.2.2.2.2.2 l hl i hi ?_
          have hS1 := hpre.1.2.1
          unfold scratchRet
          rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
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
    rw [hv23, hv22] at hcz
    have hrax : reg st'.data .rax = 0 := hm.regs .rax (.lit 0) rfl
    have hl : σ1.live = σ0.live := by
      rcases hcase with ⟨h0, -, -, hl⟩ | ⟨-, hl⟩
      · have hne : g 23 ≠ 0 := (hla1.2.2 _ (by rw [hl]; exact List.mem_cons_self ..)).2.2.1
        rw [decide_eq_false hne, decide_eq_true h0] at hcz
        exact absurd hcz (by decide)
      · exact hl
    refine .done _ ⟨h1, h2, ⟨σ1, .inl ⟨hrax, ⟨⟨h3.regs, fun p hp hm0 => ?_⟩, by rw [hd]; exact hinv1, by rw [hd]; exact hla1,
      fun a ha => ?_, fun a ha => ?_, by rw [hd]; exact hgs1⟩, hl⟩, hhk'⟩, hm.df.trans hdf⟩
    · by_cases hb : blk m0 p
      · obtain ⟨i, hi, rfl⟩ := byte_of_inRange hnw hb
        rw [hd, hpb i hi]
        exact hm0
      · exact h3.kept.getRt (fun h => h.elim (fun h => hp (.inl h)) hb) hm0
    · by_cases hb : blk m0 a
      · obtain ⟨i, hi, rfl⟩ := byte_of_inRange hnw hb
        rw [hd]
        exact hpb i hi
      refine h4 a fun h => ha ?_
      rcases h with h | h | h | h
      · exact .inr (.inl (inLim_scratch hS0 hS48 hreg (L := post.dirty ++ []) rfl h).1)
      · exact h.elim
      · rcases h with h | h | h
        · exact .inl h
        · refine .inr (.inl ?_)
          unfold scratch
          rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h ⊢
          omega
        · exact absurd h hb
      · exact .inr (.inr (.inr h))
    · rcases hown1 a ha with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact h.elim

omit [Host] in
/-- A byte of the scratch stack is on the stack with the return address. -/
theorem scratch_ret {m : MachineData} {S : Nat} {a : BitVec 64} (h : scratch m S a) :
    scratchRet m S a := by
  unfold scratchRet
  unfold scratch InRange at h
  unfold InRange
  omega

/-- **The entry's walk**: the tail call of `realloc`, or the call of `posix_memalign` and what
follows it. -/
theorem entry_step (hp : NativeRustcX64.Placed code k) (hral : ReallocSpec rt S) (hpm : PosixMemalignSpec rt Sp)
    (hmc : MemcpySpec Sp) (hfr : FreeSpec rt Sp) (hS : Sp + 48 ≤ S) (hpre : RtPre rt S σ0 m0)
    (hold : Old σ0 S m0) (hn : 0 < (reg m0 .rcx).toNat) (hdf : m0.df = false) {j : Nat}
    (hj : (reg m0 .rdx).toNat = 2 ^ j) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hS48 : 48 ≤ S := by omega
  have hA := entry_at (k := k) hpre hold hdf hS48
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨⟨hS0, hS1, -⟩, hinv0, hla0, -, hgs0, hoff⟩ := id hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have hnw := hold.2.1
  have hb0 : (entry.envAt k (g0 m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 48 :=
    Env.base_eq (env := entry.envAt k (g0 m0) m0) (n := 56) (by rw [hreg]; rfl)
  have hv2 : (entry.envAt k (g0 m0) m0).vars 2 = reg m0 .rcx := hA.fixed.regs .rcx
  have hv3 : (entry.envAt k (g0 m0) m0).vars 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hv5 : (entry.envAt k (g0 m0) m0).vars 5 = reg m0 .rdi := hA.fixed.regs .rdi
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wEntry ⟨rfl, trivial, trivial⟩ ?_
  -- the walk's leaves: the call of `posix_memalign`, then the tail call; the tail call first here
  refine ⟨?_, ?_, trivial⟩
  rotate_left
  · -- the tail call of `realloc(p, n)`
    intro st ⟨hm, hc, hpc⟩
    have hcA := (cA_spec hc.1).symm
    rw [hv3, hv2] at hcA
    simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hcA
    have hk : Kept m0.dmem st.data.dmem := hm.kept_ro hA.wf
    have hw : SameOutside m0.dmem st.data.dmem (scratch m0 S) :=
      (hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel)).mono fun a h =>
        (inLim_scratch hS0 hS48 hreg (L := [(0, 0, 48)]) rfl h).1
    have hrsp : rspOf st.data = rspOf m0 := by
      rw [show rspOf st.data = _ from hm.regs .rsp (.ptr 0 48) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 48 = _
      rw [hb0]
      show rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 48 = _
      exact BitVec.sub_add_cancel _ _
    have hrdi : reg st.data .rdi = reg m0 .rdi := (hm.regs .rdi (.var 5) rfl).trans hv5
    have hrsi : reg st.data .rsi = reg m0 .rcx := (hm.regs .rsi (.var 2) rfl).trans hv2
    have hsv : Saved m0 st.data := by
      refine ⟨fun r hr => ?_, hk⟩
      cases r <;> first
        | exact (hm.regs _ (.var _) rfl).trans (hA.fixed.regs _)
        | cases hr
    have hPc : RtPre rt S σ0 st.data :=
      ProverX64V3Clmul.Runtime.RtPre.of_same hpre hrsp hk hw
        (fun a ha ho => hpre.2.2.2.1 a (scratch_ret ha) ho)
        (fun l hl i hi h => hoff l hl i hi (scratch_ret h))
    have hscr : ∀ a, scratchRet st.data S a = scratchRet m0 S a := fun a => by
      unfold scratchRet; rw [hrsp]
    have hret : ∀ i < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) =
        m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) := fun i hi => hw _ fun h => by
      unfold scratch at h
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
        toNat_add_ofNat _ _ (by omega)] at h
      omega
    have hpb : ∀ i < (reg m0 .rsi).toNat, st.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) =
        m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi =>
      hw _ fun h => hold.2.2 i hi (scratch_ret h)
    -- the walk writes only its frame, data memory at the entry
    have hhk0 : HoleKept m0 st.data := HoleKept.of_sameOutside
      (hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel)) fun _ h =>
        (inLim_ent hpre hold hS48 hreg (L := [(0, 0, 48)]) rfl h).1
    obtain ⟨d, pc⟩ := st
    simp only [Stop.Ok] at hpc
    subst hpc
    refine Eventually.mono (hral σ0 (reg m0 .rsi).toNat d ⟨hPc, by rw [hrdi]; exact hold.1,
        by rw [hrdi]; exact fun i hi => hk _ ((hla0.2.2 _ hold.1).1 i hi), by rw [hrdi]; exact hnw,
        by rw [hrdi]; exact fun i hi => by rw [hscr]; exact hold.2.2 i hi,
        by rw [hrsi]; exact hn, hm.df.trans hdf⟩)
      fun st' ⟨h1, h2, ⟨σ', hres, hhk2⟩, hdf'⟩ =>
        ⟨h1.trans (ProverX64V3Clmul.Runtime.retOf_congr hrsp hret), by rw [h2, hrsp],
          ⟨σ', ?_, hhk0.trans hhk2⟩, hdf'⟩
    simp only [hrdi, hrsi] at hres
    rcases hres with ⟨h0, hpost, hl⟩ | ⟨h0, hpost, hH, hma, hby, hl⟩
    · exact .inl ⟨h0, rtpost_of_scratch hw hrsp hsv hpost, hl⟩
    · refine .inr ⟨h0, rtpost_of_scratch hw hrsp hsv hpost, handed_of_scratch hk hrsp hH, ?_,
        by rw [← bytesOf_congr (fun i hi => hpb i (by omega))]; exact hby, hl⟩
      rw [hj]
      exact aligned_of_malloc hma (hj ▸ hcA.1) (hj ▸ hcA.2)
  · -- the call of `posix_memalign`
    rintro st1 ⟨hm, -, hpc⟩
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]
      exact BitVec.add_zero _
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel)
    have hhk1 : HoleKept m0 st1.data := HoleKept.of_sameOutside hso1 fun _ h =>
      (inLim_ent hpre hold hS48 hreg (L := [(0, 0, 48)]) rfl h).1
    have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hinv0 fun a ha =>
      hso1 a fun h => (inLim_ent hpre hold hS48 hreg (L := [(0, 0, 48)]) rfl h).2 (.inl ha)
    have hgs := ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs0 hso1
      (inLim_not_got hpre hS48 hreg (L := [(0, 0, 48)]) rfl)
    have hPc := rtpre_callee hpre hS hrsp (fun _ h1 h2 => hk1 _ (stack_ok hpre h1 h2).1) hinv
      (ProverX64V3Clmul.Runtime.LiveApart.of_kept hla0 hk1) (fun a h => .inl h) hgs
    -- the arguments
    have hout : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 8 := by
      show st1.data.regs.get64 .rdi = _
      rw [hm.regs .rdi (.ptr 0 8) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 8 = _
      rw [hb0]
      rfl
    have hout' : (reg st1.data .rdi).toNat = (rspOf m0).toNat - 40 := by
      rw [hout, toNat_add_ofNat _ _ (by rw [h48]; omega), h48]
      omega
    have hrsi : (reg st1.data .rsi).toNat = if 9 ≤ 2 ^ j then 2 ^ j else 8 := by
      show (st1.data.regs.get64 .rsi).toNat = _
      rw [hm.regs .rsi alignS rfl, alignS_spec, hv3, hj]
    have hrdx : reg st1.data .rdx = reg m0 .rcx := (hm.regs .rdx (.var 2) rfl).trans hv2
    have hob : ∀ i < 8, (rspOf m0).toNat - 40 ≤ (reg st1.data .rdi + BitVec.ofNat 64 i).toNat ∧
        (reg st1.data .rdi + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat - 32 := fun i hi => by
      rw [toNat_add_ofNat _ _ (by omega), hout']
      omega
    have hPre : PosixMemalignPre rt Sp σ0 st1.data ∧ st1.data.df = false := by
      refine ⟨⟨hPc, by rw [hrsi]; exact palign.1, fun i hi => ?_, by unfold NoWrap; omega,
        fun i hi => ⟨?_, ?_⟩, fun l hl i hi hin => ?_, by rw [hrdx]; exact hn⟩, hm.df.trans hdf⟩
      · exact hk1 _ (stack_ok hpre (a := reg st1.data .rdi + BitVec.ofNat 64 i)
          (by have := hob i hi; omega) (by have := hob i hi; omega)).1
      · exact (stack_ok hpre (a := reg st1.data .rdi + BitVec.ofNat 64 i)
          (by have := hob i hi; omega) (by have := hob i hi; omega)).2
      · unfold scratchRet
        rw [hrsp]
        have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sp).toNat =
            (rspOf m0).toNat - 48 - Sp := by rw [rsp_sub (by omega), h48]
        rw [inRange_iff (by omega), h3]
        have := hob i hi
        omega
      · rw [inRange_nat (by unfold NoWrap; omega), hout'] at hin
        refine hoff l hl i hi ?_
        unfold scratchRet
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
        omega
    have hb0' : (entry.envAt k (g0 m0) m0).regions[0]? =
        some (rspOf m0 - BitVec.ofNat 64 48, 56) := by rw [hreg]; rfl
    have hnwo : NoWrap (reg st1.data .rdi) 8 := by unfold NoWrap; omega
    refine Eventually.bind (At2.call hA.toRel hm hpc (hpm σ0) hPre rfl (B := post) (H' := NoH)
      (P' := PostP rt σ0 S m0) (σ := []) (res := [(.rax, 22)]) (resM := [(0, 8, 23)]) (p := 5)
      (lim := [(0, 0, 48)]) (clim := [(0, 8, 16)]) (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sp a ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 hA2 => post_step hp hmc hfr hS hpre hold hn hA2
    rintro st2 ⟨⟨σ', hres, hhk2⟩, hdf2⟩
    have hpost : RtPost rt Sp σ0 σ' (InRange (reg st1.data .rdi) 8) st1.data st2.data := by
      rcases hres with ⟨-, q, h, -⟩ | ⟨-, h, -⟩
      · exact h
      · exact ProverAsm.Runtime.X64.FinishGrow.rtpost_mono h fun _ h => h.elim
    have hown2 : ∀ a, σ'.own a → σ0.own a ∨ Unm m0 a ∨ False := by
      intro a ha
      rcases hres with ⟨-, q, -, hng, -⟩ | ⟨-, h, -⟩
      · exact (hng a ha).imp_right fun h => .inl (unm_of_kept hk1 h)
      · rcases h.2.2.2.2.1 a ha with h | h | h
        · exact .inl h
        · exact .inr (.inl (unm_of_kept hk1 h))
        · exact h.elim
    have hg23 : gC [] [(.rax, 22)] [(0, 8, 23)] (entry.envAt k (g0 m0) m0) st2.data 23 =
        word st2.data.dmem (reg st1.data .rdi) := by
      show word _ ((entry.envAt k (g0 m0) m0).base 0 + BitVec.ofNat 64 8) = _
      rw [hb0, hout]
    have hg22 : gC [] [(.rax, 22)] [(0, 8, 23)] (entry.envAt k (g0 m0) m0) st2.data 22 =
        reg st2.data .rax := rfl
    refine ⟨⟨hpost.2.2.2.1.mono fun a ha => ?_, fun a ha => ?_, fun r b n hr i hi ha => ?_,
        hpost.keep.map_rt (f := fun R a => (σ0.own a ∨ scratch st1.data Sp a ∨ (st1.data.dmem.get? a).isNone) ∧
          (R a ∨ Unm m0 a)) fun a h => ⟨.inl h, .inl (.inl h)⟩, hpost.regs⟩,
      (fun c hc => by cases hc), fresh2_none (by decide : post.rs.length ≤ 5),
      (fun q hq => by cases hq), (fun q hq => by cases hq),
      fun a hh => .inl (covered_all (ex := exOf [(.rax, 22)] [(0, 8, 23)]) (gC_gok _ _ _ _ _)
        (by decide +kernel) (hh.elim id False.elim)), ?_⟩
    · -- the callee's footprint
      rcases ha with ha | ha | ha | ha
      · exact .inr (.inl (.inl ha))
      · exact .inr (.inl (.inr (.inl ha)))
      · refine .inl ⟨(0, 8, 16), List.mem_singleton_self _, _, 56, hb0', ?_, ?_⟩ <;>
        · rw [inRange_nat hnwo, hout'] at ha
          simp only
          rw [h48]
          omega
      · exact .inr (.inl (.inr (.inr ha)))
    · rcases ha with ha | ha | ha
      · exact .inl (.inl ha)
      · exact .inl (scratch_out hpre hS hrsp ha)
      · exact .inr (unm_of_kept hk1 ha)
    · have he := (regions_ent hpre hold hS48 hreg hr).2 i hi
      rcases ha with ha | ha | ha
      · exact he.2 (.inl ha)
      · exact he.2 (scratch_out hpre hS hrsp ha)
      · have := hk1 _ he.1
        rw [Option.isNone_iff_eq_none.mp ha] at this
        cases this
    · -- `PostP`
      have hpb : ∀ i < (reg m0 .rsi).toNat, st2.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) =
          m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi => by
        have hb := inRange_byte hnw hi
        have ht := toNat_off hnw hi
        refine (hpost.2.2.2.1 _ ?_).trans (hso1 _ fun h => ?_)
        · rintro (h | h | h | h)
          · exact blk_not_own hpre hold hb h
          · have := scratch_low hpre hS hrsp h
            exact blk_stack hpre hold hb (by omega) (by omega)
          · rw [inRange_nat hnwo, hout'] at h
            exact blk_stack hpre hold hb (by omega) (by omega)
          · have := hk1 _ ((hla0.2.2 _ hold.1).1 i hi)
            rw [Option.isNone_iff_eq_none.mp h] at this
            cases this
        · obtain ⟨-, h1, h2⟩ := inLim_scratch hS0 hS48 hreg (L := [(0, 0, 48)]) rfl h
          exact blk_stack hpre hold hb (by omega) (by omega)
      refine ⟨hdf2, hhk1.trans hhk2, hpb, σ',
        ⟨hpost.2.1, hpost.2.2.1, hpost.tail, hown2⟩, ?_⟩
      rw [hg22, hg23]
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

end

/-- **`__rust_realloc` meets `RustReallocSpec`**, from `realloc`'s contract with the same stack,
and `posix_memalign`'s, `memcpy`'s and `free`'s with 48 bytes less. -/
theorem rust_realloc_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S Sp : Nat}
    (hral : ReallocSpec rt S) (hpm : PosixMemalignSpec rt Sp) (hmc : MemcpySpec Sp)
    (hfr : FreeSpec rt Sp) (hS : Sp + 48 ≤ S) : RustReallocSpec rt S := by
  rintro σ0 m0 ⟨hpre, hlive, -, hnw, hscr, hn, ⟨j, hj⟩, hdf⟩
  rw [show Kraken.label! rustReallocLabel = Host.addrOf k from hp.label (j := 0) rfl]
  exact Eventually.mono (entry_step hp hral hpm hmc hfr hS hpre ⟨hlive, hnw, hscr⟩ hn hdf hj)
    fun _ h => h

end

#guard_axioms rust_realloc_spec

end ProverAsm.Runtime.X64.RustRealloc
