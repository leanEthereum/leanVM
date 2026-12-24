module

public import ProverAsm.Runtime.X64.FinishGrow
public meta import ProverAsm.Runtime.X64.FinishGrow
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
public import ProverAsm.Runtime.Word

/-!
# `finish_grow` of `pcs`, for the alignment `64`, by its cuts

`RawVecInner::finish_grow(out, cap, ptr, new_cap, align, size)` (RDI, RSI, RDX, RCX, R8, R9) of the
`pcs` crate (`fgSym`). Its code is not `lean_vm_core`'s (`FinishGrow.lean`): it tests
`align < 17 && align ≤ n` before `malloc` or `realloc`, and gives `posix_memalign` the alignment
`max align 8`. For the alignment `64` of `Vec<Line>` (`ReservePcs.lean`) the test fails, so
`malloc` and `realloc` are never called:

- it computes the new block's size `n = size · new_cap` (R14); on an overflow, or `n > 2^63 - 64`,
  it writes the error `1` and `0` (`CapacityOverflow`) at `out` and returns;
- capacity `0`: `posix_memalign(&tmp, 64, n)`; on success (zero result, `tmp` not null) it writes
  `0`, `tmp` and `n` at `out`, else the error `1`, `64` and `n` (`AllocError`);
- capacity not `0` (Rust's `realloc_fallback`): `posix_memalign(&tmp, 64, n)`, then
  `memcpy(tmp, ptr, size · cap)` and `free(ptr)`, and `0`, `tmp`, `n` at `out`; if
  `posix_memalign` fails, the error `1`, `64`, `n`, the old block neither copied nor freed.

`tmp` is the word at `8(%rsp)` of the frame (region 0, offset 16), apart from the callee's scratch
stack and return address and from `out`, the old and the new block (`slot_*`). A successful
`posix_memalign`'s block is live, so not null (`LiveMapped`): the code's null test fails on it. The
new block is aligned to `64` on both paths (`PosixMemalignSpec`), hence as `malloc`'s.

The contract is `FinishGrow.FgSpecQ fgSym rt (Salloc + 80) size 64` (`fg_spec_pcs`), from the
allocator's: `posix_memalign`, `memcpy`, `free`, each with `Salloc` bytes of stack, called 80 bytes
below the entry's RSP (six pushes, 24 bytes of locals, the callee's return slot).

The cuts: the entry (the frame of 80 bytes, `out`, the GOT slots of `posix_memalign`, `free` and
`memcpy`), `fm` before the call of `posix_memalign` for a new block, `pF` after it, `pR` after the
call of `posix_memalign` for a regrown block, `pC` after `memcpy`, `pFr` after `free`. The GOT slots
of `malloc` and `realloc` are no regions: the walks stop at those calls, on paths whose conditions
the alignment `64` refutes.

UNBUILT DRAFT: the leaves' order and the shapes of the walker's conditions for the result tests
(`cEax`, `cPosOk`) are written from the assembly and must be confirmed at the first `--dev` build.
-/

namespace ProverAsm.Runtime.X64.FinishGrowPcs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Std.RawVecInnerFinishGrow
open ProverAsm.Runtime.X64.FinishGrow (nbytes cOk cOk_spec cOk_of_le cZero cZero_spec frameWords
  hdr old nbOf NoH rsp_sub add_ofNat_sub inRange_nat toNat_off unm_of_kept wfro_of word_at
  rtpost_mono old_of_ne old_of_eq bytesOf_congr FgPreQ FgPostAl FgPostQ FgSpecQ)

set_option Elab.async false

public section

@[expose] public section

/-- `finish_grow`'s symbol in `pcs`. -/
def fgSym : Label :=
  "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1Q7I9Pn6ABD_14pcs_x86v3clmul"

/-- The runtime functions the function calls on the alignment `64`, in `runtimeSyms`'s order. -/
def fgSyms : List Label := ["posix_memalign", "free", "memcpy"]

/-- The entry: the frame of 80 bytes, region 1 `out` (RDI, 24 bytes), regions 2 to 4 the GOT slots
of `posix_memalign`, `free` and `memcpy` (ghosts 18 to 20); the call of `posix_memalign` for a
regrown block returns to directive 66. -/
def entry : Cut2 := Cut2.entryGot 80 [(5, 24)] fgSyms 66

/-- A cut inside the function at `i`, its calls returning to `ret`, with the registers `regs` and
the frame's words `words` besides the pushed ones. -/
def mid (i ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := [(17, 88), (5, 24), (18, 8), (19, 8), (20, 8)]
  regs := regs
  words := frameWords ++ words ++ gotWords 1 fgSyms
  dirty := [(0, 0, 80)]
  labels := [(gotLabel "posix_memalign", 2), (gotLabel "free", 3), (gotLabel "memcpy", 4)]
  ret := ret
  ro := [2, 3, 4]

/-- `tmp`, the word at `8(%rsp)` (region 0, offset 16): `posix_memalign`'s result (ghost 31). -/
def slotW : Write := ⟨0, 16, 8, .var 31⟩

/-- The old capacity, stored at `16(%rsp)` (region 0, offset 24) before a regrowth. -/
def capW : Write := ⟨0, 24, 8, .var 4⟩

/-- Before the call of `posix_memalign` for a new block (capacity `0`). -/
def fm : Cut2 :=
  mid 89 98 [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, nbytes), (.r15, .var 3), (.r13, .lit 1),
    (.rbp, .var 7), (.r12, .var 12), (.r8, .var 8)] []

/-- After the call of `posix_memalign` for a new block: EAX its result (ghost 30), `tmp` ghost 31. -/
def pF : Cut2 :=
  mid 98 0 [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, nbytes), (.r15, .var 3), (.r13, .lit 1),
    (.rbp, .var 8), (.r12, .var 12), (.rax, .var 30)] [slotW]

/-- After the call of `posix_memalign` for a regrown block; R12 the size, the old capacity at
`16(%rsp)`; `memcpy` returns to directive 78. -/
def pR : Cut2 :=
  mid 66 78 [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, nbytes), (.r15, .var 3), (.r13, .lit 1),
    (.rbp, .var 8), (.r12, .var 9), (.rax, .var 30)] [slotW, capW]

/-- The registers after `memcpy` and after `free`: R12 the new block, R15 the old one. -/
def copyRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, nbytes), (.r15, .var 3), (.r13, .lit 1),
    (.rbp, .var 8), (.r12, .var 31)]

/-- After `memcpy`; `free` returns to directive 80. -/
def pC : Cut2 := mid 78 80 copyRegs [slotW, capW]

/-- After `free`. -/
def pFr : Cut2 := mid 80 0 copyRegs [slotW, capW]

sym_walk wEntry := run code (jumpTable code) [89] entry.i entry.S

sym_walk wFm := run code (jumpTable code) [] fm.i fm.S

sym_walk wPF := run code (jumpTable code) [] pF.i pF.S

sym_walk wPR := run code (jumpTable code) [] pR.i pR.S

sym_walk wPC := run code (jumpTable code) [] pC.i pC.S

sym_walk wPFr := run code (jumpTable code) [] pFr.i pFr.S

/-! ## The result tests -/

/-- `posix_memalign`'s result (ghost 30) is zero: `testl %eax, %eax`. -/
def cEax : SBool := .cmp .eq .W32 (.bin .and .W32 (.var 30) (.var 30)) (.lit 0)

/-- After a regrowth's `posix_memalign`, no jump to the error: its result is zero and `tmp`
(ghost 31) not null (`setne %al; sete %cl; orb %al, %cl; jne`, CL over the RCX the call left). -/
def cPosOk : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.reg .rcx) (.ite (cZero (.var 31)) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.var 30) (.ite (.not cEax) (.lit 1) (.lit 0)))) (.lit 0)

end

theorem cEax_spec [Kraken.Labels] {env : Env} {b : Bool} (h : cEax.eval env = b) :
    b = decide ((env.vars 30).setWidth 32 = 0#32) := by
  subst h
  simp [cEax, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  by_cases hx : BitVec.setWidth 32 (env.vars 30) = 0#32 <;> simp [hx]

theorem cPosOk_spec [Kraken.Labels] {env : Env} {b : Bool} (h : cPosOk.eval env = b) :
    b = decide ((env.vars 30).setWidth 32 = 0#32 ∧ env.vars 31 ≠ 0#64) := by
  subst h
  have he := cEax_spec (env := env) rfl
  have hz := cZero_spec (env := env) (x := .var 31) rfl
  simp only [cPosOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits,
    setWidth_replaceLow] at he hz ⊢
  by_cases h30 : (env.vars 30).setWidth 32 = 0#32 <;> by_cases h31 : env.vars 31 = 0#64 <;>
    simp_all

/-! ## The contract's parts -/

open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

/-- The function's outer memory, for a frame of `F` bytes: the runtime's at the entry, the stack
below the frame, the old block (`FinishGrow.Out`'s). -/
@[expose] def Out (F : Nat) (σ0 : RtState) (S size : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - F) a ∨ InRegions (old size m0) a

/-- A byte the function owns at the entry: data memory, not outer memory. -/
@[expose] def Ent (F : Nat) (σ0 : RtState) (S size : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬Out F σ0 S size m0 a

/-- The runtime at `σ1` in `d`: its invariant, its live blocks apart from its memory and mapped,
its GOT slots, its memory what it owned at the entry, was not data memory then or is the old
block. -/
@[expose] def RtAt [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (size : Nat) (m0 : MachineData) (σ1 : RtState)
    (d : MachineData) : Prop :=
  rt.Inv σ1 d.dmem ∧ LiveApart σ1 d.dmem ∧ GotSlots σ1 d.dmem ∧
    ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a ∨ InRegions (old size m0) a

/-- The ranges a cut's walk may write: in the frame and the return address, or in `out`. -/
@[expose] def okq (F : Nat) (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ F + 8)) || (q.1 == 1 && decide (q.2.2 ≤ 24))

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr size : Nat} {σ0 : RtState} {m0 : MachineData}

omit [Host] in
/-- Such a byte is not the function's. -/
theorem not_ent {a : BitVec 64} (h : σ0.own a ∨ Unm m0 a ∨ InRegions (old size m0) a)
    (he : Ent 80 σ0 S size m0 a) : False := by
  rcases h with h | h | h
  · exact he.2 (.inl h)
  · have := he.1; unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  · exact he.2 (.inr (.inr h))

omit [Host] in
/-- **Writes to the function's bytes leave the hole alone**: they are data memory at the entry. -/
theorem holeKept_ent {d d' : MachineData} {W : BitVec 64 → Prop} (h : HoleKept m0 d)
    (hso : SameOutside d.dmem d'.dmem W) (hW : ∀ a, W a → Ent 80 σ0 S size m0 a) :
    HoleKept m0 d' :=
  fun p hp hn => by
    rw [hso p fun hw => by
      have := (hW p hw).1
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this]
    exact h p hp hn

/-- The regions of every cut: the frame, `out`, the three GOT slots. -/
@[expose] def frameRs (m0 : MachineData) : List Region :=
  (rspOf m0 - BitVec.ofNat 64 80, 88) :: (reg m0 .rdi, 24) :: fgSyms.map fun l => (gotAddr l, 8)

/-- The old block does not wrap. -/
theorem old_noWrap (hpre : FgPreQ 64 rt S size σ0 m0) {r : Region} (hr : r ∈ old size m0) :
    NoWrap r.1 r.2 := (hpre.2.2.2.2.2.1 r hr).2.2

omit [Host] in
theorem fgSyms_sub : fgSyms.Sublist runtimeSyms := by decide

/-- **The GOT slots of `posix_memalign`, `free` and `memcpy`**, as `FinishGrow.got`. -/
theorem got (hpre : FgPreQ 64 rt S size σ0 m0) :
    (GotAt m0 S [(reg m0 .rdi, 24)] fgSyms ∧
      ∀ l ∈ fgSyms, ∀ i < 8, ¬σ0.own (gotAddr l + BitVec.ofNat 64 i)) ∧
    ∀ l ∈ runtimeSyms, ∀ i < 8, ∀ r ∈ old size m0, ¬InRange r.1 r.2 (gotAddr l + BitVec.ofNat 64 i) :=
  ⟨hpre.2.1.gotAt fgSyms_sub fun x hx => by
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨hpre.2.2.2.2.2.2.2.1, Nat.succ_pos 23, hpre.2.2.2.2.2.2.2.2.2.2.2⟩,
    fun l hl i hi r hr => hpre.2.1.2.2.2.2.1.2.1 r (hpre.2.2.2.2.2.1 r hr).1 l hl i hi⟩

/-- **A byte is the function's** when it is data memory, not the runtime's, not in the stack
below the frame and not in the old block. -/
theorem ent_of (hpre : FgPreQ 64 rt S size σ0 m0) {a : BitVec 64} (hmap : (m0.dmem.get? a).isSome)
    (hown : ¬σ0.own a)
    (hst : ¬((rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 80))
    (hold : ∀ r ∈ old size m0, ¬(r.1.toNat ≤ a.toNat ∧ a.toNat < r.1.toNat + r.2)) :
    Ent 80 σ0 S size m0 a := by
  have hS0 := hpre.2.1.1.1
  refine ⟨hmap, fun h => h.elim hown fun h => h.elim (fun hb => hst ?_) fun ⟨r, hr, hin⟩ => ?_⟩
  · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hb
    omega
  · exact hold r hr ((inRange_nat (old_noWrap hpre hr)).mp hin)

/-- An address of the stack and the return address is apart from the old block. -/
theorem stack_not_old (hpre : FgPreQ 64 rt S size σ0 m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    ∀ r ∈ old size m0, ¬(r.1.toNat ≤ a.toNat ∧ a.toNat < r.1.toNat + r.2) := by
  intro r hr ha
  have hap := (hpre.2.2.2.2.2.2.2.2.2.2.1 r hr).1
  unfold Apart at hap
  rw [rsp_sub hpre.2.1.1.1] at hap
  omega

/-- The stack's bytes, the return address's included, are data memory and not the runtime's. -/
theorem stack_ok (hpre : FgPreQ 64 rt S size σ0 m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, hscr, -⟩ := hpre.2.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  refine ⟨hmap i hi, hscr _ ?_⟩
  unfold scratchRet InRange
  rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- A byte the runtime owned, that was not data memory or that is the old block is not on the
stack. -/
theorem not_stack (hpre : FgPreQ 64 rt S size σ0 m0) {a : BitVec 64}
    (h : σ0.own a ∨ Unm m0 a ∨ InRegions (old size m0) a)
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : False := by
  obtain ⟨hm, ho⟩ := stack_ok hpre h1 h2
  rcases h with h | h | ⟨r, hr, hin⟩
  · exact ho h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · exact stack_not_old hpre h1 h2 r hr ((inRange_nat (old_noWrap hpre hr)).mp hin)

/-- **The regions of the cuts are the function's**, do not wrap and are pairwise apart. Each
apartness is its own `omega`, from one fact of the precondition. -/
theorem frame_facts (hpre : FgPreQ 64 rt S size σ0 m0) (hS : 80 ≤ S) :
    (∀ x ∈ frameRs m0, NoWrap x.1 x.2 ∧ ∀ i < x.2, Ent 80 σ0 S size m0 (x.1 + BitVec.ofNat 64 i)) ∧
      (frameRs m0).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -⟩, -, -, -, -, hmo, hnwo, hapo, hono, -⟩ := id hpre
  obtain ⟨⟨hgot, hgown⟩, hgold⟩ := got hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hloF := rsp_sub (x := rspOf m0) (n := 80) (by omega)
  unfold Apart at hapo
  unfold NoWrap at hnwo
  rw [hlo] at hapo
  have hslot : ∀ l ∈ fgSyms, ∀ i < 8, Ent 80 σ0 S size m0 (gotAddr l + BitVec.ofNat 64 i) := by
    intro l hl i hi
    obtain ⟨-, hnw, hap, -⟩ := hgot.1 l hl
    have ht := toNat_off hnw hi
    unfold Apart at hap
    rw [hlo] at hap
    refine ent_of hpre (GotAt.mapped hgot hl i hi) (hgown l hl i hi) (by omega) fun r hr hin =>
      hgold l (fgSyms_sub.subset hl) i hi r hr ((inRange_nat (old_noWrap hpre hr)).mpr hin)
  have hfr : ∀ i < 88, Ent 80 σ0 S size m0 (rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 i) := by
    intro i hi
    have ht : (rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 i).toNat =
        (rspOf m0).toNat - 80 + i := by rw [toNat_add_ofNat _ _ (by omega), hloF]
    obtain ⟨hm, ho⟩ := stack_ok hpre (a := rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 i)
      (by omega) (by omega)
    exact ent_of hpre hm ho (by omega) (stack_not_old hpre (by omega) (by omega))
  have hout : ∀ i < 24, Ent 80 σ0 S size m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
    intro i hi
    have ht := toNat_off hnwo hi
    refine ent_of hpre (hmo i hi) (hono i hi) (by omega) fun r hr hin => ?_
    have := (hpre.2.2.2.2.2.2.2.2.2.2.1 r hr).2
    unfold Apart at this
    omega
  refine ⟨?_, ?_⟩
  · simp only [frameRs, List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨⟨by unfold NoWrap; rw [hloF]; omega, hfr⟩, ⟨hnwo, hout⟩,
      fun l hl => ⟨(hgot.1 l hl).2.1, hslot l hl⟩⟩
  · rw [frameRs, List.pairwise_cons, List.pairwise_cons, List.pairwise_map]
    refine ⟨?_, ⟨?_, hgot.2⟩⟩
    · simp only [List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      refine ⟨by unfold Apart; rw [hloF]; omega, fun l hl => ?_⟩
      have hap := (hgot.1 l hl).2.2.1
      unfold Apart at hap ⊢
      rw [hlo] at hap
      rw [hloF]
      omega
    · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      intro l hl
      have hap := (hgot.1 l hl).2.2.2 (reg m0 .rdi, 24) (List.mem_singleton_self _)
      unfold Apart at hap ⊢
      simp only at hap
      omega

/-! ## The cuts' regions -/

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 80 (gotLabs fgSyms)

/-- The entry's regions are `frameRs`. -/
theorem entry_regions (m0 : MachineData) : entry.regions (g0 m0) = frameRs m0 := by
  show [(g0 m0 17, 88), (g0 m0 5, 24), (g0 m0 18, 8), (g0 m0 19, 8), (g0 m0 20, 8)] = _
  have h18 : g0 m0 18 = gotAddr "posix_memalign" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs, fgSyms]⟩]; rfl
  have h19 : g0 m0 19 = gotAddr "free" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs, fgSyms]⟩]; rfl
  have h20 : g0 m0 20 = gotAddr "memcpy" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs, fgSyms]⟩]; rfl
  rw [h18, h19, h20, g0, entryG_low (by decide), entryG_low (by decide)]
  show [(fixedG m0 80 17, 88), (fixedG m0 80 Reg64.rdi.idx, 24), _, _, _] = _
  rw [fixedG_reg]
  rfl

/-- **The regions of a cut inside the function** are `frameRs`. -/
theorem mid_regions {i ret : Nat} {regs : List (Reg64 × Sym)} {words : List Write}
    {O : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 O H (mid i ret regs words) P g st) :
    (mid i ret regs words).regions g = frameRs m0 := by
  have h18 := hA.m.labels (gotLabel "posix_memalign") 2 rfl
  have h19 := hA.m.labels (gotLabel "free") 3 rfl
  have h20 := hA.m.labels (gotLabel "memcpy") 4 rfl
  have hb2 : ((mid i ret regs words).envAt k g st.data).base 2 = g 18 :=
    Env.base_eq (env := (mid i ret regs words).envAt k g st.data) (b := g 18) (n := 8) rfl
  have hb3 : ((mid i ret regs words).envAt k g st.data).base 3 = g 19 :=
    Env.base_eq (env := (mid i ret regs words).envAt k g st.data) (b := g 19) (n := 8) rfl
  have hb4 : ((mid i ret regs words).envAt k g st.data).base 4 = g 20 :=
    Env.base_eq (env := (mid i ret regs words).envAt k g st.data) (b := g 20) (n := 8) rfl
  rw [hb2] at h18
  rw [hb3] at h19
  rw [hb4] at h20
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 80 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  show [(g 17, 88), (g 5, 24), (g 18, 8), (g 19, 8), (g 20, 8)] = _
  rw [h17, h18, h19, h20, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  rfl

/-- The regions of an environment that are `frameRs` are the function's bytes. -/
theorem regions_ent (hpre : FgPreQ 64 rt S size σ0 m0) (hS : 80 ≤ S) {rs : List Region}
    (he : rs = frameRs m0) {r : Nat} {b : BitVec 64} {n : Nat} (h : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, Ent 80 σ0 S size m0 (b + BitVec.ofNat 64 i) := by
  rw [he] at h
  exact (frame_facts hpre hS).1 _ (List.mem_of_getElem? h)

/-- The entry is well formed. -/
theorem entry_wf (hpre : FgPreQ 64 rt S size σ0 m0) (hS : 80 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  have he : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨h1, h2⟩ := frame_facts hpre hS
  exact wfro_of (by rw [he]; exact fun x hx => (h1 x hx).1)
    (by rw [he]; exact fun x hx i hi => ((h1 x hx).2 i hi).1) (by rw [he]; exact h2)

/-- **The entry.** -/
theorem entry_at (hpre : FgPreQ 64 rt S size σ0 m0) (hS : 80 ≤ S) :
    At2 k m0 80 (Out 80 σ0 S size m0) NoH entry (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  exact At2.entry2 (rest := [(5, 24)]) (labs := gotLabs fgSyms) (lw := gotWords 1 fgSyms)
    (ret := 66) (ro := gotRo 1 3) (entry_wf hpre hS)
    (entryGot_words (rest := [(5, 24)]) (syms := fgSyms) (ret := 66) (k := k)
      (fun _ hl _ hi => (got hpre).1.1.byte hl hi))
    (fun _ _ _ hr i hi => (regions_ent hpre hS (entry_regions m0) hr).2 i hi |>.2) hpre.1

/-! ## Facts across the cuts -/

/-- The ghosts of the arguments: the alignment `64`, the size, the capacity, the pointer, `out`. -/
theorem ghosts {g : Nat → BitVec 64} (hpre : FgPreQ 64 rt S size σ0 m0) (hf : Fixed m0 80 g) :
    g 8 = 64#64 ∧ (g 9).toNat * (g 2).toNat = nbOf size m0 ∧
      g 4 = reg m0 .rsi ∧ g 3 = reg m0 .rdx ∧ g 5 = reg m0 .rdi := by
  refine ⟨?_, ?_, hf.regs .rsi, hf.regs .rdx, hf.regs .rdi⟩
  · rw [show g 8 = reg m0 .r8 from hf.regs .r8]
    exact BitVec.eq_of_toNat_eq hpre.2.2.1.2
  · rw [show g 9 = reg m0 .r9 from hf.regs .r9, show g 2 = reg m0 .rcx from hf.regs .rcx,
      hpre.2.2.2.1]
    rfl

/-- The size test passed: the size does not overflow and is at most `2^63 - 64`. -/
theorem size_ok {env : Env} {g : Nat → BitVec 64} (hv : env.vars = g)
    (hpre : FgPreQ 64 rt S size σ0 m0) (hf : Fixed m0 80 g) (h : cOk.eval env = true) :
    nbOf size m0 + 64 ≤ 2 ^ 63 ∧ (nbytes.eval env).toNat = nbOf size m0 := by
  subst hv
  obtain ⟨hg8, hg92, -⟩ := ghosts hpre hf
  have h64 : (env.vars 8).toNat = 64 := by rw [hg8]; rfl
  obtain ⟨h1, h2⟩ := cOk_spec (by omega) h
  rw [hg92, h64] at h1
  rw [hg92] at h2
  exact ⟨h1, h2⟩

/-- Before `posix_memalign` for a new block: capacity `0`, the size passed its test, the runtime's
memory, its GOT slots and the hole as at the entry. -/
@[expose] def FmP (rt : Runtime) (σ0 : RtState) (size : Nat) (m0 : MachineData)
    (_g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ reg m0 .rsi = 0 ∧ nbOf size m0 + 64 ≤ 2 ^ 63 ∧ rt.Inv σ0 d.dmem ∧
    GotSlots σ0 d.dmem ∧ HoleKept m0 d

/-- A block handed out to the function from the runtime's memory or unmapped memory (not from the
old block), aligned to `64`, live in `σ1` in front of the live blocks `L`: the new block of
`FgPostAl`'s success. -/
@[expose] def NewBlock (S size : Nat) (σ0 σ1 : RtState) (m0 d : MachineData) (q : BitVec 64)
    (L : List (BitVec 64 × Nat)) : Prop :=
  q ≠ 0 ∧ q.toNat % 64 = 0 ∧ Handed S σ0 σ1 (fun _ => False) m0 d q (nbOf size m0) ∧
    σ1.live = (q, nbOf size m0) :: L

/-- After `posix_memalign`: the hole as at the entry; the old block's bytes as at the entry; the
runtime at `σ1`; its result (ghost 30) not zero and the live blocks unchanged, or zero and `tmp`
(ghost 31) a new block. -/
@[expose] def PosP (rt : Runtime) (σ0 : RtState) (S size : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ nbOf size m0 + 64 ≤ 2 ^ 63 ∧ HoleKept m0 d ∧
    bytesOf d.dmem (reg m0 .rdx) (size * (reg m0 .rsi).toNat) =
      bytesOf m0.dmem (reg m0 .rdx) (size * (reg m0 .rsi).toNat) ∧
    ∃ σ1, RtAt rt σ0 size m0 σ1 d ∧
    (((g 30).setWidth 32 ≠ 0#32 ∧ σ1.live = σ0.live) ∨
      ((g 30).setWidth 32 = 0#32 ∧ NewBlock S size σ0 σ1 m0 d (g 31) σ0.live))

/-- After `memcpy`: as after a successful `posix_memalign`, the new block holding the old one. -/
@[expose] def CpyP (rt : Runtime) (σ0 : RtState) (S size : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ nbOf size m0 + 64 ≤ 2 ^ 63 ∧ HoleKept m0 d ∧ reg m0 .rsi ≠ 0 ∧
    bytesOf d.dmem (reg m0 .rdx) (size * (reg m0 .rsi).toNat) =
      bytesOf m0.dmem (reg m0 .rdx) (size * (reg m0 .rsi).toNat) ∧
    ∃ σ1, RtAt rt σ0 size m0 σ1 d ∧ NewBlock S size σ0 σ1 m0 d (g 31) σ0.live ∧
      BytesAt d.dmem (g 31) (bytesOf m0.dmem (reg m0 .rdx) (size * (reg m0 .rsi).toNat))

/-- After `free`: the new block, holding the old one, replaces it among the live blocks. -/
@[expose] def FreeP (rt : Runtime) (σ0 : RtState) (S size : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ nbOf size m0 + 64 ≤ 2 ^ 63 ∧ HoleKept m0 d ∧
    ∃ σ2, RtAt rt σ0 size m0 σ2 d ∧
      NewBlock S size σ0 σ2 m0 d (g 31) ((old size m0).foldl List.erase σ0.live) ∧
      BytesAt d.dmem (g 31) (bytesOf m0.dmem (reg m0 .rdx) (size * (reg m0 .rsi).toNat))

/-- **A callee's stack**: entered with RSP 80 bytes below the entry's, the runtime at `σ1` as
`RtAt` has it, its `Sr` bytes and return address are the function's outer stack and frame. -/
theorem rtpre_callee (hpre : FgPreQ 64 rt S size σ0 m0) (hS : Sr + 80 ≤ S) {σ1 : RtState}
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 80) (hk : Kept m0.dmem d.dmem)
    (hrt : RtAt rt σ0 size m0 σ1 d) : RtPre rt Sr σ1 d := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, -, -, hoff⟩ := hpre.2.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hF := rsp_sub (x := rspOf m0) (n := 80) (by omega)
  have h3 : (rspOf m0 - BitVec.ofNat 64 80 - BitVec.ofNat 64 Sr).toNat =
      (rspOf m0).toNat - 80 - Sr := by rw [rsp_sub (by omega), hF]
  have hin : ∀ a, scratchRet d Sr a →
      (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := fun a ha => by
    unfold scratchRet at ha
    rw [hd] at ha
    rw [inRange_iff (by rw [h3]; omega), h3] at ha
    omega
  refine ⟨⟨by rw [hd, hF]; omega, by rw [hd, hF]; omega, fun i hi => ?_⟩, hrt.1, hrt.2.1,
    fun a ha ho => not_stack hpre (hrt.2.2.2 a ho) (hin a ha).1 (hin a ha).2, hrt.2.2.1,
    fun l hl i hi h => hoff l hl i hi ?_⟩
  · have := hk _ (hmap (S - 80 - Sr + i) (by omega))
    have he : rspOf m0 - BitVec.ofNat 64 80 - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 80 - Sr + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), h3, toNat_add_ofNat _ _ (by omega), hlo]
      omega
    rw [hd, he]
    exact this
  · obtain ⟨h1, h2⟩ := hin _ h
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega

/-- A callee's scratch stack is the function's outer memory. -/
theorem scratch_out (hpre : FgPreQ 64 rt S size σ0 m0) (hS : Sr + 80 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 80) {a : BitVec 64} (ha : scratch d Sr a) :
    Out 80 σ0 S size m0 a := by
  have hS0 := hpre.2.1.1.1
  have hF := rsp_sub (x := rspOf m0) (n := 80) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 80 - BitVec.ofNat 64 Sr).toNat =
      (rspOf m0).toNat - 80 - Sr := by rw [rsp_sub (by omega), hF]
  rw [inRange_iff (by omega), h3] at ha
  refine .inr (.inl ?_)
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **A block an allocator handed out** to a callee entered 80 bytes below is one handed out to
the function, with a gift `G'` larger than the callee's `G`. -/
theorem handed_up (hpre : FgPreQ 64 rt S size σ0 m0) {G G' : BitVec 64 → Prop}
    (hG : ∀ a, G a → G' a) (hG' : ∀ a, G' a → InRegions (old size m0) a) {σ1 : RtState}
    {d1 d2 : MachineData} (hk1 : Kept m0.dmem d1.dmem) {q : BitVec 64} {n : Nat}
    (h : Handed Sr σ0 σ1 G d1 d2 q n) : Handed S σ0 σ1 G' m0 d2 q n := by
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨h1, h2, -⟩ := h.2.2 i hi
  have h1' : σ0.own (q + BitVec.ofNat 64 i) ∨ Unm m0 (q + BitVec.ofNat 64 i) ∨
      G' (q + BitVec.ofNat 64 i) :=
    h1.elim .inl fun h => h.elim (fun h => .inr (.inl (unm_of_kept hk1 h))) fun h => .inr (.inr (hG _ h))
  refine ⟨h1'.elim .inl fun h => h.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h)), h2,
    fun hs => ?_⟩
  have hS0 := hpre.2.1.1.1
  have hS1 := hpre.2.1.1.2.1
  unfold scratchRet at hs
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hs
  exact not_stack hpre (h1'.imp_right (Or.imp_right (hG' _))) (by omega) (by omega)

omit [Host] in
/-- `Handed` with a larger gift. -/
theorem handed_mono {S : Nat} {σ σ' : RtState} {G G' : BitVec 64 → Prop} {m m' : MachineData}
    {q : BitVec 64} {n : Nat} (h : Handed S σ σ' G m m' q n) (hG : ∀ a, G a → G' a) :
    Handed S σ σ' G' m m' q n :=
  ⟨h.1, h.2.1, fun i hi => ⟨(h.2.2 i hi).1.imp_right (Or.imp_right (hG _)), (h.2.2 i hi).2⟩⟩

/-- A byte a walk wrote is the function's. -/
theorem inLim_ent (hpre : FgPreQ 64 rt S size σ0 m0) (hS : 80 ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)} (hL : L.all (okq 80) = true)
    {a : BitVec 64} (h : InLim env L a) : Ent 80 σ0 S size m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have hsz : q.2.2 ≤ sz := by
    rw [he] at hb
    rcases q with ⟨_ | _ | r, lo, hi⟩ <;> dsimp only at hq' ⊢ <;> simp [okq] at hq' <;>
      simp [frameRs] at hb <;> omega
  obtain ⟨hnw, hent⟩ := regions_ent hpre hS he hb
  unfold NoWrap at hnw
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  exact hent i hi

/-- A byte the walk wrote, in the frame's first 80 bytes or in `out`, is on the scratch stack or
in `out`. -/
theorem inLim_out (hS0 : S ≤ (rspOf m0).toNat) (hS : 80 ≤ S) (hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    (hnwo : NoWrap (reg m0 .rdi) 24) {env : Env} (he : env.regions = frameRs m0)
    {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q => (q.1 == 0 && decide (q.2.2 ≤ 80)) || (q.1 == 1 && decide (q.2.2 ≤ 24))) = true)
    {a : BitVec 64} (h : InLim env L a) : scratch m0 S a ∨ InRange (reg m0 .rdi) 24 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have hF := rsp_sub (x := rspOf m0) (n := 80) (by omega)
  rw [he] at hb
  rcases q with ⟨_ | _ | r, lo, hi⟩ <;> simp at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inl ?_
    unfold scratch
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    simp only at h1 h2
    rw [hF] at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inr ?_
    rw [inRange_nat hnwo]
    simp only at h1 h2
    omega

/-- A byte the walk wrote, in the frame or in `out`, is on the stack, the return address
included, or in `out`. -/
theorem inLim_ret (hS0 : S ≤ (rspOf m0).toNat) (hS : 80 ≤ S) (hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    (hnwo : NoWrap (reg m0 .rdi) 24) {env : Env} (he : env.regions = frameRs m0)
    {L : List (Nat × Nat × Nat)} (hL : L.all (okq 80) = true) {a : BitVec 64} (h : InLim env L a) :
    scratchRet m0 S a ∨ InRange (reg m0 .rdi) 24 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have hF := rsp_sub (x := rspOf m0) (n := 80) (by omega)
  rw [he] at hb
  rcases q with ⟨_ | _ | r, lo, hi⟩ <;> simp [okq] at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inl ?_
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    simp only at h1 h2
    rw [hF] at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inr ?_
    rw [inRange_nat hnwo]
    simp only at h1 h2
    omega

/-- A byte a walk wrote is no byte of the runtime's GOT slots: the stack and `out` hold none. -/
theorem inLim_not_got (hpre : FgPreQ 64 rt S size σ0 m0) (hS : 80 ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)} (hL : L.all (okq 80) = true) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env L (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi h
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -, -, -, -, hoff⟩, -, -, -, -, -, hnwo, -, -, -, hga⟩ := id hpre
  rcases inLim_ret hS0 hS hS1 hnwo he hL h with h | h
  · exact hoff l hl i hi h
  · exact hga l hl i hi h

/-- The runtime's GOT slots across a walk's writes. -/
theorem gotSlots_write (hpre : FgPreQ 64 rt S size σ0 m0) (hS : 80 ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)} (hL : L.all (okq 80) = true)
    {σ : RtState} {d d' : DataMem} (hg : GotSlots σ d) (hso : SameOutside d d' (InLim env L)) :
    GotSlots σ d' :=
  ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hg hso (inLim_not_got hpre hS he hL)

/-- **`RtAt` across a walk** from a cut whose regions are `frameRs`, writing `lim`. -/
theorem rtAt_walk (hpre : FgPreQ 64 rt S size σ0 m0) (hS : 80 ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {lim : List (Nat × Nat × Nat)} (hL : lim.all (okq 80) = true)
    {σ1 : RtState} {d d' : MachineData} (hrt : RtAt rt σ0 size m0 σ1 d)
    (hso : SameOutside d.dmem d'.dmem (InLim env lim)) (hk : Kept d.dmem d'.dmem) :
    RtAt rt σ0 size m0 σ1 d' :=
  ⟨rt.inv_frame σ1 _ _ hrt.1 fun a ha => hso a fun hw =>
      not_ent (hrt.2.2.2 a ha) (inLim_ent hpre hS he hL hw),
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2.1 hso (inLim_not_got hpre hS he hL),
    hrt.2.2.2⟩

/-- The function's return, its contract's. -/
@[expose] def Done (rt : Runtime) (S size : Nat) (σ0 : RtState) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ FgPostQ 64 rt S size σ0 m0 st.data

/-- **A `ret` leaf**: the return, DF clear, the runtime at `σ1`, the frame as `RtPost` says; the
leaf wrote only the function's bytes. -/
theorem exit_rt (hpre : FgPreQ 64 rt S size σ0 m0) (hS : 80 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {S' : SState} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH c P g st) (hreg : c.regions g = frameRs m0)
    (hm : Match (c.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk 80 c.toCut S' (.var 16) lim = true)
    (hL : (c.dirty ++ lim).all
      (fun q => (q.1 == 0 && decide (q.2.2 ≤ 80)) || (q.1 == 1 && decide (q.2.2 ≤ 24))) = true)
    (hdf : st.data.df = false) {σ1 : RtState} (hrt : RtAt rt σ0 size m0 σ1 st.data) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ st'.data.df = false ∧
      RtAt rt σ0 size m0 σ1 st'.data ∧
      RtPost rt S σ0 σ1 (fun a ↦ InRange (reg m0 .rdi) 24 a ∨ InRegions (old size m0) a) m0
        st'.data ∧
      SameOutside st.data.dmem st'.data.dmem (Ent 80 σ0 S size m0) ∧
      Kept st.data.dmem st'.data.dmem := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  have hokq : (c.dirty ++ lim).all (okq 80) = true := by
    rw [List.all_eq_true] at hL ⊢
    intro q hq
    have := hL q hq
    simp only [okq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢
    omega
  have hwl : writesWithin S' lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hso := hm.sameOutside_within hA.wf hwl
  have hlimq : lim.all (okq 80) = true := by
    rw [List.all_eq_true] at hokq ⊢
    exact fun q hq => hokq q (List.mem_append_right _ hq)
  have hW : ∀ a, InLim (c.envAt k g st.data) lim a → Ent 80 σ0 S size m0 a :=
    fun a h => inLim_ent hpre hS hreg hlimq h
  have hrt' := rtAt_walk hpre hS hreg hlimq hrt hso (hm.kept_ro hA.wf)
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -⟩, -, -, -, -, -, hnwo, -⟩ := id hpre
  refine ⟨h1, h2, hm.df.trans hdf, hrt', ⟨h3, hrt'.1, hrt'.2.1, h4.mono fun a h => ?_,
    fun a ha => ?_, hrt'.2.2.1⟩, hso.mono hW, hm.kept_ro hA.wf⟩
  · rcases h with h | h | h | h
    · rcases inLim_out hS0 hS hS1 hnwo hreg hL h with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (.inl h)))
    · exact h.elim
    · rcases h with h | h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h ⊢
        omega
      · exact .inr (.inr (.inl (.inr h)))
    · exact .inr (.inr (.inr h))
  · rcases hrt'.2.2.2 a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

/-! ## The slot `tmp` and the blocks -/

/-- **`tmp`** (`8(%rsp)` of the frame, 16 bytes above the callee's RSP `d` at its entry, region
0's bytes 16 to 24): data memory, not wrapping, not the runtime's, not the callee's scratch stack
or return address, apart from the runtime's GOT slots. -/
theorem slot_ok (hpre : FgPreQ 64 rt S size σ0 m0) (hS : Sr + 80 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 80) (hk : Kept m0.dmem d.dmem) {σ1 : RtState}
    (hown : ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a ∨ InRegions (old size m0) a) :
    let out := rspOf d + 16#64
    Mapped d.dmem out 8 ∧ NoWrap out 8 ∧
      (∀ i < 8, ¬σ1.own (out + BitVec.ofNat 64 i) ∧ ¬scratchRet d Sr (out + BitVec.ofNat 64 i)) ∧
      GotApart out 8 := by
  intro out
  obtain ⟨⟨hS0, hS1, -⟩, -, -, -, -, hoff⟩ := hpre.2.1
  have hF := rsp_sub (x := rspOf m0) (n := 80) (by omega)
  have hout : out.toNat = (rspOf m0).toNat - 64 := by
    show (rspOf d + 16#64).toNat = _
    rw [hd, BitVec.toNat_add, hF]
    simp only [BitVec.toNat_ofNat]
    omega
  have hi : ∀ i < 8, (out + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 64 + i := fun i hi => by
    rw [toNat_add_ofNat _ _ (by omega), hout]
  refine ⟨fun i hi' => hk _ (stack_ok hpre (a := out + BitVec.ofNat 64 i) (by rw [hi i hi']; omega)
      (by rw [hi i hi']; omega)).1,
    by unfold NoWrap; omega, fun i hi' => ⟨fun ho => not_stack hpre (hown _ ho)
      (by rw [hi i hi']; omega) (by rw [hi i hi']; omega), fun hs => ?_⟩, fun l hl i' hi' hin => ?_⟩
  · unfold scratchRet at hs
    rw [hd] at hs
    have h3 : (rspOf m0 - BitVec.ofNat 64 80 - BitVec.ofNat 64 Sr).toNat =
        (rspOf m0).toNat - 80 - Sr := by
      rw [rsp_sub (by omega), hF]
    rw [inRange_iff (by rw [h3]; omega), h3, hi i hi'] at hs
    omega
  · rw [inRange_nat (by unfold NoWrap; omega), hout] at hin
    refine hoff l hl i' hi' ?_
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega

/-- **A new block is apart from the old one**: its bytes were the runtime's or unmapped at the
entry, the old block's mapped and not the runtime's. So it is not the old block. -/
theorem new_old_apart (hpre : FgPreQ 64 rt S size σ0 m0) {σ1 : RtState} {d : MachineData}
    {q : BitVec 64} {n : Nat} (hn : 0 < n) (hH : Handed S σ0 σ1 (fun _ => False) m0 d q n)
    {r : Region} (hr : r ∈ old size m0) : Apart q n r.1 r.2 ∧ q ≠ r.1 := by
  obtain ⟨hlv, hmap, hnw⟩ := hpre.2.2.2.2.2.1 r hr
  have hr0 : 0 < r.2 := (hpre.2.1.2.2.1.2.2 r hlv).2.2.2.2.1
  have hown : ∀ j < r.2, ¬σ0.own (r.1 + BitVec.ofNat 64 j) := hpre.2.1.2.2.1.1 r hlv
  have hb : ∀ i < n, ∀ j < r.2, q + BitVec.ofNat 64 i ≠ r.1 + BitVec.ofNat 64 j := by
    intro i hi j hj he
    rcases (hH.2.2 i hi).1 with h | h | h
    · exact hown j hj (he ▸ h)
    · have := hmap j hj
      rw [← he, Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact h
  refine ⟨Classical.byContradiction fun hap => ?_, fun he => hb 0 hn 0 hr0 (by rw [he])⟩
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hr0 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  exact hb i hi j hj hj'

/-- **A byte of the old block**: of the old block, data memory at the entry, not the runtime's, off
the stack and the return address. -/
theorem old_byte (hpre : FgPreQ 64 rt S size σ0 m0) {i : Nat}
    (hi : i < size * (reg m0 .rsi).toNat) :
    InRegions (old size m0) (reg m0 .rdx + BitVec.ofNat 64 i) ∧
      (m0.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 i)).isSome ∧
      ¬σ0.own (reg m0 .rdx + BitVec.ofNat 64 i) ∧
      ¬((rspOf m0).toNat - S ≤ (reg m0 .rdx + BitVec.ofNat 64 i).toNat ∧
        (reg m0 .rdx + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat + 8) := by
  have hc0 : reg m0 .rsi ≠ 0 := fun h => by simp [h] at hi
  have hr : (reg m0 .rdx, size * (reg m0 .rsi).toNat) ∈ old size m0 := by
    rw [old_of_ne hc0]; exact List.mem_singleton_self _
  obtain ⟨hlv, hmap, hnw⟩ := hpre.2.2.2.2.2.1 _ hr
  have ht := toNat_off hnw hi
  refine ⟨⟨_, hr, ?_⟩, hmap i hi, hpre.2.1.2.2.1.1 _ hlv i hi, fun ⟨h1, h2⟩ =>
    stack_not_old hpre h1 h2 _ hr ⟨by simp only at ht ⊢; omega, by simp only at ht ⊢; omega⟩⟩
  show InRange (reg m0 .rdx) (size * (reg m0 .rsi).toNat) _
  unfold InRange
  rw [add_ofNat_sub]
  omega

/-- **The old block survives a runtime call** entered 80 bytes below the entry's RSP, whose
runtime state owns none of it and whose gift misses it: it is off the callee's scratch stack. -/
theorem old_kept (hpre : FgPreQ 64 rt S size σ0 m0) (hS : Sr + 80 ≤ S) {σ σ' : RtState}
    {G : BitVec 64 → Prop} {d1 d2 : MachineData} (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 80)
    (hk : Kept m0.dmem d1.dmem) (hpost : RtPost rt Sr σ σ' G d1 d2)
    (hno : ∀ i < size * (reg m0 .rsi).toNat,
      ¬σ.own (reg m0 .rdx + BitVec.ofNat 64 i) ∧ ¬G (reg m0 .rdx + BitVec.ofNat 64 i)) :
    bytesOf d2.dmem (reg m0 .rdx) (size * (reg m0 .rsi).toNat) =
      bytesOf d1.dmem (reg m0 .rdx) (size * (reg m0 .rsi).toNat) :=
  bytesOf_congr fun i hi => hpost.2.2.2.1 _ fun h => by
    obtain ⟨-, hm, -, hst⟩ := old_byte hpre hi
    have hS0 := hpre.2.1.1.1
    have hF := rsp_sub (x := rspOf m0) (n := 80) (by omega)
    rcases h with h | h | h | h
    · exact (hno i hi).1 h
    · have h3 : (rspOf m0 - BitVec.ofNat 64 80 - BitVec.ofNat 64 Sr).toNat =
          (rspOf m0).toNat - 80 - Sr := by rw [rsp_sub (by omega), hF]
      unfold scratch at h
      rw [hd] at h
      rw [inRange_iff (by rw [h3]; omega), h3] at h
      exact hst ⟨by omega, by omega⟩
    · exact (hno i hi).2 h
    · have := hk _ hm
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this

/-- The old block holds `size · cap` bytes, at most the new block's `n`: `FgPreQ`'s
`cap ≤ new_cap`, which `do_reserve_and_handle` establishes. -/
theorem old_le_new (hpre : FgPreQ 64 rt S size σ0 m0) :
    size * (reg m0 .rsi).toNat ≤ nbOf size m0 :=
  Nat.mul_le_mul_left _ hpre.2.2.2.2.1.2

/-- The old block's bytes across a walk, which writes only the function's bytes. -/
theorem old_walk (hpre : FgPreQ 64 rt S size σ0 m0) {d d' : DataMem} {W : BitVec 64 → Prop}
    (hso : SameOutside d d' W) (hW : ∀ a, W a → Ent 80 σ0 S size m0 a) :
    bytesOf d' (reg m0 .rdx) (size * (reg m0 .rsi).toNat) =
      bytesOf d (reg m0 .rdx) (size * (reg m0 .rsi).toNat) :=
  bytesOf_congr fun _ hi => hso _ fun hw => (hW _ hw).2 (.inr (.inr (old_byte hpre hi).1))

omit [Host] in
/-- A byte of the function is neither outer memory nor unmapped. -/
theorem notOutUnm {a : BitVec 64} (he : Ent 80 σ0 S size m0 a) : ¬(Out 80 σ0 S size m0 a ∨ Unm m0 a) :=
  fun h => h.elim he.2 fun h => by
    have := he.1; unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; cases this

omit [Host] in
/-- The scratch stack is inside the scratch stack and the return address. -/
theorem scratch_ret {m : MachineData} {n : Nat} {a : BitVec 64} (h : scratch m n a) :
    scratchRet m n a := by
  unfold scratch scratchRet InRange at *
  omega

/-- A callee's scratch stack, entered 80 bytes below, is in the function's. -/
theorem scratch_up (hpre : FgPreQ 64 rt S size σ0 m0) (hS : Sr + 80 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 80) {a : BitVec 64} (h : scratch d Sr a) :
    scratchRet m0 S a := by
  have hS0 := hpre.2.1.1.1
  have hS1 := hpre.2.1.1.2.1
  have hF := rsp_sub (x := rspOf m0) (n := 80) (by omega)
  have h3 : (rspOf m0 - BitVec.ofNat 64 80 - BitVec.ofNat 64 Sr).toNat =
      (rspOf m0).toNat - 80 - Sr := by rw [rsp_sub (by omega), hF]
  unfold scratch at h
  rw [hd] at h
  rw [inRange_iff (by rw [h3]; omega), h3] at h
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

omit [Host] in
/-- The stack at a callee's entry, without its scratch part: the return address. -/
theorem stackOk_zero {m : MachineData} {n : Nat} (h : StackOk m n) : StackOk m 0 := by
  obtain ⟨h0, h1, hmap⟩ := h
  refine ⟨Nat.zero_le _, h1, fun i hi => ?_⟩
  have := hmap (n + i) (by omega)
  have he : rspOf m - BitVec.ofNat 64 n + BitVec.ofNat 64 (n + i) =
      rspOf m - BitVec.ofNat 64 0 + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [rsp_sub h0]; omega), rsp_sub h0,
      toNat_add_ofNat _ _ (by rw [rsp_sub (Nat.zero_le _)]; omega), rsp_sub (Nat.zero_le _)]
    omega
  rwa [he] at this

omit [Host] in
/-- Two ranges are apart when no byte of the first is in the second. -/
theorem apart_of_bytes {b c : BitVec 64} {n l : Nat} (hn : 0 < n) (hl : 0 < l) (hc : NoWrap c l)
    (h : ∀ i < n, ¬InRange c l (b + BitVec.ofNat 64 i)) : Apart b n c l := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hl hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  exact h i hi ((inRange_nat hc).mpr ⟨h3, h4⟩)

/-- The size, once tested. -/
theorem nbytes_toNat {env : Env} {g : Nat → BitVec 64} (hv : env.vars = g)
    (hpre : FgPreQ 64 rt S size σ0 m0) (hf : Fixed m0 80 g) (hb : nbOf size m0 + 64 ≤ 2 ^ 63) :
    (nbytes.eval env).toNat = nbOf size m0 := by
  subst hv
  obtain ⟨-, hg92, -⟩ := ghosts hpre hf
  simp only [nbytes, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_mul]
  rw [hg92]
  exact Nat.mod_eq_of_lt (by omega)

/-! ## The calls -/

/-- **A call of `posix_memalign(&tmp, 64, n)`** from a cut with the frame, the runtime as at the
entry: at the cut `mid iB rB regsB wordsB` after it, its result in ghost 30, `tmp` in ghost 31
(`PosP`). `tmp` is the frame's, off the callee's scratch stack (`slot_ok`); the old block is off
the stack and not the runtime's, so the call keeps it. -/
theorem posix_call {iB rB : Nat} {regsB : List (Reg64 × Sym)} {wordsB : List Write} {A : Cut2}
    {PA : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    {S' : SState} {lim : List (Nat × Nat × Nat)}
    (hpm : PosixMemalignSpec rt Sr) (hS : Sr + 80 ≤ S) (hpre : FgPreQ 64 rt S size σ0 m0)
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH A PA g st)
    (hreg : (A.envAt k g st.data).regions = frameRs m0)
    (hm : Match (A.envAt k g st.data) S' st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "posix_memalign" iB))
    (hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80)
    (hrdi : reg st1.data .rdi = rspOf st1.data + 16#64)
    (hrsi : (reg st1.data .rsi).toNat = 64) (hrdx : (reg st1.data .rdx).toNat = nbOf size m0)
    (hdf : st1.data.df = false) (hk1 : Kept m0.dmem st1.data.dmem)
    (hrt : RtAt rt σ0 size m0 σ0 st1.data) (hh : HoleKept m0 st1.data)
    (hb : nbOf size m0 + 64 ≤ 2 ^ 63)
    (hold : bytesOf st1.data.dmem (reg m0 .rdx) (size * (reg m0 .rsi).toNat) =
      bytesOf m0.dmem (reg m0 .rdx) (size * (reg m0 .rsi).toNat))
    (hcall : callOk2 [] [(.rax, 30)] [(0, 16, 31)] A (mid iB rB regsB wordsB) 5 S' lim
      [(0, 16, 24)] [] = true)
    (hcov : (A.dirty ++ lim ++ [(0, 16, 24)]).all
      (covered [] (exOf [(.rax, 30)] [(0, 16, 31)]) A (mid iB rB regsB wordsB)) = true) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH
      (mid iB rB regsB wordsB) (PosP rt σ0 S size m0) g' st2) st1 := by
  have hS80 : 80 ≤ S := by omega
  have hS0 := hpre.2.1.1.1
  have hF := rsp_sub (x := rspOf m0) (n := 80) (by omega)
  have hPc := rtpre_callee hpre hS hrsp hk1 hrt
  obtain ⟨hsm, hsnw, hsown, hsgot⟩ := slot_ok hpre hS (σ1 := σ0) hrsp hk1 (fun a h => .inl h)
  have hb0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 80, 88) := by
    rw [hreg]; rfl
  have hslot : (rspOf st1.data + 16#64).toNat = (rspOf m0).toNat - 64 := by
    rw [hrsp, BitVec.toNat_add, hF]
    simp only [BitVec.toNat_ofNat]
    omega
  have hent : ∀ r b n, (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, Ent 80 σ0 S size m0 (b + BitVec.ofNat 64 i) :=
    fun r b n hr i hi => (regions_ent hpre hS80 hreg hr).2 i hi
  -- `posix_memalign` writes only `tmp`, the frame's bytes 16 to 24
  have hG : ∀ a, InRange (reg st1.data .rdi) 8 a → InLim (A.envAt k g st.data) [(0, 16, 24)] a :=
    fun a ha => by
      rw [hrdi, inRange_nat hsnw, hslot] at ha
      refine ⟨(0, 16, 24), List.mem_singleton_self _, _, 88, hb0, ?_, ?_⟩ <;>
      · simp only
        rw [hF]
        omega
  -- `tmp` is no byte of the old block: those are off the stack
  have hslot_old : ∀ i < size * (reg m0 .rsi).toNat,
      ¬InRange (reg st1.data .rdi) 8 (reg m0 .rdx + BitVec.ofNat 64 i) := fun i hi hin => by
    rw [hrdi, inRange_nat hsnw, hslot] at hin
    exact (old_byte hpre hi).2.2.2 ⟨by omega, by omega⟩
  refine Eventually.mono (At2.call hA hm hpc (hpm σ0)
    ⟨hPc, ⟨6, by decide, by rw [hrsi]⟩, by rw [hrdi]; exact hsm, by rw [hrdi]; exact hsnw,
      by rw [hrdi]; exact hsown, by rw [hrdi]; exact hsgot,
      by rw [hrdx]; have := hpre.2.2.2.2.1.1; omega, hdf⟩ rfl
    (σ := []) (res := [(.rax, 30)]) (resM := [(0, 16, 31)]) (p := 5) (lim := lim)
    (clim := [(0, 16, 24)]) (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone)
    hcall ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ1, hcase, hhk⟩, hdf2⟩
  have hpost : RtPost rt Sr σ0 σ1 (InRange (reg st1.data .rdi) 8) st1.data st2.data := by
    rcases hcase with ⟨-, q, h, -⟩ | ⟨-, h, -⟩
    · exact h
    · exact rtpost_mono h fun _ h => h.elim
  -- the runtime owns nothing new but unmapped memory: `NoGift` on success, no gift on failure
  have hgift : ∀ a, σ1.own a → σ0.own a ∨ (st1.data.dmem.get? a).isNone := by
    rcases hcase with ⟨-, q, -, hng, -⟩ | ⟨-, h, -⟩
    · exact hng
    · exact fun a ha => (h.2.2.2.2.1 a ha).imp_right fun h => h.resolve_right id
  have hrt1 : RtAt rt σ0 size m0 σ1 st2.data :=
    ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2,
      fun a ha => (hgift a ha).imp_right fun h => .inl (unm_of_kept hk1 h)⟩
  have hg30 : gC [] [(.rax, 30)] [(0, 16, 31)] (A.envAt k g st.data) st2.data 30 =
      reg st2.data .rax := rfl
  have hg31 : gC [] [(.rax, 30)] [(0, 16, 31)] (A.envAt k g st.data) st2.data 31 =
      word st2.data.dmem (reg st1.data .rdi) := by
    show word _ ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 16) = _
    rw [Env.base_eq hb0, hrdi, hrsp]
  refine ⟨CallEff.of_rtpost_in hpost hk1 (fun a h => .inl (.inl h))
      (fun a h => .inl (scratch_out hpre hS hrsp h)) hG
      (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
      (fun r b n hr i hi h => (hent r b n hr i hi).2
        (h.elim (fun h => .inl h) fun h => scratch_out hpre hS hrsp h)),
    (fun c hc => by cases hc), fresh2_none (Nat.le_refl 5),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => .inl (covered_all (ex := exOf [(.rax, 30)] [(0, 16, 31)]) (gC_gok _ _ _ _ _) hcov
      (h.elim id False.elim)), hdf2, hb, hh.trans hhk, ?_, σ1, hrt1, ?_⟩
  · rw [← hold]
    exact old_kept hpre hS hrsp hk1 hpost fun i hi => ⟨(old_byte hpre hi).2.2.1, hslot_old i hi⟩
  · rw [hg30, hg31]
    rcases hcase with ⟨h0, q, -, -, hw, hH, hal, hlv⟩ | ⟨h0, -, hlv⟩
    · have hq : word st2.data.dmem (reg st1.data .rdi) = q := by
        rw [word_of_wordAt hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [hq]
      rw [hrdx] at hH hlv
      rw [hrsi] at hal
      -- a block `posix_memalign` handed out is live, so not null
      have hq0 : q ≠ 0 := (hpost.2.2.1.2.2 _ (by rw [hlv]; exact List.mem_cons_self ..)).2.2.1
      exact .inr ⟨h0, hq0, hal,
        handed_up hpre (G := fun _ => False) (G' := fun _ => False) (fun _ h => h)
          (fun _ h => h.elim) hk1 hH, hlv⟩
    · exact .inl ⟨h0, hlv⟩

/-! ## The function's return -/

/-- **A `ret` leaf after the allocator**: the error `1` and `64` at `out` when it failed, the live
blocks unchanged; else `0` and the new block `q`, holding the old block, aligned to `64`. -/
theorem post_done {i ret : Nat} {regs : List (Reg64 × Sym)} {words : List Write}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {S' : SState} {lim : List (Nat × Nat × Nat)}
    (hpre : FgPreQ 64 rt S size σ0 m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH (mid i ret regs words) P g st)
    (hm : Match ((mid i ret regs words).envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((mid i ret regs words).envAt k g st.data)))
    (hok : exitOk 80 (mid i ret regs words).toCut S' (.var 16) lim = true)
    (hL : ((mid i ret regs words).dirty ++ lim).all
      (fun q => (q.1 == 0 && decide (q.2.2 ≤ 80)) || (q.1 == 1 && decide (q.2.2 ≤ 24))) = true)
    (hdf : st.data.df = false) (hb : nbOf size m0 + 64 ≤ 2 ^ 63) (hh : HoleKept m0 st.data)
    {σ1 : RtState} (hrt : RtAt rt σ0 size m0 σ1 st.data)
    (hw : (word st'.data.dmem (reg m0 .rdi) = 1#64 ∧ σ1.live = σ0.live ∧
        word st'.data.dmem (reg m0 .rdi + 8#64) = 64#64) ∨
      (word st'.data.dmem (reg m0 .rdi) = 0#64 ∧ ∃ q, word st'.data.dmem (reg m0 .rdi + 8#64) = q ∧
        NewBlock S size σ0 σ1 m0 st.data q ((old size m0).foldl List.erase σ0.live) ∧
        BytesAt st.data.dmem q (bytesOf m0.dmem (reg m0 .rdx) (size * (reg m0 .rsi).toNat)))) :
    Done rt S size σ0 m0 st' := by
  obtain ⟨h1, h2, hdf', hrt', hpost, hso, hk⟩ :=
    exit_rt hpre hS hA (mid_regions hA) hm hpc hok hL hdf hrt
  have hh' : HoleKept m0 st'.data := holeKept_ent hh hso fun _ h => h
  refine ⟨h1, h2, ⟨hdf', σ1, hpost, fun a ha => ?_, ?_⟩, fun h0 => ?_⟩
  · rcases hrt'.2.2.2 a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rcases hw with ⟨hw1, hl, hw8⟩ | ⟨hw0, q, hw8, ⟨hq0, hal, hH, hlv⟩, hby⟩
    · exact .inl ⟨hw1, hl, fun _ => by rw [hw8]; decide, hh'⟩
    · rw [hw8]
      have hcap := old_le_new hpre
      have hbyte : ∀ j < nbOf size m0, ¬Ent 80 σ0 S size m0 (q + BitVec.ofNat 64 j) :=
        fun j hj he => not_ent ((hH.2.2 j hj).1.imp_right (Or.imp_right False.elim)) he
      refine .inr ⟨hw0, hb, hq0, fun j hj _ => ?_,
        ⟨fun j hj => hk _ (hH.1 j hj), hH.2.1, fun j hj =>
          ⟨(hH.2.2 j hj).1.imp_right (Or.imp_right False.elim), (hH.2.2 j hj).2⟩⟩,
        fun j hj => ?_, hlv, hh'⟩
      · -- aligned to `64`, so as `malloc`'s
        exact Nat.mod_eq_zero_of_dvd
          (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : j ≤ 6)) (Nat.dvd_of_mod_eq_zero hal))
      · have hj' : j < size * (reg m0 .rsi).toNat := by
          simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range, hdr] at hj
          omega
        rw [hso _ (hbyte j (by omega))]
        have := hby j (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; omega)
        rw [this]
        simp [NativeRustcX64.bytesOf, hdr]
  · rcases hw with ⟨hw1, -, -⟩ | ⟨-, q, hw8, ⟨-, hal, -, -⟩, -⟩
    · exact absurd (h0.symm.trans hw1) (by decide)
    · rw [hw8]; exact hal

/-! ## The steps -/

/-- The registers at `pR`. -/
def pRregs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, nbytes), (.r15, .var 3), (.r13, .lit 1),
    (.rbp, .var 8), (.r12, .var 9), (.rax, .var 30)]

/-- The registers at `pF`. -/
def pFregs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, nbytes), (.r15, .var 3), (.r13, .lit 1),
    (.rbp, .var 8), (.r12, .var 12), (.rax, .var 30)]

/-- **The entry's walk**: an overflowing size returns the error; capacity `0` goes to `fm`;
else the call of `posix_memalign` for a regrown block, at `pR`. The paths through `malloc`,
`realloc` and the dangling block need an alignment below `17` or a size `0`. -/
theorem entry_step (hp : Placed code k) (hpm : PosixMemalignSpec rt Sr) (hS : Sr + 80 ≤ S)
    (hpre : FgPreQ 64 rt S size σ0 m0) :
    Eventually (step1 Host.exe) (fun st' => Done rt S size σ0 m0 st' ∨
      (∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH fm (FmP rt σ0 size m0) g' st') ∨
      (reg m0 .rsi ≠ 0 ∧
        ∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH pR (PosP rt σ0 S size m0) g' st'))
      ⟨m0, Host.addrOf k⟩ := by
  have hS80 : 80 ≤ S := by omega
  have hA := entry_at (k := k) hpre hS80
  obtain ⟨hg8, hg92, hg4, -, -⟩ := ghosts hpre hA.fixed
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  have hb0 : (entry.envAt k (g0 m0) m0).regions[0]? =
      some (rspOf m0 - BitVec.ofNat 64 80, 88) := by rw [hreg]; rfl
  have hb1 : (entry.envAt k (g0 m0) m0).regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  have hv8 : (entry.envAt k (g0 m0) m0).vars 8 = 64#64 := hg8
  have hcap : ∀ {b : Bool}, (cZero (.var 4)).eval (entry.envAt k (g0 m0) m0) = b →
      b = decide (reg m0 .rsi = 0) := fun h => by rw [cZero_spec h, ← hg4]; rfl
  have h8n := hpre.2.2.2.2.1.1
  have hrt0 : RtAt rt σ0 size m0 σ0 m0 :=
    ⟨hpre.2.1.2.1, hpre.2.1.2.2.1, hpre.2.1.2.2.2.2.1, fun a h => .inl h⟩
  refine At2.walk hp hA (cuts := [89]) (jt := jumpTable code) wEntry
    ⟨trivial, trivial, trivial, rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · -- the dangling block of size 0
    intro st' ⟨hm, hc, hpc⟩
    exfalso
    obtain ⟨-, hn⟩ := size_ok rfl hpre hA.fixed hc.2.2.1
    have : nbytes.eval (entry.envAt k (g0 m0) m0) = 0#64 := of_decide_eq_true (cZero_spec hc.1).symm
    rw [this] at hn
    simp at hn
    omega
  · -- capacity 0, the alignment `64` not below `17`: `fm`
    intro st' ⟨hm, hc, hpc⟩
    obtain ⟨hb, -⟩ := size_ok rfl hpre hA.fixed hc.2.2.2.1
    have hc0 : reg m0 .rsi = 0 := of_decide_eq_true (hcap hc.2.2.1).symm
    have hso := hm.sameOutside_within hA.wf (lim := [(0, 0, 80)]) (by decide +kernel)
    have hW : ∀ a, InLim (entry.envAt k (g0 m0) m0) [(0, 0, 80)] a → Ent 80 σ0 S size m0 a :=
      fun a h => inLim_ent hpre hS80 hreg (by decide) h
    have hinv : rt.Inv σ0 st'.data.dmem := rt.inv_frame σ0 _ _ hpre.2.1.2.1 fun a ha =>
      hso a fun h => (hW a h).2 (.inl ha)
    exact .done _ (.inr (.inl ⟨_, hA.next (B := fm) hm hpc (σ := []) (p := 5)
      (lim := [(0, 0, 80)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (l := entry.dirty ++ [(0, 0, 80)]) (fun _ _ => rfl)
        (by decide +kernel) (h.elim id False.elim)))
      ⟨hm.df.trans hA.p, hc0, hb, hinv,
        gotSlots_write hpre hS80 hreg (by decide) hpre.2.1.2.2.2.2.1 hso,
        holeKept_ent (.refl m0) hso hW⟩⟩))
  · -- capacity 0 and `malloc`: the alignment `64` is not below `17`
    intro st' ⟨hm, hc, hpc⟩
    exfalso
    have h1 := hc.1
    revert h1
    simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits,
      BitVec.setWidth_eq, setWidth_replaceLow, hv8]
  · -- the call of `posix_memalign` for a regrown block
    intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨hb, hn⟩ := size_ok rfl hpre hA.fixed hc.2.2.1
    have hc0 : reg m0 .rsi ≠ 0 := of_decide_eq_false (hcap hc.2.1).symm
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = rspOf st1.data + 16#64 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 16) rfl, hrsp]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 16 = _
      rw [Env.base_eq hb0]
      rfl
    have hrsi : (reg st1.data .rsi).toNat = 64 := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rfl]
      simp [Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits,
        BitVec.setWidth_eq, hv8]
    have hrdx : (reg st1.data .rdx).toNat = nbOf size m0 := by
      show (st1.data.regs.get64 .rdx).toNat = _
      rw [hm.regs .rdx nbytes rfl]
      exact hn
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 80)]) (by decide +kernel)
    have hW1 : ∀ a, InLim (entry.envAt k (g0 m0) m0) [(0, 0, 80)] a → Ent 80 σ0 S size m0 a :=
      fun a h => inLim_ent hpre hS80 hreg (by decide) h
    exact (posix_call (iB := 66) (rB := 78) (regsB := pRregs) (wordsB := [slotW, capW])
      (lim := [(0, 0, 80)]) hpm hS
      hpre hA hreg hm hpc hrsp hrdi hrsi hrdx (hm.df.trans hA.p) hk1
      (rtAt_walk hpre hS80 hreg (by decide) hrt0 hso1 hk1) (holeKept_ent (.refl m0) hso1 hW1) hb
      (old_walk hpre hso1 hW1) (by decide +kernel) (by decide +kernel)).mono
      fun _ h => .inr (.inr ⟨hc0, h⟩)
  · -- capacity not 0 and `realloc`: the alignment `64` is not below `17`
    intro st' ⟨hm, hc, hpc⟩
    exfalso
    have h1 := hc.1
    revert h1
    simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits,
      BitVec.setWidth_eq, setWidth_replaceLow, hv8]
  · -- the size's overflow: the error `1`, `CapacityOverflow`
    intro st' ⟨hm, hc, hpc⟩
    obtain ⟨h1, h2, hdf', -, hpost, hso, -⟩ := exit_rt hpre hS80 hA hreg hm hpc
      (lim := [(0, 0, 80), (1, 0, 24)]) (by decide +kernel) (by decide +kernel) hA.p hrt0
    have hw := word_at hm (r := 1) (off := 0) (v := .lit 1) hb1 (by decide) (by decide +kernel)
    rw [BitVec.add_zero] at hw
    refine .done _ (.inl ⟨h1, h2, ⟨hdf', σ0, hpost, fun a h => .inl h,
      .inl ⟨hw, rfl, fun hle => ?_, holeKept_ent (.refl m0) hso fun _ h => h⟩⟩,
      fun hw0 => absurd (hw0.symm.trans hw) (by simp [Sym.eval])⟩)
    -- a size that fits passes the test: this leaf is not reached
    exfalso
    have hok := cOk_of_le (env := entry.envAt k (g0 m0) m0) (by
      show (g0 m0 9).toNat * (g0 m0 2).toNat + (g0 m0 8).toNat ≤ 2 ^ 63
      rw [hg92, hg8]
      exact hle)
    exact absurd (hok.symm.trans hc.1) (by decide)

/-- **The call of `posix_memalign` for a new block**, capacity `0`, at `pF`. -/
theorem fm_step (hp : Placed code k) (hpm : PosixMemalignSpec rt Sr) (hS : Sr + 80 ≤ S)
    (hpre : FgPreQ 64 rt S size σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH fm (FmP rt σ0 size m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH pF (PosP rt σ0 S size m0) g' st')
      st := by
  have hS80 : 80 ≤ S := by omega
  have hreg : (fm.envAt k g st.data).regions = frameRs m0 := mid_regions hA
  have hb0 : (fm.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 80, 88) := by
    rw [hreg]; rfl
  obtain ⟨hdf, hc0, hb, hinv0, hgs0, hh0⟩ := hA.p
  have hv8 : (fm.envAt k g st.data).vars 8 = 64#64 := (ghosts hpre hA.fixed).1
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wFm ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (fm.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = rspOf st1.data + 16#64 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 16) rfl, hrsp]
    show (fm.envAt k g st.data).base 0 + BitVec.ofInt 64 16 = _
    rw [Env.base_eq hb0]
    rfl
  have hrsi : (reg st1.data .rsi).toNat = 64 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rfl]
    simp [Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits,
      BitVec.setWidth_eq, hv8]
  have hrdx : (reg st1.data .rdx).toNat = nbOf size m0 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm.regs .rdx nbytes rfl]
    exact nbytes_toNat rfl hpre hA.fixed hb
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 80)]) (by decide +kernel)
  have hW1 : ∀ a, InLim (fm.envAt k g st.data) [(0, 0, 80)] a → Ent 80 σ0 S size m0 a :=
    fun a h => inLim_ent hpre hS80 hreg (by decide) h
  have hrt : RtAt rt σ0 size m0 σ0 st1.data :=
    ⟨rt.inv_frame σ0 _ _ hinv0 fun a ha => hso1 a fun h => (hW1 a h).2 (.inl ha),
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hpre.2.1.2.2.1 hk1,
      gotSlots_write hpre hS80 hreg (by decide) hgs0 hso1, fun a h => .inl h⟩
  exact posix_call (iB := 98) (rB := 0) (regsB := pFregs) (wordsB := [slotW]) (lim := [(0, 0, 80)])
    hpm hS hpre hA hreg
    hm hpc hrsp hrdi hrsi hrdx (hm.df.trans hdf) hk1 hrt (holeKept_ent hh0 hso1 hW1) hb
    (by simp [hc0, NativeRustcX64.bytesOf]) (by decide +kernel) (by decide +kernel)

/-- **After `posix_memalign` for a new block** (capacity `0`): on success `0`, `tmp` and the
size at `out`; on a nonzero result, or a null `tmp` (which a success cannot give), the error. -/
theorem pF_step (hp : Placed code k) (hS : 80 ≤ S) (hpre : FgPreQ 64 rt S size σ0 m0)
    (hc0 : reg m0 .rsi = 0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH pF (PosP rt σ0 S size m0) g st) :
    Eventually (step1 Host.exe) (Done rt S size σ0 m0) st := by
  have hreg : (pF.envAt k g st.data).regions = frameRs m0 := mid_regions hA
  have hb1 : (pF.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  obtain ⟨hdf, hb, hh, -, σ1, hrt, hcase⟩ := hA.p
  have hg8 : g 8 = 64#64 := (ghosts hpre hA.fixed).1
  have hnil : ∀ j, j < size * (reg m0 .rsi).toNat → False := fun j hj => by simp [hc0] at hj
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPF
    ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, trivial⟩
  · -- success: `0`, `tmp`, the size
    intro st' ⟨hm, hc, hpc⟩
    have hz : (cZero (.var 31)).eval (pF.envAt k g st.data) = false := by
      have := hc.1
      simp only [SBool.eval, Bool.not_eq_true'] at this
      exact this
    have h31 : g 31 ≠ 0#64 := of_decide_eq_false (cZero_spec hz).symm
    have h30 : (g 30).setWidth 32 = 0#32 := of_decide_eq_true (cEax_spec hc.2.1).symm
    have hw0 := word_at hm (r := 1) (off := 0) (v := .lit 0) hb1 (by decide) (by decide +kernel)
    have hw8 := word_at hm (r := 1) (off := 8) (v := .var 31) hb1 (by decide) (by decide +kernel)
    rw [BitVec.add_zero] at hw0
    rcases hcase with ⟨h, -⟩ | ⟨-, hnb⟩
    · exact absurd h30 h
    · exact .done _ (post_done hpre hS hA hm hpc (lim := [(1, 0, 24)]) (by decide +kernel)
        (by decide +kernel) hdf hb hh hrt
        (.inr ⟨hw0, g 31, hw8, by rw [old_of_eq hc0]; exact hnb, fun j hj => (hnil j (by
          simpa [NativeRustcX64.bytesOf] using hj)).elim⟩))
  · -- a zero result and a null `tmp`: the error (a success's block is not null)
    intro st' ⟨hm, hc, hpc⟩
    have hz : (cZero (.var 31)).eval (pF.envAt k g st.data) = true := by
      have := hc.1
      simp only [SBool.eval, Bool.not_eq_false'] at this
      exact this
    have h31 : g 31 = 0#64 := of_decide_eq_true (cZero_spec hz).symm
    have hw0 := word_at hm (r := 1) (off := 0) (v := .lit 1) hb1 (by decide) (by decide +kernel)
    have hw8 := word_at hm (r := 1) (off := 8) (v := .var 8) hb1 (by decide) (by decide +kernel)
    rw [BitVec.add_zero] at hw0
    rcases hcase with ⟨-, hl⟩ | ⟨-, hq, -⟩
    · exact .done _ (post_done hpre hS hA hm hpc (lim := [(1, 0, 24)]) (by decide +kernel)
        (by decide +kernel) hdf hb hh hrt (.inl ⟨hw0, hl, hw8.trans hg8⟩))
    · exact absurd h31 hq
  · -- a nonzero result: the error
    intro st' ⟨hm, hc, hpc⟩
    have h30 : (g 30).setWidth 32 ≠ 0#32 := of_decide_eq_false (cEax_spec hc.1).symm
    have hw0 := word_at hm (r := 1) (off := 0) (v := .lit 1) hb1 (by decide) (by decide +kernel)
    have hw8 := word_at hm (r := 1) (off := 8) (v := .var 8) hb1 (by decide) (by decide +kernel)
    rw [BitVec.add_zero] at hw0
    rcases hcase with ⟨-, hl⟩ | ⟨h, -⟩
    · exact .done _ (post_done hpre hS hA hm hpc (lim := [(1, 0, 24)]) (by decide +kernel)
        (by decide +kernel) hdf hb hh hrt (.inl ⟨hw0, hl, hw8.trans hg8⟩))
    · exact absurd h h30

/-- **After `posix_memalign` for a regrown block**: on its failure the error (the old block
neither copied nor freed); on success the call of `memcpy(tmp, ptr, size · cap)`, at `pC`. The
copy fits: `size · cap ≤ n` (`FgPreQ`'s `cap ≤ new_cap`), and the new block is apart from the old
one (`new_old_apart`) and from the return address. -/
theorem pR_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hS : Sr + 80 ≤ S)
    (hpre : FgPreQ 64 rt S size σ0 m0) (hc0 : reg m0 .rsi ≠ 0) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH pR (PosP rt σ0 S size m0) g st) :
    Eventually (step1 Host.exe) (fun st' => Done rt S size σ0 m0 st' ∨
      ∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH pC (CpyP rt σ0 S size m0) g' st') st := by
  have hS80 : 80 ≤ S := by omega
  have hS0 := hpre.2.1.1.1
  have hS1 := hpre.2.1.1.2.1
  have hF := rsp_sub (x := rspOf m0) (n := 80) (by omega)
  have hreg : (pR.envAt k g st.data).regions = frameRs m0 := mid_regions hA
  have hb0 : (pR.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 80, 88) := by
    rw [hreg]; rfl
  have hb1 : (pR.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  obtain ⟨hdf, hb, hh, hold, σ1, hrt, hcase⟩ := hA.p
  obtain ⟨hg8, -, hg4, hg3, -⟩ := ghosts hpre hA.fixed
  have hsize : 0 < size := by
    have := hpre.2.2.2.2.1.1
    unfold nbOf at this
    rcases Nat.eq_zero_or_pos size with h | h
    · rw [h] at this; omega
    · exact h
  have hN : 0 < size * (reg m0 .rsi).toNat :=
    Nat.mul_pos hsize (Nat.pos_of_ne_zero fun h => hc0 (BitVec.eq_of_toNat_eq h))
  have hcapN := old_le_new hpre
  have hr : (reg m0 .rdx, size * (reg m0 .rsi).toNat) ∈ old size m0 := by
    rw [old_of_ne hc0]; exact List.mem_singleton_self _
  obtain ⟨hlv0, hmap0, hnw0⟩ := hpre.2.2.2.2.2.1 _ hr
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPR ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · -- the error: a nonzero result or a null `tmp`
    intro st' ⟨hm, hc, hpc⟩
    have hp : cPosOk.eval (pR.envAt k g st.data) = false := by
      have := hc.1
      simp only [SBool.eval, Bool.not_eq_true'] at this
      exact this
    have hbad : false = decide ((g 30).setWidth 32 = 0#32 ∧ g 31 ≠ 0#64) := cPosOk_spec hp
    have hw0 := word_at hm (r := 1) (off := 0) (v := .lit 1) hb1 (by decide) (by decide +kernel)
    have hw8 := word_at hm (r := 1) (off := 8) (v := .var 8) hb1 (by decide) (by decide +kernel)
    rw [BitVec.add_zero] at hw0
    rcases hcase with ⟨-, hl⟩ | ⟨h30, hq, -⟩
    · exact .done _ (.inl (post_done hpre hS80 hA hm hpc (lim := [(1, 0, 24)]) (by decide +kernel)
        (by decide +kernel) hdf hb hh hrt (.inl ⟨hw0, hl, hw8.trans hg8⟩)))
    · exact absurd hbad (by rw [decide_eq_true (⟨h30, hq⟩ : (g 30).setWidth 32 = 0#32 ∧ g 31 ≠ 0#64)]; decide)
  · -- the call of `memcpy`
    intro st1 ⟨hm, hc, hpc⟩
    have hp : cPosOk.eval (pR.envAt k g st.data) = true := by
      have := hc.1
      simp only [SBool.eval, Bool.not_eq_false'] at this
      exact this
    have hok : (g 30).setWidth 32 = 0#32 ∧ g 31 ≠ 0#64 := of_decide_eq_true (cPosOk_spec hp).symm
    obtain ⟨h30, hq0', hal, hH, hlv1⟩ := hcase.resolve_left fun h => h.1 hok.1
    have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 80)]) (by decide +kernel)
    have hW1 : ∀ a, InLim (pR.envAt k g st.data) [(0, 0, 80)] a → Ent 80 σ0 S size m0 a :=
      fun a h => inLim_ent hpre hS80 hreg (by decide) h
    have hrt1 : RtAt rt σ0 size m0 σ1 st1.data :=
      rtAt_walk hpre hS80 hreg (by decide) hrt hso1 (hm.kept_ro hA.wf)
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (pR.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = g 31 := hm.regs .rdi (.var 31) rfl
    have hrsi : reg st1.data .rsi = reg m0 .rdx := (hm.regs .rsi (.var 3) rfl).trans hg3
    have hrdx : (reg st1.data .rdx).toNat = size * (reg m0 .rsi).toNat := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx (.bin .mul .W64 (.var 9) (.var 4)) rfl]
      have hv : (pR.envAt k g st.data).vars = g := rfl
      have h9 : (g 9).toNat = size := by
        rw [show g 9 = reg m0 .r9 from hA.fixed.regs .r9]; exact hpre.2.2.2.1
      have h63 : size * (reg m0 .rsi).toNat < 2 ^ 63 := (hpre.2.1.2.2.1.2.2 _ hlv0).2.2.2.1
      simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
        hv, h9, hg4]
      exact Nat.mod_eq_of_lt (by omega)
    have hPc := rtpre_callee hpre hS hrsp hk1 hrt1
    -- the new block's first `size · cap` bytes, apart from the old block and the return address
    have hnew : ∀ i < size * (reg m0 .rsi).toNat,
        (σ0.own (g 31 + BitVec.ofNat 64 i) ∨ Unm m0 (g 31 + BitVec.ofNat 64 i)) ∧
        ¬σ1.own (g 31 + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (g 31 + BitVec.ofNat 64 i) :=
      fun i hi => ⟨((hH.2.2 i (by omega)).1).imp_right fun h => h.resolve_right id,
        (hH.2.2 i (by omega)).2⟩
    have hap := new_old_apart hpre (by omega) hH hr
    have hnwq : NoWrap (g 31) (size * (reg m0 .rsi).toNat) := by
      have := hH.2.1; unfold NoWrap at this ⊢; omega
    have hret : Apart (g 31) (size * (reg m0 .rsi).toNat) (rspOf st1.data) 8 := by
      refine apart_of_bytes hN (by decide) (by rw [hrsp]; unfold NoWrap; rw [hF]; omega)
        fun i hi hin => (hnew i hi).2.2 ?_
      rw [hrsp, inRange_nat (by unfold NoWrap; rw [hF]; omega), hF] at hin
      unfold scratchRet
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
    have hscr : ∀ a, scratch st1.data Sr a → Out 80 σ0 S size m0 a :=
      fun a h => scratch_out hpre hS hrsp h
    have hqout : ∀ a, InRange (g 31) (size * (reg m0 .rsi).toNat) a →
        ∃ i < size * (reg m0 .rsi).toNat, a = g 31 + BitVec.ofNat 64 i := fun a h => by
      rw [inRange_nat hnwq] at h
      exact addr_of_range h.1 h.2
    have hent : ∀ r b n, (pR.envAt k g st.data).regions[r]? = some (b, n) →
        ∀ i < n, Ent 80 σ0 S size m0 (b + BitVec.ofNat 64 i) :=
      fun r b n hr i hi => (regions_ent hpre hS80 hreg hr).2 i hi
    -- `memcpy`'s precondition: the new block (mapped where `posix_memalign` handed it out) and
    -- the old one, apart, and the new one apart from the return address
    have hcpre : MemcpyPre st1.data := by
      refine ⟨stackOk_zero hPc.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrdi, hrdx]; exact fun i hi => hm.kept_ro hA.wf _ (hH.1 i (by omega))
      · rw [hrsi, hrdx]; exact fun i hi => hk1 _ (hmap0 i hi)
      · rw [hrdi, hrdx]; exact hnwq
      · rw [hrsi, hrdx]; exact hnw0
      · rw [hrdi, hrsi, hrdx]
        have := hap.1
        unfold Apart at this ⊢
        simp only at this
        omega
      · rw [hrdi, hrdx]; exact hret
    refine Eventually.mono (At2.call hA hm hpc hcpy ⟨hcpre, hPc.1, hm.df.trans hdf⟩ rfl (σ := [])
      (res := []) (resM := []) (p := 5) (lim := [(0, 0, 80)]) (clim := []) (cp := [])
      (Rc := fun a => scratch st1.data Sr a ∨ InRange (g 31) (size * (reg m0 .rsi).toNat) a)
      (by decide +kernel) ?_) fun st2 h => .inr ⟨_, h⟩
    intro st2 ⟨⟨⟨d, ⟨_, hby, hsoq, hsv⟩, hsos⟩, hk2⟩, hdf2⟩
    rw [hrdi, hrsi, hrdx] at hby
    rw [hrdi, hrdx] at hsoq
    have hw1 : bytesOf st1.data.dmem (reg m0 .rdx) (size * (reg m0 .rsi).toNat) =
        bytesOf st.data.dmem (reg m0 .rdx) (size * (reg m0 .rsi).toNat) := old_walk hpre hso1 hW1
    have hso2 : SameOutside st1.data.dmem st2.data.dmem
        (fun a => scratch st1.data Sr a ∨ InRange (g 31) (size * (reg m0 .rsi).toNat) a) :=
      fun p hp => by
        rw [hsos p fun h => hp (.inl h), hsoq p fun h => hp (.inr h)]
    have hq_ent : ∀ a, InRange (g 31) (size * (reg m0 .rsi).toNat) a →
        Out 80 σ0 S size m0 a ∨ Unm m0 a := fun a h => by
      obtain ⟨i, hi, rfl⟩ := hqout a h
      rcases (hnew i hi).1 with h | h
      · exact .inl (.inl h)
      · exact .inr h
    have hnotq : ∀ a, Ent 80 σ0 S size m0 a → ¬InRange (g 31) (size * (reg m0 .rsi).toNat) a :=
      fun a he h => by
        rcases hq_ent a h with h | h
        · exact he.2 h
        · have := he.1; unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
    have hmapW : ∀ a, (scratch st1.data Sr a ∨ InRange (g 31) (size * (reg m0 .rsi).toNat) a) →
        (st1.data.dmem.get? a).isSome := fun a h => by
      rcases h with h | h
      · obtain ⟨⟨hSr0, hSr1, hmapS⟩, -⟩ := hPc
        unfold scratch at h
        rw [inRange_iff (by rw [rsp_sub hSr0]; omega), rsp_sub hSr0] at h
        obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf st1.data - BitVec.ofNat 64 Sr) (a := a)
          (n := Sr + 8) (by rw [rsp_sub hSr0]; omega) (by rw [rsp_sub hSr0]; omega)
        exact hmapS i hi
      · obtain ⟨i, hi, rfl⟩ := hqout a h
        exact hm.kept_ro hA.wf _ (hH.1 i (by omega))
    refine ⟨{ frame := hso2.mono fun a h => .inr (.inl h)
              rc := fun a h => h.elim (fun h => .inl (hscr a h)) (hq_ent a)
              apart := fun r b n hr i hi h => h.elim (fun h => (hent r b n hr i hi).2 (hscr _ h))
                (hnotq _ (hent r b n hr i hi))
              kept := hk2
              saved := hsv.1 },
      (fun c hc => by cases hc), fresh2_none (Nat.le_refl 5),
      (fun q hq => by cases hq), (fun q hq => by cases hq),
      fun a h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel)
        (h.elim id False.elim)),
      hdf2, hb, (holeKept_ent hh hso1 hW1).trans (HoleKept.of_sameOutside hso2 hmapW), hc0, ?_, σ1, ?_, ?_, ?_⟩
    · -- the old block is neither scratch nor the new block
      rw [← hold, ← hw1]
      refine bytesOf_congr fun i hi => hso2 _ fun h => ?_
      obtain ⟨-, -, -, hst⟩ := old_byte hpre hi
      rcases h with h | h
      · have h3 : (rspOf m0 - BitVec.ofNat 64 80 - BitVec.ofNat 64 Sr).toNat =
            (rspOf m0).toNat - 80 - Sr := by rw [rsp_sub (by omega), hF]
        unfold scratch at h
        rw [hrsp, inRange_iff (by omega), h3] at h
        exact hst ⟨by omega, by omega⟩
      · have := hap.1
        rw [inRange_nat hnwq] at h
        have ht := toNat_off hnw0 hi
        unfold Apart at this
        simp only at ht this
        omega
    · -- the runtime: `memcpy` wrote no byte of its
      refine ⟨rt.inv_frame σ1 _ _ hrt1.1 fun a ha => hso2 a fun h => h.elim
          (fun h => hPc.2.2.2.1 a (scratch_ret h) ha) fun h => ?_,
        ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt1.2.1 hk2,
        ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt1.2.2.1 hso2 fun l hl i hi h => h.elim
          (fun h => hPc.2.2.2.2.2 l hl i hi (scratch_ret h)) fun h => ?_, hrt1.2.2.2⟩
      · obtain ⟨i, hi, rfl⟩ := hqout a h
        exact (hnew i hi).2.1 ha
      · -- the live new block holds no byte of a GOT slot
        have hg := hrt1.2.2.1.2.1 _ (by rw [hlv1]; exact List.mem_cons_self ..) l hl i hi
        refine hg ?_
        show InRange (g 31) (nbOf size m0) _
        rw [inRange_nat hH.2.1]
        rw [inRange_nat hnwq] at h
        omega
    · exact ⟨hq0', hal, ⟨fun j hj => hk2 _ (hm.kept_ro hA.wf _ (hH.1 j hj)), hH.2.1, hH.2.2⟩, hlv1⟩
    · -- the new block holds the old one
      intro j hj
      show st2.data.dmem.get? (g 31 + BitVec.ofNat 64 j) = _
      have hj' : j < size * (reg m0 .rsi).toNat := by
        simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hj
        exact hj
      have hby' := (hw1.trans hold) ▸ hby
      rw [hsos _ fun h => (hnew j hj').2.2 (scratch_up hpre hS hrsp h)]
      exact hby' j hj

/-- **The call of `free(ptr)`** of the old block, at `pFr`: the new block, kept, replaces it among
the live blocks. -/
theorem pC_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hS : Sr + 80 ≤ S)
    (hpre : FgPreQ 64 rt S size σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH pC (CpyP rt σ0 S size m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH pFr (FreeP rt σ0 S size m0) g' st')
      st := by
  have hS80 : 80 ≤ S := by omega
  have hS0 := hpre.2.1.1.1
  have hF := rsp_sub (x := rspOf m0) (n := 80) (by omega)
  have hreg : (pC.envAt k g st.data).regions = frameRs m0 := mid_regions hA
  have hb0 : (pC.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 80, 88) := by
    rw [hreg]; rfl
  obtain ⟨hdf, hb, hh, hc0, -, σ1, hrt, ⟨hq0, hal, hH, hlv1⟩, hby⟩ := hA.p
  obtain ⟨-, -, -, hg3, -⟩ := ghosts hpre hA.fixed
  have hr : (reg m0 .rdx, size * (reg m0 .rsi).toNat) ∈ old size m0 := by
    rw [old_of_ne hc0]; exact List.mem_singleton_self _
  obtain ⟨hlv0, hmap0, hnw0⟩ := hpre.2.2.2.2.2.1 _ hr
  have hN : 0 < size * (reg m0 .rsi).toNat := (hpre.2.1.2.2.1.2.2 _ hlv0).2.2.2.2.1
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPC ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 80)]) (by decide +kernel)
  have hW1 : ∀ a, InLim (pC.envAt k g st.data) [(0, 0, 80)] a → Ent 80 σ0 S size m0 a :=
    fun a h => inLim_ent hpre hS80 hreg (by decide) h
  have hrt1 : RtAt rt σ0 size m0 σ1 st1.data :=
    rtAt_walk hpre hS80 hreg (by decide) hrt hso1 (hm.kept_ro hA.wf)
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (pC.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = reg m0 .rdx := (hm.regs .rdi (.var 3) rfl).trans hg3
  have hPc := rtpre_callee hpre hS hrsp hk1 hrt1
  have hlvσ1 : (reg m0 .rdx, size * (reg m0 .rsi).toNat) ∈ σ1.live := by
    rw [hlv1]; exact List.mem_cons_of_mem _ hlv0
  have hp0 : reg m0 .rdx ≠ 0 := (hpre.2.1.2.2.1.2.2 _ hlv0).2.2.1
  have hap := new_old_apart hpre (by have := hpre.2.2.2.2.1.1; omega) hH hr
  have hent : ∀ r b n, (pC.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, Ent 80 σ0 S size m0 (b + BitVec.ofNat 64 i) :=
    fun r b n hr i hi => (regions_ent hpre hS80 hreg hr).2 i hi
  have hG : ∀ a, InRange (reg st1.data .rdi) (size * (reg m0 .rsi).toNat) a →
      InRegions (old size m0) a := fun a h => ⟨_, hr, by rw [← hrdi]; exact h⟩
  refine Eventually.mono (At2.call hA hm hpc (hfree σ1 (size * (reg m0 .rsi).toNat))
    ⟨⟨hPc, .inr ⟨by rw [hrdi]; exact hlvσ1, by rw [hrdi]; exact fun i hi => hk1 _ (hmap0 i hi),
      by rw [hrdi]; exact hnw0⟩⟩, hm.df.trans hdf⟩ rfl (σ := []) (res := []) (resM := []) (p := 5)
    (lim := [(0, 0, 80)]) (clim := []) (cp := [])
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨
      InRange (reg st1.data .rdi) (size * (reg m0 .rsi).toNat) a ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ2, hcase, hhk⟩, hdf2⟩
  obtain ⟨hpost, hlv2⟩ : RtPost rt Sr σ1 σ2 (InRange (reg st1.data .rdi)
      (size * (reg m0 .rsi).toNat)) st1.data st2.data ∧
      σ2.live = σ1.live.erase (reg m0 .rdx, size * (reg m0 .rsi).toNat) := by
    rcases hcase with ⟨h0, -, -⟩ | ⟨-, h, hl⟩
    · exact absurd (h0.symm.trans hrdi).symm hp0
    · rw [hrdi] at hl; exact ⟨h, hl⟩
  have hown1 : ∀ a, σ1.own a → Out 80 σ0 S size m0 a ∨ Unm m0 a := fun a h => by
    rcases hrt1.2.2.2 a h with h | h | h
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr (.inr h))
  -- a byte of the new block is none of `free`'s: not the runtime's, off the stack, not the old block
  have hqsafe : ∀ j < nbOf size m0, ¬(σ1.own (g 31 + BitVec.ofNat 64 j) ∨
      scratch st1.data Sr (g 31 + BitVec.ofNat 64 j) ∨
      InRange (reg st1.data .rdi) (size * (reg m0 .rsi).toNat) (g 31 + BitVec.ofNat 64 j) ∨
      (st1.data.dmem.get? (g 31 + BitVec.ofNat 64 j)).isNone) := fun j hj h => by
    obtain ⟨h1, h2, h3⟩ := hH.2.2 j hj
    rcases h with h | h | h | h
    · exact h2 h
    · exact h3 (scratch_up hpre hS hrsp h)
    · rw [hrdi, inRange_nat hnw0] at h
      have := hap.1
      have ht := toNat_off hH.2.1 hj
      unfold Apart at this
      simp only at h this
      omega
    · have := hm.kept_ro hA.wf _ (hH.1 j hj)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  refine ⟨CallEff.of_rtpost hpost hk1 hown1 (fun a h => .inl (scratch_out hpre hS hrsp h))
      (fun a h => .inl (.inr (.inr (hG a h))))
      (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
      (fun r b n hr i hi h => notOutUnm (hent r b n hr i hi) (h.elim (hown1 _) fun h =>
        .inl (h.elim (scratch_out hpre hS hrsp) fun h => .inr (.inr (hG _ h))))),
    (fun c hc => by cases hc), fresh2_none (Nat.le_refl 5),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel)
      (h.elim id False.elim)),
    hdf2, hb, (holeKept_ent hh hso1 hW1).trans hhk, σ2, ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2, fun a ha => ?_⟩,
    ⟨hq0, hal, ⟨fun j hj => hpost.1.2 _ (hm.kept_ro hA.wf _ (hH.1 j hj)), hH.2.1, fun j hj =>
      ⟨(hH.2.2 j hj).1, fun ho => ?_, (hH.2.2 j hj).2.2⟩⟩, ?_⟩, fun j hj => ?_⟩
  · rcases hpost.2.2.2.2.1 a ha with h | h | h
    · exact hrt1.2.2.2 a h
    · exact .inr (.inl (unm_of_kept hk1 h))
    · exact .inr (.inr (hG a h))
  · rcases hpost.2.2.2.2.1 _ ho with h | h | h
    · exact (hH.2.2 j hj).2.1 h
    · exact hqsafe j hj (.inr (.inr (.inr h)))
    · exact hqsafe j hj (.inr (.inr (.inl h)))
  · -- the new block replaces the old one among the live blocks
    show σ2.live = (g 31, nbOf size m0) :: _
    rw [hlv2, hlv1, old_of_ne hc0]
    have hne : ((g 31, nbOf size m0) == (reg m0 .rdx, size * (reg m0 .rsi).toNat)) = false := by
      simp [hap.2]
    simp [hne]
  · show st2.data.dmem.get? (g 31 + BitVec.ofNat 64 j) = _
    have hj' : j < nbOf size m0 := by
      simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hj
      have := old_le_new hpre
      omega
    have hq1 : st1.data.dmem.get? (g 31 + BitVec.ofNat 64 j) =
        st.data.dmem.get? (g 31 + BitVec.ofNat 64 j) := hso1 _ fun h =>
      not_ent ((hH.2.2 j hj').1.imp_right (Or.imp_right False.elim)) (hW1 _ h)
    rw [hpost.2.2.2.1 _ (hqsafe j hj'), hq1]
    exact hby j hj

/-- **After `free`**: `0`, the new block and the size at `out`. -/
theorem pFr_step (hp : Placed code k) (hS : 80 ≤ S) (hpre : FgPreQ 64 rt S size σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH pFr (FreeP rt σ0 S size m0) g st) :
    Eventually (step1 Host.exe) (Done rt S size σ0 m0) st := by
  have hreg : (pFr.envAt k g st.data).regions = frameRs m0 := mid_regions hA
  have hb1 : (pFr.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  obtain ⟨hdf, hb, hh, σ2, hrt, hnb, hby⟩ := hA.p
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPFr ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hw0 := word_at hm (r := 1) (off := 0) (v := .lit 0) hb1 (by decide) (by decide +kernel)
  have hw8 := word_at hm (r := 1) (off := 8) (v := .var 31) hb1 (by decide) (by decide +kernel)
  rw [BitVec.add_zero] at hw0
  exact .done _ (post_done hpre hS hA hm hpc (lim := [(1, 0, 24)]) (by decide +kernel)
    (by decide +kernel) hdf hb hh hrt (.inr ⟨hw0, g 31, hw8, hnb, hby⟩))

end

/-- **`finish_grow` of `pcs` meets its contract for the alignment `64`**, given the allocator's:
`posix_memalign`, `memcpy` and `free`, each with `Salloc` bytes of stack. -/
theorem fg_spec_pcs [Host] {k : Nat} (hp : Placed code k) {rt : Runtime} {Salloc size : Nat}
    (hpm : PosixMemalignSpec rt Salloc) (hcpy : MemcpySpec Salloc) (hfree : FreeSpec rt Salloc) :
    FgSpecQ fgSym rt (Salloc + 80) size 64 := by
  intro σ0 m0 hpre
  rw [show Kraken.label! fgSym = Host.addrOf k from hp.label (j := 0) rfl]
  have hS : Salloc + 80 ≤ Salloc + 80 := Nat.le_refl _
  refine Eventually.bind (entry_step hp hpm hS hpre) fun st h => ?_
  rcases h with h | ⟨g, h⟩ | ⟨hc0, g, h⟩
  · exact .done _ h
  · have hc0 : reg m0 .rsi = 0 := h.p.2.1
    exact Eventually.bind (fm_step hp hpm hS hpre h) fun _ ⟨_, h'⟩ =>
      pF_step hp (by omega) hpre hc0 h'
  · refine Eventually.bind (pR_step hp hcpy hS hpre hc0 h) fun _ h' => ?_
    rcases h' with h' | ⟨_, h'⟩
    · exact .done _ h'
    · exact Eventually.bind (pC_step hp hfree hS hpre h') fun _ ⟨_, h''⟩ =>
        pFr_step hp (by omega) hpre h''

end

end ProverAsm.Runtime.X64.FinishGrowPcs
