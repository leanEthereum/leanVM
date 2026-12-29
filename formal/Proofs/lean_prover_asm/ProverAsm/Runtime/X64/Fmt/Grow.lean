module

public import ProverAsm.Runtime.X64.Fmt.Str
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow
public meta import ProverAsm.Runtime.X64.Fmt.Kit
import ProverAsm.Heavy
import Elf.X64.Sym.Cfg.RtPost

/-!
# `finish_grow` of `alloc` (`finish_growB7_`), by its cuts

`RawVecInner::finish_grow(out, cap, ptr, n)` (RDI, RSI, RDX, RCX) of the `alloc` crate, for bytes: it regrows the buffer
of `cap` bytes at `ptr` to `n` bytes with `realloc`, or takes a new one from `malloc` when `cap` is `0`, and writes `0`
and the block at `out`; or it writes the error `1`, when `n` has its sign bit set or the allocator fails. `n` is
positive here (`GrowPre`), so the dangling block of size `0` is not reached.

The cuts: the entry (the frame of 48 bytes, `out`, the GOT slots of `malloc` and `realloc`), `mal` at `.LBB43_4`
(no current buffer), `postR` and `postM` after the calls.
-/

namespace ProverAsm.Runtime.X64.Fmt.Grow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.RawVecInnerFinishGrow
open ProverAsm.Runtime.X64.FinishGrow (cZero cZero_spec)
open ProverAsm.Runtime.X64.Reserve (wordAt_at)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## The cuts -/

/-- The entry; the call of `realloc` returns to directive 17. -/
def entry : Cut2 := Cut2.entryGot 48 [(5, 24)] ["malloc", "realloc"] 17

/-- A cut inside the function at `i`, its calls returning to `ret`: RBX `out`, R14 the size (RCX), R15 `1`, RBP the
frame pointer; RAX `rax`. -/
def mid (i ret : Nat) (rax : List (Reg64 × Sym)) : Cut2 where
  i := i
  rs := [(17, 56), (5, 24), (18, 8), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 2), (.r15, .lit 1), (.rbp, .ptr 0 40), (.r12, .var 12),
    (.r13, .var 13)] ++ rax
  words := [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩, ⟨0, 16, 8, .var 1⟩,
    ⟨2, 0, 8, .label "malloc"⟩, ⟨3, 0, 8, .label "realloc"⟩]
  dirty := [(0, 0, 48)]
  labels := [(gotLabel "malloc", 2), (gotLabel "realloc", 3)]
  ret := ret
  ro := [2, 3]

/-- `.LBB43_4`: no current buffer; the size's test, then `malloc`. -/
def mal : Cut2 := mid 24 29 []

/-- After the call of `realloc`: RAX its result (ghost 20). -/
def postR : Cut2 := mid 17 0 [(.rax, .var 20)]

/-- After the call of `malloc`: RAX its result (ghost 20). -/
def postM : Cut2 := mid 29 0 [(.rax, .var 20)]

sym_walk wEntry := run code (jumpTable code) [24] entry.i entry.S

sym_walk wMal := run code (jumpTable code) [] mal.i mal.S

sym_walk wPostR := run code (jumpTable code) [] postR.i postR.S

sym_walk wPostM := run code (jumpTable code) [] postM.i postM.S

/-! ## The contract -/

/-- `finish_growB7_`'s symbol. -/
def growSym : Label := "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7_"

/-- **The precondition**: the buffer `b` (RSI its capacity, RDX its pointer) a live block, or none, `L` the other live
blocks, off the stack; a positive size in RCX, no less than the text; `out`'s 24 bytes at RDI data memory, not the
runtime's, off its GOT slots, off the stack and off the buffer. -/
structure GrowPre [Kraken.Labels] [View] (rt : Runtime) (S : Nat) (σ : RtState) (L : List (BitVec 64 × Nat)) (b : SBuf)
    (m : MachineData) : Prop where
  df : m.df = false
  rt : RtPre rt S σ m
  cap : (reg m .rsi).toNat = b.cap
  ptr : reg m .rdx = b.ptr
  le : b.text.length ≤ b.cap
  bytes : BytesAt m.dmem b.ptr b.text
  blk : σ.live = b.blk ++ L
  off : ∀ p, b.In p → ¬scratchRet m S p
  pos : 0 < (reg m .rcx).toNat
  len : b.text.length ≤ (reg m .rcx).toNat
  nw : NoWrap (reg m .rdi) 24
  got : GotApart (reg m .rdi) 24
  out : ∀ p, InRange (reg m .rdi) 24 p → (m.dmem.get? p).isSome ∧ ¬σ.own p ∧ ¬scratchRet m S p ∧ ¬b.In p
  stk : ∀ p, scratchRet m S p → View.stk p
  wout : ∀ p, InRange (reg m .rdi) 24 p → View.wr p
  fr : ∀ p, σ.own p ∨ Unm m p ∨ b.In p → View.fr p

/-- The buffer regrown to the block `q` of `n` bytes: live in `b`'s place, holding its text, in the runtime's memory at
the entry, in what was not data memory then, or in `b`'s buffer; the runtime at `σ'`. -/
def Grown [Kraken.Labels] (rt : Runtime) (σ : RtState) (L : List (BitVec 64 × Nat)) (b : SBuf) (m : MachineData)
    (q : BitVec 64) (n : Nat) (σ' : RtState) (d : DataMem) : Prop :=
  RtIn rt σ m b.In σ' d ∧ BytesAt d q b.text ∧ σ'.live = (q, n) :: L ∧
    ∀ p, InRange q n p → σ.own p ∨ Unm m p ∨ b.In p

/-- **The postcondition**: `out` holds `1`, the error, with the alignment `1` behind it when the size is below `2 ^ 63`,
or `0` and the new block. -/
structure GrowPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (L : List (BitVec 64 × Nat)) (b : SBuf)
    (m m' : MachineData) : Prop where
  df : m'.df = false
  saved : SavedOff (Rl σ b.In) m m'
  same : SameOutside m.dmem m'.dmem fun p ↦
    σ.own p ∨ scratch m S p ∨ (InRange (reg m .rdi) 24 p ∨ b.In p) ∨ (m.dmem.get? p).isNone
  res : (WordAt m'.dmem (reg m .rdi) 8 1 ∧
    ((reg m .rcx).toNat < 2 ^ 63 → WordAt m'.dmem (reg m .rdi + 8#64) 8 1)) ∨ (WordAt m'.dmem (reg m .rdi) 8 0 ∧ HoleKept m m' ∧
    (reg m .rcx).toNat < 2 ^ 63 ∧ ∃ σ' q, WordAt m'.dmem (reg m .rdi + 8#64) 8 q.toNat ∧ q ≠ 0 ∧
      Grown rt σ L b m q (reg m .rcx).toNat σ' m'.dmem)

/-! ## What the cuts know -/

/-- At `.LBB43_4`: no current buffer, the size below `2 ^ 63`, the runtime as at the entry. -/
def MalP [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (b : SBuf) (m0 : MachineData) (_ : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ b.cap = 0 ∧ (reg m0 .rcx).toNat < 2 ^ 63 ∧ RtIn rt σ0 m0 b.In σ0 d.dmem ∧ HoleKept m0 d

/-- After the allocator: RAX (ghost 20) null, or the new block. -/
def PostP [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (L : List (BitVec 64 × Nat)) (b : SBuf) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (reg m0 .rcx).toNat < 2 ^ 63 ∧ HoleKept m0 d ∧
    (g 20 = 0 ∨ g 20 ≠ 0 ∧ ∃ σ1, Grown rt σ0 L b m0 (g 20) (reg m0 .rcx).toNat σ1 d.dmem)

/-- The function's return, its contract's. -/
def Done [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (L : List (BitVec 64 × Nat)) (b : SBuf) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ GrowPost rt S σ0 L b m0 st.data

end

/-! ## The proof -/

public section

section
variable [Kraken.Labels] [View] {rt : Runtime} {S : Nat} {σ0 : RtState} {L : List (BitVec 64 × Nat)} {b : SBuf}
  {m0 : MachineData}

omit [View] in
/-- The size's sign bit (`js`): set exactly when the size is at least `2 ^ 63`. -/
theorem msb_and_self {env : Env} {x : Sym} :
    (SBool.msb .W64 (.bin .and .W64 x x)).eval env = decide (2 ^ 63 ≤ (x.eval env).toNat) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.and_self]
  generalize x.eval env = v
  rw [BitVec.msb_eq_decide]

omit [Kraken.Labels] [View] in
/-- The first of the live blocks is the buffer, if it has one. -/
theorem live_cons (h : σ0.live = b.blk ++ L) :
    (b.cap = 0 ∧ L = σ0.live) ∨ (b.cap ≠ 0 ∧ (b.ptr, b.cap) ∈ σ0.live ∧ L = σ0.live.erase (b.ptr, b.cap)) := by
  rw [h, SBuf.blk]
  by_cases h0 : b.cap = 0
  · rw [ite_eq_left h0]
    exact .inl ⟨h0, rfl⟩
  · rw [ite_eq_right h0, List.singleton_append, List.erase_cons_head]
    exact .inr ⟨h0, List.mem_cons_self, rfl⟩

/-- The buffer among the live blocks. -/
theorem GrowPre.live (h : GrowPre rt S σ0 L b m0) :
    (b.cap = 0 ∧ L = σ0.live) ∨ (b.cap ≠ 0 ∧ (b.ptr, b.cap) ∈ σ0.live ∧ L = σ0.live.erase (b.ptr, b.cap)) :=
  live_cons h.blk

/-- A byte of the buffer is one of its live block's. -/
theorem GrowPre.in_live (h : GrowPre rt S σ0 L b m0) {p : BitVec 64} (hp : b.In p) :
    (b.ptr, b.cap) ∈ σ0.live ∧ ∃ i < b.cap, b.ptr + BitVec.ofNat 64 i = p := by
  obtain ⟨i, hi, he⟩ := InRange.offset hp
  rcases h.live with ⟨h0, -⟩ | ⟨-, hm, -⟩
  · omega
  · exact ⟨hm, i, hi, he⟩

/-- The buffer holds none of the GOT slots' bytes. -/
theorem GrowPre.buf_got (h : GrowPre rt S σ0 L b m0) : ∀ p, b.In p →
    ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := fun _ hp l hl i hi he ↦
  h.rt.2.2.2.2.1.2.1 _ (h.in_live hp).1 l hl i hi (he ▸ hp)

/-- `out` is the function's. -/
theorem GrowPre.own_out (h : GrowPre rt S σ0 L b m0) (hF : 48 ≤ S) : OwnV σ0 S 48 b.In m0 (reg m0 .rdi, 24) := by
  refine ⟨⟨Nat.succ_pos 23, h.nw, fun i hi ↦ ?_⟩, fun i hi ↦ View.wr_rd _ (h.wout _ (inRange_add hi))⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.out _ (inRange_add hi)
  show ¬Out σ0 S 48 b.In m0 (reg m0 .rdi + BitVec.ofNat 64 i) ∧ _
  refine ⟨?_, h3⟩
  rintro (h' | h' | h' | h')
  · exact h2 h'
  · rw [below_iff h.rt.1 hF] at h'
    exact h3 ((scratchRet_iff h.rt.1).mpr (by omega))
  · exact h4 h'
  · unfold Unm at h'
    rw [Option.isNone_iff_eq_none.mp h'] at h1
    cases h1

omit [Kraken.Labels] [View] in
/-- What the runtime may own, or the new block lies in, is left to the callees. -/
theorem old_out {F : Nat} {p : BitVec 64} (h : σ0.own p ∨ Unm m0 p ∨ b.In p) : Out σ0 S F b.In m0 p :=
  h.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inr (.inr h))) fun h ↦ .inr (.inr (.inl h))

end

section
variable [Host] [View] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {L : List (BitVec 64 × Nat)} {b : SBuf}
  {m0 : MachineData}

/-- **The entry.** -/
theorem entry_at (hpre : GrowPre rt S σ0 L b m0) (hF : 48 ≤ S) :
    AtF k m0 48 (Out σ0 S 48 b.In m0) NoH entry (fun _ d ↦ d.df = false)
      (entryG m0 48 (gotLabs ["malloc", "realloc"])) ⟨m0, Host.addrOf k⟩ (rtRel (Rl σ0 b.In)) := by
  have hm : "malloc" ∈ runtimeSyms := by decide
  have hr : "realloc" ∈ runtimeSyms := by decide
  refine entryV (rest := [(5, 24)]) (labs := gotLabs ["malloc", "realloc"]) (lw := gotWords 1 ["malloc", "realloc"])
    (ret := 17) (ro := gotRo 1 2) (rs0 := [(reg m0 .rdi, 24), (gotAddr "malloc", 8), (gotAddr "realloc", 8)])
    hpre.rt hF hpre.off hpre.stk (entry_regs (by decide)) ?_ ?_ ?_
    (entryGot_words (rest := [(5, 24)]) (syms := ["malloc", "realloc"]) (ret := 17) (k := k) fun l hl i hi ↦ ?_)
    hpre.df
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hpre.own_out hF
    · exact own_gotV hpre.rt hF hpre.buf_got hm
    · exact own_gotV hpre.rt hF hpre.buf_got hr
  · intro r r' x x' hro hne h h'
    obtain rfl : r = 0 := by
      have hlt : r < 3 := (List.getElem?_eq_some_iff.mp h).1
      have : r + 1 ∉ [2, 3] := hro
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    obtain rfl : (reg m0 .rdi, 24) = x := Option.some.inj h
    rcases r' with _ | _ | _ | r'
    · exact absurd rfl hne
    · obtain rfl : (gotAddr "malloc", 8) = x' := Option.some.inj h'
      exact got_apart (Nat.succ_pos 23) hpre.got hm
    · obtain rfl : (gotAddr "realloc", 8) = x' := Option.some.inj h'
      exact got_apart (Nat.succ_pos 23) hpre.got hr
    · cases h'
  · intro r x hro h i hi
    obtain rfl : r = 0 := by
      have hlt : r < 3 := (List.getElem?_eq_some_iff.mp h).1
      have : r + 1 ∉ [2, 3] := hro
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    obtain rfl : (reg m0 .rdi, 24) = x := Option.some.inj h
    exact hpre.wout _ (inRange_add hi)
  · refine ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hpre.rt.2.2.2.2.1 ?_ hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hm
    · exact hr

omit [View] in
/-- The new block's bytes across writes to the function's bytes. -/
theorem Grown.leaf {F : Nat} {q : BitVec 64} {n : Nat} {σ1 : RtState} {d d' : DataMem} {W : BitVec 64 → Prop}
    (h : Grown rt σ0 L b m0 q n σ1 d) (hn : b.text.length ≤ n) (hrt : RtIn rt σ0 m0 b.In σ1 d')
    (hso : SameOutside d d' W) (hW : ∀ p, W p → ¬Out σ0 S F b.In m0 p) : Grown rt σ0 L b m0 q n σ1 d' :=
  ⟨hrt, fun i hi ↦ (hso _ fun hw ↦ hW _ hw (old_out (h.2.2.2 _ (inRange_add (by omega))))).trans (h.2.1 i hi),
    h.2.2.1, h.2.2.2⟩

omit [View] in
/-- The size a walk tested. -/
theorem size_lt {env : Env} (h2 : env.vars 2 = reg m0 .rcx)
    (h : (SBool.msb .W64 (.bin .and .W64 (.var 2) (.var 2))).eval env = false) : (reg m0 .rcx).toNat < 2 ^ 63 := by
  rw [msb_and_self] at h
  rw [← h2]
  exact Nat.lt_of_not_le (of_decide_eq_false h)

omit [View] in
/-- The size a walk tested, with its sign bit set. -/
theorem size_ge {env : Env} (h2 : env.vars 2 = reg m0 .rcx)
    (h : (SBool.msb .W64 (.bin .and .W64 (.var 2) (.var 2))).eval env = true) : 2 ^ 63 ≤ (reg m0 .rcx).toNat := by
  rw [msb_and_self] at h
  rw [← h2]
  exact of_decide_eq_true h

/-- **After the allocator, the return**: the error `1` when it failed, else `0` and the block. Both cuts after a call
have the same two leaves. -/
theorem post_done (hF : 48 ≤ S) (hpre : GrowPre rt S σ0 L b m0) {i : Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : AtF k m0 48 (Out σ0 S 48 b.In m0) NoH (mid i 0 [(.rax, .var 20)]) (PostP rt σ0 L b m0) g st (rtRel (Rl σ0 b.In)))
    (hm : Match ((mid i 0 [(.rax, .var 20)]).envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((mid i 0 [(.rax, .var 20)]).envAt k g st.data)))
    (hok : exitOk 48 (mid i 0 [(.rax, .var 20)]).toCut Sy (.var 16) [(1, 0, 24)] = true)
    (hw : ((∀ t < 8, findWrite 1 (0 + t) Sy.mem = some (.lit 1, t)) ∧
      ∀ t < 8, findWrite 1 (8 + t) Sy.mem = some (.lit 1, t)) ∨ (g 20 ≠ 0 ∧
      (∀ t < 8, findWrite 1 (0 + t) Sy.mem = some (.lit 0, t)) ∧
        ∀ t < 8, findWrite 1 (8 + t) Sy.mem = some (.var 20, t))) : Done rt S σ0 L b m0 st' := by
  obtain ⟨hdf, hn, hh, hc⟩ := hA.p
  have hwl : writesWithin Sy [(1, 0, 24)] = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  obtain ⟨h1, h2, h3, h4⟩ := exitR hpre.rt hF hA.toAt2 rfl rfl hm hpc hok (n := 24)
    (show ([(0, 0, 48)] ++ [(1, 0, 24)] : List (Nat × Nat × Nat)).all _ = true by decide +kernel)
  refine ⟨h1, h2, hm.df.trans hdf, h3, h4, ?_⟩
  rcases hw with hw | ⟨h20, hw0, hw8⟩
  · have h := wordAt_at hm (reg1 hA.toAt2 rfl) (off := 0) (v := .lit 1) (by decide) hw.1
    rw [BitVec.add_zero] at h
    exact .inl ⟨h, fun _ ↦ wordAt_at hm (reg1 hA.toAt2 rfl) (off := 8) (v := .lit 1) (by decide) hw.2⟩
  · have w0 := wordAt_at hm (reg1 hA.toAt2 rfl) (off := 0) (v := .lit 0) (by decide) hw0
    have w8 := wordAt_at hm (reg1 hA.toAt2 rfl) (off := 8) (v := .var 20) (by decide) hw8
    rw [BitVec.add_zero] at w0
    obtain ⟨σ1, hG⟩ := (hc.resolve_left h20).2
    have hgot : ∀ r ∈ [1], ∀ q n, ((mid i 0 [(.rax, .var 20)]).regions g)[r]? = some (q, n) → GotApart q n := by
      intro r hr q n hq
      rw [List.mem_singleton] at hr
      subst hr
      have h := (reg1 hA.toAt2 rfl).symm.trans hq
      rw [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hpre.got
    have hlim := fun a h ↦ lim_ok hpre.rt hF hA.toAt2 rfl rfl hgot (lim := [(1, 0, 24)]) rfl (a := a) h
    have hso := hm.sameOutside_within hA.wf hwl
    refine .inr ⟨w0, hh.trans (HoleKept.of_sameOutside hso fun p h ↦ kept_out (fun _ h ↦ h) hA.kept (hlim p h).1), hn,
      σ1, g 20, w8, h20, hG.leaf hpre.len ?_ hso fun p h ↦ (hlim p h).1⟩
    exact rtIn_leaf hpre.rt hF (fun _ h ↦ h) hA.toAt2 rfl rfl hgot hm hwl rfl hG.1

/-- **The entry's walk**: a size with its sign bit set returns the error; with no current buffer, `.LBB43_4`; else the
call of `realloc`. -/
theorem entry_step {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hlib : LibV tr rt Sr L) (hS : Sr + 48 ≤ S) (hpre : GrowPre rt S σ0 L b m0) :
    Eventually tr (fun st' ↦ Done rt S σ0 L b m0 st' ∨
      (∃ g', AtF k m0 48 (Out σ0 S 48 b.In m0) NoH mal (MalP rt σ0 b m0) g' st' (rtRel (Rl σ0 b.In))) ∨
      (∃ g', AtF k m0 48 (Out σ0 S 48 b.In m0) NoH postR (PostP rt σ0 L b m0) g' st' (rtRel (Rl σ0 b.In))) ∨ Never st')
      ⟨m0, Host.addrOf k⟩ := by
  have hF : 48 ≤ S := by omega
  have hA := entry_at (k := k) hpre hF
  have hg2 : entryG m0 48 (gotLabs ["malloc", "realloc"]) 2 = reg m0 .rcx := hA.fixed.regs .rcx
  have hg4 : entryG m0 48 (gotLabs ["malloc", "realloc"]) 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hg3 : entryG m0 48 (gotLabs ["malloc", "realloc"]) 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hrt0 : RtIn rt σ0 m0 b.In σ0 m0.dmem :=
    ⟨⟨⟨hpre.rt.2.1, hpre.rt.2.2.1, hpre.rt.2.2.2.2.1⟩, rfl, rfl⟩, fun _ h ↦ .inl h⟩
  refine walkV hp hA (cuts := [24]) (jt := jumpTable code) wEntry ⟨trivial, trivial, rfl, trivial⟩
    ⟨?_, ?_, ?_, trivial⟩
  · -- the size's sign bit: the error
    intro st' ⟨hm, hc, hpc⟩
    obtain ⟨h1, h2, h3, h4⟩ := exitR hpre.rt hF hA.toAt2 rfl rfl hm hpc (lim := [(0, 0, 48), (1, 0, 24)]) (by decide +kernel)
      (by decide +kernel)
    have hw := wordAt_at hm (reg1 hA.toAt2 rfl) (off := 0) (v := .lit 1) (by decide) (by decide +kernel)
    rw [BitVec.add_zero] at hw
    exact .done _ (.inl ⟨h1, h2, hm.df.trans hA.p, h3, h4,
      .inl ⟨hw, fun h ↦ absurd h (Nat.not_lt.mpr (size_ge hg2 hc.1))⟩⟩)
  · -- no current buffer: `.LBB43_4`
    intro st' ⟨hm, hc, hpc⟩
    have hn := size_lt hg2 hc.2.1
    have hz : b.cap = 0 := by
      have h : (Sym.var 4).eval (entry.envAt k (entryG m0 48 (gotLabs ["malloc", "realloc"])) m0) = 0#64 :=
        of_decide_eq_true (cZero_spec hc.1).symm
      rw [← hpre.cap, ← hg4]
      exact congrArg BitVec.toNat h
    have hso := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel)
    exact .done _ (.inr (.inl ⟨_, nextV (B := mal) hA hm hpc (σs := []) (lim := [(0, 0, 48)]) (by decide +kernel) rfl
      rfl (by decide +kernel) ⟨hm.df.trans hA.p, hz, hn, rtIn_leaf hpre.rt hF (fun _ h ↦ h) hA.toAt2 rfl rfl (W := [])
        (fun _ h ↦ by cases h) hm (lim := [(0, 0, 48)]) (by decide +kernel) (by decide +kernel) hrt0,
        HoleKept.of_sameOutside hso fun p h ↦ mapped_of_not_out (lim_ok hpre.rt hF hA.toAt2 rfl rfl (W := [])
          (fun _ h ↦ by cases h) (by decide +kernel) h).1⟩⟩))
  · -- `realloc`
    intro st1 ⟨hm, hc, hpc⟩
    have hn := size_lt hg2 hc.2.1
    have hnz : b.cap ≠ 0 := fun h0 ↦ by
      have h := cZero_spec hc.1
      rw [show (Sym.var 4).eval (entry.envAt k (entryG m0 48 (gotLabs ["malloc", "realloc"])) m0) = 0#64 from
        hg4.trans (BitVec.eq_of_toNat_eq (hpre.cap.trans h0))] at h
      exact absurd h (by decide)
    obtain ⟨-, hmem, hL⟩ := hpre.live.resolve_left fun h ↦ hnz h.1
    have hlim := fun a h ↦ lim_ok hpre.rt hF hA.toAt2 rfl rfl (W := []) (fun _ h ↦ by cases h)
      (lim := [(0, 0, 48)]) (by decide +kernel) (a := a) h
    have hso := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel)
    have hk1 := hA.kept.trans (hm.kept_ro hA.wf)
    have hrt1 : RtIn rt σ0 m0 b.In σ0 st1.data.dmem := rtIn_leaf hpre.rt hF (fun _ h ↦ h) hA.toAt2 rfl rfl (W := [])
      (fun _ h ↦ by cases h) hm (lim := [(0, 0, 48)]) (by decide +kernel) (by decide +kernel) hrt0
    have hd := rsp_leaf hA.toAt2 rfl hm rfl
    have hrdi : reg st1.data .rdi = b.ptr := (hm.regs .rdi (.var 3) rfl).trans (hg3.trans hpre.ptr)
    have hrsi : reg st1.data .rsi = reg m0 .rcx := (hm.regs .rsi (.var 2) rfl).trans hg2
    have hRt := rtPre_callee hpre.rt hS hpre.off hd hk1 hrt1
    have hbuf : ∀ p, b.In p → st1.data.dmem.get? p = m0.dmem.get? p := fun p hp ↦
      hso p fun h ↦ (hlim p h).1 (old_out (.inr (.inr hp)))
    refine Eventually.monoR (callV (B := postR) (fun _ h ↦ h) hA rfl hm hpc (.of (hlib.realloc σ0 b.cap)) ?_ rfl (σs := [])
      (res := [(.rax, 20)]) (resM := []) (lim := [(0, 0, 48)]) (clim := []) (by decide +kernel) rfl rfl
      (by decide +kernel) (P' := PostP rt σ0 L b m0) (fun d2 hq ↦ ?_) fun d2 hq ↦ ?_)
      fun st2 h ↦ .inr (.inr (h.imp_left fun h ↦ ⟨_, h⟩))
    · refine ⟨⟨hRt, by rw [hrdi]; exact hmem, ?_, ?_, ?_, by rw [hrsi]; exact hpre.pos, hm.df.trans hA.p⟩, ?_,
        fun p hs ↦ hpre.stk p (ProverAsm.Bus.X64.LayoutTables.rtPre_callee_stack hpre.rt hS hd hs).1,
        fun p hp ↦ hpre.fr p (.inl hp), fun p hp ↦ hpre.fr p (.inr (.inr (by rw [hrdi] at hp; exact hp)))⟩
      · rw [hrdi]
        exact fun i hi ↦ hm.kept_ro hA.wf _ ((hpre.rt.2.2.1.2.2 _ hmem).1 i hi)
      · rw [hrdi]
        exact (hpre.rt.2.2.1.2.2 _ hmem).2.1
      · rw [hrdi]
        exact fun i hi hs ↦ hpre.off _ (inRange_add hi)
          (ProverAsm.Bus.X64.LayoutTables.rtPre_callee_stack hpre.rt hS hd hs).1
      · rw [hrdi, hpre.blk, SBuf.blk, ite_eq_right hnz]
        rfl
    · -- its footprint
      obtain ⟨⟨σ1, hcase, -⟩, -⟩ := hq
      have hpost : RtPostFree rt Sr σ0 σ1 (InRange (reg st1.data .rdi) b.cap) st1.data d2 := by
        rcases hcase with ⟨-, h, -⟩ | ⟨-, h, -⟩
        · exact ⟨⟨h.1.1, fun p hp ↦ h.1.2 p fun h ↦ hp (h.imp_right False.elim)⟩, h.2.1, h.2.2.1, h.2.2.2.1.mono fun p h ↦ h.imp_right fun h ↦ h.imp_right fun h ↦
            h.imp_left False.elim, fun p hp ↦ (h.2.2.2.2.1 p hp).imp_right fun h ↦ h.imp_right False.elim, h.2.2.2.2.2⟩
        · exact h
      refine ⟨hpost.1.1, fun p hp ↦ hpost.1.2 p fun h ↦ hp (h.imp_right fun h ↦ .inr (by rw [hrdi] at h; exact h)),
        hpost.2.2.2.1.mono fun p h ↦ .inr ?_⟩
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl (ProverAsm.Bus.X64.LayoutTables.rtPre_callee_scratch hpre.rt hS hd h).1)
      · rw [hrdi] at h
        exact .inr (.inr (.inl h))
      · exact old_out (old_of_none hk1 h)
    · -- its result
      obtain ⟨⟨σ1, hcase, hhk⟩, hdf2⟩ := hq
      refine ⟨hdf2, hn, (HoleKept.of_sameOutside hso fun p h ↦ mapped_of_not_out (hlim p h).1).trans hhk, ?_⟩
      show reg d2 .rax = 0 ∨ reg d2 .rax ≠ 0 ∧ _
      rcases hcase with ⟨h0, -⟩ | ⟨h0, hpost, hH, -, hby, hlv⟩
      · exact .inl h0
      rw [hrsi] at hH hby hlv
      rw [hrdi] at hH hby hlv hpost
      have hown : ∀ p, σ1.own p → σ0.own p ∨ Unm m0 p ∨ b.In p := fun p hp ↦
        old_step hk1 (hpost.2.2.2.2.1 p hp)
      refine .inr ⟨h0, σ1, ⟨⟨hpost.rtAt, hpost.threads⟩, hown⟩, fun i hi ↦ ?_, ?_, fun p hp ↦ ?_⟩
      · have hi1 : i < min b.cap (reg m0 .rcx).toNat := Nat.lt_min.mpr ⟨by have := hpre.le; omega,
          by have := hpre.len; omega⟩
        show d2.dmem.get? (reg d2 .rax + BitVec.ofNat 64 i) = _
        rw [hby i (by simpa [NativeRustcX64.bytesOf] using hi1)]
        simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
        rw [hbuf _ (inRange_add (by omega)), hpre.bytes i hi, Option.getD_some]
      · show σ1.live = (reg d2 .rax, (reg m0 .rcx).toNat) :: L
        rw [hlv, hL]
      · obtain ⟨i, hi, rfl⟩ := InRange.offset hp
        exact old_step hk1 (hH.2.2 i hi).1

/-- **`.LBB43_4`**: the call of `malloc`; the size is not `0`. -/
theorem mal_step {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hlib : LibV tr rt Sr L) (hS : Sr + 48 ≤ S) (hpre : GrowPre rt S σ0 L b m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k m0 48 (Out σ0 S 48 b.In m0) NoH mal (MalP rt σ0 b m0) g st (rtRel (Rl σ0 b.In))) :
    Eventually tr (fun st' ↦
      (∃ g', AtF k m0 48 (Out σ0 S 48 b.In m0) NoH postM (PostP rt σ0 L b m0) g' st' (rtRel (Rl σ0 b.In))) ∨ Never st') st := by
  have hF : 48 ≤ S := by omega
  have hg2 : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  obtain ⟨hdf, hz, hn, hrt0, hh0⟩ := hA.p
  have hpos := hpre.pos
  have htx : b.text = [] := List.eq_nil_of_length_eq_zero (by have := hpre.le; omega)
  refine walkV hp hA (cuts := []) (jt := jumpTable code) wMal ⟨trivial, rfl, trivial⟩ ⟨?_, ?_, trivial⟩
  · -- size `0`: excluded
    intro st' ⟨hm, hc, hpc⟩
    have h : (Sym.var 2).eval (mal.envAt k g st.data) = 0#64 := of_decide_eq_true (cZero_spec hc.1).symm
    rw [show (Sym.var 2).eval (mal.envAt k g st.data) = reg m0 .rcx from hg2] at h
    rw [h] at hpos
    exact absurd hpos (by decide)
  · intro st1 ⟨hm, hc, hpc⟩
    have hlim := fun a h ↦ lim_ok hpre.rt hF hA.toAt2 rfl rfl (W := []) (fun _ h ↦ by cases h)
      (lim := [(0, 0, 48)]) (by decide +kernel) (a := a) h
    have hso := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel)
    have hk1 := hA.kept.trans (hm.kept_ro hA.wf)
    have hrt1 : RtIn rt σ0 m0 b.In σ0 st1.data.dmem := rtIn_leaf hpre.rt hF (fun _ h ↦ h) hA.toAt2 rfl rfl (W := [])
      (fun _ h ↦ by cases h) hm (lim := [(0, 0, 48)]) (by decide +kernel) (by decide +kernel) hrt0
    have hd := rsp_leaf hA.toAt2 rfl hm rfl
    have hrdi : reg st1.data .rdi = reg m0 .rcx := (hm.regs .rdi (.var 2) rfl).trans hg2
    refine Eventually.monoR (callV (B := postM) (fun _ h ↦ h) hA rfl hm hpc (.of (hlib.malloc σ0))
      ⟨⟨rtPre_callee hpre.rt hS hpre.off hd hk1 hrt1, by rw [hrdi]; exact hpos, hm.df.trans hdf⟩,
        (hpre.live.resolve_right fun h ↦ h.1 hz).2.symm,
        fun p hs ↦ hpre.stk p (ProverAsm.Bus.X64.LayoutTables.rtPre_callee_stack hpre.rt hS hd hs).1,
        fun p hp ↦ hpre.fr p (.inl hp)⟩ rfl (σs := [])
      (res := [(.rax, 20)]) (resM := []) (lim := [(0, 0, 48)]) (clim := []) (by decide +kernel) rfl rfl
      (by decide +kernel) (P' := PostP rt σ0 L b m0) (fun d2 hq ↦ ?_) fun d2 hq ↦ ?_)
      fun st2 h ↦ h.imp_left fun h ↦ ⟨_, h⟩
    · obtain ⟨⟨σ1, hpost, -⟩, -⟩ := hq
      refine ⟨hpost.1.1, fun p hp ↦ hpost.1.2 p fun h ↦ hp (.inl (h.resolve_right id)),
        hpost.2.2.2.1.mono fun p h ↦ .inr ?_⟩
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl (ProverAsm.Bus.X64.LayoutTables.rtPre_callee_scratch hpre.rt hS hd h).1)
      · exact h.elim
      · exact old_out (old_of_none hk1 h)
    · obtain ⟨⟨σ1, hpost, hcase, hhk⟩, hdf2⟩ := hq
      refine ⟨hdf2, hn, (hh0.trans (HoleKept.of_sameOutside hso fun p h ↦
        kept_out (fun _ h ↦ h) hA.kept (hlim p h).1)).trans hhk, ?_⟩
      show reg d2 .rax = 0 ∨ reg d2 .rax ≠ 0 ∧ _
      rcases hcase with ⟨h0, -⟩ | ⟨h0, hH, -, hlv⟩
      · exact .inl h0
      rw [hrdi] at hH hlv
      refine .inr ⟨h0, σ1, ⟨⟨hpost.rtAt, hpost.threads⟩, fun p hp ↦ ?_⟩, ?_, ?_, fun p hp ↦ ?_⟩
      · rcases hpost.2.2.2.2.1 p hp with h | h | h
        · exact .inl h
        · exact old_of_none hk1 h
        · exact h.elim
      · rw [htx]
        exact fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      · show σ1.live = (reg d2 .rax, (reg m0 .rcx).toNat) :: L
        rw [hlv, (hpre.live.resolve_right fun h ↦ h.1 hz).2]
      · obtain ⟨i, hi, rfl⟩ := InRange.offset hp
        rcases (hH.2.2 i hi).1 with h | h | h
        · exact .inl h
        · exact old_of_none hk1 h
        · exact h.elim

/-- The two leaves after the allocator. -/
theorem post_step {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hF : 48 ≤ S) (hpre : GrowPre rt S σ0 L b m0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtF k m0 48 (Out σ0 S 48 b.In m0) NoH postR (PostP rt σ0 L b m0) g st (rtRel (Rl σ0 b.In)) ∨
      AtF k m0 48 (Out σ0 S 48 b.In m0) NoH postM (PostP rt σ0 L b m0) g st (rtRel (Rl σ0 b.In))) :
    Eventually tr (Done rt S σ0 L b m0) st := by
  have hne : ∀ {env : Env}, env.vars 20 = g 20 →
      (SBool.not (cZero (.var 20))).eval env = true → g 20 ≠ 0 := fun hv h ↦ by
    simp only [SBool.eval, Bool.not_eq_true'] at h
    rw [← hv]
    exact of_decide_eq_false (cZero_spec h).symm
  rcases hA with hA | hA
  · refine walkV hp hA (cuts := []) (jt := jumpTable code) wPostR ⟨trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
    · exact .done _ (post_done hF hpre hA hm hpc (by decide +kernel)
        (.inr ⟨hne rfl hc.1, by decide +kernel, by decide +kernel⟩))
    · exact .done _ (post_done hF hpre hA hm hpc (by decide +kernel) (.inl ⟨by decide +kernel, by decide +kernel⟩))
  · refine walkV hp hA (cuts := []) (jt := jumpTable code) wPostM ⟨trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
    · exact .done _ (post_done hF hpre hA hm hpc (by decide +kernel)
        (.inr ⟨hne rfl hc.1, by decide +kernel, by decide +kernel⟩))
    · exact .done _ (post_done hF hpre hA hm hpc (by decide +kernel) (.inl ⟨by decide +kernel, by decide +kernel⟩))

/-- **`finish_growB7_` meets its contract**, given the allocator's with 48 bytes less of stack. -/
theorem grow_spec {tr : Steps} [TakesV tr]
    (hp : NativeRustcX64.Placed code k) (hlib : LibV tr rt Sr L) (hS : Sr + 48 ≤ S) :
    SpecOr tr Never (Kraken.label! growSym) (GrowPre rt S σ0 L b) (GrowPost rt S σ0 L b) := by
  intro m0 hpre
  have hF : 48 ≤ S := by omega
  rw [show Kraken.label! growSym = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bindR (entry_step hp hlib hS hpre) fun st h ↦ ?_
  rcases h with h | ⟨g, h⟩ | ⟨g, h⟩ | h
  · exact .done _ (.inl h)
  · refine Eventually.bindR (mal_step hp hlib hS hpre h) fun st' h' ↦ ?_
    rcases h' with ⟨g', h'⟩ | h'
    · exact Eventually.monoR (post_step hp hF hpre (.inr h')) fun _ ↦ .inl
    · exact .done _ (.inr h')
  · exact Eventually.monoR (post_step hp hF hpre (.inl h)) fun _ ↦ .inl
  · exact .done _ (.inr h)

end

end

#guard_axioms grow_spec

end ProverAsm.Runtime.X64.Fmt.Grow
