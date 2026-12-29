module

public import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
public import ProverAsm.Bus.X64.LayoutTables.Leaf

/-!
# `pair`: the function's bytes and `grow_one`'s call

The function's own bytes (`Mine`) are the frame, the `Flushes` and the moved `Vec`s (`fixedRs`, the
regions every cut has): data memory at the entry and not outer memory, so neither the runtime's nor in
a buffer's block. A callee entered at the frame's base has its stack below the frame, in the outer
memory (`callee_out`), and the runtime's precondition (`callee_rtPre`). `grow_one`'s precondition on
a `Vec` of the `Flushes` (`grow_pre`), and its call as a `CallEff` (`callEff_grow`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Pair

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- A test of `cmp` with `jne`: the branch is not taken when the two values are equal. -/
theorem eq_cond [Kraken.Labels] {env : Env} {x y : Sym} {b : Bool}
    (h : (SBool.cmp .eq .W64 x y).not.eval env = b) : b = false ↔ x.eval env = y.eval env := by
  rw [← h]
  simp [SBool.eval, CmpOp.apply, low]

/-- The regions every cut has: the frame (56 bytes from 48 below the entry's RSP), the `Flushes` (RDI),
the moved `Vec`s (RSI, RDX). -/
def fixedRs : List (Nat × Nat) := [(17, 56), (5, 48), (4, 24), (3, 24)]

section
variable {σ0 : RtState} {bP bL : Buf} {S : Nat} {m0 : MachineData} {a : BitVec 64}

/-! ## The function's bytes -/

theorem Mine.not_x (h : Mine σ0 bP bL S m0 a) : ¬(σX σ0 bP bL).own a := fun hx => h.2 (.inl hx)

theorem Mine.not_unm (h : Mine σ0 bP bL S m0 a) : ¬Unm m0 a := fun hu => by
  have := h.1
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

theorem Mine.not_hp (h : Mine σ0 bP bL S m0 a) {g : Nat → BitVec 64} : ¬Hp σ0 bP bL m0 g a :=
  fun h' => h'.elim h.not_x h.not_unm

theorem Mine.not_own [Kraken.Labels] {rt : Runtime} {σ : RtState} {d : MachineData}
    (h : Mine σ0 bP bL S m0 a) (hrt : RtOk rt (σX σ0 bP bL) m0 σ d) : ¬σ.own a :=
  fun ho => (hrt.2 a ho).elim h.not_x h.not_unm

/-- A byte of a buffer's block is `σX`'s or was not data memory at the entry, not the runtime's, and
the block live. -/
theorem BufOk.blk {σ : RtState} {d : MachineData} {b : Buf} {xs : List UInt8}
    (h : BufOk σ0 bP bL m0 σ d b xs) {i : Nat} (hi : i < 24 * b.cap) :
    ((σX σ0 bP bL).own (b.ptr + BitVec.ofNat 64 i) ∨ Unm m0 (b.ptr + BitVec.ofNat 64 i)) ∧
      ¬σ.own (b.ptr + BitVec.ofNat 64 i) ∧ (b.ptr, 24 * b.cap) ∈ σ.live ∧
      InRange b.ptr (24 * b.cap) (b.ptr + BitVec.ofNat 64 i) ∧ b.ptr.toNat + 24 * b.cap ≤ 2 ^ 64 ∧
      (d.dmem.get? (b.ptr + BitVec.ofNat 64 i)).isSome := by
  have hb : (b.ptr, 24 * b.cap) ∈ b.block 24 := by unfold Buf.block; simp [show b.cap ≠ 0 by omega]
  obtain ⟨hl, hn⟩ := h.2.2.2.2.1 _ hb
  have hnw : b.ptr.toNat + 24 * b.cap ≤ 2 ^ 64 := hn.2.1
  have hin : InRange b.ptr (24 * b.cap) (b.ptr + BitVec.ofNat 64 i) := by
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega
  exact ⟨(newBlk_byte hn hin).1, (newBlk_byte hn hin).2, hl, hin, hnw, hn.1 i hi⟩

/-- A byte of a buffer is `σX`'s or was not data memory at the entry, and is not the runtime's. -/
theorem BufOk.byte {σ : RtState} {d : MachineData} {b : Buf} {xs : List UInt8}
    (h : BufOk σ0 bP bL m0 σ d b xs) {i : Nat} (hi : i < xs.length) :
    ((σX σ0 bP bL).own (b.ptr + BitVec.ofNat 64 i) ∨ Unm m0 (b.ptr + BitVec.ofNat 64 i)) ∧
      ¬σ.own (b.ptr + BitVec.ofNat 64 i) :=
  have := h.blk (i := i) (by have := h.2.2.2.1; omega)
  ⟨this.1, this.2.1⟩

/-! ## Lists of blocks -/

/-- An element of a list less the elements `ys`, which it holds at most once each. -/
theorem mem_foldl_erase {R : BitVec 64 × Nat → BitVec 64 × Nat → Prop} :
    ∀ {ys l : List (BitVec 64 × Nat)}, l.Pairwise R → (∀ y ∈ ys, ¬R y y) → ∀ {x},
      x ∈ ys.foldl List.erase l ↔ x ∈ l ∧ x ∉ ys
  | [], l, _, _, x => by simp
  | y :: ys, l, hl, hy, x => by
    rw [List.foldl_cons, mem_foldl_erase (hl.erase y) fun z hz => hy z (List.mem_cons_of_mem _ hz),
      mem_erase_iff hl (hy y List.mem_cons_self)]
    simp only [List.mem_cons, not_or]
    tauto

end

section
variable [Host] {rt : Runtime} {S Sg : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat}
  {m0 : MachineData}

/-- The heap across writes that keep data memory and touch neither `σX`'s memory, nor memory that was
not data memory at the entry, nor the runtime's GOT slots. -/
theorem Heap.frame' {cP cL : Buf} {xP xL : List UInt8} {d d' : MachineData}
    (h : Heap rt σ0 bP bL m0 cP cL xP xL d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ a, R a → ¬(σX σ0 bP bL).own a ∧ ¬Unm m0 a)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬R (gotAddr l + BitVec.ofNat 64 i)) :
    Heap rt σ0 bP bL m0 cP cL xP xL d' := by
  obtain ⟨σ, -, -, hP, hL⟩ := id h
  refine h.frame hs hk hR hg (fun i hi hr => ?_) (fun i hi hr => ?_)
  · exact (hP.byte hi).1.elim (hR _ hr).1 (hR _ hr).2
  · exact (hL.byte hi).1.elim (hR _ hr).1 (hR _ hr).2

/-! ## Words -/

omit [Host] in
/-- Bytes of `usize`s end to end are data memory. -/
theorem usize_mapped {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : Mapped d a 8 :=
  fun i hi => by
    rw [bytes_of_usizeAt h i hi]
    rfl

omit [Host] in
/-- A little-endian number of bytes. -/
theorem wordOf_eq_ofBytes (d : DataMem) (a : BitVec 64) (n : Nat) :
    wordOf d a n = Nat.ofBytes ((List.range n).map fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold wordOf at ih ⊢
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih, List.map_singleton,
      List.map_singleton, List.sum_singleton, natOfBytes_append_single, List.length_map, List.length_range,
      Nat.mul_comm]

omit [Host] in
/-- A `usize` is a word of 8 bytes. -/
theorem wordAt_of_usizeAt {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : WordAt d a 8 n := by
  refine ⟨usize_mapped h, ?_⟩
  have hb := bytes_of_usizeAt h
  rw [wordOf_eq_ofBytes, List.map_congr_left (g := fun i => byteOf (BitVec.ofNat 64 n) (0 + i)) fun i hi => by
    rw [hb i (List.mem_range.mp hi), Nat.zero_add]; rfl]
  have := ofBytes_byteOf (BitVec.ofNat 64 n) 0 8
  rw [ofBytes_natCast] at this
  have h2 := Int.ofNat_inj.mp this
  rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1]
  simpa using h.1

omit [Host] in
/-- A word of 8 bytes is the machine's word. -/
theorem word_of_wordAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) (hv : v < 2 ^ 64) :
    word d a = BitVec.ofNat 64 v :=
  word_of_bytes fun i hi => by
    rw [WordAt.byte h hi, byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
      show 256 ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]

/-! ## Cuts' regions -/

omit [Host] in
/-- A cut's regions all among `fixedRs`. -/
theorem rs_fixed {c : Cut2} (h : c.rs.all (fun q => fixedRs.contains q) = true) {r : Nat} {q : Nat × Nat}
    (hq : c.rs[r]? = some q) : q ∈ fixedRs := by
  simpa using List.all_eq_true.mp h q (List.mem_of_getElem? hq)

omit [Host] in
set_option linter.deprecated false in
/-- A cut's first `p` regions among `fixedRs`. -/
theorem rs_take_fixed {c : Cut2} {p : Nat} (h : (c.rs.take p).all (fun q => fixedRs.contains q) = true) {r : Nat}
    (hr : r < p) {q : Nat × Nat} (hq : c.rs[r]? = some q) : q ∈ fixedRs := by
  have : (c.rs.take p)[r]? = some q := by rw [List.getElem?_take, if_pos hr]; exact hq
  simpa using List.all_eq_true.mp h q (List.mem_of_getElem? this)

/-- Ranges on the frame or the `Flushes`, each within its region. -/
def LimW (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (c.rs[q.1]? == some (17, 56) || c.rs[q.1]? == some (5, 48)) &&
    decide (q.2.2 ≤ sizeAt c.toCut q.1)

/-! ## The frame and the arguments -/

/-- **The frame is the function's**: its 56 bytes from 48 below the entry's RSP. -/
theorem frame_mine (hpre : PairPre rt S σ0 bP bL lP lL m0) (hS : 48 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 48 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    Mine σ0 bP bL S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hsr : scratchRet m0 S a := by
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  obtain ⟨hm, hx⟩ := stack_not_x hpre hsr
  refine ⟨hm, fun h => h.elim hx fun h => ?_⟩
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
  omega

omit [Host] in
theorem Mapped.append {d : DataMem} {a : BitVec 64} {n n' : Nat} (h1 : Mapped d a n)
    (h2 : Mapped d (a + BitVec.ofNat 64 n) n') : Mapped d a (n + n') := fun i hi => by
  by_cases hin : i < n
  · exact h1 i hin
  · have := h2 (i - n) (by omega)
    rwa [addr_add, show n + (i - n) = i by omega] at this

omit [Host] in
/-- A `Vec`'s header is data memory. -/
theorem vecHdr_mapped {d : DataMem} {a : BitVec 64} {b : Buf} {l : Nat} (h : VecHdrAt d a b l) :
    Mapped d a 24 := by
  obtain ⟨h0, h8, h16, -⟩ := h
  have h16' := usize_mapped h16
  have h8' := usize_mapped h8
  exact (Mapped.append (n := 8) (n' := 16) (usize_mapped h0) (Mapped.append (n := 8) (n' := 8) h8'
    (by rw [addr_add]; exact h16')))

/-- The `Flushes` and the moved `Vec`s at the entry: data memory, not wrapping, apart from the stack
and from the old blocks, none of it the runtime's. -/
theorem arg_facts (hpre : PairPre rt S σ0 bP bL lP lL m0) {r : BitVec 64 × Nat}
    (hr : r ∈ [(reg m0 .rdi, 48), (reg m0 .rsi, 24), (reg m0 .rdx, 24)]) :
    Mapped m0.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ Apart r.1 r.2 (stackRegion m0 S).1 (stackRegion m0 S).2 ∧
      (∀ x ∈ old bP bL, Apart r.1 r.2 x.1 x.2) ∧ ∀ i < r.2, ¬σ0.own (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, hvP, hvL, -, -, -, hmS, hmD, ⟨hnw, hpw⟩, hno, -⟩ := hpre
  have hown : ∀ i < r.2, ¬σ0.own (r.1 + BitVec.ofNat 64 i) := fun i hi =>
    hno _ ⟨r, hr, by
      have := hnw r (by simp only [List.mem_cons] at hr ⊢; tauto)
      unfold NoWrap at this
      rw [inRange_iff this, toNat_add_ofNat _ _ (by omega)]
      omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [List.pairwise_cons, List.mem_cons] at hpw
  obtain ⟨hA, ⟨hB, ⟨hC, -⟩⟩⟩ := hpw
  rcases hr with rfl | rfl | rfl
  · refine ⟨?_, hnw _ (by simp), hA _ (.inr (.inr (.inl rfl))), fun x hx => hA x (.inr (.inr (.inr hx))),
      hown⟩
    have := Mapped.append (n := 24) (n' := 24) (vecHdr_mapped hvP) (vecHdr_mapped hvL)
    exact this
  · exact ⟨hmS, hnw _ (by simp), hB _ (.inr (.inl rfl)), fun x hx => hB x (.inr (.inr hx)), hown⟩
  · exact ⟨hmD, hnw _ (by simp), hC _ (.inl rfl), fun x hx => hC x (.inr hx), hown⟩

/-- **The `Flushes` and the moved `Vec`s are the function's.** -/
theorem arg_mine (hpre : PairPre rt S σ0 bP bL lP lL m0) {r : BitVec 64 × Nat}
    (hr : r ∈ [(reg m0 .rdi, 48), (reg m0 .rsi, 24), (reg m0 .rdx, 24)]) {i : Nat} (hi : i < r.2) :
    Mine σ0 bP bL S m0 (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hm, hnw, hst, hold, hown⟩ := arg_facts hpre hr
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold NoWrap at hnw
  have hr1 : (r.1 + BitVec.ofNat 64 i).toNat = r.1.toNat + i := toNat_add_ofNat _ _ (by omega)
  refine ⟨hm i hi, fun h => ?_⟩
  rcases h with (h | h) | h
  · exact hown i hi h
  · exact not_in_regions (r := r) (fun x hx => ⟨(old_live hpre hx).2.2.1, hold x hx⟩) hnw hi h
  · unfold Apart stackRegion at hst
    simp only at hst
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, hr1] at h
    rw [rsp_sub hS0] at hst
    omega

/-- **The regions every cut has are the function's**, at ghosts fixed from the entry. -/
theorem fixed_mine (hpre : PairPre rt S σ0 bP bL lP lL m0) (hS : 48 ≤ S) {g : Nat → BitVec 64}
    (hfx : Fixed m0 48 g) {q : Nat × Nat} (hq : q ∈ fixedRs) {i : Nat} (hi : i < q.2) :
    Mine σ0 bP bL S m0 (g q.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  simp only [fixedRs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := by rw [← hfx.base, BitVec.add_sub_cancel]
    have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
    have hb : (g 17 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 48 + i := by
      rw [h17, toNat_add_ofNat _ _ (by simp only at hi; omega), h48]
    exact frame_mine hpre hS (by rw [hb]; omega) (by simp only at hi; rw [hb]; omega)
  · rw [show g 5 = reg m0 .rdi from hfx.regs .rdi]
    exact arg_mine (r := (reg m0 .rdi, 48)) hpre (by simp) hi
  · rw [show g 4 = reg m0 .rsi from hfx.regs .rsi]
    exact arg_mine (r := (reg m0 .rsi, 24)) hpre (by simp) hi
  · rw [show g 3 = reg m0 .rdx from hfx.regs .rdx]
    exact arg_mine (r := (reg m0 .rdx, 24)) hpre (by simp) hi

/-- A region of a cut that is one of `fixedRs` is the function's, and not wrapping. -/
theorem region_mine (hpre : PairPre rt S σ0 bP bL lP lL m0) (hS : 48 ≤ S) {k : Nat} {c : Cut2}
    {g : Nat → BitVec 64} (hfx : Fixed m0 48 g) {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (c.envAt k g d).regions[r]? = some (b, n)) (hq : ∀ q, c.rs[r]? = some q → q ∈ fixedRs) {i : Nat}
    (hi : i < n) : Mine σ0 bP bL S m0 (b + BitVec.ofNat 64 i) := by
  have hr' : (c.regions g)[r]? = some (b, n) := hr
  rw [Cut.regions_get] at hr'
  obtain ⟨q, hq', he⟩ := Option.map_eq_some_iff.mp hr'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact fixed_mine hpre hS hfx (hq q hq') hi

/-- **A byte of a range on the frame or the `Flushes`** is the function's and no GOT slot's. -/
theorem limW_ok (hpre : PairPre rt S σ0 bP bL lP lL m0) (hS : 48 ≤ S) {k : Nat} {c : Cut2}
    {g : Nat → BitVec 64} (hfx : Fixed m0 48 g) {d : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : LimW c lim = true) {a : BitVec 64} (h : InLim (c.envAt k g d) lim a) :
    Mine σ0 bP bL S m0 a ∧ ∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hle := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rw [sizeAt_of hb'] at hle
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  have hmine := region_mine hpre hS hfx hb (fun p hp => by
    rcases hle.1 with h | h <;> rw [h] at hp <;> cases hp <;> simp [fixedRs]) hi
  refine ⟨hmine, fun l hl t ht he => ?_⟩
  rw [Cut.regions_get] at hb'
  rcases hle.1 with h | h <;> rw [h] at hb' <;> simp only [Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at hb' <;> obtain ⟨rfl, rfl⟩ := hb'
  · have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := by rw [← hfx.base, BitVec.add_sub_cancel]
    have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
    refine hpre.1.2.2.2.2.2 l hl t ht ?_
    rw [← he]
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, h17, toNat_add_ofNat _ _ (by omega), h48]
    omega
  · refine hpre.2.2.2.2.2.2.2.2.2.2.2 l hl t ht ?_
    rw [← he, show g 5 = reg m0 .rdi from hfx.regs .rdi]
    unfold InRange
    rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
    exact hi

/-- **The heap across a leaf** whose writes are on the frame and the `Flushes`. -/
theorem heap_leaf (hpre : PairPre rt S σ0 bP bL lP lL m0) (hS : 48 ≤ S) {k : Nat} {c : Cut2}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 48 (Out σ0 bP bL S m0) H c P g st rel)
    {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : LimW c lim = true) {cP cL : Buf} {xP xL : List UInt8}
    (h : Heap rt σ0 bP bL m0 cP cL xP xL st.data) : Heap rt σ0 bP bL m0 cP cL xP xL st'.data :=
  h.frame' (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf)
    (fun _ ha => ⟨(limW_ok hpre hS hA.fixed hl ha).1.not_x, (limW_ok hpre hS hA.fixed hl ha).1.not_unm⟩)
    (fun l hl' t ht ha => (limW_ok hpre hS hA.fixed hl ha).2 l hl' t ht rfl)

/-! ## A callee's stack -/

/-- A callee's scratch stack, entered at the frame's base with `Sg` bytes: outer memory, on the
entry's stack. -/
theorem callee_out (hpre : PairPre rt S σ0 bP bL lP lL m0) (hSg : Sg + 48 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48) {a : BitVec 64} (ha : scratch d Sg a) :
    Out σ0 bP bL S m0 a ∧ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sg).toNat = (rspOf m0).toNat - 48 - Sg :=
    by rw [rsp_sub (by omega), h48]
  rw [inRange_iff (by omega), h3] at ha
  refine ⟨.inr ?_, ?_⟩
  · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  · unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega

/-- A callee's stack and return address, entered at the frame's base: on the entry's stack. -/
theorem callee_stack (hpre : PairPre rt S σ0 bP bL lP lL m0) (hSg : Sg + 48 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48) {a : BitVec 64} (ha : scratchRet d Sg a) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sg).toNat = (rspOf m0).toNat - 48 - Sg :=
    by rw [rsp_sub (by omega), h48]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **A callee's stack is there**, entered at the frame's base. -/
theorem callee_stackOk (hpre : PairPre rt S σ0 bP bL lP lL m0) (hSg : Sg + 48 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48) (hk : KeptRel (rtRel (σX σ0 bP bL).own) m0.dmem d.dmem) :
        StackOk d Sg := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  refine ⟨by rw [hd, h48]; omega, by rw [hd, h48]; omega, fun i hi => ?_⟩
  have hsr : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 48 - Sg + i)) := by
    unfold scratchRet InRange
    have hcan : ∀ x y : BitVec 64, x + y - x = y := fun x y => by bv_omega
    rw [hcan, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hn := stack_not_x hpre hsr
  have := hk.getRt hn.2 hn.1
  have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 48 - Sg + i) =
      rspOf d - BitVec.ofNat 64 Sg + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [hd, toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
      toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), h48]; omega), rsp_sub (by omega), h48]
    omega
  rwa [he] at this

/-- A byte of a callee's stack is data memory at the entry and not `σX`'s. -/
theorem callee_byte (hpre : PairPre rt S σ0 bP bL lP lL m0) (hSg : Sg + 48 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48) {a : BitVec 64} (ha : scratchRet d Sg a) :
    (m0.dmem.get? a).isSome ∧ ¬(σX σ0 bP bL).own a :=
  stack_not_x hpre (callee_stack hpre hSg hd ha)

/-- **A callee's runtime precondition**, entered at the frame's base. -/
theorem callee_rtPre (hpre : PairPre rt S σ0 bP bL lP lL m0) (hSg : Sg + 48 ≤ S) {σ : RtState}
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48)
        (hk : KeptRel (rtRel (σX σ0 bP bL).own) m0.dmem d.dmem)
    (hrt : RtOk rt (σX σ0 bP bL) m0 σ d) : RtPre rt Sg σ d := by
  refine ⟨callee_stackOk hpre hSg hd hk, hrt.1.1, hrt.1.2.1, fun a ha ho => ?_, hrt.1.2.2,
    fun l hl i hi h => hpre.1.2.2.2.2.2 l hl i hi (callee_stack hpre hSg hd h)⟩
  obtain ⟨hm, hn⟩ := callee_byte hpre hSg hd ha
  rcases hrt.2 a ho with h | h
  · exact hn h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-! ## `grow_one` -/

omit [Host] in
/-- A block handed out of `σX`'s memory or unmapped memory is apart from bytes of data memory at the
entry none of them `σX`'s. -/
theorem apart_blk {σ : RtState} {d : MachineData} {x : BitVec 64 × Nat} (hx : 0 < x.2)
    (hb : NewBlk (σX σ0 bP bL) m0 σ d x.1 x.2) {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (he : ∀ i < n, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬(σX σ0 bP bL).own (b + BitVec.ofNat 64 i)) :
    Apart b n x.1 x.2 := by
  have := apart_of_new hx (fun i hi => (hb.2.2 i hi).1) hn he
  unfold Apart at this ⊢
  omega

/-- The `Flushes`' bytes from offset `o` on are the function's. -/
theorem flushes_mine (hpre : PairPre rt S σ0 bP bL lP lL m0) {o j : Nat} (hj : o + j < 48) :
    Mine σ0 bP bL S m0 (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  rw [addr_add]
  exact arg_mine (r := (reg m0 .rdi, 48)) hpre (by simp) hj

/-- **`grow_one`'s precondition** on the `Vec` at offset `o` of the `Flushes`, its buffer `c`, entered at
the frame's base. -/
theorem grow_pre (hpre : PairPre rt S σ0 bP bL lP lL m0) (hSg : Sg + 48 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48) (hk : KeptRel (rtRel (σX σ0 bP bL).own) m0.dmem d.dmem)
        (hdf : d.df = false)
    {σ : RtState} (hrt : RtOk rt (σX σ0 bP bL) m0 σ d) {o : Nat} (ho : o + 16 ≤ 48)
    (hrdi : reg d .rdi = reg m0 .rdi + BitVec.ofNat 64 o) {c : Buf} {xs : List UInt8}
    (hc : BufOk σ0 bP bL m0 σ d c xs)
    (hraw : Statement.RawVec.RawVecAt d.dmem (reg d .rdi) ⟨BitVec.ofNat 64 c.cap, c.ptr⟩) :
    Statement.RawVec.GrowOnePreFor 24 rt Sg σ ⟨BitVec.ofNat 64 c.cap, c.ptr⟩ d := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  obtain ⟨-, hnwF, hstF, -, -⟩ := arg_facts (r := (reg m0 .rdi, 48)) hpre (by simp)
  replace hnwF : (reg m0 .rdi).toNat + 48 ≤ 2 ^ 64 := hnwF
  replace hstF : (reg m0 .rdi).toNat + 48 ≤ (rspOf m0 - BitVec.ofNat 64 S).toNat ∨
      (rspOf m0 - BitVec.ofNat 64 S).toNat + (S + 8) ≤ (reg m0 .rdi).toNat := hstF
  rw [rsp_sub hS0] at hstF
  have hcn : c.cap < 2 ^ 64 := by have := hc.1; omega
  have hcap : (BitVec.ofNat 64 c.cap).toNat = c.cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcn]
  have hblk := hdr_block c hcn
  have hF : ∀ j < 16, Mine σ0 bP bL S m0 (reg d .rdi + BitVec.ofNat 64 j) := fun j hj => by
    rw [hrdi]; exact flushes_mine hpre (by omega)
  have hrdiN : (reg d .rdi).toNat = (reg m0 .rdi).toNat + o := by
    rw [hrdi, toNat_add_ofNat _ _ (by omega)]
  have hstk : (rspOf d - BitVec.ofNat 64 Sg).toNat = (rspOf m0).toNat - 48 - Sg := by
    rw [hd, rsp_sub (by omega), h48]
  have hcb : ∀ x ∈ c.block 24, 0 < x.2 ∧ x ∈ σ.live ∧ NewBlk (σX σ0 bP bL) m0 σ d x.1 x.2 := fun x hx =>
    ⟨by obtain ⟨rfl, h0⟩ := mem_block hx; simp only; omega, hc.2.2.2.2.1 x hx⟩
  refine ⟨hdf, callee_rtPre hpre hSg hd hk hrt, hraw, by rw [hcap]; exact hc.1, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hblk]
    exact fun x hx => ⟨(hcb x hx).2.1, (hcb x hx).2.2.1, (hcb x hx).2.2.2.1⟩
  · intro x hx
    rw [hblk] at hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · show (reg d .rdi).toNat + 16 ≤ 2 ^ 64; omega
    · show (rspOf d - BitVec.ofNat 64 Sg).toNat + (Sg + 8) ≤ 2 ^ 64; rw [hstk]; omega
    · exact (hcb x hx).2.2.2.1
  · rw [hblk]
    refine List.Pairwise.cons (fun y hy => ?_) (List.Pairwise.cons (fun y hy => ?_) ?_)
    · simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · show (reg d .rdi).toNat + 16 ≤ (rspOf d - BitVec.ofNat 64 Sg).toNat ∨
          (rspOf d - BitVec.ofNat 64 Sg).toNat + (Sg + 8) ≤ (reg d .rdi).toNat
        rw [hstk, hrdiN]
        omega
      · exact apart_blk (hcb y hy).1 (hcb y hy).2.2 (n := 16) (by decide) fun j hj =>
          ⟨(hF j hj).1, (hF j hj).not_x⟩
    · exact apart_blk (hcb y hy).1 (hcb y hy).2.2 (b := rspOf d - BitVec.ofNat 64 Sg) (n := Sg + 8)
        (by omega) fun j hj => callee_byte hpre hSg hd (by
          unfold scratchRet
          rw [inRange_iff (by rw [hstk]; omega), hstk, toNat_add_ofNat _ _ (by rw [hstk]; omega), hstk]
          omega)
    · rcases (show c.block 24 = [] ∨ c.block 24 = [(c.ptr, 24 * c.cap)] by
        unfold Buf.block; split <;> simp) with h0 | h1
      · rw [h0]; exact List.Pairwise.nil
      · rw [h1]; exact List.pairwise_singleton _ _
  · rintro p ⟨r, hr, hin⟩
    simp only [List.mem_singleton] at hr
    subst hr
    replace hin : InRange (reg d .rdi) 16 p := hin
    rw [inRange_iff (by omega)] at hin
    obtain ⟨j, hj, rfl⟩ := addr_of_range (b := reg d .rdi) (n := 16) hin.1 hin.2
    exact (hF j hj).not_own hrt
  · intro l hl i hi hin
    refine hpre.2.2.2.2.2.2.2.2.2.2.2 l hl i hi ?_
    rw [inRange_iff (by omega), hrdiN] at hin
    rw [inRange_iff (by omega)]
    omega

/-! ## Leaves and calls -/

/-- A `usize` of a cut's region, kept across a leaf whose writes miss it. -/
theorem usize_kept {Out : BitVec 64 → Prop} {k : Nat} {c : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
        {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 48 Out H c P g st rel) {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) {r : Nat} {b : BitVec 64} {sz : Nat}
    (hb : (c.regions g)[r]? = some (b, sz)) {o : Nat} (ho : o + 8 ≤ sz)
    (hav : avoid c.toCut r o (o + 8) lim = true) {v : Nat} (h : UsizeAt st.data.dmem (b + BitVec.ofNat 64 o) v) :
    UsizeAt st'.data.dmem (b + BitVec.ofNat 64 o) v :=
  UsizeAt.of_eq h fun i hi => by
    rw [addr_add]
    exact hm.sameOutside_within hA.wf hw _ (not_inLim hA.wf hb ho hav (by omega) (by omega))

/-- A byte of the `Flushes`' header at offset `o`, at RDI, is the function's. -/
theorem rdi_mine (hpre : PairPre rt S σ0 bP bL lP lL m0) {d : MachineData} {o : Nat} (ho : o + 16 ≤ 48)
    (hrdi : reg d .rdi = reg m0 .rdi + BitVec.ofNat 64 o) {a : BitVec 64} (h : InRange (reg d .rdi) 16 a) :
    Mine σ0 bP bL S m0 a := by
  obtain ⟨-, hnw, -⟩ := arg_facts (r := (reg m0 .rdi, 48)) hpre (by simp)
  replace hnw : (reg m0 .rdi).toNat + 48 ≤ 2 ^ 64 := hnw
  have hr : (reg d .rdi).toNat = (reg m0 .rdi).toNat + o := by rw [hrdi, toNat_add_ofNat _ _ (by omega)]
  rw [inRange_iff (by omega), hr] at h
  obtain ⟨j, hj, rfl⟩ := addr_of_range (b := reg m0 .rdi + BitVec.ofNat 64 o) (a := a) (n := 16)
    (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  exact flushes_mine hpre (by omega)

omit [Host] in
/-- The header at offset `o` of the `Flushes`, region 1 of a cut, is in the range `(1, o, o + 16)`. -/
theorem inLim_hdr {env : Env} {b : BitVec 64} (hb : env.regions[1]? = some (b, 48)) (hnw : NoWrap b 48) {o : Nat}
    (ho : o + 16 ≤ 48) {a : BitVec 64} (h : InRange (b + BitVec.ofNat 64 o) 16 a) : InLim env [(1, o, o + 16)] a := by
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  exact ⟨_, List.mem_singleton_self _, b, 48, hb, by simp only; omega, by simp only; omega⟩

/-- A byte of a callee's scratch stack is neither `σX`'s nor where the entry had no data memory. -/
theorem scratch_not_hp (hpre : PairPre rt S σ0 bP bL lP lL m0) (hSg : Sg + 48 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48) {a : BitVec 64} (ha : scratch d Sg a) :
    ¬(σX σ0 bP bL).own a ∧ ¬Unm m0 a := by
  obtain ⟨hm, hx⟩ := stack_not_x hpre (callee_out hpre hSg hd ha).2
  exact ⟨hx, fun hu => by unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hm; cases hm⟩

/-- **A byte of the function's is outside a call's footprint**: not the runtime's, not on the callee's
stack, not in a buffer's block. -/
theorem Mine.call_apart (hpre : PairPre rt S σ0 bP bL lP lL m0) (hSg : Sg + 48 ≤ S) {σ : RtState}
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48) (hrt : RtOk rt (σX σ0 bP bL) m0 σ d)
    {c : Buf} {xs : List UInt8} (hc : BufOk σ0 bP bL m0 σ d c xs) {a : BitVec 64} (h : Mine σ0 bP bL S m0 a) :
    ¬σ.own a ∧ ¬scratch d Sg a ∧ ¬InRegions (c.block 24) a :=
  ⟨h.not_own hrt, fun hs => h.2 (callee_out hpre hSg hd hs).1, fun ⟨x, hx, hin⟩ =>
    (newBlk_byte (hc.2.2.2.2.1 x hx).2 hin).1.elim h.not_x h.not_unm⟩

/-- **`grow_one` on a full buffer** `c` at offset `o` of the `Flushes`, entered at the frame's base, the
other `Vec`'s buffer `o'` kept: `heap_grow` with the header and the callee's stack the function's. -/
theorem grow_post (hpre : PairPre rt S σ0 bP bL lP lL m0) (hSg : Sg + 48 ≤ S) {σ : RtState}
    {d1 d2 : MachineData} (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 48)
        (hk0 : KeptRel (rtRel (σX σ0 bP bL).own) m0.dmem d1.dmem)
    {o : Nat} (ho : o + 16 ≤ 48) (hrdi : reg d1 .rdi = reg m0 .rdi + BitVec.ofNat 64 o) {c o' : Buf}
    {xc xo : List UInt8} {R : List (BitVec 64 × Nat)} (hrt : RtOk rt (σX σ0 bP bL) m0 σ d1)
    (hperm : σ.live.Perm (c.block 24 ++ o'.block 24 ++ R)) (hc : BufOk σ0 bP bL m0 σ d1 c xc)
    (ho' : BufOk σ0 bP bL m0 σ d1 o' xo) (hfull : xc.length = 24 * c.cap)
    (hpost : Statement.RawVec.GrowOnePostFor 24 8 rt Sg σ ⟨BitVec.ofNat 64 c.cap, c.ptr⟩ d1 d2) :
    ∃ σ' c', c'.cap = max (2 * c.cap) 4 ∧
      RtPostGive rt Sg σ σ' (fun p ↦ InRange (reg d1 .rdi) 16 p ∨ InRegions (c.block 24) p)
        (InRegions (c.block 24)) d1 d2 ∧
      RtOk rt (σX σ0 bP bL) m0 σ' d2 ∧ σ'.live.Perm (c'.block 24 ++ o'.block 24 ++ R) ∧
      BufOk σ0 bP bL m0 σ' d2 c' xc ∧ BufOk σ0 bP bL m0 σ' d2 o' xo ∧
      Statement.RawVec.RawVecAt d2.dmem (reg d1 .rdi) ⟨BitVec.ofNat 64 c'.cap, c'.ptr⟩ ∧ d2.df = false :=
  heap_grow hrt hk0 hperm hc ho' hfull
    (fun _ h => let hm := rdi_mine hpre ho hrdi h; ⟨hm.not_x, hm.not_unm⟩)
    (fun _ h => scratch_not_hp hpre hSg hd h) hpost

/-- **`grow_one`'s call is a `CallEff`**: its footprint the runtime's memory, its stack, the grown
buffer's block and unmapped memory, and the header at RDI (`clim`). -/
theorem callEff_grow (hpre : PairPre rt S σ0 bP bL lP lL m0) (hSg : Sg + 48 ≤ S) {E : Env} {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)} {σ σ' : RtState} {d1 d2 : MachineData}
    {c : Buf} (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 48) (hk0 : KeptRel (rtRel (σX σ0 bP bL).own) m0.dmem d1.dmem)
    (hrt : RtOk rt (σX σ0 bP bL) m0 σ d1) (hcb : ∀ x ∈ c.block 24, NewBlk (σX σ0 bP bL) m0 σ d1 x.1 x.2)
    (hpost : RtPostGive rt Sg σ σ' (fun p ↦ InRange (reg d1 .rdi) 16 p ∨ InRegions (c.block 24) p)
      (InRegions (c.block 24)) d1 d2)
    (hcl : ∀ a, InRange (reg d1 .rdi) 16 a → InLim E clim a)
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → ∀ i < n,
      ¬σ.own (b + BitVec.ofNat 64 i) ∧ ¬scratch d1 Sg (b + BitVec.ofNat 64 i) ∧
        ¬InRegions (c.block 24) (b + BitVec.ofNat 64 i)) :
    CallEff E (Out σ0 bP bL S m0) m0 B g' p clim
      (fun a => σ.own a ∨ scratch d1 Sg a ∨ InRegions (c.block 24) a ∨ (d1.dmem.get? a).isNone) d1 d2
      (rtRel (σX σ0 bP bL).own) :=
    CallEff.of_rt_give hpost hk0 (fun _ h => hrt.2 _ h) (fun _ h => Or.inl (Or.inl h))
      (fun a h => Or.inl (callee_out hpre hSg hd h).1) (fun a h => h.elim (fun h => Or.inl (hcl a h)) Or.inr)
      (fun a h => let ⟨x, hx, hin⟩ := h; (newBlk_byte (hcb x hx) hin).1.imp (fun h => Or.inl h) id)
      (fun a h => ⟨h, let ⟨x, hx, hin⟩ := h; (newBlk_byte (hcb x hx) hin).1⟩) hmapped
      (fun r b n hr i hi h => by
        obtain ⟨h1, h2, h3⟩ := happ r b n hr i hi
        rcases h with h | h | h
        · exact h1 h
        · exact h2 h
        · exact h3 h)

/-! ## A push -/

/-- **A buffer grown by a store** of `ys` after its bytes, the writes `R` on the function's bytes (none a
GOT slot's) or on the stored range: the heap with the bytes `xP ++ ys`. -/
theorem Heap.push {cP cL : Buf} {xP xL ys : List UInt8} {d d' : MachineData}
    (h : Heap rt σ0 bP bL m0 cP cL xP xL d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hh : HoleKept d d')
    (hR : ∀ a, R a → ((¬(σX σ0 bP bL).own a ∧ ¬Unm m0 a) ∧
      ∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t) ∨
        InRange (cP.ptr + BitVec.ofNat 64 xP.length) ys.length a)
    (hlen : xP.length + ys.length ≤ 24 * cP.cap)
    (hy : BytesAt d'.dmem (cP.ptr + BitVec.ofNat 64 xP.length) ys) :
    Heap rt σ0 bP bL m0 cP cL (xP ++ ys) xL d' := by
  obtain ⟨σ, hrt, hperm, hP, hL⟩ := h
  -- a byte of the stored range: in `cP`'s block
  have hslot : ∀ a, InRange (cP.ptr + BitVec.ofNat 64 xP.length) ys.length a →
      ∃ j, xP.length ≤ j ∧ j < xP.length + ys.length ∧ a = cP.ptr + BitVec.ofNat 64 j := fun a ha => by
    have hys : 0 < ys.length := by unfold InRange at ha; omega
    have hc : 0 < 24 * cP.cap := by omega
    have hnw := (hP.blk (i := 0) hc).2.2.2.2.1
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at ha
    obtain ⟨j, hj, rfl⟩ := addr_of_range (b := cP.ptr) (a := a) (n := xP.length + ys.length)
      (by omega) (by omega)
    exact ⟨j, by rw [toNat_add_ofNat _ _ (by omega)] at ha; omega, hj, rfl⟩
  have hpw : (cP.block 24 ++ cL.block 24 ++ (old bP bL).foldl List.erase σ0.live).Pairwise
      fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 :=
    (hperm.pairwise_iff fun {a b} h ↦ by unfold Apart at h ⊢; omega).mp hrt.1.2.1.2.1
  refine ⟨σ, hrt.frame hs hk hh (fun a ha ho => ?_) (fun l hl t ht ha => ?_), hperm,
    (hP.frame hs hk fun i hi hr => ?_).store hlen hy, hL.frame hs hk fun i hi hr => ?_⟩
  · rcases hR a ha with ⟨⟨h1, h2⟩, -⟩ | h
    · exact (hrt.2 a ho).elim h1 h2
    · obtain ⟨j, -, hj, rfl⟩ := hslot a h
      exact (hP.blk (i := j) (by omega)).2.1 ho
  · rcases hR _ ha with ⟨-, hg⟩ | h
    · exact hg l hl t ht rfl
    · obtain ⟨j, -, hj, he⟩ := hslot _ h
      have hb := hP.blk (i := j) (by omega)
      rw [← he] at hb
      exact hrt.1.2.2.2.1 _ hb.2.2.1 l hl t ht hb.2.2.2.1
  · rcases hR _ hr with ⟨⟨h1, h2⟩, -⟩ | h
    · exact (hP.byte hi).1.elim h1 h2
    · obtain ⟨j, hj1, hj, he⟩ := hslot _ h
      have hb1 := hP.blk (i := i) (by have := hP.2.2.2.1; omega)
      have hb2 := hP.blk (i := j) (by omega)
      have h1 := (inRange_iff hb1.2.2.2.2.1).mp hb1.2.2.2.1
      have h2 := (inRange_iff hb2.2.2.2.2.1).mp hb2.2.2.2.1
      have := congrArg BitVec.toNat he
      rw [toNat_add_ofNat _ _ (by have := hP.2.2.2.1; omega), toNat_add_ofNat _ _ (by omega)] at this
      omega
  · rcases hR _ hr with ⟨⟨h1, h2⟩, -⟩ | h
    · exact (hL.byte hi).1.elim h1 h2
    · obtain ⟨j, -, hj, he⟩ := hslot _ h
      have hbL := hL.blk (i := i) (by have := hL.2.2.2.1; omega)
      have hbP := hP.blk (i := j) (by omega)
      have hcL : 0 < cL.cap := by have := hL.2.2.2.1; omega
      have hcP : 0 < cP.cap := by omega
      have hap := (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).2.2 (cP.ptr, 24 * cP.cap)
        (by unfold Buf.block; simp [show cP.cap ≠ 0 by omega]) (cL.ptr, 24 * cL.cap)
        (by unfold Buf.block; simp [show cL.cap ≠ 0 by omega])
      have h1 := (inRange_iff hbL.2.2.2.2.1).mp hbL.2.2.2.1
      have h2 := (inRange_iff hbP.2.2.2.2.1).mp hbP.2.2.2.1
      rw [← he] at h2
      unfold Apart at hap
      simp only at hap
      omega

/-- **A slot after a buffer's bytes is a new region** of `B` (its last, born), apart from the regions every
cut has. -/
theorem slot_fresh (hpre : PairPre rt S σ0 bP bL lP lL m0) (hS : 48 ≤ S) {B : Cut2} {g' : Nat → BitVec 64}
    {p : Nat} (hlen : B.rs.length = p + 1) (hborn : p ∈ B.born) (hfx : Fixed m0 48 g')
    (hrs : ∀ r < p, ∀ q, B.rs[r]? = some q → q ∈ fixedRs) {σ : RtState} {d : MachineData} {c : Buf}
    {xs : List UInt8} (hc : BufOk σ0 bP bL m0 σ d c xs) (hl : xs.length + 24 ≤ 24 * c.cap)
    (hb : (B.regions g')[p]? = some (c.ptr + BitVec.ofNat 64 xs.length, 24)) :
    Fresh2 m0 d (Out σ0 bP bL S m0) B g' p := by
  have hb0 := hc.blk (i := 0) (by omega)
  have hnw := hb0.2.2.2.2.1
  have hbyte : ∀ i < 24, ((σX σ0 bP bL).own (c.ptr + BitVec.ofNat 64 xs.length + BitVec.ofNat 64 i) ∨
      Unm m0 (c.ptr + BitVec.ofNat 64 xs.length + BitVec.ofNat 64 i)) ∧
      (d.dmem.get? (c.ptr + BitVec.ofNat 64 xs.length + BitVec.ofNat 64 i)).isSome := fun i hi => by
    rw [addr_add]
    have := hc.blk (i := xs.length + i) (by omega)
    exact ⟨this.1, this.2.2.2.2.2⟩
  refine fresh2_new hlen hborn hb (fun i hi => (hbyte i hi).2)
    (by show _ + 24 ≤ 2 ^ 64; rw [toNat_add_ofNat _ _ (by omega)]; omega) (fun r2 b2 n2 hne hb2 _ => ?_)
    fun i hi => ?_
  · have hr2 : r2 < p := by
      have := regions_lt (B := B.toCut) hb2
      omega
    have hb2' := hb2
    rw [Cut.regions_get] at hb2'
    obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hb2'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hqf := hrs r2 hr2 q hq
    have hn2 : 0 < q.2 := by
      simp only [fixedRs, List.mem_cons, List.not_mem_nil, or_false] at hqf
      rcases hqf with rfl | rfl | rfl | rfl <;> decide
    exact apart_of_new (by decide) (fun i hi => (hbyte i hi).1) hn2 fun i hi =>
      let hm := region_mine (k := 0) (c := B) (d := d) hpre hS hfx hb2 (fun q' hq' => hrs r2 hr2 q' hq') hi
      ⟨hm.1, hm.not_x⟩
  · rcases (hbyte i hi).1 with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

/-- A byte of a region every cut has, which the cut's dirty ranges miss, is as at the entry. -/
theorem fixed_kept (hpre : PairPre rt S σ0 bP bL lP lL m0) (hS : 48 ≤ S) {k : Nat} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 bP bL S m0) (Hp σ0 bP bL m0) c P g st (rtRel (σX σ0 bP bL).own)) {r : Nat} {b : BitVec 64}
        {n : Nat}
    (hb : (c.regions g)[r]? = some (b, n)) (hq : ∀ q, c.rs[r]? = some q → q ∈ fixedRs)
    (hav : avoid c.toCut r 0 n c.dirty = true) {i : Nat} (hi : i < n) :
    st.data.dmem.get? (b + BitVec.ofNat 64 i) = m0.dmem.get? (b + BitVec.ofNat 64 i) := by
  have hm := region_mine (k := k) (c := c) (d := st.data) hpre hS hA.fixed hb hq hi
  refine hA.frame _ fun h => ?_
  rcases h with h | h | h | h
  · exact not_inLim hA.wf hb le_rfl hav (Nat.zero_le _) hi h
  · exact hm.not_hp h
  · exact hm.2 h
  · exact hm.not_unm h

omit [Host] in
/-- **A leaf's copy**: the 24 bytes of region `rd` hold the words loaded from region `rs`, whose bytes
are those at `a` in `d0`. -/
theorem moved_bytes [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {rs rd : Nat} {b : BitVec 64} (hb : env.regions[rd]? = some (b, 24))
    (hw : ∀ j < 3, ∀ t < 8, findWrite rd (8 * j + t) Sy.mem = some (.load rs (8 * j) 8, t))
    {d0 : DataMem} {a : BitVec 64}
    (hsrc : ∀ i < 24, env.mem0.get? (env.base rs + BitVec.ofNat 64 i) = d0.get? (a + BitVec.ofNat 64 i)) :
    BytesAt m.dmem b (NativeRustcX64.bytesOf d0 a 24) := by
  intro i hi
  simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
  rw [hm.mem rd b 24 hb i hi]
  unfold memByte
  obtain ⟨j, t, ht, rfl⟩ : ∃ j t, t < 8 ∧ i = 8 * j + t := ⟨i / 8, i % 8, by omega, by omega⟩
  rw [hw j (by omega) t ht]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, Sym.eval]
  rw [byteOf_load ht le_rfl, hsrc _ hi]


end

end

end ProverAsm.Bus.X64.LayoutTables.Pair
