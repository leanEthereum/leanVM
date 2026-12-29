module

public import ProverAsm.Bus.X64.LayoutTables.Extend.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Counted.Src
public import ProverAsm.Bus.X64.LayoutTables.Clone.Contract

/-!
# `spec_extend`: the entry state

`do_reserve_and_handle` may take the old buffer back (`realloc` regrows a block in place or frees it), so to the
function the old buffer is the runtime's: `σX` is the runtime's memory at the entry with the old buffer, the
frame's context is on it (`ctx`), and the runtime along the run owns only `σX`'s memory and what was unmapped
(`RtOk` against `σX`).

What `SpecExtendPre` gives, unpacked: the regions it has pairwise apart (`pre_disj`), the `Vec`'s, the source
forms' and their trees' bytes the function's to read (`vec_mine`, `src_mine`, `tree_mine`). Every cut's first
regions are the frame and the `Vec`; in the loop the source form `i` (region 2) is the function's to read too, so a
cut is a `StdCut` with `N = 3` and the `Vec` (`W = [1]`) apart from the GOT slots (`std_cut`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Extend

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive LiveSwap NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- The precondition's regions: the `Vec`, and the source slice when it is not empty. -/
abbrev rsP (v p : BitVec 64) (fs : List FormRs) : List (BitVec 64 × Nat) :=
  (v, 24) :: if fs = [] then [] else [(p, 24 * fs.length)]

/-- The runtime's memory at the entry with the old buffer `b`, which `do_reserve_and_handle` may take back. -/
def σX (σ0 : RtState) (b : Buf) : RtState := { σ0 with own := fun a => σ0.own a ∨ InRegions (b.block 24) a }

/-- A byte that is no data memory now was none at the entry, or lies in what the function may have released. -/
theorem unm_or {R : BitVec 64 → Prop} {m0 d : MachineData} {a : BitVec 64}
    (hk : KeptRel (rtRel R) m0.dmem d.dmem) (h : (d.dmem.get? a).isNone) : R a ∨ Unm m0 a :=
  (hk.isNoneRt h).imp_right fun h' => by unfold Unm; exact h'

section
variable [Host] {rt : Runtime} {S H : Nat} {σ0 : RtState} {b : Buf} {l : Nat} {fs : List FormRs}
  {ts : List (Option Node)} {hs : List Nat} {m0 : MachineData}

theorem pre_rt (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) : RtPre rt S σ0 m0 := h.1

/-- The pairwise apart regions of the precondition. -/
theorem pre_disj (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) :
    Statement.TranscriptTier.Disjoint (rsP (reg m0 .rdi) (reg m0 .rsi) fs ++ stackRegion m0 S ::
      (b.block 24 ++ ts.flatMap formBlocks)) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2

/-- **The precondition's regions**: not wrapping, off the stack, apart from each other, the old buffer and the
trees' blocks, none of the runtime's. -/
theorem pre_rs (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) {r : BitVec 64 × Nat}
    (hr : r ∈ rsP (reg m0 .rdi) (reg m0 .rsi) fs) :
    NoWrap r.1 r.2 ∧ Apart r.1 r.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ x ∈ b.block 24 ++ ts.flatMap formBlocks, Apart r.1 r.2 x.1 x.2) ∧
      ∀ i < r.2, ¬σ0.own (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hnw, hpw⟩ := pre_disj h
  rw [List.pairwise_append] at hpw
  obtain ⟨-, -, hAB⟩ := hpw
  have hin : ∀ i < r.2, InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := fun i hi => by
    have := hnw r (List.mem_append_left _ hr)
    unfold NoWrap at this
    unfold InRange
    rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
    exact hi
  have hst := hAB r hr _ (List.mem_cons_self ..)
  simp only [stackRegion] at hst
  exact ⟨hnw r (List.mem_append_left _ hr), hst, fun x hx => hAB r hr x (List.mem_cons_of_mem _ hx),
    fun i hi => h.2.2.2.2.2.2.2.2.2.2.1 _ ⟨r, hr, hin i hi⟩⟩

/-- The `Vec` and the slice are apart. -/
theorem pre_vec_src (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hne : fs ≠ []) :
    Apart (reg m0 .rdi) 24 (reg m0 .rsi) (24 * fs.length) := by
  have hpw := (pre_disj h).2
  simp only [rsP, hne, ↓reduceIte, List.cons_append, List.pairwise_cons, List.mem_cons] at hpw
  exact hpw.1 _ (.inl rfl)

/-- **The blocks of the precondition** (the old buffer's, the trees'): live, data memory, not wrapping, off the
stack, none of the runtime's. -/
theorem pre_blk (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) {x : BitVec 64 × Nat}
    (hx : x ∈ b.block 24 ++ ts.flatMap formBlocks) :
    x ∈ σ0.live ∧ Mapped m0.dmem x.1 x.2 ∧ NoWrap x.1 x.2 ∧ Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      ∀ i < x.2, ¬σ0.own (x.1 + BitVec.ofNat 64 i) := by
  have hl := h.2.2.2.2.2.2.2.2.2.1 x hx
  obtain ⟨-, hpw⟩ := pre_disj h
  rw [List.pairwise_append] at hpw
  have hst := (List.pairwise_cons.mp hpw.2.1).1 x hx
  simp only [stackRegion] at hst
  refine ⟨hl.1, hl.2.1, hl.2.2, ?_, fun i hi => (pre_rt h).2.2.1.1 x hl.1 i hi⟩
  unfold Apart at hst ⊢
  omega

/-- The old buffer and the trees' blocks are pairwise apart. -/
theorem pre_blks_pw (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) :
    (b.block 24 ++ ts.flatMap formBlocks).Pairwise (fun x y => Apart x.1 x.2 y.1 y.2) := by
  obtain ⟨-, hpw⟩ := pre_disj h
  rw [List.pairwise_append] at hpw
  exact (List.pairwise_cons.mp hpw.2.1).2

/-- **The old buffer's bytes**: data memory, none of the runtime's, off the stack. -/
theorem old_mine (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) {a : BitVec 64} (ha : InRegions (b.block 24) a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a := by
  obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases ha
  obtain ⟨-, hm, hnw, hap, hno⟩ := pre_blk h (List.mem_append_left _ hx)
  exact ⟨hm i hi, hno i hi, not_scratchRet_of_apart hnw hap (pre_rt h).1.1 (pre_rt h).1.2.1 hi⟩

/-- **The frame's context**, on `σX`: the stack is none of the old buffer's. -/
theorem ctx (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hS : 96 ≤ S) : Ctx 96 S [] (σX σ0 b) m0 :=
  ⟨(pre_rt h).1, fun p hp ho => ho.elim ((pre_rt h).2.2.2.1 p hp) fun hx => (old_mine h hx).2.2 hp,
    (pre_rt h).2.2.2.2.2, hS, fun _ ha => absurd ha not_inRegions_nil⟩

/-- A byte apart from the old buffer is none of its bytes. -/
theorem not_old (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n)
    (hap : ∀ x ∈ b.block 24, Apart a n x.1 x.2) {i : Nat} (hi : i < n) :
    ¬InRegions (b.block 24) (a + BitVec.ofNat 64 i) :=
  fun hx => by
    obtain ⟨x, hx, j, hj, he⟩ := InRegions.cases hx
    exact Counted.ne_of_apart (hap x hx) hnw (pre_blk h (List.mem_append_left _ hx)).2.2.1 hi hj he

/-- **A byte of the function's own**: a range of data memory at the entry, off the stack, none of the runtime's
and apart from the old buffer. -/
theorem mine_of (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) {a : BitVec 64} {n : Nat}
    (hmap : Mapped m0.dmem a n) (hnw : NoWrap a n) (hst : Apart a n (rspOf m0 - BitVec.ofNat 64 S) (S + 8))
    (hno : ∀ i < n, ¬σ0.own (a + BitVec.ofNat 64 i)) (hap : ∀ x ∈ b.block 24, Apart a n x.1 x.2) {i : Nat}
    (hi : i < n) : Mine [] (σX σ0 b) S m0 (a + BitVec.ofNat 64 i) :=
  ⟨hmap i hi, fun ho => ho.elim (hno i hi) (not_old h hnw hap hi),
    not_scratchRet_of_apart hnw hst (pre_rt h).1.1 (pre_rt h).1.2.1 hi, not_inRegions_nil⟩

/-- **The `Vec`'s bytes are the function's.** -/
theorem vec_mine (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) {i : Nat} (hi : i < 24) :
    Mine [] (σX σ0 b) S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨hnw, hst, hbl, hno⟩ := pre_rs h (r := (reg m0 .rdi, 24)) (List.mem_cons_self ..)
  have hv := h.2.2.2.1
  exact mine_of h (Counted.mapped24 hv.1 hv.2.1 hv.2.2.1) hnw hst hno
    (fun x hx => hbl x (List.mem_append_left _ hx)) hi

/-- **A source form's bytes are the function's**, and the slice's. -/
theorem src_mine (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) {i : Nat} (hi : i < 24 * fs.length) :
    Mine [] (σX σ0 b) S m0 (reg m0 .rsi + BitVec.ofNat 64 i) := by
  have hne : fs ≠ [] := fun he => by simp [he] at hi
  have hr : (reg m0 .rsi, 24 * fs.length) ∈ rsP (reg m0 .rdi) (reg m0 .rsi) fs := by simp [rsP, hne]
  obtain ⟨hnw, hst, hbl, hno⟩ := pre_rs h hr
  -- the form's words: its root and length, and its height
  have hj : i / 24 < fs.length := by omega
  have hf := h.2.2.2.2.2.2.1.2 (i / 24) hj (by rw [h.2.2.2.2.2.2.1.1]; exact hj)
  obtain ⟨x0, y0, h0, h16⟩ := Counted.formAt_ends hf
  have hj' : i / 24 < hs.length := by rw [h.2.2.2.2.2.2.2.1]; exact hj
  have h8 := (h.2.2.2.2.2.2.2.2.1 (i / 24) hj').1
  have hmap : Mapped m0.dmem (off (reg m0 .rsi) (24 * (i / 24))) 24 := Counted.mapped24 h0
    (by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact h8) h16
  have e : reg m0 .rsi + BitVec.ofNat 64 i = off (reg m0 .rsi) (24 * (i / 24)) + BitVec.ofNat 64 (i % 24) := by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * (i / 24) + i % 24 = i by omega]
  refine ⟨by rw [e]; exact hmap _ (by omega), fun ho => ho.elim (hno i hi)
    (not_old h hnw (fun x hx => hbl x (List.mem_append_left _ hx)) hi),
    not_scratchRet_of_apart hnw hst (pre_rt h).1.1 (pre_rt h).1.2.1 hi, not_inRegions_nil⟩

/-- **A tree's bytes are the function's.** -/
theorem tree_mine (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) {x : BitVec 64 × Nat} (hx : x ∈ ts.flatMap formBlocks)
    {i : Nat} (hi : i < x.2) :
    Mine [] (σX σ0 b) S m0 (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, hm, hnw, hap, hno⟩ := pre_blk h (List.mem_append_right _ hx)
  exact mine_of h hm hnw hap hno (fun y hy => Or.symm ((List.pairwise_append.mp (pre_blks_pw h)).2.2 y hy x hx)) hi

end

/-- A cut whose first regions are the frame and the `Vec`, without label regions. -/
def Std (c : Cut2) : Bool := c.rs.take 2 == [(17, 104), (5, 24)] && c.labels == []

section
variable [Host] {k : Nat} {rt : Runtime} {S H : Nat} {σ0 : RtState} {b : Buf} {l : Nat} {fs : List FormRs}
  {ts : List (Option Node)} {hs : List Nat} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

set_option linter.deprecated false in
omit [Host] in
theorem region_get (hc : Std c = true) {i : Nat} (hi : i < 2) :
    (c.regions g)[i]? = ([(17, 104), (5, 24)][i]?).map fun p => (g p.1, p.2) := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  rw [Cut.regions_get, ← hc.1, List.getElem?_take, if_pos hi]

/-- **The bases of the frame and the `Vec`.** -/
theorem base0 (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) c P g st (rtRel (σX σ0 b).own)) :
    g 17 = rspOf m0 - BitVec.ofNat 64 96 ∧ g 5 = reg m0 .rdi ∧ g 4 = reg m0 .rsi ∧ g 3 = reg m0 .rdx :=
  ⟨base17 hA, hA.fixed.regs .rdi, hA.fixed.regs .rsi, hA.fixed.regs .rdx⟩

/-- **A `Std` cut is standard**: `N = 3`, the `Vec` apart from the GOT slots; region 2, if any, a source form. -/
theorem std_cut (h : SpecExtendPre rt S H σ0 b l fs ts hs m0)
    (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) c P g st (rtRel (σX σ0 b).own)) (hc : Std c = true)
    (h2 : ∀ q n, (c.regions g)[2]? = some (q, n) →
      n = 24 ∧ ∃ i < fs.length, q = off (reg m0 .rsi) (24 * i)) :
    StdCut 96 3 [1] [] (σX σ0 b) S m0 c g := by
  obtain ⟨h17, h5, -, -⟩ := base0 hA
  refine ⟨by rw [region_get hc (by decide), ← h17]; rfl, fun i q n hi0 hi hb => ?_, fun i hi q n hb => ?_,
    fun i hi => by simp only [List.mem_singleton] at hi; subst hi; decide⟩
  · match i, hi0, hi with
    | 1, _, _ =>
      rw [region_get hc (by decide)] at hb
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h5]
      exact ⟨by decide, (pre_rs h (r := (reg m0 .rdi, 24)) (List.mem_cons_self ..)).1, fun j hj => vec_mine h hj⟩
    | 2, _, _ =>
      obtain ⟨rfl, i, hi, rfl⟩ := h2 q n hb
      have hne : fs ≠ [] := fun he => by simp [he] at hi
      have hnw := (pre_rs h (r := (reg m0 .rsi, 24 * fs.length)) (by simp [rsP, hne])).1
      refine ⟨by decide, NoWrap.shift hnw (by omega) (by decide), fun j hj => ?_⟩
      · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact src_mine h (by omega)
  · simp only [List.mem_singleton] at hi
    subst hi
    rw [region_get hc (by decide)] at hb
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h5]
    exact h.2.2.2.2.2.2.2.2.2.2.2.1

end

end

end ProverAsm.Bus.X64.LayoutTables.Extend
