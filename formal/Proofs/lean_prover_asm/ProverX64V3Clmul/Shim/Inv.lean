module

public import ProverX64V3Clmul.Shim.Contracts
public import Elf.X64.Sym.Cfg.Call2

/-!
# The runtime along `leanvm_prover_prove`

What every cut past `start` says of the runtime (`Rt`): some state `σ` (`RtNow`: its invariant, its
live blocks apart and mapped, its GOT slots, its memory the entry's or memory that was not data
memory then, `Ctx.Fresh`), the heap blocks the entry still has to give back (`todo`) live, fresh and
as in the snapshot `dh` (`TodoOk`).

- `Rt.frame`: a write of `Steady` bytes (data memory at the entry, not the runtime's, not the
  callees' stack, no GOT slot's) keeps `Rt`;
- `Rt.free`: `free` of a block of `todo` gives it back (`FreePost`);
- `Rt.pre`: `RtPre` at a call.
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End

@[expose] public section

namespace Ctx

/-- Memory the runtime may claim: the entry's runtime memory, or what was not data memory. -/
def Fresh (c : Ctx) (a : BitVec 64) : Prop := c.σ₀.own a ∨ Unm c.m0 a

/-- The outer memory of the entry's cuts: the runtime's memory at the entry, the callees' stack,
the output's buffer. -/
def Out (c : Ctx) (a : BitVec 64) : Prop := c.σ₀.own a ∨ c.Below a ∨ InRange c.buf c.cap a

/-- **Bytes no callee claims**: data memory at the entry, not the runtime's, not the callees'
stack, no GOT slot's. -/
def Steady [Kraken.Labels] (c : Ctx) (a : BitVec 64) : Prop :=
  (c.m0.dmem.get? a).isSome ∧ ¬ c.σ₀.own a ∧ ¬ c.Below a ∧
    ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i

/-- **Bytes the runtime's state does not depend on**: not fresh, no GOT slot's. -/
def Calm [Kraken.Labels] (c : Ctx) (a : BitVec 64) : Prop :=
  ¬ c.Fresh a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i

theorem not_fresh {c : Ctx} {a : BitVec 64} (h1 : (c.m0.dmem.get? a).isSome)
    (h2 : ¬ c.σ₀.own a) : ¬ c.Fresh a := by
  rintro (h' | h')
  · exact h2 h'
  · unfold Unm at h'
    rw [Option.isNone_iff_eq_none.mp h'] at h1
    cases h1

theorem Steady.calm [Kraken.Labels] {c : Ctx} {a : BitVec 64} (h : c.Steady a) : c.Calm a :=
  ⟨not_fresh h.1 h.2.1, h.2.2.2⟩

end Ctx

/-- A heap block of fresh bytes. -/
def FreshB (c : Ctx) (b : HeapBlock) : Prop := ∀ i < b.2, c.Fresh (b.1 + BitVec.ofNat 64 i)

/-- **The runtime at `σ` in `d`**: its invariant, its live blocks apart and mapped, its GOT slots,
its memory fresh. -/
def RtNow [Kraken.Labels] (c : Ctx) (σ : RtState) (d : DataMem) : Prop :=
  c.rt.Inv σ d ∧ LiveApart σ d ∧ GotSlots σ d ∧ ∀ a, σ.own a → c.Fresh a

/-- **The blocks to give back**: distinct, live at `σ`, fresh, in `d` as in `dh`, and not
empty. -/
def TodoOk (c : Ctx) (σ : RtState) (todo : List HeapBlock) (dh d : DataMem) : Prop :=
  todo.Nodup ∧ ∀ b ∈ todo, b ∈ σ.live ∧ FreshB c b ∧
    (∀ i < b.2, d.get? (b.1 + BitVec.ofNat 64 i) = dh.get? (b.1 + BitVec.ofNat 64 i)) ∧ 0 < b.2

/-- **The runtime along the entry**: some state, the blocks `todo` to give back. -/
def Rt [Kraken.Labels] (c : Ctx) (todo : List HeapBlock) (dh d : DataMem) : Prop :=
  ∃ σ, RtNow c σ d ∧ TodoOk c σ todo dh d

section
variable [Kraken.Labels] {c : Ctx}

/-- The bytes `d` and `d'` disagree at are calm. -/
def CalmDiff (c : Ctx) (d d' : DataMem) : Prop := ∀ a, d'.get? a ≠ d.get? a → c.Calm a

omit [Kraken.Labels] in
theorem wordOf_congr {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    wordOf d' a n = wordOf d a n := by
  unfold wordOf
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.mp hi)]

/-- **A write of calm bytes keeps the runtime's state.** -/
theorem RtNow.frame {σ : RtState} {d d' : DataMem} (h : RtNow c σ d) (hk : Kept d d')
    (hs : CalmDiff c d d') : RtNow c σ d' := by
  obtain ⟨hinv, ⟨hlo, hld, hlm⟩, ⟨hgw, hgl⟩, hown⟩ := h
  have hkeep : ∀ a, ¬ c.Calm a → d'.get? a = d.get? a := fun a ha ↦
    Classical.byContradiction fun hne ↦ ha (hs a hne)
  refine ⟨c.rt.inv_frame σ d d' hinv fun p hp ↦ hkeep p fun hst ↦ hst.1 (hown p hp),
    ⟨hlo, hld, fun b hb ↦ ?_⟩, ⟨fun l hl ↦ ?_, hgl⟩, hown⟩
  · obtain ⟨hm, hnw, hne⟩ := hlm b hb
    exact ⟨fun i hi ↦ hk _ (hm i hi), hnw, hne⟩
  · obtain ⟨⟨hm, hv⟩, hnw, hno⟩ := hgw l hl
    refine ⟨⟨fun i hi ↦ hk _ (hm i hi), ?_⟩, hnw, hno⟩
    rw [wordOf_congr fun i hi ↦ hkeep _ fun hst ↦ hst.2 l hl i hi rfl]
    exact hv

/-- **A write of calm bytes keeps the blocks to give back.** -/
theorem TodoOk.frame {σ : RtState} {todo : List HeapBlock} {dh d d' : DataMem}
    (h : TodoOk c σ todo dh d) (hs : CalmDiff c d d') : TodoOk c σ todo dh d' := by
  refine ⟨h.1, fun b hb ↦ ?_⟩
  obtain ⟨hl, hf, hd, hpos⟩ := h.2 b hb
  refine ⟨hl, hf, fun i hi ↦ ?_, hpos⟩
  rw [← hd i hi]
  exact Classical.byContradiction fun hne ↦ (hs _ hne).1 (hf i hi)

theorem Rt.frame {todo : List HeapBlock} {dh d d' : DataMem} (h : Rt c todo dh d)
    (hk : Kept d d') (hs : CalmDiff c d d') : Rt c todo dh d' :=
  let ⟨σ, hn, ht⟩ := h
  ⟨σ, hn.frame hk hs, ht.frame hs⟩

omit [Kraken.Labels] in
theorem TodoOk.sub {σ : RtState} {todo todo' : List HeapBlock} {dh d : DataMem}
    (h : TodoOk c σ todo dh d) (hn : todo'.Nodup) (hsub : ∀ b ∈ todo', b ∈ todo) :
    TodoOk c σ todo' dh d :=
  ⟨hn, fun b hb ↦ h.2 b (hsub b hb)⟩

theorem Rt.sub {todo todo' : List HeapBlock} {dh d : DataMem} (h : Rt c todo dh d)
    (hn : todo'.Nodup) (hsub : ∀ b ∈ todo', b ∈ todo) : Rt c todo' dh d :=
  let ⟨σ, hr, ht⟩ := h
  ⟨σ, hr, ht.sub hn hsub⟩

omit [Kraken.Labels] in
/-- Two live blocks, distinct, share no byte. -/
theorem live_apart {σ : RtState} {d : DataMem} (h : LiveApart σ d) {b b' : HeapBlock}
    (hb : b ∈ σ.live) (hb' : b' ∈ σ.live) (hne : b ≠ b') {i j : Nat} (hi : i < b.2) (hj : j < b'.2) :
    b.1 + BitVec.ofNat 64 i ≠ b'.1 + BitVec.ofNat 64 j := by
  have hap : Apart b.1 b.2 b'.1 b'.2 :=
    @List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ h.2.1 _ hb _ hb' hne
  have h1 := (h.2.2 b hb).2.1
  have h2 := (h.2.2 b' hb').2.1
  unfold Apart at hap
  unfold NoWrap at h1 h2
  intro he
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

omit [Kraken.Labels] in
/-- A byte of `n` from `a`, not wrapping around, is `a` plus an offset below `n`. -/
theorem inRange_exists {a p : BitVec 64} {n : Nat} (hnw : NoWrap a n) (h : InRange a n p) :
    ∃ j < n, p = a + BitVec.ofNat 64 j := by
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at h
  refine ⟨p.toNat - a.toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by have := p.isLt; omega)]
  omega

omit [Kraken.Labels] in
theorem inRange_of {a : BitVec 64} {n j : Nat} (hnw : NoWrap a n) (hj : j < n) :
    InRange a n (a + BitVec.ofNat 64 j) := by
  unfold NoWrap at hnw
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **`free` of a block to give back**: from the runtime at `σ` in `m` (`RtNow`, `TodoOk`, the
callees' stack calm and the entry's data memory kept), `free` of `b`'s address returns with the
runtime giving back the rest. -/
theorem rt_free {σ : RtState} {todo : List HeapBlock} {dh : DataMem} {m m' : MachineData}
    (hn : RtNow c σ m.dmem) (ht : TodoOk c σ todo dh m.dmem) (hk : Kept c.m0.dmem m.dmem)
    (hscr : ∀ a, scratch m c.S a → ¬ c.Fresh a) {b : HeapBlock} (hb : b ∈ todo)
    (hrdi : reg m .rdi = b.1) (hpost : FreePost c.rt c.S σ b.2 m m') :
    Rt c (todo.erase b) dh m'.dmem := by
  obtain ⟨hlb, hfb, -⟩ := ht.2 b hb
  obtain ⟨hmb, hnwb, hne0⟩ := hn.2.1.2.2 b hlb
  obtain ⟨σ', h | ⟨-, ⟨-, hinv, hla, hso, hown, hgot⟩, hlive⟩⟩ := hpost
  · exact absurd (hrdi ▸ h.1) hne0.1
  rw [hrdi] at hso hown hlive
  refine ⟨σ', ⟨hinv, hla, hgot, fun a ha ↦ ?_⟩, ht.1.erase b, fun b' hb' ↦ ?_⟩
  · rcases hown a ha with h | h | h
    · exact hn.2.2.2 a h
    · refine .inr ?_
      unfold Unm
      cases h0 : c.m0.dmem.get? a with
      | none => rfl
      | some _ =>
        have := hk a (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    · obtain ⟨j, hj, rfl⟩ := inRange_exists hnwb h
      exact hfb j hj
  · have hne : b' ≠ b := fun h ↦ by
      subst h
      exact (List.Nodup.not_mem_erase ht.1) hb'
    have hb'm : b' ∈ todo := List.mem_of_mem_erase hb'
    obtain ⟨hl', hf', hd', hpos'⟩ := ht.2 b' hb'm
    refine ⟨by rw [hlive]; exact (List.mem_erase_of_ne hne).mpr hl', hf', fun i hi ↦ ?_, hpos'⟩
    rw [← hd' i hi]
    refine hso _ fun h ↦ ?_
    rcases h with h | h | h | h
    · exact hn.2.1.1 b' hl' i hi h
    · exact hscr _ h (hf' i hi)
    · obtain ⟨j, hj, he⟩ := inRange_exists hnwb h
      exact live_apart hn.2.1 hl' hlb hne hi hj he
    · have := (hn.2.1.2.2 b' hl').1 i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this

end

end

end ProverX64V3Clmul.Shim
