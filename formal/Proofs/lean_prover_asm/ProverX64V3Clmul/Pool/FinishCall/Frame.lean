module

public import ProverX64V3Clmul.Pool.Fixups.Common
public import ProverX64V3Clmul.Runtime.Publish

/-!
# `segments::run`'s frame in `finish` (x86-64)

`finish` is inlined in `segments::run`, whose frame at `R` (RSP) has 2448 bytes; its calls use the return slot
at `R - 8` and `S` bytes of stack below it (`stk`, `FrameFit`). The walks of `finish` read the frame as their
region 0 from `R - 8`, so that the frame's word at `R + o` is at region offset `o + 8` (`renv`). `FinKept` are the
frame's bytes that `finish` does not write.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Pool.Fixups (load_eval)
open ProverX64V3Clmul.Trace (apart_of_not_inRange)

@[expose] public section

/-- The environment of a walk of `run` at `st`: region 0 `run`'s frame (RSP `R` at its offset
`8`), then `rs`, those of `ro` read-only; `ret` the return address of a call it ends in. -/
abbrev renv (R : BitVec 64) (st : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat)
    (vars : Nat → BitVec 64 := fun _ ↦ 0) (ret : BitVec 64 := 0) : Env :=
  { Env.ofMachine st ((R - 8#64, 2456) :: rs) vars ret with roRegions := ro }

/-- **The frame's bytes that `finish`'s passes do not write**, by their offsets: all but the task count at `80`, the words at
`128` and `312`, the job's words from `448` to `712`, and the chain of the environment at `800` and `1024`. Among them are the
words that `finish` reads, and what `run` reads after it: the saved registers, the callers' objects and the headers it frees. -/
abbrev FinKept (o : Nat) : Prop :=
  o < 80 ∨ (88 ≤ o ∧ o < 128) ∨ (136 ≤ o ∧ o < 312) ∨ (320 ≤ o ∧ o < 448) ∨ (712 ≤ o ∧ o < 800) ∨ (816 ≤ o ∧ o < 1024) ∨
    (1048 ≤ o ∧ o < 2448) ∨ (656 ≤ o ∧ o < 664)

/-- The bytes `FinKept` of the frame hold in `d'` what they held in `d`. -/
def FWords (R : BitVec 64) (d d' : DataMem) : Prop :=
  ∀ o, FinKept o → d'.get? (R + BitVec.ofNat 64 o) = d.get? (R + BitVec.ofNat 64 o)

/-- The three kept windows of the frame among the bytes `448` to `1048` that the environments' chains are in. -/
def chainKept (R q : BitVec 64) : Prop :=
  InRange (R + 712#64) 88 q ∨ InRange (R + 816#64) 208 q ∨ InRange (R + 656#64) 8 q

/-- `run`'s frame at `R` (RSP): its 2456 bytes from the return slot at `R - 8` and the calls' stack
of `S` bytes below the slot. -/
def stk (R : BitVec 64) (S : Nat) : BitVec 64 → Prop :=
  InRange (R - BitVec.ofNat 64 (S + 8)) (S + 2456)

/-- The frame's place: the calls' stack and the return slot below `R`, the frame not wrapping. -/
structure FrameFit (S : Nat) (R : BitVec 64) : Prop where
  lo : S + 8 ≤ R.toNat
  hi : R.toNat + 2448 ≤ 2 ^ 64

/-- A call's stack: `Sw` bytes below the return slot at `R - 8`, and the slot. -/
def wakeSt (R : BitVec 64) (Sw : Nat) : BitVec 64 → Prop :=
  InRange (R - 8#64 - BitVec.ofNat 64 Sw) (Sw + 8)

end

public section

theorem pairwise_mem' {α : Type} {R : α → α → Prop} {l : List α} (hl : l.Pairwise R) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : R x y ∨ R y x := by
  induction l with
  | nil => cases hx
  | cons z t ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp hx with hx1 | hx1 <;> rcases List.mem_cons.mp hy with hy1 | hy1
    · exact absurd (hx1.trans hy1.symm) hne
    · subst hx1; exact .inl (hl.1 y hy1)
    · subst hy1; exact .inr (hl.1 x hx1)
    · exact ih hl.2 hx1 hy1

theorem FWords.trans {R : BitVec 64} {d d' d'' : DataMem} (h1 : FWords R d d') (h2 : FWords R d' d'') : FWords R d d'' :=
  fun o ho ↦ (h2 o ho).trans (h1 o ho)

/-- A word of kept bytes keeps its value. -/
theorem FWords.word {R : BitVec 64} {d d' : DataMem} (h : FWords R d d') {o n v : Nat} (ho : ∀ i < n, FinKept (o + i))
    (hw : WordAt d (R + BitVec.ofNat 64 o) n v) : WordAt d' (R + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by rw [ProverAsm.Runtime.add_ofNat_add_ofNat]; exact h _ (ho i hi)

theorem fr_add (R : BitVec 64) (o : Nat) :
    R - 8#64 + BitVec.ofNat 64 (o + 8) = R + BitVec.ofNat 64 o := by
  rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc,
    BitVec.sub_add_cancel]

/-- A range's sub-range: `[a + m, a + m + n)` inside `[a, a + N)`. -/
theorem inRange_sub {a q : BitVec 64} {m n N : Nat} (h : InRange (a + BitVec.ofNat 64 m) n q)
    (hN : m + n ≤ N) (hN64 : N < 2 ^ 64) : InRange a N q := by
  unfold InRange at h ⊢
  have : q - a = (q - (a + BitVec.ofNat 64 m)) + BitVec.ofNat 64 m := by bv_omega
  rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := m) (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem FrameFit.fb {S : Nat} {R : BitVec 64} (h : FrameFit S R) : (R - 8#64).toNat = R.toNat - 8 := by
  have := h.lo
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

theorem FrameFit.stkBase {S : Nat} {R : BitVec 64} (h : FrameFit S R) :
    (R - BitVec.ofNat 64 (S + 8)).toNat = R.toNat - (S + 8) := by
  have h1 := h.lo
  have h2 := h.hi
  have h3 := R.isLt
  have h4 : (S + 8) % 2 ^ 64 = S + 8 := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, h4]
  omega

theorem FrameFit.noWrap {S : Nat} {R : BitVec 64} (h : FrameFit S R) : NoWrap (R - 8#64) 2456 := by
  have h1 := h.fb
  have h2 := h.hi
  have h3 := h.lo
  unfold NoWrap
  omega

/-- Frame offset `o` is `R + o`, for `o` within the frame. -/
theorem FrameFit.off_toNat {S : Nat} {R : BitVec 64} (h : FrameFit S R) {o : Nat} (ho : o < 2448) :
    (R + BitVec.ofNat 64 o).toNat = R.toNat + o :=
  toNat_add_ofNat _ _ (by have := h.hi; omega)

/-- The frame's bytes are the stack's. -/
theorem FrameFit.stk_of_frame {S : Nat} {R : BitVec 64} (h : FrameFit S R) {q : BitVec 64}
    (hq : InRange (R - 8#64) 2456 q) : stk R S q := by
  have h1 := h.fb
  have h2 := h.stkBase
  have hh := h.hi
  have hl := h.lo
  have := q.isLt
  unfold stk InRange at *
  rw [BitVec.toNat_sub, h2]
  rw [BitVec.toNat_sub, h1] at hq
  omega

theorem FrameFit.frame_stk {S : Nat} {R : BitVec 64} (h : FrameFit S R) {i : Nat} (hi : i < 2456) :
    stk R S (R - 8#64 + BitVec.ofNat 64 i) :=
  h.stk_of_frame (inRange_add (by omega) hi)

/-- A run of bytes none of which is the stack's is apart from the frame. -/
theorem FrameFit.apart {S : Nat} {R : BitVec 64} (h : FrameFit S R) {b : BitVec 64} {n : Nat}
    (hn : 0 < n) (hb : ∀ i < n, ¬ stk R S (b + BitVec.ofNat 64 i)) : Apart (R - 8#64) 2456 b n :=
  apart_of_not_inRange (by decide) hn fun i hi hin ↦ hb i hi (h.stk_of_frame hin)

/-- A frame window's bytes are the stack's. -/
theorem FrameFit.win_stk {S : Nat} {R q : BitVec 64} (h : FrameFit S R) {lo n : Nat}
    (hl : lo + n ≤ 2448) (hn : 0 < n) (hq : InRange (R + BitVec.ofNat 64 lo) n q) : stk R S q := by
  refine h.stk_of_frame ?_
  have hh := h.hi
  have h1 := h.fb
  have hl' := h.lo
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h.off_toNat (by omega)]; omega), h.off_toNat (by omega)] at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff h.noWrap, h1]
  omega

theorem FrameFit.wakeSt_toNat {S Sw : Nat} {R : BitVec 64} (hF : FrameFit S R) (hsw : Sw ≤ S) :
    (R - 8#64 - BitVec.ofNat 64 Sw).toNat = R.toNat - 8 - Sw := by
  have h1 := hF.fb
  have h4 := hF.lo
  have hsw' : Sw % 2 ^ 64 = Sw := Nat.mod_eq_of_lt (by have := R.isLt; omega)
  rw [BitVec.toNat_sub, h1, BitVec.toNat_ofNat, hsw']
  omega

theorem wakeSt_stk {S Sw : Nat} {R q : BitVec 64} (hF : FrameFit S R) (hsw : Sw ≤ S) (h : wakeSt R Sw q) :
    stk R S q := by
  have h2 := hF.stkBase
  have h3 := hF.hi
  have h4 := hF.lo
  have e := hF.wakeSt_toNat hsw
  have := q.isLt
  unfold wakeSt stk InRange at *
  rw [BitVec.toNat_sub, e] at h
  rw [BitVec.toNat_sub, h2]
  omega

/-- The frame's words at `R + o` are above the futex wake's stack. -/
theorem not_wakeSt_off {S Sw : Nat} {R : BitVec 64} (hF : FrameFit S R) (hsw : Sw ≤ S) {o : Nat}
    (ho : o < 2448) : ¬ wakeSt R Sw (R + BitVec.ofNat 64 o) := by
  have h3 := hF.hi
  have h4 := hF.lo
  have e := hF.wakeSt_toNat hsw
  unfold wakeSt InRange
  rw [BitVec.toNat_sub, e, hF.off_toNat ho]
  omega

theorem wakeSt_of_ret {S Sa : Nat} {R q : BitVec 64} (hF : FrameFit S R) (hsa : Sa ≤ S)
    (h : InRange (R - 8#64) 8 q) : wakeSt R Sa q := by
  have e := hF.wakeSt_toNat hsa
  have e1 := hF.fb
  have := hF.lo
  have := hF.hi
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h
  unfold wakeSt
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
  omega

theorem wakeSt_of_scratch {Sa : Nat} {R q : BitVec 64}
    (h : InRange (R - 8#64 - BitVec.ofNat 64 Sa) Sa q) : wakeSt R Sa q := by
  unfold wakeSt InRange at *
  omega

theorem wakeSt_mono {S S' : Nat} {R q : BitVec 64} (hF : FrameFit S R) (h : S' ≤ S) (hq : wakeSt R S' q) :
    wakeSt R S q := by
  have e1 := hF.wakeSt_toNat h
  have e2 := hF.wakeSt_toNat le_rfl
  have := hF.lo
  have := hF.hi
  unfold wakeSt at *
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega)] at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega)]
  omega

section
variable [Kraken.Labels]

/-- RSP at the frame's offset `8`. -/
theorem renv_rsp {R : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64} (h : rspOf st = R) :
    reg st .rsp = (Sym.ptr 0 8).eval (renv R st rs ro vars ret) := by
  show rspOf st = R - 8#64 + BitVec.ofInt 64 8
  rw [h, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]

/-- A frame word: frame offset `o` is region offset `o + 8`. -/
theorem renv_word {R : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {o n v : Nat} (h : WordAt st.dmem (R + BitVec.ofNat 64 o) n v) :
    (Sym.load 0 (o + 8) n).eval (renv R st rs ro vars ret) = BitVec.ofNat 64 v :=
  load_eval (by show WordAt st.dmem (R - 8#64 + BitVec.ofNat 64 (o + 8)) n v; rw [fr_add]; exact h)

end

end

end ProverX64V3Clmul.Pool.FinishCall
