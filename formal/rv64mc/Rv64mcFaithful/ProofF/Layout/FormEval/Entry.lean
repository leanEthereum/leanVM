/-
  Rv64mcFaithful.ProofF.Layout.FormEval.Entry

  **`Form::evaluate`'s prologue** (labels 0 to 60) and **the loops' reads from the precondition**. The prologue
  saves thirteen registers, spills the column's length and pointer and the terms' length, returns zero through the
  epilogue for an empty form, else spills the terms' pointer, stores the masks (the class mask `0x8888…` loaded from
  the static data) and enters the term loop's head with nothing summed. `termsAt_of` and `colAt_of` turn the
  precondition's `FormAtH` (its blocks in the heap, 8-aligned) and `RdH` into the words `Loop.term_loop` reads.

  ## Main results

  * `rd_heap`, `RdH.rd`: a word in the heap, or in `RdH`'s bytes, is read through `Fr`
  * `colAt_of`: the column's elements, and its length below `2^28`
  * `termsAt_of`: the terms' header, every term's and monomial's words
  * `pro`: the prologue, to the term loop's head (`HT 0`) or the epilogue (`HX`)
-/

import Rv64mcFaithful.ProofF.Layout.FormEval.Loop
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mc.Heap.Canon

namespace Rv64mc.ProofF.Layout.FormEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Form.Evaluate (Link tmpl)
open Rv64mc.ProofF.Heap (toNat_neg)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {f : Form} {cols : List E} {regs : Reg → Word} {m0 : MachineState}

/-- A frame slot `top + c` (`c` within `0x150` below zero) lies in the stack below `top`. -/
theorem getMem_setMem_off {M : MachineState} {t c d v : Word} (h : c ≠ d) :
    (M.setMem (t + d) v).getMem (t + c) = M.getMem (t + c) :=
  MachineState.getMem_setMem_ne fun he => h ((BitVec.add_right_inj t).1 he)

theorem inFr {env : EnvH} {top : Word} (hroom : env.stackLimit.toNat + 0x150 ≤ top.toNat) (c : Word)
    (hc : 2 ^ 64 - 0x150 ≤ c.toNat) : env.stackLimit.toNat ≤ (top + c).toNat ∧ (top + c).toNat < top.toNat := by
  have := toNat_neg (t := top) (c := c) (k := 2 ^ 64 - c.toNat) (by have := c.isLt; omega) (by omega)
  have := c.isLt
  omega

/-- Two sums of a word and offsets, equal as numbers. -/
local macro "addr_eq" : tactic => `(tactic| (
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega))

/-- **A heap word is read through `Fr`**: below `alloc.top`, so below the stack. -/
theorem rd_heap (hW : WindowsH env top m0) {x : Word} (hlo : env.alloc.bottom ≤ x.toNat)
    (hhi : x.toNat + 8 ≤ env.alloc.top) (h8 : x.toNat % 8 = 0) : Rd env top x := by
  obtain ⟨l1, l2, l3⟩ := env.layout
  exact ⟨hW.heap hlo hhi, h8, fun h => by omega⟩

/-- **`RdH`'s words are read through `Fr`**: on the caller's stack (at or above `top`) or in the heap. -/
theorem RdH.rd (hW : WindowsH env top m0) (hsl : env.stackLimit.toNat ≤ top.toNat) {a : Word} {n o : Nat}
    (h : RdH env top a n) (ho : o + 8 ≤ n) (h8 : o % 8 = 0) :
    (a + BitVec.ofNat 64 o).toNat = a.toNat + o ∧ Rd env top (a + BitVec.ofNat 64 o) := by
  have := hW.heapEnd_le
  obtain ⟨ha8, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ := h
  all_goals
    have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · exact ⟨e, hW.stackObj (by omega) (by omega), by omega, fun h => by omega⟩
  · exact ⟨e, rd_heap hW (by omega) (by omega) (by omega)⟩

/-- **The column, from the precondition**: every element read through `Fr`, and fewer than `2^28` of them (its
`16 |cols|` bytes end at most at the stack window's end, `0xc0000000`). -/
theorem colAt_of (hW : WindowsH env top m0) (hsl : env.stackLimit.toNat ≤ top.toNat) {c : Word}
    (hc : cols = [] ∨ RdH env top c (16 * cols.length))
    (he : ∀ k (h : k < cols.length), EAtH m0 (c + BitVec.ofNat 64 (16 * k)) (Model.limbs cols[k])) :
    ColAt env top m0 c cols ∧ cols.length < 2 ^ 28 := by
  rcases hc with hc | hc
  · subst hc; exact ⟨fun k h => absurd h (Nat.not_lt_zero _), by decide⟩
  have := hW.heapEnd_le
  have hl : cols.length < 2 ^ 28 := by
    obtain ⟨-, (⟨-, h2⟩ | ⟨-, h2⟩)⟩ := hc <;> omega
  refine ⟨fun k hk => ⟨he k hk, (hc.rd hW hsl (o := 16 * k) (by omega) (by omega)).2, ?_⟩, hl⟩
  rw [show c + BitVec.ofNat 64 (16 * k) + 8#64 = c + BitVec.ofNat 64 (16 * k + 8) by
    have := (hc.rd hW hsl (o := 16 * k) (by omega) (by omega)).1
    addr_eq]
  exact (hc.rd hW hsl (by omega) (by omega)).2

/-- **The terms, from the `Form`'s representation**: its `Vec`'s pointer and length at `a + 8`, `a + 16`, every term
and monomial word read through `Fr` (each in a block of `bs`, in the heap). -/
theorem termsAt_of (hW : WindowsH env top m0) {a : Word} {bs : List Hole} (hF : FormAtH m0 a f bs)
    (hbs : ∀ b ∈ bs, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0) :
    ∃ ptrT, m0.getMem (a + 8#64) = ptrT ∧ m0.getMem (a + 16#64) = BitVec.ofNat 64 f.terms.length ∧
      f.terms.length < 2 ^ 64 ∧ TermsAt env top m0 ptrT f := by
  obtain ⟨cap, ptr, buf, ebs, -, hptr, hlen, hle, hcap, hfit, hbuf, hebs, hel, hbs'⟩ := hF
  have e0 : ∀ x : Word, x + BitVec.ofNat 64 0 = x := fun x => by addr_eq
  simp only [GenF.Layouts.Form.terms, e0] at hptr hlen
  simp only [GenF.Layouts.VecUsizeE.byteSize] at hfit hbuf hel
  refine ⟨ptr, hptr, hlen, by omega, fun k hk => ?_⟩
  have hlo := Nat.lt_of_lt_of_le hk hle
  -- the terms' buffer: one block of `bs`
  obtain ⟨b, rfl, hba, hbz⟩ : ∃ b : Hole, buf = [b] ∧ b.addr = ptr.toNat ∧ b.size = alignSize (40 * cap) := by
    rcases hbuf with ⟨h0, -⟩ | ⟨-, hb⟩
    · omega
    · exact hb
  obtain ⟨b1, b2, b3⟩ := hbs b (by rw [hbs']; exact List.mem_append_left _ (List.mem_singleton_self b))
  have hz : 40 * cap ≤ alignSize (40 * cap) := (Nat.le_max_left _ _).trans (le_alignUp _ _ (by decide))
  have rt : ∀ o, o + 8 ≤ 40 → o % 8 = 0 → (ptr + BitVec.ofNat 64 (40 * k) + BitVec.ofNat 64 o).toNat =
      ptr.toNat + 40 * k + o ∧ Rd env top (ptr + BitVec.ofNat 64 (40 * k) + BitVec.ofNat 64 o) := by
    intro o ho h8
    have e : (ptr + BitVec.ofNat 64 (40 * k) + BitVec.ofNat 64 o).toNat = ptr.toNat + 40 * k + o := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact ⟨e, rd_heap hW (by omega) (by omega) (by omega)⟩
  have hk' : k < ebs.length := hebs ▸ hk
  obtain ⟨⟨cap', mptr, buf', ebs', -, hp', hl', hle', hc64', hfit', hbuf', hebs', hel', hbs''⟩, he0, he1⟩ :=
    hel k hk hk'
  simp only [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.VecUsizeE.f1,
    GenF.Layouts.E.c0, GenF.Layouts.E.c1, e0] at hp' hl' he0 he1
  have a8 : ∀ x : Word, x + BitVec.ofNat 64 8 = x + 8#64 := fun _ => rfl
  have a24 : ∀ x : Word, x + BitVec.ofNat 64 24 + BitVec.ofNat 64 8 = x + 32#64 := fun x => by addr_eq
  refine ⟨mptr, hp', hl', ?_, he0, by rw [← a24]; exact he1, (rt 8 (by omega) (by omega)).2,
    (rt 16 (by omega) (by omega)).2, (rt 24 (by omega) (by omega)).2, (rt 32 (by omega) (by omega)).2,
    fun j hj => ?_⟩
  · omega
  -- the monomial's buffer: one block of `ebs[k]`, so of `bs`
  simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at hfit' hbuf' hel'
  have hj' : j < cap' := Nat.lt_of_lt_of_le hj hle'
  obtain ⟨b', rfl, hba', hbz'⟩ : ∃ b : Hole, buf' = [b] ∧ b.addr = mptr.toNat ∧ b.size = alignSize (8 * cap') := by
    rcases hbuf' with ⟨h0, -⟩ | ⟨-, hb⟩
    · omega
    · exact hb
  obtain ⟨c1, c2, c3⟩ := hbs b' (by
    rw [hbs']
    refine List.mem_append_right _ (List.mem_flatten.2 ⟨ebs[k], List.getElem_mem _, ?_⟩)
    rw [hbs'']; exact List.mem_append_left _ (List.mem_singleton_self b'))
  have hz' : 8 * cap' ≤ alignSize (8 * cap') := (Nat.le_max_left _ _).trans (le_alignUp _ _ (by decide))
  obtain ⟨⟨hn, hv⟩, -⟩ := hel' j hj (hebs' ▸ hj)
  have e : (mptr + BitVec.ofNat 64 (8 * j)).toNat = mptr.toNat + 8 * j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact ⟨hv, hn, rd_heap hW (by omega) (by omega) (by omega)⟩

set_option rv_sym.heap true in
/-- **The prologue** (labels 0 to 60): to the term loop's head (pc 138) with nothing summed, or for an empty form to
the epilogue (pc 1624) with the value zero. -/
theorem pro (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data) (hW : WindowsH env top m0)
    (hroom : env.stackLimit.toNat + 0x150 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hsp : regs .x2 = top) (hst : env.Static m0) {ptrT : Word}
    (hptr : m0.getMem (regs .x10 + 8#64) = ptrT) (hlen : m0.getMem (regs .x10 + 16#64) = BitVec.ofNat 64 f.terms.length)
    (hn64 : f.terms.length < 2 ^ 64) (rd8 : Rd env top (regs .x10 + 8#64)) (rd16 : Rd env top (regs .x10 + 16#64))
    (hT : ∀ r M, HT env f cols top regs ptrT m0 0 r M → At p i Q ret top rest 138 r M)
    (hX : ∀ r M, HX env f cols top regs m0 r M → At p i Q ret top rest 1624 r M) :
    At p i Q ret top rest 0 regs m0 := by
  rw [← hL.d_c8_d07a1b83] at hd
  have hR := hsp
  unfold At
  rv_introT hR
  rv_symTH hp stop [138, 1624]
  · exact rd16.1
  · -- the empty form
    rw [hlen] at hc
    have h0 : f.terms.length = 0 := by
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at this; exact this
    have hnil : f.terms = [] := List.eq_nil_of_length_eq_zero h0
    have hv : formEvaluateRust f cols = 0 := by unfold formEvaluateRust; rw [hnil]; rfl
    refine hX _ _ ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hv]; rfl
    · rw [hv]; rfl
    · exact fun ⟨t, ht, _⟩ => by rw [hnil] at ht; cases ht
    · simp (disch := decide) only [Saves, getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
    · repeat' refine FrameW.setMem ?_ (inFr hroom _ (by decide))
      exact FrameW.refl _ _
    · repeat' refine EnvH.static_setMem_stack ?_ (inFr hroom _ (by decide)).1
      exact hst
    · simp only [MachineState.code_setMem]
  · exact rd8.1
  · exact (hW.data_ok _ hd).1
  · exact (hW.data_ok _ hd).2
  · -- a term at least
    rw [getMem_data hd]
    · apply hT
      refine ⟨rfl, rfl, ?_, ?_, ?_, fun _ _ h => absurd h (Nat.not_lt_zero _), ?_, ?_, ?_, ?_⟩
      · rw [accK_zero]; rfl
      · rw [accK_zero]; rfl
      · rw [hlen] at hc
        rcases Nat.eq_zero_or_pos f.terms.length with h0 | h0
        · rw [h0] at hc; exact absurd rfl hc
        · exact h0
      · simp (disch := decide) only [Consts, getMem_setMem_off, MachineState.getMem_setMem_eq, hptr, hlen, and_true]
      · repeat' refine FrameW.setMem ?_ (inFr hroom _ (by decide))
        exact FrameW.refl _ _
      · repeat' refine EnvH.static_setMem_stack ?_ (inFr hroom _ (by decide)).1
        exact hst
      · simp only [MachineState.code_setMem]
    · repeat' refine EnvH.static_setMem_stack ?_ (inFr hroom _ (by decide)).1
      exact hst

end Rv64mc.ProofF.Layout.FormEval

/-- info: 'Rv64mc.ProofF.Layout.FormEval.pro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FormEval.pro

/-- info: 'Rv64mc.ProofF.Layout.FormEval.termsAt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FormEval.termsAt_of

/-- info: 'Rv64mc.ProofF.Layout.FormEval.colAt_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FormEval.colAt_of
