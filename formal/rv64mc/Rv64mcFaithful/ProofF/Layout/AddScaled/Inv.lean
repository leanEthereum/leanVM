/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Inv

  **The outer loop's invariant** of `Form::add_scaled` at its head (label 81, pc 162), after `k` terms of `other`.

  The entry (`En`): `f`, `g`, the live set `lv` and `own` at entry, `τ`, the entry's registers and memory, and
  `other`'s terms' buffer `gp`. The frame is `sp = top - 0xc0`; its slots hold the weight's limbs (and their sum),
  the end of `other`'s terms, `self`, and the saved registers (`SavedA`).

  * `Core env E k M`: the slots; the memory changed only where the contract may write (`E.W`); the allocator in
    memory, its top at most `τ + growsP 40 cap0 n + monoCost (g.take k)` (`n` the length so far); the live set
    `bs ++ lv.diff own` up to order, `bs` fresh or owned; `self` the Model's `pre f g w k`, owning `bs`, its
    capacity `capTo cap0 n`.
  * `Inv env E k r M`: `Core` and the registers at the head: `x2 = sp`, `x5 = self`, `x8` its terms' buffer,
    `x23` the `k`-th term of `other`, `x27 = 1`, with `k < |g|`.
  * `OtherT env E`: each term of `other` at entry, in a block in use the call does not own, apart from `self`'s
    header: what the search, the update and the insert read of it.

  ## Main definitions

  * `En`, `SavedA`, `Core`, `Inv`, `OtherT`

  ## Main results

  * `En.notW`: a word of a block in use the call does not own is outside its write set
  * `En.W_of_step`: a step's write set inside the contract's, the unowned blocks still in use
  * `En.W_of_mem`: a word of a block of `self` inside the contract's write set
  * `bs_pairwise`, `formAtH_setCoef`: one term's coefficient words rewritten (the update path)
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Loop

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open LeanVM.Protocol.Verifier

/-- **The entry of `add_scaled`**: the values, the ghost live set and ownership, `τ`, the registers and memory,
`other`'s terms' buffer. -/
structure En where
  f : Form
  g : Form
  lv : List Hole
  own : List Hole
  τ : Nat
  regs : Reg → Word
  m : MachineState
  gp : Nat

namespace En

/-- The frame's base. -/
abbrev sp (E : En) : Word := E.regs .x2 + 0xffffffffffffff40#64

/-- `self`'s header. -/
abbrev self (E : En) : Word := E.regs .x10

/-- The weight. -/
abbrev w (E : En) : LeanVM.Parameters.E := Model.ofLimbsW (E.regs .x12, E.regs .x13)

/-- `self`'s capacity at entry. -/
abbrev cap0 (E : En) : Nat := memNat E.m (E.regs .x10).toNat

/-- **The contract's write set**: `HeapW` at the entry with `self`'s header as `Out`. -/
abbrev W (env : EnvH) (E : En) : Word → Prop :=
  HeapW env E.lv E.own (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧
    a.toNat < (regs .x10).toNat + GenF.Layouts.Form.byteSize) E.regs E.m

/-- `self`'s terms after `k` terms of `other`. -/
abbrev pre (E : En) (k : Nat) : List (List Nat × LeanVM.Parameters.E) := AddScaled.pre E.f E.g E.w k

end En

/-- **The saved registers** in the frame at `sp`: `ra` at `sp + 0xb8`, then `s0` to `s11` down to `sp + 0x58`. -/
def SavedA (sp : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (sp + 0xb8#64) = regs .x1 ∧ M.getMem (sp + 0xb0#64) = regs .x8 ∧ M.getMem (sp + 0xa8#64) = regs .x9 ∧
    M.getMem (sp + 0xa0#64) = regs .x18 ∧ M.getMem (sp + 0x98#64) = regs .x19 ∧
    M.getMem (sp + 0x90#64) = regs .x20 ∧ M.getMem (sp + 0x88#64) = regs .x21 ∧
    M.getMem (sp + 0x80#64) = regs .x22 ∧ M.getMem (sp + 0x78#64) = regs .x23 ∧
    M.getMem (sp + 0x70#64) = regs .x24 ∧ M.getMem (sp + 0x68#64) = regs .x25 ∧
    M.getMem (sp + 0x60#64) = regs .x26 ∧ M.getMem (sp + 0x58#64) = regs .x27

/-- **The heap after `k` terms of `other`**: the allocator in memory at a top at most
`τ + growsP 40 cap0 n + monoCost (g.take k)`, the live set `bs ++ lv.diff own` up to order with `bs` fresh or
owned, `self` the Model's `pre k` owning `bs` at capacity `capTo cap0 n` (below `2^64`). -/
def HeapK (env : EnvH) (E : En) (k : Nat) (M : MachineState) : Prop :=
  ∃ (gh : LHeap) (lv bs : List Hole), AllocAt env.alloc M gh lv ∧
    gh.list.hi ≤ E.τ + growsP 40 E.cap0 (E.pre k).length + monoCost ⟨E.g.terms.take k⟩ ∧
    lv.Perm (bs ++ E.lv.diff E.own) ∧ (∀ b ∈ bs, b ∉ E.lv ∨ b ∈ E.own) ∧
    FormAtH M E.self ⟨E.pre k⟩ bs ∧ M.getMem E.self = BitVec.ofNat 64 (capTo E.cap0 (E.pre k).length) ∧
    capTo E.cap0 (E.pre k).length < 2 ^ 64

/-- **The memory after `k` terms of `other`**: the frame's slots, the static data and code, the contract's frame,
`HeapK`. -/
def Core (env : EnvH) (E : En) (k : Nat) (M : MachineState) : Prop :=
  M.getMem E.sp = E.regs .x12 ^^^ E.regs .x13 ∧
    M.getMem (E.sp + 8#64) = BitVec.ofNat 64 (E.gp + 40 * E.g.terms.length) ∧
    M.getMem (E.sp + 16#64) = E.regs .x12 ∧ M.getMem (E.sp + 24#64) = E.regs .x13 ∧
    M.getMem (E.sp + 32#64) = E.self ∧ SavedA E.sp E.regs M ∧ env.Static M ∧ M.code = E.m.code ∧
    FrameW (E.W env) E.m M ∧ HeapK env E k M

/-- **The loop's head after `k < |g|` terms of `other`**: `Core` and the registers. -/
def Inv (env : EnvH) (E : En) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Core env E k M ∧ k < E.g.terms.length ∧ r .x2 = E.sp ∧ r .x5 = E.self ∧ r .x8 = M.getMem (E.self + 8#64) ∧
    r .x23 = BitVec.ofNat 64 (E.gp + 40 * k) ∧ r .x27 = 1#64

/-- **A block the call reads and does not own**: in use at entry, not owned, apart from `self`'s header. -/
def Unowned (E : En) (c : Hole) : Prop :=
  c ∈ E.lv ∧ c ∉ E.own ∧ (E.self.toNat + 24 ≤ c.addr ∨ c.stop ≤ E.self.toNat)

/-- **`other`'s terms at entry**: term `k` at `gp + 40 k`, 8-aligned, inside an `Unowned` block, its monomial's
pointer and length, its coefficient's limbs, and its monomial's words, where any, inside an `Unowned` block. -/
def OtherT (E : En) : Prop :=
  ∀ k (hk : k < E.g.terms.length), (E.gp + 40 * k) % 8 = 0 ∧
    (∃ c, Unowned E c ∧ c.addr ≤ E.gp + 40 * k ∧ E.gp + 40 * k + 40 ≤ c.stop) ∧
    ∃ pb, E.m.getMem (BitVec.ofNat 64 (E.gp + 40 * k) + 8#64) = BitVec.ofNat 64 pb ∧
      E.m.getMem (BitVec.ofNat 64 (E.gp + 40 * k) + 16#64) = BitVec.ofNat 64 E.g.terms[k].1.length ∧
      E.m.getMem (BitVec.ofNat 64 (E.gp + 40 * k) + 24#64) = (Model.limbs E.g.terms[k].2).1 ∧
      E.m.getMem (BitVec.ofNat 64 (E.gp + 40 * k) + 32#64) = (Model.limbs E.g.terms[k].2).2 ∧
      (E.g.terms[k].1 = [] ∨ UsizesAt E.m pb E.g.terms[k].1 ∧
        ∃ c, Unowned E c ∧ c.addr ≤ pb ∧ pb + 8 * E.g.terms[k].1.length ≤ c.stop)

/-- **The blocks of `bs` are pairwise apart**, `bs` a part of the live set. -/
theorem bs_pairwise {env : EnvH} {gh : LHeap} {lv bs X : List Hole} {M : MachineState}
    (hA : AllocAt env.alloc M gh lv) (hp : lv.Perm (bs ++ X)) : bs.Pairwise Disj :=
  (List.pairwise_append.1 ((hp.pairwise_iff fun h => Or.symm h).1
    (List.pairwise_append.1 hA.1.2.2.1.disj).2.1)).1

/-- **One coefficient updated**: the `Form` at `a` with the term `idx`'s coefficient words (at `+24`, `+32` of the
term) the limbs of `e`, every other word of its header and blocks kept. -/
theorem formAtH_setCoef {M M' : MachineState} {a : Word} {ts : List (List Nat × LeanVM.Parameters.E)}
    {bs : List Hole} (h : FormAtH M a ⟨ts⟩ bs) (hpw : bs.Pairwise Disj) {idx : Nat} (hidx : idx < ts.length)
    (hhdr : ∀ b ∈ bs, b.stop ≤ a.toNat ∨ a.toNat + 24 ≤ b.addr) (ha : a.toNat + 24 < 2 ^ 64)
    {e : LeanVM.Parameters.E}
    (hk : ∀ y : Word, y ≠ M.getMem (a + 8#64) + BitVec.ofNat 64 (40 * idx + 24) →
      y ≠ M.getMem (a + 8#64) + BitVec.ofNat 64 (40 * idx + 32) →
      InBlocks bs y ∨ (a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 24) → M'.getMem y = M.getMem y)
    (h24 : M'.getMem (M.getMem (a + 8#64) + BitVec.ofNat 64 (40 * idx + 24)) = (Model.limbs e).1)
    (h32 : M'.getMem (M.getMem (a + 8#64) + BitVec.ofNat 64 (40 * idx + 32)) = (Model.limbs e).2) :
    FormAtH M' a ⟨ts.set idx (ts[idx].1, e)⟩ bs := by
  have z : ∀ x : Word, x + BitVec.ofNat 64 GenF.Layouts.Form.terms = x := fun x => BitVec.add_zero x
  have hdr := h
  unfold FormAtH at h ⊢
  rw [z] at h ⊢
  obtain ⟨cap, buf, ebs, hc, hl, hle, hlt, hov, hbuf, harr, rfl⟩ := VecAtH.arr h
  have e8 : BitVec.ofNat 64 GenF.Layouts.Vec.ptr = 8#64 := rfl
  rw [e8] at hov hbuf harr
  generalize hP : M.getMem (a + 8#64) = P at hov hbuf harr hk h24 h32
  simp only at hidx hle hl
  simp only [GenF.Layouts.VecUsizeE.byteSize] at hbuf hov harr
  have hcap : cap ≠ 0 := by omega
  obtain ⟨bb, rfl, hba, hbs⟩ :
      ∃ bb : Hole, buf = [bb] ∧ bb.addr = P.toNat ∧ bb.size = alignSize (40 * cap) := by
    rcases hbuf with ⟨h0, -⟩ | ⟨-, hb⟩
    · omega
    · exact hb
  have hal := Rv64mc.ProofF.Layout.le_alignSize' (40 * cap)
  have hov' : P.toNat + 40 * cap < 2 ^ 64 := hov
  have hic : idx + 1 ≤ cap := by omega
  have hbd : ∀ x ∈ ebs.flatten, Disj bb x := (List.pairwise_cons.1 hpw).1
  have hhb := hhdr bb (List.mem_cons_self ..)
  simp only [Hole.stop] at hhb
  -- the two coefficient words lie inside the buffer
  have t24 : (P + BitVec.ofNat 64 (40 * idx + 24)).toNat = P.toNat + 40 * idx + 24 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have t32 : (P + BitVec.ofNat 64 (40 * idx + 32)).toNat = P.toNat + 40 * idx + 32 := by
    rw [toNat_add_ofNat (by omega)]; omega
  -- a word of an element's block is neither coefficient word
  have hblk : ∀ y, InBlocks ebs.flatten y → y ≠ P + BitVec.ofNat 64 (40 * idx + 24) ∧
      y ≠ P + BitVec.ofNat 64 (40 * idx + 32) := fun y ⟨x, hx, hm⟩ => by
    have := hbd x hx
    simp only [Disj, Hole.Mem, Hole.stop] at this hm
    exact ⟨Tactic.ne_of_toNat (by rw [t24]; omega), Tactic.ne_of_toNat (by rw [t32]; omega)⟩
  have kb : ∀ y, InBlocks ebs.flatten y → M'.getMem y = M.getMem y := fun y hy =>
    hk y (hblk y hy).1 (hblk y hy).2 (.inl (let ⟨x, hx, hm⟩ := hy; ⟨x, List.mem_cons_of_mem _ hx, hm⟩))
  have kh : ∀ o, o < 24 → M'.getMem (a + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o) := fun o ho => by
    have eo : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat (by omega)
    exact hk _ (Tactic.ne_of_toNat (by rw [eo, t24]; omega)) (Tactic.ne_of_toNat (by rw [eo, t32]; omega))
      (.inr ⟨by omega, by omega⟩)
  refine VecAtH.of_arr (ptr := P) (cap := cap) (buf := [bb]) (ebs := ebs) ?_ ?_ ?_
    (by simp only [List.length_set]; exact hle) hlt hov ?_ ⟨?_, fun j hj hj' => ?_⟩
  · rw [kh 0 (by omega)]; exact hc
  · rw [e8, kh 8 (by omega)]; exact hP
  · rw [List.length_set, kh 16 (by omega)]; exact hl
  · exact .inr ⟨by show 0 < 40 * cap; omega, bb, rfl, hba, hbs⟩
  · rw [List.length_set]; exact harr.1
  simp only [GenF.Layouts.VecUsizeE.byteSize]
  rw [List.length_set] at hj
  have ej : (P + BitVec.ofNat 64 (40 * j)).toNat = P.toNat + 40 * j := by rw [toNat_add_ofNat (by omega)]
  have hel := harr.2 j hj hj'
  rw [List.getElem_set]
  split
  · rename_i hji
    subst hji
    obtain ⟨h1, -, -⟩ := hel
    refine ⟨?_, ?_, ?_⟩
    · refine Rv64mc.ProofF.Layout.usizeVecAtH_move h1 ?_ ?_ ?_ fun y hy => kb y
        (Rv64mc.ProofF.Layout.inBlocks_flatten hj' hy)
      all_goals
        simp only [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
          Rv64mc.ProofF.Layout.addN]
        refine hk _ (Tactic.ne_of_toNat ?_) (Tactic.ne_of_toNat ?_) (.inl ⟨bb, List.mem_cons_self .., ?_⟩)
      all_goals
        first
        | (rw [toNat_add_ofNat (by omega), t24]; omega)
        | (rw [toNat_add_ofNat (by omega), t32]; omega)
        | (simp only [Hole.Mem, Hole.stop]; rw [toNat_add_ofNat (by omega)]; omega)
    · simp only [GenF.Layouts.VecUsizeE.f1, GenF.Layouts.E.c0, Rv64mc.ProofF.Layout.addN]
      exact h24
    · simp only [GenF.Layouts.VecUsizeE.f1, GenF.Layouts.E.c1, Rv64mc.ProofF.Layout.addN]
      exact h32
  · rename_i hji
    refine Rv64mc.ProofF.Layout.termAtH_congr hel (by omega) (fun y hy1 hy2 => ?_) fun y hy => kb y
      (Rv64mc.ProofF.Layout.inBlocks_flatten hj' hy)
    rw [ej] at hy1 hy2
    have hne : idx < j ∨ j < idx := by omega
    exact hk y (Tactic.ne_of_toNat (by rw [t24]; omega)) (Tactic.ne_of_toNat (by rw [t32]; omega))
      (.inl ⟨bb, List.mem_cons_self .., by simp only [Hole.Mem, Hole.stop]; omega⟩)

namespace En

variable {env : EnvH} {E : En}

/-- **A word of an `Unowned` block in the heap is outside the contract's write set.** -/
theorem notW (hl : env.alloc.top ≤ env.stackLimit.toNat)
    (hs : env.alloc.top ≤ env.alloc.heap) {c : Hole} (hc : Unowned E c) (hct : c.stop ≤ env.alloc.top)
    {y : Word} (hy : c.Mem y.toNat) : ¬ E.W env y := by
  obtain ⟨h1, h2, h3⟩ := hc
  simp only [Hole.Mem] at hy
  simp only [En.self] at h3
  rintro (⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨-, -, hp⟩)
  · omega
  · simp only [GenF.Layouts.Form.byteSize] at a2; omega
  · omega
  · exact hp ⟨c, h1, h2, hy⟩

/-- **A step's write set is inside the contract's**, from a frame no higher than the entry's, while every unowned
block in use at entry is still in use. -/
theorem W_of_step {lv : List Hole} {sp a : Word} (hsp : sp.toNat ≤ (E.regs .x2).toNat)
    (hlv : ∀ c ∈ E.lv, c ∉ E.own → c ∈ lv) (h : StepW env lv sp a) : E.W env a := by
  rcases h with ⟨h1, h2⟩ | h | h | ⟨h1, h2, hp⟩
  · exact .inl ⟨h1, by omega⟩
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨c, hc, hco, hm⟩ => hp ⟨c, hlv c hc hco, by simp, hm⟩⟩))

/-- **A word of a block of `bs` is inside the contract's write set**: the blocks in use are apart, and those of
`bs` are fresh or owned. -/
theorem W_of_mem {gh : LHeap} {lv bs : List Hole} {M : MachineState} (hA : AllocAt env.alloc M gh lv)
    (hp : lv.Perm (bs ++ E.lv.diff E.own)) (hbs : ∀ b ∈ bs, b ∉ E.lv ∨ b ∈ E.own) {b : Hole} (hb : b ∈ bs)
    {y : Word} (hy : b.Mem y.toNat) : E.W env y := by
  have hbl : b ∈ lv := hp.mem_iff.2 (List.mem_append_left _ hb)
  have hk := hA.1.2.2.1.block b hbl
  rw [hA.1.1, hA.1.2.1] at hk
  simp only [Hole.Mem, Hole.stop] at hy hk
  refine .inr (.inr (.inr ⟨by omega, by omega, fun ⟨c, hc, hco, hm⟩ => ?_⟩))
  have hcl : c ∈ lv := hp.mem_iff.2 (List.mem_append_right _ (List.mem_diff_of_mem hc hco))
  by_cases e : b = c
  · subst e; rcases hbs b hb with h | h
    · exact h hc
    · exact hco h
  · have := live_disj hA hbl hcl e
    simp only [Disj, Hole.Mem, Hole.stop] at this hm
    omega

end En

end Rv64mc.ProofF.Layout.AddScaled
