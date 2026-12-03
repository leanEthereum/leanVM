/-
  Rv64mcFaithful.ProofF.Layout.Col.Tail

  **`verifier::layout::col` from label 28** (`tail`), after the first allocation and the store of `index`: the call
  of `E::pow`, the second allocation (40 bytes), the stores of the term and of the `Form`'s header, the return. Its
  post is `PostX` (both blocks in use, `colRust` at the slot), its stop `StopX`.

  The run's large context makes every `omega` and every unification over the final memory costly, so the side goals
  after the run are closed by lemmas over a named memory: `memF` (the return's) and `memS` (before the slot's
  stores, where the executor reads the saved registers), folded by `rw [memF_def]`, `rw [memS_def]` (the kernel
  then never unfolds the stores), with every numeric fact the goals share computed once before the run. `memF`,
  `memS`, `memF_frame`, `memS_saved` and the `blk_*` lemmas also serve `prod`, whose return stores the same words
  with the monomial's length `n = 2`.

  ## Main definitions

  * `Wc`, `PostX`, `StopX`, `mem0`, `Saved`, `SlotAt`, `memF`, `memS`

  ## Main results

  * `affW_wc`, `not_affW_live`, `memS_keep`, `memF_frame`, `memF_post`, `blk_win`, `blk_al`, `blk_static`,
    `frame_m2`, `p1_kept`, `memS_saved`
  * `tail`
-/

import Rv64mcFaithful.ProofF.Layout.Defs
import Rv64mcFaithful.ProofF.Layout.Callees
import Rv64mcFaithful.ProofF.Layout.FormLemmas
import Rv64mcFaithful.ProofF.Alloc.RustAlloc
import Rv64mc.GenF.Tmpl.Verifier.Layout.Col
import Rv64mc.Model.Extra.Layout

namespace Rv64mc.ProofF.Layout.Col

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.ProofF.Alloc.RustAlloc (args4 not_affW)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Layout.Hyp
open Rv64mc.GenF.Verifier.Layout.Col (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need needP : Nat}

/-- `col`'s write set: `HeapW` owning nothing, with the result's slot as `Out`. -/
abbrev Wc (env : EnvH) (live : List Hole) : (Reg → Word) → MachineState → Word → Prop :=
  HeapW env live [] FormOut

/-- **`col`'s exact result** from the ghost allocator `h`: the monomial's block `⟨q1, 16⟩` and the terms'
`⟨q2, 40⟩` new, the allocator in memory with both in use and its top at most `h`'s plus their sizes, and `colRust`
at `a0`
owning them. -/
def PostX (env : EnvH) (h : LHeap) (live : List Hole) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ∃ (q1 q2 : Nat) (g2 : LHeap), AllocAt env.alloc m' g2 (⟨q2, 40⟩ :: ⟨q1, 16⟩ :: live) ∧
    g2.list.hi ≤ h.list.hi + 56 ∧ (⟨q1, 16⟩ : Hole) ∉ live ∧
    (⟨q2, 40⟩ : Hole) ∉ (⟨q1, 16⟩ : Hole) :: live ∧
    FormAtH m' (regs .x10) (Model.colRust (regs .x11).toNat (regs .x12).toNat) [⟨q2, 40⟩, ⟨q1, 16⟩]

/-- **`col`'s stop**: `ABORT`, where the first allocation fails or, after it, the second. -/
def StopX (env : EnvH) (h : LHeap) (live : List Hole) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word)
    (_m' : MachineState) : Prop :=
  r' .x10 = 2 ∧ (galloc h 8 8 = none ∨ ∃ q g, galloc h 8 8 = some (q, g) ∧
    GhostOk env.alloc g (⟨q, 16⟩ :: live) ∧ g.list.hi ≤ h.list.hi + 16 ∧ galloc g 40 8 = none)

/-- The memory after the prologue: `ra`, `s0` to `s5` saved. -/
def mem0 (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
    (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem
    (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64) (regs .x20)).setMem
    (top + 18446744073709551560#64) (regs .x21)

/-- The saved registers' words, as `mem0` stores them. -/
def Saved (top ret : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    M.getMem (top + 18446744073709551560#64) = regs .x21

/-- **Where `col`'s result slot lies**, as numbers: above the frame, or inside a block in use. -/
def SlotAt (live : List Hole) (top : Word) (s : Nat) : Prop :=
  (top.toNat ≤ s ∧ s + 24 ≤ 0xc0000000) ∨
    ∃ c ∈ live, c ∉ ([] : List Hole) ∧ c.addr ≤ s ∧ s + 24 ≤ c.stop

/-- **`allocate_first_fit`'s write set inside `col`'s**: its result's three words on the frame, `self`'s `next` in
the allocator's static, the holes (free at the call, so in no block in use). -/
theorem affW_wc {env : EnvH} {live lv : List Hole} {regs : Reg → Word} {m : MachineState} {g : LHeap}
    (hg : GhostOk env.alloc g lv) (hl : ∀ c ∈ live, c ∈ lv) {sl s8 al sz : Word} {M : MachineState} {a : Word}
    (h1 : env.stackLimit.toNat ≤ sl.toNat) (h2 : sl.toNat + 24 ≤ (regs .x2).toNat)
    (h3 : env.alloc.heap ≤ s8.toNat) (h4 : s8.toNat + 16 ≤ env.alloc.heap + env.alloc.statSize)
    (ha : AffW g.list.holes (args4 sl s8 al sz) M a) : Wc env live regs m a := by
  have t8 : (8 : Word).toNat = 8 := rfl
  have t16 : (16 : Word).toNat = 16 := rfl
  have hx := (regs .x2).isLt
  have := env.stat_le_stack
  have := env.stackLimit.isLt
  simp only [AffW, args4] at ha
  rcases ha with ha | ha | ha | ha | ⟨g0, hg0, hm⟩
  · subst ha; exact HeapW.stack h1 (by omega)
  · subst ha; exact HeapW.stack (by rw [BitVec.toNat_add, t8]; omega) (by rw [BitVec.toNat_add, t8]; omega)
  · subst ha; exact HeapW.stack (by rw [BitVec.toNat_add, t16]; omega) (by rw [BitVec.toNat_add, t16]; omega)
  · subst ha; exact HeapW.static (by rw [BitVec.toNat_add, t8]; omega) (by rw [BitVec.toNat_add, t8]; omega)
  · obtain ⟨b1, b2, b3⟩ := hole_free hg hg0 hm
    exact HeapW.free b1 b2 fun c hc => b3 c (hl c hc)

/-- **A word of a block in use is outside `allocate_first_fit`'s write set**, its result and `self` above the
heap. -/
theorem not_affW_live {env : EnvH} {g : LHeap} {lv : List Hole} (hg : GhostOk env.alloc g lv) {c : Hole}
    (hc : c ∈ lv) {sl s8 al sz : Word} {M : MachineState} {a : Word} (hm : c.Mem a.toNat)
    (h1 : env.alloc.top ≤ sl.toNat) (h2 : sl.toNat + 24 < 2 ^ 64) (h3 : env.alloc.top ≤ s8.toNat)
    (h4 : s8.toNat + 16 < 2 ^ 64) : ¬ AffW g.list.holes (args4 sl s8 al sz) M a := by
  have t8 : (8 : Word).toNat = 8 := rfl
  have t16 : (16 : Word).toNat = 16 := rfl
  have hk := hg.2.2.1.block c hc
  rw [hg.2.1] at hk
  simp only [Hole.Mem, Hole.stop] at hm hk
  simp only [AffW, args4]
  rintro (ha | ha | ha | ha | ⟨g0, hg0, hgm⟩)
  · subst ha; omega
  · subst ha; rw [BitVec.toNat_add, t8] at hm; omega
  · subst ha; rw [BitVec.toNat_add, t16] at hm; omega
  · subst ha; rw [BitVec.toNat_add, t8] at hm; omega
  · exact live_not_hole hg hc (by simp only [Hole.Mem, Hole.stop]; omega) g0 hg0 hgm

/-! ## The memory at the return -/

/-- **The memory at `col`'s return**, from `m2` (the second allocation's): the coefficient's high limb, `used`, the
monomial's header and the low limb in the terms' buffer `p2`, then the `Form`'s header at `s`. -/
def memF (m2 : MachineState) (A p2 p1 s v n c0 c1 : Word) : MachineState :=
  ((((((((m2.setMem (p2 + 32#64) c1).setMem A v).setMem p2 n).setMem (p2 + 8#64) p1).setMem (p2 + 16#64)
    n).setMem (p2 + 24#64) c0).setMem s 1#64).setMem (s + 8#64) p2).setMem (s + 16#64) 1#64

/-- `memF` before the stores into the result's slot: the memory the executor reads the saved registers from (it
moves a load past the slot's stores itself). -/
def memS (m2 : MachineState) (A p2 p1 v n c0 c1 : Word) : MachineState :=
  (((((m2.setMem (p2 + 32#64) c1).setMem A v).setMem p2 n).setMem (p2 + 8#64) p1).setMem (p2 + 16#64)
    n).setMem (p2 + 24#64) c0

/-- `memF` folded: rewriting the return's memory into it keeps the kernel from unfolding the stores. -/
theorem memF_def (m2 : MachineState) (A p2 p1 s v n c0 c1 : Word) :
    ((((((((m2.setMem (p2 + 32#64) c1).setMem A v).setMem p2 n).setMem (p2 + 8#64) p1).setMem (p2 + 16#64)
      n).setMem (p2 + 24#64) c0).setMem s 1#64).setMem (s + 8#64) p2).setMem (s + 16#64) 1#64 =
      memF m2 A p2 p1 s v n c0 c1 := rfl

/-- `memS` folded. -/
theorem memS_def (m2 : MachineState) (A p2 p1 v n c0 c1 : Word) :
    (((((m2.setMem (p2 + 32#64) c1).setMem A v).setMem p2 n).setMem (p2 + 8#64) p1).setMem (p2 + 16#64)
      n).setMem (p2 + 24#64) c0 = memS m2 A p2 p1 v n c0 c1 := rfl

theorem toNat_add_lit {w : Word} {k : Nat} (h : w.toNat + k < 2 ^ 64) :
    (w + BitVec.ofNat 64 k).toNat = w.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **A word the stores into the terms' buffer and `used` miss is `m2`'s.** -/
theorem memS_keep {m2 : MachineState} {A p2 p1 v n c0 c1 a : Word} (hp2 : p2.toNat + 40 < 2 ^ 64)
    (h1 : a.toNat < p2.toNat ∨ p2.toNat + 40 ≤ a.toNat) (h2 : a.toNat ≠ A.toNat) :
    (memS m2 A p2 p1 v n c0 c1).getMem a = m2.getMem a := by
  have k8 := toNat_add_lit (w := p2) (k := 8) (by omega)
  have k16 := toNat_add_lit (w := p2) (k := 16) (by omega)
  have k24 := toNat_add_lit (w := p2) (k := 24) (by omega)
  have k32 := toNat_add_lit (w := p2) (k := 32) (by omega)
  unfold memS
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [k24]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [k16]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [k8]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [k32]; omega))]

/-- **The run's writes are `col`'s**: the frame to `m2`, then the new block's words, `used`, the result's slot. -/
theorem memF_frame {env : EnvH} {live lv : List Hole} {regs : Reg → Word} {m m2 : MachineState} {g : LHeap}
    {A p2 p1 v n c0 c1 : Word} {q2 : Nat} (hF : FrameW (Wc env live regs m) m m2)
    (hg : GhostOk env.alloc g (⟨q2, 40⟩ :: lv)) (hb : (⟨q2, 40⟩ : Hole) ∉ lv) (hl : ∀ c ∈ live, c ∈ lv)
    (hq2 : p2.toNat = q2) (hA : A.toNat = env.alloc.heap) (hst : 0 < env.alloc.statSize)
    (hs : (regs .x10).toNat + 24 < 2 ^ 64) :
    FrameW (Wc env live regs m) m (memF m2 A p2 p1 (regs .x10) v n c0 c1) := by
  have := env.layout
  have := env.staticLo.isLt
  have hk := hg.2.2.1.block _ (List.mem_cons_self ..)
  rw [hg.1, hg.2.1] at hk
  simp only [Hole.stop] at hk
  have hfree : ∀ a : Word, q2 ≤ a.toNat → a.toNat < q2 + 40 → Wc env live regs m a := fun a h1 h2 =>
    HeapW.free (by omega) (by omega) fun c hc => fresh_not_mem hg hb
      (show Hole.Mem ⟨q2, 40⟩ a.toNat by simp only [Hole.Mem, Hole.stop]; omega) c (hl c hc)
  have k8 := toNat_add_lit (w := p2) (k := 8) (by omega)
  have k16 := toNat_add_lit (w := p2) (k := 16) (by omega)
  have k24 := toNat_add_lit (w := p2) (k := 24) (by omega)
  have k32 := toNat_add_lit (w := p2) (k := 32) (by omega)
  have s8 := toNat_add_lit (w := regs .x10) (k := 8) (by omega)
  have s16 := toNat_add_lit (w := regs .x10) (k := 16) (by omega)
  have hout : ∀ a : Word, (regs .x10).toNat ≤ a.toNat → a.toNat < (regs .x10).toNat + 24 →
      Wc env live regs m a := fun a h1 h2 => HeapW.out ⟨h1, h2⟩
  exact ((((((((hF.setMem (hfree (p2 + 32#64) (by omega) (by omega))).setMem
    (HeapW.static (a := A) (by omega) (by omega))).setMem (hfree p2 (by omega) (by omega))).setMem
    (hfree (p2 + 8#64) (by omega) (by omega))).setMem (hfree (p2 + 16#64) (by omega) (by omega))).setMem
    (hfree (p2 + 24#64) (by omega) (by omega))).setMem
    (hout (regs .x10) (le_refl _) (by omega))).setMem (hout (regs .x10 + 8#64) (by omega) (by omega))).setMem
    (hout (regs .x10 + 16#64) (by omega) (by omega))

/-- **`col`'s result at the return**: the allocator in memory with the two blocks in use (`used` stored first, the
other stores into the new block and the slot), and `colRust` at the slot. -/
theorem memF_post {env : EnvH} {h g' g'' : LHeap} {live : List Hole} {regs r' : Reg → Word}
    {m m2 : MachineState} {A p2 p1 v : Word} {q q2 : Nat} {top : Word}
    (hA2 : AllocAt env.alloc (m2.setMem A v) g'' (⟨q2, 40⟩ :: ⟨q, 16⟩ :: live))
    (hg1 : GhostOk env.alloc g' (⟨q, 16⟩ :: live)) (hfresh : (⟨q, 16⟩ : Hole) ∉ live)
    (hfresh2 : (⟨q2, 40⟩ : Hole) ∉ (⟨q, 16⟩ : Hole) :: live)
    (hhi : g'.list.hi ≤ h.list.hi + 16) (hhi2 : g''.list.hi ≤ g'.list.hi + 40)
    (hq2 : p2.toNat = q2) (hp1 : p1.toNat = q) (hA : A.toNat = env.alloc.heap) (hAt : env.alloc.top ≤ A.toNat)
    (hAs : A.toNat < env.alloc.heap + env.alloc.statSize) (htop : env.alloc.top ≤ top.toNat)
    (hst : env.alloc.heap + env.alloc.statSize ≤ top.toNat)
    (hsl : SlotAt live top (regs .x10).toNat) (hm2 : m2.getMem p1 = regs .x11) :
    PostX env h live regs m r' (memF m2 A p2 p1 (regs .x10) v 1#64 (Model.ePow (2#64, 0#64) (regs .x12)).1
      (Model.ePow (2#64, 0#64) (regs .x12)).2) := by
  have := env.layout
  have := env.staticLo.isLt
  have hk2 := hA2.1.2.2.1.block _ (List.mem_cons_self ..)
  have hk1 := hg1.2.2.1.block _ (List.mem_cons_self ..)
  rw [hA2.1.1, hA2.1.2.1] at hk2
  rw [hg1.1, hg1.2.1] at hk1
  simp only [Hole.stop, minSize] at hk1 hk2
  have hd12 := fresh_apart hA2.1 (c := ⟨q, 16⟩) (List.mem_cons_self ..)
  have hds1 := hdr_apart hg1 hfresh (fun c hc => hc) (n := 24) (by decide) htop hsl
  have hds2 := hdr_apart hA2.1 hfresh2 (fun c hc => List.mem_cons_of_mem _ hc) (n := 24) (by decide) htop hsl
  simp only [Hole.stop] at hd12 hds1 hds2
  have hsr : (top.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000) ∨
      (env.alloc.bottom ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ env.alloc.top) := by
    rcases hsl with h1 | ⟨c, hc, -, h1, h2⟩
    · exact .inl h1
    · have hk := hg1.2.2.1.block c (List.mem_cons_of_mem _ hc)
      rw [hg1.1, hg1.2.1] at hk
      exact .inr ⟨by omega, by simp only [Hole.stop] at h2 hk; omega⟩
  have hs24 : (regs .x10).toNat + 24 < 2 ^ 64 := by omega
  have k8 := toNat_add_lit (w := p2) (k := 8) (by omega)
  have k16 := toNat_add_lit (w := p2) (k := 16) (by omega)
  have k24 := toNat_add_lit (w := p2) (k := 24) (by omega)
  have k32 := toNat_add_lit (w := p2) (k := 32) (by omega)
  have s8 := toNat_add_lit (w := regs .x10) (k := 8) (by omega)
  have s16 := toNat_add_lit (w := regs .x10) (k := 16) (by omega)
  unfold memF
  rw [setMem_comm (s := m2) (Tactic.ne_of_toNat (by rw [k32]; omega))]
  refine ⟨q, q2, g'', ?_, by omega, hfresh, hfresh2, ?_⟩
  · refine allocAt_keep' (W := fun a => (q2 ≤ a.toNat ∧ a.toNat < q2 + 40) ∨
        ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24)) hA2 ?_ ?_
    · refine FrameW.setMem (FrameW.setMem (FrameW.setMem (FrameW.setMem (FrameW.setMem (FrameW.setMem
        (FrameW.setMem (FrameW.setMem (FrameW.refl _ _) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
      all_goals first | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr ⟨by omega, by omega⟩
    intro a ha
    refine ⟨by rcases ha with ha | ha <;> rcases hsr with hs | hs <;> omega, fun g0 hg0 hm => ?_⟩
    rcases ha with ha | ha
    · exact live_not_hole hA2.1 (List.mem_cons_self ..)
        (show Hole.Mem ⟨q2, 40⟩ a.toNat by simp only [Hole.Mem, Hole.stop]; omega) g0 hg0 hm
    · rcases hsl with ⟨hs1, -⟩ | ⟨c, hc, -, hc1, hc2⟩
      · have := (hA2.1.2.2.1.hole g0 hg0).2.2.2.2
        rw [hA2.1.2.1] at this
        simp only [Hole.Mem, Hole.stop] at hm this
        omega
      · exact live_not_hole hA2.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
          (show c.Mem a.toNat by simp only [Hole.Mem, Hole.stop] at hc2 ⊢; omega) g0 hg0 hm
  · show FormAtH _ _ ⟨[([(regs .x11).toNat], Model.gpowRust (BitVec.ofNat 64 (regs .x12).toNat))]⟩ _
    refine formAtH_single (q2 := p2) (q1 := p1) hq2 hp1 (show alignSize (8 * 1) = 16 by decide) (by simp)
      (by simp only [List.length_singleton]; omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp (disch := (apply Tactic.ne_of_toNat; (try simp only [k8, k16, k24, k32, s8, s16]); omega))
      only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, List.length_singleton,
      Model.limbs_gpowRust, BitVec.ofNat_toNat, BitVec.setWidth_eq, Model.eGen]
    intro k hk
    obtain rfl : k = 0 := by simpa using hk
    refine ⟨(regs .x11).isLt, ?_⟩
    simp only [Nat.mul_zero, word_add_zero, List.getElem_cons_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp (disch := (apply Tactic.ne_of_toNat; (try simp only [k8, k16, k24, k32, s8, s16]); omega))
      only [MachineState.getMem_setMem_ne]
    exact hm2

/-! ## The run's side facts, outside its large context -/

/-- A word of the new 40-byte block at `p` (`k` bytes in) is in a window. -/
theorem blk_win {env : EnvH} {top : Word} {m : MachineState} (hw : WindowsH env top m) {p : Word} {q k : Nat}
    (hp : p.toNat = q) (hb : env.alloc.bottom ≤ q) (ht : q + 40 ≤ env.alloc.top) (hk : k ≤ 32) :
    inWindow (p + BitVec.ofNat 64 k) 8 = true := by
  have := hw.heapEnd_le
  exact hw.heap (by rw [toNat_add_lit (by omega)]; omega) (by rw [toNat_add_lit (by omega)]; omega)

theorem blk_win0 {env : EnvH} {top : Word} {m : MachineState} (hw : WindowsH env top m) {p : Word} {q : Nat}
    (hp : p.toNat = q) (hb : env.alloc.bottom ≤ q) (ht : q + 40 ≤ env.alloc.top) : inWindow p 8 = true :=
  hw.heap (by omega) (by omega)

/-- A word of the new block is 8-aligned. -/
theorem blk_al {p : Word} {q k : Nat} (hp : p.toNat = q) (h8 : q % 8 = 0) (ht : q + 40 < 2 ^ 64) (hk : k ≤ 32)
    (hk8 : k % 8 = 0) : (p + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  rw [toNat_add_lit (by omega)]; omega

/-- A word of the new block is below the static data. -/
theorem blk_static {env : EnvH} {p : Word} {q k : Nat} (hp : p.toNat = q) (ht : q + 40 ≤ env.alloc.top)
    (hk : k ≤ 32) : (p + BitVec.ofNat 64 k).toNat < env.staticLo.toNat ∨
      env.staticHi.toNat ≤ (p + BitVec.ofNat 64 k).toNat := by
  have := env.layout
  have := env.staticLo.isLt
  exact .inl (by rw [toNat_add_lit (by omega)]; omega)

theorem blk_static0 {env : EnvH} {p : Word} {q : Nat} (hp : p.toNat = q) (ht : q + 40 ≤ env.alloc.top) :
    p.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ p.toNat := by
  have := env.layout
  exact .inl (by omega)

/-- **The frame to the second allocation's return**: the first half's, `E::pow`'s stack, `allocate_first_fit`'s. -/
theorem frame_m2 {env : EnvH} {live lv : List Hole} {regs : Reg → Word} {m M1 M m2 : MachineState} {g : LHeap}
    {sp sl s8 al sz : Word} (hF1 : FrameW (Wc env live regs m) m M1)
    (hpf : FrameW (fun a => StackW env sp (fun _ => False) a) M1 M) (h0 : sp.toNat ≤ (regs .x2).toNat)
    (hfr2 : FrameW (AffW g.list.holes (args4 sl s8 al sz) M) M m2)
    (hg : GhostOk env.alloc g lv) (hl : ∀ c ∈ live, c ∈ lv) (h1 : env.stackLimit.toNat ≤ sl.toNat)
    (h2 : sl.toNat + 24 ≤ (regs .x2).toNat) (h3 : env.alloc.heap ≤ s8.toNat)
    (h4 : s8.toNat + 16 ≤ env.alloc.heap + env.alloc.statSize) : FrameW (Wc env live regs m) m m2 :=
  (hF1.trans hpf fun a ha => by
    rcases ha with ha | ha
    · exact HeapW.stack ha.1 (by omega)
    · exact ha.elim).trans hfr2 fun a ha => affW_wc hg hl h1 h2 h3 h4 ha

/-- **The monomial's word, kept** by `E::pow` (its stack) and `allocate_first_fit` (a block in use). -/
theorem p1_kept {env : EnvH} {M1 M m2 : MachineState} {g : LHeap} {c : Hole} {lv : List Hole}
    {sp sl s8 al sz p1 x : Word} (hpf : FrameW (fun a => StackW env sp (fun _ => False) a) M1 M)
    (hfr2 : FrameW (AffW g.list.holes (args4 sl s8 al sz) M) M m2) (hg : GhostOk env.alloc g (c :: lv))
    (hm : c.Mem p1.toNat) (h1 : env.alloc.top ≤ sl.toNat) (h2 : sl.toNat + 24 < 2 ^ 64)
    (h3 : env.alloc.top ≤ s8.toNat) (h4 : s8.toNat + 16 < 2 ^ 64) (h5 : env.alloc.top ≤ env.stackLimit.toNat)
    (hm1 : M1.getMem p1 = x) : m2.getMem p1 = x := by
  have hk := hg.2.2.1.block c (List.mem_cons_self ..)
  rw [hg.2.1] at hk
  simp only [Hole.Mem, Hole.stop] at hm hk
  rw [hfr2 p1 (not_affW_live hg (List.mem_cons_self ..) (by simp only [Hole.Mem, Hole.stop]; omega) h1 h2 h3 h4),
    hpf p1 fun hs => by rcases hs with hs | hs <;> omega]
  exact hm1

/-- **The saved registers at the return**, through `E::pow`, `allocate_first_fit` and the stores into the new
block (`memS`: the executor reads them past the slot's stores). -/
theorem memS_saved {env : EnvH} {top ret : Word} {regs : Reg → Word} {M1 M m2 : MachineState} {holes : List Hole}
    {sp sl s8 al sz A p2 p1 v n c0 c1 : Word} (hpf : FrameW (fun a => StackW env sp (fun _ => False) a) M1 M)
    (hfr2 : FrameW (AffW holes (args4 sl s8 al sz) M) M m2) (hsv : Saved top ret regs M1)
    (hsp : sp.toNat ≤ top.toNat - 56) (hsl : sl.toNat + 24 ≤ top.toNat - 56)
    (hs8 : s8.toNat + 16 ≤ top.toNat - 56)
    (hh : ∀ g ∈ holes, g.stop ≤ top.toNat - 56) (htop : 56 ≤ top.toNat)
    (hp2 : p2.toNat + 40 ≤ top.toNat - 56) (hA : A.toNat < top.toNat - 56) :
    Saved top ret regs (memS m2 A p2 p1 v n c0 c1) := by
  have key : ∀ a : Word, top.toNat - 56 ≤ a.toNat → a.toNat < top.toNat →
      (memS m2 A p2 p1 v n c0 c1).getMem a = M1.getMem a := fun a h1 h2 => by
    rw [memS_keep (by omega) (by omega) (by omega),
      hfr2 a (not_affW (by show sl.toNat + 24 ≤ _; omega) (by show s8.toNat + 16 ≤ _; omega)
        fun g hg => by have := hh g hg; omega),
      hpf a fun hs => by rcases hs with hs | hs <;> omega]
  have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_neg rfl (by omega)
  have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_neg rfl (by omega)
  have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_neg rfl (by omega)
  have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_neg rfl (by omega)
  have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_neg rfl (by omega)
  have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_neg rfl (by omega)
  have e56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 := toNat_neg rfl (by omega)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hsv
  exact ⟨(key _ (by omega) (by omega)).trans s1, (key _ (by omega) (by omega)).trans s2,
    (key _ (by omega) (by omega)).trans s3, (key _ (by omega) (by omega)).trans s4,
    (key _ (by omega) (by omega)).trans s5, (key _ (by omega) (by omega)).trans s6,
    (key _ (by omega) (by omega)).trans s7⟩

set_option hygiene false in
/-- `memS_saved` at the tail's return, its arguments the tail's facts. -/
local macro "saved%" : term =>
  `(memS_saved hpf hfr2 hsv hsp80 hsl56 hA8c hh56 h56 (by rw [hq2]; exact le_trans hq2t hT56) hAlo)

-- The cut at label 28.
set_option maxHeartbeats 900000 in -- one executor run: 40 instructions, three calls, and its 38 side goals
set_option rv_sym.heap true in
/-- **From label 28** (after the first allocation and the store of `index`): the call of `E::pow`, the second
allocation, the stores and the return, to `PostX` or `StopX`. -/
theorem tail (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hO : Offs env.alloc)
    (i1 : env.alloc.heap = 0xa0002008) (i2 : env.alloc.statSize = 48) (i3 : env.alloc.sizeOff = 0)
    (i4 : env.alloc.nextOff = 8) (i6 : env.alloc.firstNextOff = 16)
    (eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap)
    (eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8)
    (hn : 80 + needP ≤ need) (hF : AffSpecT env p L.allocateFirstFit.idx) (hP : EPowC env p L.pow.idx needP)
    (hH : HaltH env p L.halt.idx)
    {h g' : LHeap} {live : List Hole} {q : Nat} (hg : galloc h 8 8 = some (q, g'))
    (hfresh : (⟨q, 16⟩ : Hole) ∉ live) (hhi : g'.list.hi ≤ h.list.hi + 16)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m M1 : MachineState}
    {p1w : Word} {R : Reg → Word}
    (hstop : ∀ fr st r' m', StopX env h live regs m r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env (PostX env h live) (Wc env live) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (h2 : regs .x2 = top) (h3 : env.stackLimit.toNat + need ≤ top.toNat) (h17 : top.toNat % 16 = 0)
    (hw : WindowsH env top m) (hs8 : (regs .x10).toNat % 8 = 0) (hsl : SlotAt live top (regs .x10).toNat)
    (hA1 : AllocAt env.alloc M1 g' (⟨q, 16⟩ :: live)) (hS1 : env.Static M1) (hcM1 : M1.code = m.code)
    (hF1 : FrameW (Wc env live regs m) m M1) (hsv : Saved top ret regs M1) (hp1 : p1w.toNat = q)
    (hm1 : M1.getMem p1w = regs .x11)
    (hR : R .x2 = top + 18446744073709551536#64 ∧ R .x8 = regs .x10 ∧
      R .x9 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 ∧ R .x18 = regs .x12 ∧ R .x19 = regs .x11 ∧
      R .x20 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo ∧ R .x21 = p1w ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧
      R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 56, ret, top⟩ :: rest, R, M1⟩ := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, -⟩ := hw.winFacts
  have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_neg rfl (by omega)
  have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_neg rfl (by omega)
  have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_neg rfl (by omega)
  have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_neg rfl (by omega)
  have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_neg rfl (by omega)
  have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_neg rfl (by omega)
  have e56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 := toNat_neg rfl (by omega)
  have e64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := toNat_neg rfl (by omega)
  have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have hs8' : (top + 18446744073709551544#64).toNat = (top + 18446744073709551536#64).toNat + 8 := by
    rw [e72, e80]; omega
  have hsr : (top.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000) ∨
      (env.alloc.bottom ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ env.alloc.top) := by
    rcases hsl with h1 | ⟨c, hc, -, h1, h2⟩
    · exact .inl h1
    · have hk := hA1.1.2.2.1.block c (List.mem_cons_of_mem _ hc)
      rw [hA1.1.1, hA1.1.2.1] at hk
      exact .inr ⟨by omega, by simp only [Hole.stop] at h2 hk; omega⟩
  -- the facts the side goals after the run share
  have hk1 := hA1.1.2.2.1.block _ (List.mem_cons_self ..)
  rw [hA1.1.1, hA1.1.2.1] at hk1
  simp only [Hole.stop] at hk1
  have hsl80 : env.stackLimit.toNat ≤ (top + 18446744073709551536#64).toNat := by rw [e80]; omega
  have h80 : (top + 18446744073709551536#64).toNat + 24 ≤ top.toNat := by rw [e80]; omega
  have h80r : (top + 18446744073709551536#64).toNat + 24 ≤ (regs .x2).toNat := by rw [h2, e80]; omega
  have h64 : (top + 18446744073709551552#64).toNat = (top + 18446744073709551536#64).toNat + 16 := by
    rw [e64, e80]; omega
  have hd8 : (8#64 : Word).toNat ∣ 8 := ⟨1, rfl⟩
  have hstk : ∀ a : Word, StackW env (top + 18446744073709551536#64) (fun _ => False) a →
      ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
      ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) := fun a ha => by
    rcases ha with ha | ha
    · exact ⟨by omega, by omega⟩
    · exact ha.elim
  have hlt : env.alloc.top < 2 ^ 64 := by omega
  have h56 : 56 ≤ top.toNat := by omega
  have hT56 : env.alloc.top ≤ top.toNat - 56 := by omega
  have hsl56 : (top + 18446744073709551536#64).toNat + 24 ≤ top.toNat - 56 := by rw [e80]; omega
  have hsp80 : (top + 18446744073709551536#64).toNat ≤ top.toNat - 56 := by rw [e80]; omega
  have hsp80r : (top + 18446744073709551536#64).toNat ≤ (regs .x2).toNat := by rw [h2, e80]; omega
  have hA8a : env.alloc.heap ≤ (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat := by rw [eA8]; omega
  have hA8b : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat + 16 ≤ env.alloc.heap + env.alloc.statSize := by
    rw [eA8]; omega
  have hA8c : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat + 16 ≤ top.toNat - 56 := by rw [eA8]; omega
  have hA8d : env.alloc.top ≤ (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat := by rw [eA8]; omega
  have hA8e : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat + 16 < 2 ^ 64 := by rw [eA8]; omega
  have hT80 : env.alloc.top ≤ (top + 18446744073709551536#64).toNat := by rw [e80]; omega
  have hT80b : (top + 18446744073709551536#64).toNat + 24 < 2 ^ 64 := by rw [e80]; omega
  have hTsl : env.alloc.top ≤ env.stackLimit.toNat := by omega
  have hAlo : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat < top.toNat - 56 := by rw [eA]; omega
  have hAt : env.alloc.top ≤ (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat := by rw [eA]; omega
  have hAs : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat < env.alloc.heap + env.alloc.statSize := by
    rw [eA]; omega
  have hTt : env.alloc.top ≤ top.toNat := by omega
  have hHt : env.alloc.heap + env.alloc.statSize ≤ top.toNat := by omega
  have hst0 : 0 < env.alloc.statSize := by omega
  have hs24 : (regs .x10).toNat + 24 < 2 ^ 64 := by omega
  have hs56 : top.toNat ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ top.toNat - 56 := by omega
  have hh56 : ∀ g ∈ g'.list.holes, g.stop ≤ top.toNat - 56 := fun g hg => by
    have := (hA1.1.2.2.1.hole g hg).2.2.2.2
    rw [hA1.1.2.1] at this; omega
  have hm1q : Hole.Mem ⟨q, 16⟩ p1w.toNat := by simp only [Hole.Mem, Hole.stop]; omega
  -- the side goals' facts, hidden from the executor's arithmetic during the run
  have hK := fun _ : True => And.intro hk1 <| And.intro hsl80 <| And.intro h80 <| And.intro h80r <| And.intro h64 <|
    And.intro hd8 <| And.intro hstk <| And.intro hlt <| And.intro h56 <| And.intro hT56 <| And.intro hsl56 <|
    And.intro hsp80 <| And.intro hsp80r <| And.intro hA8a <| And.intro hA8b <| And.intro hA8c <| And.intro hA8d <|
    And.intro hA8e <| And.intro hT80 <| And.intro hT80b <| And.intro hTsl <| And.intro hAlo <| And.intro hAt <|
    And.intro hAs <| And.intro hTt <| And.intro hHt <| And.intro hst0 <| And.intro hs56 <| And.intro hh56 <| hm1q
  clear hk1 hsl80 h80 h80r h64 hd8 hstk hlt h56 hT56 hsl56 hsp80 hsp80r hA8a hA8b hA8c hA8d hA8e hT80 hT80b hTsl hAlo
    hAt hAs hTt hHt hst0 hs56 hh56 hm1q
  have hF2 := hF g'.list.holes
  rv_introT hR
  rv_symTH hp stop [] with [hL] using [hP, hF2, hH]
  all_goals obtain ⟨hk1, hsl80, h80, h80r, h64, hd8, hstk, hlt, h56, hT56, hsl56, hsp80, hsp80r, hA8a, hA8b, hA8c,
    hA8d, hA8e, hT80, hT80b, hTsl, hAlo, hAt, hAs, hTt, hHt, hst0, hs56, hh56, hm1q⟩ := hK trivial
  all_goals have hpf : FrameW (fun a => StackW env (top + 18446744073709551536#64) (fun _ => False) a) M1 m1 := hret1_14
  all_goals have hA2 : AllocAt env.alloc m1 g' (⟨q, 16⟩ :: live) := allocAt_keep hA1 hpf hstk
  -- `allocate_first_fit`'s precondition
  · have := hA2.2.2.2.2.2.2
    rw [i3, i4, i6] at this
    rw [eA8]; convert this using 2
  · exact fun g hg => by
      have := (holesOk_of_canon hA2.1.2.2.1).1 g hg; rw [hA2.1.1, hA2.1.2.1] at this; exact this
  · exact (holesOk_of_canon hA2.1.2.2.1).2
  · exact hd8
  all_goals have hpost2 : AffPost g'.list.holes
              (args4 (top + 18446744073709551536#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) 8#64 40#64)
              m1 r2 m2 := hret2_16
  all_goals have hfr2 : FrameW (AffW g'.list.holes
              (args4 (top + 18446744073709551536#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) 8#64 40#64)
              m1) m1 m2 := hret2_14
  -- `Err`
  · have := alloc_site_err (s8 := top + 18446744073709551544#64) (g := g') (M := m1) (m1 := m2)
      (r' := r2) (regs := args4 (top + 18446744073709551536#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) 8#64 40#64)
      hd8 hpost2 hs8' hc
    simp only [args4, show (8#64 : Word).toNat = 8 from rfl, show (40#64 : Word).toNat = 40 from rfl] at this
    exact .inr ⟨q, g', hg, hA1.1, hhi, this⟩
  all_goals obtain ⟨q2, g'', hg2, hq2, hAt2, hfresh2, hhi2, ⟨hq2b, hq2t, hq28⟩, -⟩ := alloc_site (r' := r2)
                (sp := top)
                (regs := args4 (top + 18446744073709551536#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) 8#64 40#64)
                (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (s := top + 18446744073709551552#64) hO hA2 (le_refl _)
                eA8 hsl80 h80 hd8 hfr2 hpost2 hs8' hc eA h64 rfl
  all_goals simp only [args4, show (8#64 : Word).toNat = 8 from rfl, show (40#64 : Word).toNat = 40 from rfl,
    show alignSize 40 = 40 by decide] at hg2 hq2 hAt2 hfresh2 hhi2 hq2t
  all_goals generalize hp2 : MachineState.getMem m2 (top + 18446744073709551536#64) = p2w at *
  all_goals have hcf : ∀ M : MachineState, M.code = m2.code → M.code = m.code := fun M hM => by
              rw [hM, hret2_17, hret1_18, hcM1]
  -- the stores into the terms' buffer
  · exact blk_win hw hq2 hq2b hq2t (by decide)
  · exact blk_al hq2 hq28 (lt_of_le_of_lt hq2t hlt) (by decide) (by decide)
  · exact WindowsH.noCodeAt_of_code hw (hcf _ (by simp only [hret2_17]))
      (blk_win hw hq2 hq2b hq2t (by decide)) (by decide)
  · exact blk_win0 hw hq2 hq2b hq2t
  · rw [hq2]; exact hq28
  · exact WindowsH.noCodeAt_of_code hw (hcf _ (by simp only [MachineState.code_setMem, hret2_17]))
      (blk_win0 hw hq2 hq2b hq2t) (by decide)
  iterate 3
    · exact blk_win hw hq2 hq2b hq2t (by decide)
    · exact blk_al hq2 hq28 (lt_of_le_of_lt hq2t hlt) (by decide) (by decide)
    · exact WindowsH.noCodeAt_of_code hw (hcf _ (by simp only [MachineState.code_setMem, hret2_17]))
        (blk_win hw hq2 hq2b hq2t (by decide)) (by decide)
  -- the heap stores miss the static data
  on_goal 4 => exact blk_static hq2 hq2t (by decide)
  on_goal 4 => exact blk_static0 hq2 hq2t
  iterate 3 on_goal 4 => exact blk_static hq2 hq2t (by decide)
  -- `ra` and the saved registers
  · rw [Tactic.rf_get_x1, memS_def]
    exact saved%.1
  · unfold AbiRegs
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [Tactic.rf_get_x8, memS_def]; exact saved%.2.1
    · rw [Tactic.rf_get_x9, memS_def]; exact saved%.2.2.1
    · rw [Tactic.rf_get_x18, memS_def]; exact saved%.2.2.2.1
    · rw [Tactic.rf_get_x19, memS_def]; exact saved%.2.2.2.2.1
    · rw [Tactic.rf_get_x20, memS_def]; exact saved%.2.2.2.2.2.1
    · rw [Tactic.rf_get_x21, memS_def]; exact saved%.2.2.2.2.2.2
  -- the frame
  · rw [memF_def]
    exact memF_frame (frame_m2 hF1 hpf hsp80r hfr2 hA2.1 (fun c hc => List.mem_cons_of_mem _ hc) hsl80 h80r hA8a
      hA8b)
      hAt2.1 hfresh2 (fun c hc => List.mem_cons_of_mem _ hc) hq2 eA hst0 hs24
  -- the result
  · rw [memF_def]
    exact memF_post hAt2 hA1.1 hfresh hfresh2 hhi hhi2 hq2 hp1 eA hAt hAs hTt hHt hsl
      (p1_kept hpf hfr2 hA2.1 hm1q hT80 hT80b hA8d hA8e hTsl hm1)

end Rv64mc.ProofF.Layout.Col
