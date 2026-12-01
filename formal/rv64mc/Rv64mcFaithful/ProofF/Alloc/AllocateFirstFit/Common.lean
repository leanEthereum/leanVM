/-
  Rv64mcFaithful.ProofF.Alloc.AllocateFirstFit.Common

  What the parts of `allocate_first_fit`'s proof share: the entry's facts (`Ctx`), the loop's ghost state at its head
  (`Ghost`: the holes before the current one chained from `self`'s `next` word to the previous hole's, the current
  hole and those after it in memory, and `firstFit` rejecting every hole before), the loop invariant (`Inv`), and
  the facts about the entry's environment and registers as numbers (`Ctx.nums`).

  ## Main definitions

  * `Ctx`, `Ghost`, `Inv`

  ## Main results

  * `Ctx.nums`, `Ctx.hole`, `Ctx.dvd`, `Ctx.aligned`, `Ctx.below`, `Ctx.prev`: the entry's facts as numbers
  * `Ctx.seg_keep`, `Ctx.after_keep`, `holesAt_setMem_above`: the headers kept by the stores
  * `firstFit_at`, `affW_hole`, `Ctx.affW_prev`, `noCodeH`, `holesAt_head`
  * `aff_omega`: `omega` over the numbers of words `x + c`
-/

import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFit.Seg
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFit.Words
import Rv64mc.CoreH.Tactic
import Rv64mc.Core.Repr

namespace Rv64mc.ProofF.Alloc.AllocateFirstFit

/-- `omega` over the numbers of words `x + c`, whatever the form of the literal `c`. -/
scoped macro "aff_omega" : tactic =>
  `(tactic| (try simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]) <;> omega)

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff

/-- The entry's facts every part reads: the precondition, the windows, the static data, the stack bound, and the
aligned size `Sw` (`x13` from the check on). -/
structure Ctx (env : EnvH) (hs : List Hole) (regs : Reg → Word) (m : MachineState) (top Sw : Word) : Prop where
  pre : AffPre env hs regs m
  win : WindowsH env top m
  stat : env.Static m
  stack : env.stackLimit.toNat ≤ top.toNat
  size : Sw.toNat = alignSize (regs .x13).toNat

/-- **The loop's ghost state at its head**: the holes `pre` before the current hole `c` chained from `self`'s `next`
word to the `next` word of `prev` (`self` or the last of `pre`), `c` and the holes after it from there, `cur` the
address of `c`, and `firstFit` rejecting every hole of `pre`. -/
def Ghost (hs : List Hole) (self S al : Nat) (m : MachineState) (k prev cur : Nat) : Prop :=
  ∃ pre c rest, hs = pre ++ c :: rest ∧ rest.length = k ∧ Seg (memNat m) (self + 8) pre (prev + 8) ∧
    HolesAt (memNat m) 0 8 (prev + 8) (c :: rest) ∧ cur = c.addr ∧ firstFit pre S al = none

/-- **The loop invariant** at its head (`x12 := x11`), with `k` holes after the current one: the memory and the
registers the code keeps as at the entry, `x13` the aligned size, `x15` the alignment, `x17` and `x5` the masks,
`x11` the previous hole and `x16` the current one. -/
def Inv (hs : List Hole) (regs : Reg → Word) (m : MachineState) (ret top Sw : Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  M = m ∧ (AbiRegs top regs R ∧ R .x1 = ret ∧ R .x10 = regs .x10 ∧ R .x13 = Sw ∧ R .x14 = 8#64 ∧
    R .x15 = regs .x12 ∧ R .x17 = regs .x12 + 18446744073709551615#64 ∧ R .x5 = 0#64 - regs .x12) ∧
    Ghost hs (regs .x11).toNat Sw.toNat (regs .x12).toNat m k (R .x11).toNat (R .x16).toNat

variable {env : EnvH} {hs : List Hole} {regs : Reg → Word} {m : MachineState} {top Sw : Word}

/-- The entry's facts as numbers, for `omega`. -/
theorem Ctx.nums (h : Ctx env hs regs m top Sw) :
    0xa0000000 ≤ env.alloc.heap ∧ 0x10000000 ≤ env.alloc.bottom ∧ env.alloc.top ≤ 0x78000000 ∧
      env.alloc.heap + env.alloc.statSize ≤ env.stackLimit.toNat ∧ env.stackLimit.toNat ≤ top.toNat ∧
      top.toNat ≤ 0xc0000000 ∧ env.alloc.top ≤ env.staticLo.toNat ∧ env.staticHi.toNat ≤ env.stackLimit.toNat ∧
      (env.alloc.heap + env.alloc.statSize ≤ env.alloc.bottom ∨ env.alloc.top ≤ env.alloc.heap) ∧
      (env.alloc.heap + env.alloc.statSize ≤ env.staticLo.toNat ∨ env.staticHi.toNat ≤ env.alloc.heap) ∧
      env.alloc.heap ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 16 ≤ env.alloc.heap + env.alloc.statSize ∧
      (regs .x11).toNat % 8 = 0 ∧ env.stackLimit.toNat ≤ (regs .x10).toNat ∧
      (regs .x10).toNat + 24 ≤ 0xc0000000 ∧ (regs .x10).toNat % 8 = 0 ∧ (regs .x12).toNat ≤ 8 ∧
      Sw.toNat % 8 = 0 ∧ Sw.toNat ≤ 2 ^ 63 ∧ 16 ≤ Sw.toNat := by
  obtain ⟨⟨-, -, h8, h9, h10, h11, h12, h13, h14, h15⟩, hw, -, hst, hS⟩ := h
  have hl := env.layout
  have ho := env.alloc_ok
  have hal : (regs .x12).toNat ≤ 8 := Nat.le_of_dvd (by decide) h14
  have hSv : Sw.toNat % 8 = 0 ∧ Sw.toNat ≤ 2 ^ 63 ∧ 16 ≤ Sw.toNat := by
    rw [hS]; simp only [alignSize, alignUp, minSize]
    have := Nat.div_mul_le_self (max (regs .x13).toNat 16 + 8 - 1) 8
    have := Nat.lt_div_mul_add (a := max (regs .x13).toNat 16 + 8 - 1) (b := 8) (by decide)
    refine ⟨Nat.mul_mod_left _ _, ?_, ?_⟩ <;> omega
  exact ⟨hw.alloc_ge, hw.heap_ge, hw.heapEnd_le, env.stat_le_stack, hst, hw.top_le, hl.1, hl.2.2, ho.2.2.1,
    ho.2.2.2.2, h8, h9, h10, h11, h12, h13, hal, hSv⟩

theorem Ctx.dvd (hc : Ctx env hs regs m top Sw) : (regs .x12).toNat ∣ 8 := hc.pre.2.2.2.2.2.2.2.2.1

/-- A hole of the list, as numbers. -/
theorem Ctx.hole (h : Ctx env hs regs m top Sw) {g : Hole} (hg : g ∈ hs) :
    g.addr % 8 = 0 ∧ 16 ≤ g.size ∧ g.size % 8 = 0 ∧ env.alloc.bottom ≤ g.addr ∧ g.addr + g.size ≤ env.alloc.top :=
  h.pre.2.1.1 g hg

/-- A hole of the list is aligned for the request. -/
theorem Ctx.aligned (h : Ctx env hs regs m top Sw) {g : Hole} (hg : g ∈ hs) : g.addr % (regs .x12).toNat = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h.dvd (Nat.dvd_of_mod_eq_zero (h.hole hg).1))

/-- `noCodeAt` of a store in a window, from the entry's `WindowsH`. -/
theorem noCodeH {M : MachineState} {a : Word} (hW : WindowsH env top m) (hM : M.code = m.code)
    (ha : inWindow a 8 = true) : noCodeAt M a 8 = true := by
  simpa only [RiscvZkvm.Rv64.noCodeAt, hM] using hW.noCodeAt ha (by decide)

/-- The first `next` word of `HolesAt`: the first hole's address, `0` for none. -/
theorem holesAt_head {mem : Nat → Nat} {f : Nat} {hs : List Hole} (h : HolesAt mem 0 8 f hs) :
    mem f = (hs.head?.map Hole.addr).getD 0 := by
  cases hs with
  | nil => exact h
  | cons g t => exact h.1

/-- A store above every word `HolesAt` reads keeps it. -/
theorem holesAt_setMem_above {M : MachineState} {a v : Word} {f : Nat} {hs : List Hole} (hok : ∀ g ∈ hs, 16 ≤ g.size)
    (h : HolesAt (memNat M) 0 8 f hs) (hout : ∀ x, (x = f ∨ ∃ g ∈ hs, g.Mem x) → x < a.toNat) :
    HolesAt (memNat (M.setMem a v)) 0 8 f hs :=
  holesAt_frame hok h fun x hx => memNat_setMem_ne (by have := hout x hx; have := a.isLt; omega) (by
    have := hout x hx; omega)

/-- Every word `HolesAt` reads from `self`'s `next` word lies below the stack limit. -/
theorem Ctx.below (hc : Ctx env hs regs m top Sw) {x : Nat}
    (hx : x = (regs .x11).toNat + 8 ∨ ∃ g ∈ hs, g.Mem x) : x < env.stackLimit.toNat := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, -⟩ := hc.nums
  rcases hx with rfl | ⟨g, hg, hm⟩
  · omega
  · have := hc.hole hg; simp only [Hole.Mem, Hole.stop] at hm; omega

/-- **The previous hole**: `self` with no hole before the current one, else the last of those; either way an aligned
header apart from the current hole and those after it. -/
theorem Ctx.prev (hc : Ctx env hs regs m top Sw) {pre rest : List Hole} {c : Hole} {prev : Nat}
    (heq : hs = pre ++ c :: rest) (hseg : Seg (memNat m) ((regs .x11).toNat + 8) pre (prev + 8)) :
    ((pre = [] ∧ prev = (regs .x11).toNat) ∨ ∃ g ∈ pre, prev = g.addr) ∧ prev % 8 = 0 ∧
      ((env.alloc.heap ≤ prev ∧ prev + 16 ≤ env.alloc.heap + env.alloc.statSize) ∨
        (env.alloc.bottom ≤ prev ∧ prev + 16 ≤ env.alloc.top)) ∧
      ∀ g ∈ c :: rest, prev + 16 ≤ g.addr ∨ g.addr + g.size ≤ prev := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, -⟩ := hc.nums
  have hd := hc.pre.2.1.2
  rw [heq, List.pairwise_append] at hd
  rcases seg_last hseg with ⟨h1, h2⟩ | ⟨g, hg, h2⟩
  · have hp : prev = (regs .x11).toNat := by omega
    refine ⟨.inl ⟨h1, hp⟩, by omega, .inl ⟨by omega, by omega⟩, fun g' hg' => ?_⟩
    have := hc.hole (g := g') (by rw [heq]; simp [hg'])
    omega
  · have hp : prev = g.addr := by omega
    have := hc.hole (g := g) (by rw [heq]; simp [hg])
    refine ⟨.inr ⟨g, hg, hp⟩, by omega, .inr ⟨by omega, by omega⟩, fun g' hg' => ?_⟩
    have := hd.2.2 g hg g' hg'
    simp only [Disj, Hole.stop] at this
    omega

/-- **The headers before the current hole survive** stores into the current hole and into the previous `next` word. -/
theorem Ctx.seg_keep (hc : Ctx env hs regs m top Sw) {pre rest : List Hole} {c : Hole} {prev : Nat}
    (heq : hs = pre ++ c :: rest) (hseg : Seg (memNat m) ((regs .x11).toNat + 8) pre (prev + 8)) {M : MachineState}
    (hM : ∀ x, x < 2 ^ 64 → x ≠ prev + 8 → (x < c.addr ∨ c.addr + c.size ≤ x) → memNat M x = memNat m x) :
    Seg (memNat M) ((regs .x11).toNat + 8) pre (prev + 8) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, -⟩ := hc.nums
  have hd := hc.pre.2.1.2
  rw [heq, List.pairwise_append] at hd
  have hin : ∀ g ∈ pre, g ∈ hs := fun g hg => by rw [heq]; simp [hg]
  have hc0 := hc.hole (g := c) (by rw [heq]; simp)
  refine seg_frame hseg fun x hx => ?_
  obtain ⟨hne, hx'⟩ := segR_spec (fun g hg => (hc.hole (hin g hg)).2.1) hd.1
    (fun g hg hm => by have := hc.hole (hin g hg); simp only [Hole.Mem, Hole.stop] at hm; omega) hseg hx
  refine hM x ?_ hne ?_
  · have := hc.below (x := x) (by rcases hx' with h | ⟨g, hg, h⟩; exacts [.inl h, .inr ⟨g, hin g hg, h⟩]); omega
  · rcases hx' with rfl | ⟨g, hg, hm⟩
    · omega
    · have := hd.2.2 g hg c (by simp)
      simp only [Disj, Hole.Mem, Hole.stop] at this hm; omega

/-- **The holes after the current one survive** stores into the current hole and into the previous `next` word, their
first `next` word moved to `f`. -/
theorem Ctx.after_keep (hc : Ctx env hs regs m top Sw) {pre rest : List Hole} {c : Hole} {prev : Nat}
    (heq : hs = pre ++ c :: rest) (hseg : Seg (memNat m) ((regs .x11).toNat + 8) pre (prev + 8))
    (hcur : HolesAt (memNat m) 0 8 (prev + 8) (c :: rest)) {M : MachineState} {f : Nat}
    (hf : memNat M f = memNat m (c.addr + 8))
    (hM : ∀ x, x < 2 ^ 64 → x ≠ prev + 8 → (x < c.addr ∨ c.addr + c.size ≤ x) → memNat M x = memNat m x) :
    HolesAt (memNat M) 0 8 f rest := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, -⟩ := hc.nums
  obtain ⟨-, -, -, hpd⟩ := hc.prev heq hseg
  have hd := hc.pre.2.1.2
  rw [heq, List.pairwise_append, List.pairwise_cons] at hd
  have hin : ∀ g ∈ rest, g ∈ hs := fun g hg => by rw [heq]; simp [hg]
  refine holesAt_frame' (fun g hg => (hc.hole (hin g hg)).2.1) hcur.2.2 hf fun x ⟨g, hg, hm⟩ => ?_
  have h1 := hc.hole (hin g hg)
  have h2 := hpd g (by simp [hg])
  have h3 := hd.2.1.1 g hg
  simp only [Disj, Hole.Mem, Hole.stop] at hm h3
  exact hM x (by omega) (by omega) (by omega)

/-- `firstFit` where the holes before `c` are rejected and `c` is split. -/
theorem firstFit_at {S al a : Nat} {pre rest pieces : List Hole} {c : Hole} (heq : hs = pre ++ c :: rest)
    (hff : firstFit pre S al = none) (hsp : splitHole c S al = some (a, pieces)) :
    firstFit hs S al = some (a, pre ++ (pieces ++ rest)) := by
  rw [heq, firstFit_append hff]; simp [firstFit, hsp]

/-- A word of a hole is in the write set. -/
theorem affW_hole {a : Word} {g : Hole} (hg : g ∈ hs) (h1 : g.addr ≤ a.toNat) (h2 : a.toNat < g.addr + g.size) :
    AffW hs regs m a :=
  .inr (.inr (.inr (.inr ⟨g, hg, h1, h2⟩)))

/-- The previous `next` word is in the write set: `self`'s, or in the last hole before the current one. -/
theorem Ctx.affW_prev (hc : Ctx env hs regs m top Sw) {pre rest : List Hole} {c : Hole} {pw : Word}
    (heq : hs = pre ++ c :: rest) (hseg : Seg (memNat m) ((regs .x11).toNat + 8) pre (pw.toNat + 8)) :
    AffW hs regs m (pw + 8#64) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, -⟩ := hc.nums
  obtain ⟨hpv, -, -, -⟩ := hc.prev heq hseg
  rcases hpv with ⟨-, h⟩ | ⟨g, hg, h⟩
  · exact .inr (.inr (.inr (.inl (by rw [BitVec.eq_of_toNat_eq h]; rfl))))
  · have hg' : g ∈ hs := by rw [heq]; simp [hg]
    have := hc.hole hg'
    exact affW_hole hg' (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)

end Rv64mc.ProofF.Alloc.AllocateFirstFit
