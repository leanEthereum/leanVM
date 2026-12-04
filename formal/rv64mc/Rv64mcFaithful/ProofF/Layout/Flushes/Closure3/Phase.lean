/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Phase

  **What closure 3's three `add_scaled` phases share** (labels 116 to 272): a summand's header held in registers or
  frame words, or absent (capacity word `-1`, `SumH`); the state at a phase's start (`Ph`: the cut, the sum at
  `sp + 0x18` with its blocks and capacity, `s0` the result's slot, `s4` the allocator, `s1` the summand's copy at
  `sp + 0x30`); one phase's effect on the sum, its charge and its capacity (`stepF`, `stepD`, `stepC`); a free site of
  a summand's drop (`site_free`) and a drop's end as a cut (`cut_free`), as `Counted/Drop1.lean`'s for this frame.

  ## Main definitions

  * `SumH`, `Ph`, `stepF`, `stepD`, `stepC`

  ## Main results

  * `setMem_self`, `SumH.move`, `site_free`, `cut_free`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Calls

namespace Rv64mc.ProofF.Layout.Closure3

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout (InBlocks)
open Rv64mc.ProofF.Layout.StateDerived (Ent At Stops HA blk_img)
open Rv64mc.GenF.Verifier.Layout.FlushesKeccak.Closure3 (Link tmpl)

/-- A store of the word already there is no store. -/
theorem setMem_self (M : MachineState) (a : Word) : M.setMem a (M.getMem a) = M := by
  cases M
  simp only [MachineState.setMem, MachineState.getMem, MachineState.mk.injEq, and_true, true_and]
  funext a'
  split <;> simp_all

/-- **A summand's header** `(c, p, l)` (capacity, pointer, length words), owning `bs`: absent (`c = -1`, nothing
owned), or the header of `f` where it was made (`FormAtH` at `a` in `Ms`, its blocks' words as there). -/
def SumH (M : MachineState) (c p l : Word) : Option Form → List Hole → Prop
  | none, bs => c = 0xffffffffffffffff#64 ∧ bs = []
  | some f, bs => c ≠ 0xffffffffffffffff#64 ∧ ∃ (Ms : MachineState) (a : Word), FormAtH Ms a f bs ∧
      Ms.getMem a = c ∧ Ms.getMem (a + 8#64) = p ∧ Ms.getMem (a + 16#64) = l ∧
      ∀ y, InBlocks bs y → M.getMem y = Ms.getMem y

/-- **A summand's header moved** into words of a memory keeping its blocks' words. -/
theorem SumH.move {M M' : MachineState} {c p l c' p' l' : Word} {os : Option Form} {bs : List Hole}
    (h : SumH M c p l os bs) (hc : c' = c) (hp : os.isSome → p' = p) (hl : os.isSome → l' = l)
    (hk : ∀ y, InBlocks bs y → M'.getMem y = M.getMem y) : SumH M' c' p' l' os bs := by
  subst hc
  match os, h with
  | none, h => exact h
  | some f, ⟨hne, Ms, a, hF, h0, h8, h16, hb⟩ =>
    exact ⟨hne, Ms, a, hF, h0, by rw [hp rfl]; exact h8, by rw [hl rfl]; exact h16,
      fun y hy => (hk y hy).trans (hb y hy)⟩

/-- **A present summand as a `Form` at `x`**, its header stored there. -/
theorem SumH.formAt {M : MachineState} {c p l x : Word} {f : Form} {bs : List Hole} (h : SumH M c p l (some f) bs)
    (h0 : M.getMem x = c) (h8 : M.getMem (x + 8#64) = p) (h16 : M.getMem (x + 16#64) = l) : FormAtH M x f bs := by
  obtain ⟨-, Ms, a, hF, e0, e8, e16, hb⟩ := h
  exact Layout.formAtH_move hF (h0.trans e0.symm) (h8.trans e8.symm) (h16.trans e16.symm) hb

/-- **A phase's sum**: `acc` plus the summand where it is present. -/
def stepF (acc : Form) : Option Form → Form
  | none => acc
  | some s => addRust acc s

/-- **A phase's charge**: `add_scaled`'s peak where the summand is present. -/
def stepD (acc : Form) (cap : Nat) : Option Form → Nat
  | none => 0
  | some s => addScaledP acc s cap

/-- **A phase's capacity** after it: `capTo`'s where the summand is present. -/
def stepC (acc : Form) (cap : Nat) : Option Form → Nat
  | none => cap
  | some s => capTo cap (addRust acc s).terms.length

/-- **The state at a phase's start**: the cut at `D` whose blocks are the summands' `Bo` and the sum's `S`, the sum
`acc` at `sp + 0x18` with capacity `cap`, the result's slot in `s0`, the allocator in `s4`, `sp + 0x30` in `s1`. -/
structure Ph (V : Ent) (D : Nat) (Bo S : List Hole) (acc : Form) (cap : Nat) (r : Reg → Word) (M : MachineState)
    (g : LHeap) (lv : List Hole) : Prop where
  cut : Cut V D (Bo ++ S) r M g lv
  sum : FormAtH M (spX V + 24#64) acc S
  cap : memNat M (spX V + 24#64).toNat = cap
  h8 : r .x8 = V.R0 .x10
  h9 : r .x9 = spX V + 48#64
  h20 : r .x20 = 0xa0002008#64

variable {V : Ent} {L : Link} {nC nP nS nD : Nat} {A : Args} {M3 : MachineState} {L3 own3 : List Hole}

/-- **A free site closes a step**: after the call and the `used` update, the frame's facts and the heap's state
without the freed block, every word at and above `sp` kept. -/
theorem site_free (hO : Ok V L nC nP nS nD A) {regsC r1 : Reg → Word} {M m1 : MachineState} {h : LHeap}
    {lv : List Hole} {b : Hole} {rem fin : List Hole}
    (hfr : ∀ a : Word, spX V ≤ a → M.getMem a = M3.getMem a) (hF : FrameW (Wr V.env (spX V) L3 own3) M3 M)
    (hcode : M.code = V.m0.code)
    (hat : AllocAt V.env.alloc M h lv) (hn : (b :: rem).Nodup)
    (hin : ∀ c ∈ b :: rem, c ∈ lv ∧ c ∈ own3) (hd : lv.diff (b :: rem) = fin)
    (hlo : ∀ c ∈ L3, c ∉ own3 → c ∈ lv)
    (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = M3.getMem a)
    (hC2 : regsC .x2 = spX V) (h10 : regsC .x10 = 0xa0002010#64) (h11 : (regsC .x11).toNat = b.addr)
    (h13 : alignSize (regsC .x13).toNat = b.size)
    (hf : ∀ a, ¬ DeallocW V.env h.list regsC M a → m1.getMem a = M.getMem a)
    (hpost : DeallocPost h.list regsC M r1 m1) (hS1 : V.env.Static m1) (hc1 : m1.code = M.code) :
    (∀ a : Word, spX V ≤ a → (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem a = M3.getMem a) ∧
      FrameW (Wr V.env (spX V) L3 own3) M3 (m1.setMem allocA (m1.getMem allocA - r1 .x11)) ∧
      V.env.Static (m1.setMem allocA (m1.getMem allocA - r1 .x11)) ∧
      (m1.setMem allocA (m1.getMem allocA - r1 .x11)).code = V.m0.code ∧
      HS V.env L3 own3 M3 (m1.setMem allocA (m1.getMem allocA - r1 .x11)) rem fin := by
  have hf0 := hO.fr
  obtain ⟨hHS, hWr, hab, hS', hc'⟩ := free_site hO.hae (top := spX V) hC2 (by omega) le_rfl
    hat hn hin hd hlo hkp h10 h11 h13 hf hpost hS1 hc1
  exact ⟨fun a ha => (hab a ha).trans (hfr a ha), FrameW.trans hF hWr fun _ h => h, hS', hc'.trans hcode, hHS⟩

/-- **A drop's end as a cut**: from `Cut` before the drop, whose blocks `B` are `B1` and the blocks `rem` the drop
frees, and the drop's last state (nothing left to free), `Cut` with `B1`, the entry's blocks still in use, every word
at and above `sp` and of the blocks in use kept. -/
theorem cut_free (hO : Ok V L nC nP nS nD A) {D : Nat} {B B1 rem : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} {g : LHeap} {lv : List Hole} (hB : Cut V D B r M g lv) (hBp : B.Perm (B1 ++ rem))
    (h2 : r' .x2 = spX V) (hab : ∀ a : Word, spX V ≤ a → M'.getMem a = M.getMem a)
    (hF : FrameW (Wr V.env (spX V) lv rem) M M') (hS : V.env.Static M') (hc : M'.code = V.m0.code)
    (hHS : HS V.env lv rem M M' [] (lv.diff rem)) :
    ∃ g' lv', Cut V D B1 r' M' g' lv' ∧
      ∀ c ∈ lv', ∀ a : Word, c.Mem a.toNat → M'.getMem a = M.getMem a := by
  obtain ⟨-, hsv, ⟨hA, hp, hbs, -⟩, hF0, -, -⟩ := hB
  obtain ⟨g', lv', hA', -, -, hd, hlo, hkp⟩ := hHS
  rw [List.diff_nil] at hd
  subst hd
  have hfr0 := hO.fr
  have hown := hO.own
  have hnd := Rv64mc.ProofF.Heap.canon_nodup hA.1.2.2.1
  have hp2 : lv.Perm (B1 ++ rem ++ V.live.diff V.own) := hp.trans (hBp.append_right _)
  have hnd2 := hp2.nodup_iff.1 hnd
  have hnd3 : (B1 ++ V.live.diff V.own).Nodup :=
    (List.Sublist.append (List.sublist_append_left _ _) (List.Sublist.refl _)).nodup hnd2
  have hmem : ∀ c, c ∈ lv.diff rem ↔ c ∈ B1 ∨ c ∈ V.live.diff V.own := fun c => by
    rw [hnd.mem_sdiff_iff, hp2.mem_iff]
    simp only [List.mem_append]
    have h3 := List.nodup_append.1 hnd2
    have h4 := List.nodup_append.1 h3.1
    constructor
    · rintro ⟨(h | h) | h, hr⟩
      · exact .inl h
      · exact absurd h hr
      · exact .inr h
    · rintro (h | h)
      · exact ⟨.inl (.inl h), fun hr => h4.2.2 c h c hr rfl⟩
      · exact ⟨.inr h, fun hr => h3.2.2 c (List.mem_append_right _ hr) c h rfl⟩
  have hp' : (lv.diff rem).Perm (B1 ++ V.live.diff V.own) :=
    (List.perm_ext_iff_of_nodup (hnd.diff) hnd3).2 fun c => (hmem c).trans List.mem_append.symm
  obtain ⟨h0, hA0, -, hτ0⟩ := hO.hheap
  have hB1 : ∀ b ∈ B1, b ∈ B := fun b hb => hBp.symm.subset (List.mem_append_left _ hb)
  have hnew : ∀ b ∈ lv.diff rem, b ∉ V.live → b.stop ≤ V.τ + D := fun b hb hbl => by
    rcases (hmem b).1 hb with h | h
    · rcases hbs b (hB1 b h) with h' | ⟨-, h'⟩
      · rw [hown] at h'; exact absurd h' (List.not_mem_nil)
      · exact h'
    · exact absurd (List.diff_subset _ _ h) hbl
  have hrl : ∀ c ∈ V.live, c ∉ rem := fun c hc hr => by
    have h3 := List.nodup_append.1 hnd2
    exact h3.2.2 c (List.mem_append_right _ hr) c (by rw [hown, List.diff_nil]; exact hc) rfl
  have hlv : ∀ c ∈ V.live, c ∈ lv := fun c hc =>
    hp.symm.subset (List.mem_append_right _ (by rw [hown, List.diff_nil]; exact hc))
  refine ⟨g', _, ⟨h2, savedX_slots hsv fun o' h1 h3 => hab _ ?_,
    ⟨hA', hp', fun b hb => hbs b (hB1 b hb), Concat.hi_le_new V.env.alloc_ok.2.1 hA0 hτ0 hA' hnew
      fun b _ hbl => hA0.1.2.2.1.stop_le_hi hbl |>.trans hτ0⟩,
    FrameW.trans hF0 hF fun a hw => ?_, hS, hc⟩, hkp⟩
  · rw [BitVec.le_def, slX_toNat hO (by omega)]; omega
  · rcases hw with h | h | h | ⟨h1, h3, h4⟩
    · exact .inl ⟨h.1, by omega⟩
    · exact absurd h id
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨h1, h3, fun ⟨b, hb, _, hm⟩ => h4 ⟨b, hlv b hb, hrl b hb, hm⟩⟩))

end Rv64mc.ProofF.Layout.Closure3

/--
info: 'Rv64mc.ProofF.Layout.Closure3.cut_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Closure3.cut_free
