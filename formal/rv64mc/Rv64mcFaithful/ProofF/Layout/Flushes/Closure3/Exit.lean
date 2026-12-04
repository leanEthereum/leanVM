/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Exit

  **Closure 3's exits**: the result's header copied from the sum at `sp + 0x18` into the slot `a0` (labels 273 to
  279, `at546`), then the registers restored and the return (labels 305 to 319, `at610`) with the contract's
  postcondition from the final state (`Fin`: the result at the slot, its blocks fresh, the live set, the frame within
  the contract's write set). `slot_fin` makes `Fin` from a cut and the slot's stores; the constant branch uses it too.

  ## Main definitions

  * `Args.val`, `Fin`

  ## Main results

  * `slot_win`, `slot_apart`, `slot_fin`, `at610`, `at546`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Phase

namespace Rv64mc.ProofF.Layout.Closure3

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout (InBlocks)
open Rv64mc.ProofF.Auto (KeepA allocAt_frame keepA_out keepA_live)
open Rv64mc.ProofF.Layout.StateDerived (Ent At Stops HA blk_img)
open Rv64mc.GenF.Verifier.Layout.FlushesKeccak.Closure3 (Link tmpl)

/-- The limb, the Model's value of the call. -/
abbrev Args.val (A : Args) : Form :=
  Model.layoutLimbRust (A.e.map (A.lanes + ·)) (A.o.map (A.lanes + ·)) A.flag A.missing

/-- **The final state**: `sp`, the saves, the allocator with the result's blocks `S` and the entry's in use, `S` new
and ending by `τ + D`, `D` within the peak, the result at the slot, the memory written within the contract's write
set, the static data and the code. -/
structure Fin (V : Ent) (A : Args) (D : Nat) (S : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop where
  hsp : r .x2 = spX V
  saved : Saved V M
  alloc : AllocAt V.env.alloc M g lv
  perm : lv.Perm (S ++ V.live)
  fresh : ∀ b ∈ S, b ∉ V.live ∧ b.stop ≤ V.τ + D
  hD : D ≤ PK A
  form : FormAtH M (V.R0 .x10) A.val S
  frame : FrameW (HeapW V.env V.live V.own FormOut V.R0 V.m0) V.m0 M
  static : V.env.Static M
  code : M.code = V.m0.code

variable {V : Ent} {L : Link} {nC nP nS nD : Nat} {A : Args}

/-- The slot's header, where `HdrH` says. -/
theorem Ok.slot (hO : Ok V L nC nP nS nD A) : HdrH V.live [] V.top (V.R0 .x10).toNat 24 := by
  have h := hO.pre.2.1
  rw [hO.hsp, hO.own] at h
  exact h

/-- The slot ends below the stack window's top. -/
theorem slot_lt (hO : Ok V L nC nP nS nD A) : (V.R0 .x10).toNat + 24 ≤ 0xc0000000 := by
  rcases hO.slot.2 with ⟨-, h⟩ | ⟨c, hc, -, -, h⟩
  · exact h
  · have := hO.live_heap hc; simp only [Hole.stop] at h this; omega

/-- **A word of the slot**: its number, in a window, 8-aligned. -/
theorem slot_win (hO : Ok V L nC nP nS nD A) {k : Nat} (hk : k + 8 ≤ 24) (h8 : k % 8 = 0) :
    (V.R0 .x10 + BitVec.ofNat 64 k).toNat = (V.R0 .x10).toNat + k ∧
      inWindow (V.R0 .x10 + BitVec.ofNat 64 k) 8 = true ∧ (V.R0 .x10 + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  have hw := hO.win
  have hf := hO.fr
  have hh := hO.slot
  rcases hh.2 with ⟨h1, h3⟩ | ⟨c, hc, -, h1, h3⟩
  · have e : (V.R0 .x10 + BitVec.ofNat 64 k).toNat = (V.R0 .x10).toNat + k := toNat_add_ofNat (by omega)
    exact ⟨e, hw.stackObj (by rw [e]; omega) (by rw [e]; omega), by rw [e]; have := hh.1; omega⟩
  · have := hO.live_heap hc
    simp only [Hole.stop] at h3
    have e : (V.R0 .x10 + BitVec.ofNat 64 k).toNat = (V.R0 .x10).toNat + k := toNat_add_ofNat (by omega)
    exact ⟨e, hw.heapObj (by rw [e]; omega) (by rw [e, hO.hae]; simp only [AllocEnv.image]; omega),
      by rw [e]; have := hh.1; omega⟩

/-- **The slot misses the frame, the allocator's words and every new block**: at or above `top`, or inside a block
of the entry. -/
theorem slot_apart (hO : Ok V L nC nP nS nD A) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) (hlv : ∀ c ∈ V.live, c ∈ lv) {a : Word} (h1 : (V.R0 .x10).toNat ≤ a.toNat)
    (h2 : a.toNat < (V.R0 .x10).toNat + 24) :
    KeepA V.env g a ∧ (V.top.toNat ≤ a.toNat ∨ ∃ c ∈ V.live, c.Mem a.toNat) ∧
      (a.toNat < V.env.staticLo.toNat ∨ V.env.staticHi.toNat ≤ a.toNat) := by
  have hf := hO.fr
  have hss := V.env.stat_le_stack
  have hl := V.env.layout
  have hok := V.env.alloc_ok.2.2.2.2
  rw [hO.hae] at hss hok; simp only [AllocEnv.image] at hss hok
  rcases hO.slot.2 with ⟨h3, h4⟩ | ⟨c, hc, -, h3, h4⟩
  · refine ⟨keepA_out hA.1 ⟨?_, ?_⟩, .inl (by omega), .inr (by omega)⟩
    · rw [hO.hae]; simp only [AllocEnv.image]; omega
    · rw [hO.hae]; simp only [AllocEnv.image]; omega
  · have hcl := hO.live_heap hc
    simp only [Hole.stop] at h4 hcl
    have hm : c.Mem a.toNat := by simp only [Hole.Mem, Hole.stop]; omega
    refine ⟨keepA_live hA.1 (by rw [hO.hae]; simp only [AllocEnv.image]; omega) (hlv c hc) hm, .inr ⟨c, hc, hm⟩,
      .inl (by rw [hO.hae] at hl; simp only [AllocEnv.image] at hl; omega)⟩

/-- **A write of `StepW` at the entry is one of the contract's.** -/
theorem stepW_heapW (hO : Ok V L nC nP nS nD A) {a : Word} (h : StepW V.env V.live V.top a) :
    HeapW V.env V.live V.own FormOut V.R0 V.m0 a := by
  rcases h with h | h | h | ⟨h1, h3, h4⟩
  · exact .inl (by rw [hO.hsp]; exact h)
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h3, by rw [hO.own]; exact h4⟩))

/-- **The final state from a cut** whose blocks are the result's, after the stores into the slot that leave the
result there. -/
theorem slot_fin (hO : Ok V L nC nP nS nD A) {D : Nat} {S : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Cut V D S r M g lv) (hD : D ≤ PK A)
    (hF : ∀ a : Word, ¬((V.R0 .x10).toNat ≤ a.toNat ∧ a.toNat < (V.R0 .x10).toNat + 24) →
      M'.getMem a = M.getMem a)
    (hcode : M'.code = M.code) (h2 : r' .x2 = spX V) (hv : FormAtH M' (V.R0 .x10) A.val S) :
    Fin V A D S r' M' g lv := by
  have hf := hO.fr
  have hown := hO.own
  obtain ⟨-, hsv, ⟨hA, hp, hbs, -⟩, hF0, hst, hcd⟩ := hB
  rw [hown, List.diff_nil] at hp
  have hlv : ∀ c ∈ V.live, c ∈ lv := fun c hc => hp.symm.subset (List.mem_append_right _ hc)
  have hF' : FrameW (fun a : Word => (V.R0 .x10).toNat ≤ a.toNat ∧ a.toNat < (V.R0 .x10).toNat + 24) M M' := hF
  refine ⟨h2, savedX_keep hO hsv fun y h1 h3 => hF y fun ⟨h4, h5⟩ => ?_,
    allocAt_frame hA hF' fun a ha => (slot_apart hO hA hlv ha.1 ha.2).1, hp, fun b hb => ?_, hD, hv,
    (hF0.mono fun a ha => stepW_heapW hO ha).trans hF' fun a ha => .inr (.inl ⟨ha.1, by
      simp only [GenF.Layouts.Form.byteSize]; exact ha.2⟩),
    EnvH.static_frameW hst hF' fun a ha => (slot_apart hO hA hlv ha.1 ha.2).2.2, hcode.trans hcd⟩
  · rcases (slot_apart hO hA hlv h4 h5).2.1 with h | ⟨c, hc, hm⟩
    · omega
    · have := hO.live_heap hc; simp only [Hole.Mem, Hole.stop] at hm this; omega
  · rcases hbs b hb with h | h
    · rw [hown] at h; exact absurd h (List.not_mem_nil)
    · exact h

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The return** (label 305): the registers restored, `sp` raised, the return with the contract's
postcondition. -/
theorem at610 (hO : Ok V L nC nP nS nD A) {D : Nat} {S : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hF : Fin V A D S r M g lv) : At V 610 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hk := hO.hk
  unfold Rets at hk
  have hf := hO.fr
  have hR := hF.hsp
  unfold At
  rv_introT hR
  rv_symTH hp with [hL]
  all_goals try with_reducible first | exact slX_win hO (by omega) | exact slX_al hO (by omega) (by omega)
  · exact hF.frame
  · exact hF.static
  · refine ⟨g, lv, hF.alloc, ⟨fun b hb _ => hF.perm.symm.subset (List.mem_append_right _ hb),
      fun b hb hbl => ?_⟩,
      S, hF.form, hF.perm, fun b hb => (hF.fresh b hb).1⟩
    rcases List.mem_append.1 (hF.perm.subset hb) with h | h
    · have := (hF.fresh b h).2; have := hF.hD; omega
    · exact absurd h hbl
  · exact hF.code

/-- **Three stores into a header** at `x`, `x + 8`, `x + 16`. -/
abbrev st3 (M : MachineState) (x v0 v8 v16 : Word) : MachineState :=
  ((M.setMem x v0).setMem (x + 8#64) v8).setMem (x + 16#64) v16

set_option hygiene false in
/-- Two words apart by their numbers (with `e8`, `e16` in scope). -/
local macro "nev3" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat; (try simp only [e8, e16]); omega))

/-- **What `st3` reads**: the three words, and the memory outside them. -/
theorem st3_get {M : MachineState} {x v0 v8 v16 : Word} (hx : x.toNat + 24 < 2 ^ 64) :
    (st3 M x v0 v8 v16).getMem x = v0 ∧ (st3 M x v0 v8 v16).getMem (x + 8#64) = v8 ∧
      (st3 M x v0 v8 v16).getMem (x + 16#64) = v16 ∧
      ∀ y : Word, ¬(x.toNat ≤ y.toNat ∧ y.toNat < x.toNat + 24) →
        (st3 M x v0 v8 v16).getMem y = M.getMem y := by
  have e8 : (x + 8#64).toNat = x.toNat + 8 := toNat_add_ofNat (k := 8) (by omega)
  have e16 : (x + 16#64).toNat = x.toNat + 16 := toNat_add_ofNat (k := 16) (by omega)
  refine ⟨?_, ?_, ?_, fun y hy => ?_⟩
  · simp (disch := nev3) only [st3, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  · simp (disch := nev3) only [st3, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  · simp only [st3, MachineState.getMem_setMem_eq]
  · simp (disch := nev3) only [st3, MachineState.getMem_setMem_ne]

/-- **The sum's header copied into the slot**: the final state, the sum the result. -/
theorem fin_copy (hO : Ok V L nC nP nS nD A) {D : Nat} {S : List Hole} {r r' : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Cut V D S r M g lv) (hs : FormAtH M (spX V + 24#64) A.val S)
    (hD : D ≤ PK A) (h2 : r' .x2 = spX V) :
    Fin V A D S r' (st3 M (V.R0 .x10) (M.getMem (spX V + 24#64)) (M.getMem (spX V + 32#64))
      (M.getMem (spX V + 40#64))) g lv := by
  obtain ⟨g0, g8, g16, gy⟩ := st3_get (M := M) (v0 := M.getMem (spX V + 24#64)) (v8 := M.getMem (spX V + 32#64))
    (v16 := M.getMem (spX V + 40#64)) (x := V.R0 .x10) (by have := slot_lt hO; omega)
  have hown := hO.own
  have hp := hB.heap.2.1
  rw [hown, List.diff_nil] at hp
  have hlv : ∀ c ∈ V.live, c ∈ lv := fun c hc => hp.symm.subset (List.mem_append_right _ hc)
  refine slot_fin hO hB hD gy (by simp only [st3, MachineState.code_setMem]) h2 ?_
  refine Layout.formAtH_move hs g0 ?_ ?_ fun y ⟨b, hb, hm⟩ => gy y fun ⟨h1, h3⟩ => ?_
  · rw [g8, BitVec.add_assoc]; rfl
  · rw [g16, BitVec.add_assoc]; rfl
  · have hbl : b ∈ lv := hp.symm.subset (List.mem_append_left _ hb)
    have hbn : b ∉ V.live := by
      rcases hB.heap.2.2.1 b hb with h | ⟨h, -⟩
      · rw [hown] at h; exact absurd h (List.not_mem_nil)
      · exact h
    rcases (slot_apart hO hB.heap.1 hlv h1 h3).2.1 with h | ⟨c, hc, hcm⟩
    · have := blk_img hO.hae hB.heap.1 hbl; have := hO.fr; simp only [Hole.Mem, Hole.stop] at hm; omega
    · have hne : b ≠ c := fun e => hbn (e ▸ hc)
      have := Layout.live_disj hB.heap.1 hbl (hlv c hc) hne
      unfold Disj at this; simp only [Hole.Mem, Hole.stop] at this hm hcm; omega

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The sum's exit** (label 273): the sum's header copied into the slot, then the return. -/
theorem at546 (hO : Ok V L nC nP nS nD A) {D : Nat} {S : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Cut V D S r M g lv) (hs : FormAtH M (spX V + 24#64) A.val S)
    (h8 : r .x8 = V.R0 .x10) (hD : D ≤ PK A) : At V 546 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hf := hO.fr
  obtain ⟨-, w0, a0⟩ := slot_win hO (k := 0) (by omega) (by omega)
  obtain ⟨-, w8, a8⟩ := slot_win hO (k := 8) (by omega) (by omega)
  obtain ⟨-, w16, a16⟩ := slot_win hO (k := 16) (by omega) (by omega)
  simp only [BitVec.add_zero] at w0 a0 w8 a8 w16 a16
  have hR := And.intro hB.hsp h8
  unfold At
  rv_introT hR
  rv_symTH hp stop [610]
  all_goals try with_reducible first
    | exact slX_win hO (by omega) | exact slX_al hO (by omega) (by omega) | exact w0 | exact a0 | exact w8
    | exact a8 | exact w16 | exact a16
  all_goals try with_reducible
    exact hO.win.noCodeAt_of_code (by simp only [MachineState.code_setMem, hB.code]) (by assumption) (by decide)
  exact at610 hO (fin_copy hO hB hs hD rfl)

end Rv64mc.ProofF.Layout.Closure3

/--
info: 'Rv64mc.ProofF.Layout.Closure3.at610' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Closure3.at610

/--
info: 'Rv64mc.ProofF.Layout.Closure3.at546' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Closure3.at546
