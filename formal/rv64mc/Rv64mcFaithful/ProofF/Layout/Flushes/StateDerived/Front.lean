/-
  Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Front

  **`state_derived`'s cuts before the pushes**: `Base` after the prologue (`base_entry`), after an inlined allocation
  and the stores that follow it into the new block or the frame's low slots (`base_alloc`), after stores into the
  blocks of `B` or those slots (`Base.store`); an allocation's `Err` branch is a stop (`alloc_err`); `Base` is `PB`
  (`Base.toPB`). `constant(c)`'s term and form by their words (`cstTerm`, `cstForm`, as `Memory/Defs.lean`).

  ## Main results

  * `sl_top`, `memP`, `base_entry`, `alloc_err`, `base_alloc`, `Base.store`, `Base.toPB`, `cstTerm`, `cstForm`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Calls
import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Exit
import Rv64mcFaithful.ProofF.Auto.Site

namespace Rv64mc.ProofF.Layout.StateDerived

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr AllocNew allocAt_frame keepA_out keepA_live)
open Rv64mc.GenF.Verifier.Layout.Flushes.StateDerived (Link tmpl)

variable {V : Ent} {L : Link} {needC needG : Nat} {f : Flushes} {npc nfp : Form} {ebs nbs fbs : List Hole}

/-- A frame slot from the frame's top. -/
theorem sl_top (V : Ent) (o : Nat) :
    sl V.sp o = V.top + BitVec.ofNat 64 (2 ^ 64 - 0x70 + o) := by
  unfold sl Ent.sp
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The memory after the prologue**: `ra`, `s0`, `s1`, `s2` to `s6` stored below `top`. -/
abbrev memP (V : Ent) : MachineState :=
  (((((((V.m0.setMem (V.top + 18446744073709551608#64) V.ret).setMem (V.top + 18446744073709551600#64)
    (V.R0 .x8)).setMem (V.top + 18446744073709551592#64) (V.R0 .x9)).setMem (V.top + 18446744073709551584#64)
    (V.R0 .x18)).setMem (V.top + 18446744073709551576#64) (V.R0 .x19)).setMem (V.top + 18446744073709551568#64)
    (V.R0 .x20)).setMem (V.top + 18446744073709551560#64) (V.R0 .x21)).setMem (V.top + 18446744073709551552#64)
    (V.R0 .x22)

set_option hygiene false in
/-- Two words below the frame's top apart (with `hs` and the word's bounds in scope). -/
local macro "nevP" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat
  first
  | rw [hs _ (by decide) (by decide), hs _ (by decide) (by decide)]; simp only [BitVec.toNat_ofNat]; omega
  | rw [hs _ (by decide) (by decide)]; simp only [BitVec.toNat_ofNat]; omega))

/-- **`Base` after the prologue**, owning the entry's owned blocks. -/
theorem base_entry (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {r : Reg → Word} (h2 : r .x2 = V.sp)
    (hks : KS V r) : ∃ g, Base V 0 V.own r (memP V) g V.live := by
  have hfr := hO.fr
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hO.win
  have hl := V.env.layout
  obtain ⟨g, hA, hown, hτ⟩ := hO.hheap
  have hs : ∀ c : Word, 18446744073709551504 ≤ c.toNat → c.toNat ≤ 18446744073709551608 →
      (V.top + c).toNat = V.top.toNat - (2 ^ 64 - c.toNat) := fun c h1 h2 => toNat_neg (by omega) (by omega)
  have hk : ∀ a : Word, ¬(V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) →
      (memP V).getMem a = V.m0.getMem a := fun a ha => by
    unfold memP
    simp (disch := nevP) only [MachineState.getMem_setMem_ne]
  have hF : FrameW (fun a => V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) V.m0 (memP V) := hk
  have hnd := canon_nodup hA.1.2.2.1
  refine ⟨g, h2, ?_, hks, ⟨allocAt_frame hA hF fun a h => keepA_out hA.1 ⟨by omega, by omega⟩,
    (List.subperm_append_diff_self_of_count_le (List.subperm_ext_iff.1 (hO.pre.2.1.subperm hown))).symm,
    fun b hb => .inl hb, by omega⟩, fun a ha => hk a fun h => ha (StepW.stack h.1 h.2),
    EnvH.static_frameW hO.st hF fun a h => .inr (by omega), by simp only [MachineState.code_setMem]⟩
  unfold Saved memP
  simp only [sl_top V 0x68, sl_top V 0x60,
    sl_top V 0x58, sl_top V 0x50,
    sl_top V 0x48, sl_top V 0x40,
    sl_top V 0x38, sl_top V 0x30]
  simp (disch := nevP) only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd, MachineState.getMem_setMem_ne,
    MachineState.getMem_setMem_eq, and_self]

/-- **An allocation's `Err` branch is a stop** where its size is charged within the peak. -/
theorem alloc_err (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {D s : Nat} {B : List Hole} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hB : Base V D B r M g lv)
    (hD : D + alignSize s ≤ stateDerivedP f.push.length f.pull.length) (hn : galloc g s 8 = none) :
    ∀ fr st r' m', r' .x10 = 2 → rvIsa.accept V.p stmtCtx ⟨fr :: st, r', m'⟩ → V.Q ⟨fr :: st, r', m'⟩ :=
  fun fr st r' m' h10 hacc => hO.hstop fr st r' m' ⟨h10, fun hr =>
    galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 ⟨1, rfl⟩ hn (by unfold Room at hr ⊢; omega)⟩ hacc

/-- **`Base` after an inlined allocation** of `s` bytes into the slot `S = sp + 0x18` (its size word at `Z`), the
caller's `used` raised at `A`, then stores `M3` into the new block or the frame's slots below the saves: `Base` at
the drift raised by the block's size, the block added; every word of a block in use before as at the call. -/
theorem base_alloc (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {D s q : Nat} {B : List Hole}
    {r r' : Reg → Word} {M m1 M3 : MachineState} {g g' : LHeap} {lv : List Hole} {S Z A : Word}
    (hB : Base V D B r M g lv) (hlv : ∀ b ∈ V.live, b ∈ lv) (hS : S.toNat = V.sp.toNat + 0x18)
    (hZ : Z.toNat = S.toNat + 16) (hA : A.toNat = V.env.alloc.heap)
    (hN : AffNew V.env g lv (V.τ + D) s 8 q g' S.toNat A m1)
    (hfr : ∀ a, ¬(StepW V.env lv V.sp a ∨ a = S ∨ a = S + 8 ∨ a = S + 16) → m1.getMem a = M.getMem a)
    (hst : V.env.Static m1)
    (hF3 : ∀ a : Word, ¬((⟨q, alignSize s⟩ : Hole).Mem a.toNat ∨
      (V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x30)) →
      M3.getMem a = (m1.setMem A (m1.getMem A + m1.getMem Z)).getMem a)
    (hcode : M3.code = M.code) (h2 : r' .x2 = V.sp) (hks : KS V r') :
    Base V (D + alignSize s) (B ++ [⟨q, alignSize s⟩]) r' M3 g' (⟨q, alignSize s⟩ :: lv) ∧
      ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M3.getMem a = M.getMem a := by
  have hNd := hN.done Z hZ
  have hfr0 := hO.fr
  have hi := hO.img
  have hl := V.env.layout
  have hok := V.env.alloc_ok.2.2.2.2
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hO.win
  have hqlo := hNd.lo
  have hqhi := hNd.hi
  have e8 : (S + 8).toNat = S.toNat + 8 := by rw [BitVec.toNat_add]; simp; omega
  have e16 : (S + 16).toNat = S.toNat + 16 := by rw [BitVec.toNat_add]; simp; omega
  have kA : ∀ a : Word, a.toNat ≠ V.env.alloc.heap →
      (m1.setMem A (m1.getMem A + m1.getMem Z)).getMem a = m1.getMem a := fun a ha =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  have hF3' : FrameW (fun a : Word => (⟨q, alignSize s⟩ : Hole).Mem a.toNat ∨
      (V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x30)) (m1.setMem A (m1.getMem A + m1.getMem Z)) M3 := hF3
  -- the words the call and the stores keep
  have kM : ∀ a : Word, ¬ StepW V.env lv V.sp a → (a.toNat < V.sp.toNat ∨ V.sp.toNat + 0x30 ≤ a.toNat) →
      a.toNat ≠ V.env.alloc.heap → ¬ (⟨q, alignSize s⟩ : Hole).Mem a.toNat → M3.getMem a = M.getMem a :=
    fun a h1 h3 h4 h5 => by
      rw [hF3 a fun h => h.elim h5 fun h' => by omega, kA a h4]
      refine hfr a ?_
      rintro (h | h | h | h)
      · exact h1 h
      · rw [h] at h3; omega
      · rw [h] at h3; omega
      · rw [h] at h3; omega
  refine ⟨⟨h2, saved_slots hB.saved fun o' h1 h3 => ?_, hks, ⟨?_, ?_, fun b hb => ?_, by have := hNd.top; omega⟩,
    fun a ha => ?_, ?_, hcode.trans hB.code⟩, fun c hc a ha => ?_⟩
  · have := sl_toNat hO (o := o') (by omega)
    refine kM _ (fun h => ?_) (.inr (by omega)) (by omega) (by simp only [Hole.Mem, Hole.stop]; omega)
    rcases h with h | h | h | h
    · omega
    · exact h
    · omega
    · omega
  · refine allocAt_frame hNd.mem hF3' fun a ha => ?_
    rcases ha with ha | ⟨h1, h3⟩
    · exact hNd.keepA ha
    · exact keepA_out hNd.mem.1 ⟨by omega, by omega⟩
  · have e : B ++ [(⟨q, alignSize s⟩ : Hole)] ++ V.live.diff V.own = B ++ ⟨q, alignSize s⟩ :: V.live.diff V.own := by
      simp
    rw [e]
    exact (hB.heap.2.1.cons _).trans List.perm_middle.symm
  · rcases List.mem_append.1 hb with hb | hb
    · rcases hB.heap.2.2.1 b hb with h | ⟨h, h'⟩
      · exact .inl h
      · exact .inr ⟨h, by omega⟩
    · rw [List.mem_singleton.1 hb]
      have := hNd.mem.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
      have := hNd.top
      exact .inr ⟨fun h => hNd.fresh (hlv _ h), by omega⟩
  · by_cases hb : (⟨q, alignSize s⟩ : Hole).Mem a.toNat
    · exact absurd ((hNd.stepW (sp := V.top) hb).mono (fun b hb => hlv b hb) le_rfl) ha
    by_cases hst' : V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x30
    · exact absurd (StepW.stack (by omega) (by omega)) ha
    by_cases hh : a.toNat = V.env.alloc.heap
    · exact absurd (StepW.static (by omega) (by omega)) ha
    rw [hF3 a fun h => h.elim hb hst', kA a hh, hfr a ?_, hB.frame a ha]
    rintro (h | h | h | h)
    · exact ha (h.mono (fun b hb => hlv b hb) (by omega))
    · exact ha (StepW.stack (by rw [h]; omega) (by rw [h]; omega))
    · exact ha (StepW.stack (by rw [h]; omega) (by rw [h]; omega))
    · exact ha (StepW.stack (by rw [h]; omega) (by rw [h]; omega))
  · refine EnvH.static_frameW (V.env.static_setMem hst (by omega)) hF3' fun a ha => ?_
    rcases ha with ha | ⟨h1, -⟩
    · simp only [Hole.Mem, Hole.stop] at ha; omega
    · omega
  · have hcb := blk_heap hO hB.heap.1 hc
    have ha' := ha
    simp only [Hole.Mem, Hole.stop] at ha'
    refine kM a (fun h => hO.not_stepW_live hB.heap.1 hc ha (h.mono (fun b hb => hb) (by omega)))
      (.inl (by omega)) (by omega) fun hm => ?_
    have hne : c ≠ ⟨q, alignSize s⟩ := fun e => hNd.fresh (e ▸ hc)
    have hd := Layout.live_disj hNd.mem (List.mem_cons_of_mem _ hc) (List.mem_cons_self ..) hne
    unfold Disj at hd
    simp only [Hole.Mem, Hole.stop] at hd hm
    omega

/-- **`Base` after stores** into the new blocks of `B` (outside the entry's live set) or the frame's slots below the
saves. -/
theorem Base.store (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {D : Nat} {B : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} {g : LHeap} {lv : List Hole} (hB : Base V D B r M g lv) (hlv : ∀ b ∈ V.live, b ∈ lv)
    (hF : ∀ a : Word, ¬((∃ b ∈ B, b ∉ V.live ∧ b.Mem a.toNat) ∨
      (V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x30)) → M'.getMem a = M.getMem a)
    (hcode : M'.code = M.code) (h2 : r' .x2 = V.sp) (hks : KS V r') : Base V D B r' M' g lv := by
  have hfr0 := hO.fr
  have hi := hO.img
  have hl := V.env.layout
  have hok := V.env.alloc_ok.2.2.2.2
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hO.win
  have hF' : FrameW (fun a : Word => (∃ b ∈ B, b ∉ V.live ∧ b.Mem a.toNat) ∨
      (V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x30)) M M' := hF
  have hblk : ∀ a : Word, (∃ b ∈ B, b ∉ V.live ∧ b.Mem a.toNat) → 0x20000000 ≤ a.toNat ∧ a.toNat < 0x78000000 ∧
      ∃ b ∈ lv, b ∉ V.live ∧ b.Mem a.toNat := fun a ⟨b, hb, hbl, hm⟩ => by
    have := blk_heap hO hB.heap.1 (hB.heap.memB hb)
    simp only [Hole.Mem, Hole.stop] at hm
    exact ⟨by omega, by omega, b, hB.heap.memB hb, hbl, by simp only [Hole.Mem, Hole.stop]; omega⟩
  refine ⟨h2, saved_slots hB.saved fun o' h1 h3 => hF _ ?_, hks, ⟨allocAt_frame hB.heap.1 hF' fun a ha => ?_,
    hB.heap.2⟩, fun a ha => ?_, EnvH.static_frameW hB.static hF' fun a ha => ?_, hcode.trans hB.code⟩
  · have := sl_toNat hO (o := o') (by omega)
    rintro (h | h)
    · have := hblk _ h; omega
    · omega
  · rcases ha with h | ⟨h1, h3⟩
    · obtain ⟨-, -, b, hb, -, hm⟩ := hblk a h
      have := blk_heap hO hB.heap.1 hb
      simp only [Hole.Mem, Hole.stop] at hm
      exact keepA_live hB.heap.1.1 (by omega) hb (by simp only [Hole.Mem, Hole.stop]; omega)
    · exact keepA_out hB.heap.1.1 ⟨by omega, by omega⟩
  · refine (hF a fun h => ?_).trans (hB.frame a ha)
    rcases h with h | ⟨h1, h3⟩
    · obtain ⟨h1, h3, b, hb, hbl, hm⟩ := hblk a h
      refine ha (StepW.free (by omega) (by omega) fun c hc hcm => hbl ?_)
      have hc' := hlv c hc
      by_contra hne
      have hd := Layout.live_disj hB.heap.1 hc' hb (fun e => hne (e ▸ hc))
      unfold Disj at hd
      simp only [Hole.Mem, Hole.stop] at hd hm hcm
      omega
    · exact ha (StepW.stack (by omega) (by omega))
  · rcases ha with h | ⟨h1, -⟩
    · have := hblk a h; omega
    · omega

/-- **`Base` is `PB`**: `StepW` of the entry lies in the contract's `HeapW`. -/
theorem Base.toPB (hO : Ok V L needC needG f npc nfp ebs nbs fbs) {D : Nat} {B : List Hole} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hB : Base V D B r M g lv) : PB V D B r M g lv :=
  ⟨hB.hsp, hB.saved, hB.ks, hB.heap, fun a ha => hB.frame a fun h => ha (h.heapW (fun b hb _ => hb)
    (by rw [hO.hsp])), hB.static, hB.code⟩

/-- **`constant(c)`'s one term** at `q`: the empty monomial (capacity `0`, any pointer, length `0`) and `c`'s limbs. -/
theorem cstTerm {M : MachineState} {q w : Word} {c : LeanVM.Parameters.E} (h0 : M.getMem q = 0#64)
    (h8 : M.getMem (q + 8#64) = w) (h16 : M.getMem (q + 16#64) = 0#64) (h24 : M.getMem (q + 24#64) = (limbs c).1)
    (h32 : M.getMem (q + 32#64) = (limbs c).2) : TermAtH M q ([], c) [] := by
  refine ⟨⟨0, w, [], [], ?_, ?_, ?_, le_rfl, by decide, by simpa using w.isLt, .inl ⟨rfl, rfl⟩, rfl,
    fun k h => absurd h (by simp), rfl⟩, ?_, ?_⟩
  · simpa [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.cap] using h0
  · simpa [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.ptr] using h8
  · simpa [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.len] using h16
  · simpa [GenF.Layouts.VecUsizeE.f1, GenF.Layouts.E.c0] using h24
  · simpa [GenF.Layouts.VecUsizeE.f1, GenF.Layouts.E.c1, BitVec.add_assoc] using h32

/-- **`constant(c)` with its header `(1, q, 1)` at `a`** over its one term at `q`, owning the term's buffer. -/
theorem cstForm {M : MachineState} {a q : Word} {c : LeanVM.Parameters.E} (ht : TermAtH M q ([], c) [])
    (hp : q.toNat + 40 < 2 ^ 64) (h0 : M.getMem a = 1#64) (h8 : M.getMem (a + 8#64) = q)
    (h16 : M.getMem (a + 16#64) = 1#64) : FormAtH M a (constantRust c) [⟨q.toNat, 40⟩] := by
  refine ⟨1, q, [⟨q.toNat, 40⟩], [[]], ?_, ?_, ?_, by simp [constantRust], by decide, by simpa using hp,
    .inr ⟨by decide, _, rfl, rfl, show 40 = alignSize 40 by decide⟩, by simp [constantRust], fun k hk _ => ?_,
    by simp⟩
  · simpa [GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap] using h0
  · simpa [GenF.Layouts.Form.terms, GenF.Layouts.Vec.ptr] using h8
  · simpa [GenF.Layouts.Form.terms, GenF.Layouts.Vec.len, constantRust] using h16
  · simp only [constantRust, List.length_cons, List.length_nil] at hk
    obtain rfl : k = 0 := by omega
    simpa [constantRust] using ht

end Rv64mc.ProofF.Layout.StateDerived
