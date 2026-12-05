/-
  Rv64mcFaithful.ProofF.Main.P3Common

  **What the openings' parts share**: a buffer's filled prefix kept by a memory agreeing on its slots and blocks
  (`BufPre.keep`), the stream's buffer kept (`streamAt_keep`), the write set of an inlined allocation site and its
  `used` store inside `MW` and apart from the blocks in use (`Ok.siteW`), a heap cut grown by a fresh block
  (`heapM_alloc`) or by a larger count (`HeapM.mono`).

  ## Main definitions

  * `PhasesFits`

  ## Main results

  * `BufPre.keep`, `streamAt_keep`, `Ok.siteW`, `heapM_alloc`, `HeapM.mono`
-/

import Rv64mcFaithful.ProofF.Main.P2Alloc
import Rv64mcFaithful.ProofF.Shared.Lemmas.Layout
import Rv64mcFaithful.ProofF.Shared.Lemmas.Move

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut
open Rv64mc.ProofF.Layout (ArrH InBlocks)
open Rv64mc.ProofF.Auto (AllocNew)
open Rv64mc.GenF.Main (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **Room for the outer vector** (label 151, the budget obligation of its `halt` at 153): on a decodable input whose
bytecode `Bytecode::new` prepares, at the phases' count `nph`, the stream's allocations and the outer vector of
`nph` phases are within `decodeP`. Proved apart (`P3Budget.phasesFits`). -/
def PhasesFits : Prop :=
  ∀ (words : List Word) (h : Head) (nph : Nat) (r : List Word) (b : Model.BytecodeRust),
    Tracks words (.phase h nph []) r → newOf h.bytecode = some b → decodeInput words ≠ none →
      phasesSpent h nph [] ≤ decodeP words

/-- **A buffer's filled prefix kept** by a frame writing outside its blocks, given that each element is kept by its
own slot and blocks. -/
theorem BufPre.keep {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop}
    (hEl : ∀ M M' p x eb, El M p x eb → p.toNat + sz < 2 ^ 64 →
      (∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + sz → M'.getMem y = M.getMem y) →
      (∀ y, InBlocks eb y → M'.getMem y = M.getMem y) → El M' p x eb)
    {M M' : MachineState} {ptr : Word} {cap : Nat} {xs : List α} {bs : List Hole}
    (h : BufPre sz El M ptr cap xs bs) {W : Word → Prop} (hf : FrameW W M M')
    (hW : ∀ a, W a → ∀ b ∈ bs, ¬ b.Mem a.toNat) : BufPre sz El M' ptr cap xs bs := by
  obtain ⟨buf, ebs, hle, hcap, hov, hB, h8, hel, he, rfl⟩ := h
  have hmul : sz * xs.length ≤ sz * cap := Nat.mul_le_mul_left sz hle
  have ha : ArrH sz El M' ptr xs ebs := ArrH.keep hEl ⟨hel, he⟩ (by omega) fun y hy => hf y fun hw => by
    rcases hy with ⟨h1, h2⟩ | ⟨b, hb, hm⟩
    · rcases hB with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbs⟩
      · omega
      · have := le_alignSize (sz * cap)
        exact hW y hw blk (by simp) (by unfold Hole.Mem Hole.stop; rw [hba, hbs]; omega)
    · exact hW y hw b (List.mem_append_right _ hb) hm
  exact ⟨buf, ebs, hle, hcap, hov, hB, h8, ha.1, ha.2, rfl⟩

/-- **The stream's buffer kept** by a frame writing outside its blocks, `s6`, `s8` and `s9` kept. -/
theorem streamAt_keep {regs regs' : Reg → Word} {M M' : MachineState} {h : Head} {bst : List Hole}
    (hs : StreamAt regs M h bst) {W : Word → Prop} (hf : FrameW W M M')
    (hW : ∀ a, W a → ∀ b ∈ bst, ¬ b.Mem a.toNat) (h22 : regs' .x22 = regs .x22) (h24 : regs' .x24 = regs .x24)
    (h25 : regs' .x25 = regs .x25) : StreamAt regs' M' h bst := by
  obtain ⟨e24, e25, hb⟩ := hs
  refine ⟨h24.trans e24, h25.trans (e25.trans h24.symm), h22 ▸ BufPre.keep ?_ hb hf hW⟩
  intro M M' p x eb ⟨he, heb⟩ hp hk _
  exact ⟨EAtH.keep (fun y h1 h2 => hk y h1 (by simpa [GenF.Layouts.E.byteSize] using h2)) he
    (by simp only [GenF.Layouts.E.byteSize] at hp; omega), heb⟩

/-- **An inlined allocation site's writes**: `allocate_first_fit`'s (the stack below `sp`, the allocator's static,
the heap outside the blocks in use), the frame's slots below `0x58` or from `0xb8` to the saved registers, `used`:
inside `MW`, outside the bytecode's and the public input's slots, apart from every block in use. -/
theorem Ok.siteW (hO : Ok V L need) {lv bs : List Hole} (hbs : ∀ x ∈ bs, x ∈ lv)
    (hbH : ∀ x ∈ bs, InHeapB V.env x) {a : Word}
    (ha : StepW V.env lv V.sp a ∨ (V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x58) ∨
      (V.sp.toNat + 0xb8 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x138) ∨ a = allocW V.env) :
    MW V a ∧ ¬ (V.sp.toNat + 0x58 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0xb8) ∧ ∀ x ∈ bs, ¬ x.Mem a.toNat := by
  have hw := hO.win
  unfold WinFacts at hw
  have hfrn := hO.frn
  have hi := hO.img
  unfold ImgFacts at hi
  have hout : ∀ x ∈ bs, a.toNat < V.env.alloc.bottom ∨ V.env.alloc.top ≤ a.toNat → ¬ x.Mem a.toNat :=
    fun x hx h hm => by have := hbH x hx; unfold InHeapB at this; unfold Hole.Mem Hole.stop at hm; omega
  rcases ha with ((⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl)
  · exact ⟨.inl ⟨h1, by omega⟩, by omega, fun x hx => hout x hx (.inr (by omega))⟩
  · exact h.elim
  · exact ⟨.inr (.inl ⟨h1, h2⟩), by omega, fun x hx => hout x hx (.inr (by omega))⟩
  · exact ⟨.inr (.inr ⟨h1, h2⟩), by omega, fun x hx hm => h3 ⟨x, hbs x hx, by simp, hm⟩⟩
  · exact ⟨.inl ⟨by omega, by omega⟩, by omega, fun x hx => hout x hx (.inr (by omega))⟩
  · exact ⟨.inl ⟨by omega, by omega⟩, by omega, fun x hx => hout x hx (.inr (by omega))⟩
  · have eA : (allocW V.env).toNat = V.env.alloc.heap := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨.inr (.inl ⟨by omega, by omega⟩), by omega, fun x hx => hout x hx (.inr (by omega))⟩

/-- **A heap cut at a larger count.** -/
theorem HeapM.mono {env : EnvH} {live own : List Hole} {m : MachineState} {S S' : Nat}
    (h : HeapM env live m own S) (hS : S ≤ S') : HeapM env live m own S' := by
  obtain ⟨hp, hh, hn, τ, hpre, hb⟩ := h
  exact ⟨hp, hh, hn, τ, hpre, by omega⟩

/-- **A heap cut grown by an allocation**: the fresh block in use and held last, the count raised by its size. -/
theorem heapM_alloc {env : EnvH} {lv own : List Hole} {M m : MachineState} {S τc s al q : Nat} {g g' : LHeap}
    (hheap : HeapM env lv M own S) (hτb : τc ≤ env.alloc.bottom + S) (hN : AllocNew env g lv τc s al q g' m) :
    HeapM env (⟨q, alignSize s⟩ :: lv) m (own ++ [⟨q, alignSize s⟩]) (S + alignSize s) := by
  obtain ⟨hlo, hhi, hal⟩ := hN.inHeap (le_refl _)
  have hnb : (⟨q, alignSize s⟩ : Hole) ∉ own := fun h => hN.fresh (hheap.perm.mem_iff.2 h)
  refine ⟨(hheap.perm.cons _).trans (List.perm_append_singleton _ _).symm, fun x hx => ?_,
    List.nodup_append.2 ⟨hheap.nodup, List.nodup_singleton _, fun x hx y hy he => by
      rw [List.mem_singleton.1 hy] at he; exact hnb (he ▸ hx)⟩,
    τc + alignSize s, ⟨g', hN.mem, by simp, hN.top⟩, by omega⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact hheap.heap x hx
  · rw [List.mem_singleton.1 hx]; exact ⟨hlo, hhi, hal⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Main.heapM_alloc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms heapM_alloc

end Rv64mc.ProofF.Main
