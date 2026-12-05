/-
  Rv64mcFaithful.ProofF.Main.P2Defs

  **The boundary between P2 and P3** (label 136, not a frozen cut): the stream read in full (the loop at 123 left, or
  an empty stream from 97 or 119), before the leftover test of the phases' count. `X136` keeps what labels 136 on
  read: the frame, the bytecode and the public input (`Hd`), the stream's buffer (`s6`, capacity `s9`, length `s8`,
  `StreamAt`), the reader (`s7`, `s2` the words left) at the phases' count, and the heap at `Bytecode::new`'s share
  plus the stream's buffer. `K136` is its head. Also the stream's buffer grown by one scalar (`bufE_push`).

  ## Main definitions

  * `X136`, `K136`, `StreamFits`

  ## Main results

  * `bufE_push`, `HeapM.disj`
-/

import Rv64mcFaithful.ProofF.Main.PCommon
import Rv64mc.Model.Extra.Transcript

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut

variable (env : EnvH) (words : List Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole)
  (regs : Reg → Word) (m : MachineState)

/-- **Label 136, the stream read**: the frame, the bytecode and the public input, the stream `st` in its buffer, the
reader at the phases' count (`s7`, `s2` the words left), the heap at `Bytecode::new`'s share and the stream's buffer.
-/
structure X136 (bc : List K) (pi : Digest) (b : Model.BytecodeRust) (bbs bst : List Hole) (st : List E) : Prop where
  hd : Hd env words R0 m0 regs m bc pi b bbs
  stream : StreamAt regs m ⟨bc, pi, st⟩ bst
  reader : ∃ pos, Rd words (.phaseCount ⟨bc, pi, st⟩) pos (regs .x23) (regs .x18)
  heap : HeapM env live m (bbs ++ bst) (newSpent bc.length + vecBytes st.length 16)

/-- `X136`, label 136. -/
def K136 (V : Ent) : Prop :=
  ∀ bc pi b bbs bst st, From V (fun lv r M => X136 V.env V.words V.R0 V.m0 lv r M bc pi b bbs bst st) 272

/-- **Room for the stream's buffer** (label 86, the budget obligation of its `halt` at 88): on a decodable input
whose bytecode `Bytecode::new` prepares, at the stream's count `k`, `Bytecode::new`'s share and the buffer of `k`
scalars are within `decodeP`. Proved apart (`P2Budget.streamFits`). -/
def StreamFits : Prop :=
  ∀ (words : List Word) (bc : List K) (pi : Digest) (k : Nat) (r : List Word) (b : Model.BytecodeRust),
    Tracks words (.stream bc pi k []) r → newOf bc = some b → decodeInput words ≠ none →
      newSpent bc.length + vecBytes k 16 ≤ decodeP words

/-- **Two distinct blocks a cut names are disjoint.** -/
theorem HeapM.disj {env : EnvH} {live own : List Hole} {m : MachineState} {S : Nat} (h : HeapM env live m own S)
    {x y : Hole} (hx : x ∈ own) (hy : y ∈ own) (hne : x ≠ y) : Disj x y := by
  obtain ⟨hp, -, -, τ, ⟨g, hA, -, -⟩, -⟩ := h
  have hd := hA.1.2.2.1.disj.sublist (List.sublist_append_right _ _)
  have : Std.Symm Disj := ⟨fun _ _ h => Disj.symm h⟩
  exact hd.forall (hp.mem_iff.2 hx) (hp.mem_iff.2 hy) hne

/-- **The stream's buffer grown by one scalar**: its limbs stored at the next slot, the scalars before kept. -/
theorem bufE_push {M M' : MachineState} {ptr : Word} {cap : Nat} {acc : List E} {bst : List Hole} {c0 c1 : Word}
    (h : BufPre GenF.Layouts.E.byteSize (fun M a e eb => EAtH M a (limbsW e) ∧ eb = []) M ptr cap acc bst)
    (hl : acc.length < cap)
    (hk : ∀ j < acc.length, M'.getMem (ptr + BitVec.ofNat 64 (16 * j)) = M.getMem (ptr + BitVec.ofNat 64 (16 * j)) ∧
      M'.getMem (ptr + BitVec.ofNat 64 (16 * j) + 8#64) = M.getMem (ptr + BitVec.ofNat 64 (16 * j) + 8#64))
    (h0 : M'.getMem (ptr + BitVec.ofNat 64 (16 * acc.length)) = c0)
    (h1 : M'.getMem (ptr + BitVec.ofNat 64 (16 * acc.length) + 8#64) = c1) :
    BufPre GenF.Layouts.E.byteSize (fun M a e eb => EAtH M a (limbsW e) ∧ eb = []) M' ptr cap
      (acc ++ [scalarOf c0 c1]) bst := by
  obtain ⟨buf, ebs, -, hcap, hn, hb, h8, hel, he, rfl⟩ := h
  refine ⟨buf, ebs ++ [[]], by simp; omega, hcap, hn, hb, h8, by simp [hel], fun k hk1 hk1' => ?_, by simp⟩
  simp only [GenF.Layouts.E.byteSize, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero] at *
  rcases Nat.lt_or_ge k acc.length with hk2 | hk2
  · obtain ⟨⟨e0, e1⟩, ee⟩ := he k hk2 (by omega)
    rw [List.getElem_append_left hk2, List.getElem_append_left (by omega)]
    obtain ⟨k0, k1⟩ := hk k hk2
    exact ⟨⟨k0.trans e0, k1.trans e1⟩, ee⟩
  · have hk3 : k = acc.length := by simp at hk1; omega
    subst hk3
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_cons_zero, hel]
    refine ⟨⟨?_, ?_⟩, by simp⟩
    · rw [h0]; exact (congrArg Prod.fst (Model.limbs_ofLimbsW (c0, c1))).symm
    · rw [h1]; exact (congrArg Prod.snd (Model.limbs_ofLimbsW (c0, c1))).symm

end Rv64mc.ProofF.Main
