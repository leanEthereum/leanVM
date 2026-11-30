/-
  Rv64mc.Proof.WalkB.Lower

  `walk`'s no-abort precondition at a lower heap end (`preB_lower`): at `env.lowerHeap hE` with `hE = NEXT + wB`,
  every object the entry names is in a window still, being owned by the caller (below `NEXT` or on the stack) or
  `Placed` (the proof's stream). With it `within` bounds `walk`'s heap use by `wB` (`HoldsT.within`).

  ## Main results

  * `blocksT_lower`, `bcT_lower`, `proofT_lower`, `ctx_lower`, `preB_lower`, `within`
-/

import Rv64mc.Proof.WalkB.Defs
import Rv64mc.Proof.WalkB.KeepsNext
import Rv64mc.Proof.Transcript.MerkleB

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (Ctx PreT PostT Out BcT)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed InWin.lower VecT.lower)
open Rv64mc.Proof.Bytecode.BlocksReprT (BlocksT)

variable {env : Env} {m : MachineState} {hE : Word}

/-- `n` elements of `s` bytes from `a` inside a vector's buffer of capacity `c` are `Placed`. -/
theorem placed_buf {c q : Word} {s j : Nat} (hb : BufT env m c q s) (hj : j < c.toNat) :
    Placed env m (q + BitVec.ofNat 64 (s * j)) s := by
  rcases hb with h0 | ⟨-, hl, -⟩
  · omega
  · unfold Env.Live at hl
    have := (env.next m).isLt
    have hsj : s * j + s ≤ c.toNat * s := by
      have h1 := Nat.mul_le_mul_left s (Nat.succ_le_of_lt hj)
      rw [Nat.mul_succ] at h1
      rw [Nat.mul_comm c.toNat]; exact h1
    left
    rw [toNat_add_ofNat (by omega)]
    omega

/-- `BlocksT` at a heap end no lower than `NEXT`: each block's header lies in the bytecode's blocks buffer. -/
theorem blocksT_lower {a : Word} (hV : VecT env m a 24) (hB : BlocksT env m (vecPtr m a) (vecLen m a).toNat)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    BlocksT (env.lowerHeap hE) m (vecPtr m a) (vecLen m a).toNat := fun j hj => by
  obtain ⟨hv, hm⟩ := hB j hj
  have hbuf := Proof.Layout.FormReprT.vecT_buf hV
  exact ⟨VecT.lower hv (placed_buf hbuf.1 (by have := hV.2.2; omega)) hn hle, hm⟩

/-- `BcT` at a heap end no lower than `NEXT`. -/
theorem bcT_lower {top a : Word} (h : BcT env m top a) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    BcT (env.lowerHeap hE) m top a := by
  obtain ⟨hw, ha, ho, hv, hb⟩ := h
  have hp : Placed env m a Layouts.Bytecode.byteSize := by
    rcases ho.1 with h | h
    · exact .inl h
    · exact .inr (by omega)
  have hp24 : Placed env m a Layouts.Vec.byteSize := by
    unfold Placed at hp ⊢; simp only [Layouts.Bytecode.byteSize, Layouts.Vec.byteSize] at hp ⊢; omega
  exact ⟨InWin.lower hw hp hn hle, ha, ho, VecT.lower hv hp24 hn hle, blocksT_lower hv hb hn hle⟩

/-- `ProofT` at a heap end no lower than `NEXT`, its header owned and its stream empty or `Placed`. -/
theorem proofT_lower {top q : Word} (h : Transcript.TranscriptReprT.ProofT env m q)
    (ho : env.Owned m top q Layouts.Proof.byteSize) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hs : (m.getMem (q + 0x10#64)).toNat = 0 ∨
      Placed env m (m.getMem (q + 8#64)) (16 * (m.getMem (q + 0x10#64)).toNat))
    (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    Transcript.TranscriptReprT.ProofT (env.lowerHeap hE) m q := by
  obtain ⟨ha, hw, hsw⟩ := h
  refine ⟨ha, InWin.lower hw (placed_of_owned' ho hlim) hn hle, ?_⟩
  rcases hsw with h0 | ⟨hw', ha'⟩
  · exact .inl h0
  · rcases hs with h0 | hp
    · exact .inl h0
    · exact .inr ⟨InWin.lower hw' hp hn hle, ha'⟩
where
  placed_of_owned' {a : Word} {n : Nat} (h : env.Owned m top a n) (hlim : env.stackLimit.toNat ≤ top.toNat) :
      Placed env m a n := by
    rcases h.1 with h | h
    · exact .inl h
    · exact .inr (by omega)

/-- `WalkT.Ctx` at a heap end no lower than `NEXT`, the proof's stream empty or `Placed`. -/
theorem ctx_lower {top : Word} {regs : Reg → Word} (hC : Ctx env top regs m) (hCB : CtxB env top regs m)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hn : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hle : (env.next m).toNat ≤ hE.toNat) : Ctx (env.lowerHeap hE) top regs m :=
  ⟨InWin.lower hC.wS (.inr (by have := hC.hS; omega)) hn hle, hC.aS, hC.hS, bcT_lower hC.bc hlim hn hle, hC.wI,
    hC.oI, proofT_lower hC.pT hC.pO hlim hCB.st hn hle, hC.pO, Transcript.MerkleB.OpeningsT.lower hC.pM hn hle⟩

/-- **`PreB` at the heap end `NEXT + wB`.** -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hE' : (env.next m).toNat + wB = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨hlim, hn, hC, hCB⟩ := pre_facts h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by have := hCB.fit; omega
  refine ⟨ctx_lower hC hCB hlim hn (by omega), ⟨hCB.st, hCB.bc.imp fun _ h => ⟨h.len, h.iv, h.blocks⟩, hCB.pos, ?_⟩⟩
  show (env.next m).toNat + wB ≤ (env.lowerHeap hE).heapEnd.toNat
  rw [Env.lowerHeap_heapEnd hhE]
  omega

/-- **`walk`'s heap use**: with no abort, `NEXT` at most `wB` bytes higher. -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env) (fun regs m r' m' => PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + wB) Out :=
  HoldsT.within (Pre := PreB) (B := fun _ _ => wB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.within
