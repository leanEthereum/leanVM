/-
  Rv64mc.Proof.Whir.SubspaceRootsW.Inv

  `SubspaceRootsT`'s invariants with values: `roots`' words at the pointer of its header, as many as its length
  (`Rts`), its buffer apart from the layer's (`Sep`), the layer's words, and the rest of `Model.subspaceRootsLoop`
  from them equal to `Model.subspaceRootsRust`'s whole loop. Both buffers are kept by anything that keeps the
  header's three words and the buffers' words (`Rts.keep`, `Sep.keep`), as a callee's frame does for words below
  `NEXT` outside its `out` (`words_call`) and a store does outside them (`words_store`).

  ## Main definitions

  * `Rts`, `Sep`, `FinInvW`, `MInvW`, `FInvW`, `OInvW`, `IInvW`, `RInvW`, `PInvW`

  ## Main results

  * `Rts.keep`, `Sep.keep`, `words_call`, `words_store`, `rts_live`
-/

import Rv64mc.Proof.Whir.SubspaceRootsT
import Rv64mc.Proof.Whir.SubspaceRootsW.Model
import Rv64mc.Proof.Runtime.WBufW

namespace Rv64mc.Proof.Whir.SubspaceRootsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Whir.SubspaceRootsT
open Rv64mc.Proof.Whir.NovelBasisW (kWords_length kWords_append)

/-- `roots`' words `rs` at the pointer of its header (`top - 144`), as many as its length (`top - 136`). -/
def Rts (top : Word) (rs : List K) (M : MachineState) : Prop :=
  WordsAt M (M.getMem (top + 18446744073709551472#64)) (kWords rs) ∧
    rs.length = (M.getMem (top + 18446744073709551480#64)).toNat

/-- `roots`' buffer (its capacity at `top - 152`) apart from the layer's `n` words at `p`. -/
def Sep (top p : Word) (n : Nat) (M : MachineState) : Prop :=
  (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551464#64)).toNat ≤
    p.toNat ∨ p.toNat + 8 * n ≤ (M.getMem (top + 18446744073709551472#64)).toNat

/-- The exit with values: `FinInv`, `roots` the model's answer. -/
def FinInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  FinInv env ret top regs m R M ∧ ∃ rs, Rts top rs M ∧ Model.subspaceRootsRust (regs .x11).toNat = some rs

/-- After the allocations with values: `roots = [1]`, apart from the layer's buffer (at `top - 120`). -/
def MInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  MInv env ret top regs m R M ∧ Rts top [1] M ∧
    ((regs .x11).toNat = 0 ∨ Sep top (M.getMem (top + 18446744073709551496#64)) (regs .x11).toNat M)

/-- The fill loop's head with values: `roots = [1]`, the layer's first `i - 1` words `1 << 1`, ..., `1 << (i - 1)`
    (`i` in `x12`). -/
def FInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (p : Word) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  FInv env ret top regs m p j R M ∧ Rts top [1] M ∧ Sep top p (regs .x11).toNat M ∧
    WordsAt M p (kWords ((List.range' 1 ((R .x12).toNat - 1)).map Model.kShl))

/-- The passes' head with values, `k` words left: the roots `rs`, the layer `ly`, the rest of the loop from them the
    whole loop. -/
def OInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (p : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  OInv env ret top regs m p k R M ∧ ∃ rs ly : List K, Rts top rs M ∧ Sep top p (regs .x11).toNat M ∧
    WordsAt M p (kWords ly) ∧ ly.length = k ∧
    Model.subspaceRootsRust (regs .x11).toNat = Model.subspaceRootsLoop k rs ly

/-- The layer's loop head with values, `j` of its `k` words left: the last root in `x21`, the first `k - j` words
    rewritten. -/
def IInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (p : Word) (k j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  IInv env ret top regs m p k j R M ∧ ∃ rs ly : List K, Rts top rs M ∧ Sep top p (regs .x11).toNat M ∧
    ly.length = k ∧ Model.subspaceRootsRust (regs .x11).toNat = Model.subspaceRootsLoop k rs ly ∧
    R .x21 = (rs.getLastD 0).toBitVec ∧
    WordsAt M p (kWords ((ly.take (k - j)).map (SubspaceAtW.step (rs.getLastD 0)) ++ ly.drop (k - j)))

/-- After the layer's loop with values: every word rewritten. -/
def RInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (p : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  RInv env ret top regs m p k R M ∧ ∃ rs ly : List K, Rts top rs M ∧ Sep top p (regs .x11).toNat M ∧
    ly.length = k ∧ Model.subspaceRootsRust (regs .x11).toNat = Model.subspaceRootsLoop k rs ly ∧
    WordsAt M p (kWords (ly.map (SubspaceAtW.step (rs.getLastD 0))))

/-- Before the push with values: the first word `f` in `x9`, the rest of the layer at `p`, the loop one pass on. -/
def PInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (p : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  PInv env ret top regs m p k R M ∧ ∃ (rs : List K) (f : K) (rest : List K), Rts top rs M ∧
    Sep top p (regs .x11).toNat M ∧ R .x9 = f.toBitVec ∧ WordsAt M p (kWords rest) ∧ rest.length = k - 1 ∧
    Model.subspaceRootsRust (regs .x11).toNat = Model.subspaceRootsLoop (k - 1) (rs ++ [f]) rest

/-- **`Rts` kept** by a memory agreeing on the header's pointer and length and on the words. -/
theorem Rts.keep {top : Word} {rs : List K} {M X : MachineState} (h : Rts top rs M)
    (hp : X.getMem (top + 18446744073709551472#64) = M.getMem (top + 18446744073709551472#64))
    (hl : X.getMem (top + 18446744073709551480#64) = M.getMem (top + 18446744073709551480#64))
    (hk : Keeps M X (M.getMem (top + 18446744073709551472#64)) (8 * rs.length)) : Rts top rs X := by
  refine ⟨?_, by rw [hl]; exact h.2⟩
  rw [hp]
  exact h.1.keep (by rw [kWords_length]; exact hk)

/-- **`Sep` kept** by a memory agreeing on the header's capacity and pointer. -/
theorem Sep.keep {top p : Word} {n : Nat} {M X : MachineState} (h : Sep top p n M)
    (hc : X.getMem (top + 18446744073709551464#64) = M.getMem (top + 18446744073709551464#64))
    (hp : X.getMem (top + 18446744073709551472#64) = M.getMem (top + 18446744073709551472#64)) : Sep top p n X := by
  unfold Sep at *; rw [hc, hp]; exact h

/-- Words below `NEXT`, kept by a callee's frame whose `out` misses them. -/
theorem words_call {env : Env} {M X : MachineState} {t a : Word} {out : Word → Prop} {ws : List Word}
    (h : WordsAt M a ws) (hf : env.Frame t out M X) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hl : a.toNat + 8 * ws.length ≤ (env.next M).toNat) (hout : ∀ b, InRange a (8 * ws.length) b → ¬ out b) :
    WordsAt X a ws :=
  h.keep (hf.keeps_live hnx hl hout)

/-- Words kept by a store outside them. -/
theorem words_store {M : MachineState} {a c v : Word} {ws : List Word} (h : WordsAt M a ws)
    (hc : c.toNat < a.toNat ∨ a.toNat + 8 * ws.length ≤ c.toNat) : WordsAt (M.setMem c v) a ws :=
  h.keep (Keeps.setMem fun hr => by unfold InRange at hr; omega)

/-- `roots`' words lie in its buffer, below `NEXT`. -/
theorem rts_live {env : Env} {m M : MachineState} {top : Word} {rs : List K} (h : Rts top rs M)
    (hB : RV env m top M) :
    (M.getMem (top + 18446744073709551472#64)).toNat + 8 * rs.length ≤
      (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551464#64)).toNat ∧
    (M.getMem (top + 18446744073709551472#64)).toNat + 8 * rs.length ≤ (env.next M).toNat := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hB
  have := h.2
  omega

end Rv64mc.Proof.Whir.SubspaceRootsW
