/-
  Rv64mc.Proof.MainB.SPaBase

  What the parts of `main`'s path loop with no abort (`SPaB`, `SLfB`, `SLeB`, `SSbB`, `SPsB`) share about the decoder:
  `DB` kept by a memory whose `NEXT` is not higher (`spa_dbMono`), the words at the reader in `main`'s memory
  (`spa_word`), the decoder's step on the words left once they are spelled out (`spa_drop`), and its step to the
  paths' loop when no sibling is left (`spa_sib0`).

  ## Main results

  * `spa_dbMono`, `spa_word`, `spa_drop`, `spa_sib0`
-/

import Rv64mc.Proof.MainB.Callees

namespace Rv64mc.Proof.MainB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Proof.MainT (Mem)

variable {env : Env}

/-- **`DB` kept** by a memory whose `NEXT` is not higher. -/
theorem spa_dbMono {words : List Word} {s : St} {ptr len : Word} {M X : MachineState}
    (h : DB env words s ptr len M) (hn : (env.next X).toNat ≤ (env.next M).toNat) : DB env words s ptr len X := by
  obtain ⟨pos, hD, hb⟩ := h
  exact ⟨pos, hD, by omega⟩

/-- **The word `k` past the reader** in `main`'s memory is the input's word `pos + k`. -/
theorem spa_word {words : List Word} {s : St} {pos : Nat} {ptr len : Word} {ret top : Word}
    {regs : Reg → Word} {m M : MachineState} (h : DecodeAt words s pos ptr len) (hpre : MainPre env words regs m)
    (hM : Mem env ret top regs m M) {k : Nat} (hk : pos + k < words.length) :
    M.getMem (ptr + BitVec.ofNat 64 (8 * k)) = words[pos + k] :=
  h.getMem (input_kept hpre hM) hk

/-- The words left, their first one spelled out. -/
theorem spa_drop {words : List Word} {pos : Nat} (h : pos < words.length) :
    words.drop pos = words[pos] :: words.drop (pos + 1) :=
  List.drop_eq_getElem_cons h

/-- **No sibling left**: the decoder's step to the paths' loop, reading no word, `owe` unchanged. -/
theorem spa_sib0 {words : List Word} {q : Loop} {idx : Nat} {leaf : List K} {sacc : List Digest} {ptr len : Word}
    {M : MachineState} (h : DB env words (.sib q idx leaf 0 sacc) ptr len M) :
    DB env words (.path (q.push idx leaf sacc)) ptr len M := by
  obtain ⟨pos, hD, hb⟩ := h
  exact ⟨pos, ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.next rfl⟩, by simpa [owe, Loop.push] using hb⟩

end Rv64mc.Proof.MainB
