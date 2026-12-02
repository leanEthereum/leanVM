/-
  Rv64mcFaithful.ProofF.Hash.KeccakF

  **`verifier::hash::keccak_f` keeps its contract** (`KeccakFC`, `KeccakF/Defs.lean`) on any program holding its
  faithful template at a link `L` whose three tables (the round constants, the `π` lane order, the `ρ` rotations)
  hold their words in the static data, from `memcpy`'s and `memset`'s contracts (`MemcpyGH`, `MemsetGH`), with
  `640` bytes of frame above the more either needs. The prologue and `memcpy` of the round constants
  (`Entry.entry_call`), the lanes loaded (`Entry.entry_load`), the `24` rounds (`Loop.loop_ok`), the epilogue
  (`Exit.exit_ok`).

  `memcpy`'s precondition asks the round constants' doublewords below the stack limit, rounded up to a doubleword;
  the static data gives their last word below its end, below the stack limit. The two meet where the stack limit is
  8-aligned (`hsl`), an environment fact the frozen statement lacks.

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakF.Entry
import Rv64mcFaithful.ProofF.Hash.KeccakF.Loop
import Rv64mcFaithful.ProofF.Hash.KeccakF.Exit

namespace Rv64mc.ProofF.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Hash.KeccakF (Link tmpl d_c192_f8e6964a_words d_c200_f4afdee4_words
  d_c100_179d68cc_words)
open Rv64mc.ProofF.BytecodeNew (MemcpyGH DstOk)
open Rv64mc.ProofF.Mem (MemsetGH)

/-- **`keccak_f` keeps its contract** at a link whose tables hold their words, with an 8-aligned stack limit. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataWords env L.d_c192_f8e6964a.addr d_c192_f8e6964a_words ∧
      DataWords env L.d_c200_f4afdee4.addr d_c200_f4afdee4_words ∧
      DataWords env L.d_c100_179d68cc.addr d_c100_179d68cc_words)
    (hsl : env.stackLimit.toNat % 8 = 0)
    {needC needS need : Nat} (hcpy : MemcpyGH env p L.memcpy.idx needC) (hset : MemsetGH env p L.memset.idx needS)
    (hneed : 640 + max needC needS ≤ need) : KeccakFC env p i need := by
  intro ws Q ret top rest regs m hpre _hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hlen, hal8, hdst, hwa⟩, hal⟩, hW⟩ := hpre
  rw [← hL.d_c192_f8e6964a, ← hL.d_c200_f4afdee4, ← hL.d_c100_179d68cc] at hdata
  obtain ⟨hrcd, hpid, hrhod⟩ := hdata
  have hmax := Nat.le_max_left needC needS
  have hmax' := Nat.le_max_right needC needS
  rw [hsp] at hdst
  have C : Ctx env L top regs m := ⟨hW, by omega, hal, hal8, by unfold DstOk at hdst; omega, hst, hpid, hrhod⟩
  obtain ⟨hr1, hr2, hr3⟩ := table_range hW hst hsl hrcd (by decide) (by decide)
  have hws : ∀ j < 25, m.getMem (regs .x10 + BitVec.ofNat 64 (8 * j)) = ws.getD j 0 := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hwa.2 j (by omega)
  exact entry_call hp hL hcpy hra hsp C (by omega) hst hrcd ⟨hr1, hr2, hr3⟩ hws fun R M hc =>
    entry_load hp C (fun R M hH => loop_ok hp hL hset C (by omega) hlen
      (fun R M hE => exit_ok hp C hlen hk hsp hE) 24 R M hH) hc

end Rv64mc.ProofF.Hash.KeccakF

/-- info: 'Rv64mc.ProofF.Hash.KeccakF.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Hash.KeccakF.total
