/-
  Rv64mcFaithful.ProofF.Hash.KeccakHash

  **`verifier::hash::keccak_hash(out, data, n)` keeps its contract** (`KeccakH`, `Shared/Contracts/Hash.lean`) on
  any program holding its faithful template at a link `L`, from the contracts of `keccak_f` (`KeccakFC`), `memcpy`
  (`MemcpyGH`) and `memset` (`MemsetGH`), with the frame `FRAME = 0x1f0` above the most any of them needs. The entry
  (`Entry.entry_ok`), the absorb loop over the full blocks (`Permute.loop_ok`: `xor_block` inlined, four parts per
  block, then `keccak_f`), the last block (`Tail.tail_ok`, `Pad.pad_ok`), its permutation, the digest and the return
  (`Exit.perm_ok`, `Exit.digest_ok`, `Exit.ret_ok`).

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakHash.Entry
import Rv64mcFaithful.ProofF.Hash.KeccakHash.Permute
import Rv64mcFaithful.ProofF.Hash.KeccakHash.Tail
import Rv64mcFaithful.ProofF.Hash.KeccakHash.Pad
import Rv64mcFaithful.ProofF.Hash.KeccakHash.Exit

namespace Rv64mc.ProofF.Hash.KeccakHash

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.ProofF.Shared (KeccakH KeccakFC MemcpyGH MemsetGH)

/-- **`keccak_hash` keeps its contract** at any link, from its callees' contracts, with `FRAME` bytes of frame
above the most `keccak_f`, `memcpy` or `memset` needs. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Hash.KeccakHash.Link}
    (hp : p[i]? = some (GenF.Verifier.Hash.KeccakHash.tmpl L)) (hL : L.WF p)
    {needF needC needS need : Nat} (hkf : KeccakFC env p L.keccakF.idx needF)
    (hcpy : MemcpyGH env p L.memcpy.idx needC) (hset : MemsetGH env p L.memset.idx needS)
    (hneed : FRAME + max needF (max needC needS) ≤ need) : KeccakH env p i need := by
  intro Q ret top rest regs m hpre _hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hal8, hlo, hhi, hrd, hap⟩, hal⟩, hW⟩ := hpre
  rw [hsp] at hlo hrd
  have h1 := Nat.le_max_left needF (max needC needS)
  have h2 := Nat.le_max_right needF (max needC needS)
  have h3 := Nat.le_max_left needC needS
  have h4 := Nat.le_max_right needC needS
  have hFR : FRAME = 0x1f0 := rfl
  have C : Ctx env top regs m := ⟨hW, by omega, hal, hal8, hlo, hhi, hrd, hap⟩
  have hjoin : ∀ R M, Join env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 992, ret, top⟩ :: rest, R, M⟩ := fun R M hJ =>
    tail_ok hp hL hset hcpy C (by omega) (fun R M hB => pad_ok hp C (fun R M hP => perm_ok hp hL hkf C (by omega)
      (fun R M hF => digest_ok hp C (fun R M hD => ret_ok hp C hsp hk hD) hF) hP) hB) hJ
  exact entry_ok hp hL hset hra hsp C (by omega) hst
    (fun R M hH => loop_ok hp hL hkf C (by omega) hjoin 0 R M hH) hjoin

end Rv64mc.ProofF.Hash.KeccakHash

/-- info: 'Rv64mc.ProofF.Hash.KeccakHash.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Hash.KeccakHash.total
