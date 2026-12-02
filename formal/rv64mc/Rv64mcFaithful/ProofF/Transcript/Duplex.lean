/-
  Rv64mcFaithful.ProofF.Transcript.Duplex

  **`verifier::transcript::Sponge::duplex` keeps its contract** (`DuplexC`, `Shared/Contracts/Transcript.lean`) on any
  program holding its faithful template, from the contracts of `memcpy`, `memset`, `keccak_f` and `slice_index_fail`
  (`MemcpyGH`, `MemsetGH`, `KeccakFC`, `AbortsH`), with `224` bytes of frame above the most any of them needs. The
  entry, the copy and the fill (`Duplex.head`), the waiting scalars' lanes (`Duplex.mid`; `slice_index_fail` past four
  waiting scalars, which `SpongeAt`'s `Inv` excludes), the permutation, the copy back and the count cleared
  (`Duplex.tail`).

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Transcript.Duplex.Head
import Rv64mcFaithful.ProofF.Transcript.Duplex.Mid
import Rv64mcFaithful.ProofF.Transcript.Duplex.Tail

namespace Rv64mc.ProofF.Transcript.Duplex

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.ProofF.Shared (MemcpyGH MemsetGH KeccakFC DuplexC DstOk)
open Rv64mc.GenF.Verifier.Transcript.Sponge.Duplex (Link tmpl)

/-- **`Sponge::duplex` keeps its contract**, with `224` bytes of frame above the most its callees need. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needC needS needK needF need : Nat} (hcpy : MemcpyGH env p L.memcpy.idx needC)
    (hset : MemsetGH env p L.memset.idx needS) (hkf : KeccakFC env p L.keccakF.idx needK)
    (hsif : AbortsH env p L.sliceIndexFail.idx needF)
    (hneed : 224 + max needC (max needS (max needK needF)) ≤ need) : DuplexC env p i need := by
  intro r Q ret top rest regs m hpre _ hk
  obtain ⟨⟨⟨h1, h2⟩, hstk, hst, ⟨hs, hdst⟩, hal⟩, hW⟩ := hpre
  rw [h2] at hdst
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hsa := hs.aligned
  simp only [Layouts.Sponge.byteAlign] at hsa
  have := env.layout
  unfold DstOk at hdst
  simp only [GenF.Layouts.Sponge.byteSize] at hdst
  have hm1 := Nat.le_max_left needC (max needS (max needK needF))
  have hm2 := Nat.le_max_right needC (max needS (max needK needF))
  have hm3 := Nat.le_max_left needS (max needK needF)
  have hm4 := Nat.le_max_right needS (max needK needF)
  have hm5 := Nat.le_max_left needK needF
  have hm6 := Nat.le_max_right needK needF
  have C : Ctx env top (regs .x10) m := ⟨hW, by omega, hal, hsa, by omega, by omega, by omega⟩
  exact head hp hL hcpy hset h1 h2 C (by omega) hst hs fun R M hF =>
    mid hp hL hsif C (by omega) (fun R M hI => tail hp hL hcpy hkf h2 C (by omega) hk hI) hF

end Rv64mc.ProofF.Transcript.Duplex

/-- info: 'Rv64mc.ProofF.Transcript.Duplex.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Transcript.Duplex.total
