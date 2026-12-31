/-
  LeanVM.Guest.B1.KeccakClaims.CompleteAt

  `keccak_claims` complete, placed, within its frame: from a run of the sponge's state it returns a
  pointer to the run of the state after its squeeze and the two sums.
-/

module

public import LeanVM.Guest.B1.KeccakClaims.Complete
public import LeanVM.Guest.B1.Fs.LeafPlaced
import LeanVM.Guest.B1.Common.Find
import LeanVM.Facts.LayoutNumbers

/-!
# `keccak_claims`, placed

Its body is straight, without a `HeapBuf`, its one frame run the permutation's thirteen outputs
from `.n 13`, its pointer returned (`kc_ok`, by the kernel). On a memory holding the input run, the
words, the weights and the output run, its relation holds (`keccak_claims_complete`), so
`completeAtDTB_of_runLeafOk` places it.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- `keccak_claims` is a straight leaf loading `fs0[0 .. 13)`, `words[0 .. nVirtualCols)` and
`weights[0 .. nVirtualCols)`, returning the run of its permutation from `.n 13`. -/
theorem kc_ok : RunLeafOk fn_idx% «keccak_claims»
    [(0, 13), (1, lit% nVirtualCols), (2, lit% nVirtualCols)] 433 13 434 0 13 :=
  runLeafOk_of (coreProgram_find?_at (j := idx% «keccak_claims») rfl) (by decide +kernel)

/-- **`keccak_claims` is complete, placed, within its frame**: on a memory holding the run of `S`'s
cells at `g^fsE`, the output and input words at `g^wE` and their weights from `⟨S, []⟩` at `g^wtE`
(`kcCs`, `kcEs`), it returns a pointer to the run of the state after the squeeze, then the input
and the output sums (`runsTo_keccakClaims`: the run of `keccakClaims outs ins` from `⟨S, []⟩`). -/
theorem keccak_claims_completeAt (fs : FnId → ℕ) (cert : FnId → V → ℕ) (hfit : Lift.RunsFit fs cert)
    (κ : ℕ) (S : KeccakState) {outs ins : List E} (ho : outs.length = keccakOutputWords)
    (hi : ins.length = keccakInputWords) (fsE wE wtE : ℕ) :
    CompleteAtDTB fs cert κ fn_idx% «keccak_claims» [(fsE, cellsList S), (wE, outs ++ ins), (wtE, kcCs S ++ kcEs S)]
      [ofK (addressOfIndex fsE), ofK (addressOfIndex wE), ofK (addressOfIndex wtE)]
      (RunOut (kcRs S).2.state [] [dot (kcEs S) ins, dot (kcCs S) outs]) (fun _ => True)
      (fs fn_idx% «keccak_claims») := by
  have hwl : (kcCs S ++ kcEs S).length = lit% nVirtualCols := by
    rw [kcCs, kcEs, List.take_append_drop, kcPowers_length]; rfl
  have hol : outs.length = lit% keccakOutputWords := ho
  have hil : ins.length = lit% keccakInputWords := hi
  refine completeAtDTB_of_runLeafOk kc_ok κ le_rfl (fun q hq t ht => ?_) hfit fun fp =>
    ⟨[ofK (addressOfIndex (fp + cert fn_idx% «keccak_claims» (.n 13))), dot (kcEs S) ins, dot (kcCs S) outs],
      cellsList (kcRs S).2.state, ⟨_, rfl, rfl⟩, by simp [cellsList], rfl, fun rd _ hm => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨fsE + t, Main.addr_ofK _ _, ⟨_, .head _, by simp,
        by simp only [cellsList, List.length_cons, List.length_nil]; omega⟩⟩
    · exact ⟨wE + t, Main.addr_ofK _ _, ⟨_, .tail _ (.head _), by simp, by simp [hol, hil]; omega⟩⟩
    · exact ⟨wtE + t, Main.addr_ofK _ _, ⟨_, .tail _ (.tail _ (.head _)), by simp, by rw [hwl]; omega⟩⟩
  · exact keccak_claims_complete ho hi (ptrAt_of_reads (hm (fsE, cellsList S) (by simp)))
      (hm (wE, outs ++ ins) (by simp)) (hm (wtE, kcCs S ++ kcEs S) (by simp))
      (stateAt_of_readsAt (hm (fp + cert fn_idx% «keccak_claims» (.n 13), cellsList (kcRs S).2.state) (by simp)))

end
end LeanVM.Guest.B1.VerifySub
