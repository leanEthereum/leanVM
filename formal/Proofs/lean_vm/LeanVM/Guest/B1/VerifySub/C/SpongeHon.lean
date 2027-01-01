/-
  LeanVM.Guest.B1.VerifySub.C.SpongeHon

  What the honest sponge chain takes, on an honest child, from the oracle `vsWo 0`, the stream buffer and the
  states `opening_message` and `verify_keccak` return.
-/

module

public import LeanVM.Guest.B1.VerifySub.C.Sponge
public import LeanVM.Guest.B1.VerifySub.CSig
public import LeanVM.Guest.B1.VerifySub.H.Defs
import LeanVM.Guest.B1.VerifySub.H.Runs
import LeanVM.Guest.B1.Fs.LeafPlaced
import Mathlib.Data.List.GetD
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# The sponge chain's inputs, honestly

`vs_spongeIn`: `VsSpongeIn` on the oracle `vsWo 0`, given the stream buffer's words, the callees' results
in memory and, of the child, the bus challenges' end sponge (`ChildSegs.canon`).
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_sub"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- **What the honest sponge chain takes**, on an honest child: the arguments' digests, the stream buffer's
words at `bs[1]`, the callees' results in memory, the bus challenges' end sponge. -/
theorem vs_spongeIn {bytecode : List K} {iv : Digest256} {c : Child}
    (S : ChildSegs bytecode iv c) {bs : List ℕ} {sqE : ℕ} {ra : ℕ × ℕ × ℕ} {Q : VsKidSlots}
    {outs : List (List E × Main.Layout)}
    (ho : OutsOk (kidsAt (S.kids bs sqE ra Q) [] outs) outs) (hlen : outs.length = 14) {rd : Reader}
    (hLo : MemL rd (outsL (kidsAt (S.kids bs sqE ra Q) [] outs) outs))
    (hS : ReadsAt rd (ptr (bs.getD 1 0)) (S.ownW.getD 1 [])) {args : List E} (hl : args.length = 6)
    (hpi : (args.getD 0 0, args.getD 1 0) = digestHalves (statementDigest iv c.statement))
    (hiv : (args.getD 2 0, args.getD 3 0) = digestHalves iv) (hs3 : S.s3.state = S.busEnd) :
    VsSpongeIn S rd (vsWo 0 bs ra outs) args := by
  obtain ⟨-, -, -, -, o5, ⟨T, hcap, o10⟩, -, o10s⟩ := vs_outsV S ho hlen hLo
  have wr : ∀ {j k n : ℕ}, j < 14 → k < (vsRetVarsV.getD j []).length → (vsRetVarsV.getD j []).getD k 0 = n →
      vsWo 0 bs ra outs n = (outs.getD j ([], [])).1.getD k 0 :=
    fun hj hk hn ↦ vsWo_ret (rd := rd) hl _ _ _ _ hj hk hn
  have h25 : vsWo 0 bs ra outs v% "stream" = ptr (bs.getD 1 0) := vsWo_alloc _ _ _ _ (i := 1) (a := v% "stream")
      (by norm_num) rfl
  have hSl := S.stream_length
  have hO : S.xsO.length = 1 := by rw [S.ood_inv.1]; rfl
  have hW : (Coverage.childStream bytecode iv c).length ≤
      (vsStreamW (Coverage.childStream bytecode iv c)).length := by
    simp [vsStreamW]
  refine ⟨hl, hpi, hiv, fun k hk ↦ ?_, ?_, ⟨T, hcap, ?_⟩, ?_, hs3⟩
  · rw [h25, ← sp_streamHead S hk,
      ← ChildSegs.streamW_getD_of (bytecode := bytecode) (iv := iv) (c := c) (k := k) (by omega)]
    exact vs_rdg hS (by omega)
  · rw [wr (j := 5) (k := 0) (n := v% "fs0@1") (by norm_num) (by decide) rfl]; exact ptrAt_of_reads o5
  · rw [wr (j := 10) (k := 0) (n := v% "sp") (by norm_num) (by decide) rfl]; exact ptrAt_of_reads o10
  · rw [wr (j := 10) (k := 2) (n := v% "map_first") (by norm_num) (by decide) rfl]; exact o10s

end
end LeanVM.Guest.B1.VerifySub
