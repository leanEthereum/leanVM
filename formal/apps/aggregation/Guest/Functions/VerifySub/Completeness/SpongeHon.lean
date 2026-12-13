/-
  Guest.Functions.VerifySub.Completeness.SpongeHon

  What the honest sponge chain takes, on an honest child, from the oracle `vsWo S.kw`, the stream buffer and the
  states `opening_message` and `verify_keccak` return.
-/

module

public import Guest.Functions.VerifySub.Completeness.Sponge
public import Guest.Functions.VerifySub.CSig
public import Guest.Functions.VerifySub.Honest.Defs
import Guest.Functions.VerifySub.Completeness.SlotsHon
import Guest.Functions.VerifySub.Honest.Runs
import Guest.Functions.VerifySub.Honest.Facts
import Guest.Functions.FiatShamir.LeafPlaced
import Mathlib.Data.List.GetD

/-!
# The sponge chain's inputs, honestly

`vs_spongeIn`: `VsSpongeIn` on the oracle `vsWo S.kw`, given the stream buffer's words, the callees' results
in memory and, of the child, the bus challenges' end sponge (`ChildSegs.canon`). `ChildSegs.wb_beta`: then the
bus challenges' last is the first cell of that sponge's run.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (MemL RegionL)
open Common.KeccakHash Common.Parameters Common.Transcript
open Common

@[expose] public section

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **The bus challenges' last is the challenge of their end sponge.** -/
theorem wb_beta (hd : 20 ≤ S.d) (hs3 : S.s3.state = S.busEnd) : S.wb.2 = challengeOf S.s3.state := by
  rw [hs3, (S.sp_bus hd).2.2.1, ← S.sp_busSt]
  show ((⟨S.busSt, []⟩ : Fs).squeezeN 15).2.squeeze.1 =
    challengeOf ((⟨S.busSt, []⟩ : Fs).squeezeN (15 + 1)).2.state
  rw [squeezeN_succ']
  rfl

/-- The stream up to the ring map's nonce. -/
theorem stream_ring (hbl : bytecode.length = 2 ^ 23) :
    Coverage.childStream bytecode iv c = (sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ S.xsO ++ S.xsB ++
      S.xsG ++ S.xsT ++ S.xsKk) ++ S.ringN :: S.xsW := by
  have _ := hbl
  rw [S.hstream, S.hxsK, S.xsKc_nil, S.ring_inv.1]
  simp

theorem stream_ringAt (hbl : bytecode.length = 2 ^ 23) :
    (sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ S.xsO ++ S.xsB ++ S.xsG ++ S.xsT ++ S.xsKk).length =
      13 + S.xsG.length + S.xsT.length + S.xsKk.length := by
  have F := S.vsSigFacts hbl
  simp only [List.length_append, S.sizeWords_length, F.hxsO, F.hxsB, List.length_cons, List.length_nil]

/-- The stream buffer's words before the stream's end are the stream's. -/
theorem streamW_getD_of {k : ℕ} (hk : k < (Coverage.childStream bytecode iv c).length) :
    (vsStreamW (Coverage.childStream bytecode iv c)).getD k 0 = (Coverage.childStream bytecode iv c).getD k 0 := by
  rw [vsStreamW, List.getD_append _ _ _ _ hk]

end ChildSegs

/-- **What the honest sponge chain takes**, on an honest child: the arguments' digests, the stream buffer's
words at `bs[1]`, the callees' results in memory, the bus challenges' end sponge. -/
theorem vs_spongeIn {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256} {c : Child}
    (S : ChildSegs bytecode iv c) {bs : List ℕ} {sqE : ℕ} {ra : ℕ × ℕ × ℕ} {Q : VsKidSlots}
    {outs : List (List E × Main.Layout)}
    (ho : OutsOk (kidsAt (S.kids bs sqE ra Q) [] outs) outs) (hlen : outs.length = 16) {rd : Reader}
    (hLo : MemL rd (outsL (kidsAt (S.kids bs sqE ra Q) [] outs) outs))
    (hS : ReadsAt rd (ptr (bs.getD 1 0)) (S.ownW.getD 1 [])) {args : List E} (hl : args.length = 6)
    (hpi : (args.getD 0 0, args.getD 1 0) = digestHalves (statementDigest iv c.statement))
    (hiv : (args.getD 2 0, args.getD 3 0) = digestHalves iv) (hs3 : S.s3.state = S.busEnd) :
    VsSpongeIn S rd (vsWo S.kw bs ra outs) args := by
  have hd := (S.vsRunFacts hbl).hd.1
  have wr : ∀ {j k n : ℕ}, j < 16 → k < (vsRetVarsV.getD j []).length → (vsRetVarsV.getD j []).getD k 0 = n →
      vsWo S.kw bs ra outs n = (outs.getD j ([], [])).1.getD k 0 :=
    fun hj hk hn ↦ vsWo_ret (rd := rd) hl _ _ _ _ hj hk hn
  have ek : ∀ j, kidAt (S.kids bs sqE ra Q) [] outs j = (S.kids bs sqE ra Q).getD j noKid (outs.take j) :=
    fun j ↦ vs_kidAt_take _ _ _
  have hO : ∀ j < 16, (kidAt (S.kids bs sqE ra Q) [] outs j).taken = true →
      (kidAt (S.kids bs sqE ra Q) [] outs j).Out (outs.getD j ([], [])).1 (outs.getD j ([], [])).2 :=
    fun j hj ht ↦ vs_outAt S ho hlen hj ht
  have hM : ∀ j < 16, (kidAt (S.kids bs sqE ra Q) [] outs j).taken = true → MemL rd (outs.getD j ([], [])).2 :=
    fun j hj ht ↦ memL_outsL_at hLo j (by rw [S.kids_length]; exact hj) (by omega) ht
  have h6 : RunOut S.busSt [challengeOf S.busSt, powCell S.busSt] [ptr (ChildSegs.cG bs)]
      (outs.getD 6 ([], [])).1 (outs.getD 6 ([], [])).2 := by
    have h := hO 6 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
  have h12 : StOut S.s6.perm [] [ptr (ChildSegs.cK S bs) * gen ^ S.xsKk.length]
      (outs.getD 12 ([], [])).1 (outs.getD 12 ([], [])).2 := by
    have h := hO 12 (by norm_num) (by rw [ek]; rfl); rw [ek] at h; exact h
  have m6 := hM 6 (by norm_num) (by rw [ek]; rfl)
  have m12 := hM 12 (by norm_num) (by rw [ek]; rfl)
  obtain ⟨q, hq, hL⟩ := h6
  obtain ⟨q', S', hcap, hq', hL'⟩ := h12
  have h25 : vsWo S.kw bs ra outs 25 = ptr (bs.getD 1 0) := vsWo_alloc _ _ _ _ (i := 1) (a := 25) (by norm_num) rfl
  have e := S.stream_ring hbl
  have eA := S.stream_ringAt hbl
  have hsl : 13 + S.xsG.length + S.xsT.length + S.xsKk.length < (Coverage.childStream bytecode iv c).length := by
    rw [e, List.length_append, eA, List.length_cons]; omega
  have hSl : (Coverage.childStream bytecode iv c).length ≤ (S.ownW.getD 1 []).length := by
    show _ ≤ (vsStreamW (Coverage.childStream bytecode iv c)).length
    simp [vsStreamW]
  have hSl' : (Coverage.childStream bytecode iv c).length ≤
      (vsStreamW (Coverage.childStream bytecode iv c)).length := hSl
  refine ⟨hl, hpi, hiv, fun k hk ↦ ?_, ?_, ?_, ⟨S', hcap, ?_⟩, ?_, hd, hs3⟩
  · rw [h25, ← sp_streamHead S hk, ← ChildSegs.streamW_getD_of (bytecode := bytecode) (iv := iv) (c := c) (k := k) (by omega)]
    exact vs_rdg hS (by omega)
  · rw [wr (j := 6) (k := 0) (n := 375) (by norm_num) (by decide) rfl, hq]; rfl
  · have r : ReadsAt rd (ofK (addressOfIndex q)) (cellsList S.busSt) :=
      m6 (q, cellsList S.busSt) (by rw [hL]; exact List.mem_singleton_self _)
    have e2 : (outs.getD 6 ([], [])).1.getD 2 0 = ofK (addressOfIndex q) := by rw [hq]; rfl
    rw [wr (j := 6) (k := 2) (n := 377) (by norm_num) (by decide) rfl, e2]
    exact ptrAt_of_readsCells r
  · have r : ReadsAt rd (ptr q') (cellsList S') := m12 (q', cellsList S') hL'
    have e0 : (outs.getD 12 ([], [])).1.getD 0 0 = ptr q' := by rw [hq']; rfl
    rw [wr (j := 12) (k := 0) (n := 668) (by norm_num) (by decide) rfl, e0]
    exact ptrAt_of_readsCells r
  · rw [wr (j := 12) (k := 1) (n := 669) (by norm_num) (by decide) rfl, hq']
    show LoadHolds rd (ptr (ChildSegs.cK S bs) * gen ^ S.xsKk.length) 0 S.ringN
    have ec : ChildSegs.cK S bs + S.xsKk.length = bs.getD 1 0 + (13 + S.xsG.length + S.xsT.length + S.xsKk.length) := by
      simp only [ChildSegs.cK, ChildSegs.cT, ChildSegs.cG, vb]; omega
    rw [← vs_ptr_add, ec, vs_ptr_add, loadHolds_mul_gen_pow, Nat.add_zero]
    have hv : (S.ownW.getD 1 []).getD (13 + S.xsG.length + S.xsT.length + S.xsKk.length) 0 = S.ringN := by
      show (vsStreamW (Coverage.childStream bytecode iv c)).getD _ 0 = _
      rw [ChildSegs.streamW_getD_of hsl, e, ← eA, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      rfl
    rw [← hv]
    exact vs_rdg hS (by omega)

end
end LeanVM.Guest.Functions.VerifySub
