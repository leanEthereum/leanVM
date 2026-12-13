/-
  Guest.Functions.VerifySub.Completeness.SlotsHon

  What `certify_placement`'s and `verify_tables`' slots return to `verify_sub`'s body on an honest child, and
  their frames on the oracle's valuation.
-/

module

public import Guest.Functions.VerifySub.Completeness.Slots
public import Guest.Functions.VerifySub.CSig
public import Guest.Functions.VerifySub.Honest.Lin
import Guest.Functions.VerifySub.Honest.Runs
import Guest.Functions.VerifySub.Honest.Vt

/-!
# The first two slots, honestly

`vs_slotRets`: at the slots `honQ`, `certify_placement` returns `g^stackTotal` and `verify_tables` the pointer to its
state's run, its cursor past the tables' words (`cK`) and its evaluations' cursor (`cE`), given `verify_tables`'
honest words are the tables' segment's. `vs_slotVals`: the body's values the slots' frames pass, on the oracle's
valuation.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory
open Common.KeccakHash Common.Transcript Snark.KeccakHash
open Common Common.Parameters

@[expose] public section

section
variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) {bs : List ℕ} {sqE : ℕ}
  {a : ℕ × ℕ × ℕ} {outs : List (List E × Main.Layout)}
  (ho : OutsOk (kidsAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs) outs) (hlen : outs.length = 16)
include ho hlen

/-- **What the first two slots return** on an honest child whose `verify_tables` words are the tables'
segment's, its evaluations' cursor `nColEvals` words before their end. -/
theorem vs_slotRets (hwl : S.H.words.length = S.xsT.length)
    (hcew : S.H.cewAt + Tables.nColEvals = S.xsT.length) :
    (outs.getD 3 ([], [])).1.getD 0 0 = gen ^ Tables.stackTotal S.kappas ∧
      (outs.getD 9 ([], [])).1.getD 0 0 = ptr (stAt (outs.getD 9 ([], [])) 0) ∧
      (outs.getD 9 ([], [])).1.getD 1 0 = ptr (ChildSegs.cK S bs) ∧
      (outs.getD 9 ([], [])).1.getD 5 0 = ptr (ChildSegs.cE S bs) := by
  have e3 : kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 3 =
      ⟨fn_idx% «certify_placement», true, [ptr (vb bs 4), ptr sqE],
        Tables.cpLin S.logMem S.hs (vb bs 4) sqE, Tables.cpOut S.logMem S.hs⟩ := by
    rw [vs_kidAt_take]; rfl
  have e9 : kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 9 =
      ⟨fn_idx% «verify_tables», true, S.H.args (S.vtB bs sqE (outs.take 9)),
        S.H.linLAt (S.vtB bs sqE (outs.take 9)) (S.gkSt (outs.take 9)), S.H.vtOut (S.vtB bs sqE (outs.take 9))⟩ := by
    rw [vs_kidAt_take]; rfl
  have h3 : Tables.cpOut S.logMem S.hs (outs.getD 3 ([], [])).1 (outs.getD 3 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 3) (by norm_num) (by rw [e3]); rw [e3] at h; exact h
  have h9 : S.H.vtOut (S.vtB bs sqE (outs.take 9)) (outs.getD 9 ([], [])).1 (outs.getD 9 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 9) (by norm_num) (by rw [e9]); rw [e9] at h; exact h
  obtain ⟨_, _, _, _, _, hq3, -⟩ := h3
  obtain ⟨q, hq, hL⟩ := h9
  refine ⟨by rw [hq3]; rfl, ?_, ?_, ?_⟩
  · exact stAt_spec (by rw [hq]; rfl) (by rw [hL]; exact List.mem_singleton_self _)
  · rw [hq]
    show ptr (S.cT bs) * gen ^ S.H.words.length = ptr (S.cT bs + S.xsT.length)
    rw [hwl, vs_ptr_add]
  · rw [hq]
    show ptr (S.cT bs) * gen ^ S.H.cewAt = ptr (S.cT bs + S.xsT.length - Tables.nColEvals)
    rw [← hcew, ← Nat.add_assoc, Nat.add_sub_cancel, vs_ptr_add]

/-- **`verify_tables`' fourth result is the bytecode's value.** -/
theorem vs_vtBv : (outs.getD 9 ([], [])).1.getD 3 0 = S.H.bv := by
  have e9 : kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 9 =
      ⟨fn_idx% «verify_tables», true, S.H.args (S.vtB bs sqE (outs.take 9)),
        S.H.linLAt (S.vtB bs sqE (outs.take 9)) (S.gkSt (outs.take 9)), S.H.vtOut (S.vtB bs sqE (outs.take 9))⟩ := by
    rw [vs_kidAt_take]; rfl
  have h9 : S.H.vtOut (S.vtB bs sqE (outs.take 9)) (outs.getD 9 ([], [])).1 (outs.getD 9 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 9) (by norm_num) (by rw [e9]); rw [e9] at h; exact h
  obtain ⟨q, hq, -⟩ := h9
  rw [hq]; rfl

end

/-- The stream buffer's words `8` and `9` are the root's halves. -/
theorem ChildSegs.streamW_root {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    {k : ℕ} (hk : k < 2) :
    (vsStreamW (Coverage.childStream bytecode iv c)).getD (8 + k) 0 = [S.x0, S.x1].getD k 0 := by
  rw [vsStreamW, S.hstream]
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by rw [S.sizeWords_length]; omega), S.sizeWords_length,
    show 8 + k - 8 = k by omega]
  interval_cases k <;> rfl

set_option maxRecDepth 100000 in
/-- **The body's values the slots' frames pass**, on the oracle's valuation on an honest child, its arguments
the statement's digest's halves first and the exponent tables' pointer fourth, given the bus challenges' and
the batching's runs (`VsChain`) and the batching's target. -/
theorem vs_slotVals {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    {bs : List ℕ} {sqE : ℕ} {ra : ℕ × ℕ × ℕ} {outs : List (List E × Main.Layout)}
    {rd : Reader} {args : List E} (D : VsSecData rd (vsWo S.kw bs ra outs) args) (hr : D.rate = S.rate)
    {own : List (List E)} (Ow : VsOwnShape S own) (hdW : D.ws = own.getD 1 [])
    (h0 : args.getD 0 0 = (digestHalves (Node.statementDigest iv c.statement)).1)
    (h1 : args.getD 1 0 = (digestHalves (Node.statementDigest iv c.statement)).2)
    (ha4 : args.getD 4 0 = ptr sqE)
    (h12 : (outs.getD 12 ([], [])).1.getD 1 0 = ptr (ChildSegs.cK S bs) * gen ^ S.xsKk.length)
    (Ch : VsChain S (vsσ rd (vsWo S.kw bs ra outs) args))
    (hbeta : vsσ rd (vsWo S.kw bs ra outs) args (.n 589) = S.wb.2)
    (htarget : vsσ rd (vsWo S.kw bs ra outs) args (.n 2042) = S.target) :
    VsSlotVals S bs sqE (vsσ rd (vsWo S.kw bs ra outs) args) := by
  have hl := D.hl
  obtain ⟨-, -, t646, -, t2047⟩ := vs_tabsV (rd := rd) (w := vsWo S.kw bs ra outs) hl
  have hroot : ∀ k < 2, vsσ rd (vsWo S.kw bs ra outs) args (.n (vsWv (8 + k))) = [S.x0, S.x1].getD k 0 :=
    fun k hk ↦ by
      rw [vs_ws hl (by omega), rdAt_of_load (D.hws (8 + k) (by omega)), hdW, Ow.stream, S.streamW_root hk]
  have hx : (S.x0, S.x1) = digestHalves S.root := by rw [← S.hroot, digestScalars_digestOfScalars]
  refine ⟨(vsC_param hl (by omega)).trans h0, (vsC_param hl (by omega)).trans h1, hbeta,
    by rw [t646, ha4], ?_, htarget, ?_, ?_, ?_, by rw [t2047, ha4], ?_⟩
  · rw [(vs_sizesV hl D.hr1 D.hlm1 D.h64 D.h72).2.1, hr, Whir.rateSel, gen_pow_eq_ofK]
  · rw [← hx]; exact hroot 0 (by norm_num)
  · rw [← hx]; exact hroot 1 (by norm_num)
  · rw [(vs_callsV hl).2.2.2.2.2, vsWo_ret (rd := rd) hl S.kw bs ra outs (j := 12) (k := 1) (a := 669) (by norm_num) (by decide) rfl, h12]
    show _ = ptr (ChildSegs.cK S bs + S.xsK.length + S.xsR.length)
    rw [S.hxsK, S.xsKc_nil, S.ring_inv.1, List.nil_append, List.length_singleton, vs_ptr_add, vs_ptr_add, pow_one]
  · show _ = challengeOf S.s7.perm
    have := congrArg (·.getD 0 0) Ch.lam
    simpa [cellsList, cellsOfState_zero] using this

end
end LeanVM.Guest.Functions.VerifySub
