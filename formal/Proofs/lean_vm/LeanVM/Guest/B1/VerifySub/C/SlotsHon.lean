/-
  LeanVM.Guest.B1.VerifySub.C.SlotsHon

  What `certify_placement`'s and `verify_tables`' slots return to `verify_sub`'s body on an honest child, and
  their frames on the oracle's valuation.
-/

module

public import LeanVM.Guest.B1.VerifySub.C.Slots
public import LeanVM.Guest.B1.VerifySub.CSig
public import LeanVM.Guest.B1.VerifySub.H.Lin
import LeanVM.Guest.B1.VerifySub.H.Runs
import LeanVM.Guest.B1.VerifySub.H.Vt
import LeanVM.Guest.B1.Digest.PairComplete
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# The first two slots, honestly

`vs_slotRets`: at the slots `honQ`, `certify_placement` returns `g^stackTotal` and `verify_tables` the pointer to its
state's run, its cursor past the tables' words (`cK`) and its evaluations' cursor (`cE`), given `verify_tables`'
honest words are the tables' segment's. `vs_slotVals`: the body's values the slots' frames pass, on the oracle's
valuation.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

section
variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) {bs : List ℕ} {sqE : ℕ}
  {a : ℕ × ℕ × ℕ} {outs : List (List E × Main.Layout)}
  (ho : OutsOk (kidsAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs) outs) (hlen : outs.length = 14)
include ho hlen

/-- **What the first two slots return** on an honest child whose `verify_tables` words are the tables'
segment's, its evaluations' cursor `nColEvals` words before their end. -/
theorem vs_slotRets (hwl : S.H.words.length = S.xsT.length)
    (hcew : S.H.cewAt + Tables.nColEvals = S.xsT.length) :
    (outs.getD 3 ([], [])).1.getD 0 0 = gen ^ Tables.stackTotal S.kappas ∧
      (outs.getD 7 ([], [])).1.getD 0 0 = ptr (stAt (outs.getD 7 ([], [])) 0) ∧
      (outs.getD 7 ([], [])).1.getD 1 0 = ptr (ChildSegs.cK S bs) ∧
      (outs.getD 7 ([], [])).1.getD 5 0 = ptr (ChildSegs.cE S bs) := by
  have e3 : kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 3 =
      ⟨fn_idx% «certify_placement», true, [ptr (vb bs 4), ptr sqE],
        Tables.cpLin S.logMem S.hs (vb bs 4) sqE, Tables.cpOut S.logMem S.hs⟩ := by
    rw [vs_kidAt_take]; rfl
  have e7 : kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 7 =
      ⟨fn_idx% «verify_tables», true, S.H.args (S.vtB bs sqE (outs.take 7)),
        S.H.linLAt (S.vtB bs sqE (outs.take 7)) (S.gkSt (outs.take 7)), S.H.vtOut (S.vtB bs sqE (outs.take 7))⟩ := by
    rw [vs_kidAt_take]; rfl
  have h3 : Tables.cpOut S.logMem S.hs (outs.getD 3 ([], [])).1 (outs.getD 3 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 3) (by norm_num) (by rw [e3]); rw [e3] at h; exact h
  have h7 : S.H.vtOut (S.vtB bs sqE (outs.take 7)) (outs.getD 7 ([], [])).1 (outs.getD 7 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 7) (by norm_num) (by rw [e7]); rw [e7] at h; exact h
  obtain ⟨_, _, _, _, _, hq3, -⟩ := h3
  obtain ⟨q, hq, hL⟩ := h7
  refine ⟨by rw [hq3]; rfl, ?_, ?_, ?_⟩
  · exact stAt_spec (by rw [hq]; rfl) (by rw [hL]; exact List.mem_singleton_self _)
  · rw [hq]
    show ptr (S.cT bs) * gen ^ S.H.words.length = ptr (S.cT bs + S.xsT.length)
    rw [hwl, ptr_add]
  · rw [hq]
    show ptr (S.cT bs) * gen ^ S.H.cewAt = ptr (S.cT bs + S.xsT.length - Tables.nColEvals)
    rw [← hcew, ← Nat.add_assoc, Nat.add_sub_cancel, ptr_add]

/-- **`verify_tables`' fourth result is the bytecode's value.** -/
theorem vs_vtBv : (outs.getD 7 ([], [])).1.getD 3 0 = S.H.bv := by
  have e7 : kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 7 =
      ⟨fn_idx% «verify_tables», true, S.H.args (S.vtB bs sqE (outs.take 7)),
        S.H.linLAt (S.vtB bs sqE (outs.take 7)) (S.gkSt (outs.take 7)), S.H.vtOut (S.vtB bs sqE (outs.take 7))⟩ := by
    rw [vs_kidAt_take]; rfl
  have h7 : S.H.vtOut (S.vtB bs sqE (outs.take 7)) (outs.getD 7 ([], [])).1 (outs.getD 7 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 7) (by norm_num) (by rw [e7]); rw [e7] at h; exact h
  obtain ⟨q, hq, -⟩ := h7
  rw [hq]; rfl

/-- **`verify_tables`' fifth result is `keccak_claims`' challenge.** -/
theorem vs_vtRw : (outs.getD 7 ([], [])).1.getD 4 0 = S.H.rWord := by
  have e7 : kidAt (S.kids bs sqE a (S.honQ bs sqE a)) [] outs 7 =
      ⟨fn_idx% «verify_tables», true, S.H.args (S.vtB bs sqE (outs.take 7)),
        S.H.linLAt (S.vtB bs sqE (outs.take 7)) (S.gkSt (outs.take 7)), S.H.vtOut (S.vtB bs sqE (outs.take 7))⟩ := by
    rw [vs_kidAt_take]; rfl
  have h7 : S.H.vtOut (S.vtB bs sqE (outs.take 7)) (outs.getD 7 ([], [])).1 (outs.getD 7 ([], [])).2 := by
    have h := vs_outAt S ho hlen (j := 7) (by norm_num) (by rw [e7]); rw [e7] at h; exact h
  obtain ⟨q, hq, -⟩ := h7
  rw [hq]; rfl

end

set_option maxRecDepth 100000 in
/-- **The body's values the slots' frames pass**, on the oracle's valuation on an honest child, its arguments
the statement's digest's halves first and the exponent tables' pointer fourth, given the bus challenges' and
the batching's runs (`VsChain`) and the batching's target. -/
theorem vs_slotVals {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    {bs : List ℕ} {sqE : ℕ} {ra : ℕ × ℕ × ℕ} {outs : List (List E × Main.Layout)}
    {rd : Reader} {args : List E} (D : VsSecData rd (vsWo 0 bs ra outs) args) (hr : D.rate = S.rate)
    {own : List (List E)} (Ow : VsOwnShape S own) (hdW : D.ws = own.getD 1 [])
    (h0 : args.getD 0 0 = (digestHalves (Node.statementDigest iv c.statement)).1)
    (h1 : args.getD 1 0 = (digestHalves (Node.statementDigest iv c.statement)).2)
    (ha4 : args.getD 4 0 = ptr sqE)
    (h10 : (outs.getD 10 ([], [])).1.getD 1 0 = ptr (ChildSegs.cK S bs) * gen ^ S.xsKk.length)
    (Ch : VsChain S (vsσ rd (vsWo 0 bs ra outs) args))
    (htarget : vsσ rd (vsWo 0 bs ra outs) args (.n (val% «verify_sub» "batch_target")) = S.target) :
    VsSlotVals S bs sqE (vsσ rd (vsWo 0 bs ra outs) args) := by
  have hl := D.hl
  have hroot : ∀ k < 2, vsσ rd (vsWo 0 bs ra outs) args (.n (vsWv (8 + k))) = [S.x0, S.x1].getD k 0 :=
    fun k hk ↦ by
      rw [vs_ws hl (by omega), Digest.rdAt_of_load (D.hws (8 + k) (by omega)), hdW, Ow.stream]
      interval_cases k
      · exact S.streamW_root.1
      · exact S.streamW_root.2
  have hx : (S.x0, S.x1) = digestHalves S.root := by
    rw [← S.hroot, digestScalars_digestOfScalars]
    exacts [S.hx01.1, S.hx01.2]
  refine ⟨(vsC_param hl (by omega)).trans h0, (vsC_param hl (by omega)).trans h1, Ch.beta, ?_, htarget, ?_, ?_,
    ?_, by rw [vs_tabsV hl, ha4], Ch.lamCh, vs_fpwV hl⟩
  · rw [(vs_sizesV hl D.hr1 D.hlm1 D.h112 D.h120).2.1, hr, Whir.rateSel, gen_pow_eq_ofK]
  · rw [← hx]; exact hroot 0 (by norm_num)
  · rw [← hx]; exact hroot 1 (by norm_num)
  · rw [show (575 : ℕ) = (vsRetVarsV.getD 10 []).getD 1 0 by decide, vs_oracle_ret (rd := rd) 0 bs ra outs hl (j := 10) (k := 1) (by norm_num) (by decide), h10]
    show _ = ptr (ChildSegs.cK S bs + S.xsK.length + S.xsR.length)
    rw [S.hxsK, S.xsKc_nil, S.ring_inv.1, List.nil_append, List.length_nil, Nat.add_zero, ptr_add]

end
end LeanVM.Guest.B1.VerifySub
