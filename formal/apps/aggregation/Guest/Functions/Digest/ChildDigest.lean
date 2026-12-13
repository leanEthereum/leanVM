/-
  Guest.Functions.Digest.ChildDigest

  The function level for `child_claim_list_digest`: the digest of a child's claim list,
  rebuilt by either walk, the prover's hint `child_mono` choosing.
-/

module

public import Guest.Functions.Digest.ChildAnyHash
public import Guest.Functions.Digest.MonoWalk
public import Guest.Functions.Digest.ChildDigestRef
import Guest.Functions.Digest.Range
import Guest.Value.FieldBits
import Guest.Value.Bits
import Guest.Functions.Common.Find
meta import Guest.Ref.Elab
meta import Guest.Functions.Digest.RefSeed
meta import Guest.Functions.Digest.ChildDigestRef

/-!
# `child_claim_list_digest(entries, region, base, limit_g, n_g)`, linked

`ccdRef` is `child_claim_list_digest` of `guests/lean_ethereum.py`: at `n_g = 1` one `KECCAK` of the
empty message; else `list_split`, the hint `child_mono`, and at `child_mono = g` the gap walk
(`child_claim_list_mono`), else the walk by hinted indices (`child_claim_list_any`), the digest the
walk's. Its calls are the program's relations (`ccd_linked`). On a memory image either walk gives
`ChildListOut` (`ChildAnyM.out`; `monoBody_walk`, `monoSlots`): `child_claim_list_digest_sound`.
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value
open Common.Parameters (gen)

meta section

deriving instance Lean.ToExpr for CcdName

/-- The value the hint `child_mono` writes, in a body: the first sum after the body's first hint
reads it (`child_mono + g`); `decFn` drops a hint's contents. -/
partial def monoHintV : List Stmt → Option V
  | [] => none
  | .atom (.hint _) :: ss => ss.findSome? fun | .atom (.add _ x _) => some x | _ => none
  | .ite _ z n :: ss => (monoHintV z).orElse fun _ => (monoHintV n).orElse fun _ => monoHintV ss
  | _ :: ss => monoHintV ss

/-- `ccd_map%`: the map of `child_claim_list_digest`'s core function and `ccdRef`, as a literal. -/
syntax (name := ccdMapStx) "ccd_map%" : term

open Lean Elab Term in
def elabCcdMap : TermElab := fun _ _ => do
  let f ← Ref.Elab.decFn ``Fn.«child_claim_list_digest».core
  let some v := monoHintV f.body | throwError "ccd_map%: no child_mono hint"
  return Ref.Elab.mapE (inferOwned f ccdRef v.idx .mono)

end

attribute [local term_elab ccdMapStx] elabCcdMap

@[expose] public section

/-- `child_claim_list_digest`'s map, computed at elaboration. -/
noncomputable def ccdMap : Map CcdName := ccd_map%

/-- **`child_claim_list_digest`'s core function is linked to `ccdRef`**, calls included. -/
theorem ccd_linked : ccdMap.checkC Fn.«child_claim_list_digest».core ccdRef = true := by
  decide +kernel

/-- The gap walk gives `ChildListOut` (every mark `base`, the slots strictly increasing). -/
private theorem out_of_mono {rd : Reader} (hm : MemOk rd) {e reg base lim b g r d0 d1 : E}
    {a' b' c' : ℕ} (ha' : a' < 2 ^ 32) (hb' : b' < 8) (hc' : c' < 17) (hb : b = gen ^ a')
    (hg : g = gen ^ b') (hr : r = gen ^ c') (hn : claimBig * a' + claimGroup * b' + c' < 2 ^ 32)
    (h : coreProgram.Rel rd fn_idx% «child_claim_list_mono» [e, reg, base, lim, b, g, r] [d0, d1]) :
    ChildListOut rd e reg base lim (claimBig * a' + claimGroup * b' + c') [d0, d1] := by
  obtain ⟨e, reg, base, lim, b, g, r, d0, d1, chain, hargs, hrets, hb0⟩ := child_claim_list_mono_walk h
  simp only [List.cons.injEq, and_true] at hargs hrets
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hargs
  obtain ⟨rfl, rfl⟩ := hrets
  obtain ⟨a, bb, c, ha, hba, hbb, hgb, hc, hrc, os, cells, O, hlen, hw, hat, hcn, hd, -, q, hq, hrq⟩ :=
    monoBody_walk hm (fun _ _ _ h => h) hb0
  have e1 : a = a' := gen_pow_inj' (by omega) (by omega) (hba.symm.trans hb)
  have e2 : bb = b' := gen_pow_inj' (by omega) (by omega) (hgb.symm.trans hg)
  have e3 : c = c' := gen_pow_inj' (by simp only [claimGroup] at hc; omega) (by omega)
    (hrc.symm.trans hr)
  subst e1 e2 e3
  have hO := MonoWalk.lt_order hw (by omega)
  have hs := monoSlots hm hw hat hO hq hrq
  refine ⟨true, fun j => os.getD j 0, cells, by rw [hat.1, hlen], fun _ i j hij hj => hw.1 i j hij (by omega),
    fun j hj => ⟨hs j (by omega), ?_, (hat.2 j (by omega)).2⟩, hd, hcn⟩
  simpa using (hat.2 j (by omega)).1

/-- **`child_claim_list_digest` rebuilds a child's claim list at hinted slots, by either walk,
and computes its digest.** -/
theorem child_claim_list_digest_sound : child_claim_list_digest_sound_Spec := by
  intro rd hm args rets h
  have hs := ((rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_digest») rfl) _ _).trans
    (Map.checkC_sem_iff ccd_linked _ _ ⟨⟨Cmd.callsOk_of_noCalls _ (by decide +kernel), fun _ _ => Iff.rfl,
      ⟨⟨fun _ _ => Iff.rfl, trivial, trivial, trivial⟩, ⟨fun _ _ => Iff.rfl, trivial, trivial, trivial⟩⟩,
      trivial⟩, trivial⟩)).mp h
  obtain ⟨ρ, rfl, hb, rfl⟩ := hs
  simp only [ccdRef, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, word_one,
    List.map_cons, List.map_nil] at hb
  obtain ⟨-, hz, hnz⟩ := hb
  intro n hn hng
  by_cases h1 : ρ .ng + 1 = 0
  · -- the empty list
    have hh := sponge_hashR (rd := rd) (tk := fun j => .v (CcdName.run j)) (msg := [])
      (out := [.v .d0, .v .d1]) rfl (hz h1)
    have hn0 : n = 0 := gen_pow_inj' (by omega) (by omega)
      (by rw [← hng, pow_zero]; exact e_add_eq_zero_iff.mp h1)
    subst hn0
    refine ⟨false, fun _ => 0, [], rfl, fun h => absurd h (by simp), fun j hj => absurd hj (by omega), ?_,
      fun j hj => absurd hj (by omega)⟩
    show [ρ .d0, ρ .d1] = _
    simpa [Tm.eval] using HashR.sound2 hh
  · obtain ⟨hls, -, hm0, hm1⟩ := hnz h1
    obtain ⟨a', ha', b', hb', c', hc', hng', hsplit⟩ := list_split_sound rd hm _ _ hls
    simp only [List.cons.injEq, and_true] at hsplit
    obtain ⟨hb, hg, hr⟩ := hsplit
    have hb8 : b' < 8 := hb'
    have hc17 : c' < 17 := hc'
    have hnn : n = claimBig * a' + claimGroup * b' + c' :=
      gen_pow_inj (by omega) (by simp only [claimBig, claimGroup]; omega) (hng.symm.trans hng')
    subst hnn
    by_cases hmono : ρ .mono + word 2 0 = 0
    · exact out_of_mono hm ha' hb8 hc17 hb hg hr hn (ccdWalk_fwd (hm0 hmono))
    · obtain ⟨a, bb, c, hc, hba, hgb, hrc, hamin, hbmin, hout⟩ := ChildAnyM.out hm
        (child_claim_list_any_fwd (ccdWalk_fwd (hm1 hmono)))
      have hle := hamin a' hb (by unfold ordG; omega)
      have e1 : a = a' := gen_pow_inj' (by omega) (by omega) (hba.symm.trans hb)
      have e2 : bb = b' := gen_pow_inj' (by have := hbmin b' hg (by unfold ordG; omega); omega)
        (by omega) (hgb.symm.trans hg)
      have e3 : c = c' := gen_pow_inj' (by simp only [claimGroup] at hc; omega) (by omega) (hrc.symm.trans hr)
      subst e1 e2 e3
      exact hout

end
end LeanVM.Guest.Functions.Digest
