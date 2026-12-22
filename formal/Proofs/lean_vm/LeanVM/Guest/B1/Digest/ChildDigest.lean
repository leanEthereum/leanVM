/-
  LeanVM.Guest.B1.Digest.ChildDigest

  B1 for `child_claim_list_digest`: the digest of a child's claim list,
  rebuilt by either walk, the prover's hint `child_mono` choosing.
-/

module

public import LeanVM.Guest.B1.Digest.ChildAnyHash
public import LeanVM.Guest.B1.Digest.MonoWalk
public import LeanVM.Guest.B1.Digest.ChildDigestRef
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Digest.RefSeed
meta import LeanVM.Guest.B1.Digest.ChildDigestRef

/-!
# `child_claim_list_digest(entries, region, base, limit_g, n_g)`, linked

`(ccdRef W)` is `child_claim_list_digest` of `guests/lean_ethereum.py`: at `n_g = 1` one `KECCAK` of the
empty message; else `list_split`, the hint `child_mono`, and at `child_mono = g` the gap walk
(`child_claim_list_mono`), else the walk by hinted indices (`child_claim_list_any`), the digest the
walk's. Its calls are the program's relations (`ccd_linked`). On a memory image either walk gives
`ChildListOut W.cells` (`ChildAnyM.out`; `monoBody_walk`, `monoSlots`): `child_claim_list_digest_sound`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen)

meta section

deriving instance Lean.ToExpr for CcdName

/-- The value the hint `child_mono` writes, in a body: the first sum after the body's first hint
reads it (`child_mono + g`); `decFn` drops a hint's contents. -/
partial def monoHintV : List Stmt → Option V
  | [] => none
  | .atom (.hint _) :: ss => ss.findSome? fun | .atom (.add _ x _) => some x | _ => none
  | .ite _ z n :: ss => (monoHintV z).orElse fun _ => (monoHintV n).orElse fun _ => monoHintV ss
  | _ :: ss => monoHintV ss

/-- `ccd_map% nc`: the map of `child_claim_list_digest__L{nc}`'s core function and `ccdRef` at that size, as a
literal. -/
syntax (name := ccdMapStx) "ccd_map% " num : term

open Lean Elab Term in
def elabCcdMap : TermElab := fun stx _ => do
  let nc := stx[1].isNatLit?.getD 0
  let f ← Ref.Elab.decFn (Name.str (Name.str `LeanVM.Guest.Fn s!"child_claim_list_digest__L{nc}") "core")
  let some v := monoHintV f.body | throwError "ccd_map%: no child_mono hint"
  return Ref.Elab.mapE (inferOwned f (ccdRef (if nc = 3 then listFns3 else listFns5)) v.idx .mono)

end

attribute [local term_elab ccdMapStx] elabCcdMap

@[expose] public section

variable {W : ListFns}

/-- `child_claim_list_digest__L5`'s map, computed at elaboration. -/
noncomputable def ccdMap5 : Map CcdName := ccd_map% 5

/-- **`child_claim_list_digest__L5`'s core function is linked to `ccdRef`**, calls included. -/
theorem ccd_linked5 : ccdMap5.checkC Fn.«child_claim_list_digest__L5».core (ccdRef listFns5) = true := by
  decide +kernel

/-- `child_claim_list_digest__L3`'s map, computed at elaboration. -/
noncomputable def ccdMap3 : Map CcdName := ccd_map% 3

/-- **`child_claim_list_digest__L3`'s core function is linked to `ccdRef`**, calls included. -/
theorem ccd_linked3 : ccdMap3.checkC Fn.«child_claim_list_digest__L3».core (ccdRef listFns3) = true := by
  decide +kernel

/-- **A core function linked to `ccdRef W` has its relation**, its calls the program's. -/
theorem childDigest_sem_of_linked {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {m : Map CcdName}
    (h : m.checkC fn (ccdRef W) = true) {rd : Reader} {args rets : List E}
    (hr : coreProgram.Rel rd f args rets) : (ccdRef W).Sem rd args rets :=
  ((rel_iff_sem hf _ _).trans
    (Map.checkC_sem_iff h _ _ ⟨⟨Cmd.callsOk_of_noCalls _ (by decide +kernel), fun _ _ => Iff.rfl,
      ⟨⟨fun _ _ => Iff.rfl, trivial, trivial, trivial⟩, ⟨fun _ _ => Iff.rfl, trivial, trivial, trivial⟩⟩,
      trivial⟩, trivial⟩)).mp hr

/-- **`child_claim_list_digest`'s core IR is `ccdRef`'s relation**, at a compiled size. -/
theorem child_claim_list_digest_sem (hW : W ∈ listFnsAll) {rd : Reader} {args rets : List E}
    (h : coreProgram.Rel rd W.childDigest args rets) : (ccdRef W).Sem rd args rets :=
  forall_listFnsAll (p := fun W => coreProgram.Rel rd W.childDigest args rets → (ccdRef W).Sem rd args rets)
    (childDigest_sem_of_linked find% «child_claim_list_digest__L5» ccd_linked5)
    (childDigest_sem_of_linked find% «child_claim_list_digest__L3» ccd_linked3) W hW h

/-- The gap walk gives `ChildListOut` (every mark `base`, the slots strictly increasing). -/
private theorem out_of_mono (hW : W ∈ listFnsAll) {rd : Reader} (hm : MemOk rd) {e reg base lim b g r d0 d1 : E}
    {a' b' c' : ℕ} (ha' : a' < 2 ^ 32) (hb' : b' < 8) (hc' : c' < 17) (hb : b = gen ^ a')
    (hg : g = gen ^ b') (hr : r = gen ^ c') (hn : claimBig * a' + claimGroup * b' + c' < 2 ^ 32)
    (h : coreProgram.Rel rd W.mono [e, reg, base, lim, b, g, r] [d0, d1]) :
    ChildListOut W.cells rd e reg base lim (claimBig * a' + claimGroup * b' + c') [d0, d1] := by
  obtain ⟨e, reg, base, lim, b, g, r, d0, d1, chain, hargs, hrets, hb0⟩ := child_claim_list_mono_walk hW h
  simp only [List.cons.injEq, and_true] at hargs hrets
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hargs
  obtain ⟨rfl, rfl⟩ := hrets
  obtain ⟨a, bb, c, ha, hba, hbb, hgb, hc, hrc, os, cells, O, hlen, hw, hat, htp, hd, -, hpad, q, hq, hrq⟩ :=
    monoBody_walkPad hW hm (fun _ _ _ h => h) hb0
  have e1 : a = a' := gen_pow_inj' (by omega) (by omega) (hba.symm.trans hb)
  have e2 : bb = b' := gen_pow_inj' (by omega) (by omega) (hgb.symm.trans hg)
  have e3 : c = c' := gen_pow_inj' (by simp only [claimGroup] at hc; omega) (by omega)
    (hrc.symm.trans hr)
  subst e1 e2 e3
  have hO := MonoWalk.lt_order hw (by omega)
  have hs := monoSlots hm hw hat hO hq hrq
  refine ⟨true, fun j => os.getD j 0, cells, by rw [hat.1, hlen], fun _ i j hij hj => hw.1 i j hij (by omega),
    fun j hj => ⟨hs j (by omega), ?_, (hat.2 j (by omega)).2⟩, hd, htp,
    entryPadZero_iff.mpr fun j hj => hpad j (by rw [hlen]; exact hj)⟩
  simpa using (hat.2 j (by omega)).1

/-- **`child_claim_list_digest` rebuilds a child's claim list at hinted slots, by either walk,
and computes its digest.** -/
theorem child_claim_list_digest_sound : child_claim_list_digest_sound_Spec := by
  intro W hW rd hm args rets h
  obtain ⟨ρ, rfl, hb, rfl⟩ := child_claim_list_digest_sem hW h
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
      by simp, fun _ j hj => absurd hj (by omega)⟩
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
    · exact out_of_mono hW hm ha' hb8 hc17 hb hg hr hn (ccdWalk_fwd (hm0 hmono))
    · obtain ⟨a, bb, c, hc, hba, hgb, hrc, hamin, hbmin, hout⟩ := ChildAnyM.out hW hm
        (child_claim_list_any_fwd hW (ccdWalk_fwd (hm1 hmono)))
      have hle := hamin a' hb (by unfold ordG; omega)
      have e1 : a = a' := gen_pow_inj' (by omega) (by omega) (hba.symm.trans hb)
      have e2 : bb = b' := gen_pow_inj' (by have := hbmin b' hg (by unfold ordG; omega); omega)
        (by omega) (hgb.symm.trans hg)
      have e3 : c = c' := gen_pow_inj' (by simp only [claimGroup] at hc; omega) (by omega) (hrc.symm.trans hr)
      subst e1 e2 e3
      exact hout

end
end LeanVM.Guest.B1.Digest
