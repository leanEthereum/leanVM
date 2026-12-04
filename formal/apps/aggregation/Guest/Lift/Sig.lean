/-
  Guest.Lift.Sig

  The signature verifiers' completeness in the uniform placed form (`CompleteAtD`), from the function level's
  `Rel`-level completeness: they place nothing and call nothing, and their loads read the caller's
  words.
-/

module

public import Guest.Lift.SpWotsLeaf
public import Guest.Functions.Sig.Interface
public import Guest.Functions.Sig.XmssSegData
public import Guest.Lift.XmssLeaf
import Guest.ValRef
import Guest.Data.ValNames.«main_loop2»
public import Guest.Data.NameStrings

/-!
# The signature verifiers, placed

**`verify_lean_xmss`** is inline in `main_loop2`: its statements `xSeg` are a leaf block whose only
loads are the claim's four words at the pointer `.n 65` (`segLoad`, by the kernel on the data:
`xSeg_leafOk`; `loads_seg`), for the placed form of `main_loop2`.

**`sp_wots`** is a leaf body loading nothing (`spWots_leafOk`): with the function level's completeness
(`sp_wots_complete_Spec`), on a memory defined below `2^6`, every honest call of it holds in any
region (`sp_wots_relIn`).

**`verify_sig_lean_sphincs`** calls `sp_wots` three times and loads the byte table through computed
pointers, so its loads are the function level's (`verify_sig_lean_sphincs_complete_loads_Spec`: the claim's four
words and the table's 256), its body holding under the call relation `RelIn` of the region, which
holds of every honest call of `sp_wots`: with the claim and the table among the caller's words, on
a memory defined below `2^8`, it holds by a tree loading from them (`verify_sig_lean_sphincs_relIn`).
-/

namespace LeanVM.Guest.Lift

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory Common.Parameters
open LeanVM.Guest.Functions (LowDef Within CompleteAtD Returns disj_nil relAtIn_dmono)
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## `verify_lean_xmss`, inline in `main_loop2` -/

/-- `xSeg`, `main_loop2`'s statements `9` to `321`. -/
theorem xSeg_length : Functions.Sig.xSeg.length = 313 := by
  have h := congrArg List.length Functions.Sig.loop2_split
  rw [main_loop2_length, List.length_append, List.length_append] at h
  have h9 : Functions.Sig.l2Pre.length = 9 := rfl
  have h7 : Functions.Sig.l2Post.length = 7 := rfl
  omega

theorem xSeg_eq_data : Functions.Sig.xSeg = ((fn% «main_loop2»).body.drop (pos% «main_loop2» "pp")).take (span% «main_loop2» "pp" "s5#0") := by
  rw [Functions.Sig.loop2_split, List.drop_left' (show Functions.Sig.l2Pre.length = 9 from rfl),
    List.take_left' xSeg_length]

/-- **The check loads only the claim**: atoms, branches and arms, its loads the claim's words at
`.n 65`. -/
theorem xSeg_leafOk : Stmt.leafOkList segLoad Functions.Sig.xSeg = true := by
  rw [xSeg_eq_data]; exact loop2Seg_leafOk

theorem loads_seg {σ : Val} {es : List Ev} (h : ∀ e ∈ es, EvLeafOk segLoad e) :
    ∀ A ∈ loadAddrs σ es, ∃ off < 4, A = (σ (.n (val% «main_loop2» "s3#2"))).limb 0 * addressOfIndex off := by
  intro A hA
  obtain ⟨e, he, hea⟩ := List.mem_filterMap.mp hA
  have hok := h e he
  cases e with
  | atom a =>
    cases a with
    | load d p off =>
      simp only [Ev.loadAddr?, Option.some.injEq] at hea
      simp only [EvLeafOk, segLoad, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact ⟨off, hok.2, by rw [← hea, hok.1]⟩
    | _ => simp [Ev.loadAddr?] at hea
  | _ => simp [Ev.loadAddr?] at hea

/-! ## `sp_wots` -/

set_option maxRecDepth 100000 in
/-- **An honest call of `sp_wots` loads nothing**, from the function level's completeness, in any region. -/
theorem sp_wots_relIn (hc : Functions.Sig.sp_wots_complete_Spec) {rd : Reader} (R : ℕ → Prop)
    (hrd : Functions.Sig.MemOK rd 64) : Functions.Sig.SpWotsCalls (coreProgram.RelIn rd R) := by
  intro publicSeed layer tree leaf digest values hv
  obtain ⟨σ, h0, h12, h3, hb⟩ := hc (coreProgram.Rel rd) rd publicSeed layer tree leaf digest values
    hrd hv
  have h1 := congrArg Prod.fst h12
  have h2 := congrArg Prod.snd h12
  refine relIn_of_leaf Functions.Sig.find_sp_wots spWots_leafOk (fun σ' es vs _ hw A hA => ?_)
    ((Functions.Sig.rel_iff_body Functions.Sig.find_sp_wots _ _).mpr
      ⟨σ, by rw [Functions.Sig.sp_wots_params]; simp only at h1 h2; simp [h0, h1, h2, h3], hb⟩)
  have hall : (Out.ret es vs).All (EvLeafOk noLoad) := by
    have := walk_leafOk (σ := σ') (fn% «sp_wots»).body spWots_leafOk
    exact (show walk σ' (fn% «sp_wots»).body = .ret es vs from hw) ▸ this
  obtain ⟨e, he, hea⟩ := List.mem_filterMap.mp hA
  have hok := hall e he
  cases e with
  | atom a =>
    cases a with
    | load => simp [EvLeafOk, noLoad] at hok
    | _ => simp [Ev.loadAddr?] at hea
  | _ => simp [Ev.loadAddr?] at hea

/-! ## `verify_sig_lean_sphincs` -/

set_option maxRecDepth 100000 in
/-- **`verify_sig_lean_sphincs` loads only the claim and the byte table**, its calls of `sp_wots`
loading nothing, from the function level's completeness with its loads. -/
theorem verify_sig_lean_sphincs_relIn (hc : Functions.Sig.SphincsCompleteSpecs)
    {rd : Reader} {R : ℕ → Prop} {p bb : E} {pk : Sphincs.PublicKey} {m : HashSig.Message}
    {sig : Sphincs.Signature} (hrd : Functions.Sig.MemOK rd 256) (hbb : Functions.Sig.ByteBits rd bb)
    (hat : Functions.Sig.ClaimAt rd p (Functions.Sig.cellOf128 pk.publicSeed) (Functions.Sig.cellOf128 pk.root)
      (Functions.Sig.cellOf128 (m.extractLsb' 0 128)) (Functions.Sig.cellOf128 (m.extractLsb' 128 128)))
    (hv : Sphincs.verifyWithKeccak pk m sig = true)
    (hreg : ∀ k < 4, ∃ i, p.limb 0 * addressOfIndex k = addressOfIndex i ∧ R i)
    (hregb : ∀ v < 256, ∃ i, bb.limb 0 * addressOfIndex v = addressOfIndex i ∧ R i) :
    coreProgram.RelIn rd R fn_idx% «verify_sig_lean_sphincs» [p, bb] [] := by
  obtain ⟨σ, h0, h1, hb, hloads⟩ := hc.verify (coreProgram.RelIn rd R) rd p bb pk m sig
    (sp_wots_relIn hc.sp_wots R fun i hi => hrd i (by omega)) hrd hbb hat hv
  have hsat := walk_sat (P := coreProgram) (fn% «verify_sig_lean_sphincs»).body
    (coreProgram_wf _ (List.mem_of_find?_eq_some Functions.Sig.find_verify_sig_lean_sphincs)) hb
  cases hw : walk σ (fn% «verify_sig_lean_sphincs»).body with
  | fall es => rw [hw] at hsat; exact hsat.2.elim
  | stuck => rw [hw] at hsat; exact hsat.elim
  | ret es vs =>
    rw [hw] at hsat
    obtain ⟨hok, hr⟩ := hsat
    refine relIn_of_walk coreProgram_wf Functions.Sig.find_verify_sig_lean_sphincs
      (by rw [Functions.Sig.verify_sig_lean_sphincs_params]; simp [h0, h1]) hw hr (fun e he ↦ (hok e he).1)
      (fun A hA ↦ ?_) (fun c hc ht ↦ ?_)
    · rcases hloads es vs hw A hA with ⟨k, hk, rfl⟩ | ⟨v, hv', rfl⟩
      · exact hreg k hk
      · exact hregb v hv'
    · obtain ⟨e, he, hec⟩ := List.mem_filterMap.mp hc
      cases e with
      | call f args rets =>
        simp only [Ev.call?, Option.some.injEq] at hec
        subst hec
        exact (hok _ he).2 f args rets rfl
      | skip f args =>
        simp only [Ev.call?, Option.some.injEq] at hec
        subst hec
        cases ht
      | _ => simp [Ev.call?] at hec

end
end LeanVM.Guest.Lift
