/-
  LeanVM.Guest.Lift.Sig

  The signature verifiers' completeness in the uniform placed form (`CompleteAtD`), from B1's
  `Rel`-level completeness: they place nothing and call nothing, and their loads read the caller's
  words.
-/

module

public import LeanVM.Guest.Lift.SpWotsLeaf
import LeanVM.Guest.B1.Sig.Interface
public import LeanVM.Guest.B1.Sig.XmssLinks
public import LeanVM.Guest.Lift.XmssLeaf
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Sig.SphincsCompleteSpec
import LeanVM.Guest.Memory.GuestWf

/-!
# The signature verifiers, placed

**`verify_lean_xmss`** is inline in `main_loop2`: its statements `xSeg` are a leaf block whose only
loads are the claim's six words at the pointer `s3#3` (`segLoad`, by the kernel on the data:
`xSeg_leafOk`; `loads_seg`), for the placed form of `main_loop2`.

**`sp_wots`** is a leaf body loading nothing (`spWots_leafOk`): with B1's completeness
(`sp_wots_complete_Spec`), every call of it `SpWotsCalls` names holds in any region
(`sp_wots_relIn`).

**`verify_sig_lean_sphincs`** calls `sp_wots` three times and loads the byte table through computed
pointers, so its loads are B1's (`verify_sig_lean_sphincs_complete_Spec`: the claim's six
words and the table's 256), its body holding under the call relation `RelIn` of the region, which
holds of every honest call of `sp_wots`: with the claim and the table among the caller's words, on
a memory defined below `2^8`, it holds by a tree loading from them (`verify_sig_lean_sphincs_relIn`).
-/

namespace LeanVM.Guest.Lift

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1 (LowDef Within CompleteAtD Returns disj_nil relAtIn_dmono)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## `verify_lean_xmss`, inline in `main_loop2` -/

theorem xSeg_eq_data : B1.Sig.xSeg =
    ((fn% «main_loop2»).body.drop (pos% «main_loop2» "p_lo")).take (span% «main_loop2» "p_lo" "s5#0") := rfl

/-- **The check loads only the claim**: atoms, branches and arms, its loads the claim's words at
its pointer `s3#3`. -/
theorem xSeg_leafOk : Stmt.leafOkList segLoad B1.Sig.xSeg = true := by
  rw [xSeg_eq_data]; exact loop2Seg_leafOk

theorem loads_seg {σ : Val} {es : List Ev} (h : ∀ e ∈ es, EvLeafOk segLoad e) :
    ∀ A ∈ loadAddrs σ es, ∃ off < 6, A = (σ (.n (val% «main_loop2» "s3#3"))).limb 0 * addressOfIndex off := by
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
/-- **An honest call of `sp_wots` loads nothing**, from B1's completeness, in any region. -/
theorem sp_wots_relIn (hc : B1.Sig.sp_wots_complete_Spec) (rd : Reader) (R : ℕ → Prop) :
    B1.Sig.SpWotsCalls rd (coreProgram.RelIn rd R) := by
  intro a starts args rets hs hok
  obtain ⟨σ, hp, hb⟩ := hc (coreProgram.Rel rd) rd a starts args rets hs hok
  refine relIn_of_leaf B1.Sig.find_sp_wots spWots_leafOk (fun σ' es vs _ hw A hA => ?_)
    ((B1.Sig.rel_iff_body B1.Sig.find_sp_wots _ _).mpr ⟨σ, hp, hb⟩)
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
loading nothing, from B1's completeness with its loads. -/
theorem verify_sig_lean_sphincs_relIn (hc : B1.Sig.SphincsCompleteSpecs)
    {rd : Reader} {R : ℕ → Prop} {p bb : E} {pk : Sphincs.PublicKeyFields} {m : HashSig.Message}
    {sig : Sphincs.SignatureFields} (hrd : B1.Sig.MemOK rd 256) (hbb : B1.Sig.ByteBits rd bb)
    (hat : B1.Sig.ClaimAt rd p (B1.Sig.valueCellsOf pk.publicSeed).1
      (B1.Sig.valueCellsOf pk.publicSeed).2 (B1.Sig.valueCellsOf pk.root).1
      (B1.Sig.valueCellsOf pk.root).2 (B1.Sig.msgLo m) (B1.Sig.msgHi m))
    (hv : Sphincs.verifyWithKeccak pk.toPublicKey m sig.toSignature = true)
    (hreg : ∀ k < 6, ∃ i, p.limb 0 * addressOfIndex k = addressOfIndex i ∧ R i)
    (hregb : ∀ v < 256, ∃ i, bb.limb 0 * addressOfIndex v = addressOfIndex i ∧ R i) :
    coreProgram.RelIn rd R fn_idx% «verify_sig_lean_sphincs» [p, bb] [] := by
  obtain ⟨σ, h0, h1, hb, hloads⟩ := hc.verify (coreProgram.RelIn rd R) rd p bb pk m sig
    (sp_wots_relIn hc.sp_wots rd R) hrd hbb hat hv
  have hsat := walk_sat (P := coreProgram) (fn% «verify_sig_lean_sphincs»).body
    (coreProgram_wf _ (List.mem_of_find?_eq_some B1.Sig.find_verify_sig_lean_sphincs)) hb
  cases hw : walk σ (fn% «verify_sig_lean_sphincs»).body with
  | fall es => rw [hw] at hsat; exact hsat.2.elim
  | stuck => rw [hw] at hsat; exact hsat.elim
  | ret es vs =>
    rw [hw] at hsat
    obtain ⟨hok, hr⟩ := hsat
    refine relIn_of_walk coreProgram_wf B1.Sig.find_verify_sig_lean_sphincs
      (by rw [B1.Sig.verify_sig_lean_sphincs_params]; simp [h0, h1]) hw hr (fun e he ↦ (hok e he).1)
      (fun A hA ↦ ?_) (fun c hc ht ↦ ?_)
    · rcases (hloads es vs hw).1 A hA with ⟨k, hk, rfl⟩ | ⟨v, hv', rfl⟩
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
