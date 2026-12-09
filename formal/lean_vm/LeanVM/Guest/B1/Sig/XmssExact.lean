/-
  LeanVM.Guest.B1.Sig.XmssExact

  The windows hints of `verify_lean_xmss` in `main_loop2` are exact on the valuation its
  completeness gives.
-/

module

public import LeanVM.Guest.B1.Sig.XmssComplete
public import LeanVM.Guest.Exact.MainLoop2
public import LeanVM.Guest.Exact.Defs
public import LeanVM.Guest.B1.Sig.XmssHonest
import LeanVM.Guest.B1.Sig.XmssHonestPath
import LeanVM.Guest.B1.Sig.XmssLinksR
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2

/-!
# The windows hints, exact

A windows hint writes `g` to the power of its value's bits (`Hint.windowsExp`); on the completing
valuation the shifts `his[w]` hold the leaf index's `L / 2^(7 w)` and the windows the arms
`g^(K w)` that are those bits (`LxInput.K`), so each is exact (`xWin_exact`), whatever the values
past the check (`AgreeBelow`). `verify_lean_xmss_complete_exact`: the completeness with that.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Guest.Value LeanVM.Protocol.Verifier

@[expose] public section

/-- The shifts' and the windows' values and the names they own. -/
def xHisWinPos : List (ℕ × LxName) :=
  [(val% «main_loop2» "his[0]", .his 0), (val% «main_loop2» "his[1]", .his 1),
    (val% «main_loop2» "his[2]", .his 2), (val% «main_loop2» "his[3]", .his 3),
    (val% «main_loop2» "his[4]", .his 4), (val% «main_loop2» "windows[0]", .win 0),
    (val% «main_loop2» "windows[1]", .win 1), (val% «main_loop2» "windows[2]", .win 2),
    (val% «main_loop2» "windows[3]", .win 3), (val% «main_loop2» "windows[4]", .win 4),
    (val% «main_loop2» "windows[5]", .win 5)]

/-- The shifts and the windows own their names. -/
theorem x_his_win_owners : ownersAt lxMap xHisWinPos = true := by decide +kernel

private theorem wordNat_eOfNat' {N : ℕ} (hN : N < 2 ^ 64) : LeanVM.Prover.Exec.wordNat (eOfNat N) = N := by
  have e : LeanVM.Prover.Exec.wordNat (eOfNat N) = kToNat ((eOfNat N).limb 0) + 2 ^ 64 * kToNat ((eOfNat N).limb 1) :=
    rfl
  rw [e, eOfNat_eq_ofLimbs, ofLimbs_limb0, ofLimbs_limb1, kToNat_ofBits, Nat.mod_eq_of_lt hN,
    show (0 : K) = K.ofBits 0 from rfl, kToNat_ofBits]
  simp

private theorem h_of_owner {k : ℕ} {x : LxName} (hp : (k, x) ∈ xHisWinPos) : lxMap.h (.n k) = .v x := by
  have := List.all_eq_true.mp x_his_win_owners _ hp
  simp only at this
  split at this
  · rename_i y he
    show (lxMap.e k).1 = _
    rw [he, of_decide_eq_true this]
  · cases this

/-- The shifts' and the windows' values lie in the check's. -/
private theorem pos_range : ∀ p ∈ xHisWinPos, lxPreN ≤ p.1 ∧ p.1 < xEndV := by decide +kernel

/-- **The windows hints are exact** on a valuation agreeing below `xEndV` with one that gives the
check's values the honest names' terms' words. -/
theorem xWin_exact {rd : Reader} {pre : ℕ → E} {pk : LeanXmss.PublicKeyFields} {m : HashSig.Message}
    {sig : LeanXmss.SignatureFields} {σ' σ'' : Val}
    (h : ∀ k, lxPreN ≤ k → k < xEndV → σ' (.n k) = lxMap.sig (lxHonest rd pre pk m sig) (.n k))
    (hag : AgreeBelow xEndV σ' σ'') : ∀ a ∈ xWinAtoms, a.Exact rd σ'' := by
  set X : LxInput := ⟨pk, m, sig⟩
  have val : ∀ p ∈ xHisWinPos, σ'' (.n p.1) = lxHonest rd pre pk m sig p.2 := fun p hp => by
    obtain ⟨h1, h2⟩ := pos_range p hp
    rw [← hag p.1 h2, h p.1 h1 h2]
    show (lxMap.h (.n p.1)).eval _ = _
    rw [h_of_owner (k := p.1) (x := p.2) hp]
    rfl
  have hL := X.L_lt
  have hw : ∀ (hv wv wh wk W : ℕ), (hv, LxName.his wh) ∈ xHisWinPos → (wv, LxName.win wk) ∈ xHisWinPos →
      X.K wk = X.L / 2 ^ (7 * wh) % 2 ^ W →
      (Atom.hint (.windowsExp (.n hv) 0 W 1 (.stack [.n wv]))).Exact rd σ'' := by
    intro hv wv wh wk W hh hk hK
    have e1 : σ'' (.n hv) = eOfNat (X.L / 2 ^ (7 * wh)) := val _ hh
    have e2 : σ'' (.n wv) = ofK (addressOfIndex (X.K wk)) := val _ hk
    show [σ'' (.n wv)] = (List.range 1).map fun i => ofK (g ^ ((LeanVM.Prover.Exec.wordNat (σ'' (.n hv)) >>>
      (0 + i * W)) % 2 ^ W))
    rw [e1, wordNat_eOfNat' (N := X.L / 2 ^ (7 * wh)) (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hL (by norm_num))), e2, hK]
    simp
  intro a ha
  simp only [xWinAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hw _ _ 4 4 4 (by simp [xHisWinPos]) (by simp [xHisWinPos])
      (by
        have := hL
        simp only [LxInput.K] at this ⊢
        norm_num at this ⊢
        omega)
  · exact hw _ _ 0 0 8 (by simp [xHisWinPos]) (by simp [xHisWinPos]) (by simp [LxInput.K])
  · exact hw _ _ 1 1 8 (by simp [xHisWinPos]) (by simp [xHisWinPos]) (by simp [LxInput.K])
  · exact hw _ _ 2 2 8 (by simp [xHisWinPos]) (by simp [xHisWinPos]) (by simp [LxInput.K])
  · exact hw _ _ 3 3 8 (by simp [xHisWinPos]) (by simp [xHisWinPos]) (by simp [LxInput.K])
  · exact hw _ _ 0 5 1 (by simp [xHisWinPos]) (by simp [xHisWinPos]) (by simp [LxInput.K])

/-- **`verify_lean_xmss` is complete, its windows hints exact**: the completeness of
`verify_lean_xmss_complete_Spec`, on a valuation whose windows hints are exact, also on any valuation
agreeing with it below `xEndV`. -/
theorem verify_lean_xmss_complete_exact (C : CallRel) (rd : Reader) (σ : Val)
    (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) (sig : LeanXmss.SignatureFields)
    (hmem : MemOK rd 256)
    (hclaim : ClaimAt rd (σ xSigner) (valueCellsOf pk.parameter).1 (valueCellsOf pk.parameter).2
      (valueCellsOf pk.root).1 (valueCellsOf pk.root).2 (msgLo m) (msgHi m))
    (hv : LeanXmss.verifyWithKeccak pk.toPublicKey m sig.toSignature = true) :
    Completes C rd lxPreN xEndV xSeg σ
      (fun σ' => ∀ σ'', AgreeBelow xEndV σ' σ'' → ∀ a ∈ xWinAtoms, a.Exact rd σ'') := by
  obtain ⟨hsat, hpre⟩ := lxRef_complete (fun k => σ (.n k)) pk m sig hmem hclaim hv
  have h := Map.chain_completes (C := C) x_chain (lo := lxPreN) (hi := xEndV)
    (by rw [flatten_cutAt]; exact x_nb) (σ := σ) (lx_sig_pre _ σ hpre)
    (by rw [flatten_cutAt]; exact hsat)
  rw [flatten_cutAt] at h
  exact h.mono le_rfl le_rfl fun σ' hσ' σ'' hag => xWin_exact hσ' hag

end
end LeanVM.Guest.B1.Sig
