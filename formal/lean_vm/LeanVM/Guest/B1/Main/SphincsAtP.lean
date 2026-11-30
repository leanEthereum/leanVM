/-
  LeanVM.Guest.B1.Main.SphincsAtP

  An honest call of `verify_sig_lean_sphincs` placed with its pops (`VerifySigP`).
-/

module

public import LeanVM.Guest.B1.Main.SpWotsAtP
public import LeanVM.Guest.B1.Sig.SphincsExact
public import LeanVM.Guest.Exact.FreeSpWots
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sig_lean_sphincs»
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.Data.NameStrings

/-!
# `verify_sig_lean_sphincs`, placed with its pops

`Sig.verify_sig_lean_sphincs_complete_vals`' valuation under the trivial call relation, placed by `relAtInP_of_walk`: the body is straight (`sStraight`), so its calls are the three layers' calls of `sp_wots` (`sCalls`), the honest ones (`Sig.SpCallsAt`), each placed by `spWots_relAtInP` (`layer_relAtInP`); it places nothing (`raw4_pure`) and loads the claim and the byte table.

* `verifySigPE`: `VerifySigPQ` in `fs fn_idx% «verify_sig_lean_sphincs» + 3 * fs fn_idx% «sp_wots»` words, every node exact: the
  node's bit hints by `Sig.sNode_exact`, `sp_wots` for free; `verifySigP` without exactness.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (LowDef CompleteAtDP Returns)

@[expose] public section

/-- `verify_sig_lean_sphincs`'s statements before its return. -/
def sPreR : List Stmt := Sig.sPre ⧺ [.atom (.assertEq Sig.sLayerT.2.2 Sig.sRoot)]

theorem sBody_straight : (fn% «verify_sig_lean_sphincs»).body = sPreR ⧺ [.ret []] := by
  rw [Sig.sBody_eq, Sig.sBody_splitC, sPreR, List.append_assoc]
  rfl

theorem sStraight : sPreR.all Stmt.straight = true := by decide +kernel

theorem sCalls : sPreR.filterMap Stmt.callS = [(none, fn_idx% «sp_wots», Sig.sCallArgs 0, [Sig.sLeafOf 0]),
    (none, fn_idx% «sp_wots», Sig.sCallArgs 1, [Sig.sLeafOf 1]), (none, fn_idx% «sp_wots», Sig.sCallArgs 2, [Sig.sLeafOf 2])] := by
  decide +kernel

theorem verify_sig_lean_sphincs_not_loop : coreProgram.loop fn_idx% «verify_sig_lean_sphincs» = false := by decide +kernel

/-- **Layer `L`'s call of `sp_wots`, placed, with its pops**, when it is the honest one. -/
theorem layer_relAtInP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {rd : Reader} (hm : Sig.MemOK rd 64)
    {pk : EthLib.Cryptography.Sphincs.PublicKey} {m : HashSig.Message}
    {sig : EthLib.Cryptography.Sphincs.Signature} {σ : Val} {L : EthLib.Cryptography.Sphincs.Layer}
    {S : E}
    (hT : Sig.CodewordDigest
      (Sig.sd (Sig.layerEnc pk (Sig.digestIdx pk m sig) (Sig.sigLayer sig L) S)))
    (h : Sig.LayerCallAt pk m sig σ L S) (R : ℕ → Prop) (fp : ℕ) :
    RelAtInP coreProgram fs cert rd R (fun _ => False) fp (fs fn_idx% «sp_wots») fn_idx% «sp_wots»
      ((Sig.sCallArgs L.toNat).map σ) ([Sig.sLeafOf L.toNat].map σ) (Sig.spKid pk m sig L S) := by
  have hr := spWots_relAtInP fs cert hm pk.pkSeed
    (EthLib.Cryptography.Sphincs.OtsKey.ofIndex L (Sig.digestIdx pk m sig))
    (Sig.sd (Sig.layerEnc pk (Sig.digestIdx pk m sig) (Sig.sigLayer sig L) S))
    (Sig.sigLayer sig L).chainValues hT R fp
  rw [Sig.dc_sd] at hr
  rw [h.1, List.map_cons, List.map_nil, h.2]
  exact hr

/-- **The three layers' encodings are codewords**, for a signature that verifies. -/
theorem sp_layers_valid {pk : EthLib.Cryptography.Sphincs.PublicKey} {m : HashSig.Message}
    {sig : EthLib.Cryptography.Sphincs.Signature}
    (hv : LeanSphincs.verifyWithKeccak pk m sig = true) :
    Sig.CodewordDigest (Sig.sd (Sig.layerEnc pk (Sig.digestIdx pk m sig) (Sig.sigLayer sig .bottom)
        (Sig.forsKeyCell pk m sig))) ∧
      Sig.CodewordDigest (Sig.sd (Sig.layerEnc pk (Sig.digestIdx pk m sig)
        (Sig.sigLayer sig .middle) (Sig.sRoot0 pk m sig))) ∧
      Sig.CodewordDigest (Sig.sd (Sig.layerEnc pk (Sig.digestIdx pk m sig) (Sig.sigLayer sig .top)
        (Sig.sRoot1 pk m sig))) := by
  obtain ⟨r0, r1, h0, h1, h2⟩ := (Sig.verifyWithKeccak_iff_stages pk m sig).mp hv
  rw [Sig.sForsKeyOf_eq] at h0
  obtain ⟨hV0, hr0⟩ := Sig.layer_cells (ls := Sig.sigLayer sig .bottom) h0
  rw [hr0] at h1
  obtain ⟨hV1, hr1⟩ := Sig.layer_cells (ls := Sig.sigLayer sig .middle) h1
  rw [hr1] at h2
  exact ⟨hV0, hV1, (Sig.layer_cells (ls := Sig.sigLayer sig .top) h2).1⟩

/-- **`verify_sig_lean_sphincs` placed with its pops, every node exact**, in its frame and its three calls of
`sp_wots`. -/
theorem verifySigPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) :
    VerifySigPQ fs cert (fs fn_idx% «verify_sig_lean_sphincs» + 3 * fs fn_idx% «sp_wots») fun rd => ExactAt coreProgram rd := by
  intro rd R p bb pk m sig hm hbb hat hv hreg hregb fp
  obtain ⟨σ, h0, h1, hb, hwk, -, hcs, hS⟩ := Sig.verify_sig_lean_sphincs_complete_vals (fun _ _ _ => True) rd p bb pk m sig
    (fun _ _ _ _ _ => trivial) hm hbb hat hv
  have hw := walk_straight σ [] sPreR sStraight
  set es := sPreR.flatMap (slEvs σ) with hes
  have hwf := coreProgram_wf _ (List.mem_of_find?_eq_some Sig.find_verify_sig_lean_sphincs)
  have hpu := raw4_pure _ (by simp) _ Sig.find_verify_sig_lean_sphincs
  rw [sBody_straight] at hwf hb hpu
  generalize hB : sPreR ++ [Stmt.ret []] = B at hwf hb hpu hw
  have hsat := walk_sat (P := coreProgram) _ hwf hb
  rw [hw] at hsat
  have hpure := walk_pure (σ := σ) _ hpu
  rw [hw] at hpure
  rw [← hB, ← sBody_straight] at hw
  have hal : allocs σ es = [] := allocs_pure hpure
  have hc : calls es = [⟨fn_idx% «sp_wots», Sig.sCallArgs 0, [Sig.sLeafOf 0], true⟩,
      ⟨fn_idx% «sp_wots», Sig.sCallArgs 1, [Sig.sLeafOf 1], true⟩, ⟨fn_idx% «sp_wots», Sig.sCallArgs 2, [Sig.sLeafOf 2], true⟩] := by
    rw [(straight_parts σ _ sStraight).2.2.2, sCalls]
    rfl
  obtain ⟨hld, hps⟩ := hwk es [] hw
  obtain ⟨hV0, hV1, hV2⟩ := sp_layers_valid hv
  have hm64 : Sig.MemOK rd 64 := fun i hi => hm i (by omega)
  have hsp : ∀ t : Tree, t.name = fn_idx% «sp_wots» → ∀ {a r : List E}, t.Valid coreProgram rd a r →
      t.Every (ExactAt coreProgram rd) := fun t hn _ _ hv => every_exact_of_free sp_wots_exactFree hv hn rd
  have h := relAtInPE_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    (Q := ExactAt coreProgram rd) coreProgram_wf
    (R := R) (D := fun _ => False) (Dk := fun _ => False) (fp := fp) (N := 3 * fs fn_idx% «sp_wots»)
    (args := [p, bb]) (rets := []) (pss := Sig.spKids pk m sig) (ps := Sig.spSegPops pk m sig)
    Sig.find_verify_sig_lean_sphincs (Or.inl verify_sig_lean_sphincs_not_loop)
    (by
      rw [Sig.verify_sig_lean_sphincs_params]
      show [σ (.n (val% «verify_sig_lean_sphincs» "signer")), σ (.n (val% «verify_sig_lean_sphincs» "byte_bits"))] = _
      rw [h0, h1]) hw rfl (fun e he => (hsat.1 e he).1) (by rw [allocDsts_pure hpure, hal]; rfl)
    (fun q hq => by rw [addrs_pure hpure] at hq; simp at hq)
    (by
      rw [hc]
      exact ⟨fs fn_idx% «sp_wots», 2 * fs fn_idx% «sp_wots», fun _ => False, fun _ => False, by ring, fun _ h => h.elim,
        (layer_relAtInP fs cert hm64 hV0 hcs.1 _ _).withEvery fun t hn hv => hsp t hn hv,
        fs fn_idx% «sp_wots», fs fn_idx% «sp_wots», fun _ => False, fun _ => False, by ring, fun _ h => h.elim,
        (layer_relAtInP fs cert hm64 hV1 hcs.2.1 _ _).withEvery fun t hn hv => hsp t hn hv,
        fs fn_idx% «sp_wots», 0, fun _ => False, fun _ => False, rfl, fun _ h => h.elim,
        (layer_relAtInP fs cert hm64 hV2 hcs.2.2 _ _).withEvery fun t hn hv => hsp t hn hv, rfl, fun _ h => h.elim⟩)
    (fun A hA => ?_) (fun _ h => h.elim) hps
    (exactAt_of_walk Sig.find_verify_sig_lean_sphincs hw (Sig.sNode_exact hw (fun e he => (hsat.1 e he).1) hS))
  · rw [hal, List.sum_nil, Nat.add_zero] at h; exact h
  · rcases hld A hA with ⟨k, hk, rfl⟩ | ⟨v, hv', rfl⟩
    · obtain ⟨i, hi, hR⟩ := hreg k hk
      exact ⟨i, hi, Or.inr (Or.inl hR)⟩
    · obtain ⟨i, hi, hR⟩ := hregb v hv'
      exact ⟨i, hi, Or.inr (Or.inl hR)⟩

/-- **`verify_sig_lean_sphincs` placed with its pops**, in its frame and its three calls of `sp_wots`. -/
theorem verifySigP (fs : FnId → ℕ) (cert : FnId → V → ℕ) :
    VerifySigP fs cert (fs fn_idx% «verify_sig_lean_sphincs» + 3 * fs fn_idx% «sp_wots») :=
  (verifySigPE fs cert).toP

end
end LeanVM.Guest.B1.Main
