/-
  LeanVM.Guest.B1.Main.SphincsAtP

  An honest call of `verify_sig_lean_sphincs` placed with its pops (`VerifySigP`).
-/

module

import LeanVM.Guest.B1.Sig.SphincsExact
import LeanVM.Guest.Exact.FreeSpWots
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sig_lean_sphincs
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Main.RawAtSP
import LeanVM.Guest.Data.ValNames.sp_wots
import LeanVM.Guest.Lift.SpWotsLeaf
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.B1.Sig.SphincsData
import LeanVM.Guest.B1.Sig.Interface
import LeanVM.Guest.B1.Main.CompleteP

/-!
# `verify_sig_lean_sphincs`, placed with its pops

`Sig.verify_sig_lean_sphincs_complete_vals`' valuation under the trivial call relation, placed by `relAtInP_of_walk`: the body is straight (`sStraight`), so its calls are the three layers' calls of `sp_wots` (`sCalls`), the honest ones (`Sig.SpCallsAt`), each placed by `spWots_relAtInP` (`layer_relAtInP`); it places nothing (`raw4_pure`) and loads the claim and the byte table.

* `verifySigPE`: `VerifySigPQ` in `fs fn_idx% «verify_sig_lean_sphincs» + 3 * fs fn_idx% «sp_wots»` words, every node exact: the
  node's bit hints by `Sig.sNode_exact`, `sp_wots` for free; `verifySigP` without exactness.
-/

/-!
# `sp_wots`, placed with its pops

`sp_wots_complete_pops`' valuation under the trivial call relation, placed by `relAtInP_of_walk`: it calls nothing, places nothing (`raw4_pure`) and loads nothing (`Lift.spWots_leafOk`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory

@[expose] public section

/-- **An honest call of `sp_wots`, placed, with its pops**: at every frame pointer, in its frame, popping its digest's
digit words and its chains' values. -/
theorem spWots_relAtInP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {rd : Reader} (hm : Sig.MemOK rd 64)
    (publicSeed : HashSig.PublicParameter) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (digest : HashSig.Digest) (values : Sphincs.ChainIndex → HashSig.Digest)
    (hT : Sphincs.TargetSum.Valid (Sphincs.TargetSum.base2bDigits digest)) (R : ℕ → Prop) (fp : ℕ) :
    RelAtInP coreProgram fs cert rd R (fun _ => False) fp (fs fn_idx% «sp_wots») fn_idx% «sp_wots»
      [Sig.cellOf128 publicSeed, (Sig.keyAdrsCells layer.val tree.val leaf.val).1,
        (Sig.keyAdrsCells layer.val tree.val leaf.val).2, Sig.cellOf128 digest]
      [Sig.cellOf128 (Sig.wotsLeafOf publicSeed layer tree leaf digest values)] (Sig.spWotsPops digest values) := by
  obtain ⟨σ, h0, h12, h3, hb, es, vs, hw, hc, hp⟩ :=
    Sig.sp_wots_complete_pops (fun _ _ _ => True) rd publicSeed layer tree leaf digest values hm hT
  have hsat := walk_sat (P := coreProgram) (fn% «sp_wots»).body
    (coreProgram_wf _ (List.mem_of_find?_eq_some Sig.find_sp_wots)) hb
  rw [hw] at hsat
  have hpure := walk_pure (σ := σ) (fn% «sp_wots»).body (raw4_pure _ (by simp) _ Sig.find_sp_wots)
  rw [hw] at hpure
  have hal : allocs σ es = [] := allocs_pure hpure
  have h := relAtInP_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd) coreProgram_wf
    (R := R) (D := fun _ => False) (Dk := fun _ => False) (fp := fp) (N := 0) (pss := [])
    (args := [Sig.cellOf128 publicSeed, (Sig.keyAdrsCells layer.val tree.val leaf.val).1,
      (Sig.keyAdrsCells layer.val tree.val leaf.val).2, Sig.cellOf128 digest])
    (rets := [Sig.cellOf128 (Sig.wotsLeafOf publicSeed layer tree leaf digest values)])
    (ps := Sig.spWotsPops digest values) Sig.find_sp_wots (Or.inr hc)
    (by
      rw [Sig.sp_wots_params]
      show [σ (.n (val% «sp_wots» "pp")), σ (.n (val% «sp_wots» "a0")), σ (.n (val% «sp_wots» "a1")), σ (.n (val% «sp_wots» "encoding"))] = _
      rw [h0, h3, ← h12]) hw hsat.2
    (fun e he => (hsat.1 e he).1) (by rw [allocDsts_pure hpure, hal]; rfl)
    (fun q hq => by rw [addrs_pure hpure] at hq; simp at hq)
    (by rw [hc]; exact ⟨rfl, fun _ h => h⟩) (fun A hA => ?_) (fun _ h => h.elim)
    (by rw [splice_nil_of_calls es hc]; exact hp)
  · rw [hal, List.sum_nil, Nat.add_zero, Nat.add_zero] at h; exact h
  · have hall := Lift.walk_leafOk (σ := σ) (fn% «sp_wots»).body Lift.spWots_leafOk
    rw [hw] at hall
    obtain ⟨e, he, hea⟩ := List.mem_filterMap.mp hA
    have hok := hall e he
    cases e with
    | atom a =>
      cases a with
      | load => simp [Lift.EvLeafOk, Lift.noLoad] at hok
      | _ => simp [Ev.loadAddr?] at hea
    | _ => simp [Ev.loadAddr?] at hea

end
end LeanVM.Guest.B1.Main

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
    {pk : Sphincs.PublicKeyFields} {m : HashSig.Message} {sig : Sphincs.SignatureFields} {σ : Val}
    {L : Sphincs.Layer} {S : E}
    (hT : Sphincs.TargetSum.Valid
      (Sphincs.TargetSum.base2bDigits (Sig.cellVal (Sig.layerEnc pk (Sig.digestIdx pk m sig) sig L S))))
    (h : Sig.LayerCallAt pk m sig σ L S) (R : ℕ → Prop) (fp : ℕ) :
    RelAtInP coreProgram fs cert rd R (fun _ => False) fp (fs fn_idx% «sp_wots») fn_idx% «sp_wots» ((Sig.sCallArgs L.val).map σ)
      ([Sig.sLeafOf L.val].map σ) (Sig.spKid pk m sig L S) := by
  have hr := spWots_relAtInP fs cert hm pk.publicSeed L (Sphincs.treeOfIndex L (Sig.digestIdx pk m sig))
    (Sphincs.leafOfIndex L (Sig.digestIdx pk m sig)) (Sig.cellVal (Sig.layerEnc pk (Sig.digestIdx pk m sig) sig L S))
    (sig.layers L).chainValues hT R fp
  rw [Sig.cellOf128_cellVal] at hr
  rw [h.1, List.map_cons, List.map_nil, h.2]
  exact hr

/-- **The three layers' encodings reach the target sum**, for a signature that verifies. -/
theorem sp_layers_valid {pk : Sphincs.PublicKeyFields} {m : HashSig.Message}
    {sig : Sphincs.SignatureFields}
    (hv : Sphincs.verifyWithKeccak pk.toPublicKey m sig.toSignature = true) :
    Sphincs.TargetSum.Valid (Sphincs.TargetSum.base2bDigits
        (Sig.cellVal (Sig.layerEnc pk (Sig.digestIdx pk m sig) sig ⟨0, by decide⟩ (Sig.forsKeyCell pk m sig)))) ∧
      Sphincs.TargetSum.Valid (Sphincs.TargetSum.base2bDigits
        (Sig.cellVal (Sig.layerEnc pk (Sig.digestIdx pk m sig) sig ⟨1, by decide⟩ (Sig.sRoot0 pk m sig)))) ∧
      Sphincs.TargetSum.Valid (Sphincs.TargetSum.base2bDigits
        (Sig.cellVal (Sig.layerEnc pk (Sig.digestIdx pk m sig) sig ⟨2, by decide⟩ (Sig.sRoot1 pk m sig)))) := by
  obtain ⟨r0, r1, h0, h1, h2⟩ := (Sig.verifyWithKeccak_iff_stages pk m sig).mp hv
  rw [Sig.sForsKeyOf_eq] at h0
  obtain ⟨hV0, hr0⟩ := Sig.layer_cells h0
  rw [hr0] at h1
  obtain ⟨hV1, hr1⟩ := Sig.layer_cells h1
  rw [hr1] at h2
  exact ⟨hV0, hV1, (Sig.layer_cells h2).1⟩

/-- **`verify_sig_lean_sphincs` placed with its pops, every node exact**, in its frame and its three calls of
`sp_wots`. -/
theorem verifySigPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) :
    VerifySigPQ fs cert (fs fn_idx% «verify_sig_lean_sphincs» + 3 * fs fn_idx% «sp_wots») fun rd => ExactAt coreProgram rd := by
  intro rd R p bb pk m sig hm hbb hat hv hreg hregb fp
  obtain ⟨σ, h0, h1, hb, hwk, -, hcs, hS⟩ := Sig.verify_sig_lean_sphincs_complete_vals (fun _ _ _ => True) rd p bb pk m sig
    (fun _ _ _ _ _ _ _ => trivial) hm hbb hat hv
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
