/-
  LeanVM.Guest.B1.Main.SpWotsAtP

  An honest call of `sp_wots` placed with its pops (`RelAtInP`): its digest's digit words and its chains' values (`Sig.spWotsPops`).
-/

module

public import LeanVM.Guest.B1.Main.RawAtSP
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«sp_wots»
public import LeanVM.Guest.Data.NameStrings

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
    (pkSeed : EthLib.Cryptography.Sphincs.PkSeed) (key : EthLib.Cryptography.Sphincs.OtsKey)
    (digest : EthLib.Cryptography.Sphincs.Digest)
    (values : Vector EthLib.Cryptography.Sphincs.Digest EthLib.Cryptography.Sphincs.Constants.V)
    (hT : Sig.CodewordDigest digest) (R : ℕ → Prop) (fp : ℕ) :
    RelAtInP coreProgram fs cert rd R (fun _ => False) fp (fs fn_idx% «sp_wots») fn_idx% «sp_wots»
      [Sig.dc pkSeed, (Sig.keyAdrsCells key.layer.toNat key.tree key.leaf).1,
        (Sig.keyAdrsCells key.layer.toNat key.tree key.leaf).2, Sig.dc digest]
      [Sig.dc (Sig.wotsLeafOf pkSeed key digest values)] (Sig.spWotsPops digest values) := by
  obtain ⟨σ, h0, h12, h3, hb, es, vs, hw, hc, hp⟩ :=
    Sig.sp_wots_complete_pops (fun _ _ _ => True) rd pkSeed key digest values hm hT
  have hsat := walk_sat (P := coreProgram) (fn% «sp_wots»).body
    (coreProgram_wf _ (List.mem_of_find?_eq_some Sig.find_sp_wots)) hb
  rw [hw] at hsat
  have hpure := walk_pure (σ := σ) (fn% «sp_wots»).body (raw4_pure _ (by simp) _ Sig.find_sp_wots)
  rw [hw] at hpure
  have hal : allocs σ es = [] := allocs_pure hpure
  have h := relAtInP_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd) coreProgram_wf
    (R := R) (D := fun _ => False) (Dk := fun _ => False) (fp := fp) (N := 0) (pss := [])
    (args := [Sig.dc pkSeed, (Sig.keyAdrsCells key.layer.toNat key.tree key.leaf).1,
      (Sig.keyAdrsCells key.layer.toNat key.tree key.leaf).2, Sig.dc digest])
    (rets := [Sig.dc (Sig.wotsLeafOf pkSeed key digest values)])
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
