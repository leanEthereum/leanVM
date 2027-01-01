/-
  LeanVM.Guest.B1.Sig.XmssComplete

  `verify_lean_xmss`, completely: a verifying signature's honest words satisfy its commands, its
  statements hold at them inline in `main_loop3`, and they pop the signature's hints.
-/

module

public import LeanVM.Guest.B1.Sig.XmssPops
public import LeanVM.Guest.B1.Sig.XmssHonestWin
public import LeanVM.Guest.B1.Sig.XmssLinksAll
public import LeanVM.Guest.B1.Sig.TopPops
public import LeanVM.Guest.B1.Sig.Frame
public import LeanVM.Guest.B1.Sig.XmssSegPops
public import LeanVM.Guest.B1.Sig.BlockPops
import Mathlib.Tactic.NormNum
import LeanVM.Core.Value.Bits

/-!
# `verify_lean_xmss`, completely

On a memory holding its first `256` words and, at the claim's pointer, the claim of a key and a
message, a signature that verifies makes `xmssRef` hold at the honest words (`xmssRef_honest`).

The statements `xSeg` name the pointer and the values they define, `xLo ..< xHi` (`XmssSegPops.x_frame`), so names
satisfying the commands make them hold of `xPatch σ ρ` (`xmss_complete_of_sat`, on the link's `xmss_bwd`). They pop
the runs of their hints, which the link's map reads as the names' words (`XmssSegPops.x_chk`): at the honest ones, the
signature's hints in the guest's order (`xmss_fallPops`, `xmssPops`). Hence `verify_lean_xmss_complete`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Core.Value
open LeanVM.Node LeanVM.Guest.Prover

@[expose] public section

/-! ## The segment -/

/-- The valuation taking `xMap.sig ρ` on `xLo ..< xHi` and `σ` elsewhere. -/
noncomputable def xPatch (σ : Val) (ρ : XName → E) : Val := fun v =>
  if v.path = [] ∧ v.tag = 0 ∧ xLo ≤ v.idx ∧ v.idx < xHi then xMap.sig ρ v else σ v

theorem x_signer_mem : (xSigner.idx, XName.signer) ∈ xPreOwners := by decide +kernel

/-- **`verify_lean_xmss` is complete, given names satisfying its commands**: with the pointer's word
the claim's, the statements hold of `xPatch σ ρ`, which changes `σ` only on
`xLo ..< xHi`. -/
theorem xmss_complete_of_sat {C : CallRel} {rd : Reader} {σ : Val} {ρ : XName → E}
    (hs : Cmd.SatList rd ρ xmssRef) (hsg : ρ .signer = σ xSigner) :
    Completes C rd xLo xHi xSeg σ (fun σ' => σ' = xPatch σ ρ) := by
  refine ⟨xPatch σ ρ, fun v hv => ?_, rfl, fun next kret hn => ?_⟩
  · refine ite_eq_right fun ⟨h1, h2, h3, h4⟩ => hv v.idx h3 h4 ?_
    cases v
    simp_all [V.n]
  · have hb := xmss_bwd (C := C) (rest := []) (next := next) (kret := kret) hs
      (by rw [Stmt.HoldsList]; exact hn)
    rw [List.append_nil] at hb
    refine (holdsList_congr xSeg (fun v hv => ?_) next kret).mp hb
    have hok := List.all_eq_true.mp x_frame v hv
    obtain ⟨p, tg, k⟩ := v
    simp only [xValOk, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, Nat.beq_eq, Nat.ble_eq,
      Nat.blt_eq] at hok
    obtain ⟨⟨rfl, rfl⟩, rfl | ⟨h3, h4⟩⟩ := hok
    · rw [xPatch, ite_eq_right fun h => absurd h.2.2.1 (by decide), ← hsg]
      exact xmss_sig_pre _ x_signer_mem
    · rw [xPatch, ite_eq_left ⟨rfl, rfl, h3, h4⟩]

/-! ## The segment's pops -/

section SegPops

variable {read : Reader} {p : E} {pk : LeanXmss.PublicKey} {e : LeanXmss.LeafIndex} {m : HashSig.Message}
  {sig : LeanXmss.Signature}

/-- **`verify_lean_xmss` pops its signature's hints** under a valuation agreeing below `xHi` with
the honest one. -/
theorem xmss_fallPops {σ σ'' : Val} (hag : AgreeBelow xHi (xPatch σ (xHonestAt read p pk e m sig)) σ'') :
    FallPops read σ'' xSeg (xdHints pk e m sig) := by
  set ρ := xHonestAt read p pk e m sig with hρ
  have hσ : ∀ k, xLo ≤ k → k < xHi → σ'' (.n k) = xMap.sig ρ (.n k) := by
    intro k h1 h2
    rw [← hag k h2, xPatch, ite_eq_left ⟨rfl, rfl, h1, h2⟩]
  have hf := fallPops_of_splicePops (chkS_splicePops (rd := read) ρ hσ _ xEx [] x_chk rfl fun t n A hA => by
    have hm := mem_matsOf hA
    rw [x_mats, List.mem_append, List.mem_map, List.mem_map] at hm
    have key : ∀ a < 256, a < 2 ^ 64 - 1 ∧ gen ^ a = ofK (addressOfIndex a) := fun a ha => ⟨by omega, gen_pow_eq_ofK a⟩
    rcases hm with ⟨g, -, he⟩ | ⟨w, -, he⟩ <;> cases he
    · exact ⟨_, xdByte_lt g, key _ (xdByte_lt g)⟩
    · exact ⟨e.val / 2 ^ (8 * w) % 256, Nat.mod_lt _ (by decide), key _ (Nat.mod_lt _ (by decide))⟩)
  refine FallPops.congr_pops hf ?_
  rw [xPops_eq, xh_claimHint, xh_randHint, xh_indexHint, xh_windowsHint, xh_digitsHint, xh_startsHint, xh_streamHint,
    xh_sibsHint, xh_qHint]
  rfl

/-- **`verify_lean_xmss` is complete**: on a memory holding its first `256` words and, at
`σ xSigner`, the claim of `(pk, m)`, when `sig` verifies `m` under `pk`, its statements hold of
`xPatch σ (xHonest ..)`, which changes `σ` only on `xLo ..< xHi`, and under any valuation agreeing
with it below `xHi` they pop exactly `xmssPops pk m sig`, the signature's hints
stream by stream (`xmssPops_sameStreams`). -/
theorem verify_lean_xmss_complete {C : CallRel} {read : Reader} {σ : Val} {pk : LeanXmss.PublicKey}
    {m : HashSig.Message} {sig : LeanXmss.Signature}
    (hm : ∀ i < 256, (read (addressOfIndex i)).isSome = true)
    (hc : ∀ i < 5, LoadHolds read (σ xSigner) i ((cellsOfBytes (LeanXmssClaim.bytes (pk, m))).getD i 0))
    (hv : LeanXmss.verifyWithKeccak pk m sig = true) :
    Completes C read xLo xHi xSeg σ fun σ' =>
      σ' = xPatch σ (xHonest read (σ xSigner) pk m sig) ∧
        ∀ σ'', AgreeBelow xHi σ' σ'' → FallPops read σ'' xSeg (xmssPops pk m sig) :=
  (xmss_complete_of_sat (xmssRef_honest hm hc hv) rfl).mono le_rfl le_rfl fun σ' h =>
    ⟨h, fun σ'' hag => by subst h; exact xmss_fallPops (e := sig.fields.leafIndex) hag⟩

end SegPops

end
end LeanVM.Guest.B1.Sig
