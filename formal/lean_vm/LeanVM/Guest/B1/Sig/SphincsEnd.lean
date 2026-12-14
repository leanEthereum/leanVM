/-
  LeanVM.Guest.B1.Sig.SphincsEnd

  `verify_lean_sphincs` is sound: the meaning of its rows and of its three `sp_layer` calls,
  assembled into leanSPHINCS verification.
-/

module

public import LeanVM.Guest.B1.Sig.SharedSpe
public import LeanVM.Guest.B1.Sig.SphincsDigest
public import LeanVM.Guest.B1.Sig.SphincsLinksAll
public import LeanVM.Guest.B1.Sig.SpLayerLinksAll
import LeanVM.Guest.Value.Tower
import Mathlib.Tactic.IntervalCases

/-!
# `verify_lean_sphincs`, sound

The five words at `signer` are the cells of the claim of the key `P ‖ root` and the message the
hint spells (`sp_claim_sound`). With the pieces of the check's proof (`SpParts`: the digest's index
and FORS leaves, the FORS key, each layer's WOTS+C key and path), the signature the check and its
three calls read verifies that message under that key (`sp_verify`, `verifyBytes_of`): `H_msg`'s row
gives the digest the windows spell (`sp_messageDigest`), and the top path's root is the key's, held
at byte `8` of the digest input's cells `2` and `3` (`sp_root_cells`).

Linked (`verify_lean_sphincs_sound`): the check's statements in `main_loop3` (`sphSeg`) hold as its
commands at the link map's words (`sphincs_fwd_le`), and each layer's call, at the frame map's
valuation of `sp_layer`'s names (`spLayersOf`), satisfies `sp_layer`'s commands
(`spLayersAt_of_framesP`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## A layer's call -/

/-- **Layer `l`'s call** at the valuation `ρ'` of `sp_layer`'s names: its parameters are the call's
arguments, its body holds, it returns the layer's leaf slot. -/
def SpLayerAt (rd : Reader) (ρ : SphName → E) (l : ℕ) (ρ' : LName → E) : Prop :=
  spLayerRef.params.map ρ' = (spLayerArgs l).map (Tm.eval ρ) ∧ Cmd.SatList rd ρ' spLayerRef.body ∧
    spLayerRef.rets.map (Tm.eval ρ') = [ρ (.leaf l 0), ρ (.leaf l 1)]

/-! ## Verification -/

/-- **`verify_lean_sphincs`'s commands and its calls verify the signature they read**, given the
pieces of the check: the digest's index and FORS leaves, the FORS key, each layer's WOTS+C key and
path, the top path ending at the digest input's cells `2` and `3`, where the key's root is. -/
theorem sp_verify (hs : Cmd.SatList rd ρ sphincsRef) {ρl : ℕ → LName → E} {index : ℕ} {indices : List ℕ}
    (hp : SpParts ρ ρl (spHint ρ).pBytes (placedBytes (4 : Fin 8) [spDg2.eval ρ, spDg3.eval ρ]) index
      indices) :
    Sphincs.verifyWithKeccak (spPk (spHint ρ)) (spMsg (spHint ρ)) (spSigOf ρ ρl) = true := by
  rw [sp_root_cells hs] at hp
  have hpl := length_pBytes (spHint ρ)
  have hrl := length_rootBytes (spHint ρ)
  have t : ((spHint ρ).pBytes ++ (spHint ρ).rootBytes).take Sphincs.valueBytes = (spHint ρ).pBytes :=
    List.take_left' hpl
  have d : ((spHint ρ).pBytes ++ (spHint ρ).rootBytes).drop Sphincs.valueBytes = (spHint ρ).rootBytes :=
    List.drop_left' hpl
  have hctr : ∀ l, (spCounterBytes (ρl l)).length = 4 := fun l => by simp [spCounterBytes]
  have hch : ∀ l, (spChainBytes (ρl l)).length = Sphincs.chainCount * Sphincs.valueBytes := fun l => by
    rw [spChainBytes, length_flatMap_range (length_spChainValue _)]
    rfl
  show Id.run (Sphincs.verifyBytes (m := Id) keccakF1600 (spPk (spHint ρ)).bytes.toList
    (spMsg (spHint ρ)).bytes.toList (spSigOf ρ ρl).bytes.toList) = true
  rw [spSigOf_bytes, spSigBytes_eq, spPk_bytes, spMsg_bytes]
  have hlay : ∀ l < 3, ∀ root, Id.run (Sphincs.climb (m := Id) (Sphincs.treeNode (m := Id) keccakF1600
      (spHint ρ).pBytes l (Sphincs.position index l).1) (slotValue (ρ (.leaf l 0)) (ρ (.leaf l 1)))
      (Sphincs.position index l).2 (Sphincs.chunks (spPathBytes ρ l) Sphincs.valueBytes)) = root →
      Id.run (Sphincs.verifyLayer (m := Id) keccakF1600 (spHint ρ).pBytes index l
        (slotValue (ρ (.signed l 0)) (ρ (.signed l 1))) (spLayerBytes ρ ρl l)) = some root :=
    fun l hl root hc => verifyLayer_of keccakF1600 (hctr l) (hch l) (hp.wots l hl) hc
  have h0 : (spLayerBytes ρ ρl 0).length = 4 + Sphincs.chainCount * Sphincs.valueBytes + 5 * Sphincs.valueBytes :=
    length_spLayerBytes ρ ρl 0
  have h1 : (spLayerBytes ρ ρl 1).length = 4 + Sphincs.chainCount * Sphincs.valueBytes + 5 * Sphincs.valueBytes :=
    length_spLayerBytes ρ ρl 1
  have h2 : (spLayerBytes ρ ρl 2).length = 4 + Sphincs.chainCount * Sphincs.valueBytes + 20 * Sphincs.valueBytes :=
    length_spLayerBytes ρ ρl 2
  have hd : Id.run (Sphincs.messageDigest (m := Id) keccakF1600 (spRandBytes ρ)
      (((spHint ρ).pBytes ++ (spHint ρ).rootBytes).take Sphincs.valueBytes)
      (((spHint ρ).pBytes ++ (spHint ρ).rootBytes).drop Sphincs.valueBytes) (spHint ρ).msgBytes) =
      (index, indices) := by
    rw [t, d]
    exact sp_messageDigest hs hp.md
  have hF : Id.run (Sphincs.forsPublicKeyFromSignature (m := Id) keccakF1600
      (((spHint ρ).pBytes ++ (spHint ρ).rootBytes).take Sphincs.valueBytes) (Sphincs.position index 0).1
      (Sphincs.position index 0).2 indices (spForsBytes ρ)) =
      slotValue (ρ (.signed 0 0)) (ρ (.signed 0 1)) := by
    rw [t]
    exact hp.fors
  have l0 : Id.run (Sphincs.verifyLayer (m := Id) keccakF1600
      (((spHint ρ).pBytes ++ (spHint ρ).rootBytes).take Sphincs.valueBytes) index 0
      (slotValue (ρ (.signed 0 0)) (ρ (.signed 0 1))) (spLayerBytes ρ ρl 0)) =
      some (slotValue (ρ (.signed 1 0)) (ρ (.signed 1 1))) := by
    rw [t]
    exact hlay 0 (by omega) _ (hp.low 0 (by omega))
  have l1 : Id.run (Sphincs.verifyLayer (m := Id) keccakF1600
      (((spHint ρ).pBytes ++ (spHint ρ).rootBytes).take Sphincs.valueBytes) index 1
      (slotValue (ρ (.signed 1 0)) (ρ (.signed 1 1))) (spLayerBytes ρ ρl 1)) =
      some (slotValue (ρ (.signed 2 0)) (ρ (.signed 2 1))) := by
    rw [t]
    exact hlay 1 (by omega) _ (hp.low 1 (by omega))
  have l2 : Id.run (Sphincs.verifyLayer (m := Id) keccakF1600
      (((spHint ρ).pBytes ++ (spHint ρ).rootBytes).take Sphincs.valueBytes) index 2
      (slotValue (ρ (.signed 2 0)) (ρ (.signed 2 1))) (spLayerBytes ρ ρl 2)) =
      some (((spHint ρ).pBytes ++ (spHint ρ).rootBytes).drop Sphincs.valueBytes) := by
    rw [t, d]
    exact hlay 2 (by omega) _ hp.top
  exact verifyBytes_of keccakF1600 (by simp [hpl, hrl]) (by simp [length_msgBytes]) (length_spRandBytes ρ)
    (length_spForsBytes ρ) h0 h1 h2 hd hF l0 l1 l2

/-! ## Linked -/

/-- **The three layers' calls**, at the link map's words of `σ`. -/
def SpLayersAt (rd : Reader) (σ : Val) (ρl : ℕ → LName → E) : Prop :=
  ∀ l < 3, SpLayerAt rd (sphMap.rho σ) l (ρl l)

/-- The layers' calls' valuations at a frame map: `sp_layer`'s link map's words of the frame of each
call's arguments and returns. -/
noncomputable def spLayersOf (τ : Val) (V : B1.FrameMap) : ℕ → LName → E :=
  fun l ↦ slMap.rho (V (fn_idx% «sp_layer») ((spLayerArgs l).map (Tm.eval (sphMap.rho τ)))
    ((spLayerRetNames l).map (sphMap.rho τ)))

/-- **The layers' calls hold at a frame map**: under a call relation that unfolds at `V` in a
program whose `sp_layer` is the core function, each layer's call's frame satisfies `sp_layer`'s
commands. -/
theorem spLayersAt_of_framesP {P : Program} {C : CallRel} {V : B1.FrameMap} {σ : Val} {rest : List Stmt}
    {next : Prop} {kret : List E → Prop} (hP : P.find? fn_idx% «sp_layer» = some Fn.«sp_layer».core)
    (hV : B1.UnfoldsVP P rd C V) (hh : Stmt.HoldsList C rd σ (sphSeg ++ rest) next kret) :
    SpLayersAt rd σ (spLayersOf σ V) := fun l hl =>
  sp_layer_frame hP hV (sphincs_calls hh l hl)

/-- **What the pieces of the check's proof conclude**, for the valuations the check meets: whenever
the check's commands hold on a memory image's reader and `main`'s window table, and its three
`sp_layer` calls are valuations of `spLayerRef`, there are an index and FORS leaf indices for which
`SpParts` holds, the key's root being the digest input's cells `2` and `3` at byte `8`
(`sp_root_cells`). -/
def SpPartsOf : Prop :=
  ∀ (rd : Reader) (ρ : SphName → E) (ρl : ℕ → LName → E), Cmd.SatList rd ρ sphincsRef → ImageReader rd →
    ByteBits rd (ρ .bb) → (∀ l < 3, SpLayerAt rd ρ l (ρl l)) →
      ∃ (index : ℕ) (indices : List ℕ),
        SpParts ρ ρl (spHint ρ).pBytes (placedBytes (4 : Fin 8) [spDg2.eval ρ, spDg3.eval ρ]) index indices

/-- **`verify_lean_sphincs(signer, tabs)` is sound**, inline in `main_loop3` as `sphSeg`, given the
pieces of its proof (`SpPartsOf`): the claim at the pointer is the claim of the key and the message
the hint spells, and, on a memory image's reader and main's window table, the signature the check
and its layers' calls read verifies the message under the key. -/
theorem verify_lean_sphincs_sound (hP : SpPartsOf) :
    verify_lean_sphincs_sound_Spec sphSeg sphSigner sphBb fn_idx% «sp_layer» spLayerR SpLayersAt
      (fun τ ρl => spSigOf (sphMap.rho τ) ρl) := by
  intro C rd hC σ rest next kret hb
  obtain ⟨hr, hs, hsig, hbb⟩ := sphincs_fwd_le hC hb
  refine ⟨hr, spPk (spHint (sphMap.rho σ)), spMsg (spHint (sphMap.rho σ)), ?_, fun himg hbyte ρl hl => ?_⟩
  · rw [← hsig]
    exact sp_claim_sound hs
  · obtain ⟨index, indices, hp⟩ := hP rd _ ρl hs himg (by rw [hbb]; exact hbyte) hl
    exact sp_verify hs hp

end
end LeanVM.Guest.B1.Sig
