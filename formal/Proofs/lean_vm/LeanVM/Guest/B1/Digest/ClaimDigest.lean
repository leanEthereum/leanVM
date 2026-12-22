/-
  LeanVM.Guest.B1.Digest.ClaimDigest

  B1 for `claim_list_digest`: a declared claim list's hash.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimChainHash
public import LeanVM.Guest.B1.Digest.ClaimSpecs
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl

/-!
# `claim_list_digest(entries, n_g)`, linked

`(cdRef W)` is `claim_list_digest` of `guests/lean_ethereum.py`: at `n_g = 1` one `KECCAK` of the empty
message; else `list_split` and `claim_list_chain`, the digest the chain's; then `assert_gpow(n_g)`.
Its calls are linked to `list_split`'s and `claim_list_chain`'s relations (`cd_linked`), so its
core relation is `ClaimDigestM W` (`claim_list_digest_iff`), and on a memory image the digest is the
list's `HashR` (`claim_list_digest_sound`, by `claim_list_chain_fwd` and `ClaimChainM.hashR`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {nc : ℕ} {W : ListFns}

/-- The names of `claim_list_digest`. -/
inductive CdName where
  | entries | ng | bigs | groups | rest | c0 | c1 | d0 | d1 | tn
  /-- Cell `j` of the empty message's blocks' states. -/
  | run (j : ℕ)
  deriving DecidableEq

instance : Coded CdName where
  code
    | .entries => 0
    | .ng => 1
    | .bigs => 2
    | .groups => 3
    | .rest => 4
    | .c0 => 5
    | .c1 => 6
    | .d0 => 7
    | .d1 => 8
    | .tn => 9
    | .run j => 10 + j

/-- **`claim_list_digest(entries, n_g)`.** -/
def cdRef (W : ListFns) : Func CdName where
  params := [.entries, .ng]
  body := [.ifNz (.add (.v .ng) (.const (word 1 0)))
      (sponge (fun j => .v (.run j)) [] 0 [.v .d0, .v .d1])
      [.call fn_idx% «list_split» (fun rd => coreProgram.Rel rd fn_idx% «list_split») [.v .ng]
          [.v .bigs, .v .groups, .v .rest],
        .call W.chain (fun rd => coreProgram.Rel rd W.chain)
          [.v .entries, .v .ng, .v .bigs, .v .groups, .v .rest]
          [.v .c0, .v .c1],
        .eq (.v .d0) (.v .c0), .eq (.v .d1) (.v .c1)],
    .load (.v .tn) (.v .ng) 0]
  rets := [.v .d0, .v .d1]

/-- **`claim_list_digest(entries, n_g)`'s meaning**: at `n_g = 1` the hash of the empty message;
else `list_split`'s split and `claim_list_chain`'s relation; `n_g` an address of the memory. -/
def ClaimDigestM (W : ListFns) (rd : Reader) : List E → List E → Prop
  | [e, ng], [d0, d1] => IsInK (ng + 1) ∧ (ng + 1 = 0 → HashR [] [d0, d1]) ∧
      (ng + 1 ≠ 0 → ∃ b g r, coreProgram.Rel rd fn_idx% «list_split» [ng] [b, g, r] ∧
        coreProgram.Rel rd W.chain [e, ng, b, g, r] [d0, d1]) ∧ ∃ t, LoadHolds rd ng 0 t
  | _, _ => False

/-- **`cdRef` is its meaning.** -/
theorem cdRef_sem (rd : Reader) (args rets : List E) :
    (cdRef W).Sem rd args rets ↔ ClaimDigestM W rd args rets := by
  constructor
  · rintro ⟨ρ, rfl, hb, rfl⟩
    simp only [cdRef, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, List.map_cons,
      List.map_nil, Tm.eval, word_one] at hb
    obtain ⟨⟨hK, hz, hnz⟩, htn⟩ := hb
    refine ⟨hK, fun h => ?_, fun h => ?_, _, htn⟩
    · simpa [Tm.eval] using sponge_hashR (rd := rd) (tk := fun j => .v (CdName.run j))
        (msg := []) (out := [.v .d0, .v .d1]) rfl (hz h)
    · obtain ⟨hls, hch, h0, h1⟩ := hnz h
      refine ⟨ρ .bigs, ρ .groups, ρ .rest, hls, ?_⟩
      show coreProgram.Rel rd W.chain _ [ρ .d0, ρ .d1]
      rw [h0, h1]
      exact hch
  · intro hm
    obtain ⟨e, ng, d0, d1, rfl, rfl⟩ : ∃ e ng d0 d1, args = [e, ng] ∧ rets = [d0, d1] := by
      match args, rets, hm with
      | [e, ng], [d0, d1], _ => exact ⟨e, ng, d0, d1, rfl, rfl⟩
    obtain ⟨hK, hz, hnz, tn, htn⟩ := hm
    obtain ⟨f, hf⟩ : ∃ f : ℕ → E, ng + 1 = 0 → ∀ ρ : CdName → E, ρ .d0 = d0 → ρ .d1 = d1 →
        (∀ j, ρ (.run j) = f j) → Cmd.SatList rd ρ (sponge (fun j => .v (.run j)) [] 0 [.v .d0, .v .d1]) := by
      by_cases h : ng + 1 = 0
      · obtain ⟨f, hf⟩ := sponge_of_hashR (rd := rd) (tk := fun j => .v (CdName.run j)) (msg := [])
          (out := [.v .d0, .v .d1]) rfl rfl (hz h)
        exact ⟨f, fun _ ρ h0 h1 hr => hf ρ rfl (by simp [Tm.eval, h0, h1]) fun j => hr j⟩
      · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
    obtain ⟨b, g, r, hbgr⟩ : ∃ b g r, ng + 1 ≠ 0 →
        coreProgram.Rel rd fn_idx% «list_split» [ng] [b, g, r] ∧
          coreProgram.Rel rd W.chain [e, ng, b, g, r] [d0, d1] := by
      by_cases h : ng + 1 = 0
      · exact ⟨0, 0, 0, fun h' => absurd h h'⟩
      · obtain ⟨b, g, r, h1, h2⟩ := hnz h
        exact ⟨b, g, r, fun _ => ⟨h1, h2⟩⟩
    let ρ : CdName → E := fun
      | .entries => e | .ng => ng | .bigs => b | .groups => g | .rest => r | .c0 => d0 | .c1 => d1
      | .d0 => d0 | .d1 => d1 | .tn => tn | .run j => f j
    refine ⟨ρ, rfl, ?_, rfl⟩
    simp only [cdRef, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, List.map_cons,
      List.map_nil, Tm.eval, word_one]
    refine ⟨⟨hK, fun h => hf h ρ rfl rfl fun _ => rfl, fun h => ?_⟩, htn⟩
    obtain ⟨h1, h2⟩ := hbgr h
    exact ⟨h1, h2, rfl, rfl⟩

/-- **`claim_list_digest__L5`'s core function is linked to `cdRef`**, calls included. -/
theorem cd_linked5 : LinkedC Fn.«claim_list_digest__L5».core (cdRef listFns5) = true := by
  decide +kernel

/-- **`claim_list_digest__L3`'s core function is linked to `cdRef`**, calls included. -/
theorem cd_linked3 : LinkedC Fn.«claim_list_digest__L3».core (cdRef listFns3) = true := by
  decide +kernel

/-- **A core function linked to `cdRef W` has `ClaimDigestM W` as its relation.** -/
theorem claimDigest_iff_of_linked {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (h : LinkedC fn (cdRef W) = true) (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd f args rets ↔ ClaimDigestM W rd args rets :=
  (rel_iff_sem hf _ _).trans <|
    (Map.checkC_sem_iff h _ _
      ⟨⟨Cmd.callsOk_of_noCalls _ (by decide +kernel), fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
        trivial, trivial, trivial⟩, trivial, trivial⟩).trans
      (cdRef_sem rd _ _)

/-- **`claim_list_digest`'s core IR is its meaning**, at a compiled size. -/
theorem claim_list_digest_iff (hW : W ∈ listFnsAll) (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd W.digest args rets ↔ ClaimDigestM W rd args rets :=
  forall_listFnsAll (p := fun W => ∀ args rets, coreProgram.Rel rd W.digest args rets ↔ ClaimDigestM W rd args rets)
    (claimDigest_iff_of_linked find% «claim_list_digest__L5» cd_linked5 rd)
    (claimDigest_iff_of_linked find% «claim_list_digest__L3» cd_linked3 rd) W hW args rets

/-- **`claim_list_digest`'s digest is the list's hash**, on a memory image. -/
theorem claim_list_digest_sound : claim_list_digest_sound_Spec := by
  intro W hW rd hm args rets h
  obtain ⟨e, ng, d0, d1, rfl, rfl⟩ : ∃ e ng d0 d1, args = [e, ng] ∧ rets = [d0, d1] := by
    have := (claim_list_digest_iff hW rd args rets).mp h
    match args, rets, this with
    | [e, ng], [d0, d1], _ => exact ⟨e, ng, d0, d1, rfl, rfl⟩
  obtain ⟨-, hz, hnz, -⟩ := (claim_list_digest_iff hW rd _ _).mp h
  by_cases h1 : ng + 1 = 0
  · refine ⟨0, by simp [claimBig], by rw [pow_zero]; exact (e_add_eq_zero_iff.mp h1), [], rfl,
      readsAt_nil _ _, HashR.sound2 (hz h1), by simp⟩
  · obtain ⟨b, g, r, hls, hch⟩ := hnz h1
    obtain ⟨a', ha', b', hb', c', -, -, hsplit⟩ := list_split_sound rd hm _ _ hls
    simp only [List.cons.injEq, and_true] at hsplit
    obtain ⟨rfl, rfl, rfl⟩ := hsplit
    obtain ⟨a, bb, c, hc, -, -, -, hamin, hbmin, hng, cells, hl, hr, hh⟩ :=
      (claim_list_chain_fwd hW hch).hashR hW
    have hb8 : b' < 8 := hb'
    have h1' := hamin a' rfl (by unfold ordG; omega)
    have h2' := hbmin b' rfl (by unfold ordG; omega)
    have hc' : c < 17 := hc
    exact ⟨claimBig * a + claimGroup * bb + c, by simp only [claimBig, claimGroup]; omega, hng, cells, hl,
      hr, HashR.sound2 hh, hh.tops⟩

end
end LeanVM.Guest.B1.Digest
