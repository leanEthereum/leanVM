module

public import ProverAsm.Transcript.X64Tier.Grind.Head
public import ProverAsm.Runtime.Sites.Commit.Grind
public import ProverAsm.Model.Keccak.Contract

/-!
# `grind`'s search, batch by batch

The specification's search (`grindFound`, `findNonceM`) on the state's sponge is the first batch
of `64` nonces, in order, whose `first_nonce` (`firstPassing` on the template `tmplOf` and the
lane `posOf`) finds one, and that nonce (`grindFound_eq`): the model's `grindNonce` on the state
the sponge stands for (`fsOf`), through `grindNonce_eq`, its batches `firstPassing`'s
(`grindBatch_eq`).
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Keccak ProverAsm.Model.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Runtime (findMapBatches_find)

@[expose] public section

/-- The model's state a sponge stands for. -/
def fsOf (s : Sponge) : FsState := ⟨duplexInput s, s.pending.length, s.ground⟩

theorem holds_fsOf {s : Sponge} (h : s.pending.length ≤ 4) : Holds (fsOf s) s :=
  ⟨rfl, rfl, h, rfl⟩

/-- The model's grind template is `tmplOf`, its lane `posOf`. -/
theorem grindBase_fsOf {s : Sponge} (h : s.pending.length ≤ 4) :
    (grindBase keccakF1600 (fsOf s)).state = tmplOf s ∧
      4 * ((grindBase keccakF1600 (fsOf s)).nPending - 1) = posOf s := by
  have hb := holds_absorb keccakF1600 (holds_fsOf h) 0 dsPowNonce
  exact ⟨hb.state, by rw [grindBase, hb.nPending]; rfl⟩

/-- **A batch of the model's grind is `first_nonce`'s**, for a batch below `2^58`. -/
theorem grindBatch_eq {s : Sponge} (h : s.pending.length ≤ 4) (hpos : posOf s < 25) {b : Nat}
    (hb : b * 64 + 64 < 2 ^ 64) :
    ProverAsm.Runtime.grindBatch keccakF1600 (fsOf s) Whir.queryGrindingBits b =
      (firstPassing (tmplOf s) (posOf s) (b * 64).toUInt64 (b * 64 + 64).toUInt64
        (ProverAsm.Statement.TranscriptTier.grindMask Whir.queryGrindingBits)).map UInt64.toNat := by
  obtain ⟨hst, hp⟩ := grindBase_fsOf h
  have hs : (b * 64).toUInt64.toNat = b * 64 := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have he : (b * 64 + 64).toUInt64.toNat = b * 64 + 64 := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  unfold ProverAsm.Runtime.grindBatch
  rw [hst, hp, firstPassing, he, hs, show b * 64 + 64 - b * 64 = 64 by omega,
    ProverAsm.Model.Keccak.Contract.find?_eq_firstWith _ hpos _ 64 _ (by rw [hs]; omega), hs]
  rfl

theorem find?_congr {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self,
      find?_congr fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- **The specification's search, batch by batch**: the first batch whose `first_nonce` finds a
nonce, and that nonce. -/
theorem grindFound_eq {s : Sponge} (h : s.pending.length ≤ 4) :
    grindFound s = (((List.range batches).find? fun b ↦
      batchHits (tmplOf s) (posOf s) (ProverAsm.Statement.TranscriptTier.grindMask Whir.queryGrindingBits) b).bind fun b ↦
        firstPassing (tmplOf s) (posOf s) (b * 64).toUInt64 (b * 64 + 64).toUInt64
          (ProverAsm.Statement.TranscriptTier.grindMask Whir.queryGrindingBits)).map fun x ↦ nonceOf x.toNat := by
  have hpos : posOf s < 25 := by
    unfold posOf
    by_cases h4 : s.pending.length = 4
    · simp [nonced, absorb, h4, rateScalars, duplex]
    · rw [nonced_length (by omega)]; omega
  have hn := grindNonce_eq keccakF1600 (holds_fsOf h) (bits := Whir.queryGrindingBits) (by decide)
  rw [grindFound, ← hn, grindNonce]
  change (findMapBatches (ProverAsm.Runtime.grindBatch keccakF1600 (fsOf s) Whir.queryGrindingBits) 0 batches).map nonceOf = _
  rw [findMapBatches_find]
  have hf : ∀ b ∈ List.range batches, ProverAsm.Runtime.grindBatch keccakF1600 (fsOf s) Whir.queryGrindingBits (0 + b) =
      (firstPassing (tmplOf s) (posOf s) (b * 64).toUInt64 (b * 64 + 64).toUInt64
        (ProverAsm.Statement.TranscriptTier.grindMask Whir.queryGrindingBits)).map UInt64.toNat := fun b hb => by
    rw [Nat.zero_add]
    have := List.mem_range.mp hb
    rw [ProverAsm.Runtime.batches_eq] at this
    exact grindBatch_eq h hpos (by omega)
  rw [find?_congr (fun b hb => by rw [hf b hb, Option.isSome_map])]
  unfold batchHits
  generalize List.range batches = L at hf ⊢
  generalize hF : L.find? _ = F
  cases F with
  | none => rfl
  | some b =>
    simp only [Option.bind_some]
    rw [hf b (List.mem_of_find?_eq_some hF), Option.map_map]
    rfl

end

end ProverAsm.Transcript.X64Tier.Grind
