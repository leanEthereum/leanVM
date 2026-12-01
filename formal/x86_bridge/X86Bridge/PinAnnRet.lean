module

public import X86Bridge.PinProve
public import X86Bridge.PinAnnWit

/-!
# P5: the verifier reads the announcement (`ProvePhases.annRet`)

`readAnnouncedSizes` reads `Witness.announce` and returns the witness's layout and the rate: the eight scalars pass
every check (`witness_sizes` gives the sizes' window and the stack's), and `build_layout` returns the witness's
layout. `formal/`'s `ends_announce` proves the same through `LeanVM.FvEntry.PhasesHonest`, which the bridge cannot
import (its closure holds `Clean`, whose `Operation` clashes with Kraken's).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest LeanVM.Prover

theorem readsTo_bind {α β : Type} {f : α → VerifierProgram β} {a : β} :
    ∀ (P : VerifierProgram α) (xs ys : List E) (b : α), ReadsTo P xs b → ReadsTo (f b) ys a →
      ReadsTo (P.bind f) (xs ++ ys) a
  | .ret a', xs, ys, b, h, h' => by
    cases xs with
    | nil => cases h; exact h'
    | cons x xs => exact absurd h id
  | .read k, xs, ys, b, h, h' => by
    cases xs with
    | nil => exact absurd h id
    | cons x xs => exact readsTo_bind (k x) xs ys b h h'
  | .fail, _, _, _, h, _ => absurd h id
  | .sample _, _, _, _, h, _ => absurd h id
  | .grind _ _, _, _, _, h, _ => absurd h id
  | .commit _ _ _, _, _, _, h, _ => absurd h id
  | .query _ _ _, _, _, _, h, _ => absurd h id

theorem readsTo_readScalars : ∀ (n : ℕ) (xs : List E), xs.length = n →
    ReadsTo (VerifierProgram.readScalars n) xs xs
  | 0, xs, h => by
    cases xs with
    | nil => rfl
    | cons x xs => exact absurd h (by simp)
  | n + 1, xs, h => by
    cases xs with
    | nil => exact absurd h (by simp)
    | cons x xs =>
      have hl : xs.length = n := by simpa using h
      show ReadsTo (VerifierProgram.readScalar.bind fun x =>
        (VerifierProgram.readScalars n).bind fun xs => VerifierProgram.ret (x :: xs)) (x :: xs) (x :: xs)
      refine readsTo_bind (xs := [x]) (ys := xs) VerifierProgram.readScalar x rfl ?_
      have := readsTo_bind (f := fun xs' => VerifierProgram.ret (x :: xs')) (a := x :: xs)
        (VerifierProgram.readScalars n) xs [] xs (readsTo_readScalars n xs hl) rfl
      rwa [List.append_nil] at this

theorem readsTo_require {c : Prop} [Decidable c] (h : c) : ReadsTo (VerifierProgram.require c) [] () := by
  unfold VerifierProgram.require
  split
  · rfl
  · rename_i hn; exact absurd h hn

theorem limb1_eOfNat (n : ℕ) : (eOfNat n).limb 1 = 0 := by simp [eOfNat]

theorem kToNat_eOfNat {n : ℕ} (h : n < 2 ^ 64) : kToNat ((eOfNat n).limb 0) = n := by
  simp only [eOfNat, limb_ofK, Fin.isValue, Fin.val_zero, ↓reduceIte, kToNat, K.ofBits]
  show (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem guest_bytecode_len :
    log2Strict (bytecodeWords guestProgram).length = some (guestProgram.logSize + 4) := by
  have : (bytecodeWords guestProgram).length = 16 * 2 ^ guestProgram.logSize := by
    simp [bytecodeWords, List.length_flatMap]
    ring
  rw [this]
  have h : guestProgram.logSize = 19 := rfl
  rw [h]
  decide

/-- **`readAnnouncedSizes` reads the witness's announcement** and returns its layout and the rate. -/
theorem announce_reads {input : PublicInput} {t : Execution guestProgram} {W : Witness} {ρ : ℕ}
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hw : witness? guestProgram input t = some W) :
    ReadsTo (readAnnouncedSizes (bytecodeWords guestProgram)) (W.announce ρ) (W.layout, ρ) := by
  obtain ⟨r0, r1, r2, r3, r4, r5, hrows, h1, h2, hall, hmin, hmax, hb⟩ := witness_sizes guest_bytecode_len hw
  have hann : W.announce ρ = [eOfNat W.layout.logMemory, eOfNat r0, eOfNat r1, eOfNat r2, eOfNat r3, eOfNat r4,
      eOfNat r5, eOfNat ρ] := by
    simp [Witness.announce, hrows]
  have hr : ∀ r ∈ [r0, r1, r2, r3, r4, r5], r < 2 ^ 64 := fun r hr =>
    lt_of_le_of_lt (hall r (hrows ▸ hr)) (by decide)
  generalize bytecodeWords guestProgram = bc at hb ⊢
  unfold readAnnouncedSizes
  rw [← List.append_nil (W.announce ρ)]
  refine readsTo_bind _ _ [] (W.announce ρ) (readsTo_readScalars _ _ (by simp [hann, tables])) ?_
  rw [hann]
  dsimp only
  have ht6 : tables.length = 6 := rfl
  have hall8 : ([eOfNat W.layout.logMemory, eOfNat r0, eOfNat r1, eOfNat r2, eOfNat r3, eOfNat r4, eOfNat r5,
      eOfNat ρ].all fun value => decide (value.limb 1 = 0)) = true := by
    simp [limb1_eOfNat]
  have hlast : kToNat (([eOfNat W.layout.logMemory, eOfNat r0, eOfNat r1, eOfNat r2, eOfNat r3, eOfNat r4,
      eOfNat r5, eOfNat ρ].getLastD 0).limb 0) = ρ := by
    simpa using kToNat_eOfNat (n := ρ) (by omega)
  have hhead : kToNat (([eOfNat W.layout.logMemory, eOfNat r0, eOfNat r1, eOfNat r2, eOfNat r3, eOfNat r4,
      eOfNat r5, eOfNat ρ].headD 0).limb 0) = W.layout.logMemory := by
    simpa using kToNat_eOfNat (n := W.layout.logMemory) (by omega)
  have htab : (List.map (fun value => kToNat (value.limb 0)) (List.take tables.length (List.drop 1
      [eOfNat W.layout.logMemory, eOfNat r0, eOfNat r1, eOfNat r2, eOfNat r3, eOfNat r4, eOfNat r5,
        eOfNat ρ]))) = W.rows := by
    rw [ht6, hrows]
    have e : ∀ r ∈ [r0, r1, r2, r3, r4, r5], kToNat ((eOfNat r).limb 0) = r := fun r h => kToNat_eOfNat (hr r h)
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.map_cons,
      List.map_nil]
    rw [e r0 (by simp), e r1 (by simp), e r2 (by simp), e r3 (by simp), e r4 (by simp), e r5 (by simp)]
  rw [hhead, htab, hlast]
  refine readsTo_bind _ [] [] () (readsTo_require hall8) ?_
  refine readsTo_bind _ [] [] () (readsTo_require hρ) ?_
  refine readsTo_bind _ [] [] W.layout (by rw [hb]; rfl) ?_
  refine readsTo_bind _ [] [] () (readsTo_require ⟨hmin, hmax⟩) ?_
  rfl

/-- **P5: `ProvePhases.annRet`**. -/
theorem annRet_env {D : X86.Model.LeanVmCore.Prover.Deps} {G : X86.Pilot.NodeAggModel.Guest} (E : Env D G) :
    ReadsTo (readAnnouncedSizes (bytecodeWords guestProgram)) (E.W.announce E.rate) (E.W.layout, E.rate) :=
  announce_reads E.rateOk E.wit

/-- The model's announced scalars, as `formal/`'s `eOfNat`s. -/
theorem announce_vE (logMem : ℕ) (rows : List ℕ) (rate : ℕ) :
    (X86.Pilot.Prove2Model.announce logMem rows rate).map X86Bridge.BatchAD.vE =
      ((logMem :: (List.range 6).map fun t => rows.getD t 0) ++ [rate]).map eOfNat := by
  unfold X86.Pilot.Prove2Model.announce
  rw [List.map_map]
  refine List.map_congr_left fun n _ => ?_
  show X86Bridge.Hash.eOf (X86.Pilot.ADModel.lo (X86.Model.pair 0 (BitVec.ofNat 64 n)))
    (X86.Pilot.ADModel.hi (X86.Model.pair 0 (BitVec.ofNat 64 n))) = _
  rw [X86Bridge.BatchAD.pair_lo, X86Bridge.BatchAD.pair_hi]
  exact X86Bridge.Hash.eOf_nonce n

/-- **P5: `ProvePhases.annV`, from the executor's sizes being the witness's**: the model's memory log-size and six
row counts are `formal/`'s (the facts the executor's correspondence with `formal/`'s run supplies). -/
theorem annV_of {D : X86.Model.LeanVmCore.Prover.Deps} {G : X86.Pilot.NodeAggModel.Guest} (E : Env D G)
    (hlog : E.logMem = E.W.layout.logMemory)
    (hrows : (List.range 6).map (fun t => (D.C.rows E.la).getD t 0) = E.W.rows) :
    (X86.Pilot.Prove2Model.announce E.logMem (D.C.rows E.la) E.rate).map X86Bridge.BatchAD.vE =
      E.W.announce E.rate := by
  rw [announce_vE, hlog, hrows]
  rfl

end X86Bridge.Pin

end
