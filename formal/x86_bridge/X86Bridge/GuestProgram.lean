module

public import X86Bridge.GuestHints
public import X86.Pilot.RHintDecode

/-!
# `Program::from_bytes`: the x86 model reads the canonical guest (H7)

`FvPModel.programR` is the bridge's `Decode.programW` with each instruction kept as its words (`opWords`) and each
hint as its kept words (`GuestHints.hintVOf`): `programR = cvOf <$> programW` on every byte string (`programR_eq`).
Where `Program::from_bytes`' bridge model accepts bytes, so does the x86 model's `compiledOf`, with the same program
kept (`compiledOf_of`); on the canonical guest's bytes (`Decode.fromBytesW_guest`) that is `compiledOf_guest`, the
end statement's hypothesis H7.

What `prove` holds of the guest is then `formal/`'s: `main`'s frame `Data.adviceMainFrame`, `2 ^ 19` instructions,
each its `op_words`, and the hints `Data.adviceHints`, each as `rhOf` (`guestOfC_guest`). An `RHint` the decode
stores means, by `RHint.rhintOf`, the hint `formal/`'s decoder reads (`rhintOf_hintW`).
-/

@[expose] public section

namespace X86Bridge.GuestProgram

open LeanVM.Guest LeanVM.Prover.Exec
open X86 X86.Sym X86.Pilot.FvPModel X86.Pilot.NodeAggModel
open X86Bridge.Decode (HintW CompiledW programW fromBytesW sizeOkW opWords hintW)
open X86Bridge.GuestRead X86Bridge.GuestHints

/-- **The program `prove` keeps of the bridge's**: the instructions' words, the hints' kept words. -/
def cvOf (c : CompiledW) : CompiledV := ⟨c.mainFrame, c.prog.map opWords, c.hints.map gOf⟩

/-- **A hint as the node's model holds it** (`RH`), of the bridge's. -/
def rhOf (h : HintW) : RH := ((hintVOf h).w, (hintVOf h).sizes, (hintVOf h).name)

/-- **`from_bytes`' reads**: the x86 model's are the bridge's, kept. -/
theorem programR_eq : programR = cvOf <$> programW := by
  unfold programR programW
  rw [wordsR_eq, map_bind]
  congr 1
  funext hd
  dsimp only
  rw [opsR_eq, map_bind, bind_map_left]
  congr 1
  funext ops
  rw [hintsR_eq0, map_bind, bind_map_left]
  congr 1

theorem sizeOk_of {n : ℕ} (h : sizeOkW n = true) : n ≠ 0 ∧ n &&& (n - 1) = 0 ∧ n ≤ 2 ^ 30 := by
  simp only [sizeOkW, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨k, hk, rfl⟩ := h
  refine ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k), ?_, Nat.pow_le_pow_right (by decide) (by omega)⟩
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]

/-- **Where the bridge's `from_bytes` accepts bytes, `compiledOf` does**, keeping the program. -/
theorem compiledOf_of {g : List UInt8} {c : CompiledW} (h : fromBytesW g = some c) : compiledOf g = some (cvOf c) := by
  unfold fromBytesW at h
  cases hr : programW.run g with
  | none =>
    rw [hr] at h
    cases h
  | some p =>
    obtain ⟨c', rest⟩ := p
    rw [hr] at h
    cases rest with
    | cons b bs => cases h
    | nil =>
      dsimp only at h
      have hs : sizeOkW c'.prog.length = true := by
        by_cases hs : sizeOkW c'.prog.length = true
        · exact hs
        · rw [ite_eq_right hs] at h
          cases h
      rw [ite_eq_left hs] at h
      have hc := Option.some.inj h
      subst hc
      have hR : programR.run g = some (cvOf c', []) := by
        rw [programR_eq, StateT.run_map, hr]
        rfl
      unfold compiledOf
      rw [hR]
      dsimp only
      have hl : (cvOf c').ops.length = c'.prog.length := List.length_map _
      rw [hl, ite_eq_left (sizeOk_of hs)]

/-- **H7**: `compiledOf` of the canonical guest's bytes is the deployed guest, kept. -/
theorem compiledOf_guest : compiledOf Decode.guestBytes = some (cvOf Decode.guestW) :=
  compiledOf_of Decode.fromBytesW_guest

/-- **The guest as `prove` reads it**, of the bridge's program. -/
theorem guestOfC_cvOf (c : CompiledW) :
    (guestOfC (cvOf c)).mainFrame = c.mainFrame ∧ (guestOfC (cvOf c)).ops = c.prog.map (opOfW ∘ opWords) ∧
      (guestOfC (cvOf c)).hints = c.hints.map fun g => (g.1, g.2.map rhOf) := by
  refine ⟨rfl, List.map_map .., ?_⟩
  simp only [guestOfC, cvOf, List.map_map]
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply, gOf, List.map_map]
  rfl

theorem cvOf_ops_length (c : CompiledW) : (cvOf c).ops.length = c.prog.length := List.length_map _

theorem hints_of {c : CompiledW} {H : List (ℕ × List Hint)} (h : c.hints = H.map fun g => (g.1, g.2.map HintW.hint)) :
    (guestOfC (cvOf c)).hints = H.map fun g => (g.1, g.2.map (rhOf ∘ HintW.hint)) := by
  rw [(guestOfC_cvOf c).2.2, h, List.map_map]
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply, List.map_map]

/-- **The deployed guest as `prove` reads it**: `formal/`'s frame size, its `2 ^ 19` instructions as their words, its
advice hints. -/
theorem guestOfC_guest :
    (guestOfC (cvOf Decode.guestW)).mainFrame = Data.adviceMainFrame ∧
      (guestOfC (cvOf Decode.guestW)).ops = Decode.guestProg.map (opOfW ∘ opWords) ∧
      (guestOfC (cvOf Decode.guestW)).hints = Data.adviceHints.map (fun g => (g.1, g.2.map (rhOf ∘ HintW.hint))) ∧
      (cvOf Decode.guestW).ops.length = 2 ^ 19 := by
  obtain ⟨h1, h2, -⟩ := guestOfC_cvOf Decode.guestW
  rw [Decode.guestW_prog] at h2
  refine ⟨h1, h2, ?_, ?_⟩
  · exact hints_of Decode.guestW_hints
  · have e1 := cvOf_ops_length Decode.guestW
    have e2 : Decode.guestProg.length = 2 ^ 19 := by simp only [Decode.guestProg, List.length_map, List.length_range]
    exact e1.trans ((congrArg List.length Decode.guestW_prog).trans e2)

/-- **An `RHint` the decode stores means `formal/`'s hint**: where `hintW` decodes the record `w` to `h`, the `RHint`
holding `w`'s variant (`Stored`) and its vector (`VecHolds`) means `rhOf h` by `rhintOf`. -/
theorem rhintOf_hintW {d : DataMem} {p : BitVec 64} {w : List ℕ} {g g' : List UInt8} {h : HintW}
    (hr : (hintW w).run g = some (h, g')) (hl : w.length = 10) (hlt : ∀ x ∈ w, x < 2 ^ 32)
    (hs : X86.Pilot.RHint.Stored d p w)
    (hv : X86.Pilot.RHint.VecHolds d p (w.getD 0 0) (X86.Pilot.RHint.vecBytes (w.getD 0 0) (hintVOf h))) :
    X86.Pilot.RHint.rhintOf (X86.Pilot.NodeAggCallees.rhView d p).1 (X86.Pilot.NodeAggCallees.rhView d p).2 =
      rhOf h := by
  have hR : (hintR w).run g = some (hintVOf h, g') := by
    rw [hintR_eq hl hlt, StateT.run_map, hr]
    rfl
  exact X86.Pilot.RHint.decode hR hl hlt hs hv

end X86Bridge.GuestProgram

end
