module

public import X86Bridge.DecodeBytes
public import X86Bridge.FieldGPow
public import Statement.Data.AdviceHints
import all Statement.Data.Bytecode
import all Statement.Data.AdviceHints

/-!
# The deployed guest: `Program::from_bytes` and `Program::from` on its bytes

`GuestOpsOk`: every instruction of `guestProg` has its offsets below `2^32`, by one kernel evaluation over the
guest's blocks (`blocks_ok`); the padding after the code is `SET fp[0] = 0`.

The canonical guest's bytes (`guestBytes`) are `Program::to_bytes` of the deployed guest as `formal/` holds it
(`guestW`): `main`'s frame size `Data.adviceMainFrame`, the `2^19` instructions of `guestProgram` in offset form, and
the compiler's hints `Data.adviceHints`. It is encodable (`guestW_ok`, kernel evaluations over the blocks and the
hints), so `Program::from_bytes` reads it back (`fromBytesW_guest`), and `Program::from` gives `bytecodeWords
guestProgram` as the stacked bytecode and `deployedSeed guestProgram` as the IV, for the binary's `g_pow`
(`gpowM_toBitVec`): `programFrom_guest`.
-/

@[expose] public section

namespace X86Bridge.Decode

open LeanVM LeanVM.Parameters LeanVM.Guest LeanVM.Prover.Exec

/-- `OpOk`, decided. -/
def opOkB : OffsetInstruction → Bool
  | .xor a b c => decide (a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ c < 2 ^ 32)
  | .mul a b c => decide (a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ c < 2 ^ 32)
  | .set o _ _ => decide (o < 2 ^ 32)
  | .deref o1 o2 o3 _ => decide (o1 < 2 ^ 32 ∧ o2 < 2 ^ 32 ∧ o3 < 2 ^ 32)
  | .jump oc od of => decide (oc < 2 ^ 32 ∧ od < 2 ^ 32 ∧ of < 2 ^ 32)
  | .keccak m0 m1 m2 m3 tail b8 cap out _ _ _ =>
    decide (m0 < 2 ^ 32 ∧ m1 < 2 ^ 32 ∧ m2 < 2 ^ 32 ∧ m3 < 2 ^ 32 ∧ tail < 2 ^ 32 ∧ b8 < 2 ^ 32 ∧
      cap < 2 ^ 32 ∧ out < 2 ^ 32)

theorem opOk_of {op : OffsetInstruction} (h : opOkB op = true) : OpOk op := by
  cases op <;> simpa [opOkB, OpOk] using h

theorem blocks_ok : Data.blocks.all (fun b ↦ b.all opOkB) = true := by decide +kernel

/-- **The deployed guest's offsets are `u32`s.** -/
theorem guestOpsOk : GuestOpsOk := by
  intro op hop
  simp only [guestProg, List.mem_map, List.mem_range] at hop
  obtain ⟨i, -, rfl⟩ := hop
  apply opOk_of
  rw [guestCode, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  cases h : Data.blocks.flatten[i]? with
  | none => rfl
  | some op =>
    have hm : op ∈ Data.blocks.flatten := List.mem_of_getElem? h
    obtain ⟨b, hb, hob⟩ := List.mem_flatten.mp hm
    exact List.all_eq_true.mp (List.all_eq_true.mp blocks_ok b hb) op hob

/-! ## The canonical guest's bytes -/

/-- Words below `2^32`, decided. -/
def wordsOkB (ws : List ℕ) : Bool := ws.all (· < 2 ^ 32)

/-- `NameOk`, decided. -/
def nameOkB (s : String) : Bool := decide (s.length < 2 ^ 32) && s.toList.all (·.toNat < 128)

/-- `OpWordsOk`, decided. -/
def opWordsOkB (op : OffsetInstruction) : Bool :=
  wordsOkB (opWords op) &&
    match op with
    | .set _ k0 k1 => decide (k0 < 2 ^ 64 ∧ k1 < 2 ^ 64)
    | _ => true

/-- `HintOk`, decided. -/
def hintOkB (h : HintW) : Bool :=
  wordsOkB (hintWords h).1 &&
    match h with
    | .hint (.allocArm _ _ sizes) => wordsOkB sizes
    | .hint (.witnessStack name _ _) => nameOkB name
    | .hint (.witnessHeap name _ _ _) => nameOkB name
    | .print _ label => nameOkB label
    | _ => true

/-- `GroupsOk`, decided, every pc at least `lo`. -/
def groupsOkB (n : ℕ) : ℕ → List (ℕ × List HintW) → Bool
  | _, [] => true
  | lo, g :: gs =>
    decide (lo ≤ g.1) && decide (g.1 < n) && !g.2.isEmpty && g.2.all hintOkB && groupsOkB n (g.1 + 1) gs

theorem wordsOk_of {ws : List ℕ} (h : wordsOkB ws = true) : WordsOk ws := by
  simpa [wordsOkB, WordsOk] using h

theorem nameOk_of {s : String} (h : nameOkB s = true) : NameOk s := by
  simpa [nameOkB, NameOk] using h

theorem opWordsOk_of {op : OffsetInstruction} (h : opWordsOkB op = true) : OpWordsOk op := by
  simp only [opWordsOkB, Bool.and_eq_true] at h
  refine ⟨wordsOk_of h.1, ?_⟩
  cases op <;> simp_all

theorem hintOk_of {h : HintW} (hh : hintOkB h = true) : HintOk h := by
  simp only [hintOkB, Bool.and_eq_true] at hh
  refine ⟨wordsOk_of hh.1, ?_⟩
  rcases h with ⟨h⟩ | ⟨cell, label⟩
  · cases h <;> simp_all [wordsOk_of, nameOk_of]
  · exact nameOk_of hh.2

theorem groupsOk_of (n : ℕ) : ∀ (lo : ℕ) (G : List (ℕ × List HintW)), groupsOkB n lo G = true →
    GroupsOk n G ∧ ∀ g ∈ G, lo ≤ g.1
  | _, [], _ => ⟨trivial, by simp⟩
  | lo, g :: gs, h => by
    simp only [groupsOkB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨hG, hlo⟩ := groupsOk_of n (g.1 + 1) gs h5
    refine ⟨⟨h2, h3, fun x hx ↦ hintOk_of (h4 x hx), fun g' hg' ↦ hlo g' hg', hG⟩, ?_⟩
    intro g' hg'
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact h1
    · have := hlo g' hg'
      omega

/-- The deployed guest's hints, as the bytes carry them. -/
def guestHintsW : List (ℕ × List HintW) := Data.adviceHints.map fun g ↦ (g.1, g.2.map HintW.hint)

/-- **The deployed guest as `Program::to_bytes` writes it.** -/
def guestW : CompiledW := ⟨Data.adviceMainFrame, guestProg, guestHintsW⟩

/-- **The canonical guest's bytes**: `Program::to_bytes` of the deployed guest. -/
def guestBytes : List UInt8 := toBytesW guestW

theorem blocks_words : Data.blocks.all (fun b ↦ b.all opWordsOkB) = true := by decide +kernel

theorem guestHints_ok : groupsOkB (2 ^ 19) 0 guestHintsW = true := by decide +kernel

theorem guestHints_count : hintCount guestHintsW < 2 ^ 32 := by decide +kernel

theorem guestProg_words : ∀ op ∈ guestProg, OpWordsOk op := by
  intro op hop
  simp only [guestProg, List.mem_map, List.mem_range] at hop
  obtain ⟨i, -, rfl⟩ := hop
  apply opWordsOk_of
  rw [guestCode, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  cases h : Data.blocks.flatten[i]? with
  | none => rfl
  | some op =>
    have hm : op ∈ Data.blocks.flatten := List.mem_of_getElem? h
    obtain ⟨b, hb, hob⟩ := List.mem_flatten.mp hm
    exact List.all_eq_true.mp (List.all_eq_true.mp blocks_words b hb) op hob

theorem guestW_prog : guestW.prog = guestProg := by
  simp only [guestW]

theorem guestW_hints : guestW.hints = guestHintsW := by
  simp only [guestW]

theorem guestW_mainFrame : guestW.mainFrame = Data.adviceMainFrame := by
  simp only [guestW]

/-- **The deployed guest is encodable.** -/
theorem guestW_ok : ProgOk guestW where
  mainFrame := by
    rw [guestW_mainFrame]
    decide +kernel
  size := by
    rw [guestW_prog, guestProg_length]
    decide
  count := by
    rw [guestW_hints]
    exact guestHints_count
  ops := by
    rw [guestW_prog]
    exact guestProg_words
  groups := by
    rw [guestW_prog, guestW_hints, guestProg_length]
    exact (groupsOk_of _ 0 _ guestHints_ok).1

/-- **`Program::from_bytes` reads the canonical bytes back as the deployed guest.** -/
theorem fromBytesW_guest : fromBytesW guestBytes = some guestW := fromBytesW_toBytesW guestW guestW_ok

/-! ## `Program::from` -/

section
variable {hHost : X86.XHost}

/-- **The binary's `g_pow` is `x^e`** in the loaded image. -/
theorem gpowM_toBitVec {m : MachineData} (h : X86.Code.ImageLoaded m) :
    X86.Pilot.GPow.gpowM m = (addressOfIndex (X86.Pilot.GPow.eOf m)).toBitVec := by
  rw [← X86Bridge.Field.gpowM_eq_of_image h]
  rfl

end

/-- **`Program::from_bytes` then `Program::from` on the canonical bytes**: the deployed guest, `main`'s frame size
and hints `formal/`'s advice, its instructions `guestProgram`'s, the stacked bytecode `bytecodeWords guestProgram`,
the IV `deployedSeed guestProgram`, for a `g_pow` that is `x^e` on `u32`s. -/
theorem programFrom_guest {gp : ℕ → BitVec 64} (hg : GPowOk gp) :
    fromBytesW guestBytes = some guestW ∧ guestW.mainFrame = Data.adviceMainFrame ∧
      guestW.hints = guestHintsW ∧
      (∀ i : Fin (2 ^ guestProgram.logSize),
        guestProgram.instructions i = (guestW.prog.getD i.val .padding).toLeanIsaInstruction) ∧
      (bytecodeWords guestProgram).map (·.toBitVec) = stackedW gp guestW.prog ∧
      ivW (stackedW gp guestW.prog) = LeanVM.Node.deployedSeed guestProgram := by
  rw [guestW_prog]
  exact ⟨fromBytesW_guest, guestW_mainFrame, guestW_hints, guestProgram_instructions, stackedW_guest hg guestOpsOk,
    ivW_guest hg guestOpsOk⟩

end X86Bridge.Decode

end
