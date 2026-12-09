/-
  LeanVM.Guest.CoreMode.Fn.verify_sub.Front

  `verify_sub`'s front as its callees see it: the words its runs read from the proof stream, and its
  sponges carried, for the cursors it hands `verify_tables` and `verify_keccak`.
-/

module

public import LeanVM.Guest.Child.Reads
import LeanVM.Guest.B1.Common.Run
public import LeanVM.Guest.B1.VerifySub.SoundFront
public import LeanVM.Guest.CoreMode.Fn.verify_keccak.ResSt
import Clean.Circuit.Explicit

/-!
# `verify_sub`'s front, read

`runsTo_reads`: a run of a program of `n` reads (`Child.Reads`) from a carried sponge reads at most
`n` words (`runId_reads`) and leaves a carried sponge. The front (`B1.VerifySub.vs_front`) runs
the bus's GKR walk and the tables' segment from carried sponges (`front_carried`), so their words are
at most their reads (`reads_gkrPhase`, `reads_tablesSeg`), and with the shift sumcheck's and
`verify_keccak`'s (`vkWords`) they fit the stream (`vk_room`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The words of the bus after its GKR walk: the memory's two, the two finals, the bytecode's
share. -/
def busRestReads : ℕ := 4 + (1 + busBits * Child.roundReads 3 + 1)

end

public section

/-! ## Reads of runs -/

/-- **A typed run of a program of `n` reads takes at most `n` words of the stream.** -/
theorem runId_reads {α : Type} : ∀ {p : VerifierProgram α} {n : ℕ} {Q : α → Prop},
    Child.Reads p n Q → ∀ {s : TypedState} {r : α × TypedState}, runId p s = some r →
      s.stream.length ≤ r.2.stream.length + n := by
  intro p
  induction p with
  | ret a =>
    intro n Q _ s r h
    obtain rfl : (a, s) = r := Option.some.inj h
    exact Nat.le_add_right _ _
  | fail => intro n Q _ s r h; cases h
  | read k ih =>
    intro n Q hp s r h
    simp only [runId, runTyped] at h
    split at h
    next x xs hs _ =>
      have := ih x (hp.2 x) h
      have hn := hp.1
      rw [hs]
      dsimp only at this
      simp only [List.length_cons]
      omega
    next => cases h
  | sample k ih =>
    intro n Q hp s r h
    exact ih (Id.run (squeeze keccakF1600 s.sponge)).1 (hp.2 _)
      (s := { s with sponge := (Id.run (squeeze keccakF1600 s.sponge)).2 }) h
  | grind b k ih =>
    intro n Q hp s r h
    simp only [runId, runTyped] at h
    split at h
    next x xs hs _ =>
      simp only [bind, pure] at h
      split at h
      · have := ih hp.2 h
        have hn := hp.1
        rw [hs]
        dsimp only at this
        simp only [List.length_cons]
        omega
      · cases h
    next => cases h
  | commit ht w row k ih =>
    intro n Q hp s r h
    simp only [runId, runTyped] at h
    split at h
    next x0 x1 xs hs _ =>
      have := ih hp.2 h
      have hn := hp.1
      rw [hs]
      dsimp only at this
      simp only [List.length_cons]
      omega
    next => cases h
  | query i ps k ih =>
    intro n Q hp s r h
    obtain ⟨_, _, _, _, _, rest, rows, -, -, -, h'⟩ :=
      (runTyped_query_eq_some_iff _ _ i ps k s r).mp h
    exact ih rows (hp.2 rows) (s := { s with openings := rest }) h'

/-- **A run reads at most its program's reads**, from a carried sponge, and leaves one carried. -/
theorem runsTo_reads {α : Type} {p : VerifierProgram α} {s s' : Fs} {xs : List E} {a : α} {n : ℕ}
    {Q : α → Prop} (hR : Child.Reads p n Q) (h : RunsTo p s xs a s') {sp : Sponge} (hc : s.Carries sp) :
    xs.length ≤ n ∧ ∃ sp', s'.Carries sp' := by
  obtain ⟨sp', hc', hrun⟩ := h sp hc [] [] []
  have hl := runId_reads hR hrun
  simp only [List.append_nil, List.length_nil, Nat.zero_add] at hl
  exact ⟨hl, sp', hc'⟩

theorem carries_of_runsTo {α : Type} {p : VerifierProgram α} {s s' : Fs} {xs : List E} {a : α}
    (h : RunsTo p s xs a s') {sp : Sponge} (hc : s.Carries sp) : ∃ sp', s'.Carries sp' := by
  obtain ⟨sp', hc', -⟩ := h sp hc [] [] []
  exact ⟨sp', hc'⟩

theorem carries_absorbAll (xs : List E) (t : ℕ) : ∀ {s : Fs} {sp : Sponge}, s.Carries sp →
    ∃ sp', (s.absorbAll xs t).Carries sp' := by
  induction xs with
  | nil => intro s sp h; exact ⟨sp, h⟩
  | cons x xs ih => intro s sp h; exact ih (carries_absorb h x t)

/-- The bus's GKR walk and its count root's check: the walk's reads. -/
theorem reads_gkrPhase (d : ℕ) :
    Child.Reads (Tables.gkrPhase d) (2 + Child.gkrReads d 0) fun _ ↦ True := by
  unfold Tables.gkrPhase
  exact Child.Reads.seq (Child.reads_verifyGkrGrandProducts d)
    (fun _ _ ↦ Child.Reads.seq (Child.Reads.require (n := 0) _) (fun _ _ ↦ trivial) (Nat.zero_le _)) le_rfl

/-- The bus after its GKR walk. -/
theorem reads_busRest (ev : List K → List E → E → VerifierProgram Unit)
    (hev : ∀ w p v, Child.Reads (ev w p v) 0 fun _ ↦ True) (layout : Layout) (weights : List E)
    (beta : E) (point treeValues : List E) :
    Child.Reads (Tables.busRest ev layout weights beta point treeValues) busRestReads fun _ ↦ True := by
  unfold Tables.busRest
  refine Child.Reads.seq (Child.Reads.readN 2) (fun _ _ ↦ Child.Reads.seq Child.Reads.readE (fun _ _ ↦
    Child.Reads.seq Child.Reads.readE (fun _ _ ↦
      Child.Reads.seq (Child.reads_bytecodeShare _ _) (fun r _ ↦ ?_) ?_) ?_) ?_) ?_
  · obtain ⟨share, bytecodePoint, value⟩ := r
    exact Child.Reads.seq (hev _ _ _) (fun _ _ ↦ trivial) (Nat.zero_le _)
  all_goals unfold busRestReads; omega

/-- The table phase on heights of at most `30`. -/
theorem reads_tablePhase' (layout : Layout) (hh : ∀ h ∈ layout.tableLogHeights, h ≤ 30) (bus : BusResult) :
    Child.Reads (tablePhaseClaims layout bus) Child.tableReads fun _ ↦ True := by
  unfold tablePhaseClaims
  exact Child.Reads.seq (Child.Reads.grindP _) (fun _ _ ↦
    Child.Reads.seq Child.Reads.sampleE (fun _ _ ↦ Child.Reads.seq
      (Child.reads_tableSumcheck _ _ _ _ _ _ hh) (fun _ _ ↦ trivial) (by unfold Child.tableReads; omega))
      (by unfold Child.tableReads; omega))
    (by unfold Child.tableReads; omega)

/-- **The tables' segment**: the bus after its GKR walk, the table phase, the public input's
binding. -/
theorem reads_tablesSeg (ev : List K → List E → E → VerifierProgram Unit)
    (hev : ∀ w p v, Child.Reads (ev w p v) 0 fun _ ↦ True) (layout : Layout)
    (hh : ∀ h ∈ layout.tableLogHeights, h ≤ 30) (publicInput : Digest256) (weights : List E) (beta : E)
    (point treeValues : List E) :
    Child.Reads (Tables.tablesSeg ev layout publicInput weights beta point treeValues)
      (busRestReads + Child.tableReads) fun _ ↦ True := by
  unfold Tables.tablesSeg
  refine Child.Reads.seq (reads_busRest ev hev layout weights beta point treeValues) (fun bus _ ↦
    Child.Reads.seq (reads_tablePhase' layout hh bus) (fun _ _ ↦
      Child.Reads.seq ((Child.reads_publicInputPhase layout publicInput).mono le_rfl fun _ _ ↦ trivial)
        (fun _ _ ↦ trivial) (Nat.zero_le _)) (by omega)) (by omega)

/-- **The room**: the front's `14` words, the bus's GKR walk over fewer than `34` levels, the
tables' segment, the shift sumcheck and `verify_keccak`'s layers at `τ ≤ vkTauMax` fit the stream. -/
theorem vk_room {d g t h τ : ℕ} (hd : d < 34) (hg : g ≤ 2 + Child.gkrReads d 0)
    (ht : t ≤ busRestReads + Child.tableReads) (hh : h ≤ Child.shiftReads 30)
    (hτ : τ ≤ CoreMode.Own.verify_keccak.vkTauMax) :
    14 + g + t + h + vkWords τ ≤ 8192 := by
  have h1 := Child.gkrReads_le d (by omega)
  have h2 : vkWords τ ≤ vkWords CoreMode.Own.verify_keccak.vkTauMax := by unfold vkWords; omega
  have h3 : 14 + (2 + Child.gkrReadsBound) + (busRestReads + Child.tableReads) + Child.shiftReads 30 +
      vkWords CoreMode.Own.verify_keccak.vkTauMax ≤ 8192 := by
    decide +kernel
  omega

/-- **The front's sponges are carried**: the bus's GKR walk starts from a state with nothing
waiting, and so does the tables' segment. -/
theorem front_carried {bytecode : List K} {C : CallRel} {rd : Reader} {σ : Val}
    (F : VerifySub.VsFront bytecode C rd σ) : ∃ sp, (⟨F.S2, []⟩ : Fs).Carries sp :=
  ⟨⟨F.S2, [], none⟩, rfl, rfl, rfl⟩

end

end LeanVM.Guest.EndExec
