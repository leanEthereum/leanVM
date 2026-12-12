module

import LeanVM.Ram.Price.Extractor.LinkAsmEntry
public import LeanVM.Ram.Price.Extractor.LinkParts
import LeanVM.Ram.Price.Extractor.LinkTranscriptParts
import LeanVM.Ram.Price.Extractor.LinkPartsDescent
import LeanVM.Ram.Price.Extractor.LinkLift
import LeanVM.Ram.Price.Extractor.LinkAsmUpTo
import LeanVM.Ram.Price.Extractor.LinkAsmCertificates
import LeanVM.Ram.Price.Extractor.LinkAsmDecode
public import LeanVM.Ram.Price.Extractor.LinkAsmSponge
import LeanVM.Ram.Price.Extractor.LinkAsmRunner
import LeanVM.Facts.LayoutBound
public import LeanVM.Protocol.Extraction.AS.Announced
public import LeanVM.Ram.InputBound
import LeanVM.Ram.Price.Extractor.LinkAsmKeccak
import LeanVM.Ram.Price.Extractor.LinkLevels
import LeanVM.Ram.Price.Extractor.LinkAsmHash
import LeanVM.Ram.Price.Extractor.LinkAsmRead

/-!
# Compiled prices: the extractor's total

`extractorFlatD`'s price from the empty dictionary on the input of a proof the verifier accepts,
`N ≤ 2^128` queries and a program within the announced stack `μ`
(**`extractorFlatD_price_le`**):

  `2^34 + 2^33 + 2^32 + 2^30 + C₀ + (cDesc + cStack)·μ·2^μ + 5490000·2^μ +
  (cInp + cRep + cIdx + 51000)·N`,

`C₀` and the `c*` the transcript's and the descent's bounds (`LinkParts`). It assembles the
parts' links (`LinkAsm*.lean`): the input read (`3250`, `1000`, `600` per number of the program,
the queries, the proof), the replay with its bookings, the paths' inputs' index, the bytecode's
words and the seed (`2^19` per instruction), the replay up to the stuck point (`skelOpM`, about
`2^17.3`, per operation; the body's at most `64` commitments and six openings besides,
`dropByteM` a byte of a proof of at most `2^21`) or without the sponge, the decoders (`2^28.3` to
`2^28.9`), the words (`2^21·2^μ`), two `lvC`s, the run (`2^21.4·2^μ`), the execution flattened.
The finish runs only after the sizes' check, so on an admissible shape whose stack is the
announced one (`announced_of_replayXF`), its trace and words of the descent's shape
(`TraceShaped`, `WordsShaped`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Extractor LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Sound LeanVM.Extraction.Fast
open LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct Common
open LeanVM.Ram.Auto.LeanVM.Extraction.AS.Direct

@[expose] public section

/-! ## The shapes the sizes' check admits -/

/-- **The body's operations are small**: its commitments below `64` high with rows of at most
`64` words, its openings of the first roots at at most `256` positions of at most `64` bits. -/
theorem opSmall_skBodyL {bc : List K} {h : List EvP} {lay : LayoutLite} {ρ : ℕ}
    (hd : decSizesL bc h = some (lay, ρ)) : ∀ op ∈ skBodyL lay ρ, OpSmall op := by
  intro op hop
  have hok := layOK_of_decSizesL hd
  cases op with
  | read => trivial
  | sample => trivial
  | grind b => trivial
  | commit h w r =>
    have hs := mem_commitShapes_of_mem hop
    have hh := commitShapes_height_le hd _ hs
    have hw := commitShapes_width_le hd _ hs
    rcases commit_row_skBodyL hop with rfl | rfl
    · exact ⟨hh.le, hok.lanes⟩
    · exact ⟨hh.le, hw⟩
  | query i d c => exact (queryShapes_skBodyL hok).2 _ (mem_queryShapes_of_mem hop)

/-- **The sizes the replay up to the stuck point decodes** are decoded off the proof's first
scalars. -/
theorem upToF_sizes {d : Ram.Dict} {bc : List K} {s : ReplayState}
    {u : (LayoutLite × ℕ) × List EvP × ℕ × List (Digest256 × ℕ × ℕ × ℕ)}
    (hu : upToF d bc s = some u) :
    ∃ h : List EvP, takeScalars (2 + LeanVM.Protocol.Verifier.tables.length) s.proof =
      h.mapM (fun p : EvP ↦ p.1) ∧ decSizesL bc h = some u.1 := by
  unfold upToF at hu
  dsimp only at hu
  split at hu
  · simp at hu
  rename_i b₁ hb₁
  split at hu
  · simp at hu
  rename_i a ha
  have hm := skelReplayUpToD_reads d (2 + LeanVM.Protocol.Verifier.tables.length) [] s hb₁
  refine ⟨_, hm.symm, ?_⟩
  have hu1 : u.1 = a := by
    split at hu
    · split at hu
      · simp at hu
      · simp only [Option.some.injEq] at hu; rw [← hu]
    · split at hu
      · simp at hu
      · simp only [Option.some.injEq] at hu; rw [← hu]
  rw [hu1]
  exact ha

/-- **The stack the replay up to the stuck point decodes is the one the budget reads.** -/
theorem announced_of_upToF {d : Ram.Dict} {prog : LeanIsaProgram} {π : Proof} {s : ReplayState}
    (hs : s.proof = π)
    {u : (LayoutLite × ℕ) × List EvP × ℕ × List (Digest256 × ℕ × ℕ × ℕ)}
    (hu : upToF d (bytecodeWordsF prog) s = some u) :
    CostMachine.announcedStackLog prog π = u.1.1.stackLog := by
  obtain ⟨h, hm, hd⟩ := upToF_sizes hu
  rw [hs] at hm
  exact LeanVM.Extraction.AS.announced_of_reads prog π hm (by rwa [bytecodeWordsF_eq] at hd)

/-- The extractor's replay: the replay up to the stuck point from the seed, or the one without
the sponge. -/
theorem replayXF_cases {d : Ram.Dict} {bc : List K} {pd : Digest256} {π : Proof}
    {u : (LayoutLite × ℕ) × List EvP × ℕ × List (Digest256 × ℕ × ℕ × ℕ)}
    (hu : replayXF d bc pd π = some u) :
    (∃ seed, upToF d bc ⟨⟨seed, [], none⟩, π, []⟩ = some u) ∨ blindF bc π = some u := by
  unfold replayXF at hu
  split at hu
  · exact .inl ⟨_, hu⟩
  · exact .inr hu

/-- **The sizes the replay without the sponge decodes** are decoded off the proof's first
scalars. -/
theorem blindF_sizes {bc : List K} {π : Proof}
    {u : (LayoutLite × ℕ) × List EvP × ℕ × List (Digest256 × ℕ × ℕ × ℕ)}
    (hu : blindF bc π = some u) :
    ∃ h : List EvP, takeScalars (2 + LeanVM.Protocol.Verifier.tables.length) π =
      h.mapM (fun p : EvP ↦ p.1) ∧ decSizesL bc h = some u.1 := by
  unfold blindF at hu
  split at hu
  · simp at hu
  rename_i b₁ hb₁
  split at hu
  · simp at hu
  rename_i a ha
  obtain ⟨b₂, -, rfl⟩ := Option.map_eq_some_iff.mp hu
  exact ⟨b₁.1, (skelBlindD_reads _ _ _ hb₁).symm, ha⟩

/-- **The sizes the extractor's replay decodes** are decoded off the proof's first scalars. -/
theorem replayXF_sizes {d : Ram.Dict} {bc : List K} {pd : Digest256} {π : Proof}
    {u : (LayoutLite × ℕ) × List EvP × ℕ × List (Digest256 × ℕ × ℕ × ℕ)}
    (hu : replayXF d bc pd π = some u) :
    ∃ h : List EvP, takeScalars (2 + LeanVM.Protocol.Verifier.tables.length) π =
      h.mapM (fun p : EvP ↦ p.1) ∧ decSizesL bc h = some u.1 := by
  rcases replayXF_cases hu with ⟨seed, h⟩ | h
  · exact upToF_sizes h
  · exact blindF_sizes h

/-- **The stack the extractor's replay decodes is the one the budget reads.** -/
theorem announced_of_replayXF {d : Ram.Dict} {prog : LeanIsaProgram} {pd : Digest256} {π : Proof}
    {u : (LayoutLite × ℕ) × List EvP × ℕ × List (Digest256 × ℕ × ℕ × ℕ)}
    (hu : replayXF d (bytecodeWordsF prog) pd π = some u) :
    CostMachine.announcedStackLog prog π = u.1.1.stackLog := by
  obtain ⟨h, hm, hd⟩ := replayXF_sizes hu
  exact LeanVM.Extraction.AS.announced_of_reads prog π hm (by rwa [bytecodeWordsF_eq] at hd)

/-- **The extracted execution's memory is below the stack** the proof announces, for the
extractor with lifted rounds. -/
theorem extractFDL_logMemory_lt {d : Ram.Dict} {prog : LeanIsaProgram} {input : PublicInput}
    {qs : List (PermutationQuery KeccakState × KeccakState)} {π : Proof} {t : Execution prog}
    (ht : (extractFDL d prog input qs π).2 = some t) :
    t.logMemorySize < CostMachine.announcedStackLog prog π ∧
      CostMachine.announcedStackLog prog π ≤ 30 := by
  unfold extractFDL at ht
  dsimp only at ht
  split at ht
  · simp at ht
  rename_i u hu
  split at ht
  · simp at ht
  obtain ⟨h, -, hd⟩ := replayXF_sizes hu
  obtain ⟨lm, rows, hb, -, h30⟩ := built_of_decSizesL (lay := u.1.1) (ρ := u.1.2) hd
  rw [announced_of_replayXF hu]
  have hκ := logMemory_lt_stackLog hb
  unfold finishFL at ht
  split_ifs at ht
  dsimp only at ht
  split at ht
  swap
  · simp at ht
  split_ifs at ht
  unfold candidateD at ht
  split_ifs at ht
  dsimp only at ht
  split at ht <;> try (simp at ht; done)
  simp only [Option.some.injEq] at ht
  subst ht
  exact ⟨hκ, h30⟩

/-- The partial replay leaves at most the bytes it was given. -/
theorem skelReplayUpToD_proof_le {d : Ram.Dict} (sk : List Op) (cs : List E) (s : ReplayState) :
    (skelReplayUpToD d sk cs s).2.2.proof.length ≤ s.proof.length :=
  (skelReplayD_spec _ _ _ (skelReplayUpToD_done sk cs s).2).2.2

theorem commitShapes_replicate_read (k : ℕ) : commitShapes (List.replicate k Op.read) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; exact ih

/-- **The replay up to the stuck point**, from a state with no root, of a proof of at most
`2^21` bytes: the sizes' replay and parse, their decoder, the body's skeleton, the body's replay
and parse, the known rounds. -/
theorem upToF_price_le {d : Ram.Dict} {bc : List K} {s : ReplayState} (hd : FwdOK d)
    (hs : SpOK s.sponge) (hr : s.roots = []) (hπ : s.proof.length ≤ 2 ^ 21)
    (hbc : bc.length < 2 ^ 64) :
    upToFC.price d bc s ≤ 439 * bc.length + 29000000000 := by
  have hm : skelOpM = 166658 := sponge_eq.2.2.2.2.2.2.1
  have hc : commitOpM 64 = 222086 := sponge_eq.2.2.2.2.2.2.2
  have hq : queryOpM = 70000000 := rfl
  have hb : dropByteM = 210 := rfl
  have hbb : backByteM = 1400 := rfl
  have hbo : blindOpM = 100000 := rfl
  have hsz : skSizes.length = 8 := rfl
  -- The sizes' replay.
  have hR1 := skelReplayUpToD_price_le hd skSizes [] s hs (by omega)
    (by rw [hr, commitShapes_skSizes]; simp) (by rw [hr]; intro x hx; cases hx)
    (fun op hop ↦ by rw [skSizes, List.mem_replicate] at hop; rw [hop.2]; trivial)
  rw [commitShapes_skSizes, queryShapes_skSizes, hsz] at hR1
  simp only [List.length_nil, Nat.zero_mul, Nat.add_zero] at hR1
  have hl1 := skelReplayUpToD_length_le (d := d) skSizes [] s
  have hdone1 := (skelReplayUpToD_done (d := d) skSizes [] s).1
  have hroots1 := skelReplayUpToD_roots (d := d) skSizes [] s
  have hcs : ∀ n, commitShapes (skSizes.take n) = [] ∧ commitShapes (skSizes.drop n) = [] :=
    fun n ↦ by
      rw [show skSizes = List.replicate 8 Op.read from rfl, List.take_replicate, List.drop_replicate]
      exact ⟨commitShapes_replicate_read _, commitShapes_replicate_read _⟩
  rw [hr, (hcs _).1] at hroots1
  simp only [List.map_nil, List.nil_append, List.map_eq_nil_iff] at hroots1
  have hsp1 := skelReplayUpToD_spOK (d := d) skSizes [] s hs
  rw [upToFC.price_eq]
  generalize hu₁ : skelReplayUpToD d skSizes [] s = u₁ at *
  obtain ⟨e₁, rest₁, s₁⟩ := u₁
  dsimp only at *
  have hrest₁ : rest₁.length + e₁.length = 8 := by
    have := congrArg List.length hdone1
    rw [List.length_append, List.length_take, hsz] at this
    omega
  have hrest₁' : rest₁ = skSizes.drop e₁.length := by
    have h2 := List.take_append_drop e₁.length skSizes
    exact (List.append_cancel_left (h2.trans hdone1)).symm
  have hcr : commitShapes rest₁ = [] := by rw [hrest₁']; exact (hcs _).2
  have hB1 := skelBlindD_price_le rest₁ s₁.proof s₁.roots (by rw [hroots1, hcr]; simp)
  have hp₁ : s₁.proof.length ≤ 2 ^ 21 := by
    have := skelReplayUpToD_proof_le (d := d) skSizes [] s
    rw [hu₁] at this
    exact le_trans this hπ
  have hRep := replicate_le_closed Op.read (n := 2 + LeanVM.Protocol.Verifier.tables.length)
    (by decide)
  have hπd := Nat.mul_le_mul_right dropByteM hπ
  have hrl : rest₁.length * blindOpM ≤ 8 * blindOpM := Nat.mul_le_mul_right _ (by omega)
  have htl : LeanVM.Protocol.Verifier.tables.length = 6 := rfl
  rcases hb1 : skelBlindD rest₁ s₁.proof s₁.roots with _ | ⟨eb₁, pb₁, rb₁⟩
  · dsimp only
    bound_ops
    price_omega
  obtain ⟨hrb₁, hle₁, hpb₁⟩ := skelBlindD_roots hb1
  rw [hroots1, hcr] at hrb₁
  simp only [List.map_nil, List.nil_append, List.map_eq_nil_iff] at hrb₁
  dsimp only at hle₁ hpb₁
  have hApp₁ := append_le eb₁ e₁
  have hDs := decSizesL_price_le bc (e₁ ++ eb₁) hbc (by
    rw [List.length_append, hle₁]; show _ ≤ 8; omega)
  dsimp only
  rcases ha : decSizesL bc (e₁ ++ eb₁) with _ | ⟨lay, ρ⟩
  · dsimp only
    bound_ops
    simp only [loop] at hApp₁
    price_omega
  have hSk := skBodyL_price_le_of ha
  have hsl := skBodyL_length_le_of ha
  have hcm := commitShapes_skBodyL_le_of ha
  have hqs := (queryShapes_skBodyL (layOK_of_decSizesL ha)).1
  have hadm := admissible_of_decSizesL ha
  dsimp only
  cases rest₁ with
  | nil =>
    have hR2 := skelReplayUpToD_price_le hd (skBodyL lay ρ) [] s₁ hsp1 (by omega)
      (by rw [hroots1]; simpa using hcm) (by rw [hroots1]; intro x hx; cases hx)
      (opSmall_skBodyL ha)
    have hp₂ := skelReplayUpToD_proof_le (d := d) (skBodyL lay ρ) [] s₁
    have hl₂ := skelReplayUpToD_length_le (d := d) (skBodyL lay ρ) [] s₁
    have hdone₂ := (skelReplayUpToD_done (d := d) (skBodyL lay ρ) [] s₁).1
    have hroots₂ := skelReplayUpToD_roots (d := d) (skBodyL lay ρ) [] s₁
    rw [hroots1] at hroots₂
    generalize skelReplayUpToD d (skBodyL lay ρ) [] s₁ = u₂ at *
    obtain ⟨e₂, rest₂, s₂⟩ := u₂
    dsimp only at *
    have hB2 := skelBlindD_price_le rest₂ s₂.proof s₂.roots (by
      have h1 := congrArg List.length hroots₂
      have h2 : commitShapes (skBodyL lay ρ) =
          commitShapes ((skBodyL lay ρ).take e₂.length) ++ commitShapes rest₂ := by
        conv_lhs => rw [hdone₂]
        exact commitShapes_append _ _
      simp only [List.length_map, List.map_nil, List.nil_append] at h1
      have h3 := congrArg List.length h2
      simp only [List.length_append] at h3
      omega)
    have hKn := bodyKnownS_price_le (skLen := (skBodyL lay ρ).length) (n := e₂.length) hadm
      (by omega) (by omega)
    have hL1 := length_le (skBodyL lay ρ) (by omega)
    have hL2 := length_le e₂ (by omega)
    have hlr₂ : rest₂.length ≤ 2 ^ 15 := by
      have := congrArg List.length hdone₂
      rw [List.length_append] at this
      omega
    have e1 := Nat.mul_le_mul_right skelOpM hsl
    have e2 := Nat.mul_le_mul_right (commitOpM 64) hcm
    have e3 := Nat.mul_le_mul_right queryOpM hqs
    have e4 : (queryShapes (skBodyL lay ρ)).length * s₁.proof.length * backByteM ≤
        6 * 2 ^ 21 * backByteM := Nat.mul_le_mul_right _ (Nat.mul_le_mul hqs hp₁)
    have e5 := Nat.mul_le_mul_right dropByteM hp₁
    have e6 : rest₂.length * blindOpM ≤ 2 ^ 15 * blindOpM := Nat.mul_le_mul_right _ hlr₂
    have hl₂' : e₂.length ≤ 2 ^ 15 := le_trans hl₂ hsl
    simp only [List.length_nil, Nat.zero_mul, Nat.add_zero] at hR2
    simp only [loop] at hL1 hL2 hApp₁
    rcases hb2 : skelBlindD rest₂ s₂.proof s₂.roots with _ | ⟨eb₂, pb₂, rb₂⟩
    · dsimp only
      bound_ops
      price_omega
    · have hApp₂ := append_le eb₂ e₂
      simp only [loop] at hApp₂
      dsimp only
      bound_ops
      price_omega
  | cons op rest =>
    have hB := skelBlindD_price_le (skBodyL lay ρ) pb₁ rb₁ (by rw [hrb₁]; simpa using hcm)
    have e6 : (skBodyL lay ρ).length * blindOpM ≤ 2 ^ 15 * blindOpM := Nat.mul_le_mul_right _ hsl
    simp only [loop] at hApp₁
    rcases hb2 : skelBlindD (skBodyL lay ρ) pb₁ rb₁ with _ | ⟨eb₂, pb₂, rb₂⟩
    · dsimp only
      bound_ops
      price_omega
    · dsimp only
      bound_ops
      price_omega

/-- **The replay up to the stuck point's roots and known rounds**: from a state with no root, the
roots are the body's commitments, the known rounds below `2^64`. -/
theorem upToF_facts {d : Ram.Dict} {bc : List K} {s : ReplayState} (hr : s.roots = [])
    {u : (LayoutLite × ℕ) × List EvP × ℕ × List (Digest256 × ℕ × ℕ × ℕ)}
    (hu : upToF d bc s = some u) :
    u.2.2.2.map rootShape = commitShapes (skBodyL u.1.1 u.1.2) ∧ u.2.2.1 < 2 ^ 64 := by
  have hcs : ∀ n, commitShapes (skSizes.take n) = [] ∧ commitShapes (skSizes.drop n) = [] :=
    fun n ↦ by
      rw [show skSizes = List.replicate 8 Op.read from rfl, List.take_replicate, List.drop_replicate]
      exact ⟨commitShapes_replicate_read _, commitShapes_replicate_read _⟩
  have hroots1 := skelReplayUpToD_roots (d := d) skSizes [] s
  rw [hr, (hcs _).1] at hroots1
  simp only [List.map_nil, List.nil_append, List.map_eq_nil_iff] at hroots1
  have hdone1 := (skelReplayUpToD_done (d := d) skSizes [] s).1
  unfold upToF at hu
  generalize skelReplayUpToD d skSizes [] s = u₁ at *
  obtain ⟨e₁, rest₁, s₁⟩ := u₁
  dsimp only at *
  have hrest₁' : rest₁ = skSizes.drop e₁.length := by
    have h2 := List.take_append_drop e₁.length skSizes
    exact (List.append_cancel_left (h2.trans hdone1)).symm
  have hcr : commitShapes rest₁ = [] := by rw [hrest₁']; exact (hcs _).2
  split at hu
  · simp at hu
  rename_i b₁ hb₁
  obtain ⟨hrb₁, -, -⟩ := skelBlindD_roots hb₁
  rw [hroots1, hcr] at hrb₁
  simp only [List.map_nil, List.nil_append, List.map_eq_nil_iff] at hrb₁
  split at hu
  · simp at hu
  rename_i a ha
  have hsl := skBodyL_length_le_of ha
  split at hu
  · have hroots₂ := skelReplayUpToD_roots (d := d) (skBodyL a.1 a.2) [] s₁
    have hdone₂ := (skelReplayUpToD_done (d := d) (skBodyL a.1 a.2) [] s₁).1
    have hl₂ := skelReplayUpToD_length_le (d := d) (skBodyL a.1 a.2) [] s₁
    rw [hroots1] at hroots₂
    generalize skelReplayUpToD d (skBodyL a.1 a.2) [] s₁ = u₂ at *
    obtain ⟨e₂, rest₂, s₂⟩ := u₂
    dsimp only at *
    split at hu
    · simp at hu
    rename_i b₂ hb₂
    obtain ⟨hrb₂, -, -⟩ := skelBlindD_roots hb₂
    simp only [Option.some.injEq] at hu
    subst hu
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [hrb₂, hroots₂]
      simp only [List.map_nil, List.nil_append]
      rw [← commitShapes_append, ← hdone₂]
    · dsimp only
      have h1 := bodyKnownS_eq a.1 a.2 e₂.length
      have h2 := bodyKnownL_le a.1 a.2 e₂.length
      omega
  · split at hu
    · simp at hu
    rename_i b₂ hb₂
    obtain ⟨hrb₂, -, -⟩ := skelBlindD_roots hb₂
    simp only [Option.some.injEq] at hu
    subst hu
    refine ⟨?_, by dsimp only; omega⟩
    dsimp only
    rw [hrb₂, hrb₁]
    simp

/-! ## The input's parts -/

/-- `N` queries: `51` numbers each. -/
theorem length_flatMap_queries (qs : List (PermutationQuery KeccakState × KeccakState)) :
    (qs.flatMap CostMachine.encode).length = 51 * qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons, List.length_append, len_query, ih, List.length_cons]
    ring

/-- **The replay without the sponge's roots**: the body's commitments, no round known. -/
theorem blindF_facts {bc : List K} {π : Proof}
    {u : (LayoutLite × ℕ) × List EvP × ℕ × List (Digest256 × ℕ × ℕ × ℕ)}
    (hu : blindF bc π = some u) :
    u.2.2.2.map rootShape = commitShapes (skBodyL u.1.1 u.1.2) ∧ u.2.2.1 < 2 ^ 64 := by
  unfold blindF at hu
  split at hu
  · simp at hu
  rename_i b₁ hb₁
  split at hu
  · simp at hu
  rename_i a ha
  obtain ⟨b₂, hb₂, rfl⟩ := Option.map_eq_some_iff.mp hu
  obtain ⟨h1, -, -⟩ := skelBlindD_roots hb₁
  obtain ⟨h2, -, -⟩ := skelBlindD_roots hb₂
  rw [commitShapes_skSizes] at h1
  simp only [List.map_nil, List.append_nil] at h1
  refine ⟨?_, by simp⟩
  simp only [h2, h1, List.nil_append]

/-- **The extractor's replay's roots and known rounds.** -/
theorem replayXF_facts {d : Ram.Dict} {bc : List K} {pd : Digest256} {π : Proof}
    {u : (LayoutLite × ℕ) × List EvP × ℕ × List (Digest256 × ℕ × ℕ × ℕ)}
    (hu : replayXF d bc pd π = some u) :
    u.2.2.2.map rootShape = commitShapes (skBodyL u.1.1 u.1.2) ∧ u.2.2.1 < 2 ^ 64 := by
  rcases replayXF_cases hu with ⟨seed, h⟩ | h
  · exact upToF_facts rfl h
  · exact blindF_facts h

/-- **The replay without the sponge**: the sizes' parse and decoder, the body's skeleton and
parse. -/
theorem blindF_price_le {bc : List K} (π : Proof) (hbc : bc.length < 2 ^ 64) :
    blindFC.price bc π ≤ 439 * bc.length + 4200000000 := by
  have hbo : blindOpM = 100000 := rfl
  have hsz : skSizes.length = 8 := rfl
  have htl : LeanVM.Protocol.Verifier.tables.length = 6 := rfl
  have hRep := replicate_le_closed Op.read (n := 2 + LeanVM.Protocol.Verifier.tables.length)
    (by decide)
  have hB1 := skelBlindD_price_le skSizes π [] (by rw [commitShapes_skSizes]; simp)
  rw [hsz] at hB1
  have := op_le_word (o := .add) (a := 2) (b := LeanVM.Protocol.Verifier.tables.length)
    (by decide) (by decide)
  rw [blindFC.price_eq]
  rcases hb1 : skelBlindD skSizes π [] with _ | ⟨eb₁, pb₁, rb₁⟩
  · dsimp only
    price_omega
  obtain ⟨hrb₁, hle₁, -⟩ := skelBlindD_roots hb1
  rw [commitShapes_skSizes] at hrb₁
  simp only [List.map_nil, List.append_nil, List.map_eq_nil_iff] at hrb₁
  dsimp only at hle₁
  have hDs := decSizesL_price_le bc eb₁ hbc (by rw [hle₁, hsz]; decide)
  dsimp only
  rcases ha : decSizesL bc eb₁ with _ | ⟨lay, ρ⟩
  · dsimp only
    price_omega
  have hSk := skBodyL_price_le_of ha
  have hsl := skBodyL_length_le_of ha
  have hcm := commitShapes_skBodyL_le_of ha
  have hB := skelBlindD_price_le (skBodyL lay ρ) pb₁ rb₁ (by rw [hrb₁]; simpa using hcm)
  have e6 : (skBodyL lay ρ).length * blindOpM ≤ 2 ^ 15 * blindOpM := Nat.mul_le_mul_right _ hsl
  have hm := optionMap_le (fun b₂ ↦ ((lay, ρ), b₂.1, 0, b₂.2.2))
    (fun b₂ ↦ blindFC.lam0.price (lay, ρ) b₂ + capture 1) (c := 300)
    (skelBlindD (skBodyL lay ρ) pb₁ rb₁) fun b₂ ↦ by
      rw [blindFC.lam0.price_eq]; price_omega
  dsimp only
  price_omega

open LeanVM.Protocol.Whir.Fast in
/-! ## The finish -/

/-- **The finish with the first `kn` rounds known**: the transcript's index, the words, the descent
(`LinkParts.desc`), the stack and the run, each within its bound. -/
theorem finishFL_price_le {cInp cInp₀ cRep cRep₀ cIdx cIdx₀ cDesc cDesc₀ cStack cStack₀ cTables : ℕ}
    (P : LinkParts cInp cInp₀ cRep cRep₀ cIdx cIdx₀ cDesc cDesc₀ cStack cStack₀ cTables)
    {cLv cCap cW cW₀ cRun cRun₀ : ℕ} (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (hN : qs.length ≤ 2 ^ 128)
    {kn : ℕ} (hkn : kn < 2 ^ 64) (lay : LayoutLite) (ρ : ℕ) (tr : Whir.Sound.WhirTrace)
    (roots : List (Digest256 × ℕ × ℕ × ℕ))
    (hadm : LeanVM.Parameters.Whir.Admissible lay.stackLog ρ)
    (hts : TraceShaped lay.stackLog ρ tr 0)
    (hws : WordsShaped lay.stackLog ρ
      (wordsGoD (preIndexD (capOf roots) (replayedD qs).2 (indexedD qs)) lay.stackLog ρ 0
        roots))
    (hLv : LeanVM.Ram.Auto.LeanVM.Ram.Extractor.lvCC.c0.price lay.stackLog ρ 0 ≤ cLv)
    (hCap : LeanVM.Ram.Auto.LeanVM.Extraction.AS.capOf.c0.price roots ≤ cCap)
    (hL : capOf roots ≤ 512)
    (hW : wordsGoDC.price (preIndexD (capOf roots) (replayedD qs).2 (indexedD qs))
      lay.stackLog ρ 0 roots ≤ 2 ^ lay.stackLog * cW + cW₀)
    (hRun : ∀ q, candidateDC.price (preIndexD (capOf roots) (replayedD qs).2 (indexedD qs))
      KConsts.std prog input lay q ≤ 2 ^ lay.stackLog * cRun + cRun₀) :
    finishFLC.price prog input Prover.hatTable Whir.Fast.derivConsts KConsts.std
        (indexedD qs) (replayedD qs).2 kn lay ρ tr roots ≤
      2 * cLv + cCap + cIdx * qs.length + cIdx₀ + 2 ^ lay.stackLog * cW + cW₀ +
        cDesc * lay.stackLog * 2 ^ lay.stackLog + cDesc₀ +
        cStack * lay.stackLog * 2 ^ lay.stackLog + cStack₀ + 2 ^ lay.stackLog * cRun + cRun₀ +
        2000 := by
  have hl64 : (Whir.Sound.lvC lay.stackLog ρ 0).1 + (Whir.Sound.lvC lay.stackLog ρ 0).2.1 < 64 := by
    have := (lvC_small hadm 0).2.1; omega
  have hadm' := hadm
  obtain ⟨h16, h30, hr1, hr4⟩ := hadm
  have hI := P.index qs (capOf roots) hN hL
  have hlb : EndToEnd.laneBits = 6 := rfl
  unfold LeanVM.Parameters.Whir.minLogStack at h16
  unfold LeanVM.Parameters.Whir.maxLogStack at h30
  generalize hs : (Whir.Sound.lvC lay.stackLog ρ 0).1 + (Whir.Sound.lvC lay.stackLog ρ 0).2.1 = s
    at hl64
  have hps : 2 ^ s < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hl64
  have hpm : 2 ^ (lay.stackLog - EndToEnd.laneBits) < 2 ^ 64 :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have o1 := op_lt_le_word (a := lay.stackLog) (b := EndToEnd.laneBits) (by omega)
  have o2 := op_le_word (o := .truncatedSubtract) (a := lay.stackLog) (b := EndToEnd.laneBits)
    (by omega) (by omega)
  have o3 := op_shl_one_le_word (k := lay.stackLog - EndToEnd.laneBits) (by omega)
  have o4 := op_le_word (o := .add) (a := (Whir.Sound.lvC lay.stackLog ρ 0).1)
    (b := (Whir.Sound.lvC lay.stackLog ρ 0).2.1) (by omega) (by omega)
  have o5 := op_shl_one_le_word hl64
  have o6 := op_lt_le_word (a := 2 ^ s) hpm
  have hD := P.desc lay.stackLog ρ
    (wordsGoD (preIndexD (capOf roots) (replayedD qs).2 (indexedD qs)) lay.stackLog ρ 0
      roots) kn tr hkn hadm' hts hws
  rw [finishFLC.price_eq]
  simp only [hs]
  rcases hT : Whir.Fast.descTraceFL (Whir.Fast.erasureDecWith Prover.hatTable Whir.Fast.derivConsts)
    Prover.hatTable lay.stackLog ρ
    (wordsGoD (preIndexD (capOf roots) (replayedD qs).2 (indexedD qs)) lay.stackLog ρ 0
      roots) kn tr 0 with _ | ⟨k, v⟩
  · simp only []
    split_ifs <;> price_omega
  · have hS := P.stack lay.stackLog ρ v hadm'
    have hR := hRun (Whir.Sound.stackA lay.stackLog v)
    have := descTraceFL_fst hadm' _ _ _ _ tr kn 0 (k, v) (shaped_of_traceShaped tr 0 hts) hT
    have o7 := op_le_word (o := .equal) (a := k) (b := EndToEnd.laneBits) (by simp at this; omega)
      (by omega)
    simp only []
    split_ifs <;> price_omega

/-- **The finish on the extractor's path**: after the extractor's replay and the body's
decoder. -/
theorem finishFL_price_le_path {cInp cInp₀ cRep cRep₀ cIdx cIdx₀ cDesc cDesc₀ cStack cStack₀ cTables : ℕ}
    (P : LinkParts cInp cInp₀ cRep cRep₀ cIdx cIdx₀ cDesc cDesc₀ cStack cStack₀ cTables)
    (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (hN : qs.length ≤ 2 ^ 128)
    (π : Proof) (pd : Digest256)
    (u : (LayoutLite × ℕ) × List EvP × ℕ × List (Digest256 × ℕ × ℕ × ℕ))
    (tr : Whir.Sound.WhirTrace)
    (hu : replayXF (indexedD qs) (bytecodeWordsF prog) pd π = some u)
    (ht : decBodyL u.1.1 u.1.2 u.2.1 = some tr) :
    finishFLC.price prog input Prover.hatTable Whir.Fast.derivConsts KConsts.std
        (indexedD qs) (replayedD qs).2 u.2.2.1 u.1.1 u.1.2 tr u.2.2.2 ≤
      cIdx * qs.length + cIdx₀ + cDesc * u.1.1.stackLog * 2 ^ u.1.1.stackLog + cDesc₀ +
        cStack * u.1.1.stackLog * 2 ^ u.1.1.stackLog + cStack₀ +
        2 ^ u.1.1.stackLog * 4892152 + 1291317 := by
  obtain ⟨h, -, hd⟩ := replayXF_sizes hu
  obtain ⟨hroots, hkn⟩ := replayXF_facts hu
  have hd' : decSizesL (bytecodeWordsF prog) h = some (u.1.1, u.1.2) := hd
  have hadm := admissible_of_decSizesL hd'
  obtain ⟨h16, h30, hr1, hr4⟩ := hadm
  have hL := capOf_body_le hd' hroots
  have hk := ((keeps_indexedD qs).mono (ts' := tagPre :: tagInp :: tagFwd :: replayTags)
    (by simp)).trans ((keeps_preIndexD (capOf u.2.2.2) (replayedD qs).2 (indexedD qs)).mono
      (by simp))
  have hW := wordsGoD_total_le (fun dg len ↦ P.preimage qs _ dg len hN hL) hd' hroots
  have h := finishFL_price_le P (cLv := 300000) (cCap := 22838) (cW := 2 ^ 21) (cW₀ := 0)
    (cRun := 2795000) (cRun₀ := 666479) prog input qs hN hkn u.1.1 u.1.2 tr u.2.2.2
    ⟨h16, h30, hr1, hr4⟩ (decBodyL_shaped hd' ht)
    (wordsGoD_shaped hd' hroots _) (lvC_price_le ⟨h16, h30⟩ ⟨hr1, hr4⟩ (by omega))
    (capOf_total_le hd' hroots) hL (by rw [Nat.mul_comm]; simpa using hW)
    (fun q ↦ candidateD_price_le_of_decSizesL hd'
      (hk.fresh (by decide) (by decide) (fresh_empty tagMem))
      (hk.fresh (by decide) (by decide) (fresh_empty tagCode)) input q)
  omega

/-! ## The extractor -/

/-- **The extractor's price from its parts'**: the tables, the replay, the inputs' index, the
bytecode's words, the seed, the replay up to the stuck point or without the sponge, the body's
decoder, the finish, each within its bound wherever it runs. -/
theorem extractFDL_price_le_of (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (π : Proof)
    {cTab cRep cInp cBc cSeed cUp cDb cFin : ℕ}
    (hTab : hatTableC.price + derivConstsC.price ≤ cTab)
    (hRep : replayInitD.c0.price Ram.Dict.empty +
      replayF0D.c0.price qs (replayInitD Ram.Dict.empty).1 (replayInitD Ram.Dict.empty).2 ≤ cRep)
    (hInp : inpIndexDC.price (replayedD qs).2 (replayedD qs).1 ≤ cInp)
    (hBc : bytecodeWordsFC.price prog ≤ cBc)
    (hSeed : seedPDC.price (indexedD qs) (bytecodeWordsF prog) (LeanVM.publicInputDigest input) ≤
      cSeed)
    (hUp : ∀ seed, upToFC.price (indexedD qs) (bytecodeWordsF prog)
      ⟨⟨seed, [], none⟩, π, []⟩ ≤ cUp)
    (hBl : blindFC.price (bytecodeWordsF prog) π ≤ cUp)
    (hDb : ∀ u, replayXF (indexedD qs) (bytecodeWordsF prog) (LeanVM.publicInputDigest input) π =
      some u → decBodyLC.price u.1.1 u.1.2 u.2.1 ≤ cDb)
    (hFin : ∀ u tr, replayXF (indexedD qs) (bytecodeWordsF prog)
      (LeanVM.publicInputDigest input) π = some u → decBodyL u.1.1 u.1.2 u.2.1 = some tr →
      finishFLC.price prog input Prover.hatTable Whir.Fast.derivConsts KConsts.std
        (indexedD qs) (replayedD qs).2 u.2.2.1 u.1.1 u.1.2 tr u.2.2.2 ≤ cFin) :
    extractFDLC.price Ram.Dict.empty prog input qs π ≤
      cTab + cRep + cInp + cBc + cSeed + cUp + cDb + cFin + 420000 := by
  have hRC : LeanVM.Ram.Auto.LeanVM.Parameters.keccakRC.c0.price ≤ 1000 := by
    rw [LeanVM.Ram.Auto.LeanVM.Parameters.keccakRC.c0.price_eq]; decide
  have := piTable_price_le
  have := rhoTable_price_le
  have hFR := finRangeFrom_le (n := 13) (by decide) 13 0 rfl
  have hFR17 := finRangeFrom_le (n := 17) (by decide) 17 0 rfl
  have hPub := publicInputDigest_price_le input
  unfold indexedD at hSeed hUp hDb hFin
  have hRX : replayXFC.price (inpIndexD (replayedD qs).2 (replayedD qs).1) (bytecodeWordsF prog)
      (LeanVM.publicInputDigest input) π ≤ cSeed + cUp + 500 := by
    rw [replayXFC.price_eq]
    rcases seedPD (inpIndexD (replayedD qs).2 (replayedD qs).1) (bytecodeWordsF prog)
      (LeanVM.publicInputDigest input) with _ | seed
    · dsimp only
      price_omega
    · have := hUp seed
      dsimp only
      price_omega
  simp only [loop] at hFR hFR17
  rw [extractFDLC.price_eq]
  dsimp only
  rw [show replayF0D qs (replayInitD Ram.Dict.empty).1 (replayInitD Ram.Dict.empty).2 =
    replayedD qs from rfl]
  rcases hu : replayXF (inpIndexD (replayedD qs).2 (replayedD qs).1) (bytecodeWordsF prog)
    (LeanVM.publicInputDigest input) π with _ | u
  · simp only []
    price_omega
  dsimp only
  have h2 := hDb u hu
  rcases ht : decBodyL u.1.1 u.1.2 u.2.1 with _ | tr
  · simp only []
    price_omega
  dsimp only
  have h3 := hFin u tr hu ht
  price_omega

/-! ## The total -/

/-- `2^μ` within `μ·2^μ`. -/
theorem pow_le_mul (μ : ℕ) : 2 ^ μ ≤ μ * 2 ^ μ + 1 := by
  rcases μ with _ | μ
  · simp
  · exact Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ (by positivity))

/-- **The compiled extractor's price**: from the empty dictionary, on the input of an accepted
proof (`Accepts`) and a transcript of `N ≤ 2^128` permutation queries, at most
`2^34 + 2^33 + 2^32 + 2^30 + C₀ + (cDesc + cStack)·μ·2^μ + 5490000·2^μ + (cInp + cRep + cIdx +
51000)·N`, `μ` the announced
stack,
`C₀` the transcript's and the descent's constants (`LinkParts`), for a program within the
stack. -/
theorem extractorFlatD_price_le {cInp cInp₀ cRep cRep₀ cIdx cIdx₀ cDesc cDesc₀ cStack cStack₀ cTables : ℕ}
    (P : LinkParts cInp cInp₀ cRep cRep₀ cIdx cIdx₀ cDesc cDesc₀ cStack cStack₀ cTables)
    (prog : LeanIsaProgram) (input : PublicInput) (T : OracleQueryLog) (π : Proof)
    (hacc : Accepts prog input π) (hN : (permutationQueriesVcv T).length ≤ 2 ^ 128)
    (hℓ : prog.logSize ≤ CostMachine.announcedStackLog prog π) :
    extractorFlatDC.price Ram.Dict.empty
        (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).toArray ≤
      2 ^ 34 + 2 ^ 33 + 2 ^ 32 + 2 ^ 30 + (cInp₀ + cRep₀ + cIdx₀ + cDesc₀ + cStack₀ + cTables) +
        (cDesc + cStack) * CostMachine.announcedStackLog prog π *
          2 ^ CostMachine.announcedStackLog prog π + 5490000 * 2 ^ CostMachine.announcedStackLog prog π +
        (cInp + cRep + cIdx + 51000) * (permutationQueriesVcv T).length := by
  set μ := CostMachine.announcedStackLog prog π with hμdef
  have hlen := LeanVM.Ram.extractorInput_length_le_of_accepts T hacc
  have hA :
      (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv prog input T π).length < 2 ^ 190 := by
    unfold LeanVM.Ram.inputBound at hlen
    omega
  have hprog := LeanVM.Ram.encode_program_length_le prog
  have hproof := LeanVM.Ram.encode_proof_length_le queryPermutation hacc
  have hπ := LeanVM.Ram.proof_length_of_accepts queryPermutation hacc
  have hq := length_flatMap_queries (permutationQueriesVcv T)
  have hpℓ := Nat.pow_le_pow_right (show 0 < 2 by omega) hℓ
  have hvI := vals_indexedD (permutationQueriesVcv T)
  have hfwd : FwdOK (indexedD (permutationQueriesVcv T)) := hvI.fwd
  have hm188 : 2 + LeanVM.Protocol.KeccakHash.rate * (permutationQueriesVcv T).length < 2 ^ 188 := by
    simp only [show LeanVM.Protocol.KeccakHash.rate = 136 from rfl]; omega
  have hbcl := bytecodeWordsF_length prog
  have hℓ30 := prog.logSize_le
  unfold maxLogBytecode at hℓ30
  have hbc64 : (bytecodeWordsF prog).length < 2 ^ 64 := by
    rw [hbcl]
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) hℓ30
    omega
  have hX := extractFDL_price_le_of prog input (permutationQueriesVcv T) π (cTab := cTables)
    (cRep := cRep * (permutationQueriesVcv T).length + cRep₀)
    (cInp := cInp * (permutationQueriesVcv T).length + cInp₀)
    (cBc := 2 ^ prog.logSize * bcPerM + bcBaseM)
    (cSeed := 2 ^ prog.logSize * seedPerM + seedBaseM + 2000)
    (cUp := 439 * (16 * 2 ^ prog.logSize) + 29000000000)
    (cDb := 480000000)
    (cFin := cIdx * (permutationQueriesVcv T).length + cIdx₀ + cDesc * μ * 2 ^ μ + cDesc₀ +
      cStack * μ * 2 ^ μ + cStack₀ + 2 ^ μ * 4892152 + 1291317)
    P.tables (P.replay (permutationQueriesVcv T) hN) (P.inp (permutationQueriesVcv T) hN)
    (bytecodeWordsF_price_le prog) (seedPD_price_le hfwd hvI hm188 prog _)
    (fun seed ↦ by
      have h := upToF_price_le (s := ⟨⟨seed, [], none⟩, π, []⟩) hfwd ⟨by simp, by simp⟩ rfl hπ
        hbc64
      rwa [hbcl] at h)
    (by
      have h := blindF_price_le π hbc64
      rw [hbcl] at h
      omega)
    (fun u hu ↦ by
      obtain ⟨h, -, hd⟩ := replayXF_sizes hu
      exact decBodyL_price_le_of (lay := u.1.1) (ρ := u.1.2) hd _)
    (fun u tr hu ht ↦ by
      have hμ : μ = u.1.1.stackLog := announced_of_replayXF hu
      rw [hμ]
      exact finishFL_price_le_path P prog input (permutationQueriesVcv T) hN π _ u tr hu ht)
  have hE := extractorFlatD_price_le_of prog input T π hA hX (μ := μ) (fun t ht ↦ by
    have h1 := extractFDL_logMemory_lt ht
    simp only [← hμdef] at h1
    omega)
  have p1 := pow_le_mul μ
  have e1 : bcPerM = 33677 ∧ seedPerM = 516416 ∧ bcBaseM = 30152 ∧ seedBaseM = 670787 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hx1 : cDesc * μ * 2 ^ μ = cDesc * (μ * 2 ^ μ) := by ring
  have hx2 : cStack * μ * 2 ^ μ = cStack * (μ * 2 ^ μ) := by ring
  have hgoal : (cDesc + cStack) * μ * 2 ^ μ + (5490000 * 2 ^ μ +
      (cInp + cRep + cIdx + 51000) * (permutationQueriesVcv T).length) =
      cDesc * (μ * 2 ^ μ) + cStack * (μ * 2 ^ μ) + 5490000 * 2 ^ μ +
        cInp * (permutationQueriesVcv T).length + cRep * (permutationQueriesVcv T).length +
        cIdx * (permutationQueriesVcv T).length + 51000 * (permutationQueriesVcv T).length := by
    ring
  rw [hx1, hx2] at hE
  rw [Nat.add_assoc _ _ ((cInp + cRep + cIdx + 51000) * _), Nat.add_assoc _ (_ * _ * _), hgoal]
  clear hX hlen hA hacc hN hbc64 hℓ30 hfwd hbcl hgoal hx1 hx2 hℓ
  obtain ⟨e1, e3, e4, e5⟩ := e1
  rw [e1, e3, e4, e5] at hE
  generalize 2 ^ μ = B at *
  generalize 2 ^ prog.logSize = L at *
  generalize μ * B = Q at *
  generalize extractorFlatDC.price _ _ = Z at *
  generalize (CostMachine.encode prog).length = lp at *
  generalize (CostMachine.encode π).length = lπ at *
  generalize (List.flatMap CostMachine.encode (permutationQueriesVcv T)).length = lq at *
  generalize (permutationQueriesVcv T).length = n at *
  clear e1 e3 e4 e5 hμdef
  clear_value μ
  norm_num at hE ⊢
  linarith

end

end LeanVM.Ram.Price.Ext
