module

public import LeanVM.Ram.Price.Extractor.LinkAsmEntry
public import LeanVM.Ram.Price.Extractor.LinkParts
public import LeanVM.Ram.Price.Extractor.LinkAsmShapesCheck
public import LeanVM.Ram.Price.Extractor.LinkAsmDecode
public import LeanVM.Ram.Price.Extractor.LinkAsmSponge
public import LeanVM.Ram.Price.Extractor.LinkAsmRunner
public import LeanVM.Facts.LayoutBound
public import LeanVM.Cost.AS.Glue
public import LeanVM.Ram.InputBound
public import LeanVM.Ram.Price.Extractor.LinkAsmLadderCheck
import LeanVM.Facts.Encode

/-!
# Compiled prices: the extractor's total

`extractorFlatD`'s price from the empty dictionary on the input of a proof the verifier accepts,
`N ≤ 2^128` queries and a program within the announced stack `μ`
(**`extractorFlatD_price_le`**):

  `2^36 + C₀ + (cDesc + cStack + 2^25)·μ²·2^μ + (cFwd + cIdx + 51000)·N`,

`C₀` and the `c*` the transcript's and the descent's bounds (`LinkParts`). It assembles the
parts' links (`LinkAsm*.lean`): the input read (`1100`, `1000`, `1800` per number of the program,
the queries, the proof), the bytecode's words and the seed (`2^22.3` per instruction), both
replays (`1125000` per operation, at most `8` and `2^15`), the decoders (`2^28.3` to `2^28.7`),
the words (`2^22·2^μ`), two `lvC`s, the run (`2^23.2·2^μ`), the execution flattened. The finish
runs only after the sizes' check, so on an admissible shape whose stack is the announced one
(`announced_of_decSizesL`), its trace and words of the descent's shape (`TraceShaped`,
`WordsShaped`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Extractor LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Sound LeanVM.Extraction.Fast
open LeanVM.Extraction.AS LeanVM.Extraction.AS.Direct Common

@[expose] public section

/-! ## The shapes the sizes' check admits -/

/-- The sizes' check builds its layout and admits its shape. -/
theorem decSizesL_build {bc : List K} {h : List EvP} {lay : LayoutLite} {ρ : ℕ}
    (hd : decSizesL bc h = some (lay, ρ)) :
    (∃ lm rows, buildLayoutLite bc lm rows = some lay) ∧ LeanVM.Parameters.Whir.Admissible
      lay.stackLog ρ := by
  refine ⟨?_, admissible_of_decSizesL hd⟩
  unfold decSizesL at hd
  obtain ⟨ann, -, hd⟩ := Option.bind_eq_some_iff.mp hd
  unfold sizesOfL at hd
  dsimp only at hd
  split_ifs at hd
  obtain ⟨lay', hb, hd⟩ := Option.bind_eq_some_iff.mp hd
  split_ifs at hd
  cases hd
  exact ⟨_, _, hb⟩

/-- **The extracted execution's memory is below the stack** the proof announces. -/
theorem extractFD_logMemory_lt {d : Ram.Dict} {prog : LeanIsaProgram} {input : PublicInput}
    {qs : List (PermutationQuery KeccakState × KeccakState)} {π : Proof} {t : Execution prog}
    (ht : (extractFD d prog input qs π).2 = some t) :
    t.logMemorySize < Machine.announcedStackLog prog π ∧ Machine.announcedStackLog prog π ≤ 30 := by
  unfold extractFD at ht
  dsimp only at ht
  split at ht
  · simp at ht
  rename_i seed _
  split at ht
  · simp at ht
  rename_i r₁ hr₁
  split at ht
  · simp at ht
  rename_i a ha
  split at ht
  · simp at ht
  split at ht
  · simp at ht
  obtain ⟨⟨lm, rows, hb⟩, -, h30, -⟩ := decSizesL_build (lay := a.1) (ρ := a.2) ha
  have hμ := LeanVM.Cost.AS.announced_of_decSizesL (fwdD (fwdIndexD qs d)) prog π seed
    (by rw [← skelReplayD_eq]; exact hr₁) (by rw [← bytecodeWordsF_eq]; exact ha)
  rw [hμ]
  have hκ := logMemory_lt_stackLog hb
  unfold finishF at ht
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

/-! ## The input's parts -/

/-- The input's program: its log-size and `12` numbers an instruction at most. -/
theorem length_encode_program_le (p : LeanIsaProgram) :
    (Machine.encode p).length ≤ 1 + 12 * 2 ^ p.logSize := by
  change ([p.logSize] ++ (List.ofFn p.instructions).flatMap Machine.encode).length ≤ _
  rw [List.length_append, List.length_flatMap]
  have := List.sum_le_length_nsmul
    ((List.ofFn p.instructions).map fun x ↦ (Machine.encode x).length) 12 (by
      simp only [List.mem_map, List.mem_ofFn]
      rintro _ ⟨x, _, rfl⟩
      cases x <;> simp [Machine.encode_E, Machine.encode_fun, Machine.encode_derefMode,
        Machine.encode_keccakOutputCells])
  simp only [List.length_map, List.length_ofFn, smul_eq_mul] at this
  simp only [List.length_singleton]
  omega

/-- `N` queries: `51` numbers each. -/
theorem length_flatMap_queries (qs : List (PermutationQuery KeccakState × KeccakState)) :
    (qs.flatMap Machine.encode).length = 51 * qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons, List.length_append, len_query, ih, List.length_cons]
    ring

/-! ## The descent's level -/

open LeanVM.Protocol.Whir.Fast in
theorem descRevF_fst_le {dec : Decoder} {n d A ℓ : ℕ} :
    ∀ (Ps : List Whir.Sound.AV) (m : ℕ) (VA : Whir.Sound.AV) {k : ℕ} {v : Whir.Sound.AV},
      descRevF dec n d A ℓ Ps m VA = some (k, v) → k ≤ m + Ps.length
  | P :: QA :: Ps, m, VA, k, v, h => by
    simp only [descRevF] at h
    split_ifs at h
    obtain ⟨TA, -, h⟩ := Option.bind_eq_some_iff.mp h
    have := descRevF_fst_le (QA :: Ps) (m + 1) TA h
    simp only [List.length_cons] at this ⊢
    omega
  | [], m, VA, k, v, h => by
    simp only [descRevF, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | [_], m, VA, k, v, h => by
    simp only [descRevF, Option.some.injEq, Prod.mk.injEq] at h
    simp only [List.length_cons]
    omega

/-- A trace's first level's rounds. -/
def topRounds : Whir.Sound.WhirTrace → List LeanVM.Protocol.Verifier.FoldRound
  | .final rounds _ => rounds
  | .mid rounds _ _ => rounds

open LeanVM.Protocol.Whir.Fast in
/-- The descent's level is at most its first level's rounds and one. -/
theorem descTraceF_fst_le {dec : Decoder} {ht : Array (Array K)} {μ R : ℕ}
    {OAs : List Whir.Sound.AV} {tr : Whir.Sound.WhirTrace} {i k : ℕ} {v : Whir.Sound.AV}
    (h : descTraceF dec ht μ R OAs tr i = some (k, v)) : k ≤ (topRounds tr).length + 1 := by
  have hl (n : ℕ) (OA : Whir.Sound.AV) (rr : List LeanVM.Protocol.Verifier.FoldRound) :
      (foldsRev n OA rr.reverse).length = rr.length + 1 := by
    obtain ⟨Ps, hP, hlen⟩ := foldsRev_eq n OA rr.reverse
    rw [hP, List.length_cons, hlen, List.length_reverse]
  cases tr with
  | final rounds folded =>
    have := descRevF_fst_le _ _ _ h
    rw [hl] at this
    simpa [topRounds] using this
  | mid rounds high rest =>
    simp only [descTraceF] at h
    obtain ⟨T', -, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h
    have := descRevF_fst_le _ _ _ h
    rw [hl] at this
    simpa [topRounds] using this

theorem decRoundsP_length : ∀ (n : ℕ) (h : List EvP) {rs : List LeanVM.Protocol.Verifier.FoldRound},
    decRoundsP n h = some rs → rs.length = n
  | 0, h, rs, hr => by simp only [decRoundsP, Option.some.injEq] at hr; subst hr; rfl
  | n + 1, h, rs, hr => by
    simp only [decRoundsP] at hr
    obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨rs', h', rfl⟩ := Option.map_eq_some_iff.mp hr
    rw [List.length_cons, decRoundsP_length n _ h']

/-- **The body's trace's first level folds fewer than `32` rounds.** -/
theorem decBodyL_topRounds {lay : LayoutLite} {ρ : ℕ} {h : List EvP} {tr : Whir.Sound.WhirTrace}
    (hadm : LeanVM.Parameters.Whir.Admissible lay.stackLog ρ) (hb : decBodyL lay ρ h = some tr) :
    (topRounds tr).length < 32 := by
  unfold decBodyL decWhirCutP at hb
  obtain ⟨cfg, hc, hb⟩ := Option.bind_eq_some_iff.mp hb
  have hf := ladder_fold_lt hadm hc
  generalize h.drop _ = h' at hb
  match cfg, hb with
  | [], hb => simp [decLevelsP] at hb
  | [level], hb =>
    simp only [decLevelsP] at hb
    obtain ⟨rounds, hr, hb⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [topRounds, decRoundsP_length _ _ hr]
    exact hf level List.mem_cons_self
  | level :: next :: rest, hb =>
    simp only [decLevelsP] at hb
    obtain ⟨rounds, hr, hb⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨high, -, hb⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [topRounds, decRoundsP_length _ _ hr]
    exact hf level List.mem_cons_self

/-! ## The finish -/

/-- **The finish**, on an admissible shape: the shape's check (two `lvC`s within `cLv`), the
roots' cap (`cCap`), the transcript's index, the words (`cW·2^μ + cW₀`), the descent, the stack,
the run (`cRun·2^μ + cRun₀`). -/
theorem finishF_price_le {cFwd cFwd₀ cIdx cIdx₀ cDesc cDesc₀ cStack cStack₀ cTables : ℕ}
    (P : LinkParts cFwd cFwd₀ cIdx cIdx₀ cDesc cDesc₀ cStack cStack₀ cTables)
    {cLv cCap cW cW₀ cRun cRun₀ : ℕ} (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (hN : qs.length ≤ 2 ^ 128)
    (lay : LayoutLite) (ρ : ℕ) (tr : Whir.Sound.WhirTrace) (roots : List (Digest256 × ℕ × ℕ))
    (hadm : LeanVM.Parameters.Whir.Admissible lay.stackLog ρ) (htr : (topRounds tr).length < 32)
    (hts : TraceShaped lay.stackLog ρ tr 0)
    (hws : WordsShaped lay.stackLog ρ
      (wordsGoD (transcriptIndexD qs (capOf roots) (fwdIndexD qs Ram.Dict.empty)) lay.stackLog ρ 0
        roots))
    (hLv : LeanVM.Ram.Auto.LeanVM.Protocol.Whir.Sound.lvC.c0.price lay.stackLog ρ 0 ≤ cLv)
    (hCap : LeanVM.Ram.Auto.LeanVM.Extraction.AS.capOf.c0.price roots ≤ cCap)
    (hL : capOf roots ≤ 512)
    (hW : wordsGoDC.price (transcriptIndexD qs (capOf roots) (fwdIndexD qs Ram.Dict.empty))
      lay.stackLog ρ 0 roots ≤ 2 ^ lay.stackLog * cW + cW₀)
    (hRun : ∀ q, candidateDC.price (transcriptIndexD qs (capOf roots) (fwdIndexD qs Ram.Dict.empty))
      KConsts.std prog input lay q ≤ 2 ^ lay.stackLog * cRun + cRun₀) :
    finishFC.price prog input qs Prover.hatTable Whir.Fast.derivConsts KConsts.std
        (fwdIndexD qs Ram.Dict.empty) lay ρ tr roots ≤
      2 * cLv + cCap + cIdx * qs.length + cIdx₀ + 2 ^ lay.stackLog * cW + cW₀ +
        cDesc * lay.stackLog ^ 2 * 2 ^ lay.stackLog + cDesc₀ +
        cStack * lay.stackLog * 2 ^ lay.stackLog + cStack₀ + 2 ^ lay.stackLog * cRun + cRun₀ +
        2000 := by
  have hl64 := LeanVM.Protocol.Whir.Params.lvC_lt64 hadm 0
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
  have o3 := op_one_shl_le_word (n := lay.stackLog - EndToEnd.laneBits) (by omega)
  have o4 := op_le_word (o := .add) (a := (Whir.Sound.lvC lay.stackLog ρ 0).1)
    (b := (Whir.Sound.lvC lay.stackLog ρ 0).2.1) (by omega) (by omega)
  have o5 := op_one_shl_le_word hl64
  have o6 := op_lt_le_word (a := 2 ^ s) hpm
  have hD := P.desc lay.stackLog ρ
    (wordsGoD (transcriptIndexD qs (capOf roots) (fwdIndexD qs Ram.Dict.empty)) lay.stackLog ρ 0
      roots) tr ⟨h16, h30, hr1, hr4⟩ hts hws
  rw [finishFC.price_eq]
  simp only [hs]
  rcases hT : Whir.Fast.descTraceF (Whir.Fast.erasureDecWith Prover.hatTable Whir.Fast.derivConsts)
    Prover.hatTable lay.stackLog ρ
    (wordsGoD (transcriptIndexD qs (capOf roots) (fwdIndexD qs Ram.Dict.empty)) lay.stackLog ρ 0
      roots) tr 0 with _ | ⟨k, v⟩
  · simp only []
    split_ifs <;> price_omega
  · have hS := P.stack lay.stackLog ρ v ⟨h16, h30, hr1, hr4⟩
    have hR := hRun (Whir.Sound.stackA lay.stackLog v)
    have := descTraceF_fst_le hT
    have o7 := op_le_word (o := .equal) (a := k) (b := EndToEnd.laneBits) (by omega) (by omega)
    simp only []
    split_ifs <;> price_omega

/-- The replay records one entry per operation. -/
theorem skelReplayD_length {d : Ram.Dict} : ∀ (sk : List Op) (s : VerifierProgramState)
    (r : List EvP × VerifierProgramState), skelReplayD d sk s = some r → r.1.length = sk.length
  | [], s, r, h => by simp only [skelReplayD, Option.some.injEq] at h; subst h; rfl
  | op :: sk, s, r, h => by
    cases op <;> simp only [skelReplayD] at h <;> (repeat' split at h) <;>
      first
        | (simp at h; done)
        | (obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp h
           simp [skelReplayD_length sk _ r' h'])

/-- The forward index's tables but its own are fresh. -/
theorem fresh_fwdIndexD (qs : List (PermutationQuery KeccakState × KeccakState)) :
    ∀ t, 1 ≤ t → t ≤ 7 → Fresh (fwdIndexD qs Ram.Dict.empty) t := fun t h1 h7 ↦
  (keeps_fwdIndexD qs Ram.Dict.empty).fresh (by omega) (by simp [tagFwd]; omega) fun _ ↦ rfl

/-- **The finish on the extractor's path**: after the sizes' check, the body's replay and its
decoder. -/
theorem finishF_price_le_path {cFwd cFwd₀ cIdx cIdx₀ cDesc cDesc₀ cStack cStack₀ cTables : ℕ}
    (P : LinkParts cFwd cFwd₀ cIdx cIdx₀ cDesc cDesc₀ cStack cStack₀ cTables)
    (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (hN : qs.length ≤ 2 ^ 128)
    (π : Proof) (seed : KeccakState) (r₁ r₂ : List EvP × VerifierProgramState)
    (a : LayoutLite × ℕ) (tr : Whir.Sound.WhirTrace)
    (hr₁ : skelReplayD (fwdIndexD qs Ram.Dict.empty) skSizes (startState π seed) = some r₁)
    (ha : decSizesL (bytecodeWordsF prog) r₁.1 = some a)
    (hr₂ : skelReplayD (fwdIndexD qs Ram.Dict.empty) (skBodyL a.1 a.2) r₁.2 = some r₂)
    (ht : decBodyL a.1 a.2 r₂.1 = some tr) :
    finishFC.price prog input qs Prover.hatTable Whir.Fast.derivConsts KConsts.std
        (fwdIndexD qs Ram.Dict.empty) a.1 a.2 tr r₂.2.roots ≤
      cIdx * qs.length + cIdx₀ + cDesc * a.1.stackLog ^ 2 * 2 ^ a.1.stackLog + cDesc₀ +
        cStack * a.1.stackLog * 2 ^ a.1.stackLog + cStack₀ +
        2 ^ a.1.stackLog * 13554510 + 1468241 := by
  have hd : decSizesL (bytecodeWordsF prog) r₁.1 = some (a.1, a.2) := ha
  have hadm := admissible_of_decSizesL hd
  obtain ⟨h16, h30, hr1, hr4⟩ := hadm
  have hroots : r₂.2.roots.map Prod.snd = commitShapes (skBodyL a.1 a.2) := by
    rw [(skelReplayD_roots _ _ _ hr₂).1, (skelReplayD_roots _ _ _ hr₁).1, startState_roots,
      commitShapes_skSizes]
    rfl
  have hL := capOf_body_le hd hroots
  have hfr := fresh_fwdIndexD qs
  have hk := keeps_transcriptIndexN qs (capOf r₂.2.roots) (hfr 5 (by decide) (by decide))
  have hW := wordsGoD_total_le (fun dg len ↦ P.preimage qs _ dg len hN hL) hd hroots
  have h := finishF_price_le P (cLv := 455177) (cCap := 20534) (cW := 2 ^ 22) (cW₀ := 0)
    (cRun := 9360206) (cRun₀ := 535353) prog input qs hN a.1 a.2 tr r₂.2.roots
    ⟨h16, h30, hr1, hr4⟩ (decBodyL_topRounds ⟨h16, h30, hr1, hr4⟩ ht) (decBodyL_shaped hd ht)
    (wordsGoD_shaped hd hroots _) (lvC_price_le ⟨h16, h30⟩ ⟨hr1, hr4⟩ (by omega))
    (capOf_total_le hd hroots) hL (by rw [Nat.mul_comm]; simpa using hW)
    (fun q ↦ candidateD_price_le_of_decSizesL hd
      (hk.fresh (by decide) (by decide) (hfr 6 (by decide) (by decide)))
      (hk.fresh (by decide) (by decide) (hfr 7 (by decide) (by decide))) input q)
  omega

/-! ## The extractor -/

/-- **The extractor's price from its parts'**: the tables, the forward index, the bytecode's
words, the seed, both replays, both decoders, the finish, each within its bound wherever it
runs. -/
theorem extractFD_price_le_of (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (π : Proof)
    {cTab cFwd cBc cSeed cRep₁ cDs cSk cRep₂ cDb cFin : ℕ}
    (hTab : hatTableC.price + derivConstsC.price ≤ cTab)
    (hFwd : fwdIndexDC.price qs Ram.Dict.empty ≤ cFwd)
    (hBc : bytecodeWordsFC.price prog ≤ cBc)
    (hSeed : seedDC.price (fwdIndexD qs Ram.Dict.empty) (bytecodeWordsF prog)
      (EndToEnd.Complete.publicInputDigest input) ≤ cSeed)
    (hRep₁ : ∀ seed, skelReplayDC.price (fwdIndexD qs Ram.Dict.empty) skSizes (startState π seed) ≤
      cRep₁)
    (hDs : ∀ (seed : KeccakState) (r₁ : List EvP × VerifierProgramState),
      skelReplayD (fwdIndexD qs Ram.Dict.empty) skSizes (startState π seed) = some r₁ →
      decSizesLC.price (bytecodeWordsF prog) r₁.1 ≤ cDs)
    (hSk : ∀ (h : List EvP) (a : LayoutLite × ℕ), decSizesL (bytecodeWordsF prog) h = some a →
      skBodyLC.price a.1 a.2 ≤ cSk)
    (hRep₂ : ∀ (seed : KeccakState) (r₁ : List EvP × VerifierProgramState) (a : LayoutLite × ℕ),
      skelReplayD (fwdIndexD qs Ram.Dict.empty) skSizes (startState π seed) = some r₁ →
      decSizesL (bytecodeWordsF prog) r₁.1 = some a →
      skelReplayDC.price (fwdIndexD qs Ram.Dict.empty) (skBodyL a.1 a.2) r₁.2 ≤ cRep₂)
    (hDb : ∀ (r₁ r₂ : List EvP × VerifierProgramState) (a : LayoutLite × ℕ),
      decSizesL (bytecodeWordsF prog) r₁.1 = some a →
      skelReplayD (fwdIndexD qs Ram.Dict.empty) (skBodyL a.1 a.2) r₁.2 = some r₂ →
      decBodyLC.price a.1 a.2 r₂.1 ≤ cDb)
    (hFin : ∀ (seed : KeccakState) (r₁ r₂ : List EvP × VerifierProgramState) (a : LayoutLite × ℕ)
      (tr : Whir.Sound.WhirTrace),
      skelReplayD (fwdIndexD qs Ram.Dict.empty) skSizes (startState π seed) = some r₁ →
      decSizesL (bytecodeWordsF prog) r₁.1 = some a →
      skelReplayD (fwdIndexD qs Ram.Dict.empty) (skBodyL a.1 a.2) r₁.2 = some r₂ →
      decBodyL a.1 a.2 r₂.1 = some tr →
      finishFC.price prog input qs Prover.hatTable Whir.Fast.derivConsts KConsts.std
        (fwdIndexD qs Ram.Dict.empty) a.1 a.2 tr r₂.2.roots ≤ cFin) :
    extractFDC.price Ram.Dict.empty prog input qs π ≤
      cTab + cFwd + cBc + cSeed + cRep₁ + cDs + cSk + cRep₂ + cDb + cFin + 50000 := by
  have hRC : LeanVM.Ram.Auto.LeanVM.Parameters.keccakRC.c0.price ≤ 1000 := by
    rw [LeanVM.Ram.Auto.LeanVM.Parameters.keccakRC.c0.price_eq]; decide
  have hRho : LeanVM.Ram.Auto.LeanVM.Parameters.keccakRho.c0.price ≤ 1000 := by
    rw [LeanVM.Ram.Auto.LeanVM.Parameters.keccakRho.c0.price_eq]; decide
  have hFR := finRangeFrom_le (n := 13) (by decide) 13 0 rfl
  have hTl : LeanVM.Protocol.Verifier.tables.length < 64 := by decide
  have hRep := replicate_le Op.read (2 + LeanVM.Protocol.Verifier.tables.length) (by omega)
  have hAdd := op_le_word (o := .add) (a := 2) (b := LeanVM.Protocol.Verifier.tables.length)
    (by omega) (by omega)
  have hPub : LeanVM.Ram.Auto.LeanVM.publicInputDigest.c0.price
      input ≤ 2000 := by
    rw [LeanVM.Ram.Auto.LeanVM.publicInputDigest.c0.price_eq]
    simp only [LeanVM.Ram.Auto.Fin.ofNat.c0.price_eq]
    have := op_le_word (o := .modulo) (a := 0) (b := 4) (by omega) (by omega)
    have := op_le_word (o := .modulo) (a := 1) (b := 4) (by omega) (by omega)
    have := op_le_word (o := .modulo) (a := 2) (b := 4) (by omega) (by omega)
    have := op_le_word (o := .modulo) (a := 3) (b := 4) (by omega) (by omega)
    price_omega
  rw [extractFDC.price_eq]
  rcases hs : seedD (fwdIndexD qs Ram.Dict.empty) (bytecodeWordsF prog)
    (EndToEnd.Complete.publicInputDigest input) with _ | seed
  · simp only []
    simp only [loop] at hFR
    price_omega
  dsimp only
  have hSt : LeanVM.Ram.Auto.LeanVM.Protocol.EndToEnd.Sound.startState.c0.price π seed ≤ 200 := by
    rw [LeanVM.Ram.Auto.LeanVM.Protocol.EndToEnd.Sound.startState.c0.price_eq]; price_omega
  have h1 := hRep₁ seed
  rcases hr₁ : skelReplayD (fwdIndexD qs Ram.Dict.empty) skSizes (startState π seed) with _ | r₁
  · simp only []
    simp only [loop] at hFR hRep
    price_omega
  dsimp only
  have h2 := hDs seed r₁ hr₁
  rcases ha : decSizesL (bytecodeWordsF prog) r₁.1 with _ | a
  · simp only []
    simp only [loop] at hFR hRep
    price_omega
  dsimp only
  have h3 := hSk _ a ha
  have h4 := hRep₂ seed r₁ a hr₁ ha
  rcases hr₂ : skelReplayD (fwdIndexD qs Ram.Dict.empty) (skBodyL a.1 a.2) r₁.2 with _ | r₂
  · simp only []
    simp only [loop] at hFR hRep
    price_omega
  dsimp only
  have h5 := hDb r₁ r₂ a ha hr₂
  rcases ht : decBodyL a.1 a.2 r₂.1 with _ | tr
  · simp only []
    simp only [loop] at hFR hRep
    price_omega
  dsimp only
  have h6 := hFin seed r₁ r₂ a tr hr₁ ha hr₂ ht
  simp only [loop] at hFR hRep
  price_omega

/-! ## The total -/

/-- `2^μ` and `μ·2^μ` within `μ²·2^μ`. -/
theorem pow_le_sq_mul (μ : ℕ) : 2 ^ μ ≤ μ ^ 2 * 2 ^ μ + 1 ∧ μ * 2 ^ μ ≤ μ ^ 2 * 2 ^ μ := by
  rcases μ with _ | μ
  · simp
  · refine ⟨Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ (by positivity)), ?_⟩
    exact Nat.mul_le_mul_right _ (by nlinarith)

/-- **The compiled extractor's price**: from the empty dictionary, on the input of an accepted
proof (`Accepts`) and a transcript of `N ≤ 2^128` permutation queries, at most
`2^36 + C₀ + (cDesc + cStack + 2^25)·μ²·2^μ + (cFwd + cIdx + 51000)·N`, `μ` the announced stack,
`C₀` the transcript's and the descent's constants (`LinkParts`), for a program within the
stack. -/
theorem extractorFlatD_price_le {cFwd cFwd₀ cIdx cIdx₀ cDesc cDesc₀ cStack cStack₀ cTables : ℕ}
    (P : LinkParts cFwd cFwd₀ cIdx cIdx₀ cDesc cDesc₀ cStack cStack₀ cTables)
    (prog : LeanIsaProgram) (input : PublicInput) (T : OracleQueryLog) (π : Proof)
    (hacc : true ∈ support (leanVmVerifier queryPermutation prog input π))
    (hN : (permutationQueries T).length ≤ 2 ^ 128)
    (hℓ : prog.logSize ≤ Machine.announcedStackLog prog π) :
    extractorFlatDC.price Ram.Dict.empty
        (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray ≤
      2 ^ 36 + (cFwd₀ + cIdx₀ + cDesc₀ + cStack₀ + cTables) +
        (cDesc + cStack + 2 ^ 25) * Machine.announcedStackLog prog π ^ 2 *
          2 ^ Machine.announcedStackLog prog π +
        (cFwd + cIdx + 51000) * (permutationQueries T).length := by
  set μ := Machine.announcedStackLog prog π with hμdef
  have hlen := LeanVM.Ram.extractorInput_length_le_of_accepts T hacc
  have hA : (Machine.encodeLeanVmKnowledgeExtractorInput prog input T π).length < 2 ^ 190 := by
    unfold LeanVM.Ram.inputBound at hlen
    omega
  have hprog := length_encode_program_le prog
  have hproof := LeanVM.Ram.encode_proof_length_le queryPermutation hacc
  have hq := length_flatMap_queries (permutationQueries T)
  have hpℓ := Nat.pow_le_pow_right (show 0 < 2 by omega) hℓ
  have hfwd := fwdOK_fwdIndexD (permutationQueries T) fwdOK_empty
  have hbcl := bytecodeWordsF_length prog
  have hℓ30 := prog.logSize_le
  unfold maxLogBytecode at hℓ30
  have hbc64 : (bytecodeWordsF prog).length < 2 ^ 64 := by
    rw [hbcl]
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) hℓ30
    omega
  have hX := extractFD_price_le_of prog input (permutationQueries T) π (cTab := cTables)
    (cFwd := cFwd * (permutationQueries T).length + cFwd₀)
    (cBc := 2 ^ prog.logSize * bcPerM + bcBaseM)
    (cSeed := 2 ^ prog.logSize * seedPerM + seedBaseM) (cRep₁ := 8 * skelOpC + 116)
    (cDs := 439 * (16 * 2 ^ prog.logSize) + 342000000) (cSk := 320000000)
    (cRep₂ := 2 ^ 15 * skelOpC + 116) (cDb := 420000000)
    (cFin := cIdx * (permutationQueries T).length + cIdx₀ + cDesc * μ ^ 2 * 2 ^ μ + cDesc₀ +
      cStack * μ * 2 ^ μ + cStack₀ +
      2 ^ μ * 13554510 + 1468241)
    P.tables (P.fwd (permutationQueries T) hN) (bytecodeWordsF_price_le prog)
    (seedD_price_le hfwd prog _)
    (fun seed ↦ by
      have := skelReplayD_sizes_price_le hfwd π seed
      rwa [skSizes_length] at this)
    (fun seed r₁ hr₁ ↦ by
      have := decSizesL_price_le (bytecodeWordsF prog) r₁.1 hbc64 (by
        rw [skelReplayD_length _ _ _ hr₁, skSizes_length])
      rwa [hbcl] at this)
    (fun h a ha ↦ skBodyL_price_le_of (lay := a.1) (ρ := a.2) ha)
    (fun seed r₁ a hr₁ ha ↦ by
      have := skelReplayD_body_price_le hfwd hr₁ _ (commitShapes_skBodyL_le_of
        (lay := a.1) (ρ := a.2) ha)
      have hl := skBodyL_length_le_of (lay := a.1) (ρ := a.2) ha
      have := Nat.mul_le_mul_right skelOpC hl
      omega)
    (fun r₁ r₂ a ha _ ↦ decBodyL_price_le_of (lay := a.1) (ρ := a.2) ha _)
    (fun seed r₁ r₂ a tr hr₁ ha hr₂ ht ↦ by
      have hμ : μ = a.1.stackLog := LeanVM.Cost.AS.announced_of_decSizesL
        (fwdD (fwdIndexD (permutationQueries T) Ram.Dict.empty)) prog π seed
        (by rw [← skelReplayD_eq]; exact hr₁)
        (by rw [← bytecodeWordsF_eq]; exact ha)
      rw [hμ]
      exact finishF_price_le_path P prog input (permutationQueries T) hN π seed r₁ r₂ a tr hr₁ ha
        hr₂ ht)
  have hE := extractorFlatD_price_le_of prog input T π hA hX (μ := μ) (fun t ht ↦ by
    have := extractFD_logMemory_lt ht
    omega)
  obtain ⟨p1, p2⟩ := pow_le_sq_mul μ
  have e1 : bcPerM = 25485 ∧ seedPerM = 4923609 ∧ bcBaseM = 30152 ∧ seedBaseM = 5017588 ∧
      skelOpC = 1125000 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hx1 : cDesc * μ ^ 2 * 2 ^ μ = cDesc * (μ ^ 2 * 2 ^ μ) := by ring
  have hx2 : cStack * μ * 2 ^ μ = cStack * (μ * 2 ^ μ) := by ring
  have hgoal : (cDesc + cStack + 2 ^ 25) * μ ^ 2 * 2 ^ μ +
      (cFwd + cIdx + 51000) * (permutationQueries T).length =
      cDesc * (μ ^ 2 * 2 ^ μ) + cStack * (μ ^ 2 * 2 ^ μ) + 2 ^ 25 * (μ ^ 2 * 2 ^ μ) +
        cFwd * (permutationQueries T).length + cIdx * (permutationQueries T).length +
        51000 * (permutationQueries T).length := by ring
  have m2 := Nat.mul_le_mul_left cStack p2
  rw [hx1, hx2] at hE
  rw [Nat.add_assoc _ _ ((cFwd + cIdx + 51000) * _), hgoal]
  clear hX hlen hA hacc hN hbc64 hℓ30 hfwd hbcl hgoal hx1 hx2 hℓ
  obtain ⟨e1, e2, e3, e4, e5⟩ := e1
  rw [e1, e2, e3, e4, e5] at hE
  generalize 2 ^ μ = B at *
  generalize 2 ^ prog.logSize = L at *
  generalize μ ^ 2 * B = Q at *
  generalize extractorFlatDC.price _ _ = Z at *
  generalize (Machine.encode prog).length = lp at *
  generalize (Machine.encode π).length = lπ at *
  generalize (List.flatMap Machine.encode (permutationQueries T)).length = lq at *
  generalize (permutationQueries T).length = n at *
  clear e1 e2 e3 e4 e5 hμdef
  clear_value μ
  norm_num at hE ⊢
  linarith

end

end LeanVM.Ram.Price.Ext
