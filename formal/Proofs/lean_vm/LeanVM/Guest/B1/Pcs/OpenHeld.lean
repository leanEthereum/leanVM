/-
  LeanVM.Guest.B1.Pcs.OpenHeld

  Every word `pcs_open`'s callees read lies in a run the memory holds: the caller's words, the
  function's buffers and frame run, and the layouts the levels returned.
-/

module

public import LeanVM.Guest.B1.Pcs.OpenLay

/-!
# The callees' words are held

A callee's layout is made of slices of longer runs. `Held L q` says the entry `q` is a slice of a
run of the layout `L`: then a memory holding `L` holds `q`, and `q`'s region lies in `L`'s.

* `Held`, `Held.self`, `Held.mono`, `Held.reads`, `Held.region`, `memL_of_held`,
  `regionL_of_held`.
* `subAt_left`, `subAt_right`, `subAt_drop`: slices of slices.
* `openCur_succ`, `lo_get`, `ld_get`: the stream's cursor, and the levels' returned layouts and
  demands by index.
* `held_levelsDem`: the levels' demands are slices of the buffer `chain`, laid out as level `0`'s
  start followed by the demands' words.
* `OpenDat.held_levelsFix`: what the first loop's levels read is held by the buffers.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr ptr_add eqPrefixW)
open LeanPcs

@[expose] public noncomputable section

variable {cert : FnId → V → ℕ}

/-! ## Slices -/

theorem subAt_self (W : List E) : SubAt W 0 W := fun j hj ↦ by
  rw [Nat.zero_add]
  exact List.getElem?_eq_getElem hj

theorem subAt_left {W xs ys : List E} {k : ℕ} (h : SubAt W k (xs ++ ys)) : SubAt W k xs :=
  fun j hj ↦ by
    have := h j (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hj] at this

theorem subAt_right {W xs ys : List E} {k : ℕ} (h : SubAt W k (xs ++ ys)) :
    SubAt W (k + xs.length) ys := fun j hj ↦ by
  have := h (xs.length + j) (by rw [List.length_append]; omega)
  rw [List.getElem_append_right (Nat.le_add_right _ _)] at this
  simp only [Nat.add_sub_cancel_left] at this
  rwa [Nat.add_assoc]

theorem subAt_append_right (xs ys : List E) : SubAt (xs ++ ys) xs.length ys := fun j hj ↦ by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  exact List.getElem?_eq_getElem hj

theorem subAt_drop (W : List E) (k : ℕ) : SubAt W k (W.drop k) := fun j hj ↦ by
  rw [List.getElem_drop, List.getElem?_eq_getElem]

theorem subAt_map {W ys : List E} {k : ℕ} (h : SubAt W k ys) (f : E → E) :
    SubAt (W.map f) k (ys.map f) := fun j hj ↦ by
  rw [List.getElem?_map, h j (by simpa using hj), List.getElem_map]
  rfl

theorem SubAt.lt_length {W ys : List E} {k j : ℕ} (h : SubAt W k ys) (hj : j < ys.length) :
    k + j < W.length :=
  (List.getElem?_eq_some_iff.mp (h j hj)).1

/-- Four consecutive words of a run, as a slice. -/
theorem subAt_four {W : List E} {k : ℕ} (h : k + 4 ≤ W.length) :
    SubAt W k [W.getD k 0, W.getD (k + 1) 0, W.getD (k + 2) 0, W.getD (k + 3) 0] := fun j hj ↦ by
  have hj' : j < 4 := hj
  have e : ∀ i, i < 4 → W[k + i]? = some (W.getD (k + i) 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem?_eq_getElem (by omega)
  interval_cases j
  · exact e 0 (by omega)
  · exact e 1 (by omega)
  · exact e 2 (by omega)
  · exact e 3 (by omega)

/-- A word of a run the memory holds, loaded. -/
theorem openLoad {rd : Reader} {p : E} {xs : List E} (h : ReadsAt rd p xs) {k : ℕ}
    (hk : k < xs.length) : LoadHolds rd p k (xs.getD k 0) := by
  rw [List.getD_eq_getElem _ _ hk]
  exact h k hk

/-! ## Held entries -/

/-- **The entry `q` is a slice of a run of `L`.** -/
def Held (L : Layout) (q : ℕ × List E) : Prop :=
  ∃ b W k, (b, W) ∈ L ∧ q.1 = b + k ∧ SubAt W k q.2

theorem Held.self {L : Layout} {q : ℕ × List E} (h : q ∈ L) : Held L q :=
  ⟨q.1, q.2, 0, h, rfl, subAt_self _⟩

theorem Held.mono {L L' : Layout} {q : ℕ × List E} (h : Held L q) (hs : ∀ x ∈ L, x ∈ L') :
    Held L' q :=
  let ⟨b, W, k, hb, hq, hk⟩ := h
  ⟨b, W, k, hs _ hb, hq, hk⟩

/-- A slice of a run of `L`, at its address. -/
theorem held_at {L : Layout} {b a k : ℕ} {W ys : List E} (hb : (b, W) ∈ L) (hs : SubAt W k ys)
    (ha : a = b + k) : Held L (a, ys) :=
  ⟨b, W, k, hb, ha, hs⟩

theorem Held.reads {rd : Reader} {L : Layout} {q : ℕ × List E} (hM : MemL rd L) (h : Held L q) :
    ReadsAt rd (ptr q.1) q.2 := by
  obtain ⟨a, ys⟩ := q
  obtain ⟨b, W, k, hb, hq, hs⟩ := h
  obtain rfl : a = b + k := hq
  exact readsAt_sub (a := b) (xs := W) (hM (b, W) hb) hs

theorem Held.region {L : Layout} {q : ℕ × List E} (h : Held L q) {i : ℕ} (h1 : q.1 ≤ i)
    (h2 : i < q.1 + q.2.length) : RegionL L i := by
  obtain ⟨b, W, k, hb, hq, hs⟩ := h
  have hlt := SubAt.lt_length hs (show i - q.1 < q.2.length by omega)
  exact ⟨_, hb, by show b ≤ i; omega, by show i < b + W.length; omega⟩

theorem memL_of_held {rd : Reader} {L L' : Layout} (hM : MemL rd L) (h : ∀ q ∈ L', Held L q) :
    MemL rd L' := fun q hq ↦ (h q hq).reads hM

theorem regionL_of_held {L L' : Layout} (h : ∀ q ∈ L', Held L q) {i : ℕ} (hi : RegionL L' i) :
    RegionL L i := by
  obtain ⟨q, hq, h1, h2⟩ := hi
  exact (h q hq).region h1 h2

/-! ## The cursor, the levels' layouts and demands by index -/

theorem openCur_succ (n k : ℕ) : openCur n (k + 1) = openCur n k + levelWordsLen n k := by
  rw [openCur, openCur, List.range'_concat, List.map_append, List.sum_append]
  simp

theorem openCur_one (n : ℕ) : openCur n 1 = levelWordsLen n 0 := by
  rw [openCur_succ]
  simp [openCur]

/-- **Level `j`'s returned layout**, among the levels' from level `0`: its out-of-domain point,
its query records and the run of its last permutation. -/
theorem lo_get (n : ℕ) {Hs : List LevelHonest} {fps : List ℕ} {winss : List (List E)}
    (hf : fps.length = Hs.length) (hw : winss.length = Hs.length) {j : ℕ} (hj : j < Hs.length) :
    (levelsOutL cert n 0 Hs fps winss)[3 * j]? =
        some (levelOodAt j (fps.getD j 0), Hs[j].oodW (levelVars n j)) ∧
      (levelsOutL cert n 0 Hs fps winss)[3 * j + 1]? =
        some (levelQueriesAt j (fps.getD j 0),
          levelQueriesW (levelPosW Hs[j] n j) (winss.getD j []) Hs[j].marks (Hs[j].folds j)) ∧
      (levelsOutL cert n 0 Hs fps winss)[3 * j + 2]? =
        some (levelFsAt cert j (fps.getD j 0),
          cellsList (Hs[j].S6 (levelVars n j) (levelSqueezes n j))) := by
  have h := levelsOutL_drop (cert := cert) n j 0 Hs fps winss hj hf hw
  rw [Nat.zero_add] at h
  have e : ∀ r, (levelsOutL cert n 0 Hs fps winss)[3 * j + r]? =
      ((levelsOutL cert n 0 Hs fps winss).drop (3 * j))[r]? := fun r ↦ List.getElem?_drop.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.add_zero (3 * j), e, h]
    rfl
  · rw [e, h]
    rfl
  · rw [e, h]
    rfl

/-- **Level `j`'s demand**, among the levels' from level `0`: its glue cells, then the next
level's start. -/
theorem ld_get (n chainE curE : ℕ) {Hs : List LevelHonest} {fps : List ℕ}
    (hf : fps.length = Hs.length) {j : ℕ} (hj : j < Hs.length) :
    (levelsDem cert n chainE 0 curE Hs fps)[2 * j]? =
        some (chainE + pcsLv * j + lvQueries, [ptr (levelQueriesAt j (fps.getD j 0)),
          Hs[j].lam (levelVars n j) (levelSqueezes n j),
          Hs[j].lamInv (levelVars n j) (levelSqueezes n j),
          Hs[j].lam (levelVars n j) (levelSqueezes n j) *
            Hs[j].lam (levelVars n j) (levelSqueezes n j) *
            Hs[j].lam (levelVars n j) (levelSqueezes n j) ^ levelQueries n j,
          ptr (levelOodAt j (fps.getD j 0))]) ∧
      (levelsDem cert n chainE 0 curE Hs fps)[2 * j + 1]? =
        some (chainE + pcsLv * j + pcsLv, [ptr (levelFsAt cert j (fps.getD j 0)),
          ptr (curE + openCur n j + levelWordsLen n j),
          Hs[j].claim1 + Hs[j].lam (levelVars n j) (levelSqueezes n j) * Hs[j].y0,
          Hs[j].x0, Hs[j].x1]) := by
  have h := levelsDem_drop (cert := cert) n chainE j 0 curE Hs fps hj hf
  rw [Nat.zero_add] at h
  have e : ∀ r, (levelsDem cert n chainE 0 curE Hs fps)[2 * j + r]? =
      ((levelsDem cert n chainE 0 curE Hs fps).drop (2 * j))[r]? := fun r ↦ List.getElem?_drop.symm
  refine ⟨?_, ?_⟩
  · rw [← Nat.add_zero (2 * j), e, h]
    rfl
  · rw [e, h]
    rfl

/-- The demands' words: ten a level. -/
theorem length_levelsDem_words (n chainE : ℕ) : ∀ (Hs : List LevelHonest) (i curE : ℕ)
    (fps : List ℕ), fps.length = Hs.length →
    ((levelsDem cert n chainE i curE Hs fps).flatMap (·.2)).length = 10 * Hs.length
  | [], _, _, [], _ => rfl
  | [], _, _, _ :: _, h => by simp at h
  | _ :: _, _, _, [], h => by simp at h
  | H :: Hs, i, curE, p :: ps, h => by
    have e0 : levelsDem cert n chainE i curE (H :: Hs) (p :: ps) =
        levelDem cert H n i (chainE + pcsLv * i) curE p ++
          levelsDem cert n chainE (i + 1) (curE + levelWordsLen n i) Hs ps := rfl
    rw [e0, List.flatMap_append, List.length_append,
      length_levelsDem_words n chainE Hs (i + 1) _ ps (by simpa using h),
      show ((levelDem cert H n i (chainE + pcsLv * i) curE p).flatMap (·.2)).length = 10 from rfl,
      List.length_cons]
    omega

/-! ## The demands in the buffer `chain` -/

/-- **The levels' demands are slices of the buffer `chain`**: where the buffer's words hold the
demands' words from level `i`'s glue cells on, every entry of the demands is a slice of it. -/
theorem held_levelsDem (n chainE : ℕ) {L : Layout} {W : List E} (hW : (chainE, W) ∈ L) :
    ∀ (Hs : List LevelHonest) (i curE : ℕ) (fps : List ℕ),
      SubAt W (pcsLv * i + lvQueries) ((levelsDem cert n chainE i curE Hs fps).flatMap (·.2)) →
      ∀ q ∈ levelsDem cert n chainE i curE Hs fps, Held L q
  | [], i, curE, fps, _, q, hq => by
    have e : levelsDem cert n chainE i curE [] fps = [] := by cases fps <;> rfl
    rw [e] at hq
    exact absurd hq List.not_mem_nil
  | _ :: _, _, _, [], _, q, hq => by
    exact absurd hq List.not_mem_nil
  | H :: Hs, i, curE, p :: ps, hs, q, hq => by
    have h10 : pcsLv = 10 := rfl
    have h5 : lvQueries = 5 := rfl
    have e0 : levelsDem cert n chainE i curE (H :: Hs) (p :: ps) =
        levelDem cert H n i (chainE + pcsLv * i) curE p ++
          levelsDem cert n chainE (i + 1) (curE + levelWordsLen n i) Hs ps := rfl
    rw [e0] at hq hs
    rw [List.flatMap_append] at hs
    have hg : SubAt W (pcsLv * i + lvQueries)
        [ptr (levelQueriesAt i p), H.lam (levelVars n i) (levelSqueezes n i),
          H.lamInv (levelVars n i) (levelSqueezes n i),
          H.lam (levelVars n i) (levelSqueezes n i) * H.lam (levelVars n i) (levelSqueezes n i) *
            H.lam (levelVars n i) (levelSqueezes n i) ^ levelQueries n i,
          ptr (levelOodAt i p)] := subAt_left (subAt_left hs)
    have hst : SubAt W (pcsLv * i + lvQueries + 5)
        [ptr (levelFsAt cert i p), ptr (curE + levelWordsLen n i),
          H.claim1 + H.lam (levelVars n i) (levelSqueezes n i) * H.y0, H.x0, H.x1] :=
      subAt_right (xs := [ptr (levelQueriesAt i p), H.lam (levelVars n i) (levelSqueezes n i),
        H.lamInv (levelVars n i) (levelSqueezes n i),
        H.lam (levelVars n i) (levelSqueezes n i) * H.lam (levelVars n i) (levelSqueezes n i) *
          H.lam (levelVars n i) (levelSqueezes n i) ^ levelQueries n i,
        ptr (levelOodAt i p)]) (subAt_left hs)
    rcases List.mem_append.mp hq with hq | hq
    · rw [levelDem] at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact held_at hW hg (by omega)
      · rw [List.mem_singleton.mp hq]
        exact held_at hW hst (by omega)
    · refine held_levelsDem n chainE hW Hs (i + 1) _ ps ?_ q hq
      have := subAt_right hs
      have e : pcsLv * i + lvQueries +
          ((levelDem cert H n i (chainE + pcsLv * i) curE p).flatMap (·.2)).length =
          pcsLv * (i + 1) + lvQueries := by
        rw [show ((levelDem cert H n i (chainE + pcsLv * i) curE p).flatMap (·.2)).length = 10 from rfl,
          h10]
        omega
      rwa [e] at this

namespace OpenDat

variable {D : OpenDat} {A : OpenAdr} {n : ℕ}

/-- **What the first loop's levels read of the buffers is held**: the levels `Hs'` from level `i`,
the levels `D.levels[i + j]`, read slices of the shape record, the stream and the closing
point. -/
theorem held_levelsFix (hF : D.Facts n) {L : Layout} (hsh : (A.b, D.shape) ∈ L)
    (hst : (A.streamE, D.stream) ∈ L) (hpt : (A.ptE, D.pt) ∈ L) :
    ∀ (Hs' : List LevelHonest) (i : ℕ), 0 < i →
      (∀ j (hj : j < Hs'.length), ∃ hk : i + j < D.levels.length, D.levels[i + j] = Hs'[j]) →
      ∀ q ∈ levelsFix n A.levelsE A.ptE i (A.streamE + openCur n i) Hs', Held L q
  | [], _, _, _, q, hq => by
    rw [levelsFix] at hq
    exact absurd hq List.not_mem_nil
  | H :: Hs', i, hi, hlv, q, hq => by
    have hL := hF.count
    obtain ⟨hk0, hH0⟩ := hlv 0 (Nat.zero_lt_succ _)
    have hk : i < D.levels.length := hk0
    have hH : D.levels[i]'hk = H := hH0
    have hk' : i + 1 < levelCount n := by
      rw [List.length_cons] at hk
      omega
    rw [levelsFix] at hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact held_at hsh (hF.ls_q i (by omega)) (by rw [OpenAdr.levelsE]; omega)
      · exact held_at hsh (hF.ls_sqz i (by omega)) (by rw [OpenAdr.levelsE]; omega)
      · exact held_at hsh (hF.ls_mu i hk') (by rw [OpenAdr.levelsE]; omega)
      · exact held_at hst (hH ▸ hF.cur_level i hk) rfl
      · exact held_at hpt (hH ▸ hF.pt_level i hk hi) rfl
    · have e : A.streamE + openCur n i + levelWordsLen n i = A.streamE + openCur n (i + 1) := by
        rw [openCur_succ, Nat.add_assoc]
      rw [e] at hq
      refine held_levelsFix hF hsh hst hpt Hs' (i + 1) (Nat.succ_pos _) (fun j hj ↦ ?_) q hq
      obtain ⟨hk2, hH2⟩ := hlv (j + 1) (Nat.succ_lt_succ hj)
      have e2 : i + 1 + j = i + (j + 1) := by omega
      exact ⟨by rw [e2]; exact hk2, by simp only [e2]; exact hH2⟩

/-! ## Each callee's words are held -/

/-- **`pcs_open`'s words lie in `L`**: the tables, the claim's point, the out-of-domain point, the
seed's sponge, and the seven buffers, `chain` holding `chainW`. -/
structure In (D : OpenDat) (A : OpenAdr) (chainW : List E) (L : Layout) : Prop where
  sq : (A.sqE, expTabAllWords) ∈ L
  point : (A.pointE, D.point) ∈ L
  oodp : (A.oodpE, D.oodp) ∈ L
  fs : (A.fsE, cellsList D.H0.S) ∈ L
  shape : (A.b, D.shape) ∈ L
  stream : (A.streamE, D.stream) ∈ L
  pt : (A.ptE, D.pt) ∈ L
  pt1 : (A.pt1E, D.pt1) ∈ L
  chain : (A.chainE, chainW) ∈ L
  acc : (A.accE, D.acc) ∈ L
  eqc : (A.eqcE, D.eqc) ∈ L

/-- The buffer `chain`'s words: level `0`'s start, then the levels' demands' words. -/
def chainOf (D : OpenDat) (A : OpenAdr) (Ld : Layout) : List E := D.start0 A ++ Ld.flatMap (·.2)

variable {L : Layout} {p1 : ℕ} {fps : List ℕ} {wins0 : List E} {winss : List (List E)}

/-- The levels' demands are held by the buffer `chain`. -/
theorem held_dems
    (hI : D.In A (D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps))) L) :
    ∀ q ∈ levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps), Held L q :=
  held_levelsDem n A.chainE hI.chain D.levels 0 A.streamE (p1 :: fps)
    (subAt_append_right (D.start0 A) _)

theorem held_shape
    (hI : D.In A (D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps))) L) :
    ∀ q ∈ D.linShape A, Held L q := fun q hq ↦ by
  rw [List.mem_singleton.mp hq]
  exact Held.self hI.shape

/-- **Level `0`'s words and demand are held.** -/
theorem held_level0 (hF : D.Facts n)
    (hI : D.In A (D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps))) L) :
    ∀ q ∈ D.linLevel0 A n ++ levelDem cert D.H0 n 0 (A.chainE + pcsLv * 0) A.streamE p1, Held L q := by
  intro q hq
  have hL := hF.count
  rcases List.mem_append.mp hq with hq | hq
  · simp only [linLevel0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Held.self hI.sq
    · exact held_at hI.chain (subAt_left (subAt_self _)) rfl
    · exact held_at hI.shape (hF.ls_q 0 (by omega)) (by rw [OpenAdr.levelsE]; omega)
    · exact held_at hI.shape (hF.ls_sqz 0 (by omega)) (by rw [OpenAdr.levelsE]; omega)
    · exact held_at hI.shape (hF.ls_mu 0 (by omega)) (by rw [OpenAdr.levelsE]; omega)
    · exact Held.self hI.fs
    · exact held_at hI.stream (hF.cur_level 0 (Nat.zero_lt_succ _)) rfl
    · exact held_at hI.pt hF.pt_level0 rfl
  · exact held_dems hI q (List.mem_append_left _ hq)

/-- **The first loop's words and demand are held**, with level `0`'s returned layout. -/
theorem held_loop0 (hF : D.Facts n)
    (hI : D.In A (D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps))) L)
    (hw0 : wins0.length = levelSqueezes n 0 * (192 / levelDepth n 0)) :
    ∀ q ∈ D.linLoop0 A n cert p1 ++
        levelsDem cert n A.chainE 1 (A.streamE + levelWordsLen n 0) D.Hs fps,
      Held (L ++ levelOutL cert D.H0 n 0 p1 wins0) q := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · rw [linLoop0] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Held.self (List.mem_append_left _ hI.sq)
    rcases List.mem_append.mp hq with hq | hq
    · have h := held_levelsFix hF hI.shape hI.stream hI.pt D.Hs 1 Nat.one_pos (fun j hj ↦
        ⟨by rw [List.length_cons]; omega, by simp only [Nat.add_comm 1 j, List.getElem_cons_succ]⟩)
      rw [openCur_one] at h
      exact (h q hq).mono fun x hx ↦ List.mem_append_left _ hx
    · rcases levelNext_sub (H := D.H0) (n := n) (i := 0) (p := p1) (rets := [])
          (Lo := levelOutL cert D.H0 n 0 p1 wins0) ⟨rfl, wins0, hw0, rfl⟩ q hq with h | h
      · exact Held.self (List.mem_append_right _ h)
      · exact (held_dems hI q (List.mem_append_left _ h)).mono fun x hx ↦ List.mem_append_left _ hx
  · exact (held_dems hI q (List.mem_append_right _ hq)).mono fun x hx ↦ List.mem_append_left _ hx

/-- **The final level's words are held**, with the levels' returned layouts. -/
theorem held_final (hF : D.Facts n)
    (hI : D.In A (D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps))) L)
    (hf : (p1 :: fps).length = D.levels.length) (hw : (wins0 :: winss).length = D.levels.length)
    {Lo : Layout} (hLo : Lo = levelsOutL cert n 0 D.levels (p1 :: fps) (wins0 :: winss)) :
    ∀ q ∈ D.linFinal A n Lo, Held (L ++ Lo) q := by
  subst hLo
  intro q hq
  have hL := hF.count
  have hj : D.Hs.length < D.levels.length := Nat.lt_succ_self _
  have hc : levelCount n - 1 = D.Hs.length + 1 := by omega
  obtain ⟨-, -, hlo⟩ := lo_get n hf hw hj
  obtain ⟨-, hld⟩ := ld_get n A.chainE A.streamE hf hj
  have hfs : fsAt (levelsOutL cert n 0 D.levels (p1 :: fps) (wins0 :: winss)) D.Hs.length =
      levelFsAt cert D.Hs.length ((p1 :: fps).getD D.Hs.length 0) := by
    rw [fsAt, List.getD_eq_getElem?_getD, hlo]
    rfl
  simp only [linFinal, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Held.self (List.mem_append_left _ hI.sq)
  · refine (held_dems hI _ (List.mem_of_getElem? (hld.trans (congrArg some ?_)))).mono
      fun x hx ↦ List.mem_append_left _ hx
    refine Prod.ext ?_ ?_
    · show A.chainE + pcsLv * D.Hs.length + pcsLv = A.chainE + pcsLv * (levelCount n - 1)
      rw [hc, Nat.mul_succ, Nat.add_assoc]
    · show [ptr (levelFsAt cert D.Hs.length ((p1 :: fps).getD D.Hs.length 0)),
          ptr (A.streamE + openCur n D.Hs.length + levelWordsLen n D.Hs.length),
          D.lastH.claim1 + D.lastH.lam (levelVars n D.Hs.length) (levelSqueezes n D.Hs.length) *
            D.lastH.y0, D.lastH.x0, D.lastH.x1] = _
      rw [hfs, hc, openCur_succ, ← Nat.add_assoc, hF.fin_claim, hF.fin_root]
  · rw [hfs, hF.fin_S]
    exact Held.self (List.mem_append_right _ (List.mem_of_getElem? hlo))
  · exact (held_at hI.shape (hF.ls_q (levelCount n - 1) (by omega))
      (by rw [OpenAdr.levelsE]; omega)).mono fun x hx ↦ List.mem_append_left _ hx
  · exact (held_at hI.shape (hF.ls_sqz (levelCount n - 1) (by omega))
      (by rw [OpenAdr.levelsE]; omega)).mono fun x hx ↦ List.mem_append_left _ hx
  · exact (held_at hI.stream hF.cur_final (by rw [hc]; rfl)).mono
      fun x hx ↦ List.mem_append_left _ hx
  · exact (held_at hI.pt hF.pt_final (by rw [hc]; rfl)).mono
      fun x hx ↦ List.mem_append_left _ hx

theorem held_plus
    (hI : D.In A (D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps))) L) :
    ∀ q ∈ D.linPlus A, Held L q := fun q hq ↦ by
  simp only [linPlus, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact Held.self hI.pt
  · exact Held.self hI.pt1

/-- **The second loop's words are held**, with the levels' returned layouts. -/
theorem held_loop1 (hF : D.Facts n)
    (hI : D.In A (D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps))) L)
    (hf : (p1 :: fps).length = D.levels.length) (hw : (wins0 :: winss).length = D.levels.length)
    (hwl : ∀ k < D.levels.length,
      ((wins0 :: winss).getD k []).length = levelSqueezes n k * (192 / levelDepth n k))
    {Lo : Layout} (hLo : Lo = levelsOutL cert n 0 D.levels (p1 :: fps) (wins0 :: winss)) :
    ∀ q ∈ D.linLoop1 A n Lo, Held (L ++ Lo) q := by
  subst hLo
  intro q hq
  have hL := hF.count
  obtain ⟨⟨H, k⟩, hp, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨hk, hH⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)
  have hk' : k < D.levels.length := hk
  obtain rfl : D.levels[k] = H := hH
  have hk1 : k + 1 < levelCount n := by
    rw [List.length_cons] at hk'
    omega
  obtain ⟨hlo0, hlo1, -⟩ := lo_get n hf hw hk'
  obtain ⟨hld, -⟩ := ld_get n A.chainE A.streamE hf hk'
  have hoa : oodAt (levelsOutL cert n 0 D.levels (p1 :: fps) (wins0 :: winss)) k =
      levelOodAt k ((p1 :: fps).getD k 0) := by
    rw [oodAt, List.getD_eq_getElem?_getD, hlo0]
    rfl
  have hqa : qAt (levelsOutL cert n 0 D.levels (p1 :: fps) (wins0 :: winss)) k =
      levelQueriesAt k ((p1 :: fps).getD k 0) := by
    rw [qAt, List.getD_eq_getElem?_getD, hlo1]
    rfl
  simp only [linGlued, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine (held_dems hI _ (List.mem_of_getElem? (hld.trans (congrArg some ?_)))).mono
      fun x hx ↦ List.mem_append_left _ hx
    rw [hqa, hoa, hF.g_ql k hk']
    rfl
  · exact (held_at hI.shape (hF.ls_qb k hk1) (by rw [OpenAdr.levelsE]; omega)).mono
      fun x hx ↦ List.mem_append_left _ hx
  · exact (held_at hI.shape (hF.ls_mu k hk1) (by rw [OpenAdr.levelsE]; omega)).mono
      fun x hx ↦ List.mem_append_left _ hx
  · exact held_at (List.mem_append_right _ (List.mem_of_getElem? hlo1))
      (hF.g_q k hk' _ (hwl k hk')) hqa
  · exact held_at (List.mem_append_right _ (List.mem_of_getElem? hlo1))
      (hF.g_f k hk' _ (hwl k hk')) (by rw [hqa])
  · rw [hoa]
    exact Held.self (List.mem_append_right _ (List.mem_of_getElem? hlo0))
  · exact (held_at hI.pt (subAt_drop _ _) rfl).mono fun x hx ↦ List.mem_append_left _ hx
  · exact (held_at hI.pt1 (subAt_map (subAt_drop _ _) _) rfl).mono
      fun x hx ↦ List.mem_append_left _ hx
  · exact (held_at hI.acc (subAt_four (by rw [hF.acc_len]; rw [List.length_cons] at hk'; omega))
      rfl).mono fun x hx ↦ List.mem_append_left _ hx

/-- **The four eq chains' words are held.** -/
theorem held_eqs (hF : D.Facts n)
    (hI : D.In A (D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps))) L) :
    (∀ q ∈ D.linEq0 A n, Held L q) ∧ (∀ q ∈ D.linEq1 A n, Held L q) ∧
      (∀ q ∈ D.linEq2 A n, Held L q) ∧ ∀ q ∈ D.linEq3 A n, Held L q := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · simp only [linEq0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact held_at hI.eqc hF.eq0 rfl
    · exact Held.self hI.point
    · exact Held.self hI.pt1
  · simp only [linEq1, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact held_at hI.eqc hF.eq1 rfl
    · exact Held.self hI.point
    · exact Held.self hI.pt1
  · simp only [linEq2, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact held_at hI.eqc hF.eq2 rfl
    · exact Held.self hI.oodp
    · exact Held.self hI.pt1
  · simp only [linEq3, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact held_at hI.eqc hF.eq3 rfl
    · exact Held.self hI.oodp
    · exact Held.self hI.pt1

end OpenDat

end
end LeanVM.Guest.B1.Pcs
