/-
  LeanVM.Guest.B2C.Cplc.SoundPc

  The offsets' check over a whole function, or its ranges: every offset's lane passes in its
  run's block, so its instruction is justified wherever that block's facts are in force.
-/

module

public import LeanVM.Guest.B2C.Cplc.Sound
import LeanVM.Guest.CheckView

/-!
# The offsets of a function

`pcRun` streams the code, the lanes (chunks of `64` lanes of `64` bits) and the layout's runs
together. Along the stream the chunk state (`ChunkAt`) names the lane of the current offset,
`Chunks.lane D.T.pcs 64 64 pc`, and the run state (`RunAt`) its run, given a layout that passes
`Layout.ok`: at a run's start, the run to enter; inside a run, the next one, the run's end and its
block (`pcRun_sound`).

So each offset `i < L.n` of the code is **justified** (`OffJust`, the interface the skeleton reads):
it lies in a run `r`, its lane's `bid` is the run's block, and on any memory where the facts of
that block are in force its instruction holds by its lane's tag (`TagJust`). `pcOk_sound` gives it
from the whole function's check; `offJust_of_cuts` from the checks of consecutive ranges
(`pcRange`), each started from a state `cutsCover` checks against the layout.
-/

namespace LeanVM.Guest.B2C.Cplc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Packed

@[expose] public section

/-- The chunk state at offset `pc`: at a chunk's start, the chunks from it; inside one, the chunk
shifted to the offset's lane, the lanes left in it, the chunks after it. -/
def ChunkAt (pcs : List ℕ) (pc cur k : ℕ) (cs : List ℕ) : Prop :=
  (pc % 64 = 0 ∧ k = 0 ∧ cs = pcs.drop (pc / 64)) ∨
  (pc % 64 ≠ 0 ∧ k = 64 - pc % 64 ∧ cur = Nat.shiftRight (pcs.getD (pc / 64) 0) (64 * (pc % 64)) ∧
    cs = pcs.drop (pc / 64 + 1))

/-- The run state at offset `pc`: at the start of run `rn` (`e = pc`), or inside run `rn - 1`,
`e` its end and `B` its block. -/
def RunAt (L : Local.Layout) (pc rn e B : ℕ) : Prop :=
  (pc = e ∧ rn < L.nr ∧ (L.run rn).x = pc) ∨
  (0 < rn ∧ L.InRun (rn - 1) pc ∧ e = L.rEnd (rn - 1) ∧ B = (L.run (rn - 1)).b)

/-- `RunAt`, decided (a few lookups): a range's starting state. -/
noncomputable def runAtB (L : Local.Layout) (pc rn e B : ℕ) : Bool :=
  (Nat.beq pc e && Nat.blt rn L.nr && Nat.beq (L.run rn).x pc) ||
  (Nat.blt 0 rn && Nat.blt (rn - 1) L.nr && Nat.ble (L.run (rn - 1)).x pc && Nat.blt pc (L.rEnd (rn - 1)) &&
    Nat.beq e (L.rEnd (rn - 1)) && Nat.beq B (L.run (rn - 1)).b)

/-- **Offset `i` of `f` is justified**: in a run `r`, its lane's block that run's, and its
instruction justified by its lane's tag wherever the facts of that block are in force. -/
def OffJust (D : CD) (P : PowTree) (f : CompiledFunction) (i : ℕ) : Prop :=
  ∀ ins, f.chunks.flatten[i]? = some ins → ∃ r, D.L.InRun r i ∧ (D.T.pc i).bid = (D.L.run r).b ∧
    ∀ {κ : ℕ} (L : MemoryImage κ) (fp : ℕ), InForce L fp D P (D.L.run r).b →
      TagJust L fp (D.T.pc i).tag (D.entry + i) ins

/-- Consecutive ranges `(a, n, jn, rn, e, B)` (`pcRange`'s) from offset `a`, each starting at a
multiple of `64` in its run state, the last reaching the layout's end. -/
noncomputable def cutsCover (L : Local.Layout) : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | a, [] => Nat.ble L.n a
  | a, c :: cs => Nat.beq c.1 a && Nat.beq (a % 64) 0 && runAtB L a c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 &&
      cutsCover L (a + c.2.1) cs


/-! ## The stream -/

section Stream

variable {D : CD} {P : PowTree}

theorem bits_fld (x o w : ℕ) : bits x o w = Packed.fld x o w := by
  rw [bits_eq]; show _ = Nat.mod (Nat.shiftRight x o) (Nat.pow 2 w)
  rw [shr]; rfl

theorem mask64 (x : ℕ) : Nat.land x 18446744073709551615 = x % 2 ^ 64 := by
  show x &&& (2 ^ 64 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem lane_chunk {pcs : List ℕ} {pc : ℕ} :
    Chunks.lane pcs 64 64 pc = Nat.shiftRight (pcs.getD (pc / 64) 0) (64 * (pc % 64)) % 2 ^ 64 := rfl

theorem drop_cons {l : List ℕ} {n c : ℕ} {t : List ℕ} (h : l.drop n = c :: t) :
    l.getD n 0 = c ∧ l.drop (n + 1) = t := by
  have h1 : (l.drop n).head? = some c := by rw [h]; rfl
  rw [List.head?_drop] at h1
  refine ⟨by rw [List.getD_eq_getElem?_getD, h1]; rfl, ?_⟩
  rw [← List.drop_drop, h]; rfl

/-- **One offset of the stream**: its lane is the offset's, and the rest of the stream goes on
from the next offset's chunk state. -/
theorem pcAt_spec {ins : OffsetInstruction} {r : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    {pc cur k : ℕ} {cs : List ℕ} {jn rn e B : ℕ} (h : pcAt D P ins r pc cur k cs jn rn e B = true)
    (hc : ChunkAt D.T.pcs pc cur k cs) :
    laneOk D P pc jn B (Chunks.lane D.T.pcs 64 64 pc) ins = true ∧
      ∃ cur' k' cs' jn', ChunkAt D.T.pcs (pc + 1) cur' k' cs' ∧ r (pc + 1) cur' k' cs' jn' rn e B = true := by
  unfold pcAt at h
  rcases hc with ⟨hj, rfl, hcs⟩ | ⟨hj, rfl, rfl, hcs⟩
  · rw [Nat.beq_refl, Bool.cond_true] at h
    cases hcs' : cs with
    | nil => rw [hcs'] at h; cases h
    | cons c t =>
      rw [hcs'] at h
      simp only [natSeq_eq, pcLane, Bool.and_eq_true] at h
      obtain ⟨hc1, ht⟩ := drop_cons (hcs ▸ hcs')
      refine ⟨?_, _, _, _, _, ?_, h.2⟩
      · rw [lane_chunk, hj, Nat.mul_zero, shr, Nat.pow_zero, Nat.div_one, hc1, ← mask64]; exact h.1
      · right
        have h1 : (pc + 1) % 64 = 1 := by omega
        have h2 : (pc + 1) / 64 = pc / 64 := by omega
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [h1, h2, hc1]
        · rw [h2, ht]
  · have hk : Nat.beq (64 - pc % 64) 0 = false := Local.Layout.beq_f (by omega)
    rw [hk, Bool.cond_false] at h
    simp only [natSeq_eq, pcLane, Bool.and_eq_true, Nat.sub_eq] at h
    refine ⟨?_, _, _, _, _, ?_, h.2⟩
    · rw [lane_chunk, ← mask64]; exact h.1
    · by_cases h63 : pc % 64 = 63
      · left
        refine ⟨by omega, by rw [h63], ?_⟩
        rw [hcs, show (pc + 1) / 64 = pc / 64 + 1 by omega]
      · right
        have h1 : (pc + 1) % 64 = pc % 64 + 1 := by omega
        have h2 : (pc + 1) / 64 = pc / 64 := by omega
        refine ⟨by omega, by rw [h1]; omega, ?_, ?_⟩
        · rw [h1, h2, shr, shr, shr, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_succ]
        · rw [h2, hcs]

theorem run_b (L : Local.Layout) (r : ℕ) : bits (gv Local.runW L.runs r) 20 16 = (L.run r).b := by
  rw [bits_fld, gv_eq]; rfl

theorem run_x (L : Local.Layout) (r : ℕ) : bits (gv Local.runW L.runs r) 0 20 = (L.run r).x := by
  rw [bits_fld, gv_eq]; rfl

theorem pcRun_cons_eq (ins : OffsetInstruction) (code : List OffsetInstruction) (pc cur k : ℕ) (cs : List ℕ)
    (jn rn e B : ℕ) : pcRun D P (ins :: code) pc cur k cs jn rn e B =
      bif Nat.beq pc e then
        natSeq (bits (gv Local.runW D.L.runs rn) 20 16) fun B' ↦
        natSeq (bif Nat.blt (Nat.add rn 1) D.L.nr then bits (gv Local.runW D.L.runs (Nat.add rn 1)) 0 20 else D.L.n)
          fun e' ↦ pcAt D P ins (pcRun D P code) pc cur k cs jn (Nat.add rn 1) e' B'
      else pcAt D P ins (pcRun D P code) pc cur k cs jn rn e B := rfl

/-- **One offset's run**: at a run's start the stream enters it. -/
theorem pcRun_cons {ins : OffsetInstruction} {code : List OffsetInstruction} {pc cur k : ℕ} {cs : List ℕ}
    {jn rn e B : ℕ} (h : pcRun D P (ins :: code) pc cur k cs jn rn e B = true) :
    ∃ rn' e' B', ((pc = e ∧ rn' = rn + 1 ∧ e' = D.L.rEnd rn ∧ B' = (D.L.run rn).b) ∨
      (pc ≠ e ∧ rn' = rn ∧ e' = e ∧ B' = B)) ∧ pcAt D P ins (pcRun D P code) pc cur k cs jn rn' e' B' = true := by
  rw [pcRun_cons_eq] at h
  cases hpe : Nat.beq pc e
  · rw [hpe, Bool.cond_false] at h
    exact ⟨rn, e, B, .inr ⟨beq_f hpe, rfl, rfl, rfl⟩, h⟩
  · rw [hpe, Bool.cond_true, natSeq_eq, natSeq_eq] at h
    refine ⟨_, _, _, .inl ⟨beq_t hpe, rfl, ?_, run_b _ _⟩, h⟩
    show _ = bif Nat.blt (rn + 1) D.L.nr then (D.L.run (rn + 1)).x else D.L.n
    rw [run_x]

/-- **The stream's offsets pass their lanes**, each in its run's block, from a chunk state and a
run state that hold. -/
theorem pcRun_sound (hL : D.L.ok = true) : ∀ (code : List OffsetInstruction) (pc cur k : ℕ) (cs : List ℕ)
    (jn rn e B : ℕ), pcRun D P code pc cur k cs jn rn e B = true → ChunkAt D.T.pcs pc cur k cs →
    (pc < D.L.n → RunAt D.L pc rn e B) →
    ∀ i (hi : i < code.length), pc + i < D.L.n → ∃ jn' r, D.L.InRun r (pc + i) ∧
      laneOk D P (pc + i) jn' (D.L.run r).b (Chunks.lane D.T.pcs 64 64 (pc + i)) code[i] = true
  | [], _, _, _, _, _, _, _, _, _, _, _, i, hi, _ => absurd hi (Nat.not_lt_zero _)
  | ins :: code, pc, cur, k, cs, jn, rn, e, B, h, hc, hr, i, hi, hn => by
    obtain ⟨rn', e', B', hst, h⟩ := pcRun_cons h
    obtain ⟨hl, cur', k', cs', jn', hc', h'⟩ := pcAt_spec h hc
    have hpc : pc < D.L.n := by omega
    have hrun : 0 < rn' ∧ D.L.InRun (rn' - 1) pc ∧ e' = D.L.rEnd (rn' - 1) ∧ B' = (D.L.run (rn' - 1)).b := by
      rcases hr hpc with ⟨he, hrn, hx⟩ | ⟨h0, hin, he, hB⟩
      · rcases hst with ⟨-, rfl, rfl, rfl⟩ | ⟨hne, -⟩
        · have := (Local.Layout.run_facts hL hrn).2.1
          rw [Nat.add_sub_cancel]
          exact ⟨by omega, ⟨hrn, by rw [hx], by rw [← hx]; exact this⟩, rfl, rfl⟩
        · exact absurd he hne
      · rcases hst with ⟨he', rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩
        · exfalso
          have h1 := hin.2.2
          rw [← he, ← he'] at h1
          exact lt_irrefl _ h1
        · exact ⟨h0, hin, he, hB⟩
    cases i with
    | zero => exact ⟨jn, rn' - 1, hrun.2.1, by rw [← hrun.2.2.2]; simpa using hl⟩
    | succ i =>
      have hr' : pc + 1 < D.L.n → RunAt D.L (pc + 1) rn' e' B' := by
        intro hn'
        obtain ⟨h0, ⟨hrn, hx, hlt⟩, he, hB⟩ := hrun
        by_cases hend : pc + 1 = e'
        · left
          have hlt' : rn' - 1 + 1 < D.L.nr := by
            by_contra hc
            rw [Local.Layout.rEnd_last hc] at he
            omega
          refine ⟨hend, by omega, ?_⟩
          rw [he, Local.Layout.rEnd_succ hlt', show rn' - 1 + 1 = rn' by omega] at hend
          exact hend.symm
        · right
          exact ⟨h0, ⟨hrn, by omega, by omega⟩, he, hB⟩
      have := pcRun_sound hL code (pc + 1) cur' k' cs' jn' rn' e' B' h' hc' hr' i
        (by simp only [List.length_cons] at hi; omega) (by omega)
      rw [show pc + 1 + i = pc + (i + 1) by omega] at this
      simpa using this

theorem runAtB_sound {L : Local.Layout} {pc rn e B : ℕ} (h : runAtB L pc rn e B = true) : RunAt L pc rn e B := by
  simp only [runAtB, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  · exact .inl ⟨h1, h2, h3⟩
  · exact .inr ⟨h1, ⟨h2, h3, h4⟩, h5, h6⟩

/-- A lane that passes in its run's block gives the offset's justification. -/
theorem offJust_of_lane {f : CompiledFunction} {i : ℕ}
    (h : ∀ ins, f.chunks.flatten[i]? = some ins → ∃ jn r, D.L.InRun r i ∧
      laneOk D P i jn (D.L.run r).b (Chunks.lane D.T.pcs 64 64 i) ins = true) : OffJust D P f i := by
  intro ins hins
  obtain ⟨jn, r, hr, hl⟩ := h ins hins
  refine ⟨r, hr, ?_, fun L fp hF ↦ ?_⟩
  · unfold laneOk at hl
    simp only [natSeq_eq, Bool.and_eq_true] at hl
    rw [← beq_t hl.1, bits_fld]; rfl
  · have := (laneOk_sound hF hl).2
    rw [bits_fld] at this
    exact this

end Stream


/-! ## A function's offsets -/

section Fn

variable {D : CD} {P : PowTree} {f : CompiledFunction}

/-- **The whole function's check justifies every offset of its layout.** -/
theorem pcOk_sound (hL : D.L.ok = true) (h : pcOk D P f = true) : ∀ i < D.L.n, OffJust D P f i := by
  intro i hi
  refine offJust_of_lane fun ins hins ↦ ?_
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hins
  have := pcRun_sound hL f.chunks.flatten 0 0 0 D.T.pcs 0 0 0 0 h
    (.inl ⟨rfl, rfl, by simp⟩)
    (fun hn ↦ .inl ⟨rfl, Local.Layout.nr_pos hL, (Local.Layout.run_facts hL (Local.Layout.nr_pos hL)).1 rfl⟩)
    i hlt (by omega)
  simp only [Nat.zero_add, hget] at this
  exact this

/-- A range's code is the code's slice. -/
theorem codeRange_eq (hf : f.WellChunked) (a n : ℕ) : codeRange f a n = (f.chunks.flatten.drop a).take n := by
  rw [B2C.drop_flatten_chunked (by decide) hf a]; rfl

/-- **A range's check justifies its offsets**, from a starting state at a multiple of `64` that
holds. -/
theorem pcRange_sound (hL : D.L.ok = true) (hf : f.WellChunked) {a n jn rn e B : ℕ} (ha : a % 64 = 0)
    (hs : RunAt D.L a rn e B) (h : pcRange D P f a n jn rn e B = true) :
    ∀ i, a ≤ i → i < a + n → i < D.L.n → OffJust D P f i := by
  intro i h1 h2 hi
  unfold pcRange at h
  rw [codeRange_eq hf] at h
  refine offJust_of_lane fun ins hins ↦ ?_
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hins
  have hlen : i - a < ((f.chunks.flatten.drop a).take n).length := by
    simp only [List.length_take, List.length_drop]; omega
  have := pcRun_sound hL _ a 0 0 _ jn rn e B h (.inl ⟨ha, rfl, rfl⟩) (fun _ ↦ hs) (i - a) hlen (by omega)
  rw [show a + (i - a) = i by omega] at this
  have hg : ((f.chunks.flatten.drop a).take n)[i - a] = ins := by
    rw [List.getElem_take, List.getElem_drop, ← hget]; congr 1; omega
  rw [hg] at this
  exact this

/-- **The checks of consecutive ranges covering the layout justify every offset**: `cutsCover`
(decided) from `a`, and each range's `pcRange`. -/
theorem offJust_of_cuts (hL : D.L.ok = true) (hf : f.WellChunked) : ∀ (cuts : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (a : ℕ),
    cutsCover D.L a cuts = true →
    (∀ c ∈ cuts, pcRange D P f c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 = true) →
    ∀ i, a ≤ i → i < D.L.n → OffJust D P f i
  | [], a, h, _, i, h1, h2 => by
    simp only [cutsCover, Nat.ble_eq] at h; omega
  | c :: cs, a, h, hr, i, h1, h2 => by
    simp only [cutsCover, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hc, h64⟩, hs⟩, hcs⟩ := h
    by_cases hi : i < a + c.2.1
    · have := hr c List.mem_cons_self
      rw [beq_t hc] at this
      exact pcRange_sound hL hf (beq_t h64) (runAtB_sound hs) this i h1 hi h2
    · exact offJust_of_cuts hL hf cs _ hcs (fun c' hc' ↦ hr c' (List.mem_cons_of_mem _ hc')) i (by omega) h2

end Fn

end

end LeanVM.Guest.B2C.Cplc
