module

public import ProverAsm.Model.Witness.Columns.Bufs
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum

/-!
# The stages of `build`

Each stage of `build` writes only the target's words (`Stage`), and writes every slot of its
windows: the stack's tail (`zeroTail_stage`), the committed states (`placeFold_stage`), the
tables' windows (`fillTables_stage`), the memory image's four columns on either path
(`fillMemorySmall_stage`, `fillMemoryLarge_stage`), the bytecode counters (`fillBytecode_stage`).
A loop of stages covers what each covers (`Stage.fold_cover`).
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

namespace Bufs

variable {T : Buf → Nat → K}

/-- **A loop of stages** is a stage, and covers every slot one of its iterations covers. -/
theorem Stage.fold_cover (b : Bufs) (n : Nat) (f : Nat → Bufs → Bufs) (S : Nat → Buf → Nat → Prop)
    (h : ∀ i < n, ∀ a, Stage T b a → Stage T a (f i a) ∧ ∀ buf p, S i buf p → ((f i a).get buf p).isSome) :
    Stage T b (Nat.fold n (fun i _ a ↦ f i a) b) ∧
      ∀ i < n, ∀ buf p, S i buf p → ((Nat.fold n (fun i _ a ↦ f i a) b).get buf p).isSome := by
  have := fold_inv (fun i a ↦ Stage T b a ∧ ∀ i' < i, ∀ buf p, S i' buf p → (a.get buf p).isSome)
    n (fun i _ a ↦ f i a) b ⟨Stage.refl T b, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    fun i hi a ⟨ha, hc⟩ ↦ by
      obtain ⟨h1, h2⟩ := h i hi a ha
      refine ⟨ha.trans h1, fun i' hi' buf p hS ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
      · exact h1.mono buf p (hc i' hlt buf p hS)
      · exact h2 buf p hS
  exact ⟨this.1, this.2⟩

/-- A run of writes covers its slots in bounds. -/
theorem writeRun_cover (b : Bufs) (w : Win) (n : Nat) (val : Nat → K) (p : Nat)
    (h1 : w.off ≤ p) (h2 : p < w.off + n) (h3 : p < b.len w.buf) :
    ((b.writeRun w n val).get w.buf p).isSome := by
  rw [get_writeRun]; simp [h1, h2, h3]

/-- A write covers its slot in bounds. -/
theorem write_cover (b : Bufs) (w : Win) (j : Nat) (v : K) (h : w.off + j < b.len w.buf) :
    ((b.write w j v).get w.buf (w.off + j)).isSome := by
  rw [get_write]; simp [h]

end Bufs

open Bufs

variable {T : Buf → Nat → K}

/-- An index below `n` is in one of the `⌈n / d⌉` chunks of `d`. -/
theorem div_lt_ceil {d x n : Nat} (hd : 0 < d) (hx : x < n) : x / d < (n + d - 1) / d := by
  have h1 : (n + d - 1) / d = (n - 1) / d + 1 := by
    rw [show n + d - 1 = n - 1 + d by omega, Nat.add_div_right _ hd]
  have h2 := Nat.div_le_div_right (c := d) (show x ≤ n - 1 by omega)
  omega

/-- **`split_stack`'s zeroing** writes zeros from `start`, and covers the stack from there. -/
theorem zeroTail_stage (b : Bufs) (start : Nat)
    (hT : ∀ p, start ≤ p → p < b.q.size → T .stack p = 0) :
    Stage T b (zeroTail b start) ∧
      ∀ p, start ≤ p → p < b.q.size → ((zeroTail b start).get .stack p).isSome := by
  have hfc : 0 < fillChunk := by decide
  let n := b.q.size - start
  obtain ⟨hs, hcov⟩ := Stage.fold_cover (T := T) b ((n + fillChunk - 1) / fillChunk)
    (zeroChunk start n)
    (fun c buf p ↦ buf = .stack ∧ start + c * fillChunk ≤ p ∧
      p < start + c * fillChunk + min fillChunk (n - c * fillChunk) ∧ p < b.q.size)
    fun c _ a ha ↦ by
      have hlen : a.len .stack = b.q.size := ha.len .stack
      refine ⟨Stage.writeRun a fun j _ hj ↦ (hT (start + c * fillChunk + j)
        (by omega) (by rw [← hlen]; exact hj)).symm, fun buf p ⟨hb, h1, h2, h3⟩ ↦ ?_⟩
      subst hb
      exact writeRun_cover a ⟨.stack, start + c * fillChunk, min fillChunk (n - c * fillChunk)⟩
        _ _ p h1 h2 (by rw [hlen]; exact h3)
  refine ⟨hs, fun p h1 h2 ↦ hcov ((p - start) / fillChunk) ?_ .stack p ⟨rfl, ?_, ?_, h2⟩⟩
  · exact div_lt_ceil hfc (by omega)
  · have := Nat.div_mul_le_self (p - start) fillChunk; omega
  · have h4 := Nat.div_add_mod (p - start) fillChunk
    have h5 := Nat.mod_lt (p - start) hfc
    rw [Nat.mul_comm] at h4
    omega

/-- One step's slots of the committed states. -/
theorem placeStep_stage (b : Bufs) (w : Win) (n : Nat) (v : Vector K qkeccakSlots) (x : Nat)
    (hT : ∀ (k : Nat) (hk : k < qkeccakSlots), w.off + (k * n + x) < b.len w.buf →
      v[k] = T w.buf (w.off + (k * n + x))) :
    Stage T b (placeStep w n v x b) ∧ ∀ k < qkeccakSlots, w.off + (k * n + x) < b.len w.buf →
      ((placeStep w n v x b).get w.buf (w.off + (k * n + x))).isSome := by
  refine (fold_inv (fun i a ↦ Stage T b a ∧ ∀ k < i, w.off + (k * n + x) < b.len w.buf →
      (a.get w.buf (w.off + (k * n + x))).isSome) qkeccakSlots _ b
    ⟨Stage.refl T b, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩ fun k hk a ⟨ha, hc⟩ ↦ ?_)
  have h1 : Stage T a (a.write w (k * n + x) v[k]) :=
    Stage.write a fun hl ↦ hT k hk (by rw [← ha.len]; exact hl)
  refine ⟨ha.trans h1, fun k' hk' hl ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | rfl
  · exact h1.mono _ _ (hc k' hlt hl)
  · exact write_cover a w _ _ (by rw [ha.len]; exact hl)

/-- **`Blocks::place`** writes the states' slots, and covers them. -/
theorem place_stage (b : Bufs) (w : Win) (n : Nat) (vals : Nat → Vector K qkeccakSlots)
    (hT : ∀ x < n, ∀ (k : Nat) (hk : k < qkeccakSlots), w.off + (k * n + x) < b.len w.buf →
      (vals x)[k] = T w.buf (w.off + (k * n + x))) :
    Stage T b (Nat.fold n (fun x _ b ↦ placeStep w n (vals x) x b) b) ∧ ∀ x < n, ∀ k < qkeccakSlots,
      w.off + (k * n + x) < b.len w.buf →
      ((Nat.fold n (fun x _ b ↦ placeStep w n (vals x) x b) b).get w.buf (w.off + (k * n + x))).isSome := by
  obtain ⟨hs, hcov⟩ := Stage.fold_cover (T := T) b n (fun x a ↦ placeStep w n (vals x) x a)
    (fun x buf p ↦ buf = w.buf ∧ ∃ k < qkeccakSlots, p = w.off + (k * n + x) ∧ p < b.len w.buf)
    fun x hx a ha ↦ by
      obtain ⟨h1, h2⟩ := placeStep_stage (T := T) a w n (vals x) x fun k hk hl ↦
        hT x hx k hk (by rw [← ha.len]; exact hl)
      exact ⟨h1, fun buf p ⟨hb, k, hk, hp, hl⟩ ↦ by
        subst hb hp; exact h2 k hk (by rw [ha.len]; exact hl)⟩
  exact ⟨hs, fun x hx k hk hl ↦ hcov x hx _ _ ⟨rfl, k, hk, rfl, hl⟩⟩

/-- The window of local column `i` of table `t`. -/
abbrev tableWin (wins : Array Win) (t i : Nat) : Win := wins.getD (globalColumnBases.getD t 0 + i) Win.empty

/-- **`fill_table` for every table** writes each window's slots, and covers them. -/
theorem fillTables_stage (b : Bufs) (wins : Array Win) (fill : Nat → Nat → Array K)
    (hT : ∀ t < 6, ∀ i < tableWidths.getD t 0, ∀ j < (tableWin wins t i).len,
      (tableWin wins t i).off + j < b.len (tableWin wins t i).buf →
      (fill t i).getD j 0 = T (tableWin wins t i).buf ((tableWin wins t i).off + j)) :
    Stage T b (fillTables b wins fill) ∧ ∀ t < 6, ∀ i < tableWidths.getD t 0,
      ∀ j < (tableWin wins t i).len, (tableWin wins t i).off + j < b.len (tableWin wins t i).buf →
      ((fillTables b wins fill).get (tableWin wins t i).buf ((tableWin wins t i).off + j)).isSome := by
  obtain ⟨hs, hcov⟩ := Stage.fold_cover (T := T) b 6 (fillTable wins fill)
    (fun t buf p ↦ ∃ i < tableWidths.getD t 0, ∃ j < (tableWin wins t i).len,
      buf = (tableWin wins t i).buf ∧ p = (tableWin wins t i).off + j ∧
      p < b.len (tableWin wins t i).buf)
    fun t ht a ha ↦ by
      obtain ⟨hs', hc'⟩ := Stage.fold_cover (T := T) a (tableWidths.getD t 0) (fillColumn wins fill t)
        (fun i buf p ↦ ∃ j < (tableWin wins t i).len, buf = (tableWin wins t i).buf ∧
          p = (tableWin wins t i).off + j ∧ p < b.len (tableWin wins t i).buf)
        fun i hi a' ha' ↦ ⟨Stage.writeRun a' fun j hj hl ↦
            hT t ht i hi j hj (by rw [← ha.len, ← ha'.len]; exact hl),
          fun buf p ⟨j, hj, hb, hp, hl⟩ ↦ by
            subst hb hp
            exact writeRun_cover a' (tableWin wins t i) (tableWin wins t i).len _ _ (by omega) (by omega)
              (by rw [ha'.len, ha.len]; exact hl)⟩
      exact ⟨hs', fun buf p ⟨i, hi, hrest⟩ ↦ hc' i hi buf p hrest⟩
  exact ⟨hs, fun t ht i hi j hj hl ↦ hcov t ht _ _ ⟨i, hi, j, hj, rfl, rfl, hl⟩⟩

/-- The value of cell `i` in column `c`, read through its own page. -/
def memValue (gpow : Array K) (mem : Memory) (i c : Nat) (hc : c < 4) : K :=
  (cellValues gpow (mem.page (i >>> pageLog)) i)[c]

/-- The slot of cell `i` in the window of memory column `c`, in bounds. -/
def MemSlot (b : Bufs) (wins : Array Win) (i : Nat) (buf : Buf) (p : Nat) : Prop :=
  ∃ c < 4, buf = (wins.getD c Win.empty).buf ∧ p = (wins.getD c Win.empty).off + i ∧
    p < b.len (wins.getD c Win.empty).buf

/-- The memory's targets: cell `i`'s values at its slots. -/
def MemTarget (T : Buf → Nat → K) (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : Memory)
    (i : Nat) : Prop :=
  ∀ (c : Nat) (hc : c < 4), (wins.getD c Win.empty).off + i < b.len (wins.getD c Win.empty).buf →
    memValue gpow mem i c hc = T (wins.getD c Win.empty).buf ((wins.getD c Win.empty).off + i)

theorem MemSlot.of_stage {b a : Bufs} (ha : Stage T b a) {wins : Array Win} {i : Nat} {buf : Buf}
    {p : Nat} (h : MemSlot b wins i buf p) : MemSlot a wins i buf p := by
  obtain ⟨c, hc, h1, h2, h3⟩ := h
  exact ⟨c, hc, h1, h2, by rw [ha.len]; exact h3⟩

/-- **Cell `i`'s four values**, read through `page`, which holds its cell. -/
theorem writeCell_stage (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : Memory)
    (page : Option (Array Cell)) (i : Nat) (hpage : page = mem.page (i >>> pageLog))
    (hT : MemTarget T b wins gpow mem i) :
    Stage T b (writeCell b wins gpow page i) ∧ ∀ buf p, MemSlot b wins i buf p →
      ((writeCell b wins gpow page i).get buf p).isSome := by
  refine (fold_inv (fun k a ↦ Stage T b a ∧ ∀ c < k, ∀ buf p, buf = (wins.getD c Win.empty).buf →
      p = (wins.getD c Win.empty).off + i → p < b.len (wins.getD c Win.empty).buf →
      (a.get buf p).isSome) 4 _ b
    ⟨Stage.refl T b, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩ fun c hc a ⟨ha, hcov⟩ ↦ ?_).imp id
    fun h buf p ⟨c, hc, h1, h2, h3⟩ ↦ h c hc buf p h1 h2 h3
  have h1 : Stage T a (a.write (wins.getD c Win.empty) i (cellValues gpow page i)[c]) :=
    Stage.write a fun hl ↦ by
      have := hT c hc (by rw [← ha.len]; exact hl)
      rwa [memValue, ← hpage] at this
  refine ⟨ha.trans h1, fun c' hc' buf p hb hp hl ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hlt | rfl
  · exact h1.mono _ _ (hcov c' hlt buf p hb hp hl)
  · subst hb hp; exact write_cover a _ _ _ (by rw [ha.len]; exact hl)

/-- **The memory image's columns, a cell at a time**: in a memory smaller than a block, every cell
is in page `0`. -/
theorem fillMemorySmall_stage (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : Memory)
    (hsmall : mem.len < block) (hT : ∀ i < mem.len, MemTarget T b wins gpow mem i) :
    Stage T b (fillMemorySmall b wins gpow mem) ∧ ∀ i < mem.len, ∀ buf p, MemSlot b wins i buf p →
      ((fillMemorySmall b wins gpow mem).get buf p).isSome := by
  have hpage : ∀ i < mem.len, i >>> pageLog = 0 := fun i hi ↦ by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (by simp only [pageLog, block] at *; omega)
  obtain ⟨hs, hcov⟩ := Stage.fold_cover (T := T) b mem.len (fun i a ↦ writeCell a wins gpow (mem.page 0) i)
    (fun i buf p ↦ MemSlot b wins i buf p)
    fun i hi a ha ↦ by
      obtain ⟨h1, h2⟩ := writeCell_stage (T := T) a wins gpow mem (mem.page 0) i (by rw [hpage i hi])
        fun c hc hl ↦ hT i hi c hc (by rw [← ha.len]; exact hl)
      exact ⟨h1, fun buf p hS ↦ h2 buf p (hS.of_stage ha)⟩
  exact ⟨hs, hcov⟩

/-- A cache line from `pos` within a block writes its cells' values, and covers them. -/
theorem fillLine_stage (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : Memory)
    (page : Option (Array Cell)) (pos : Nat)
    (hpage : ∀ j < line, page = mem.page ((pos + j) >>> pageLog))
    (hT : ∀ j < line, MemTarget T b wins gpow mem (pos + j)) :
    Stage T b (fillLine wins (lineValues gpow page pos) pos b) ∧ ∀ j < line, ∀ buf p,
      MemSlot b wins (pos + j) buf p → ((fillLine wins (lineValues gpow page pos) pos b).get buf p).isSome := by
  obtain ⟨hs, hcov⟩ := Stage.fold_cover (T := T) b 4
    (fun c a ↦ Nat.fold line (fun j hj a ↦ a.write (wins.getD c Win.empty) (pos + j)
      (lineValues gpow page pos)[c]![j]!) a)
    (fun c buf p ↦ ∃ j < line, buf = (wins.getD c Win.empty).buf ∧
      p = (wins.getD c Win.empty).off + (pos + j) ∧ p < b.len (wins.getD c Win.empty).buf)
    fun c hc a ha ↦ by
      obtain ⟨hs', hc'⟩ := Stage.fold_cover (T := T) a line
        (fun j a ↦ a.write (wins.getD c Win.empty) (pos + j) (lineValues gpow page pos)[c]![j]!)
        (fun j buf p ↦ buf = (wins.getD c Win.empty).buf ∧
          p = (wins.getD c Win.empty).off + (pos + j) ∧ p < b.len (wins.getD c Win.empty).buf)
        fun j hj a' ha' ↦ ⟨Stage.write a' fun hl ↦ by
            have := hT j hj c hc (by rw [← ha.len, ← ha'.len]; exact hl)
            rw [memValue, ← hpage j hj] at this
            rw [← this]
            simp [lineValues, hc, hj],
          fun buf p ⟨hb, hp, hl⟩ ↦ by
            subst hb hp; exact write_cover a' _ _ _ (by rw [ha'.len, ha.len]; exact hl)⟩
      exact ⟨hs', fun buf p ⟨j, hj, hrest⟩ ↦ hc' j hj buf p hrest⟩
  have heq : fillLine wins (lineValues gpow page pos) pos b = Nat.fold 4 (fun c _ a ↦
      Nat.fold line (fun j hj a ↦ a.write (wins.getD c Win.empty) (pos + j)
        (lineValues gpow page pos)[c]![j]!) a) b := by
    unfold fillLine
    congr 1; funext c hc a; congr 1; funext j hj a
    simp [hc, hj]
  rw [heq]
  exact ⟨hs, fun j hj buf p ⟨c, hc, hb, hp, hl⟩ ↦ hcov c hc buf p ⟨j, hj, hb, hp, hl⟩⟩

/-- Block `blk` of the memory writes its cells, read through their page, and covers them. -/
theorem fillBlock_stage (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : Memory) (blk : Nat)
    (hT : ∀ r < block, MemTarget T b wins gpow mem (blk * block + r)) :
    Stage T b (fillBlock b wins gpow mem blk) ∧ ∀ r < block, ∀ buf p,
      MemSlot b wins (blk * block + r) buf p → ((fillBlock b wins gpow mem blk).get buf p).isSome := by
  have hpage : ∀ r < block, (blk * block + r) >>> pageLog = (blk * block) >>> pageLog := fun r hr ↦ by
    simp only [Nat.shiftRight_eq_div_pow, pageLog, block] at hr ⊢
    omega
  obtain ⟨hs, hcov⟩ := Stage.fold_cover (T := T) b (block / line)
    (fun l a ↦ fillLine wins (lineValues gpow (mem.page ((blk * block) >>> pageLog))
      (blk * block + l * line)) (blk * block + l * line) a)
    (fun l buf p ↦ ∃ j < line, MemSlot b wins (blk * block + l * line + j) buf p)
    fun l hl a ha ↦ by
      have hr : ∀ j < line, l * line + j < block := fun j hj ↦ by
        simp only [line, block] at hl hj ⊢; omega
      obtain ⟨h1, h2⟩ := fillLine_stage (T := T) a wins gpow mem _ (blk * block + l * line)
        (fun j hj ↦ by rw [Nat.add_assoc, hpage _ (hr j hj)])
        (fun j hj c hc hl' ↦ by
          rw [Nat.add_assoc] at hl' ⊢
          exact hT _ (hr j hj) c hc (by rw [← ha.len]; exact hl'))
      exact ⟨h1, fun buf p ⟨j, hj, hS⟩ ↦ h2 j hj buf p (hS.of_stage ha)⟩
  refine ⟨hs, fun r hr buf p hS ↦ hcov (r / line) (by simp only [line, block] at hr ⊢; omega) buf p
    ⟨r % line, Nat.mod_lt _ (by decide), ?_⟩⟩
  rwa [Nat.add_assoc, Nat.div_add_mod' r line]

/-- **The memory image's columns, a block at a time**, `chunk` blocks per chunk: every cell of a
memory of whole blocks is written. -/
theorem fillMemoryLarge_stage (chunk : Nat) (hchunk : 0 < chunk) (b : Bufs) (wins : Array Win)
    (gpow : Array K) (mem : Memory) (hdvd : block ∣ mem.len)
    (hT : ∀ i < mem.len, MemTarget T b wins gpow mem i) :
    Stage T b (fillMemoryLarge chunk b wins gpow mem) ∧ ∀ i < mem.len, ∀ buf p,
      MemSlot b wins i buf p → ((fillMemoryLarge chunk b wins gpow mem).get buf p).isSome := by
  obtain ⟨m, hm⟩ := hdvd
  have hn : mem.len / block = m := by rw [hm, Nat.mul_div_cancel_left _ (by decide)]
  unfold fillMemoryLarge
  dsimp only
  generalize hm' : mem.len / block = m'
  rw [hn] at hm'
  subst hm'
  obtain ⟨hs, hcov⟩ := Stage.fold_cover (T := T) b ((m + chunk - 1) / chunk)
    (fillBlocks chunk m wins gpow mem)
    (fun k buf p ↦ ∃ d < min chunk (m - k * chunk), ∃ r < block,
      MemSlot b wins ((k * chunk + d) * block + r) buf p)
    fun k hk a ha ↦ by
      obtain ⟨hs', hc'⟩ := Stage.fold_cover (T := T) a (min chunk (m - k * chunk))
        (fun d a ↦ fillBlock a wins gpow mem (k * chunk + d))
        (fun d buf p ↦ ∃ r < block, MemSlot b wins ((k * chunk + d) * block + r) buf p)
        fun d hd a' ha' ↦ by
          have hblk : k * chunk + d < m := by omega
          obtain ⟨h1, h2⟩ := fillBlock_stage (T := T) a' wins gpow mem (k * chunk + d)
            fun r hr c hc hl ↦ hT _ (by
              rw [hm]
              have := Nat.mul_le_mul_right block (show k * chunk + d + 1 ≤ m by omega)
              rw [Nat.add_one_mul] at this
              rw [Nat.mul_comm block m]; omega) c hc
              (by rw [← ha.len, ← ha'.len]; exact hl)
          exact ⟨h1, fun buf p ⟨r, hr, hS⟩ ↦ h2 r hr buf p ((hS.of_stage ha).of_stage ha')⟩
      exact ⟨hs', fun buf p ⟨d, hd, hrest⟩ ↦ hc' d hd buf p hrest⟩
  refine ⟨hs, fun i hi buf p hS ↦ ?_⟩
  have hblk : i / block < m := by rw [hm] at hi; exact Nat.div_lt_of_lt_mul hi
  have hq := Nat.div_add_mod (i / block) chunk
  have hi' := Nat.div_add_mod i block
  have hk : (i / block) / chunk < (m + chunk - 1) / chunk := div_lt_ceil hchunk hblk
  have hd : (i / block) % chunk < min chunk (m - (i / block) / chunk * chunk) := by
    have := Nat.mod_lt (i / block) hchunk
    rw [Nat.mul_comm] at hq; omega
  refine hcov _ hk buf p ⟨(i / block) % chunk, hd, i % block, Nat.mod_lt _ (by decide), ?_⟩
  rwa [show ((i / block) / chunk * chunk + (i / block) % chunk) * block + i % block = i by
    rw [Nat.mul_comm (i / block / chunk), hq, Nat.mul_comm]; omega]

/-- **The bytecode counters** written through their window, and covered. -/
theorem fillBytecode_stage (b : Bufs) (wins : Array Win) (gpow : Array K) (count : Array Nat)
    (hT : ∀ i < (wins.getD 4 Win.empty).len, (wins.getD 4 Win.empty).off + i <
      b.len (wins.getD 4 Win.empty).buf →
      gpow.getD (count.getD i 0) 0 = T (wins.getD 4 Win.empty).buf ((wins.getD 4 Win.empty).off + i)) :
    Stage T b (fillBytecode b wins gpow count) ∧ ∀ i < (wins.getD 4 Win.empty).len,
      (wins.getD 4 Win.empty).off + i < b.len (wins.getD 4 Win.empty).buf →
      ((fillBytecode b wins gpow count).get (wins.getD 4 Win.empty).buf
        ((wins.getD 4 Win.empty).off + i)).isSome :=
  ⟨Stage.writeRun b hT, fun i hi hl ↦ writeRun_cover b _ _ _ _ (by omega) (by omega) hl⟩

end ProverAsm.Model.Witness.Columns

end
