module

public import ProverAsm.Runtime.Sites.BlocksLink
public import ProverAsm.Model.KeccakGkr.Witness.Equiv

/-!
# What a task of `run`'s trampoline writes is the model's column

`witness::run`'s trampoline writes, in task `g`, block `g`'s words of every slot of the committed
column. The machine proof (`ProverAsm.Witness.X64.Tramp.Run`) gives those words as the `lanes`
closure leaves them (`LanesPost`: bit `c` of word `z` is bit `z` of a state word) or as the padding
lanes copied (`PadPost`); `run_site` asks for them as the bytes of `runVal`, the model's
`writeCommitted` column (`ProverAsm.Runtime.Sites.BlocksLink`). This module joins the two:

- `block_word`: the word that the `lanes` closure commits for segment `mm`, lane `l`, word `w` and
  row `z` of block `g`, from the state after `depth·mm` rounds of the block's inputs, is the model's
  column word at slot `25·mm + l` and instance `512·g + 64·w + z`;
- `pad_word`: a padding block's word, the padding lanes' word of its slot, is the model's column
  word at an instance past the inputs;
- `decodeInputs_block`: the instances a block task reads are the model's `blockInputs`;
- `WordAt.byte`, `colBlock_bytes`: block `g`'s words of the column, each a `WordAt`, are the bytes
  `wordByte` that `blocksEff` writes.
-/

namespace ProverAsm.Witness.X64.Tramp

open NativeRustcX64 ProverAsm.Runtime
open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Witness

@[expose] public section

/-! ## Bytes of a word -/

/-- Digit `i` of a little-endian sum of digits below `256`. -/
theorem digit_sum (f : Nat → Nat) (hf : ∀ j, f j < 256) : ∀ n, ∀ i < n,
    ((List.range n).map fun j ↦ f j * 256 ^ j).sum / 256 ^ i % 256 = f i
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi => by
    have hlt : ∀ n, ((List.range n).map fun j ↦ f j * 256 ^ j).sum < 256 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, Nat.pow_succ]
        have h1 : f n * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by have := hf n; omega)
        generalize 256 ^ n = X at *
        generalize f n * X = Y at *
        omega
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hin : i = n
    · subst hin
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (n := i) (by decide : 0 < 256)),
        Nat.div_eq_of_lt (hlt i), Nat.zero_add, Nat.mod_eq_of_lt (hf i)]
    · have hi' : i < n := by omega
      have hp : 256 ^ n = 256 ^ i * 256 ^ (n - i) := by
        rw [← Nat.pow_add]; congr 1; omega
      obtain ⟨e, he⟩ : ∃ e, n - i = e + 1 := ⟨n - i - 1, by omega⟩
      have hq : f n * 256 ^ n = 256 ^ i * (256 * (256 ^ e * f n)) := by
        rw [hp, he, Nat.pow_succ, Nat.mul_comm (256 ^ e) 256, Nat.mul_comm (f n), Nat.mul_assoc, Nat.mul_assoc 256]
      rw [hq, Nat.add_mul_div_left _ _ (Nat.pow_pos (n := i) (by decide : 0 < 256)), Nat.add_mul_mod_self_left]
      exact digit_sum f hf n i hi'

/-- **A byte of a word**: byte `i` of a word `v` at `a` is digit `i` of `v`. -/
theorem WordAt.byte {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) {i : Nat}
    (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat (v / 256 ^ i)) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.1 i hi)
  rw [hb]
  have hsum := h.2
  unfold wordOf at hsum
  have hf : ∀ j, ((d.get? (a + BitVec.ofNat 64 j)).getD 0).toNat < 256 := fun j ↦ UInt8.toNat_lt _
  have hd := digit_sum (fun j ↦ ((d.get? (a + BitVec.ofNat 64 j)).getD 0).toNat) hf n i hi
  rw [hsum, hb] at hd
  simp only [Option.getD_some] at hd
  congr 1
  apply UInt8.toNat_inj.mp
  rw [← hd]
  simp

/-- **Block `g` of a column, word by word**: if each of block `g`'s words of every slot holds `f`,
every byte of block `g`'s ranges of the column is `wordByte` of `f`. -/
theorem colBlock_bytes {d : DataMem} {col : BitVec 64} {slots nBlocks g : Nat} {f : Nat → UInt64}
    (hw : col.toNat + 8 * (slots * (512 * nBlocks)) ≤ 2 ^ 64) (hg : g < nBlocks)
    (h : ∀ s < slots, ∀ i < 512, WordAt d (col + BitVec.ofNat 64 (8 * (s * (512 * nBlocks) + 512 * g + i))) 8
      (f (s * (512 * nBlocks) + 512 * g + i)).toNat)
    {p : BitVec 64} (hp : InRanges ((colBuf col slots nBlocks).ranges g) p) :
    d.get? p = some (wordByte col f p) := by
  simp only [Buf.ranges, colBuf, hg, ↓reduceIte] at hp
  obtain ⟨a, ha, k, hk, he⟩ := (inRanges_stride rfl hg hw).1 hp
  have hx : p = col + BitVec.ofNat 64 (8 * (a * (512 * nBlocks) + 512 * g + k / 8)) +
      BitVec.ofNat 64 (k % 8) := by
    have hst := stride_le (M := 512 * nBlocks) (L := 512) rfl ha hg
    have h1 := BitVec.toNat_sub p col
    rw [he] at h1
    have hpl := p.isLt
    have hcl := col.isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    generalize a * (512 * nBlocks) = A at *
    generalize slots * (512 * nBlocks) = B at *
    omega
  rw [hx, WordAt.byte (h a ha (k / 8) (by omega)) (by omega)]
  unfold wordByte
  congr 1
  have hoff : (col + BitVec.ofNat 64 (8 * (a * (512 * nBlocks) + 512 * g + k / 8)) +
      BitVec.ofNat 64 (k % 8) - col).toNat = 8 * (a * (512 * nBlocks) + 512 * g + k / 8) + k % 8 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact toNat_add_ofNat_sub (by have := stride_le (M := 512 * nBlocks) (L := 512) rfl ha hg; omega)
  rw [hoff, show (8 * (a * (512 * nBlocks) + 512 * g + k / 8) + k % 8) / 8 =
    a * (512 * nBlocks) + 512 * g + k / 8 by omega,
    show (8 * (a * (512 * nBlocks) + 512 * g + k / 8) + k % 8) % 8 = k % 8 by omega, byteOf,
    UInt64.toNat_toBitVec]

/-! ## The model's words -/

/-- **A committed word of a block** is the model's: the word whose bit `c` is bit `z` of the state
word `8·(64·l + c) + w` after `depth·mm` rounds of block `g`'s inputs is the column word of slot
`25·mm + l` at instance `512·g + 64·w + z`. -/
theorem block_word {shape : Shape} (hv : shape.Valid) {inputs : Array KeccakState}
    {g mm l w z : Nat} (hg : g < shape.nBlocks) (hs : 25 * mm + l < shape.slots) (hl : l < 25)
    (hw : w < 8) (hz : z < 64) {v : UInt64}
    (hbits : ∀ c < 64, v.toBitVec.getLsbD c =
      ((states (blockInputs inputs g) (shape.depth * mm)).1 (8 * (64 * l + c) + w)).toBitVec.getLsbD z)
    (committed : Model.KeccakGkr.Witness.Buf) (len : Nat) (fresh : Model.KeccakGkr.Witness.Buf) :
    v = writeCommitted shape inputs committed len fresh
      ((25 * mm + l) * shape.n + (512 * g + 64 * w + z)) := by
  have hn := shape.n_eq hv
  have hmm : (25 * mm + l) / 25 = mm := by omega
  have hl' : (25 * mm + l) % 25 = l := by omega
  rw [writeCommitted_col hv committed len fresh hs (by rw [hn]; omega), hmm, hl']
  have hr : shape.depth * mm ≤ 24 := by
    have := (seg_of_slot hv hs).1
    rw [hmm] at this
    omega
  apply UInt64.eq_of_bits
  intro c hc
  rw [hbits c hc, ((states_sliced _ _ hr).1 (64 * l + c) (by omega) w hw z hz)]
  dsimp only
  rw [inputOf_blockInputs _ _ (by omega), bitOf_lane _ _ hc,
    show g * 512 + (64 * w + z) = 512 * g + 64 * w + z by omega]

/-- **A padding word** is the model's: the padding lanes' word `512·s + i`, as the model's padding
block (`blockLanesInto` of no inputs) holds it, is the column word of slot `s` at instance
`512·g + i`, for a block `g` past the inputs. -/
theorem pad_word {shape : Shape} (hv : shape.Valid) {inputs : Array KeccakState} {g s i : Nat}
    (hg : g < shape.nBlocks) (hgw : (inputs.size + 511) / 512 ≤ g) (hs : s < shape.slots)
    (hi : i < 512) (m : Mem) (committed : Model.KeccakGkr.Witness.Buf) (len : Nat) (fresh : Model.KeccakGkr.Witness.Buf) :
    (blockLanesInto shape.depth #[] none m).col (s * 512 + i) =
      writeCommitted shape inputs committed len fresh (s * shape.n + (512 * g + i)) := by
  have hn := shape.n_eq hv
  rw [blockLanesInto_col hv (fun sl h ↦ by cases h) m hs hi,
    writeCommitted_col hv committed len fresh hs (by rw [hn]; omega), inputOf_ge (by omega)]

/-! ## A block's inputs -/

/-- **A block task's inputs**: the `nb` instances from instance `512·g` of `inputs`, as the task
reads them, are the model's `blockInputs` of block `g`. -/
theorem decodeInputs_block (inp : BitVec 64) {N g nb : Nat} (d : DataMem)
    (hnb : nb = min 512 (N - 512 * g)) :
    decodeInputs (inp + BitVec.ofNat 64 (102400 * g)) nb d =
      blockInputs (decodeInputs inp N d) g := by
  unfold blockInputs decodeInputs
  apply Array.ext
  · simp only [Array.size_ofFn, Array.size_extract]
    omega
  · intro j h1 h2
    simp only [Array.size_ofFn] at h1
    simp only [Array.getElem_ofFn, Array.getElem_extract]
    congr 1
    funext l
    congr 2
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega

end

end ProverAsm.Witness.X64.Tramp
