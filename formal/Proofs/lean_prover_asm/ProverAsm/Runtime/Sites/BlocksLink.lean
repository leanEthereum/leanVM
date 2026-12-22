module

public import ProverAsm.Runtime.BlocksSite
public import ProverAsm.Model.KeccakGkr.Witness.Equiv

/-!
# The block dispatches' buffers are the witness model's

`run_site` and `fromCommitted_site` (`ProverAsm.Runtime.BlocksSite`) leave every byte of the
dispatch's buffers as `val x p`, `x` the inputs that `decode` reads from memory at the start. This
module chooses `decode` and `val` as the Rust's layouts and the witness model
(`ProverAsm.Model.KeccakGkr.Witness`) give them, and reads the buffers' words back:

- `wordByte base f p`: byte `p` of a buffer of words at `base` whose word `i` is `f i`;
  `BufsPost.word`: after a dispatch whose values are those bytes, word `i` of the buffer is `f x i`;
- `run`'s inputs, `25` lanes per instance from `inp` (`decodeInputs`, reading only the inputs'
  bytes: `decodeInputs_congr`), and its values `runVal`, the model's `writeCommitted` column
  (`write_committed` is the one caller of `run`'s dispatch in the pinned prover).
  `run_site_model`: word `s·n + x` of the column is lane `s mod 25` of instance `x` after
  `depth·(s / 25)` rounds (`writeCommitted_col`); `run_site_perm`: it is the model's tasks' column
  in any order of the blocks (`run_perm`);
- `from_committed`'s inputs, the committed column's words from `cm` (`decodeCommitted`,
  `decodeCommitted_congr`), and its values `fromCommittedVal`, the model's extent words
  (`extVal`). `fromCommitted_site_model`: word `(r·written + g)·12800 + k` of the extent is the
  model's block `g`'s round `r` (`image`), whose bits are the states round `r` applies χ to
  (`fromCommitted_site_bits`, by `image_sliced`).

With `decode := decodeInputs inp k` (`Rd := inputsBytes inp k`, `hdec` by `decodeInputs_congr`) and
`val := runVal shape col`, `run_site`'s `BufsPost` is `run_site_model`'s hypothesis; likewise
`from_committed` with `decodeCommitted` and `fromCommittedVal`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr
open LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Words of a buffer -/

/-- Byte `p` of a buffer of words at `base` whose word `i` is `f i`, little-endian. -/
def wordByte (base : BitVec 64) (f : Nat → UInt64) (p : BitVec 64) : UInt8 :=
  byteOf (f ((p - base).toNat / 8)).toBitVec ((p - base).toNat % 8)

theorem toNat_add_ofNat_sub {base : BitVec 64} {k : Nat} (hk : k < 2 ^ 64) :
    (base + BitVec.ofNat 64 k - base).toNat = k := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hk

/-- **A buffer's word after a dispatch**: if `drain` left the buffer `b`'s bytes as `wordByte`
of `f x`, `x` the inputs at the start, word `i` of the buffer is `f x i` when its bytes are outside
the scratch stack, the counter and the heap's scratch. -/
theorem BufsPost.word {bs : List Buf} {I : Type} {decode : DataMem → I}
    {val : I → BitVec 64 → UInt8} {S : Nat} {H : BitVec 64 → Prop} {σ : RtState} {T : Nat}
    {lines : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (h : BufsPost bs decode val S H σ T lines m m') {b : Buf} (hb : b ∈ bs)
    (hw : b.base.toNat + b.size ≤ 2 ^ 64) {f : I → Nat → UInt64}
    (hval : ∀ x p, InRange b.base b.size p → val x p = wordByte b.base (f x) p) {i : Nat}
    (hi : 8 * i + 8 ≤ b.size)
    (hf : ∀ k < 8, ¬ DrainFrame S σ T lines m (b.base + BitVec.ofNat 64 (8 * i + k)) ∧
      ¬ H (b.base + BitVec.ofNat 64 (8 * i + k))) :
    WordAt m'.dmem (b.base + BitVec.ofNat 64 (8 * i)) 8 (f (decode m.dmem) i).toNat := by
  refine wordAt_of_digits (UInt64.toNat_lt _) fun k hk ↦ ?_
  have ha : b.base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k =
      b.base + BitVec.ofNat 64 (8 * i + k) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hoff := toNat_add_ofNat_sub (base := b.base) (k := 8 * i + k) (by omega)
  have hin : InRange b.base b.size (b.base + BitVec.ofNat 64 (8 * i + k)) := by
    simp only [InRange]; rw [hoff]; omega
  rw [ha, h.1 _ (hf k hk).1 (hf k hk).2, ite_eq_left ⟨b, hb, hin⟩, hval _ _ hin, wordByte, hoff,
    show (8 * i + k) / 8 = i by omega, show (8 * i + k) % 8 = k by omega, byteOf,
    UInt64.toNat_toBitVec]

/-! ## `run` -/

/-- `run`'s inputs, as its trampoline reads them: `k` instances of `25` lanes from `inp`, lane `l`
of instance `j` the word at `inp + 8·(25j + l)`. -/
def decodeInputs (inp : BitVec 64) (k : Nat) (d : DataMem) : Array KeccakState :=
  Array.ofFn (n := k) fun j ↦ Vector.ofFn fun l : Fin 25 ↦
    UInt64.ofNat (wordOf d (inp + BitVec.ofNat 64 (8 * (25 * j.val + l.val))) 8)

/-- The inputs' bytes. -/
def inputsBytes (inp : BitVec 64) (k : Nat) (p : BitVec 64) : Prop := InRange inp (200 * k) p

/-- **`decodeInputs` reads only the inputs' bytes.** -/
theorem decodeInputs_congr (inp : BitVec 64) {k : Nat} (hk : 200 * k ≤ 2 ^ 64) (d d' : DataMem)
    (h : ∀ p, inputsBytes inp k p → d.get? p = d'.get? p) :
    decodeInputs inp k d = decodeInputs inp k d' := by
  unfold decodeInputs
  refine congrArg (Array.ofFn (n := k)) (funext fun j ↦ congrArg Vector.ofFn (funext fun l ↦
    congrArg UInt64.ofNat (wordOf_congr fun i hi ↦ h _ ?_)))
  have hj := j.isLt
  have hl := l.isLt
  have hlt : 8 * (25 * j.val + l.val) + i < 200 * k := by omega
  have e : inp + BitVec.ofNat 64 (8 * (25 * j.val + l.val)) + BitVec.ofNat 64 i =
      inp + BitVec.ofNat 64 (8 * (25 * j.val + l.val) + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [inputsBytes, InRange]
  rw [e, toNat_add_ofNat_sub (by omega)]
  exact hlt

/-- `run`'s values on the column at `col`: the model's `write_committed` column of the inputs. -/
def runVal (shape : ProverAsm.Model.KeccakGkr.Witness.Shape) (col : BitVec 64)
    (inputs : Array KeccakState) (p : BitVec 64) : UInt8 :=
  wordByte col (ProverAsm.Model.KeccakGkr.Witness.writeCommitted shape inputs (fun _ ↦ 0) 0
    (fun _ ↦ 0)) p

/-- **The column after `run`'s dispatch is the model's**: word `s·n + x` of the column is lane
`s mod 25` of instance `x` after `depth·(s / 25)` rounds, instances past the inputs the zero state,
when its bytes are outside the scratch stack, the counter and the heap's scratch. -/
theorem run_site_model {shape : ProverAsm.Model.KeccakGkr.Witness.Shape}
    (hv : shape.Valid) {col : BitVec 64} {I : Type} {decode : DataMem → I}
    {inputsOf : I → Array KeccakState} {S : Nat} {H : BitVec 64 → Prop} {σ : RtState} {T : Nat}
    {lines : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (h : BufsPost [colBuf col shape.slots shape.nBlocks] decode
      (fun x ↦ runVal shape col (inputsOf x)) S H σ T lines m m')
    (hw : col.toNat + (colBuf col shape.slots shape.nBlocks).size ≤ 2 ^ 64)
    {s x : Nat} (hs : s < shape.slots) (hx : x < shape.n)
    (hf : ∀ k < 8, ¬ DrainFrame S σ T lines m (col + BitVec.ofNat 64 (8 * (s * shape.n + x) + k)) ∧
      ¬ H (col + BitVec.ofNat 64 (8 * (s * shape.n + x) + k))) :
    WordAt m'.dmem (col + BitVec.ofNat 64 (8 * (s * shape.n + x))) 8
      (Keccak.lane (roundsOf 0 (shape.depth * (s / 25))
        (ProverAsm.Model.KeccakGkr.Witness.inputOf (inputsOf (decode m.dmem)) x)) (s % 25)).toNat := by
  have hn := shape.n_eq hv
  have hlt : s * shape.n + x < shape.slots * shape.n := by
    have := Nat.mul_le_mul_right shape.n (show s + 1 ≤ shape.slots by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hsize : (colBuf col shape.slots shape.nBlocks).size = 8 * (shape.slots * shape.n) := by
    simp only [colBuf, Buf.size, hn, Nat.mul_comm 512]
  have hword := h.word (b := colBuf col shape.slots shape.nBlocks) (List.mem_singleton_self _) hw
    (f := fun x ↦ ProverAsm.Model.KeccakGkr.Witness.writeCommitted shape (inputsOf x)
      (fun _ ↦ 0) 0 (fun _ ↦ 0))
    (fun _ _ _ ↦ rfl) (i := s * shape.n + x) (by rw [hsize]; omega) hf
  rw [ProverAsm.Model.KeccakGkr.Witness.writeCommitted_col hv _ _ _ hs hx] at hword
  exact hword

/-- **In any order of the model's blocks**: the column's word is the model's tasks' column, run in
any order `l` of the blocks (`run_perm`). -/
theorem run_site_perm {shape : ProverAsm.Model.KeccakGkr.Witness.Shape}
    (hv : shape.Valid) {col : BitVec 64} {I : Type} {decode : DataMem → I}
    {inputsOf : I → Array KeccakState} {S : Nat} {H : BitVec 64 → Prop} {σ : RtState} {T : Nat}
    {lines : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (h : BufsPost [colBuf col shape.slots shape.nBlocks] decode
      (fun x ↦ runVal shape col (inputsOf x)) S H σ T lines m m')
    (hw : col.toNat + (colBuf col shape.slots shape.nBlocks).size ≤ 2 ^ 64)
    {i : Nat} (hi : i < shape.slots * shape.n)
    (hf : ∀ k < 8, ¬ DrainFrame S σ T lines m (col + BitVec.ofNat 64 (8 * i + k)) ∧
      ¬ H (col + BitVec.ofNat 64 (8 * i + k)))
    {l : List Nat} (hl : l.Perm (List.range shape.nBlocks)) :
    let inputs := inputsOf (decode m.dmem)
    let written := (inputs.size + 511) / 512
    let pad := if written < shape.nBlocks then
      some (ProverAsm.Model.KeccakGkr.Witness.blockLanesInto shape.depth #[] none
        ⟨fun _ ↦ 0, fun _ ↦ 0⟩).col else none
    WordAt m'.dmem (col + BitVec.ofNat 64 (8 * i)) 8
      ((l.foldl (fun mm g ↦ ProverAsm.Model.KeccakGkr.Witness.runChunk shape inputs written none
          pad g mm)
        ⟨ProverAsm.Model.KeccakGkr.Witness.colNew shape 0 (fun _ ↦ 0), fun _ ↦ 0⟩).col i).toNat := by
  intro inputs written pad
  have hn := shape.n_eq hv
  have hsize : (colBuf col shape.slots shape.nBlocks).size = 8 * (shape.slots * shape.n) := by
    simp only [colBuf, Buf.size, hn, Nat.mul_comm 512]
  have hword := h.word (b := colBuf col shape.slots shape.nBlocks) (List.mem_singleton_self _) hw
    (f := fun x ↦ ProverAsm.Model.KeccakGkr.Witness.writeCommitted shape (inputsOf x)
      (fun _ ↦ 0) 0 (fun _ ↦ 0))
    (fun _ _ _ ↦ rfl) (i := i) (by rw [hsize]; omega) hf
  rw [ProverAsm.Model.KeccakGkr.Witness.run_perm hv (fun e he ↦ by cases he) hl]
  exact hword

/-! ## `from_committed` -/

/-- `from_committed`'s inputs: the committed column's `N` words from `cm`, `0` past them. -/
def decodeCommitted (cm : BitVec 64) (N : Nat) (d : DataMem) : Nat → UInt64 :=
  fun j ↦ if j < N then UInt64.ofNat (wordOf d (cm + BitVec.ofNat 64 (8 * j)) 8) else 0

/-- **`decodeCommitted` reads only the committed column's bytes.** -/
theorem decodeCommitted_congr (cm : BitVec 64) {N : Nat} (hN : 8 * N ≤ 2 ^ 64) (d d' : DataMem)
    (h : ∀ p, InRange cm (8 * N) p → d.get? p = d'.get? p) :
    decodeCommitted cm N d = decodeCommitted cm N d' := by
  funext j
  unfold decodeCommitted
  split
  · rename_i hj
    congr 1
    refine wordOf_congr fun i hi ↦ h _ ?_
    have e : cm + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i = cm + BitVec.ofNat 64 (8 * j + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [InRange]
    rw [e, toNat_add_ofNat_sub (by omega)]
    omega
  · rfl

/-- `from_committed`'s values on the extent at `ext`: the model's extent words of the blocks rerun
from the committed column `c` (`extVal`). -/
def fromCommittedVal (n written : Nat) (ext : BitVec 64) (c : Nat → UInt64) (p : BitVec 64) :
    UInt8 :=
  wordByte ext (ProverAsm.Model.KeccakGkr.Witness.extVal written
    (fun g ↦ ProverAsm.Model.KeccakGkr.Witness.committedInputs n g c)) p

/-- **The extent after `from_committed`'s dispatch is the model's**: word `(r·written + g)·12800 +
k` of the extent is the model's block `g`, rerun from the committed column, at round `r`
(`image`), when its bytes are outside the scratch stack, the counter and the heap's scratch. -/
theorem fromCommitted_site_model {n : Nat} {ext : BitVec 64} {written : Nat} {I : Type}
    {decode : DataMem → I} {colOf : I → Nat → UInt64} {S : Nat} {H : BitVec 64 → Prop} {σ : RtState} {T : Nat}
    {lines : Nat → BitVec 64 × Nat}
    {m m' : MachineData}
    (h : BufsPost [extBuf ext written] decode (fun x ↦ fromCommittedVal n written ext (colOf x)) S H σ T lines m m')
    (hw : ext.toNat + (extBuf ext written).size ≤ 2 ^ 64) {r g k : Nat} (hr : r < 25)
    (hg : g < written) (hk : k < 12800)
    (hf : ∀ i < 8, ¬ DrainFrame S σ T lines m (ext + BitVec.ofNat 64 (8 * ((r * written + g) * 12800 + k) + i)) ∧
      ¬ H (ext + BitVec.ofNat 64 (8 * ((r * written + g) * 12800 + k) + i))) :
    WordAt m'.dmem (ext + BitVec.ofNat 64 (8 * ((r * written + g) * 12800 + k))) 8
      (ProverAsm.Model.KeccakGkr.Witness.image
        (ProverAsm.Model.KeccakGkr.Witness.committedInputs n g (colOf (decode m.dmem))) r k).toNat := by
  have hle : (r * written + g) * 12800 + k + 1 ≤ 25 * (12800 * written) := by
    have : r * written + g + 1 ≤ 25 * written := by
      have := Nat.mul_le_mul_right written (show r + 1 ≤ 25 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have := Nat.mul_le_mul_right 12800 this
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm 12800 written, ← Nat.mul_assoc]
    omega
  have hword := h.word (b := extBuf ext written) (List.mem_singleton_self _) hw
    (f := fun x ↦ ProverAsm.Model.KeccakGkr.Witness.extVal written
      (fun g ↦ ProverAsm.Model.KeccakGkr.Witness.committedInputs n g (colOf x)))
    (fun _ _ _ ↦ rfl) (i := (r * written + g) * 12800 + k)
    (by simp only [extBuf, Buf.size]; omega) hf
  rw [ProverAsm.Model.KeccakGkr.Witness.extVal_slot hg _ hk] at hword
  exact hword

/-- **The extent's bits are the states round `r` applies χ to**: bit `b` of word
`(r·written + g)·12800 + 8j + w` is position `j` of instance `512g + 64w + b` of the state round
`r` applies χ to (the input state for `r = 0`), when the committed column holds the inputs' lanes
(`n` words per lane). -/
theorem fromCommitted_site_bits {n : Nat} {ext : BitVec 64} {written : Nat} {I : Type}
    {decode : DataMem → I} {colOf : I → Nat → UInt64} {S : Nat} {H : BitVec 64 → Prop} {σ : RtState} {T : Nat}
    {lines : Nat → BitVec 64 × Nat}
    {m m' : MachineData}
    (h : BufsPost [extBuf ext written] decode (fun x ↦ fromCommittedVal n written ext (colOf x)) S H σ T lines m m')
    (hw : ext.toNat + (extBuf ext written).size ≤ 2 ^ 64) {inputs : Array KeccakState}
    {r g j w b : Nat} (hr : r ≤ 24) (hg : g < written) (hj : j < 1600) (hw8 : w < 8) (hb : b < 64)
    (hc : ∀ l < 25, ∀ i < 512, colOf (decode m.dmem) (l * n + g * 512 + i) =
      Keccak.lane (ProverAsm.Model.KeccakGkr.Witness.inputOf inputs (g * 512 + i)) l)
    (hf : ∀ i < 8, ¬ DrainFrame S σ T lines m
        (ext + BitVec.ofNat 64 (8 * ((r * written + g) * 12800 + (8 * j + w)) + i)) ∧
      ¬ H (ext + BitVec.ofNat 64 (8 * ((r * written + g) * 12800 + (8 * j + w)) + i))) :
    ∃ v : UInt64, WordAt m'.dmem (ext + BitVec.ofNat 64 (8 * ((r * written + g) * 12800 + (8 * j + w))))
        8 v.toNat ∧
      v.toBitVec.getLsbD b = bitOf
        (ProverAsm.Model.KeccakGkr.Witness.imageState
          (ProverAsm.Model.KeccakGkr.Witness.inputOf inputs (g * 512 + (64 * w + b))) r) j := by
  refine ⟨_, fromCommitted_site_model h hw (by omega) hg (by omega) hf, ?_⟩
  rw [ProverAsm.Model.KeccakGkr.Witness.image_sliced _ hr j hj w hw8 b hb]
  dsimp only
  rw [ProverAsm.Model.KeccakGkr.Witness.inputOf_committedInputs (by omega) fun l hl ↦ hc l hl _ (by omega)]

end

end ProverAsm.Runtime
