/-
  LeanVM.Guest.B1.Digest.Chain

  A chain of `KECCAK`s over message cells (`keccak` and `keccak_cells`, as `emit_keccak_message`
  lowers them), as a relation on words at any reader, its digest and its token on a table's reader,
  and a checker, by kernel evaluation, that a straight-line list of atoms holds one.
-/

module

public import LeanVM.Guest.B1.Digest.Basic
public import LeanVM.Guest.B2C.KernelList
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.Value.KeccakChain
public import LeanVM.Guest.Ref.Keccak
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# `KECCAK` chains

The compiler lowers `keccak(...)` and `keccak_cells(...)` (`emit_keccak_message`,
`crates/zkdsl_compiler/src/lower/builtins.rs`) to one `KECCAK` per block of `136` bytes: block `k`
reads the nine message cells from cell `17k/2` (`blockWords`) in the layout of `k`'s parity, the
padding bytes `0x01`, `0x80` XORed in as constants (folded into a constant cell, or one `XOR` with
a constant cell). The first block is fresh, or continues the state a token names (`state=`); each
later one continues the state of the block before through the token that block writes, its third
output word. The last block writes the digest's first one or two cells (`final`), or a token
(`final=0`). `chainFlags` are the blocks' flags.

* `KeccakR`: one `KECCAK`'s relation on words, at some row of the table or of any words under a
  free reader; `ChainR`: the chain's, the words its blocks before the last write existential;
  `HashR`: Keccak-256 of message cells, `keccak_cells(cells, out)`.
* On a table's reader (`rd.free = false`, at most `2^30` rows), from the state `InitR` names:
  `ChainR.digest`, the last block's words are the digest of the bytes absorbed before and the
  message's; `ChainR.token`, a chain of whole blocks without padding writes a token naming the state
  after them; `HashR.sound`.
* `ChainR.free`, `HashR.free`: any words, under a free reader.
* `ChainSpec.check`: a Boolean the kernel evaluates (`decide +kernel`) that a list of atoms holds a
  chain, sound for every valuation satisfying the atoms (`ChainSpec.chainR`).
* `sponge_hashR`, `sponge_of_hashR`: the reference functions' `sponge` (`LeanVM.Guest.Ref`) is
  `HashR`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

open scoped VDec

@[expose] public section

/-! ## Atom matchers -/

/-- `x` is set to the word `word lo hi`. -/
def isConstAt (x : V) (lo hi : ℕ) : Atom → Bool
  | .const d c => decide (d = x) && eEqb c (word lo hi)
  | _ => false

/-- `x = y + z`. -/
def isAddAt (x y z : V) : Atom → Bool
  | .add d a b => decide (d = x) && decide (a = y) && decide (b = z)
  | _ => false

/-- `x = y`. -/
def isCopyAt (x y : V) : Atom → Bool
  | .copy d s => decide (d = x) && decide (s = y)
  | _ => false

/-- The `KECCAK` of these message, token and output values, immediate and flags. -/
def isKeccakAt (ins : List V) (tok : V) (outs : List V) (imm : ℕ) (fl : KeccakFlags) : Atom → Bool
  | .keccak a t b i f => decide (a = ins) && decide (t = tok) && decide (b = outs) && decide (i = imm) &&
      decide (f = fl)
  | _ => false

/-- The operands of the first `XOR` into `x`. -/
def addOf (atoms : List Atom) (x : V) : Option (V × V) :=
  atoms.findSome? fun a => match a with
    | .add d p q => if d = x then some (p, q) else none
    | _ => none

variable {rd : Reader} {σ : Val}

theorem any_holds {atoms : List Atom} {p : Atom → Bool} (h : atoms.any p = true)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) : ∃ a, p a = true ∧ a.Holds rd σ := by
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
  exact ⟨a, hp, hat a ha⟩

theorem const_sound {atoms : List Atom} {x : V} {lo hi : ℕ}
    (h : atoms.any (isConstAt x lo hi) = true) (hat : ∀ a ∈ atoms, a.Holds rd σ) :
    σ x = word lo hi := by
  obtain ⟨a, hp, ha⟩ := any_holds h hat
  cases a <;> simp only [isConstAt, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨rfl, he⟩ := hp
  rw [← eEqb_sound he]
  exact ha

theorem add_sound {atoms : List Atom} {x y z : V} (h : atoms.any (isAddAt x y z) = true)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) : σ x = σ y + σ z := by
  obtain ⟨a, hp, ha⟩ := any_holds h hat
  cases a <;> simp only [isAddAt, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
  exact ha

theorem copy_sound {atoms : List Atom} {x y : V} (h : atoms.any (isCopyAt x y) = true)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) : σ x = σ y := by
  obtain ⟨a, hp, ha⟩ := any_holds h hat
  cases a <;> simp only [isCopyAt, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  exact ha

theorem keccak_sound {atoms : List Atom} {ins : List V} {tok : V} {outs : List V} {imm : ℕ}
    {fl : KeccakFlags} (h : atoms.any (isKeccakAt ins tok outs imm fl) = true)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) : (Atom.keccak ins tok outs imm fl).Holds rd σ := by
  obtain ⟨a, hp, ha⟩ := any_holds h hat
  cases a <;> simp only [isKeccakAt, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hp
  exact ha

theorem addOf_sound {atoms : List Atom} {x p q : V} (h : addOf atoms x = some (p, q))
    (hat : ∀ a ∈ atoms, a.Holds rd σ) : σ x = σ p + σ q := by
  obtain ⟨a, ha, hs⟩ := List.exists_of_findSome?_eq_some h
  have := hat a ha
  cases a <;> simp only [reduceCtorEq] at hs
  rename_i d p' q'
  split at hs
  · rename_i hd
    obtain ⟨rfl, rfl⟩ := Option.some.inj hs
    subst hd
    exact this
  · exact absurd hs (by simp)

/-! ## The padded message cell -/

/-- A message cell's value: the value, or zero. -/
def srcVal (σ : Val) : Option V → E
  | some v => σ v
  | none => 0

/-- Some `XOR` into `x` of operands passing `f`. -/
def addWith (atoms : List Atom) (x : V) (f : V → V → Bool) : Bool :=
  atoms.any fun a => match a with
    | .add d p q => decide (d = x) && f p q
    | _ => false

theorem addWith_sound {atoms : List Atom} {x : V} {f : V → V → Bool} (h : addWith atoms x f = true)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) : ∃ p q, f p q = true ∧ σ x = σ p + σ q := by
  obtain ⟨a, hp, ha⟩ := any_holds h hat
  cases a <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨rfl, hf⟩ := hp
  exact ⟨_, _, hf, ha⟩

/-- **`x` is the message cell `src` plus the padding constant** `word lo hi`. -/
def evalP (atoms : List Atom) (x : V) (src : Option V) (lo hi : ℕ) : Bool :=
  match src with
  | some v => (lo == 0 && hi == 0 && decide (x = v)) ||
      addWith atoms x fun p q => (decide (p = v) && atoms.any (isConstAt q lo hi)) ||
        (decide (q = v) && atoms.any (isConstAt p lo hi))
  | none => atoms.any (isConstAt x lo hi)

theorem evalP_sound {atoms : List Atom} {x : V} {src : Option V} {lo hi : ℕ}
    (h : evalP atoms x src lo hi = true) (hat : ∀ a ∈ atoms, a.Holds rd σ) :
    σ x = srcVal σ src + word lo hi := by
  cases src with
  | none =>
    simp only [evalP] at h
    rw [const_sound h hat, srcVal, zero_add]
  | some v =>
    simp only [evalP, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | h
    · rw [srcVal, word_zero, add_zero]
    · obtain ⟨p, q, h, hx⟩ := addWith_sound h hat
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
      · rw [hx, const_sound hc hat, srcVal]
      · rw [hx, const_sound hc hat, srcVal, add_comm]

/-! ## The padding constants -/

/-- Byte `v` at byte `pos` of the message, as the limbs of cell `i` (`byteCell`, zero elsewhere). -/
def byteNat (pos v i : ℕ) : ℕ × ℕ :=
  if pos / 16 = i then
    (if pos % 16 < 8 then (v * 2 ^ (8 * (pos % 16)), 0) else (0, v * 2 ^ (8 * (pos % 16 - 8))))
  else (0, 0)

/-- The padding of a message of `len` bytes in cell `i`: `0x01` at `len`, `0x80` at the last
block's last byte. -/
def padNat (len i : ℕ) : ℕ × ℕ :=
  let a := byteNat len 1 i
  let b := byteNat (rate * (len / rate + 1) - 1) 0x80 i
  (a.1 ^^^ b.1, a.2 ^^^ b.2)

theorem word_xor (a b c d : ℕ) : word (a ^^^ c) (b ^^^ d) = word a b + word c d := by
  simp only [word, K.ofBits_xor, add_limbs]

theorem word_byteNat (pos v i : ℕ) :
    word (byteNat pos v i).1 (byteNat pos v i).2 = if i = pos / 16 then byteCell pos v else 0 := by
  unfold byteNat byteCell
  by_cases h : pos / 16 = i
  · rw [ite_pos' h, ite_pos' h.symm]
    split <;> rfl
  · rw [ite_neg' h, ite_neg' (Ne.symm h), word_zero]

theorem word_padNat (len i : ℕ) :
    word (padNat len i).1 (padNat len i).2 =
      (if i = len / 16 then byteCell len 1 else 0) +
        (if i = (rate * (len / rate + 1) - 1) / 16 then byteCell (rate * (len / rate + 1) - 1) 0x80
          else 0) := by
  rw [padNat, word_xor, word_byteNat, word_byteNat]

theorem getD_modify' {α : Type} (l : List α) (f : α → α) (j i : ℕ) (d : α) (hi : i < l.length) :
    (l.modify j f).getD i d = if j = i then f (l.getD i d) else l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_modify, List.getElem?_eq_getElem hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  split <;> rfl

/-- Cell `i` of the padded cells: the cell, plus the padding bytes it holds. -/
theorem padCells_getD (cells : List E) (len : ℕ) {i : ℕ} (hi : i < padRead len) :
    (padCells cells len).getD i 0 = cells.getD i 0 + word (padNat len i).1 (padNat len i).2 := by
  rw [word_padNat]
  have hlen : i < (cells ++ List.replicate (padRead len - cells.length) 0).length := by
    rw [List.length_append, List.length_replicate]; omega
  have hbase : (cells ++ List.replicate (padRead len - cells.length) 0).getD i 0 = cells.getD i 0 := by
    rcases Nat.lt_or_ge i cells.length with h | h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, List.getD_eq_getElem?_getD]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, List.getElem?_replicate,
        ite_pos' (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  unfold padCells xorByte
  rw [getD_modify' _ _ _ _ _ (by rw [List.length_modify]; exact hlen), getD_modify' _ _ _ _ _ hlen,
    hbase]
  by_cases h1 : len / 16 = i <;> by_cases h2 : (rate * (len / rate + 1) - 1) / 16 = i
  · rw [ite_pos' h2, ite_pos' h1, ite_pos' h1.symm, ite_pos' h2.symm, add_assoc]
  · rw [ite_neg' h2, ite_pos' h1, ite_pos' h1.symm, ite_neg' (Ne.symm h2), add_zero]
  · rw [ite_pos' h2, ite_neg' h1, ite_neg' (Ne.symm h1), ite_pos' h2.symm, zero_add]
  · rw [ite_neg' h2, ite_neg' h1, ite_neg' (Ne.symm h1), ite_neg' (Ne.symm h2), add_zero,
      add_zero]

/-! ## The chain on words -/

/-- **One `KECCAK` on words** (`Atom.keccak`'s relation, its lengths aside): at some row of the
table, or of any words under a free reader. -/
def KeccakR (rd : Reader) (m : List E) (t : E) (outs : List E) (imm : ℕ) (fl : KeccakFlags) :
    Prop :=
  rd.free = true ∨ ∃ p, p < rd.rows ∧ KeccakAt rd p m t outs imm fl

/-- Block `k`'s nine message words: those of `P` from `17k / 2`, zero past its end. -/
def blockWords (P : List E) (k : ℕ) : List E := (List.range 9).map fun c => P.getD (17 * k / 2 + c) 0

/-- The flags of block `k` of a chain of `B`: fresh in the even layout first unless it continues a
state (`cont`), else a sponge block in `k`'s layout; the last block of a padded chain (`final`)
writes the digest's first cell and, for two cells `out`, its second, every other block a token. -/
def chainFlags (cont final : Bool) (outCells B k : ℕ) : KeccakFlags :=
  ⟨{ odd := inLayout k, cont := cont || decide (k ≠ 0), w0 := final && decide (k + 1 = B),
     w1 := final && decide (k + 1 = B ∧ outCells = 2), more := !(final && decide (k + 1 = B)) },
    by simp [KeccakFlagBits.valid]⟩

theorem chainFlags_plain (cont final : Bool) (outCells B k : ℕ) :
    plainFlags (chainFlags cont final outCells B k) = true := by
  simp [plainFlags, chainFlags]

/-- The token block `k` reads: the first block `t0` (`none`, a fresh block: its ninth word, as the
compiler names it), a later one its predecessor's third written word. -/
def chainTok (t0 : Option E) (P : List E) (ws : ℕ → List E) : ℕ → E
  | 0 => t0.getD (P.getD 8 0)
  | k + 1 => (ws k).getD 2 0

/-- **A chain of `B` `KECCAK`s over the padded words `P`**, continuing the token `t0` (`none`:
fresh): block `k` reads `blockWords P k` and its token (`chainTok`), the blocks before the last
writing some words `ws k`, the last `out`. -/
def ChainR (rd : Reader) (t0 : Option E) (P : List E) (B : ℕ) (final : Bool) (out : List E) : Prop :=
  ∃ ws : ℕ → List E, ∀ k < B, KeccakR rd (blockWords P k) (chainTok t0 P ws k)
    (if k + 1 = B then out else ws k) 0 (chainFlags t0.isSome final out.length B k)

/-- **Keccak-256 of the cells `cs`** (`keccak_cells(cs, out)`): the fresh padded chain over them,
`out` its last block's words. -/
def HashR (rd : Reader) (cs out : List E) : Prop :=
  ChainR rd none (padCells cs (16 * cs.length)) (16 * cs.length / rate + 1) true out

/-- The state a chain continues: the zero state for a fresh one, else the one its token names. -/
def InitR (rd : Reader) : Option E → KeccakState → Prop
  | none, S0 => S0 = zeroState
  | some t, S0 => rd.TokenOf t S0

variable {rd : Reader}

/-- A chain holds of any words under a free reader. -/
theorem ChainR.free (hf : rd.free = true) (t0 : Option E) (P : List E) (B : ℕ) (final : Bool)
    (out : List E) : ChainR rd t0 P B final out :=
  ⟨fun _ => [], fun _ _ => Or.inl hf⟩

/-- A hash holds of any words under a free reader. -/
theorem HashR.free (hf : rd.free = true) (cs out : List E) : HashR rd cs out :=
  ChainR.free hf _ _ _ _ _

/-- A block's message words are the padded words' from `17k / 2`. -/
theorem blockWords_cells (P : List E) (k : ℕ) :
    withImmediate (cells9 (blockWords P k)) (K.ofBits 0) = blockMsg (P.drop (17 * k / 2)) := by
  rw [withImmediate_zero]
  funext c
  simp [cells9, blockMsg, blockWords, List.getD_eq_getElem?_getD, c.isLt]

/-- **A chain on a table's reader**: its blocks' outputs `O` absorb the blocks one after the other
from the state `S0` its token names (`chain_absorb`'s hypothesis), and its last block is a `KECCAK`
at a row whose output is the last of them. -/
theorem ChainR.run (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {t0 : Option E}
    {S0 : KeccakState} {P : List E} {B : ℕ} {final : Bool} {out : List E} (h0 : InitR rd t0 S0)
    (h : ChainR rd t0 P B final out) (hB : 0 < B) :
    ∃ O : ℕ → KeccakState, (∀ k < B, O k = absorbBlock (chainPrev S0 O k)
        (blockBytes (inLayout k) (P.drop (17 * k / 2)))) ∧
      ∃ p t, p < rd.rows ∧ rd.out p = O (B - 1) ∧
        KeccakAt rd p (blockWords P (B - 1)) t out 0 (chainFlags t0.isSome final out.length B (B - 1)) := by
  obtain ⟨ws, hw⟩ := h
  have hrow : ∀ k, ∃ p, k < B → p < rd.rows ∧ KeccakAt rd p (blockWords P k) (chainTok t0 P ws k)
      (if k + 1 = B then out else ws k) 0 (chainFlags t0.isSome final out.length B k) := fun k ↦ by
    by_cases hk : k < B
    · obtain hf' | ⟨p, hp, hK⟩ := hw k hk
      · rw [hf] at hf'; cases hf'
      exact ⟨p, fun _ ↦ ⟨hp, hK⟩⟩
    · exact ⟨0, fun h' ↦ absurd h' hk⟩
  choose p hp using hrow
  obtain ⟨hpl, hKl⟩ := hp (B - 1) (by omega)
  rw [ite_eq_left (by omega)] at hKl
  refine ⟨fun k ↦ rd.out (p k), fun k hk ↦ ?_, p (B - 1), _, hpl, rfl, hKl⟩
  obtain ⟨hpk, hK⟩ := hp k hk
  have hcells := blockWords_cells P k
  rcases k with _ | j
  · cases t0 with
    | none =>
      have := hK.out_fresh (chainFlags_plain ..) (by simp [chainFlags]) (odd := false)
        (by simp [chainFlags, inLayout]) hcells
      simpa [chainPrev, inLayout, show S0 = zeroState from h0] using this
    | some t =>
      have := hK.out_cont hrows hpk (chainFlags_plain ..) (by simp [chainFlags]) (odd := inLayout 0)
        (by simp [chainFlags]) (S := S0) h0 hcells
      simpa [chainPrev] using this
  · obtain ⟨hpj, hKj⟩ := hp j (by omega)
    rw [ite_eq_right (by omega)] at hKj
    have ht := hKj.tokenOf_more hpj (by simp [chainFlags]; omega)
    have := hK.out_cont hrows hpk (chainFlags_plain ..) (by simp [chainFlags])
      (odd := inLayout (j + 1)) (by simp [chainFlags]) ht hcells
    simpa [chainPrev] using this

/-- **A padded chain's digest**: on a table's reader, continuing the state after the whole blocks
`pre` (`InitR`), the last block's one or two words are the first of Keccak-256 of `pre` and the
message's `len` bytes. -/
theorem ChainR.digest (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {t0 : Option E}
    {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (h0 : InitR rd t0 (absorbChunks n zeroState pre)) {cells : List E} {len : ℕ}
    (hlen : len ≤ 16 * cells.length) (hz : ∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0)
    {out : List E} (h : ChainR rd t0 (padCells cells len) (len / rate + 1) true out)
    (ho : out.length = 1 ∨ out.length = 2) :
    out = (digestCells (keccak256 (pre ++ (cellsBytes cells).take len))).take out.length := by
  obtain ⟨O, hO, p, t, -, hpO, hK⟩ := h.run hf hrows h0 (Nat.succ_pos _)
  have hfin := final_chain hpre hlen hz hO
  rw [Nat.add_sub_cancel] at hpO hK
  have h0' := hK.first (by simp [chainFlags]) (by simp [chainFlags])
  rw [hpO, hfin.2] at h0'
  rcases ho with ho | ho
  · match out, ho with
    | [o], _ => simpa [digestCells] using h0'
  · have h1 := hK.second_full (by simp [chainFlags]) (by simp [chainFlags, ho]) (by simp [chainFlags])
    rw [hpO, hfin.2] at h1
    match out, ho with
    | [o0, o1], _ => simp_all [digestCells]

/-- **A chain of whole blocks without padding writes a token** naming the state after `pre` and
its words' bytes, on a table's reader. -/
theorem ChainR.token (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {t0 : Option E}
    {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (h0 : InitR rd t0 (absorbChunks n zeroState pre)) {cells : List E} {B : ℕ}
    (hB : 16 * cells.length = rate * B) (hB0 : 0 < B) {out : List E}
    (h : ChainR rd t0 cells B false out) :
    rd.TokenOf (out.getD 2 0) (absorbChunks (n + B) zeroState (pre ++ cellsBytes cells)) ∧
      (pre ++ cellsBytes cells).length = rate * (n + B) := by
  obtain ⟨O, hO, p, t, hp, hpO, hK⟩ := h.run hf hrows h0 hB0
  obtain ⟨hw, hl⟩ := whole_chain hpre hB hB0 hO
  refine ⟨?_, hl⟩
  have := hK.tokenOf_more hp (by simp [chainFlags])
  rwa [hpO, hw] at this

/-- **`HashR` is Keccak-256** of its cells' bytes, on a table's reader: its one or two words are the
digest's first. -/
theorem HashR.sound (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {cs out : List E}
    (h : HashR rd cs out) (ho : out.length = 1 ∨ out.length = 2) :
    out = (digestCells (keccak256 (cellsBytes cs))).take out.length := by
  have := ChainR.digest hf hrows (t0 := none) (pre := []) (n := 0) rfl (rfl : zeroState = zeroState)
    le_rfl (getD_cellsBytes_of_le le_rfl) h ho
  rwa [List.nil_append, List.take_of_length_le (show (cellsBytes cs).length ≤ 16 * cs.length by simp)]
    at this

/-- `HashR` of two words is the digest's two cells. -/
theorem HashR.sound2 (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {cs : List E} {d0 d1 : E}
    (h : HashR rd cs [d0, d1]) : [d0, d1] = digestCells (keccak256 (cellsBytes cs)) :=
  (HashR.sound hf hrows h (.inr rfl)).trans (List.take_of_length_le (by simp [digestCells]))

/-! ## The checker -/

/-- A `KECCAK` chain over message cells, on values. -/
structure ChainSpec where
  /-- The message cells: a value, or a zero cell. -/
  msg : List (Option V)
  /-- The message's length in bytes (`final`). -/
  len : ℕ
  /-- Whether the chain pads (`final`, the default). -/
  final : Bool
  /-- The token value of the state the chain continues (`state=`), or none: a fresh chain. -/
  init : Option V
  /-- Each block's nine message values, its token value and its output values. -/
  blocks : List (List V × V × List V)

namespace ChainSpec

variable (s : ChainSpec)

/-- The number of blocks. -/
def nb : ℕ := s.blocks.length

/-- Block `k`'s values, read by `dropR`: a window's blocks cost a step each beyond the first. -/
noncomputable def blk (k : ℕ) : List V × V × List V := (B2C.dropR s.blocks k).headD ([], default, [])

theorem blk_eq (k : ℕ) : s.blk k = s.blocks.getD k ([], default, []) := by
  rw [blk, B2C.dropR_eq, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]

/-- Message value `c` of block `k`. -/
noncomputable def inV (k c : ℕ) : V := (s.blk k).1.getD c default

/-- Block `k`'s token value. -/
noncomputable def tokV (k : ℕ) : V := (s.blk k).2.1

/-- Block `k`'s output values. -/
noncomputable def outsV (k : ℕ) : List V := (s.blk k).2.2

/-- The last block's output values. -/
noncomputable def lastOuts : List V := s.outsV (s.nb - 1)

/-- The padding of message cell `i`. -/
def pad (i : ℕ) : ℕ × ℕ := if s.final then padNat s.len i else (0, 0)

/-- Block `k` is a `KECCAK` of the list in its flags, on nine message values; a block before the
last writes three values. -/
noncomputable def blockOk (atoms : List Atom) (k : ℕ) : Bool :=
  (s.blk k).1.length == 9 && (k + 1 == s.nb || (s.outsV k).length == 3) &&
    atoms.any (isKeccakAt (s.blk k).1 (s.tokV k) (s.outsV k) 0
      (chainFlags s.init.isSome s.final s.lastOuts.length s.nb k))

/-- Block `k`'s token value: the first block's the continued state's or, fresh, its ninth message
value; a later one's the third output value of the block before. -/
noncomputable def tokOk (k : ℕ) : Bool :=
  if k = 0 then
    match s.init with
    | some t => decide (s.tokV 0 = t)
    | none => decide (s.tokV 0 = s.inV 0 8)
  else decide (s.tokV k = (s.outsV (k - 1)).getD 2 default)

/-- Message value `c < 9` of block `k` is its message cell plus its padding, the cell read past the
block's first by `dropR`. -/
noncomputable def msgAt (atoms : List Atom) (k c : ℕ) : Bool :=
  evalP atoms (s.inV k c) ((B2C.dropR s.msg (17 * k / 2)).getD c none)
    (s.pad (17 * k / 2 + c)).1 (s.pad (17 * k / 2 + c)).2

/-- The shape: a padded chain's block count and whole-cell length, or whole blocks. -/
def shapeOk : Bool :=
  if s.final then
    s.nb == s.len / rate + 1 && s.len % 16 == 0 && decide (s.len ≤ 16 * s.msg.length) &&
      (s.msg.drop (s.len / 16)).all Option.isNone
  else 16 * s.msg.length == rate * s.nb && decide (0 < s.nb)

/-- **The checker.** -/
noncomputable def check (atoms : List Atom) : Bool :=
  s.shapeOk && (List.range s.nb).all fun k =>
    s.blockOk atoms k && s.tokOk k && (List.range 9).all (s.msgAt atoms k)

/-- The message's values. -/
def vals (σ : Val) : List E := s.msg.map (srcVal σ)

/-- The words the chain absorbs: the message's, padded if `final`. -/
def words (σ : Val) : List E := if s.final then padCells (s.vals σ) s.len else s.vals σ

end ChainSpec

theorem srcVal_getD (σ : Val) (msg : List (Option V)) (i : ℕ) :
    srcVal σ (msg.getD i none) = (msg.map (srcVal σ)).getD i 0 := by
  rcases Nat.lt_or_ge i msg.length with h | h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, srcVal]

namespace ChainSpec

variable {s : ChainSpec} {atoms : List Atom} {rd : Reader} {σ : Val}

theorem check_parts (h : s.check atoms = true) :
    s.shapeOk = true ∧ ∀ k < s.nb, s.blockOk atoms k = true ∧ s.tokOk k = true ∧
      ∀ c < 9, s.msgAt atoms k c = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1, fun k hk => ⟨(h.2 k hk).1.1, (h.2 k hk).1.2, (h.2 k hk).2⟩⟩

/-- Message value `c` of block `k` is the absorbed word `17k / 2 + c`. -/
theorem inV_val (h : s.check atoms = true) (hat : ∀ a ∈ atoms, a.Holds rd σ) {k : ℕ}
    (hk : k < s.nb) {c : ℕ} (hc : c < 9) :
    σ (s.inV k c) = (s.words σ).getD (17 * k / 2 + c) 0 := by
  obtain ⟨hs, hb⟩ := check_parts h
  have hm := evalP_sound ((hb k hk).2.2 c hc) hat
  rw [B2C.getD_dropR, srcVal_getD] at hm
  rw [hm, words, vals, pad]
  cases hf : s.final
  · simp [word_zero]
  · simp only [shapeOk, hf, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hs
    rw [ite_eq_left rfl, ite_eq_left rfl, padCells_getD _ _ (by unfold padRead; omega)]

/-- **A checked list of atoms holds a chain**, at any reader: over the absorbed words, from the
continued token's word, to the last block's output words. -/
theorem chainR (h : s.check atoms = true) (hat : ∀ a ∈ atoms, a.Holds rd σ) :
    ChainR rd (s.init.map σ) (s.words σ) s.nb s.final (s.lastOuts.map σ) := by
  obtain ⟨-, hb⟩ := check_parts h
  refine ⟨fun k => (s.outsV k).map σ, fun k hk => ?_⟩
  obtain ⟨hbk, htk, -⟩ := hb k hk
  simp only [blockOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbk
  obtain ⟨⟨h9, h3⟩, hK⟩ := hbk
  obtain ⟨-, -, hR⟩ := keccak_sound hK hat
  have hw : (s.blk k).1.map σ = blockWords (s.words σ) k :=
    List.ext_getElem (by simp [blockWords, h9]) fun c h1 h2 => by
      have hc : c < 9 := by simpa [h9] using h1
      simp only [List.getElem_map, blockWords, List.getElem_range]
      rw [← inV_val h hat hk hc, inV, List.getD_eq_getElem]
  have ho : (if k + 1 = s.nb then s.lastOuts.map σ else (s.outsV k).map σ) = (s.outsV k).map σ := by
    split
    · rename_i he; rw [lastOuts, show s.nb - 1 = k by omega]
    · rfl
  have ht : chainTok (s.init.map σ) (s.words σ) (fun k => (s.outsV k).map σ) k = σ (s.tokV k) := by
    rcases k with _ | j
    · simp only [tokOk, ↓reduceIte] at htk
      cases hi : s.init with
      | some t => rw [hi] at htk; simp [chainTok, of_decide_eq_true htk]
      | none =>
        rw [hi] at htk
        rw [of_decide_eq_true htk, inV_val h hat hk (by omega)]
        simp [chainTok]
    · simp only [tokOk, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at htk
      have hl : 2 < (s.outsV j).length := by
        obtain ⟨⟨-, h3j⟩, -⟩ := (by simpa [blockOk] using (hb j (by omega)).1 :
          ((s.blk j).1.length = 9 ∧ (j + 1 = s.nb ∨ (s.outsV j).length = 3)) ∧ _)
        omega
      rw [of_decide_eq_true htk]
      simp [chainTok, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  rw [ho, ht, Option.isSome_map, ← hw, List.length_map]
  exact hR

end ChainSpec

/-! ## The reference functions' sponge -/

section Ref

open LeanVM.Guest.Ref

variable {X : Type} {rd : Reader}

/-- **Only the token of a block that writes no digest cell is read**: its other output words are
free. -/
theorem keccakAt_congr_outs {p imm : ℕ} {m outs outs' : List E} {t : E} {fl : KeccakFlags}
    (h : KeccakAt rd p m t outs imm fl) (hsw : fl.sw = none) (hw0 : fl.w0 = false)
    (hw1 : fl.w1 = false) (h2 : outs.getD 2 0 = outs'.getD 2 0) : KeccakAt rd p m t outs' imm fl := by
  obtain ⟨h1, hl, -, hm⟩ := h
  refine ⟨h1, hl, ?_, fun hmo => ?_⟩
  · rw [hsw]
    exact ⟨fun h => absurd h (by simp [hw0]), fun h => absurd h (by simp [hw1])⟩
  · rw [← h2]; exact hm hmo

theorem spongeFlags_eq (B b n : ℕ) : spongeFlags B b n = chainFlags false true n B b := by
  by_cases hb : b = 0 <;> by_cases hB : b + 1 = B <;> simp [spongeFlags, chainFlags, hb, hB]

private theorem eval_getD (ρ : X → E) (P : List (Tm X)) (i : ℕ) :
    (P.getD i (.const 0)).eval ρ = (P.map (Tm.eval ρ)).getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[i]? <;> rfl

theorem spongeMsgs_eval (ρ : X → E) (P : List (Tm X)) (b : ℕ) :
    (spongeMsgs P b).map (Tm.eval ρ) = blockWords (P.map (Tm.eval ρ)) b := by
  simp only [spongeMsgs, blockWords, List.map_map]
  exact List.map_congr_left fun c _ => eval_getD ρ P _

/-- The sponge's padded cells, evaluated, are the message's `padCells`. -/
theorem sponge_padded (ρ : X → E) (msg : List (Tm X)) :
    (appR msg ((padTail msg.length).map Tm.const)).map (Tm.eval ρ) =
      padCells (msg.map (Tm.eval ρ)) (16 * (msg.map (Tm.eval ρ)).length) := by
  have e := padCells_eq (msg.map (Tm.eval ρ))
  simp only [List.length_map] at e
  simp [appR_eq, e, Function.comp_def, Tm.eval]

theorem blocks_eq (m : ℕ) : blocks m = 16 * m / rate + 1 := rfl

/-- **The sponge's commands are `HashR`** of its message and output words. -/
theorem sponge_hashR {tk : ℕ → Tm X} {msg out : List (Tm X)} {m : ℕ} (hm : msg.length = m)
    {ρ : X → E} (h : Cmd.SatList rd ρ (sponge tk msg m out)) :
    HashR rd (msg.map (Tm.eval ρ)) (out.map (Tm.eval ρ)) := by
  subst hm
  simp only [sponge, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat,
    KeccakWords] at h
  refine ⟨fun b => [(tk b).eval ρ, (tk (b + 1)).eval ρ, (tk (b + 2)).eval ρ], fun k hk => ?_⟩
  rw [List.length_map] at hk
  obtain ⟨-, -, hR⟩ := h k (Nat.zero_le k) hk
  rw [spongeMsgs_eval, sponge_padded, spongeFlags_eq] at hR
  have ht : Tm.eval ρ (if k = 0 then (spongeMsgs (appR msg ((padTail msg.length).map Tm.const)) k).getD
      8 (.const 0) else tk (k + 1)) = chainTok none (padCells (msg.map (Tm.eval ρ))
        (16 * (msg.map (Tm.eval ρ)).length)) (fun b => [(tk b).eval ρ, (tk (b + 1)).eval ρ,
          (tk (b + 2)).eval ρ]) k := by
    rcases k with _ | j
    · rw [ite_eq_left rfl, eval_getD, spongeMsgs_eval, sponge_padded]
      simp [chainTok, blockWords]
    · simp [chainTok]
  rw [ht, apply_ite (List.map (Tm.eval ρ)), List.length_map] at hR
  simpa [KeccakR, blocks_eq] using hR

/-- **`HashR` gives the sponge's commands**: for words `f` of its token names chosen from the
hash's, a valuation taking the message and output to the hash's words satisfies them. -/
theorem sponge_of_hashR {tk : ℕ → Tm X} {msg out : List (Tm X)} {m : ℕ} (hm : msg.length = m)
    {cs os : List E} (h : HashR rd cs os) (ho : os.length ≤ 3) :
    ∃ f : ℕ → E, ∀ ρ : X → E, msg.map (Tm.eval ρ) = cs → out.map (Tm.eval ρ) = os →
      (∀ j, (tk j).eval ρ = f j) → Cmd.SatList rd ρ (sponge tk msg m out) := by
  subst hm
  obtain ⟨ws, hw⟩ := h
  refine ⟨fun j => if 2 ≤ j then (ws (j - 2)).getD 2 0 else 0, fun ρ hm hos hf => ?_⟩
  have hl : (msg.map (Tm.eval ρ)).length = msg.length := List.length_map ..
  simp only [sponge, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat,
    KeccakWords]
  intro k _ hk
  refine ⟨by simp [spongeMsgs], ?_, ?_⟩
  · split
    · rw [← hos] at ho; simpa using ho
    · simp
  rw [spongeMsgs_eval, sponge_padded, spongeFlags_eq, hm]
  have hk' : k < 16 * cs.length / rate + 1 := by rw [← hm, hl]; exact hk
  rcases hw k hk' with hfree | ⟨p, hp, hK⟩
  · exact Or.inl hfree
  refine Or.inr ⟨p, hp, ?_⟩
  have ht : Tm.eval ρ (if k = 0 then (spongeMsgs (appR msg ((padTail msg.length).map Tm.const)) k).getD
      8 (.const 0) else tk (k + 1)) = chainTok none (padCells cs (16 * cs.length)) ws k := by
    rcases k with _ | j
    · rw [ite_eq_left rfl, eval_getD, spongeMsgs_eval, sponge_padded, hm]
      simp [chainTok, blockWords]
    · simp [chainTok, hf]
  rw [ht]
  have hB : blocks msg.length = 16 * cs.length / rate + 1 := by rw [blocks_eq, ← hm, hl]
  by_cases hlast : k + 1 = blocks msg.length
  · rw [ite_eq_left hlast, hos, ← List.length_map (f := Tm.eval ρ), hos]
    rw [ite_eq_left (hB ▸ hlast)] at hK
    rwa [hB]
  · rw [ite_eq_right hlast]
    have hl' : ¬ k + 1 = 16 * cs.length / rate + 1 := hB ▸ hlast
    rw [ite_eq_right hl'] at hK
    rw [hB, show out.length = os.length by rw [← hos, List.length_map]]
    exact keccakAt_congr_outs hK (by simp [chainFlags]) (by simp [chainFlags]; omega)
      (by simp [chainFlags]; omega) (by simp [hf])

end Ref

end
end LeanVM.Guest.B1.Digest
