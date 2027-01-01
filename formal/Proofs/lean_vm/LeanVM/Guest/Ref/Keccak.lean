/-
  LeanVM.Guest.Ref.Keccak

  The `keccak` builtins on message cells, as commands of reference functions: the chain of
  `KECCAK`s the compiler lowers them to, each block added to the state the one before wrote, and
  the digest it computes.
-/

module

public import LeanVM.Guest.Ref.Lang
public import LeanVM.Guest.Value.KeccakChain
public import LeanVM.Guest.B1.Common.Basic
import LeanVM.ToMathlib.List
import Mathlib.Data.List.GetD
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The sponge, as commands

`keccak_cells cells out` and `keccak a b out` (`formal/Proofs/lean_vm/LeanVM/Dsl/README.md`) hash the
bytes of their message cells with Keccak-256 and write the digest's first one or two cells. The
builder emits a chain of `KECCAK` instructions for them (`Keccak.absorb`, as
`LeanVM.Core.Value.KeccakSponge` transcribes it): the message's `16 m` bytes padded
(`padCells`), block `b` reading its nine message cells from cell `17b / 2` in the layout of `b`'s
parity, the first over the zero capacity, each later one added to the thirteen-cell state the
block before it wrote (a message cell the constant zero reads the state's cell itself) and reading
that state's capacity; each block but the last writes its state, in the next block's layout, the
last the output cells. The cell an even block shares with the odd one after it is read in halves, two hinted words tied
to it by `lo + y·hi = cell` (`B.splitHalves`), or two constants of a constant cell.

* `absorbCmds tk sp st P B out last`: that chain over any cells `P` in `B` blocks, from the state `st` (`[]` the zero
  one), the states' cells named `tk` (block `b`'s cell `c` is `tk (13 b + c)`), the halves of the `j`-th shared cell
  `sp (2 j)` and `sp (2 j + 1)`, its last block writing `out` in the output layout `last`;
* `sponge tk sp msg m out`: `keccak_cells` over `m` message cells, the padding cells constants. Its digest is
  `B1.Digest.sponge_hashR` and `HashR.sound` (`B1/Digest/Chain.lean`).
-/

namespace LeanVM.Guest.Ref

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

variable {X : Type}

/-- The padding cells after `m` message cells: `padCells` of `16 m` bytes past the message. -/
def padTail (m : Nat) : List E := (padCells (List.replicate m 0) (16 * m)).drop m

/-- The blocks a message of `m` cells takes. -/
def blocks (m : Nat) : Nat := 16 * m / rate + 1

/-- A message cell added to a state's cell, as the compiler's `XOR` makes it (`sponge_xor`): the
constant zero leaves the state's cell. -/
def spongeAdd (st t : Tm X) : Tm X :=
  match t with
  | .const w => if w = 0 then st else .add st t
  | _ => .add st t

/-- The cell `c < 13` of the state block `b` writes. -/
def spongeState (tk : Nat → Tm X) (b : Nat) : List (Tm X) := (List.range 13).map fun c => tk (13 * b + c)

/-- The halves of the `j`-th shared cell `t`: a constant's, or the values `sp (2 j)` and `sp (2 j + 1)`. -/
def halves (sp : Nat → Tm X) (t : Tm X) (j : Nat) : Tm X × Tm X :=
  match t with
  | .const w => (.const (lowHalf w), .const (highHalf w))
  | _ => (sp (2 * j), sp (2 * j + 1))

/-- The commands that tie the halves of the cells shared by `B` blocks over the padded cells `P` to them, a constant's
none. -/
def splitCmds (sp : Nat → Tm X) (P : List (Tm X)) (B : Nat) : List (Cmd X) :=
  unroll 0 (B / 2) fun j =>
    match P.getD (17 * j + 8) (.const 0) with
    | .const _ => []
    | t => [.eq t (.add (sp (2 * j)) (.mul (.const (LeanVM.Core.word 0 1)) (sp (2 * j + 1))))]

/-- Word `c < 9` of block `b` among `B` over the padded cells `P` (`chainWord`). -/
def spongeWord (sp : Nat → Tm X) (P : List (Tm X)) (B b c : Nat) : Tm X :=
  if b % 2 = 1 ∧ c = 0 then (halves sp (P.getD (17 * (b / 2) + 8) (.const 0)) (b / 2)).2
  else if b % 2 = 0 ∧ c = 8 ∧ b + 1 < B then (halves sp (P.getD (17 * (b / 2) + 8) (.const 0)) (b / 2)).1
  else P.getD (17 * b / 2 + c) (.const 0)

/-- Block `b`'s thirteen read words among `B` over the padded cells `P`: its nine words of `P`, added to the first nine
of the state it continues, `st` or the one block `b - 1` wrote, and that state's capacity; the words alone, over the
zero capacity, for a first block with no `st`. -/
def absorbIns (tk sp : Nat → Tm X) (st P : List (Tm X)) (B b : Nat) : List (Tm X) :=
  (List.range 13).map fun c =>
    let m : Tm X := if c < 9 then spongeWord sp P B b c else .const 0
    if b = 0 then (if st.isEmpty then m else spongeAdd (st.getD c (.const 0)) m)
    else spongeAdd (tk (13 * (b - 1) + c)) m

/-- **A chain over the cells `P`** in `B` blocks from the state `st`: the shared cells split, then one `KECCAK` a block,
the last into `out` in the output layout `last`, the others into their states' cells `tk`. -/
def absorbCmds (tk sp : Nat → Tm X) (st P : List (Tm X)) (B : Nat) (out : List (Tm X)) (last : KeccakOutputLayout) :
    List (Cmd X) :=
  appR (splitCmds sp P B) (unroll 0 B fun b =>
    [.keccak (absorbIns tk sp st P B b) (if b + 1 = B then out else spongeState tk b) (absorbFlags last B b)])

/-- **`keccak_cells msg out`**, `msg` of `m` cells, `out` two cells. The padding is a function of `m` alone, so the
kernel evaluates it once per length. -/
def sponge (tk sp : Nat → Tm X) (msg : List (Tm X)) (m : Nat) (out : List (Tm X)) : List (Cmd X) :=
  absorbCmds tk sp [] (appR msg ((padTail m).map Tm.const)) (blocks m) out 8

private theorem modify_append_ge {α : Type} (r : List α) (f : α → α) :
    ∀ (l : List α) {i : Nat}, l.length ≤ i → (l ++ r).modify i f = l ++ r.modify (i - l.length) f
  | [], i, _ => by simp
  | a :: l, i + 1, h => by
    simp [List.modify_succ_cons, modify_append_ge r f l (i := i) (by simpa using h)]

/-- **The padded cells of a message of whole cells** are its cells, then the padding's. -/
theorem padCells_eq (cs : List E) : padCells cs (16 * cs.length) = cs ++ padTail cs.length := by
  have h1 : cs.length ≤ 16 * cs.length / 16 := by omega
  have h2 : cs.length ≤ (rate * (16 * cs.length / rate + 1) - 1) / 16 := by simp only [rate]; omega
  have e : ∀ l : List E, l.length = cs.length → padCells l (16 * cs.length) = l ++
      ((List.replicate (padRead (16 * cs.length) - cs.length) 0).modify
        (16 * cs.length / 16 - cs.length) (· + byteCell (16 * cs.length) 0x01)).modify
          ((rate * (16 * cs.length / rate + 1) - 1) / 16 - cs.length)
          (· + byteCell (rate * (16 * cs.length / rate + 1) - 1) 0x80) := fun l hl => by
    rw [padCells, padCellsWith, xorByte, xorByte, hl, modify_append_ge _ _ _ (hl ▸ h1), modify_append_ge _ _ _ (by
      simpa [hl] using h2), hl]
  rw [padTail, e cs rfl, e _ (List.length_replicate ..), List.drop_left' (List.length_replicate ..)]

/-- Evaluating an entry of a list of terms is the entry of the list of their values. -/
theorem eval_getD (ρ : X → E) (P : List (Tm X)) (i : Nat) :
    (P.getD i (.const 0)).eval ρ = (P.map (Tm.eval ρ)).getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[i]? <;> rfl

/-- A sponge addition evaluates to the sum of its terms' values. -/
theorem eval_spongeAdd (ρ : X → E) (st t : Tm X) :
    (spongeAdd st t).eval ρ = st.eval ρ + t.eval ρ := by
  unfold spongeAdd
  split
  · split
    · subst_vars; simp [Tm.eval]
    · rfl
  · rfl

/-- The halves of the shared cell `j`, evaluated. -/
def halfLow (ρ : X → E) (sp : Nat → Tm X) (P : List (Tm X)) (j : Nat) : E :=
  (halves sp (P.getD (17 * j + 8) (.const 0)) j).1.eval ρ

@[inherit_doc halfLow]
def halfHigh (ρ : X → E) (sp : Nat → Tm X) (P : List (Tm X)) (j : Nat) : E :=
  (halves sp (P.getD (17 * j + 8) (.const 0)) j).2.eval ρ

theorem eval_spongeWord (ρ : X → E) (sp : Nat → Tm X) (P : List (Tm X)) (B b c : Nat) :
    (spongeWord sp P B b c).eval ρ =
      chainWord (P.map (Tm.eval ρ)) (halfLow ρ sp P) (halfHigh ρ sp P) B b c := by
  unfold spongeWord chainWord halfLow halfHigh
  split_ifs <;> first | rfl | exact eval_getD ρ P _

/-- **The split's commands hold** exactly when the halves of each shared cell that is no constant sum to it. -/
theorem splitCmds_sat {rd : Reader} {ρ : X → E} {sp : Nat → Tm X} {P : List (Tm X)} {B : Nat} :
    Cmd.SatList rd ρ (splitCmds sp P B) ↔ ∀ j, 2 * j + 1 < B → (∃ w, P.getD (17 * j + 8) (.const 0) = .const w) ∨
      (sp (2 * j)).eval ρ + y * (sp (2 * j + 1)).eval ρ = (P.map (Tm.eval ρ)).getD (17 * j + 8) 0 := by
  simp only [splitCmds, Cmd.satList_unroll, Nat.zero_le, true_implies]
  refine forall_congr' fun j ↦ imp_congr (by omega) ?_
  rw [← eval_getD]
  cases P.getD (17 * j + 8) (.const 0) <;>
    simp [Cmd.satList_cons, Cmd.satList_nil, Cmd.Sat, Tm.eval, eq_comm, show LeanVM.Core.word 0 1 = y from rfl]

/-- Block `b`'s read words: its words of `P`, zero past them, added to the cells of the state it continues. -/
theorem cellsOf_absorbIns (ρ : X → E) (tk sp : Nat → Tm X) (st P : List (Tm X)) (B b : Nat) (c : Fin 13) :
    cellsOf ((absorbIns tk sp st P B b).map (Tm.eval ρ)) c =
      (if b = 0 then (st.getD c (.const 0)).eval ρ else (tk (13 * (b - 1) + c)).eval ρ) +
        if c.val < 9 then chainWord (P.map (Tm.eval ρ)) (halfLow ρ sp P) (halfHigh ρ sp P) B b c else 0 := by
  rw [cellsOf, absorbIns, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map,
    List.getElem?_range c.isLt]
  simp only [Option.map_some, Option.getD_some]
  have hm : Tm.eval ρ (if c.val < 9 then spongeWord sp P B b c else .const 0) =
      if c.val < 9 then chainWord (P.map (Tm.eval ρ)) (halfLow ρ sp P) (halfHigh ρ sp P) B b c else 0 := by
    split
    · exact eval_spongeWord ..
    · rfl
  split
  · split
    · rename_i h
      rw [hm, List.isEmpty_iff.mp h]
      exact (zero_add _).symm
    · rw [eval_spongeAdd, hm]
  · rw [eval_spongeAdd, hm]

/-- A chain's commands, on words: the halves tied to the shared cells, and each block's `KECCAK`. -/
theorem absorbCmds_sat {rd : Reader} {ρ : X → E} {tk sp : Nat → Tm X} {st P out : List (Tm X)} {B : Nat}
    {last : KeccakOutputLayout} : Cmd.SatList rd ρ (absorbCmds tk sp st P B out last) ↔
    Cmd.SatList rd ρ (splitCmds sp P B) ∧ ∀ b < B, KeccakWords ((absorbIns tk sp st P B b).map (Tm.eval ρ))
      ((if b + 1 = B then out else spongeState tk b).map (Tm.eval ρ)) (absorbFlags last B b) := by
  simp only [absorbCmds, appR_eq, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil, and_true,
    Cmd.Sat, Nat.zero_le, true_implies]

/-- A byte lands in limb `0` or `1`: `xorByte` keeps cells' top limbs zero. -/
private theorem limb2_xorByte {l : List E} (h : ∀ i, (l.getD i 0).limb 2 = 0) (pos v i : Nat) :
    ((xorByte l pos v).getD i 0).limb 2 = 0 := by
  have hb : (byteCell pos v).limb 2 = 0 := by unfold byteCell; split <;> rfl
  have hi := h i
  rw [List.getD_eq_getElem?_getD] at hi ⊢
  cases hl : l[i]? with
  | none => simp only [xorByte, List.getElem?_modify, hl]; exact limb_zero 2
  | some a =>
    rw [hl, Option.getD_some] at hi
    simp only [xorByte, List.getElem?_modify, hl]
    by_cases hk : pos / 16 = i <;> simp [hk, limb_add, hi, hb]

/-- **The padded cells' top limbs are zero** when the message cells' are. -/
theorem limb2_padCells {cs : List E} (h : ∀ c ∈ cs, c.limb 2 = 0) (len i : Nat) :
    ((padCells cs len).getD i 0).limb 2 = 0 := by
  refine limb2_xorByte (limb2_xorByte (fun j ↦ ?_) _ _) _ _ i
  rw [List.getD_eq_getElem?_getD]
  cases hx : (cs ++ List.replicate (padRead len - cs.length) 0)[j]? with
  | none => exact limb_zero 2
  | some a =>
    rcases List.mem_append.mp (List.mem_of_getElem? hx) with hm | hm
    · exact h a hm
    · rw [List.eq_of_mem_replicate hm]; exact limb_zero 2

/-- **Word `8` of an even last block of padded cells holds eight bytes**: it is a padding cell, and its bytes past the
eighth are past the block. -/
theorem wordHolds_padCells (cs : List E) (h : 16 * cs.length / rate % 2 = 0) :
    WordHolds 8 ((padCells cs (16 * cs.length)).getD (17 * (16 * cs.length / rate) / 2 + 8) 0) := by
  have hb : ∀ pos v : Nat, pos % 16 < 8 → WordHolds 8 (byteCell pos v) := fun pos v hp ↦ by
    rw [byteCell, ite_eq_left hp]
    exact wordHolds_lowHalf (LeanVM.Core.word _ 0)
  rw [padCells, padCellsWith_getD _ _ _ (by unfold padRead; omega), List.getD_eq_default _ _ (by
    simp only [rate] at h ⊢; omega), zero_add]
  refine WordHolds.add ?_ ?_ <;> split
  · exact hb _ _ (by omega)
  · exact wordHolds_zero 8
  · exact hb _ _ (by simp only [rate] at h ⊢; omega)
  · exact wordHolds_zero 8

/-! ## One `KECCAK` of 64 bytes -/

/-- The compiler's padded cells of a 64-byte message are `hash2Msgs`. -/
theorem padCells_pair (a0 a1 b0 b1 : E) :
    padCells [a0, a1, b0, b1] 64 = hash2Msgs a0 a1 b0 b1 := by
  simp [padCells, padCellsWith, xorByte, padRead, rate, byteCell, hash2Msgs, List.modify, word]

/-- The thirteen state cells `keccak l r out` reads are a block's over the zero state. -/
private theorem hash2_cells (l0 l1 r0 r1 : E) (c : Fin 13) :
    cellsOf (hash2Ins l0 l1 r0 r1) c = cellsOfState zeroState false c +
      if c.val < 9 then blockWord false (padCells [l0, l1, r0, r1] 64) c else 0 := by
  rw [cellsOfState_zero, zero_add, padCells_pair]
  fin_cases c <;> rfl

/-- The state `keccak l r out` outputs: the 64 bytes padded, absorbed into the zero state. -/
private theorem hash2_digest (l0 l1 r0 r1 : E) :
    digestOf (absorbBlock zeroState (blockBytes false (padCells [l0, l1, r0, r1] 64))) =
      keccak256 (cellsBytes [l0, l1, r0, r1]) := by
  have hb := one_block (cells := [l0, l1, r0, r1]) (len := 64) (by simp) (by decide)
    (getD_cellsBytes_of_le (by simp)) rfl
  rw [List.take_of_length_le (by simp)] at hb
  exact hb.2

/-- **`Cmd.hash2` hashes the pair**: one fresh `KECCAK` of the 64 bytes and their padding, over
the zero capacity, writes the digest's two cells. -/
theorem hash2_pair {l0 l1 r0 r1 o0 o1 : E}
    (h : KeccakWords (hash2Ins l0 l1 r0 r1) [o0, o1] hash2Flags) : HashesPair l0 l1 r0 r1 o0 o1 := by
  obtain ⟨-, -, hK⟩ := h
  have hW := hK.out_block (odd := false) rfl (S := zeroState) (blk := padCells [l0, l1, r0, r1] 64)
    (hash2_cells l0 l1 r0 r1)
  have h0 := hW.digest_fst (.inl rfl)
  have h1 := hW.digest_snd (.inl rfl)
  rw [hash2_digest] at h0 h1
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1
  rw [HashesPair, h0, h1]

/-- **`Cmd.hash2` is the pair's hash**, on cells whose top limbs are zero: its relation holds
exactly when its two output cells are the digest's (`hash2_pair`, and conversely). -/
theorem hash2_iff {l0 l1 r0 r1 o0 o1 : E} (h0 : l0.limb 2 = 0) (h1 : l1.limb 2 = 0)
    (h2 : r0.limb 2 = 0) (h3 : r1.limb 2 = 0) :
    KeccakWords (hash2Ins l0 l1 r0 r1) [o0, o1] hash2Flags ↔ HashesPair l0 l1 r0 r1 o0 o1 := by
  refine ⟨hash2_pair, fun h ↦ ⟨rfl, rfl, KeccakHolds.of_block (odd := false) rfl (fun c hc ↦ ?_)
    (hash2_cells l0 l1 r0 r1) ?_⟩⟩
  · rw [padCells_pair]
    interval_cases c <;> simp [hash2Msgs, LeanVM.Core.word, K.ofBits_zero, limb_zero, h0, h1, h2, h3]
  rw [HashesPair, ← hash2_digest, digestHalves_digestOf, Prod.mk.injEq] at h
  exact (keccakWrites_8 rfl).mpr h

end
end LeanVM.Guest.Ref
