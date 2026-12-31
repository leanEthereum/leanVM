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
  `sp (2 j)` and `sp (2 j + 1)`, its last block writing `out` under the mode `last`;
* `absorbCmds_writes`, `absorbCmds_complete`: its commands hold exactly when `out` is written of the state after the
  cells' bytes, on the honest states and halves;
* `sponge tk sp msg m out`, `sponge_digest`: `keccak_cells` over `m` message cells, the padding cells constants, and the
  digest it writes.
-/

namespace LeanVM.Guest.Ref

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

variable {X : Type}

/-- The padding cells after `m` message cells: `padCellsWith sfx` of `16 m` bytes past the message. -/
def padTailWith (sfx m : Nat) : List E := (padCellsWith sfx (List.replicate m 0) (16 * m)).drop m

/-- The padding cells after `m` message cells, Keccak-256's. -/
def padTail (m : Nat) : List E := padTailWith 0x01 m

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

/-- Block `b`'s thirteen read words among `B` over the padded cells `P`: its nine message words, added to the rate cells of
the state it continues, `st` or the one block `b - 1` wrote, and that state's capacity; the words alone, over the zero
capacity, for a first block with no `st`. -/
def absorbIns (tk sp : Nat → Tm X) (st P : List (Tm X)) (B b : Nat) : List (Tm X) :=
  (List.range 13).map fun c =>
    let m : Tm X := if c < 9 then spongeWord sp P B b c else .const 0
    if b = 0 then (if st.isEmpty then m else spongeAdd (st.getD c (.const 0)) m)
    else spongeAdd (tk (13 * (b - 1) + c)) m

/-- Block `b`'s flags among `B`: its layout; each block but the last writes its state in the next
block's layout, the last under the mode `last`. -/
def absorbFlags (last : KeccakWrite) (B b : Nat) : KeccakFlags :=
  ⟨cellLayout (inLayout b), if b + 1 = B then last else .state (cellOutLayout (inLayout (b + 1)))⟩

/-- **A chain over the cells `P`** in `B` blocks from the state `st`: the shared cells split, then one `KECCAK` a block,
the last into `out` under the mode `last`, the others into their states' cells `tk`. -/
def absorbCmds (tk sp : Nat → Tm X) (st P : List (Tm X)) (B : Nat) (out : List (Tm X)) (last : KeccakWrite) :
    List (Cmd X) :=
  appR (splitCmds sp P B) (unroll 0 B fun b =>
    [.keccak (absorbIns tk sp st P B b) (if b + 1 = B then out else spongeState tk b) (absorbFlags last B b)])

/-- **`keccak_cells msg out`**, `msg` of `m` cells, `out` two cells. The padding is a function of `m` alone, so the kernel
evaluates it once per length. -/
def sponge (tk sp : Nat → Tm X) (msg : List (Tm X)) (m : Nat) (out : List (Tm X)) : List (Cmd X) :=
  absorbCmds tk sp [] (appR msg ((padTail m).map Tm.const)) (blocks m) out .two

private theorem modify_append_ge {α : Type} (r : List α) (f : α → α) :
    ∀ (l : List α) {i : Nat}, l.length ≤ i → (l ++ r).modify i f = l ++ r.modify (i - l.length) f
  | [], i, _ => by simp
  | a :: l, i + 1, h => by
    simp [List.modify_succ_cons, modify_append_ge r f l (i := i) (by simpa using h)]

theorem padCellsWith_eq (sfx : Nat) (cs : List E) :
    padCellsWith sfx cs (16 * cs.length) = cs ++ padTailWith sfx cs.length := by
  have h1 : cs.length ≤ 16 * cs.length / 16 := by omega
  have h2 : cs.length ≤ (rate * (16 * cs.length / rate + 1) - 1) / 16 := by simp only [rate]; omega
  have e : ∀ l : List E, l.length = cs.length → padCellsWith sfx l (16 * cs.length) = l ++
      ((List.replicate (padRead (16 * cs.length) - cs.length) 0).modify
        (16 * cs.length / 16 - cs.length) (· + byteCell (16 * cs.length) sfx)).modify
          ((rate * (16 * cs.length / rate + 1) - 1) / 16 - cs.length)
          (· + byteCell (rate * (16 * cs.length / rate + 1) - 1) 0x80) := fun l hl => by
    rw [padCellsWith, xorByte, xorByte, hl, modify_append_ge _ _ _ (hl ▸ h1), modify_append_ge _ _ _ (by
      simpa [hl] using h2), hl]
  rw [padTailWith, e cs rfl, e _ (List.length_replicate ..), List.drop_left' (List.length_replicate ..)]

theorem padCells_eq (cs : List E) : padCells cs (16 * cs.length) = cs ++ padTail cs.length :=
  padCellsWith_eq 0x01 cs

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

/-- The halves of each shared cell are its own, or sum to it. -/
theorem halves_of_split {rd : Reader} {ρ : X → E} {sp : Nat → Tm X} {P : List (Tm X)} {B : Nat}
    (h : Cmd.SatList rd ρ (splitCmds sp P B)) (j : Nat) (hj : 2 * j + 1 < B) :
    let c := (P.map (Tm.eval ρ)).getD (17 * j + 8) 0
    halfLow ρ sp P j + y * halfHigh ρ sp P j = c ∨
      halfLow ρ sp P j = lowHalf c ∧ halfHigh ρ sp P j = highHalf c := by
  have h := splitCmds_sat.mp h j hj
  unfold halfLow halfHigh
  rw [← eval_getD] at h ⊢
  cases hc : P.getD (17 * j + 8) (.const 0) with
  | const w => exact .inr ⟨rfl, rfl⟩
  | _ =>
    rw [hc] at h
    exact .inl (h.resolve_left (by simp))

/-- Block `b`'s read words: its message words, zero past them, added to the cells of the state it continues. -/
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

section Absorb

variable {rd : Reader} {ρ : X → E} {tk sp : Nat → Tm X} {st P out : List (Tm X)} {B : Nat} {last : KeccakWrite}
  {S0 : KeccakState}

/-- A chain's commands, on words: the halves tied to the shared cells, and each block's `KECCAK`. -/
theorem absorbCmds_sat : Cmd.SatList rd ρ (absorbCmds tk sp st P B out last) ↔
    Cmd.SatList rd ρ (splitCmds sp P B) ∧ ∀ b < B, KeccakWords ((absorbIns tk sp st P B b).map (Tm.eval ρ))
      ((if b + 1 = B then out else spongeState tk b).map (Tm.eval ρ)) (absorbFlags last B b) := by
  simp only [absorbCmds, appR_eq, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil, and_true,
    Cmd.Sat, Nat.zero_le, true_implies]

/-- **What a chain's commands write**: the last block's output words are written of the state after the cells' bytes, from
the state `S0` whose cells `st` are. -/
theorem absorbCmds_writes (hB : 0 < B) (hst : ∀ c : Fin 13, (st.getD c (.const 0)).eval ρ = cellsOfState S0 false c)
    (h : Cmd.SatList rd ρ (absorbCmds tk sp st P B out last)) :
    KeccakWrites (absorbFlags last B (B - 1)) (absorbChunks B S0 (cellsBytes (P.map (Tm.eval ρ))))
      (out.map (Tm.eval ρ)) := by
  obtain ⟨hsplit, h⟩ := absorbCmds_sat.mp h
  have := chain_writes (S0 := S0) (fl := absorbFlags last B)
    (is := fun b ↦ (absorbIns tk sp st P B b).map (Tm.eval ρ))
    (os := fun b ↦ (if b + 1 = B then out else spongeState tk b).map (Tm.eval ρ))
    (fun _ _ ↦ rfl) (fun b hb ↦ by simp only [absorbFlags, show ¬ b + 1 = B by omega, ↓reduceIte])
    (fun b hb ↦ (h b hb).2.2) (halves_of_split hsplit) (fun b hb c ↦ by
      rw [cellsOf_absorbIns]
      congr 1
      rcases Nat.eq_zero_or_pos b with rfl | hb0
      · exact hst c
      · simp only [show b ≠ 0 by omega, show ¬ b - 1 + 1 = B by omega, ↓reduceIte, spongeState, List.map_map,
          List.getD_map_range _ c.isLt, Function.comp_apply]) (B - 1) (by omega)
  rwa [show B - 1 + 1 = B by omega, ite_eq_left rfl] at this

/-- **A chain's commands hold** on the honest states and halves: when the cells have zero top limbs, and the half word of
an even last block eight bytes. -/
theorem absorbCmds_complete (hst : ∀ c : Fin 13, (st.getD c (.const 0)).eval ρ = cellsOfState S0 false c)
    (hP : ∀ i, ((P.map (Tm.eval ρ)).getD i 0).limb 2 = 0)
    (hl : (B - 1) % 2 = 0 → WordHolds 8 ((P.map (Tm.eval ρ)).getD (17 * (B - 1) / 2 + 8) 0))
    (hsp : ∀ j, 2 * j + 1 < B → (sp (2 * j)).eval ρ = lowHalf ((P.map (Tm.eval ρ)).getD (17 * j + 8) 0) ∧
      (sp (2 * j + 1)).eval ρ = highHalf ((P.map (Tm.eval ρ)).getD (17 * j + 8) 0))
    (htk : ∀ b, b + 1 < B → ∀ c : Fin 13, (tk (13 * b + c)).eval ρ =
      cellsOfState (absorbChunks (b + 1) S0 (cellsBytes (P.map (Tm.eval ρ)))) (inLayout (b + 1)) c)
    (hlen : out.length = last.words)
    (hout : KeccakWrites (absorbFlags last B (B - 1)) (absorbChunks B S0 (cellsBytes (P.map (Tm.eval ρ))))
      (out.map (Tm.eval ρ))) :
    Cmd.SatList rd ρ (absorbCmds tk sp st P B out last) := by
  have hhalf : ∀ j, 2 * j + 1 < B → halfLow ρ sp P j = lowHalf ((P.map (Tm.eval ρ)).getD (17 * j + 8) 0) ∧
      halfHigh ρ sp P j = highHalf ((P.map (Tm.eval ρ)).getD (17 * j + 8) 0) := by
    intro j hj
    have := hsp j hj
    unfold halfLow halfHigh
    rw [← eval_getD] at this ⊢
    cases hc : P.getD (17 * j + 8) (.const 0) with
    | const w => exact ⟨rfl, rfl⟩
    | _ => rw [hc] at this; exact this
  refine absorbCmds_sat.mpr ⟨splitCmds_sat.mpr fun j hj ↦ .inr ?_, fun b hb ↦ ⟨by simp [absorbIns], ?_, ?_⟩⟩
  · rw [(hsp j hj).1, (hsp j hj).2]
    exact (split_cell (wordHolds_lowHalf _) (wordHolds_highHalf _)).mpr ⟨rfl, rfl, hP _⟩
  · by_cases hB : b + 1 = B
    · simp [keccakOutCount, absorbFlags, hB, hlen]
    · simp [keccakOutCount, absorbFlags, hB, spongeState, KeccakWrite.words]
  · have hprev : absorbBlock (absorbChunks b S0 (cellsBytes (P.map (Tm.eval ρ))))
        (blockBytes (inLayout b) ((P.map (Tm.eval ρ)).drop (17 * b / 2))) =
          absorbChunks (b + 1) S0 (cellsBytes (P.map (Tm.eval ρ))) := by
      rw [blockBytes_drop, ← absorbBlock_take, ← absorbChunks_succ]
    refine KeccakHolds.of_block (odd := inLayout b) rfl (S := absorbChunks b S0 (cellsBytes (P.map (Tm.eval ρ))))
      (blk := (P.map (Tm.eval ρ)).drop (17 * b / 2)) (fun c _ ↦ by rw [List.getD_drop]; exact hP _) (fun c ↦ ?_) ?_
    · rw [cellsOf_absorbIns, chainWord_eq hb hhalf fun h2 hB ↦ by
        have hb1 : B - 1 = b := by omega
        rw [hb1] at hl
        exact hl h2]
      congr 1
      cases b with
      | zero => exact hst c
      | succ b => exact htk b hb c
    · rw [hprev]
      by_cases hB : b + 1 = B
      · rw [ite_eq_left hB, hB]
        rwa [show B - 1 = b by omega] at hout
      · rw [ite_eq_right hB]
        refine (keccakWrites_state (by simp only [absorbFlags, hB, ↓reduceIte]; rfl)).mpr fun c ↦ ?_
        rw [layout_cellOutLayout, stateWord_cells, spongeState, List.map_map, List.getD_map_range _ c.isLt]
        exact htk b (by omega) c

end Absorb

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

/-- **The half word of an even last block of padded cells holds eight bytes**: it is a padding cell, and its bytes past the
eighth are past the block. -/
theorem wordHolds_padCells (sfx : Nat) (cs : List E) (h : 16 * cs.length / rate % 2 = 0) :
    WordHolds 8 ((padCellsWith sfx cs (16 * cs.length)).getD (17 * (16 * cs.length / rate) / 2 + 8) 0) := by
  have hb : ∀ pos v : Nat, pos % 16 < 8 → WordHolds 8 (byteCell pos v) := fun pos v hp ↦ by
    rw [byteCell, ite_eq_left hp]
    exact wordHolds_lowHalf (LeanVM.Core.word _ 0)
  have hx : ∀ (l : List E) (pos v i : Nat), (pos / 16 = i → pos % 16 < 8) → WordHolds 8 (l.getD i 0) →
      WordHolds 8 ((xorByte l pos v).getD i 0) := by
    intro l pos v i hp hl
    simp only [xorByte, List.getD_eq_getElem?_getD, List.getElem?_modify] at hl ⊢
    cases hli : l[i]? with
    | none => simpa [hli] using hl
    | some a =>
      rw [hli] at hl
      by_cases hi : pos / 16 = i
      · simpa [hi] using WordHolds.add (n := 8) hl (hb pos v (hp hi))
      · simpa [hi] using hl
  have hz : (cs ++ List.replicate (padRead (16 * cs.length) - cs.length) 0).getD
      (17 * (16 * cs.length / rate) / 2 + 8) 0 = 0 := by
    rw [List.getD_append_right _ _ _ _ (by simp only [rate] at h ⊢; omega), List.getD_eq_getElem?_getD,
      List.getElem?_replicate]
    split <;> rfl
  unfold padCellsWith
  refine hx _ _ _ _ (fun _ ↦ by simp only [rate] at h ⊢; omega) (hx _ _ _ _ (fun _ ↦ by omega) ?_)
  rw [hz]
  exact wordHolds_zero 8

/-- **The sponge's digest**: when its commands hold, the two cells `out` are the first of the
Keccak-256 digest of the message's bytes. -/
theorem sponge_digest {rd : Reader} {ρ : X → E} (tk sp : Nat → Tm X) (msg : List (Tm X)) {m : Nat}
    (hm : msg.length = m) (out : List (Tm X)) (ho : out.length = 2)
    (h : Cmd.SatList rd ρ (sponge tk sp msg m out)) :
    out.map (Tm.eval ρ) =
      [(digestHalves (keccak256 (cellsBytes (msg.map (Tm.eval ρ))))).1,
        (digestHalves (keccak256 (cellsBytes (msg.map (Tm.eval ρ))))).2] := by
  subst hm
  set B := blocks msg.length with hB
  set P := appR msg ((padTail msg.length).map Tm.const) with hPdef
  set cs := msg.map (Tm.eval ρ)
  have hP : P.map (Tm.eval ρ) = padCells cs (16 * cs.length) := by
    have e := padCells_eq cs
    simp only [cs, List.length_map] at e
    simp [P, appR_eq, e, cs, Function.comp_def, Tm.eval]
  have hBc : B = 16 * cs.length / rate + 1 := by
    show blocks msg.length = _
    rw [show cs.length = msg.length from List.length_map ..]
    rfl
  have hB0 : 0 < B := by rw [hBc]; exact Nat.succ_pos _
  have hW := absorbCmds_writes (st := []) (S0 := zeroState) hB0 (fun c ↦ (cellsOfState_zero false c).symm) h
  have htwo : (absorbFlags .two B (B - 1)).write = .two := by
    simp only [absorbFlags, show B - 1 + 1 = B by omega, ↓reduceIte]
  -- Its digest is Keccak-256 of the message.
  have hdig : digestOf (absorbChunks B zeroState (cellsBytes (P.map (Tm.eval ρ)))) = keccak256 (cellsBytes cs) := by
    rw [hP, ← absorbChunks_take, hBc, padCells_bytes cs _ le_rfl (getD_cellsBytes_of_le le_rfl),
      List.take_of_length_le (by simp), keccak256_eq_absorbChunks, length_cellsBytes]
  have h0 := hW.first (.inl htwo)
  have h1 := hW.second (.inl htwo)
  rw [hdig] at h0 h1
  match out, ho with
  | [o0, o1], _ =>
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
    simp [h0, h1]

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
  have h0 := hW.first (.inl rfl)
  have h1 := hW.second (.inl rfl)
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
  exact (keccakWrites_two rfl).mpr h

end
end LeanVM.Guest.Ref
