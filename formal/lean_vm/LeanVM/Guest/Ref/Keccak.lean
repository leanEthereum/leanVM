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
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.FinCases

/-!
# The sponge, as commands

`keccak_cells(cells, out)` and `keccak(a, b, out)` (`crates/zkdsl_compiler/zkDSL.md`) hash the
bytes of their message cells with Keccak-256 and write the digest's first one or two cells. The
compiler lowers them to a chain of `KECCAK` instructions (`emit_keccak_message`, as
`LeanVM.Guest.Value.KeccakSponge` transcribes it): the message's `16 m` bytes padded
(`padCells`), block `b` reading its nine message cells from cell `17b / 2` in the layout of `b`'s
parity, the first over the zero capacity, each later one added to the thirteen-cell state the
block before it wrote (a message cell the constant zero reads the state's cell itself) and reading
that state's capacity, both value slots zero; each block but the last writes its state, in the next block's layout, the
last the output cells.

* `sponge tk msg m out`: that chain over the `m` message cells, the states' cells named `tk`
  (block `b`'s cell `c` is `tk (13 b + c)`), the padding cells constants;
* `sponge_digest`: when its commands hold, the one or two cells `out` are the first of the
  Keccak-256 digest of the message's bytes; `sponge_honest`: they hold when the states' cells are
  the honest ones (`spongeAt`) and `out` holds that digest's cells.
-/

namespace LeanVM.Guest.Ref

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash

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

/-- Block `b`'s seventeen read cells over the padded cells `P`: the nine message cells from cell
`17b / 2` and the zero capacity for the first, the nine added to the rate cells of the state block
`b - 1` wrote and that state's capacity for a later one; then the two value slots, zero. -/
def spongeIns (tk : Nat → Tm X) (P : List (Tm X)) (b : Nat) : List (Tm X) :=
  (List.range 13).map (fun c =>
    let m : Tm X := if c < 9 then P.getD (17 * b / 2 + c) (.const 0) else .const 0
    if b = 0 then m else spongeAdd (tk (13 * (b - 1) + c)) m) ++
    [.const 0, .const 0, .const 0, .const 0]

/-- Block `b`'s flags among `B`: its layout; each block but the last writes its state in the next
block's layout, the last the digest's first cell and, for a two-cell `out`, its second. -/
def spongeFlags (B b outCells : Nat) : KeccakFlags :=
  ⟨{ odd := inLayout b, outOdd := decide (b + 1 ≠ B) && !inLayout b,
     outTwo := decide (b + 1 = B ∧ outCells = 2), outAll := decide (b + 1 ≠ B) },
    by by_cases h : b + 1 = B <;> simp [KeccakFlagBits.valid, h]⟩

/-- **`keccak_cells(msg, out)`**, `msg` of `m` cells: one `KECCAK` a block, the last into `out`,
the others into their states' cells `tk`. The padding is a function of `m` alone, so the kernel
evaluates it once per length. -/
def sponge (tk : Nat → Tm X) (msg : List (Tm X)) (m : Nat) (out : List (Tm X)) : List (Cmd X) :=
  unroll 0 (blocks m) fun b =>
    [.keccak (spongeIns tk (appR msg ((padTail m).map Tm.const)) b)
      (if b + 1 = blocks m then out else spongeState tk b) (spongeFlags (blocks m) b out.length)]

private theorem modify_append_ge {α : Type} (r : List α) (f : α → α) :
    ∀ (l : List α) {i : Nat}, l.length ≤ i → (l ++ r).modify i f = l ++ r.modify (i - l.length) f
  | [], i, _ => by simp
  | a :: l, i + 1, h => by
    simp [List.modify_succ_cons, modify_append_ge r f l (i := i) (by simpa using h)]

theorem padCells_eq (cs : List E) : padCells cs (16 * cs.length) = cs ++ padTail cs.length := by
  have h1 : cs.length ≤ 16 * cs.length / 16 := by omega
  have h2 : cs.length ≤ (rate * (16 * cs.length / rate + 1) - 1) / 16 := by simp only [rate]; omega
  have e : ∀ l : List E, l.length = cs.length → padCells l (16 * cs.length) = l ++
      ((List.replicate (padRead (16 * cs.length) - cs.length) 0).modify
        (16 * cs.length / 16 - cs.length) (· + byteCell (16 * cs.length) 1)).modify
          ((rate * (16 * cs.length / rate + 1) - 1) / 16 - cs.length)
          (· + byteCell (rate * (16 * cs.length / rate + 1) - 1) 0x80) := fun l hl => by
    rw [padCells, xorByte, xorByte, hl, modify_append_ge _ _ _ (hl ▸ h1), modify_append_ge _ _ _ (by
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

/-- Block `b`'s read words: the padded cells' from `17b / 2`, past the rate zero, added to the
state cells block `b - 1` wrote. -/
private theorem cells_spongeIns (ρ : X → E) (tk : Nat → Tm X) (P : List (Tm X)) (b : Nat)
    (c : Fin 13) :
    cells13 ((spongeIns tk P b).map (Tm.eval ρ)) c =
      (if b = 0 then 0 else (tk (13 * (b - 1) + c)).eval ρ) +
        if c.val < 9 then ((P.map (Tm.eval ρ)).drop (17 * b / 2)).getD c 0 else 0 := by
  rw [cells13, spongeIns, List.map_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp), List.getElem?_map, List.getElem?_map, List.getElem?_range c.isLt]
  simp only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD]
  have hm : Tm.eval ρ (if c.val < 9 then P[17 * b / 2 + c.val]?.getD (.const 0) else .const 0) =
      if c.val < 9 then ((P.map (Tm.eval ρ)).drop (17 * b / 2))[c.val]?.getD 0 else 0 := by
    split
    · rw [List.getElem?_drop, List.getElem?_map]
      cases P[17 * b / 2 + c.val]? <;> rfl
    · rfl
  split
  · rw [hm, zero_add]
  · rw [eval_spongeAdd, hm]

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

/-- The state after block `b` of the sponge over the cells `cs`: the padded message's first
`b + 1` blocks absorbed into the zero state. -/
def spongeAt (cs : List E) (b : Nat) : KeccakState :=
  absorbChunks (b + 1) zeroState (cellsBytes (padCells cs (16 * cs.length)))

/-- Block `k` absorbs its nine cells into the state the block before it left. -/
private theorem spongeAt_step (cs : List E) (k : Nat) :
    spongeAt cs k = absorbBlock (chainPrev zeroState (spongeAt cs) k)
      (blockBytes (inLayout k) ((padCells cs (16 * cs.length)).drop (17 * k / 2))) := by
  have hprev : chainPrev zeroState (spongeAt cs) k =
      absorbChunks k zeroState (cellsBytes (padCells cs (16 * cs.length))) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rfl
    · simp only [chainPrev, show k ≠ 0 by omega, ↓reduceIte, spongeAt, Nat.sub_add_cancel hk]
  rw [spongeAt, hprev, blockBytes_drop, ← absorbBlock_take, ← absorbChunks_succ]

/-- The last block's state is Keccak-256 of the cells' bytes (`final_chain`). -/
private theorem spongeAt_digest (cs : List E) :
    digestOf (spongeAt cs (16 * cs.length / rate)) = keccak256 (cellsBytes cs) := by
  have hfin := final_chain (cells := cs) (len := 16 * cs.length) (pre := []) (n := 0) (O := spongeAt cs) rfl
    (by omega) (getD_cellsBytes_of_le le_rfl) fun k _ ↦ spongeAt_step cs k
  rw [List.nil_append, List.take_of_length_le (by simp)] at hfin
  exact hfin.2

/-- The layout of the block after `b`: the other one. -/
theorem inLayout_succ (b : Nat) : inLayout (b + 1) = !inLayout b := by
  simp only [inLayout]
  rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;> simp [h2, Nat.add_mod]

/-- **The sponge's digest**: when its commands hold, the one or two cells `out` are the first of the
Keccak-256 digest of the message's bytes. -/
theorem sponge_digest {rd : Reader} {ρ : X → E} (tk : Nat → Tm X) (msg : List (Tm X)) {m : Nat}
    (hm : msg.length = m) (out : List (Tm X)) (ho : out.length = 1 ∨ out.length = 2)
    (h : Cmd.SatList rd ρ (sponge tk msg m out)) :
    out.map (Tm.eval ρ) =
      [(digestHalves (keccak256 (cellsBytes (msg.map (Tm.eval ρ))))).1,
        (digestHalves (keccak256 (cellsBytes (msg.map (Tm.eval ρ))))).2].take out.length := by
  subst hm
  set B := blocks msg.length with hB
  set P := appR msg ((padTail msg.length).map Tm.const) with hPdef
  set cs := msg.map (Tm.eval ρ)
  have hP : P.map (Tm.eval ρ) = padCells cs (16 * cs.length) := by
    have e := padCells_eq cs
    simp only [cs, List.length_map] at e
    simp [P, appR_eq, e, cs, Function.comp_def, Tm.eval]
  simp only [sponge, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat,
    KeccakWords] at h
  simp only [← hPdef, ← hB] at h
  have hBc : B = 16 * cs.length / rate + 1 := by
    show blocks msg.length = _
    rw [show cs.length = msg.length from List.length_map ..]
    rfl
  have hB0 : 0 < B := by rw [hBc]; exact Nat.succ_pos _
  -- The state after block `b`: the chain's.
  let O : ℕ → KeccakState := spongeAt cs
  have hO : ∀ k < B, O k = absorbBlock (chainPrev zeroState O k)
      (blockBytes (inLayout k) ((P.map (Tm.eval ρ)).drop (17 * k / 2))) := fun k _ ↦ by
    rw [hP]; exact spongeAt_step cs k
  -- Every block writes its output state's cells, by induction on the blocks.
  have hW : ∀ b < B, KeccakWrites (spongeFlags B b out.length) (O b)
      ((if b + 1 = B then out else spongeState tk b).map (Tm.eval ρ)) := by
    intro b
    induction b with
    | zero =>
      intro hb
      obtain ⟨-, -, hK⟩ := h 0 le_rfl hb
      have := hK.out_block rfl (S := zeroState)
        (blk := (P.map (Tm.eval ρ)).drop (17 * 0 / 2)) fun c ↦ by
          rw [cells_spongeIns, cellsOfState_zero]; simp
      rw [hO 0 hb]
      simpa [chainPrev, spongeFlags] using this
    | succ b ih =>
      intro hb
      have hprev := ih (by omega)
      rw [ite_eq_right (show ¬ b + 1 = B by omega)] at hprev
      obtain ⟨-, -, hK⟩ := h (b + 1) (by omega) hb
      have hall : (spongeFlags B b out.length).outAll = true := by simp [spongeFlags]; omega
      have hpar : (spongeFlags B b out.length).outOdd = inLayout (b + 1) := by
        simp only [spongeFlags, decide_eq_true (show b + 1 ≠ B by omega), Bool.true_and, inLayout_succ]
      have := hK.out_block rfl (S := O b)
        (blk := (P.map (Tm.eval ρ)).drop (17 * (b + 1) / 2)) fun c ↦ by
          rw [cells_spongeIns, ite_eq_right (Nat.succ_ne_zero b), Nat.add_sub_cancel]
          have hc := hprev.cell_all rfl hall c
          simp only [spongeState, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range c.isLt, Option.map_some, Option.getD_some, Function.comp_apply] at hc
          rw [hc, hpar]
          rfl
      rw [hO (b + 1) hb]
      simpa [chainPrev, spongeFlags] using this
  have hlast : 16 * cs.length / rate = B - 1 := by rw [hBc]; rfl
  have hfin := spongeAt_digest cs
  rw [hlast] at hfin
  have hWl := hW (B - 1) (by omega)
  rw [ite_eq_left (by omega)] at hWl
  have hodd : (spongeFlags B (B - 1) out.length).outOdd = false := by simp [spongeFlags]; omega
  have h0 := hWl.first rfl hodd
  rw [hfin] at h0
  rcases ho with ho | ho
  · match out, ho with
    | [o], _ =>
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero] at h0
      simp [h0]
  · have h1 := hWl.second rfl hodd (by simp [spongeFlags, ho]; omega)
    rw [hfin] at h1
    match out, ho with
    | [o0, o1], _ =>
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
      simp [h0, h1]

/-- **The honest sponge holds**: when the message cells' top limbs are zero, each block but the last
writes its state's cells (`spongeAt`, in the next block's layout) to the names `tk`, and the one or
two cells `out` are the first of the Keccak-256 digest of the message's bytes, the sponge's
commands hold (`sponge_digest` back). -/
theorem sponge_honest {rd : Reader} {ρ : X → E} (tk : Nat → Tm X) (msg : List (Tm X)) {m : Nat}
    (hm : msg.length = m) (out : List (Tm X)) (ho : out.length = 1 ∨ out.length = 2)
    (hmsg : ∀ t ∈ msg, (t.eval ρ).limb 2 = 0)
    (htk : ∀ b, b + 1 < blocks m → ∀ c : Fin 13,
      (tk (13 * b + c)).eval ρ = cellsOfState (spongeAt (msg.map (Tm.eval ρ)) b) (inLayout (b + 1)) c)
    (hout : out.map (Tm.eval ρ) =
      [(digestHalves (keccak256 (cellsBytes (msg.map (Tm.eval ρ))))).1,
        (digestHalves (keccak256 (cellsBytes (msg.map (Tm.eval ρ))))).2].take out.length) :
    Cmd.SatList rd ρ (sponge tk msg m out) := by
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
  simp only [sponge, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat,
    KeccakWords]
  simp only [← hPdef, ← hB]
  intro b _ hb
  refine ⟨by simp [spongeIns], ?_, ?_⟩
  · by_cases hl : b + 1 = B
    · rcases ho with ho | ho <;>
        simp [hl, ho, keccakOutCount, KeccakFlagBits.written, spongeFlags]
    · simp [hl, keccakOutCount, KeccakFlagBits.written, spongeFlags, spongeState]
  have hz : ∀ k : Fin 4, ((spongeIns tk P b).map (Tm.eval ρ)).getD (13 + k) 0 = 0 := fun k ↦ by
    fin_cases k <;> simp [spongeIns, Tm.eval]
  have hcs : ∀ c ∈ cs, c.limb 2 = 0 := fun c hc ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    exact hmsg t ht
  refine KeccakHolds.of_block rfl (fun c ↦ ?_) hz (S := chainPrev zeroState (spongeAt cs) b)
    (blk := (P.map (Tm.eval ρ)).drop (17 * b / 2)) (fun c ↦ ?_) ?_
  · show (((spongeIns tk P b).map (Tm.eval ρ)).getD c.val 0).limb 2 = 0
    by_cases hc : c.val < 13
    · have e := cells_spongeIns ρ tk P b ⟨c.val, hc⟩
      simp only [cells13] at e
      rw [e, limb_add]
      have h1 : (if b = 0 then (0 : E) else (tk (13 * (b - 1) + c.val)).eval ρ).limb 2 = 0 := by
        by_cases hb0 : b = 0
        · simp only [hb0, ↓reduceIte]; exact limb_zero 2
        · simp only [hb0, ↓reduceIte]
          rw [htk (b - 1) (by omega) ⟨c.val, hc⟩]; rfl
      have h2 : (if c.val < 9 then ((P.map (Tm.eval ρ)).drop (17 * b / 2)).getD c.val 0
          else (0 : E)).limb 2 = 0 := by
        split
        · rw [hP, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
          exact limb2_padCells hcs _ _
        · exact limb_zero 2
      rw [h1, h2, add_zero]
    · have h := hz ⟨c.val - 13, by omega⟩
      rw [show 13 + (c.val - 13) = c.val by omega] at h
      rw [h]
      exact limb_zero 2
  · rw [cells_spongeIns]
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · simp [chainPrev, cellsOfState_zero]
    · simp only [chainPrev, show b ≠ 0 by omega, ↓reduceIte, htk (b - 1) (by omega) c,
        Nat.sub_add_cancel hb0]
      rfl
  · rw [hP, show (spongeFlags B b out.length).odd = inLayout b from rfl, ← spongeAt_step cs b]
    by_cases hl : b + 1 = B
    · rw [ite_eq_left hl]
      have hfin := spongeAt_digest cs
      rw [show 16 * cs.length / rate = b by rw [hBc] at hl; omega] at hfin
      have hd := digestHalves_digestOf (spongeAt cs b)
      rw [hfin] at hd
      rw [hd] at hout
      unfold KeccakWrites
      simp only [spongeFlags, hl, decide_false, ne_eq, not_true_eq_false, Bool.false_and]
      intro c hc
      rcases ho with ho | ho
      · match out, ho with
        | [o], _ =>
          simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.reduceAdd,
            List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hout
          simp [KeccakFlagBits.written] at hc
          obtain rfl : c = 0 := Fin.ext (by omega)
          simp [hout]
      · match out, ho with
        | [o0, o1], _ =>
          simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.reduceAdd,
            List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hout
          simp [KeccakFlagBits.written] at hc
          match c, hc with
          | ⟨0, _⟩, _ => simp [hout.1]
          | ⟨1, _⟩, _ => simp [hout.2]
    · rw [ite_eq_right hl]
      unfold KeccakWrites
      simp only [spongeFlags, hl, decide_true, ne_eq, not_false_eq_true, Bool.true_and]
      intro c _
      have hc := htk b (by omega) c
      simp only [spongeState, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range c.isLt, Option.map_some, Option.getD_some, Function.comp_apply]
      rw [hc, inLayout_succ]

/-! ## One `KECCAK` of 64 bytes -/

/-- The compiler's padded cells of a 64-byte message are `hash2Msgs`. -/
theorem padCells_pair (a0 a1 b0 b1 : E) :
    padCells [a0, a1, b0, b1] 64 = hash2Msgs a0 a1 b0 b1 := by
  simp [padCells, xorByte, padRead, rate, byteCell, hash2Msgs, List.modify, word]

/-- The thirteen state cells `keccak(l, r, out)` reads are a block's over the zero state. -/
private theorem hash2_cells (l0 l1 r0 r1 : E) (c : Fin 13) :
    cells13 (hash2Ins l0 l1 r0 r1) c =
      cellsOfState zeroState false c + if c.val < 9 then (padCells [l0, l1, r0, r1] 64).getD c 0 else 0 := by
  rw [cellsOfState_zero, zero_add, padCells_pair]
  fin_cases c <;> rfl

/-- The state `keccak(l, r, out)` outputs: the 64 bytes padded, absorbed into the zero state. -/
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
  have hW := hK.out_block rfl (S := zeroState) (blk := padCells [l0, l1, r0, r1] 64)
    (hash2_cells l0 l1 r0 r1)
  have h0 := hW.first rfl rfl
  have h1 := hW.second rfl rfl rfl
  rw [show hash2Flags.odd = false from rfl, hash2_digest] at h0 h1
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1
  rw [HashesPair, h0, h1]

/-- **`Cmd.hash2` is the pair's hash**, on cells whose top limbs are zero: its relation holds
exactly when its two output cells are the digest's (`hash2_pair`, and conversely). -/
theorem hash2_iff {l0 l1 r0 r1 o0 o1 : E} (h0 : l0.limb 2 = 0) (h1 : l1.limb 2 = 0)
    (h2 : r0.limb 2 = 0) (h3 : r1.limb 2 = 0) :
    KeccakWords (hash2Ins l0 l1 r0 r1) [o0, o1] hash2Flags ↔ HashesPair l0 l1 r0 r1 o0 o1 := by
  refine ⟨hash2_pair, fun h ↦ ⟨rfl, rfl, KeccakHolds.of_block rfl (fun c ↦ ?_)
    (fun k ↦ by fin_cases k <;> rfl) (hash2_cells l0 l1 r0 r1) ?_⟩⟩
  · fin_cases c <;> simp [cellsOf, hash2Ins, hash2Msgs, LeanVM.Guest.word, K.ofBits_zero, limb_zero, h0, h1,
      h2, h3]
  rw [HashesPair, ← hash2_digest, digestHalves_digestOf, Prod.mk.injEq] at h
  exact (keccakWrites_two rfl rfl).mpr h

end
end LeanVM.Guest.Ref
