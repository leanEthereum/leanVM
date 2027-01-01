/-
  LeanVM.Guest.B1.Digest.StatementRef

  `statement_digest`'s reference function and its meaning.
-/

module

public import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.Ref.Keccak
public import LeanVM.Guest.B1.Digest.Interface
import LeanVM.Core.Value.Tower
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# `statement_digest`, from its source

`sdRef` is `statement_digest(iv_0, …, da_1, defer)` of `LeanVM/Guest/Program/` read line by
line (`LeanVM.Guest.Ref.Lang`): the header cells are the first ten parameters' names (a store of
a parameter into a cell is that parameter's word), the deferred words are read at `defer` two at a
time, each pair packed by `pack_pair` into three cells (`pairMsg`: `s`'s top limb and `t`'s low
limb are the hints `top p` and `lo p`, asserted in `K` by `pack64x2`), and
`keccak_cells(cells, st)` into the two cells of `st` is `sponge`, its blocks' states the names
`state j`.

`pair_pins`: a `KECCAK` cell's zero top limb binds the hints to the words' limbs (`sdRef_pins` on the commands), so
the three cells are the words' 48 bytes (`pairCells_eq`, `cellsBytes_pair`). `sdRef_sem` is the meaning;
`Statement.lean` ties the compiled function to it.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.Ref LeanVM.Core.Value
open LeanVM.Protocol.KeccakHash LeanVM.Core.Value.Keccak

@[expose] public section

/-- The names of `statement_digest`. -/
inductive SdName where
  /-- Parameter `i`: `iv_0, iv_1, xd_0, xd_1, sd_0, sd_1, pd_0, pd_1, da_0, da_1, defer`. -/
  | arg (i : ℕ)
  /-- `defer[GEN ** i]`. -/
  | cell (i : ℕ)
  /-- Pair `p`'s hinted top limb of its first word (`s_top[0]`). -/
  | top (p : ℕ)
  /-- Pair `p`'s hinted low limb of its second word (`t_lo[0]`). -/
  | lo (p : ℕ)
  /-- Cell `j` of the hash's states: block `b`'s cell `c` is `state (12 b + c)`. -/
  | state (j : ℕ)
  /-- `st[j]`. -/
  | out (j : ℕ)
  /-- The halves of the cells two blocks share: cell `j` of them `half (2 j)` and `half (2 j + 1)`. -/
  | half (j : ℕ)
  deriving DecidableEq

instance : Coded SdName where
  code
    | .arg i => 7 * i
    | .cell i => 7 * i + 1
    | .top p => 7 * p + 2
    | .lo p => 7 * p + 3
    | .state j => 7 * j + 4
    | .out j => 7 * j + 5
    | .half j => 7 * j + 6

/-- `STMT_PAIRS`: the deferred words' pairs, `DEFER_STMT_CELLS / 2`. -/
abbrev stmtPairs : ℕ := 12

private theorem stmtPairs_eq : stmtPairs = 12 := rfl
private theorem deferStmtCells_eq : deferStmtCells = 24 := rfl

/-- **`pack_pair(cells, at, s, t)`**'s three cells, `s = defer[2p]`, `t = defer[2p + 1]`:
`s + Y_SQ·s₂`, `pack64x2(s₂, t₀) = s₂ + Y_TOWER·t₀` and `(t + t₀)·Y_INV`. -/
def pairMsg (p : ℕ) : List (Tm SdName) :=
  [.add (.v (.cell (2 * p))) (.mul (.const (LeanVM.Core.word 0 0 1)) (.v (.top p))),
    .add (.v (.top p)) (.mul (.const (LeanVM.Core.word 0 1)) (.v (.lo p))),
    .mul (.add (.v (.cell (2 * p + 1))) (.v (.lo p))) (.const (LeanVM.Core.word 1 0 1))]

/-- `STMT_HEADER`: the header cells, the first parameters. -/
abbrev stmtHeader : ℕ := guest_const% STMT_HEADER

/-- `STMT_CELLS`: the hashed cells, the header's and three a pair. -/
abbrev stmtCells : ℕ := guest_const% STMT_CELLS

/-- The hashed cells: the header parameters, then the pairs' cells. -/
def sdMsg : List (Tm SdName) :=
  (List.range stmtHeader).map (Tm.v <| .arg ·) ++ (List.range stmtPairs).flatMap pairMsg

/-- **`statement_digest(iv_0, …, da_1, defer)`.** -/
def sdRef : Func SdName where
  params := [.arg 0, .arg 1, .arg 2, .arg 3, .arg 4, .arg 5, .arg 6, .arg 7, .arg 8, .arg 9,
    .arg 10]
  body := unroll 0 stmtPairs (fun p => [.load (.v (.cell (2 * p))) (.v (.arg stmtHeader)) (2 * p),
      .load (.v (.cell (2 * p + 1))) (.v (.arg stmtHeader)) (2 * p + 1),
      .inK (.v (.top p)) (.v (.lo p))]) ++
    sponge (fun j => .v (.state j)) (fun j => .v (.half j)) sdMsg stmtCells [.v (.out 0), .v (.out 1)]
  rets := [.v (.out 0), .v (.out 1)]

/-! ## `pack_pair` -/

private theorem word_ySq : LeanVM.Core.word 0 0 1 = y * y := by rw [y_mul_y]; rfl

/-- **`pack_pair`'s cells at the honest hints** are the words' 48 bytes in three cells:
`(s₀, s₁)`, `(s₂, t₀)`, `(t₁, t₂)`. -/
theorem pairCells_eq (s t : E) :
    s + LeanVM.Core.word 0 0 1 * ofK (s.limb 2) = E.ofLimbs (s.limb 0) (s.limb 1) 0 ∧
      ofK (s.limb 2) + LeanVM.Core.word 0 1 * ofK (t.limb 0) = E.ofLimbs (s.limb 2) (t.limb 0) 0 ∧
      (t + ofK (t.limb 0)) * LeanVM.Core.word 1 0 1 = E.ofLimbs (t.limb 1) (t.limb 2) 0 := by
  refine ⟨by rw [word_ySq, top_pin_eq], by rw [word_y, ofK_add_y_mul_ofK], ?_⟩
  rw [word_y_inv, add_ofK_mul_y_inv, k_add_self, zero_add]

/-- **`pack_pair` binds its hints**: hints in `K` whose first and last cells have zero top limbs
(`KECCAK` cells) are `s`'s top limb and `t`'s low limb. -/
theorem pair_pins {s t top lo : E} (htop : IsInK top) (hlo : IsInK lo)
    (h1 : (s + LeanVM.Core.word 0 0 1 * top).limb 2 = 0)
    (h3 : ((t + lo) * LeanVM.Core.word 1 0 1).limb 2 = 0) :
    top = ofK (s.limb 2) ∧ lo = ofK (t.limb 0) := by
  refine ⟨(top_pin_iff s top).mp ⟨htop, by rwa [← word_ySq]⟩, ?_⟩
  obtain ⟨l, rfl⟩ := (isInK_iff lo).mp hlo
  rw [word_y_inv, add_ofK_mul_y_inv, ofLimbs_limb2] at h3
  rw [k_add_eq_zero_iff.mp h3]

/-- The three cells' bytes are the two words'. -/
theorem cellsBytes_pair (s t : E) :
    cellsBytes [E.ofLimbs (s.limb 0) (s.limb 1) 0, E.ofLimbs (s.limb 2) (t.limb 0) 0,
      E.ofLimbs (t.limb 1) (t.limb 2) 0] = E.toBytes s ++ E.toBytes t := by
  simp [cellsBytes, cellBytes, E.toBytes, List.append_assoc]

/-! ## The message -/

/-- The pairs' cells, on words. -/
def pairVals (ρ : SdName → E) (p : ℕ) : List E :=
  [ρ (.cell (2 * p)) + LeanVM.Core.word 0 0 1 * ρ (.top p),
    ρ (.top p) + LeanVM.Core.word 0 1 * ρ (.lo p),
    (ρ (.cell (2 * p + 1)) + ρ (.lo p)) * LeanVM.Core.word 1 0 1]

/-- The hashed cells, on the names. -/
private theorem sdMsg_eval (ρ : SdName → E) : sdMsg.map (Tm.eval ρ) =
    [ρ (.arg 0), ρ (.arg 1), ρ (.arg 2), ρ (.arg 3), ρ (.arg 4), ρ (.arg 5), ρ (.arg 6),
      ρ (.arg 7), ρ (.arg 8), ρ (.arg 9)] ++ (List.range stmtPairs).flatMap (pairVals ρ) := by
  simp [sdMsg, pairMsg, List.range_succ, Tm.eval]
  rfl

private theorem sdMsg_length : sdMsg.length = stmtCells := by
  simp [sdMsg, pairMsg, List.range_succ]

/-- No hashed cell is a constant: those two blocks share are split by hints. -/
private theorem sdMsg_ne_const : ∀ t ∈ sdMsg, ∀ w, t ≠ .const w := by
  rintro t ht w rfl
  simp [sdMsg, pairMsg] at ht

/-- A list's words two at a time. -/
private theorem flatMap_range_pairs {α : Type} (f : ℕ → List α) : ∀ n,
    (List.range n).flatMap (fun p => f (2 * p) ++ f (2 * p + 1)) = (List.range (2 * n)).flatMap f
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_pairs f n,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.flatMap_append, List.flatMap_append]
    simp [List.append_assoc]

/-- Twenty-four words' bytes need no padding. -/
private theorem deferredBytes_24 {cells : List E} (hl : cells.length = 24) :
    Node.deferredBytes cells = cells.flatMap E.toBytes := by
  have h : (cells.flatMap E.toBytes).length = 576 := by
    rw [List.length_flatMap]
    simp [E.toBytes, K.toBytes, hl]
  simp [Node.deferredBytes, h]

/-- At the honest hints, the pairs' bytes are the deferred words'. -/
private theorem pairs_bytes {ρ : SdName → E} {cells : List E} (hl : cells.length = 24)
    (hc : ∀ i < 24, ρ (.cell i) = cells.getD i 0)
    (hh : ∀ p < stmtPairs, ρ (.top p) = ofK ((ρ (.cell (2 * p))).limb 2) ∧
      ρ (.lo p) = ofK ((ρ (.cell (2 * p + 1))).limb 0)) :
    cellsBytes ((List.range stmtPairs).flatMap (pairVals ρ)) = Node.deferredBytes cells := by
  rw [deferredBytes_24 hl, cellsBytes, List.flatMap_assoc]
  have e : ∀ p ∈ List.range stmtPairs, (pairVals ρ p).flatMap cellBytes =
      E.toBytes (cells.getD (2 * p) 0) ++ E.toBytes (cells.getD (2 * p + 1) 0) := fun p hp => by
    have hp : p < stmtPairs := List.mem_range.mp hp
    obtain ⟨h1, h2⟩ := hh p hp
    obtain ⟨e1, e2, e3⟩ := pairCells_eq (ρ (.cell (2 * p))) (ρ (.cell (2 * p + 1)))
    rw [stmtPairs_eq] at hp
    rw [pairVals, h1, h2, e1, e2, e3, ← cellsBytes, cellsBytes_pair, hc _ (by omega),
      hc _ (by omega)]
  rw [List.flatMap_congr e, flatMap_range_pairs (fun i => E.toBytes (cells.getD i 0)) stmtPairs]
  have hm : (List.range (2 * stmtPairs)).map (fun i => cells.getD i 0) = cells :=
    List.ext_getElem (by simp [hl, stmtPairs_eq]) fun i _ h2 => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  conv_rhs => rw [← hm]
  simp [List.flatMap_map]

/-- The names' words, from the arguments, the deferred words, the returned words and the states'
words `f` and the shared cells' halves `g`: the hints the words' limbs. -/
private def sdVal (args cells : List E) (d0 d1 : E) (f g : ℕ → E) : SdName → E
  | .arg i => args.getD i 0
  | .cell i => cells.getD i 0
  | .top p => ofK ((cells.getD (2 * p) 0).limb 2)
  | .lo p => ofK ((cells.getD (2 * p + 1) 0).limb 0)
  | .state j => f j
  | .half j => g j
  | .out j => if j = 0 then d0 else d1

/-- **`sdRef`'s commands pin its hints**: on names satisfying them, pair `p`'s hints are its first word's top limb
and its second word's low limb. -/
theorem sdRef_pins {rd : Reader} {ρ : SdName → E} (hb : Cmd.SatList rd ρ sdRef.body) :
    ∀ p < stmtPairs, ρ (.top p) = ofK ((ρ (.cell (2 * p))).limb 2) ∧
      ρ (.lo p) = ofK ((ρ (.cell (2 * p + 1))).limb 0) := fun p hp => by
  rw [sdRef, Cmd.satList_append, Cmd.satList_unroll] at hb
  have ht := HashR.tops (sponge_hashR sdMsg_length sdMsg_ne_const hb.2)
  rw [sdMsg_eval] at ht
  obtain ⟨-, -, ⟨hk1, hk2⟩, -⟩ := hb.1 p (Nat.zero_le _) hp
  have hm : ∀ x ∈ pairVals ρ p, x.limb 2 = 0 := fun x hx =>
    ht x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp, hx⟩))
  exact pair_pins hk1 hk2 (hm _ (by simp [pairVals])) (hm _ (by simp [pairVals]))

/-- **`statement_digest`'s reference function is its meaning.** -/
theorem sdRef_sem (rd : Reader) (args rets : List E) :
    sdRef.Sem rd args rets ↔ MeaningStatementDigest rd args rets := by
  constructor
  · rintro ⟨ρ, rfl, hb, rfl⟩
    have hp := sdRef_pins hb
    rw [sdRef, Cmd.satList_append, Cmd.satList_unroll] at hb
    obtain ⟨hl, hs⟩ := hb
    have hH := sponge_hashR sdMsg_length sdMsg_ne_const hs
    have ht := HashR.tops hH
    rw [sdMsg_eval] at ht hH
    refine ⟨(List.range deferStmtCells).map (ρ <| .cell ·), by simp, fun k hk => ?_,
      fun c hc => ht c (List.mem_append_left _ hc), ?_⟩
    · simp only [List.length_map, List.length_range] at hk
      have h := hl (k / 2) (Nat.zero_le _) (by rw [stmtPairs_eq]; rw [deferStmtCells_eq] at hk; omega)
      simp only [Cmd.SatList, Cmd.Sat, Tm.eval] at h
      simp only [List.getElem_map, List.getElem_range]
      rcases Nat.mod_two_eq_zero_or_one k with h2 | h2
      · rw [show k = 2 * (k / 2) by omega]; exact h.1
      · rw [show k = 2 * (k / 2) + 1 by omega]; exact h.2.1
    · have hb := pairs_bytes (cells := (List.range deferStmtCells).map (ρ <| .cell ·)) (by simp)
        (fun i hi => by simp [List.getD_eq_getElem?_getD, hi]) hp
      rw [stmtBytes, ← hb, ← cellsBytes_append]
      exact HashR.sound2 hH
  · intro hm
    obtain ⟨s0, s1, x0, x1, y0, y1, p0, p1, a0, a1, dp, d0, d1, rfl, rfl⟩ :
        ∃ s0 s1 x0 x1 y0 y1 p0 p1 a0 a1 dp d0 d1,
          args = [s0, s1, x0, x1, y0, y1, p0, p1, a0, a1, dp] ∧ rets = [d0, d1] := by
      match args, rets, hm with
      | [s0, s1, x0, x1, y0, y1, p0, p1, a0, a1, dp], [d0, d1], _ =>
        exact ⟨s0, s1, x0, x1, y0, y1, p0, p1, a0, a1, dp, d0, d1, rfl, rfl⟩
    obtain ⟨cells, hlen, hr, htop, hd⟩ := hm
    let ρ0 : SdName → E := sdVal [s0, s1, x0, x1, y0, y1, p0, p1, a0, a1, dp] cells d0 d1 (fun _ => 0) fun _ => 0
    have hhp : ∀ p < stmtPairs, ρ0 (.top p) = ofK ((ρ0 (.cell (2 * p))).limb 2) ∧
        ρ0 (.lo p) = ofK ((ρ0 (.cell (2 * p + 1))).limb 0) := fun _ _ => ⟨rfl, rfl⟩
    have hc : ∀ i < 24, ρ0 (.cell i) = cells.getD i 0 := fun _ _ => rfl
    set msg := [s0, s1, x0, x1, y0, y1, p0, p1, a0, a1] ++ (List.range stmtPairs).flatMap (pairVals ρ0)
    have hmt : ∀ x ∈ msg, x.limb 2 = 0 := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact htop x hx
      · obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨e1, e2, e3⟩ := pairCells_eq (ρ0 (.cell (2 * p))) (ρ0 (.cell (2 * p + 1)))
        simp only [pairVals, (hhp p (List.mem_range.mp hp)).1, (hhp p (List.mem_range.mp hp)).2, e1, e2,
          e3, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> rfl
    have hh : HashR msg [d0, d1] := by
      have := HashR.honest msg hmt
      rwa [cellsBytes_append,
        pairs_bytes hlen hc hhp, ← stmtBytes, ← hd] at this
    obtain ⟨f, g, hf⟩ := sponge_of_hashR (rd := rd) (tk := fun j => .v (.state j)) (sp := fun j => .v (.half j))
      (out := [.v (.out 0), .v (.out 1)]) sdMsg_length sdMsg_ne_const (by simp [msg, pairVals, List.range_succ]) hh
    have hmsg : sdMsg.map (Tm.eval (sdVal [s0, s1, x0, x1, y0, y1, p0, p1, a0, a1, dp] cells d0 d1 f g)) = msg := by
      rw [sdMsg_eval]
      rfl
    refine ⟨sdVal [s0, s1, x0, x1, y0, y1, p0, p1, a0, a1, dp] cells d0 d1 f g, rfl, ?_, ?_⟩
    · rw [sdRef, Cmd.satList_append, Cmd.satList_unroll]
      refine ⟨fun p _ hp => ?_, hf _ hmsg (by simp [Tm.eval, sdVal]) (fun _ => rfl) fun _ => rfl⟩
      simp only [Cmd.SatList, Cmd.Sat, Tm.eval, sdVal, List.getD_cons_succ, List.getD_cons_zero]
      refine ⟨?_, ?_, ⟨ofK_isInK _, ofK_isInK _⟩, trivial⟩
      · have hp' : 2 * p < cells.length := by rw [hlen, deferStmtCells_eq]; rw [stmtPairs_eq] at hp; omega
        rw [List.getD_eq_getElem _ _ hp']
        exact hr _ hp'
      · have hp' : 2 * p + 1 < cells.length := by
          rw [hlen, deferStmtCells_eq]; rw [stmtPairs_eq] at hp; omega
        rw [List.getD_eq_getElem _ _ hp']
        exact hr _ hp'
    · simp [sdRef, Tm.eval, sdVal]

end
end LeanVM.Guest.B1.Digest
