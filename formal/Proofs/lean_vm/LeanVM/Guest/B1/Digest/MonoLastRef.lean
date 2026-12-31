/-
  LeanVM.Guest.B1.Digest.MonoLastRef

  `child_claim_list_mono_last`'s reference function and its meaning.
-/

module

public import LeanVM.Guest.B1.Digest.ChildLastRef
public import LeanVM.Guest.B1.Digest.RecRef
public import LeanVM.Guest.Ref.Link
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# `child_claim_list_mono_last(rec, entries, mark, limit_g, k)`, from its source

`cmlRef k` is `child_claim_list_mono_last` of `LeanVM/Guest/Program/` read line by line
(`LeanVM.Guest.Ref.Lang`) at the count `k`. The walk starts at the slot `slot0` the record `rec` holds
after its state (`rec[g^KECCAK_STATE]`). For `k = 0` the padding block continuing the state of the record
(`recLoads`), and the walk ends at `slot0`. Else `child_claims_mono` walks `k` claims by hinted gaps `gap j`,
each read through (`assert_gpow`): claim `j`'s `CLAIM_CELLS` cells are read at `slotW (j + 1) ·
g^(SLOT_CELLS j + c)`, and the cell after them holds `mark`; the claims' cells are hashed continuing the
record's state; the walk ends at `slotW k · g^(SLOT_CELLS k)`. Last, the walk's end is `q · entries` for a
`q` range checked against `limit_g^SLOT_CELLS`. `cmlRef_sem` is its meaning `MonoLastM`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.Ref
open LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen eOfNat)
open LeanVM.Core.Value (gen_pow_eq_ofK)

@[expose] public section

/-- The names of `child_claim_list_mono_last`. -/
inductive CmName where
  | rcd | slot0 | ent | mark | limit | q | ry | rt1 | rt2
  /-- Claim `j`'s hinted gap, and the word read through it. -/
  | gap (j : ℕ) | gt (j : ℕ)
  /-- Cell `i` of the claims. -/
  | cell (i : ℕ)
  /-- Cell `c` of the record `rec`. -/
  | rc (c : ℕ)
  /-- Cell `j` of the blocks' states. -/
  | run (j : ℕ)
  /-- `digest[j]`. -/
  | out (j : ℕ)
  /-- The halves of the cells two blocks share: cell `j` of them `half (2 j)` and `half (2 j + 1)`. -/
  | half (j : ℕ)
  deriving DecidableEq

instance : Coded CmName where
  code
    | .rcd => 0
    | .slot0 => 1
    | .ent => 2
    | .mark => 4
    | .limit => 5
    | .q => 6
    | .ry => 7
    | .rt1 => 8
    | .rt2 => 9
    | .gap j => 8 * j + 10
    | .gt j => 8 * j + 11
    | .cell i => 8 * i + 12
    | .rc c => 8 * c + 13
    | .run j => 8 * j + 14
    | .out j => 8 * j + 15
    | .half j => 8 * j + 16

/-- The walk's slot after `j` claims, less the `j` slots before it, as the source forms it. -/
def cmlSlot : ℕ → Tm CmName
  | 0 => .v .slot0
  | j + 1 => .mul (cmlSlot j) (.v (.gap j))

/-- Claim `j` of `child_claims_mono`: its gap read through, its slot marked, its cells read. -/
def cmlClaim (j : ℕ) : List (Cmd CmName) :=
  [.load (.v (.gt j)) (.v (.gap j)) 0, .load (.v .mark) (cmlSlot (j + 1)) (slotCells * j + claimCells)] ++
    (List.range claimCells).map fun c =>
      .load (.v (.cell (claimCells * j + c))) (cmlSlot (j + 1)) (slotCells * j + c)

/-- The `n` claim cells. -/
def cmlMsg (n : ℕ) : List (Tm CmName) := (List.range n).map fun i => .v (.cell i)

/-- The walk's end `e` is `q · entries`, `q` range checked against `limit_g^SLOT_CELLS`. -/
def cmlEnd (e : Tm CmName) : List (Cmd CmName) :=
  [.eq e (.mul (.v .q) (.v .ent)), .range (.v .q) (.v .ry) (.v .rt1) (.v .rt2) ((Tm.v .limit).powC slotCells)]

/-- `g^(SLOT_CELLS k)`'s low limb, `k ≤ 16` (`slotStep_eq`). -/
def slotStep (k : ℕ) : ℕ :=
  [1, 64, 4096, 262144, 16777216, 1073741824, 68719476736, 4398046511104, 281474976710656, 18014398509481984,
    1152921504606846976, 108, 6912, 442368, 28311552, 1811939328, 115964116992].getD k 0

set_option maxRecDepth 100000 in
theorem slotStep_eq {k : ℕ} (hk : k < 17) : word (slotStep k) 0 = gen ^ (slotCells * k) := by
  rw [word_eOfNat, gen_pow_eq_ofK, eOfNat, ← gpowK_eq (by simp only [u128Bound, slotCells]; omega)]
  interval_cases k <;> congr 1

/-- **`child_claim_list_mono_last(rec, entries, mark, limit_g, k)`.** -/
def cmlRef (k : ℕ) : Func CmName where
  params := [.rcd, .ent, .mark, .limit]
  body := if k = 0 then
      recLoads .rc (.v .rcd) 0 ++ absorbCmds (fun j => .v (.run j)) (fun j => .v (.half j)) (recTms .rc)
          ((padCells [0] 0).map Tm.const) 1 [.v (.out 0), .v (.out 1)] .two ++
        [.load (.v .slot0) (.v .rcd) keccakState] ++ cmlEnd (.v .slot0)
    else
      [.load (.v .slot0) (.v .rcd) keccakState] ++
        unroll 0 k cmlClaim ++ recLoads .rc (.v .rcd) 0 ++
        absorbCmds (fun j => .v (.run j)) (fun j => .v (.half j)) (recTms .rc)
          (appR (cmlMsg (claimCells * k)) ((padTail (claimCells * k)).map Tm.const)) (blocks (claimCells * k))
          [.v (.out 0), .v (.out 1)] .two ++
        cmlEnd (.mul (cmlSlot k) (.const (word (slotStep k) 0)))
  rets := [.v (.out 0), .v (.out 1)]

/-- The walk's slot after `j` claims of gaps `gaps` from `slot0`, less the `j` slots before it. -/
def slotW (slot0 : E) (gaps : List E) : ℕ → E
  | 0 => slot0
  | j + 1 => slotW slot0 gaps j * gaps.getD j 0

/-- Claim `j` of the walk: its gap is a readable address, its cells are the words at `slotW (j + 1) ·
g^(SLOT_CELLS j + c)`, and the cell after them holds `mark`. -/
def MonoClaimAt (rd : Reader) (slot0 mark : E) (gaps : List E) (j : ℕ) (cells : List E) : Prop :=
  (∃ t, LoadHolds rd (gaps.getD j 0) 0 t) ∧
    LoadHolds rd (slotW slot0 gaps (j + 1)) (slotCells * j + claimCells) mark ∧
    ∀ c < claimCells, LoadHolds rd (slotW slot0 gaps (j + 1)) (slotCells * j + c)
      (cells.getD (claimCells * j + c) 0)

/-- **`child_claim_list_mono_last(rec, entries, mark, limit_g, k)`'s meaning**: the record `rec` holds
the state `init`, then the walk's slot `slot0`; for `k = 0` the
padding block from `init` writes the digest's cells and the walk ends at `slot0`; else `k` claims of
gaps `gaps` (`MonoClaimAt`), whose `CLAIM_CELLS · k` cells are hashed from `init`, the walk ending at
`slotW k · g^(SLOT_CELLS k)`. The walk's end is `q · entries` for a `q` range checked against `limit_g^SLOT_CELLS`. -/
def MonoLastM (k : ℕ) (rd : Reader) : List E → List E → Prop
  | [rec, ent, mark, limit], [d0, d1] => ∃ init, RecAt rd rec init ∧ ∃ slot0,
      LoadHolds rd rec keccakState slot0 ∧
      if k = 0 then ChainR init (padCells [0] 0) 1 .two [d0, d1] ∧
        ∃ q, slot0 = q * ent ∧ RangeChecked rd q (limit ^ slotCells)
      else ∃ gaps cells : List E, gaps.length = k ∧ cells.length = claimCells * k ∧
        (∀ j < k, MonoClaimAt rd slot0 mark gaps j cells) ∧
        ChainR init (padCells cells (16 * (claimCells * k))) (blocks (claimCells * k)) .two
          [d0, d1] ∧
        ∃ q, slotW slot0 gaps k * word (slotStep k) 0 = q * ent ∧ RangeChecked rd q (limit ^ slotCells)
  | _, _ => False

variable {rd : Reader}

private theorem cmlPad_eval (ρ : CmName → E) (n : ℕ) :
    (appR (cmlMsg n) ((padTail n).map Tm.const)).map (Tm.eval ρ) =
      padCells ((List.range n).map fun i => ρ (.cell i)) (16 * n) := by
  have := sponge_padded ρ (cmlMsg n)
  have hl : (cmlMsg n).length = n := by simp [cmlMsg]
  have he : (cmlMsg n).map (Tm.eval ρ) = (List.range n).map fun i => ρ (.cell i) := by
    simp [cmlMsg, Tm.eval]
  rw [hl, he] at this
  simpa using this

private theorem const_eval (ρ : CmName → E) (l : List E) : (l.map Tm.const).map (Tm.eval ρ) = l := by
  simp [Function.comp_def, Tm.eval]

/-- The gaps a valuation names, as a list of `k`. -/
def gapsOf (ρ : CmName → E) (k : ℕ) : List E := (List.range k).map fun j => ρ (.gap j)

private theorem gapsOf_getD (ρ : CmName → E) {k j : ℕ} (hj : j < k) :
    (gapsOf ρ k).getD j 0 = ρ (.gap j) := by
  simp [gapsOf, List.getD_eq_getElem?_getD, hj]

theorem cmlSlot_eval (ρ : CmName → E) (gaps : List E) (hg : ∀ j, ρ (.gap j) = gaps.getD j 0)
    (j : ℕ) : (cmlSlot j).eval ρ = slotW (ρ .slot0) gaps j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [cmlSlot, Tm.eval, slotW, ih, hg]

private theorem satList_map {α : Type} {ρ : CmName → E} (f : α → Cmd CmName) :
    ∀ l : List α, Cmd.SatList rd ρ (l.map f) ↔ ∀ x ∈ l, (f x).Sat rd ρ
  | [] => by simp [Cmd.SatList]
  | x :: l => by simp [Cmd.SatList, satList_map f l]

private theorem cmlClaim_iff (ρ : CmName → E) (gaps : List E) (hg : ∀ j, ρ (.gap j) = gaps.getD j 0)
    (j : ℕ) : Cmd.SatList rd ρ (cmlClaim j) ↔
      LoadHolds rd (gaps.getD j 0) 0 (ρ (.gt j)) ∧
      LoadHolds rd (slotW (ρ .slot0) gaps (j + 1)) (slotCells * j + claimCells) (ρ .mark) ∧
      ∀ c < claimCells, LoadHolds rd (slotW (ρ .slot0) gaps (j + 1)) (slotCells * j + c)
        (ρ (.cell (claimCells * j + c))) := by
  rw [cmlClaim, List.cons_append, List.cons_append, List.nil_append, Cmd.satList_cons,
    Cmd.satList_cons, satList_map]
  simp only [Cmd.Sat, Tm.eval, cmlSlot_eval ρ gaps hg, hg, List.mem_range]

private theorem cmlEnd_iff (ρ : CmName → E) (e : Tm CmName) :
    Cmd.SatList rd ρ (cmlEnd e) ↔ e.eval ρ = ρ .q * ρ .ent ∧
      (LoadHolds rd (ρ .q) 0 (ρ .rt1) ∧ ρ .limit ^ slotCells = ρ .q * ρ .ry ∧ LoadHolds rd (ρ .ry) 0 (ρ .rt2)) := by
  simp only [cmlEnd, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval,
    Tm.powC_eval ρ _ (show 1 ≤ slotCells by decide)]

private theorem rec_iff (ρ : CmName → E) :
    Cmd.SatList rd ρ (recLoads .rc (.v .rcd) 0) ↔ RecAt rd (ρ .rcd) ((recTms .rc).map (Tm.eval ρ)) := by
  rw [recLoads_iff]; exact recAt_zero

/-- **The last claims' commands, `k ≠ 0`, forward**, at the valuation's record, slot, gaps and cells. -/
theorem cmlRef_fwdAt {k : ℕ} (hk : k ≠ 0) {ρ : CmName → E} (hb : Cmd.SatList rd ρ (cmlRef k).body) :
    LoadHolds rd (ρ .rcd) keccakState (ρ .slot0) ∧
      RecAt rd (ρ .rcd) ((recTms .rc).map (Tm.eval ρ)) ∧
      ∃ cells : List E, cells.length = claimCells * k ∧
        (∀ j < k, MonoClaimAt rd (ρ .slot0) (ρ .mark) (gapsOf ρ k) j cells) ∧
        ChainR ((recTms .rc).map (Tm.eval ρ)) (padCells cells (16 * (claimCells * k))) (blocks (claimCells * k))
          .two [ρ (.out 0), ρ (.out 1)] ∧
        ∃ q, slotW (ρ .slot0) (gapsOf ρ k) k * word (slotStep k) 0 = q * ρ .ent ∧ RangeChecked rd q (ρ .limit ^ slotCells) := by
  simp only [cmlRef, ite_eq_right hk] at hb
  have hG : ∀ j, j < k → ρ (.gap j) = (gapsOf ρ k).getD j 0 := fun j hj => (gapsOf_getD ρ hj).symm
  have hslot : ∀ j, j ≤ k → (cmlSlot j).eval ρ = slotW (ρ .slot0) (gapsOf ρ k) j := fun j hj => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [cmlSlot, Tm.eval, slotW, ih (by omega), hG j (by omega)]
  rw [Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append,
    Cmd.satList_unroll, rec_iff, cmlEnd_iff] at hb
  obtain ⟨⟨⟨⟨⟨hc0, -⟩, hcl⟩, hrc⟩, hch⟩, hend, hr⟩ := hb
  refine ⟨by simpa only [Cmd.Sat, Tm.eval] using hc0, hrc,
    (List.range (claimCells * k)).map fun i => ρ (.cell i), by simp, fun j hj => ?_,
    ?_, ρ .q, ?_,
    ρ .ry, ρ .rt1, ρ .rt2, hr⟩
  · have h := hcl j (Nat.zero_le j) hj
    rw [cmlClaim, List.cons_append, List.cons_append, List.nil_append, Cmd.satList_cons,
      Cmd.satList_cons, satList_map] at h
    simp only [Cmd.Sat, Tm.eval, List.mem_range] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨⟨ρ (.gt j), by rw [← hG j hj]; exact h1⟩, ?_, fun c hc => ?_⟩
    · rw [← hslot (j + 1) hj]; exact h2
    · have := h3 c hc
      rw [hslot (j + 1) hj] at this
      have hlt : claimCells * j + c < claimCells * k := by
        have : claimCells * (j + 1) ≤ claimCells * k := Nat.mul_le_mul_left _ hj
        rw [Nat.mul_succ] at this; omega
      simpa [List.getD_eq_getElem?_getD, hlt] using this
  · have := absorbCmds_chainR (splitVars_pad (by simp [cmlMsg]) (by simp [cmlMsg])) hch
    rwa [cmlPad_eval] at this
  · rw [← hslot k le_rfl]; simpa [Tm.eval] using hend

/-- **`MonoLastM` at the gaps `gaps`.** -/
def MonoLastAt (k : ℕ) (rd : Reader) (gaps : List E) : List E → List E → Prop
  | [rec, ent, mark, limit], [d0, d1] => ∃ init, RecAt rd rec init ∧ ∃ slot0,
      LoadHolds rd rec keccakState slot0 ∧
      if k = 0 then ChainR init (padCells [0] 0) 1 .two [d0, d1] ∧
        ∃ q, slot0 = q * ent ∧ RangeChecked rd q (limit ^ slotCells)
      else ∃ cells : List E, gaps.length = k ∧ cells.length = claimCells * k ∧
        (∀ j < k, MonoClaimAt rd slot0 mark gaps j cells) ∧
        ChainR init (padCells cells (16 * (claimCells * k))) (blocks (claimCells * k)) .two
          [d0, d1] ∧
        ∃ q, slotW slot0 gaps k * word (slotStep k) 0 = q * ent ∧ RangeChecked rd q (limit ^ slotCells)
  | _, _ => False

theorem monoLastAt_of {k : ℕ} {args rets : List E} (h : MonoLastM k rd args rets) :
    ∃ gaps, MonoLastAt k rd gaps args rets := by
  match args, rets, h with
  | [_, _, _, _], [_, _], ⟨init, ht, slot0, h1, hm⟩ =>
    by_cases hk : k = 0
    · rw [ite_eq_left hk] at hm
      exact ⟨[], init, ht, slot0, h1, by rw [ite_eq_left hk]; exact hm⟩
    · rw [ite_eq_right hk] at hm
      obtain ⟨gaps, rest⟩ := hm
      exact ⟨gaps, init, ht, slot0, h1, by rw [ite_eq_right hk]; exact rest⟩

/-- **The last claims' commands from their meaning at the gaps `gaps`**, a valuation naming them. -/
theorem cmlRef_bwdAt {k : ℕ} {gaps : List E} {args rets : List E} (h : MonoLastAt k rd gaps args rets) :
    ∃ ρ : CmName → E, (cmlRef k).params.map ρ = args ∧ Cmd.SatList rd ρ (cmlRef k).body ∧
      (cmlRef k).rets.map (Tm.eval ρ) = rets ∧ ∀ j, ρ (.gap j) = gaps.getD j 0 := by
  obtain ⟨rec, ent, mark, limit, d0, d1, rfl, rfl⟩ : ∃ rec ent mark limit d0 d1,
      args = [rec, ent, mark, limit] ∧ rets = [d0, d1] := by
    match args, rets, h with
    | [rec, ent, mark, limit], [d0, d1], _ => exact ⟨rec, ent, mark, limit, d0, d1, rfl, rfl⟩
  obtain ⟨init, hst, slot0, hc0, hm⟩ := h
  split at hm
  · rename_i hk
    obtain ⟨hch, q, hq, y, t1, t2, hr⟩ := hm
    obtain ⟨g, w, hg⟩ := absorbCmds_of_chainR (rd := rd) (st := recTms CmName.rc)
      (tk := fun j => .v (CmName.run j)) (sp := fun j => .v (CmName.half j))
      (P := (padCells [0] 0).map Tm.const) (out := [.v (.out 0), .v (.out 1)])
        (fun _ hj => absurd hj (by omega)) hch
    let ρ : CmName → E := fun
      | .rcd => rec | .slot0 => slot0 | .ent => ent | .mark => mark
      | .limit => limit | .rc c => init.getD c 0 | .q => q | .ry => y | .rt1 => t1 | .rt2 => t2
      | .run j => g j | .half j => w j | .out j => if j = 0 then d0 else d1 | .gap j => gaps.getD j 0 | _ => 0
    have hT : (recTms CmName.rc).map (Tm.eval ρ) = init := recTms_of hst.1 fun _ => rfl
    refine ⟨ρ, rfl, ?_, rfl, fun _ => rfl⟩
    show Cmd.SatList rd ρ (cmlRef k).body
    simp only [cmlRef, ite_eq_left hk]
    rw [Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, rec_iff, hT, cmlEnd_iff]
    exact ⟨⟨⟨hst, hg ρ hT (const_eval ρ _) rfl (fun _ => rfl) fun _ => rfl⟩, hc0, trivial⟩, hq, hr⟩
  · rename_i hk
    obtain ⟨cells, hlg, hl, hcl, hch, q, hq, y, t1, t2, hr⟩ := hm
    choose gt hgt using fun j (hj : j < k) => (hcl j hj).1
    let gtw : ℕ → E := fun j => if hj : j < k then gt j hj else 0
    obtain ⟨g, w, hg⟩ := absorbCmds_of_chainR (rd := rd) (st := recTms CmName.rc)
      (tk := fun j => .v (CmName.run j)) (sp := fun j => .v (CmName.half j))
      (P := appR (cmlMsg (claimCells * k)) ((padTail (claimCells * k)).map Tm.const))
      (out := [.v (.out 0), .v (.out 1)])
        (splitVars_pad (by simp [cmlMsg]) (by simp [cmlMsg])) hch
    let ρ : CmName → E := fun
      | .rcd => rec | .slot0 => slot0 | .ent => ent | .mark => mark
      | .limit => limit | .q => q | .ry => y | .rt1 => t1 | .rt2 => t2
      | .gap j => gaps.getD j 0 | .gt j => gtw j | .cell i => cells.getD i 0 | .rc c => init.getD c 0
      | .run j => g j | .half j => w j | .out j => if j = 0 then d0 else d1
    have hT : (recTms CmName.rc).map (Tm.eval ρ) = init := recTms_of hst.1 fun _ => rfl
    refine ⟨ρ, rfl, ?_, rfl, fun _ => rfl⟩
    show Cmd.SatList rd ρ (cmlRef k).body
    simp only [cmlRef, ite_eq_right hk]
    rw [Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append,
      Cmd.satList_unroll, rec_iff, hT, cmlEnd_iff]
    refine ⟨⟨⟨⟨⟨hc0, trivial⟩, fun j _ hj => ?_⟩, hst⟩,
      hg ρ hT ?_ rfl (fun _ => rfl) fun _ => rfl⟩, ?_, hr⟩
    · rw [cmlClaim_iff ρ gaps (fun _ => rfl)]
      obtain ⟨-, h2, h3⟩ := hcl j hj
      exact ⟨by simp only [ρ, gtw, dite_eq_left hj]; exact hgt j hj, h2, fun c hc => h3 c hc⟩
    · rw [cmlPad_eval]
      exact congrArg (padCells · _) (cells_of cells _ hl)
    · simp only [Tm.eval, cmlSlot_eval ρ gaps (fun _ => rfl)]
      exact hq

/-- **`child_claim_list_mono_last`'s reference function is its meaning.** -/
theorem cmlRef_sem (k : ℕ) (rd : Reader) (args rets : List E) :
    (cmlRef k).Sem rd args rets ↔ MonoLastM k rd args rets := by
  constructor
  · rintro ⟨ρ, rfl, hb, rfl⟩
    by_cases hk : k = 0
    · simp only [cmlRef, ite_eq_left hk] at hb
      rw [Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, rec_iff, cmlEnd_iff] at hb
      obtain ⟨⟨⟨hrc, hch⟩, hc0, -⟩, he, hr⟩ := hb
      refine ⟨_, hrc, ρ .slot0, by simpa only [Cmd.Sat, Tm.eval] using hc0, ?_⟩
      rw [ite_eq_left hk]
      refine ⟨?_, ρ .q, by simpa only [Tm.eval] using he, ρ .ry, ρ .rt1, ρ .rt2, hr⟩
      have := absorbCmds_chainR (fun _ hj => absurd hj (by omega)) hch
      rwa [const_eval] at this
    · obtain ⟨hc0, hrc, cells, hl, hcl, hch, q, hend, hr⟩ := cmlRef_fwdAt hk hb
      refine ⟨_, hrc, ρ .slot0, hc0, ?_⟩
      rw [ite_eq_right hk]
      exact ⟨gapsOf ρ k, cells, by simp [gapsOf], hl, hcl, hch, q, hend, hr⟩
  · intro hm
    obtain ⟨gaps, h⟩ := monoLastAt_of hm
    obtain ⟨ρ, hp, hb, hr, -⟩ := cmlRef_bwdAt h
    exact ⟨ρ, hp, hb, hr⟩

end
end LeanVM.Guest.B1.Digest
