/-
  LeanVM.Guest.B1.Digest.MonoLastRef

  `child_claim_list_mono_last`'s reference function and its meaning.
-/

module

public import LeanVM.Guest.B1.Digest.ChildLastRef
public import LeanVM.Guest.B1.Digest.RecRef
public import LeanVM.Guest.Ref.Link
import Mathlib.Data.List.GetD

/-!
# `child_claim_list_mono_last(rec, region, mark, limit_g, k)`, from its source

`cmlRef nc k` is `child_claim_list_mono_last` of `guests/lean_ethereum.py` read line by line
(`LeanVM.Guest.Ref.Lang`) at the count `k`. The walk starts at the coverage slot `cov0` and the
table entry `ent0` the record `rec` holds after its state (`rec[g^KECCAK_STATE]`, the next). For
`k = 0` the padding block continuing the state of the record (`recLoads`), and the walk ends at
`cov0`. Else `child_claims_mono` walks `k` claims by hinted gaps `gap j`, each read through
(`assert_gpow`): claim `j`'s coverage slot `covW (j + 1) · g^j` holds `mark` and its `nc`
cells are read at `entW nc (j + 1) · g^(nc j + c)`; they are hashed continuing the record's state; the walk ends at `covW k · g^k`. Last, the walk's end is `q · region` for a `q` range checked
against `limit_g`. `cmlRef_sem` is its meaning `MonoLastM nc`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

variable {nc : ℕ} {W : ListFns}

/-- The names of `child_claim_list_mono_last`. -/
inductive CmName where
  | rcd | cov0 | ent0 | reg | mark | limit | q | ry | rt1 | rt2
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
  deriving DecidableEq

instance : Coded CmName where
  code
    | .rcd => 0
    | .cov0 => 1
    | .ent0 => 2
    | .reg => 3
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

/-- The walk's coverage slot after `j` claims, as the source forms it. -/
def cmlCov : ℕ → Tm CmName
  | 0 => .v .cov0
  | j + 1 => .mul (cmlCov j) (.v (.gap j))

/-- The walk's table entry after `j` claims (`gap ** nc`), as the source forms it. -/
def cmlEnt (nc : ℕ) : ℕ → Tm CmName
  | 0 => .v .ent0
  | j + 1 => .mul (cmlEnt nc j) ((Tm.v (.gap j)).powC nc)

/-- Claim `j` of `child_claims_mono`: its gap read through, its coverage slot marked, its cells
read. -/
def cmlClaim (nc j : ℕ) : List (Cmd CmName) :=
  [.load (.v (.gt j)) (.v (.gap j)) 0, .load (.v .mark) (cmlCov (j + 1)) j] ++
    ((List.range nc).map fun c =>
      .load (.v (.cell (nc * j + c))) (cmlEnt nc (j + 1)) (nc * j + c)) ++ padCmds CmName.cell nc j

/-- The `n` claim cells. -/
def cmlMsg (n : ℕ) : List (Tm CmName) := (List.range n).map fun i => .v (.cell i)

/-- The walk's end `e` is `q · region`, `q` range checked against `limit_g`. -/
def cmlEnd (e : Tm CmName) : List (Cmd CmName) :=
  [.eq e (.mul (.v .q) (.v .reg)), .range (.v .q) (.v .ry) (.v .rt1) (.v .rt2) (.v .limit)]

/-- **`child_claim_list_mono_last(rec, region, mark, limit_g, k)`.** -/
def cmlRef (nc k : ℕ) : Func CmName where
  params := [.rcd, .reg, .mark, .limit]
  body := if k = 0 then
      recLoads .rc (.v .rcd) 0 ++ chainC (recTms .rc) (fun j => .v (.run j)) ((padCells [0] 0).map Tm.const) 1
        true [.v (.out 0), .v (.out 1)] ++ [.load (.v .cov0) (.v .rcd) keccakState] ++ cmlEnd (.v .cov0)
    else
      [.load (.v .cov0) (.v .rcd) keccakState, .load (.v .ent0) (.v .rcd) (keccakState + 1)] ++
        unroll 0 k (cmlClaim nc) ++ recLoads .rc (.v .rcd) 0 ++
        chainC (recTms .rc) (fun j => .v (.run j)) (appR (cmlMsg (nc * k))
          ((padTail (nc * k)).map Tm.const)) (blocks (nc * k)) true
          [.v (.out 0), .v (.out 1)] ++
        cmlEnd (.mul (cmlCov k) (.const (word (2 ^ k) 0)))
  rets := [.v (.out 0), .v (.out 1)]

/-- The walk's coverage slot after `j` claims of gaps `gaps`, from `cov0`. -/
def covW (cov0 : E) (gaps : List E) : ℕ → E
  | 0 => cov0
  | j + 1 => covW cov0 gaps j * gaps.getD j 0

/-- The walk's table entry after `j` claims of gaps `gaps`, from `ent0`. -/
def entW (nc : ℕ) (ent0 : E) (gaps : List E) : ℕ → E
  | 0 => ent0
  | j + 1 => entW nc ent0 gaps j * gaps.getD j 0 ^ nc

/-- Claim `j` of the walk: its gap is a readable address, the coverage slot `covW (j + 1) · g^j`
holds `mark`, and its cells are the words at `entW (j + 1) · g^(nc j + c)`. -/
def MonoClaimAt (nc : ℕ) (rd : Reader) (cov0 ent0 mark : E) (gaps : List E) (j : ℕ) (cells : List E) :
    Prop :=
  (∃ t, LoadHolds rd (gaps.getD j 0) 0 t) ∧ LoadHolds rd (covW cov0 gaps (j + 1)) j mark ∧
    ∀ c < nc, LoadHolds rd (entW nc ent0 gaps (j + 1)) (nc * j + c)
      (cells.getD (nc * j + c) 0)

/-- **`child_claim_list_mono_last(rec, region, mark, limit_g, k)`'s meaning**: the record `rec` holds
the state `init`, then the walk's slot `cov0` (and, for `k ≠ 0`, its entry `ent0`); for `k = 0` the
padding block from `init` writes the digest's cells and the walk ends at `cov0`; else `k` claims of
gaps `gaps` (`MonoClaimAt`), whose `nc · k` cells are hashed from `init`, the walk ending at
`covW k · g^k`. The walk's end is `q · region` for a `q` range checked against `limit_g`. -/
def MonoLastM (nc k : ℕ) (rd : Reader) : List E → List E → Prop
  | [rec, reg, mark, limit], [d0, d1] => ∃ init, RecAt rd rec init ∧ ∃ cov0 ent0,
      LoadHolds rd rec keccakState cov0 ∧ (k ≠ 0 → LoadHolds rd rec (keccakState + 1) ent0) ∧
      if k = 0 then ChainR init (padCells [0] 0) 1 true [d0, d1] ∧
        ∃ q, cov0 = q * reg ∧ RangeChecked rd q limit
      else ∃ gaps cells : List E, gaps.length = k ∧ cells.length = nc * k ∧
        (∀ j < k, MonoClaimAt nc rd cov0 ent0 mark gaps j cells) ∧ (∀ j < k, PadAt nc j cells) ∧
        ChainR init (padCells cells (16 * (nc * k))) (blocks (nc * k)) true
          [d0, d1] ∧
        ∃ q, covW cov0 gaps k * word (2 ^ k) 0 = q * reg ∧ RangeChecked rd q limit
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

theorem cmlCov_eval (ρ : CmName → E) (gaps : List E) (hg : ∀ j, ρ (.gap j) = gaps.getD j 0)
    (j : ℕ) : (cmlCov j).eval ρ = covW (ρ .cov0) gaps j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [cmlCov, Tm.eval, covW, ih, hg]

theorem cmlEnt_eval (hnc : 1 ≤ nc) (ρ : CmName → E) (gaps : List E) (hg : ∀ j, ρ (.gap j) = gaps.getD j 0)
    (j : ℕ) : (cmlEnt nc j).eval ρ = entW nc (ρ .ent0) gaps j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [cmlEnt, Tm.eval, entW, ih, hg, Tm.powC_eval ρ _ hnc]

private theorem satList_map {α : Type} {ρ : CmName → E} (f : α → Cmd CmName) :
    ∀ l : List α, Cmd.SatList rd ρ (l.map f) ↔ ∀ x ∈ l, (f x).Sat rd ρ
  | [] => by simp [Cmd.SatList]
  | x :: l => by simp [Cmd.SatList, satList_map f l]

private theorem cmlClaim_iff (hnc : 1 ≤ nc) (ρ : CmName → E) (gaps : List E) (hg : ∀ j, ρ (.gap j) = gaps.getD j 0)
    (j : ℕ) : Cmd.SatList rd ρ (cmlClaim nc j) ↔
      (LoadHolds rd (gaps.getD j 0) 0 (ρ (.gt j)) ∧
      LoadHolds rd (covW (ρ .cov0) gaps (j + 1)) j (ρ .mark) ∧
      ∀ c < nc, LoadHolds rd (entW nc (ρ .ent0) gaps (j + 1)) (nc * j + c)
        (ρ (.cell (nc * j + c)))) ∧
      (nc = pcsCells → IsInK (ρ (.cell (nc * j + (nc - 1))))) := by
  rw [cmlClaim, Cmd.satList_append, padCmds_iff, List.cons_append, List.cons_append, List.nil_append,
    Cmd.satList_cons, Cmd.satList_cons, satList_map]
  simp only [Cmd.Sat, Tm.eval, cmlCov_eval ρ gaps hg, cmlEnt_eval hnc ρ gaps hg, hg, List.mem_range]

private theorem cmlEnd_iff (ρ : CmName → E) (e : Tm CmName) :
    Cmd.SatList rd ρ (cmlEnd e) ↔ e.eval ρ = ρ .q * ρ .reg ∧
      (LoadHolds rd (ρ .q) 0 (ρ .rt1) ∧ ρ .limit = ρ .q * ρ .ry ∧ LoadHolds rd (ρ .ry) 0 (ρ .rt2)) := by
  simp only [cmlEnd, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval]

private theorem rec_iff (ρ : CmName → E) :
    Cmd.SatList rd ρ (recLoads .rc (.v .rcd) 0) ↔ RecAt rd (ρ .rcd) ((recTms .rc).map (Tm.eval ρ)) := by
  rw [recLoads_iff]; exact recAt_zero

/-- **The last claims' commands, `k ≠ 0`, forward**, with the entries' padding, at the valuation's record, slot, entry, gaps and cells. -/
theorem cmlRef_fwdPad (hnc : 1 ≤ nc) {k : ℕ} (hk : k ≠ 0) {ρ : CmName → E}
    (hb : Cmd.SatList rd ρ (cmlRef nc k).body) :
    LoadHolds rd (ρ .rcd) keccakState (ρ .cov0) ∧ LoadHolds rd (ρ .rcd) (keccakState + 1) (ρ .ent0) ∧
      RecAt rd (ρ .rcd) ((recTms .rc).map (Tm.eval ρ)) ∧
      ∃ cells : List E, cells.length = nc * k ∧
        (∀ j < k, MonoClaimAt nc rd (ρ .cov0) (ρ .ent0) (ρ .mark) (gapsOf ρ k) j cells) ∧
        (∀ j < k, PadAt nc j cells) ∧
        ChainR ((recTms .rc).map (Tm.eval ρ)) (padCells cells (16 * (nc * k))) (blocks (nc * k))
          true [ρ (.out 0), ρ (.out 1)] ∧
        ∃ q, covW (ρ .cov0) (gapsOf ρ k) k * word (2 ^ k) 0 = q * ρ .reg ∧ RangeChecked rd q (ρ .limit) := by
  simp only [cmlRef, ite_eq_right hk] at hb
  have hG : ∀ j, j < k → ρ (.gap j) = (gapsOf ρ k).getD j 0 := fun j hj => (gapsOf_getD ρ hj).symm
  have hcov : ∀ j, j ≤ k → (cmlCov j).eval ρ = covW (ρ .cov0) (gapsOf ρ k) j := fun j hj => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [cmlCov, Tm.eval, covW, ih (by omega), hG j (by omega)]
  have hent : ∀ j, j ≤ k → (cmlEnt nc j).eval ρ = entW nc (ρ .ent0) (gapsOf ρ k) j := fun j hj => by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [cmlEnt, Tm.eval, entW, ih (by omega), hG j (by omega),
        Tm.powC_eval ρ _ hnc]
  rw [Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append,
    Cmd.satList_unroll, rec_iff, cmlEnd_iff] at hb
  obtain ⟨⟨⟨⟨⟨hc0, he0, -⟩, hcl⟩, hrc⟩, hch⟩, hend, hr⟩ := hb
  refine ⟨by simpa only [Cmd.Sat, Tm.eval] using hc0, by simpa only [Cmd.Sat, Tm.eval] using he0, hrc,
    (List.range (nc * k)).map fun i => ρ (.cell i), by simp, fun j hj => ?_, fun j hj e => ?_,
    ?_, ρ .q, ?_,
    ρ .ry, ρ .rt1, ρ .rt2, hr⟩
  · have h := hcl j (Nat.zero_le j) hj
    rw [cmlClaim, Cmd.satList_append, List.cons_append, List.cons_append, List.nil_append, Cmd.satList_cons,
      Cmd.satList_cons, satList_map] at h
    simp only [Cmd.Sat, Tm.eval, List.mem_range] at h
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := h
    refine ⟨⟨ρ (.gt j), by rw [← hG j hj]; exact h1⟩, ?_, fun c hc => ?_⟩
    · rw [← hcov (j + 1) hj]; exact h2
    · have := h3 c hc
      rw [hent (j + 1) hj] at this
      have hlt : nc * j + c < nc * k := by
        have : nc * (j + 1) ≤ nc * k := Nat.mul_le_mul_left _ hj
        rw [Nat.mul_succ] at this; omega
      simpa [List.getD_eq_getElem?_getD, hlt] using this
  · have h := hcl j (Nat.zero_le j) hj
    rw [cmlClaim, Cmd.satList_append, padCmds_iff] at h
    rw [getD_map_range _ (last_cell_lt hnc hj)]
    exact h.2 e
  · have := chainC_chainR hch
    rwa [cmlPad_eval] at this
  · rw [← hcov k le_rfl]; simpa [Tm.eval] using hend

/-- **The last claims' commands, `k ≠ 0`, forward**, without the entries' padding (`cmlRef_fwdPad`). -/
theorem cmlRef_fwdAt (hnc : 1 ≤ nc) {k : ℕ} (hk : k ≠ 0) {ρ : CmName → E} (hb : Cmd.SatList rd ρ (cmlRef nc k).body) :
    LoadHolds rd (ρ .rcd) keccakState (ρ .cov0) ∧ LoadHolds rd (ρ .rcd) (keccakState + 1) (ρ .ent0) ∧
      RecAt rd (ρ .rcd) ((recTms .rc).map (Tm.eval ρ)) ∧
      ∃ cells : List E, cells.length = nc * k ∧
        (∀ j < k, MonoClaimAt nc rd (ρ .cov0) (ρ .ent0) (ρ .mark) (gapsOf ρ k) j cells) ∧
        ChainR ((recTms .rc).map (Tm.eval ρ)) (padCells cells (16 * (nc * k))) (blocks (nc * k))
          true [ρ (.out 0), ρ (.out 1)] ∧
        ∃ q, covW (ρ .cov0) (gapsOf ρ k) k * word (2 ^ k) 0 = q * ρ .reg ∧ RangeChecked rd q (ρ .limit) :=
  let ⟨h1, h2, h3, cells, hl, hcl, _, hch, hq⟩ := cmlRef_fwdPad hnc hk hb
  ⟨h1, h2, h3, cells, hl, hcl, hch, hq⟩

/-- **`MonoLastM` at the gaps `gaps`.** -/
def MonoLastAt (nc k : ℕ) (rd : Reader) (gaps : List E) : List E → List E → Prop
  | [rec, reg, mark, limit], [d0, d1] => ∃ init, RecAt rd rec init ∧ ∃ cov0 ent0,
      LoadHolds rd rec keccakState cov0 ∧ (k ≠ 0 → LoadHolds rd rec (keccakState + 1) ent0) ∧
      if k = 0 then ChainR init (padCells [0] 0) 1 true [d0, d1] ∧
        ∃ q, cov0 = q * reg ∧ RangeChecked rd q limit
      else ∃ cells : List E, gaps.length = k ∧ cells.length = nc * k ∧
        (∀ j < k, MonoClaimAt nc rd cov0 ent0 mark gaps j cells) ∧ (∀ j < k, PadAt nc j cells) ∧
        ChainR init (padCells cells (16 * (nc * k))) (blocks (nc * k)) true
          [d0, d1] ∧
        ∃ q, covW cov0 gaps k * word (2 ^ k) 0 = q * reg ∧ RangeChecked rd q limit
  | _, _ => False

theorem monoLastAt_of {k : ℕ} {args rets : List E} (h : MonoLastM nc k rd args rets) :
    ∃ gaps, MonoLastAt nc k rd gaps args rets := by
  match args, rets, h with
  | [_, _, _, _], [_, _], ⟨init, ht, cov0, ent0, h1, h2, hm⟩ =>
    by_cases hk : k = 0
    · rw [ite_eq_left hk] at hm
      exact ⟨[], init, ht, cov0, ent0, h1, h2, by rw [ite_eq_left hk]; exact hm⟩
    · rw [ite_eq_right hk] at hm
      obtain ⟨gaps, rest⟩ := hm
      exact ⟨gaps, init, ht, cov0, ent0, h1, h2, by rw [ite_eq_right hk]; exact rest⟩

/-- **The last claims' commands from their meaning at the gaps `gaps`**, a valuation naming them. -/
theorem cmlRef_bwdAt (hnc : 1 ≤ nc) {k : ℕ} {gaps : List E} {args rets : List E} (h : MonoLastAt nc k rd gaps args rets) :
    ∃ ρ : CmName → E, (cmlRef nc k).params.map ρ = args ∧ Cmd.SatList rd ρ (cmlRef nc k).body ∧
      (cmlRef nc k).rets.map (Tm.eval ρ) = rets ∧ ∀ j, ρ (.gap j) = gaps.getD j 0 := by
  obtain ⟨rec, reg, mark, limit, d0, d1, rfl, rfl⟩ : ∃ rec reg mark limit d0 d1,
      args = [rec, reg, mark, limit] ∧ rets = [d0, d1] := by
    match args, rets, h with
    | [rec, reg, mark, limit], [d0, d1], _ => exact ⟨rec, reg, mark, limit, d0, d1, rfl, rfl⟩
  obtain ⟨init, hst, cov0, ent0, hc0, he0, hm⟩ := h
  split at hm
  · rename_i hk
    obtain ⟨hch, q, hq, y, t1, t2, hr⟩ := hm
    obtain ⟨g, hg⟩ := chainC_of_chainR (rd := rd) (st := recTms CmName.rc) (tk := fun j => .v (CmName.run j))
      (P := (padCells [0] 0).map Tm.const) (out := [.v (.out 0), .v (.out 1)]) hch
    let ρ : CmName → E := fun
      | .rcd => rec | .cov0 => cov0 | .ent0 => ent0 | .reg => reg | .mark => mark
      | .limit => limit | .rc c => init.getD c 0 | .q => q | .ry => y | .rt1 => t1 | .rt2 => t2
      | .run j => g j | .out j => if j = 0 then d0 else d1 | .gap j => gaps.getD j 0 | _ => 0
    have hT : (recTms CmName.rc).map (Tm.eval ρ) = init := recTms_of hst.1 fun _ => rfl
    refine ⟨ρ, rfl, ?_, rfl, fun _ => rfl⟩
    show Cmd.SatList rd ρ (cmlRef nc k).body
    simp only [cmlRef, ite_eq_left hk]
    rw [Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, rec_iff, hT, cmlEnd_iff]
    exact ⟨⟨⟨hst, hg ρ hT (const_eval ρ _) rfl fun _ => rfl⟩, hc0, trivial⟩, hq, hr⟩
  · rename_i hk
    obtain ⟨cells, hlg, hl, hcl, hpad, hch, q, hq, y, t1, t2, hr⟩ := hm
    choose gt hgt using fun j (hj : j < k) => (hcl j hj).1
    let gtw : ℕ → E := fun j => if hj : j < k then gt j hj else 0
    obtain ⟨g, hg⟩ := chainC_of_chainR (rd := rd) (st := recTms CmName.rc) (tk := fun j => .v (CmName.run j))
      (P := appR (cmlMsg (nc * k)) ((padTail (nc * k)).map Tm.const))
      (out := [.v (.out 0), .v (.out 1)]) hch
    let ρ : CmName → E := fun
      | .rcd => rec | .cov0 => cov0 | .ent0 => ent0 | .reg => reg | .mark => mark
      | .limit => limit | .q => q | .ry => y | .rt1 => t1 | .rt2 => t2
      | .gap j => gaps.getD j 0 | .gt j => gtw j | .cell i => cells.getD i 0 | .rc c => init.getD c 0
      | .run j => g j | .out j => if j = 0 then d0 else d1
    have hT : (recTms CmName.rc).map (Tm.eval ρ) = init := recTms_of hst.1 fun _ => rfl
    refine ⟨ρ, rfl, ?_, rfl, fun _ => rfl⟩
    show Cmd.SatList rd ρ (cmlRef nc k).body
    simp only [cmlRef, ite_eq_right hk]
    rw [Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append,
      Cmd.satList_unroll, rec_iff, hT, cmlEnd_iff]
    refine ⟨⟨⟨⟨⟨hc0, he0 hk, trivial⟩, fun j _ hj => ?_⟩, hst⟩,
      hg ρ hT ?_ rfl fun _ => rfl⟩, ?_, hr⟩
    · rw [cmlClaim_iff hnc ρ gaps (fun _ => rfl)]
      obtain ⟨-, h2, h3⟩ := hcl j hj
      exact ⟨⟨by simp only [ρ, gtw, dite_eq_left hj]; exact hgt j hj, h2, fun c hc => h3 c hc⟩, hpad j hj⟩
    · rw [cmlPad_eval]
      exact congrArg (padCells · _) (cells_of cells _ hl)
    · simp only [Tm.eval, cmlCov_eval ρ gaps (fun _ => rfl)]
      exact hq

/-- **`child_claim_list_mono_last`'s reference function is its meaning.** -/
theorem cmlRef_sem (hnc : 1 ≤ nc) (k : ℕ) (rd : Reader) (args rets : List E) :
    (cmlRef nc k).Sem rd args rets ↔ MonoLastM nc k rd args rets := by
  constructor
  · rintro ⟨ρ, rfl, hb, rfl⟩
    by_cases hk : k = 0
    · simp only [cmlRef, ite_eq_left hk] at hb
      rw [Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, rec_iff, cmlEnd_iff] at hb
      obtain ⟨⟨⟨hrc, hch⟩, hc0, -⟩, he, hr⟩ := hb
      refine ⟨_, hrc, ρ .cov0, ρ .ent0, by simpa only [Cmd.Sat, Tm.eval] using hc0, fun h => absurd hk h, ?_⟩
      rw [ite_eq_left hk]
      refine ⟨?_, ρ .q, by simpa only [Tm.eval] using he, ρ .ry, ρ .rt1, ρ .rt2, hr⟩
      have := chainC_chainR hch
      rwa [const_eval] at this
    · obtain ⟨hc0, he0, hrc, cells, hl, hcl, hpad, hch, q, hend, hr⟩ := cmlRef_fwdPad hnc hk hb
      refine ⟨_, hrc, ρ .cov0, ρ .ent0, hc0, fun _ => he0, ?_⟩
      rw [ite_eq_right hk]
      exact ⟨gapsOf ρ k, cells, by simp [gapsOf], hl, hcl, hpad, hch, q, hend, hr⟩
  · intro hm
    obtain ⟨gaps, h⟩ := monoLastAt_of hm
    obtain ⟨ρ, hp, hb, hr, -⟩ := cmlRef_bwdAt hnc h
    exact ⟨ρ, hp, hb, hr⟩

end
end LeanVM.Guest.B1.Digest
