/-
  LeanVM.Guest.B1.Digest.MonoLastRef

  `child_claim_list_mono_last`'s reference function and its meaning.
-/

module

public import LeanVM.Guest.B1.Digest.ChainRef
public import LeanVM.Guest.B1.Digest.ClaimSpecs
public import LeanVM.Guest.Ref.Link
import Mathlib.Data.List.GetD

/-!
# `child_claim_list_mono_last(rec, cov, ent, region, mark, limit_g, k, fresh)`, from its source

`cmlRef k f` is `child_claim_list_mono_last` of `guests/lean_ethereum.py` read line by line
(`LeanVM.Guest.Ref.Lang`) at the count `k` and `fresh = f`. The walk starts at the coverage slot
`cov0` and the table entry `ent0`, its parameters. For `k = 0` (`chain_end`) the padding block, fresh
(`f = 1`) or continuing the token of the record `rec` (cell `g^FS_TOKEN`), and the walk ends at
`cov0`. Else `child_claims_mono` walks `k` claims by hinted gaps `gap j`, each read through
(`assert_gpow`): claim `j`'s coverage slot `covW (j + 1) · g^j` holds `mark` and its `CLAIM_CELLS`
cells are read at `entW (j + 1) · g^(CLAIM_CELLS j + c)`; `chain_last` hashes them, fresh or
continuing the record's token; the walk ends at `covW k · g^k`. Last, the walk's end is `q · region`
for a `q` range checked against `limit_g`. `cmlRef_sem` is its meaning `MonoLastM`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The names of `child_claim_list_mono_last`. -/
inductive CmName where
  | rcd | cov0 | ent0 | reg | mark | limit | tok | q | ry | rt1 | rt2
  /-- Claim `j`'s hinted gap, and the word read through it. -/
  | gap (j : ℕ) | gt (j : ℕ)
  /-- Cell `i` of the claims. -/
  | cell (i : ℕ)
  /-- Cell `j` of the token run. -/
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
    | .tok => 6
    | .q => 7
    | .ry => 8
    | .rt1 => 9
    | .rt2 => 10
    | .gap j => 8 * j + 11
    | .gt j => 8 * j + 12
    | .cell i => 8 * i + 13
    | .run j => 8 * j + 14
    | .out j => 8 * j + 15

/-- The walk's coverage slot after `j` claims, as the source forms it. -/
def cmlCov : ℕ → Tm CmName
  | 0 => .v .cov0
  | j + 1 => .mul (cmlCov j) (.v (.gap j))

/-- The walk's table entry after `j` claims (`gap ** CLAIM_CELLS`, two cells a claim), as the source
forms it. -/
def cmlEnt : ℕ → Tm CmName
  | 0 => .v .ent0
  | j + 1 => .mul (cmlEnt j) (.mul (.v (.gap j)) (.v (.gap j)))

/-- Claim `j` of `child_claims_mono`: its gap read through, its coverage slot marked, its cells
read. -/
def cmlClaim (j : ℕ) : List (Cmd CmName) :=
  [.load (.v (.gt j)) (.v (.gap j)) 0, .load (.v .mark) (cmlCov (j + 1)) j] ++
    (List.range claimCells).map fun c =>
      .load (.v (.cell (claimCells * j + c))) (cmlEnt (j + 1)) (claimCells * j + c)

/-- The `n` claim cells. -/
def cmlMsg (n : ℕ) : List (Tm CmName) := (List.range n).map fun i => .v (.cell i)

/-- The state the hash continues: none when fresh (`f = 1`), else the record's token. -/
def cmlT (f : ℕ) : Option (Tm CmName) := if f = 1 then none else some (.v .tok)

/-- The record's token read, unless fresh. -/
def cmlTok (f : ℕ) : List (Cmd CmName) := if f = 1 then [] else [.load (.v .tok) (.v .rcd) fsToken]

/-- The walk's end `e` is `q · region`, `q` range checked against `limit_g`. -/
def cmlEnd (e : Tm CmName) : List (Cmd CmName) :=
  [.eq e (.mul (.v .q) (.v .reg)), .range (.v .q) (.v .ry) (.v .rt1) (.v .rt2) (.v .limit)]

/-- **`child_claim_list_mono_last(rec, cov, ent, region, mark, limit_g, k, fresh)`.** -/
def cmlRef (k f : ℕ) : Func CmName where
  params := [.rcd, .cov0, .ent0, .reg, .mark, .limit]
  body := if k = 0 then
      (if f = 1 then sponge (fun j => .v (.run j)) [] 0 [.v (.out 0), .v (.out 1)]
        else cmlTok f ++ chainC (cmlT f) (fun j => .v (.run j)) ((padCells [0] 0).map Tm.const) 1 true
          [.v (.out 0), .v (.out 1)]) ++ cmlEnd (.v .cov0)
    else
      unroll 0 k cmlClaim ++ cmlTok f ++
        chainC (cmlT f) (fun j => .v (.run j)) (appR (cmlMsg (claimCells * k))
          ((padTail (claimCells * k)).map Tm.const)) (blocks (claimCells * k)) true
          [.v (.out 0), .v (.out 1)] ++
        cmlEnd (.mul (cmlCov k) (.const (word (2 ^ k) 0)))
  rets := [.v (.out 0), .v (.out 1)]

/-- The walk's coverage slot after `j` claims of gaps `gaps`, from `cov0`. -/
def covW (cov0 : E) (gaps : List E) : ℕ → E
  | 0 => cov0
  | j + 1 => covW cov0 gaps j * gaps.getD j 0

/-- The walk's table entry after `j` claims of gaps `gaps`, from `ent0`. -/
def entW (ent0 : E) (gaps : List E) : ℕ → E
  | 0 => ent0
  | j + 1 => entW ent0 gaps j * (gaps.getD j 0 * gaps.getD j 0)

/-- Claim `j` of the walk: its gap is a readable address, the coverage slot `covW (j + 1) · g^j`
holds `mark`, and its cells are the words at `entW (j + 1) · g^(CLAIM_CELLS j + c)`. -/
def MonoClaimAt (rd : Reader) (cov0 ent0 mark : E) (gaps : List E) (j : ℕ) (cells : List E) :
    Prop :=
  (∃ t, LoadHolds rd (gaps.getD j 0) 0 t) ∧ LoadHolds rd (covW cov0 gaps (j + 1)) j mark ∧
    ∀ c < claimCells, LoadHolds rd (entW ent0 gaps (j + 1)) (claimCells * j + c)
      (cells.getD (claimCells * j + c) 0)

/-- The state the hash continues: none when fresh (`f = 1`), else the token of `rec`. -/
def TokOk (rd : Reader) (f : ℕ) (rec : E) (t0 : Option E) : Prop :=
  if f = 1 then t0 = none else ∃ tok, t0 = some tok ∧ LoadHolds rd rec fsToken tok

/-- **`child_claim_list_mono_last(rec, cov, ent, region, mark, limit_g, k, fresh)`'s meaning**: the
state `t0` the hash continues (`TokOk`); for `k = 0` the padding block from it writes the digest's
cells and the walk ends at `cov0`; else `k` claims of gaps `gaps` (`MonoClaimAt`) whose
`CLAIM_CELLS · k` cells are hashed from `t0`, the walk ending at `covW k · g^k`. The walk's end is
`q · region` for a `q` range checked against `limit_g`. -/
def MonoLastM (k f : ℕ) (rd : Reader) : List E → List E → Prop
  | [rec, cov0, ent0, reg, mark, limit], [d0, d1] => ∃ t0, TokOk rd f rec t0 ∧
      if k = 0 then ChainR rd t0 (padCells [0] 0) 1 true [d0, d1] ∧
        ∃ q, cov0 = q * reg ∧ RangeChecked rd q limit
      else ∃ gaps cells : List E, gaps.length = k ∧ cells.length = claimCells * k ∧
        (∀ j < k, MonoClaimAt rd cov0 ent0 mark gaps j cells) ∧
        ChainR rd t0 (padCells cells (16 * (claimCells * k))) (blocks (claimCells * k)) true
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

private theorem cells_of (cells : List E) (n : ℕ) (hl : cells.length = n) :
    ((List.range n).map fun i => cells.getD i 0) = cells :=
  List.ext_getElem (by simp [hl]) fun i _ h => by simp [List.getElem?_eq_getElem h]

private theorem padCells_nil : padCells [] 0 = padCells [0] 0 := rfl

private theorem hashR_nil {out : List E} : HashR rd [] out ↔ ChainR rd none (padCells [0] 0) 1 true out := by
  show ChainR rd none (padCells [] (16 * 0)) (16 * 0 / rate + 1) true out ↔ _
  rw [Nat.mul_zero, Nat.zero_div, padCells_nil]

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

theorem cmlEnt_eval (ρ : CmName → E) (gaps : List E) (hg : ∀ j, ρ (.gap j) = gaps.getD j 0)
    (j : ℕ) : (cmlEnt j).eval ρ = entW (ρ .ent0) gaps j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [cmlEnt, Tm.eval, entW, ih, hg]

private theorem satList_map {α : Type} {ρ : CmName → E} (f : α → Cmd CmName) :
    ∀ l : List α, Cmd.SatList rd ρ (l.map f) ↔ ∀ x ∈ l, (f x).Sat rd ρ
  | [] => by simp [Cmd.SatList]
  | x :: l => by simp [Cmd.SatList, satList_map f l]

private theorem cmlClaim_iff (ρ : CmName → E) (gaps : List E) (hg : ∀ j, ρ (.gap j) = gaps.getD j 0)
    (j : ℕ) : Cmd.SatList rd ρ (cmlClaim j) ↔
      LoadHolds rd (gaps.getD j 0) 0 (ρ (.gt j)) ∧
      LoadHolds rd (covW (ρ .cov0) gaps (j + 1)) j (ρ .mark) ∧
      ∀ c < claimCells, LoadHolds rd (entW (ρ .ent0) gaps (j + 1)) (claimCells * j + c)
        (ρ (.cell (claimCells * j + c))) := by
  rw [cmlClaim, List.cons_append, List.cons_append, List.nil_append, Cmd.satList_cons,
    Cmd.satList_cons, satList_map]
  simp only [Cmd.Sat, Tm.eval, cmlCov_eval ρ gaps hg, cmlEnt_eval ρ gaps hg, hg, List.mem_range]

private theorem cmlEnd_iff (ρ : CmName → E) (e : Tm CmName) :
    Cmd.SatList rd ρ (cmlEnd e) ↔ e.eval ρ = ρ .q * ρ .reg ∧
      (LoadHolds rd (ρ .q) 0 (ρ .rt1) ∧ ρ .limit = ρ .q * ρ .ry ∧ LoadHolds rd (ρ .ry) 0 (ρ .rt2)) := by
  simp only [cmlEnd, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval]

private theorem cmlTok_fwd {ρ : CmName → E} {f : ℕ} (h : Cmd.SatList rd ρ (cmlTok f)) :
    TokOk rd f (ρ .rcd) ((cmlT f).map (Tm.eval ρ)) := by
  unfold TokOk cmlT
  unfold cmlTok at h
  by_cases hf : f = 1
  · rw [ite_eq_left hf, ite_eq_left hf]; rfl
  · rw [ite_eq_right hf, ite_eq_right hf]
    rw [ite_eq_right hf] at h
    simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval] at h
    exact ⟨ρ .tok, rfl, h⟩

/-- The token named by a state, `0` for none. -/
private def tokOf : Option E → E
  | some t => t
  | none => 0

private theorem cmlTok_bwd {ρ : CmName → E} {f : ℕ} {t0 : Option E} (h : TokOk rd f (ρ .rcd) t0)
    (ht : ρ .tok = tokOf t0) : Cmd.SatList rd ρ (cmlTok f) ∧ (cmlT f).map (Tm.eval ρ) = t0 := by
  unfold TokOk at h
  unfold cmlTok cmlT
  by_cases hf : f = 1
  · rw [ite_eq_left hf] at h
    rw [ite_eq_left hf, ite_eq_left hf]
    exact ⟨trivial, h.symm⟩
  · rw [ite_eq_right hf] at h
    rw [ite_eq_right hf, ite_eq_right hf]
    obtain ⟨tok, rfl, hl⟩ := h
    refine ⟨⟨?_, trivial⟩, ?_⟩
    · show LoadHolds rd (ρ .rcd) fsToken (ρ .tok)
      rw [ht]; exact hl
    · show some (ρ .tok) = some tok
      rw [ht]; rfl

/-- **The last claims' commands, forward, at the valuation's gaps**: `k ≠ 0` claims from its slot and entry, and the
walk's end `q · reg`, `q` range checked against its `limit`. -/
theorem cmlRef_fwdAt {k f : ℕ} (hk : k ≠ 0) {ρ : CmName → E} (hb : Cmd.SatList rd ρ (cmlRef k f).body) :
    ∃ cells : List E, cells.length = claimCells * k ∧
      (∀ j < k, MonoClaimAt rd (ρ .cov0) (ρ .ent0) (ρ .mark) (gapsOf ρ k) j cells) ∧
      ∃ q, covW (ρ .cov0) (gapsOf ρ k) k * word (2 ^ k) 0 = q * ρ .reg ∧ RangeChecked rd q (ρ .limit) := by
  simp only [cmlRef, ite_eq_right hk] at hb
  have hG : ∀ j, j < k → ρ (.gap j) = (gapsOf ρ k).getD j 0 := fun j hj => (gapsOf_getD ρ hj).symm
  have hcov : ∀ j, j ≤ k → (cmlCov j).eval ρ = covW (ρ .cov0) (gapsOf ρ k) j := fun j hj => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [cmlCov, Tm.eval, covW, ih (by omega), hG j (by omega)]
  have hent : ∀ j, j ≤ k → (cmlEnt j).eval ρ = entW (ρ .ent0) (gapsOf ρ k) j := fun j hj => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [cmlEnt, Tm.eval, entW, ih (by omega), hG j (by omega)]
  rw [Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_unroll, cmlEnd_iff] at hb
  obtain ⟨⟨⟨hcl, -⟩, -⟩, hend, hr⟩ := hb
  refine ⟨(List.range (claimCells * k)).map fun i => ρ (.cell i), by simp, fun j hj => ?_, ρ .q, ?_,
    ρ .ry, ρ .rt1, ρ .rt2, hr⟩
  · have h := hcl j (Nat.zero_le j) hj
    rw [cmlClaim, List.cons_append, List.cons_append, List.nil_append, Cmd.satList_cons,
      Cmd.satList_cons, satList_map] at h
    simp only [Cmd.Sat, Tm.eval, List.mem_range] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨⟨ρ (.gt j), by rw [← hG j hj]; exact h1⟩, ?_, fun c hc => ?_⟩
    · rw [← hcov (j + 1) hj]; exact h2
    · have := h3 c hc
      rw [hent (j + 1) hj] at this
      have hlt : claimCells * j + c < claimCells * k := by
        have : claimCells * (j + 1) ≤ claimCells * k := Nat.mul_le_mul_left _ hj
        rw [Nat.mul_succ] at this; omega
      simpa [List.getD_eq_getElem?_getD, hlt] using this
  · rw [← hcov k le_rfl]; simpa [Tm.eval] using hend

/-- **`MonoLastM` at the gaps `gaps`.** -/
def MonoLastAt (k f : ℕ) (rd : Reader) (gaps : List E) : List E → List E → Prop
  | [rec, cov0, ent0, reg, mark, limit], [d0, d1] => ∃ t0, TokOk rd f rec t0 ∧
      if k = 0 then ChainR rd t0 (padCells [0] 0) 1 true [d0, d1] ∧
        ∃ q, cov0 = q * reg ∧ RangeChecked rd q limit
      else ∃ cells : List E, gaps.length = k ∧ cells.length = claimCells * k ∧
        (∀ j < k, MonoClaimAt rd cov0 ent0 mark gaps j cells) ∧
        ChainR rd t0 (padCells cells (16 * (claimCells * k))) (blocks (claimCells * k)) true
          [d0, d1] ∧
        ∃ q, covW cov0 gaps k * word (2 ^ k) 0 = q * reg ∧ RangeChecked rd q limit
  | _, _ => False

theorem monoLastAt_of {k f : ℕ} {args rets : List E} (h : MonoLastM k f rd args rets) :
    ∃ gaps, MonoLastAt k f rd gaps args rets := by
  match args, rets, h with
  | [_, _, _, _, _, _], [_, _], ⟨t0, ht, hm⟩ =>
    by_cases hk : k = 0
    · rw [ite_eq_left hk] at hm
      exact ⟨[], t0, ht, by rw [ite_eq_left hk]; exact hm⟩
    · rw [ite_eq_right hk] at hm
      obtain ⟨gaps, rest⟩ := hm
      exact ⟨gaps, t0, ht, by rw [ite_eq_right hk]; exact rest⟩

/-- **The last claims' commands from their meaning at the gaps `gaps`**, a valuation naming them. -/
theorem cmlRef_bwdAt {k f : ℕ} {gaps : List E} {args rets : List E} (h : MonoLastAt k f rd gaps args rets) :
    ∃ ρ : CmName → E, (cmlRef k f).params.map ρ = args ∧ Cmd.SatList rd ρ (cmlRef k f).body ∧
      (cmlRef k f).rets.map (Tm.eval ρ) = rets ∧ ∀ j, ρ (.gap j) = gaps.getD j 0 := by
  obtain ⟨rec, cov0, ent0, reg, mark, limit, d0, d1, rfl, rfl⟩ : ∃ rec cov0 ent0 reg mark limit d0 d1,
      args = [rec, cov0, ent0, reg, mark, limit] ∧ rets = [d0, d1] := by
    match args, rets, h with
    | [rec, cov0, ent0, reg, mark, limit], [d0, d1], _ =>
      exact ⟨rec, cov0, ent0, reg, mark, limit, d0, d1, rfl, rfl⟩
  obtain ⟨t0, htok, hm⟩ := h
  split at hm
  · rename_i hk
    obtain ⟨hch, q, hq, y, t1, t2, hr⟩ := hm
    by_cases hf : f = 1
    · have ht0 : t0 = none := by simpa [TokOk, hf] using htok
      subst ht0
      obtain ⟨g, hg⟩ := sponge_of_hashR (rd := rd) (tk := fun j => .v (CmName.run j)) (msg := [])
        (out := [.v (.out 0), .v (.out 1)]) rfl (hashR_nil.mpr hch) (by simp)
      let ρ : CmName → E := fun
        | .rcd => rec | .cov0 => cov0 | .ent0 => ent0 | .reg => reg | .mark => mark
        | .limit => limit | .q => q | .ry => y | .rt1 => t1 | .rt2 => t2
        | .run j => g j | .out j => if j = 0 then d0 else d1 | .gap j => gaps.getD j 0 | _ => 0
      refine ⟨ρ, rfl, ?_, rfl, fun _ => rfl⟩
      show Cmd.SatList rd ρ (if k = 0 then _ else _)
      rw [ite_eq_left hk, ite_eq_left hf, Cmd.satList_append, cmlEnd_iff]
      exact ⟨hg ρ rfl rfl fun _ => rfl, hq, hr⟩
    · obtain ⟨g, hg⟩ := chainC_of_chainR (t0 := cmlT f) (tk := fun j => .v (CmName.run j))
        (P := (padCells [0] 0).map Tm.const) (out := [.v (.out 0), .v (.out 1)]) hch (by simp)
      let ρ : CmName → E := fun
        | .rcd => rec | .cov0 => cov0 | .ent0 => ent0 | .reg => reg | .mark => mark
        | .limit => limit | .tok => tokOf t0 | .q => q | .ry => y | .rt1 => t1 | .rt2 => t2
        | .run j => g j | .out j => if j = 0 then d0 else d1 | .gap j => gaps.getD j 0 | _ => 0
      obtain ⟨htk, hT⟩ := cmlTok_bwd (ρ := ρ) htok rfl
      refine ⟨ρ, rfl, ?_, rfl, fun _ => rfl⟩
      show Cmd.SatList rd ρ (if k = 0 then _ else _)
      rw [ite_eq_left hk, ite_eq_right hf, Cmd.satList_append, Cmd.satList_append, cmlEnd_iff]
      exact ⟨⟨htk, hg ρ hT (const_eval ρ _) rfl fun _ => rfl⟩, hq, hr⟩
  · rename_i hk
    obtain ⟨cells, hlg, hl, hcl, hch, q, hq, y, t1, t2, hr⟩ := hm
    choose gt hgt using fun j (hj : j < k) => (hcl j hj).1
    let gtw : ℕ → E := fun j => if hj : j < k then gt j hj else 0
    obtain ⟨g, hg⟩ := chainC_of_chainR (t0 := cmlT f) (tk := fun j => .v (CmName.run j))
      (P := appR (cmlMsg (claimCells * k)) ((padTail (claimCells * k)).map Tm.const))
      (out := [.v (.out 0), .v (.out 1)]) hch (by simp)
    let ρ : CmName → E := fun
      | .rcd => rec | .cov0 => cov0 | .ent0 => ent0 | .reg => reg | .mark => mark
      | .limit => limit | .tok => tokOf t0 | .q => q | .ry => y | .rt1 => t1 | .rt2 => t2
      | .gap j => gaps.getD j 0 | .gt j => gtw j | .cell i => cells.getD i 0
      | .run j => g j | .out j => if j = 0 then d0 else d1
    obtain ⟨htk, hT⟩ := cmlTok_bwd (ρ := ρ) htok rfl
    refine ⟨ρ, rfl, ?_, rfl, fun _ => rfl⟩
    show Cmd.SatList rd ρ (if k = 0 then _ else _)
    rw [ite_eq_right hk, Cmd.satList_append, Cmd.satList_append, Cmd.satList_append,
      Cmd.satList_unroll, cmlEnd_iff]
    refine ⟨⟨⟨fun j _ hj => ?_, htk⟩, hg ρ hT ?_ rfl fun _ => rfl⟩, ?_, hr⟩
    · rw [cmlClaim_iff ρ gaps (fun _ => rfl)]
      obtain ⟨-, h2, h3⟩ := hcl j hj
      exact ⟨by simp only [ρ, gtw, dite_eq_left hj]; exact hgt j hj, h2, fun c hc => h3 c hc⟩
    · rw [cmlPad_eval]
      exact congrArg (padCells · _) (cells_of cells _ hl)
    · simp only [Tm.eval, cmlCov_eval ρ gaps (fun _ => rfl)]
      exact hq

/-- **`child_claim_list_mono_last`'s reference function is its meaning.** -/
theorem cmlRef_sem (k f : ℕ) (rd : Reader) (args rets : List E) :
    (cmlRef k f).Sem rd args rets ↔ MonoLastM k f rd args rets := by
  constructor
  · rintro ⟨ρ, rfl, hb, rfl⟩
    simp only [cmlRef] at hb
    split at hb
    · rename_i hk
      rw [Cmd.satList_append, cmlEnd_iff] at hb
      obtain ⟨hch, he, hr⟩ := hb
      refine ⟨(cmlT f).map (Tm.eval ρ), ?_, ?_⟩
      · by_cases hf : f = 1
        · rw [TokOk, ite_eq_left hf, cmlT, ite_eq_left hf]; rfl
        · rw [ite_eq_right hf, Cmd.satList_append] at hch
          exact cmlTok_fwd hch.1
      rw [ite_eq_left hk]
      refine ⟨?_, ρ .q, by simpa only [Tm.eval] using he, ρ .ry, ρ .rt1, ρ .rt2, hr⟩
      by_cases hf : f = 1
      · rw [ite_eq_left hf] at hch
        have := sponge_hashR (rd := rd) (tk := fun j => .v (CmName.run j)) (msg := [])
          (out := [.v (.out 0), .v (.out 1)]) rfl hch
        rw [List.map_nil, hashR_nil] at this
        rw [cmlT, ite_eq_left hf]
        exact this
      · rw [ite_eq_right hf, Cmd.satList_append] at hch
        have := chainC_chainR hch.2
        rwa [const_eval] at this
    · rename_i hk
      let G : List E := gapsOf ρ k
      have hG : ∀ j, j < k → ρ (.gap j) = G.getD j 0 := fun j hj => (gapsOf_getD ρ hj).symm
      have hcov : ∀ j, j ≤ k → (cmlCov j).eval ρ = covW (ρ .cov0) G j := fun j hj => by
        induction j with
        | zero => rfl
        | succ j ih => simp only [cmlCov, Tm.eval, covW, ih (by omega), hG j (by omega)]
      have hent : ∀ j, j ≤ k → (cmlEnt j).eval ρ = entW (ρ .ent0) G j := fun j hj => by
        induction j with
        | zero => rfl
        | succ j ih => simp only [cmlEnt, Tm.eval, entW, ih (by omega), hG j (by omega)]
      rw [Cmd.satList_append, Cmd.satList_append, Cmd.satList_append, Cmd.satList_unroll,
        cmlEnd_iff] at hb
      obtain ⟨⟨⟨hcl, htk⟩, hch⟩, hend, hr⟩ := hb
      refine ⟨(cmlT f).map (Tm.eval ρ), cmlTok_fwd htk, ?_⟩
      rw [ite_eq_right hk]
      refine ⟨G, (List.range (claimCells * k)).map fun i => ρ (.cell i), by simp [G, gapsOf],
        by simp, fun j hj => ?_, ?_, ρ .q, ?_, ρ .ry, ρ .rt1, ρ .rt2, hr⟩
      · have h := hcl j (Nat.zero_le j) hj
        rw [cmlClaim, List.cons_append, List.cons_append, List.nil_append, Cmd.satList_cons,
          Cmd.satList_cons, satList_map] at h
        simp only [Cmd.Sat, Tm.eval, List.mem_range] at h
        obtain ⟨h1, h2, h3⟩ := h
        refine ⟨⟨ρ (.gt j), by rw [← hG j hj]; exact h1⟩, ?_, fun c hc => ?_⟩
        · rw [← hcov (j + 1) hj]; exact h2
        · have := h3 c hc
          rw [hent (j + 1) hj] at this
          have hlt : claimCells * j + c < claimCells * k := by
            have : claimCells * (j + 1) ≤ claimCells * k := Nat.mul_le_mul_left _ hj
            rw [Nat.mul_succ] at this; omega
          simpa [List.getD_eq_getElem?_getD, hlt] using this
      · have := chainC_chainR hch
        rwa [cmlPad_eval] at this
      · rw [← hcov k le_rfl]; simpa [Tm.eval] using hend
  · intro hm
    obtain ⟨gaps, h⟩ := monoLastAt_of hm
    obtain ⟨ρ, hp, hb, hr, -⟩ := cmlRef_bwdAt h
    exact ⟨ρ, hp, hb, hr⟩

end
end LeanVM.Guest.B1.Digest
