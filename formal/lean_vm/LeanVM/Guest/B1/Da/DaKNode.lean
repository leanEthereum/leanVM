/-
  LeanVM.Guest.B1.Da.DaKNode

  LeanDA's hashing nodes at every re-choice of their token values and temporaries (`KNode`).
-/

module

public import LeanVM.Guest.B1.Common.KNodeKeep
public import LeanVM.Guest.B1.Da.DaKeccak
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«da_verify»
import LeanVM.Guest.Data.ValNames.«da_verify_cell»

/-!
# LeanDA's hashes, `KNode`

* `da_verify` and `da_levels`' loops: one fresh pair hash each, whose six cells (`dvKeep`, `dlKeep b`) are data:
  `KNode.of_keep` on `da_verify_keccakExact`, `da_levels_loop_keccakExact`.
* `da_verify_cell`: its sponge's tokens `514 + k` name the states after `k + 1` blocks of its symbols
  (`DcSp`), which a re-choice keeps with the symbols and the returned cells (`dcKeep`).
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

/-- A pair hash's fact on its six cells. -/
def PairD : List E → Prop
  | [l0, l1, r0, r1, p0, p1] => HashesPair l0 l1 r0 r1 p0 p1
  | _ => False

/-! ## `da_verify` -/

/-- `da_verify`'s pair hash's cells. -/
def dvKeep : List V :=
  [.n (val% «da_verify» "r0"), .n (val% «da_verify» "r1"), .n (val% «da_verify» "s10#1"),
    .n (val% «da_verify» "s10#2[1]"), .n (val% «da_verify» "commitment[0]"), .n (val% «da_verify» "commitment[1]")]

theorem dv_not_free : fn_idx% «da_verify» ∉ freeFns := by decide

/-- **`da_verify` is `KNode`** when its pair hash's cells are neither tokens nor temporaries. -/
theorem da_verify_knode {tk : FnId → V → Bool} {σ : Val} {sp : V → KeccakState}
    (hk : ∀ v ∈ dvKeep, tk fn_idx% «da_verify» v = false ∧ v ∉ coreProgram.temps fn_idx% «da_verify»)
    (hD : PairD (dvKeep.map σ)) : KNode coreProgram tk fn_idx% «da_verify» σ sp [] :=
  KNode.of_keep dv_not_free dvKeep hk PairD hD fun σ' _ _ fn _ _ hf hw hes hd _ => by
    rw [find_da_verify] at hf
    cases hf
    exact da_verify_keccakExact hw hes hd

/-! ## `da_levels`' loops -/

/-- A loop's pair hash's cells, its first message value `b`. -/
def dlKeep (b : ℕ) : List V := [.n b, .n (b + 1), .n (b + 2), .n (b + 3), .n (b + 8), .n (b + 9)]

theorem dl_not_free : ∀ p ∈ dlPairs, p.1 ∉ freeFns := by decide

/-- **A loop of `dlPairs` is `KNode`** when its pair hash's cells are neither tokens nor temporaries. -/
theorem da_levels_loop_knode {f : FnId} {b : ℕ} (hfb : (f, b) ∈ dlPairs) {tk : FnId → V → Bool} {σ : Val}
    {sp : V → KeccakState} (hk : ∀ v ∈ dlKeep b, tk f v = false ∧ v ∉ coreProgram.temps f)
    (hD : PairD ((dlKeep b).map σ)) : KNode coreProgram tk f σ sp [] :=
  KNode.of_keep (dl_not_free _ hfb) (dlKeep b) hk PairD hD fun _ _ _ _ _ _ hf hw hes hd _ =>
    da_levels_loop_keccakExact hfb hf hw hes hd

/-! ## `da_verify_cell` -/

/-- `da_verify_cell`'s symbols' values. -/
def dcVars : List V :=
  [.n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8, .n 9, .n 10, .n 11, .n 12, .n 13, .n 14, .n 15, .n 16, .n 17,
    .n 18, .n 19, .n 20, .n 21, .n 22, .n 23, .n 24, .n 25, .n 26, .n 27, .n 28, .n 29, .n 30, .n 31, .n 32, .n 33,
    .n 34, .n 35, .n 36, .n 37, .n 38, .n 39, .n 40, .n 41, .n 42, .n 43, .n 44, .n 45, .n 46, .n 47, .n 48, .n 49,
    .n 50, .n 51, .n 52, .n 53, .n 54, .n 55, .n 56, .n 57, .n 58, .n 59, .n 60, .n 61, .n 62, .n 63, .n 64, .n 65,
    .n 66, .n 67, .n 68, .n 69, .n 70, .n 71, .n 72, .n 73, .n 74, .n 75, .n 76, .n 77, .n 78, .n 79, .n 80, .n 81,
    .n 82, .n 83, .n 84, .n 85, .n 86, .n 87, .n 88, .n 89, .n 90, .n 91, .n 92, .n 93, .n 94, .n 95, .n 96, .n 97,
    .n 98, .n 99, .n 100, .n 101, .n 102, .n 103, .n 104, .n 105, .n 106, .n 107, .n 108, .n 109, .n 110, .n 111,
    .n 112, .n 113, .n 114, .n 115, .n 116, .n 117, .n 118, .n 119, .n 120, .n 121, .n 122, .n 123, .n 124, .n 125,
    .n 126, .n 127, .n 128]

/-- `da_verify_cell`'s symbols and returned cells. -/
def dcKeep : List V :=
  dcVars ++ [.n (val% «da_verify_cell» "s6#0"), .n (val% «da_verify_cell» "s6#0[1]")]

/-- **`da_verify_cell`'s decoration**: its token `514 + k` the state after `k + 1` blocks. -/
def DcSp (sp : V → KeccakState) (σ : Val) : Prop :=
  ∀ k < 15, sp (.n ((val% «da_verify_cell» "s5#0[2]") + k)) = dcState σ (k + 1)

/-- Its returned cells the digest of its symbols. -/
def DcD (σ : Val) : Prop :=
  [σ (.n (val% «da_verify_cell» "s6#0")), σ (.n (val% «da_verify_cell» "s6#0[1]"))] =
    digestCells (keccak256 (cellsBytes (dcSyms σ)))

theorem dc_not_free : fn_idx% «da_verify_cell» ∉ freeFns := by decide

/-- The sponge's tokens are named by its `KECCAK`s. -/
theorem dc_toks_used : ∀ k < 15, V.n ((val% «da_verify_cell» "s5#0[2]") + k) ∈ dcAtoms.flatMap atomUses := by
  decide +kernel

theorem dcSyms_eq (σ : Val) : dcSyms σ = dcVars.map σ := by
  simp only [dcSyms, dcVars, List.map_cons, List.map_nil]

theorem dcSyms_congr {σ σ' : Val} (h : ∀ v ∈ dcKeep, σ' v = σ v) : dcSyms σ' = dcSyms σ := by
  rw [dcSyms_eq, dcSyms_eq]
  exact List.map_congr_left fun v hv => h v (List.mem_append_left _ hv)

/-- **`da_verify_cell` is `KNode`** on a decoration naming its sponge's states, when its symbols and returned cells
are neither tokens nor temporaries and its tokens are tokens. -/
theorem da_verify_cell_knode {tk : FnId → V → Bool} {σ : Val} {sp : V → KeccakState}
    (hk : ∀ v ∈ dcKeep, tk fn_idx% «da_verify_cell» v = false ∧ v ∉ coreProgram.temps fn_idx% «da_verify_cell»)
    (ht : ∀ k < 15, tk fn_idx% «da_verify_cell» (.n ((val% «da_verify_cell» "s5#0[2]") + k)) = true)
    (hsp : DcSp sp σ) (hD : DcD σ) : KNode coreProgram tk fn_idx% «da_verify_cell» σ sp [] := by
  intro σ' hσ rdm rd fn es vs hf hw hes hn
  have hkp : ∀ v ∈ dcKeep, σ' v = σ v := fun v hv => hσ v (hk v hv).1 (hk v hv).2
  rw [find_da_verify_cell] at hf
  cases hf
  have hw0 := walk_straight (σ := σ') dc_straight
  rw [hw0] at hw
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw
  have hS : ∀ k, dcState σ' k = dcState σ k := fun k => by simp only [dcState, dcSyms_congr hkp]
  refine keccakExactAtF_of_not_free dc_not_free (da_verify_cell_keccakExact hw0 hes ?_ fun k hk' => ?_)
  · simp only [List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero]
    rw [dcSyms_congr hkp, hkp _ (List.mem_append_right _ (by simp)), hkp _ (List.mem_append_right _ (by simp))]
    exact hD
  · obtain ⟨a, ha, hu⟩ := List.mem_flatMap.mp (dc_toks_used k hk')
    have h := hn _ (ht k hk') (Or.inr ⟨.atom a, List.mem_map_of_mem ha, hu⟩)
    rw [hsp k hk'] at h
    rw [hS]
    exact h

end
end LeanVM.Guest.B1.Da
