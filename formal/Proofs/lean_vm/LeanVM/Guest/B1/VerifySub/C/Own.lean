/-
  LeanVM.Guest.B1.VerifySub.C.Own

  `verify_sub`'s own buffers: its seventeen allocations, their sizes, and the words of those the
  honest run fixes by itself.
-/

module

public import LeanVM.Guest.B1.VerifySub.C.Flat
public import LeanVM.Guest.Hints
public import LeanVM.Guest.AcceptableChild
import LeanVM.Guest.ValRef
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Guest.Data.ValNames.«verify_sub»
import LeanVM.Guest.LitRef

/-!
# The own buffers

`vs_allocs` (by the kernel): `verify_sub`'s seventeen allocations, in order, are `claim_pool` (`N_CLAIMS` words), `stream`
(`STREAM_CAP`), `table_rows` (`N_TABLES`), `dims_g` (`N_TABLES + 1`), `kappa_base` (`N_TABLES + 2`), `zeta`, `ood_z`,
`bc_point`, `fp_tree`, `chi`, `idx_tab`, `z_vals`, `slices`, `rho`, `word_weights`, the ring map's
challenges and `c_table`, all of static sizes (`vsSizes`).

Words fixed by the run alone (`vsStreamW`, `vsDimsW`, `vsKbW`): the stream padded to `childStreamCap`
(`Hints.childHints`' `"stream"`), the row counts, `dims_g` (`g^logMem`, then the tables' heights as `count`,
`Hints.childHints`' `"table_logs"`), `kappa_base`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- The allocations' values, in order. -/
def vsAllocVars : List ℕ :=
  [val% «verify_sub» "claim_pool", val% «verify_sub» "stream", val% «verify_sub» "table_rows", val% «verify_sub» "dims_g", val% «verify_sub» "kappa_base", val% «verify_sub» "zeta", val% «verify_sub» "ood_z", val% «verify_sub» "bc_point", val% «verify_sub» "fp_tree", val% «verify_sub» "chi", val% «verify_sub» "idx_tab", val% «verify_sub» "z_vals", val% «verify_sub» "slices", val% «verify_sub» "rho", val% «verify_sub» "word_weights", val% «verify_sub» "map_challenges", val% «verify_sub» "c_table"]

/-- The own buffers' sizes. -/
def vsSizes : List ℕ :=
  [lit% Tables.nClaims, 4096, 6, 7, 8, 34, 32, 4, 30, 34, 34, 39, 64, 35, lit% nVirtualCols, 16, 64]

/-- **The allocations, by the kernel**: their values and sizes. -/
theorem vs_allocs : vsCPre.filterMap LeanVM.Core.Memory.Stmt.allocSz =
    (vsAllocVars.zip (vsSizes.map .inl)).map (fun x ↦ (V.n x.1, x.2)) := by decide +kernel

/-- The stream buffer's words: the stream, padded to `childStreamCap` (`Hints.childHints`' `"stream"`). -/
def vsStreamW (stream : List E) : List E :=
  stream ++ List.replicate (Coverage.childStreamCap - stream.length) 0

/-- `dims_g`'s words: `g^logMem`, then the tables' heights as `count` (`"table_logs"`). -/
noncomputable def vsDimsW (logMem : ℕ) (heights : List ℕ) : List E :=
  gen ^ logMem :: heights.map Hints.count

/-- `kappa_base`'s words: `1`, `g^logMem`, the heights' powers. -/
noncomputable def vsKbW (logMem : ℕ) (heights : List ℕ) : List E :=
  1 :: gen ^ logMem :: heights.map Hints.count

/-- `fp_tree`'s words: `eqtree`'s levels, level `t + 1` the equality kernel of the slot point's
first `t + 1` coordinates. -/
noncomputable def vsTreeW (slots : List E) : List E :=
  (List.range busBits).flatMap fun t ↦ eqKernel (slots.take (t + 1))

private theorem levels_length (f : ℕ → List E) :
    ∀ n, (∀ u < n, (f u).length = 2 ^ (u + 1)) → ((List.range n).flatMap f).length = 2 ^ (n + 1) - 2
  | 0, _ => rfl
  | n + 1, hf => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      levels_length f n fun u hu ↦ hf u (by omega), List.flatMap_singleton, hf n (by omega),
      pow_succ 2 (n + 1)]
    have : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (by omega) 2
    omega

private theorem levels_getD (f : ℕ → List E) :
    ∀ n, (∀ u < n, (f u).length = 2 ^ (u + 1)) → ∀ t i, t < n → i < 2 ^ (t + 1) →
      ((List.range n).flatMap f).getD (2 ^ (t + 1) - 2 + i) 0 = (f t).getD i 0
  | 0, _, _, _, ht, _ => absurd ht (by omega)
  | n + 1, hf, t, i, ht, hi => by
    have hf' : ∀ u < n, (f u).length = 2 ^ (u + 1) := fun u hu ↦ hf u (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
    · have hle : 2 ^ (t + 2) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [List.getD_append _ _ _ _ (by rw [levels_length f n hf']; rw [pow_succ] at hle; omega),
        levels_getD f n hf' t i ht hi]
    · have h2 : 2 ≤ 2 ^ (t + 1) := Nat.le_self_pow (by omega) 2
      rw [List.getD_append_right _ _ _ _ (by rw [levels_length f t hf']; omega), levels_length f t hf',
        show 2 ^ (t + 1) - 2 + i - (2 ^ (t + 1) - 2) = i by omega]

private theorem treeLevel_length {slots : List E} (hs : slots.length = busBits) :
    ∀ u < busBits, (eqKernel (slots.take (u + 1))).length = 2 ^ (u + 1) := fun u hu ↦ by
  rw [eqKernel_length, List.length_take, hs, Nat.min_eq_left (by omega)]

theorem vsTreeW_length {slots : List E} (hs : slots.length = busBits) :
    (vsTreeW slots).length = 2 ^ (busBits + 1) - 2 :=
  levels_length _ busBits (treeLevel_length hs)

/-- **`fp_tree`'s level `t`** is the equality kernel of the slot point's first `t` coordinates. -/
theorem vsTreeW_getD {slots : List E} (hs : slots.length = busBits) {t i : ℕ} (h1 : 1 ≤ t)
    (h2 : t ≤ busBits) (hi : i < 2 ^ t) :
    (vsTreeW slots).getD (2 ^ t - 2 + i) 0 = (eqKernel (slots.take t)).getD i 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  exact levels_getD _ busBits (treeLevel_length hs) u i (by omega) hi

/-- **`fp_tree`'s last level**, from `2^busBits - 2` on, is the slot weights `eq(slots, ·)`. -/
theorem vsTreeW_drop {slots : List E} (hs : slots.length = busBits) :
    (vsTreeW slots).drop (2 ^ busBits - 2) = eqKernel slots := by
  have hf := treeLevel_length hs
  rw [vsTreeW, show busBits = busBits - 1 + 1 from rfl, List.range_succ, List.flatMap_append,
    List.flatMap_singleton, List.drop_left' (levels_length _ _ fun u hu ↦ hf u (by omega)),
    Nat.sub_add_cancel (by decide), ← hs, List.take_length]

end
end LeanVM.Guest.B1.VerifySub
