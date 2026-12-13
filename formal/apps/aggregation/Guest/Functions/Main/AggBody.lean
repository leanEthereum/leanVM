/-
  Guest.Functions.Main.AggBody

  `aggregate_claims`' body as `vc` computes it, its hints' cells named, and the facts its seed and
  its inlined grind give.
-/

module

public import Guest.Functions.Main.AggAbsorb
public import Guest.Functions.Sumcheck.MeaningP
public import Guest.Batch.Def
public import Guest.Data.NameStrings
import Guest.ValRef
import Guest.Data.ValNames.aggregate_claims
import Guest.Value.KeccakConst
import Guest.Functions.Bits.Grind
import Guest.Value.Tower
public import Guest.Functions.Bits.GrindT
import Guest.Functions.Common.MemSize
import Guest.Functions.Common.Vc
import Guest.Functions.Common.Find
import Guest.Vc
import Common.KernelRfl
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# `aggregate_claims`' body

`aggregate_claims(n_children_g, child_pi, child_fresh, child_carried, defer_stmt, tabs)`
(`guests/lean_ethereum.py`). `aggFn` is the function with its two hints' cells, the buffer
`bc_sumcheck_msgs` and `bc_star_hint`, as two more parameters, so that its condition names them:
`agg_iff` (`vc`, then the kernel compares the computed condition with `AggV`):

* the seed: the permutation of the label digest's two cells, then zeros, its state written whole
  (`seedState`), the address of its run stored in row `0` of the absorbing table (`fs_store`);
  `seedState_eq`: it is `Batch.batchSeed`;
* row `0`'s rate cells (the count and three zeros) and the guarded loop `aggregate_claims_loop0`;
* the last row (`AggRowV`): its waiting scalars permuted over the five words loaded through its
  pointer, then the nonce `bc_sumcheck_msgs[0]` absorbed with the tag `4` and permuted;
* the inlined `grind_check` on the nonce's permutation's cell `1` (`GrindV`, six windows from the
  top one); `grindV_sound`: its low two bits are zero;
* record `0` of `bc_chain`, the guarded loop `aggregate_claims_loop1` on `λ`, the nonce's
  permutation's cell `0`, `batch_sumcheck__L23` from the address of that permutation's run on the
  rounds at `bc_sumcheck_msgs·g` (`AggTailV`), `1 +` each coordinate of the point (`PtV`), the
  guarded loop `aggregate_claims_loop2`, the check that the final claim is the hint times the
  weight, and the claim written at `defer_stmt` (`AggWV`, `DstV`).
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Common.Transcript
open LeanVM.Guest.Functions.Digest
open Common.Parameters Iop
open Common

@[expose] public section

/-- `aggregate_claims` with its hints' cells `bc_sumcheck_msgs` and `bc_star_hint` as two more
parameters. -/
noncomputable def aggFn : Fn :=
  { fn% «aggregate_claims» with
    params := (fn% «aggregate_claims»).params ++
      [.n (val% «aggregate_claims» "bc_msgs"), .n (val% «aggregate_claims» "bytecode_star")] }

/-- The seed's thirteen cells: the batching label digest's two cells, then zeros. -/
def seedWords : List E :=
  [word 3225554803577962359 10440387594429029835, word 3141269080130101615 2858618447650156248,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The state the seed's permutation writes (`keccak_cells(..., final=0)`, the state written
whole). -/
def seedState : KeccakState := keccakF1600 (stateOfCells (cells13 seedWords) false)

/-- One window of the inlined `grind_check`: `x = g^e` range checked against `bound` (its
complement `y`, two touched words), then the table's word at `tabs·x`, given to `K`. -/
def GWin (rd : Reader) (tabs bound : E) (K : E → Prop) : Prop :=
  ∃ x y t1, LoadHolds rd x 0 t1 ∧ bound = x * y ∧ ∃ t2, LoadHolds rd y 0 t2 ∧
    ∃ v, LoadHolds rd (tabs * x) 0 v ∧ K v

/-- The windows' words, combined from the top one (`2^11` per window). -/
def gcHorner (v0 v1 v2 v3 v4 v5 : E) : E :=
  ((((v0 * word 2048 0 + v1) * word 2048 0 + v2) * word 2048 0 + v3) * word 2048 0 + v4) *
    word 2048 0 + v5

/-- **`grind_check(w, tabs, 2)` inlined**, as `vc` computes it: the top window of `7` bits, five
of `11`, and the split of `w + 4·N` (`N` their value), then `K`. -/
def GrindV (rd : Reader) (tabs w : E) (K : Prop) : Prop :=
  GWin rd tabs (word 9223372036854775983 0) fun v0 ↦ GWin rd tabs (word 55834575010 0) fun v1 ↦
  GWin rd tabs (word 55834575010 0) fun v2 ↦ GWin rd tabs (word 55834575010 0) fun v3 ↦
  GWin rd tabs (word 55834575010 0) fun v4 ↦ GWin rd tabs (word 55834575010 0) fun v5 ↦
    IsInK ((w + gcHorner v0 v1 v2 v3 v4 v5 * word 4 0) * word 2 1) ∧
      IsInK (gcHorner v0 v1 v2 v3 v4 v5 * word 4 0) ∧ K

/-- The last absorbing row at `P` permuted (its pointer, its eight rate cells, the five words
loaded through the pointer), then the nonce at `msgs` absorbed with the tag `4` and permuted, its
state given to `K`. -/
def AggRowV (rd : Reader) (P msgs : E) (K : KeccakState → Prop) : Prop :=
  ∃ q, LoadHolds rd P 0 q ∧
  ∃ r0, LoadHolds rd P 1 r0 ∧ ∃ r1, LoadHolds rd P 2 r1 ∧
  ∃ r2, LoadHolds rd P 3 r2 ∧ ∃ r3, LoadHolds rd P 4 r3 ∧
  ∃ r4, LoadHolds rd P 5 r4 ∧ ∃ r5, LoadHolds rd P 6 r5 ∧
  ∃ r6, LoadHolds rd P 7 r6 ∧ ∃ r7, LoadHolds rd P 8 r7 ∧
  PermFrom rd q [r0, r1, r2, r3, r4, r5, r6, r7] none fun R ↦
  ∃ n, LoadHolds rd msgs 0 n ∧
    K (keccakF1600 (stateOfCells (cells13 (tagRate [(n, dsPowNonce)] ++ capOf R)) false))

/-- `n` coordinates from `k`: the point's word at `pt` and `1 +` it at `pt1`, then `K`. -/
def PtV (rd : Reader) (pt pt1 : E) (K : Prop) : ℕ → ℕ → Prop
  | _, 0 => K
  | k, n + 1 => ∃ a, LoadHolds rd pt k a ∧ LoadHolds rd pt1 k (1 + a) ∧ PtV rd pt pt1 K (k + 1) n

/-- `n` words from `k` copied from `pt` to `dst`, then `K`. -/
def DstV (rd : Reader) (pt dst : E) (K : Prop) : ℕ → ℕ → Prop
  | _, 0 => K
  | k, n + 1 => ∃ a, LoadHolds rd pt k a ∧ LoadHolds rd dst k a ∧ DstV rd pt dst K (k + 1) n

/-- The weights: `w[0] = 0`, the guarded loop `aggregate_claims_loop2`, the final claim `fin` the
hint `s` times `w` at `ncg`, then the claim written at `dst`. -/
def AggWV (rd : Reader) (ncg dst pt pt1 ch lf lc lam s fin : E) (rets : List E) : Prop :=
  ∃ w, LoadHolds rd w 0 0 ∧ IsInK (1 + ncg) ∧
    (1 + ncg ≠ 0 → coreProgram.Rel rd fn_idx% «aggregate_claims_loop2» [1, ncg, lf, lc, pt1, ch, w, lam] []) ∧
    ∃ x, LoadHolds rd (w * ncg) 0 x ∧ fin + s * x = 0 ∧
      DstV rd pt dst (LoadHolds rd dst 23 s ∧ [] = rets) 0 23

/-- After the grind: record `0` of `bc_chain` (`ch`), the guarded loop `aggregate_claims_loop1`
on `λ`, the nonce's permutation's cell `0`, `batch_sumcheck__L23` from the address of that
permutation's run (`fs_ptr`) on the rounds at `msgs·g`, the point plus one, the weights. -/
def AggTailV (rd : Reader) (ncg dst tabs msgs s lf lc : E) (N : KeccakState) (rets : List E) : Prop :=
  ∃ ch, LoadHolds rd ch 0 1 ∧ LoadHolds rd ch 1 0 ∧ IsInK (1 + ncg) ∧
    (1 + ncg ≠ 0 → coreProgram.Rel rd fn_idx% «aggregate_claims_loop1» [1, ncg, ch, lf, lc,
      cellsOfState N false 0 * cellsOfState N false 0, cellsOfState N false 0] []) ∧
    ∃ run, LoadHolds rd (ch * (ncg * ncg)) 1 run ∧ RetRun rd N fun p ↦
    ∃ pt t' fin, coreProgram.Rel rd fn_idx% «batch_sumcheck__L23» [p, msgs * gen, run, pt, tabs] [t', fin] ∧
    ∃ a, LoadHolds rd pt 0 a ∧ ∃ pt1, LoadHolds rd pt1 0 (1 + a) ∧
      PtV rd pt pt1 (AggWV rd ncg dst pt pt1 ch lf lc (cellsOfState N false 0) s fin rets) 1 22

/-- **`aggregate_claims`' condition**, its hints' cells `msgs` and `s`: the seed's run's address
(`fs_store`), row `0` of the absorbing table, the guarded loop `aggregate_claims_loop0`, the last
row's and the nonce's permutations, the grind on the nonce's permutation's cell `1`, the tail. -/
def AggV (rd : Reader) (ncg cpi cf cc dst tabs msgs s : E) (rets : List E) : Prop :=
  RetRun rd seedState fun q ↦
  ∃ ab, LoadHolds rd ab 0 q ∧ LoadHolds rd ab 1 ncg ∧ LoadHolds rd ab 2 (word 0 1) ∧
    LoadHolds rd ab 3 0 ∧ LoadHolds rd ab 4 (word 0 1) ∧ LoadHolds rd ab 5 0 ∧
    LoadHolds rd ab 6 (word 0 1) ∧ LoadHolds rd ab 7 0 ∧ LoadHolds rd ab 8 (word 0 1) ∧
    IsInK (1 + ncg) ∧ ∃ lf lc,
      (1 + ncg ≠ 0 → coreProgram.Rel rd fn_idx% «aggregate_claims_loop0» [1, ncg, ab, cf, lf, cc, lc, cpi] []) ∧
      AggRowV rd (ab * p9 ncg) msgs fun N ↦
        GrindV rd tabs (cellsOfState N false 1) (AggTailV rd ncg dst tabs msgs s lf lc N rets)

/-- **`aggregate_claims`' body is its condition.** -/
theorem agg_iff (rd : Reader) (ncg cpi cf cc dst tabs msgs s : E) (rets : List E) :
    aggFn.Sem (coreProgram.Rel rd) rd [ncg, cpi, cf, cc, dst, tabs, msgs, s] rets ↔
      AggV rd ncg cpi cf cc dst tabs msgs s rets := by
  unfold aggFn
  vc [Functions.word_gen, word_zero, word_one]
  kernel_rfl

/-! ## The seed -/

variable {rd : Reader}

/-- **The seed's permutation writes the batching seed**: the label digest's two cells, then
zeros, hold `seedInput` of the digest and a zero public input. -/
theorem seedState_eq : seedState = Batch.batchSeed := by
  rw [Batch.batchSeed, Keccak.keccak256_batchLabel, seedState]
  congr 1

/-! ## The point and the claim written -/

/-- **The point plus one**: from `k`, each coordinate's word at `pt` and `1 +` it at `pt1`. -/
theorem ptV_sound {pt pt1 : E} {Q : Prop} : ∀ {k n : ℕ}, PtV rd pt pt1 Q k n →
    (∀ i < n, ∃ a, LoadHolds rd pt (k + i) a ∧ LoadHolds rd pt1 (k + i) (1 + a)) ∧ Q
  | _, 0, h => ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), h⟩
  | k, n + 1, ⟨a, h1, h2, h⟩ => by
    obtain ⟨hs, hQ⟩ := ptV_sound h
    refine ⟨fun i hi ↦ ?_, hQ⟩
    rcases i with _ | i
    · exact ⟨a, h1, h2⟩
    · obtain ⟨b, hb1, hb2⟩ := hs i (by omega)
      rw [show k + (i + 1) = k + 1 + i by omega]
      exact ⟨b, hb1, hb2⟩

/-- **The words copied**: from `k`, each word at `pt` is the one at `dst`. -/
theorem dstV_sound {pt dst : E} {Q : Prop} : ∀ {k n : ℕ}, DstV rd pt dst Q k n →
    (∀ i < n, ∃ a, LoadHolds rd pt (k + i) a ∧ LoadHolds rd dst (k + i) a) ∧ Q
  | _, 0, h => ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), h⟩
  | k, n + 1, ⟨a, h1, h2, h⟩ => by
    obtain ⟨hs, hQ⟩ := dstV_sound h
    refine ⟨fun i hi ↦ ?_, hQ⟩
    rcases i with _ | i
    · exact ⟨a, h1, h2⟩
    · obtain ⟨b, hb1, hb2⟩ := hs i (by omega)
      rw [show k + (i + 1) = k + 1 + i by omega]
      exact ⟨b, hb1, hb2⟩

/-! ## The grind -/

/-- A window's range check and table read: `v = E(e)`, `e < 2^w`. -/
theorem gWin_sound {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) (hrd : rd = L.read) {tabs : E}
    (ht : WinTabs rd tabs) {w : ℕ} (hw : w ≤ 11) (hwk : w ≤ κ) {K : E → Prop}
    (h : GWin rd tabs (wBound w) K) : ∃ e < 2 ^ w, K (eOfNat e) := by
  obtain ⟨x, y, t1, h1, h2, t2, h3, v, h4, hK⟩ := h
  obtain ⟨e, he, rfl⟩ := rc_sound hκ L hw hwk (hrd ▸ h1) h2 (hrd ▸ h3)
  have he' : e < 2 ^ 11 := lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) hw)
  exact ⟨e, he, winTab_read ht he' h4 ▸ hK⟩

theorem wBound_7 : wBound 7 = word 9223372036854775983 0 := by decide +kernel

theorem wBound_11 : wBound 11 = word 55834575010 0 := by decide +kernel

/-- One Horner step: `E(V)·x^11 + E(e) = E(2^11 V + e)`, below `2^(a + 11)`. -/
theorem horner_lt {a V e : ℕ} (ha : a + 11 ≤ 64) (hV : V < 2 ^ a) (he : e < 2 ^ 11) :
    eOfNat V * word 2048 0 + eOfNat e = eOfNat (2 ^ 11 * V + e) ∧ 2 ^ 11 * V + e < 2 ^ (a + 11) := by
  have h1 : 2 ^ 11 * V + e < 2 ^ (a + 11) := by
    calc 2 ^ 11 * V + e < 2 ^ 11 * (V + 1) := by omega
      _ ≤ 2 ^ 11 * 2 ^ a := Nat.mul_le_mul_left _ hV
      _ = 2 ^ (a + 11) := by rw [← pow_add, add_comm]
  exact ⟨horner_step (lt_of_le_of_lt (Nat.le_add_right _ e) (lt_of_lt_of_le h1
    (Nat.pow_le_pow_right (by decide) ha))) he, h1⟩

/-- **The inlined grind is sound**: on a memory image holding the window tables at `tabs`, the
low two bits of `w`'s low limb are zero. -/
theorem grindV_sound {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) (hrd : rd = L.read)
    {tabs w : E} {Q : Prop} (ht : WinTabs rd tabs) (h : GrindV rd tabs w Q) :
    ((w.limb 0).lane.toNat % 2 ^ 2 = 0) ∧ Q := by
  have hκ11 : 11 ≤ κ := winTabBits_le_of_winTabs hκ L (by rw [← hrd]; exact ht)
  rw [GrindV, ← wBound_7, ← wBound_11] at h
  obtain ⟨e0, h0, h⟩ := gWin_sound (w := 7) hκ L hrd ht (by decide) (by omega) h
  obtain ⟨e1, h1, h⟩ := gWin_sound hκ L hrd ht le_rfl hκ11 h
  obtain ⟨e2, h2, h⟩ := gWin_sound hκ L hrd ht le_rfl hκ11 h
  obtain ⟨e3, h3, h⟩ := gWin_sound hκ L hrd ht le_rfl hκ11 h
  obtain ⟨e4, h4, h⟩ := gWin_sound hκ L hrd ht le_rfl hκ11 h
  obtain ⟨e5, h5, k13, k15, hK⟩ := gWin_sound hκ L hrd ht le_rfl hκ11 h
  obtain ⟨a1, b1⟩ := horner_lt (a := 7) (by norm_num) h0 h1
  obtain ⟨a2, b2⟩ := horner_lt (a := 18) (by norm_num) b1 h2
  obtain ⟨a3, b3⟩ := horner_lt (a := 29) (by norm_num) b2 h3
  obtain ⟨a4, b4⟩ := horner_lt (a := 40) (by norm_num) b3 h4
  obtain ⟨a5, b5⟩ := horner_lt (a := 51) (by norm_num) b4 h5
  set N := 2 ^ 11 * (2 ^ 11 * (2 ^ 11 * (2 ^ 11 * (2 ^ 11 * e0 + e1) + e2) + e3) + e4) + e5
  have hH : gcHorner (eOfNat e0) (eOfNat e1) (eOfNat e2) (eOfNat e3) (eOfNat e4) (eOfNat e5) =
      eOfNat N := by
    rw [gcHorner, a1, a2, a3, a4, a5]
  have hbN : 2 ^ 2 * N < 2 ^ 64 := by
    calc 2 ^ 2 * N < 2 ^ 2 * 2 ^ 62 := Nat.mul_lt_mul_of_pos_left b5 (by positivity)
      _ = 2 ^ 64 := by norm_num
  have hL : eOfNat N * word 4 0 = eOfNat (2 ^ 2 * N) := by
    rw [word_eOfNat, mul_comm, show (4 : ℕ) = 2 ^ 2 by norm_num, eOfNat_two_pow_mul hbN]
  rw [hH, hL] at k13 k15
  rw [word_y_inv] at k13
  have hl := (split_iff _ _).mp ⟨k15, k13⟩
  have hk : w.limb 0 = K.ofBits (2 ^ 2 * N) := (ofK_injective hl).symm
  refine ⟨?_, hK⟩
  show kToNat (w.limb 0) % 2 ^ 2 = 0
  rw [hk, kToNat_ofBits, Nat.mod_eq_of_lt hbN, Nat.mul_mod_right]

end
end LeanVM.Guest.Functions.Main
