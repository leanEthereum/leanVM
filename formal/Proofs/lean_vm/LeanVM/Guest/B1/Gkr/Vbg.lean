/-
  LeanVM.Guest.B1.Gkr.Vbg

  `verify_bus_gkr` is sound: it runs the specification's GKR walk and count check (`gkrPhase`) on
  the words it reads.
-/

module

public import LeanVM.Guest.B1.Gkr.Gls
public import LeanVM.Guest.B1.Gkr.InterfaceP
public import LeanVM.Guest.Memory.Image
public import LeanVM.Guest.B1.Gkr.Spec
import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Placement.Common
import LeanVM.Guest.B1.Tables.Basic
import LeanVM.Guest.Vc
import LeanVM.Guest.ValRef
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.KernelRfl
public import LeanVM.Guest.Word
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# `verify_bus_gkr`, soundly

`vc` computes the body's condition (`VbgV`): the tables `gkr_sizes`, `depth_odd`, `four_bounds`,
`four_rem` (`StoresV`), the range check of `g_bus_mu`, the two roots and the combiner, the
root-most layer (`VbgFour` at an even depth, `VbgTwo` at an odd one) and the rest (`VbgTail`: the
radix-four layers, the final slot, the point's copy to `zeta` and the values' buffer).

* `vbg_four`, `vbg_two`: the root-most layer is `gkrStep (2 - o)` from the roots waiting;
* `ly_chain`: the radix-four layers in sequence are `gkrPairs`;
* `verify_bus_gkr_holds`: on a memory of at most `2^32` words, the function's relation implies
  `GkrOut`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The condition -/

/-- `verify_bus_gkr`'s body before its return. -/
noncomputable def vbgPre : List Stmt := (fn% «verify_bus_gkr»).body.dropLast

/-- Stores of words: `x·g^k` holds `w` for each `(x, k, w)`, then `P`. -/
def StoresV (rd : Reader) : List (E × ℕ × E) → Prop → Prop
  | [], P => P
  | (x, k, w) :: r, P => LoadHolds rd x k w ∧ StoresV rd r P

theorem storesV_iff {rd : Reader} : ∀ {l : List (E × ℕ × E)} {P : Prop},
    StoresV rd l P ↔ (∀ e ∈ l, LoadHolds rd e.1 e.2.1 e.2.2) ∧ P
  | [], P => by simp [StoresV]
  | (x, k, w) :: r, P => by
    rw [StoresV, storesV_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-- A depth's round records: one unused, then radix-four layer `j`'s `j / 4 + 1`, `j < depth / 2`. -/
def gkRecCount (d : ℕ) : ℕ :=
  1 + d / 2 + 2 * (d / 8) * (d / 8) + (d / 2 % 4) * (d / 8) - 2 * (d / 8)

/-- `gkr_sizes`' words at a depth `d < COUNT_BITS`: `g^(ROUND_SLOTS · gkRecCount d)`, as numbers. -/
def vbgSz : List ℕ :=
  (List.range (guest_const% COUNT_BITS)).map fun d ↦
    (gpowK (guest_const% ROUND_SLOTS * gkRecCount d)).toBitVec.toNat

/-- `gkr_sizes`' words past `COUNT_BITS`: `g^((d / 2 + 2) MU_CAP)`, as numbers. -/
def vbgPt : List ℕ :=
  (List.range (guest_const% COUNT_BITS)).map fun d ↦
    (gpowK ((d / 2 + 2) * guest_const% MU_CAP)).toBitVec.toNat

/-- `gkr_sizes`' stores. -/
def vbgSizeStores (x : E) : List (E × ℕ × E) :=
  (List.range (guest_const% COUNT_BITS)).flatMap fun k ↦
    [(x, k, word (vbgSz.getD k 0) 0), (x, guest_const% COUNT_BITS + k, word (vbgPt.getD k 0) 0)]

/-- `g^e`, `e < 4`, as the guest's constants. -/
def vbgGw : ℕ → E
  | 0 => 1
  | 1 => gen
  | 2 => word 4 0
  | _ => word 8 0

theorem vbgGw_eq {e : ℕ} (he : e < 4) : vbgGw e = gen ^ e := by
  match e, he with
  | 0, _ => rfl
  | 1, _ => exact (pow_one gen).symm
  | 2, _ => exact word_two_pow (a := 2) (by norm_num)
  | 3, _ => exact word_two_pow (a := 3) (by norm_num)

/-- The stores of `depth_odd`, `four_bounds`, `four_rem` at depths `1 .. 32`: `g^(d % 2)`,
`g^((d - 1) / 8)`, `g^(((d - 1) / 2) % 4)`. -/
def vbgTabs (a b c : E) : List (E × ℕ × E) :=
  (List.range 32).flatMap fun i ↦
    [(a, i + 1, vbgGw ((i + 1) % 2)), (b, i + 1, vbgGw (i / 8)), (c, i + 1, vbgGw (i / 2 % 4))]

/-- The last slot's power `(n_pairs^2·start_g)^6`, `n_pairs = n_four^4·rem_g`. -/
def vbgLast (n4 rem start : E) : E :=
  sqE (sqE (sqE (sqE (sqE n4) * rem) * start) * (sqE (sqE (sqE n4) * rem) * start))

/-- `verify_bus_gkr_loop0`. -/
def vbgLoopName : FnId := fn_idx% «verify_bus_gkr_loop0»

/-- The radix-four layers, the final slot, the point's copy and the values' buffer. -/
def VbgTail (rd : Reader) (x11 x88 x114 x115 x215 x217 gmu zeta stream : E) (rets : List E) :
    Prop :=
  ∃ x384, LoadHolds rd (x114 * gmu) 0 x384 ∧ ∃ x386, LoadHolds rd (x115 * gmu) 0 x386 ∧
  ∃ x85 x390, (∃ j, x215 = ofK (addressOfIndex j) ∧ ∃ (_ : j < 2),
    coreProgram.Rel rd [glsName 0, glsName 1][j] [x11, x85, x88, x384, x386, x217, stream]
      [x390]) ∧
  ∃ x397, LoadHolds rd (x11 * vbgLast x384 x386 x217) 1 x397 ∧ IsInK (1 + gmu) ∧
  (1 + gmu ≠ 0 → coreProgram.Rel rd vbgLoopName
    [1, gmu, zeta, x88 * pow40 (sqE (sqE x384) * x386 * gen)] []) ∧
  ∃ x411, LoadHolds rd (x11 * vbgLast x384 x386 x217) 2 x411 ∧
  ∃ x410, LoadHolds rd x410 0 x411 ∧
  ∃ x412, LoadHolds rd (x11 * vbgLast x384 x386 x217) 3 x412 ∧ LoadHolds rd x410 1 x412 ∧
  ∃ x413, LoadHolds rd (x11 * vbgLast x384 x386 x217) 4 x413 ∧ LoadHolds rd x410 2 x413 ∧
  ∃ x414, LoadHolds rd (x11 * vbgLast x384 x386 x217) 0 x414 ∧ [x414, x397, x410] = rets

/-- The radix-four root layer (an even depth), from the combiner's state `C`, then the rest. -/
def VbgFour (rd : Reader) (fs0 cur x89 x94 : E) (C : KeccakState)
    (x11 x114 x115 x215 x217 gmu zeta stream : E) (rets : List E) : Prop :=
  ∃ x224, LoadHolds rd cur 2 x224 ∧ ∃ l224, IsInK l224 ∧ IsInK l224 ∧
  ∃ x228, LoadHolds rd cur 3 x228 ∧ ∃ l228, IsInK l228 ∧ IsInK l228 ∧
  ∃ x232, LoadHolds rd cur 4 x232 ∧ ∃ l232, IsInK l232 ∧ IsInK l232 ∧
  ∃ x236, LoadHolds rd cur 5 x236 ∧ ∃ l236, IsInK l236 ∧ IsInK l236 ∧
  PermFrom rd fs0 (scalarRate [x224, x228, x232, x236] [l224, l228, l232, l236] dsObserve ++ List.replicate 0 0) (some C) fun K0 ↦
  ∃ x243, LoadHolds rd cur 6 x243 ∧ ∃ l243, IsInK l243 ∧ IsInK l243 ∧
  ∃ x247, LoadHolds rd cur 7 x247 ∧ ∃ l247, IsInK l247 ∧ IsInK l247 ∧
  ∃ x251, LoadHolds rd cur 8 x251 ∧ ∃ l251, IsInK l251 ∧ IsInK l251 ∧
  ∃ x255, LoadHolds rd cur 9 x255 ∧ ∃ l255, IsInK l255 ∧ IsInK l255 ∧
  PermFrom rd fs0 (scalarRate [x243, x247, x251, x255] [l243, l247, l251, l255] dsObserve ++ List.replicate 0 0) (some K0) fun K1 ↦
  ∃ x262, LoadHolds rd cur 10 x262 ∧ ∃ l262, IsInK l262 ∧ IsInK l262 ∧
  ∃ x266, LoadHolds rd cur 11 x266 ∧ ∃ l266, IsInK l266 ∧ IsInK l266 ∧
  ∃ x270, LoadHolds rd cur 12 x270 ∧ ∃ l270, IsInK l270 ∧ IsInK l270 ∧
  ∃ x274, LoadHolds rd cur 13 x274 ∧ ∃ l274, IsInK l274 ∧ IsInK l274 ∧
  x89 + chCells C * (x89 + chCells C * x94) +
    (x224 * x228 * x232 * x236 + chCells C * (x243 * x247 * x251 * x255 +
      chCells C * (x262 * x266 * x270 * x274 + chCells C * 0))) = 0 ∧
  PermFrom rd fs0 (scalarRate [x262, x266, x270, x274] [l262, l266, l270, l274] dsObserve ++ List.replicate 0 0) (some K1) fun Y0 ↦
  PermFrom rd fs0 (tagRate []) (some Y0) fun Y1 ↦
  ∃ x88, LoadHolds rd x88 40 (chCells Y0) ∧
  LoadHolds rd x88 41 (chCells Y1) ∧
  RetRun rd Y1 fun k ↦ LoadHolds rd (x11 * sqE (sqE x217 * x217)) 0 k ∧
  LoadHolds rd (x11 * sqE (sqE x217 * x217)) 1 (cur * word 16384 0) ∧
  LoadHolds rd (x11 * sqE (sqE x217 * x217)) 2
    (glVal x224 x228 x232 x236 (chCells Y0) (chCells Y1)) ∧
  LoadHolds rd (x11 * sqE (sqE x217 * x217)) 3
    (glVal x243 x247 x251 x255 (chCells Y0) (chCells Y1)) ∧
  LoadHolds rd (x11 * sqE (sqE x217 * x217)) 4
    (glVal x262 x266 x270 x274 (chCells Y0) (chCells Y1)) ∧
  LoadHolds rd (x11 * sqE (sqE x217 * x217)) 5 (word 8 0) ∧
  VbgTail rd x11 x88 x114 x115 x215 x217 gmu zeta stream rets

/-- The binary root layer (an odd depth), from the combiner's state `C`, then the rest. -/
def VbgTwo (rd : Reader) (fs0 cur x89 x94 : E) (C : KeccakState)
    (x11 x114 x115 x215 x217 gmu zeta stream : E) (rets : List E) : Prop :=
  ∃ x330, LoadHolds rd cur 2 x330 ∧ ∃ l330, IsInK l330 ∧ IsInK l330 ∧
  ∃ x334, LoadHolds rd cur 3 x334 ∧ ∃ l334, IsInK l334 ∧ IsInK l334 ∧
  ∃ x338, LoadHolds rd cur 4 x338 ∧ ∃ l338, IsInK l338 ∧ IsInK l338 ∧
  ∃ x342, LoadHolds rd cur 5 x342 ∧ ∃ l342, IsInK l342 ∧ IsInK l342 ∧
  PermFrom rd fs0 (scalarRate [x330, x334, x338, x342] [l330, l334, l338, l342] dsObserve ++ List.replicate 0 0) (some C) fun K0 ↦
  ∃ x349, LoadHolds rd cur 6 x349 ∧ ∃ l349, IsInK l349 ∧ IsInK l349 ∧
  ∃ x353, LoadHolds rd cur 7 x353 ∧ ∃ l353, IsInK l353 ∧ IsInK l353 ∧
  x89 + chCells C * (x89 + chCells C * x94) +
    (x330 * x334 + chCells C * (x338 * x342 + chCells C * (x349 * x353 +
      chCells C * 0))) = 0 ∧
  PermFrom rd fs0 (scalarRate [x349, x353] [l349, l353] dsObserve ++ List.replicate 4 0) (some K0) fun Y0 ↦
  ∃ x88, LoadHolds rd x88 40 (chCells Y0) ∧ LoadHolds rd x88 41 0 ∧
  RetRun rd Y0 fun k ↦ LoadHolds rd (x11 * sqE (sqE x217 * x217)) 0 k ∧
  LoadHolds rd (x11 * sqE (sqE x217 * x217)) 1 (cur * word 256 0) ∧
  LoadHolds rd (x11 * sqE (sqE x217 * x217)) 2 (x330 + chCells Y0 * (x330 + x334)) ∧
  LoadHolds rd (x11 * sqE (sqE x217 * x217)) 3 (x338 + chCells Y0 * (x338 + x342)) ∧
  LoadHolds rd (x11 * sqE (sqE x217 * x217)) 4 (x349 + chCells Y0 * (x349 + x353)) ∧
  LoadHolds rd (x11 * sqE (sqE x217 * x217)) 5 (word 8 0) ∧
  VbgTail rd x11 x88 x114 x115 x215 x217 gmu zeta stream rets

/-- **`verify_bus_gkr`'s condition**, as `vc` computes it. -/
def VbgV (rd : Reader) (fs0 cur gmu zeta stream : E) (rets : List E) : Prop :=
  ∃ x12, StoresV rd (vbgSizeStores x12) (
  ∃ x80 x81, LoadHolds rd gmu 0 x81 ∧ word 4294967296 0 = gmu * x80 ∧
  ∃ x82, LoadHolds rd x80 0 x82 ∧
  ∃ x84, LoadHolds rd (x12 * gmu) 0 x84 ∧ ∃ x87, LoadHolds rd (x12 * gmu) 33 x87 ∧
  ∃ x89, LoadHolds rd cur 0 x89 ∧ ∃ l89, IsInK l89 ∧ IsInK l89 ∧
  ∃ x94, LoadHolds rd cur 1 x94 ∧ ∃ l94, IsInK l94 ∧ IsInK l94 ∧
  ∃ x100, (x94 + 0) * x100 = 1 ∧
  PermFrom rd fs0 (scalarRate [x89, x94] [l89, l94] dsObserve ++ List.replicate 4 0) none fun C ↦
  ∃ x112, LoadHolds rd x112 0 1 ∧ ∃ x114, LoadHolds rd x114 0 1 ∧
  ∃ x115, LoadHolds rd x115 0 1 ∧ StoresV rd (vbgTabs x112 x114 x115) (
  ∃ x215, LoadHolds rd (x112 * gmu) 0 x215 ∧ ∃ x217, word 4 0 = x217 * x215 ∧
  ∃ x11, IsInK (x215 + 1) ∧
  (x215 + 1 = 0 → VbgFour rd fs0 cur x89 x94 C x11 x114 x115 x215 x217 gmu zeta stream rets) ∧
  (x215 + 1 ≠ 0 → VbgTwo rd fs0 cur x89 x94 C x11 x114 x115 x215 x217 gmu zeta stream rets)))

theorem vbg_iff (rd : Reader) (fs0 cur gmu zeta stream : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «verify_bus_gkr» [fs0, cur, gmu, zeta, stream] rets ↔
      VbgV rd fs0 cur gmu zeta stream rets := by
  rw [rel_iff_fnSem (coreProgram_find?_nth (j := idx% «verify_bus_gkr») (f := fn% «verify_bus_gkr»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

theorem vbg_params_length : (fn% «verify_bus_gkr»).params.length = 5 := by kernel_rfl

/-- `verify_bus_gkr` takes five words. -/
theorem vbg_args {rd : Reader} {args rets : List E}
    (h : coreProgram.Rel rd fn_idx% «verify_bus_gkr» args rets) :
    ∃ fs0 cur gmu zeta stream, args = [fs0, cur, gmu, zeta, stream] := by
  rw [rel_iff_fnSem (coreProgram_find?_nth (j := idx% «verify_bus_gkr») (f := fn% «verify_bus_gkr»)
    (by kernel_rfl) (by kernel_rfl))] at h
  obtain ⟨σ, hp, -⟩ := h
  have hl : args.length = 5 := by rw [← hp, List.length_map, vbg_params_length]
  match args, hl with
  | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩

/-! ## The point's copy (`verify_bus_gkr_loop0`) -/

theorem vbgLoop_iff (rd : Reader) (d : ℕ) (x N zeta row : E) :
    coreProgram.relN rd (d + 1) vbgLoopName [x, N, zeta, row] [] ↔
      ∃ w, LoadHolds rd (row * x) 0 w ∧ LoadHolds rd (zeta * x) 0 w ∧
        IsInK (x * gen + N) ∧
        (x * gen + N ≠ 0 → coreProgram.relN rd d vbgLoopName [x * gen, N, zeta, row] []) ∧ True := by
  rw [relN_succ_iff_fnSem (coreProgram_find?_nth (j := idx% «verify_bus_gkr_loop0») (f := fn% «verify_bus_gkr_loop0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [word_gen, word_zero, word_one]
  kernel_rfl

/-- **`verify_bus_gkr_loop0` from `1` below `g^m`**: the point at `row` is at `zeta`. -/
theorem vbg_loop {rd : Reader} {N zeta row : E} {m : ℕ} (hN : N = gen ^ m) (hmb : m < 2 ^ 62)
    (h : coreProgram.Rel rd vbgLoopName [1, N, zeta, row] [])
    {pt : List E} (hl : pt.length = m) (hpt : ReadsAt rd row pt) : ReadsAt rd zeta pt := by
  rw [← pow_zero gen] at h
  obtain ⟨m', -, hN', hall⟩ := tb_loop_sound (B := fun x ↦ ∀ w, LoadHolds rd (row * x) 0 w →
    LoadHolds rd (zeta * x) 0 w) (fun d x hx => by
      obtain ⟨w, hr, hz, -, hc, -⟩ := (vbgLoop_iff rd d x N zeta row).mp hx
      exact ⟨fun w' hw => loadHolds_unique hr hw ▸ hz, hc⟩) 0 h
  have hmm : m ≤ m' := by
    by_contra hc
    have := gen_pow_inj (by omega) (by omega) (hN.symm.trans hN')
    omega
  intro k hk
  have := hall k (by omega) (by omega) pt[k]
    (by rw [loadHolds_mul_gen_pow, Nat.add_zero]; exact hpt k hk)
  rw [loadHolds_mul_gen_pow, Nat.add_zero] at this
  exact this

/-! ## The layers in sequence -/

/-- **The layers in sequence**: from the root-most slot, `n ≤ m` radix-four layers are
`gkrPairs n`. -/
theorem ly_chain {rd : Reader} {layers pts : E} {sh m : ℕ} (hsh2 : sh < 2)
    (hB : ∀ j < m, LyB rd sh layers pts j)
    {S0 : KeccakState} {c0 : E} {st0 : GkrState} {pos0 : E}
    (h0 : GkSlot rd layers (2 - sh) S0 c0 st0 (pts * gen ^ 40) pos0) :
    ∀ n ≤ m, ∃ (xs : List E) (st : GkrState) (S : KeccakState) (pos : E),
      RunsTo (gkrPairs n st0) ⟨S0, []⟩ xs st ⟨S, []⟩ ∧ ReadsAt rd c0 xs ∧
      GkSlot rd layers (2 * n + 2 - sh) S (c0 * gen ^ xs.length) st (pts * gen ^ (40 * (n + 1)))
        pos := by
  intro n hn
  induction n with
  | zero =>
    refine ⟨[], st0, S0, pos0, runsTo_ret _ _, readsAt_nil _ _, ?_⟩
    simpa using h0
  | succ n ih =>
    obtain ⟨xs, st, S, pos, hrun, hrd, hslot⟩ := ih (by omega)
    obtain ⟨xs', st', S', pos', hrun', hrd', hslot'⟩ := hB n (by omega) S _ st pos hslot
    refine ⟨xs ++ xs', st', S', pos', hrun.bind hrun', ?_, ?_⟩
    · rw [readsAt_append]
      exact ⟨hrd, hrd'⟩
    · rw [show 2 * (n + 1) + 2 - sh = 2 * n + 2 - sh + 2 by omega, List.length_append, pow_add,
        ← mul_assoc]
      exact hslot'

/-! ## The root-most layer -/

/-- The combiner's sponge: the two roots waiting on the state `S`. -/
theorem vbg_comb_eq (S : KeccakState) (x89 x94 : E) :
    (⟨S, [(x89, dsObserve), (x94, dsObserve)]⟩ : Fs) =
      (⟨S, []⟩ : Fs).absorbAll [x89, x94] dsObserve := by
  rw [absorbAll_short _ _ _ (by simp)]
  rfl

/-- **The radix-four root layer** (an even depth): from the roots waiting (`s`), `gkrStep 2` to
the slot of `L = 2`. -/
theorem vbg_four {rd : Reader} {s : Fs}
    {fs0 cur x89 x94 x11 x114 x115 x215 x217 gmu zeta stream : E} {rets : List E}
    (h217 : x217 = gen ^ 2)
    (h : VbgFour rd fs0 cur x89 x94 s.perm x11 x114 x115 x215 x217 gmu zeta stream rets) :
    ∃ (xs : List E) (st : GkrState) (S1 : KeccakState) (x88 : E),
      RunsTo (gkrStep 2 ⟨[x89, x89, x94], []⟩) s xs st ⟨S1, []⟩ ∧
      ReadsAt rd (cur * gen ^ 2) xs ∧
      GkSlot rd x11 2 S1 (cur * gen ^ 2 * gen ^ xs.length) st (x88 * gen ^ 40) (word 8 0) ∧
      VbgTail rd x11 x88 x114 x115 x215 x217 gmu zeta stream rets := by
  unfold VbgFour at h
  rw [packedFour_iff] at h
  obtain ⟨e0, he0, e1, he1, e2, he2, e3, he3, hk⟩ := h
  rw [permFrom_iff (pend := [(e0, dsObserve), (e1, dsObserve), (e2, dsObserve), (e3, dsObserve)])
    (by simp), startOf_some, packedFour_iff] at hk
  obtain ⟨e4, he4, e5, he5, e6, he6, e7, he7, hk⟩ := hk
  rw [permFrom_iff (pend := [(e4, dsObserve), (e5, dsObserve), (e6, dsObserve), (e7, dsObserve)])
    (by simp), startOf_some, packedFourP_iff] at hk
  obtain ⟨e8, he8, e9, he9, e10, he10, e11, he11, hchk, hk⟩ := hk
  rw [permFrom_iff (pend := [(e8, dsObserve), (e9, dsObserve), (e10, dsObserve), (e11, dsObserve)])
    (by simp), startOf_some, permFrom_iff (pend := []) (by simp), startOf_some] at hk
  obtain ⟨x88, hy0, hy1, hret⟩ := hk
  obtain ⟨k11, hst11, hs0, hs1, hs2, hs3, hs4, hs5, htail⟩ := retRun_iff.mp hret
  have hsc : RunsTo (sumcheck (polyEval [x89, x89, x94] s.squeeze.1) (2 ^ 2 + 1) [])
      s.squeeze.2 [] ([], polyEval [x89, x89, x94] s.squeeze.1) s.squeeze.2 := runsTo_ret _ _
  have hcheck : polyEval [x89, x89, x94] s.squeeze.1 = polyEval [prodE [e0, e1, e2, e3],
      prodE [e4, e5, e6, e7], prodE [e8, e9, e10, e11]] s.squeeze.1 := by
    have := e_add_eq_zero_iff.mp hchk
    simp only [polyEval, prodE, List.foldr, List.foldl, Fs.squeeze, Keccak.challengeOf_cells,
      chCells] at this ⊢
    linear_combination this
  have hstep := gkrStep_run (step := 2) (st := ⟨[x89, x89, x94], []⟩) (s := s) hsc
    (ch0 := [e0, e1, e2, e3]) (ch1 := [e4, e5, e6, e7]) (ch2 := [e8, e9, e10, e11]) rfl rfl rfl
    hcheck
  rw [show s.squeeze.2 = ⟨s.perm, []⟩ from rfl, kids_eq _ _ _ _ rfl rfl rfl] at hstep
  dsimp only [obsPend, List.map] at hstep
  rw [h217, sqE_pow6, ← pow_mul, loadHolds_mul_gen_pow] at hs0 hs1 hs2 hs3 hs4 hs5
  rw [show (16384 : ℕ) = 2 ^ 14 by norm_num, word_two_pow (by norm_num)] at hs1
  refine ⟨_, _, _, x88, hstep, ?_, ⟨⟨k11, hs0, hst11.ptrOf⟩, ?_, by simp, fun i hi => ?_, by simp,
    ?_, hs5⟩, htail⟩
  · rw [List.nil_append]
    exact readsAt_twelve he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11
  · rw [mul_assoc, ← pow_add]
    exact hs1
  · interval_cases i
    · exact (by rw [glVal_eq] at hs2; exact hs2)
    · exact (by rw [glVal_eq] at hs3; exact hs3)
    · exact (by rw [glVal_eq] at hs4; exact hs4)
  · intro k hk
    simp only [List.append_nil, List.length_cons, List.length_nil] at hk
    rw [loadHolds_mul_gen_pow]
    interval_cases k
    · exact hy0
    · exact hy1

/-- **The binary root layer** (an odd depth): from the roots waiting (`s`), `gkrStep 1` to the
slot of `L = 1`. -/
theorem vbg_two {rd : Reader} {s : Fs}
    {fs0 cur x89 x94 x11 x114 x115 x215 x217 gmu zeta stream : E} {rets : List E}
    (h217 : x217 = gen ^ 1)
    (h : VbgTwo rd fs0 cur x89 x94 s.perm x11 x114 x115 x215 x217 gmu zeta stream rets) :
    ∃ (xs : List E) (st : GkrState) (S1 : KeccakState) (x88 : E),
      RunsTo (gkrStep 1 ⟨[x89, x89, x94], []⟩) s xs st ⟨S1, []⟩ ∧
      ReadsAt rd (cur * gen ^ 2) xs ∧
      GkSlot rd x11 1 S1 (cur * gen ^ 2 * gen ^ xs.length) st (x88 * gen ^ 40) (word 8 0) ∧
      VbgTail rd x11 x88 x114 x115 x215 x217 gmu zeta stream rets := by
  unfold VbgTwo at h
  rw [packedFour_iff] at h
  obtain ⟨e0, he0, e1, he1, e2, he2, e3, he3, hk⟩ := h
  rw [permFrom_iff (pend := [(e0, dsObserve), (e1, dsObserve), (e2, dsObserve), (e3, dsObserve)])
    (by simp), startOf_some] at hk
  obtain ⟨e4, he4, l4, k4, -, e5, he5, l5, k5, -, hchk, hk⟩ := hk
  replace hk := ((permFrom_scalarRate (xs := [e4, e5]) (ls := [l4, l5]) rfl (by simp [k4, k5]) _
    _).mp hk).2
  simp only [List.map_cons, List.map_nil] at hk
  rw [permFrom_iff (pend := [(e4, dsObserve), (e5, dsObserve)]) (by simp), startOf_some] at hk
  obtain ⟨x88, hy0, -, hret⟩ := hk
  obtain ⟨k8, hst8, hs0, hs1, hs2, hs3, hs4, hs5, htail⟩ := retRun_iff.mp hret
  have hsc : RunsTo (sumcheck (polyEval [x89, x89, x94] s.squeeze.1) (2 ^ 1 + 1) [])
      s.squeeze.2 [] ([], polyEval [x89, x89, x94] s.squeeze.1) s.squeeze.2 := runsTo_ret _ _
  have hcheck : polyEval [x89, x89, x94] s.squeeze.1 = polyEval [prodE [e0, e1],
      prodE [e2, e3], prodE [e4, e5]] s.squeeze.1 := by
    have := e_add_eq_zero_iff.mp hchk
    simp only [polyEval, prodE, List.foldr, List.foldl, Fs.squeeze, Keccak.challengeOf_cells,
      chCells] at this ⊢
    linear_combination this
  have hstep := gkrStep_run (step := 1) (st := ⟨[x89, x89, x94], []⟩) (s := s)
    hsc (ch0 := [e0, e1]) (ch1 := [e2, e3]) (ch2 := [e4, e5]) rfl rfl rfl hcheck
  -- the children's sponge
  have hsp : (((s.squeeze.2.absorbAll [e0, e1] dsObserve).absorbAll [e2, e3] dsObserve).absorbAll
      [e4, e5] dsObserve) = ⟨(⟨s.perm, [(e0, dsObserve), (e1, dsObserve), (e2, dsObserve),
        (e3, dsObserve)]⟩ : Fs).perm, [(e4, dsObserve), (e5, dsObserve)]⟩ := by
    rw [show s.squeeze.2 = ⟨s.perm, []⟩ from rfl,
      absorbAll_short _ [e0, e1] _ (by simp), absorbAll_short _ [e2, e3] _ (by simp),
      fs_absorbAll_full _ (by simp) [e4, e5] (by simp) (by simp)]
    rfl
  rw [hsp] at hstep
  simp only [Fs.squeezeN, Fs.squeeze, Keccak.challengeOf_cells] at hstep
  rw [sqE_pow6, h217, ← pow_mul, loadHolds_mul_gen_pow] at hs0 hs1 hs2 hs3 hs4 hs5
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, word_two_pow (by norm_num)] at hs1
  refine ⟨_, _, _, x88, hstep, ?_, ⟨⟨k8, hs0, hst8.ptrOf⟩, ?_, by simp, fun i hi => ?_, by simp,
    ?_, hs5⟩, htail⟩
  · intro k hk
    simp only [List.nil_append, List.cons_append, List.length_cons, List.length_nil] at hk ⊢
    rw [loadHolds_mul_gen_pow]
    interval_cases k
    exacts [he0, he1, he2, he3, he4, he5]
  · rw [mul_assoc, ← pow_add]
    exact hs1
  · have hml : ∀ a b y : E, a + y * (a + b) = multilinearEval [a, b] [y] := fun a b y => by
      simp only [multilinearEval, List.foldl, foldPairs, List.headD]
      ring
    interval_cases i
    · exact (by rw [hml] at hs2; exact hs2)
    · exact (by rw [hml] at hs3; exact hs3)
    · exact (by rw [hml] at hs4; exact hs4)
  · intro k hk
    simp only [List.append_nil, List.length_cons, List.length_nil] at hk
    rw [loadHolds_mul_gen_pow]
    interval_cases k
    exact hy0

/-! ## `verify_bus_gkr` -/

/-- **`verify_bus_gkr` is sound**: on a memory of at most `2^32` words, at a depth other than `0`,
from any state the pointer `fs0` names, it runs `gkrPhase` on the words it reads, writes the point
to `zeta` and returns a pointer naming the final state, the cursor past the words and a buffer of the three
values (`GkrOut`). -/
theorem verify_bus_gkr_holds {μ : ℕ} (hμ : μ ≤ 32) (L : MemoryImage μ) (rd : Reader)
    (hrd : rd = L.read) : verify_bus_gkr_SpecP coreProgram rd := by
  intro args rets hne hrel
  obtain ⟨fs0, cur, gmu, zeta, stream, rfl⟩ := vbg_args hrel
  intro S hS
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hne
  rw [vbg_iff] at hrel
  obtain ⟨x12, hrel⟩ := hrel
  obtain ⟨-, x80, x81, h81, h80, x82, h82, -, -, -, -, x89, h89, l89, k89, -, x94, h94, l94, k94, -,
    x100, hinv, hperm⟩ := storesV_iff.mp hrel
  replace hperm := ((permFrom_scalarRate (xs := [x89, x94]) (ls := [l89, l94]) rfl
    (by simp [k89, k94]) _ _).mp hperm).2
  simp only [List.map_cons, List.map_nil] at hperm
  rw [permFrom_iff (pend := [(x89, dsObserve), (x94, dsObserve)]) (by simp)] at hperm
  obtain ⟨ws, hw, x112, -, x114, -, x115, -, hrel⟩ := hperm
  obtain rfl := hw.eq_capOf hS
  rw [perm_congr_capOf (capOf_ofCap_capOf S), vbg_comb_eq] at hrel
  obtain ⟨htabs, x215, h215, x217, h217, x11, -, hfour, htwo⟩ := storesV_iff.mp hrel
  -- the depth
  rw [hrd] at h81 h82
  obtain ⟨depth, hd, rfl⟩ := tb_rc_sound' hμ L (K := 33) (by omega) (by norm_num)
    (by rw [show (4294967296 : ℕ) = 2 ^ 32 by norm_num, word_two_pow (by norm_num),
      gen_pow_eq_ofK]) h81 h80 h82
  have hd0 : depth ≠ 0 := by rintro rfl; exact hne (pow_zero gen)
  -- the tables at the depth
  have hti : ∀ i < 32, (x112, i + 1, vbgGw ((i + 1) % 2)) ∈ vbgTabs x112 x114 x115 ∧
      (x114, i + 1, vbgGw (i / 8)) ∈ vbgTabs x112 x114 x115 ∧
      (x115, i + 1, vbgGw (i / 2 % 4)) ∈ vbgTabs x112 x114 x115 := fun i hi =>
    ⟨List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩,
      List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩,
      List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩⟩
  obtain ⟨m1, m2, m3⟩ := hti (depth - 1) (by omega)
  have l1 := htabs _ m1
  have l2 := htabs _ m2
  have l3 := htabs _ m3
  simp only [Nat.sub_add_cancel (show 1 ≤ depth by omega)] at l1 l2 l3
  rw [vbgGw_eq (by omega)] at l1 l2 l3
  rw [loadHolds_mul_gen_pow, Nat.add_zero] at h215
  obtain rfl := loadHolds_unique h215 l1
  have e217 : x217 = gen ^ (2 - depth % 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, word_two_pow (by norm_num)] at h217
    apply mul_right_cancel₀ (pow_ne_zero (depth % 2) gen_ne_zero)
    rw [← h217, ← pow_add, Nat.sub_add_cancel (by omega)]
  -- the root-most layer
  have hroot : ∃ (xs1 : List E) (st1 : GkrState) (S1 : KeccakState) (x88 : E),
      RunsTo (gkrStep (2 - depth % 2) ⟨[x89, x89, x94], []⟩)
        ((⟨S, []⟩ : Fs).absorbAll [x89, x94] dsObserve) xs1 st1 ⟨S1, []⟩ ∧
      ReadsAt rd (cur * gen ^ 2) xs1 ∧
      GkSlot rd x11 (2 - depth % 2) S1 (cur * gen ^ 2 * gen ^ xs1.length) st1 (x88 * gen ^ 40)
        (word 8 0) ∧
      VbgTail rd x11 x88 x114 x115 (gen ^ (depth % 2)) x217 (gen ^ depth) zeta stream rets := by
    rcases Nat.mod_two_eq_zero_or_one depth with h2 | h2
    · rw [h2] at e217 hfour ⊢
      exact vbg_four e217 (hfour (by rw [pow_zero]; exact e_add_self 1))
    · rw [h2] at e217 htwo ⊢
      refine vbg_two e217 (htwo ?_)
      rw [pow_one]
      intro h0
      have := gen_pow_inj (a := 1) (b := 0) (by omega) (by omega)
        ((pow_one gen).trans ((e_add_eq_zero_iff.mp h0).trans (pow_zero gen).symm))
      omega
  obtain ⟨xs1, st1, S1, x88, hrun1, hrd1, hsl1, htail⟩ := hroot
  obtain ⟨x384, h384, x386, h386, x85, x390, ⟨jj, hjj, hjlt, hls⟩, x397, h397, -, hloop, x411, h411,
    x410, l410a, x412, h412, l410b, x413, h413, l410c, x414, h414, hret⟩ := htail
  rw [loadHolds_mul_gen_pow, Nat.add_zero] at h384 h386
  obtain rfl := loadHolds_unique h384 l2
  obtain rfl := loadHolds_unique h386 l3
  -- the radix-four layers
  rw [← gen_pow_eq_ofK] at hjj
  obtain rfl : depth % 2 = jj := gen_pow_inj (by omega) (by omega) hjj
  have e : ∀ j (hj : j < 2), [glsName 0, glsName 1][j]'(by simpa using hj) = glsName j := by
    intro j hj
    interval_cases j <;> rfl
  rw [e _ hjlt, e217] at hls
  have hB := gls_lyB (o := depth % 2) (n := (depth - 1) / 8) (r := (depth - 1) / 2 % 4) (by omega)
    (by omega) (by omega) hls
  rw [show 4 * ((depth - 1) / 8) + (depth - 1) / 2 % 4 = (depth - 1) / 2 by omega] at hB
  obtain ⟨xs, st, S2, pos, hrun, hrd2, hsl⟩ :=
    ly_chain (sh := depth % 2) (by omega) hB hsl1 ((depth - 1) / 2) le_rfl
  have hrunW : RunsTo (gkrLayers depth ⟨[x89, x89, x94], []⟩)
      ((⟨S, []⟩ : Fs).absorbAll [x89, x94] dsObserve) (xs1 ++ xs) st ⟨S2, []⟩ := by
    rcases Nat.mod_two_eq_zero_or_one depth with h2 | h2
    · rw [h2] at hrun1
      rw [show depth = 2 * ((depth - 1) / 2) + 2 by omega, gkrLayers_even]
      exact hrun1.bind hrun
    · rw [h2] at hrun1
      rw [show depth = 2 * ((depth - 1) / 2) + 1 by omega, gkrLayers_odd]
      exact hrun1.bind hrun
  rw [show 2 * ((depth - 1) / 2) + 2 - depth % 2 = depth by omega] at hsl
  obtain ⟨⟨t, ht, htokS2⟩, hcurS, hvl, hval, hpl, hpt, -⟩ := hsl
  -- the final slot and point row
  have eLast : vbgLast (gen ^ ((depth - 1) / 8)) (gen ^ ((depth - 1) / 2 % 4)) x217 =
      gen ^ (6 * depth) := by
    rw [e217, show ∀ a b c : E, vbgLast a b c = ((a ^ 4 * b) ^ 2 * c) ^ 6 from fun a b c => by
      unfold vbgLast sqE; ring]
    simp only [← pow_mul, ← pow_add]
    congr 1
    omega
  have eRow : x88 * pow40 (sqE (sqE (gen ^ ((depth - 1) / 8))) * gen ^ ((depth - 1) / 2 % 4) * gen) =
      x88 * gen ^ (40 * ((depth - 1) / 2 + 1)) := by
    rw [pow40_eq, show ∀ a b : E, sqE (sqE a) * b * gen = a ^ 4 * b * gen ^ 1 from fun a b => by
      unfold sqE; ring]
    simp only [← pow_mul, ← pow_add]
    congr 2
    omega
  rw [eLast, loadHolds_mul_gen_pow] at h397 h411 h412 h413 h414
  rw [Nat.add_zero] at h414
  obtain rfl := loadHolds_unique h414 ht
  have hne1 : 1 + gen ^ depth ≠ 0 := by
    intro h0
    have := gen_pow_inj (by omega) (by native_decide) ((e_add_eq_zero_iff.mp h0).symm.trans
      (pow_zero gen).symm)
    omega
  have hz := vbg_loop (m := depth) rfl (by omega) (by rw [← eRow]; exact hloop hne1) hpl hpt
  -- the specification's run
  have hcnt : x94 ≠ 0 := by
    rintro rfl
    rw [add_zero, zero_mul] at hinv
    exact zero_ne_one hinv
  have r1 := runsTo_readE ⟨S, []⟩ x89
  have r2 := runsTo_readE ((⟨S, []⟩ : Fs).absorb x89 dsObserve) x94
  have hv : RunsTo (verifyGkrGrandProducts depth) ⟨S, []⟩ ([x89] ++ ([x94] ++ ((xs1 ++ xs) ++ [])))
      (x94, st.point, st.values) ⟨S2, []⟩ :=
    r1.bind (r2.bind (hrunW.bind (runsTo_ret _ _)))
  have hph : RunsTo (gkrPhase depth) ⟨S, []⟩
      ([x89] ++ ([x94] ++ ((xs1 ++ xs) ++ [])) ++ ([] ++ [])) (x94, st.point, st.values) ⟨S2, []⟩ :=
    hv.bind ((tb_runsTo_require hcnt _).bind (runsTo_ret _ _))
  obtain ⟨w0, w1, w2, hw⟩ : ∃ a b c, st.values = [a, b, c] := by
    match h : st.values, hvl with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  rw [hw] at hval
  obtain rfl : x411 = w0 := loadHolds_unique h411 (hval 0 (by norm_num))
  obtain rfl : x412 = w1 := loadHolds_unique h412 (hval 1 (by norm_num))
  obtain rfl : x413 = w2 := loadHolds_unique h413 (hval 2 (by norm_num))
  obtain rfl := loadHolds_unique h397 hcurS
  refine ⟨depth, _, _, S2, x414, x410, rfl, hd, ?_, hph, htokS2, hpl, by rw [hw]; rfl, hz, ?_, ?_⟩
  · simp only [List.append_nil, List.singleton_append]
    rw [tbReadsAt_cons, tbReadsAt_cons, readsAt_append]
    have h94' : LoadHolds rd (cur * gen) 0 x94 := by
      rw [← pow_one gen, loadHolds_mul_gen_pow]
      exact h94
    refine ⟨h89, h94', ?_, ?_⟩
    · rw [show cur * gen * gen = cur * gen ^ 2 by ring]
      exact hrd1
    · rw [show cur * gen * gen * gen ^ xs1.length = cur * gen ^ 2 * gen ^ xs1.length by ring]
      exact hrd2
  · dsimp only
    rw [hw]
    intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    exacts [l410a, l410b, l410c]
  · rw [← hret]
    have hl : ([x89] ++ ([x94] ++ (xs1 ++ xs ++ [])) ++ ([] ++ [])).length =
        2 + xs1.length + xs.length := by
      simp only [List.append_nil, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [hl, pow_add, pow_add, ← mul_assoc, ← mul_assoc]

end
end LeanVM.Guest.B1.Tables
