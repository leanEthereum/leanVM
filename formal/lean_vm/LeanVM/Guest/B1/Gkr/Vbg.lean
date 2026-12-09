/-
  LeanVM.Guest.B1.Gkr.Vbg

  `verify_bus_gkr` is sound: on a table's reader it runs the specification's GKR walk and count
  check (`gkrPhase`) on the words it reads.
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
* `verify_bus_gkr_holds`: on a table's reader of a memory of at most `2^32` words, the function's
  relation implies `GkrOut`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The condition -/

/-- `verify_bus_gkr`'s body before its return. -/
noncomputable def vbgPre : List Stmt := (fn% «verify_bus_gkr»).body.dropLast

/-- Stores of words: `x·g^k` holds `w` for each `(x, k, w)`, then `P`. -/
def StoresV (rd : Reader) : List (E × ℕ × E) → Prop → Prop
  | [], P => P
  | (x, k, w) :: r, P => LoadHolds rd.read x k w ∧ StoresV rd r P

theorem storesV_iff {rd : Reader} : ∀ {l : List (E × ℕ × E)} {P : Prop},
    StoresV rd l P ↔ (∀ e ∈ l, LoadHolds rd.read e.1 e.2.1 e.2.2) ∧ P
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
  | 2, _ => exact B1.word_two_pow (a := 2) (by norm_num)
  | 3, _ => exact B1.word_two_pow (a := 3) (by norm_num)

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
def VbgTail (rd : Reader) (x11 x88 x114 x115 x215 x217 gmu zeta tabs stream : E) (rets : List E) :
    Prop :=
  ∃ x384, LoadHolds rd.read (x114 * gmu) 0 x384 ∧ ∃ x386, LoadHolds rd.read (x115 * gmu) 0 x386 ∧
  ∃ x85 x390, (∃ j, x215 = ofK (addressOfIndex j) ∧ ∃ (_ : j < 2),
    coreProgram.Rel rd [glsName 0, glsName 1][j] [x11, x85, x88, x384, x386, x217, gmu, tabs, stream]
      [x390]) ∧
  ∃ x397, LoadHolds rd.read (x11 * vbgLast x384 x386 x217) 1 x397 ∧ IsInK (1 + gmu) ∧
  (1 + gmu ≠ 0 → coreProgram.Rel rd vbgLoopName
    [1, gmu, zeta, x88 * pow40 (sqE (sqE x384) * x386 * gen)] []) ∧
  ∃ x411, LoadHolds rd.read (x11 * vbgLast x384 x386 x217) 2 x411 ∧
  ∃ x410, LoadHolds rd.read x410 0 x411 ∧
  ∃ x412, LoadHolds rd.read (x11 * vbgLast x384 x386 x217) 3 x412 ∧ LoadHolds rd.read x410 1 x412 ∧
  ∃ x413, LoadHolds rd.read (x11 * vbgLast x384 x386 x217) 4 x413 ∧ LoadHolds rd.read x410 2 x413 ∧
  ∃ x414, LoadHolds rd.read (x11 * vbgLast x384 x386 x217) 0 x414 ∧ [x414, x397, x410] = rets

/-- The radix-four root layer (an even depth), then the rest. -/
def VbgFour (rd : Reader) (cur x89 x94 x105 x107 x11 x114 x115 x215 x217 gmu zeta tabs stream : E)
    (rets : List E) : Prop :=
  ∃ x224, LoadHolds rd.read cur 2 x224 ∧ ∃ x228, LoadHolds rd.read cur 3 x228 ∧
  ∃ x232, LoadHolds rd.read cur 4 x232 ∧ ∃ x236, LoadHolds rd.read cur 5 x236 ∧ 3 ≤ 3 ∧
  ∃ x240 x241 x242,
    PermV rd [x224, word 0 1, x228, word 0 1, x232, word 0 1, x236, word 0 1, 0] x107 x240 x241 x242 ∧
  ∃ x243, LoadHolds rd.read cur 6 x243 ∧ ∃ x247, LoadHolds rd.read cur 7 x247 ∧
  ∃ x251, LoadHolds rd.read cur 8 x251 ∧ ∃ x255, LoadHolds rd.read cur 9 x255 ∧ 3 ≤ 3 ∧
  ∃ x259 x260 x261,
    PermV rd [x243, word 0 1, x247, word 0 1, x251, word 0 1, x255, word 0 1, 0] x242 x259 x260 x261 ∧
  ∃ x262, LoadHolds rd.read cur 10 x262 ∧ ∃ x266, LoadHolds rd.read cur 11 x266 ∧
  ∃ x270, LoadHolds rd.read cur 12 x270 ∧ ∃ x274, LoadHolds rd.read cur 13 x274 ∧
  x89 + x105 * (x89 + x105 * x94) + (x224 * x228 * x232 * x236 + x105 * (x243 * x247 * x251 * x255 +
    x105 * (x262 * x266 * x270 * x274 + x105 * 0))) = 0 ∧ 3 ≤ 3 ∧
  ∃ x294 x295 x296,
    PermV rd [x262, word 0 1, x266, word 0 1, x270, word 0 1, x274, word 0 1, 0] x261 x294 x295 x296 ∧
  3 ≤ 3 ∧ ∃ x297 x298 x299, PermV rd [0, 0, 0, 0, 0, 0, 0, 0, 0] x296 x297 x298 x299 ∧
  ∃ x88, LoadHolds rd.read x88 40 x294 ∧ LoadHolds rd.read x88 41 x297 ∧
  LoadHolds rd.read (x11 * sqE (sqE x217 * x217)) 0 x299 ∧
  LoadHolds rd.read (x11 * sqE (sqE x217 * x217)) 1 (cur * word 16384 0) ∧
  LoadHolds rd.read (x11 * sqE (sqE x217 * x217)) 2 (glVal x224 x228 x232 x236 x294 x297) ∧
  LoadHolds rd.read (x11 * sqE (sqE x217 * x217)) 3 (glVal x243 x247 x251 x255 x294 x297) ∧
  LoadHolds rd.read (x11 * sqE (sqE x217 * x217)) 4 (glVal x262 x266 x270 x274 x294 x297) ∧
  LoadHolds rd.read (x11 * sqE (sqE x217 * x217)) 5 (word 8 0) ∧
  VbgTail rd x11 x88 x114 x115 x215 x217 gmu zeta tabs stream rets

/-- The binary root layer (an odd depth), then the rest. -/
def VbgTwo (rd : Reader) (cur x89 x94 x105 x107 x11 x114 x115 x215 x217 gmu zeta tabs stream : E)
    (rets : List E) : Prop :=
  ∃ x330, LoadHolds rd.read cur 2 x330 ∧ ∃ x334, LoadHolds rd.read cur 3 x334 ∧
  ∃ x338, LoadHolds rd.read cur 4 x338 ∧ ∃ x342, LoadHolds rd.read cur 5 x342 ∧ 3 ≤ 3 ∧
  ∃ x346 x347 x348,
    PermV rd [x330, word 0 1, x334, word 0 1, x338, word 0 1, x342, word 0 1, 0] x107 x346 x347 x348 ∧
  ∃ x349, LoadHolds rd.read cur 6 x349 ∧ ∃ x353, LoadHolds rd.read cur 7 x353 ∧
  x89 + x105 * (x89 + x105 * x94) + (x330 * x334 + x105 * (x338 * x342 + x105 * (x349 * x353 +
    x105 * 0))) = 0 ∧ 3 ≤ 3 ∧
  ∃ x367 x368 x369, PermV rd [x349, word 0 1, x353, word 0 1, 0, 0, 0, 0, 0] x348 x367 x368 x369 ∧
  ∃ x88, LoadHolds rd.read x88 40 x367 ∧ LoadHolds rd.read x88 41 0 ∧
  LoadHolds rd.read (x11 * sqE (sqE x217 * x217)) 0 x369 ∧
  LoadHolds rd.read (x11 * sqE (sqE x217 * x217)) 1 (cur * word 256 0) ∧
  LoadHolds rd.read (x11 * sqE (sqE x217 * x217)) 2 (x330 + x367 * (x330 + x334)) ∧
  LoadHolds rd.read (x11 * sqE (sqE x217 * x217)) 3 (x338 + x367 * (x338 + x342)) ∧
  LoadHolds rd.read (x11 * sqE (sqE x217 * x217)) 4 (x349 + x367 * (x349 + x353)) ∧
  LoadHolds rd.read (x11 * sqE (sqE x217 * x217)) 5 (word 8 0) ∧
  VbgTail rd x11 x88 x114 x115 x215 x217 gmu zeta tabs stream rets

/-- **`verify_bus_gkr`'s condition**, as `vc` computes it. -/
def VbgV (rd : Reader) (fs0 cur gmu zeta tabs stream : E) (rets : List E) : Prop :=
  ∃ x12, StoresV rd (vbgSizeStores x12) (
  ∃ x80 x81, LoadHolds rd.read gmu 0 x81 ∧ word 4294967296 0 = gmu * x80 ∧
  ∃ x82, LoadHolds rd.read x80 0 x82 ∧
  ∃ x84, LoadHolds rd.read (x12 * gmu) 0 x84 ∧ ∃ x87, LoadHolds rd.read (x12 * gmu) 33 x87 ∧
  ∃ x89, LoadHolds rd.read cur 0 x89 ∧ ∃ x94, LoadHolds rd.read cur 1 x94 ∧
  ∃ x100, (x94 + 0) * x100 = 1 ∧ 3 ≤ 3 ∧
  ∃ x105 x106 x107, PermV rd [x89, word 0 1, x94, word 0 1, 0, 0, 0, 0, 0] fs0 x105 x106 x107 ∧
  ∃ x112, LoadHolds rd.read x112 0 1 ∧ ∃ x114, LoadHolds rd.read x114 0 1 ∧
  ∃ x115, LoadHolds rd.read x115 0 1 ∧ StoresV rd (vbgTabs x112 x114 x115) (
  ∃ x215, LoadHolds rd.read (x112 * gmu) 0 x215 ∧ ∃ x217, word 4 0 = x217 * x215 ∧
  ∃ x11, IsInK (x215 + 1) ∧
  (x215 + 1 = 0 → VbgFour rd cur x89 x94 x105 x107 x11 x114 x115 x215 x217 gmu zeta tabs stream rets) ∧
  (x215 + 1 ≠ 0 → VbgTwo rd cur x89 x94 x105 x107 x11 x114 x115 x215 x217 gmu zeta tabs stream rets)))

theorem vbg_iff (rd : Reader) (fs0 cur gmu zeta tabs stream : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «verify_bus_gkr» [fs0, cur, gmu, zeta, tabs, stream] rets ↔
      VbgV rd fs0 cur gmu zeta tabs stream rets := by
  rw [B1.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «verify_bus_gkr») (f := fn% «verify_bus_gkr»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

theorem vbg_params_length : (fn% «verify_bus_gkr»).params.length = 6 := by kernel_rfl

/-- `verify_bus_gkr` takes six words. -/
theorem vbg_args {rd : Reader} {args rets : List E}
    (h : coreProgram.Rel rd fn_idx% «verify_bus_gkr» args rets) :
    ∃ fs0 cur gmu zeta tabs stream, args = [fs0, cur, gmu, zeta, tabs, stream] := by
  rw [B1.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «verify_bus_gkr») (f := fn% «verify_bus_gkr»)
    (by kernel_rfl) (by kernel_rfl))] at h
  obtain ⟨σ, hp, -⟩ := h
  have hl : args.length = 6 := by rw [← hp, List.length_map, vbg_params_length]
  match args, hl with
  | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, rfl⟩

/-! ## The point's copy (`verify_bus_gkr_loop0`) -/

theorem vbgLoop_iff (rd : Reader) (d : ℕ) (x N zeta row : E) :
    coreProgram.relN rd (d + 1) vbgLoopName [x, N, zeta, row] [] ↔
      ∃ w, LoadHolds rd.read (row * x) 0 w ∧ LoadHolds rd.read (zeta * x) 0 w ∧
        IsInK (x * gen + N) ∧
        (x * gen + N ≠ 0 → coreProgram.relN rd d vbgLoopName [x * gen, N, zeta, row] []) ∧ True := by
  rw [B1.relN_succ_iff_fnSem (coreProgram_find?_nth (j := idx% «verify_bus_gkr_loop0») (f := fn% «verify_bus_gkr_loop0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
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
    · rw [tbReadsAt_append]
      exact ⟨hrd, hrd'⟩
    · rw [show 2 * (n + 1) + 2 - sh = 2 * n + 2 - sh + 2 by omega, List.length_append, pow_add,
        ← mul_assoc]
      exact hslot'

/-! ## The root-most layer -/

/-- The combiner: from the token naming `S`, the two roots absorbed, then a squeeze. -/
theorem vbg_comb {rd : Reader} (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {S : KeccakState}
    {fs0 x89 x94 x105 x106 x107 : E} (htok : rd.TokenOf fs0 S)
    (hp0 : PermV rd [x89, word 0 1, x94, word 0 1, 0, 0, 0, 0, 0] fs0 x105 x106 x107) :
    x105 = ((⟨S, []⟩ : Fs).absorbAll [x89, x94] dsObserve).squeeze.1 ∧
      rd.TokenOf x107 ((⟨S, []⟩ : Fs).absorbAll [x89, x94] dsObserve).squeeze.2.state := by
  have hp : PermR rd fs0 (obsMsgs [x89, x94] dsObserve) x105 x106 x107 := (permV_iff rfl _ _ _ _).mp hp0
  obtain ⟨h1, h2, -⟩ := PermR.absorbSqueeze hf hrows (by simp) hp htok
  exact ⟨h1, h2⟩

/-- **The radix-four root layer** (an even depth): from the roots waiting, `gkrStep 2` to the slot
of `L = 2`. -/
theorem vbg_four {rd : Reader} (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {S : KeccakState}
    {fs0 cur x89 x94 x105 x106 x107 x11 x114 x115 x215 x217 gmu zeta tabs stream : E}
    {rets : List E} (htok : rd.TokenOf fs0 S)
    (hp0 : PermV rd [x89, word 0 1, x94, word 0 1, 0, 0, 0, 0, 0] fs0 x105 x106 x107)
    (h217 : x217 = gen ^ 2)
    (h : VbgFour rd cur x89 x94 x105 x107 x11 x114 x115 x215 x217 gmu zeta tabs stream rets) :
    ∃ (xs : List E) (st : GkrState) (S1 : KeccakState) (x88 : E),
      RunsTo (gkrStep 2 false ⟨[x89, x89, x94], []⟩)
        ((⟨S, []⟩ : Fs).absorbAll [x89, x94] dsObserve) xs st ⟨S1, []⟩ ∧
      ReadsAt rd (cur * gen ^ 2) xs ∧
      GkSlot rd x11 2 S1 (cur * gen ^ 2 * gen ^ xs.length) st (x88 * gen ^ 40) (word 8 0) ∧
      VbgTail rd x11 x88 x114 x115 x215 x217 gmu zeta tabs stream rets := by
  obtain ⟨e0, he0, e1, he1, e2, he2, e3, he3, -, k0, k1, k2, pk0, e4, he4, e5, he5, e6, he6, e7,
    he7, -, k3, k4, k5, pk1, e8, he8, e9, he9, e10, he10, e11, he11, hchk, -, y0, k7, k8, pk2, -,
    y1, k10, k11, pk3, x88, hy0, hy1, hs0, hs1, hs2, hs3, hs4, hs5, htail⟩ := h
  rw [permV_gk] at pk0 pk1 pk2
  rw [permV_iff rfl] at pk3
  obtain ⟨hlam, htok1⟩ := vbg_comb hf hrows htok hp0
  set s := (⟨S, []⟩ : Fs).absorbAll [x89, x94] dsObserve with hsdef
  have hsc : RunsTo (sumcheck (polyEval [x89, x89, x94] s.squeeze.1) (2 ^ 2 + 1) [])
      s.squeeze.2 [] ([], polyEval [x89, x89, x94] s.squeeze.1) s.squeeze.2 := runsTo_ret _ _
  have hcheck : polyEval [x89, x89, x94] s.squeeze.1 = polyEval [prodE [e0, e1, e2, e3],
      prodE [e4, e5, e6, e7], prodE [e8, e9, e10, e11]] s.squeeze.1 := by
    have := e_add_eq_zero_iff.mp hchk
    rw [← hlam]
    simp only [polyEval, prodE, List.foldr, List.foldl] at this ⊢
    linear_combination this
  have hstep := gkrStep_run (step := 2) le_rfl false (st := ⟨[x89, x89, x94], []⟩) (s := s) hsc
    (ch0 := [e0, e1, e2, e3]) (ch1 := [e4, e5, e6, e7]) (ch2 := [e8, e9, e10, e11]) rfl rfl rfl
    hcheck
  obtain ⟨hky, htokF⟩ := kids_sound hf hrows htok1 rfl rfl rfl pk0 pk1 pk2 pk3
  rw [show s.squeeze.2 = ⟨s.squeeze.2.state, []⟩ from rfl, hky] at hstep
  dsimp only at hstep
  rw [h217, sqE_pow6, ← pow_mul, loadHolds_mul_gen_pow] at hs0 hs1 hs2 hs3 hs4 hs5
  rw [show (16384 : ℕ) = 2 ^ 14 by norm_num, B1.word_two_pow (by norm_num)] at hs1
  refine ⟨_, _, _, x88, hstep, ?_, ⟨⟨k11, hs0, htokF⟩, ?_, by simp, fun i hi => ?_, by simp,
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

/-- **The binary root layer** (an odd depth): from the roots waiting, `gkrStep 1` to the slot of
`L = 1`. -/
theorem vbg_two {rd : Reader} (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {S : KeccakState}
    {fs0 cur x89 x94 x105 x106 x107 x11 x114 x115 x215 x217 gmu zeta tabs stream : E}
    {rets : List E} (htok : rd.TokenOf fs0 S)
    (hp0 : PermV rd [x89, word 0 1, x94, word 0 1, 0, 0, 0, 0, 0] fs0 x105 x106 x107)
    (h217 : x217 = gen ^ 1)
    (h : VbgTwo rd cur x89 x94 x105 x107 x11 x114 x115 x215 x217 gmu zeta tabs stream rets) :
    ∃ (xs : List E) (st : GkrState) (S1 : KeccakState) (x88 : E),
      RunsTo (gkrStep 1 false ⟨[x89, x89, x94], []⟩)
        ((⟨S, []⟩ : Fs).absorbAll [x89, x94] dsObserve) xs st ⟨S1, []⟩ ∧
      ReadsAt rd (cur * gen ^ 2) xs ∧
      GkSlot rd x11 1 S1 (cur * gen ^ 2 * gen ^ xs.length) st (x88 * gen ^ 40) (word 8 0) ∧
      VbgTail rd x11 x88 x114 x115 x215 x217 gmu zeta tabs stream rets := by
  obtain ⟨e0, he0, e1, he1, e2, he2, e3, he3, -, k0, k1, k2, pk0, e4, he4, e5, he5, hchk, -, y0,
    k7, k8, pk1, x88, hy0, -, hs0, hs1, hs2, hs3, hs4, hs5, htail⟩ := h
  rw [permV_gk] at pk0
  have pk1' : PermR rd k2 (obsMsgs [e4, e5] dsObserve) y0 k7 k8 := (permV_iff rfl _ _ _ _).mp pk1
  obtain ⟨hlam, htok1⟩ := vbg_comb hf hrows htok hp0
  set s := (⟨S, []⟩ : Fs).absorbAll [x89, x94] dsObserve with hsdef
  have hsc : RunsTo (sumcheck (polyEval [x89, x89, x94] s.squeeze.1) (2 ^ 1 + 1) [])
      s.squeeze.2 [] ([], polyEval [x89, x89, x94] s.squeeze.1) s.squeeze.2 := runsTo_ret _ _
  have hcheck : polyEval [x89, x89, x94] s.squeeze.1 = polyEval [prodE [e0, e1],
      prodE [e2, e3], prodE [e4, e5]] s.squeeze.1 := by
    have := e_add_eq_zero_iff.mp hchk
    rw [← hlam]
    simp only [polyEval, prodE, List.foldr, List.foldl] at this ⊢
    linear_combination this
  have hstep := gkrStep_run (step := 1) (by norm_num) false (st := ⟨[x89, x89, x94], []⟩) (s := s)
    hsc (ch0 := [e0, e1]) (ch1 := [e2, e3]) (ch2 := [e4, e5]) rfl rfl rfl hcheck
  -- the children's sponge
  rw [obsMsgs_eq _ _ (by simp)] at pk0 pk1'
  obtain ⟨-, -, t2⟩ := PermR.sound (s := ⟨s.squeeze.2.state, [e0, e1, e2, e3].map (·, dsObserve)⟩)
    hf hrows (by simp) pk0 htok1
  obtain ⟨c8, -, t8⟩ := PermR.sound (s := ⟨(⟨s.squeeze.2.state, [e0, e1, e2, e3].map (·, dsObserve)⟩ :
    Fs).perm, [e4, e5].map (·, dsObserve)⟩) hf hrows (by simp) pk1' t2
  have hsp : (((s.squeeze.2.absorbAll [e0, e1] dsObserve).absorbAll [e2, e3] dsObserve).absorbAll
      [e4, e5] dsObserve) = ⟨(⟨s.squeeze.2.state, [e0, e1, e2, e3].map (·, dsObserve)⟩ : Fs).perm,
        [e4, e5].map (·, dsObserve)⟩ := by
    rw [show s.squeeze.2 = ⟨s.squeeze.2.state, []⟩ from rfl,
      absorbAll_short _ [e0, e1] _ (by simp), absorbAll_short _ [e2, e3] _ (by simp),
      fs_absorbAll_full _ (by simp) [e4, e5] (by simp) (by simp)]
    rfl
  have hsq : Fs.squeezeN 1 ⟨(⟨s.squeeze.2.state, [e0, e1, e2, e3].map (·, dsObserve)⟩ : Fs).perm,
      [e4, e5].map (·, dsObserve)⟩ = ([y0], ⟨(⟨(⟨s.squeeze.2.state, [e0, e1, e2, e3].map
        (·, dsObserve)⟩ : Fs).perm, [e4, e5].map (·, dsObserve)⟩ : Fs).perm, []⟩) := by
    rw [c8]; rfl
  rw [hsp, hsq] at hstep
  dsimp only at hstep
  rw [sqE_pow6, h217, ← pow_mul, loadHolds_mul_gen_pow] at hs0 hs1 hs2 hs3 hs4 hs5
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, B1.word_two_pow (by norm_num)] at hs1
  refine ⟨_, _, _, x88, hstep, ?_, ⟨⟨k8, hs0, t8⟩, ?_, by simp, fun i hi => ?_, by simp,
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

/-- **`verify_bus_gkr` is sound**: on a table's reader of a memory of at most `2^32` words, at a
depth other than `0`, it runs `gkrPhase` on the words it reads, writes the point to `zeta` and
returns the token of the final state, the cursor past the words and a buffer of the three
values (`GkrOut`). -/
theorem verify_bus_gkr_holds {μ : ℕ} (hμ : μ ≤ 32) (L : MemoryImage μ) (rd : Reader)
    (hrd : rd.read = L.read) : verify_bus_gkr_SpecP coreProgram rd := by
  intro args rets hne hrel
  obtain ⟨fs0, cur, gmu, zeta, tabs, stream, rfl⟩ := vbg_args hrel
  intro hf hrows S htok
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hne
  rw [vbg_iff] at hrel
  obtain ⟨x12, hrel⟩ := hrel
  obtain ⟨-, x80, x81, h81, h80, x82, h82, -, -, -, -, x89, h89, x94, h94, x100, hinv, -, x105,
    x106, x107, hp0, x112, -, x114, -, x115, -, hrel⟩ := storesV_iff.mp hrel
  obtain ⟨htabs, x215, h215, x217, h217, x11, -, hfour, htwo⟩ := storesV_iff.mp hrel
  -- the depth
  rw [hrd] at h81 h82
  obtain ⟨depth, hd, rfl⟩ := tb_rc_sound' hμ L (K := 33) (by omega) (by norm_num)
    (by rw [show (4294967296 : ℕ) = 2 ^ 32 by norm_num, B1.word_two_pow (by norm_num),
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
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, B1.word_two_pow (by norm_num)] at h217
    apply mul_right_cancel₀ (pow_ne_zero (depth % 2) gen_ne_zero)
    rw [← h217, ← pow_add, Nat.sub_add_cancel (by omega)]
  -- the root-most layer
  have hroot : ∃ (xs1 : List E) (st1 : GkrState) (S1 : KeccakState) (x88 : E),
      RunsTo (gkrStep (2 - depth % 2) false ⟨[x89, x89, x94], []⟩)
        ((⟨S, []⟩ : Fs).absorbAll [x89, x94] dsObserve) xs1 st1 ⟨S1, []⟩ ∧
      ReadsAt rd (cur * gen ^ 2) xs1 ∧
      GkSlot rd x11 (2 - depth % 2) S1 (cur * gen ^ 2 * gen ^ xs1.length) st1 (x88 * gen ^ 40)
        (word 8 0) ∧
      VbgTail rd x11 x88 x114 x115 (gen ^ (depth % 2)) x217 (gen ^ depth) zeta tabs stream rets := by
    rcases Nat.mod_two_eq_zero_or_one depth with h2 | h2
    · rw [h2] at e217 hfour ⊢
      exact vbg_four hf hrows htok hp0 e217 (hfour (by rw [pow_zero]; exact e_add_self 1))
    · rw [h2] at e217 htwo ⊢
      refine vbg_two hf hrows htok hp0 e217 (htwo ?_)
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
    (by omega) (by omega) hf hrows hls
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
    have := gen_pow_inj (by omega) (by decide) ((e_add_eq_zero_iff.mp h0).symm.trans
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
    rw [tbReadsAt_cons, tbReadsAt_cons, tbReadsAt_append]
    have h94' : LoadHolds rd.read (cur * gen) 0 x94 := by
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
