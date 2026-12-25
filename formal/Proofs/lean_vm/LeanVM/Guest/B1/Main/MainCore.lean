/-
  LeanVM.Guest.B1.Main.MainCore

  `main`'s honest valuation: its body evaluated on the honest hints, `HeapBuf`s and calls' returns
  (`mOrc`), and what holds of it on a memory holding `main`'s honest words.
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
public import LeanVM.Guest.B1.Main.MainCChk
public import LeanVM.Guest.B1.Sig.InterfaceP
public import LeanVM.Guest.B1.Digest.ClaimSpecs
import LeanVM.Core.Value.Bits

/-!
# `main`'s honest valuation

`MainIn`: what `main`'s oracle supplies (the counts of `meta`, the IV, the exponent table's
pointer, its `HeapBuf`s, the digests its callees return, the picked DA slot, the leaf's deferred
value); `mσ rd m` is `mFlatE` evaluated on it (`Fwd.ev`). `main_core`: on a memory defined below
`M` words (the range checks, `assert_gpow`) holding `main`'s stored and read words (`MainMem`: the
first and last running counts, the own and the published DA digests, the leaf's deferred claim,
the header), for counts within their bounds (`MainBounds`), every atom of the executed blocks
holds and the words `main` passes to its callees are the honest ones (`MVals`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Fwd

@[expose] public section

/-! ## The oracle -/

/-- **What `main`'s oracle supplies.** -/
structure MainIn where
  nlx : ℕ
  nxd : ℕ
  nrx : ℕ
  nls : ℕ
  nsd : ℕ
  nrs : ℕ
  nc : ℕ
  nd : ℕ
  pick : ℕ
  iv : Digest256
  et : E
  a77 : E
  a80 : E
  aDa : E
  a394 : E
  a400 : E
  a406 : E
  a409 : E
  a417 : E
  xd : Digest256
  sd : Digest256
  sdg : Digest256
  daR : List E
  dap : Digest256
  leaf : E

/-- The window table, `exponent_tables`' pointer times `g^(2^20)`, recomputed at each use. -/
def MainIn.tabsW (m : MainIn) : E := m.et * word 133823759239872512 0

/-- The counts of `meta`. -/
def MainIn.cnt (m : MainIn) : List ℕ := [m.nlx, m.nxd, m.nrx, m.nls, m.nsd, m.nrs, m.nc, m.nd]

/-- The slots of both regions. -/
def MainIn.total (m : MainIn) : ℕ := m.nlx + m.nxd + (m.nls + m.nsd)

/-- The offset of the last slot of a region of `n`, `g^(SLOT_CELLS·n) / g^SLOT_CELLS`. -/
noncomputable def lastG (n : ℕ) : E := gen ^ (slotCells * n) * (gen ^ slotCells)⁻¹

theorem lastG_eq {n : ℕ} (hn : 1 ≤ n) : lastG n = gen ^ (slotCells * (n - 1)) := by
  rw [lastG, show slotCells * n = slotCells * (n - 1) + slotCells by simp only [slotCells]; omega, pow_add,
    mul_inv_cancel_right₀ (pow_ne_zero _ gen_ne_zero)]

/-- `main_loop4`'s arguments, its counter `x` first: the children's count, the running
counts, each claim table and its slots, the deferred claims, the DA digests, the IV's halves and the statements' digests. -/
def MainIn.l5Args (m : MainIn) (x : E) : List E :=
  [x, gen ^ m.nc, m.a409, m.a77, gen ^ (m.nlx + m.nxd), m.a80, gen ^ (m.nls + m.nsd), m.a406, m.aDa, (digestHalves m.iv).1, (digestHalves m.iv).2, m.a394]

/-- `main_loop5`'s arguments, its counter `x` first: the children's count, the statements' digests,
the IV's halves, the window tables and the fresh claims. -/
def MainIn.l6Args (m : MainIn) (x : E) : List E :=
  [x, gen ^ m.nc, m.a394, (digestHalves m.iv).1, (digestHalves m.iv).2, m.et, m.a400]

/-- The cells the direct DA check hashes, of `da_verify`'s returns `[root_0, root_1, z]`: the root's
two cells, `z`'s low limbs, its top limb. -/
def daPre (r : List E) : List E :=
  [r.getD 0 0, r.getD 1 0, E.ofLimbs ((r.getD 2 0).limb 0) ((r.getD 2 0).limb 1) 0, ofK ((r.getD 2 0).limb 2)]

/-- The own DA digest's cells: the checked claim's digest, or zeros. -/
noncomputable def MainIn.ownDa (m : MainIn) : List E :=
  if m.nd = 1 then digestCells (keccak256 (cellsBytes (daPre m.daR))) else [0, 0]

/-- **`main`'s oracle**: hints, `HeapBuf`s, calls' returns. -/
noncomputable def mOrc (m : MainIn) (j : ℕ) : E :=
  if j < 8 then gen ^ m.cnt.getD j 0
  else if j = (val% «main» "fiat_shamir_iv[0]") then (digestHalves m.iv).1
  else if j = (val% «main» "fiat_shamir_iv[1]") then (digestHalves m.iv).2
  else if j = (val% «main» "g_squares") then m.et
  else if j = (val% «main» "lx_table") then m.a77 else if j = (val% «main» "lean_sphincs_table") then m.a80
  else if j = (val% «main» "xd_0") then (digestHalves m.xd).1 else if j = (val% «main» "xd_1") then (digestHalves m.xd).2
  else if j = (val% «main» "sd_0") then (digestHalves m.sd).1 else if j = (val% «main» "sd_1") then (digestHalves m.sd).2
  else if j = (val% «main» "da_digests") then m.aDa
  else if (val% «main» "root_0") ≤ j ∧ j < (val% «main» "s47.t.s1.i0:top_limb.s1#0") then m.daR.getD (j - (val% «main» "root_0")) 0
  else if j = (val% «main» "child_pi") then m.a394 else if j = (val% «main» "child_fresh") then m.a400 else if j = (val% «main» "child_carried") then m.a406
  else if j = (val% «main» "written") then m.a409 else if j = (val% «main» "da_pick") then gen ^ m.pick else if j = (val% «main» "defer_stmt") then m.a417
  else if j = (val% «main» "leaf_value") then m.leaf
  else if j = (val% «main» "own_0") then (digestHalves m.sdg).1 else if j = (val% «main» "own_1") then (digestHalves m.sdg).2
  else 0

/-- **`main`'s honest valuation.** -/
noncomputable def mσ (rd : Reader) (m : MainIn) : Val := B1.Val.ofArgs (ev rd (mOrc m) [] mFlatE)

/-- The counts' bounds (`assert_gpow`'s, below the `M` words the memory defines, and the range
checks'), the picked DA slot, the checked claim's cells, its root's cells' zero top limbs. -/
structure MainBounds (M : ℕ) (m : MainIn) : Prop where
  lx : m.nlx < M
  xd : m.nxd < M
  rx : m.nrx < M
  ls : m.nls < M
  sd : m.nsd < M
  rs : m.nrs < M
  nc : m.nc ≤ 32
  nd : m.nd ≤ 1
  total : m.total < M
  pick : m.pick ≤ m.nc
  pickD : m.nd = 1 → m.pick = m.nc
  daR : m.nd = 1 → m.daR.length = 3
  daTop : (m.daR.getD 0 0).limb 2 = 0 ∧ (m.daR.getD 1 0).limb 2 = 0

/-- **The words `main` stores or reads in its buffers and its header.** -/
structure MainMem (rd : Reader) (m : MainIn) : Prop where
  w0 : LoadHolds rd m.a409 0 (markE * gen ^ (m.nrx + m.nrs))
  wN : LoadHolds rd (m.a409 * gen ^ m.nc) 0 (markE * gen ^ m.total)
  own : ReadsAt rd (m.aDa * gen ^ (2 * m.nc)) m.ownDa
  dap : ReadsAt rd (m.aDa * gen ^ (2 * m.pick)) (digestCells m.dap)
  leaf : m.nc = 0 → ReadsAt rd m.a417 (List.replicate 23 0 ++ [m.leaf])
  h0 : LoadHolds rd 1 0 (digestHalves m.sdg).1
  h1 : LoadHolds rd gen 0 (digestHalves m.sdg).2

/-- The oracle's values, as `MVals.orc` lists them. -/
def mOrcIdx : List ℕ := (List.range 8).map ((val% «main» "meta[0]") + ·) ++
  [(val% «main» "fiat_shamir_iv[0]"), (val% «main» "fiat_shamir_iv[1]"), (val% «main» "g_squares"),
  (val% «main» "lx_table"), (val% «main» "lean_sphincs_table"), (val% «main» "xd_0"), (val% «main» "xd_1"),
  (val% «main» "sd_0"), (val% «main» "sd_1"), (val% «main» "da_digests"),
  (val% «main» "root_0"), (val% «main» "root_1"), (val% «main» "z"), (val% «main» "child_pi"), (val% «main» "child_fresh"), (val% «main» "child_carried"), (val% «main» "written"), (val% «main» "da_pick"), (val% «main» "defer_stmt"), (val% «main» "leaf_value"), (val% «main» "own_0"), (val% «main» "own_1")]

/-- **What holds of `main`'s honest valuation.** -/
structure MVals (rd : Reader) (σ : Val) (m : MainIn) : Prop where
  pre : ∀ a ∈ atomsIn mPre, a.Holds rd σ
  mid : ∀ a ∈ atomsIn mMid, a.Holds rd σ
  post : ∀ a ∈ atomsIn mPost, a.Holds rd σ
  da : m.nd = 1 → ∀ a ∈ atomsIn mDa, a.Holds rd σ
  daZ : m.nd ≠ 1 → ∀ a ∈ atomsIn mDaZ, a.Holds rd σ
  leaf : m.nc = 0 → ∀ a ∈ atomsIn mLeaf, a.Holds rd σ
  agg : ∀ a ∈ atomsIn mAgg, a.Holds rd σ
  orc : ∀ j ∈ mOrcIdx, σ (.n j) = mOrc m j
  v40 : σ (.n (val% «main» "lx_slots_g")) = gen ^ (m.nlx + m.nxd)
  v41 : σ (.n (val% «main» "lean_sphincs_slots_g")) = gen ^ (m.nls + m.nsd)
  v42 : σ (.n (val% «main» "n_total_g")) = gen ^ m.total
  v51 : σ (.n (val% «main» "lx_table_size")) = gen ^ (slotCells * (m.nlx + m.nxd))
  v54 : σ (.n (val% «main» "lean_sphincs_table_size")) = gen ^ (slotCells * (m.nls + m.nsd))
  g61 : σ (.n (val% «main» "s38#1")) = 1 + gen ^ m.nxd
  g62 : σ (.n (val% «main» "s38#2")) = 1
  g64 : σ (.n (val% «main» "s39#1")) = 1 + gen ^ m.nsd
  g65 : σ (.n (val% «main» "s39#2")) = 1
  vLx : σ (.n (val% «main» "lx_last_g")) = lastG (m.nlx + m.nxd)
  vLs : σ (.n (val% «main» "lean_sphincs_last_g")) = lastG (m.nls + m.nsd)
  vMk : σ (.n (val% «main» "sp_marks")) = markE * gen ^ m.nrx
  g377 : σ (.n (val% «main» "s43#1")) = 1 + gen ^ m.nrx
  g378 : σ (.n (val% «main» "s43#2")) = 1
  g380 : σ (.n (val% «main» "s44#1")) = 1 + gen ^ m.nrs
  g381 : σ (.n (val% «main» "s44#2")) = 1
  w44 : σ (.n (val% «main» "s44#4")) = m.tabsW
  wDa : σ (.n (val% «main» "s47.t.s0#4")) = m.tabsW
  v384 : σ (.n (val% «main» "da_digests_size")) = gen ^ (2 * (m.nc + 1))
  v387 : σ (.n (val% «main» "own_da")) = m.aDa * gen ^ (2 * m.nc)
  v389 : σ (.n (val% «main» "s47#1")) = gen ^ m.nd + gen
  v415 : σ (.n (val% «main» "child_pi_size")) = gen ^ (2 * m.nc)
  v421 : σ (.n (val% «main» "child_fresh_size")) = gen ^ (24 * m.nc)
  v427 : σ (.n (val% «main» "child_carried_size")) = gen ^ (24 * m.nc)
  v430 : σ (.n (val% «main» "written~1")) = gen ^ (m.nc + 1)
  v432 : σ (.n (val% «main» "s52#0")) = markE * gen ^ (m.nrx + m.nrs)
  g434 : σ (.n (val% «main» "s53#1")) = 1 + gen ^ m.nc
  g435 : σ (.n (val% «main» "s53#2")) = 1
  g107 : σ (.n (val% «main» "s55#2")) = 1
  v436 : σ (.n (val% «main» "s54#0")) = m.a409 * gen ^ m.nc
  v448 : σ (.n (val% «main» "da")) = m.aDa * gen ^ (2 * m.pick)
  v451 : σ (.n (val% «main» "s61#1")) = gen ^ m.nc + 1
  r476 : σ (.n (val% «main» "own_0~2")) = (digestHalves m.dap).1
  r477 : σ (.n (val% «main» "own_0~3")) = (digestHalves m.dap).2
  v480 : σ (.n (val% «main» "s64#0")) = 1
  v484 : σ (.n (val% «main» "s65#0")) = gen

/-! ## Helpers -/

theorem gpow_mul_zero (e : ℕ) : (gen ^ e).limb 0 * Parameters.addressOfIndex 0 =
    Parameters.addressOfIndex e := by
  rw [gen_pow_eq_ofK]; simp [Parameters.addressOfIndex]

/-- A range check of `g^e` against `g^K` passes on a memory defined below `M > K`. -/
theorem rc_side {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {M : ℕ} (hl : Sig.MemOK rd M)
    {x y t1 t2 k : V} {e K : ℕ} (hx : σ x = gen ^ e) (hk : σ k = gen ^ K) (heK : e ≤ K)
    (hK : K < M) (hlt : k.idx < y.idx) (hg : Good rd S w σ (.rangeCheck x y t1 t2 k)) :
    Side rd S σ (.rangeCheck x y t1 t2 k) := by
  simp only [Good] at hg
  rw [ite_pos' hlt] at hg
  have hy : σ y = gen ^ (K - e) := by
    rw [hg.2.2, hk, hx, show K = (K - e) + e by omega, pow_add, mul_inv_cancel_right₀
      (pow_ne_zero _ gen_ne_zero), Nat.add_sub_cancel]
  simp only [Side]
  rw [ite_pos' hlt, hx, hy, gpow_mul_zero, gpow_mul_zero]
  exact ⟨gen_pow_isInK _, hl _ (by omega), gen_pow_isInK _, hl _ (by omega),
    pow_ne_zero _ gen_ne_zero⟩

theorem good_mul' {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {d x y : ℕ} (hx : x < d)
    (hy : y < d) (h : Good rd S w σ (.mul (.n d) (.n x) (.n y))) : σ (.n d) = σ (.n x) * σ (.n y) := by
  simp only [Good] at h
  rwa [ite_pos' ⟨hx, hy⟩] at h

/-- The values a statement defines from the oracle. -/
def defsOf : Stmt → List V
  | .atom (.hint (.witness _ (.stack vs))) => vs
  | .atom (.hint (.alloc d _)) => [d]
  | .atom (.hint (.allocDyn d _)) => [d]
  | .call _ _ rets => rets
  | _ => []

theorem goodS_defs {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {s : Stmt}
    (h : GoodS rd S w σ s) : ∀ v ∈ defsOf s, σ v = w v.idx := by
  intro v hv
  cases s with
  | atom a =>
    cases a with
    | hint hh =>
      cases hh with
      | witness n sp =>
        cases sp with
        | stack vs => exact h v hv
        | heap => simp [defsOf] at hv
      | alloc d n =>
        simp only [defsOf, List.mem_singleton] at hv
        subst hv
        exact h
      | allocDyn d n =>
        simp only [defsOf, List.mem_singleton] at hv
        subst hv
        exact h
      | _ => simp [defsOf] at hv
    | _ => simp [defsOf] at hv
  | call f args rets => exact h v hv
  | _ => simp [defsOf] at hv


theorem mOrcIdx_defs : ∀ j ∈ mOrcIdx, ∃ s ∈ mOrcStmts, V.n j ∈ defsOf s := by decide +kernel

end
end LeanVM.Guest.B1.Main
