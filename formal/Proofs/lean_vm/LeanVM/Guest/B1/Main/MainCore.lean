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
public import LeanVM.Guest.B1.Main.Interface
import LeanVM.Core.Value.Bits

/-!
# `main`'s honest valuation

`MainIn`: what `main`'s oracle supplies (the counts of `meta`, the IV, the exponent table's pointer, its `HeapBuf`s, the
digests its callees return, the picked DA slot, the leaf's deferred value); `mσ rd m` is `mFlatE` evaluated on it
(`Fwd.ev`). `main_core`: on a memory defined below `M` words (the range checks, `assert_gpow`) holding `main`'s stored
and read words (`MainMem`: the first and last running counts, the own and the published DA digests, the leaf's deferred
claim, the header), for counts within their bounds (`MainBounds`), every atom of the executed blocks holds and the words
`main` passes to its callees are the honest ones (`MVals`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Fwd

@[expose] public section

/-! ## The oracle -/

/-- **What `main`'s oracle supplies.** The counts: the declared claims of each list (`nlx`, `nls`, `npc`), its duplicate
slots (`nxd`, `nsd`, `npd`), the raw signatures and raw leanPCS statements (`nrx`, `nrs`, `nrp`), the merges (`nm`), the
children (`nc`),
the direct DA check (`nd`). The pointers: `a77`, `a80`, `aPc` the three claim tables, `aDa` the DA digests, `a394`,
`a400`, `a406` the children's statements' digests, fresh and carried claims, `a409` the running counts, `a417` the
deferred claim. -/
structure MainIn where
  nlx : ℕ
  nxd : ℕ
  nrx : ℕ
  nls : ℕ
  nsd : ℕ
  nrs : ℕ
  npc : ℕ
  npd : ℕ
  nrp : ℕ
  nm : ℕ
  nc : ℕ
  nd : ℕ
  pick : ℕ
  iv : Digest256
  et : E
  a77 : E
  a80 : E
  aPc : E
  aDa : E
  a394 : E
  a400 : E
  a406 : E
  a409 : E
  a417 : E
  xd : Digest256
  sd : Digest256
  pd : Digest256
  sdg : Digest256
  daR : List E
  dap : Digest256
  leaf : E

/-- The window table, `exponent_tables`' pointer times `g^(2^20)`, recomputed at each use. -/
def MainIn.tabsW (m : MainIn) : E := m.et * word 133823759239872512 0

/-- The counts of `meta`. -/
def MainIn.cnt (m : MainIn) : List ℕ :=
  [m.nlx, m.nxd, m.nrx, m.nls, m.nsd, m.nrs, m.npc, m.npd, m.nrp, m.nm, m.nc, m.nd]

/-- The slots of the three regions. -/
def MainIn.total (m : MainIn) : ℕ := m.nlx + m.nxd + (m.nls + m.nsd) + (m.npc + m.npd)

/-- The offset of the last slot of a region of `n`, `g^(SLOT_CELLS·n) / g^SLOT_CELLS`. -/
noncomputable def lastG (n : ℕ) : E := gen ^ (slotCells * n) * (gen ^ slotCells)⁻¹

theorem lastG_eq {n : ℕ} (hn : 1 ≤ n) : lastG n = gen ^ (slotCells * (n - 1)) := by
  rw [lastG, show slotCells * n = slotCells * (n - 1) + slotCells by simp only [slotCells]; omega, pow_add,
    mul_inv_cancel_right₀ (pow_ne_zero _ gen_ne_zero)]

/-- `main_loop5`'s arguments, its counter `x` first: the raw leanPCS statement's count, the leanPCS region's
last slot, the raw statement's mark, the leanPCS table and the window table. -/
noncomputable def MainIn.lpArgs (m : MainIn) (x : E) : List E :=
  [x, gen ^ m.nrp, lastG (m.npc + m.npd), markE * gen ^ (m.nrx + m.nrs), m.aPc, m.tabsW]

/-- `main_loop9`'s arguments, its counter `x` first: the merges' count, the leanPCS region's last slot, the merge's
mark, the children's first mark over `MARK`, the leanPCS table and the window table. -/
noncomputable def MainIn.mgArgs (m : MainIn) (x : E) : List E :=
  [x, gen ^ m.nm, lastG (m.npc + m.npd), markE * gen ^ (m.nrx + m.nrs + m.nrp),
    gen ^ (m.nrx + m.nrs + m.nrp + m.nm), m.aPc, m.tabsW]

/-- `main_loop7`'s arguments, its counter `x` first: the children's count, the running counts, each list's table
and slots, the carried claims, the DA digests, the IV's halves and the statements' digests. -/
def MainIn.kidStArgs (m : MainIn) (x : E) : List E :=
  [x, gen ^ m.nc, m.a409, m.a77, gen ^ (m.nlx + m.nxd), m.a80, gen ^ (m.nls + m.nsd), m.aPc,
    gen ^ (m.npc + m.npd), m.a406, m.aDa, (digestHalves m.iv).1, (digestHalves m.iv).2, m.a394]

/-- `main_loop8`'s arguments, its counter `x` first: the children's count, the statements' digests,
the IV's halves, the window tables and the fresh claims. -/
def MainIn.kidPfArgs (m : MainIn) (x : E) : List E :=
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
  if j < 12 then gen ^ m.cnt.getD j 0
  else if j = (val% «main» "fiat_shamir_iv[0]") then (digestHalves m.iv).1 else if j = (val% «main» "fiat_shamir_iv[1]") then (digestHalves m.iv).2
  else if j = (val% «main» "g_squares") then m.et
  else if j = (val% «main» "lx_table") then m.a77 else if j = (val% «main» "lean_sphincs_table") then m.a80 else if j = (val% «main» "pc_table") then m.aPc
  else if j = (val% «main» "xd_0") then (digestHalves m.xd).1 else if j = (val% «main» "xd_1") then (digestHalves m.xd).2
  else if j = (val% «main» "sd_0") then (digestHalves m.sd).1 else if j = (val% «main» "sd_1") then (digestHalves m.sd).2
  else if j = (val% «main» "pd_0") then (digestHalves m.pd).1 else if j = (val% «main» "pd_1") then (digestHalves m.pd).2
  else if j = (val% «main» "da_digests") then m.aDa
  else if (val% «main» "root_0") ≤ j ∧ j < (val% «main» "s63.t.s1.i0:top_limb.s1#0") then m.daR.getD (j - (val% «main» "root_0")) 0
  else if j = (val% «main» "child_pi") then m.a394 else if j = (val% «main» "child_fresh") then m.a400 else if j = (val% «main» "child_carried") then m.a406
  else if j = (val% «main» "written") then m.a409 else if j = (val% «main» "da_pick") then gen ^ m.pick else if j = (val% «main» "defer_stmt") then m.a417
  else if j = (val% «main» "leaf_value") then m.leaf
  else if j = (val% «main» "own_0") then (digestHalves m.sdg).1 else if j = (val% «main» "own_1") then (digestHalves m.sdg).2
  else 0

/-- **`main`'s honest valuation.** -/
noncomputable def mσ (rd : Reader) (m : MainIn) : Val := B1.Val.ofArgs (ev rd (mOrc m) [] mFlatE)

/-- The counts' bounds (`assert_gpow`'s, below the `M` words the memory defines, and the range checks'), the picked DA
slot, the checked claim's cells, its root's cells' zero top limbs. -/
structure MainBounds (M : ℕ) (m : MainIn) : Prop where
  lx : m.nlx < M
  xd : m.nxd < M
  rx : m.nrx < M
  ls : m.nls < M
  sd : m.nsd < M
  rs : m.nrs < M
  pc : m.npc < M
  pd : m.npd < M
  rp : m.nrp ≤ 1
  rm : m.nm ≤ 1
  nc : m.nc ≤ 32
  nd : m.nd ≤ 1
  total : m.total < M
  pick : m.pick ≤ m.nc
  pickD : m.nd = 1 → m.pick = m.nc
  daR : m.nd = 1 → m.daR.length = 3
  daTop : (m.daR.getD 0 0).limb 2 = 0 ∧ (m.daR.getD 1 0).limb 2 = 0

/-- **The words `main` stores or reads in its buffers and its header**: the first and last running counts, the
own and the published DA digests, the leaf's deferred claim, the header. -/
structure MainMem (rd : Reader) (m : MainIn) : Prop where
  w0 : LoadHolds rd m.a409 0 (markE * gen ^ (m.nrx + m.nrs + m.nrp + m.nm))
  wN : LoadHolds rd (m.a409 * gen ^ m.nc) 0 (markE * gen ^ m.total)
  own : ReadsAt rd (m.aDa * gen ^ (2 * m.nc)) m.ownDa
  dap : ReadsAt rd (m.aDa * gen ^ (2 * m.pick)) (digestCells m.dap)
  leaf : m.nc = 0 → ReadsAt rd m.a417 (List.replicate 23 0 ++ [m.leaf])
  h0 : LoadHolds rd 1 0 (digestHalves m.sdg).1
  h1 : LoadHolds rd gen 0 (digestHalves m.sdg).2

/-- The oracle's values, as `MVals.orc` lists them. -/
def mOrcIdx : List ℕ := (List.range 12).map ((val% «main» "meta[0]") + ·) ++
  [(val% «main» "fiat_shamir_iv[0]"), (val% «main» "fiat_shamir_iv[1]"), (val% «main» "g_squares"), (val% «main» "lx_table"), (val% «main» "lean_sphincs_table"), (val% «main» "pc_table"), (val% «main» "xd_0"), (val% «main» "xd_1"), (val% «main» "sd_0"), (val% «main» "sd_1"), (val% «main» "pd_0"), (val% «main» "pd_1"), (val% «main» "da_digests"),
  (val% «main» "root_0"), (val% «main» "root_1"), (val% «main» "z"), (val% «main» "child_pi"), (val% «main» "child_fresh"), (val% «main» "child_carried"), (val% «main» "written"), (val% «main» "da_pick"), (val% «main» "defer_stmt"), (val% «main» "leaf_value"), (val% «main» "own_0"), (val% «main» "own_1")]

/-- **What holds of `main`'s honest valuation**: its blocks' atoms, the oracle's values, and the words the proofs
read: each region's slots and its table's size, the loops' guards and first counters (`gDupX`, `cDupX` to `gRawP`,
`cRawP` of `main_loop0` to `main_loop5`, `gLeanPcsPin`, `cLeanPcsPin` of the loop that pins the leanPCS table's padding,
`gKidSt`, `cKidSt` and `cKidPf` of the children's statements' and proofs' loops, which share a guard, `gMerge`, `cMerge` of
the merge's loop), the regions' last
slots and first marks, the merge's and the children's first marks, the window table at each use, the buffers' sizes, the first running count, the
address of the last running count, the own and the published DA digests and the header. -/
structure MVals (rd : Reader) (σ : Val) (m : MainIn) : Prop where
  pre : ∀ a ∈ atomsIn mPre, a.Holds rd σ
  mid : ∀ a ∈ atomsIn mMid, a.Holds rd σ
  post : ∀ a ∈ atomsIn mPost, a.Holds rd σ
  da : m.nd = 1 → ∀ a ∈ atomsIn mDa, a.Holds rd σ
  daZ : m.nd ≠ 1 → ∀ a ∈ atomsIn mDaZ, a.Holds rd σ
  leaf : m.nc = 0 → ∀ a ∈ atomsIn mLeaf, a.Holds rd σ
  agg : ∀ a ∈ atomsIn mAgg, a.Holds rd σ
  orc : ∀ j ∈ mOrcIdx, σ (.n j) = mOrc m j
  xSlots : σ (.n (val% «main» "lx_slots_g")) = gen ^ (m.nlx + m.nxd)
  sSlots : σ (.n (val% «main» "lean_sphincs_slots_g")) = gen ^ (m.nls + m.nsd)
  pSlots : σ (.n (val% «main» "pc_slots_g")) = gen ^ (m.npc + m.npd)
  total : σ (.n (val% «main» "n_total_g")) = gen ^ m.total
  xSize : σ (.n (val% «main» "lx_table_size")) = gen ^ (slotCells * (m.nlx + m.nxd))
  sSize : σ (.n (val% «main» "lean_sphincs_table_size")) = gen ^ (slotCells * (m.nls + m.nsd))
  pSize : σ (.n (val% «main» "pc_table_size")) = gen ^ (slotCells * (m.npc + m.npd))
  gDupX : σ (.n (val% «main» "s49#1")) = 1 + gen ^ m.nxd
  cDupX : σ (.n (val% «main» "s49#2")) = 1
  gDupS : σ (.n (val% «main» "s50#1")) = 1 + gen ^ m.nsd
  cDupS : σ (.n (val% «main» "s50#2")) = 1
  gDupP : σ (.n (val% «main» "s51#1")) = 1 + gen ^ m.npd
  cDupP : σ (.n (val% «main» "s51#2")) = 1
  xLast : σ (.n (val% «main» "lx_last_g")) = lastG (m.nlx + m.nxd)
  sLast : σ (.n (val% «main» "lean_sphincs_last_g")) = lastG (m.nls + m.nsd)
  pLast : σ (.n (val% «main» "pc_last_g")) = lastG (m.npc + m.npd)
  spMarks : σ (.n (val% «main» "sp_marks")) = markE * gen ^ m.nrx
  pcMarks : σ (.n (val% «main» "pc_marks")) = markE * gen ^ (m.nrx + m.nrs)
  gRawX : σ (.n (val% «main» "s56#1")) = 1 + gen ^ m.nrx
  cRawX : σ (.n (val% «main» "s56#2")) = 1
  gRawS : σ (.n (val% «main» "s57#1")) = 1 + gen ^ m.nrs
  cRawS : σ (.n (val% «main» "s57#2")) = 1
  tabsRawS : σ (.n (val% «main» "s57#4")) = m.tabsW
  gRawP : σ (.n (val% «main» "s59#1")) = 1 + gen ^ m.nrp
  cRawP : σ (.n (val% «main» "s59#2")) = 1
  tabsRawP : σ (.n (val% «main» "s59#4")) = m.tabsW
  gLeanPcsPin : σ (.n (val% «main» "pin#1")) = 1 + gen ^ (m.npc + m.npd)
  cLeanPcsPin : σ (.n (val% «main» "pin#2")) = 1
  tabsDa : σ (.n (val% «main» "root_0~4")) = m.tabsW
  daSize : σ (.n (val% «main» "da_digests_size")) = gen ^ (2 * (m.nc + 1))
  ownDa : σ (.n (val% «main» "own_da")) = m.aDa * gen ^ (2 * m.nc)
  gDa : σ (.n (val% «main» "s63#1")) = gen ^ m.nd + gen
  piSize : σ (.n (val% «main» "child_pi_size")) = gen ^ (2 * m.nc)
  freshSize : σ (.n (val% «main» "child_fresh_size")) = gen ^ (24 * m.nc)
  carriedSize : σ (.n (val% «main» "child_carried_size")) = gen ^ (24 * m.nc)
  wSize : σ (.n (val% «main» "written~1")) = gen ^ (m.nc + 1)
  w0 : σ (.n (val% «main» "written0")) = markE * gen ^ (m.nrx + m.nrs + m.nrp + m.nm)
  gKidSt : σ (.n (val% «main» "s69#1")) = 1 + gen ^ m.nc
  cKidSt : σ (.n (val% «main» "s69#2")) = 1
  wN : σ (.n (val% «main» "s70#0")) = m.a409 * gen ^ m.nc
  cKidPf : σ (.n (val% «main» "s71#2")) = 1
  gMerge : σ (.n (val% «main» "merge_guard")) = 1 + gen ^ m.nm
  cMerge : σ (.n (val% «main» "merge_one")) = 1
  mergeMarks : σ (.n (val% «main» "merge_marks")) = markE * gen ^ (m.nrx + m.nrs + m.nrp)
  childMarks : σ (.n (val% «main» "child_marks_g")) = gen ^ (m.nrx + m.nrs + m.nrp + m.nm)
  tabsMerge : σ (.n (val% «main» "merge_tabs")) = m.tabsW
  daPtr : σ (.n (val% «main» "da")) = m.aDa * gen ^ (2 * m.pick)
  gLeaf : σ (.n (val% «main» "s77#1")) = gen ^ m.nc + 1
  dap0 : σ (.n (val% «main» "own_0~2")) = (digestHalves m.dap).1
  dap1 : σ (.n (val% «main» "own_0~3")) = (digestHalves m.dap).2
  h0 : σ (.n (val% «main» "s80#0")) = 1
  h1 : σ (.n (val% «main» "s81#0")) = gen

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
