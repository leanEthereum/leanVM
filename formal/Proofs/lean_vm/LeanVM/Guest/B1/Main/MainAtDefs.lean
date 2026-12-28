/-
  LeanVM.Guest.B1.Main.MainAtDefs

  `main` placed at a frame pointer: its buffers as the bump allocator places them, its oracle at
  those positions, and its callees as `Kid`s.
-/

module

public import LeanVM.Guest.B1.Main.MainCore
public import LeanVM.Guest.B1.Main.ExpTablesAt
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Memory.Uniform
public import LeanVM.Guest.B1.Main.IterK
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main

/-!
# `main`, placed: the definitions

`MainData`: what `main`'s oracle supplies besides pointers. At `fp`, `main` allocates from
`b0 = fp + fs fn_idx% «main»` the three claim tables, the DA digests, the children's digests, fresh and carried claims,
the running counts and the deferred claim (`mSizes`); its first callee, `exponent_tables`, sits after them, its table
after its frame. `MainData.toIn` is the oracle with those pointers. `mKids`: `main`'s other callees
in call order, each reading `main`'s words `Lin`, the conditional blocks' only when they run; `mCalls`: its frames
at a valuation. `MainPreds`, `mTs`: the predicates on its callees' trees, aligned with `mKids`; `MainBs`, `mBs`:
their words' bounds.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Guest.B1.Digest
open LeanVM.Guest.B1 (Kid Returns bufL)
open LeanVM.Core.Memory (Call Tree)

@[expose] public section

/-- **What `main`'s oracle supplies besides pointers.** -/
structure MainData where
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
  xd : Digest256
  sd : Digest256
  pd : Digest256
  sdg : Digest256
  daR : List E
  dap : Digest256
  leaf : E

variable (d : MainData)

/-- The leanXMSS region's, the leanSPHINCS region's and the leanPCS region's slots. -/
def MainData.X : ℕ := d.nlx + d.nxd
def MainData.Y : ℕ := d.nls + d.nsd
def MainData.P : ℕ := d.npc + d.npd

/-- `main`'s `HeapBuf` sizes, in allocation order: the three claim tables, the DA digests, the children's statements'
digests, fresh and carried claims, the running counts, the deferred claim. -/
def mSizes : List ℕ :=
  [slotCells * d.X, slotCells * d.Y, slotCells * d.P, 2 * (d.nc + 1), 2 * d.nc, 24 * d.nc,
    24 * d.nc, d.nc + 1, 24]

/-- The buffers' first words from `b0`. -/
def mPos (b0 : ℕ) : List ℕ := Memory.bases b0 (mSizes d)

/-- `main`'s first callee's frame. -/
def mK0 (fs : FnId → ℕ) (fp : ℕ) : ℕ := fp + fs fn_idx% «main» + (mSizes d).sum

/-- **`main`'s oracle at `fp`.** -/
def MainData.toIn (fs : FnId → ℕ) (fp : ℕ) : MainIn :=
  let p := mPos d (fp + fs fn_idx% «main»)
  let e := etB (mK0 d fs fp)
  { nlx := d.nlx, nxd := d.nxd, nrx := d.nrx, nls := d.nls, nsd := d.nsd, nrs := d.nrs, npc := d.npc,
    npd := d.npd, nrp := d.nrp, nm := d.nm, nc := d.nc, nd := d.nd, pick := d.pick, iv := d.iv,
    et := gen ^ e,
    a77 := gen ^ p.getD 0 0, a80 := gen ^ p.getD 1 0, aPc := gen ^ p.getD 2 0,
    aDa := gen ^ p.getD 3 0, a394 := gen ^ p.getD 4 0, a400 := gen ^ p.getD 5 0, a406 := gen ^ p.getD 6 0,
    a409 := gen ^ p.getD 7 0, a417 := gen ^ p.getD 8 0, xd := d.xd, sd := d.sd, pd := d.pd,
    sdg := d.sdg, daR := d.daR, dap := d.dap, leaf := d.leaf }

/-- `exponent_tables`' table, placed. -/
def etL (fs : FnId → ℕ) (fp : ℕ) : B1.Main.Layout := [(etB (mK0 d fs fp), expTabAllWords)]

/-- **`main`'s callees after `exponent_tables`**, in call order, reading `Lin`. -/
noncomputable def mKids (m : MainIn) (Lin : B1.Main.Layout) : List Kid :=
  let one : E := 1
  [⟨fn_idx% «claim_list_digest», true, [m.a77, gen ^ m.nlx], Lin, Returns (digestCells m.xd)⟩,
    ⟨fn_idx% «claim_list_digest», true, [m.a80, gen ^ m.nls], Lin, Returns (digestCells m.sd)⟩,
    ⟨fn_idx% «claim_list_digest», true, [m.aPc, gen ^ m.npc], Lin, Returns (digestCells m.pd)⟩,
    ⟨fn_idx% «main_loop0», decide (m.nxd ≠ 0), [one, gen ^ m.nxd, m.a77, gen ^ m.nlx], Lin,
        Returns []⟩,
    ⟨fn_idx% «main_loop1», decide (m.nsd ≠ 0), [one, gen ^ m.nsd, m.a80, gen ^ m.nls], Lin,
        Returns []⟩,
    ⟨fn_idx% «main_loop2», decide (m.npd ≠ 0), [one, gen ^ m.npd, m.aPc, gen ^ m.npc], Lin,
        Returns []⟩,
    ⟨fn_idx% «main_loop3», decide (m.nrx ≠ 0), [one, gen ^ m.nrx, lastG (m.nlx + m.nxd), m.a77], Lin,
      Returns []⟩,
    ⟨fn_idx% «main_loop4», decide (m.nrs ≠ 0), [one, gen ^ m.nrs, lastG (m.nls + m.nsd), markE * gen ^ m.nrx,
      m.a80, m.tabsW], Lin, Returns []⟩,
    ⟨fn_idx% «main_loop5», decide (m.nrp ≠ 0), m.lpArgs one, Lin, Returns []⟩,
    ⟨fn_idx% «main_loop6», decide (m.npc + m.npd ≠ 0), [one, gen ^ (m.npc + m.npd), m.aPc], Lin, Returns []⟩] ++
  (if m.nd = 1 then [⟨fn_idx% «da_verify», true, [m.tabsW], Lin, Returns m.daR⟩] else []) ++
  [⟨fn_idx% «main_loop7», decide (m.nc ≠ 0), m.kidStArgs one, Lin, Returns []⟩,
    ⟨fn_idx% «main_loop8», decide (m.nc ≠ 0), m.kidPfArgs one, Lin, Returns []⟩,
    ⟨fn_idx% «main_loop9», decide (m.nm ≠ 0), m.mgArgs one, Lin, Returns []⟩] ++
  (if m.nc = 0 then [] else
    [⟨fn_idx% «aggregate_claims», true, [gen ^ m.nc, m.a394, m.a400, m.a406, m.a417], Lin,
      Returns []⟩]) ++
  [⟨fn_idx% «statement_digest», true, [(digestHalves m.iv).1, (digestHalves m.iv).2,
    (digestHalves m.xd).1, (digestHalves m.xd).2, (digestHalves m.sd).1, (digestHalves m.sd).2,
    (digestHalves m.pd).1, (digestHalves m.pd).2,
    (digestHalves m.dap).1, (digestHalves m.dap).2, m.a417], Lin, Returns (digestCells m.sdg)⟩]

/-- `main`'s frames, in call order: `exponent_tables`, then `mKids`'. -/
def mCalls (σ : Val) (m : MainIn) : List Call :=
  (⟨fn_idx% «exponent_tables», [], [.n (val% «main» "g_squares")], true⟩ : Call) ::
    ([(⟨fn_idx% «claim_list_digest», [.n (val% «main» "lx_table"), .n (val% «main» "meta[0]")], [.n (val% «main» "xd_0"), .n (val% «main» "xd_1")], true⟩ : Call),
      ⟨fn_idx% «claim_list_digest», [.n (val% «main» "lean_sphincs_table"), .n (val% «main» "meta[3]")], [.n (val% «main» "sd_0"), .n (val% «main» "sd_1")], true⟩,
      ⟨fn_idx% «claim_list_digest», [.n (val% «main» "pc_table"), .n (val% «main» "meta[6]")], [.n (val% «main» "pd_0"), .n (val% «main» "pd_1")], true⟩,
      ⟨fn_idx% «main_loop0», [.n (val% «main» "s49#2"), .n (val% «main» "meta[1]"), .n (val% «main» "lx_table"), .n (val% «main» "meta[0]")], [], decide (σ (.n (val% «main» "s49#1")) ≠ 0)⟩,
      ⟨fn_idx% «main_loop1», [.n (val% «main» "s50#2"), .n (val% «main» "meta[4]"), .n (val% «main» "lean_sphincs_table"), .n (val% «main» "meta[3]")], [], decide (σ (.n (val% «main» "s50#1")) ≠ 0)⟩,
      ⟨fn_idx% «main_loop2», [.n (val% «main» "s51#2"), .n (val% «main» "meta[7]"), .n (val% «main» "pc_table"), .n (val% «main» "meta[6]")], [], decide (σ (.n (val% «main» "s51#1")) ≠ 0)⟩,
      ⟨fn_idx% «main_loop3», [.n (val% «main» "s56#2"), .n (val% «main» "meta[2]"), .n (val% «main» "lx_last_g"), .n (val% «main» "lx_table")], [], decide (σ (.n (val% «main» "s56#1")) ≠ 0)⟩,
      ⟨fn_idx% «main_loop4», [.n (val% «main» "s57#2"), .n (val% «main» "meta[5]"), .n (val% «main» "lean_sphincs_last_g"), .n (val% «main» "sp_marks"), .n (val% «main» "lean_sphincs_table"), .n (val% «main» "s57#4")], [],
        decide (σ (.n (val% «main» "s57#1")) ≠ 0)⟩,
      ⟨fn_idx% «main_loop5», [.n (val% «main» "s59#2"), .n (val% «main» "meta[8]"), .n (val% «main» "pc_last_g"), .n (val% «main» "pc_marks"), .n (val% «main» "pc_table"), .n (val% «main» "s59#4")], [],
        decide (σ (.n (val% «main» "s59#1")) ≠ 0)⟩,
      ⟨fn_idx% «main_loop6», [.n (val% «main» "pin#2"), .n (val% «main» "pc_slots_g"), .n (val% «main» "pc_table")], [],
        decide (σ (.n (val% «main» "pin#1")) ≠ 0)⟩] ++
    (if m.nd = 1 then [(⟨fn_idx% «da_verify», [.n (val% «main» "root_0~4")], [.n (val% «main» "root_0"), .n (val% «main» "root_1"), .n (val% «main» "z")], true⟩ : Call)] else []) ++
    [(⟨fn_idx% «main_loop7», [.n (val% «main» "s69#2"), .n (val% «main» "n_children"), .n (val% «main» "written"), .n (val% «main» "lx_table"), .n (val% «main» "lx_slots_g"), .n (val% «main» "lean_sphincs_table"), .n (val% «main» "lean_sphincs_slots_g"), .n (val% «main» "pc_table"), .n (val% «main» "pc_slots_g"), .n (val% «main» "child_carried"), .n (val% «main» "da_digests"), .n (val% «main» "fiat_shamir_iv[0]"), .n (val% «main» "fiat_shamir_iv[1]"), .n (val% «main» "child_pi")], [],
        decide (σ (.n (val% «main» "s69#1")) ≠ 0)⟩ : Call),
      ⟨fn_idx% «main_loop8», [.n (val% «main» "s71#2"), .n (val% «main» "n_children"), .n (val% «main» "child_pi"), .n (val% «main» "fiat_shamir_iv[0]"), .n (val% «main» "fiat_shamir_iv[1]"), .n (val% «main» "g_squares"), .n (val% «main» "child_fresh")], [], decide (σ (.n (val% «main» "s69#1")) ≠ 0)⟩,
      ⟨fn_idx% «main_loop9», [.n (val% «main» "merge_one"), .n (val% «main» "n_merge"), .n (val% «main» "pc_last_g"), .n (val% «main» "merge_marks"), .n (val% «main» "child_marks_g"), .n (val% «main» "pc_table"), .n (val% «main» "merge_tabs")], [],
        decide (σ (.n (val% «main» "merge_guard")) ≠ 0)⟩] ++
    (if m.nc = 0 then [] else [(⟨fn_idx% «aggregate_claims», [.n (val% «main» "n_children"), .n (val% «main» "child_pi"), .n (val% «main» "child_fresh"), .n (val% «main» "child_carried"), .n (val% «main» "defer_stmt")], [], true⟩ : Call)]) ++
    [(⟨fn_idx% «statement_digest», [.n (val% «main» "fiat_shamir_iv[0]"), .n (val% «main» "fiat_shamir_iv[1]"), .n (val% «main» "xd_0"), .n (val% «main» "xd_1"), .n (val% «main» "sd_0"), .n (val% «main» "sd_1"), .n (val% «main» "pd_0"), .n (val% «main» "pd_1"), .n (val% «main» "own_0~2"), .n (val% «main» "own_0~3"), .n (val% «main» "defer_stmt")],
      [.n (val% «main» "own_0"), .n (val% «main» "own_1")], true⟩ : Call)])

/-! ## The predicates and the bounds of `main`'s callees' trees -/

/-- **The predicates on `main`'s callees' trees**: on its three claim lists' digests (`Px`, `Ps`, `Pp`),
`da_verify`'s (`Pd`), `aggregate_claims`' (`Pa`), the raw leanPCS statement's loop's (`Tr`), the children's
statements' loop's (`T5`) and proofs' loop's (`T6`), the merge's loop's (`Tm`). -/
structure MainPreds where
  Px : Tree → Prop
  Ps : Tree → Prop
  Pp : Tree → Prop
  Pd : Tree → Prop
  Pa : Tree → Prop
  Tr : Tree → Prop
  T5 : Tree → Prop
  T6 : Tree → Prop
  Tm : Tree → Prop

/-- **The predicates on `main`'s callees' trees**, aligned with `mKids`. -/
def mTs (m : MainIn) (p : MainPreds) : List (Tree → Prop) :=
  [p.Px, p.Ps, p.Pp, fun _ => True, fun _ => True, fun _ => True, fun _ => True, fun _ => True, p.Tr,
      fun _ => True] ++
    (if m.nd = 1 then [p.Pd] else []) ++ [p.T5, p.T6, p.Tm] ++
    (if m.nc = 0 then [] else [p.Pa]) ++ [fun _ => True]

/-- **The bounds of `main`'s non-static callees**: its three claim lists' digests (`Bx`, `Bs`, `Bp`), `da_verify`
(`Bd`), `aggregate_claims` (`Ba`), the raw leanPCS statement's loop (`Br`), the children's two loops (`B5`,
`B6`), the merge's loop (`Bm`). -/
structure MainBs where
  Bx : ℕ
  Bs : ℕ
  Bp : ℕ
  Bd : ℕ
  Ba : ℕ
  Br : ℕ
  B5 : ℕ
  B6 : ℕ
  Bm : ℕ

/-- **Every callee's bound**, aligned with `mKids`. -/
def mBs (fs SB SK : FnId → ℕ) (m : MainIn) (b : MainBs) : List ℕ :=
  [b.Bx, b.Bs, b.Bp, m.nxd * iterK fs SK fn_idx% «main_loop0» + fs fn_idx% «main_loop0»,
      m.nsd * iterK fs SK fn_idx% «main_loop1» + fs fn_idx% «main_loop1»,
      m.npd * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2»,
    m.nrx * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»,
        m.nrs * iterK fs SK fn_idx% «main_loop4» + fs fn_idx% «main_loop4», b.Br,
      (m.npc + m.npd) * iterK fs SK fn_idx% «main_loop6» + fs fn_idx% «main_loop6»] ++
    (if m.nd = 1 then [b.Bd] else []) ++ [b.B5, b.B6, b.Bm] ++
    (if m.nc = 0 then [] else [b.Ba]) ++ [SB fn_idx% «statement_digest»]

/-- Each non-static callee's predicate, its tree's words within its bound. -/
def MainPreds.withTotal (p : MainPreds) (fs : FnId → ℕ) (b : MainBs) : MainPreds :=
  ⟨fun t => p.Px t ∧ t.total fs ≤ b.Bx, fun t => p.Ps t ∧ t.total fs ≤ b.Bs,
    fun t => p.Pp t ∧ t.total fs ≤ b.Bp,
    fun t => p.Pd t ∧ t.total fs ≤ b.Bd, fun t => p.Pa t ∧ t.total fs ≤ b.Ba,
    fun t => p.Tr t ∧ t.total fs ≤ b.Br,
    fun t => p.T5 t ∧ t.total fs ≤ b.B5, fun t => p.T6 t ∧ t.total fs ≤ b.B6,
    fun t => p.Tm t ∧ t.total fs ≤ b.Bm⟩

end
end LeanVM.Guest.B1.Main
