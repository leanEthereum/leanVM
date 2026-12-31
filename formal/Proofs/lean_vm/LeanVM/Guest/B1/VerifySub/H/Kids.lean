/-
  LeanVM.Guest.B1.VerifySub.H.Kids

  `verify_sub`'s fourteen callees on an honest child, each a `KidD`: their ids, arguments, words
  read and results, from the child's segments (`ChildSegs`), the sponge states its three frame runs hold.
-/

module

public import LeanVM.Guest.B1.VerifySub.H.VtH
public import LeanVM.Guest.B1.VerifySub.Sizes
public import LeanVM.Guest.B1.Terminal.KidsDep
public import LeanVM.Guest.B1.Gkr.VbgAtP
public import LeanVM.Guest.B1.KeccakClaims.CompleteAt
public import LeanVM.Guest.B1.Fs.Message
public import LeanVM.Guest.B1.KeccakGkr.WinTab
public import LeanVM.Guest.B1.Bits.Tables
public import LeanVM.Guest.B1.Common.Spec
public import LeanVM.Guest.B1.Placement.InterfaceP
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts

/-!
# The callees

On the own buffers' first words `bs` (allocation order, `vb bs i`), the exponent tables at `sqE`
(`vsExpLin`, the window tables at `sqE + winTabAt`) and the frame runs `a` (`frameAddr`s `.n 363`,
`.n 521`, `sumcheck_target~1`: the states `squeeze_point_from`, `verify_bus_gkr` and `open_stacked` start
from), the callees in call order:

0, 1. `g_power_of_word` on the rate's and the memory's log's words;
2. `log2_ceil_in_the_exponent__L0_L34` on the push blocks' total `g^pushT`: the bus depth;
3. `certify_placement` on `kappa_base` (a slot);
4. `log2_ceil_in_the_exponent__L16_L34` on the stack's total: `g^m`;
5. `squeeze_point_from__L{m}` from the out-of-domain permutation: the out-of-domain point;
6. `verify_bus_gkr` from the bus challenges' state, on the stream past the eleven words before it;
7. `verify_tables`;
8. `verify_sub_loop0`: the point's first `τ` coordinates copied to `rho`;
9. `keccak_claims` from the state `verify_tables` returns, on the `KECCAK` table's claims;
10. `verify_keccak` from the state `keccak_claims` returns;
11. `ring_switch_target` on the slices and the ring map's challenges;
12. `open_stacked`'s arm of the stack log;
13. `check_opening_terminal`.

A callee starting from a state a callee before it returned reads that state's run at the address the
earlier callee's result names (`stAt`), holding the honest state; `squeeze_point_from` and
`keccak_claims` return exactly the honest state's run (`RunOut`). `certify_placement`,
`verify_tables`, `open_stacked` and the terminal are the slots of `VsKidSlots` (`H/Slots`' `honQ`
on an honest child).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- Buffer `i`'s first word. -/
def vb (bs : List ℕ) (i : ℕ) : ℕ := bs.getD i 0

/-- The callees whose completeness their owners state: `certify_placement`, `verify_tables`,
`open_stacked`, the terminal. -/
structure VsKidSlots where
  cp : KidD
  vt : KidD
  os : KidD
  term : KidD

/-- **A callee's results around a pointer to a state's run**: `pre`, the pointer to the run of a state
with the capacity of `S`, `post`. -/
def StOut (S : KeccakState) (pre post : List E) : List E → Main.Layout → Prop := fun rets Lout ↦
  ∃ q S', capOf S' = capOf S ∧ rets = pre ++ ptr q :: post ∧ (q, cellsList S') ∈ Lout

open Classical in
/-- **The address of the run a callee returned at its result `j`**: a buffer it returns at the
pointer its result `j` holds. -/
noncomputable def stAt (o : List E × Main.Layout) (j : ℕ) : ℕ :=
  if h : ∃ q ws, o.1.getD j 0 = ptr q ∧ (q, ws) ∈ o.2 then Classical.choose h else 0

/-- `stAt` of a callee returning exactly one run at its result `j`. -/
theorem stAt_eq {o : List E × Main.Layout} {j q : ℕ} {ws : List E} (h1 : o.1.getD j 0 = ptr q)
    (h2 : o.2 = [(q, ws)]) : stAt o j = q := by
  have hu : ∀ q' ws', (q', ws') ∈ o.2 → q' = q := fun q' ws' hm ↦ by
    rw [h2, List.mem_singleton, Prod.mk.injEq] at hm
    exact hm.1
  unfold stAt
  split
  · next h =>
    obtain ⟨_, -, hm⟩ := Classical.choose_spec h
    exact hu _ _ hm
  · next h => exact absurd ⟨q, ws, h1, by simp [h2]⟩ h

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-! ## The honest values -/

/-- The stack's log. -/
def μs : ℕ := S.layout.stackLog

/-- The tables' heights. -/
def hs : List ℕ := Tables.tableHeightsOf S.rowsN

/-- The columns' logs. -/
def kappas : List ℕ := columnKappas S.logMem Tables.guestLogBytecode S.hs

/-- The push side's depth. -/
def d : ℕ := busDepth S.layout

/-- The push blocks' total. -/
def pushT : ℕ := ((List.range nPush).map fun b ↦ 2 ^ pushKappa S.logMem S.hs b).sum

/-- The `KECCAK` table's height. -/
def τ : ℕ := S.layout.tableLogHeights.getD opKeccak 0

/-- The out-of-domain value. -/
def oodV : E := S.xsO.getD 0 0

/-- The sponge the out-of-domain sample starts from: the root's two words absorbed. -/
def sR : Fs := (S.s1.absorb S.x0 dsObserve).absorb S.x1 dsObserve

/-- The out-of-domain permutation. -/
def oodSt : KeccakState := S.sR.perm

/-- The out-of-domain point: the permutation's challenge, then `m - 1` squeezes. -/
def oodZ : List E := challengeOf S.oodSt :: ((⟨S.oodSt, []⟩ : Fs).squeezeN (S.μs - 1)).1

/-- The batching challenge. -/
def lam : E := S.s7.squeeze.1

/-- The ring map's permutation and challenges. -/
def ringSt : KeccakState := S.s6.perm
def rchs : List E := challengeOf S.ringSt :: ((⟨S.ringSt, []⟩ : Fs).squeezeN 15).1

/-- The out-of-domain squeezes' end: the state `squeeze_point_from` returns. -/
def spfFs : Fs := ((⟨S.oodSt, []⟩ : Fs).squeezeN (S.μs - 1)).2

/-- The bus challenges' first permutation: the out-of-domain value absorbed on `spfFs`. -/
def busSt : KeccakState := (⟨S.spfFs.state, [(S.oodV, dsObserve)]⟩ : Fs).perm

/-- The `KECCAK` table's claims' point and their values. -/
def kPt : List E := ((keccakVirt S.claims).headD default).point
def kVals : List E := (keccakVirt S.claims).map (·.value)

/-- The state `verify_tables` returns, `keccak_claims` starts from. -/
noncomputable def vtSt : KeccakState := S.H.S'

/-- The `KECCAK` table's claims' values `keccak_claims` reads: the output words', the input words'. -/
def kOuts : List E := (List.range keccakOutputWords).map fun w ↦ S.kVals.getD w 0
def kIns : List E := (List.range keccakInputWords).map fun v ↦ S.kVals.getD (keccakInw - keccakOut + v) 0

/-- `keccak_claims`' weights, the state it returns. -/
noncomputable def kcWs : List E := kcCs S.vtSt ++ kcEs S.vtSt
noncomputable def kcSt : KeccakState := (kcRs S.vtSt).2.state

/-! ## The cursors -/

variable (bs : List ℕ)

/-- The GKR's cursor: past the announced words, the root and the out-of-domain value. -/
def cG : ℕ := vb bs 1 + 11

/-- The tables' cursor. -/
def cT : ℕ := cG bs + S.xsG.length

/-- The tables' evaluations' cursor (`col_eval_words`): the tables' last `N_COL_EVALS` words. -/
def cE : ℕ := S.cT bs + S.xsT.length - Tables.nColEvals

/-- The `KECCAK` claims' words: `col_eval_words·g^(KECCAK_OUT_POOL - N_BUS_CLAIMS)`. -/
def cL : ℕ := S.cE bs + (guest_const% KECCAK_OUT_POOL - Tables.nBusClaims)

/-- The reduction's cursor, the ring switch's, the opening's. -/
def cK : ℕ := S.cT bs + S.xsT.length
def cR : ℕ := S.cK bs + S.xsK.length
def cW : ℕ := S.cR bs + S.xsR.length

/-! ## The callees -/

/-- `verify_tables`' result among the results before. -/
def vtRes (pv : List (List E × Main.Layout)) : List E × Main.Layout := pv.getD 7 ([], [])

/-- `keccak_claims`' result among the results before. -/
def kcRes (pv : List (List E × Main.Layout)) : List E × Main.Layout := pv.getD 9 ([], [])

/-- **`verify_sub`'s callees on an honest child**: `bs` its buffers in `vsAllocVars`' order (`zeta` 5,
`ood_z` 6, `chi` 8, `z_vals` 11, `slices` 12, `rho` 13, `word_weights` 14, the ring map 15), `sqE` the
exponent tables, `a` its three frame runs, `Q` the slots its owners fill. -/
noncomputable def kids (sqE : ℕ) (a : ℕ × ℕ × ℕ) (Q : VsKidSlots) : List KidD :=
  [fun _ ↦ ⟨fn_idx% «g_power_of_word», true, [eOfNat S.rate], [], Returns [gen ^ S.rate]⟩,
    fun _ ↦ ⟨fn_idx% «g_power_of_word», true, [eOfNat S.logMem], [], Returns [gen ^ S.logMem]⟩,
    fun _ ↦ ⟨fn_idx% «log2_ceil_in_the_exponent__L0_L34», true, [gen ^ S.pushT, ptr sqE],
      [(sqE, expTableWords)], Returns [gen ^ max 0 (log2Ceil S.pushT)]⟩,
    Q.cp,
    fun _ ↦ ⟨fn_idx% «log2_ceil_in_the_exponent__L16_L34», true,
      [gen ^ Tables.stackTotal S.kappas, ptr sqE], [(sqE, expTableWords)],
      Returns [gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))]⟩,
    fun _ ↦ ⟨spfName S.μs, true, [ptr a.1, challengeOf S.oodSt, ptr (vb bs 6)],
      [(a.1, cellsList S.oodSt), (vb bs 6, S.oodZ)], RunOut S.spfFs.state [] []⟩,
    fun _ ↦ ⟨fn_idx% «verify_bus_gkr», true,
      [ptr a.2.1, ptr (cG bs), gen ^ S.d, ptr (vb bs 5), ptr (vb bs 1)],
      [(a.2.1, cellsList S.s3.state), (cG bs, S.xsG), (vb bs 5, S.rG.2.1)],
      Tables.VbgOutP S.s4.state (ptr (cG bs) * gen ^ S.xsG.length) S.rG.2.2⟩,
    Q.vt,
    fun _ ↦ ⟨fn_idx% «verify_sub_loop0», decide (S.τ ≠ 0), [1, gen ^ S.τ, ptr (vb bs 13), ptr (vb bs 9)],
      [(vb bs 9, S.kPt.take S.τ), (vb bs 13, S.kPt.take S.τ)], Returns []⟩,
    fun pv ↦ ⟨fn_idx% «keccak_claims», true,
      [ptr (stAt (vtRes pv) 0), ptr (S.cL bs), ptr (vb bs 14)],
      [(stAt (vtRes pv) 0, cellsList S.vtSt), (S.cL bs, S.kOuts ++ S.kIns), (vb bs 14, S.kcWs)],
      RunOut S.kcSt [] [dot (kcEs S.vtSt) S.kIns, dot (kcCs S.vtSt) S.kOuts]⟩,
    fun pv ↦ ⟨fn_idx% «verify_keccak», true,
      [ptr (stAt (kcRes pv) 0), ptr (S.cK bs), gen ^ S.τ, ptr (vb bs 13), ptr (vb bs 14),
        dot (kcEs S.vtSt) S.kIns, dot (kcCs S.vtSt) S.kOuts,
        ptr (vb bs 11), ptr (vb bs 12), ptr (vb bs 1)],
      [(stAt (kcRes pv) 0, cellsList S.kcSt), (S.cK bs, S.xsKk),
        (vb bs 13, S.kPt.take S.τ ++ ((⟨S.kcSt, []⟩ : Fs).squeezeN 1).1),
        (vb bs 14, S.kcWs), (vb bs 11, S.kc.2.1), (vb bs 12, S.kc.2.2)],
      StOut S.s6.perm [] [ptr (S.cK bs) * gen ^ S.xsKk.length, S.s6.squeeze.1]⟩,
    fun _ ↦ ⟨fn_idx% «ring_switch_target», true, [ptr (vb bs 12), ptr (vb bs 15)],
      [(vb bs 12, S.kc.2.2), (vb bs 15, S.rchs)], fun rets _ ↦ rets = [S.rs.1]⟩,
    Q.os,
    Q.term]

theorem kids_length (sqE : ℕ) (a : ℕ × ℕ × ℕ) (Q : VsKidSlots) :
    (S.kids bs sqE a Q).length = 14 := rfl
end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
