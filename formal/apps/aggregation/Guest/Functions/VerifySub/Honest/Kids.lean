/-
  Guest.Functions.VerifySub.Honest.Kids

  `verify_sub`'s sixteen callees on an honest child, each a `KidD`: their ids, arguments, words
  read and results, from the child's segments (`ChildSegs`), the sponge states its three frame runs hold.
-/

module

public import Guest.Functions.VerifySub.Honest.VtH
public import Guest.Functions.VerifySub.Sizes
public import Guest.Functions.Terminal.KidsDep
public import Guest.Functions.Gkr.VbgAtP
public import Guest.Functions.KeccakClaims.CompleteAt
public import Guest.Functions.FiatShamir.Message
public import Guest.Functions.KeccakGkr.WinTab
public import Guest.Functions.Bits.Tables
public import Guest.Functions.Bits.BusGrind
public import Guest.Functions.Common.Spec
public import Guest.Functions.Placement.InterfaceP
public import Guest.Data.NameStrings
public import Guest.GuestConst
import Guest.Data.Consts

/-!
# The callees

On the own buffers' first words `bs` (allocation order, `vb bs i`), the exponent tables at `sqE`
(`vsExpLin`, the window tables at `sqE + winTabAt`) and the frame runs `a` (`frameAddr`s `.n 370`, `.n 602`,
`.n 2043`: the states `squeeze_point_from`, `verify_bus_gkr` and `open_stacked` start from), the callees in call
order:

0, 1. `g_power_of_word` on the rate's and the memory's log's words;
2. `log2_ceil_in_the_exponent__L0_L34` on the push blocks' total `g^pushT`: the bus depth;
3. `certify_placement` on `kappa_base` (a slot);
4. `log2_ceil_in_the_exponent__L16_L34` on the stack's total: `g^m`;
5. `squeeze_point_from__L{m}` from the out-of-domain grind's state: the out-of-domain point;
6. `opening_message__L1_L1` from the state the squeezes leave: the point's value and the bus grind's nonce;
   it returns the bus grind's challenge, its cell, the grind's state and the cursor past the nonce;
7. `bus_grind_check__L{d - 20}` on the nonce's word;
8. `verify_bus_gkr` from the bus challenges' state, on the stream past the out-of-domain and bus words;
9. `verify_tables`;
10. `verify_sub_loop0`: the point's first `τ` coordinates copied to `rho`;
11. `keccak_claims` from the state `verify_tables` returns, on the `KECCAK` table's claims;
12. `verify_keccak` from the state `keccak_claims` returns;
13. `ring_switch_target` on the slices and the ring map's challenges;
14. `open_stacked`'s arm of the stack log;
15. `check_opening_terminal`.

A callee starting from a state a callee before it returned reads that state's run at the address the
earlier callee's result names (`stAt`), holding the honest state; `squeeze_point_from`, `opening_message`
and `keccak_claims` return exactly the honest state's run (`RunOut`). `certify_placement`, `verify_tables`, `open_stacked` and the terminal are
the slots of `VsKidSlots` (`H/Slots`' `honQ` on an honest child).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Protocol.Verifier LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common Common.Parameters
open LeanVM.Protocol Snark LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier Iop Pcs.Verifier Common Common.KeccakHash Common.Parameters
  Common.Transcript
open LeanVM.Node LeanVM.Guest.Memory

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

/-- The out-of-domain grind's nonce and the point's value; the bus grind's nonce. -/
def oodN : E := S.xsO.getD 0 0
def oodV : E := S.xsO.getD 1 0
def busN : E := S.xsB.getD 0 0

/-- The sponge the out-of-domain grind starts from: the root's two words absorbed. -/
def sR : Fs := (S.s1.absorb S.x0 dsObserve).absorb S.x1 dsObserve

/-- The out-of-domain grind's permutation. -/
def oodSt : KeccakState := S.sR.nonceState S.oodN

/-- The out-of-domain point: the grind's challenge, then `m - 1` squeezes. -/
def oodZ : List E := challengeOf S.oodSt :: ((⟨S.oodSt, []⟩ : Fs).squeezeN (S.μs - 1)).1

/-- The batching challenge. -/
def lam : E := S.s7.squeeze.1

/-- The ring map's grind's nonce, permutation and challenges. -/
def ringN : E := S.xsR.getD 0 0
def ringSt : KeccakState := S.s6.nonceState S.ringN
def rchs : List E := challengeOf S.ringSt :: ((⟨S.ringSt, []⟩ : Fs).squeezeN 15).1

/-- The out-of-domain squeezes' end: the state `opening_message` starts from. -/
def spfFs : Fs := ((⟨S.oodSt, []⟩ : Fs).squeezeN (S.μs - 1)).2

/-- The bus grind's permutation: the state `opening_message` returns. -/
def busSt : KeccakState := omState ⟨S.spfFs.state, []⟩ [S.oodV] (some S.busN)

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

/-- The GKR's cursor: past the announced words, the root, the two grinds' nonces and the value. -/
def cG : ℕ := vb bs 1 + 13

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
def vtRes (pv : List (List E × Main.Layout)) : List E × Main.Layout := pv.getD 9 ([], [])

/-- `keccak_claims`' result among the results before. -/
def kcRes (pv : List (List E × Main.Layout)) : List E × Main.Layout := pv.getD 11 ([], [])

/-- **`verify_sub`'s callees on an honest child**: `bs` its buffers in `vsAllocVars`' order (`zeta` 5,
`ood_z` 6, `ood_value` 7, `chi` 9, `z_vals` 12, `slices` 13, `rho` 14, `word_weights` 15, the ring map 16),
`sqE` the exponent tables, `a` its three frame runs, `Q` the slots its owners fill. -/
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
    fun pv ↦ ⟨fn_idx% «opening_message__L1_L1», true,
      [ptr (stAt (pv.getD 5 ([], [])) 0), ptr (vb bs 1) * gen ^ 11, ptr (vb bs 7)],
      [(stAt (pv.getD 5 ([], [])) 0, cellsList S.spfFs.state), (vb bs 1 + 11, [S.oodV, S.busN]),
        (vb bs 7, [S.oodV])],
      RunOut S.busSt [challengeOf S.busSt, powCell S.busSt] [ptr (cG bs)]⟩,
    fun _ ↦ ⟨busGrindName (S.d - 20), true,
      [powCell S.busSt, ptr sqE * gen ^ winTabAt], vsExpLin sqE, Returns [0]⟩,
    fun _ ↦ ⟨fn_idx% «verify_bus_gkr», true,
      [ptr a.2.1, ptr (cG bs), gen ^ S.d, ptr (vb bs 5), ptr sqE * gen ^ winTabAt, ptr (vb bs 1)],
      [(a.2.1, cellsList S.s3.state), (cG bs, S.xsG), (vb bs 5, S.rG.2.1)],
      Tables.VbgOutP S.s4.state (ptr (cG bs) * gen ^ S.xsG.length) S.rG.2.2⟩,
    Q.vt,
    fun _ ↦ ⟨fn_idx% «verify_sub_loop0», decide (S.τ ≠ 0), [1, gen ^ S.τ, ptr (vb bs 14), ptr (vb bs 9)],
      [(vb bs 9, S.kPt.take S.τ), (vb bs 14, S.kPt.take S.τ)], Returns []⟩,
    fun pv ↦ ⟨fn_idx% «keccak_claims», true,
      [ptr (stAt (vtRes pv) 0), ptr (S.cL bs), ptr (vb bs 15)],
      [(stAt (vtRes pv) 0, cellsList S.vtSt), (S.cL bs, S.kOuts ++ S.kIns), (vb bs 15, S.kcWs)],
      RunOut S.kcSt [] [dot (kcEs S.vtSt) S.kIns, dot (kcCs S.vtSt) S.kOuts]⟩,
    fun pv ↦ ⟨fn_idx% «verify_keccak», true,
      [ptr (stAt (kcRes pv) 0), ptr (S.cK bs), gen ^ S.τ, ptr (vb bs 14), ptr (vb bs 15),
        dot (kcEs S.vtSt) S.kIns, dot (kcCs S.vtSt) S.kOuts,
        ptr (vb bs 12), ptr (vb bs 13), ptr (sqE + winTabAt), ptr (vb bs 1)],
      [(stAt (kcRes pv) 0, cellsList S.kcSt), (S.cK bs, S.xsKk),
        (vb bs 14, S.kPt.take S.τ ++ ((⟨S.kcSt, []⟩ : Fs).squeezeN 1).1),
        (vb bs 15, S.kcWs), (vb bs 12, S.kc.2.1), (vb bs 13, S.kc.2.2),
        (sqE + winTabAt, winTabWords)],
      StOut S.s6.perm [] [ptr (S.cK bs) * gen ^ S.xsKk.length]⟩,
    fun _ ↦ ⟨fn_idx% «ring_switch_target», true, [ptr (vb bs 13), ptr (vb bs 16)],
      [(vb bs 13, S.kc.2.2), (vb bs 16, S.rchs)], fun rets _ ↦ rets = [S.rs.1]⟩,
    Q.os,
    Q.term]

theorem kids_length (sqE : ℕ) (a : ℕ × ℕ × ℕ) (Q : VsKidSlots) :
    (S.kids bs sqE a Q).length = 16 := rfl

end ChildSegs

end
end LeanVM.Guest.Functions.VerifySub
