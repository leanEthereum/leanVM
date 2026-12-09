/-
  LeanVM.Guest.B1.VerifySub.H.Kids

  `verify_sub`'s fifteen callees on an honest child, each a `KidD`: their ids, arguments, words
  read and results, from the child's segments (`ChildSegs`) and the Keccak phase's two runs
  (`ChildSegs`' `runSh`, `runKk`).
-/

module

public import LeanVM.Guest.B1.VerifySub.Segments
public import LeanVM.Guest.B1.VerifySub.Template
public import LeanVM.Guest.B1.VerifySub.Sizes
public import LeanVM.Guest.B1.Terminal.KidsDep
public import LeanVM.Guest.B1.Placement.CertifyAt
public import LeanVM.Guest.B1.Gkr.VbgCpl
public import LeanVM.Guest.B1.KeccakGkr.WinTab
public import LeanVM.Guest.B1.Shift.Layout
public import LeanVM.Guest.B1.Bits.Log2Placed
public import LeanVM.Guest.B1.VerifySub.WordsB
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts

/-!
# The callees

On the own buffers' first words `bs` (allocation order, `vb bs i`) and the exponent tables at `sqE`
(`vsExpLin`, the window tables at `sqE + winTabAt`), the callees in call order:

0, 1. `g_power_of_word` on the rate's and the memory's log's words;
2. `log2_ceil_in_the_exponent__L0_L34` on the push blocks' total `g^pushT`: the bus depth;
3. `certify_placement` on `kappa_base`;
4. `log2_ceil_in_the_exponent__L16_L34` on the stack's total: `g^m`;
5. `squeeze_point_from__L{m}`: the out-of-domain point;
6. `opening_message__L1_L1`: the point's value and the bus grind's nonce; it returns the bus
   grind's challenge, its cell, a token and the cursor past the nonce;
7. `bus_grind_check__L{d - 20}` on the nonce's word;
8. `verify_bus_gkr` on the stream past the out-of-domain and bus words;
9. `verify_tables`;
10. `verify_shift` on the tables' `KECCAK` claims (`ChildSegs.runSh`);
11. `verify_keccak` from the shift's end, its input words' value waiting (`ChildSegs.runKk`);
12. `ring_switch_target` on the slices and the ring map's challenges;
13. `open_stacked`'s arm of the stack log;
14. `check_opening_terminal`.

Token words are free (option T): a token the caller makes is `tk i`, a callee's comes from its
results (`pv`); every other argument is the honest value, which the callees' `Out`s pin.
`verify_tables`', `open_stacked`'s and the terminal's callees are the slots of `VsKidSlots`
(`H/Slots`' `honQ` on an honest child).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

/-- Buffer `i`'s first word. -/
def vb (bs : List ℕ) (i : ℕ) : ℕ := bs.getD i 0

/-- The callees whose completeness their owners state: `verify_tables`, `open_stacked`, the
terminal. -/
structure VsKidSlots where
  vt : KidD
  os : KidD
  term : KidD

/-- The `KECCAK` table's claims `verifyShift` takes: their point and the output, input and
previous-row words' values. -/
def shiftIn (claims : List ColumnClaim) : List E × List E × List E × List E :=
  let virt := keccakVirt claims
  let values := virt.map (·.value)
  ((virt.headD default).point, (List.range keccakOutputWords).map fun w ↦ values.getD w 0,
    (List.range keccakInputWords).map fun v ↦ values.getD (keccakInw - keccakOut + v) 0,
    (List.range keccakPrevWords.length).map fun p ↦ values.getD (keccakPrev - keccakOut + p) 0)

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

/-- The shift's cursor, the reduction's, the ring switch's, the opening's. -/
def cSh : ℕ := S.cT bs + S.xsT.length
def cK : ℕ := S.cSh bs + S.xsSh.length
def cR : ℕ := S.cSh bs + S.xsK.length
def cW : ℕ := S.cR bs + S.xsR.length

/-! ## The callees -/

/-- `verify_bus_gkr`'s result among the results before. -/
def gkRes (pv : List (List E × Main.Layout)) : List E × Main.Layout := pv.getD 8 ([], [])

/-- `verify_tables`' results among the results before. -/
def vtRes (pv : List (List E × Main.Layout)) : List E := (pv.getD 9 ([], [])).1

/-- `verify_shift`'s results among the results before. -/
def shRes (pv : List (List E × Main.Layout)) : List E := (pv.getD 10 ([], [])).1

/-- **`verify_sub`'s callees on an honest child**: `bs` its buffers in `vsAllocVars`' order (`zeta` 5,
`chi` 9, `z_vals` 12, `slices` 13, `rho` 14, `shift_weights` 15, the ring map 16), `sqE` the exponent tables, `tk`
the tokens it makes (`0` the out-of-domain grind's, `1` the bus challenges', `2` the opening's),
`Q` the slots its owners fill. -/
noncomputable def kids (sqE : ℕ) (tk : ℕ → E) (Q : VsKidSlots) : List KidD :=
  [fun _ ↦ ⟨fn_idx% «g_power_of_word», true, [eOfNat S.rate], [], Returns [gen ^ S.rate]⟩,
    fun _ ↦ ⟨fn_idx% «g_power_of_word», true, [eOfNat S.logMem], [], Returns [gen ^ S.logMem]⟩,
    fun _ ↦ ⟨fn_idx% «log2_ceil_in_the_exponent__L0_L34», true, [gen ^ S.pushT, ptr sqE], log2Lin sqE,
      Returns [gen ^ max 0 (log2Ceil S.pushT)]⟩,
    fun _ ↦ ⟨fn_idx% «certify_placement», true, [ptr (vb bs 4), ptr sqE],
      Tables.cpLin S.logMem S.hs (vb bs 4) sqE, Tables.cpOut S.logMem S.hs⟩,
    fun _ ↦ ⟨fn_idx% «log2_ceil_in_the_exponent__L16_L34», true,
      [gen ^ Tables.stackTotal S.kappas, ptr sqE], log2Lin sqE,
      Returns [gen ^ max 16 (log2Ceil (Tables.stackTotal S.kappas))]⟩,
    fun _ ↦ ⟨squeezeNames.getD (S.μs - 20) 0, true, [tk 0, challengeOf S.oodSt, ptr (vb bs 6)],
      [(vb bs 6, S.oodZ)], fun rets _ ↦ rets.length = 1⟩,
    fun pv ↦ ⟨fn_idx% «opening_message__L1_L1», true,
      [(pv.getD 5 ([], [])).1.getD 0 0, ptr (vb bs 1) * gen ^ 11, ptr (vb bs 7)],
      [(vb bs 1 + 11, [S.oodV, S.busN]), (vb bs 7, [S.oodV])], fun rets _ ↦ rets.length = 4 ∧
        rets.getD 0 0 = challengeOf (S.s2.nonceState S.busN) ∧ rets.getD 1 0 = powCell (S.s2.nonceState S.busN) ∧
        rets.getD 3 0 = ptr (cG bs)⟩,
    fun _ ↦ ⟨busGrindNames.getD (S.d - 20) 0, true,
      [powCell (S.s2.nonceState S.busN), ptr sqE * gen ^ winTabAt], vsExpLin sqE, Returns [0]⟩,
    fun _ ↦ ⟨fn_idx% «verify_bus_gkr», true,
      [tk 1, ptr (cG bs), gen ^ S.d, ptr (vb bs 5), ptr sqE * gen ^ winTabAt, ptr (vb bs 1)],
      [(cG bs, S.xsG), (vb bs 5, S.rG.2.1)],
      Tables.VbgOut (tk 2) (ptr (cG bs) * gen ^ S.xsG.length) S.rG.2.2⟩,
    Q.vt,
    fun pv ↦ ⟨fn_idx% «verify_shift», true,
      [(vtRes pv).getD 0 0, ptr (S.cSh bs), gen ^ S.τ, ptr (vb bs 9), ptr (S.cL bs),
        ptr (vb bs 14), ptr (vb bs 15), ptr sqE * gen ^ winTabAt],
      [(S.cSh bs, S.xsSh), (vb bs 9, (shiftIn S.claims).1),
        (S.cL bs, (shiftIn S.claims).2.1 ++ (shiftIn S.claims).2.2.2 ++ (shiftIn S.claims).2.2.1),
        (vb bs 14, S.sh.1), (vb bs 15, vshWts S.s5.state (shiftIn S.claims).1 S.sh.1)],
      Returns [tk 3, ptr (S.cSh bs) * gen ^ S.xsSh.length, S.sh.2.2.2, S.sh.2.1.2]⟩,
    fun pv ↦ ⟨fn_idx% «verify_keccak», true,
      [(shRes pv).getD 0 0, ptr (S.cK bs), gen ^ S.τ, ptr (vb bs 14), ptr (vb bs 15),
        S.sh.2.2.2, S.sh.2.1.2, ptr (vb bs 12), ptr (vb bs 13),
        ptr (sqE + winTabAt), ptr (vb bs 1)],
      [(S.cK bs, S.xsKk), (vb bs 14, S.sh.1 ++ ((⟨S.sSh.state, [(S.sh.2.2.2, dsObserve)]⟩ : Fs).squeezeN 1).1),
        (vb bs 15, vshWts S.s5.state (shiftIn S.claims).1 S.sh.1), (vb bs 12, S.kc.2.1),
        (vb bs 13, S.kc.2.2), (sqE + winTabAt, winTabWords)],
      Returns [tk 4, ptr (S.cK bs) * gen ^ S.xsKk.length]⟩,
    fun _ ↦ ⟨fn_idx% «ring_switch_target», true, [ptr (vb bs 13), ptr (vb bs 16)],
      [(vb bs 13, S.kc.2.2), (vb bs 16, S.rchs)], fun rets _ ↦ rets = [S.rs.1]⟩,
    Q.os,
    Q.term]

theorem kids_length (sqE : ℕ) (tk : ℕ → E) (Q : VsKidSlots) :
    (S.kids bs sqE tk Q).length = 15 := rfl

end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
