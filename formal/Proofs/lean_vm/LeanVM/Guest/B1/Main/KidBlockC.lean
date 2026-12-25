/-
  LeanVM.Guest.B1.Main.KidBlockC

  `main_loop7`'s block (a child's statement) on its honest valuation: the block evaluated (`Fwd.ev`) on the
  loop's words, the hints and the calls' returns the honest ones; its atoms hold and its words.
-/

module

import LeanVM.Guest.B1.Da.LevelsComplete
import LeanVM.Guest.B1.Digest.PairComplete
public import LeanVM.Guest.B1.Fwd.Eval
public import LeanVM.Guest.B1.Main.KidStatements
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop7
import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.B1.Fwd.Canon
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.KernelLit
public import LeanVM.Guest.Memory.LowDef
public import LeanVM.Guest.B1.Digest.Steps
public import LeanVM.Guest.B1.Sig.Decide
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.Ring

/-!
# A child's block, completely

`kidStW`: the oracle of the block's hints and calls' returns (the counts `g^ex`, `g^es`, `g^ep`, the three claim lists' digests, the statement's digest). `kidSt_core`: on a memory defined below `2^κ` holding `written[x]`, the child's DA digest's two cells at `da_digests·x²`, the statement's digest at `child_pi·x²` and `written[x·g]`, the counts below its size (`assert_gpow`), every atom of the block holds on `kidStσ`, with its words (`KidStVals`).
-/

/-!
# A child's block, evaluated

`kidStPre`: `main_loop7`'s statements before its tail call (`kidSt_body`). `kidStCOk`: the evaluator's pattern (`chk`), the stores (`kidStS`: the statement's digest's two cells into `child_pi`, the next running count), every side condition a load of `written[x]` or of the child's DA digest's two hinted cells, a store, or a load through one of the child's three counts (`assert_gpow`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Core LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.Digest

@[expose] public section

theorem kidSt_params : (fn% «main_loop7»).params = (List.range 17).map V.n := by
  decide +kernel

/-- `main_loop7`'s stores. -/
def kidStS : List Atom :=
  [.load (.n (val% «main_loop7» "pi_0")) (.n (val% «main_loop7» "s19#0")) 0, .load (.n (val% «main_loop7» "pi_1")) (.n (val% «main_loop7» "s20#0")) 1, .load (.n (val% «main_loop7» "s21#0")) (.n (val% «main_loop7» "s21#1")) 1]

/-- The calls of the block. -/
def kidStCalls : List Stmt :=
  [.call fn_idx% «child_claim_list_digest» [.n (val% «main_loop7» "lx_table"), .n (val% «main_loop7» "cover"), .n (val% «main_loop7» "base"), .n (val% «main_loop7» "lx_slots_g"), .n (val% «main_loop7» "child_meta[0]")] [.n (val% «main_loop7» "cx_0"), .n (val% «main_loop7» "cx_1")],
    .call fn_idx% «child_claim_list_digest» [.n (val% «main_loop7» "lean_sphincs_table"), .n (val% «main_loop7» "sp_cover"), .n (val% «main_loop7» "cs_0~2"), .n (val% «main_loop7» "lean_sphincs_slots_g"), .n (val% «main_loop7» "child_meta[1]")] [.n (val% «main_loop7» "cs_0"), .n (val% «main_loop7» "cs_1")],
    .call fn_idx% «child_claim_list_digest» [.n (val% «main_loop7» "pc_table"), .n (val% «main_loop7» "pc_cover"), .n (val% «main_loop7» "cp_0~3"), .n (val% «main_loop7» "pc_slots_g"), .n (val% «main_loop7» "child_meta[2]")] [.n (val% «main_loop7» "cp_0"), .n (val% «main_loop7» "cp_1")],
    .call fn_idx% «statement_digest» [.n (val% «main_loop7» "iv_0"), .n (val% «main_loop7» "iv_1"), .n (val% «main_loop7» "cx_0"), .n (val% «main_loop7» "cx_1"), .n (val% «main_loop7» "cs_0"), .n (val% «main_loop7» "cs_1"), .n (val% «main_loop7» "cp_0"), .n (val% «main_loop7» "cp_1"), .n (val% «main_loop7» "pi_0~2"), .n (val% «main_loop7» "pi_0~3"), .n (val% «main_loop7» "carried")]
      [.n (val% «main_loop7» "pi_0"), .n (val% «main_loop7» "pi_1")]]

/-- **`main_loop7`'s block, evaluated.** -/
def kidStCOk : Bool :=
  (chk 17 (kidStPre ++ [kidStTail, .ret []])).isSome &&
  decide (storesOf 17 (kidStPre ++ [kidStTail, .ret []]) = kidStS) &&
  (atomsIn kidStPre).all (fun a => !needsSide a || decide (a ∈ kidStS) ||
    decide (a = .load (.n (val% «main_loop7» "base")) (.n (val% «main_loop7» "base~0")) 0) || decide (a = .load (.n (val% «main_loop7» "pi_0~2")) (.n (val% «main_loop7» "child_da")) 0) ||
    decide (a = .load (.n (val% «main_loop7» "pi_0~3")) (.n (val% «main_loop7» "child_da")) 1) || decide (a = .touch (.n (val% «main_loop7» "s6#0")) (.n (val% «main_loop7» "child_meta[0]"))) ||
    decide (a = .touch (.n (val% «main_loop7» "s7#0")) (.n (val% «main_loop7» "child_meta[1]"))) || decide (a = .touch (.n (val% «main_loop7» "s8#0")) (.n (val% «main_loop7» "child_meta[2]")))) &&
  kidStCalls.all (fun c => kidStPre.any (stmtEqb · c))

theorem kidStC_ok : kidStCOk = true := by decide +kernel

end
end LeanVM.Guest.B1.Main

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Da (good_mul good_load)
open LeanVM.Guest.B1 (LowDef)

@[expose] public section

private theorem load_holds_of {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {d p : V} {o : ℕ}
    {v : E} (hS : Atom.load d p o ∉ S) (hg : Good rd S w σ (.load d p o)) (hv : LoadHolds rd (σ p) o v) :
    (Atom.load d p o).Holds rd σ := by
  rcases hg with h | h
  · exact absurd h hS
  · show LoadHolds rd (σ p) o (σ d)
    rw [h, Digest.rdAt_of_load hv]; exact hv

private theorem touch_holds_of {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {t p : V} {v : E}
    (hg : Good rd S w σ (.touch t p)) (hv : LoadHolds rd (σ p) 0 v) : (Atom.touch t p).Holds rd σ := by
  have h : σ t = rdAt rd (σ p) 0 := hg
  show LoadHolds rd (σ p) 0 (σ t)
  rw [h, Digest.rdAt_of_load hv]; exact hv

/-- The oracle of `main_loop7`'s block: the child's three counts, its three lists' digests, its statement's digest. -/
def kidStW (ex es ep : ℕ) (cx0 cx1 cs0 cs1 cp0 cp1 p0 p1 : E) (j : ℕ) : E :=
  if j = (val% «main_loop7» "child_meta[0]") then gen ^ ex else if j = (val% «main_loop7» "child_meta[1]") then gen ^ es
  else if j = (val% «main_loop7» "child_meta[2]") then gen ^ ep
  else if j = (val% «main_loop7» "cx_0") then cx0 else if j = (val% «main_loop7» "cx_1") then cx1
  else if j = (val% «main_loop7» "cs_0") then cs0 else if j = (val% «main_loop7» "cs_1") then cs1
  else if j = (val% «main_loop7» "cp_0") then cp0 else if j = (val% «main_loop7» "cp_1") then cp1
  else if j = (val% «main_loop7» "pi_0") then p0 else if j = (val% «main_loop7» "pi_1") then p1
  else 0

/-- `main_loop7`'s body. -/
def kidStBody : List Stmt := kidStPre ⧺ [kidStTail, .ret []]

/-- `main_loop7`'s honest valuation. -/
noncomputable def kidStσ (rd : Reader) (args : List E) (w : ℕ → E) : Val :=
  B1.Val.ofArgs (ev rd w args kidStBody)

/-- **The words of a child's block**: its atoms hold, its parameters are the arguments, and the words the proofs read. `aBase`, `vBase`: the running count's address and value. `vEx`, `vEs`, `vEp`, `vNsub`: the three counts and their product. `vCx0` to `vCp1`: the three lists' digests. `vSBase`, `vPBase`: the first marks of the leanSPHINCS and the leanPCS lists. `vCarried`, `vDa`: the carried claim's and the DA digest's pointers. `vD0`, `vD1`, `vP0`, `vP1`: the DA digest's and the statement's digest's cells. `aPi0`, `aPi1`, `aNext`: the addresses of the statement's digest and of the next running count. `vGuard`, `vNext`: the tail call's guard and counter. -/
structure KidStVals (rd : Reader) (σ : Val) (args : List E) (c ex es ep : ℕ)
    (base cx0 cx1 cs0 cs1 cp0 cp1 d0 d1 p0 p1 : E) : Prop where
  atoms : ∀ a ∈ atomsIn kidStPre, a.Holds rd σ
  par : ∀ i < (val% «main_loop7» "base~0"), σ (.n i) = args.getD i 0
  aBase : σ (.n (val% «main_loop7» "base~0")) = args.getD 2 0 * gen ^ c
  vBase : σ (.n (val% «main_loop7» "base")) = base
  vEx : σ (.n (val% «main_loop7» "child_meta[0]")) = gen ^ ex
  vEs : σ (.n (val% «main_loop7» "child_meta[1]")) = gen ^ es
  vEp : σ (.n (val% «main_loop7» "child_meta[2]")) = gen ^ ep
  vNsub : σ (.n (val% «main_loop7» "nsub_g")) = gen ^ ex * gen ^ es * gen ^ ep
  vCx0 : σ (.n (val% «main_loop7» "cx_0")) = cx0
  vCx1 : σ (.n (val% «main_loop7» "cx_1")) = cx1
  vSBase : σ (.n (val% «main_loop7» "cs_0~2")) = base * gen ^ ex
  vCs0 : σ (.n (val% «main_loop7» "cs_0")) = cs0
  vCs1 : σ (.n (val% «main_loop7» "cs_1")) = cs1
  vPBase : σ (.n (val% «main_loop7» "cp_0~3")) = base * gen ^ ex * gen ^ es
  vCp0 : σ (.n (val% «main_loop7» "cp_0")) = cp0
  vCp1 : σ (.n (val% «main_loop7» "cp_1")) = cp1
  vCarried : σ (.n (val% «main_loop7» "carried")) = args.getD 12 0 * gen ^ (24 * c)
  vDa : σ (.n (val% «main_loop7» "child_da")) = args.getD 13 0 * (gen ^ c * gen ^ c)
  vD0 : σ (.n (val% «main_loop7» "pi_0~2")) = d0
  vD1 : σ (.n (val% «main_loop7» "pi_0~3")) = d1
  vP0 : σ (.n (val% «main_loop7» "pi_0")) = p0
  vP1 : σ (.n (val% «main_loop7» "pi_1")) = p1
  aPi0 : σ (.n (val% «main_loop7» "s19#0")) = args.getD 16 0 * (gen ^ c * gen ^ c)
  aPi1 : σ (.n (val% «main_loop7» "s20#0")) = args.getD 16 0 * (gen ^ c * gen ^ c)
  aNext : σ (.n (val% «main_loop7» "s21#1")) = args.getD 2 0 * gen ^ c
  vGuard : σ (.n (val% «main_loop7» "s23#2")) = gen ^ (c + 1) + args.getD 1 0
  vNext : σ (.n (val% «main_loop7» "s23#4")) = gen ^ (c + 1)

theorem low_load {κ : ℕ} {rd : Reader} (hlow : LowDef κ rd) {e : ℕ} (he : e < 2 ^ κ) :
    LoadHolds rd (gen ^ e) 0 (rdAt rd (gen ^ e) 0) := by
  have := B1.loadHolds_low hlow he
  rw [← gen_pow_eq_ofK] at this
  rw [rdAt, show (gen ^ e).limb 0 * addressOfIndex 0 = addressOfIndex e by
    rw [Da.limb0_gen_pow_mul, Nat.add_zero]]
  exact this

/-- **A child's block holds** on its honest valuation. -/
theorem kidSt_core {κ : ℕ} {rd : Reader} (hlow : LowDef κ rd) {c : ℕ}
    {N written lxt cover lxs lst spc lss pct pcc pcs carried dadig s0 s1 cpi : E}
    {ex es ep : ℕ} {base cx0 cx1 cs0 cs1 cp0 cp1 d0 d1 p0 p1 : E}
    (hex : ex < 2 ^ κ) (hes : es < 2 ^ κ) (hep : ep < 2 ^ κ)
    (hbase : LoadHolds rd (written * gen ^ c) 0 base)
    (hda0 : LoadHolds rd (dadig * (gen ^ c * gen ^ c)) 0 d0)
    (hda1 : LoadHolds rd (dadig * (gen ^ c * gen ^ c)) 1 d1)
    (hpi0 : LoadHolds rd (cpi * (gen ^ c * gen ^ c)) 0 p0)
    (hpi1 : LoadHolds rd (cpi * (gen ^ c * gen ^ c)) 1 p1)
    (hnext : LoadHolds rd (written * gen ^ c) 1 (base * (gen ^ ex * gen ^ es * gen ^ ep))) :
    KidStVals rd (kidStσ rd [gen ^ c, N, written, lxt, cover, lxs, lst, spc, lss, pct, pcc, pcs, carried, dadig,
        s0, s1, cpi] (kidStW ex es ep cx0 cx1 cs0 cs1 cp0 cp1 p0 p1))
      [gen ^ c, N, written, lxt, cover, lxs, lst, spc, lss, pct, pcc, pcs, carried, dadig,
        s0, s1, cpi] c ex es ep base cx0 cx1 cs0 cs1 cp0 cp1 d0 d1 p0 p1 := by
  have hok := kidStC_ok
  unfold kidStCOk at hok
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨c', hchk⟩, hst⟩, hneeds⟩, hcalls⟩ := hok
  set args : List E := [gen ^ c, N, written, lxt, cover, lxs, lst, spc, lss, pct, pcc, pcs, carried, dadig,
    s0, s1, cpi] with hargs
  set w := kidStW ex es ep cx0 cx1 cs0 cs1 cp0 cp1 p0 p1 with hw
  set σ := kidStσ rd args w with hσ
  obtain ⟨-, -, hgs⟩ := ev_spec rd w kidStBody args hchk
  rw [show args.length = 17 from rfl, show kidStBody = kidStPre ++ [kidStTail, .ret []] from rfl, hst] at hgs
  have hg : ∀ a ∈ atomsIn kidStPre, Good rd kidStS w σ a := fun a ha =>
    hgs (.atom a) (List.mem_append_left _ (Digest.atom_mem_of_atomsIn ha))
  have par : ∀ i < (val% «main_loop7» "base~0"), σ (.n i) = args.getD i 0 := fun i hi =>
    ev_params rd w (l := args) hchk (by simpa [hargs] using hi)
  have hmem : ∀ a : Atom, decide (a ∈ atomsIn kidStPre) = true → Good rd kidStS w σ a :=
    fun a ha => hg a (of_decide_eq_true ha)
  -- the words
  have e0 : σ (.n (val% «main_loop7» "xc")) = gen ^ c := par 0 (by omega)
  have p2 : σ (.n (val% «main_loop7» "written")) = written := par 2 (by omega)
  have p13 : σ (.n (val% «main_loop7» "da_digests")) = dadig := par 13 (by omega)
  have p16 : σ (.n (val% «main_loop7» "child_pi")) = cpi := par 16 (by omega)
  have mul' : ∀ {d x y : ℕ}, x < d → y < d → decide (Atom.mul (.n d) (.n x) (.n y) ∈ atomsIn kidStPre) = true →
      σ (.n d) = σ (.n x) * σ (.n y) := fun hx hy h => good_mul hx hy (hmem _ h)
  have aBase : σ (.n (val% «main_loop7» "base~0")) = written * gen ^ c := by
    rw [mul' (d := (val% «main_loop7» "base~0")) (x := (val% «main_loop7» "written")) (y := (val% «main_loop7» "xc")) (by omega) (by omega) (by decide +kernel), p2, e0]
  have hSb : Atom.load (.n (val% «main_loop7» "base")) (.n (val% «main_loop7» "base~0")) 0 ∉ kidStS := by decide
  have vBase : σ (.n (val% «main_loop7» "base")) = base := by
    rw [good_load hSb (hmem _ (by decide +kernel)), aBase, Digest.rdAt_of_load hbase]
  have hmeta := hmem (.hint (.witness "child_meta" (.stack [.n (val% «main_loop7» "child_meta[0]"), .n (val% «main_loop7» "child_meta[1]"), .n (val% «main_loop7» "child_meta[2]")]))) (by decide +kernel)
  have vEx : σ (.n (val% «main_loop7» "child_meta[0]")) = gen ^ ex := hmeta (.n (val% «main_loop7» "child_meta[0]")) (by simp)
  have vEs : σ (.n (val% «main_loop7» "child_meta[1]")) = gen ^ es := hmeta (.n (val% «main_loop7» "child_meta[1]")) (by simp)
  have vEp : σ (.n (val% «main_loop7» "child_meta[2]")) = gen ^ ep := hmeta (.n (val% «main_loop7» "child_meta[2]")) (by simp)
  have vNsub : σ (.n (val% «main_loop7» "nsub_g")) = gen ^ ex * gen ^ es * gen ^ ep := by
    rw [mul' (d := (val% «main_loop7» "nsub_g")) (x := (val% «main_loop7» "nsub_g~0")) (y := (val% «main_loop7» "child_meta[2]")) (by omega) (by omega) (by decide +kernel),
      mul' (d := (val% «main_loop7» "nsub_g~0")) (x := (val% «main_loop7» "child_meta[0]")) (y := (val% «main_loop7» "child_meta[1]")) (by omega) (by omega) (by decide +kernel), vEx, vEs, vEp]
  have hcall : ∀ s ∈ kidStCalls, GoodS rd kidStS w σ s := by
    intro s hs
    obtain ⟨t, ht, he⟩ := List.any_eq_true.mp (hcalls s hs)
    rw [← stmtEqb_sound he]
    exact hgs t (List.mem_append_left _ ht)
  simp only [kidStCalls, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    GoodS] at hcall
  obtain ⟨hcx, hcs, hcp, hsd⟩ := hcall
  have vCx0 : σ (.n (val% «main_loop7» "cx_0")) = cx0 := hcx.1
  have vCx1 : σ (.n (val% «main_loop7» "cx_1")) = cx1 := hcx.2
  have vCs0 : σ (.n (val% «main_loop7» "cs_0")) = cs0 := hcs.1
  have vCs1 : σ (.n (val% «main_loop7» "cs_1")) = cs1 := hcs.2
  have vCp0 : σ (.n (val% «main_loop7» "cp_0")) = cp0 := hcp.1
  have vCp1 : σ (.n (val% «main_loop7» "cp_1")) = cp1 := hcp.2
  have vP0 : σ (.n (val% «main_loop7» "pi_0")) = p0 := hsd.1
  have vP1 : σ (.n (val% «main_loop7» "pi_1")) = p1 := hsd.2
  have vSBase : σ (.n (val% «main_loop7» "cs_0~2")) = base * gen ^ ex := by
    rw [mul' (d := (val% «main_loop7» "cs_0~2")) (x := (val% «main_loop7» "base")) (y := (val% «main_loop7» "child_meta[0]")) (by omega) (by omega) (by decide +kernel), vBase, vEx]
  have vPBase : σ (.n (val% «main_loop7» "cp_0~3")) = base * gen ^ ex * gen ^ es := by
    rw [mul' (d := (val% «main_loop7» "cp_0~3")) (x := (val% «main_loop7» "cp_0~2")) (y := (val% «main_loop7» "child_meta[1]")) (by omega) (by omega) (by decide +kernel),
      mul' (d := (val% «main_loop7» "cp_0~2")) (x := (val% «main_loop7» "base")) (y := (val% «main_loop7» "child_meta[0]")) (by omega) (by omega) (by decide +kernel), vBase, vEx, vEs]
  have c0 := mul' (d := (val% «main_loop7» "carried~0")) (x := (val% «main_loop7» "xc")) (y := (val% «main_loop7» "xc")) (by omega) (by omega) (by decide +kernel)
  have c1 := mul' (d := (val% «main_loop7» "carried~1")) (x := (val% «main_loop7» "carried~0")) (y := (val% «main_loop7» "xc")) (by omega) (by omega) (by decide +kernel)
  have c2 := mul' (d := (val% «main_loop7» "carried~2")) (x := (val% «main_loop7» "carried~1")) (y := (val% «main_loop7» "carried~1")) (by omega) (by omega) (by decide +kernel)
  have c3 := mul' (d := (val% «main_loop7» "carried~3")) (x := (val% «main_loop7» "carried~2")) (y := (val% «main_loop7» "carried~2")) (by omega) (by omega) (by decide +kernel)
  have c4 := mul' (d := (val% «main_loop7» "carried~4")) (x := (val% «main_loop7» "carried~3")) (y := (val% «main_loop7» "carried~3")) (by omega) (by omega) (by decide +kernel)
  have vCarried' := mul' (d := (val% «main_loop7» "carried")) (x := (val% «main_loop7» "child_carried")) (y := (val% «main_loop7» "carried~4")) (by omega) (by omega) (by decide +kernel)
  have da0 := mul' (d := (val% «main_loop7» "child_da~0")) (x := (val% «main_loop7» "xc")) (y := (val% «main_loop7» "xc")) (by omega) (by omega) (by decide +kernel)
  have vDa' := mul' (d := (val% «main_loop7» "child_da")) (x := (val% «main_loop7» "da_digests")) (y := (val% «main_loop7» "child_da~0")) (by omega) (by omega) (by decide +kernel)
  have pi := mul' (d := (val% «main_loop7» "pi")) (x := (val% «main_loop7» "xc")) (y := (val% «main_loop7» "xc")) (by omega) (by omega) (by decide +kernel)
  have aPi0' := mul' (d := (val% «main_loop7» "s19#0")) (x := (val% «main_loop7» "child_pi")) (y := (val% «main_loop7» "pi")) (by omega) (by omega) (by decide +kernel)
  have aPi1' := mul' (d := (val% «main_loop7» "s20#0")) (x := (val% «main_loop7» "child_pi")) (y := (val% «main_loop7» "pi")) (by omega) (by omega) (by decide +kernel)
  have next := mul' (d := (val% «main_loop7» "s21#0")) (x := (val% «main_loop7» "base")) (y := (val% «main_loop7» "nsub_g")) (by omega) (by omega) (by decide +kernel)
  have aNext' := mul' (d := (val% «main_loop7» "s21#1")) (x := (val% «main_loop7» "written")) (y := (val% «main_loop7» "xc")) (by omega) (by omega) (by decide +kernel)
  have g1 := mul' (d := (val% «main_loop7» "s23#1")) (x := (val% «main_loop7» "xc")) (y := (val% «main_loop7» "s23#0")) (by omega) (by omega) (by decide +kernel)
  have vNext' := mul' (d := (val% «main_loop7» "s23#4")) (x := (val% «main_loop7» "xc")) (y := (val% «main_loop7» "s23#3")) (by omega) (by omega) (by decide +kernel)
  have g0 : σ (.n (val% «main_loop7» "s23#0")) = word 2 0 := hmem (.const (.n (val% «main_loop7» "s23#0")) (word 2 0)) (by decide +kernel)
  have g3 : σ (.n (val% «main_loop7» "s23#3")) = word 2 0 := hmem (.const (.n (val% «main_loop7» "s23#3")) (word 2 0)) (by decide +kernel)
  have g2 : σ (.n (val% «main_loop7» "s23#2")) = σ (.n (val% «main_loop7» "s23#1")) + σ (.n (val% «main_loop7» "bound")) := hmem (.add (.n (val% «main_loop7» "s23#2")) (.n (val% «main_loop7» "s23#1")) (.n (val% «main_loop7» "bound"))) (by decide +kernel)
  have h24 : σ (.n (val% «main_loop7» "carried~4")) = gen ^ (24 * c) := by
    rw [c4, c3, c2, c1, c0, e0, mul_comm 24 c, pow_mul]; ring
  have vDa : σ (.n (val% «main_loop7» "child_da")) = dadig * (gen ^ c * gen ^ c) := by rw [vDa', da0, p13, e0]
  have hSd0 : Atom.load (.n (val% «main_loop7» "pi_0~2")) (.n (val% «main_loop7» "child_da")) 0 ∉ kidStS := by decide
  have hSd1 : Atom.load (.n (val% «main_loop7» "pi_0~3")) (.n (val% «main_loop7» "child_da")) 1 ∉ kidStS := by decide
  have vD0 : σ (.n (val% «main_loop7» "pi_0~2")) = d0 := by
    rw [good_load hSd0 (hmem _ (by decide +kernel)), vDa, Digest.rdAt_of_load hda0]
  have vD1 : σ (.n (val% «main_loop7» "pi_0~3")) = d1 := by
    rw [good_load hSd1 (hmem _ (by decide +kernel)), vDa, Digest.rdAt_of_load hda1]
  -- the atoms but the stores, then the stores
  have hat : ∀ a ∈ atomsIn kidStPre, a.Holds rd σ := by
    refine atoms_holds_stores (S := kidStS) (w := w) hg
      (fun a ha hnS hns => Or.inl ?_) (fun _ a ha haS => ?_)
    · have := hneeds a ha
      simp only [hns, Bool.true_eq_false, false_or] at this
      rcases this with (((((h | h) | h) | h) | h) | h) | h
      · exact absurd h hnS
      · subst h
        exact load_holds_of hnS (hg _ ha) (by rw [aBase]; exact hbase)
      · subst h
        exact load_holds_of hnS (hg _ ha) (by have h := hda0; rw [← vD0, ← vDa] at h; exact h)
      · subst h
        exact load_holds_of hnS (hg _ ha) (by have h := hda1; rw [← vD1, ← vDa] at h; exact h)
      · subst h
        exact touch_holds_of (hg _ ha) (by rw [vEx]; exact low_load hlow hex)
      · subst h
        exact touch_holds_of (hg _ ha) (by rw [vEs]; exact low_load hlow hes)
      · subst h
        exact touch_holds_of (hg _ ha) (by rw [vEp]; exact low_load hlow hep)
    · simp only [kidStS, List.mem_cons, List.not_mem_nil, or_false] at haS
      rcases haS with rfl | rfl | rfl
      · show LoadHolds rd (σ (.n (val% «main_loop7» "s19#0"))) 0 (σ (.n (val% «main_loop7» "pi_0")))
        rw [aPi0', pi, e0, p16, vP0]; exact hpi0
      · show LoadHolds rd (σ (.n (val% «main_loop7» "s20#0"))) 1 (σ (.n (val% «main_loop7» "pi_1")))
        rw [aPi1', pi, e0, p16, vP1]; exact hpi1
      · show LoadHolds rd (σ (.n (val% «main_loop7» "s21#1"))) 1 (σ (.n (val% «main_loop7» "s21#0")))
        rw [aNext', next, p2, e0, vBase, vNsub]; exact hnext
  refine ⟨hat, par, aBase, vBase, vEx, vEs, vEp, vNsub, vCx0, vCx1, vSBase, vCs0, vCs1, vPBase, vCp0, vCp1, ?_,
    vDa, vD0, vD1, vP0, vP1, by rw [aPi0', pi, e0, p16]; rfl, by rw [aPi1', pi, e0, p16]; rfl,
    by rw [aNext', e0, p2]; rfl, ?_, ?_⟩
  · rw [vCarried', h24, par 12 (by omega)]
  · rw [g2, g1, g0, e0, word_gen, gen_pow_mul_gen, par 1 (by omega)]
  · rw [vNext', g3, e0, word_gen, gen_pow_mul_gen]

end
end LeanVM.Guest.B1.Main
