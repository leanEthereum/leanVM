/-
  Guest.Functions.Main.KidBlockC

  `main_loop4`'s block (a child) on its honest valuation: the block evaluated (`ForwardEval.ev`) on the
  loop's words, the hints and the calls' returns the honest ones; its atoms hold and its words.
-/

module

import Guest.Functions.Da.LevelsComplete
import Guest.Functions.Digest.PairComplete
public import Guest.Functions.ForwardEval.Eval
import Guest.Functions.Da.AtBase
import Guest.ValRef
import Guest.Data.ValNames.main_loop4
import Guest.StmtsAppend
public import Guest.Functions.ForwardEval.Canon
public import Guest.Data.NameStrings
import Guest.KernelLit
public import Guest.Memory.LowDef
public import Guest.Functions.Digest.Steps
public import Guest.Functions.Sig.Decide
import Guest.Value.Bits
import Mathlib.Tactic.Ring

/-!
# A child's block, completely

`l5W`: the oracle of the block's hints and calls' returns (the counts `g^ex`, `g^es`, the two
claim lists' digests, the statement's digest). `l5_core`: on a memory defined below `2^κ`
holding `written[x]`, the child's DA digest's two cells at `da_digests·x²`, the statement's
digest at `child_pi_table·x²` and `written[x·g]`, the counts below its size (`assert_gpow`), every
atom of the block holds on `l5σ`, with
its words (`L5Vals`).
-/

/-!
# A child's block, evaluated

`l5Pre`: `main_loop4`'s statements before its tail call (`l5_body`). `l5COk`: the evaluator's
pattern (`chk`), the stores (`l5S`: the statement's digest's two cells into `child_pi_table`, the
next running count), every side condition a load of `written[x]` or of the
child's DA digest's two hinted cells, a store, or a load through one of the child's two counts
(`assert_gpow`).
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Guest.Core LeanVM.Guest.Functions.ForwardEval LeanVM.Guest.Functions.Digest

@[expose] public section

/-- `main_loop4`'s statements before its tail call. -/
def l5Pre : List Stmt := [
    .atom (.mul (.n (val% «main_loop4» "base~0")) (.n (val% «main_loop4» "written")) (.n (val% «main_loop4» "xc"))),
    .atom (.load (.n (val% «main_loop4» "base")) (.n (val% «main_loop4» "base~0")) 0),
    .atom (.hint (.witness "child_meta" (.stack [.n (val% «main_loop4» "child_meta[0]"), .n (val% «main_loop4» "child_meta[1]")]))),
    .atom (.touch (.n (val% «main_loop4» "s5#0")) (.n (val% «main_loop4» "child_meta[0]"))),
    .atom (.touch (.n (val% «main_loop4» "s6#0")) (.n (val% «main_loop4» "child_meta[1]"))),
    .atom (.mul (.n (val% «main_loop4» "nsub_g")) (.n (val% «main_loop4» "child_meta[0]")) (.n (val% «main_loop4» "child_meta[1]"))),
    .call fn_idx% «child_claim_list_digest» [.n (val% «main_loop4» "lx_table"), .n (val% «main_loop4» "cover"), .n (val% «main_loop4» "base"), .n (val% «main_loop4» "lx_slots_g"), .n (val% «main_loop4» "child_meta[0]")] [.n (val% «main_loop4» "cx_0"), .n (val% «main_loop4» "cx_1")],
    .atom (.mul (.n (val% «main_loop4» "cs_0~2")) (.n (val% «main_loop4» "base")) (.n (val% «main_loop4» "child_meta[0]"))),
    .call fn_idx% «child_claim_list_digest» [.n (val% «main_loop4» "lean_sphincs_table"), .n (val% «main_loop4» "sp_cover"), .n (val% «main_loop4» "cs_0~2"), .n (val% «main_loop4» "lean_sphincs_slots_g"), .n (val% «main_loop4» "child_meta[1]")] [.n (val% «main_loop4» "cs_0"), .n (val% «main_loop4» "cs_1")],
    .atom (.mul (.n (val% «main_loop4» "carried~0")) (.n (val% «main_loop4» "xc")) (.n (val% «main_loop4» "xc"))),
    .atom (.mul (.n (val% «main_loop4» "carried~1")) (.n (val% «main_loop4» "carried~0")) (.n (val% «main_loop4» "xc"))),
    .atom (.mul (.n (val% «main_loop4» "carried~2")) (.n (val% «main_loop4» "carried~1")) (.n (val% «main_loop4» "carried~1"))),
    .atom (.mul (.n (val% «main_loop4» "carried~3")) (.n (val% «main_loop4» "carried~2")) (.n (val% «main_loop4» "carried~2"))),
    .atom (.mul (.n (val% «main_loop4» "carried~4")) (.n (val% «main_loop4» "carried~3")) (.n (val% «main_loop4» "carried~3"))),
    .atom (.mul (.n (val% «main_loop4» "carried")) (.n (val% «main_loop4» "child_carried")) (.n (val% «main_loop4» "carried~4"))),
    .atom (.hint (.witness "child_defer" (.heap (.n (val% «main_loop4» "carried")) 0 24))),
    .atom (.mul (.n (val% «main_loop4» "child_da~0")) (.n (val% «main_loop4» "xc")) (.n (val% «main_loop4» "xc"))),
    .atom (.mul (.n (val% «main_loop4» "child_da")) (.n (val% «main_loop4» "da_digests")) (.n (val% «main_loop4» "child_da~0"))),
    .atom (.hint (.witness "child_da" (.heap (.n (val% «main_loop4» "child_da")) 0 2))),
    .atom (.load (.n (val% «main_loop4» "pi_0~2")) (.n (val% «main_loop4» "child_da")) 0),
    .atom (.load (.n (val% «main_loop4» "pi_0~3")) (.n (val% «main_loop4» "child_da")) 1),
    .call fn_idx% «statement_digest» [.n (val% «main_loop4» "iv_0"), .n (val% «main_loop4» "iv_1"), .n (val% «main_loop4» "cx_0"), .n (val% «main_loop4» "cx_1"), .n (val% «main_loop4» "cs_0"), .n (val% «main_loop4» "cs_1"), .n (val% «main_loop4» "pi_0~2"), .n (val% «main_loop4» "pi_0~3"), .n (val% «main_loop4» "carried")]
      [.n (val% «main_loop4» "pi_0"), .n (val% «main_loop4» "pi_1")],
    .atom (.mul (.n (val% «main_loop4» "pi")) (.n (val% «main_loop4» "xc")) (.n (val% «main_loop4» "xc"))),
    .atom (.mul (.n (val% «main_loop4» "s16#0")) (.n (val% «main_loop4» "child_pi")) (.n (val% «main_loop4» "pi"))),
    .atom (.load (.n (val% «main_loop4» "pi_0")) (.n (val% «main_loop4» "s16#0")) 0),
    .atom (.mul (.n (val% «main_loop4» "s17#0")) (.n (val% «main_loop4» "child_pi")) (.n (val% «main_loop4» "pi"))),
    .atom (.load (.n (val% «main_loop4» "pi_1")) (.n (val% «main_loop4» "s17#0")) 1),
    .atom (.mul (.n (val% «main_loop4» "s18#0")) (.n (val% «main_loop4» "xc")) (.n (val% «main_loop4» "xc"))),
    .atom (.mul (.n (val% «main_loop4» "s18#1")) (.n (val% «main_loop4» "s18#0")) (.n (val% «main_loop4» "xc"))),
    .atom (.mul (.n (val% «main_loop4» "s18#2")) (.n (val% «main_loop4» "s18#1")) (.n (val% «main_loop4» "s18#1"))),
    .atom (.mul (.n (val% «main_loop4» "s18#3")) (.n (val% «main_loop4» "s18#2")) (.n (val% «main_loop4» "s18#2"))),
    .atom (.mul (.n (val% «main_loop4» "s18#4")) (.n (val% «main_loop4» "s18#3")) (.n (val% «main_loop4» "s18#3"))),
    .atom (.mul (.n (val% «main_loop4» "s18#5")) (.n (val% «main_loop4» "child_fresh")) (.n (val% «main_loop4» "s18#4"))),
    .call fn_idx% «verify_sub» [.n (val% «main_loop4» "pi_0"), .n (val% «main_loop4» "pi_1"), .n (val% «main_loop4» "iv_0"), .n (val% «main_loop4» "iv_1"), .n (val% «main_loop4» "g_squares"), .n (val% «main_loop4» "s18#5")] [],
    .atom (.mul (.n (val% «main_loop4» "s19#0")) (.n (val% «main_loop4» "base")) (.n (val% «main_loop4» "nsub_g"))),
    .atom (.mul (.n (val% «main_loop4» "s19#1")) (.n (val% «main_loop4» "written")) (.n (val% «main_loop4» "xc"))),
    .atom (.load (.n (val% «main_loop4» "s19#0")) (.n (val% «main_loop4» "s19#1")) 1),
    .atom (.const (.n (val% «main_loop4» "s21#0")) (word 2 0)),
    .atom (.mul (.n (val% «main_loop4» "s21#1")) (.n (val% «main_loop4» "xc")) (.n (val% «main_loop4» "s21#0"))),
    .atom (.add (.n (val% «main_loop4» "s21#2")) (.n (val% «main_loop4» "s21#1")) (.n (val% «main_loop4» "bound"))),
    .atom (.const (.n (val% «main_loop4» "s21#3")) (word 2 0)),
    .atom (.mul (.n (val% «main_loop4» "s21#4")) (.n (val% «main_loop4» "xc")) (.n (val% «main_loop4» "s21#3")))]

/-- `main_loop4`'s tail call. -/
def l5Tail : Stmt :=
  .callIf (.n (val% «main_loop4» "s21#2")) fn_idx% «main_loop4» [.n (val% «main_loop4» "s21#4"), .n (val% «main_loop4» "bound"), .n (val% «main_loop4» "written"), .n (val% «main_loop4» "lx_table"), .n (val% «main_loop4» "cover"), .n (val% «main_loop4» "lx_slots_g"), .n (val% «main_loop4» "lean_sphincs_table"), .n (val% «main_loop4» "sp_cover"), .n (val% «main_loop4» "lean_sphincs_slots_g"), .n (val% «main_loop4» "child_carried"),
      .n (val% «main_loop4» "da_digests"), .n
    (val% «main_loop4» "iv_0"), .n (val% «main_loop4» "iv_1"), .n (val% «main_loop4» "child_pi"), .n (val% «main_loop4» "g_squares"), .n (val% «main_loop4» "child_fresh")]

kernel_rfl l5_body :
    Fn.body (coreProgram.getD idx% «main_loop4» default) = l5Pre ++ [l5Tail, .ret []]

theorem l5_params : (coreProgram.getD idx% «main_loop4» default).params = (List.range 16).map V.n
    := by
  decide +kernel

/-- `main_loop4`'s stores. -/
def l5S : List Atom :=
  [.load (.n (val% «main_loop4» "pi_0")) (.n (val% «main_loop4» "s16#0")) 0, .load (.n (val% «main_loop4» "pi_1")) (.n (val% «main_loop4» "s17#0")) 1, .load (.n (val% «main_loop4» "s19#0")) (.n (val% «main_loop4» "s19#1")) 1]

/-- The calls of the block. -/
def l5Calls : List Stmt :=
  [.call fn_idx% «child_claim_list_digest» [.n (val% «main_loop4» "lx_table"), .n (val% «main_loop4» "cover"), .n (val% «main_loop4» "base"), .n (val% «main_loop4» "lx_slots_g"), .n (val% «main_loop4» "child_meta[0]")] [.n (val% «main_loop4» "cx_0"), .n (val% «main_loop4» "cx_1")],
    .call fn_idx% «child_claim_list_digest» [.n (val% «main_loop4» "lean_sphincs_table"), .n (val% «main_loop4» "sp_cover"), .n (val% «main_loop4» "cs_0~2"), .n (val% «main_loop4» "lean_sphincs_slots_g"), .n (val% «main_loop4» "child_meta[1]")] [.n (val% «main_loop4» "cs_0"), .n (val% «main_loop4» "cs_1")],
    .call fn_idx% «statement_digest» [.n (val% «main_loop4» "iv_0"), .n (val% «main_loop4» "iv_1"), .n (val% «main_loop4» "cx_0"), .n (val% «main_loop4» "cx_1"), .n (val% «main_loop4» "cs_0"), .n (val% «main_loop4» "cs_1"), .n (val% «main_loop4» "pi_0~2"), .n (val% «main_loop4» "pi_0~3"), .n (val% «main_loop4» "carried")]
      [.n (val% «main_loop4» "pi_0"), .n (val% «main_loop4» "pi_1")]]

/-- **`main_loop4`'s block, evaluated.** -/
def l5COk : Bool :=
  (chk 16 (l5Pre ++ [l5Tail, .ret []])).isSome &&
  decide (storesOf 16 (l5Pre ++ [l5Tail, .ret []]) = l5S) &&
  (atomsIn l5Pre).all (fun a => !needsSide a || decide (a ∈ l5S) ||
    decide (a = .load (.n (val% «main_loop4» "base")) (.n (val% «main_loop4» "base~0")) 0) || decide (a = .load (.n (val% «main_loop4» "pi_0~2")) (.n (val% «main_loop4» "child_da")) 0) ||
    decide (a = .load (.n (val% «main_loop4» "pi_0~3")) (.n (val% «main_loop4» "child_da")) 1) || decide (a = .touch (.n (val% «main_loop4» "s5#0")) (.n (val% «main_loop4» "child_meta[0]"))) ||
    decide (a = .touch (.n (val% «main_loop4» "s6#0")) (.n (val% «main_loop4» "child_meta[1]")))) &&
  l5Calls.all (fun c => l5Pre.any (stmtEqb · c))

theorem l5c_ok : l5COk = true := by decide +kernel

end
end LeanVM.Guest.Functions.Main

namespace LeanVM.Guest.Functions.Main

open LeanVM.Guest.Value.Keccak LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak Common.Parameters
open LeanVM.Protocol 
open Common.Parameters
open Common.Parameters (gen)
open LeanVM.Guest.Functions.Digest LeanVM.Guest.Functions.ForwardEval
open LeanVM.Guest.Functions.Da (good_mul good_load)
open LeanVM.Guest.Functions (LowDef)

@[expose] public section

private theorem load_holds_of {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {d p : V} {o : ℕ}
    {v : E} (hS : Atom.load d p o ∉ S) (hg : Good rd S w σ (.load d p o)) (hv : LoadHolds rd (σ p) o v) :
    (Atom.load d p o).Holds rd σ := by
  rcases hg with h | h
  · exact absurd h hS
  · show LoadHolds rd (σ p) o (σ d)
    rw [h, rdAt_of_load hv]; exact hv

private theorem touch_holds_of {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {t p : V} {v : E}
    (hg : Good rd S w σ (.touch t p)) (hv : LoadHolds rd (σ p) 0 v) : (Atom.touch t p).Holds rd σ := by
  have h : σ t = rdAt rd (σ p) 0 := hg
  show LoadHolds rd (σ p) 0 (σ t)
  rw [h, rdAt_of_load hv]; exact hv

/-- The oracle of `main_loop4`'s block. -/
def l5W (ex es : ℕ) (cx0 cx1 cs0 cs1 p0 p1 : E) (j : ℕ) : E :=
  if j = 18 then gen ^ ex else if j = 19 then gen ^ es else if j = 23 then cx0
  else if j = 24 then cx1 else if j = 26 then cs0 else if j = 27 then cs1
  else if j = 38 then p0 else if j = 39 then p1
  else 0

/-- `main_loop4`'s body. -/
def l5Body : List Stmt := l5Pre ⧺ [l5Tail, .ret []]

/-- `main_loop4`'s honest valuation. -/
noncomputable def l5σ (rd : Reader) (args : List E) (w : ℕ → E) : Val :=
  Functions.Val.ofArgs (ev rd w args l5Body)

/-- **The words of a child's block.** -/
structure L5Vals (rd : Reader) (σ : Val) (args : List E) (c ex es : ℕ)
    (base cx0 cx1 cs0 cs1 d0 d1 p0 p1 : E) : Prop where
  atoms : ∀ a ∈ atomsIn l5Pre, a.Holds rd σ
  par : ∀ i < (val% «main_loop4» "base~0"), σ (.n i) = args.getD i 0
  v16 : σ (.n (val% «main_loop4» "base~0")) = args.getD 2 0 * gen ^ c
  v17 : σ (.n (val% «main_loop4» "base")) = base
  v18 : σ (.n (val% «main_loop4» "child_meta[0]")) = gen ^ ex
  v19 : σ (.n (val% «main_loop4» "child_meta[1]")) = gen ^ es
  v28 : σ (.n (val% «main_loop4» "nsub_g")) = gen ^ ex * gen ^ es
  v29 : σ (.n (val% «main_loop4» "cx_0")) = cx0
  v30 : σ (.n (val% «main_loop4» "cx_1")) = cx1
  v31 : σ (.n (val% «main_loop4» "cs_0~2")) = base * gen ^ ex
  v32 : σ (.n (val% «main_loop4» "cs_0")) = cs0
  v33 : σ (.n (val% «main_loop4» "cs_1")) = cs1
  v39 : σ (.n (val% «main_loop4» "carried")) = args.getD 9 0 * gen ^ (24 * c)
  v41 : σ (.n (val% «main_loop4» "child_da")) = args.getD 10 0 * (gen ^ c * gen ^ c)
  v42 : σ (.n (val% «main_loop4» "pi_0~2")) = d0
  v43 : σ (.n (val% «main_loop4» "pi_0~3")) = d1
  v44 : σ (.n (val% «main_loop4» "pi_0")) = p0
  v45 : σ (.n (val% «main_loop4» "pi_1")) = p1
  v47 : σ (.n (val% «main_loop4» "s16#0")) = args.getD 13 0 * (gen ^ c * gen ^ c)
  v48 : σ (.n (val% «main_loop4» "s17#0")) = args.getD 13 0 * (gen ^ c * gen ^ c)
  v54 : σ (.n (val% «main_loop4» "s18#5")) = args.getD 15 0 * gen ^ (24 * c)
  v56 : σ (.n (val% «main_loop4» "s19#1")) = args.getD 2 0 * gen ^ c
  v59 : σ (.n (val% «main_loop4» "s21#2")) = gen ^ (c + 1) + args.getD 1 0
  v61 : σ (.n (val% «main_loop4» "s21#4")) = gen ^ (c + 1)

theorem low_load {κ : ℕ} {rd : Reader} (hlow : LowDef κ rd) {e : ℕ} (he : e < 2 ^ κ) :
    LoadHolds rd (gen ^ e) 0 (rdAt rd (gen ^ e) 0) := by
  have := Functions.loadHolds_low hlow he
  rw [← gen_pow_eq_ofK] at this
  rw [rdAt, show (gen ^ e).limb 0 * addressOfIndex 0 = addressOfIndex e by
    rw [Da.limb0_gen_pow_mul, Nat.add_zero]]
  exact this

/-- **A child's block holds** on its honest valuation. -/
theorem l5_core {κ : ℕ} {rd : Reader} (hlow : LowDef κ rd) {c : ℕ}
    {N written lxt cover lxs lst spc lss carried dadig s0 s1 cpi gsq cfresh : E}
    {ex es : ℕ} {base cx0 cx1 cs0 cs1 d0 d1 p0 p1 : E}
    (hex : ex < 2 ^ κ) (hes : es < 2 ^ κ)
    (hbase : LoadHolds rd (written * gen ^ c) 0 base)
    (hda0 : LoadHolds rd (dadig * (gen ^ c * gen ^ c)) 0 d0)
    (hda1 : LoadHolds rd (dadig * (gen ^ c * gen ^ c)) 1 d1)
    (hpi0 : LoadHolds rd (cpi * (gen ^ c * gen ^ c)) 0 p0)
    (hpi1 : LoadHolds rd (cpi * (gen ^ c * gen ^ c)) 1 p1)
    (hnext : LoadHolds rd (written * gen ^ c) 1 (base * (gen ^ ex * gen ^ es))) :
    L5Vals rd (l5σ rd [gen ^ c, N, written, lxt, cover, lxs, lst, spc, lss, carried, dadig,
        s0, s1, cpi, gsq, cfresh] (l5W ex es cx0 cx1 cs0 cs1 p0 p1))
      [gen ^ c, N, written, lxt, cover, lxs, lst, spc, lss, carried, dadig,
        s0, s1, cpi, gsq, cfresh] c ex es base cx0 cx1 cs0 cs1 d0 d1 p0 p1 := by
  have hok := l5c_ok
  unfold l5COk at hok
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨c', hchk⟩, hst⟩, hneeds⟩, hcalls⟩ := hok
  set args : List E := [gen ^ c, N, written, lxt, cover, lxs, lst, spc, lss, carried, dadig,
    s0, s1, cpi, gsq, cfresh] with hargs
  set w := l5W ex es cx0 cx1 cs0 cs1 p0 p1 with hw
  set σ := l5σ rd args w with hσ
  obtain ⟨-, -, hgs⟩ := ev_spec rd w l5Body args hchk
  rw [show args.length = 16 from rfl, show l5Body = l5Pre ++ [l5Tail, .ret []] from rfl, hst] at hgs
  have hg : ∀ a ∈ atomsIn l5Pre, Good rd l5S w σ a := fun a ha =>
    hgs (.atom a) (List.mem_append_left _ (Da.atom_mem_of_atomsIn ha))
  have par : ∀ i < (val% «main_loop4» "base~0"), σ (.n i) = args.getD i 0 := fun i hi =>
    ev_params rd w (l := args) hchk (by simpa [hargs] using hi)
  have hmem : ∀ a : Atom, decide (a ∈ atomsIn l5Pre) = true → Good rd l5S w σ a :=
    fun a ha => hg a (of_decide_eq_true ha)
  have gconst : ∀ {k : ℕ} (hk : k < l5Pre.length), GoodS rd l5S w σ l5Pre[k] :=
    fun hk => hgs _ (List.mem_append_left _ (List.getElem_mem hk))
  -- the words
  have e0 : σ (.n (val% «main_loop4» "xc")) = gen ^ c := par 0 (by omega)
  have p2 : σ (.n (val% «main_loop4» "written")) = written := par 2 (by omega)
  have p10 : σ (.n (val% «main_loop4» "da_digests")) = dadig := par 10 (by omega)
  have p13 : σ (.n (val% «main_loop4» "child_pi")) = cpi := par 13 (by omega)
  have mul' : ∀ {d x y : ℕ}, x < d → y < d → decide (Atom.mul (.n d) (.n x) (.n y) ∈ atomsIn l5Pre) = true →
      σ (.n d) = σ (.n x) * σ (.n y) := fun hx hy h => good_mul hx hy (hmem _ h)
  have v16 : σ (.n (val% «main_loop4» "base~0")) = written * gen ^ c := by
    rw [mul' (d := 16) (x := 2) (y := 0) (by omega) (by omega) (by decide +kernel), p2, e0]
  have hS17 : Atom.load (.n (val% «main_loop4» "base")) (.n (val% «main_loop4» "base~0")) 0 ∉ l5S := by decide
  have v17 : σ (.n (val% «main_loop4» "base")) = base := by
    rw [good_load hS17 (hmem _ (by decide +kernel)), v16, rdAt_of_load hbase]
  have hmeta := hmem (.hint (.witness "child_meta" (.stack [.n (val% «main_loop4» "child_meta[0]"), .n (val% «main_loop4» "child_meta[1]")]))) (by decide +kernel)
  have v18 : σ (.n (val% «main_loop4» "child_meta[0]")) = gen ^ ex := hmeta (.n (val% «main_loop4» "child_meta[0]")) (by simp)
  have v19 : σ (.n (val% «main_loop4» "child_meta[1]")) = gen ^ es := hmeta (.n (val% «main_loop4» "child_meta[1]")) (by simp)
  have v28 : σ (.n (val% «main_loop4» "nsub_g")) = gen ^ ex * gen ^ es := by
    rw [mul' (d := 22) (x := 18) (y := 19) (by omega) (by omega) (by decide +kernel), v18, v19]
  have hcall : ∀ s ∈ l5Calls, GoodS rd l5S w σ s := by
    intro s hs
    obtain ⟨t, ht, he⟩ := List.any_eq_true.mp (hcalls s hs)
    rw [← stmtEqb_sound he]
    exact hgs t (List.mem_append_left _ ht)
  simp only [l5Calls, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    GoodS] at hcall
  obtain ⟨hcx, hcs, hsd⟩ := hcall
  have v29 : σ (.n (val% «main_loop4» "cx_0")) = cx0 := hcx.1
  have v30 : σ (.n (val% «main_loop4» "cx_1")) = cx1 := hcx.2
  have v32 : σ (.n (val% «main_loop4» "cs_0")) = cs0 := hcs.1
  have v33 : σ (.n (val% «main_loop4» "cs_1")) = cs1 := hcs.2
  have v44 : σ (.n (val% «main_loop4» "pi_0")) = p0 := hsd.1
  have v45 : σ (.n (val% «main_loop4» "pi_1")) = p1 := hsd.2
  have v31 : σ (.n (val% «main_loop4» "cs_0~2")) = base * gen ^ ex := by
    rw [mul' (d := 25) (x := 17) (y := 18) (by omega) (by omega) (by decide +kernel), v17, v18]
  have v34 := mul' (d := 28) (x := 0) (y := 0) (by omega) (by omega) (by decide +kernel)
  have v35 := mul' (d := 29) (x := 28) (y := 0) (by omega) (by omega) (by decide +kernel)
  have v36 := mul' (d := 30) (x := 29) (y := 29) (by omega) (by omega) (by decide +kernel)
  have v37 := mul' (d := 31) (x := 30) (y := 30) (by omega) (by omega) (by decide +kernel)
  have v38 := mul' (d := 32) (x := 31) (y := 31) (by omega) (by omega) (by decide +kernel)
  have v39' := mul' (d := 33) (x := 9) (y := 32) (by omega) (by omega) (by decide +kernel)
  have v40 := mul' (d := 34) (x := 0) (y := 0) (by omega) (by omega) (by decide +kernel)
  have v41' := mul' (d := 35) (x := 10) (y := 34) (by omega) (by omega) (by decide +kernel)
  have v46 := mul' (d := 40) (x := 0) (y := 0) (by omega) (by omega) (by decide +kernel)
  have v47' := mul' (d := 41) (x := 13) (y := 40) (by omega) (by omega) (by decide +kernel)
  have v48' := mul' (d := 42) (x := 13) (y := 40) (by omega) (by omega) (by decide +kernel)
  have v49 := mul' (d := 43) (x := 0) (y := 0) (by omega) (by omega) (by decide +kernel)
  have v50 := mul' (d := 44) (x := 43) (y := 0) (by omega) (by omega) (by decide +kernel)
  have v51 := mul' (d := 45) (x := 44) (y := 44) (by omega) (by omega) (by decide +kernel)
  have v52 := mul' (d := 46) (x := 45) (y := 45) (by omega) (by omega) (by decide +kernel)
  have v53 := mul' (d := 47) (x := 46) (y := 46) (by omega) (by omega) (by decide +kernel)
  have v54' := mul' (d := 48) (x := 15) (y := 47) (by omega) (by omega) (by decide +kernel)
  have v55 := mul' (d := 49) (x := 17) (y := 22) (by omega) (by omega) (by decide +kernel)
  have v56' := mul' (d := 50) (x := 2) (y := 0) (by omega) (by omega) (by decide +kernel)
  have v58 := mul' (d := 52) (x := 0) (y := 51) (by omega) (by omega) (by decide +kernel)
  have v61' := mul' (d := 55) (x := 0) (y := 54) (by omega) (by omega) (by decide +kernel)
  have v57 : σ (.n (val% «main_loop4» "s21#0")) = word 2 0 := gconst (k := 37) (by decide)
  have v60 : σ (.n (val% «main_loop4» "s21#3")) = word 2 0 := gconst (k := 40) (by decide)
  have v59 : σ (.n (val% «main_loop4» "s21#2")) = σ (.n (val% «main_loop4» "s21#1")) + σ (.n (val% «main_loop4» "bound")) := hmem (.add (.n (val% «main_loop4» "s21#2")) (.n (val% «main_loop4» "s21#1")) (.n (val% «main_loop4» "bound"))) (by decide +kernel)
  have h24 : σ (.n (val% «main_loop4» "carried~4")) = gen ^ (24 * c) := by
    rw [v38, v37, v36, v35, v34, e0, mul_comm 24 c, pow_mul]; ring
  have h53 : σ (.n (val% «main_loop4» "s18#4")) = gen ^ (24 * c) := by
    rw [v53, v52, v51, v50, v49, e0, mul_comm 24 c, pow_mul]; ring
  have v41 : σ (.n (val% «main_loop4» "child_da")) = dadig * (gen ^ c * gen ^ c) := by rw [v41', v40, p10, e0]
  have hS42 : Atom.load (.n (val% «main_loop4» "pi_0~2")) (.n (val% «main_loop4» "child_da")) 0 ∉ l5S := by decide
  have hS43 : Atom.load (.n (val% «main_loop4» "pi_0~3")) (.n (val% «main_loop4» "child_da")) 1 ∉ l5S := by decide
  have v42 : σ (.n (val% «main_loop4» "pi_0~2")) = d0 := by
    rw [good_load hS42 (hmem _ (by decide +kernel)), v41, rdAt_of_load hda0]
  have v43 : σ (.n (val% «main_loop4» "pi_0~3")) = d1 := by
    rw [good_load hS43 (hmem _ (by decide +kernel)), v41, rdAt_of_load hda1]
  -- the atoms but the stores, then the stores
  have hat : ∀ a ∈ atomsIn l5Pre, a.Holds rd σ := by
    refine atoms_holds_stores (S := l5S) (w := w) hg
      (fun a ha hnS hns => Or.inl ?_) (fun _ a ha haS => ?_)
    · have := hneeds a ha
      simp only [hns, Bool.true_eq_false, false_or] at this
      rcases this with ((((h | h) | h) | h) | h) | h
      · exact absurd h hnS
      · subst h
        exact load_holds_of hnS (hg _ ha) (by rw [v16]; exact hbase)
      · subst h
        exact load_holds_of hnS (hg _ ha) (by have h := hda0; rw [← v42, ← v41] at h; exact h)
      · subst h
        exact load_holds_of hnS (hg _ ha) (by have h := hda1; rw [← v43, ← v41] at h; exact h)
      · subst h
        exact touch_holds_of (hg _ ha) (by rw [v18]; exact low_load hlow hex)
      · subst h
        exact touch_holds_of (hg _ ha) (by rw [v19]; exact low_load hlow hes)
    · simp only [l5S, List.mem_cons, List.not_mem_nil, or_false] at haS
      rcases haS with rfl | rfl | rfl
      · show LoadHolds rd (σ (.n (val% «main_loop4» "s16#0"))) 0 (σ (.n (val% «main_loop4» "pi_0")))
        rw [v47', v46, e0, p13, v44]; exact hpi0
      · show LoadHolds rd (σ (.n (val% «main_loop4» "s17#0"))) 1 (σ (.n (val% «main_loop4» "pi_1")))
        rw [v48', v46, e0, p13, v45]; exact hpi1
      · show LoadHolds rd (σ (.n (val% «main_loop4» "s19#1"))) 1 (σ (.n (val% «main_loop4» "s19#0")))
        rw [v56', v55, p2, e0, v17, v28]; exact hnext
  refine ⟨hat, par, v16, v17, v18, v19, v28, v29, v30, v31, v32, v33, ?_, v41, v42, v43,
    v44, v45, by rw [v47', v46, e0, p13]; rfl, by rw [v48', v46, e0, p13]; rfl, ?_,
    by rw [v56', e0, p2]; rfl, ?_, ?_⟩
  · rw [v39', h24, par 9 (by omega)]
  · rw [v54', h53, par 15 (by omega)]
  · rw [v59, v58, v57, e0, word_gen, gen_pow_mul_gen, par 1 (by omega)]
  · rw [v61', v60, e0, word_gen, gen_pow_mul_gen]

end
end LeanVM.Guest.Functions.Main
