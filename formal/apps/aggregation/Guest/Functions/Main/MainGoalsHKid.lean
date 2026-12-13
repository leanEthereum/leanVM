/-
  Guest.Functions.Main.MainGoalsHKid

  A child of `main`'s honest run as `main_loop4` reads it (`hKid`): its counts, its base, its lists'
  digests, its DA digest, its deferred cells; and its statement's digest.
-/

module

import Zkvm.Verifier.Load
public import Guest.Functions.Main.KidBlockC
import Guest.Functions.Main.KidCoverAt
import Guest.Functions.Da.AtBase
public import Guest.Data.NameStrings
import Guest.ValRef
import Guest.Data.ValNames.main_loop4
import Guest.StmtsAppend
import Guest.Batch.Def
public import Guest.Functions.Main.MainGoals
public import Guest.Functions.Main.Interface
import Guest.Functions.Main.Loop4
import Guest.Functions.Main.Basic
import Guest.Value.Tower
import Mathlib.Data.List.GetD
import Guest.Functions.Main.KidsT

/-!
# `main`'s honest words, by buffer

`mem_hLmain`: buffer `i` of `main`'s honest words sits at its base; `reads_hLmain`: they read it
there. `kid_shapes`: under `NodeRelation`, every child's two claims on the bytecode have
`bytecodeVars` coordinates (the fresh one because the deferring verifier accepts its proof).
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
  Common.Parameters
open LeanVM.Guest.Functions (bufL)

@[expose] public section

/-- Buffer `i` of `bufL` sits at its base. -/
theorem mem_bufL {b : ℕ} {sizes : List ℕ} {cs : List (List E)} {i : ℕ} (h1 : i < sizes.length)
    (h2 : i < cs.length) : ((bases b sizes).getD i 0, cs.getD i []) ∈ bufL b sizes cs := by
  have h1' : i < (bases b sizes).length := by rw [length_bases]; exact h1
  have hl : i < (bufL b sizes cs).length := by simp only [bufL, List.length_zip]; omega
  have he : (bufL b sizes cs)[i]'hl = ((bases b sizes)[i]'h1', cs[i]'h2) := List.getElem_zip
  rw [List.getD_eq_getElem _ _ h1', List.getD_eq_getElem _ _ h2, ← he]
  exact List.getElem_mem hl

variable (fs : FnId → ℕ) (fp : ℕ) (iv : Digest256) (s : NodeStatement) (w : NodeWitness)

/-- **Buffer `i` of `main`'s honest words** sits at its base. -/
theorem mem_hLmain {i : ℕ} (hi : i < 9) :
    ((mPos (hData iv s w) (fp + fs fn_idx% «main»)).getD i 0, (hOwn iv s w).getD i []) ∈
      hLmain fs fp iv s w :=
  List.mem_append_left _ (mem_bufL (by simp [mSizes]; omega) (by simp [hOwn]; omega))

/-- `main`'s words read buffer `i` at `g` to its base. -/
theorem reads_hLmain {rd : Reader} (hM : Functions.Main.MemL rd (hLmain fs fp iv s w)) {i : ℕ}
    (hi : i < 9) : ReadsAt rd (gen ^ (mPos (hData iv s w) (fp + fs fn_idx% «main»)).getD i 0)
      ((hOwn iv s w).getD i []) :=
  Functions.Da.reads_of_memL hM (mem_hLmain fs fp iv s w hi)

variable {iv s w}

/-- **The children's claims' shapes**: `bytecodeVars` coordinates each. -/
theorem kid_shapes {bytecode : List K} (hbl : bytecode.length = 2 ^ bytecodeVars)
    (hrel : NodeRelation bytecode iv s w) : ∀ c ∈ w.children,
      c.freshClaim.bytecodePoint.length = bytecodeVars ∧
        c.statement.deferredClaim.bytecodePoint.length = bytecodeVars := by
  have hlog : Nat.log2 bytecode.length = bytecodeVars := by rw [hbl, Nat.log2_two_pow]
  intro c hc
  obtain ⟨hf, hsh⟩ := hrel.child_shapes c hc
  exact ⟨hf.trans hlog, hsh.trans hlog⟩

end
end LeanVM.Guest.Functions.Main
/-!
# The children, placed

`KidH`: a child's honest data (its counts, its base `written[c]`, its two claim lists' digests, its
DA digest, its deferred claim's cells), and what it determines: the statement's digest `pi`.
`KidOkC`: what child `c` needs of the caller's words `Lin` (the running counts, the statement's
digest in `child_pi_table`, the DA digest in `da_digests`, the deferred cells) and of its callees
not lifted here (the two `child_claim_list_digest` calls and `verify_sub`, as `CompleteAtD`
hypotheses). `l5Pre_straight`, `l5Body_split`, `l5_loop`: `main_loop4`'s body, a straight
iteration and its tail call.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak Common.Parameters
open LeanVM.Guest.Memory
open LeanVM.Protocol Common.KeccakHash
open Common.Parameters
open Common.Parameters (gen)
open LeanVM.Guest.Functions.Digest LeanVM.Guest.Functions.ForwardEval
open LeanVM.Guest.Functions.Da (SlOk slEvs_holds limb0_gen_pow_mul exists_of_length_succ)
open LeanVM.Guest.Functions (CompleteAtD CompleteAtL completeAtL_tail Returns Kid OutsOk CallsMatch
  RegionsOk outRegion DisjL Within disj_append disj_nil kidsFromIn_of_kidsD regionsOk_of within_append
  LowDef)

@[expose] public section

/-! ## A child's honest data -/

/-- **A child's honest data.** -/
structure KidH where
  ex : ℕ
  es : ℕ
  base : E
  cx : E × E
  cs : E × E
  da : E × E
  defer : List E

namespace KidH

/-- The child's statement's digest. -/
def pi (k : KidH) (s0 s1 : E) : E × E :=
  digestHalves (keccak256
    (stmtBytes [s0, s1, k.cx.1, k.cx.2, k.cs.1, k.cs.2, k.da.1, k.da.2] k.defer))

end KidH

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-- **What child `c` needs**: its counts' bounds, the caller's words (the
running counts at `g^W`, the DA digest at `g^(D + 2c)`, the statement's digest at `g^(Pi + 2c)`,
the deferred cells at `g^(Cr + 24c)`) and their addresses in `Lin`, and its callees
`child_claim_list_digest` (twice) and `verify_sub` complete reading `Lin`. -/
structure KidOkC (Lin : Layout) (W D Pi Cr : ℕ) (lxt cover lxs lst spc lss s0 s1 gsq cfresh : E)
    (c : ℕ) (k : KidH) : Prop where
  ex_lt : k.ex < 2 ^ 23
  es_lt : k.es < 2 ^ 23
  defer_len : k.defer.length = 24
  mem : ∀ rd, MemL rd Lin →
    LoadHolds rd (gen ^ W) c k.base ∧
    LoadHolds rd (gen ^ W) (c + 1) (k.base * (gen ^ k.ex * gen ^ k.es)) ∧
    LoadHolds rd (gen ^ D) (2 * c) k.da.1 ∧
    LoadHolds rd (gen ^ D) (2 * c + 1) k.da.2 ∧
    LoadHolds rd (gen ^ Pi) (2 * c) (k.pi s0 s1).1 ∧
    LoadHolds rd (gen ^ Pi) (2 * c + 1) (k.pi s0 s1).2 ∧
    ReadsAt rd (gen ^ (Cr + 24 * c)) k.defer
  reg : RegionL Lin (W + c) ∧ RegionL Lin (W + c + 1) ∧ RegionL Lin (D + 2 * c) ∧
    RegionL Lin (D + 2 * c + 1) ∧ RegionL Lin (Pi + 2 * c) ∧ RegionL Lin (Pi + 2 * c + 1)
  hX : CompleteAtD fs cert 23 fn_idx% «child_claim_list_digest» Lin [lxt, cover, k.base, lxs, gen ^ k.ex]
    (Returns [k.cx.1, k.cx.2])
  hS : CompleteAtD fs cert 23 fn_idx% «child_claim_list_digest» Lin
    [lst, spc, k.base * gen ^ k.ex, lss, gen ^ k.es] (Returns [k.cs.1, k.cs.2])
  hV : CompleteAtD fs cert 20 fn_idx% «verify_sub» Lin
    [(k.pi s0 s1).1, (k.pi s0 s1).2, s0, s1, gsq, cfresh * gen ^ (24 * c)] (Returns [])

theorem gen_sq' (j : ℕ) : gen ^ j * gen ^ j = gen ^ (2 * j) := by rw [← pow_add, two_mul]

/-- A statement of `main_loop4`'s block: an atom or a call. -/
def l5Kind : Stmt → Bool
  | .atom _ => true
  | .call .. => true
  | _ => false

theorem l5_kinds : l5Pre.all l5Kind = true := by decide +kernel

theorem l5Pre_straight : (l5Pre ++ [l5Tail]).all Main.Stmt.straight = true := by decide

theorem l5Body_split : l5Body = (l5Pre ++ [l5Tail]) ⧺ [.ret []] := by
  simp [l5Body]

theorem find_l5 : coreProgram.find? fn_idx% «main_loop4» = some (coreProgram.getD idx% «main_loop4»
    default) :=
  l5_idx

theorem l5_loop : coreProgram.loop fn_idx% «main_loop4» = true := by
  rw [Program.loop_of_find? find_l5, Fn.loop, l5_body, Program.id_of_find? find_l5]
  simp [l5Tail]

end
end LeanVM.Guest.Functions.Main
/-!
# The honest children

`kid_segOf_sum`: the children's claim `base + j` is child `c`'s claim `j`. `hKid c`: child `c`'s
`KidH`, whose statement digest (`hKid_pi`) is the child's statement's.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
  Common.KeccakHash Common.Parameters
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.Functions (CompleteAtD Returns bufL)

@[expose] public section

/-! ## Lists -/

/-- Entry `w·j + i` of a flattened list of `w`-entry lists. -/
theorem getD_flatMap_uniform {α : Type} {f : α → List E} {w : ℕ} :
    ∀ (l : List α), (∀ a ∈ l, (f a).length = w) → ∀ j (hj : j < l.length), ∀ i < w,
      (l.flatMap f).getD (w * j + i) 0 = (f l[j]).getD i 0
  | [], _, j, hj, _, _ => absurd hj (by simp)
  | a :: l, hw, j, hj, i, hi => by
    rw [List.flatMap_cons]
    have ha := hw a List.mem_cons_self
    rcases j with _ | j
    · rw [Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
      rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ha]; rw [Nat.mul_succ]; omega),
        ha, show w * (j + 1) + i - w = w * j + i by rw [Nat.mul_succ]; omega,
        ← List.getD_eq_getElem?_getD]
      exact getD_flatMap_uniform l (fun b hb => hw b (List.mem_cons_of_mem _ hb)) j
        (by simpa using hj) i hi

/-- **The children's claim `(sum of the first c lengths) + j`** is child `c`'s claim `j`. -/
theorem kid_segOf_sum : ∀ (ls : List ℕ) (c j : ℕ) (hc : c < ls.length), j < ls[c] →
    segOf ls ((ls.take c).sum + j) = (c, j)
  | [], _, _, hc, _ => absurd hc (by simp)
  | l :: ls, 0, j, _, hj => by
    simp only [List.take_zero, List.sum_nil, Nat.zero_add, segOf]
    split
    · rfl
    · rename_i h; exact absurd (by simpa using hj) h
  | l :: ls, c + 1, j, hc, hj => by
    have ih := kid_segOf_sum ls c j (by simpa using hc) (by simpa using hj)
    have e : (List.take (c + 1) (l :: ls)).sum + j = (ls.take c).sum + j + l := by
      simp only [List.take_succ_cons, List.sum_cons]; omega
    rw [e]
    simp only [segOf]
    split
    · omega
    · rw [show (ls.take c).sum + j + l - l = (ls.take c).sum + j by omega, ih]

/-! ## A child -/

variable (iv : Digest256) (s : NodeStatement) (w : NodeWitness)

/-- **Child `c` of the honest run**, as `main_loop4` reads it. -/
def hKid (c : ℕ) : KidH where
  ex := hEx w c
  es := hEs w c
  base := gen ^ hW s w c
  cx := (w.children.map fun ch =>
    digestHalves (claimListDigest LeanXmssClaim.bytes ch.statement.claims.xmss)).getD c (0, 0)
  cs := (w.children.map fun ch =>
    digestHalves (claimListDigest LeanSphincsClaim.bytes ch.statement.claims.sphincs)).getD c
    (0, 0)
  da := (w.children.map fun ch => digestHalves ch.statement.claims.daDigest).getD c (0, 0)
  defer := (w.children.map fun ch => ch.statement.deferredClaim.toWords).getD c []

variable {s w}

theorem getD_map_lt {α β : Type} (l : List α) (f : α → β) (x : β) {c : ℕ} (hc : c < l.length) :
    (l.map f).getD c x = f l[c] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map]

theorem hKid_ex {c : ℕ} (hc : c < w.children.length) :
    (hKid s w c).ex = w.children[c].statement.claims.xmss.length := getD_map_lt _ _ _ hc

theorem hKid_es {c : ℕ} (hc : c < w.children.length) :
    (hKid s w c).es = w.children[c].statement.claims.sphincs.length := getD_map_lt _ _ _ hc

theorem hKid_cx {c : ℕ} (hc : c < w.children.length) :
    (hKid s w c).cx =
      digestHalves (claimListDigest LeanXmssClaim.bytes w.children[c].statement.claims.xmss) :=
  getD_map_lt _ _ _ hc

theorem hKid_cs {c : ℕ} (hc : c < w.children.length) :
    (hKid s w c).cs = digestHalves
      (claimListDigest LeanSphincsClaim.bytes w.children[c].statement.claims.sphincs) :=
  getD_map_lt _ _ _ hc

theorem hKid_da {c : ℕ} (hc : c < w.children.length) :
    (hKid s w c).da = digestHalves w.children[c].statement.claims.daDigest := getD_map_lt _ _ _ hc

theorem hKid_defer {c : ℕ} (hc : c < w.children.length) :
    (hKid s w c).defer = w.children[c].statement.deferredClaim.toWords := getD_map_lt _ _ _ hc

/-- **Child `c`'s statement digest**, as `main_loop4` computes it, is the child's statement's. -/
theorem hKid_pi {c : ℕ} (hc : c < w.children.length) :
    (hKid s w c).pi (digestHalves iv).1 (digestHalves iv).2 =
      digestHalves (statementDigest iv w.children[c].statement) := by
  unfold KidH.pi
  rw [hKid_cx hc, hKid_cs hc, hKid_da hc, hKid_defer hc,
    statementDigest_of_parts (digestBytes_eq_cells iv) (digestBytes_eq_cells _)
      (digestBytes_eq_cells _) (digestBytes_eq_cells _) rfl]

end
end LeanVM.Guest.Functions.Main
