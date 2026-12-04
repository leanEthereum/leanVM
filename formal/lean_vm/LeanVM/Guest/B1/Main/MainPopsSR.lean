/-
  LeanVM.Guest.B1.Main.MainPopsSR

  `main`'s loops' pops for `mainComplete_budgetPE`: route S for the duplicate claims' loops, route R for the raw signatures' loops, and their segments of the honest pushes.
-/

module

public import LeanVM.Guest.Budget.FinalP
public import LeanVM.Guest.B1.Main.SphincsAtP
public import LeanVM.Guest.B1.Main.MainPushes
public import LeanVM.Guest.B1.Da.DaPops
public import LeanVM.Guest.B1.Main.MainHonestBudgetBR
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Main.MainHonestB
public import LeanVM.Guest.B1.Main.RawAtP
public import LeanVM.Guest.Budget.BoundedR
public import LeanVM.Guest.B1.Main.MainGoalsF
public import LeanVM.Guest.B1.Main.MainGoalsHKid
public import LeanVM.Guest.B1.Main.RawAtSP
public import LeanVM.Guest.B1.Common.MutePops
public import LeanVM.Guest.B1.Main.MainGoalsG
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main_loop0»
import LeanVM.Guest.Data.ValNames.«main_loop1»
import LeanVM.Guest.StmtsAppend

/-!
# `main_loop2` with its pops

`mainGoalL3R`: `mainGoalL3B` by trees popping the raw leanXMSS signatures' entries in order (`rawX_loopP`, `completeAtDTBR_of_relAtInP_on`).
-/

/-!
# The duplicate claims' loops, their pops

* `mfPop rd a b j`: iteration `j`'s entry, the four words at `a · (b·g^j)^4`;
* `mf_pops`: a valid tree of a function of `main_loop0`'s body from the counter `g^j` pops iterations `j ..< n`' entries;
* `mfL1_pops`, `mfL2_pops`: on a memory holding `main`'s words, every valid tree of `main_loop0` (`main_loop1`) at `main`'s arguments pops the duplicate leanXMSS (leanSPHINCS) claims' cells.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.Hints (claimCells)
open LeanVM.Guest.B1 (LowDef)
open LeanVM.Guest.B1.Da (limb0_gen_pow_mul)

@[expose] public section

/-- `main_loop0`'s and `main_loop1`'s atoms. -/
def mfA : List Stmt :=
  [.atom (.mul (.n (val% «main_loop0» «main_loop1» "dup~0")) (.n 3) (.n (val% «main_loop0» «main_loop1» "xd"))), .atom (.mul (.n (val% «main_loop0» «main_loop1» "dup~1")) (.n (val% «main_loop0» «main_loop1» "dup~0")) (.n (val% «main_loop0» «main_loop1» "dup~0"))), .atom (.mul (.n (val% «main_loop0» «main_loop1» "dup~2")) (.n (val% «main_loop0» «main_loop1» "dup~1")) (.n (val% «main_loop0» «main_loop1» "dup~1"))),
    .atom (.mul (.n (val% «main_loop0» «main_loop1» "dup")) (.n 2) (.n (val% «main_loop0» «main_loop1» "dup~2"))), .atom (.hint (.witness "dup_claims" (.heap (.n (val% «main_loop0» «main_loop1» "dup")) 0 4))),
    .atom (.const (.n (val% «main_loop0» «main_loop1» "s3#0")) (word 2 0)), .atom (.mul (.n (val% «main_loop0» «main_loop1» "s3#1")) (.n (val% «main_loop0» «main_loop1» "xd")) (.n (val% «main_loop0» «main_loop1» "s3#0"))), .atom (.add (.n (val% «main_loop0» «main_loop1» "s3#2")) (.n (val% «main_loop0» «main_loop1» "s3#1")) (.n (val% «main_loop0» «main_loop1» "bound"))),
    .atom (.const (.n (val% «main_loop0» «main_loop1» "s3#3")) (word 2 0)), .atom (.mul (.n (val% «main_loop0» «main_loop1» "s3#4")) (.n (val% «main_loop0» «main_loop1» "xd")) (.n (val% «main_loop0» «main_loop1» "s3#3")))]

/-- The body of `main_loop0` (`f` its name) before its return. -/
def mfPre (f : FnId) : List Stmt := mfA ⧺ [.callIf (.n (val% «main_loop0» «main_loop1» "s3#2")) f [.n (val% «main_loop0» «main_loop1» "s3#4"), .n (val% «main_loop0» «main_loop1» "bound"), .n 2, .n 3]]

theorem mfL1_body : (coreProgram.getD idx% «main_loop0» default).body = mfPre fn_idx% «main_loop0» ⧺ [.ret []] := by
  rw [show (coreProgram.getD idx% «main_loop0» default).body = core% «main_loop0» body from rfl,
    core_eq% «main_loop0» body]
  rfl

theorem mfL2_body : (coreProgram.getD idx% «main_loop1» default).body = mfPre fn_idx% «main_loop1» ⧺ [.ret []] := by
  rw [show (coreProgram.getD idx% «main_loop1» default).body = core% «main_loop1» body from rfl,
    core_eq% «main_loop1» body]
  rfl

theorem mfL1_params : (coreProgram.getD idx% «main_loop0» default).params = [.n (val% «main_loop0» "xd"), .n (val% «main_loop0» "bound"), .n (val% «main_loop0» "lx_table"), .n (val% «main_loop0» "n_lx_g")] := rfl
theorem mfL2_params : (coreProgram.getD idx% «main_loop1» default).params = [.n (val% «main_loop1» "xd"), .n (val% «main_loop1» "bound"), .n (val% «main_loop1» "lean_sphincs_table"), .n (val% «main_loop1» "n_lean_sphincs_g")] := rfl

/-- **Iteration `j`'s entry**: the four words at `a · (b·g^j)^4`. -/
def mfPop (rd : Reader) (a b : E) (j : ℕ) : Pop :=
  ("dup_claims", (List.range 4).map fun k =>
    (rd ((a * (b * gen ^ j * (b * gen ^ j) * (b * gen ^ j * (b * gen ^ j)))).limb 0 * addressOfIndex (0 + k))).getD 0)

theorem mfPre_straight (f : FnId) : (mfPre f).all Main.Stmt.straight = true := rfl
theorem mfA_atoms : Sig.atomsOnly mfA = true := rfl

/-- **A valid tree of a function of `main_loop0`'s body**, from the counter `g^j` below `n`, pops iterations
`j ..< n`' entries. -/
theorem mf_pops {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hp : fn.params = [.n (val% «main_loop0» «main_loop1» "xd"), .n (val% «main_loop0» «main_loop1» "bound"), .n 2, .n 3]) (hb : fn.body = mfPre f ⧺ [.ret []]) {n : ℕ} (hn : n < 2 ^ 34)
    (rd : Reader) (a b : E) :
    ∀ m j, j + m = n → 0 < m → ∀ (t : Tree) rets, t.name = f → t.Valid coreProgram rd [gen ^ j, gen ^ n, a, b] rets →
      t.pops coreProgram rd = (List.range' j m).map (mfPop rd a b) := by
  intro m
  induction m with
  | zero => intro j _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ m ih =>
    intro j hjm _ t rets htn hv
    obtain ⟨f', σ, bufs, kids, rfl⟩ : ∃ f' σ bufs kids, t = .node f' σ bufs kids := by
      cases t with
      | node f' σ bufs kids => exact ⟨f', σ, bufs, kids, rfl⟩
      | phantom => exact hv.elim
    have htn' : f = f' := htn.symm
    subst htn'
    obtain ⟨fn', hf', hpar, es, vs, hw, -, hev, hkv⟩ := id hv
    rw [hf] at hf'
    cases hf'
    rw [hp] at hpar
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
    obtain ⟨h0, h1, h2, h3⟩ := hpar
    have hws := Main.walk_straight σ [] (mfPre f) (mfPre_straight f)
    rw [← hb, hw] at hws
    obtain ⟨rfl, -⟩ := Out.ret.inj hws
    have hA : ∀ x, Stmt.atom x ∈ mfA → x.Holds rd σ := fun x hx =>
      hev (.atom x) (List.mem_flatMap.mpr ⟨.atom x, List.mem_append_left _ hx, List.mem_singleton_self _⟩)
    have h4 : σ (.n (val% «main_loop0» «main_loop1» "dup~0")) = σ (.n 3) * σ (.n (val% «main_loop0» «main_loop1» "xd")) := hA (.mul (.n (val% «main_loop0» «main_loop1» "dup~0")) (.n 3) (.n (val% «main_loop0» «main_loop1» "xd"))) (by simp [mfA])
    have h5 : σ (.n (val% «main_loop0» «main_loop1» "dup~1")) = σ (.n (val% «main_loop0» «main_loop1» "dup~0")) * σ (.n (val% «main_loop0» «main_loop1» "dup~0")) := hA (.mul (.n (val% «main_loop0» «main_loop1» "dup~1")) (.n (val% «main_loop0» «main_loop1» "dup~0")) (.n (val% «main_loop0» «main_loop1» "dup~0"))) (by simp [mfA])
    have h6 : σ (.n (val% «main_loop0» «main_loop1» "dup~2")) = σ (.n (val% «main_loop0» «main_loop1» "dup~1")) * σ (.n (val% «main_loop0» «main_loop1» "dup~1")) := hA (.mul (.n (val% «main_loop0» «main_loop1» "dup~2")) (.n (val% «main_loop0» «main_loop1» "dup~1")) (.n (val% «main_loop0» «main_loop1» "dup~1"))) (by simp [mfA])
    have h7 : σ (.n (val% «main_loop0» «main_loop1» "dup")) = σ (.n 2) * σ (.n (val% «main_loop0» «main_loop1» "dup~2")) := hA (.mul (.n (val% «main_loop0» «main_loop1» "dup")) (.n 2) (.n (val% «main_loop0» «main_loop1» "dup~2"))) (by simp [mfA])
    have h8 : σ (.n (val% «main_loop0» «main_loop1» "s3#0")) = word 2 0 := hA (.const (.n (val% «main_loop0» «main_loop1» "s3#0")) (word 2 0)) (by simp [mfA])
    have h9 : σ (.n (val% «main_loop0» «main_loop1» "s3#1")) = σ (.n (val% «main_loop0» «main_loop1» "xd")) * σ (.n (val% «main_loop0» «main_loop1» "s3#0")) := hA (.mul (.n (val% «main_loop0» «main_loop1» "s3#1")) (.n (val% «main_loop0» «main_loop1» "xd")) (.n (val% «main_loop0» «main_loop1» "s3#0"))) (by simp [mfA])
    have h10 : σ (.n (val% «main_loop0» «main_loop1» "s3#2")) = σ (.n (val% «main_loop0» «main_loop1» "s3#1")) + σ (.n (val% «main_loop0» «main_loop1» "bound")) := hA (.add (.n (val% «main_loop0» «main_loop1» "s3#2")) (.n (val% «main_loop0» «main_loop1» "s3#1")) (.n (val% «main_loop0» «main_loop1» "bound"))) (by simp [mfA])
    have h11 : σ (.n (val% «main_loop0» «main_loop1» "s3#3")) = word 2 0 := hA (.const (.n (val% «main_loop0» «main_loop1» "s3#3")) (word 2 0)) (by simp [mfA])
    have h12 : σ (.n (val% «main_loop0» «main_loop1» "s3#4")) = σ (.n (val% «main_loop0» «main_loop1» "xd")) * σ (.n (val% «main_loop0» «main_loop1» "s3#3")) := hA (.mul (.n (val% «main_loop0» «main_loop1» "s3#4")) (.n (val% «main_loop0» «main_loop1» "xd")) (.n (val% «main_loop0» «main_loop1» "s3#3"))) (by simp [mfA])
    have hcalls : calls ((mfPre f).flatMap (slEvs σ)) =
        [⟨f, [.n (val% «main_loop0» «main_loop1» "s3#4"), .n (val% «main_loop0» «main_loop1» "bound"), .n 2, .n 3], [], decide (σ (.n (val% «main_loop0» «main_loop1» "s3#2")) ≠ 0)⟩] := by
      rw [(Main.straight_parts σ _ (mfPre_straight f)).2.2.2]
      rfl
    rw [hcalls] at hkv
    obtain ⟨k, rfl⟩ : ∃ k, kids = [k] := by
      match kids, hkv with
      | [k], _ => exact ⟨k, rfl⟩
    obtain ⟨hkn, hk, -⟩ := hkv
    have hsp : SplicePops rd σ (mfPre f) [k.pops coreProgram rd]
        (Sig.atomsPops rd σ mfA ++ k.pops coreProgram rd) :=
      (SplicePops.of_fallPops (Sig.fallPops_atoms σ mfA_atoms)).append (splicePops_callIf _ _ _ _)
    have e := Tree.pops_of_prefix (ks' := []) hv hf hb hsp rfl (by rw [Tree.popsKids, Tree.popsKids]; rfl)
    rw [List.flatten_nil, List.append_nil] at e
    rw [e, List.range'_succ, List.map_cons]
    have hσ7 : σ (.n (val% «main_loop0» «main_loop1» "dup")) = a * (b * gen ^ j * (b * gen ^ j) * (b * gen ^ j * (b * gen ^ j))) := by
      rw [h7, h6, h5, h4, h0, h2, h3]
    have hpop : Sig.atomsPops rd σ mfA = [mfPop rd a b j] := by
      show [("dup_claims", (List.range 4).map fun k => (rd ((σ (.n (val% «main_loop0» «main_loop1» "dup"))).limb 0 * addressOfIndex (0 + k))).getD 0)] = _
      rw [hσ7]
      rfl
    rw [hpop, List.singleton_append]
    refine congrArg (mfPop rd a b j :: ·) ?_
    have htk : decide (σ (.n (val% «main_loop0» «main_loop1» "s3#2")) ≠ 0) = decide (j + 1 ≠ n) := by
      rw [h10, h9, h8, h0, h1]
      exact guard_taken hn (by omega)
    rw [htk] at hk
    rcases m with _ | m
    · have hn' : j + 1 = n := by omega
      simp only [hn', ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hk
      obtain ⟨⟨f'', σ', rfl⟩, -⟩ := hk
      rw [Tree.pops]
      rfl
    · have hn' : j + 1 ≠ n := by omega
      simp only [hn', ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hk
      have ha : ([.n (val% «main_loop0» «main_loop1» "s3#4"), .n (val% «main_loop0» «main_loop1» "bound"), .n 2, .n 3] : List V).map σ = [gen ^ (j + 1), gen ^ n, a, b] := by
        simp only [List.map_cons, List.map_nil, h12, h11, h0, h1, h2, h3, word_gen, gen_pow_mul_gen]
      rw [ha] at hk
      exact ih (j + 1) (by omega) (by omega) k _ hkn hk

/-! ## Against the claim tables -/

theorem length_flatMap_four {α : Type} {cells : α → List E} (hc : ∀ x, (cells x).length = 4) :
    ∀ l : List α, (l.flatMap cells).length = 4 * l.length
  | [] => rfl
  | x :: l => by rw [List.flatMap_cons, List.length_append, hc, length_flatMap_four hc l, List.length_cons]; ring

/-- **The entries read off a claim table**: the table at `g^P` holding the cells of `L ++ D`, iterations `0 ..< |D|`
from `b = g^|L|` read `D`'s cells. -/
theorem mfPops_table {α : Type} {cells : α → List E} (hc : ∀ x, (cells x).length = 4) {L D : List α} {rd : Reader}
    {P : ℕ} (hR : ReadsAt rd (gen ^ P) ((L ++ D).flatMap cells)) :
    (List.range' 0 D.length).map (mfPop rd (gen ^ P) (gen ^ L.length)) = D.map fun c => ("dup_claims", cells c) := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.length_map, List.length_range'] at h1
  rw [List.getElem_map, List.getElem_range', List.getElem_map, mfPop, Nat.one_mul, Nat.zero_add]
  refine congrArg (Prod.mk "dup_claims") (List.ext_getElem (by simp [hc]) fun k k1 k2 => ?_)
  simp only [List.length_map, List.length_range] at k1
  rw [List.getElem_map, List.getElem_range]
  have hidx : 4 * (L.length + j) + k < ((L ++ D).flatMap cells).length := by
    rw [length_flatMap_four hc, List.length_append]
    omega
  have hld := (hR _ hidx).2
  rw [limb0_gen_pow_mul] at hld
  rw [← pow_add, gen4, ← pow_add, limb0_gen_pow_mul, Nat.zero_add, Nat.add_assoc, hld, Option.getD_some]
  have hu := getD_flatMap_uniform (f := cells) (w := 4) (L ++ D) (fun a _ => hc a) (L.length + j)
    (by rw [List.length_append]; omega) k k1
  rw [List.getD_eq_getElem _ _ hidx, List.getD_eq_getElem _ _ (by rw [hc]; exact k1)] at hu
  rw [hu]
  congr 2
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

variable {fs : FnId → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

/-- **`main_loop0` pops the duplicate leanXMSS claims' cells** on a memory holding `main`'s words. -/
theorem mfL1_pops (hl : GuestLimits s w) (hn : (hm fs fp iv s w).nxd ≠ 0) {rd : Reader}
    (hL : MemL rd (hLmain fs fp iv s w)) (t : Tree) (rets : List E) (htn : t.name = fn_idx% «main_loop0»)
    (hv : t.Valid coreProgram rd
      [1, gen ^ (hm fs fp iv s w).nxd, (hm fs fp iv s w).a77, gen ^ (hm fs fp iv s w).nlx] rets) :
    t.pops coreProgram rd =
      (xPlan s w).duplicates.map fun c ↦ ("dup_claims", claimCells c.1.root c.1.parameter c.2) := by
  have hb := regions_lt hl
  have ed : (hm fs fp iv s w).nxd = (xPlan s w).duplicates.length := rfl
  have hX : rX s w = s.claims.xmss.length + (xPlan s w).duplicates.length := rfl
  have hv' : t.Valid coreProgram rd [gen ^ 0, gen ^ (xPlan s w).duplicates.length, gen ^ mfB fs fp iv s w 0,
      gen ^ s.claims.xmss.length] rets := by
    rw [pow_zero]; exact hv
  rw [mf_pops (mfL1_idx) mfL1_params mfL1_body (n := (xPlan s w).duplicates.length) (by omega) rd
    (gen ^ mfB fs fp iv s w 0) (gen ^ s.claims.xmss.length) (xPlan s w).duplicates.length 0 (by omega) (by omega) t rets
    htn hv']
  have hR := mf_reads fs fp iv s w hL (i := 0) (by omega)
  unfold hOwn at hR
  rw [List.getD_cons_zero] at hR
  have hc : ∀ c : LeanXmssClaim, (claimCells c.1.root c.1.parameter c.2).length = 4 := fun c =>
    mf_claimCells_length _ _ _
  exact mfPops_table hc hR

/-- **`main_loop1` pops the duplicate leanSPHINCS claims' cells** on a memory holding `main`'s words. -/
theorem mfL2_pops (hl : GuestLimits s w) (hn : (hm fs fp iv s w).nsd ≠ 0) {rd : Reader}
    (hL : MemL rd (hLmain fs fp iv s w)) (t : Tree) (rets : List E) (htn : t.name = fn_idx% «main_loop1»)
    (hv : t.Valid coreProgram rd
      [1, gen ^ (hm fs fp iv s w).nsd, (hm fs fp iv s w).a80, gen ^ (hm fs fp iv s w).nls] rets) :
    t.pops coreProgram rd =
      (sPlan s w).duplicates.map fun c ↦ ("dup_claims", claimCells c.1.publicSeed c.1.root c.2) := by
  have hb := regions_lt hl
  have ed : (hm fs fp iv s w).nsd = (sPlan s w).duplicates.length := rfl
  have hY : rY s w = s.claims.sphincs.length + (sPlan s w).duplicates.length := rfl
  have hv' : t.Valid coreProgram rd [gen ^ 0, gen ^ (sPlan s w).duplicates.length, gen ^ mfB fs fp iv s w 1,
      gen ^ s.claims.sphincs.length] rets := by
    rw [pow_zero]; exact hv
  rw [mf_pops (mfL2_idx) mfL2_params mfL2_body (n := (sPlan s w).duplicates.length) (by omega) rd
    (gen ^ mfB fs fp iv s w 1) (gen ^ s.claims.sphincs.length) (sPlan s w).duplicates.length 0 (by omega) (by omega) t rets
    htn hv']
  have hR := mf_reads fs fp iv s w hL (i := 1) (by omega)
  unfold hOwn at hR
  rw [List.getD_cons_succ, List.getD_cons_zero] at hR
  have hc : ∀ c : LeanSphincsClaim, (claimCells c.1.publicSeed c.1.root c.2).length = 4 := fun c =>
    mf_claimCells_length _ _ _
  exact mfPops_table hc hR

end
end LeanVM.Guest.B1.Main

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (CompleteAtDTBR Returns completeAtDTBR_of_relAtInP_on)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

/-- **`main_loop2` on an honest run, by trees popping its iterations' entries.** -/
theorem mainGoalL3R (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop2» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2»))
    (h0 : (hm fs fp iv s w).nrx ≠ 0) :
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop2» (hLmain fs fp iv s w)
      ([1, gen ^ (hm fs fp iv s w).nrx, gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        (hm fs fp iv s w).a117, (hm fs fp iv s w).a77] ++ lxTagWords) (Returns [])
      (fun rd t => t.pops coreProgram rd =
        (List.range' 0 (hRawX s w).length).flatMap (l2Pops (rawXD fs fp hn ((hRawX s w)[0]'(Nat.pos_of_ne_zero h0)))))
      ((hm fs fp iv s w).nrx * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2») := by
  have hpos : 0 < (hRawX s w).length := Nat.pos_of_ne_zero h0
  have hb := regions_lt hl
  have hnl : (hRawX s w).length ≤ rX s w := xRaw_le hl.signatureClaimsHeld
  have hX : s.claims.xmss.length ≤ rX s w := Nat.le_add_right _ _
  have hX' : rX s w ≤ 2 ^ 23 := by omega
  have hr : (hRawX s w).length < 2 ^ 34 := by omega
  have e : l2ArgsAt 0 (hRawX s w).length (rX s w) (hPos iv s w fs fp 2) (hPos iv s w fs fp 0) =
      [1, gen ^ (hm fs fp iv s w).nrx, gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        (hm fs fp iv s w).a117, (hm fs fp iv s w).a77] ++ lxTagWords := by
    rw [l2ArgsAt, pow_zero]
    rfl
  rw [← e]
  refine completeAtDTBR_of_relAtInP_on (fun fp' => ⟨_, fun rd hlow hL =>
    (rawX_loopP fs cert (rawXD fs fp hn (hRawX s w)[0]) hX' hr hlow hL 0 hpos fp'
      (fp' + (((hRawX s w).length - 0) * fs fn_idx% «main_loop2» + fs (tailKey fn_idx% «main_loop2»)))).relAtInP⟩) hT
    (loopPre_pow hpos (by omega) _) ?_
  simp [l2ArgsAt, logG_gen_pow (show (hRawX s w).length < 2 ^ 64 - 1 by omega)]
  rfl

end
end LeanVM.Guest.B1.Main

/-!
# `main`'s loops with their pops

The honest entries, none depending on the memory (`mainPopsH`): `dupXPops`, `dupSPops` (the duplicate claims' cells), `xRawPops`, `sRawPops` (each raw signature's index and check, `xRawPops_eq`, `sRawPops_eq` against `rawXD`, `rawSD`).

* `mainPopsS_l1`, `mainPopsS_l2`: `MainPopsS`' fields for `main_loop0`, `main_loop1` (`mfL1_pops`, `mfL2_pops`);
* `mainGoalL4R`: `main_loop3` on an honest run within its static bound, by trees popping its iterations' entries;
* `mainGoalsRR_l3`, `mainGoalsRR_l4`: `MainGoalsRR`'s fields for `main_loop2`, `main_loop3` (`mainGoalL3R`, `mainGoalL4R`);
* `mainSegs_d0`, `mainSegs_d1`, `mainSegs_r2`, `mainSegs_r3`: `MainSegs`' fields for the four loops, a loop not entered popping `[]`;
* `mainSegs_da`, `mainSegs_agg`: `MainSegs`' fields for `da_verify` popping `daPopsH` (`dv_pops`' entries on the honest columns) and `aggregate_claims` popping `batchPushes`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.Hints (claimCells)
open LeanVM.Guest.B1 (LowDef CompleteAtDTBR Returns completeAtDTBR_of_relAtInP_on)

@[expose] public section

/-! ## The honest entries -/

/-- The duplicate leanXMSS claims' cells. -/
def dupXPops (s : NodeStatement) (w : NodeWitness) : List Pop :=
  (xPlan s w).duplicates.map fun c ↦ ("dup_claims", claimCells c.1.root c.1.parameter c.2)

/-- The duplicate leanSPHINCS claims' cells. -/
def dupSPops (s : NodeStatement) (w : NodeWitness) : List Pop :=
  (sPlan s w).duplicates.map fun c ↦ ("dup_claims", claimCells c.1.publicSeed c.1.root c.2)

/-- Raw leanXMSS signature `i`'s entries, `d0` past the end. -/
def xRawPop (s : NodeStatement) (w : NodeWitness) (d0 : LeanXmssClaim × LeanXmss.Signature) (i : ℕ) : List Pop :=
  ("raw_index", [gen ^ (slotsOf (xPlan s w)).getD i 0]) ::
    Sig.xSegPops ((hRawX s w).getD i d0).1.1 ((hRawX s w).getD i d0).1.2 ((hRawX s w).getD i d0).2

/-- Raw leanSPHINCS signature `j`'s entries, `d0` past the end. -/
def sRawPop (s : NodeStatement) (w : NodeWitness) (d0 : LeanSphincsClaim × Sphincs.Signature) (j : ℕ) : List Pop :=
  ("sp_raw_index", [gen ^ (slotsOf (sPlan s w)).getD j 0]) ::
    Sig.spSegPops ((hRawS s w).getD j d0).1.1 ((hRawS s w).getD j d0).1.2 ((hRawS s w).getD j d0).2

/-- **`da_verify`'s honest entries**: its blob count, its challenge, its blobs' cells. -/
def daPopsH (w : NodeWitness) : List Pop :=
  (w.daMatrix.map fun p => ("da_n_blobs", [gen ^ p.2.rows.length]) ::
    ("da_challenge", [p.1.membershipChallenge]) :: Da.daSymPops p.2).getD []

/-- **The raw leanXMSS signatures' entries.** -/
def xRawPops (s : NodeStatement) (w : NodeWitness) : List Pop :=
  match hRawX s w with
  | [] => []
  | d0 :: _ => (List.range' 0 (hRawX s w).length).flatMap (xRawPop s w d0)

/-- **The raw leanSPHINCS signatures' entries.** -/
def sRawPops (s : NodeStatement) (w : NodeWitness) : List Pop :=
  match hRawS s w with
  | [] => []
  | d0 :: _ => (List.range' 0 (hRawS s w).length).flatMap (sRawPop s w d0)

/-- **`main`'s callees' honest entries**, the claim lists' digests' and the children's loop's given. -/
def mainPopsH (px ps p5 : Reader → List Pop) (s : NodeStatement) (w : NodeWitness) : MainPops :=
  ⟨px, ps, fun _ => dupXPops s w, fun _ => dupSPops s w, fun _ => xRawPops s w, fun _ => sRawPops s w,
    fun _ => daPopsH w, p5, fun _ => Hints.batchPushes w.batchingHints⟩

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

theorem xRawPops_eq (d0 : LeanXmssClaim × LeanXmss.Signature) :
    xRawPops s w = (List.range' 0 (hRawX s w).length).flatMap (xRawPop s w d0) := by
  unfold xRawPops
  split
  · next h => rw [h]; rfl
  · refine List.flatMap_congr fun i hi => ?_
    have hi : i < (hRawX s w).length := by simp at hi; omega
    simp only [xRawPop, List.getD_eq_getElem _ _ hi]

theorem sRawPops_eq (d0 : LeanSphincsClaim × Sphincs.Signature) :
    sRawPops s w = (List.range' 0 (hRawS s w).length).flatMap (sRawPop s w d0) := by
  unfold sRawPops
  split
  · next h => rw [h]; rfl
  · refine List.flatMap_congr fun i hi => ?_
    have hi : i < (hRawS s w).length := by simp at hi; omega
    simp only [sRawPop, List.getD_eq_getElem _ _ hi]

/-! ## Route S: the duplicate claims' loops -/

/-- **`MainPopsS.l1`**, `q` popping the duplicate leanXMSS claims. -/
theorem mainPopsS_l1 (hl : GuestLimits s w) {q : MainPops} (hq : ∀ rd, q.p0 rd = dupXPops s w) :
    (hm fs fp iv s w).nxd ≠ 0 → ∀ rd, LowDef 20 rd → MemL rd (hLmain fs fp iv s w) →
      ∀ (t : Tree) rets, t.name = fn_idx% «main_loop0» → t.Valid coreProgram rd
        [1, gen ^ (hm fs fp iv s w).nxd, (hm fs fp iv s w).a77, gen ^ (hm fs fp iv s w).nlx] rets →
        t.pops coreProgram rd = q.p0 rd := fun hn rd _ hL t rets htn hv => by
  rw [hq]
  exact mfL1_pops hl hn hL t rets htn hv

/-- **`MainPopsS.l2`**, `q` popping the duplicate leanSPHINCS claims. -/
theorem mainPopsS_l2 (hl : GuestLimits s w) {q : MainPops} (hq : ∀ rd, q.p1 rd = dupSPops s w) :
    (hm fs fp iv s w).nsd ≠ 0 → ∀ rd, LowDef 20 rd → MemL rd (hLmain fs fp iv s w) →
      ∀ (t : Tree) rets, t.name = fn_idx% «main_loop1» → t.Valid coreProgram rd
        [1, gen ^ (hm fs fp iv s w).nsd, (hm fs fp iv s w).a80, gen ^ (hm fs fp iv s w).nls] rets →
        t.pops coreProgram rd = q.p1 rd := fun hn rd _ hL t rets htn hv => by
  rw [hq]
  exact mfL2_pops hl hn hL t rets htn hv

/-! ## Route R: the raw signatures' loops -/

/-- **`main_loop3` on an honest run, by trees popping its iterations' entries.** -/
theorem mainGoalL4R (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop3» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»))
    (h0 : (hm fs fp iv s w).nrs ≠ 0) :
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop3» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nrs, gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        (hm fs fp iv s w).a117 * gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).a119] (Returns [])
      (fun rd t => t.pops coreProgram rd =
        (List.range' 0 (hRawS s w).length).flatMap (l4Pops (rawSD fs fp hn ((hRawS s w)[0]'(Nat.pos_of_ne_zero h0)))))
      ((hm fs fp iv s w).nrs * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3») := by
  have hpos : 0 < (hRawS s w).length := Nat.pos_of_ne_zero h0
  have hb := regions_lt hl
  have hnl : (hRawS s w).length ≤ rY s w := sRaw_le hl.signatureClaimsHeld
  have hY : s.claims.sphincs.length ≤ rY s w := Nat.le_add_right _ _
  have hr : (hRawS s w).length < 2 ^ 34 := by omega
  have e : ([gen ^ 0, gen ^ (hRawS s w).length, gen ^ rY s w, gen ^ (hPos iv s w fs fp 2 + rX s w),
      gen ^ (hRawX s w).length, gen ^ hPos iv s w fs fp 1, gen ^ hPos iv s w fs fp 3] : List E) =
      [1, gen ^ (hm fs fp iv s w).nrs, gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        (hm fs fp iv s w).a117 * gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).a119] := by
    rw [pow_zero, pow_add (a := gen) (hPos iv s w fs fp 2)]
    rfl
  rw [← e]
  refine completeAtDTBR_of_relAtInP_on (fun fp' => ⟨_, fun rd hlow hL =>
    (rawS_loopP fs cert (verifySigP fs cert) (rawSD fs fp hn (hRawS s w)[0]) (by omega) hr hlow hL 0 hpos fp'
      (fp' + (((hRawS s w).length - 0) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3»)))).relAtInP⟩) hT
    (loopPre_pow hpos (by omega) _) ?_
  simp [logG_gen_pow (show (hRawS s w).length < 2 ^ 64 - 1 by omega)]
  rfl

/-- **`MainGoalsRR.l3`**, `q` popping the raw leanXMSS signatures' entries. -/
theorem mainGoalsRR_l3 (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SB SK : FnId → ℕ}
    {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop} {q : MainPops} (hS : MainStaticsMain fs SB SK)
    (hq : ∀ rd, q.p2 rd = xRawPops s w) : (hm fs fp iv s w).nrx ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop2» (hLmain fs fp iv s w)
      ([1, gen ^ (hm fs fp iv s w).nrx, gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        (hm fs fp iv s w).a117, (hm fs fp iv s w).a77] ++ lxTagWords) (Returns [])
      (mainPredsHP fs SB SK Bv Pvs s w q).P2
      ((hm fs fp iv s w).nrx * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2») := fun h0 =>
  (mainGoalL3R hn hl hS.l3 h0).mono le_rfl fun rd t h => h.trans (by
    rw [hq, xRawPops_eq ((hRawX s w)[0]'(Nat.pos_of_ne_zero h0))]
    rfl)

/-- **`MainGoalsRR.l4`**, `q` popping the raw leanSPHINCS signatures' entries. -/
theorem mainGoalsRR_l4 (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SB SK : FnId → ℕ}
    {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop} {q : MainPops} (hS : MainStaticsMain fs SB SK)
    (hq : ∀ rd, q.p3 rd = sRawPops s w) : (hm fs fp iv s w).nrs ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop3» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nrs, gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        (hm fs fp iv s w).a117 * gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).a119] (Returns [])
      (mainPredsHP fs SB SK Bv Pvs s w q).P3
      ((hm fs fp iv s w).nrs * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3») := fun h0 =>
  (mainGoalL4R hn hl hS.l4 h0).mono le_rfl fun rd t h => h.trans (by
    rw [hq, sRawPops_eq ((hRawS s w)[0]'(Nat.pos_of_ne_zero h0))]
    rfl)

/-! ## The segments -/

theorem mainSegs_d0 {q : MainPops} (hq : ∀ rd, q.p0 rd = dupXPops s w) (rd : Reader) :
    SameStreams (if (hm fs 0 iv s w).nxd = 0 then [] else q.p0 rd)
      ((xPlan s w).duplicates.map fun c ↦ ("dup_claims", claimCells c.1.root c.1.parameter c.2)) := by
  rw [hq]
  split
  · next h => rw [List.eq_nil_of_length_eq_zero (show (xPlan s w).duplicates.length = 0 from h)]; exact SameStreams.refl _
  · exact SameStreams.refl _

theorem mainSegs_d1 {q : MainPops} (hq : ∀ rd, q.p1 rd = dupSPops s w) (rd : Reader) :
    SameStreams (if (hm fs 0 iv s w).nsd = 0 then [] else q.p1 rd)
      ((sPlan s w).duplicates.map fun c ↦ ("dup_claims", claimCells c.1.publicSeed c.1.root c.2)) := by
  rw [hq]
  split
  · next h => rw [List.eq_nil_of_length_eq_zero (show (sPlan s w).duplicates.length = 0 from h)]; exact SameStreams.refl _
  · exact SameStreams.refl _

theorem mainSegs_r2 (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {q : MainPops}
    (hq : ∀ rd, q.p2 rd = xRawPops s w) (rd : Reader) :
    SameStreams (if (hm fs 0 iv s w).nrx = 0 then [] else q.p2 rd)
      ((w.xmssSignatures.zip (xPlan s w).directSlots).flatMap
        (fun (c, slot) ↦ ("raw_index", [Hints.count slot]) :: Hints.xmssHints c.1.1 c.1.2 c.2)) := by
  split
  · next h =>
    rw [List.eq_nil_of_length_eq_zero (show w.xmssSignatures.length = 0 from h), List.zip_nil_left, List.flatMap_nil]
    exact SameStreams.refl _
  · next h =>
    have hp : 0 < (hRawX s w).length := Nat.pos_of_ne_zero h
    rw [hq, xRawPops_eq ((hRawX s w)[0]'hp)]
    exact rawX_pops_sameStreams fs 0 hn hl _

theorem mainSegs_r3 (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {q : MainPops}
    (hq : ∀ rd, q.p3 rd = sRawPops s w) (rd : Reader) :
    SameStreams (if (hm fs 0 iv s w).nrs = 0 then [] else q.p3 rd)
      ((w.sphincsSignatures.zip (sPlan s w).directSlots).flatMap
        (fun (c, slot) ↦ ("sp_raw_index", [Hints.count slot]) :: Hints.sphincsHints c.1.1 c.1.2 c.2)) := by
  split
  · next h =>
    rw [List.eq_nil_of_length_eq_zero (show w.sphincsSignatures.length = 0 from h), List.zip_nil_left,
      List.flatMap_nil]
    exact SameStreams.refl _
  · next h =>
    have hp : 0 < (hRawS s w).length := Nat.pos_of_ne_zero h
    rw [hq, sRawPops_eq ((hRawS s w)[0]'hp)]
    exact rawS_pops_sameStreams fs 0 hn hl _

theorem mainSegs_da (hn : NodeRelation bytecode iv s w) {q : MainPops} (hq : ∀ rd, q.pd rd = daPopsH w)
    (rd : Reader) : w.daMatrix.isSome → SameStreams (q.pd rd) (daSeg w) := by
  intro hs
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨-, hda, -, -⟩ := hn
  rw [DaDigestHeld, hp] at hda
  have hw := hda.2
  have hr : p.2.rows.length ≤ 1024 := le_trans hw.2.1 (by decide)
  rw [hq, daPopsH, daSeg, hp, Option.map_some, Option.map_some, Option.getD_some, Option.getD_some]
  exact Da.daPops_sameStreams p.1 p.2 hr

theorem mainSegs_agg {q : MainPops} (hq : ∀ rd, q.pa rd = Hints.batchPushes w.batchingHints) (rd : Reader) :
    w.children ≠ [] → SameStreams (q.pa rd) (Hints.batchPushes w.batchingHints) := fun _ => by
  rw [hq]
  exact SameStreams.refl _

end
end LeanVM.Guest.B1.Main
