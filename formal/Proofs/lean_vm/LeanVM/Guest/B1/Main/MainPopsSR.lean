/-
  LeanVM.Guest.B1.Main.MainPopsSR

  `main`'s loops' pops for `mainComplete_budgetPE`: route S for the duplicate claims' loops, route R for the raw signatures' loops, and their segments of the honest pushes.
-/

module

public import LeanVM.Guest.B1.Main.MainPushes
public import LeanVM.Guest.B1.Da.DaPops
public import LeanVM.Guest.B1.Main.MainHonestBudgetBR
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Main.MainHonestB
import LeanVM.Guest.Budget.BoundedR
import LeanVM.Guest.B1.Main.MainGoalsF
import LeanVM.Guest.B1.Main.MainGoalsHKid
public import LeanVM.Guest.B1.Main.RawAtSP
import LeanVM.Guest.B1.Common.MutePops
public import LeanVM.Guest.B1.Main.HintsX
import Mathlib.Data.List.GetD
public import LeanVM.Guest.B1.Sig.BlockPops
public import LeanVM.Guest.B1.Main.MainGoalsG
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop0
import LeanVM.Guest.Data.ValNames.main_loop1
import LeanVM.Guest.Data.ValNames.main_loop2
import LeanVM.Core.StmtsAppend
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop
import Std.Tactic.BVDecide.Normalize.BitVec

/-!
# `main_loop3` with its pops

`mainGoalRawXR`: `mainGoalRawXB` by trees popping the raw leanXMSS signatures' entries in order (`rawX_loopP`, `completeAtDTBR_of_relAtInP_on`).
-/

/-!
# The duplicate claims' loops, their pops

* `mfPop nc rd β a j`: iteration `j`'s entry, the `nc` words of slot `a + j` of the table at `g^β`;
* `dupLoop_pops`: a valid tree of a loop of atoms and a guarded self-call, from the counter `g^j`, pops iterations `j ..< n`' entries; `mf_pops`: so for a duplicate slots' loop of `main`, at either slot width (`DupPtr`, `dupTail`);
* `mfDupX_pops`, `mfDupS_pops`, `mfDupP_pops`: on a memory holding `main`'s words, every valid tree of `main_loop0` (`main_loop1`, `main_loop2`) at `main`'s arguments pops the duplicate leanXMSS claims' (leanSPHINCS claims', leanPCS statements') cells (`mfLoop_pops`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (LowDef)
open LeanVM.Guest.B1.Da (limb0_gen_pow_mul)
open LeanVM.Guest.B1.Digest (claimCells)

@[expose] public section

/-- A duplicate slots' loop's atoms after its pointer (`dupTail` but its self-call). -/
def dupTailA (nc dup s : ℕ) : List Stmt := (dupTail 0 nc dup s).take 6

theorem dupTail_split (f : FnId) (nc dup s : ℕ) : dupTail f nc dup s = dupTailA nc dup s ⧺
    [.callIf (.n (s + 2)) f [.n (s + 4), .n (val% «main_loop0» «main_loop1» «main_loop2» "bound"), .n 2, .n 3]] := rfl

/-- **Iteration `j`'s entry**: the `nc` words of slot `a + j` of the table at `g^β`. -/
def mfPop (nc : ℕ) (rd : Reader) (β a j : ℕ) : Pop :=
  ("dup_claims", (List.range nc).map fun k =>
    (rd ((gen ^ (β + nc * (a + j)) : E).limb 0 * addressOfIndex (0 + k))).getD 0)

/-- A block of atoms is straight and calls nothing. -/
theorem atomsOnly_parts : ∀ {A : List Stmt}, Sig.atomsOnly A = true →
    A.all Main.Stmt.straight = true ∧ A.filterMap Main.Stmt.callS = []
  | [], _ => ⟨rfl, rfl⟩
  | .atom a :: ss, h => by
    have ih := atomsOnly_parts (A := ss) (by simpa [Sig.atomsOnly] using h)
    exact ⟨by simp [Main.Stmt.straight, ih.1], (List.filterMap_cons_none rfl).trans ih.2⟩
  | .ite .. :: _, h | .match_ .. :: _, h | .call .. :: _, h | .callIf .. :: _, h
  | .dispatch .. :: _, h | .ret _ :: _, h => by simp [Sig.atomsOnly] at h

theorem atomsOnly_append : ∀ {xs ys : List Stmt}, Sig.atomsOnly xs = true → Sig.atomsOnly ys = true →
    Sig.atomsOnly (xs ++ ys) = true
  | [], _, _, h => h
  | .atom a :: xs, ys, h, h' => by
    simp only [List.cons_append, Sig.atomsOnly] at h ⊢
    exact atomsOnly_append h h'
  | .ite .. :: _, _, h, _ | .match_ .. :: _, _, h, _ | .call .. :: _, _, h, _ | .callIf .. :: _, _, h, _
  | .dispatch .. :: _, _, h, _ | .ret _ :: _, _, h, _ => by simp [Sig.atomsOnly] at h

/-- **A valid tree of a duplicate slots' loop**, from the counter `g^j` below `n`, pops iterations `j ..< n`' entries.
The loop's body is its atoms `A`, then its self-call under the guard `vg` with the next counter `vc`. `hstep` is
what the atoms give at iteration `j`: the entry `pop j`, the guard and the next counter. -/
theorem dupLoop_pops {f : FnId} {fn : Fn} {A : List Stmt} {vx vb vg vc : V} {pop : ℕ → Pop}
    (hf : coreProgram.find? f = some fn) (hp : fn.params = [vx, vb, .n 2, .n 3])
    (hb : fn.body = (A ⧺ [.callIf vg f [vc, vb, .n 2, .n 3]]) ⧺ [.ret []]) (hA : Sig.atomsOnly A = true)
    {n : ℕ} (hn : n < 2 ^ 34) (rd : Reader) (a b : E)
    (hstep : ∀ (σ : Val) (j : ℕ), (∀ e ∈ A.flatMap (Main.slEvs σ), e.Holds rd σ) → σ vx = gen ^ j → σ vb = gen ^ n →
      σ (.n 2) = a → σ (.n 3) = b →
        Sig.atomsPops rd σ A = [pop j] ∧ σ vg = gen ^ j * word 2 0 + gen ^ n ∧ σ vc = gen ^ (j + 1)) :
    ∀ m j, j + m = n → 0 < m → ∀ (t : Tree) rets, t.name = f → t.Valid coreProgram rd [gen ^ j, gen ^ n, a, b] rets →
      t.pops coreProgram rd = (List.range' j m).map pop := by
  have hs : (A ⧺ [.callIf vg f [vc, vb, .n 2, .n 3]]).all Main.Stmt.straight = true := by
    rw [List.all_append, (atomsOnly_parts hA).1]
    rfl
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
    have hws := Main.walk_straight σ [] _ hs
    rw [← hb, hw] at hws
    obtain ⟨rfl, -⟩ := Out.ret.inj hws
    obtain ⟨hpop, hg, hc⟩ := hstep σ j
      (fun e he => hev e (by rw [List.flatMap_append]; exact List.mem_append_left _ he)) h0 h1 h2 h3
    have hcalls : calls ((A ⧺ [.callIf vg f [vc, vb, .n 2, .n 3]]).flatMap (Main.slEvs σ)) =
        [⟨f, [vc, vb, .n 2, .n 3], [], decide (σ vg ≠ 0)⟩] := by
      rw [(Main.straight_parts σ _ hs).2.2.2, List.filterMap_append, (atomsOnly_parts hA).2]
      rfl
    rw [hcalls] at hkv
    obtain ⟨k, rfl⟩ : ∃ k, kids = [k] := by
      match kids, hkv with
      | [k], _ => exact ⟨k, rfl⟩
    obtain ⟨hkn, hk, -⟩ := hkv
    have hsp : SplicePops rd σ (A ⧺ [.callIf vg f [vc, vb, .n 2, .n 3]]) [k.pops coreProgram rd]
        (Sig.atomsPops rd σ A ++ k.pops coreProgram rd) :=
      (SplicePops.of_fallPops (Sig.fallPops_atoms σ hA)).append (splicePops_callIf _ _ _ _)
    have e := Tree.pops_of_prefix (ks' := []) hv hf hb hsp rfl (by rw [Tree.popsKids, Tree.popsKids]; rfl)
    rw [List.flatten_nil, List.append_nil] at e
    rw [e, List.range'_succ, List.map_cons, hpop, List.singleton_append]
    refine congrArg (pop j :: ·) ?_
    have htk : decide (σ vg ≠ 0) = decide (j + 1 ≠ n) := by
      rw [hg]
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
      have ha : ([vc, vb, .n 2, .n 3] : List V).map σ = [gen ^ (j + 1), gen ^ n, a, b] := by
        simp only [List.map_cons, List.map_nil, hc, h1, h2, h3]
      rw [ha] at hk
      exact ih (j + 1) (by omega) (by omega) k _ hkn hk

/-- **A valid tree of a duplicate slots' loop of `main`** (its pointer's products `pre`, then `dupTail`), from the
counter `g^j` below `n`, pops iterations `j ..< n`' entries. -/
theorem mf_pops {nc dup s : ℕ} {pre : List Stmt} (hD : DupPtr nc pre dup) (hpa : Sig.atomsOnly pre = true)
    (hpp : ∀ (rd : Reader) (σ : Val), Sig.atomsPops rd σ pre = []) {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) (hp : fn.params = [.n (val% «main_loop0» «main_loop1» «main_loop2» "xd"), .n (val% «main_loop0» «main_loop1» «main_loop2» "bound"), .n 2, .n 3])
    (hb : fn.body = (pre ++ dupTail f nc dup s) ⧺ [.ret []]) {n : ℕ} (hn : n < 2 ^ 34)
    (rd : Reader) (β a : ℕ) :
    ∀ m j, j + m = n → 0 < m → ∀ (t : Tree) rets, t.name = f →
      t.Valid coreProgram rd [gen ^ j, gen ^ n, gen ^ β, gen ^ a] rets →
      t.pops coreProgram rd = (List.range' j m).map (mfPop nc rd β a) := by
  refine dupLoop_pops (A := pre ++ dupTailA nc dup s) hf hp (by rw [hb, dupTail_split, ← List.append_assoc])
    (atomsOnly_append hpa rfl) hn rd _ _ fun σ j hA h0 h1 h2 h3 => ?_
  have hT : ∀ x, Stmt.atom x ∈ dupTailA nc dup s → x.Holds rd σ := fun x hx =>
    hA (.atom x) (Memory.atom_mem_slEvs (List.mem_append_right _ hx))
  have h8 : σ (.n s) = word 2 0 := hT (.const (.n s) (word 2 0)) (by simp [dupTailA, dupTail])
  have h9 : σ (.n (s + 1)) = σ (.n (val% «main_loop0» «main_loop1» «main_loop2» "xd")) * σ (.n s) :=
    hT (.mul (.n (s + 1)) (.n (val% «main_loop0» «main_loop1» «main_loop2» "xd")) (.n s)) (by simp [dupTailA, dupTail])
  have h10 : σ (.n (s + 2)) = σ (.n (s + 1)) + σ (.n (val% «main_loop0» «main_loop1» «main_loop2» "bound")) :=
    hT (.add (.n (s + 2)) (.n (s + 1)) (.n (val% «main_loop0» «main_loop1» «main_loop2» "bound"))) (by simp [dupTailA, dupTail])
  have h11 : σ (.n (s + 3)) = word 2 0 := hT (.const (.n (s + 3)) (word 2 0)) (by simp [dupTailA, dupTail])
  have h12 : σ (.n (s + 4)) = σ (.n (val% «main_loop0» «main_loop1» «main_loop2» "xd")) * σ (.n (s + 3)) :=
    hT (.mul (.n (s + 4)) (.n (val% «main_loop0» «main_loop1» «main_loop2» "xd")) (.n (s + 3))) (by simp [dupTailA, dupTail])
  have hd : σ (.n dup) = gen ^ (β + nc * (a + j)) :=
    hD.ptr rd σ j β a (fun e he => hA e (by rw [List.flatMap_append]; exact List.mem_append_left _ he)) h0 h2 h3
  refine ⟨?_, by rw [h10, h9, h8, h0, h1], by rw [h12, h11, h0, word_gen, gen_pow_mul_gen]⟩
  have e : Sig.atomsPops rd σ (pre ++ dupTailA nc dup s) =
      Sig.atomsPops rd σ pre ++ Sig.atomsPops rd σ (dupTailA nc dup s) := List.flatMap_append
  rw [e, hpp, List.nil_append]
  show [("dup_claims", (List.range nc).map fun k => (rd ((σ (.n dup)).limb 0 * addressOfIndex (0 + k))).getD 0)] = _
  rw [hd]
  rfl

/-! ## Against the claim tables -/

/-- **The entries read off a claim table**: the table at `g^P` holding the cells of `L ++ D`, `nc` an entry,
iterations `0 ..< |D|` from the declared count `|L|` read `D`'s cells. -/
theorem mfPops_table {nc : ℕ} {α : Type} {cells : α → List E} (hc : ∀ x, (cells x).length = nc) {L D : List α}
    {rd : Reader} {P : ℕ} (hR : ReadsAt rd (gen ^ P) ((L ++ D).flatMap cells)) :
    (List.range' 0 D.length).map (mfPop nc rd P L.length) = D.map fun c => ("dup_claims", cells c) := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.length_map, List.length_range'] at h1
  rw [List.getElem_map, List.getElem_range', List.getElem_map, mfPop, Nat.one_mul, Nat.zero_add]
  refine congrArg (Prod.mk "dup_claims") (List.ext_getElem (by simp [hc]) fun k k1 k2 => ?_)
  simp only [List.length_map, List.length_range] at k1
  rw [List.getElem_map, List.getElem_range]
  have hidx : nc * (L.length + j) + k < ((L ++ D).flatMap cells).length := by
    rw [mf_length_flatMap cells hc, List.length_append]
    calc nc * (L.length + j) + k < nc * (L.length + j + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ nc * (L.length + D.length) := Nat.mul_le_mul_left _ (by omega)
  have hld := (hR _ hidx).2
  rw [limb0_gen_pow_mul] at hld
  rw [limb0_gen_pow_mul, Nat.zero_add, Nat.add_assoc, hld, Option.getD_some]
  have hu := getD_flatMap_uniform (f := cells) (w := nc) (L ++ D) (fun a _ => hc a) (L.length + j)
    (by rw [List.length_append]; omega) k k1
  rw [List.getD_eq_getElem _ _ hidx, List.getD_eq_getElem _ _ (by rw [hc]; exact k1)] at hu
  rw [hu]
  congr 2
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

variable {fs : FnId → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

/-- **A duplicate slots' loop of `main` pops the duplicate entries' cells** on a memory holding `main`'s words: the
table is buffer `i`, holding the cells of the declared entries `L` then of the duplicates `D`. -/
theorem mfLoop_pops {nc dup s0 : ℕ} {pre : List Stmt} (hD : DupPtr nc pre dup) (hpa : Sig.atomsOnly pre = true)
    (hpp : ∀ (rd : Reader) (σ : Val), Sig.atomsPops rd σ pre = []) {f : FnId} {fn : Fn}
    (hfn : coreProgram.find? f = some fn ∧ fn.params = [.n (val% «main_loop0» «main_loop1» «main_loop2» "xd"), .n (val% «main_loop0» «main_loop1» «main_loop2» "bound"), .n 2, .n 3] ∧
      fn.body = (pre ++ dupTail f nc dup s0) ⧺ [.ret []])
    {α : Type} {cells : α → List E} (hc : ∀ x, (cells x).length = nc) {L D : List α} {i : ℕ} (hi : i < 11)
    (he : (hOwn iv s w).getD i [] = (L ++ D).flatMap cells) (hD0 : D.length ≠ 0) (hDn : D.length < 2 ^ 34)
    {rd : Reader} (hL : MemL rd (hLmain fs fp iv s w)) (t : Tree) (rets : List E) (htn : t.name = f)
    (hv : t.Valid coreProgram rd [1, gen ^ D.length, gen ^ mfB fs fp iv s w i, gen ^ L.length] rets) :
    t.pops coreProgram rd = D.map fun c => ("dup_claims", cells c) := by
  have hv' : t.Valid coreProgram rd [gen ^ 0, gen ^ D.length, gen ^ mfB fs fp iv s w i, gen ^ L.length] rets := by
    rw [pow_zero]; exact hv
  rw [mf_pops hD hpa hpp hfn.1 hfn.2.1 hfn.2.2 hDn rd (mfB fs fp iv s w i) L.length D.length 0 (by omega)
    (by omega) t rets htn hv']
  have hR := mf_reads fs fp iv s w hL hi
  rw [he] at hR
  exact mfPops_table hc hR

/-- **`main_loop0` pops the duplicate leanXMSS claims' cells** on a memory holding `main`'s words. -/
theorem mfDupX_pops (hl : GuestLimits s w) (hn : (hm fs fp iv s w).nxd ≠ 0) {rd : Reader}
    (hL : MemL rd (hLmain fs fp iv s w)) (t : Tree) (rets : List E) (htn : t.name = fn_idx% «main_loop0»)
    (hv : t.Valid coreProgram rd
      [1, gen ^ (hm fs fp iv s w).nxd, (hm fs fp iv s w).a77, gen ^ (hm fs fp iv s w).nlx] rets) :
    t.pops coreProgram rd =
      (xPlan s w).duplicates.map fun c ↦ ("dup_claims", xCells c) := by
  have hb := regions_lt hl
  have hX : rX s w = s.claims.xmss.length + (xPlan s w).duplicates.length := rfl
  rw [xCells_toClaim]
  exact mfLoop_pops dupPtr5 rfl (fun _ _ => rfl) dupX_found (cells := fun c : LeanXmssClaim ↦ c.toClaim.toList)
    (fun c ↦ claimCells_length c.toClaim) (i := 1) (by omega) rfl hn (by omega) hL t rets htn hv

/-- **`main_loop1` pops the duplicate leanSPHINCS claims' cells** on a memory holding `main`'s words. -/
theorem mfDupS_pops (hl : GuestLimits s w) (hn : (hm fs fp iv s w).nsd ≠ 0) {rd : Reader}
    (hL : MemL rd (hLmain fs fp iv s w)) (t : Tree) (rets : List E) (htn : t.name = fn_idx% «main_loop1»)
    (hv : t.Valid coreProgram rd
      [1, gen ^ (hm fs fp iv s w).nsd, (hm fs fp iv s w).a80, gen ^ (hm fs fp iv s w).nls] rets) :
    t.pops coreProgram rd =
      (sPlan s w).duplicates.map fun c ↦ ("dup_claims", sCells c) := by
  have hb := regions_lt hl
  have hY : rY s w = s.claims.sphincs.length + (sPlan s w).duplicates.length := rfl
  rw [sCells_toClaim]
  exact mfLoop_pops dupPtr5 rfl (fun _ _ => rfl) dupS_found (cells := fun c : LeanSphincsClaim ↦ c.toClaim.toList)
    (fun c ↦ claimCells_length c.toClaim) (i := 2) (by omega) rfl hn (by omega) hL t rets htn hv

/-- **`main_loop2` pops the duplicate leanPCS statements' cells** on a memory holding `main`'s words. -/
theorem mfDupP_pops (hl : GuestLimits s w) (hn : (hm fs fp iv s w).npd ≠ 0) {rd : Reader}
    (hL : MemL rd (hLmain fs fp iv s w)) (t : Tree) (rets : List E) (htn : t.name = fn_idx% «main_loop2»)
    (hv : t.Valid coreProgram rd
      [1, gen ^ (hm fs fp iv s w).npd, (hm fs fp iv s w).aPc, gen ^ (hm fs fp iv s w).npc] rets) :
    t.pops coreProgram rd =
      (pPlan s w).duplicates.map fun c ↦ ("dup_claims", pCells c) := by
  have hb := regions_lt hl
  have hP : rP s w = s.claims.pcs.length + (pPlan s w).duplicates.length := rfl
  exact mfLoop_pops dupPtr3 rfl (fun _ _ => rfl) dupP_found (cells := pCells) pcsStatementCells_length (i := 3) (by omega) rfl
    hn (by omega) hL t rets htn hv

end
end LeanVM.Guest.B1.Main

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (CompleteAtDTBR Returns completeAtDTBR_of_relAtInP_on)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

/-- **`main_loop3` on an honest run, by trees popping its iterations' entries.** -/
theorem mainGoalRawXR (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop3» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»))
    (h0 : (hm fs fp iv s w).nrx ≠ 0) :
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop3» (hLmain fs fp iv s w)
      ([1, gen ^ (hm fs fp iv s w).nrx, gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        (hm fs fp iv s w).a117, (hm fs fp iv s w).a77]) (Returns [])
      (fun rd t => t.pops coreProgram rd =
        (List.range' 0 (hRawX s w).length).flatMap (rawXPops (rawXD fs fp hn ((hRawX s w)[0]'(Nat.pos_of_ne_zero h0)))))
      ((hm fs fp iv s w).nrx * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3») := by
  have hpos : 0 < (hRawX s w).length := Nat.pos_of_ne_zero h0
  have hb := regions_lt hl
  have hnl : (hRawX s w).length ≤ rX s w := xRaw_le hl.signatureClaimsHeld
  have hX : s.claims.xmss.length ≤ rX s w := Nat.le_add_right _ _
  have hX' : rX s w ≤ 2 ^ 23 := by omega
  have hr : (hRawX s w).length < 2 ^ 34 := by omega
  have e : rawXArgsAt 0 (hRawX s w).length (rX s w) (hPos iv s w fs fp 4) (hPos iv s w fs fp 1) =
      [1, gen ^ (hm fs fp iv s w).nrx, gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        (hm fs fp iv s w).a117, (hm fs fp iv s w).a77] := by
    rw [rawXArgsAt, pow_zero]
    rfl
  rw [← e]
  refine completeAtDTBR_of_relAtInP_on (fun fp' => ⟨_, fun rd hlow hL =>
    (rawX_loopP fs cert (rawXD fs fp hn (hRawX s w)[0]) hX' hr hlow hL 0 hpos fp'
      (fp' + (((hRawX s w).length - 0) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3»)))).relAtInP⟩) hT
    (loopPre_pow hpos (by omega) _) ?_
  simp [rawXArgsAt, logG_gen_pow (show (hRawX s w).length < 2 ^ 64 - 1 by omega)]
  rfl

end
end LeanVM.Guest.B1.Main

/-!
# `main`'s loops with their pops

The honest entries, none depending on the memory (`mainPopsH`): `dupXPops`, `dupSPops`, `dupPPops` (the duplicate entries' cells), `xRawPops`, `sRawPops` (each raw signature's index and check, `xRawPops_eq`, `sRawPops_eq` against `rawXD`, `rawSD`), `pRawPops` (the honest pushes' raw leanPCS segment).

* `mainPopsS_dupX`, `mainPopsS_dupS`, `mainPopsS_dupP`: `MainPopsS`' fields for `main_loop0`, `main_loop1`, `main_loop2` (`mfDupX_pops`, `mfDupS_pops`, `mfDupP_pops`);
* `mainGoalRawSR`: `main_loop4` on an honest run within its static bound, by trees popping its iterations' entries;
* `mainGoalsRR_rawX`, `mainGoalsRR_rawS`: `MainGoalsRR`'s fields for `main_loop3`, `main_loop4` (`mainGoalRawXR`, `mainGoalRawSR`);
* `mainSegs_dupX`, `mainSegs_dupS`, `mainSegs_dupP`, `mainSegs_rawX`, `mainSegs_rawS`, `mainSegs_rawP`: `MainSegs`' fields for the six loops, a loop not entered popping `[]`;
* `mainSegs_da`, `mainSegs_agg`: `MainSegs`' fields for `da_verify` popping `daPopsH` (`dv_pops`' entries on the honest columns) and `aggregate_claims` popping `batchPushes`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (LowDef CompleteAtDTBR Returns completeAtDTBR_of_relAtInP_on)

@[expose] public section

/-! ## The honest entries -/

/-- The duplicate leanXMSS claims' cells. -/
def dupXPops (s : NodeStatement) (w : NodeWitness) : List Pop :=
  (xPlan s w).duplicates.map fun c ↦ ("dup_claims", xCells c)

/-- The duplicate leanSPHINCS claims' cells. -/
def dupSPops (s : NodeStatement) (w : NodeWitness) : List Pop :=
  (sPlan s w).duplicates.map fun c ↦ ("dup_claims", sCells c)

/-- The duplicate leanPCS statements' cells. -/
def dupPPops (s : NodeStatement) (w : NodeWitness) : List Pop :=
  (pPlan s w).duplicates.map fun c ↦ ("dup_claims", pCells c)

/-- **The raw leanPCS statements' entries**: the honest pushes' raw leanPCS segment, each statement's slot then its
hints. -/
def pRawPops (s : NodeStatement) (w : NodeWitness) : List Pop :=
  (w.pcsStatements.zip (pPlan s w).directSlots).flatMap
    (fun (raw, slot) ↦ ("pcs_raw_index", [Hints.count slot]) :: Hints.pcsStatementHints raw.2)

/-- Raw leanXMSS signature `i`'s entries, `d0` past the end. -/
noncomputable def xRawPop (s : NodeStatement) (w : NodeWitness) (d0 : LeanXmssClaim × LeanXmss.Signature) (i : ℕ) : List Pop :=
  ("raw_index", [gen ^ (slotsOf (xPlan s w)).getD i 0]) ::
    Sig.xmssPops ((hRawX s w).getD i d0).1.1
      ((hRawX s w).getD i d0).1.2 ((hRawX s w).getD i d0).2

/-- Raw leanSPHINCS signature `j`'s entries, `d0` past the end. -/
noncomputable def sRawPop (s : NodeStatement) (w : NodeWitness) (d0 : LeanSphincsClaim × Sphincs.Signature) (j : ℕ) : List Pop :=
  ("sp_raw_index", [gen ^ (slotsOf (sPlan s w)).getD j 0]) ::
    Sig.sphSegPops ((hRawS s w).getD j d0).1.1 ((hRawS s w).getD j d0).1.2 ((hRawS s w).getD j d0).2

/-- **`da_verify`'s honest entries**: its blob count, its challenge, its blobs' cells. -/
def daPopsH (w : NodeWitness) : List Pop :=
  (w.daMatrix.map fun p => ("da_n_blobs", [gen ^ p.2.rows.length]) ::
    ("da_challenge", [p.1.membershipChallenge]) :: Da.daSymPops p.2).getD []

/-- **The raw leanXMSS signatures' entries.** -/
noncomputable def xRawPops (s : NodeStatement) (w : NodeWitness) : List Pop :=
  match hRawX s w with
  | [] => []
  | d0 :: _ => (List.range' 0 (hRawX s w).length).flatMap (xRawPop s w d0)

/-- **The raw leanSPHINCS signatures' entries.** -/
noncomputable def sRawPops (s : NodeStatement) (w : NodeWitness) : List Pop :=
  match hRawS s w with
  | [] => []
  | d0 :: _ => (List.range' 0 (hRawS s w).length).flatMap (sRawPop s w d0)

/-- **`main`'s callees' honest entries**, the claim lists' digests' and the children's two loops' given. -/
noncomputable def mainPopsH (px ps pp p5 p6 : Reader → List Pop) (s : NodeStatement) (w : NodeWitness) :
    MainPops where
  px := px
  ps := ps
  pp := pp
  p0 := fun _ => dupXPops s w
  p1 := fun _ => dupSPops s w
  pc := fun _ => dupPPops s w
  p2 := fun _ => xRawPops s w
  p3 := fun _ => sRawPops s w
  pr := fun _ => pRawPops s w
  pd := fun _ => daPopsH w
  p5 := p5
  p6 := p6
  pa := fun _ => Hints.batchPushes w.batchingHints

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

/-- **`MainPopsS.dupX`**, `q` popping the duplicate leanXMSS claims. -/
theorem mainPopsS_dupX (hl : GuestLimits s w) {q : MainPops} (hq : ∀ rd, q.p0 rd = dupXPops s w) :
    (hm fs fp iv s w).nxd ≠ 0 → ∀ rd, LowDef 20 rd → MemL rd (hLmain fs fp iv s w) →
      ∀ (t : Tree) rets, t.name = fn_idx% «main_loop0» → t.Valid coreProgram rd
        [1, gen ^ (hm fs fp iv s w).nxd, (hm fs fp iv s w).a77, gen ^ (hm fs fp iv s w).nlx] rets →
        t.pops coreProgram rd = q.p0 rd := fun hn rd _ hL t rets htn hv => by
  rw [hq]
  exact mfDupX_pops hl hn hL t rets htn hv

/-- **`MainPopsS.dupS`**, `q` popping the duplicate leanSPHINCS claims. -/
theorem mainPopsS_dupS (hl : GuestLimits s w) {q : MainPops} (hq : ∀ rd, q.p1 rd = dupSPops s w) :
    (hm fs fp iv s w).nsd ≠ 0 → ∀ rd, LowDef 20 rd → MemL rd (hLmain fs fp iv s w) →
      ∀ (t : Tree) rets, t.name = fn_idx% «main_loop1» → t.Valid coreProgram rd
        [1, gen ^ (hm fs fp iv s w).nsd, (hm fs fp iv s w).a80, gen ^ (hm fs fp iv s w).nls] rets →
        t.pops coreProgram rd = q.p1 rd := fun hn rd _ hL t rets htn hv => by
  rw [hq]
  exact mfDupS_pops hl hn hL t rets htn hv

/-- **`MainPopsS.dupP`**, `q` popping the duplicate leanPCS statements. -/
theorem mainPopsS_dupP (hl : GuestLimits s w) {q : MainPops} (hq : ∀ rd, q.pc rd = dupPPops s w) :
    (hm fs fp iv s w).npd ≠ 0 → ∀ rd, LowDef 20 rd → MemL rd (hLmain fs fp iv s w) →
      ∀ (t : Tree) rets, t.name = fn_idx% «main_loop2» → t.Valid coreProgram rd
        [1, gen ^ (hm fs fp iv s w).npd, (hm fs fp iv s w).aPc, gen ^ (hm fs fp iv s w).npc] rets →
        t.pops coreProgram rd = q.pc rd := fun hn rd _ hL t rets htn hv => by
  rw [hq]
  exact mfDupP_pops hl hn hL t rets htn hv

/-! ## Route R: the raw signatures' loops -/

/-- **`main_loop4` on an honest run, by trees popping its iterations' entries.** -/
theorem mainGoalRawSR (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop4» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop4» + fs fn_idx% «main_loop4»))
    (h0 : (hm fs fp iv s w).nrs ≠ 0) :
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop4» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nrs, gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        (hm fs fp iv s w).spCover,
        gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).tabsW] (Returns [])
      (fun rd t => t.pops coreProgram rd =
        (List.range' 0 (hRawS s w).length).flatMap (rawSPops (rawSD fs fp hn ((hRawS s w)[0]'(Nat.pos_of_ne_zero h0)))))
      ((hm fs fp iv s w).nrs * iterK fs SK fn_idx% «main_loop4» + fs fn_idx% «main_loop4») := by
  have hpos : 0 < (hRawS s w).length := Nat.pos_of_ne_zero h0
  have hb := regions_lt hl
  have hnl : (hRawS s w).length ≤ rY s w := sRaw_le hl.signatureClaimsHeld
  have hY : s.claims.sphincs.length ≤ rY s w := Nat.le_add_right _ _
  have hr : (hRawS s w).length < 2 ^ 34 := by omega
  have e : ([gen ^ 0, gen ^ (hRawS s w).length, gen ^ rY s w, gen ^ (hPos iv s w fs fp 4 + rX s w),
      gen ^ (hRawX s w).length, gen ^ hPos iv s w fs fp 2, gen ^ hTab fs fp iv s w] : List E) =
      [1, gen ^ (hm fs fp iv s w).nrs, gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        (hm fs fp iv s w).spCover,
        gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).tabsW] := by
    rw [pow_zero, pow_add (a := gen) (hPos iv s w fs fp 4), hm_tabsW]
    rfl
  rw [← e]
  refine completeAtDTBR_of_relAtInP_on (fun fp' => ⟨_, fun rd hlow hL =>
    (rawS_loopP fs cert (rawSD fs fp hn (hRawS s w)[0]) (by omega) hr hlow hL 0 hpos fp'
      (fp' + (((hRawS s w).length - 0) * fs fn_idx% «main_loop4» + fs (tailKey fn_idx% «main_loop4»)))).relAtInP⟩) hT
    (loopPre_pow hpos (by omega) _) ?_
  simp [logG_gen_pow (show (hRawS s w).length < 2 ^ 64 - 1 by omega)]
  rfl

/-- **`MainGoalsRR.rawX`**, `q` popping the raw leanXMSS signatures' entries. -/
theorem mainGoalsRR_rawX (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SB SK : FnId → ℕ}
    {Bw Bv : ℕ → ℕ} {Pws Pvs : ℕ → Tree → Prop} {q : MainPops} (hS : MainStaticsMain fs SB SK)
    (hq : ∀ rd, q.p2 rd = xRawPops s w) : (hm fs fp iv s w).nrx ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop3» (hLmain fs fp iv s w)
      ([1, gen ^ (hm fs fp iv s w).nrx, gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        (hm fs fp iv s w).a117, (hm fs fp iv s w).a77]) (Returns [])
      (mainPredsHP fs SB SK Bw Bv Pws Pvs iv s w q).P2
      ((hm fs fp iv s w).nrx * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3») := fun h0 =>
  (mainGoalRawXR hn hl hS.rawX h0).mono le_rfl fun rd t h => h.trans (by
    rw [hq, xRawPops_eq ((hRawX s w)[0]'(Nat.pos_of_ne_zero h0))]
    rfl)

/-- **`MainGoalsRR.rawS`**, `q` popping the raw leanSPHINCS signatures' entries. -/
theorem mainGoalsRR_rawS (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SB SK : FnId → ℕ}
    {Bw Bv : ℕ → ℕ} {Pws Pvs : ℕ → Tree → Prop} {q : MainPops} (hS : MainStaticsMain fs SB SK)
    (hq : ∀ rd, q.p3 rd = sRawPops s w) : (hm fs fp iv s w).nrs ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop4» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nrs, gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        (hm fs fp iv s w).spCover,
        gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).tabsW] (Returns [])
      (mainPredsHP fs SB SK Bw Bv Pws Pvs iv s w q).P3
      ((hm fs fp iv s w).nrs * iterK fs SK fn_idx% «main_loop4» + fs fn_idx% «main_loop4») := fun h0 =>
  (mainGoalRawSR hn hl hS.rawS h0).mono le_rfl fun rd t h => h.trans (by
    rw [hq, sRawPops_eq ((hRawS s w)[0]'(Nat.pos_of_ne_zero h0))]
    rfl)

/-! ## The segments -/

theorem mainSegs_dupX {q : MainPops} (hq : ∀ rd, q.p0 rd = dupXPops s w) (rd : Reader) :
    SameStreams (if (hm fs 0 iv s w).nxd = 0 then [] else q.p0 rd)
      ((xPlan s w).duplicates.map fun c ↦ ("dup_claims", xCells c)) := by
  rw [hq]
  split
  · next h => rw [List.eq_nil_of_length_eq_zero (show (xPlan s w).duplicates.length = 0 from h)]; exact SameStreams.refl _
  · exact SameStreams.refl _

theorem mainSegs_dupS {q : MainPops} (hq : ∀ rd, q.p1 rd = dupSPops s w) (rd : Reader) :
    SameStreams (if (hm fs 0 iv s w).nsd = 0 then [] else q.p1 rd)
      ((sPlan s w).duplicates.map fun c ↦ ("dup_claims", sCells c)) := by
  rw [hq]
  split
  · next h => rw [List.eq_nil_of_length_eq_zero (show (sPlan s w).duplicates.length = 0 from h)]; exact SameStreams.refl _
  · exact SameStreams.refl _

theorem mainSegs_dupP {q : MainPops} (hq : ∀ rd, q.pc rd = dupPPops s w) (rd : Reader) :
    SameStreams (if (hm fs 0 iv s w).npd = 0 then [] else q.pc rd)
      ((pPlan s w).duplicates.map fun c ↦ ("dup_claims", pCells c)) := by
  rw [hq]
  split
  · next h => rw [List.eq_nil_of_length_eq_zero (show (pPlan s w).duplicates.length = 0 from h)]; exact SameStreams.refl _
  · exact SameStreams.refl _

theorem mainSegs_rawX (hn : NodeRelation bytecode iv s w) {q : MainPops}
    (hq : ∀ rd, q.p2 rd = xRawPops s w) (rd : Reader) :
    SameStreams (if (hm fs 0 iv s w).nrx = 0 then [] else q.p2 rd)
      ((w.xmssSignatures.zip (xPlan s w).directSlots).flatMap
        (fun (c, slot) ↦ ("raw_index", [Hints.count slot]) ::
            Hints.xmssHints c.1.1 c.1.2 c.2)) := by
  split
  · next h =>
    rw [List.eq_nil_of_length_eq_zero (show w.xmssSignatures.length = 0 from h), List.zip_nil_left, List.flatMap_nil]
    exact SameStreams.refl _
  · next h =>
    have hp : 0 < (hRawX s w).length := Nat.pos_of_ne_zero h
    rw [hq, xRawPops_eq ((hRawX s w)[0]'hp)]
    exact rawX_pops_sameStreams fs 0 hn _

theorem mainSegs_rawS (hn : NodeRelation bytecode iv s w) {q : MainPops}
    (hq : ∀ rd, q.p3 rd = sRawPops s w) (rd : Reader) :
    SameStreams (if (hm fs 0 iv s w).nrs = 0 then [] else q.p3 rd)
      ((w.sphincsSignatures.zip (sPlan s w).directSlots).flatMap
        (fun (c, slot) ↦ ("sp_raw_index", [Hints.count slot]) ::
            Hints.sphincsHints c.1.1 c.1.2 c.2)) := by
  split
  · next h =>
    rw [List.eq_nil_of_length_eq_zero (show w.sphincsSignatures.length = 0 from h), List.zip_nil_left,
      List.flatMap_nil]
    exact SameStreams.refl _
  · next h =>
    have hp : 0 < (hRawS s w).length := Nat.pos_of_ne_zero h
    rw [hq, sRawPops_eq ((hRawS s w)[0]'hp)]
    exact rawS_pops_sameStreams fs 0 hn _

theorem mainSegs_rawP {q : MainPops} (hq : ∀ rd, q.pr rd = pRawPops s w) (rd : Reader) :
    SameStreams (if (hm fs 0 iv s w).nrp = 0 then [] else q.pr rd)
      ((w.pcsStatements.zip (pPlan s w).directSlots).flatMap
        (fun (raw, slot) ↦ ("pcs_raw_index", [Hints.count slot]) :: Hints.pcsStatementHints raw.2)) := by
  rw [hq]
  split
  · next h =>
    rw [List.eq_nil_of_length_eq_zero (show w.pcsStatements.length = 0 from h), List.zip_nil_left, List.flatMap_nil]
    exact SameStreams.refl _
  · exact SameStreams.refl _

theorem mainSegs_da (hn : NodeRelation bytecode iv s w) {q : MainPops} (hq : ∀ rd, q.pd rd = daPopsH w)
    (rd : Reader) : w.daMatrix.isSome → SameStreams (q.pd rd) (daSeg w) := by
  intro hs
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hs
  have hda := hn.daDigestHeld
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
