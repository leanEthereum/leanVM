/-
  LeanVM.Guest.B1.Main.L5E

  `main`'s children's two loops with their pops, every node exact on the memory: the statements' loop's
  (`mainGoalsRR_l5E`) and, given each child's `verify_sub` call's trees exact, the proofs' loop's (`mainGoalsRR_l6E`).
-/

module

public import LeanVM.Guest.B1.Main.L5RPops
public import LeanVM.Guest.B1.Main.MainGoalsL5TBR
public import LeanVM.Guest.B1.Main.MainGoalsL6
public import LeanVM.Guest.B1.Main.MainHonestE
import LeanVM.Guest.Exact.Kids
import LeanVM.Guest.Exact.FreeMain
public import LeanVM.Guest.Data.NameStrings
import Clean.Circuit.Explicit
import LeanVM.Guest.B1.Main.Loop4

/-!
# The children's loops, every node exact

`main_loop6`'s body has no computed hint (`l5_pinned`); its claim lists' digests are exact for free at each entry size (`child_claim_list_digest_exactFree`), and the statement's digest (`statement_digest_exactFree`). So a valid tree of `L5From` is exact (`l5From_every`), and `mainGoalsRR_l5E` gives `MainGoalsRR.l5` with every node of the loop's tree exact, `q` popping `l5PopsH`.

`main_loop7`'s body has none either (`l6_pinned`), so a valid tree of `L6From` whose `verify_sub` trees are exact is exact (`l6From_every`), and `mainGoalsRR_l6E` gives `MainGoalsRR.l6` with every node exact, `q` popping `l6PopsH`, given `verify_sub`'s trees exact.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Core

@[expose] public section

/-- `child_claim_list_digest` passes `exactFree` at each entry size. -/
theorem child_claim_list_digest_exactFree : ∀ W ∈ B1.Digest.listFnsAll, ExactFreeG W.childDigest :=
  B1.Digest.forall_listFnsAll (exactFreeG_of (j := idx% «child_claim_list_digest__L5») (by decide +kernel))
    (exactFreeG_of (j := idx% «child_claim_list_digest__L3») (by decide +kernel))

end
end LeanVM.Guest.Memory

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.B1 (LowDef CompleteAtDTB CompleteAtDTBR Returns)

@[expose] public section

/-- `main_loop6`'s own computed hints are pinned by the next atom: it has none. -/
theorem l5_pinned :
    Stmt.blockNextOk isComputed pinsInverse (fn% «main_loop6»).body = true := by
  rw [l5_body]; decide +kernel

/-- `main_loop7`'s own computed hints are pinned by the next atom: it has none. -/
theorem l6_pinned :
    Stmt.blockNextOk isComputed pinsInverse (fn% «main_loop7»).body = true := by
  rw [l6_body]; decide +kernel

/-- **A valid tree of `L5From` is exact.** -/
theorem l5From_every {rd : Reader} {ex es ep : ℕ → ℕ} {Pxs Pss Pps : ℕ → Tree → Prop} :
    ∀ m c (t : Tree) (args rets : List E), t.Valid coreProgram rd args rets →
      L5From ex es ep Pxs Pss Pps m c t → t.Every (ExactAt coreProgram rd) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ h; exact h.elim
  | succ m ih =>
    intro c t args rets hv hL
    obtain ⟨σ, bufs, ks, rfl, -, -, -, hK⟩ := hL
    have hv' := hv
    obtain ⟨fn', hf', -, es', vs, hw, -, -, hkv⟩ := hv'
    rw [l5_idx] at hf'
    obtain rfl := Option.some.inj hf'
    have hw' : walk σ (fn% «main_loop6»).body = .ret (l5Evs σ) [] := by
      rw [l5_body, ← l5Body, l5Body_split]
      exact Main.walk_straight σ [] (l5Pre ++ [l5Tail]) l5Pre_straight
    rw [hw'] at hw
    cases hw
    rw [l5_calls σ] at hkv
    refine Tree.every_node.mpr ⟨exactAt_of_body l5_idx l5_pinned hv rd, everyKids_of_kidsT hkv
      (by simp [l5CallList, l5CallsB, l5Ts, l5TsB]) hK fun cl T hm _ t hn htv hT => ?_⟩
    simp only [l5CallList, l5CallsB, l5Ts, l5TsB, List.cons_append, List.nil_append, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact every_exact_of_free (child_claim_list_digest_exactFree _ B1.Digest.listFns5_mem) htv hn rd
    · exact every_exact_of_free (child_claim_list_digest_exactFree _ B1.Digest.listFns5_mem) htv hn rd
    · exact every_exact_of_free (child_claim_list_digest_exactFree _ B1.Digest.listFns3_mem) htv hn rd
    · exact every_exact_of_free statement_digest_exactFree htv hn rd
    · exact ih (c + 1) t _ _ htv hT

/-- **A valid tree of `L6From` is exact** when its `verify_sub` trees are. -/
theorem l6From_every {rd : Reader} {Pvs : ℕ → Tree → Prop}
    (hPv : ∀ c t, Pvs c t → t.Every (ExactAt coreProgram rd)) :
    ∀ m c (t : Tree) (args rets : List E), t.Valid coreProgram rd args rets →
      L6From Pvs m c t → t.Every (ExactAt coreProgram rd) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ h; exact h.elim
  | succ m ih =>
    intro c t args rets hv hL
    obtain ⟨σ, bufs, ks, rfl, hK⟩ := hL
    have hv' := hv
    obtain ⟨fn', hf', -, es', vs, hw, -, -, hkv⟩ := hv'
    rw [l6_idx] at hf'
    obtain rfl := Option.some.inj hf'
    have hw' : walk σ (fn% «main_loop7»).body = .ret (l6Evs σ) [] := l6_walk σ
    rw [hw'] at hw
    cases hw
    rw [l6_calls σ] at hkv
    refine Tree.every_node.mpr ⟨exactAt_of_body l6_idx l6_pinned hv rd, everyKids_of_kidsT hkv
      (by simp [l6CallList, l6Ts]) hK fun cl T hm _ t hn htv hT => ?_⟩
    simp only [l6CallList, l6Ts, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hPv c t hT
    · exact ih (c + 1) t _ _ htv hT

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

/-- **`MainGoalsRR.l5`, every node exact**, `q` popping `l5PopsH`. -/
theorem mainGoalsRR_l5E (hbl : bytecode.length = 2 ^ 23) (hn : NodeRelation bytecode iv s w)
    (hl : GuestLimits s w) {SB SK : FnId → ℕ} {Bw Bv : ℕ → ℕ} {Pws Pvs : ℕ → Tree → Prop} {q : MainPops}
    (hS : MainStatics fs SB SK) {px ps pp : ℕ → List Pop}
    (hX : ChildListGoalsTBR fs cert fp iv s w
      (fun rd c t => ccHonest B1.Digest.listFns5 (hKid s w c).ex (hMonoX s w c) t ∧ t.pops coreProgram rd = px c)
      (fun rd c t => ccHonest B1.Digest.listFns5 (hKid s w c).es (hMonoS s w c) t ∧ t.pops coreProgram rd = ps c)
      (fun rd c t => ccHonest B1.Digest.listFns3 (hKid s w c).ep (hMonoP s w c) t ∧ t.pops coreProgram rd = pp c)
      (fun c => B1.Digest.ccBM B1.Digest.listFns5 fs SB (hMonoX s w c) (hKid s w c).ex)
      (fun c => B1.Digest.ccBM B1.Digest.listFns5 fs SB (hMonoS s w c) (hKid s w c).es)
      (fun c => B1.Digest.ccBM B1.Digest.listFns3 fs SB (hMonoP s w c) (hKid s w c).ep))
    (hq : ∀ rd, q.p5 rd = l5PopsH px ps pp s w) : (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop6» (hLmain fs fp iv s w)
      ((hm fs fp iv s w).l5Args 1) (Returns [])
      (mainPredsHP fs SB SK Bw Bv Pws Pvs iv s w q).withExact.P5 (mainBsH fs SB SK Bw Bv s w).B5 := by
  intro h0
  have hnc32 := hl.children_le
  have hk := fun c (hc : c < w.children.length) => kidOk (fs := fs) (fp := fp) hbl hn hl hc
  refine (mainGoalL5TBR fs cert SB hS.main.st hbl hn hl hX h0).with_total.monoM le_rfl
    fun rd _ hM t rets hv ⟨hT, htot⟩ => ⟨⟨⟨L5From.mono (fun _ _ h => h.1) (fun _ _ h => h.1) (fun _ _ h => h.1) _ _ t hT,
      htot⟩, ?_⟩, l5From_every _ _ t _ _ hv hT⟩
  rw [hq rd, l5PopsH]
  have hv' : t.Valid coreProgram rd ((hm fs fp iv s w).l5Args (gen ^ 0)) rets := by
    rw [pow_zero]; exact hv
  exact l5From_popsS (Cr := hP fs fp iv s w 8) (D := hP fs fp iv s w 5) (nk := w.children.length)
    (defer := fun c => (hKid s w c).defer) (da := fun c => (hKid s w c).da)
    (fun _ _ h => h.2) (fun _ _ h => h.2) (fun _ _ h => h.2) (by omega) rfl rfl rfl
    (fun c hc => ⟨(hk c hc).defer_len, ((hk c hc).mem rd hM).2.2.2.2.2.2, ((hk c hc).mem rd hM).2.2.1,
      ((hk c hc).mem rd hM).2.2.2.1⟩) _ 0 t rets (by omega) hv' hT

/-- **`MainGoalsRR.l6`, every node exact**, `q` popping `l6PopsH`: each child's `verify_sub` call by a tree also exact
on the memory. -/
theorem mainGoalsRR_l6E (hbl : bytecode.length = 2 ^ 23) (hn : NodeRelation bytecode iv s w)
    (hl : GuestLimits s w) {SB SK : FnId → ℕ} {Bw Bv : ℕ → ℕ} {Pws Pvs : ℕ → Tree → Prop} {q : MainPops}
    {pv : ℕ → List Pop}
    (hV : VerifySubGoalsTBR fs cert fp iv s w
      (fun rd c t => (Pvs c t ∧ SameStreams (t.pops coreProgram rd) (pv c)) ∧ t.Every (ExactAt coreProgram rd)) Bv)
    (hq : ∀ rd, q.p6 rd = l6PopsH pv w) : (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop7» (hLmain fs fp iv s w)
      ((hm fs fp iv s w).l6Args 1) (Returns [])
      (mainPredsHP fs SB SK Bw Bv Pws Pvs iv s w q).withExact.P6 (mainBsH fs SB SK Bw Bv s w).B6 := by
  intro h0
  have hnc32 := hl.children_le
  refine (mainGoalL6TBR fs cert hbl hn hl hV h0).with_total.monoM le_rfl
    fun rd _ _ t rets hv ⟨hT, htot⟩ => ⟨⟨⟨L6From.mono (fun _ _ h => h.1.1) _ _ t hT, htot⟩, ?_⟩,
      l6From_every (fun _ _ h => h.2) _ _ t _ _ hv hT⟩
  rw [hq rd, l6PopsH]
  have hv' : t.Valid coreProgram rd ((hm fs fp iv s w).l6Args (gen ^ 0)) rets := by
    rw [pow_zero]; exact hv
  exact l6From_popsS (nk := w.children.length) (fun _ _ h => h.1.2) (by omega) rfl _ 0 t rets (by omega) hv' hT

end
end LeanVM.Guest.B1.Main
