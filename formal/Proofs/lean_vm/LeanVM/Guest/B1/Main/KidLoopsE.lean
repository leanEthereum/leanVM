/-
  LeanVM.Guest.B1.Main.KidLoopsE

  `main`'s children's two loops with their pops, every node exact on the memory: the statements' loop's
  (`mainGoalsRR_kidStE`) and, given each child's `verify_sub` call's trees exact, the proofs' loop's (`mainGoalsRR_kidPfE`).
-/

module

public import LeanVM.Guest.B1.Main.KidLoopsRPops
public import LeanVM.Guest.B1.Main.MainGoalsKidStTBR
public import LeanVM.Guest.B1.Main.MainGoalsKidPf
public import LeanVM.Guest.B1.Main.MainHonestE
import LeanVM.Guest.Exact.Kids
import LeanVM.Guest.Exact.FreeMain
public import LeanVM.Guest.Data.NameStrings
import Clean.Circuit.Explicit
import LeanVM.Guest.B1.Main.KidStatements

/-!
# The children's loops, every node exact

`main_loop6`'s body has no computed hint (`kidSt_pinned`); its claim lists' digests are exact for free at each entry size (`child_claim_list_digest_exactFree`), and the statement's digest (`statement_digest_exactFree`). So a valid tree of `KidStFrom` is exact (`kidStFrom_every`), and `mainGoalsRR_kidStE` gives `MainGoalsRR.kidSt` with every node of the loop's tree exact, `q` popping `kidStPopsH`.

`main_loop7`'s body has none either (`kidPf_pinned`), so a valid tree of `KidPfFrom` whose `verify_sub` trees are exact is exact (`kidPfFrom_every`), and `mainGoalsRR_kidPfE` gives `MainGoalsRR.kidPf` with every node exact, `q` popping `kidPfPopsH`, given `verify_sub`'s trees exact.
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
theorem kidSt_pinned :
    Stmt.blockNextOk isComputed pinsInverse (fn% «main_loop6»).body = true := by
  rw [kidSt_body]; decide +kernel

/-- `main_loop7`'s own computed hints are pinned by the next atom: it has none. -/
theorem kidPf_pinned :
    Stmt.blockNextOk isComputed pinsInverse (fn% «main_loop7»).body = true := by
  rw [kidPf_body]; decide +kernel

/-- **A valid tree of `KidStFrom` is exact.** -/
theorem kidStFrom_every {rd : Reader} {ex es ep : ℕ → ℕ} {Pxs Pss Pps : ℕ → Tree → Prop} :
    ∀ m c (t : Tree) (args rets : List E), t.Valid coreProgram rd args rets →
      KidStFrom ex es ep Pxs Pss Pps m c t → t.Every (ExactAt coreProgram rd) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ h; exact h.elim
  | succ m ih =>
    intro c t args rets hv hL
    obtain ⟨σ, bufs, ks, rfl, -, -, -, hK⟩ := hL
    have hv' := hv
    obtain ⟨fn', hf', -, es', vs, hw, -, -, hkv⟩ := hv'
    rw [kidSt_idx] at hf'
    obtain rfl := Option.some.inj hf'
    have hw' : walk σ (fn% «main_loop6»).body = .ret (kidStEvs σ) [] := by
      rw [kidSt_body, ← kidStBody, kidStBody_split]
      exact Main.walk_straight σ [] (kidStPre ++ [kidStTail]) kidStPre_straight
    rw [hw'] at hw
    cases hw
    rw [kidSt_calls σ] at hkv
    refine Tree.every_node.mpr ⟨exactAt_of_body kidSt_idx kidSt_pinned hv rd, everyKids_of_kidsT hkv
      (by simp [kidStCallList, kidStCallsB, kidStTs, kidStTsB]) hK fun cl T hm _ t hn htv hT => ?_⟩
    simp only [kidStCallList, kidStCallsB, kidStTs, kidStTsB, List.cons_append, List.nil_append, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact every_exact_of_free (child_claim_list_digest_exactFree _ B1.Digest.listFns5_mem) htv hn rd
    · exact every_exact_of_free (child_claim_list_digest_exactFree _ B1.Digest.listFns5_mem) htv hn rd
    · exact every_exact_of_free (child_claim_list_digest_exactFree _ B1.Digest.listFns3_mem) htv hn rd
    · exact every_exact_of_free statement_digest_exactFree htv hn rd
    · exact ih (c + 1) t _ _ htv hT

/-- **A valid tree of `KidPfFrom` is exact** when its `verify_sub` trees are. -/
theorem kidPfFrom_every {rd : Reader} {Pvs : ℕ → Tree → Prop}
    (hPv : ∀ c t, Pvs c t → t.Every (ExactAt coreProgram rd)) :
    ∀ m c (t : Tree) (args rets : List E), t.Valid coreProgram rd args rets →
      KidPfFrom Pvs m c t → t.Every (ExactAt coreProgram rd) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ h; exact h.elim
  | succ m ih =>
    intro c t args rets hv hL
    obtain ⟨σ, bufs, ks, rfl, hK⟩ := hL
    have hv' := hv
    obtain ⟨fn', hf', -, es', vs, hw, -, -, hkv⟩ := hv'
    rw [kidPf_idx] at hf'
    obtain rfl := Option.some.inj hf'
    have hw' : walk σ (fn% «main_loop7»).body = .ret (kidPfEvs σ) [] := kidPf_walk σ
    rw [hw'] at hw
    cases hw
    rw [kidPf_calls σ] at hkv
    refine Tree.every_node.mpr ⟨exactAt_of_body kidPf_idx kidPf_pinned hv rd, everyKids_of_kidsT hkv
      (by simp [kidPfCallList, kidPfTs]) hK fun cl T hm _ t hn htv hT => ?_⟩
    simp only [kidPfCallList, kidPfTs, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hPv c t hT
    · exact ih (c + 1) t _ _ htv hT

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

/-- **`MainGoalsRR.kidSt`, every node exact**, `q` popping `kidStPopsH`. -/
theorem mainGoalsRR_kidStE (hbl : bytecode.length = 2 ^ 23) (hn : NodeRelation bytecode iv s w)
    (hl : GuestLimits s w) {SB SK : FnId → ℕ} {Bw Bv : ℕ → ℕ} {Pws Pvs : ℕ → Tree → Prop} {q : MainPops}
    (hS : MainStatics fs SB SK) {px ps pp : ℕ → List Pop}
    (hX : ChildListGoalsTBR fs cert fp iv s w
      (fun rd c t => ccHonest B1.Digest.listFns5 (hKid s w c).ex (hMonoX s w c) t ∧ t.pops coreProgram rd = px c)
      (fun rd c t => ccHonest B1.Digest.listFns5 (hKid s w c).es (hMonoS s w c) t ∧ t.pops coreProgram rd = ps c)
      (fun rd c t => ccHonest B1.Digest.listFns3 (hKid s w c).ep (hMonoP s w c) t ∧ t.pops coreProgram rd = pp c)
      (fun c => B1.Digest.ccBM B1.Digest.listFns5 fs SB (hMonoX s w c) (hKid s w c).ex)
      (fun c => B1.Digest.ccBM B1.Digest.listFns5 fs SB (hMonoS s w c) (hKid s w c).es)
      (fun c => B1.Digest.ccBM B1.Digest.listFns3 fs SB (hMonoP s w c) (hKid s w c).ep))
    (hq : ∀ rd, q.p5 rd = kidStPopsH px ps pp s w) : (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop6» (hLmain fs fp iv s w)
      ((hm fs fp iv s w).kidStArgs 1) (Returns [])
      (mainPredsHP fs SB SK Bw Bv Pws Pvs iv s w q).withExact.P5 (mainBsH fs SB SK Bw Bv s w).B5 := by
  intro h0
  have hnc32 := hl.children_le
  have hk := fun c (hc : c < w.children.length) => kidOk (fs := fs) (fp := fp) hbl hn hl hc
  refine (mainGoalKidStTBR fs cert SB hS.main.st hbl hn hl hX h0).with_total.monoM le_rfl
    fun rd _ hM t rets hv ⟨hT, htot⟩ => ⟨⟨⟨KidStFrom.mono (fun _ _ h => h.1) (fun _ _ h => h.1) (fun _ _ h => h.1) _ _ t hT,
      htot⟩, ?_⟩, kidStFrom_every _ _ t _ _ hv hT⟩
  rw [hq rd, kidStPopsH]
  have hv' : t.Valid coreProgram rd ((hm fs fp iv s w).kidStArgs (gen ^ 0)) rets := by
    rw [pow_zero]; exact hv
  exact kidStFrom_popsS (Cr := hP fs fp iv s w 8) (D := hP fs fp iv s w 5) (nk := w.children.length)
    (defer := fun c => (hKid s w c).defer) (da := fun c => (hKid s w c).da)
    (fun _ _ h => h.2) (fun _ _ h => h.2) (fun _ _ h => h.2) (by omega) rfl rfl rfl
    (fun c hc => ⟨(hk c hc).defer_len, ((hk c hc).mem rd hM).2.2.2.2.2.2, ((hk c hc).mem rd hM).2.2.1,
      ((hk c hc).mem rd hM).2.2.2.1⟩) _ 0 t rets (by omega) hv' hT

/-- **`MainGoalsRR.kidPf`, every node exact**, `q` popping `kidPfPopsH`: each child's `verify_sub` call by a tree also exact
on the memory. -/
theorem mainGoalsRR_kidPfE (hbl : bytecode.length = 2 ^ 23) (hn : NodeRelation bytecode iv s w)
    (hl : GuestLimits s w) {SB SK : FnId → ℕ} {Bw Bv : ℕ → ℕ} {Pws Pvs : ℕ → Tree → Prop} {q : MainPops}
    {pv : ℕ → List Pop}
    (hV : VerifySubGoalsTBR fs cert fp iv s w
      (fun rd c t => (Pvs c t ∧ SameStreams (t.pops coreProgram rd) (pv c)) ∧ t.Every (ExactAt coreProgram rd)) Bv)
    (hq : ∀ rd, q.p6 rd = kidPfPopsH pv w) : (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop7» (hLmain fs fp iv s w)
      ((hm fs fp iv s w).kidPfArgs 1) (Returns [])
      (mainPredsHP fs SB SK Bw Bv Pws Pvs iv s w q).withExact.P6 (mainBsH fs SB SK Bw Bv s w).B6 := by
  intro h0
  have hnc32 := hl.children_le
  refine (mainGoalKidPfTBR fs cert hbl hn hl hV h0).with_total.monoM le_rfl
    fun rd _ _ t rets hv ⟨hT, htot⟩ => ⟨⟨⟨KidPfFrom.mono (fun _ _ h => h.1.1) _ _ t hT, htot⟩, ?_⟩,
      kidPfFrom_every (fun _ _ h => h.2) _ _ t _ _ hv hT⟩
  rw [hq rd, kidPfPopsH]
  have hv' : t.Valid coreProgram rd ((hm fs fp iv s w).kidPfArgs (gen ^ 0)) rets := by
    rw [pow_zero]; exact hv
  exact kidPfFrom_popsS (nk := w.children.length) (fun _ _ h => h.1.2) (by omega) rfl _ 0 t rets (by omega) hv' hT

end
end LeanVM.Guest.B1.Main
