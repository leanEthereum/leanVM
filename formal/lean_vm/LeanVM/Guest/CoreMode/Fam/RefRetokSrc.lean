/-
  LeanVM.Guest.CoreMode.Fam.RefRetokSrc

  The trees the reference is built from: B1's tree of `main` on its image (`refSrc_main`), and a
  reference's tree, its temporaries re-read and re-tokened by `W` (`retokSrc`), on the reference's memory with the
  heap's token cells re-tokened (`retokImg`, `refSrc_retok`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefBuild
public import LeanVM.Guest.CoreMode.Fam.RefRetempFlow
public import LeanVM.Guest.Memory.RetokEvery
import LeanVM.Guest.B1.Main.RelInQ
import LeanVM.Guest.Bridge.PairEvery
import LeanVM.Guest.Bridge.RetempPops
import LeanVM.Guest.Budget.ClosedPE
import LeanVM.Guest.B1.Main.HintsX
import LeanVM.Guest.B2C.KFacts
import LeanVM.Guest.B2C.KRetemp
import LeanVM.Guest.Memory.GuestHints
import LeanVM.Guest.Memory.HonestRead

/-!
# The sources of the reference

`refSrc_main`: B1's completeness (`Budget.mainCompletePE_deployed`) gives `main`'s tree on its image, a
`RefSrc`. `refSrc_retok`: a built reference's tree with its temporaries re-read from the reference's reader with
the heap's token cells re-tokened, then re-tokened by `W` (`retokSrc`), is a `RefSrc` on the reference's memory with
each heap token cell holding `W` of its creator (`retokImg`): valid there by `valid_retok_retemp` (a range check's or a
touch's temporaries may read a token cell), its equations at the tree's addresses (`eqns_retok_addr`), exact and
popping the same by the transfers of both re-choices, its instruction counts the tree's (`cnt_retok`: no branch reads
a token).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (hdrOf bytecode work publicInputOf)
open LeanVM.Guest.B1 (LowDef)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)

@[expose] public section

section

open LeanVM.Guest.End LeanVM.Guest.B2C

/-! ## Instruction counts -/

mutual
theorem costW_congrC (acs : List (ℕ × List (List ℕ))) {σ σ' : Val} :
    ∀ ss : List Stmt, (∀ v ∈ Stmt.condsList ss, σ' v = σ v) → costW acs σ' ss = costW acs σ ss
  | [], _ => by rw [costW, costW]
  | s :: ss, h => by
    rw [costW, costW, cost1_congrC acs s (fun v hv ↦ h v (by rw [Stmt.condsList]; exact List.mem_append_left _ hv)),
      costW_congrC acs ss (fun v hv ↦ h v (by rw [Stmt.condsList]; exact List.mem_append_right _ hv))]

theorem cost1_congrC (acs : List (ℕ × List (List ℕ))) {σ σ' : Val} :
    ∀ s : Stmt, (∀ v ∈ Stmt.conds s, σ' v = σ v) → cost1 acs σ' s = cost1 acs σ s
  | .ite c z n, h => by
    rw [cost1, cost1, h c (by rw [Stmt.conds]; exact List.mem_cons_self),
      costW_congrC acs z (fun v hv ↦ h v (by
        rw [Stmt.conds]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hv))),
      costW_congrC acs n (fun v hv ↦ h v (by
        rw [Stmt.conds]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hv)))]
  | .match_ x arms, h => by
    rw [cost1, cost1]
    exact costArms_congrC acs x _ 0 arms (h x (by rw [Stmt.conds]; exact List.mem_cons_self))
      (fun v hv ↦ h v (by rw [Stmt.conds]; exact List.mem_cons_of_mem _ hv))
  | .atom _, _ => rfl
  | .call .., _ => rfl
  | .callIf .., _ => rfl
  | .dispatch .., _ => rfl
  | .ret _, _ => rfl

theorem costArms_congrC (acs : List (ℕ × List (List ℕ))) {σ σ' : Val} (x : V) (key : Option (List (List ℕ))) :
    ∀ (k : ℕ) (arms : List (List Stmt)), σ' x = σ x → (∀ v ∈ Stmt.condsArms arms, σ' v = σ v) →
      costArms acs σ' x key k arms = costArms acs σ x key k arms
  | _, [], _, _ => by rw [costArms, costArms]
  | k, a :: as, hx, h => by
    rw [costArms, costArms, hx,
      costW_congrC acs a (fun v hv ↦ h v (by rw [Stmt.condsArms]; exact List.mem_append_left _ hv)),
      costArms_congrC acs x key (k + 1) as hx
        (fun v hv ↦ h v (by rw [Stmt.condsArms]; exact List.mem_append_right _ hv))]
end

variable {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool}

/-- A path's count reads no token value. -/
theorem pathCountN_tokVal (hTT : TokTyped coreProgram tk tr) (W : ℕ → E) (f : FnId) (σ : Val) (ci : V → ℕ)
    (op : Opcode) : pathCountN f (tokVal tk W f σ ci) op = pathCountN f σ op := by
  unfold pathCountN
  split
  · rename_i j hj
    obtain ⟨i, rfl, hi, -, hfind, hcore, -⟩ := fn_of_idx hj
    unfold pathCount
    have hid := Program.id_of_find? hfind
    rw [hcore, costW_congrC _ _ (fun v hv ↦ tokVal_of_false (by
      rw [← hid]; exact hTT.conds _ (List.mem_of_find?_eq_some hfind) v hv))]
  · rfl

/-- **A weight through the pass**, one each re-chosen valuation keeps. -/
theorem weightV_flow {W : ℕ → E} {ω : FnId → Val → ℕ} (hω : ∀ f σ ci, ω f (tokVal tk W f σ ci) = ω f σ) :
    ∀ (t : Tree) (pc : List ℕ) (n : ℕ) (H : K → Option ℕ),
      weightV ω ((t.flow coreProgram tk pc n H).t.toTree tk W) = weightV ω t := by
  refine Tree.rec_mem (fun f σ bufs kids ih pc n H => ?_) (fun f σ pc n H => ?_)
  · obtain ⟨ci, kids', he, hf⟩ := flow_toTree_node (P := coreProgram) (tk := tk) (W := W) (f := f) (σ := σ)
      (bufs := bufs) (kids := kids) (pc := pc) (n := n) (H := H)
    rw [he, weightV, weightV, hω]
    congr 1
    clear he
    induction hf with
    | nil => rfl
    | cons hk _ ihl =>
        obtain ⟨pc', n', H', rfl⟩ := hk
        rw [weightVKids, weightVKids, ih _ List.mem_cons_self, ihl (fun k hk => ih k (List.mem_cons_of_mem _ hk))]
  · obtain ⟨σ', he⟩ := flow_toTree_phantom (P := coreProgram) (tk := tk) (W := W) (f := f) (σ := σ) (pc := pc)
      (n := n) (H := H)
    rw [he, weightV, weightV]

/-- **The re-tokened tree runs the instructions the tree runs.** -/
theorem cnt_retok (hTT : TokTyped coreProgram tk tr) (W : ℕ → E) (t : Tree) (op : Opcode) :
    cnt (t.retok coreProgram tk W) op = cnt t op := by
  unfold cnt
  rw [Tree.retok, Tree.retokOut, weightV_flow (fun f σ ci ↦ pathCountN_tokVal hTT W f σ ci op)]

/-! ## The re-tokened memory -/

/-- **A memory with the heap's token cells re-tokened**: `W` of the creator `Hc` names, `L`'s word
elsewhere. -/
noncomputable def retokImg (W : ℕ → E) (Hc : K → Option ℕ) {κ : ℕ} (L : MemoryImage κ) (κ' : ℕ) :
    MemoryImage κ' := fun i =>
  match Hc (addressOfIndex i) with
  | some c => W c
  | none => (L.read (addressOfIndex i)).getD 0

theorem retokImg_read {W : ℕ → E} {Hc : K → Option ℕ} {κ κ' : ℕ} (hκ' : κ' < 64) (he : κ' = κ)
    (L : MemoryImage κ) {A : K} (hA : ∃ i : Fin (2 ^ κ'), A = addressOfIndex i) :
    (retokImg W Hc L κ').read A = (retokRd W Hc (Reader.freeOf L.read)).read A ∧
      ((retokRd W Hc (Reader.freeOf L.read)).read A).isSome = true := by
  obtain ⟨i, rfl⟩ := hA
  subst he
  rw [MemoryImage.read_gpow hκ' _ i]
  simp only [retokImg, retokRd, Reader.freeOf]
  cases h : Hc (addressOfIndex i) <;> simp [MemoryImage.read_gpow hκ' L i]

/-! ## The sources -/

/-- **A reference's tree re-tokened by `W`**: its temporaries re-read from its reader with the heap's token cells
re-tokened (`nuRead`), then its token values re-chosen (`Tree.retok`). -/
noncomputable def retokSrc (tk : FnId → V → Bool) (r : Ref) (W : ℕ → E) : Tree :=
  (r.T.retemp coreProgram fs (nuRead coreProgram (retokRd W (r.T.retokOut coreProgram tk).H r.rd0))
    (0, r.T.block fs coreProgram.loop)).retok coreProgram tk W

theorem retokSrc_total (tk : FnId → V → Bool) (r : Ref) (W : ℕ → E) : (retokSrc tk r W).total fs = r.T.total fs :=
  (total_retok fs _).trans (total_retemp _ _)

theorem retokSrc_block (tk : FnId → V → Bool) (r : Ref) (W : ℕ → E) :
    (retokSrc tk r W).block fs coreProgram.loop = r.T.block fs coreProgram.loop :=
  (block_retok fs _ _).trans (block_retemp _ _)

/-- **B1's tree of `main` is a source.** -/
theorem refSrc_main (hE : Budget.MainExactHyp) {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    (hrel : NodeRelation bytecode iv s w) (hlim : GuestLimits s w) (hok : ChildrenOk bytecode iv w)
    (hbs : refBudget.size (work s w) ≤ 2 ^ 30) :
    ∃ (t : Tree) (M : MemoryImage (logMem (t.total fs))), RefSrc iv s w t M := by
  obtain ⟨N, L, hcons, hin, hN, hNb, hrelL⟩ := Budget.mainCompletePE_deployed hE iv s w hrel hlim hok hbs
  set hdr := hdrOf (statementDigest iv s) with hhdr
  have h64 : logMem N < 64 := by have := logMem_le_maxLogMem hN; unfold maxLogMem at this; omega
  set M := B1.Main.imageOf (logMem N) L hdr with hM
  have hlow : LowDef (logMem N) (Reader.freeOf M.read) := ⟨rfl, fun i hi => by
    rw [show (Reader.freeOf M.read) (addressOfIndex i) = M.read (addressOfIndex i) from rfl,
      MemoryImage.read_gpow h64 M ⟨i, hi⟩]; rfl⟩
  have hL := B1.Main.memL_imageOf h64 hcons (fun q hq => ⟨(hin q hq).1,
    le_trans (hin q hq).2 (le_two_pow_logMem N)⟩) hdr
  obtain ⟨hh0, hh1⟩ := B1.Main.imageOf_hdr h64 (le_trans (by decide) (twentyThree_le_logMem N)) L hdr
  have e0 : (1 : K) = Parameters.addressOfIndex 0 := by simp [Parameters.addressOfIndex]
  have e1 : Parameters.g = Parameters.addressOfIndex 1 := by simp [Parameters.addressOfIndex]
  obtain ⟨t, hn, hv, hb, hp, ht, hl, hcntT, hss, hex⟩ :=
    hrelL (Reader.freeOf M.read) hlow hL (by rw [e0]; exact hh0) (by rw [e1]; exact hh1)
  subst ht
  refine ⟨t, M, ?_⟩
  exact
    { rel := hrel
      lim := hlim
      kids := hok
      name := hn
      valid := hv
      bufsOk := hb
      placed := hp
      loads := hl
      hdr := ⟨hh0, hh1⟩
      size := hN
      words := hNb
      cnt := hcntT
      bs := hbs
      exact := hex
      pops := hss }

/-- **A built reference's tree, its temporaries re-read and re-tokened, is a source** on the reference's memory with
the heap's token cells re-tokened, given its heap's token cells agree (`TokHeapOk`) and miss the header words. -/
theorem refSrc_retok (hTT : TokTyped coreProgram tk tr) {r : Ref} (hr : RefOut r)
    (hok : r.T.TokHeapOk coreProgram tk)
    (h01 : (r.T.retokOut coreProgram tk).H (addressOfIndex 0) = none ∧
      (r.T.retokOut coreProgram tk).H (addressOfIndex 1) = none) (W : ℕ → E) :
    RefSrc r.iv r.s r.w (retokSrc tk r W)
      (retokImg W (r.T.retokOut coreProgram tk).H r.img (logMem ((retokSrc tk r W).total fs))) := by
  obtain ⟨T', hT'⟩ : ∃ T', T' = r.T.retemp coreProgram fs
      (nuRead coreProgram (retokRd W (r.T.retokOut coreProgram tk).H r.rd0)) (0, r.T.block fs coreProgram.loop) :=
    ⟨_, rfl⟩
  have e1 : retokSrc tk r W = T'.retok coreProgram tk W := by rw [hT']; rfl
  have htot : (T'.retok coreProgram tk W).total fs = r.T.total fs := by rw [← e1]; exact retokSrc_total tk r W
  have hblk : (T'.retok coreProgram tk W).block fs coreProgram.loop = r.T.block fs coreProgram.loop := by
    rw [← e1]; exact retokSrc_block tk r W
  rw [e1]
  obtain ⟨hok', hH', -⟩ := retemp_retok (fs := fs)
    (ν := nuRead coreProgram (retokRd W (r.T.retokOut coreProgram tk).H r.rd0)) coreProgram_fresh hr.valid
    (0, r.T.block fs coreProgram.loop) hok
  rw [← hT'] at hok' hH'
  have hκ : logMem ((T'.retok coreProgram tk W).total fs) = r.κ := by rw [htot]
  have h64 : r.κ < 64 := by
    show logMem (r.T.total fs) < 64
    have := logMem_le_maxLogMem hr.tsize; unfold maxLogMem at this; omega
  have h64' : logMem ((T'.retok coreProgram tk W).total fs) < 64 := hκ ▸ h64
  obtain ⟨rdh, hA, hX⟩ := hr.ok.honest
  have hread : ∀ A, (∃ i : Fin (2 ^ logMem ((T'.retok coreProgram tk W).total fs)), A = addressOfIndex i) →
      (retokImg W (r.T.retokOut coreProgram tk).H r.img (logMem ((T'.retok coreProgram tk W).total fs))).read A =
        (retokRd W (r.T.retokOut coreProgram tk).H r.rd0).read A ∧
      ((retokRd W (r.T.retokOut coreProgram tk).H r.rd0).read A).isSome = true :=
    fun A hA' => retokImg_read h64' hκ r.img hA'
  have hv1 : (T'.retok coreProgram tk W).Valid coreProgram (retokRd W (r.T.retokOut coreProgram tk).H r.rd0) [] [] := by
    rw [hT']; exact valid_retok_retemp coreProgram_fresh hTT rfl hr.valid hok W _
  -- the equations' words are the tree's
  have heqT : ∀ S : K → Prop, (∀ q ∈ r.T.eqns coreProgram, S q.1) → ∀ q ∈ T'.eqns coreProgram, S q.1 := by
    intro S hS
    rw [hT']
    exact eqns_of_every (R := fun q => S q.1) _ (every_retemp (fun f σ σ' h hQ q hq => by
      have hm := List.mem_map_of_mem (f := Prod.fst) hq
      rw [evEqns_fst_off_temps coreProgram_fresh h] at hm
      obtain ⟨q', hq', he⟩ := List.mem_map.mp hm
      exact he ▸ hQ q' hq') _ _ (every_of_eqns r.T hS))
  have haddr0 := heqT (fun A => ∃ i : Fin (2 ^ logMem ((T'.retok coreProgram tk W).total fs)), A = addressOfIndex i)
    fun q hq => by rw [hκ]; exact hA.addr q hq
  have haddr1 : ∀ q ∈ (T'.retok coreProgram tk W).eqns coreProgram,
      ∃ i : Fin (2 ^ logMem ((T'.retok coreProgram tk W).total fs)), q.1 = addressOfIndex i :=
    eqns_retok_addr hTT (S := fun A => ∃ i : Fin (2 ^ logMem ((T'.retok coreProgram tk W).total fs)),
      A = addressOfIndex i) haddr0
  have hvM := Tree.Valid.of_agree (rd := retokRd W (r.T.retokOut coreProgram tk).H r.rd0)
    (rd' := Reader.freeOf (retokImg W (r.T.retokOut coreProgram tk).H r.img
      (logMem ((T'.retok coreProgram tk W).total fs))).read) ⟨rfl, rfl, rfl⟩ hv1 fun q hq => hread _ (haddr1 q hq)
  -- the tree's heap hint words are words of the memory
  have hHT : r.T.Every (fun f σ => ∀ x ∈ heapHintAddrs σ ((Memory.Tree.node f σ [] []).events coreProgram),
      ∃ i : Fin (2 ^ logMem ((T'.retok coreProgram tk W).total fs)), x = addressOfIndex i) :=
    every_of_insts (fs := fs) (lp := coreProgram.loop) (H := H) r.T (0, r.T.block fs coreProgram.loop) r.hdr
      fun I hI f σ bufs kids hIt x hx => by
        obtain ⟨v, hv, -⟩ := hr.ok.hintWords x (List.mem_flatMap.mpr ⟨I, hI, by
          unfold Inst.hintAddrs; rw [hIt]; exact hx⟩)
        obtain ⟨i, hi, -⟩ := (MemoryImage.read_eq_some_iff h64 r.img).mp hv
        rw [hκ]; exact ⟨i, hi⟩
  have hevT : ∀ S : K → Prop,
      r.T.Every (fun f σ => ∀ x ∈ heapHintAddrs σ ((Memory.Tree.node f σ [] []).events coreProgram), S x) →
      T'.Every (fun f σ => ∀ x ∈ heapHintAddrs σ ((Memory.Tree.node f σ [] []).events coreProgram), S x) := by
    intro S h
    rw [hT']
    exact every_retemp (fun f σ σ' h hQ x hx => hQ x (by rwa [heapHintAddrs_off_temps coreProgram_fresh h] at hx))
      _ _ h
  have hHT' := hevT _ hHT
  have hHA : (T'.retok coreProgram tk W).Every (HeapAgree coreProgram (retokRd W (r.T.retokOut coreProgram tk).H r.rd0)
      (Reader.freeOf (retokImg W (r.T.retokOut coreProgram tk).H r.img
        (logMem ((T'.retok coreProgram tk W).total fs))).read)) := by
    refine every_retok (fun f σ ci hQ x hx => ?_) hHT'
    rw [events_tokVal hTT (bufs := []) (kids := [])] at hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    rw [hintAddrs_tokVal (events_typed (tr := tr) (bufs := []) (kids := []) hTT e he)] at hx
    exact (hread x (hQ x (List.mem_flatMap.mpr ⟨e, he, hx⟩))).1.symm
  have hnr := every_noRead (fun f fn hf => ⟨_, chkH_calleesR (chkH_find hf).2⟩) hv1
  -- the header words
  obtain ⟨I, hI, -, hfp, hh⟩ := root_inst (P := coreProgram) (fs := fs) (H := H) (hdr := r.hdr) (T := r.T)
  obtain ⟨h0, h1⟩ := hX.covers.read_hdr hA.toHonest hI
  rw [hfp, hh, addressOfIndex, pow_zero, one_mul] at h0 h1
  have hlt : 1 < 2 ^ logMem ((T'.retok coreProgram tk W).total fs) :=
    Nat.one_lt_two_pow (by have := twentyThree_le_logMem ((T'.retok coreProgram tk W).total fs); omega)
  have hcnt : ∀ op, cnt T' op = cnt r.T op := fun op => by
    rw [hT']; unfold cnt; rw [weightV_retemp coreProgram_fresh]
  have hex : (T'.retok coreProgram tk W).Every
      (ExactAt coreProgram (retokRd W (r.T.retokOut coreProgram tk).H r.rd0)) := by
    rw [← hH']
    refine every_exactAt_retok hTT hok' ?_
    rw [hT']
    exact Bridge.every_exact_retemp coreProgram_fresh r.T _ hr.exact
  refine
    { rel := hr.ok.rel
      lim := hr.ok.lim
      kids := hr.ok.kids
      name := by rw [name_retok, hT', name_retemp]; exact hr.ok.name
      valid := hvM
      bufsOk := bufsOk_retok hTT (by rw [hT']; exact bufsOk_retemp coreProgram_fresh r.T _ hr.valid hr.bufsOk)
      placed := by
        rw [hblk]
        refine placed_retok fs cert hTT ?_
        rw [hT']
        exact placed_retemp coreProgram_fresh r.T _ hr.valid hr.placed
      loads := by
        rw [hblk]
        refine loadsIn_retok fs cert hTT ?_
        rw [hT']
        exact loadsIn_retemp coreProgram_fresh r.T _ _ hr.valid hr.loads
      hdr := ⟨?_, ?_⟩
      size := htot ▸ hr.tsize
      words := htot ▸ hr.words
      cnt := fun op => by rw [cnt_retok hTT, hcnt]; exact hr.cnt op
      bs := hr.bs
      exact := every_exactAt_agree hnr hHA hex
      pops := by
        rw [← pops_agree _ hHA, ← hH', pops_retok hTT hok', hT', Bridge.pops_retemp coreProgram_fresh]
        exact hr.ok.pops }
  · rw [(hread _ ⟨⟨0, by omega⟩, rfl⟩).1, retokRd_none h01.1]
    exact h0
  · rw [(hread _ ⟨⟨1, hlt⟩, rfl⟩).1, retokRd_none h01.2]
    exact h1

end

end

end LeanVM.Guest.EndExec
