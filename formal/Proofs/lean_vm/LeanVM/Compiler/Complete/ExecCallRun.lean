/-
  LeanVM.Compiler.Complete.ExecCallRun

  Runs of straight-line instructions in the tracked walk, on the check's state alone (`op_run_m`,
  `seg_run_m`): a callee's frame stored (`Ok.stores_run`) and its returned words read back (`Ok.call_post`).
-/

module

public import LeanVM.Compiler.Complete.ExecCall
public import LeanVM.Compiler.Complete.ExecEnv

/-!
# Straight-line runs

A call and a fused `match` store their callee's frame through its frame pointer before their jump (`callStores`: the
arguments, the callee's own frame pointer, the return target), and after the callee its returned words are read back.
Each is a `DEREF` the check runs plainly (`opIn` of no atom). `op_run_m` runs one on the check's state alone (`MInv`):
after the callee the walk's invariant holds only once the returned words are read. `seg_run_m` runs a list of them,
the first instruction's hints given. `Ok.stores_run` is the stores with the hints at the first, the frame's
reservation among them, from the check's step `storesSt`.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section
/-! ## Callees' places -/

section Kids

variable {fs : FnId → ℕ} {lp : FnId → Bool} {H : Memory.Inst → ℕ → E × E}

theorem instsKids_kid_cur : ∀ (ks : List Tree) (ps : List (ℕ × ℕ)) (I : Memory.Inst) (j i : ℕ) {k : Tree}
    {p : ℕ × ℕ}, ks[i]? = some k → ps[i]? = some p →
    ∃ J ∈ Tree.instsKids fs lp H I j ps ks, J.t = k ∧ J.fp = p.1 ∧ J.cur = p.2
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, _, h => by simp at h
  | k' :: ks, p' :: ps, I, j, 0, k, p, h, h' => by
      obtain rfl : k' = k := by simpa using h
      obtain rfl : p' = p := by simpa using h'
      obtain ⟨J, rest, he, ht, hfp, hcur, -⟩ := head_insts (fs := fs) (lp := lp) (H := H) k' p' (H I j)
      refine ⟨J, ?_, ht, hfp, hcur⟩
      rw [instsKids_cons, he]; exact List.mem_append_left _ List.mem_cons_self
  | k' :: ks, p' :: ps, I, j, i + 1, k, p, h, h' => by
      obtain ⟨J, hJ, ht, hfp, hcur⟩ :=
        instsKids_kid_cur ks ps I (j + 1) i (by simpa using h) (by simpa using h')
      refine ⟨J, ?_, ht, hfp, hcur⟩
      rw [instsKids_cons]
      exact List.mem_append_right _ hJ

mutual
/-- **A callee is an instance at its place**: frame and cursor as `kidPos` gives them. -/
theorem insts_kid_cur : ∀ (t : Tree) (p : ℕ × ℕ) (hdr : E × E), ∀ I ∈ t.insts fs lp H p hdr,
    ∀ (i : ℕ) (k : Tree) (q : ℕ × ℕ), I.t.kids[i]? = some k →
      (kidPos fs lp (I.fp, I.cur) I.t.name I.t.bufs (I.t.kids.map (Tree.sz fs lp)))[i]? = some q →
      ∃ J ∈ t.insts fs lp H p hdr, J.t = k ∧ J.fp = q.1 ∧ J.cur = q.2
  | .node f σ bufs kids, p, hdr, I, hI, i, k, q, hk, hq => by
      rw [insts_node, List.mem_cons] at hI
      rcases hI with rfl | hI
      · obtain ⟨J, hJ, ht, hfp, hcur⟩ := instsKids_kid_cur (fs := fs) (lp := lp) (H := H) kids _ _ 0 i hk hq
        exact ⟨J, by rw [insts_node]; exact List.mem_cons_of_mem _ hJ, ht, hfp, hcur⟩
      · obtain ⟨J, hJ, h⟩ := instsKids_kids_kid_cur kids _ _ 0 I hI i k q hk hq
        exact ⟨J, by rw [insts_node]; exact List.mem_cons_of_mem _ hJ, h⟩
  | .phantom f σ, p, hdr, I, hI, i, k, q, hk, _ => by
      rw [insts_phantom, List.mem_singleton] at hI
      subst hI
      simp [Tree.kids] at hk

theorem instsKids_kids_kid_cur : ∀ (ks : List Tree) (ps : List (ℕ × ℕ)) (I : Memory.Inst) (j : ℕ),
    ∀ J ∈ Tree.instsKids fs lp H I j ps ks, ∀ (i : ℕ) (k : Tree) (q : ℕ × ℕ), J.t.kids[i]? = some k →
      (kidPos fs lp (J.fp, J.cur) J.t.name J.t.bufs (J.t.kids.map (Tree.sz fs lp)))[i]? = some q →
      ∃ J' ∈ Tree.instsKids fs lp H I j ps ks, J'.t = k ∧ J'.fp = q.1 ∧ J'.cur = q.2
  | [], _, _, _, J, hJ, _, _, _, _, _ => by rw [instsKids_nil] at hJ; exact (List.not_mem_nil hJ).elim
  | _ :: _, [], _, _, J, hJ, _, _, _, _, _ => by
      rw [instsKids_nil_left] at hJ; exact (List.not_mem_nil hJ).elim
  | k' :: ks, p :: ps, I, j, J, hJ, i, k, q, hk, hq => by
      rw [instsKids_cons, List.mem_append] at hJ
      rw [instsKids_cons]
      rcases hJ with hJ | hJ
      · obtain ⟨J', hJ', h⟩ := insts_kid_cur k' _ _ J hJ i k q hk hq
        exact ⟨J', List.mem_append_left _ hJ', h⟩
      · obtain ⟨J', hJ', h⟩ := instsKids_kids_kid_cur ks ps I (j + 1) J hJ i k q hk hq
        exact ⟨J', List.mem_append_right _ hJ', h⟩
end

theorem basesC_get : ∀ (b : ℕ) (ns : List (ℕ × ℕ)) (i : ℕ) (hi : i < ns.length),
    (basesC b ns)[i]? = some (b + ((ns.take i).map Prod.fst).sum,
      b + ((ns.take i).map Prod.fst).sum + ns[i].2)
  | _, [], _, hi => absurd hi (Nat.not_lt_zero _)
  | b, n :: ns, 0, _ => by simp [basesC]
  | b, n :: ns, i + 1, hi => by
      simp only [basesC, List.getElem?_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons,
        List.getElem_cons_succ]
      rw [basesC_get (b + n.1) ns i (by simpa using hi)]
      simp only [Option.some.injEq, Prod.mk.injEq]
      omega

/-- **A callee's place, but a loop helper's last**: after the `HeapBuf`s and the earlier callees'
subtrees. -/
theorem kidPos_get {p : ℕ × ℕ} {f : FnId} {bufs : List ℕ} {kids : List Tree} {nc : ℕ} {k : Tree}
    (hk : (if lp f then kids.dropLast else kids)[nc]? = some k) :
    (kidPos fs lp p f bufs (kids.map (Tree.sz fs lp)))[nc]? =
      some (p.2 + bufs.sum + (((if lp f then kids.dropLast else kids).take nc).map (Tree.total fs)).sum,
        p.2 + bufs.sum + (((if lp f then kids.dropLast else kids).take nc).map (Tree.total fs)).sum +
          k.block fs lp) := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hk
  have hfun : (Prod.fst ∘ Tree.sz fs lp) = Tree.total fs := rfl
  unfold kidPos
  cases hl : lp f
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at hlt hget ⊢
    rw [basesC_get _ _ nc (by simpa using hlt)]
    simp [List.map_take, hget, Tree.sz, hfun]
  · simp only [hl, ↓reduceIte] at hlt hget ⊢
    rw [← List.map_dropLast, List.getElem?_append_left (by rw [length_basesC]; simpa using hlt),
      basesC_get _ _ nc (by simpa using hlt)]
    simp [List.map_take, Tree.sz, hfun, ← hget, List.getElem_dropLast]

end Kids

/-! ## The check's state through a callee's stored frame -/

theorem has_addH (st : MSt) (o k c : ℕ) : (st.addH o k).has c = st.has c := rfl

theorem stores_fold (cx : MCx) (nfp : Cell) : ∀ (as : List Cell) (k0 : ℕ) (st : MSt),
    st.has nfp = true → (∀ a ∈ as, st.has a = true) →
    ((as.zipIdx k0).map fun (a, k) => LOp.deref nfp (argBase + k) a).foldlM (opIn cx none) st =
      some ((List.range' k0 as.length).foldl (fun st k => st.addH nfp (argBase + k)) st)
  | [], _, st, _, _ => rfl
  | a :: as, k0, st, hn, ha => by
      have hst : opIn cx none st (LOp.deref nfp (argBase + k0) a) = some (st.addH nfp (argBase + k0)) := by
        simp [opIn, hn, ha a List.mem_cons_self]
      simp only [List.zipIdx_cons, List.map_cons, List.foldlM_cons, hst, Option.bind_eq_bind,
        Option.bind_some, List.length_cons, List.range'_succ, List.foldl_cons]
      exact stores_fold cx nfp as (k0 + 1) _ (by rw [has_addH]; exact hn)
        (fun a' h' => by rw [has_addH]; exact ha a' (List.mem_cons_of_mem _ h'))

/-- **The stores of a callee's frame, on the check's state**: the arguments stored (`storeArgs`), then the header,
whose stores read cells written. -/
theorem callStores_fold (cx : MCx) {nfp back : Cell} {args : List Cell} {st st3 : MSt}
    (h : storeArgs st nfp args = some st3) (hn : st3.has nfp = true) (hs : st3.has selfFp = true)
    (hb : st3.has back = true) :
    (callStores nfp back args).foldlM (opIn cx none) st =
      some (((st3.addH nfp selfFp).addH nfp 1).addH nfp 0) := by
  unfold storeArgs at h
  obtain ⟨ha, rfl⟩ := need_some h
  have hn0 : st.has nfp = true := by rw [← hn]; unfold MSt.has; rw [MSt.addHRun_S]
  have e : (List.range args.length).foldl (fun st k => st.addH nfp (argBase + k)) st =
      st.addHRun nfp argBase args.length := rfl
  unfold callStores
  rw [List.foldlM_append, stores_fold cx nfp args 0 st hn0 (fun a h => List.all_eq_true.mp ha a h),
    ← List.range_eq_range', e]
  generalize st.addHRun nfp argBase args.length = S at hn hs hb ⊢
  simp [opIn, hn, hs, hb, has_addH]

theorem hintsAt_append {C : LeanVM.Prover.Exec.Ctx} {M : ℕ → E} {U fp : ℕ} :
    ∀ (l1 l2 : List XHint) (a a1 a2 : Track), HintsAt C M U fp a l1 a1 → HintsAt C M U fp a1 l2 a2 →
      HintsAt C M U fp a (l1 ++ l2) a2
  | [], _, a, a1, a2, h1, h2 => by cases h1; exact h2
  | _ :: l1, l2, a, a1, a2, ⟨b, hb, h1⟩, h2 => ⟨b, hb, hintsAt_append l1 l2 b a1 a2 h1 h2⟩

theorem MInv.mono_st {M : ℕ → E} {fp : ℕ} {st st' : MSt} {a : Track} (h : MInv M fp st a)
    (hS : ∀ c, st'.has c = true → st.has c = true) (hH : ∀ o k, st'.hasH o k = true → st.hasH o k = true)
    (hO : ∀ c, st'.ones.contains c = true → st.ones.contains c = true) : MInv M fp st' a :=
  ⟨fun c hc => h.S c (hS c hc), fun o k hk => h.H o k (hH o k hk), fun c hc => h.ones c (hO c hc)⟩

namespace IW

variable {X : IW}

/-- **The walk's invariant with the bump pointer moved**, the check's queues and atom kept. -/
theorem WInv.bump {en : List Ev} {nb nxt nxt' : ℕ} {st st' : MSt} {a a' : Track}
    (hI : X.WInv en nb nxt st a) (hcur : st'.cur = st.cur) (hbq : st'.bq = st.bq) (hcq : st'.cq = st.cq)
    (hhq : st'.hq = []) (hg : LeanVM.Compiler.Grows a a') (hn : a'.next = nxt') (hc : a'.cur = a.cur)
    (hm : MInv X.M X.fp st' a') : X.WInv en nb nxt' st' a' where
  minv := hm
  names v c hv hvc := by
    unfold Named at hv; rw [doneEv_cur hcur] at hv
    exact hg _ (hI.names v c hv hvc)
  written x b hx hxb hb := by
    rw [dsteps_cur hcur] at hx
    exact hg _ (hI.written x b hx hxb hb)
  next := hn
  cur s := by rw [hc]; exact hI.cur s
  bufs := by rw [hbq, hcq]; exact hI.bufs
  hq := hhq
  tables s hs ht := hg _ (hI.tables s hs ht)
  pfx := hI.pfx
  last c h := hI.last c (hcur ▸ h)

/-- **A straight-line instruction the check runs plainly, on the check's state alone.** -/
theorem Ok.op_run_m (hX : X.Ok) {pos : ℕ} {o : LOp} (ho : (blockOps X.pf.fn.body 0)[pos]? = some o)
    (hj : o.isJump = false) (hh : Holds X.L (addressOfIndex X.fp) (X.Γ.R o))
    (hsel : ∀ x first dst, o = .slot x first dst → X.SelIn x first)
    {a a1 : Track} (hH : HintsAt X.C X.M X.U X.fp a ((X.C.hints[X.pc0 + pos]?).getD []) a1)
    {st st' : MSt} (hm : MInv X.M X.fp st a1) (htab : ∀ s < X.W.slots.size, X.tab s → a1.W (X.W.layout.tablesBase + s))
    (h : opIn X.cx none st o = some st') :
    ∃ a2, TSeg X.prog X.L X.C 1 (X.pc0 + pos) X.fp a (X.pc0 + pos + 1) X.fp a2 ∧
      LeanVM.Compiler.Grows a1 a2 ∧ a2.next = a1.next ∧ a2.cur = a1.cur ∧ MInv X.M X.fp st' a2 ∧
      ∃ op, X.C.ops[X.pc0 + pos]? = some op ∧ LeanVM.Prover.Exec.OpAt X.M X.fp a1 op a2 := by
  obtain ⟨op, hop, hof, hsm⟩ := hX.op ho
  have hspec := hX.opOf ho hop
  have hU := hX.U28
  have hderefU : ∀ o1 o2 o3, op = .deref o1 o2 o3 →
      ∃ b < X.U, (X.M (X.fp + o1)).limb 0 * g ^ o2 = g ^ b := by
    intro o1 o2 o3 e
    subst e
    obtain ⟨ho1, -, -⟩ := hsm
    cases hof with
    | deref =>
        obtain ⟨e1, e2, -⟩ := hspec
        exact hX.deref_addr hh e1 e2 ho1
    | slot =>
        obtain ⟨e1, e2, -⟩ := hspec
        exact hX.deref_addr hh e1 e2 ho1
  have hset : ∀ c k c0 c1 c2, op = .set c k → o = .set c (.const c0 c1 c2) →
      X.M (X.fp + c) = Core.word c0 c1 c2 := by
    intro c k c0 c1 c2 e1 e2
    subst e1 e2
    have hc : c < maxCells := hsm
    have hh' : X.L.read (addressOfIndex X.fp * addressOfIndex c) =
        some (Core.word c0 c1 c2) := hh
    exact (hX.readF hc hh').2
  have hderef : ∀ o1 o2 o3, op = .deref o1 o2 o3 →
      ∃ b < maxCells, (X.M (X.fp + o1)).limb 0 * g ^ o2 = g ^ b := by
    intro o1 o2 o3 e
    obtain ⟨b, hb, hbe⟩ := hderefU o1 o2 o3 e
    exact ⟨b, lt_of_lt_of_le hb hU, hbe⟩
  have hload' : ∀ o1 o2 o3, o = .deref o1 o2 o3 → loadOk X.cx none o1 o2 o3 = true →
      ∀ b, (X.M (X.fp + o1)).limb 0 * g ^ o2 = g ^ b → b < maxCells →
        a1.W b ∨ a1.W (X.fp + o3) := by
    intro o1 o2 o3 _ hl; simp [loadOk] at hl
  have hslot : ∀ x first dst o2, o = .slot x first dst → op = .deref x o2 dst →
      ∀ b, (X.M (X.fp + x)).limb 0 * g ^ o2 = g ^ b → b < maxCells → a1.W b := by
    intro x first dst o2 e1 e2 b hb hbl
    subst e1 e2
    obtain ⟨j, hjx, hjl, hjt⟩ := hsel x first dst rfl
    obtain ⟨-, e2', -⟩ := hspec
    have ht := hX.tablesU _ hjl
    have hge : g ^ b = g ^ (X.W.layout.tablesBase + (first + j)) := by
      rw [← hb, hjx, e2']
      simp only [LeanVM.Parameters.limb_ofK, Fin.val_zero, ↓reduceIte, addressOfIndex, ← pow_add]
      rw [show X.Γ.l.tablesBase = X.W.layout.tablesBase from rfl]
      congr 1
      omega
    have hm' : maxCells ≤ 2 ^ 63 := maxCells_le
    have hbe : b = X.W.layout.tablesBase + (first + j) :=
      gpow_inj (by omega) (by omega) hge
    rw [hbe]
    exact htab _ hjl hjt
  have hjump : ∀ c d f, op = .jump c d f → X.M (X.fp + c) ≠ 0 →
      ∃ k < maxCells, (X.M (X.fp + f)).limb 0 = g ^ k := by
    intro c d f e
    subst e
    cases hof
    simp [LOp.isJump] at hj
  obtain ⟨a2, hOA, hm2⟩ := LeanVM.Compiler.opIn_sound h hof hm hset hderef hload' hslot
    (fun x y z c _ hc => by cases hc) hjump
    (placed_of_opIn h hof hm fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht => by simp at ht)
  obtain ⟨hg2, hn2, hc2⟩ := opAt_keeps hOA
  obtain ⟨-, -, hf, -⟩ := hX.code ho
  have hs : step X.prog X.L ⟨addressOfIndex (X.pc0 + pos), addressOfIndex X.fp⟩ =
      some ⟨addressOfIndex (X.pc0 + pos + 1), addressOfIndex X.fp⟩ := by
    rw [step_of_fetch_eq_some hf]
    exact (execute_iff_holds (by rw [Site.R_isJump]; exact hj)).mpr ⟨hh, rfl⟩
  exact ⟨a2, TSeg.single hop hH hOA hs (hX.next_lt ho) hX.fp_lt, hg2, hn2, hc2, hm2, op, hop, hOA⟩

/-- **A run of straight-line instructions the check runs plainly, on the check's state alone**,
the first one's hints given, none at the others. -/
theorem Ok.seg_run_m (hX : X.Ok) : ∀ (o : LOp) (os : List LOp) (pos : ℕ) {a a1 : Track} {st st' : MSt},
    CodeAt (blockOps X.pf.fn.body 0) pos (o :: os) → (∀ o' ∈ o :: os, o'.isJump = false) →
    SegHolds X.Γ (addressOfIndex X.fp) (o :: os) →
    (∀ i < os.length, (hintsAt X.cx (pos + 1 + i)).isEmpty = true) →
    (∀ o' ∈ o :: os, ∀ x first dst, o' = .slot x first dst → X.SelIn x first) →
    (o :: os).foldlM (opIn X.cx none) st = some st' →
    HintsAt X.C X.M X.U X.fp a ((X.C.hints[X.pc0 + pos]?).getD []) a1 →
    LeanVM.Compiler.Grows a a1 → MInv X.M X.fp st a1 →
    (∀ s < X.W.slots.size, X.tab s → a1.W (X.W.layout.tablesBase + s)) →
    ∃ a2, TSeg X.prog X.L X.C (os.length + 1) (X.pc0 + pos) X.fp a (X.pc0 + (pos + 1 + os.length)) X.fp a2 ∧
      LeanVM.Compiler.Grows a1 a2 ∧ a2.next = a1.next ∧ a2.cur = a1.cur ∧ MInv X.M X.fp st' a2 ∧
      ∀ i < os.length + 1, ∃ b1 b2 op, X.C.ops[X.pc0 + (pos + i)]? = some op ∧
        LeanVM.Prover.Exec.OpAt X.M X.fp b1 op b2 ∧
        LeanVM.Compiler.Grows b2 a2 := by
  intro o os
  induction os generalizing o with
  | nil =>
      intro pos a a1 st st' hat hnj hseg _ hsl hf hH hg hm htab
      simp only [List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hf
      obtain ⟨st1, h1, rfl⟩ := hf
      obtain ⟨ho, -⟩ := codeAt_cons.mp hat
      obtain ⟨a2, hs, hg2, hn, hc, hm2, op, hop, hOA⟩ := hX.op_run_m ho (hnj o (by simp)) (hseg o (by simp))
        (fun x f d e => hsl o (by simp) x f d e) hH hm htab h1
      have e2 : X.pc0 + (pos + 1 + ([] : List LOp).length) = X.pc0 + pos + 1 := by
        simp only [List.length_nil]; omega
      refine ⟨a2, by rw [e2]; exact hs, hg2, hn, hc, hm2, fun i hi => ?_⟩
      obtain rfl : i = 0 := by simp at hi; omega
      exact ⟨a1, a2, op, by simpa using hop, hOA, fun _ h => h⟩
  | cons o' os ih =>
      intro pos a a1 st st' hat hnj hseg hnh hsl hf hH hg hm htab
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
      obtain ⟨st1, h1, hf⟩ := hf
      obtain ⟨ho, hat'⟩ := codeAt_cons.mp hat
      obtain ⟨a2, hs, hg2, hn, hc, hm2, op, hop, hOA⟩ := hX.op_run_m ho (hnj o (by simp)) (hseg o (by simp))
        (fun x f d e => hsl o (by simp) x f d e) hH hm htab h1
      obtain ⟨hpos1, -⟩ := hX.code (codeAt_cons.mp hat').1
      have hnh0 : (hintsAt X.cx (pos + 1)).isEmpty = true := by simpa using hnh 0 (by simp)
      obtain ⟨a3, hs3, hg3, hn3, hc3, hm3, hops⟩ := ih o' (pos + 1) hat' (fun x hx => hnj x (by simp [hx]))
        (fun x hx => hseg x (by simp [hx])) (fun i hi => by
          have := hnh (i + 1) (by simp; omega)
          rwa [show pos + 1 + (i + 1) = pos + 1 + 1 + i by omega] at this)
        (fun x hx => hsl x (by simp [hx]))
        (by simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff]; exact hf)
        (hX.noHint hpos1 hnh0 a2) (fun _ h => h)
        hm2 (fun s h ht => hg2 _ (htab s h ht))
      refine ⟨a3, ?_, fun c h => hg3 c (hg2 c h), by rw [hn3, hn], by rw [hc3, hc], hm3, fun i hi => ?_⟩
      swap
      · rcases i with _ | i
        · exact ⟨a1, a2, op, by simpa using hop, hOA, hg3⟩
        · obtain ⟨b1, b2, op', hop', hOA', hg'⟩ := hops i (by simp at hi ⊢; omega)
          exact ⟨b1, b2, op', by rw [show pos + (i + 1) = pos + 1 + i by omega]; exact hop', hOA', hg'⟩
      have e1 : (o' :: os).length + 1 = 1 + (os.length + 1) := by simp only [List.length_cons]; omega
      have e2 : X.pc0 + (pos + 1 + (o' :: os).length) = X.pc0 + (pos + 1 + 1 + os.length) := by
        simp only [List.length_cons]; omega
      rw [e1, e2]
      exact hs.trans (by rw [show X.pc0 + pos + 1 = X.pc0 + (pos + 1) by omega]; exact hs3)

/-! ## A callee's frame stored -/

theorem fireH_spec {cx : MCx} {st st' : MSt} {hs : List LHint} (h : fireH cx st hs = some st') :
    hs.all opHint = true ∧ fire cx st hs = some st' ∧ st'.hq = [] := by
  unfold fireH at h
  by_cases h1 : hs.all opHint = true
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hf : fire cx st hs with
    | none => rw [hf] at h; cases h
    | some s => rw [hf] at h; obtain ⟨hq, rfl⟩ := need_some h; exact ⟨h1, rfl, List.isEmpty_iff.mp hq⟩
  · simp [h1] at h

theorem foldlM_sameQ {cx : MCx} {cur : Option Atom} : ∀ (ops : List LOp) {st st' : MSt},
    ops.foldlM (opIn cx cur) st = some st' → SameQ st st'
  | [], st, st', h => by
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h; subst h; exact sameQ_refl _
  | o :: os, st, st', h => by
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h2⟩ := h
      exact (opIn_sameQ h1).trans (foldlM_sameQ os h2)

/-- **A callee's frame stored, tracked**: the hints at the first store, at instruction `p` (the `HeapBuf` hints moved
there, then the frame's reservation `res`, `sz` words at the bump pointer), and the stores through the frame pointer
in `nfp` (`callStores`), from the check's state `st` to the one its step `storesSt` gives. -/
theorem Ok.stores_run (hX : X.Ok) {p : ℕ} {res : LHint} {nfp back : Cell} {args : List Cell} {a : Track}
    {en : List Ev} {nb nxt sz : ℕ} {st st' : MSt} (hr : opHint res = false)
    (hat : CodeAt (blockOps X.pf.fn.body 0) p (callStores nfp back args))
    (hnh : ∀ i < args.length + 2, (hintsAt X.cx (p + 1 + i)).isEmpty = true)
    (hseg : SegHolds X.Γ (addressOfIndex X.fp) (callStores nfp back args)) (hI : X.WInv en nb nxt st a)
    (hst : storesSt X.cx st (hintsAt X.cx p) res nfp back args = some st') (hpair : X.PairsAt p nb)
    (hnx : IW.bufsOf (hintsAt X.cx p) ≠ [] → nxt = X.I.cur + (X.bufs.take nb).sum)
    (hres : ResVal X.M X.U X.fp (nxt + ((X.bufs.drop nb).take (IW.bufsOf (hintsAt X.cx p)).length).sum) sz
      (X.xh res)) :
    ∃ a', TSeg X.prog X.L X.C (args.length + 3) (X.pc0 + p) X.fp a (X.pc0 + (p + (args.length + 3))) X.fp a' ∧
      LeanVM.Compiler.Grows a a' ∧
      X.WInv en (nb + (IW.bufsOf (hintsAt X.cx p)).length)
        (nxt + ((X.bufs.drop nb).take (IW.bufsOf (hintsAt X.cx p)).length).sum + sz) st' a' := by
  obtain ⟨moved, st1, st2, st3, hm, h1, h2, h3, hn3, hs3, hb3, rfl⟩ := storesSt_spec hst
  have hbm : IW.bufsOf (hintsAt X.cx p) = IW.bufsOf moved := by
    rw [← hm]; simp [IW.bufsOf, List.filterMap_append, bufHint?_res hr]
  rw [hbm] at hnx hres ⊢
  have hfold := callStores_fold X.cx h3 hn3 hs3 hb3
  have hlen := callStores_length nfp back args
  cases hct : callStores nfp back args with
  | nil => simp [hct] at hlen
  | cons o os =>
  rw [hct] at hat hseg hfold
  simp only [hct, List.length_cons] at hlen
  have hpos : p < X.l.code.size := (hX.code (codeAt_cons.mp hat).1).1
  -- the hints at the first store: the `HeapBuf` hints moved there, then the reservation
  obtain ⟨hop1, hf1, hq1⟩ := fireH_spec h1
  obtain ⟨a1, hH1, hg1, hI1⟩ := hX.fire_tracked_pre hI hpos hm hf1 hq1 hop1 hpair hnx
  obtain ⟨a2, hat2, hn2, hc2, hg2, hm2⟩ := hX.res_tracked hr h2 hI1.minv hres hI1.next
  have hH2 : HintsAt X.C X.M X.U X.fp a ((X.C.hints[X.pc0 + p]?).getD []) a2 := by
    rw [hX.hints p hpos, Option.getD_some, ← IW.hintsAt_eq X hpos, ← hm, List.map_append]
    exact hintsAt_append _ _ a a1 a2 hH1 ⟨a2, hat2, rfl⟩
  -- the stores
  have hmem : ∀ o' ∈ o :: os, ∃ off src, o' = LOp.deref nfp off src := fun o' h' => by
    rw [← hct] at h'
    simp only [callStores, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with ⟨_, _, rfl⟩ | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  obtain ⟨a3, hs3', hg3, hn3', hc3, hm3, -⟩ := hX.seg_run_m o os p hat
    (fun o' h' => by obtain ⟨_, _, rfl⟩ := hmem o' h'; rfl) hseg (fun i hi => hnh i (by omega))
    (fun o' h' x first dst e => by obtain ⟨_, _, rfl⟩ := hmem o' h'; cases e)
    hfold hH2 (fun _ h => hg2 _ (hg1 _ h)) hm2 (fun s h ht => hg2 _ (hg1 _ (hI.tables s h ht)))
  have hq := (lhintIn_keeps h2).trans (foldlM_sameQ _ hfold)
  refine ⟨a3, ?_, fun x h => hg3 _ (hg2 _ (hg1 _ h)), ?_⟩
  · rw [show args.length + 3 = os.length + 1 by omega,
      show X.pc0 + (p + (os.length + 1)) = X.pc0 + (p + 1 + os.length) by omega]
    exact hs3'
  · exact hI1.bump hq.2.1 hq.2.2.1 hq.2.2.2 (by rw [hq.1]; exact hq1) (fun x h => hg3 _ (hg2 _ h))
      (by rw [hn3', hn2]) (by rw [hc3, hc2]) hm3

/-! ## A call's returned words read back -/

section Rets

variable {o : ℕ} {β : Type} (f : β → ℕ)

theorem foldAddH_S : ∀ (l : List β) (st : MSt), (l.foldl (fun st q => st.addH o (f q)) st).S = st.S
  | [], _ => rfl
  | q :: l, st => by rw [List.foldl_cons, foldAddH_S l]; rfl

theorem foldAddH_ones : ∀ (l : List β) (st : MSt), (l.foldl (fun st q => st.addH o (f q)) st).ones = st.ones
  | [], _ => rfl
  | q :: l, st => by rw [List.foldl_cons, foldAddH_ones l]; rfl

theorem foldAddH_mono : ∀ (l : List β) (st : MSt) (o' k : ℕ), st.hasH o' k = true →
    (l.foldl (fun st q => st.addH o (f q)) st).hasH o' k = true
  | [], _, _, _, h => h
  | q :: l, st, o', k, h => by
      rw [List.foldl_cons]; exact foldAddH_mono l _ o' k (MSt.hasH_addH.mpr (Or.inr h))

theorem foldAddH_mem : ∀ (l : List β) (st : MSt) (q : β), q ∈ l →
    (l.foldl (fun st q => st.addH o (f q)) st).hasH o (f q) = true
  | q' :: l, st, q, h => by
      rw [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact foldAddH_mono f l _ _ _ (MSt.hasH_addH.mpr (Or.inl ⟨rfl, rfl⟩))
      · exact foldAddH_mem l _ q h

theorem foldAddH_minv {M : ℕ → E} {fp : ℕ} {a : Track} : ∀ (l : List β) (st : MSt), MInv M fp st a →
    (∀ q ∈ l, ∀ b, (M (fp + o)).limb 0 * g ^ f q = g ^ b → b < maxCells → a.W b) →
    MInv M fp (l.foldl (fun st q => st.addH o (f q)) st) a
  | [], _, h, _ => h
  | q :: l, st, h, hw => by
      rw [List.foldl_cons]
      exact foldAddH_minv l _ (h.addH (fun _ h => h) (hw q List.mem_cons_self))
        (fun q' h' => hw q' (List.mem_cons_of_mem _ h'))

end Rets

theorem rets_fold (cx : MCx) (nfp n : ℕ) : ∀ (rs : List Cell) (i0 : ℕ) (st : MSt), st.has nfp = true →
    (∀ q ∈ rs.zipIdx i0, st.hasH nfp (argBase + n + q.2) = true) →
    ∃ st', ((rs.zipIdx i0).map fun (r, i) => LOp.deref nfp (argBase + n + i) r).foldlM
        (opIn cx none) st = some st' ∧ (∀ q ∈ rs.zipIdx i0, st'.has q.1 = true) ∧
      (∀ c, st.has c = true → st'.has c = true) ∧ (∀ o k, st.hasH o k = true → st'.hasH o k = true) ∧
      st'.ones = st.ones
  | [], _, st, _, _ => ⟨st, rfl, fun _ h => by simp at h, fun _ h => h, fun _ _ h => h, rfl⟩
  | r :: rs, i0, st, hn, hh => by
      have hh0 : st.hasH nfp (argBase + n + i0) = true := hh (r, i0) (by simp [List.zipIdx_cons])
      obtain ⟨st1, h1, hr1, hS1, hH1, hO1⟩ : ∃ st1, opIn cx none st (LOp.deref nfp (argBase + n + i0) r) =
          some st1 ∧ st1.has r = true ∧ (∀ c, st.has c = true → st1.has c = true) ∧
          (∀ o k, st.hasH o k = true → st1.hasH o k = true) ∧ st1.ones = st.ones := by
        by_cases hr : st.has r = true
        · exact ⟨st.addH nfp (argBase + n + i0), by simp [opIn, hn, hr], hr, fun _ h => h,
            fun _ _ h => MSt.hasH_addH.mpr (Or.inr h), rfl⟩
        · exact ⟨st.add r, by simp [opIn, hn, hr, hh0], MSt.has_add.mpr (Or.inl rfl),
            fun _ h => MSt.has_add.mpr (Or.inr h), fun _ _ h => h, rfl⟩
      obtain ⟨st', h', hr', hS', hH', hO'⟩ := rets_fold cx nfp n rs (i0 + 1) st1 (hS1 _ hn)
        (fun q hq => hH1 _ _ (hh q (by simp [List.zipIdx_cons, hq])))
      refine ⟨st', ?_, fun q hq => ?_, fun c h => hS' c (hS1 c h), fun o k h => hH' o k (hH1 o k h),
        hO'.trans hO1⟩
      · simp only [List.zipIdx_cons, List.map_cons, List.foldlM_cons, h1, Option.bind_eq_bind,
          Option.bind_some]
        exact h'
      · simp only [List.zipIdx_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hS' r hr1
        · exact hr' q hq

theorem readRets_spec (nfp n : ℕ) : ∀ (l : List (Cell × ℕ)) (st : MSt),
    SameQ st (l.foldl (fun st q => (st.add q.1).addH nfp (argBase + n + q.2)) st) ∧
    (l.foldl (fun st q => (st.add q.1).addH nfp (argBase + n + q.2)) st).ones = st.ones ∧
    (∀ c, (l.foldl (fun st q => (st.add q.1).addH nfp (argBase + n + q.2)) st).has c = true →
      st.has c = true ∨ ∃ q ∈ l, c = q.1) ∧
    (∀ o k, (l.foldl (fun st q => (st.add q.1).addH nfp (argBase + n + q.2)) st).hasH o k = true →
      st.hasH o k = true ∨ ∃ q ∈ l, o = nfp ∧ k = argBase + n + q.2)
  | [], st => ⟨sameQ_refl _, rfl, fun _ h => Or.inl h, fun _ _ h => Or.inl h⟩
  | q :: l, st => by
      obtain ⟨h1, h2, h3, h4⟩ := readRets_spec nfp n l ((st.add q.1).addH nfp (argBase + n + q.2))
      simp only [List.foldl_cons]
      refine ⟨(show SameQ st ((st.add q.1).addH nfp (argBase + n + q.2)) from ⟨rfl, rfl, rfl, rfl⟩).trans h1,
        h2, fun c h => ?_, fun o k h => ?_⟩
      · rcases h3 c h with h | ⟨q', hq', rfl⟩
        · rcases MSt.has_add.mp (by rwa [has_addH] at h) with rfl | h
          · exact Or.inr ⟨q, List.mem_cons_self, rfl⟩
          · exact Or.inl h
        · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', rfl⟩
      · rcases h4 o k h with h | ⟨q', hq', rfl, rfl⟩
        · rcases MSt.hasH_addH.mp h with ⟨rfl, rfl⟩ | h
          · exact Or.inr ⟨q, List.mem_cons_self, rfl, rfl⟩
          · exact Or.inl h
        · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', rfl, rfl⟩

theorem readRets_mono_has (nfp n : ℕ) : ∀ (l : List (Cell × ℕ)) (st : MSt) (c : Cell), st.has c = true →
    (l.foldl (fun st q => (st.add q.1).addH nfp (argBase + n + q.2)) st).has c = true
  | [], _, _, h => h
  | q :: l, st, c, h => by
      rw [List.foldl_cons]
      exact readRets_mono_has nfp n l _ c (by rw [has_addH]; exact MSt.has_add.mpr (Or.inr h))

theorem readRets_mem_has (nfp n : ℕ) : ∀ (l : List (Cell × ℕ)) (st : MSt) (q : Cell × ℕ), q ∈ l →
    (l.foldl (fun st q => (st.add q.1).addH nfp (argBase + n + q.2)) st).has q.1 = true
  | q' :: l, st, q, h => by
      rw [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact readRets_mono_has nfp n l _ _ (by rw [has_addH]; exact MSt.has_add.mpr (Or.inl rfl))
      · exact readRets_mem_has nfp n l _ q h

/-- **A call's returned words read back, the call event entered**: after the callee's run (its
writes, pops and returned words on the track `aJ`), the returns' `DEREF`s run, and the walk's
invariant holds past the call event at the state `readRets` gives. -/
theorem Ok.call_post (hX : X.Ok) {nfp : Cell} {n : ℕ} {rets : List Cell} {pos' : ℕ} {en : List Ev} {e : Ev}
    {cl : Call} {nb nxt nxt' kfp : ℕ} {st6 : MSt} {a aJ : Track}
    (hI : X.WInv en nb nxt st6 a) (hcur : st6.cur = none) (he : e.call? = some cl)
    (hpfx : en ++ [e] <+: X.es)
    (hat : CodeAt (blockOps X.pf.fn.body 0) pos' (callRets nfp n rets))
    (hnh : ∀ i < rets.length, (hintsAt X.cx (pos' + i)).isEmpty = true)
    (hseg : SegHolds X.Γ (addressOfIndex X.fp) (callRets nfp n rets))
    (hgJ : LeanVM.Compiler.Grows a aJ) (hnfp : st6.has nfp = true)
    (hkfp : X.M (X.fp + nfp) = ofK (g ^ kfp))
    (hheap : ∀ i < rets.length, kfp + (argBase + n + i) < maxCells ∧
      aJ.W (kfp + (argBase + n + i)))
    (hcJ : ∀ s, aJ.cur s =
      ((X.pops ++ X.popsOf en ++ (X.kps.drop (calls en).length).headD []).filter (·.1 == s)).length)
    (hwJ : ∀ x b, Written (X.pre ++ X.stepsOf en ++ (X.kss.drop (calls en).length).headD []) x →
      x = addressOfIndex b → b < X.U → aJ.W b)
    (hnx : aJ.next = nxt') (hnb : (bufHints en).length ≤ nb)
    (hnm : ∀ v ∈ e.names, ∀ cc, vcell X.pf.locs v = some cc → a.W (X.fp + cc) ∨ cc ∈ rets) :
    ∃ aR, TSeg X.prog X.L X.C rets.length (X.pc0 + pos') X.fp aJ (X.pc0 + (pos' + rets.length)) X.fp aR ∧
      LeanVM.Compiler.Grows aJ aR ∧
      X.WInv (en ++ [e]) nb nxt' (readRets st6 nfp n rets) aR := by
  have hm6' : MInv X.M X.fp (rets.zipIdx.foldl (fun st q => st.addH nfp (argBase + n + q.2)) st6) aJ := by
    refine foldAddH_minv (fun q : Cell × ℕ => argBase + n + q.2) _ _ (hI.minv.mono hgJ) fun q hq b hb hbl => ?_
    have hql : q.2 < rets.length := by simpa using List.snd_lt_of_mem_zipIdx hq
    obtain ⟨hlt, hw⟩ := hheap q.2 hql
    rw [hkfp] at hb
    simp only [LeanVM.Parameters.limb_ofK, Fin.val_zero, ↓reduceIte, ← pow_add] at hb
    have hm : maxCells ≤ 2 ^ 63 := maxCells_le
    have := gpow_inj (by omega) (by omega) hb
    rw [← this]; exact hw
  obtain ⟨st7, hf7, hr7, hS7, hH7, hO7⟩ := rets_fold X.cx nfp n rets 0 _
    (by unfold MSt.has; rw [foldAddH_S]; exact hnfp)
    (fun q hq => foldAddH_mem (fun q : Cell × ℕ => argBase + n + q.2) _ _ q hq)
  obtain ⟨hsq, hones, hhas, hhasH⟩ := readRets_spec nfp n rets.zipIdx st6
  have hRR : readRets st6 nfp n rets =
      rets.zipIdx.foldl (fun st q => (st.add q.1).addH nfp (argBase + n + q.2)) st6 := rfl
  -- the reads, run
  obtain ⟨aR, hsR, hgR, hnR, hcR, hmR⟩ : ∃ aR, TSeg X.prog X.L X.C rets.length (X.pc0 + pos') X.fp aJ
      (X.pc0 + (pos' + rets.length)) X.fp aR ∧ LeanVM.Compiler.Grows aJ aR ∧ aR.next = aJ.next ∧
      aR.cur = aJ.cur ∧ MInv X.M X.fp st7 aR := by
    cases hcr : callRets nfp n rets with
    | nil =>
        have hl : rets = [] := by simpa [callRets] using hcr
        have hst : st7 = rets.zipIdx.foldl (fun st q => st.addH nfp (argBase + n + q.2)) st6 := by
          unfold callRets at hcr; rw [hcr] at hf7; simpa using hf7.symm
        rw [hl] at hst ⊢
        refine ⟨aJ, .refl, fun _ h => h, rfl, rfl, ?_⟩
        rw [hst]; simpa [hl] using hm6'
    | cons o os =>
        have hlen : os.length + 1 = rets.length := by
          have := congrArg List.length hcr; simp [callRets] at this; omega
        rw [hcr] at hat hseg
        obtain ⟨hpos', -⟩ := hX.code (codeAt_cons.mp hat).1
        obtain ⟨aR, hs, hg, hn, hc, hm, -⟩ := hX.seg_run_m o os pos' hat
          (fun o' h' => by
            have : o' ∈ callRets nfp n rets := by rw [hcr]; exact h'
            simp only [callRets, List.mem_map] at this
            obtain ⟨_, _, rfl⟩ := this; rfl)
          hseg (fun i hi => by rw [Nat.add_assoc]; exact hnh (1 + i) (by omega))
          (fun o' h' x first dst e => by
            have : o' ∈ callRets nfp n rets := by rw [hcr]; exact h'
            subst e; simp [callRets] at this)
          (by unfold callRets at hcr; rw [← hcr]; exact hf7)
          (hX.noHint hpos' (by simpa using hnh 0 (by omega)) aJ) (fun _ h => h) hm6'
          (fun s h ht => hgJ _ (hI.tables s h ht))
        refine ⟨aR, ?_, hg, hn, hc, hm⟩
        rw [← hlen, show X.pc0 + (pos' + (os.length + 1)) = X.pc0 + (pos' + 1 + os.length) by omega]
        exact hs
  -- the state `readRets` gives, on the track
  have hmF : MInv X.M X.fp (readRets st6 nfp n rets) aR := by
    rw [hRR]
    refine MInv.mono_st hmR (fun cc h => ?_) (fun o k h => ?_) (fun cc h => ?_)
    · rcases hhas cc h with h | ⟨q, hq, rfl⟩
      · exact hS7 _ (by unfold MSt.has; rw [foldAddH_S]; exact h)
      · exact hr7 q hq
    · rcases hhasH o k h with h | ⟨q, hq, rfl, rfl⟩
      · exact hH7 _ _ (foldAddH_mono _ _ _ _ _ h)
      · exact hH7 _ _ (foldAddH_mem (fun q : Cell × ℕ => argBase + n + q.2) _ _ q hq)
    · rw [hO7, foldAddH_ones]; rwa [hones] at h
  refine ⟨aR, hsR, hgR, WInv.call hX hI hcur he hpfx (fun x h => hgR _ (hgJ _ h)) hmF
    (by rw [← hRR] at hsq; rw [hsq.2.1]; exact hcur) (by rw [← hRR] at hsq; rw [hsq.1]; exact hI.hq)
    (by rw [← hRR] at hsq; rw [hsq.2.2.1, hsq.2.2.2]) (by rw [hnR, hnx]) (fun s => by rw [hcR]; exact hcJ s)
    (fun x b hx hxb hb => hgR _ (hwJ x b hx hxb hb)) hnb ?_⟩
  intro v hv cc hvc
  rcases hnm v hv cc hvc with h | h
  · exact hgR _ (hgJ _ h)
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem h
    have hq : (cc, i) ∈ rets.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hi
    exact hmF.S cc (by
      rw [hRR]; exact readRets_mem_has nfp n rets.zipIdx st6 (cc, i) hq)

end IW

end
end LeanVM.Compiler.Complete
