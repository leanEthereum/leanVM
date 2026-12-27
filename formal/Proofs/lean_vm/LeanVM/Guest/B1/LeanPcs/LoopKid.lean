/-
  LeanVM.Guest.B1.LeanPcs.LoopKid

  A loop helper with one callee an iteration, complete by trees that pop their entries and are
  exact: one iteration on the rest of the loop.
-/

module

public import LeanVM.Guest.B1.LeanPcs.RunLeaf
public import LeanVM.Guest.B1.Da.AtBase
public import LeanVM.Guest.Budget.BoundedL
public import LeanVM.Guest.Exact.Kids
public import LeanVM.Guest.B1.Main.SpliceS
public import LeanVM.Guest.B1.Main.KidsT
import LeanVM.Guest.Memory.GuestWf

/-!
# A loop with one callee an iteration

A loop helper whose body is straight, one call, then its tail call and its `ret`, with no
`HeapBuf`, no `frameAddr` and no witness hint of its own: an iteration's tree is the node of its
callee's tree and the rest of the loop's.

* `popsExact_node2`: a valid node of two calls, with no entry of its own, whose entered callees'
  trees pop their entries and are exact (`PopsExact`), pops the two lists in order and is exact.
* **`loop_stepKidT`**: from the callee's completeness and, unless the iteration is the last, the
  rest of the loop's (`CompleteAtLR`), by trees of two predicates, the loop is complete from the
  iteration by a tree of a third that holds of a valid node of the two, within its frame, the
  callee's words and the rest's. The valuation is given on each memory that holds the caller's
  words.
* `loop_stepKid`: the same by trees that pop and are exact, the iteration's popping the callee's
  entries then the rest's.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.Budget
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Da (SlOk slEvs_holds exists_of_length_succ)

@[expose] public section

/-- **A valid node of two calls whose entered callees' trees pop their entries and are exact**:
with no entry of its own, it pops its callees' entries in order and is exact at every node. A call
not entered pops nothing. -/
theorem popsExact_node2 {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hpin : Stmt.blockNextOk isComputed pinsInverse fn.body = true) {rd : Reader} {σ : Val}
    {bufs : List ℕ} {ks : List Memory.Tree} {args rets : List E}
    (hv : (Memory.Tree.node f σ bufs ks).Valid coreProgram rd args rets) {es : List Ev}
    {vs : List V} (hw : walk σ fn.body = .ret es vs) {c1 c2 : Call} (hcs : calls es = [c1, c2])
    (hsp : ∀ qs : List (List Pop), splice rd σ es qs = qs.headD [] ++ qs.tail.headD [])
    {p1 p2 : List Pop} (hK : KidsT [c1, c2] [PopsExact p1 rd, PopsExact p2 rd] ks)
    (h1 : c1.taken = false → p1 = []) (h2 : c2.taken = false → p2 = []) :
    PopsExact (p1 ++ p2) rd (Memory.Tree.node f σ bufs ks) := by
  have hv' := hv
  obtain ⟨fn', hf', -, es', vs', hw', -, -, hkv⟩ := hv'
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  rw [hw, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  rw [hcs] at hkv
  obtain ⟨k1, k2, rfl⟩ : ∃ k1 k2, ks = [k1, k2] := by
    have hl := kidsValid_length hkv
    match ks, hl with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  obtain ⟨-, hv1, -, hv2, -⟩ := hkv
  obtain ⟨hT1, hT2, -⟩ := hK
  -- a callee: its entries and its exactness
  have key : ∀ (c : Call) (k : Memory.Tree) (p : List Pop),
      (if c.taken then k.Valid coreProgram rd (c.args.map σ) (c.rets.map σ)
        else (∃ g σ', k = .phantom g σ') ∧ Phantom coreProgram k (c.args.map σ)) →
      (c.taken = true → PopsExact p rd k) → (c.taken = false → p = []) →
      SameStreams (k.pops coreProgram rd) p ∧ k.Every (ExactAt coreProgram rd) := by
    intro c k p hvk hT hp
    by_cases ht : c.taken = true
    · exact hT ht
    · rw [ite_eq_right ht] at hvk
      obtain ⟨⟨g, σ', rfl⟩, -⟩ := hvk
      rw [hp (by simpa using ht)]
      exact ⟨SameStreams.refl _, Tree.every_phantom⟩
  obtain ⟨q1, e1⟩ := key c1 k1 p1 hv1 hT1 h1
  obtain ⟨q2, e2⟩ := key c2 k2 p2 hv2 hT2 h2
  refine ⟨?_, ?_⟩
  · rw [Tree.pops_node hf hw, hsp]
    simp only [Tree.popsKids, List.headD_cons, List.tail_cons]
    exact q1.append q2
  · refine Tree.every_node.mpr ⟨exactAt_of_body hf hpin hv rd, ?_⟩
    rw [Tree.EveryKids, Tree.EveryKids, Tree.EveryKids]
    exact ⟨e1, e2, trivial⟩

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **One iteration of a loop with one callee, on the rest of the loop**, the trees' predicates
given. The loop's body is the straight block `blk` and a `ret`, with no `HeapBuf`, `frameAddr` or
witness hint; its two frames are its callee `g`'s and its own tail call's, on the condition `c0`.
The callee is complete on the caller's words by a tree of `T1`; unless the iteration is the
`last`, the rest of the loop is complete by a tree of `T2`, within `Bt` words; and a valid node of
the two, which pops their entries in order, is of `T` (`hnode`). On each memory holding the
caller's words a valuation of the body is given: its statements hold, the callee's and the tail
call's words are the expected ones, the tail call is entered unless the iteration is the last,
and the loads are in the caller's words. Then the loop is complete from this iteration by a tree
of `T`, within its frame, the callee's words and the rest's. -/
theorem loop_stepKidT {κ : ℕ} {f g : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = true) {blk : List Stmt} (hb : fn.body = blk ++ [.ret []])
    (hst : blk.all Main.Stmt.straight = true) (hsz : blk.filterMap Main.Stmt.allocSz = [])
    (haddr : blk.filterMap Main.Stmt.addrS = []) {kargs krets targs : List V} {c0 : V}
    (hcl : blk.filterMap Main.Stmt.callS = [(none, g, kargs, krets), (some c0, f, targs, [])])
    (hpop : blk.filterMap Main.Stmt.popS = [none, none]) {Lin : Layout} {args kA kR tA : List E}
    {T1 T2 T : Reader → Memory.Tree → Prop} {Bt Bp : ℕ} {last : Prop} [Decidable last]
    (hnode : ∀ {rd : Reader} {σ : Val} {bufs : List ℕ} {ks : List Memory.Tree}
      {args rets : List E} {es : List Ev} {vs : List V},
      (Memory.Tree.node f σ bufs ks).Valid coreProgram rd args rets →
      walk σ fn.body = .ret es vs →
      calls es = [⟨g, kargs, krets, true⟩, ⟨f, targs, [], decide (¬ last)⟩] →
      (∀ qs : List (List Pop), splice rd σ es qs = qs.headD [] ++ qs.tail.headD []) →
      KidsT [⟨g, kargs, krets, true⟩, ⟨f, targs, [], decide (¬ last)⟩] [T1 rd, T2 rd] ks →
      T rd (Memory.Tree.node f σ bufs ks))
    (htail : ¬ last → CompleteAtLR fs cert κ f Lin tA (Returns []) T2 (· ≤ Bt))
    (hkid : CompleteAtDTBR fs cert κ g Lin kA (Returns kR) T1 Bp)
    (hσ : ∀ rd, LowDef κ rd → MemL rd Lin → ∃ σ : Val, fn.params.map σ = args ∧
      (∀ s ∈ blk, SlOk rd σ s) ∧ kargs.map σ = kA ∧ krets.map σ = kR ∧
      (σ c0 ≠ 0 ↔ ¬ last) ∧ targs.map σ = tA ∧
      ∀ q ∈ blk.filterMap B1.Stmt.loadS, ∃ i,
        (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧ RegionL Lin i) :
    CompleteAtLR fs cert κ f Lin args (Returns []) T
      (· ≤ fs f + (if last then fs (tailKey f) else Bt) + Bp) := by
  -- the rest of the loop
  obtain ⟨Bt', hRest⟩ := completeAtLR_tail (fs := fs) (cert := cert) (g := f) (last := last) htail
  refine ⟨fs f + Bt', fun fp cur hcur ↦ ?_⟩
  -- the callee
  let ks : List Kid := [⟨g, true, kA, Lin, Returns kR⟩]
  have hokB : KidsDTBR fs cert κ ks (fun rd ↦ [T1 rd]) [Bp] := ⟨fun _ ↦ hkid, trivial⟩
  obtain ⟨Nk, Lk, outs, hNB, hoo, hW, hD, -, hKids⟩ :=
    B1.kidsFromInT_of_kidsDTBR (fs := fs) (cert := cert) κ ks (fun rd ↦ [T1 rd]) [Bp] hokB cur
  have hNB' : Nk ≤ Bp := by
    refine hNB.trans ?_
    simp [ks, kidsBoundL]
  obtain ⟨o1, t1, rfl, hl1⟩ := exists_of_length_succ hoo.length
  obtain rfl := List.eq_nil_of_length_eq_zero hl1
  obtain ⟨h1, -⟩ := hoo
  obtain ⟨nt, Lt, hlt, hBdt, hWt, hDt, hRt⟩ := hRest (fp + fs f) (cur + Nk) (by omega)
  -- the layout
  refine ⟨Nk + nt, Lk ++ Lt, [], [], ?_, ⟨rfl, rfl⟩, ?_,
    by rw [List.nil_append]; exact disj_append hD hDt hW hWt le_rfl, fun rd hlow hm ↦ ?_⟩
  · show _ ≤ _
    by_cases hlast : last
    · obtain ⟨rfl, rfl⟩ := hlt hlast
      simp only [hlast, ↓reduceIte]
      omega
    · have := hBdt hlast
      simp only [hlast, ↓reduceIte]
      omega
  · rw [List.nil_append, within_append]
    exact ⟨hW.mono le_rfl (by omega), hWt.mono (by omega) (by omega)⟩
  simp only [List.nil_append] at hm
  obtain ⟨hm1, hLin⟩ := Main.memL_append.mp hm
  obtain ⟨hLk, hmt⟩ := Main.memL_append.mp hm1
  have ht := hRt rd hlow (Main.memL_append.mpr ⟨hmt, hLin⟩)
  -- the valuation and the path
  obtain ⟨σ, hps, hok, hka, hkr, hc0, hta, hld⟩ := hσ rd hlow hLin
  have hev := slEvs_holds hok
  have hw' : walk σ fn.body = .ret (blk.flatMap (Main.slEvs σ)) [] := by
    rw [hb]
    exact Main.walk_straight σ [] blk hst
  obtain ⟨hpd, hpa, hpad, hpc⟩ := Main.straight_parts σ _ hst
  have hal : allocs σ (blk.flatMap (Main.slEvs σ)) = [] := by
    rw [hpa, hsz]
    rfl
  have hg : decide (σ c0 ≠ 0) = decide (¬ last) := decide_eq_decide.mpr hc0
  have hcalls : calls (blk.flatMap (Main.slEvs σ)) =
      [⟨g, kargs, krets, true⟩] ++ [⟨f, targs, [], decide (¬ last)⟩] := by
    rw [hpc, hcl, ← hg]
    rfl
  have h := relAtInWT_of_walk_loop (P := coreProgram) (Tt := T2 rd) (Ts := [T1 rd]) (fs := fs)
    (cert := cert) (σ := σ) (rd := rd)
    (R := RegionL Lin) (D := RegionL []) (Rt := RegionL Lin) (Dt := RegionL []) (fp := fp)
    (c := cur) (Bt := Bt') (m := nt) (N := Nk) (args := args)
    (Dk := fun i ↦ (fun _ ↦ False) i ∨ B1.outRegion ks [o1] i)
    coreProgram_wf hf hl hps hw' rfl hev hcalls
    (by
      rw [hal, List.sum_nil, Nat.add_zero]
      by_cases hlast : last
      · simpa [hlast] using ht
      · simp only [hlast, not_false_eq_true, decide_true, ↓reduceIte] at ht ⊢
        rw [hta]
        exact ht)
    (by
      rw [hal, hpd, hsz]
      rfl)
    (fun q hq ↦ by
      rw [hpad, haddr] at hq
      simp at hq)
    rfl ?_ (fun i hi ↦ Or.inl hi) ?_ (fun i hi ↦ by obtain ⟨q, hq, -⟩ := hi; simp at hq)
  · rw [hal, List.sum_nil, Nat.zero_add] at h
    obtain ⟨t, ht', ks', rfl, hk'⟩ := h
    refine ⟨_, ht', ?_⟩
    rw [hcalls] at hk'
    exact hnode ht'.2.1 hw' hcalls
      (fun qs ↦ by
        rw [Main.splice_straight _ hst, hpop]
        simp [Main.spliceS])
      hk'
  · rw [hal]
    refine hKids rd σ _ _ _ ?_ hlow hLk ?_ (regionsOk_of fun kd hkd _ i hi ↦ ?_)
    · exact ⟨rfl, rfl, fun _ ↦ ⟨hka, hkr.trans (h1 rfl).1.symm⟩, trivial⟩
    · intro q hq
      simp only [B1.Kid.lins, ks, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
      exact hLin q hq
    · simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at hkd
      subst hkd
      exact Or.inl (Or.inl hi)
  · intro A hA
    rw [B1.loadAddrs_straight σ _ hst] at hA
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hA
    obtain ⟨i, hi, hr⟩ := hld q hq
    exact ⟨i, hi, Or.inr (Or.inl hr)⟩

/-- **One iteration of a loop with one callee, on the rest of the loop, by trees that pop and are
exact** (`loop_stepKidT`): the callee's tree pops `p1`, the rest's `p2`, nothing after the `last`
iteration, and the iteration's pops `p1 ++ p2`. -/
theorem loop_stepKid {κ : ℕ} {f g : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = true) {blk : List Stmt} (hb : fn.body = blk ++ [.ret []])
    (hpin : Stmt.blockNextOk isComputed pinsInverse fn.body = true)
    (hst : blk.all Main.Stmt.straight = true) (hsz : blk.filterMap Main.Stmt.allocSz = [])
    (haddr : blk.filterMap Main.Stmt.addrS = []) {kargs krets targs : List V} {c0 : V}
    (hcl : blk.filterMap Main.Stmt.callS = [(none, g, kargs, krets), (some c0, f, targs, [])])
    (hpop : blk.filterMap Main.Stmt.popS = [none, none]) {Lin : Layout} {args kA kR tA : List E}
    {p1 p2 : List Pop} {Bt Bp : ℕ} {last : Prop} [Decidable last] (hp2 : last → p2 = [])
    (htail : ¬ last → CompleteAtLR fs cert κ f Lin tA (Returns []) (PopsExact p2) (· ≤ Bt))
    (hkid : CompleteAtDTBR fs cert κ g Lin kA (Returns kR) (PopsExact p1) Bp)
    (hσ : ∀ rd, LowDef κ rd → MemL rd Lin → ∃ σ : Val, fn.params.map σ = args ∧
      (∀ s ∈ blk, SlOk rd σ s) ∧ kargs.map σ = kA ∧ krets.map σ = kR ∧
      (σ c0 ≠ 0 ↔ ¬ last) ∧ targs.map σ = tA ∧
      ∀ q ∈ blk.filterMap B1.Stmt.loadS, ∃ i,
        (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧ RegionL Lin i) :
    CompleteAtLR fs cert κ f Lin args (Returns []) (PopsExact (p1 ++ p2))
      (· ≤ fs f + (if last then fs (tailKey f) else Bt) + Bp) :=
  loop_stepKidT hf hl hb hst hsz haddr hcl hpop
    (fun hv hw hcs hsp hK ↦ popsExact_node2 hf hpin hv hw hcs hsp hK
      (fun h' ↦ absurd h' (by simp)) (fun h' ↦ hp2 (by simpa using h')))
    htail hkid hσ

end
end LeanVM.Guest.B1.LeanPcs
