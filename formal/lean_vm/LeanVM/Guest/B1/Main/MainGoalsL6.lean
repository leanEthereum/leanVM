/-
  LeanVM.Guest.B1.Main.MainGoalsL6

  `main`'s children's proofs' loop (`main_loop5`) on the honest run: each child's statement's digest
  read back, its `verify_sub` call, complete placed within its words.
-/

module

public import LeanVM.Guest.B1.Main.MainGoalsL5TBR
public import LeanVM.Guest.B1.Main.Loop5
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop5
import LeanVM.Guest.KernelLit
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.B1.Main.KidsT
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Budget.BoundedR
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.B1.Digest.LoopComplete
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# The children's proofs' loop

`main_loop5` at child `c` (`xc = g^c`) reads child `c`'s statement's digest back from `child_pi·c²`, where
`main_loop4` stored it, checks its proof (`verify_sub`, the fresh claim at `child_fresh·c^24`), then calls itself
on `xc·g` while `xc·g ≠ g^nk`.

* `l6Pre`, `l6Tail`, `l6_body`: its body; `l6σ`: its honest valuation; `l6CallList`, `l6_calls`: its calls;
* `L6From`: its trees from child `c`, `verify_sub`'s satisfying `Pvs c`;
* `l6_stepAtTBR`, `l6_completeAtTBR`, `mainGoalL6TBR`: complete placed within its words (`l6B`), from the counter
  `0` on the honest run (its entries: `L5RPops.lean`'s `l6From_popsS`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.B1.Da (SlOk slEvs_holds exists_of_length_succ limb0_gen_pow_mul)
open LeanVM.Guest.B1 (CompleteAtDTBR CompleteAtLR completeAtLR_tail KidsDTBR kidsBoundL Returns Kid
  regionsOk_of disj_append within_append LowDef)

@[expose] public section

/-! ## The body -/

/-- `main_loop5`'s statements before its tail call. -/
def l6Pre : List Stmt := [
    .atom (.mul (.n (val% «main_loop5» "s0#0")) (.n (val% «main_loop5» "xc")) (.n (val% «main_loop5» "xc"))),
    .atom (.mul (.n (val% «main_loop5» "s1#0")) (.n (val% «main_loop5» "child_pi")) (.n (val% «main_loop5» "s0#0"))),
    .atom (.load (.n (val% «main_loop5» "s1#1")) (.n (val% «main_loop5» "s1#0")) 0),
    .atom (.mul (.n (val% «main_loop5» "s1#2")) (.n (val% «main_loop5» "child_pi")) (.n (val% «main_loop5» "s0#0"))),
    .atom (.load (.n (val% «main_loop5» "s1#3")) (.n (val% «main_loop5» "s1#2")) 1),
    .atom (.mul (.n (val% «main_loop5» "s1#4")) (.n (val% «main_loop5» "xc")) (.n (val% «main_loop5» "xc"))),
    .atom (.mul (.n (val% «main_loop5» "s1#5")) (.n (val% «main_loop5» "s1#4")) (.n (val% «main_loop5» "xc"))),
    .atom (.mul (.n (val% «main_loop5» "s1#6")) (.n (val% «main_loop5» "s1#5")) (.n (val% «main_loop5» "s1#5"))),
    .atom (.mul (.n (val% «main_loop5» "s1#7")) (.n (val% «main_loop5» "s1#6")) (.n (val% «main_loop5» "s1#6"))),
    .atom (.mul (.n (val% «main_loop5» "s1#8")) (.n (val% «main_loop5» "s1#7")) (.n (val% «main_loop5» "s1#7"))),
    .atom (.mul (.n (val% «main_loop5» "s1#9")) (.n (val% «main_loop5» "child_fresh")) (.n (val% «main_loop5» "s1#8"))),
    .call fn_idx% «verify_sub» [.n (val% «main_loop5» "s1#1"), .n (val% «main_loop5» "s1#3"),
      .n (val% «main_loop5» "iv_0"), .n (val% «main_loop5» "iv_1"), .n (val% «main_loop5» "g_squares"),
      .n (val% «main_loop5» "s1#9")] [],
    .atom (.const (.n (val% «main_loop5» "s3#0")) (word 2 0)),
    .atom (.mul (.n (val% «main_loop5» "s3#1")) (.n (val% «main_loop5» "xc")) (.n (val% «main_loop5» "s3#0"))),
    .atom (.add (.n (val% «main_loop5» "s3#2")) (.n (val% «main_loop5» "s3#1")) (.n (val% «main_loop5» "#0[1]"))),
    .atom (.const (.n (val% «main_loop5» "s3#3")) (word 2 0)),
    .atom (.mul (.n (val% «main_loop5» "s3#4")) (.n (val% «main_loop5» "xc")) (.n (val% «main_loop5» "s3#3")))]

/-- The arguments of `main_loop5`'s tail call. -/
def l6TailArgs : List V :=
  [.n (val% «main_loop5» "s3#4"), .n (val% «main_loop5» "#0[1]"), .n (val% «main_loop5» "child_pi"),
    .n (val% «main_loop5» "iv_0"), .n (val% «main_loop5» "iv_1"), .n (val% «main_loop5» "g_squares"),
    .n (val% «main_loop5» "child_fresh")]

/-- `main_loop5`'s tail call. -/
def l6Tail : Stmt := .callIf (.n (val% «main_loop5» "s3#2")) fn_idx% «main_loop5» l6TailArgs

kernel_rfl l6_body :
    Fn.body (coreProgram.getD idx% «main_loop5» default) = l6Pre ++ [l6Tail, .ret []]

theorem l6_params : (coreProgram.getD idx% «main_loop5» default).params = (List.range 7).map V.n := by
  decide +kernel

theorem l6Pre_straight : (l6Pre ++ [l6Tail]).all Main.Stmt.straight = true := by decide

theorem find_l6 : coreProgram.find? fn_idx% «main_loop5» = some (coreProgram.getD idx% «main_loop5» default) :=
  l6_idx

theorem l6_loop : coreProgram.loop fn_idx% «main_loop5» = true := by
  rw [Program.loop_of_find? find_l6, Fn.loop, l6_body, Program.id_of_find? find_l6]
  simp [l6Tail]

theorem l6_walk (σ : Val) :
    walk σ (coreProgram.getD idx% «main_loop5» default).body =
      .ret ((l6Pre ++ [l6Tail]).flatMap (Main.slEvs σ)) [] := by
  have h := Main.walk_straight σ [] (l6Pre ++ [l6Tail]) l6Pre_straight
  rw [l6_body]
  simpa using h

/-! ## The calls -/

/-- `main_loop5`'s events at `σ`. -/
noncomputable def l6Evs (σ : Val) : List Ev := (l6Pre ++ [l6Tail]).flatMap (Main.slEvs σ)

/-- **`main_loop5`'s calls at `σ`**: `verify_sub`, then the tail call (taken when its guard is nonzero). -/
noncomputable def l6CallList (σ : Val) : List Call :=
  [⟨fn_idx% «verify_sub», [.n (val% «main_loop5» "s1#1"), .n (val% «main_loop5» "s1#3"),
      .n (val% «main_loop5» "iv_0"), .n (val% «main_loop5» "iv_1"), .n (val% «main_loop5» "g_squares"),
      .n (val% «main_loop5» "s1#9")], [], true⟩,
    ⟨fn_idx% «main_loop5», l6TailArgs, [], decide (σ (.n (val% «main_loop5» "s3#2")) ≠ 0)⟩]

theorem l6_calls (σ : Val) : calls (l6Evs σ) = l6CallList σ := by
  obtain ⟨-, -, -, hpc⟩ := Main.straight_parts σ _ l6Pre_straight
  rw [l6Evs, hpc, show (l6Pre ++ [l6Tail]).filterMap Main.Stmt.callS =
    [(none, fn_idx% «verify_sub», [.n (val% «main_loop5» "s1#1"), .n (val% «main_loop5» "s1#3"),
        .n (val% «main_loop5» "iv_0"), .n (val% «main_loop5» "iv_1"), .n (val% «main_loop5» "g_squares"),
        .n (val% «main_loop5» "s1#9")], []),
      (some (.n (val% «main_loop5» "s3#2")), fn_idx% «main_loop5», l6TailArgs, [])] from rfl]
  rfl

/-- The predicates on `main_loop5`'s calls' trees: `Pv` on `verify_sub`'s, `Tt` on the tail call's. -/
def l6Ts (Pv Tt : Tree → Prop) : List (Tree → Prop) := [Pv, Tt]

/-- **A `main_loop5` node**: its walk's calls `l6CallList σ`, its children satisfying `l6Ts Pv Tt`. -/
def L6Node (Pv Tt : Tree → Prop) (t : Tree) : Prop :=
  ∃ σ bufs ks, t = .node fn_idx% «main_loop5» σ bufs ks ∧ calls (l6Evs σ) = l6CallList σ ∧
    KidsT (l6CallList σ) (l6Ts Pv Tt) ks

/-- **The `m` iterations from child `c`**: each a `main_loop5` node, `verify_sub`'s tree satisfying `Pvs c` and its
tail call's the next iteration's. -/
def L6From (Pvs : ℕ → Tree → Prop) : ℕ → ℕ → Tree → Prop
  | 0, _, _ => False
  | m + 1, c, t => ∃ σ bufs ks, t = .node fn_idx% «main_loop5» σ bufs ks ∧ calls (l6Evs σ) = l6CallList σ ∧
      KidsT (l6CallList σ) (l6Ts (Pvs c) (L6From Pvs m (c + 1))) ks

/-! ## The honest values -/

/-- **`main_loop5`'s honest values**, its arguments `args` and the statement's digest's halves `p0`, `p1` read back. -/
noncomputable def l6Vals (args : List E) (p0 p1 : E) : List E :=
  let x := args.getD 0 0
  let x2 := x * x
  let x3 := x2 * x
  let x6 := x3 * x3
  let x12 := x6 * x6
  let x24 := x12 * x12
  args ++ [x2, args.getD 2 0 * x2, p0, args.getD 2 0 * x2, p1, x2, x3, x6, x12, x24, args.getD 6 0 * x24,
    word 2 0, x * word 2 0, x * word 2 0 + args.getD 1 0, word 2 0, x * word 2 0]

/-- `main_loop5`'s honest valuation. -/
noncomputable def l6σ (args : List E) (p0 p1 : E) : Val := B1.Val.ofArgs (l6Vals args p0 p1)

section Honest

variable {rd : Reader} {c nk : ℕ} {cpi s0 s1 gsq cfresh p0 p1 : E}

theorem l6_x24 (c : ℕ) :
    gen ^ c * gen ^ c * gen ^ c * (gen ^ c * gen ^ c * gen ^ c) *
        (gen ^ c * gen ^ c * gen ^ c * (gen ^ c * gen ^ c * gen ^ c)) *
      (gen ^ c * gen ^ c * gen ^ c * (gen ^ c * gen ^ c * gen ^ c) *
        (gen ^ c * gen ^ c * gen ^ c * (gen ^ c * gen ^ c * gen ^ c))) = gen ^ (24 * c) := by
  rw [mul_comm 24 c, pow_mul]; ring

set_option maxRecDepth 4000 in
/-- **`main_loop5`'s block holds at its honest values**, the statement's digest's halves read back. -/
theorem l6_holds (h0 : LoadHolds rd (cpi * (gen ^ c * gen ^ c)) 0 p0)
    (h1 : LoadHolds rd (cpi * (gen ^ c * gen ^ c)) 1 p1) :
    ∀ e ∈ l6Evs (l6σ [gen ^ c, gen ^ nk, cpi, s0, s1, gsq, cfresh] p0 p1),
      e.Holds rd (l6σ [gen ^ c, gen ^ nk, cpi, s0, s1, gsq, cfresh] p0 p1) := by
  refine slEvs_holds fun st hs ↦ ?_
  simp only [l6Pre, l6Tail, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals try first | rfl | trivial
  show IsInK (gen ^ c * word 2 0 + gen ^ nk)
  rw [word_gen, ← pow_succ]
  exact Digest.gen_pow_add_isInK _ _

/-- The fresh claim's pointer `child_fresh·c^24`. -/
theorem l6_fresh : l6σ [gen ^ c, gen ^ nk, cpi, s0, s1, gsq, cfresh] p0 p1 (.n (val% «main_loop5» "s1#9")) =
    cfresh * gen ^ (24 * c) := by
  show cfresh * (gen ^ c * gen ^ c * gen ^ c * (gen ^ c * gen ^ c * gen ^ c) *
        (gen ^ c * gen ^ c * gen ^ c * (gen ^ c * gen ^ c * gen ^ c)) *
      (gen ^ c * gen ^ c * gen ^ c * (gen ^ c * gen ^ c * gen ^ c) *
        (gen ^ c * gen ^ c * gen ^ c * (gen ^ c * gen ^ c * gen ^ c)))) = _
  rw [l6_x24]

theorem l6_s1 (args : List E) (p0 p1 : E) (h : args.length = 7) :
    ∀ i < 7, l6σ args p0 p1 (.n i) = args.getD i 0 := fun i hi ↦ by
  show (l6Vals args p0 p1).getD i 0 = _
  rw [l6Vals, List.getD_append _ _ _ _ (by rw [h]; exact hi)]

end Honest

/-! ## One iteration, then the loop -/

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-- **One child of `main_loop5` within its bound, placed, its tree exposed**: its statement's digest's halves read
back from `child_pi`, `verify_sub` within `Bv`, the tail call within `Bt`, their trees satisfying predicates of the
memory. -/
theorem l6_stepAtTBR {Bt Bv : ℕ} {Lin : Layout} {Pi nk c : ℕ} {s0 s1 gsq cfresh p0 p1 : E}
    {Pv Tt : Reader → Tree → Prop} (hnk : nk < 2 ^ 34) (hc : c + 1 ≤ nk)
    (hmem : ∀ rd, MemL rd Lin → LoadHolds rd (gen ^ Pi) (2 * c) p0 ∧ LoadHolds rd (gen ^ Pi) (2 * c + 1) p1)
    (hreg : RegionL Lin (Pi + 2 * c) ∧ RegionL Lin (Pi + 2 * c + 1))
    (htail : c + 1 < nk → CompleteAtLR fs cert 23 fn_idx% «main_loop5» Lin
      [gen ^ (c + 1), gen ^ nk, gen ^ Pi, s0, s1, gsq, cfresh] (Returns []) Tt (· ≤ Bt))
    (hVT : CompleteAtDTBR fs cert 20 fn_idx% «verify_sub» Lin
      [p0, p1, s0, s1, gsq, cfresh * gen ^ (24 * c)] (Returns []) Pv Bv) :
    CompleteAtLR fs cert 23 fn_idx% «main_loop5» Lin [gen ^ c, gen ^ nk, gen ^ Pi, s0, s1, gsq, cfresh]
      (Returns []) (fun rd => L6Node (Pv rd) (Tt rd))
      (· ≤ fs fn_idx% «main_loop5» + (if c + 1 < nk then Bt else fs (tailKey fn_idx% «main_loop5»)) + Bv) := by
  -- the rest of the loop
  obtain ⟨Bt', hRest⟩ := completeAtLR_tail (fs := fs) (cert := cert) (g := fn_idx% «main_loop5»)
    (last := c + 1 = nk) fun h => htail (by omega)
  refine ⟨fs fn_idx% «main_loop5» + Bt', fun fp cur hcur => ?_⟩
  -- the callee
  let ks : List Kid := [⟨fn_idx% «verify_sub», true, [p0, p1, s0, s1, gsq, cfresh * gen ^ (24 * c)], Lin,
    Returns []⟩]
  have hokB : KidsDTBR fs cert 23 ks (fun rd => [Pv rd]) [Bv] := ⟨fun _ => hVT.lowMono (by norm_num), trivial⟩
  obtain ⟨Nk, Lk, outs, hNB, hoo, hW, hD, -, hKids⟩ :=
    B1.kidsFromInT_of_kidsDTBR (fs := fs) (cert := cert) 23 ks (fun rd => [Pv rd]) [Bv] hokB cur
  have hNB' : Nk ≤ Bv := by
    refine hNB.trans ?_
    simp [ks, kidsBoundL]
  obtain ⟨o1, t1, rfl, hl1⟩ := exists_of_length_succ hoo.length
  obtain rfl := List.eq_nil_of_length_eq_zero hl1
  obtain ⟨h1, -⟩ := hoo
  obtain ⟨nt, Lt, hlt, hBdt, hWt, hDt, hRt⟩ :=
    hRest (fp + fs fn_idx% «main_loop5») (cur + Nk) (by omega)
  -- the layout
  refine ⟨Nk + nt, Lk ++ Lt, [], [], ?_, ⟨rfl, rfl⟩, ?_,
    by rw [List.nil_append]; exact disj_append hD hDt hW hWt le_rfl, fun rd hlow hm => ?_⟩
  · show _ ≤ _
    by_cases hlast : c + 1 = nk
    · obtain ⟨rfl, rfl⟩ := hlt hlast
      simp only [show ¬ c + 1 < nk by omega, ↓reduceIte]
      omega
    · have := hBdt hlast
      simp only [show c + 1 < nk by omega, ↓reduceIte]
      omega
  · rw [List.nil_append, within_append]
    exact ⟨hW.mono le_rfl (by omega), hWt.mono (by omega) (by omega)⟩
  simp only [List.nil_append] at hm
  obtain ⟨hm1, hLin⟩ := Main.memL_append.mp hm
  obtain ⟨hLk, hmt⟩ := Main.memL_append.mp hm1
  have ht := hRt rd hlow (Main.memL_append.mpr ⟨hmt, hLin⟩)
  obtain ⟨hp0, hp1⟩ := hmem rd hLin
  have hq0 : LoadHolds rd (gen ^ Pi * (gen ^ c * gen ^ c)) 0 p0 := by
    rw [gen_sq', loadHolds_mul_gen_pow, Nat.add_zero]; exact hp0
  have hq1 : LoadHolds rd (gen ^ Pi * (gen ^ c * gen ^ c)) 1 p1 := by
    rw [gen_sq', loadHolds_mul_gen_pow]; exact hp1
  set args : List E := [gen ^ c, gen ^ nk, gen ^ Pi, s0, s1, gsq, cfresh] with hargs
  set σ := l6σ args p0 p1 with hσ
  have pr : ∀ i < 7, σ (.n i) = args.getD i 0 := l6_s1 args p0 p1 rfl
  have hw' := l6_walk σ
  obtain ⟨hpd, hpa, hpad, hpc⟩ := Main.straight_parts σ _ l6Pre_straight
  have hal : allocs σ ((l6Pre ++ [l6Tail]).flatMap (Main.slEvs σ)) = [] := by
    rw [hpa, show (l6Pre ++ [l6Tail]).filterMap Main.Stmt.allocSz = [] from rfl]; rfl
  have hguard : σ (.n (val% «main_loop5» "s3#2")) = gen ^ (c + 1) + gen ^ nk := by
    show gen ^ c * word 2 0 + gen ^ nk = _
    rw [word_gen, pow_succ]
  have hnext : σ (.n (val% «main_loop5» "s3#4")) = gen ^ (c + 1) := by
    show gen ^ c * word 2 0 = _
    rw [word_gen, pow_succ]
  have h59 : decide (σ (.n (val% «main_loop5» "s3#2")) ≠ 0) = decide (c + 1 ≠ nk) := by
    rw [hguard]
    refine decide_eq_decide.mpr ⟨fun h he => h (by rw [he]; exact e_add_eq_zero_iff.mpr rfl),
      fun h he => h ?_⟩
    exact Digest.gen_pow_inj' (by omega) (by omega) (e_add_eq_zero_iff.mp he)
  have hcalls : calls ((l6Pre ++ [l6Tail]).flatMap (Main.slEvs σ)) =
      [⟨fn_idx% «verify_sub», [.n (val% «main_loop5» "s1#1"), .n (val% «main_loop5» "s1#3"),
        .n (val% «main_loop5» "iv_0"), .n (val% «main_loop5» "iv_1"), .n (val% «main_loop5» "g_squares"),
        .n (val% «main_loop5» "s1#9")], [], true⟩] ++
      [⟨fn_idx% «main_loop5», l6TailArgs, [], decide (c + 1 ≠ nk)⟩] := by
    rw [← h59]; exact l6_calls σ
  have hparams : (coreProgram.getD idx% «main_loop5» default).params.map σ = args := by
    rw [l6_params]; rfl
  have h := relAtInWT_of_walk_loop (P := coreProgram) (Tt := Tt rd) (Ts := [Pv rd])
    (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    (R := RegionL Lin) (D := RegionL []) (Rt := RegionL Lin) (Dt := RegionL []) (fp := fp)
    (c := cur) (Bt := Bt') (m := nt) (N := Nk) (args := args)
    (Dk := fun i => (fun _ => False) i ∨ B1.outRegion ks [o1] i)
    coreProgram_wf find_l6 l6_loop hparams hw' rfl (l6_holds hq0 hq1) hcalls
    (by
      rw [hal, List.sum_nil, Nat.add_zero]
      by_cases hlast : c + 1 = nk
      · simpa [hlast] using ht
      · simp only [ne_eq, hlast, not_false_eq_true, decide_true, ↓reduceIte] at ht ⊢
        rw [show l6TailArgs.map σ = [σ (.n (val% «main_loop5» "s3#4")), σ (.n (val% «main_loop5» "#0[1]")),
          σ (.n (val% «main_loop5» "child_pi")), σ (.n (val% «main_loop5» "iv_0")),
          σ (.n (val% «main_loop5» "iv_1")), σ (.n (val% «main_loop5» "g_squares")),
          σ (.n (val% «main_loop5» "child_fresh"))] from rfl,
          hnext, pr 1 (by omega), pr 2 (by omega), pr 3 (by omega), pr 4 (by omega), pr 5 (by omega),
          pr 6 (by omega)]
        exact ht)
    (by rw [hal, hpd, show (l6Pre ++ [l6Tail]).filterMap Main.Stmt.allocSz = [] from rfl]; rfl)
    (fun q hq => by
      rw [hpad, show (l6Pre ++ [l6Tail]).filterMap Main.Stmt.addrS = [] from rfl] at hq
      simp at hq)
    rfl ?_ (fun i hi => Or.inl hi) ?_ (fun i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq)
  · rw [hal, List.sum_nil, Nat.zero_add] at h
    obtain ⟨t, ht, ks', rfl, hk'⟩ := h
    refine ⟨_, ht, σ, _, ks', rfl, l6_calls σ, ?_⟩
    rw [← l6_calls σ]
    exact hk'
  · rw [hal]
    refine hKids rd σ _ _ _ ?_ hlow hLk ?_ (regionsOk_of fun kd hkd _ i hi => ?_)
    · refine ⟨rfl, rfl, fun _ => ⟨?_, ?_⟩, trivial⟩
      · show [σ (.n (val% «main_loop5» "s1#1")), σ (.n (val% «main_loop5» "s1#3")), σ (.n (val% «main_loop5» "iv_0")),
          σ (.n (val% «main_loop5» "iv_1")), σ (.n (val% «main_loop5» "g_squares")),
          σ (.n (val% «main_loop5» "s1#9"))] = _
        rw [show σ (.n (val% «main_loop5» "s1#9")) = cfresh * gen ^ (24 * c) from l6_fresh]
        rfl
      · rw [(h1 rfl).1]; rfl
    · intro q hq
      simp only [B1.Kid.lins, ks, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
      exact hLin q hq
    · simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at hkd
      subst hkd
      exact Or.inl (Or.inl hi)
  · intro A hA
    rw [B1.loadAddrs_straight σ _ l6Pre_straight,
      show (l6Pre ++ [l6Tail]).filterMap B1.Stmt.loadS =
        [(.n (val% «main_loop5» "s1#0"), 0), (.n (val% «main_loop5» "s1#2"), 1)] from rfl] at hA
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hA
    rw [hal]
    have hsq : ∀ e, (gen ^ Pi * (gen ^ c * gen ^ c)).limb 0 * addressOfIndex e =
        addressOfIndex (Pi + 2 * c + e) := fun e => by rw [gen_sq', ← pow_add, limb0_gen_pow_mul]
    rcases hA with rfl | rfl
    · exact ⟨Pi + 2 * c + 0, hsq 0, Or.inr (Or.inl hreg.1)⟩
    · exact ⟨Pi + 2 * c + 1, hsq 1, Or.inr (Or.inl hreg.2)⟩

/-- **`main_loop5` is complete within its chain's words, placed, its trees exposed**: each child's statement's digest
read back, its `verify_sub` within its bound. -/
theorem l6_completeAtTBR {Bv : ℕ → ℕ} {Lin : Layout} {Pi nk : ℕ} {s0 s1 gsq cfresh : E} {p : ℕ → E × E}
    {Pvs : Reader → ℕ → Tree → Prop} (hnk : nk < 2 ^ 34)
    (hmem : ∀ c < nk, ∀ rd, MemL rd Lin →
      LoadHolds rd (gen ^ Pi) (2 * c) (p c).1 ∧ LoadHolds rd (gen ^ Pi) (2 * c + 1) (p c).2)
    (hreg : ∀ c < nk, RegionL Lin (Pi + 2 * c) ∧ RegionL Lin (Pi + 2 * c + 1))
    (hVT : ∀ c < nk, CompleteAtDTBR fs cert 20 fn_idx% «verify_sub» Lin
      [(p c).1, (p c).2, s0, s1, gsq, cfresh * gen ^ (24 * c)] (Returns []) (fun rd => Pvs rd c) (Bv c)) :
    ∀ c < nk, CompleteAtDTBR fs cert 23 fn_idx% «main_loop5» Lin [gen ^ c, gen ^ nk, gen ^ Pi, s0, s1, gsq, cfresh]
      (Returns []) (fun rd => L6From (Pvs rd) (nk - c) c)
      (loopChainB fs fn_idx% «main_loop5» Bv (nk - c - 1) c) := by
  have key : ∀ t c, c + 1 + t = nk → CompleteAtLR fs cert 23 fn_idx% «main_loop5» Lin
      [gen ^ c, gen ^ nk, gen ^ Pi, s0, s1, gsq, cfresh] (Returns []) (fun rd => L6From (Pvs rd) (t + 1) c)
      (· ≤ loopChainB fs fn_idx% «main_loop5» Bv t c) := by
    intro t
    induction t with
    | zero =>
      intro c hc
      refine (l6_stepAtTBR fs cert (Bt := 0) (Tt := fun _ _ => False) hnk (by omega) (hmem c (by omega))
        (hreg c (by omega)) (fun h => absurd h (by omega)) (hVT c (by omega))).mono
        (fun x hx => le_of_le_of_eq hx ?_) fun _ _ ht => ht
      simp only [loopChainB, show ¬ c + 1 < nk by omega, ↓reduceIte]
    | succ t ih =>
      intro c hc
      refine (l6_stepAtTBR fs cert hnk (by omega) (hmem c (by omega)) (hreg c (by omega))
        (fun _ => ih (c + 1) (by omega)) (hVT c (by omega))).mono (fun x hx => le_of_le_of_eq hx ?_)
        fun _ _ ht => ht
      simp only [loopChainB, show c + 1 < nk by omega, ↓reduceIte]
  intro c hc
  rw [show nk - c = nk - c - 1 + 1 by omega]
  exact (key (nk - c - 1) c (by omega)).toDTBR

/-- **The honest children's proofs' loop's words bound**: `loopChainB` over the `nc` children, child `c`'s
iteration within its frame and `verify_sub`'s bound `Bv c`. -/
def l6B (Bv : ℕ → ℕ) (w : NodeWitness) : ℕ :=
  loopChainB fs fn_idx% «main_loop5» Bv (w.children.length - 1) 0

/-- **`main`'s honest children's proofs' loop is complete within `l6B`, its trees exposed**: from the counter `0`,
each child's `verify_sub` by a tree satisfying predicates of the memory. -/
theorem mainGoalL6TBR {Bv : ℕ → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    {bytecode : List K} {Pvs : Reader → ℕ → Tree → Prop} (hbl : bytecode.length = 2 ^ bytecodeVars)
    (hrel : NodeRelation bytecode iv s w) (hl : GuestLimits s w)
    (hV : VerifySubGoalsTBR fs cert fp iv s w Pvs Bv) : (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop5» (hLmain fs fp iv s w)
      ((hm fs fp iv s w).l6Args 1) (Returns []) (fun rd => L6From (Pvs rd) w.children.length 0) (l6B fs Bv w) := by
  intro hnc
  have hnc16 := hl.children_le_sixteen
  have h := l6_completeAtTBR fs cert (Bv := Bv) (Lin := hLmain fs fp iv s w) (Pi := hP fs fp iv s w 4)
    (nk := w.children.length) (p := fun c => (hKid s w c).pi (digestHalves iv).1 (digestHalves iv).2)
    (Pvs := Pvs) (by omega)
    (fun c hc rd hm => by
      obtain ⟨-, -, -, -, hpi0, hpi1, -⟩ := (kidOk (fs := fs) hbl hrel hl hc).mem rd hm
      exact ⟨hpi0, hpi1⟩)
    (fun c hc => by
      obtain ⟨-, -, -, -, rPi0, rPi1⟩ := (kidOk (fs := fs) (fp := fp) hbl hrel hl hc).reg
      exact ⟨rPi0, rPi1⟩)
    (fun c hc => by rw [hKid_pi iv (s := s) hc]; exact hV c hc) 0
    (by have : w.children.length ≠ 0 := hnc; omega)
  rw [pow_zero, Nat.sub_zero] at h
  exact h

end
end LeanVM.Guest.B1.Main
