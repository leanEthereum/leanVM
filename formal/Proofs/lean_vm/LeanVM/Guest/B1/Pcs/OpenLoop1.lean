/-
  LeanVM.Guest.B1.Pcs.OpenLoop1

  `pcs_open`'s loop over the glued weights, complete and placed, from `pcs_glued`'s placed lemma at
  each level.
-/

module

public import LeanVM.Guest.B1.Pcs.OpenLeaves
public import LeanVM.Guest.B1.Pcs.GluedAt
public import LeanVM.Guest.B1.Common.DemandsO
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Exact.Ok
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# `pcs_open`'s second loop

`pcs_open_loop1(xl, last, chain, levels, pt, pt1, acc)` calls `pcs_glued` on level `i`'s record,
shape, place in the closing point and cells of `acc`, at the counter `xl = g^i`, then itself at
`xl · g` unless that is `last`. Its body loads nothing and has no buffer: an iteration computes the
callee's five pointers.

* `openLoop1Pre`, `loop1Val`, `loop1_holds`: the body before its tail call, the honest valuation
  at a counter, on which the body holds whatever its callees are;
* `openLoop1_noWit`, `openLoop1_exactOk`: no function under the loop pops a witness entry, and
  every valid tree of the loop is exact at every node;
* **`openLoop1_complete`**: from `pcs_glued`'s placed lemma at every level before the final one, on
  one layout, the loop from level `i` is complete (`CompleteAtLRDem`, no demand, no returned
  layout) by a tree of the shape `gluedsShp n (c + 1) i`, within the shape's words.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr ptr_add)
open LeanVM.Guest.B1.Whir (FnIs osParams)
open LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## Bodies without a dispatch -/

/-- A statement that is not a dispatch. -/
def notDispatch : Stmt → Bool
  | .dispatch .. => false
  | _ => true

/-- A body without a top-level dispatch asks nothing of a valuation's selectors. -/
theorem dispOk_of_notDispatch {σ : Val} {l : List Stmt} (h : l.all notDispatch = true) :
    ∀ t ∈ l, DispOk σ t := by
  intro t ht
  have ht' := List.all_eq_true.mp h t ht
  cases t with
  | dispatch y fs a r => exact absurd ht' Bool.false_ne_true
  | _ => trivial

/-! ## The body -/

/-- The loop's tail call's words. -/
abbrev loop1TailArgs : List V := [.n 30, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6]

/-- **The loop's body before its tail call.** -/
def openLoop1Pre : List Stmt := openLoop1Body.dropLast.dropLast

theorem openLoop1Body_pre : openLoop1Body =
    openLoop1Pre ++ [.callIf (.n 28) fn_idx% «pcs_open_loop1» loop1TailArgs, .ret []] := rfl

theorem openLoop1Pre_flat : openLoop1Pre.all LeanVM.Core.Stmt.flat = true := rfl

theorem openLoop1Pre_noLoadIte : openLoop1Pre.all noLoadIte = true := rfl

theorem openLoop1Pre_notDispatch : openLoop1Pre.all notDispatch = true := rfl

/-- The one frame the body sets up before its tail call: `pcs_glued`'s. -/
theorem openLoop1Pre_calls (σ : Val) : flatCalls openLoop1Pre σ =
    [⟨fn_idx% «pcs_glued», [.n 16, .n 21, .n 22, .n 23, .n 25], [], true⟩] := rfl

/-- The two frames of the whole body: `pcs_glued`'s, then the tail call's, entered unless its
condition is zero. -/
theorem openLoop1_walkCalls (σ : Val) :
    flatCalls (openLoop1Pre ++ [.callIf (.n 28) fn_idx% «pcs_open_loop1» loop1TailArgs]) σ =
      [⟨fn_idx% «pcs_glued», [.n 16, .n 21, .n 22, .n 23, .n 25], [], true⟩,
        ⟨fn_idx% «pcs_open_loop1», loop1TailArgs, [], decide (σ (.n 28) ≠ 0)⟩] := rfl

theorem openLoop1_isLoop : coreProgram.loop fn_idx% «pcs_open_loop1» = true := by decide +kernel

/-! ## The honest valuation -/

/-- **The loop's honest valuation** at the counter `x`, the last counter `last`, and the pointers
to `chain`, the levels' shapes, `pt`, `pt1` and `acc`: every value is the product or the sum its
atom writes. -/
noncomputable def loop1Val (x last pc pl pp pp1 pa : E) : Val := fun v ↦
  [x, last, pc, pl, pp, pp1, pa,
    word (2 ^ pcsFold0) 0, x * x, x * x * (x * x), x * x * (x * x) * x,
    word (2 ^ pcsFold0) 0 * (x * x * (x * x) * x),
    x * x, x * x * (x * x), x * x * (x * x) * x, x * x * (x * x) * x * (x * x * (x * x) * x),
    pc * (x * x * (x * x) * x * (x * x * (x * x) * x)),
    x * x, x * x * (x * x), x * x * (x * x) * x, x * x * (x * x) * x * (x * x * (x * x) * x),
    pl * (x * x * (x * x) * x * (x * x * (x * x) * x)),
    pp * (word (2 ^ pcsFold0) 0 * (x * x * (x * x) * x)),
    pp1 * (word (2 ^ pcsFold0) 0 * (x * x * (x * x) * x)),
    x * x, pa * (x * x),
    word 2 0, x * word 2 0, x * word 2 0 + last, word 2 0, x * word 2 0].getD v.idx 0

/-- **The body holds at the honest valuation**, whatever its callees are, where the tail call's
condition is a word of `K`. The conjunction is split without unfolding `IsInK`: a `rfl` or a
mismatched limb on the condition's limbs would unfold the field's product. -/
theorem loop1_holds (rd : Reader) (x last pc pl pp pp1 pa : E)
    (hk : IsInK (x * word 2 0 + last)) :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd (loop1Val x last pc pl pp pp1 pa) openLoop1Body False
      (fun r ↦ r = []) := by
  simp only [openLoop1Body, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_nil]
  repeat' with_reducible apply And.intro
  all_goals first | exact hk | rfl | trivial | exact fun _ ↦ trivial

/-- Ten times a counter's exponent, as the body computes it. -/
theorem pow_ten (i : ℕ) :
    gen ^ i * gen ^ i * (gen ^ i * gen ^ i) * gen ^ i *
      (gen ^ i * gen ^ i * (gen ^ i * gen ^ i) * gen ^ i) = gen ^ (10 * i) := by
  ring

/-- The place in the closing point after level `i`'s folds, as the body computes it. -/
theorem pow_fold (i : ℕ) :
    word (2 ^ pcsFold0) 0 * (gen ^ i * gen ^ i * (gen ^ i * gen ^ i) * gen ^ i) =
      gen ^ (pcsFold0 + pcsFold * i) := by
  rw [word_two_pow (by decide), show pcsFold = 5 from rfl]
  ring

/-- **The callee's words at the honest valuation**: level `i`'s record, shape, place in the closing
point and its `1 +`, and cells of `acc`. -/
theorem loop1_args (i : ℕ) (last : E) (chainE levelsE ptE pt1E accE : ℕ) :
    [V.n 16, .n 21, .n 22, .n 23, .n 25].map
        (loop1Val (gen ^ i) last (ptr chainE) (ptr levelsE) (ptr ptE) (ptr pt1E) (ptr accE)) =
      [ptr (chainE + pcsLv * i), ptr (levelsE + pcsLs * i), ptr (ptE + (pcsFold0 + pcsFold * i)),
        ptr (pt1E + (pcsFold0 + pcsFold * i)), ptr (accE + 2 * i)] := by
  show [ptr chainE * _, ptr levelsE * _, ptr ptE * _, ptr pt1E * _, ptr accE * _] = _
  rw [pow_ten, pow_fold, ptr_add, ptr_add, ptr_add, ptr_add, ptr_add,
    show pcsLv = 10 from rfl, show pcsLs = 10 from rfl, ← pow_two, ← pow_mul, Nat.mul_comm i 2]

/-! ## Static facts -/

/-- **No function under the loop pops a witness entry.** -/
theorem openLoop1_noWit : NoWitG fn_idx% «pcs_open_loop1» :=
  ⟨10, idx% «pcs_open_loop1», by decide +kernel, by decide +kernel⟩

/-- **Every valid tree of the loop is exact at every node.** -/
theorem openLoop1_exactOk : ExactOk fn_idx% «pcs_open_loop1» := by
  obtain ⟨fn, hf, -, hb⟩ := openLoop1_body
  have hpin : Stmt.blockNextOk isComputed pinsInverse openLoop1Body = true := by decide +kernel
  have hcs : Stmt.blockCallees openLoop1Body =
      [fn_idx% «pcs_glued», fn_idx% «pcs_open_loop1»] := by decide +kernel
  refine .node hf (fun rd _ _ _ hw hes ↦ exact_of_pinned (hb ▸ hpin) hw hes rd) fun g' hg' hne ↦ ?_
  rw [hb, hcs] at hg'
  rcases List.mem_cons.mp hg' with rfl | hg'
  · exact glued_exactOk
  · exact absurd (List.mem_singleton.mp hg') hne

/-! ## The loop -/

/-- **The tree predicate of an iteration's callees**: `pcs_glued`'s tree has level `i`'s shape, the
rest of the loop's the shape of the `c` levels after it. -/
def Loop1T (n c i : ℕ) (_ : Reader) (t : Tree) : Prop :=
  (t.name = fn_idx% «pcs_glued» ∧ (gluedShp n i).Holds coreProgram t) ∨
    (t.name = fn_idx% «pcs_open_loop1» ∧ (gluedsShp n c (i + 1)).Holds coreProgram t)

/-- A tree of a node's shape is the node's function's. -/
theorem name_of_flatShape {f : FnId} {Ts : List (Tree → Prop)} {t : Tree}
    (h : FlatShape coreProgram f Ts t) : t.name = f := by
  obtain ⟨σ, bufs, ks, rfl, -⟩ := h
  rfl

/-- The loop's callee's words at level `i`. -/
noncomputable abbrev gluedArgs (chainE levelsE ptE pt1E accE i : ℕ) : List E :=
  [ptr (chainE + pcsLv * i), ptr (levelsE + pcsLs * i), ptr (ptE + (pcsFold0 + pcsFold * i)),
    ptr (pt1E + (pcsFold0 + pcsFold * i)), ptr (accE + 2 * i)]

/-- The loop's words at the counter `g^i`. -/
noncomputable abbrev loop1Args (n chainE levelsE ptE pt1E accE i : ℕ) : List E :=
  [gen ^ i, gen ^ (levelCount n - 1), ptr chainE, ptr levelsE, ptr ptE, ptr pt1E, ptr accE]

/-- What the loop returns: nothing, no layout, and it asks nothing of its caller's cells. -/
abbrev Loop1Out : ℕ → List E → Layout → Layout → Prop :=
  fun _ rets Lout Ldem ↦ (rets = [] ∧ Lout = []) ∧ Ldem = []

/-- **One iteration on the rest of the loop**: where `pcs_glued` is placed at level `i` and, unless
level `i` is the last before the final one, the loop is complete from level `i + 1` within `r`
words, the loop is complete from level `i` within its frame, `pcs_glued`'s words and `r`, by a
tree whose callees are `pcs_glued`'s at level `i`'s shape and the rest's. -/
theorem openLoop1_step {n c i a r : ℕ} (hi : i + c + 2 = levelCount n) (h32 : n ≤ 32)
    {Lin : Layout} {chainE levelsE ptE pt1E accE : ℕ}
    (hkid : CompleteAtDTBR Deployed.fs cert 16 fn_idx% «pcs_glued» Lin
      (gluedArgs chainE levelsE ptE pt1E accE i) (Returns []) (PlacedT (gluedShp n i) []) a)
    (hlast : c = 0 → r = Deployed.fs (tailKey fn_idx% «pcs_open_loop1»))
    (htail : 0 < c → CompleteAtLRDem Deployed.fs cert 16 fn_idx% «pcs_open_loop1» (fun _ ↦ Lin)
      (loop1Args n chainE levelsE ptE pt1E accE (i + 1)) Loop1Out
      (fun _ t ↦ (gluedsShp n c (i + 1)).Holds coreProgram t)
      (c * Deployed.fs fn_idx% «pcs_open_loop1» + Deployed.fs (tailKey fn_idx% «pcs_open_loop1»))
      (· ≤ r)) :
    CompleteAtLRDem Deployed.fs cert 16 fn_idx% «pcs_open_loop1» (fun _ ↦ Lin)
      (loop1Args n chainE levelsE ptE pt1E accE i) Loop1Out
      (fun _ t ↦ (gluedsShp n (c + 1) i).Holds coreProgram t)
      ((c + 1) * Deployed.fs fn_idx% «pcs_open_loop1» + Deployed.fs (tailKey fn_idx% «pcs_open_loop1»))
      (· ≤ Deployed.fs fn_idx% «pcs_open_loop1» + a + r) := by
  obtain ⟨fn, hf, hps, hb⟩ := openLoop1_body
  have hL : levelCount n ≤ 6 := by unfold levelCount; omega
  have hbody : fn.body = openLoop1Pre ++
      [.callIf (.n 28) fn_idx% «pcs_open_loop1» loop1TailArgs, .ret []] := by
    rw [hb, openLoop1Body_pre]
  have hB : (c + 1) * Deployed.fs fn_idx% «pcs_open_loop1» +
      Deployed.fs (tailKey fn_idx% «pcs_open_loop1») =
      Deployed.fs fn_idx% «pcs_open_loop1» + if decide (0 < c) = true then
        c * Deployed.fs fn_idx% «pcs_open_loop1» + Deployed.fs (tailKey fn_idx% «pcs_open_loop1»)
      else Deployed.fs (tailKey fn_idx% «pcs_open_loop1») := by
    by_cases h0 : 0 < c
    · rw [ite_eq_left (decide_eq_true h0), Nat.succ_mul]
      omega
    · obtain rfl : c = 0 := by omega
      simp
  have hkd : CompleteAtDem Deployed.fs cert 16 fn_idx% «pcs_glued» (fun _ ↦ Lin)
      (gluedArgs chainE levelsE ptE pt1E accE i) Loop1Out (Loop1T n c i) a :=
    (CompleteAtDem.ofFBT (Lin := fun _ ↦ Lin) (Out := fun _ ↦ Returns [])
      (show CompleteAtFBT Deployed.fs cert 16 fn_idx% «pcs_glued» (fun _ ↦ Lin)
        (gluedArgs chainE levelsE ptE pt1E accE i) (fun _ ↦ Returns [])
        (PlacedT (gluedShp n i) []) a from hkid)).mono (fun rd t ht ↦ by
      have h' := ht.1.1
      rw [gluedShp, Shp.Holds] at h'
      exact Or.inl ⟨name_of_flatShape h', ht.1.1⟩) le_rfl
  rw [hB]
  refine CompleteAtLRDem.monoV (loop_stepDemK (fs := Deployed.fs) (cert := cert) hf openLoop1_isLoop
    16 (fun _ ↦ Lin) (loop1Args n chainE levelsE ptE pt1E accE i) hbody openLoop1Pre_flat
    openLoop1Pre_noLoadIte (fun _ _ ↦ []) (fun _ _ ↦ [])
    (fun _ _ q hq ↦ by simp at hq) (fun _ _ ↦ disj_nil)
    (fun _ ↦ [⟨fn_idx% «pcs_glued», true, fun _ ↦ gluedArgs chainE levelsE ptE pt1E accE i,
      fun _ ↦ Lin, fun _ ↦ Loop1Out 0⟩])
    [a] a (Loop1T n c i) (fun _ ↦ ⟨fun _ _ ↦ hkd, trivial⟩)
    (fun _ ↦ by simp [kidsDBound])
    (decide (0 < c)) (fun _ _ _ _ ↦ loop1Args n chainE levelsE ptE pt1E accE (i + 1))
    (fun _ _ _ _ _ ↦ Lin) Loop1Out (fun _ _ _ _ h ↦ h.1.1)
    (c * Deployed.fs fn_idx% «pcs_open_loop1» + Deployed.fs (tailKey fn_idx% «pcs_open_loop1»)) (· ≤ r)
    (fun h _ _ _ _ ↦ (htail (of_decide_eq_true h)).mono
      (fun rd t ht ↦ by
        have h' := ht
        obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by have := of_decide_eq_true h; omega⟩
        rw [gluedsShp, Shp.Holds] at h'
        exact Or.inr ⟨name_of_flatShape h', ht⟩) fun _ hx ↦ hx)
    (· ≤ Deployed.fs fn_idx% «pcs_open_loop1» + a + r)
    (fun x h1 h2 y hy ↦ by
      by_cases h0 : 0 < c
      · have := h1 (decide_eq_true h0)
        show Deployed.fs fn_idx% «pcs_open_loop1» + y + x ≤ _
        omega
      · have hx := h2 (decide_eq_false h0)
        have := hlast (by omega)
        show Deployed.fs fn_idx% «pcs_open_loop1» + y + x ≤ _
        omega)
    (fun _ _ _ _ _ ↦ []) (fun _ _ _ _ _ ↦ []) Loop1Out (fun _ _ _ _ ↦ True) ?_) ?_
  · -- the iteration
    intro fp fps outs dems rest hlf hld ho hrest
    obtain ⟨p, rfl⟩ : ∃ p, fps = [p] := List.length_eq_one_iff.mp hlf
    obtain ⟨d, rfl⟩ : ∃ d, dems = [d] := List.length_eq_one_iff.mp hld
    obtain ⟨o, rfl⟩ : ∃ o, outs = [o] := List.length_eq_one_iff.mp ho.length
    obtain ⟨⟨ho1, -⟩, rfl⟩ := ho.1 rfl
    have hrest' : decide (0 < c) = true → rest.1 = [] ∧ rest.2 = [] := fun h ↦ by
      obtain ⟨_, ⟨-, h1⟩, h2⟩ := hrest h
      exact ⟨h1, h2⟩
    refine ⟨⟨⟨rfl, ?_⟩, rfl⟩, fun rd _ _ hLin _ _ _ ↦ ⟨?_, fun h ↦ ?_, ⟨fun _ j hj ↦ ?_, trivial⟩,
      fun h j hj ↦ ?_,
      loop1Val (gen ^ i) (gen ^ (levelCount n - 1)) (ptr chainE) (ptr levelsE) (ptr ptE)
        (ptr pt1E) (ptr accE), ?_, dispOk_of_notDispatch openLoop1Pre_notDispatch, ?_, rfl,
      fun q hq ↦ absurd hq List.not_mem_nil, fun j hj ↦ ?_, ?_, ?_, ?_,
      fun q hq ↦ absurd hq List.not_mem_nil, trivial⟩⟩
    · -- nothing returned
      by_cases h : decide (0 < c) = true
      · exact congrArg ([] ++ ·) ((ite_eq_left h).trans (hrest' h).1)
      · exact congrArg ([] ++ ·) (ite_eq_right h)
    · -- the callee's words
      intro q hq
      simp only [atAllD, KidDem.at, Kid.lins, List.flatMap_cons, List.flatMap_nil, Bool.cond_true,
        List.append_nil] at hq
      exact hLin q hq
    · -- the rest's words
      intro q hq
      rw [(hrest' h).2, List.append_nil] at hq
      exact hLin q hq
    · -- the callee reads the caller's words
      obtain ⟨q, hq, hj'⟩ := hj
      simp only [KidDem.at, Bool.cond_true, List.append_nil] at hq
      exact Or.inl (Or.inl ⟨q, hq, hj'⟩)
    · -- the rest reads the caller's words
      rw [(hrest' h).2, List.append_nil] at hj
      exact Or.inl hj
    · -- the parameters
      rw [hps]
      rfl
    · -- the body
      rw [hb]
      refine loop1_holds rd _ _ _ _ _ _ _ ?_
      rw [word_gen]
      exact isInK_add (isInK_mul (gen_pow_isInK _) (by simpa using gen_pow_isInK 1))
        (gen_pow_isInK _)
    · -- no frame run
      obtain ⟨q, hq, -⟩ := hj
      exact absurd hq List.not_mem_nil
    · -- the callee's frame
      rw [openLoop1Pre_calls]
      exact ⟨rfl, rfl, fun _ ↦ ⟨loop1_args i _ chainE levelsE ptE pt1E accE, ho1.symm⟩, trivial⟩
    · -- the tail call is entered unless this is the last level
      show gen ^ i * word 2 0 + gen ^ (levelCount n - 1) ≠ 0 ↔ decide (0 < c) = true
      rw [word_gen, ← pow_succ, decide_eq_true_iff]
      constructor
      · intro hne
        by_contra h0
        obtain rfl : c = 0 := by omega
        rw [show i + 1 = levelCount n - 1 by omega] at hne
        exact hne (e_add_self _)
      · intro h0 heq
        have := gen_pow_inj (a := i + 1) (b := levelCount n - 1) (by omega) (by omega)
          (e_add_eq_zero_iff.mp heq)
        omega
    · -- the tail call's words
      show [gen ^ i * word 2 0, _, _, _, _, _, _] = loop1Args n chainE levelsE ptE pt1E accE (i + 1)
      rw [word_gen, ← pow_succ]
      rfl
  · -- the node's shape
    rintro rd t rets hv ⟨fp, fps, σ, ks, -, rfl, hK⟩
    rw [gluedsShp, Shp.Holds]
    simp only [Shp.HoldsL]
    refine ⟨σ, [], ks, rfl, fun fn' es vs hf' hw ↦ ?_⟩
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    obtain ⟨hKT, -⟩ := hK es vs hw
    have hflat : (openLoop1Pre ++ [Stmt.callIf (.n 28) fn_idx% «pcs_open_loop1»
        loop1TailArgs]).all LeanVM.Core.Stmt.flat = true := rfl
    have hw' : walk σ fn.body = .ret ((openLoop1Pre ++ [Stmt.callIf (.n 28) fn_idx% «pcs_open_loop1»
        loop1TailArgs]).flatMap (flEvs σ)) [] := by
      rw [hbody, show openLoop1Pre ++ [Stmt.callIf (.n 28) fn_idx% «pcs_open_loop1» loop1TailArgs,
        .ret []] = openLoop1Pre ++ [Stmt.callIf (.n 28) fn_idx% «pcs_open_loop1» loop1TailArgs] ++
          [.ret []] by simp]
      exact walk_flat σ [] _ hflat (dispOk_of_notDispatch rfl)
    rw [hw', Out.ret.injEq] at hw
    obtain ⟨rfl, -⟩ := hw
    have hcalls : calls ((openLoop1Pre ++ [Stmt.callIf (.n 28) fn_idx% «pcs_open_loop1»
        loop1TailArgs]).flatMap (flEvs σ)) = _ :=
      ((flat_parts σ _ hflat).2.2.2.1).trans (openLoop1_walkCalls σ)
    -- the two callees' trees, by their names
    have hkv : Tree.KidsValid coreProgram rd σ (calls ((openLoop1Pre ++
        [Stmt.callIf (.n 28) fn_idx% «pcs_open_loop1» loop1TailArgs]).flatMap (flEvs σ))) ks := by
      obtain ⟨fn', hf', -, es, vs, hw'', -, -, hkv⟩ := id hv
      rw [hf, Option.some.injEq] at hf'
      subst hf'
      rw [hw', Out.ret.injEq] at hw''
      rw [← hw''.1] at hkv
      exact hkv
    rw [hcalls] at hkv hKT ⊢
    match ks, hkv, hKT with
    | [k0, k1], hkv, hKT =>
    obtain ⟨m0, -, m1, -, -⟩ := hkv
    obtain ⟨q0, q1, -⟩ := hKT
    refine ⟨by simp, fun h ↦ ?_, fun h ↦ ?_, trivial⟩
    · rcases q0 h with ⟨-, hs⟩ | ⟨hn, -⟩
      · exact hs
      · exact absurd (m0.symm.trans hn)
          (show (fn_idx% «pcs_glued» : FnId) ≠ fn_idx% «pcs_open_loop1» by decide)
    · rcases q1 h with ⟨hn, -⟩ | ⟨-, hs⟩
      · exact absurd (m1.symm.trans hn)
          (show (fn_idx% «pcs_open_loop1» : FnId) ≠ fn_idx% «pcs_glued» by decide)
      · exact hs

/-- **`pcs_open`'s loop over the glued weights is complete, placed, from level `i`**, `c + 1`
levels before the final one left: from `pcs_glued`'s placed lemma at each of them on the layout
`Lin`, by a tree of the shape `gluedsShp n (c + 1) i`, within the shape's words. -/
theorem openLoop1_complete {n : ℕ} (h32 : n ≤ 32) {Lin : Layout}
    {chainE levelsE ptE pt1E accE : ℕ}
    (hkid : ∀ k, k + 1 < levelCount n → PlacedAt cert fn_idx% «pcs_glued» Lin
      (gluedArgs chainE levelsE ptE pt1E accE k) (Returns []) (gluedShp n k) []) :
    ∀ (c i v : ℕ), i + c + 2 = levelCount n →
      (gluedsShp n (c + 1) i).eval true wcertOf Deployed.fs = some v →
      CompleteAtLRDem Deployed.fs cert 16 fn_idx% «pcs_open_loop1» (fun _ ↦ Lin)
        (loop1Args n chainE levelsE ptE pt1E accE i) Loop1Out
        (fun _ t ↦ (gluedsShp n (c + 1) i).Holds coreProgram t)
        ((c + 1) * Deployed.fs fn_idx% «pcs_open_loop1» + Deployed.fs (tailKey fn_idx% «pcs_open_loop1»))
        (· ≤ v) := by
  intro c
  induction c with
  | zero =>
    intro i v hi hv
    rw [gluedsShp] at hv
    obtain ⟨m, hm, hvm⟩ := Shp.eval_node_some hv
    have hvm' := hvm.symm
    subst hvm'
    obtain ⟨a, b, ha, hb, hab⟩ := Shp.evalL_cons_some hm
    subst hab
    obtain ⟨r, z, hr, hz, hrz⟩ := Shp.evalL_cons_some hb
    subst hrz
    rw [Shp.evalL] at hz
    obtain rfl : 0 = z := Option.some.inj hz
    rw [gluedsShp, Shp.eval] at hr
    have hr' : Deployed.fs (tailKey fn_idx% «pcs_open_loop1») = r := Option.some.inj hr
    subst hr'
    obtain ⟨vi, hvi, hki⟩ := hkid i (by omega)
    obtain rfl : vi = a := Option.some.inj (hvi.symm.trans ha)
    refine CompleteAtLRDem.mono (openLoop1_step (n := n) (c := 0) (i := i) hi h32 hki (fun _ ↦ rfl)
      (fun h ↦ absurd h (Nat.lt_irrefl 0))) (fun _ _ h ↦ h) fun x hx ↦ ?_
    refine le_trans hx (le_of_eq ?_)
    simp only [Bool.cond_true, Nat.add_zero, Nat.add_assoc]
  | succ c ih =>
    intro i v hi hv
    rw [gluedsShp] at hv
    obtain ⟨m, hm, hvm⟩ := Shp.eval_node_some hv
    have hvm' := hvm.symm
    subst hvm'
    obtain ⟨a, b, ha, hb, hab⟩ := Shp.evalL_cons_some hm
    subst hab
    obtain ⟨r, z, hr, hz, hrz⟩ := Shp.evalL_cons_some hb
    subst hrz
    rw [Shp.evalL] at hz
    obtain rfl : 0 = z := Option.some.inj hz
    obtain ⟨vi, hvi, hki⟩ := hkid i (by omega)
    obtain rfl : vi = a := Option.some.inj (hvi.symm.trans ha)
    refine CompleteAtLRDem.mono (openLoop1_step (n := n) (c := c + 1) (i := i) hi h32 hki
      (fun h ↦ absurd h (Nat.succ_ne_zero c))
      (fun _ ↦ ih (i + 1) r (by omega) hr)) (fun _ _ h ↦ h) fun x hx ↦ ?_
    refine le_trans hx (le_of_eq ?_)
    simp only [Bool.cond_true, Nat.add_zero, Nat.add_assoc]

end
end LeanVM.Guest.B1.Pcs
