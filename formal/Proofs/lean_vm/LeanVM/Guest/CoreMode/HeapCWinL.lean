/-
  LeanVM.Guest.CoreMode.HeapCWinL

  The heap check of a long loop helper in windows: the pass over consecutive slices of its body
  without the tail, each from a stated state to a stated state, assembled into `heapOkC`.
-/

module

public import LeanVM.Guest.CoreMode.HeapCWin
public import LeanVM.Guest.Memory.StaticRun

/-!
# The heap check of a loop helper in windows

A loop helper's check (`loopC`) is the pass over its body without the tail (`loopBody`, which `loopShape`
asks to have no `ret`), then its tail call and the guarantees at its `ret []`. For a long body that one
evaluation runs past the build's memory cap. The pass is linear (`chkC_append`), so the body splits at cut
points `a₀ = 0 < a₁ < … < aₙ = N`, with the states `Sᵢ` the pass reaches there stated as literals: each window
(`winOk`) decides that the statements `aᵢ` to `aᵢ₊₁ - 1` have no `ret` (nested ones included), name no ghost
value, and take the pass from `Sᵢ` to `Sᵢ₊₁`. The head (`headOk`) decides the rest of `heapOkC1` for a loop
helper: the parameters, the shape of the tail, the entry state `S₀`; the tail (`tailOkW`), the tail call and the
guarantees at `ret []` from `Sₙ`. `heapOkC_of_wins` assembles them.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory
open LeanVM.Guest.Exec (Trie PowTree natSeq)
open LeanVM.Guest.Memory (loopBody loopShape_of)

@[expose] public section

/-! ## No `ret`, by the recursors -/

/-- No `ret` in a statement, by the recursor (`Memory.Stmt.noRet`, in the form the kernel reduces fast). -/
noncomputable def nrS : Stmt → Bool :=
  Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ a b ↦ a && b) true (fun _ _ a b ↦ a && b)

/-- No `ret` in a block, by the recursor. -/
noncomputable def nrL : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ a b ↦ a && b) true (fun _ _ a b ↦ a && b)

/-- No `ret` in arms, by the recursor. -/
noncomputable def nrA : List (List Stmt) → Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ a b ↦ a && b) true (fun _ _ a b ↦ a && b)

theorem nrL_eq (ss : List Stmt) : nrL ss = Memory.Stmt.noRetListS ss :=
  Stmt.rec_1 (motive_1 := fun s ↦ nrS s = Memory.Stmt.noRet s) (motive_2 := fun ss ↦ nrL ss = Memory.Stmt.noRetListS ss)
    (motive_3 := fun as ↦ nrA as = Memory.Stmt.noRetArms as)
    (fun _ ↦ by simp [nrS, Memory.Stmt.noRet])
    (fun _ _ _ hz hn ↦ by
      show (nrL _ && nrL _) = _
      rw [hz, hn]; simp [Memory.Stmt.noRet])
    (fun _ _ ha ↦ by
      show (nrA _) = _
      rw [ha]; simp [Memory.Stmt.noRet])
    (fun _ _ _ ↦ by simp [nrS, Memory.Stmt.noRet]) (fun _ _ _ ↦ by simp [nrS, Memory.Stmt.noRet])
    (fun _ _ _ _ ↦ by simp [nrS, Memory.Stmt.noRet]) (fun _ ↦ by simp [nrS, Memory.Stmt.noRet])
    (by simp [nrL, Memory.Stmt.noRetListS])
    (fun _ _ hs hl ↦ by
      show (nrS _ && nrL _) = _
      rw [hs, hl]; simp [Memory.Stmt.noRetListS])
    (by simp [nrA, Memory.Stmt.noRetArms])
    (fun _ _ hs hl ↦ by
      show (nrL _ && nrA _) = _
      rw [hs, hl]; simp [Memory.Stmt.noRetArms]) ss

theorem noRetListS_append : ∀ (a b : List Stmt),
    Memory.Stmt.noRetListS (a ++ b) = (Memory.Stmt.noRetListS a && Memory.Stmt.noRetListS b)
  | [], _ => by simp [Memory.Stmt.noRetListS]
  | s :: a, b => by simp only [List.cons_append, Memory.Stmt.noRetListS, noRetListS_append a b, Bool.and_assoc]

theorem endsRet_of_noRet : ∀ (ss : List Stmt), Memory.Stmt.noRetListS ss = true → endsRet ss = false
  | [], _ => rfl
  | s :: ss, h => by
    simp only [Memory.Stmt.noRetListS, Bool.and_eq_true] at h
    cases s with
    | ret _ => simp [Memory.Stmt.noRet] at h
    | atom _ => exact endsRet_of_noRet ss h.2
    | ite _ _ _ => exact endsRet_of_noRet ss h.2
    | match_ _ _ => exact endsRet_of_noRet ss h.2
    | call _ _ _ => exact endsRet_of_noRet ss h.2
    | callIf _ _ _ => exact endsRet_of_noRet ss h.2
    | dispatch _ _ _ _ => exact endsRet_of_noRet ss h.2

/-! ## Windows -/

/-- **A window of a loop body**: the statements `ss` have no `ret` and name no ghost value (by the recursors),
and the pass over them goes from `st` to `st'`. -/
noncomputable def winOk (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (ss : List Stmt)
    (st st' : CSt) : Bool :=
  nrL ss && ngL ss && withCx pows sigOf f H fun X ↦ decide (chkC X ss st = some st')

theorem winOk_spec {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {ss : List Stmt} {st st' : CSt}
    (h : winOk pows sigOf f H ss st st' = true) :
    Memory.Stmt.noRetListS ss = true ∧ noGhostL ss = true ∧ chkC (cxOf pows sigOf f H) ss st = some st' := by
  simp only [winOk, withCx_eq, Bool.and_eq_true, decide_eq_true_eq, nrL_eq, ngL_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **Consecutive windows** of the block `L`: the cut points and the states there, each window the
statements from one cut point to the next. -/
def winsOk (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (L : List Stmt) :
    List (ℕ × CSt) → Prop
  | (a, S) :: (b, S') :: l => winOk pows sigOf f H ((L.drop a).take (b - a)) S S' = true ∧ a ≤ b ∧
      winsOk pows sigOf f H L ((b, S') :: l)
  | _ => True

/-- **Windows chained**: from the first cut point to the last, the pass goes from the first state to the last,
and the statements between have no `ret` and name no ghost value. -/
theorem winsOk_chain {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {L : List Stmt} :
    ∀ (l : List (ℕ × CSt)) (a : ℕ) (S : CSt), winsOk pows sigOf f H L ((a, S) :: l) →
      chkC (cxOf pows sigOf f H) (L.drop a) S =
          chkC (cxOf pows sigOf f H) (L.drop (lastW l (a, S)).1) (lastW l (a, S)).2 ∧
        Memory.Stmt.noRetListS ((L.drop a).take ((lastW l (a, S)).1 - a)) = true ∧
        noGhostL ((L.drop a).take ((lastW l (a, S)).1 - a)) = true ∧ a ≤ (lastW l (a, S)).1
  | [], a, S, _ => by simp [lastW, Memory.Stmt.noRetListS, noGhostL, Stmt.usesList, Stmt.tmpsList]
  | (b, S') :: l, a, S, h => by
    obtain ⟨hw, hab, hr⟩ := h
    obtain ⟨hc, hn, hg, hb⟩ := winsOk_chain l b S' hr
    obtain ⟨hwn, hwg, hwc⟩ := winOk_spec hw
    simp only [lastW] at hc hn hg hb ⊢
    have hsplit : L.drop a = (L.drop a).take (b - a) ++ L.drop b := by
      conv_lhs => rw [← List.take_append_drop (b - a) (L.drop a)]
      rw [List.drop_drop]; congr 2; omega
    have htake : (L.drop a).take ((lastW l (b, S')).1 - a) =
        (L.drop a).take (b - a) ++ (L.drop b).take ((lastW l (b, S')).1 - b) := by
      rw [show (lastW l (b, S')).1 - a = (b - a) + ((lastW l (b, S')).1 - b) by omega, List.take_add,
        List.drop_drop]
      congr 3; omega
    refine ⟨?_, ?_, ?_, by omega⟩
    · rw [hsplit, chkC_append _ _ _ _ (endsRet_of_noRet _ hwn), hwc, Option.bind_some, hc]
    · rw [htake, noRetListS_append, hwn, hn]; rfl
    · rw [htake, noGhostL_append, hwg, hg]; rfl

/-! ## A loop helper assembled -/

/-- **The head of a loop helper's check**: the parameters, the preconditions over them, the termination
fact `[(.val 0, ei)]`, no `retM`/`postV`/`retEq`/`postQ`, the tail's shape (`loopTail`), the parameters and the two
tail statements naming no ghost, the frame run cells at return (`faOk`), the windows reaching past the body (`N`),
and the entry state `S₀`. -/
noncomputable def headOk (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (ei : CIdx) (N : ℕ)
    (S0 : CSt) : Bool :=
  paramsN f.params 0 && preOver f.params.length H.sig.pre &&
    H.sig.term.all (fun p ↦ idxOver f.params.length p.1 && idxOver f.params.length p.2) &&
    decide (H.sig.term = [(.val 0, ei)]) &&
    H.sig.retM.isEmpty && H.sig.postV.isEmpty && H.sig.retEq.isEmpty && H.sig.postQ.isEmpty &&
    f.params.all okV && noGhostL (f.body.drop (f.body.length - 2)) &&
    faOk (topAtoms f.body) (dstKeys (topAtoms f.body)) H.fas &&
    (match endOf ei with
      | some endc => (loopTail f endc).isSome
      | none => false) &&
    decide ((loopBody f).length ≤ N) &&
    withCx pows sigOf f H fun X ↦ decide (initC X = some S0)

/-- **The tail of a loop helper's check**: from the state `Sn` after its body without the tail, the tail call
and the guarantees at its `ret []`. -/
noncomputable def tailOkW (pows : PowTree) (sigOf : FnId → HSig) (f : Fn) (H : HCert) (ei : CIdx) (Sn : CSt) :
    Bool :=
  match f.body.reverse with
  | .ret [] :: .callIf c g args :: _ => withCx pows sigOf f H fun X ↦ match callIfC X Sn c g args with
    | some st2 => tailC X st2 args ei
    | none => false
  | _ => false

/-- **A loop helper's heap check from windows**: the head, consecutive windows from `(0, S₀)` to `(N, Sₙ)`
over the body without its tail, and the tail. -/
theorem heapOkC1_of_wins {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {ei : CIdx} {N : ℕ}
    {S0 Sn : CSt} {l : List (ℕ × CSt)} (hh : headOk pows sigOf f H ei N S0 = true)
    (hw : winsOk pows sigOf f H (loopBody f) ((0, S0) :: l)) (hl : lastW l (0, S0) = (N, Sn))
    (ht : tailOkW pows sigOf f H ei Sn = true) : heapOkC1 pows sigOf f H = true := by
  simp only [headOk, Bool.and_eq_true, decide_eq_true_eq, withCx_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpar, hpov⟩, hto⟩, hterm⟩, hrm⟩, hpv⟩, hre⟩, hpq⟩, hpok⟩, hng2⟩, hfa⟩, hlt⟩, hN⟩, hinit⟩ := hh
  obtain ⟨hc, hnr, hng, -⟩ := winsOk_chain l 0 S0 hw
  rw [hl] at hc hnr hng
  simp only [List.drop_zero, Nat.sub_zero] at hc hnr hng
  rw [List.take_of_length_le hN] at hnr hng
  rw [List.drop_of_length_le hN] at hc
  have hbody : f.body = loopBody f ++ f.body.drop (f.body.length - 2) := (List.take_append_drop _ _).symm
  have hghost : noGhost f = true := by
    have h1 := noGhostL_append (loopBody f) (f.body.drop (f.body.length - 2))
    rw [← hbody, hng, hng2] at h1
    simp only [noGhostL, List.all_append, Bool.and_true, Bool.and_eq_true] at h1
    simp only [noGhost, List.all_append, Bool.and_eq_true]
    exact ⟨⟨h1.1, h1.2⟩, hpok⟩
  unfold heapOkC1
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨hpar, hpov⟩, hto⟩, hghost⟩, hfa⟩, ?_⟩
  simp only [Trie.seq_eq]
  have hX : (⟨pows, H.readT, trieFrom H.sig.pre 0 .nil, trieFrom H.calls 0 .nil, trieFrom H.rets 0 .nil,
      trieFrom H.res 0 .nil, keysT H.divs .nil, keysT H.hvs .nil, H.gargs, sigOf, H.sig, f.params, [],
      keysT H.eqs .nil, H.fas, H.ders, H.fac, H.far⟩ : CX) = cxOf pows sigOf f H := rfl
  rw [hX, hinit, hterm]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨hrm, hpv⟩, hre⟩, hpq⟩, ?_⟩
  -- the tail's shape
  revert hlt
  split
  · rename_i endc hend
    intro hlt
    have hrev : ∃ c g i' rest rpre, f.body.reverse = .ret [] :: .callIf c g (i' :: rest) :: rpre := by
      unfold loopTail at hlt
      split at hlt
      · rename_i c g i' rest rpre _ _ hrev _
        exact ⟨c, g, i', rest, rpre, hrev⟩
      · cases hlt
    obtain ⟨c, g, i', rest, rpre, hrev⟩ := hrev
    unfold loopC
    rw [hend, hrev]
    simp only
    rw [loopShape_of hlt hnr]
    simp only
    rw [hc]
    simp only [chkC]
    unfold tailOkW at ht
    simp only [hrev, withCx_eq] at ht
    exact ht
  · intro hlt; cases hlt

/-- `heapOkC1_of_wins` for a certificate with no split. -/
theorem heapOkC_of_wins {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {ei : CIdx} {N : ℕ}
    {S0 Sn : CSt} {l : List (ℕ × CSt)} (hh : headOk pows sigOf f H ei N S0 = true)
    (hw : winsOk pows sigOf f H (loopBody f) ((0, S0) :: l)) (hl : lastW l (0, S0) = (N, Sn))
    (ht : tailOkW pows sigOf f H ei Sn = true) (ha : H.arms = [] := by rfl) : heapOkC pows sigOf f H = true :=
  heapOkC_of1 ha (heapOkC1_of_wins hh hw hl ht)

end

end LeanVM.Guest.CoreMode
