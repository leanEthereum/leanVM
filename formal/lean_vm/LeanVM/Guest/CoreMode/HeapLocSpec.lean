/-
  LeanVM.Guest.CoreMode.HeapLocSpec

  The lean heap check's entry point `HLoc.okBody`, what it checks, and the parts of `HeapCSpec` it gives.
-/

module

public import LeanVM.Guest.Memory.StaticRun
public import LeanVM.Guest.CoreMode.HeapLocDec

/-!
# `okBody` and `okLoop` toward `HeapCSpec`

`okBody_parts`, `okLoop_parts`, `preBody_parts`, `entryOk_parts`, `tabsOk_parts`: what `HLoc.okBody`, `HLoc.okLoop`
and a dispatch arm (`HLoc.okArm`) check, one conjunct each (`items_mem`, `item_wit`, `item_def` split the item check
by kind); `walk_spec`: the walk's states. `okBody_params` and `okBody_loop` are `HeapCSpec`'s first two fields,
`okLoop_params` the first for `okLoop`; `okBody_spec`, `okSel_spec` (`HeapLocSound.lean`) and `okLoop_spec`
(`HeapLocLoop.lean`) give the whole.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Exec (natSeq natSeq_eq PowTree)

@[expose] public noncomputable section

variable {T : Tabs}

/-- **Every item of the stream passes its check.** -/
theorem items_mem : ∀ {L : List ℕ}, items T L = true → ∀ x ∈ L, item T x = true
  | [], _, _, hx => by cases hx
  | y :: L, h, x, hx => by
    have h' : kif (item T y) (items T L) false = true := h
    cases hy : item T y
    · rw [hy] at h'; cases h'
    · rw [hy] at h'; dsimp only at h'
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [hy, items_mem h' x hx]

/-- A witness item (kind below 7) passes `witItem`. -/
theorem item_wit {x : ℕ} (h : item T x = true) (hk : x % 32 < 7) :
    witItem T x (x % 32) (fld x 5 1048576) (fld x 89 1048576) (fld x 25 18446744073709551616) = true := by
  simp only [item, natSeq_eq] at h
  have e : Nat.blt (Nat.mod x 32) 7 = true := Nat.ble_eq ▸ hk
  rw [e] at h; dsimp only at h
  exact h

/-- Any other item passes `defItem`. -/
theorem item_def {x : ℕ} (h : item T x = true) (hk : 7 ≤ x % 32) :
    defItem T x (x % 32) (fld x 5 1048576) (fld x 89 1048576) (fld x 25 18446744073709551616) = true := by
  simp only [item, natSeq_eq] at h
  have e : Nat.blt (Nat.mod x 32) 7 = false := by
    cases e : Nat.blt (Nat.mod x 32) 7
    · rfl
    · exact absurd (blt_t e) (by simpa [nmod] using hk)
  rw [e] at h; dsimp only at h
  exact h

/-- **What `entryOk` checks.** -/
theorem entryOk_parts {n m : ℕ} {H : HCert} (h : entryOk T n m H = true) :
    tabsOk T n = true ∧ prodsOk T = true ∧ preOk T m H.sig.pre = true ∧
      preROk T m H.sig.ghosts H.sig.preR = true ∧ prePOk T m H.sig.ghosts H.sig.preP = true ∧
      preQOk T m H.sig.ghosts H.sig.prePR = true ∧ preQROk T H.sig.prePR = true ∧ T.nK = H.reads.length ∧
      keysGo T H.reads 0 0 = true := by
  simp only [entryOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht, hp⟩, hpre⟩, hr⟩, hpp⟩, hq⟩, hqr⟩, hk⟩, hkg⟩, -⟩ := h
  exact ⟨ht, hp, hpre, hr, hpp, hq, hqr, beq_t hk, hkg⟩

/-- `entryOk`'s certificate is a word's pass with no token value: every atom is of its kind. -/
theorem entryOk_kind {n m : ℕ} {H : HCert} (h : entryOk T n m H = true) (a : Atom) : H.kindOk a = true := by
  simp only [entryOk, Bool.and_eq_true] at h
  exact HCert.kindOk_of_wordOnly h.2 a

/-- **What `tabsOk` checks.** -/
theorem tabsOk_parts {n : ℕ} (h : tabsOk T n = true) : B0 T ∧ n < 1048575 ∧ T.nW ≤ 1048575 := by
  simp only [tabsOk, Bool.and_eq_true] at h
  exact ⟨by simpa [B0, nmod] using beq_t h.1.1, blt_t h.1.2, ble_t h.2⟩

/-- **A walk reaching the body's end** from its start. -/
theorem walkOk_spec {g : G} {ss : List Stmt} {n : ℕ} {st0 : WS} {ends : List ℕ} (h : walkOk g ss n 0 st0 ends = true) :
    ∃ st, walk g ss n ends st0 = some (n, st) ∧ done g.T st = true := by
  unfold walkOk at h
  split at h
  · rename_i p st hw
    simp only [Bool.and_eq_true] at h
    rw [beq_t h.1] at hw
    exact ⟨st, hw, h.2⟩
  · cases h

/-- **What `preBody` checks.** -/
theorem preBody_parts {f : Fn} {H : HCert} {n : ℕ} (h : preBody T f H n = true) :
    f.params = (List.range f.params.length).map V.n ∧
      faOk (topAtoms f.body) (dstKeys (topAtoms f.body)) H.fas = true ∧ H.arms = [] ∧ H.sig.term = [] ∧
      entryOk T n f.params.length H = true := by
  simp only [preBody, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨hp, hfa⟩, ha⟩, ht⟩, he⟩ := h
  refine ⟨?_, hfa, ha, ht, he⟩
  rw [List.range_eq_range']
  exact paramsN_eq _ 0 hp

/-- **What `okBody` checks.** -/
theorem okBody_parts {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {n : ℕ} {ends I : List ℕ}
    (h : okBody T pows sigOf f H n ends I = true) :
    items T I = true ∧ paramsN f.params 0 = true ∧ faOk (topAtoms f.body) (dstKeys (topAtoms f.body)) H.fas = true ∧
      H.arms = [] ∧ H.sig.term = [] ∧ entryOk T n f.params.length H = true ∧
      ∃ st, walk (gOf T pows sigOf f H) (bodyC H.dups f.body) n ends
        (cut I [] 0 H.sig.preR.length 0 0 0 H.sig.preP.length H.sig.prePR.length 0) = some (n, st) ∧
        done T st = true := by
  simp only [okBody, okBodyW, preBody, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨hit, ⟨⟨⟨⟨⟨hp, hfa⟩, ha⟩, ht⟩, he⟩, hw⟩⟩ := h
  exact ⟨hit, hp, hfa, ha, ht, he, walkOk_spec hw⟩

/-- **The walk of a body**: the fold of its positions, a state before each (`Local.foldL_spec`), then the exit's
step. -/
theorem walk_spec {g : G} {ss : List Stmt} {n : ℕ} {ends : List ℕ} {st0 : WS} {p : ℕ} {st : WS}
    (h : walk g ss n ends st0 = some (p, st)) :
    p = Local.sizeL ss ∧ ∃ F : ℕ → WS, F 0 = st0 ∧
      (∀ q s c, Local.AtL (root n) 0 ss q s c → step g (F q) q s c = some (F (q + 1))) ∧
      stepWith g n 0 (root n) noItem Cur.e (fun _ _ => true) (fun _ => []) (F p) = some st := by
  unfold walk walkFrom at h
  split at h
  · rename_i p' st1 hf
    obtain ⟨st', hx, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    obtain ⟨hp, F, hF0, hF1, hFs⟩ := Local.foldL_spec ss hf
    simp only at hp hF1
    refine ⟨by omega, F, hF0, hFs, ?_⟩
    rw [hF1]; exact hx
  · cases h

mutual
/-- A statement with a `ret` in it holds one at a position. -/
theorem ret_atS : ∀ (s : Stmt), Memory.Stmt.noRet s = false → ∀ (c : Local.Ctx) (p : ℕ) (ss : List Stmt),
    ∃ q vs c', Local.AtL c p (s :: ss) q (.ret vs) c'
  | .ret vs, _, c, p, ss => ⟨p, vs, c, .head c p _ ss⟩
  | .ite x z n, h, c, p, ss => by
    rw [Memory.Stmt.noRet, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · obtain ⟨q, vs, c', ha⟩ := ret_atL z h ⟨p + 1 + Local.sizeL z, p, p + 1⟩ (p + 1)
      exact ⟨q, vs, c', .inside (.zero ha)⟩
    · obtain ⟨q, vs, c', ha⟩ :=
        ret_atL n h ⟨p + 1 + Local.sizeL z + Local.sizeL n, p, p + 1 + Local.sizeL z⟩ (p + 1 + Local.sizeL z)
      exact ⟨q, vs, c', .inside (.nonzero ha)⟩
  | .match_ x arms, h, c, p, ss => by
    rw [Memory.Stmt.noRet] at h
    obtain ⟨q, vs, c', ha⟩ := ret_atA arms h p (p + 1)
    exact ⟨q, vs, c', .inside (.arm ha)⟩
  | .atom _, h, _, _, _ => by simp [Memory.Stmt.noRet] at h
  | .call .., h, _, _, _ => by simp [Memory.Stmt.noRet] at h
  | .callIf .., h, _, _, _ => by simp [Memory.Stmt.noRet] at h
  | .dispatch .., h, _, _, _ => by simp [Memory.Stmt.noRet] at h

/-- A block with a `ret` in it holds one at a position. -/
theorem ret_atL : ∀ (ss : List Stmt), Memory.Stmt.noRetListS ss = false → ∀ (c : Local.Ctx) (p : ℕ),
    ∃ q vs c', Local.AtL c p ss q (.ret vs) c'
  | [], h, _, _ => by simp [Memory.Stmt.noRetListS] at h
  | s :: ss, h, c, p => by
    rw [Memory.Stmt.noRetListS, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · exact ret_atS s h c p ss
    · obtain ⟨q, vs, c', ha⟩ := ret_atL ss h c (p + Local.size s)
      exact ⟨q, vs, c', .tail ha⟩

/-- Arms with a `ret` in them hold one at a position. -/
theorem ret_atA : ∀ (as : List (List Stmt)), Memory.Stmt.noRetArms as = false → ∀ (t a : ℕ),
    ∃ q vs c', Local.AtA t a as q (.ret vs) c'
  | [], h, _, _ => by simp [Memory.Stmt.noRetArms] at h
  | b :: bs, h, t, a => by
    rw [Memory.Stmt.noRetArms, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · obtain ⟨q, vs, c', ha⟩ := ret_atL b h ⟨a + Local.sizeL b, t, a⟩ a
      exact ⟨q, vs, c', .here ha⟩
    · obtain ⟨q, vs, c', ha⟩ := ret_atA bs h t (a + Local.sizeL b)
      exact ⟨q, vs, c', .next ha⟩
end

/-- A position of a block is one of the block followed by more. -/
theorem atL_append {c : Local.Ctx} : ∀ {p : ℕ} {a : List Stmt} (b : List Stmt) {q : ℕ} {s : Stmt} {c' : Local.Ctx},
    Local.AtL c p a q s c' → Local.AtL c p (a ++ b) q s c'
  | _, _ :: _, _, _, _, _, .head .. => .head _ _ _ _
  | _, _ :: _, _, _, _, _, .inside h => .inside h
  | _, _ :: _, b, _, _, _, .tail h => .tail (atL_append b h)

theorem sizeL_append : ∀ (a b : List Stmt), Local.sizeL (a ++ b) = Local.sizeL a + Local.sizeL b
  | [], b => by simp [Local.sizeL]
  | s :: a, b => by rw [List.cons_append, Local.sizeL, Local.sizeL, sizeL_append a b, Nat.add_assoc]

/-- **No `ret` before a loop helper's tail**, from its walk: the walk takes a loop helper's `ret` only as its last
top-level statement (`stepStmt`), and every position before the last is not that. -/
theorem noRet_of_walk {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {n : ℕ} {ends : List ℕ}
    {st0 st : WS} {ip : ℕ} {ei : CIdx} (hlp : lpOf f H = some (ip, ei))
    (hw : walk (gOf T pows sigOf f H) f.body n ends st0 = some (n, st)) :
    Memory.Stmt.noRetListS (loopBody f) = true := by
  cases hn : Memory.Stmt.noRetListS (loopBody f)
  · exfalso
    obtain ⟨hp, F, -, hs, -⟩ := walk_spec hw
    have hb : f.body = loopBody f ++ f.body.drop (f.body.length - 2) := (List.take_append_drop _ _).symm
    obtain ⟨q, vs, c', ha⟩ := ret_atL _ hn (root n) 0
    have hq := (Local.atL_range ha).2
    have ha' := atL_append (f.body.drop (f.body.length - 2)) ha
    rw [← hb] at ha'
    have hst := hs q _ c' ha'
    have hlp' : (gOf T pows sigOf f H).lp = some (ip, ei) := hlp
    unfold step stepStmt at hst
    rw [hlp'] at hst
    have hg : (Nat.beq (q + 1) c'.e && Nat.beq c'.a 0) = true := by
      revert hst
      cases (Nat.beq (q + 1) c'.e && Nat.beq c'.a 0) <;> intro hst
      · cases hst
      · rfl
    simp only [Bool.and_eq_true, Nat.beq_eq] at hg
    have hne : (f.body.drop (f.body.length - 2)) ≠ [] := by
      intro he
      have hl : f.body ≠ [] := by
        intro h0
        simp [loopBody, h0, Memory.Stmt.noRetListS] at hn
      rw [List.drop_eq_nil_iff] at he
      have := List.length_pos_iff.mpr hl
      omega
    obtain ⟨s0, r, hr⟩ := List.exists_cons_of_ne_nil hne
    have hsz : n = Local.sizeL (loopBody f) + Local.sizeL (f.body.drop (f.body.length - 2)) := by
      rw [hp, ← sizeL_append, ← hb]
    rw [hr, Local.sizeL] at hsz
    have := Local.size_pos s0
    rcases Local.atL_ctx ha' with rfl | h'
    · simp only [root] at hg; omega
    · omega
  · rfl

/-- **What `okLoop` checks.** -/
theorem okLoop_parts {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {n : ℕ} {ends I : List ℕ}
    (h : okLoop T pows sigOf f H n ends I = true) :
    items T I = true ∧ paramsN f.params 0 = true ∧ H.fas = [] ∧ H.dups = [] ∧ H.arms = [] ∧ H.sig.retM = [] ∧
      H.sig.postV = [] ∧ H.sig.retEq = [] ∧ H.sig.postQ = [] ∧ entryOk T n f.params.length H = true ∧
      (∃ ip ei endc, lpOf f H = some (ip, ei) ∧ endOf ei = some endc ∧ (loopShape f endc).isSome = true) ∧
      ∃ st, walk (gOf T pows sigOf f H) f.body n ends
        (cut I [] 0 H.sig.preR.length 0 0 0 H.sig.preP.length H.sig.prePR.length 0) = some (n, st) ∧
        done T st = true := by
  simp only [okLoop, okLoopW, preLoop, Res.loopTailK_eq, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨hit, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hfa⟩, hd⟩, ha⟩, hrm⟩, hpv⟩, hre⟩, hpq⟩, he⟩, hl⟩, hw⟩⟩ := h
  refine ⟨hit, hp, hfa, hd, ha, hrm, hpv, hre, hpq, he, ?_, walkOk_spec hw⟩
  obtain ⟨st, hw', -⟩ := walkOk_spec hw
  split at hl
  · rename_i ip ei hlp
    split at hl
    · rename_i endc hend
      exact ⟨ip, ei, endc, hlp, hend, by rw [loopShape_of hl (noRet_of_walk hlp hw')]; rfl⟩
    · cases hl
  · cases hl

/-- **`HeapCSpec.params`** from `okBody`. -/
theorem okBody_params {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {n : ℕ} {ends I : List ℕ}
    (h : okBody T pows sigOf f H n ends I = true) : f.params = (List.range f.params.length).map V.n := by
  rw [List.range_eq_range']
  exact paramsN_eq _ 0 (okBody_parts h).2.1

/-- **`HeapCSpec.params`** from `okLoop`. -/
theorem okLoop_params {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {n : ℕ} {ends I : List ℕ}
    (h : okLoop T pows sigOf f H n ends I = true) : f.params = (List.range f.params.length).map V.n := by
  rw [List.range_eq_range']
  exact paramsN_eq _ 0 (okLoop_parts h).2.1

/-- **`HeapCSpec.loop`** from `okBody`: no termination fact, so not a loop helper. -/
theorem okBody_loop {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {n : ℕ} {ends I : List ℕ}
    (h : okBody T pows sigOf f H n ends I = true) (ei : CIdx) (ht : H.sig.term = [(.val 0, ei)]) :
    H.sig.retM = [] ∧ H.sig.postV = [] ∧ H.sig.retEq = [] ∧ H.sig.postQ = [] := by
  rw [(okBody_parts h).2.2.2.2.1] at ht
  cases ht

end

end LeanVM.Guest.CoreMode.HLoc
