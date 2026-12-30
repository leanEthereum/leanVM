/-
  LeanVM.Compiler.Sound.OfCheck

  A placed program given as data is compiled if every function passes the soundness check.
-/

module

public import LeanVM.Compiler.Check.Sound.PiecesSound
public import LeanVM.Compiler.Sound.Placed
public import LeanVM.Compiler.Sound.Program

/-!
# A program compiled from checked placed functions

`PlacedSound.of_soundFn`: a function whose placed body the check accepts (`CheckT.SoundFn`) is sound, the slots holding
the shared tables the check was given.

`PlacedProgram.compiled`: the emission of the placed functions being the program's (`PlacedProgram`), its constant
parameters right and every function `PlacedOk`, the program is `World.Compiled`. Function `i` of the program is placed
as function `i` of the list (`PlacedProgram.index`), so what is asked per function is asked by index.
-/

namespace LeanVM.Compiler

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

/-- The slots hold the shared tables `shared`, each the callees' entries from its first slot. -/
def SharedSlots (slots : Array KVal) (shared : List (List FnId × ℕ)) : Prop :=
  ∀ p ∈ shared, ∀ j (h : j < p.1.length), slots[p.2 + j]? = some (.entry p.1[j])

/-- Shared tables among those of the program are in the slots. -/
theorem SharedIn.shared {slots : Array KVal} {tables : Tables} (h : SharedIn slots tables)
    {shared : List (List FnId × ℕ)} (hs : ∀ p ∈ shared, p ∈ tables.shared) : SharedSlots slots shared :=
  fun p hp => h p (hs p hp)

/-- Shared tables that a function finds written are in the slots it finds. -/
theorem SharedSlots.forFn {S : Slots} {f : FnId} {shared : List (List FnId × ℕ)} (h : SharedSlots S.vals shared)
    (hs : ∀ p ∈ shared, S.seesTable f p = true) : SharedSlots (S.forFn f) shared := fun p hp j hj => by
  exact (Slots.forGroup_of_sees (Slots.sees_of_run (hs p hp) hj)).trans (h p hp j hj)

/-- **A function the check accepts is sound.** -/
theorem PlacedSound.of_soundFn {loops : Loops} {sigs : FMap (ℕ × ℕ)} {shared : List (List FnId × ℕ)}
    {slots : Array KVal} {tf : TracedFn} {pf : Placed}
    (h : CheckT.SoundFn loops sigs shared pf.locs tf.core tf.rets pf.fn.body) (hsh : SharedSlots slots shared) :
    PlacedSound loops sigs slots tf pf :=
  fun Γ fp C U N kj kretP khalt kret env hfill hself hsem hobl hret =>
    h.placed Γ fp C U slots N kj kretP khalt kret env hfill hsh hself hsem hobl hret

/-! ## The returned values' count

A caller stores its callee's frame pointer past the return cells it reads back, and the callee reads it past its own
return cells (`TracedFn.rets`): every `return` of a function has that many values. -/

/-- Every `return` of a statement has `n` values, by the recursor. -/
noncomputable def retsLenR (n : ℕ) (s : Stmt) : Bool :=
  Stmt.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    (fun _ => true) (fun _ _ _ rz rn => rz && rn) (fun _ _ ra => ra) (fun _ _ _ => true) (fun _ _ _ => true)
    (fun _ _ _ _ => true) (fun vs => Nat.beq vs.length n) true (fun _ _ r rs => r && rs) true
    (fun _ _ rb rbs => rb && rbs) s

/-- Every `return` of a block has `n` values, by the recursor. -/
noncomputable def retsLenLR (n : ℕ) (ss : List Stmt) : Bool :=
  Stmt.rec_1 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    (fun _ => true) (fun _ _ _ rz rn => rz && rn) (fun _ _ ra => ra) (fun _ _ _ => true) (fun _ _ _ => true)
    (fun _ _ _ _ => true) (fun vs => Nat.beq vs.length n) true (fun _ _ r rs => r && rs) true
    (fun _ _ rb rbs => rb && rbs) ss

/-- Every `return` of arms has `n` values, by the recursor. -/
noncomputable def retsLenAR (n : ℕ) (bs : List (List Stmt)) : Bool :=
  Stmt.rec_2 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (motive_3 := fun _ => Bool)
    (fun _ => true) (fun _ _ _ rz rn => rz && rn) (fun _ _ ra => ra) (fun _ _ _ => true) (fun _ _ _ => true)
    (fun _ _ _ _ => true) (fun vs => Nat.beq vs.length n) true (fun _ _ r rs => r && rs) true
    (fun _ _ rb rbs => rb && rbs) bs

mutual
theorem retsLenR_ok (n : ℕ) : ∀ s : Stmt, retsLenR n s = true → ∀ vs ∈ retS s, vs.length = n
  | .ret vs, h, vs', hv => by
    simp only [retS, List.mem_singleton] at hv
    subst hv
    exact Nat.eq_of_beq_eq_true h
  | .ite _ z nz, h, vs, hv => by
    have h' : (retsLenLR n z && retsLenLR n nz) = true := h
    rw [Bool.and_eq_true] at h'
    simp only [retS, List.mem_append] at hv
    exact hv.elim (retsLenLR_ok n z h'.1 vs) (retsLenLR_ok n nz h'.2 vs)
  | .match_ _ arms, h, vs, hv => retsLenAR_ok n arms h vs (by simpa only [retS] using hv)
  | .atom _, _, _, hv | .call _ _ _, _, _, hv | .callIf _ _ _, _, _, hv | .dispatch _ _ _ _, _, _, hv => by
    simp [retS] at hv

theorem retsLenLR_ok (n : ℕ) : ∀ ss : List Stmt, retsLenLR n ss = true → ∀ vs ∈ retL ss, vs.length = n
  | [], _, _, hv => by simp [retL] at hv
  | s :: ss, h, vs, hv => by
    have h' : (retsLenR n s && retsLenLR n ss) = true := h
    rw [Bool.and_eq_true] at h'
    simp only [retL, List.mem_append] at hv
    exact hv.elim (retsLenR_ok n s h'.1 vs) (retsLenLR_ok n ss h'.2 vs)

theorem retsLenAR_ok (n : ℕ) : ∀ bs : List (List Stmt), retsLenAR n bs = true → ∀ vs ∈ retA bs, vs.length = n
  | [], _, _, hv => by simp [retA] at hv
  | b :: bs, h, vs, hv => by
    have h' : (retsLenLR n b && retsLenAR n bs) = true := h
    rw [Bool.and_eq_true] at h'
    simp only [retA, List.mem_append] at hv
    exact hv.elim (retsLenLR_ok n b h'.1 vs) (retsLenAR_ok n bs h'.2 vs)
end

/-- **What is read of a function's head and frame size**: `CheckS.checkHead`, the frame holding the calling convention's
cells (`PlacedOk.size`), no call of `main`, and as many values at every `return` as return cells. -/
noncomputable def headOk (tf : TracedFn) (pf : Placed) : Bool :=
  CheckS.checkHead tf pf &&
    (Nat.ble (2 + tf.core.params.length + tf.rets + bif Nat.beq tf.core.id 1 then 0 else 1)
      pf.fn.frameSize && (Memory.calleeOkLR (fun g => !Nat.beq g 1) tf.core.body &&
        retsLenLR tf.rets tf.core.body))

/-- `headOk` of each function of two lists of one length. -/
noncomputable def headsAll : List TracedFn → List Placed → Bool
  | [], [] => true
  | tf :: tfs, pf :: pfs => headOk tf pf && headsAll tfs pfs
  | _, _ => false

/-- `headsAll` of two lists cut at `n`. -/
theorem headsAll_of_cut : ∀ {n : ℕ} {tfs : List TracedFn} {pfs : List Placed},
    headsAll (tfs.take n) (pfs.take n) = true → headsAll (tfs.drop n) (pfs.drop n) = true →
    headsAll tfs pfs = true
  | 0, _, _, _, h => h
  | _ + 1, [], [], _, _ => rfl
  | _ + 1, [], _ :: _, h, _ | _ + 1, _ :: _, [], h, _ => by simp [headsAll] at h
  | n + 1, _ :: _, _ :: _, h, h1 => by
      simp only [List.take_succ_cons, List.drop_succ_cons, headsAll, Bool.and_eq_true] at h h1 ⊢
      exact ⟨h.1, headsAll_of_cut h.2 h1⟩

theorem headsAll_get : ∀ {tfs : List TracedFn} {pfs : List Placed}, headsAll tfs pfs = true →
    ∀ (i : ℕ) (tf : TracedFn) (pf : Placed), tfs[i]? = some tf → pfs[i]? = some pf → headOk tf pf = true
  | [], [], _, _, _, _, h, _ => by simp at h
  | [], _ :: _, h, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _ => by simp [headsAll] at h
  | tf :: tfs, pf :: pfs, h, i, tf', pf', h1, h2 => by
      simp only [headsAll, Bool.and_eq_true] at h
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          rw [← h1, ← h2]
          exact h.1
      | succ i => exact headsAll_get h.2 i tf' pf' (by simpa using h1) (by simpa using h2)

/-- **A sound function whose head passes and whose parameters and returned values are in the calling convention's cells
is `PlacedOk`.** -/
theorem PlacedOk.of_head {loops : Loops} {sigs : FMap (ℕ × ℕ)} {slots : Array KVal} {tf : TracedFn} {pf : Placed}
    (hh : headOk tf pf = true) (hs : PlacedSound loops sigs slots tf pf)
    (hp : ∀ k (hk : k < tf.core.params.length), pf.locs[tf.core.params[k]]? = some (.cell (2 + k)))
    (hr : ∀ vs ∈ retL tf.core.body, ∀ k (hk : k < vs.length),
      pf.locs[vs[k]]? = some (.cell (2 + tf.core.params.length + k))) : PlacedOk loops sigs slots tf pf := by
  simp only [headOk, Memory.calleeOkLR_eq, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.not_eq_true',
    CheckS.checkHead, Nat.beq_eq, Nat.blt_eq] at hh
  obtain ⟨⟨-, hlt, hret⟩, hsz, hcal, hrl⟩ := hh
  refine ⟨hlt, ?_, hs, hp, hr, retsLenLR_ok _ _ hrl, ?_, fun g hg he => ?_⟩
  · split at hret
    · next vs hv => exact ⟨vs, hv⟩
    · cases hret
  · refine le_trans (le_of_eq ?_) hsz
    by_cases h1 : tf.core.id = 1 <;> simp [h1]
  · have := hcal g hg
    rw [he] at this
    cases this

namespace PlacedProgram

variable {κ : ℕ} {W : World κ} {tables : Tables} {cfs : List CompiledFunction}

/-- The placed function of the program's function `i` is the list's `i`. -/
theorem index (h : PlacedProgram W.p W.placed tables W.slots cfs W.logSize) {tf : TracedFn} {pf : Placed}
    (htf : tf ∈ W.p) (hpa : W.PlacedAs tf pf) :
    ∃ i : ℕ, W.p[i]? = some tf ∧ W.placed[i]? = some pf := by
  obtain ⟨hmem, hid⟩ := hpa
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp htf
  have hi' : i < W.p.length := h.length_eq ▸ hi
  have e : (W.p.map (·.core.id))[i]'(by simpa using hi') = (W.p.map (·.core.id))[j]'(by simpa using hj) := by
    simp only [← h.ids, List.getElem_map] at hid ⊢
    have := congrArg (·[j]?) h.ids
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (h.length_eq ▸ hj),
      Option.map_some, Option.some.injEq] at this
    rw [hid, this]
  obtain rfl := (h.nodup.getElem_inj_iff).mp e
  exact ⟨i, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hi⟩

/-- **A placed program whose functions are `PlacedOk` and whose jump tables' groups check is compiled.** -/
theorem compiled (h : PlacedProgram W.p W.placed tables W.slots cfs W.logSize)
    (hco : ConstsOk (constsOf (loopTable W.p)) (W.p.map (·.core)) = true)
    (hfn : ∀ (i : ℕ) (tf : TracedFn) (pf : Placed), W.p[i]? = some tf → W.placed[i]? = some pf →
      PlacedOk (loopTable W.p) (sigTable W.p) (W.slots.forFn tf.core.id) tf pf)
    (hkeys : keysB W.slots W.placed = true) (hlt : W.slots.size < 2 ^ 30) : W.Compiled :=
  ⟨h.main, h.noJt, h.nodup, h.loop, h.ids, h.fills, hkeys, hlt, hco, h.size, fun _ htf _ hpa =>
    let ⟨i, h1, h2⟩ := h.index htf hpa
    hfn i _ _ h1 h2⟩

end PlacedProgram

end
end LeanVM.Compiler

/-- info: 'LeanVM.Compiler.PlacedSound.of_soundFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.PlacedSound.of_soundFn

/-- info: 'LeanVM.Compiler.PlacedProgram.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.PlacedProgram.compiled
