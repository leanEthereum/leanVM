/-
  LeanVM.Guest.CoreMode.Fam.RefValidT

  The reference tree valid on the table reader (`ValidTOfValid`), and the chains of the reference
  run's `KECCAK` steps (`chainOk_ksRef`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefOpen
import LeanVM.Guest.Memory.Placed

/-!
# The reference on the table reader

`Tree.Valid.ofKeccak`: a tree valid on a reader is valid on any reader of the same memory on which
each `KECCAK` atom of each of its node instances holds at a row. `validTOfValid` is `ValidTOfValid`.

`chainOk_ksRef`: the token map's chains (`ksRef`) are chains (`ChainOk`), from `RefTok.linear` and
`RefTok.before`.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

/-- An atom that holds on a reader holds on one of the same memory, a `KECCAK` atom given there. -/
theorem Atom.Holds.ofRead {rd rd' : Reader} (hr : rd'.read = rd.read) {σ : Val} {a : Atom}
    (h : a.Holds rd σ) (hk : ∀ msgs tok outs imm flags, a = .keccak msgs tok outs imm flags →
      ∃ p, p < rd'.rows ∧ KeccakAt rd' p (msgs.map σ) (σ tok) (outs.map σ) imm flags) :
    a.Holds rd' σ := by
  obtain ⟨read, rows, out, free⟩ := rd
  obtain ⟨read', rows', out', free'⟩ := rd'
  dsimp only at hr
  subst hr
  cases a with
  | keccak msgs tok outs imm flags => exact ⟨h.1, h.2.1, Or.inr (hk _ _ _ _ _ rfl)⟩
  | _ => exact h

variable {P : Core.Program} {fs : FnId → ℕ} {lp : FnId → Bool} {H : Inst → ℕ → E × E}

/-- Each `KECCAK` atom of each node instance holds at a row of `rd'`. -/
def KeccakRows (P : Core.Program) (rd' : Reader) (Is : List Inst) : Prop :=
  ∀ I ∈ Is, ∀ f σ bufs kids, I.t = .node f σ bufs kids → ∀ msgs tok outs imm flags,
    Ev.atom (.keccak msgs tok outs imm flags) ∈ I.t.events P →
      ∃ p, p < rd'.rows ∧ KeccakAt rd' p (msgs.map σ) (σ tok) (outs.map σ) imm flags

mutual
/-- **A valid tree on a reader of the same memory with rows for its `KECCAK` atoms.** -/
theorem Tree.Valid.ofKeccak {rd rd' : Reader} (hr : rd'.read = rd.read) :
    ∀ (t : Tree) (p : ℕ × ℕ) (hdr : E × E) {args rets : List E}, t.Valid P rd args rets →
      KeccakRows P rd' (t.insts fs lp H p hdr) → t.Valid P rd' args rets
  | .node f σ bufs kids, p, hdr, _, _, ⟨fn, hf, hp, es, vs, hw, hrt, hes, hk⟩, h => by
      have hev : (Tree.node f σ bufs kids).events P = es := by
        simp only [Tree.events, Tree.name, Tree.val, hf, hw]
      refine ⟨fn, hf, hp, es, vs, hw, hrt, fun e he => ?_,
        Tree.KidsValid.ofKeccak hr kids _ _ 0 σ (calls es) length_kidPos_kids hk fun I hI =>
          h I (by rw [insts_node]; exact List.mem_cons_of_mem _ hI)⟩
      cases e with
      | atom a =>
        refine Atom.Holds.ofRead hr (hes _ he) fun msgs tok outs imm flags ha => ?_
        subst ha
        exact h _ (by rw [insts_node]; exact List.mem_cons_self) f σ bufs kids rfl _ _ _ _ _
          (by rw [hev]; exact he)
      | inK c => exact hes _ he
      | call _ _ _ => trivial
      | skip _ _ => trivial
  | .phantom .., _, _, _, _, h, _ => h.elim

/-- `Tree.Valid.ofKeccak` for the callees. -/
theorem Tree.KidsValid.ofKeccak {rd rd' : Reader} (hr : rd'.read = rd.read) :
    ∀ (ks : List Tree) (ps : List (ℕ × ℕ)) (J : Inst) (j : ℕ) (σ : Val) (cs : List Call),
      ps.length = ks.length → Tree.KidsValid P rd σ cs ks →
        KeccakRows P rd' (Tree.instsKids fs lp H J j ps ks) → Tree.KidsValid P rd' σ cs ks
  | [], _, _, _, _, [], _, _, _ => trivial
  | [], _, _, _, _, _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, _, _, _, hl, _, _ => absurd hl (by simp)
  | _ :: _, _ :: _, _, _, _, [], _, h, _ => h.elim
  | k :: ks, p :: ps, J, j, σ, c :: cs, hl, ⟨hn, hc, hks⟩, h => by
      refine ⟨hn, ?_, Tree.KidsValid.ofKeccak hr ks ps J (j + 1) σ cs (by simpa using hl) hks fun I hI =>
        h I (by rw [instsKids_cons]; exact List.mem_append_right _ hI)⟩
      by_cases ht : c.taken = true
      · rw [ite_eq_left ht] at hc ⊢
        exact Tree.Valid.ofKeccak hr k p (H J j) hc fun I hI =>
          h I (by rw [instsKids_cons]; exact List.mem_append_left _ hI)
      · rw [ite_eq_right ht] at hc ⊢
        exact hc
end

end

end LeanVM.Guest.Memory

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Prover.Exec (Ctx KStep kPred ChainOk)

@[expose] public section

/-- **`Ref.Ok.validT` from the valid tree and its `KECCAK` atoms' rows.** -/
theorem validTOfValid : ValidTOfValid := fun r hv _ hk =>
  Tree.Valid.ofKeccak (fs := B2C.fs) (lp := coreProgram.loop) (H := B2C.H) (r.rd0_read).symm r.T
    (0, r.T.block B2C.fs coreProgram.loop) r.hdr hv hk

/-! ## The chains of the reference run -/

section

variable {κ : ℕ} {prog : LeanIsaProgram} {C : Ctx} {img : MemoryImage κ} {τ : ℕ → Option ℕ}

/-- The step the `j`-th `KECCAK` continues is one the token map names at a step of index `j`. -/
theorem contRef_spec {j w : ℕ} (h : contRef prog C img τ j = some w) :
    ∃ k, Mode.ContAt prog C img τ k w ∧ Mode.kIdx prog img k = j := by
  unfold contRef at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  exact ⟨hc.choose, hc.choose_spec.choose_spec⟩

theorem size_ksRef (V : ℕ → Vector UInt8 18) (n : ℕ) :
    (ksRef prog C img τ V n).size = (keccakStepsInRun prog img n Registers.initial).length :=
  Array.size_ofFn

/-- `ksRef`'s continuations are `contRef`'s. -/
theorem kPred_ksRef {V : ℕ → Vector UInt8 18} {n j w : ℕ} (h : kPred (ksRef prog C img τ V n) j = some w) :
    contRef prog C img τ j = some w := by
  have hj := LeanVM.Prover.Exec.kPred_some h
  rw [size_ksRef] at hj
  simp only [kPred, ksRef, Array.toList_ofFn, List.getElem?_ofFn, hj, ↓reduceDIte, Option.bind_some] at h
  exact h

/-- **The token map's chains are chains**: each continues an earlier step, no two the same. -/
theorem chainOk_ksRef {n : ℕ} {S : ℕ → KeccakState} {V : ℕ → Vector UInt8 18}
    (hR : Mode.RefTok prog C img τ n S V) (m : ℕ) : ChainOk (ksRef prog C img τ V m) where
  lt j w h := by
    obtain ⟨k, hk, rfl⟩ := contRef_spec (kPred_ksRef h)
    exact hR.before k w hk
  uniq j j' w h h' := by
    obtain ⟨k, hk, rfl⟩ := contRef_spec (kPred_ksRef h)
    obtain ⟨k', hk', rfl⟩ := contRef_spec (kPred_ksRef h')
    rw [hR.linear k k' w hk hk']

end

end

end LeanVM.Guest.EndExec
