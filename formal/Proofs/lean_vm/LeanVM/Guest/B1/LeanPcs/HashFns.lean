/-
  LeanVM.Guest.B1.LeanPcs.HashFns

  B1 for `lean_pcs_shake`: the SHAKE256 state of message cells, by the pairs of whole blocks and a
  tail.
-/

module

public import LeanVM.Guest.B1.LeanPcs.HashFnsRef
public import LeanVM.Guest.B1.LeanPcs.Absorb
public import LeanVM.Guest.B1.LeanPcs.Tail
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.LeanPcs.HashFnsRef

/-!
# `lean_pcs_shake`, linked

`sh_linked` is one kernel evaluation of the link check, calls included, of `lean_pcs_shake` against
`shRef`, on a map computed when this module is elaborated.

* `lean_pcs_shake_iff`: its core relation is `HashM` on its callees' core relations.
* **`lean_pcs_shake_out`**: at `pairs_g = g^p` and `sel = g^s`, the cells read at `msg`, `17 p` in the
  pairs and up to the tail's last, and the returned words, cells of `tailState` from the state
  after the pairs.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Guest LeanVM.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for HashName

/-- `sh_map%`: the map of `lean_pcs_shake`'s core function and `shRef`, as a literal. -/
syntax (name := shMapStx) "sh_map%" : term

open Lean Elab Term in
def elabShMap : TermElab := fun _ _ => do
  let f ← Ref.Elab.decFn (Name.str (Name.str `LeanVM.Guest.Fn "lean_pcs_shake") "core")
  return Ref.Elab.mapE (infer f (shRef 0 (List.replicate leanPcsTails 0) fun _ _ _ _ => True))

end

attribute [local term_elab shMapStx] elabShMap

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.B1 LeanVM.Guest.B1.Digest LeanVM.Core.Value
open LeanVM.Core.Value.Keccak LeanVM.Protocol
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The callees' core relations. -/
abbrev coreR : FnId → Reader → List E → List E → Prop := fun f rd => coreProgram.Rel rd f

/-- `lean_pcs_shake`'s map, computed at elaboration. -/
noncomputable def shMap : Map HashName := sh_map%

/-- **`lean_pcs_shake`'s core function is linked to `shRef`**, calls included. -/
theorem sh_linked : shMap.checkC Fn.«lean_pcs_shake».core
    (shRef fn_idx% «lean_pcs_absorb» stailFns coreR) = true := by
  decide +kernel

/-- **`lean_pcs_shake`'s core IR is its meaning**, on its callees' core relations. -/
theorem lean_pcs_shake_iff (rd : Reader) (msg pg sel pad : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «lean_pcs_shake» [msg, pg, sel, pad] rets ↔
      HashM fn_idx% «lean_pcs_absorb» stailFns (coreProgram.Rel rd) rd msg pg sel pad rets :=
  ((rel_iff_sem find% «lean_pcs_shake» _ _).trans (Map.checkC_sem_iff sh_linked _ _
    (hash_callsOk (R := coreR) (fun _ _ _ => Iff.rfl) _ _))).trans (shRef_sem _ _ _ _ _ _ _ _)

/-! ## The cells read and the state left -/

/-- **The cells a hash reads at `msg`**, at `p` pairs and the tail `s`: `17 p` cells of the pairs,
then the cells up to the tail's last, the pairs' with zero top limbs. -/
def HashCells (rd : Reader) (msg : E) (p s : ℕ) (cells : List E) : Prop :=
  cells.length = pairCells * p + tailOff (tailOdd s) + tailJ s + 1 ∧ ReadsAt rd msg cells ∧
    ∀ c ∈ cells.take (pairCells * p), c.limb 2 = 0

/-- **The state a hash leaves** over the cells `cells` with the pad `pad`, at `p` pairs and the
tail `s`. -/
def hashState (cells : List E) (p s : ℕ) (pad : E) : KeccakState :=
  tailState (absorbChunks (2 * p) zeroState (cellsBytes (cells.take (pairCells * p))))
    (cells.drop (pairCells * p)) (tailJ s) (tailOdd s) pad

/-- The top limbs the tail `s` asks zero, after `p` pairs. -/
def HashTops (cells : List E) (p s : ℕ) (pad : E) : Prop :=
  TailTops (cells.drop (pairCells * p)) (tailJ s) (tailOdd s) pad

private theorem sel_eq {s s' : ℕ} (hs : s < leanPcsTails) (hs' : s' < leanPcsTails)
    (h : gen ^ s = gen ^ s') : s = s' :=
  gen_pow_inj (by simp only [leanPcsTails] at hs; omega) (by simp only [leanPcsTails] at hs'; omega) h

/-- The cells of the pairs and of the tail, as one run. -/
private theorem hashCells_of {rd : Reader} {msg : E} {p s : ℕ} {c1 c2 : List E}
    (hl1 : c1.length = pairCells * p) (hr1 : ReadsAt rd msg c1) (ht1 : ∀ c ∈ c1, c.limb 2 = 0)
    (hl2 : c2.length = tailOff (tailOdd s) + tailJ s + 1)
    (hr2 : ReadsAt rd (msg * gen ^ (pairCells * p)) c2) :
    HashCells rd msg p s (c1 ++ c2) ∧ (c1 ++ c2).take (pairCells * p) = c1 ∧
      (c1 ++ c2).drop (pairCells * p) = c2 := by
  have e1 : (c1 ++ c2).take (pairCells * p) = c1 := by rw [← hl1, List.take_left]
  have e2 : (c1 ++ c2).drop (pairCells * p) = c2 := by rw [← hl1, List.drop_left]
  refine ⟨⟨by rw [List.length_append, hl1, hl2]; omega,
    readsAt_append.mpr ⟨hr1, by rw [hl1]; exact hr2⟩, by rw [e1]; exact ht1⟩, e1, e2⟩

/-- **`lean_pcs_shake` at `pairs_g = g^p` and `sel = g^s`**: the cells it reads, the tail's top limbs
zero, and the first three cells of the state it leaves. -/
theorem lean_pcs_shake_out {rd : Reader} {msg pad : E} {p s : ℕ} {rets : List E}
    (hp : p < ordG) (hs : s < leanPcsTails)
    (h : coreProgram.Rel rd fn_idx% «lean_pcs_shake» [msg, gen ^ p, gen ^ s, pad] rets) :
    ∃ cells : List E, HashCells rd msg p s cells ∧ HashTops cells p s pad ∧
      rets = [cellN (hashState cells p s pad) false 0, cellN (hashState cells p s pad) false 1,
        cellN (hashState cells p s pad) false 2] := by
  obtain ⟨-, st, blk, hab, -, s', hs', hsel, ht⟩ := (lean_pcs_shake_iff rd _ _ _ _ _).mp h
  obtain rfl : s = s' := sel_eq hs (by simpa [stailFns] using hs') hsel
  obtain ⟨st', he, c1, hl1, hr1, ht1, hS⟩ := ((lean_pcs_absorb_iff rd _ _).mp hab).out hp
  obtain ⟨rfl, rfl⟩ : st = st' ∧ blk = msg * gen ^ (pairCells * p) := by simpa using he
  rw [← List.getD_eq_getElem _ 0] at ht
  obtain ⟨c2, hl2, hr2, htop, rfl⟩ := (lean_pcs_shake_tail_iff hs hS _).mp ht
  obtain ⟨hc, e1, e2⟩ := hashCells_of (s := s) hl1 hr1 ht1 hl2 hr2
  exact ⟨c1 ++ c2, hc, by rw [HashTops, e2]; exact htop, by simp only [hashState, e1, e2]⟩

end
end LeanVM.Guest.B1.LeanPcs
