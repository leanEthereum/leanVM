/-
  LeanVM.Guest.B1.Pcs.HashFns

  B1 for `pcs_keccak` and `pcs_shake`: the two Keccak-256 hashes and the SHAKE256 state of message
  cells, by the pairs of whole blocks and a tail.
-/

module

public import LeanVM.Guest.B1.Pcs.HashFnsRef
public import LeanVM.Guest.B1.Pcs.Absorb
public import LeanVM.Guest.B1.Pcs.Tail
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Pcs.HashFnsRef

/-!
# `pcs_keccak` and `pcs_shake`, linked

`kh_linked` and `sh_linked` are one kernel evaluation each of the link check, calls included, of
`pcs_keccak` against `khRef` and of `pcs_shake` against `shRef`, on maps computed when this module
is elaborated.

* `pcs_keccak_iff`, `pcs_shake_iff`: their core relations are `HashM` on their callees' core
  relations.
* **`pcs_keccak_out`**, **`pcs_shake_out`**: at `pairs_g = g^p` and `sel = g^s`, the cells read at
  `msg`, `17 p` in the pairs and up to the tail's last, and the returned words, cells of
  `tailState` from the state after the pairs (`HashOut`).
* `pcs_keccak_of_out`, `pcs_shake_of_out`: the converse, on a record chain that holds the pairs'
  states.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for KhName

/-- `kh_map%`: the map of `pcs_keccak`'s core function and `khRef`, as a literal. -/
syntax (name := khMapStx) "kh_map%" : term

/-- `sh_map%`: the map of `pcs_shake`'s core function and `shRef`, as a literal. -/
syntax (name := shMapStx) "sh_map%" : term

open Lean Elab Term in
def elabKhMap : TermElab := fun _ _ => do
  let f ← Ref.Elab.decFn (Name.str (Name.str `LeanVM.Guest.Fn "pcs_keccak") "core")
  return Ref.Elab.mapE (infer f (khRef 0 (List.replicate pcsTails 0) fun _ _ _ _ => True))

open Lean Elab Term in
def elabShMap : TermElab := fun _ _ => do
  let f ← Ref.Elab.decFn (Name.str (Name.str `LeanVM.Guest.Fn "pcs_shake") "core")
  return Ref.Elab.mapE (infer f (shRef 0 (List.replicate pcsTails 0) fun _ _ _ _ => True))

end

attribute [local term_elab khMapStx] elabKhMap
attribute [local term_elab shMapStx] elabShMap

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.B1 LeanVM.Guest.B1.Digest LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Protocol
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The callees' core relations. -/
abbrev coreR : FnId → Reader → List E → List E → Prop := fun f rd => coreProgram.Rel rd f

/-- `pcs_keccak`'s map, computed at elaboration. -/
noncomputable def khMap : Map KhName := kh_map%

/-- **`pcs_keccak`'s core function is linked to `khRef`**, calls included. -/
theorem kh_linked : khMap.checkC Fn.«pcs_keccak».core
    (khRef fn_idx% «pcs_absorb» ktailFns coreR) = true := by
  decide +kernel

/-- `pcs_shake`'s map, computed at elaboration. -/
noncomputable def shMap : Map KhName := sh_map%

/-- **`pcs_shake`'s core function is linked to `shRef`**, calls included. -/
theorem sh_linked : shMap.checkC Fn.«pcs_shake».core
    (shRef fn_idx% «pcs_absorb» stailFns coreR) = true := by
  decide +kernel

/-- **`pcs_keccak`'s core IR is its meaning**, on its callees' core relations. -/
theorem pcs_keccak_iff (rd : Reader) (msg pg sel pad0 pad1 : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «pcs_keccak» [msg, pg, sel, pad0, pad1] rets ↔
      HashM fn_idx% «pcs_absorb» ktailFns (coreProgram.Rel rd) rd msg pg sel [pad0, pad1] rets :=
  ((rel_iff_sem find% «pcs_keccak» _ _).trans (Map.checkC_sem_iff kh_linked _ _
    (hash_callsOk (R := coreR) (fun _ _ _ => Iff.rfl) _ _ _))).trans (khRef_sem _ _ _ _ _ _ _ _ _)

/-- **`pcs_shake`'s core IR is its meaning**, on its callees' core relations. -/
theorem pcs_shake_iff (rd : Reader) (msg pg sel pad : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «pcs_shake» [msg, pg, sel, pad] rets ↔
      HashM fn_idx% «pcs_absorb» stailFns (coreProgram.Rel rd) rd msg pg sel [pad] rets :=
  ((rel_iff_sem find% «pcs_shake» _ _).trans (Map.checkC_sem_iff sh_linked _ _
    (hash_callsOk (R := coreR) (fun _ _ _ => Iff.rfl) _ _ _))).trans (shRef_sem _ _ _ _ _ _ _ _)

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

private theorem sel_eq {s s' : ℕ} (hs : s < pcsTails) (hs' : s' < pcsTails)
    (h : gen ^ s = gen ^ s') : s = s' :=
  gen_pow_inj (by simp only [pcsTails] at hs; omega) (by simp only [pcsTails] at hs'; omega) h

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

/-- **`pcs_keccak` at `pairs_g = g^p` and `sel = g^s`**: the cells it reads, the tail's top limbs
zero with each pad, and the first two cells of the state it leaves with `pad0`, then the first of
the state it leaves with `pad1`. -/
theorem pcs_keccak_out {rd : Reader} {msg pad0 pad1 : E} {p s : ℕ} {rets : List E}
    (hp : p < ordG) (hs : s < pcsTails)
    (h : coreProgram.Rel rd fn_idx% «pcs_keccak» [msg, gen ^ p, gen ^ s, pad0, pad1] rets) :
    ∃ cells : List E, HashCells rd msg p s cells ∧ HashTops cells p s pad0 ∧
      HashTops cells p s pad1 ∧
      rets = [cellN (hashState cells p s pad0) false 0, cellN (hashState cells p s pad0) false 1,
        cellN (hashState cells p s pad1) false 0] := by
  obtain ⟨-, st, blk, hab, -, s', hs', hsel, ht⟩ := (pcs_keccak_iff rd _ _ _ _ _ _).mp h
  obtain rfl : s = s' := sel_eq hs (by simpa [ktailFns] using hs') hsel
  obtain ⟨st', he, c1, hl1, hr1, ht1, hS⟩ := ((pcs_absorb_iff rd _ _).mp hab).out hp
  obtain ⟨rfl, rfl⟩ : st = st' ∧ blk = msg * gen ^ (pairCells * p) := by simpa using he
  rw [← List.getD_eq_getElem _ 0] at ht
  obtain ⟨c2, hl2, hr2, htop0, htop1, rfl⟩ := (pcs_keccak_tail_iff hs hS _).mp ht
  obtain ⟨hc, e1, e2⟩ := hashCells_of (s := s) hl1 hr1 ht1 hl2 hr2
  exact ⟨c1 ++ c2, hc, by rw [HashTops, e2]; exact htop0, by rw [HashTops, e2]; exact htop1,
    by simp only [hashState, e1, e2]⟩

/-- **`pcs_shake` at `pairs_g = g^p` and `sel = g^s`**: the cells it reads, the tail's top limbs
zero, and the first three cells of the state it leaves. -/
theorem pcs_shake_out {rd : Reader} {msg pad : E} {p s : ℕ} {rets : List E}
    (hp : p < ordG) (hs : s < pcsTails)
    (h : coreProgram.Rel rd fn_idx% «pcs_shake» [msg, gen ^ p, gen ^ s, pad] rets) :
    ∃ cells : List E, HashCells rd msg p s cells ∧ HashTops cells p s pad ∧
      rets = [cellN (hashState cells p s pad) false 0, cellN (hashState cells p s pad) false 1,
        cellN (hashState cells p s pad) false 2] := by
  obtain ⟨-, st, blk, hab, -, s', hs', hsel, ht⟩ := (pcs_shake_iff rd _ _ _ _ _).mp h
  obtain rfl : s = s' := sel_eq hs (by simpa [stailFns] using hs') hsel
  obtain ⟨st', he, c1, hl1, hr1, ht1, hS⟩ := ((pcs_absorb_iff rd _ _).mp hab).out hp
  obtain ⟨rfl, rfl⟩ : st = st' ∧ blk = msg * gen ^ (pairCells * p) := by simpa using he
  rw [← List.getD_eq_getElem _ 0] at ht
  obtain ⟨c2, hl2, hr2, htop, rfl⟩ := (pcs_shake_tail_iff hs hS _).mp ht
  obtain ⟨hc, e1, e2⟩ := hashCells_of (s := s) hl1 hr1 ht1 hl2 hr2
  exact ⟨c1 ++ c2, hc, by rw [HashTops, e2]; exact htop, by simp only [hashState, e1, e2]⟩

/-! ## The honest hashes -/

/-- **What a hash asks of the memory beside its cells**: the reads of the two range checks, and a
record chain from the zero record whose record `j ≤ p` holds the state after the first `2 j`
blocks. -/
def HashChainAt (rd : Reader) (cells : List E) (p s : ℕ) (chain : E) : Prop :=
  AbsorbRange rd (gen ^ p) ∧ TailRange rd (gen ^ s) ∧ RecAt rd chain zeroRec ∧
    ∀ j ≤ p, RecState rd (chain * gen ^ (keccakState * j))
      (absorbChunks (2 * j) zeroState (cellsBytes (cells.take (pairCells * p))))

/-- The pairs' call and its record, from the cells and the chain. -/
private theorem absorb_of_chain {rd : Reader} {msg chain : E} {p s : ℕ} {cells : List E}
    (hp : p < ordG) (hc : HashCells rd msg p s cells) (hch : HashChainAt rd cells p s chain) :
    coreProgram.Rel rd fn_idx% «pcs_absorb» [msg, gen ^ p]
        [chain * gen ^ (keccakState * p), msg * gen ^ (pairCells * p)] ∧
      RecState rd (chain * gen ^ (keccakState * p))
        (absorbChunks (2 * p) zeroState (cellsBytes (cells.take (pairCells * p)))) ∧
      ReadsAt rd (msg * gen ^ (pairCells * p)) (cells.drop (pairCells * p)) ∧
      (cells.drop (pairCells * p)).length = tailOff (tailOdd s) + tailJ s + 1 := by
  obtain ⟨hl, hrd, ht⟩ := hc
  obtain ⟨hr, -, hz, hS⟩ := hch
  have hsplit : ReadsAt rd msg (cells.take (pairCells * p) ++ cells.drop (pairCells * p)) := by
    rwa [List.take_append_drop]
  have hl1 : (cells.take (pairCells * p)).length = pairCells * p := by
    rw [List.length_take, hl]; omega
  obtain ⟨hr1, hr2⟩ := readsAt_append.mp hsplit
  rw [hl1] at hr2
  exact ⟨(pcs_absorb_iff rd _ _).mpr (absorbM_of_pairs hp hr hz
    (pairsAt_of_states hl1 hr1 ht hS)), hS p le_rfl, hr2, by rw [List.length_drop, hl]; omega⟩

/-- **The honest `pcs_keccak`**: on cells with the top limbs the hash asks zero and a record chain
holding the pairs' states, it returns the cells of the states it leaves. -/
theorem pcs_keccak_of_out {rd : Reader} {msg pad0 pad1 chain : E} {p s : ℕ} {cells : List E}
    (hp : p < ordG) (hs : s < pcsTails) (hc : HashCells rd msg p s cells)
    (ht0 : HashTops cells p s pad0) (ht1 : HashTops cells p s pad1)
    (hch : HashChainAt rd cells p s chain) :
    coreProgram.Rel rd fn_idx% «pcs_keccak» [msg, gen ^ p, gen ^ s, pad0, pad1]
      [cellN (hashState cells p s pad0) false 0, cellN (hashState cells p s pad0) false 1,
        cellN (hashState cells p s pad1) false 0] := by
  obtain ⟨hab, hS, hr2, hl2⟩ := absorb_of_chain hp hc hch
  refine (pcs_keccak_iff rd _ _ _ _ _ _).mpr ⟨rfl, _, _, hab, hch.2.1, s,
    by simpa [ktailFns] using hs, rfl, ?_⟩
  rw [← List.getD_eq_getElem _ 0]
  exact (pcs_keccak_tail_iff hs hS _).mpr ⟨_, hl2, hr2, ht0, ht1, rfl⟩

/-- **The honest `pcs_shake`**: on cells with the top limbs the hash asks zero and a record chain
holding the pairs' states, it returns the cells of the state it leaves. -/
theorem pcs_shake_of_out {rd : Reader} {msg pad chain : E} {p s : ℕ} {cells : List E}
    (hp : p < ordG) (hs : s < pcsTails) (hc : HashCells rd msg p s cells)
    (ht : HashTops cells p s pad) (hch : HashChainAt rd cells p s chain) :
    coreProgram.Rel rd fn_idx% «pcs_shake» [msg, gen ^ p, gen ^ s, pad]
      [cellN (hashState cells p s pad) false 0, cellN (hashState cells p s pad) false 1,
        cellN (hashState cells p s pad) false 2] := by
  obtain ⟨hab, hS, hr2, hl2⟩ := absorb_of_chain hp hc hch
  refine (pcs_shake_iff rd _ _ _ _ _).mpr ⟨rfl, _, _, hab, hch.2.1, s,
    by simpa [stailFns] using hs, rfl, ?_⟩
  rw [← List.getD_eq_getElem _ 0]
  exact (pcs_shake_tail_iff hs hS _).mpr ⟨_, hl2, hr2, ht, rfl⟩

end
end LeanVM.Guest.B1.Pcs
