/-
  LeanVM.Guest.B1.Common.KSpecNone

  A node without token values: its token accesses are its callees', and it is decorated when its callees are.
-/

module

public import LeanVM.Guest.Memory.RetokOwner
public import LeanVM.Guest.CoreMode.Fam.RefKSpecDefs

/-!
# Nodes without tokens

`evAccs_noTok`: a function without token values makes no token load, so its accesses along a path are its callees'
in order. `kspec_noTok`: a valid node of such a function, `KNode` with no states, whose callees are decorated from
any states, is decorated from any states (its decoration's clauses on token values are vacuous).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

variable {P : Core.Program} {tk : FnId → V → Bool} {f : FnId} {σ : Val}

/-- **The accesses of a function without token values** are its callees'. -/
theorem evAccs_noTok (htk : ∀ v, tk f v = false) : ∀ (es : List Ev) (D : List V) (ks : List (List TokAcc)),
    (calls es).length = ks.length → evAccs tk f σ D es ks = ks.flatten
  | [], _, ks, h => by
    cases ks with
    | nil => rfl
    | cons _ _ => simp [calls] at h
  | e :: es, D, ks, h => by
    rw [evAccs]
    cases e with
    | atom a =>
      rw [calls_atom] at h
      have he : evAcc tk f σ D (.atom a) ks = ([], ks) := by
        cases a <;> simp [evAcc, htk]
      rw [he, List.nil_append]
      exact evAccs_noTok htk es _ ks h
    | inK c =>
      rw [calls_inK] at h
      exact evAccs_noTok htk es _ ks h
    | call g args rets =>
      rw [calls_call] at h
      cases ks with
      | nil => simp at h
      | cons k ks =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        simp only [evAcc, List.flatten_cons]
        rw [evAccs_noTok htk es _ ks h]
    | skip g args =>
      rw [calls_skip] at h
      cases ks with
      | nil => simp at h
      | cons k ks =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        simp only [evAcc, List.flatten_cons]
        rw [evAccs_noTok htk es _ ks h]

theorem kidsValid_length {rd : Reader} : ∀ {cs : List Call} {ks : List Tree}, Tree.KidsValid P rd σ cs ks →
    cs.length = ks.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [kidsValid_length h.2.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem accsKids_length : ∀ ks : List Tree, (Tree.accsKids P tk ks).length = ks.length
  | [] => by rw [Tree.accsKids]; rfl
  | k :: ks => by rw [Tree.accsKids, List.length_cons, accsKids_length ks, List.length_cons]

/-- **A valid node of a function without token values**: its accesses are its callees'. -/
theorem accs_noTok {bufs : List ℕ} {kids : List Tree} {rd : Reader} {args rets : List E}
    (hv : (Memory.Tree.node f σ bufs kids).Valid P rd args rets) (htk : ∀ v, tk f v = false) :
    (Memory.Tree.node f σ bufs kids).accs P tk = (Tree.accsKids P tk kids).flatten := by
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hk⟩ := hv
  rw [Tree.accs, events_node hf hw]
  exact evAccs_noTok htk es _ _ (by rw [accsKids_length]; exact kidsValid_length hk)

theorem kidsKSpec {H : K → KeccakState} {rd : Reader} (sp : V → KeccakState) :
    ∀ (cs : List Call) (ks : List Tree), Tree.KidsValid P rd σ cs ks →
      (∀ k ∈ ks, ∃ d, ∀ ins outs, k.KSpec P tk H d ins outs) → ∃ ds, Tree.KSpecKids P tk H sp cs ks ds
  | [], [], _, _ => ⟨[], by rw [Tree.KSpecKids]; trivial⟩
  | c :: cs, k :: ks, ⟨_, _, hv⟩, h => by
    obtain ⟨d, hd⟩ := h k List.mem_cons_self
    obtain ⟨ds, hds⟩ := kidsKSpec sp cs ks hv fun k' hk' => h k' (List.mem_cons_of_mem _ hk')
    exact ⟨d :: ds, by rw [Tree.KSpecKids]; exact ⟨fun _ => hd _ _, hds⟩⟩
  | [], _ :: _, hv, _ => hv.elim
  | _ :: _, [], hv, _ => hv.elim

/-- **A node without token values is decorated** when its callees are. -/
theorem kspec_noTok {bufs : List ℕ} {kids : List Tree} {rd : Reader} {args rets : List E} {H : K → KeccakState}
    (hv : (Memory.Tree.node f σ bufs kids).Valid P rd args rets) (htk : ∀ v, tk f v = false)
    (hn : KNode P tk f σ (fun _ => zeroState) [])
    (hk : ∀ k ∈ kids, ∃ d, ∀ ins outs, k.KSpec P tk H d ins outs) :
    ∃ d, ∀ ins outs, (Memory.Tree.node f σ bufs kids).KSpec P tk H d ins outs := by
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
  obtain ⟨ds, hds⟩ := kidsKSpec (fun _ => zeroState) (calls es) kids hkv hk
  refine ⟨.node (fun _ => zeroState) [] ds, fun ins outs => ?_⟩
  rw [Tree.KSpec]
  refine ⟨hn, fn, es, vs, hf, hw, ?_, ?_, ?_, ?_, hds⟩ <;> simp [htk]

end

end LeanVM.Guest.B1
