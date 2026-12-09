/-
  LeanVM.Guest.B1.Main.SphFlat

  `main_loop3`'s body before its self-call in blocks of atoms and `match`es of atom arms around its three calls, their
  flags decided; the filled entries of events with calls.
-/

module

public import LeanVM.Guest.B1.Main.SlFills
import LeanVM.Guest.B1.Sig.PopsKit
import LeanVM.KernelRfl
import Mathlib.Data.List.GetD
-- Read by the decided facts; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop3.Core

/-!
# `main_loop3`'s blocks

`main_loop3`'s body before its self-call is `l3FA`, then its three calls of `sp_layer` (`l3CallS`) with atoms `l3M1`,
`l3M2` between them, then `l3FB` (`l3_split`): blocks of atoms and `match`es of atom arms (decided). Their flags do not
depend on the arms taken (`l3F`): `l3FA`'s nine witness hints unflagged, the FORS windows' `308` hints flagged; `l3FB`'s
top window's two flagged, `sp_junk` unflagged; `l3M1`, `l3M2` hint nothing.

`freeAdjL_append`, `evMEL_call`: `FreeAdjL` and the filled entries of events appended, at an entered call.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value (gen_pow_eq_ofK)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.Ref (Tm)

@[expose] public section

variable {nrs Y X nrx cv tb bb : ℕ} {Lin : Layout}

/-! ## Events with calls -/

/-- **`FreeAdjL` of events appended**, the second beginning with no free atom. -/
theorem freeAdjL_append {fe : List (List E)} {i : ℕ} {A B : List Ev} (hA : FreeAdjL fe i A)
    (hB : FreeAdjL fe (i + (freeAtoms A).length) B) (hb : nextFree B = false) : FreeAdjL fe i (A ++ B) := by
  intro A' a B' hes ha
  have hnf : ∀ {B'' : List Ev}, B = .atom a :: B'' → False := fun h => by
    obtain ⟨msgs, tok, outs, imm, flags, rfl, hf⟩ := isFree_keccak ha
    rw [h] at hb
    simp [nextFree, hf] at hb
  rcases List.append_eq_append_iff.mp (show A ++ B = A' ++ ([.atom a] ++ B') by rw [hes]; rfl) with
    ⟨C, rfl, hC⟩ | ⟨C, hAC, hB'⟩
  · rcases C with _ | ⟨c, C⟩
    · exact (hnf (by simpa using hC)).elim
    · have h := hB (c :: C) a B' (by rw [hC]; simp) ha
      refine ⟨?_, by rw [freeAtoms_append', List.length_append, ← Nat.add_assoc]; exact h.2⟩
      obtain ⟨S, hS⟩ := h.1
      exact ⟨S, by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hS⟩
  · rcases C with _ | ⟨c, C⟩
    · exact (hnf (by simpa using hB'.symm)).elim
    · simp only [List.cons_append, List.cons.injEq] at hB'
      obtain ⟨rfl, rfl⟩ := hB'
      exact hA A' a C (by rw [hAC]) ha

/-- Events without atoms have their free atoms after their hints. -/
theorem freeAdjL_noAtom {fe : List (List E)} {i : ℕ} {T : List Ev} (hT : ∀ e ∈ T, ∀ a, e ≠ .atom a) :
    FreeAdjL fe i T := by
  intro A a B hes _
  exact absurd rfl (hT (.atom a) (by rw [hes]; simp) a)

theorem nextFree_call {f : FnId} {a r : List V} {B : List Ev} : nextFree (.call f a r :: B) = false := rfl

theorem freeAtoms_call {f : FnId} {a r : List V} {B : List Ev} :
    freeAtoms (.call f a r :: B) = freeAtoms B := by
  rw [freeAtoms_cons]; rfl

theorem calls_call {f : FnId} {a r : List V} {B : List Ev} :
    calls (.call f a r :: B) = ⟨f, a, r, true⟩ :: calls B := rfl

/-- **The filled entries at an entered call**: its callee's. -/
theorem evMEL_call {rd : Reader} {σ : Val} {fe : List (List E)} {Dk : ℕ → List MarkE} {f : FnId} {a r : List V}
    {B : List Ev} (n i : ℕ) : evMEL rd σ fe Dk n i (.call f a r :: B) = Dk n ++ evMEL rd σ fe Dk (n + 1) i B := by
  rw [evMEL]
  rfl

theorem zip_replicate_right {α β : Type} (b : β) : ∀ l : List α, l.zip (List.replicate l.length b) = l.map (·, b)
  | [] => rfl
  | x :: l => by rw [List.length_cons, List.replicate_succ, List.zip_cons_cons, zip_replicate_right b l]; rfl

theorem zip_replicate_both {α β : Type} (a : α) (b : β) :
    ∀ n : ℕ, (List.replicate n a).zip (List.replicate n b) = List.replicate n (a, b)
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, List.replicate_succ, List.zip_cons_cons, zip_replicate_both a b n]; rfl

/-- **Entries all flagged** filled with the first entries of `fe`. -/
theorem assignL_replicate_true (S : String) :
    ∀ (n : ℕ) (fe : List (List E)), n ≤ fe.length →
      assignL fe (List.replicate n ((S, []), true)) = (fe.take n).map fun e => (S, e)
  | 0, _, _ => rfl
  | n + 1, e :: fe, h => by
    rw [List.replicate_succ, assignL, List.headD_cons, List.tail_cons,
      assignL_replicate_true S n fe (by simpa using h)]
    rfl
  | n + 1, [], h => by simp at h

/-- The entries of atoms then a call, the call's spliced in. -/
theorem splice_atoms_call {rd : Reader} {σ : Val} (as : List Atom) {f : FnId} {a r : List V} (R : List Ev)
    (k : List Pop) (ks : List (List Pop)) :
    splice rd σ (as.map Ev.atom ++ .call f a r :: R) (k :: ks) =
      evPops rd σ (as.map Ev.atom) ++ (k ++ splice rd σ R ks) := by
  rw [show k :: ks = [] ++ (k :: ks) from rfl, splice_append _ _ [] _ (by rw [calls_atoms]; rfl),
    splice_nil_of_calls _ (calls_atoms _)]
  rfl

theorem nextFree_atoms_append {as : List Atom} {R : List Ev} (ha : headFreeA as = false) (hR : nextFree R = false) :
    nextFree (as.map Ev.atom ++ R) = false := by
  rcases as with _ | ⟨a, as⟩
  · exact hR
  · rw [List.map_cons, List.cons_append, ← ha]
    cases a <;> rfl

/-- Atoms flagging nothing pop nothing. -/
theorem evPops_noFlags {rd : Reader} {σ : Val} {as : List Atom} (h : flagsA as = []) :
    evPops rd σ (as.map Ev.atom) = [] := by
  have h1 := popsFA_fst (rd := rd) (σ := σ) as
  have h2 := popsFA_snd (rd := rd) (σ := σ) as
  rw [h] at h2
  rw [← h1, List.map_eq_nil_iff.mp h2]
  rfl

/-! ## `main_loop3`'s blocks -/

/-- `main_loop3`'s body before its self-call. -/
noncomputable def l3Flat : List Stmt := l3PreT ++ Sig.sphSeg ++ l3PostA

/-- The block before the calls. -/
noncomputable def l3FA : List Stmt := l3Flat.take 487

/-- The atoms between the first two calls. -/
noncomputable def l3M1 : List Stmt := (l3Flat.drop 488).take 9

/-- The atoms between the last two calls. -/
noncomputable def l3M2 : List Stmt := (l3Flat.drop 498).take 12

/-- The block after the calls. -/
noncomputable def l3FB : List Stmt := l3Flat.drop 511

/-- Call `l`'s statement. -/
noncomputable abbrev l3CallS (l : ℕ) : Stmt := .call (l3CallOf l).f (l3CallOf l).args (l3CallOf l).rets

theorem l3_split : l3Flat = l3FA ++ l3CallS 0 :: (l3M1 ++ l3CallS 1 :: (l3M2 ++ l3CallS 2 :: l3FB)) := by
  kernel_rfl

/-- **The flags of `main_loop3`'s arms**, whatever the arm: a FORS tree's low window's its secret's and its first
`spHalf` siblings', its high window's its other siblings', the top window's its two siblings'. -/
def l3F (x : V) (_ : ℕ) : List Bool :=
  if Sig.sphvFw ≤ x.idx ∧ x.idx < Sig.sphvFw + 2 * Sig.spTrees then
    (if (x.idx - Sig.sphvFw) % 2 = 0 then List.replicate 6 true else List.replicate 5 true)
  else if x.idx = Sig.sphvWin + 3 then List.replicate 2 true else []

theorem l3_okA : flagsOkP l3F none l3FA = true := by decide +kernel

theorem l3_okM1 : flagsOkP l3F none l3M1 = true := by decide +kernel

theorem l3_okM2 : flagsOkP l3F none l3M2 = true := by decide +kernel

theorem l3_okB : flagsOkP l3F none l3FB = true := by decide +kernel

theorem l3_piecesA : piecesP l3FA = List.replicate 9 (.inl [false]) ++
    (List.range (2 * Sig.spTrees)).map (fun i => .inr (.n (Sig.sphvFw + i))) := by decide +kernel

theorem l3_piecesB : piecesP l3FB = [.inr (.n (Sig.sphvWin + 3)), .inl [false]] := by decide +kernel

theorem l3_piecesM : piecesP l3M1 = [] ∧ piecesP l3M2 = [] := by decide +kernel

theorem l3_matchesA : topMatchesF l3FA = (List.range (2 * Sig.spTrees)).map (fun i => (.n (Sig.sphvFw + i), 32)) := by
  decide +kernel

theorem l3_matchesB : topMatchesF l3FB = [(.n (Sig.sphvWin + 3), 256)] := by decide +kernel

theorem l3_matchesM : topMatchesF l3M1 = [] ∧ topMatchesF l3M2 = [] := by decide +kernel

theorem l3_nextTop : nextTop l3FA = false ∧ nextTop l3M1 = false ∧ nextTop l3M2 = false ∧ nextTop l3FB = false := by
  decide +kernel

/-- The selectors' terms: the FORS windows', the top window's. -/
def l3SelTerms : List (ℕ × Tm Sig.SphName) :=
  (List.range (2 * Sig.spTrees)).map (fun i => (Sig.sphvFw + i, .v (.fw i))) ++ [(Sig.sphvWin + 3, .v (.win 3))]

theorem l3_selTerms : Sig.termsOk Sig.sphMap l3SelTerms = true := by decide +kernel

theorem l3_selRange : (l3SelTerms.all fun p => Sig.sphLo ≤ p.1 && p.1 < Sig.sphHi) = true := by decide

theorem l3_sel {σ : Val} {ρ : Sig.SphName → E} {k : ℕ} {t : Tm Sig.SphName} (h : (k, t) ∈ l3SelTerms) :
    Sig.sphPatch σ ρ (.n k) = t.eval ρ := by
  have hb : Sig.sphLo ≤ k ∧ k < Sig.sphHi := by simpa using List.all_eq_true.mp l3_selRange _ h
  rw [Sig.sphPatch, ite_eq_left ⟨rfl, rfl, hb.1, hb.2⟩]
  exact Sig.termsOk_sound l3_selTerms ρ h

theorem l3_flagsA (c : V → ℕ) : evalP l3F c (piecesP l3FA) = List.replicate 9 false ++ List.replicate 308 true := by
  rw [l3_piecesA]
  have e : (List.range (2 * Sig.spTrees)).flatMap (fun i => l3F (.n (Sig.sphvFw + i)) (c (.n (Sig.sphvFw + i)))) =
      List.replicate 308 true := by
    have : ∀ i ∈ List.range (2 * Sig.spTrees), l3F (.n (Sig.sphvFw + i)) (c (.n (Sig.sphvFw + i))) =
        l3F (.n (Sig.sphvFw + i)) 0 := fun _ _ => rfl
    rw [Sig.flatMap_congr' this]
    decide +kernel
  simp only [evalP, List.flatMap_append, List.flatMap_map, e]
  rfl

theorem l3_flagsB (c : V → ℕ) : evalP l3F c (piecesP l3FB) = [true, true, false] := by
  rw [l3_piecesB]
  rfl

end
end LeanVM.Guest.B1.Main
