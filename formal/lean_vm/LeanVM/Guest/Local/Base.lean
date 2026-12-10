/-
  LeanVM.Guest.Local.Base

  What a function's run concludes from its body's semantics, and the cut facts and steps the verified emitter's
  proofs read.
-/

module

public import LeanVM.Guest.CheckSound
import LeanVM.Guest.CoreLemmas
public import LeanVM.Guest.Local.Step
import LeanVM.Parameters.Generator
import LeanVM.Parameters.Field

/-!
# A function's run

`run_of_body`: a function's run from its body's semantics with the return words
`RetW`; the cut facts a window hands on (`CutKn`); a taken jump inside the function (`jump_next`); the words a call
stores into its callee's frame (`words_eq`).
-/

namespace LeanVM.Guest.Local

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Core LeanVM.Guest.Check

public section

section Fn

variable {κ : ℕ} {L : MemoryImage κ} {free : Registers K → Vector UInt8 18} {G : Glob} {f : CompiledFunction}
  {cf : Fn} {C : Cert}
  {cert : FnId → Cert} {A : FnId → K → List E → List E → Prop} {Prog : Program}

/-- The words a function returns and what its return does: the frame's return words, back to the
caller with fewer than `k` steps left (but `main`), its post bounds after (`Check.RetWords`). -/
@[expose] def RetW (L : MemoryImage κ) (free : Registers K → Vector UInt8 18) (fp : K) (C : Cert) (nargs : ℕ)
    (main : Bool) (k : ℕ) (rs : List E) : Prop :=
  rs = frameWords L fp (2 + nargs) C.nret ∧
    (main = false → ∃ k' < k, ∃ r, retRegs L fp = some r ∧ SafeReached guestProgram L free k' r) ∧
    BndHolds L fp C.post

/-- **A function's run, from its body's semantics with the return words `RetW`**, given the
parameters' cells and whether the frame is `main`'s. -/
theorem run_of_body {main : Bool} (hfind : Prog.find? cf.id = some cf) (hκ : κ ≤ 32) {fp : K}
    (hfp : C.facts.fpOne = true → fp = 1) {k : ℕ} (hcert : cert cf.id = C)
    (hmain : main = C.facts.fpOne)
    (hparams : ∀ m (hm : m < cf.params.length), C.locs.getD cf.params[m].idx 0 = 2 + m)
    (hall : Stmt.HoldsList (RL Prog L cert A) L.read (valG L fp C) cf.body False
      (RetW L free fp C cf.params.length main k)) :
    BodyHoldsAt Prog L cert A cf.id fp (frameWords L fp 2 cf.params.length)
        (frameWords L fp (2 + cf.params.length) C.nret) ∧ BndHolds L fp C.post ∧
      (main = false → ∃ k' < k, ∃ r, retRegs L fp = some r ∧ SafeReached guestProgram L free k' r) ∧
      InMem κ fp ∧ cf.params.map (valG L fp C) = frameWords L fp 2 cf.params.length ∧
      Stmt.HoldsList (RL Prog L cert A) L.read (valG L fp C) cf.body False
        (fun rs ↦ rs = frameWords L fp (2 + cf.params.length) C.nret) := by
  obtain ⟨rs, hw, hback, hpost⟩ := (holdsList_reach cf.body hall).resolve_left id
  have hpar : cf.params.map (valG L fp C) = frameWords L fp 2 cf.params.length := by
    apply List.ext_getElem (by simp [frameWords])
    intro m h1 h2
    simp only [List.getElem_map, frameWords, List.getElem_range, valG]
    rw [hparams m (by simpa using h1)]
  have hbody : Stmt.HoldsList (RL Prog L cert A) L.read (valG L fp C) cf.body False
      (fun rs ↦ rs = frameWords L fp (2 + cf.params.length) C.nret) :=
    holdsList_mono (fun _ _ _ h ↦ h) cf.body id (fun rs h ↦ h.1) hall
  have hA : InMem κ fp := by
    cases main with
    | true =>
      have h1 : fp = 1 := hfp hmain.symm
      exact ⟨0, Nat.two_pow_pos _, by rw [h1]; simp [addressOfIndex]⟩
    | false =>
      obtain ⟨-, -, r, hr, -⟩ := hback rfl
      unfold retRegs at hr
      obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨i, hi, -⟩ := (Core.read_some_iff (by omega) L _ d).mp hd
      exact ⟨i, i.isLt, by simpa [addressOfIndex] using hi⟩
  have hval : frameVal L cert cf.id fp = valG L fp C := by rw [frameVal, hcert]
  exact ⟨⟨cf, hfind, hval ▸ hpar, hval ▸ hbody⟩, hpost, fun hm ↦ hback hm, hA, hpar, hbody⟩

end Fn

/-- The cut facts of cut `i`: its known cells, its conditional cells and its semantic relations. -/
@[expose] def CutKn {κ : ℕ} (G : Glob) (L : MemoryImage κ) (fp : K) (C : Cert) (i : ℕ) : Prop :=
  MemKnown L fp (C.cutAt i).known ∧ MemIf L fp (C.cutAt i).knownIf ∧ SemHolds G L fp (C.cutAt i).sems

variable {κ : ℕ} {L : MemoryImage κ} {free : Registers K → Vector UInt8 18} {fp : K} {code : List OffsetInstruction}
  {entry : ℕ}

theorem gp_ne_zero (e : ℕ) (fp : K) : (Sym.gp e).val fp ≠ 0 := fun h ↦
  gpow_ne_zero e (ofK_injective (h.trans ofK_zero.symm))

/-- **A taken jump to an offset of the function**: its condition a power of `g`, its target
`g^(entry + t)` in the frame. -/
theorem jump_next (hf : Fetches guestProgram entry code) {w k oc od of t e0 : ℕ}
    (hw : code[w]? = some (.jump oc od of)) (hc : CellIs L fp oc (.gp e0)) (hd : CellIs L fp od (.gp (entry + t)))
    (hfo : CellIs L fp of (.fpg 0))
    (hk : SafeReached guestProgram L free k ⟨addressOfIndex (entry + w), fp⟩) :
    ∃ k', k = k' + 1 ∧ OffHolds L free fp entry code w ∧
      SafeReached guestProgram L free k' ⟨addressOfIndex (entry + t), fp⟩ := by
  obtain ⟨k', d, f, rfl, hh, hd', hf', -, -, hs⟩ := step_taken hf hw hc (gp_ne_zero e0 fp) hk
  have hr := regs_next hd hfo hd' hf'
  simp only [Exec.Kind.Regs] at hr
  exact ⟨k', rfl, hh, hr ▸ hs⟩

/-- Cells whose words are those at `o, o + 1, …` of the frame `fp'`. -/
theorem words_eq {cs : List ℕ} {fp' : K} {o : ℕ}
    (h : ∀ i (hi : i < cs.length), ∃ v, L.read (fp * addressOfIndex cs[i]) = some v ∧
      L.read (fp' * addressOfIndex (o + i)) = some v) : cs.map (wd L fp) = frameWords L fp' o cs.length := by
  apply List.ext_getElem (by simp [frameWords])
  intro i h1 h2
  simp only [List.getElem_map, frameWords, List.getElem_range]
  obtain ⟨v, h3, h4⟩ := h i (by simpa using h1)
  rw [wd_of h3, wd_of h4]

end

end LeanVM.Guest.Local
