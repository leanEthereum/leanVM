/-
  LeanVM.Compiler.Complete.Fn

  The emitted code of every function of a compiled program runs where its path's instructions
  hold: `fnComplete`, `FnCompleteStmt`.
-/

module

public import LeanVM.Compiler.Complete.Run
public import LeanVM.Compiler.Sound.Main

/-!
# The run of a function

`fnComplete` closes emission's completeness over a compiled program: a function's placement is
one of the program's (`fnAt_of_placedAs`, `Sound/Program.lean`), its code is loaded at its entry in the program's own
site (`cplSite_eq`, `loaded_of_assemble`), its body's instructions are its placed body's
(`FnAt.code`), so `block_runs` runs it; the body ends at the frame's return or, for `main`, at
the closing jump, whose target is the final registers (`halt_final`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-! ## The loop table -/

theorem loopTable_go_name : ∀ (fns : List TracedFn) (t : Loops) (g : FnId) (x : LoopInfo),
    (fns.foldl (fun table tf => if isLoopName tf.name then
      table.insert tf.core.id ⟨tf.loop.1, tf.loop.2, tf.consts⟩ else table) t)[g]? = some x →
    t[g]? = some x ∨ ∃ tf ∈ fns, tf.core.id = g ∧ isLoopName tf.name = true
  | [], _, _, _, h => Or.inl h
  | tf :: fns, t, g, x, h => by
      rw [List.foldl_cons] at h
      rcases loopTable_go_name fns _ g x h with h' | ⟨tf', htf', hid, hl⟩
      · split at h'
        · next hl =>
          rw [KMap.getElem?_insert] at h'
          split at h'
          · next he => exact Or.inr ⟨tf, List.mem_cons_self, he.symm, hl⟩
          · exact Or.inl h'
        · exact Or.inl h'
      · exact Or.inr ⟨tf', List.mem_cons_of_mem _ htf', hid, hl⟩

/-- **A function the loop table has is a loop helper by its name**, the functions' ids being
distinct. -/
theorem isLoopName_of_registered {fns : List TracedFn} (hnd : (fns.map (·.core.id)).Nodup)
    {tf : TracedFn} (htf : tf ∈ fns)
    (h : ((loopTable fns)[tf.core.id]?).any (·.registered) = true) : isLoopName tf.name = true := by
  cases hx : (loopTable fns)[tf.core.id]? with
  | none => rw [hx] at h; cases h
  | some x =>
    unfold loopTable at hx
    rcases loopTable_go_name fns {} _ x hx with h' | ⟨tf', htf', hid, hl⟩
    · simp at h'
    · rw [← List.inj_on_of_nodup_map hnd htf' htf hid]
      exact hl

theorem loopTable_go_contains : ∀ (fns : List TracedFn) (t : Loops) (g : FnId),
    (t.contains g = true ∨ ∃ tf ∈ fns, tf.core.id = g ∧ isLoopName tf.name = true) →
    (fns.foldl (fun table tf => if isLoopName tf.name then
      table.insert tf.core.id ⟨tf.loop.1, tf.loop.2, tf.consts⟩ else table) t).contains g = true
  | [], _, _, h => h.resolve_right (by simp)
  | tf :: fns, t, g, h => by
      rw [List.foldl_cons]
      refine loopTable_go_contains fns _ g ?_
      rcases h with h | ⟨tf', htf', hid, hl⟩
      · left
        split
        · rw [KMap.contains_eq_isSome, KMap.getElem?_insert]
          split
          · rfl
          · exact h
        · exact h
      · rcases List.mem_cons.mp htf' with rfl | htf'
        · left
          rw [ite_eq_left hl, KMap.contains_eq_isSome, KMap.getElem?_insert, ite_eq_left hid.symm]
          rfl
        · exact Or.inr ⟨tf', htf', hid, hl⟩

/-- **The loop table has a function exactly when a function of that id is a loop helper by its
name.** -/
theorem loopTable_contains {fns : List TracedFn} {g : FnId} :
    (loopTable fns).contains g = true ↔ ∃ tf ∈ fns, tf.core.id = g ∧ isLoopName tf.name = true := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
    unfold loopTable at hx
    rcases loopTable_go_name fns {} g x hx with h' | h'
    · simp at h'
    · exact h'
  · intro h
    exact loopTable_go_contains fns {} g (Or.inr h)

/-! ## A function's run -/

variable {κ : ℕ} {W : World κ}

/-- A function's site in the program is the one its code is loaded at. -/
theorem cplSite_eq (hW : W.Compiled) {tf : TracedFn} {pf : Placed} {pre post : List Lowered}
    {f : Lowered} (hat : FnAt W tf pf pre post f) :
    World.cplSite W tf.core.id =
      siteOf W.L W.fns W.slots pre f (fun _ _ => True) (fun _ _ => True) := by
  obtain ⟨hent, -, -⟩ := hat.entry hW
  have hfr : W.layout.frame.getD tf.core.id 0 = f.frameSize := by
    have := layout_frame (withTables W.fns W.slots).2 (World.nodup hW) hat.split
    rw [World.layout, layoutOf, KMap.getD_eq_getD_getElem?, ← hat.name, this]
    rfl
  unfold World.cplSite siteOf
  rw [hent, hfr]
  rfl

/-- **A registered loop helper's frame in the layout is its placed frame**: `main` is no loop
helper. -/
theorem frame_of_loopH (hW : W.Compiled) {tf : TracedFn} {pf : Placed} (_ : tf ∈ W.p)
    (hpa : World.PlacedAs W tf pf)
    (hreg : ((loopTable W.p)[tf.core.id]?).any (·.registered) = true) :
    (World.cplSite W tf.core.id).frame = pf.fn.frameSize :=
  World.layout_frame_fn hW hpa fun h => by
    rw [h, hW.mainNoLoop] at hreg
    cases hreg

/-- `main`'s closing jump goes to the halting slot. -/
theorem halt_final (hW : W.Compiled) {d : E}
    (hd : d = OffsetInstruction.immediateWord (W.layout.pow W.layout.sentinel) 0 0) :
    d.limb 0 = W.prog.pcFinal := by
  have hsize : W.layout.sentinel = 2 ^ W.logSize - 1 := by
    have h2 := hW.size
    rw [assemble_def, assembleAt_size] at h2
    rw [World.layout, layoutOf, layout_sentinel, h2]
  have hlt : 2 ^ W.logSize - 1 < u128Bound := by
    have := W.logSize_le
    unfold u128Bound
    omega
  have hp : W.layout.PowOk := layout_gpow _ _
  rw [hd, hsize, Layout.immediateWord_pow hp hlt, limb_ofK]
  rfl

/-- **The emitted code of a function runs**, counted, where its path's instructions hold. -/
theorem fnComplete (hW : W.Compiled) {tf : TracedFn} (htf : tf ∈ W.p) : World.FnComplete W tf := by
  intro pf hpa fp hmain σ kids hcb
  obtain ⟨pre, post, f, hat⟩ := fnAt_of_placedAs hW htf hpa
  have hL := loaded_of_assemble W.L (World.nodup hW) hat.split W.hl hW.size (fun _ _ => True)
    (fun _ _ => True)
  rw [← cplSite_eq hW hat] at hL
  have hcode : CodeAt (opsOf f.code) 0 (blockOps pf.fn.body 0) := by
    rw [hat.code]
    exact codeAt_self _
  obtain ⟨c, ks', hc, halt⟩ := block_runs (σ := σ) (fp := addressOfIndex fp) hL pf.fn.body
    tf.core.body 0 kids _ _ _ _ hcode hcb
  have hcnt : ∀ op, c op ≤ pathOps σ tf pf op + (kids.map (·.2 op)).sum := fun op => by
    have := hc op
    unfold ksum at this
    unfold pathOps
    omega
  rcases halt with ⟨-, -, hn⟩ | ⟨-, -, -, -, hk⟩ | ⟨r, hr, hrr, hk⟩ | ⟨d, f', hr, hd, hf, hk⟩
  · exact hn.elim
  · exact hk.elim
  · refine ⟨r, c, ?_, hr, hcnt⟩
    simp only [hk, ↓reduceIte]
    exact hrr
  · refine ⟨_, c, ?_, hr, hcnt⟩
    simp only [hk, ↓reduceIte]
    obtain rfl := hmain hk
    rw [hf]
    simp only [Registers.final, halt_final hW hd, limb_ofK, fpFinal]
    simp

/-- **`fnComplete`, for every function of every compiled program.** -/
theorem fnCompleteStmt : FnCompleteStmt := fun _ hW _ htf => fnComplete hW htf

end

/-- info: 'LeanVM.Compiler.Complete.fnCompleteStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.fnCompleteStmt

end LeanVM.Compiler.Complete
