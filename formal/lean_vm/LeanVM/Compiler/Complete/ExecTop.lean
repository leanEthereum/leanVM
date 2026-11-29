/-
  LeanVM.Compiler.Complete.ExecTop

  The tracked run of a whole program (`TrackedRunStmt`) from the instances' (`FnTrackedStmt`) and
  the jump tables' prologue (`PrologueStmt`).
-/

module

public import LeanVM.Compiler.Complete.ExecTrack
public import LeanVM.Compiler.Complete.ProgramCoreDone

/-!
# The whole tracked run

`tracked_run_of`: the run's temporaries re-chosen with the words `X` of `ExecHyps` joining the words
they read (`honestAt_of_coreX`), the re-chosen run is honest and its honest memory extended by `X`
(`Guest.Memory.honestX`) covers its honest writes; `program_complete_covers` runs `main` on that
memory and the prologue (`__jump_tables`' `SET`s, `PrologueStmt`) before it,
counted; the reference run from the initial registers is the prologue's tracked segment, which
writes the tables' cells, then `main`'s instance's (`inst_tracked`) from the track the prologue
leaves, which holds `InstPre` at the root (the bump pointer at `main`'s frame, which is
`a.mainFrame`); a tracked segment to the final registers covers every reference run there
(`TSeg.final_le`, `TRun.mono`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

/-- **The jump tables' prologue**: on any memory covering the honest writes of a run,
`__jump_tables`' `SET`s run from the initial registers to `main`'s entry at frame `g^0`, counted,
and, with no hint at them, as a tracked segment writing the tables' cells from any track. -/
def PrologueStmt : Prop :=
  ∀ {κ₀ : ℕ} (W : World κ₀), W.Compiled → ∀ (hdr : E × E) (rd : Reader) (T : Tree),
    T.name = "main" → HonestAt W.core W.fsB W.hdrB W.cellsB hdr T W.cellB rd [] [] →
    ∀ {κ : ℕ} (L : MemoryImage κ), LeanVM.Guest.Memory.Covers W.core W.fsB W.hdrB W.cellsB hdr T L →
    Core.RunC W.prog L Registers.initial ⟨addressOfIndex (W.ent "main"), 1⟩ (prologueOps W) ∧
    ∀ (adv : Advice) (C : LeanVM.Prover.Exec.Ctx), LeanVM.Prover.Exec.Ctx.of W.prog adv = .ok C →
      (∀ i < W.slots.size, C.hints[i]? = some []) → ∀ a : Track,
      TSeg W.prog L C W.slots.size 0 0 a (W.ent "main") 0 (a.addRun W.layout.tablesBase W.slots.size)

section Lemmas

variable {κ : ℕ} {prog : LeanIsaProgram} {img : MemoryImage κ} {C : LeanVM.Prover.Exec.Ctx}

/-- A tracked run of more steps tracks fewer. -/
theorem TRun.mono {j pc fp : ℕ} {a : Track} (h : TRun prog img C j pc fp a) :
    ∀ {i}, i ≤ j → TRun prog img C i pc fp a := by
  induction h with
  | halt => intro i hi; obtain rfl : i = 0 := by omega
            exact .halt
  | step hop hh ho _ ih =>
      intro i hi
      cases i with
      | zero => exact .halt
      | succ i => exact .step hop hh ho fun pc' fp' hs hpc hfp => ih pc' fp' hs hpc hfp (by omega)

/-- **A tracked segment to the final registers passes them**: the reference run from its start
reaches them within its steps. -/
theorem TSeg.final_le {n pc fp pc' fp' : ℕ} {a a' : Track}
    (h : TSeg prog img C n pc fp a pc' fp' a')
    (hf : (⟨g ^ pc', g ^ fp'⟩ : Registers K) = Registers.final prog) :
    ∃ k ≤ n, run prog img k ⟨g ^ pc, g ^ fp⟩ = some (Registers.final prog) := by
  induction h with
  | refl => exact ⟨0, le_rfl, by rw [← hf]; rfl⟩
  | @step n pc fp pc1 fp1 _ _ _ _ _ _ _ _ _ _ hs _ _ _ ih =>
      obtain ⟨k, hk, hr⟩ := ih hf
      by_cases hfin : (⟨g ^ pc, g ^ fp⟩ : Registers K) = Registers.final prog
      · exact ⟨0, Nat.zero_le _, by rw [← hfin]; rfl⟩
      · refine ⟨k + 1, by omega, ?_⟩
        simp only [run, hfin, ↓reduceIte, hs]
        exact hr

end Lemmas

/-- `a.mainFrame` is `main`'s frame in the layout. -/
theorem mainFrame_eq {p : List TracedFn} {a : Assembled} (h : compileTraced p = .ok a)
    {κ₀ : ℕ} {W : World κ₀} (hp : W.p = withConstTable p)
    (hl : lowerProgram W.p = .ok (W.fns, W.slots)) :
    a.mainFrame = W.layout.frame.getD "main" 0 := by
  obtain ⟨fns, slots, fns', hlo, hk, rfl⟩ := compileTraced_code h
  rw [← hp, hl] at hlo
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hlo)
  have hd := map_dropHints_of_opsKey hk
  have key : ∀ fs : List Lowered, (assemble fs W.slots).mainFrame =
      (layout (withTables fs W.slots).1 (withTables fs W.slots).2).1.frame.getD "main" 0 := by
    intro fs
    rw [assemble_def]
    unfold assembleAt
    split
    rfl
  have e : ∀ fs : List Lowered, layout (withTables fs W.slots).1 (withTables fs W.slots).2 =
      layout (withTables (fs.map Lowered.dropHints) W.slots).1
        (withTables (fs.map Lowered.dropHints) W.slots).2 := by
    intro fs
    rw [withTables_dropHints, layout_dropHints]
  rw [key, e fns', hd, ← e W.fns]
  rfl

/-- **The whole tracked run**, from the instances' and the prologue's. -/
theorem tracked_run_of (hA : FnTrackedStmt) (hP : PrologueStmt) : TrackedRunStmt := by
  intro hB hC hD p a hp κ₀ W hWp hW hs keyed hdr T M hR streams hE
  obtain ⟨hsz, hprog⟩ := compileTraced_program hp hWp (compileChecked_ok hW).1
  have hP' : a.program W.logSize W.hl = W.prog := hprog W.logSize W.hl
  have hWc : W.Compiled := compiled_of_checked hW (hsz.symm.trans hs)
  have hCond := (compileChecked_ok hW).2 W rfl
  obtain ⟨X, hXw, hXe⟩ := hE.ext
  obtain ⟨ν, rd, hH, hHX⟩ := honestAt_of_coreX hWc hCond (hdrB_keeps W) hR.valid hR.bufs hR.placed
    hR.loads hR.hdr0 hR.hdr1 hR.size hR.eqns X hXw
  set L := honestXT W hdr T ν X with hLdef
  have hL : LeanVM.Guest.Memory.Covers W.core W.fsB W.hdrB W.cellsB hdr (reT W T ν) L := hHX.covers
  have hT' : (reT W T ν).name = "main" := by rw [reT, name_retemp]; exact hR.main
  have htot : (reT W T ν).total W.fsB = T.total W.fsB := total_retemp _ _
  obtain ⟨c1, hc1, hle1⟩ := program_complete_covers W hWc hCond keyed hdr rd (reT W T ν) hT' hH L hL
  obtain ⟨hc0, hseg0⟩ := hP W hWc hdr rd (reT W T ν) hT' hH L hL
  obtain ⟨hx, hst⟩ := hXe ν rd hHX
  have hm := hE.moded ν
  have hhr := hE.heapRuns ν
  have hdy := hE.dynBufs ν
  -- the root instance
  obtain ⟨I, rest, hins, hIt, hIfp, hIcur, hIhdr⟩ := head_insts (fs := W.fsB) (lp := W.core.loop)
    (H := W.hdrB) (reT W T ν) (0, (reT W T ν).block W.fsB W.core.loop) hdr
  have hI : I ∈ honestInsts W.core W.fsB W.hdrB hdr (reT W T ν) := by
    rw [honestInsts, hins]; exact List.mem_cons_self
  have hread : L.read (addressOfIndex 0) = some hdr.1 ∧ L.read (addressOfIndex 1) = some hdr.2 := by
    have := hL.read_hdr hH.toHonest hI
    rw [hIfp, hIhdr] at this
    simpa only [addressOfIndex, ← pow_add, Nat.zero_add] using this
  -- `main` and its frame
  have hv : (reT W T ν).Valid W.core rd [] [] := hH.toHonest.valid
  rcases hTc : reT W T ν with ⟨f, σ, bufs, kids⟩ | ⟨f, σ⟩
  · rw [hTc] at hv hT'
    obtain ⟨fn, hf, -, es, vs, hw, -, -, -⟩ := hv
    obtain ⟨tf, htf, rfl, hnm⟩ := core_find hf
    have hf' : f = "main" := hT'
    subst hf'
    have hloop : W.core.loop "main" = false := by
      rw [Program.loop_of_find? hf, ← (hCond tf htf).loopNamed, hnm]
      decide
    have hfsB : W.fsB "main" = W.layout.frame.getD "main" 0 := World.fsB_of_find ⟨tf, htf, hnm⟩
    have hmf : a.mainFrame = (reT W T ν).block W.fsB W.core.loop := by
      rw [mainFrame_eq hp hWp (compileChecked_ok hW).1, hTc, block_node]
      simp only [nodeBlock, hloop, Bool.false_eq_true, ↓reduceIte, add_zero, hfsB]
    have hmfT : a.mainFrame ≤ (reT W T ν).total W.fsB := by
      rw [hmf, hTc, block_node, total_node]
      simp only [nodeBlock, hloop, Bool.false_eq_true, ↓reduceIte, add_zero]
      omega
    have hU := le_two_pow_logMem ((reT W T ν).total W.fsB)
    have hκ : logMem ((reT W T ν).total W.fsB) ≤ 28 := by rw [htot]; exact hR.log28
    have hU28 : 2 ^ logMem ((reT W T ν).total W.fsB) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) hκ
    refine ⟨ν, L, prologueOps W + c1, ?_, fun op => ?_, hread.1, hread.2, ?_, ?_⟩
    · rw [hP']; exact hc0.trans hc1
    · have := hle1 op
      simp only [Pi.add_apply]
      omega
    · have : a.mainFrame = W.fsB "main" := by
        rw [hmf, hTc, block_node]
        simp only [nodeBlock, hloop, Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [this]; exact hR.frame
    · intro C n hCtx hrun
      have hpro := ((hB p a hp W hWp hW hs).2 streams C hCtx).1
      rw [hP'] at hCtx hrun ⊢
      set a0 : Track := ⟨(· < 2), a.mainFrame, fun _ ↦ 0⟩ with ha0
      have hseg := hseg0 (advOf a streams) C hCtx hpro a0
      have hIt' : I.t = .node "main" σ bufs kids := by rw [hIt, hTc]
      have hIT := inst_tracked (T := reT W T ν) hA hB hC hD hp hWp hW hs
        (by rw [reT, name_retemp]; exact hR.main) hH hL hκ (by rw [htot]; exact hR.total28) hm hx hst
        (by rw [htot]; exact hhr) hdy (by rw [hP']; exact hCtx) _ I hI (Nat.lt_succ_self _) "main" σ bufs
        kids hIt' [] [] []
      have hpre : InstPre W (reT W T ν) L C I [] [] (a0.addRun W.layout.tablesBase W.slots.size) := by
        refine ⟨?_, fun _ => rfl, ?_, ?_, ?_, fun hn => absurd (by rw [hIt']; rfl) hn⟩
        · show a.mainFrame = I.cur
          rw [hIcur, hmf]
        · intro tf' _ hn' c hc
          have hmb : (tf'.core.name == "main") = true := by rw [hn', hIt']; rfl
          have hc' : c < 2 := by
            simp only [entryS, hmb, ↓reduceIte] at hc
            rcases MSt.has_addRun.mp hc with ⟨-, h2⟩ | h
            · simpa using h2
            · simp [MSt.has, NMap.contains] at h
          exact Or.inl (by rw [hIfp, Nat.zero_add]; exact hc')
        · intro s' hs'
          exact Or.inr ⟨by omega, by omega⟩
        · intro x b hx hx' hb
          have hb2 : b < 2 := by
            have hlt : b < 2 ^ 64 - 1 := by omega
            rcases hx with rfl | rfl | ⟨_, hm', _⟩ | ⟨_, hm', _⟩
            · have := gpow_injOn (show b ∈ Set.Iio (2 ^ 64 - 1) from hlt)
                (show (0 : ℕ) ∈ Set.Iio (2 ^ 64 - 1) by simp) hx'.symm
              omega
            · have := gpow_injOn (show b ∈ Set.Iio (2 ^ 64 - 1) from hlt)
                (show (1 : ℕ) ∈ Set.Iio (2 ^ 64 - 1) by simp) hx'.symm
              omega
            · exact absurd hm' (List.not_mem_nil)
            · exact absurd hm' (List.not_mem_nil)
          exact Or.inl hb2
      obtain ⟨m, pc', fp', a', hsegI, hfin, -⟩ := hIT (fun _ hs => absurd hs List.not_mem_nil)
        ⟨[], by rw [hIt, hTc]; simp⟩ ⟨[], by rw [hIt]; simp⟩ _ hpre
      rw [hIt', hIfp] at hsegI hfin
      simp only [Tree.name, ↓reduceIte] at hsegI hfin
      have hall := hseg.trans hsegI
      have hops : C.ops.size ≤ 2 ^ 63 := by
        rw [(ctx_of_spec hCtx).1]
        exact (Nat.pow_le_pow_right (by norm_num) W.prog.logSize_le).trans (by unfold maxLogBytecode; norm_num)
      have ht := TSeg.trun hops hall TRun.halt
      obtain ⟨k, hk, hrk⟩ := hall.final_le hfin
      have hinit : (⟨g ^ 0, g ^ 0⟩ : Registers K) = Registers.initial := by
        simp only [pow_zero]; rfl
      rw [hinit] at hrk
      obtain rfl := run_final_unique hrun hrk
      exact TRun.mono ht (by omega)
  · rw [hTc] at hv
    exact hv.elim

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.tracked_run_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.tracked_run_of
