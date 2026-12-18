/-
  LeanVM.Compiler.Complete.ExecFnOk

  What one instance's tracked walk assumes (`IW.Ok`), built from the pipeline (`compileTraced`,
  `hoistFn`), the pieces B, C and D/E, and the honest memory of a run.
-/

module

public import LeanVM.Compiler.Complete.ExecWalk
public import LeanVM.Compiler.Complete.ExecTable
public import LeanVM.Compiler.Complete.Fn
public import LeanVM.Compiler.Complete.ProgRun
public import LeanVM.Compiler.Complete.CoreHonest
public import LeanVM.Compiler.Complete.Reserve

/-!
# The walk's assumptions at an instance

* The hoisted code (`hoistFn`, as `compileTraced` runs it) is laid out in the assembled program at
  the function's entry (`code_table`): loaded there, its instructions' offsets below `2^28` (the
  pipeline's `checkCode`), so the executor's instruction at each is the labelled one (`lopOf_exec`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-! ## The code -/

theorem gpow_eq28 {a b : ℕ} (ha : a < 2 ^ 28) (hb : b < 2 ^ 28) (h : g ^ a = g ^ b) : a = b :=
  LeanVM.Prover.Exec.gpow_inj (by omega) (by omega) h

/-- **The executor's instruction of a labelled one** whose offsets are below `2^28`. -/
theorem lopOf_exec {lay : Layout} {pc0 S : ℕ} {o : LOp} {op : LeanVM.Prover.Exec.Op}
    (hoff : offsetsOkB (resolveOp lay pc0 S o) = true)
    (h : LeanVM.Prover.Exec.OpOf (resolveOp lay pc0 S o).toLeanIsaInstruction op)
    (hsm : LeanVM.Prover.Exec.OpSmall op) : LeanVM.Compiler.OpOf o op := by
  cases o with
  | mulNextFrame a b c =>
    cases op <;> simp only [resolveOp, OffsetInstruction.toLeanIsaInstruction,
      LeanVM.Prover.Exec.OpOf] at h
    simp only [resolveOp, offsetsOkB, decide_eq_true_eq] at hoff
    obtain ⟨h1, h2, -⟩ := h
    obtain ⟨s1, s2, -⟩ := hsm
    rw [gpow_eq28 s1 hoff.1 h1, gpow_eq28 s2 hoff.2.1 h2]
    exact .mulNextFrame
  | setNextFrame c c0 c1 c2 =>
    cases op <;> simp only [resolveOp, OffsetInstruction.toLeanIsaInstruction,
      LeanVM.Prover.Exec.OpOf] at h
    exact .setNextFrame
  | set o k =>
    cases op <;> simp only [resolveOp, OffsetInstruction.toLeanIsaInstruction,
      LeanVM.Prover.Exec.OpOf] at h
    simp only [resolveOp, offsetsOkB, decide_eq_true_eq] at hoff
    rw [gpow_eq28 hsm hoff h.1]
    exact .set
  | xor a b c =>
    cases op <;> simp only [resolveOp, OffsetInstruction.toLeanIsaInstruction,
      LeanVM.Prover.Exec.OpOf] at h
    simp only [resolveOp, offsetsOkB, decide_eq_true_eq] at hoff
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨s1, s2, s3⟩ := hsm
    rw [gpow_eq28 s1 hoff.1 h1, gpow_eq28 s2 hoff.2.1 h2, gpow_eq28 s3 hoff.2.2 h3]
    exact .xor
  | mul a b c =>
    cases op <;> simp only [resolveOp, OffsetInstruction.toLeanIsaInstruction,
      LeanVM.Prover.Exec.OpOf] at h
    simp only [resolveOp, offsetsOkB, decide_eq_true_eq] at hoff
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨s1, s2, s3⟩ := hsm
    rw [gpow_eq28 s1 hoff.1 h1, gpow_eq28 s2 hoff.2.1 h2, gpow_eq28 s3 hoff.2.2 h3]
    exact .mul
  | deref a b c m =>
    cases op <;> simp only [resolveOp, OffsetInstruction.toLeanIsaInstruction,
      LeanVM.Prover.Exec.OpOf] at h
    simp only [resolveOp, offsetsOkB, decide_eq_true_eq] at hoff
    obtain ⟨h1, h2, h3, rfl⟩ := h
    obtain ⟨s1, s2, s3⟩ := hsm
    rw [gpow_eq28 s1 hoff.1 h1, gpow_eq28 s2 hoff.2.1 h2, gpow_eq28 s3 hoff.2.2 h3]
    exact .deref
  | jump a b c =>
    cases op <;> simp only [resolveOp, OffsetInstruction.toLeanIsaInstruction,
      LeanVM.Prover.Exec.OpOf] at h
    simp only [resolveOp, offsetsOkB, decide_eq_true_eq] at hoff
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨s1, s2, s3⟩ := hsm
    rw [gpow_eq28 s1 hoff.1 h1, gpow_eq28 s2 hoff.2.1 h2, gpow_eq28 s3 hoff.2.2 h3]
    exact .jump
  | slot x first dst =>
    cases op <;> simp only [resolveOp, OffsetInstruction.toLeanIsaInstruction,
      LeanVM.Prover.Exec.OpOf] at h
    simp only [resolveOp, offsetsOkB, decide_eq_true_eq] at hoff
    obtain ⟨h1, -, h3, rfl⟩ := h
    obtain ⟨s1, -, s3⟩ := hsm
    rw [gpow_eq28 s1 hoff.1 h1, gpow_eq28 s3 hoff.2.2 h3]
    exact .slot
  | keccak m0 m1 m2 m3 tail b8 cap out x0 x1 f =>
    cases op <;> simp only [resolveOp, OffsetInstruction.toLeanIsaInstruction,
      LeanVM.Prover.Exec.OpOf] at h
    simp only [resolveOp, offsetsOkB, decide_eq_true_eq] at hoff
    obtain ⟨o0, o1, o2, o3, ot, ob, oc, oo, ox0, ox1⟩ := hoff
    obtain ⟨rfl, h1, l, rfl, hl⟩ := h
    obtain ⟨s1, s2⟩ := hsm
    have hoff : ∀ c < 17, keccakInOff m0 m1 m2 m3 tail b8 cap x0 x1 c < 2 ^ 28 := fun c hc => by
      unfold keccakInOff
      split_ifs <;> omega
    -- The decoded read offsets are the instruction's, `keccakInOff … c` for each read cell `c`.
    have hl' : l = keccakIns m0 m1 m2 m3 tail b8 cap x0 x1 := by
      have hlen : l.length = 17 := by rw [← hl.length_eq, List.length_finRange]
      refine List.ext_getElem (by rw [hlen]; simp [keccakIns]) fun c h1 h2 ↦ ?_
      have hc : c < 17 := by omega
      have hR := hl.get (show c < (List.finRange 17).length by simp; omega) h1
      simp only [List.get_eq_getElem, List.getElem_finRange] at hR
      have he : (keccakIns m0 m1 m2 m3 tail b8 cap x0 x1)[c]'h2 =
          keccakInOff m0 m1 m2 m3 tail b8 cap x0 x1 c := by
        simp [keccakIns]
      rw [he]
      refine gpow_eq28 (s1 _ (by simp)) (hoff c hc) ?_
      simp only [Fin.cast_mk] at hR
      rw [hR]
      exact keccakInputCellOffset_gpow m0 m1 m2 m3 tail b8 cap x0 x1 ⟨c, hc⟩
    rw [gpow_eq28 s2 oo h1]
    subst hl'
    refine .keccak fun c => ?_
    have he : (keccakIns m0 m1 m2 m3 tail b8 cap x0 x1).toArray.getD c.val 0 =
        keccakInOff m0 m1 m2 m3 tail b8 cap x0 x1 c.val := by
      have hlen : c.val < (keccakIns m0 m1 m2 m3 tail b8 cap x0 x1).length := by simp [keccakIns]
      rw [← keccakIns_getD m0 m1 m2 m3 tail b8 cap x0 x1 c.isLt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlen]
      simp [Array.getD, hlen]
    dsimp only
    rw [he]
    have := c.isLt
    unfold keccakInOff
    split_ifs <;> omega

variable {κ₀ : ℕ} {W : World κ₀}

/-- **The hoisted code of a function is laid out at its entry**: the program holds it there (on
any memory), and its instructions' offsets are below `2^28`. -/
theorem code_table {p : List TracedFn} {a : Assembled} (hp : compileTraced p = .ok a)
    (hWp : W.p = withConstTable p) (hW : compileChecked W.p = .ok (W.fns, W.slots))
    (hs : a.size = 2 ^ W.logSize) {tf : TracedFn} {pf : Placed} (hpa : World.PlacedAs W tf pf)
    {l : Lowered}
    (hl : hoistFn (((sigTable W.p)[tf.core.id]?).map (·.1) |>.getD 0) pf.fn = .ok l) :
    (∀ {κ : ℕ} (L : MemoryImage κ), Loaded W.prog (World.cplSite (World.withL W L) tf.core.id)
      (l.code.toList.map (·.op))) ∧
    ∀ i (hi : i < l.code.size), offsetsOkB (resolveOp W.layout (W.ent tf.core.id)
      (W.layout.frame.getD tf.core.id 0) l.code[i].op) = true := by
  obtain ⟨r, fns', hlp, hho, ha⟩ := compileTraced_parts hp
  rw [← hWp] at hlp hho
  have hl0 := (compileChecked_ok hW).1
  have hlr : lowerProgram W.p = .ok (r.1.map fun pf => (emitFn pf.fn).1, r.2) := by
    rw [lowerProgram_eq, hlp]
    rfl
  rw [hl0] at hlr
  obtain ⟨hfns, hslots⟩ := Prod.mk.inj (Except.ok.inj hlr)
  obtain ⟨t, hpp⟩ := lowerPlaced_ok hlp
  have hplaced : W.placed = r.1 := by simp [World.placed, hpp]
  have hko : fns'.map opsKey = W.fns.map opsKey := by
    rw [hoistFns_ops hho, hfns, List.map_map, List.map_map]
    rfl
  have hwt := withTables_opsKey hko W.slots
  rw [← hslots] at ha
  have hWc : W.Compiled := ⟨hl0, by rw [← (compileTraced_program hp hWp hl0).1]; exact hs⟩
  have hnd : ((withTables fns' W.slots).1.map (·.id)).Nodup := by
    rw [names_of_opsKey hwt.1]
    exact World.nodup hWc
  have hlay : layoutOf fns' W.slots = W.layout := by
    unfold layoutOf
    rw [layout_opsKey hwt.1, hwt.2]
    rfl
  obtain ⟨hpm, hpn⟩ := hpa
  rw [hplaced] at hpm
  obtain ⟨l', hlm, hlh⟩ := hoistFns_mem hho pf.fn (List.mem_map_of_mem hpm)
  rw [hpn, hl] at hlh
  obtain rfl : l = l' := Except.ok.inj hlh
  have hln : l.id = tf.core.id := by
    rw [← hpn]
    exact congrArg (·.1) (hoistFn_ops hl)
  obtain ⟨S, hSm⟩ := withTables_mem W.slots hlm
  obtain ⟨preH, postH, hsp⟩ := List.append_of_mem hSm
  have hent := layout_entry (withTables fns' W.slots).2 hnd hsp
  have hfr := layout_frame (withTables fns' W.slots).2 hnd hsp
  have hWent : W.ent tf.core.id = totalSize preH := by
    rw [World.ent, ← hlay, layoutOf, KMap.getD_eq_getD_getElem?, ← hln]
    simp only at hent
    rw [hent]
    rfl
  have hWfr : W.layout.frame.getD tf.core.id 0 = S := by
    rw [← hlay, layoutOf, KMap.getD_eq_getD_getElem?, ← hln]
    simp only at hfr
    rw [hfr]
    rfl
  have hsize : (assemble fns' W.slots).size = 2 ^ W.logSize := by rw [← ha]; exact hs
  have hprog : (assemble fns' W.slots).program W.logSize W.hl = W.prog := by
    rw [← ha]
    exact (compileTraced_program hp hWp hl0).2 W.logSize W.hl
  refine ⟨fun {κ} L => ?_, fun i hi => ?_⟩
  · have hL := loaded_of_assemble L hnd hsp W.hl hsize (fun _ _ => True) (fun _ _ => True)
    rw [hprog] at hL
    have hsite : siteOf L fns' W.slots preH ⟨l.id, l.code, S⟩ (fun _ _ => True) (fun _ _ => True) =
        World.cplSite (World.withL W L) tf.core.id := by
      unfold siteOf World.cplSite
      rw [hlay]
      show (⟨L, W.layout, totalSize preH, S, _, _⟩ : Site κ) = ⟨L, W.layout, W.ent tf.core.id,
        W.layout.frame.getD tf.core.id 0, _, _⟩
      rw [hWent, hWfr]
    rw [hsite] at hL
    exact hL
  · have hmem : resolveOp W.layout (W.ent tf.core.id) (W.layout.frame.getD tf.core.id 0)
        l.code[i].op ∈ a.code.toList := by
      have hE : (layoutOf fns' W.slots).entry.getD l.id (0 + totalSize preH) =
          W.ent tf.core.id := by
        rw [hWent, KMap.getD_eq_getD_getElem?]
        simp only at hent
        unfold layoutOf
        rw [hent]
        rfl
      have hlay' : (layout (preH ++ ⟨l.id, l.code, S⟩ :: postH) (withTables fns' W.slots).2).1 =
          layoutOf fns' W.slots := by
        unfold layoutOf
        rw [hsp]
      rw [ha, assemble_def, assembleAt_code, hsp, resolvedFrom_append, hlay']
      refine List.mem_append_right _ ?_
      simp only [resolvedFrom]
      refine List.mem_append_left _ ?_
      simp only [resolvedFn, List.mem_map]
      refine ⟨l.code[i], by simp, ?_⟩
      rw [hE, hlay, hWfr]
    exact Array.all_eq_true_iff_forall_mem.mp (compileTraced_offsets hp) _ (Array.mem_toList_iff.mp hmem)

end
end LeanVM.Compiler.Complete
