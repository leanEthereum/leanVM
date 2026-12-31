/-
  LeanVM.Compiler.Complete.ExecFnOk

  What one instance's tracked walk assumes (`IW.Ok`), built from the code with its hints
  (`World.Hoists`), the pieces B, C and D/E, and the honest memory of a run.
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

* The code with its hints (`World.Hoists`) is laid out in the assembled program at
  the function's entry (`code_table`): loaded there, its instructions' offsets below `2^28` (a field
  of `World.Hoists`), so the executor's instruction at each is the labelled one (`lopOf_exec`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-! ## The code -/

/-- A decoded offset (below `maxCells`) and a placed one (below `2^28`) with one power are equal. -/
theorem gpow_eq_op {a b : ℕ} (ha : a < LeanVM.Prover.Exec.maxCells) (hb : b < 2 ^ 28)
    (h : g ^ a = g ^ b) : a = b :=
  LeanVM.Prover.Exec.gpow_inj (by rw [LeanVM.Prover.Exec.maxCells_eq] at ha; omega) (by omega) h

/-- **The executor's instruction of a labelled one** whose offsets are below `2^28`, decoded below
`maxCells`. -/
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
    rw [gpow_eq_op s1 hoff.1 h1, gpow_eq_op s2 hoff.2.1 h2]
    exact .mulNextFrame
  | setNextFrame c c0 c1 c2 =>
    cases op <;> simp only [resolveOp, OffsetInstruction.toLeanIsaInstruction,
      LeanVM.Prover.Exec.OpOf] at h
    exact .setNextFrame
  | set o k =>
    cases op <;> simp only [resolveOp, OffsetInstruction.toLeanIsaInstruction,
      LeanVM.Prover.Exec.OpOf] at h
    simp only [resolveOp, offsetsOkB, decide_eq_true_eq] at hoff
    rw [gpow_eq_op hsm hoff h.1]
    exact .set
  | xor a b c =>
    cases op <;> simp only [resolveOp, OffsetInstruction.toLeanIsaInstruction,
      LeanVM.Prover.Exec.OpOf] at h
    simp only [resolveOp, offsetsOkB, decide_eq_true_eq] at hoff
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨s1, s2, s3⟩ := hsm
    rw [gpow_eq_op s1 hoff.1 h1, gpow_eq_op s2 hoff.2.1 h2, gpow_eq_op s3 hoff.2.2 h3]
    exact .xor
  | mul a b c =>
    cases op <;> simp only [resolveOp, OffsetInstruction.toLeanIsaInstruction,
      LeanVM.Prover.Exec.OpOf] at h
    simp only [resolveOp, offsetsOkB, decide_eq_true_eq] at hoff
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨s1, s2, s3⟩ := hsm
    rw [gpow_eq_op s1 hoff.1 h1, gpow_eq_op s2 hoff.2.1 h2, gpow_eq_op s3 hoff.2.2 h3]
    exact .mul
  | deref a b c =>
    cases op <;> simp only [resolveOp, OffsetInstruction.toLeanIsaInstruction,
      LeanVM.Prover.Exec.OpOf] at h
    simp only [resolveOp, offsetsOkB, decide_eq_true_eq] at hoff
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨s1, s2, s3⟩ := hsm
    rw [gpow_eq_op s1 hoff.1 h1, gpow_eq_op s2 hoff.2.1 h2, gpow_eq_op s3 hoff.2.2 h3]
    exact .deref
  | jump a b c =>
    cases op <;> simp only [resolveOp, OffsetInstruction.toLeanIsaInstruction,
      LeanVM.Prover.Exec.OpOf] at h
    simp only [resolveOp, offsetsOkB, decide_eq_true_eq] at hoff
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨s1, s2, s3⟩ := hsm
    rw [gpow_eq_op s1 hoff.1 h1, gpow_eq_op s2 hoff.2.1 h2, gpow_eq_op s3 hoff.2.2 h3]
    exact .jump
  | slot x first dst =>
    cases op <;> simp only [resolveOp, OffsetInstruction.toLeanIsaInstruction,
      LeanVM.Prover.Exec.OpOf] at h
    simp only [resolveOp, offsetsOkB, decide_eq_true_eq] at hoff
    obtain ⟨h1, -, h3⟩ := h
    obtain ⟨s1, -, s3⟩ := hsm
    rw [gpow_eq_op s1 hoff.1 h1, gpow_eq_op s3 hoff.2.2 h3]
    exact .slot
  | keccak o0 o1 o2 o3 o4 o5 o6 o7 o8 cap out f =>
    cases op <;> simp only [resolveOp, OffsetInstruction.toLeanIsaInstruction,
      LeanVM.Prover.Exec.OpOf] at h
    simp only [resolveOp, offsetsOkB, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq,
      and_true] at hoff
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hcap, ho⟩ := hoff
    obtain ⟨rfl, hout, l, rfl, hl⟩ := h
    obtain ⟨s1, s2⟩ := hsm
    have hoff : ∀ c < 13, keccakInOff o0 o1 o2 o3 o4 o5 o6 o7 o8 cap c < 2 ^ 28 := fun c hc => by
      unfold keccakInOff
      split_ifs <;> omega
    -- The decoded read offsets are the instruction's, `keccakInOff … c` for each read word `c`.
    have hl' : l = keccakIns o0 o1 o2 o3 o4 o5 o6 o7 o8 cap := by
      have hlen : l.length = 13 := by rw [← hl.length_eq, List.length_finRange]
      refine List.ext_getElem (by rw [hlen]; simp [keccakIns]) fun c h1 h2 ↦ ?_
      have hc : c < 13 := by omega
      have hR := hl.get (show c < (List.finRange 13).length by simp; omega) h1
      simp only [List.get_eq_getElem, List.getElem_finRange] at hR
      have he : (keccakIns o0 o1 o2 o3 o4 o5 o6 o7 o8 cap)[c]'h2 =
          keccakInOff o0 o1 o2 o3 o4 o5 o6 o7 o8 cap c := by
        simp [keccakIns]
      rw [he]
      refine gpow_eq_op (s1 _ (by simp)) (hoff c hc) ?_
      simp only [Fin.cast_mk] at hR
      rw [hR]
      exact keccakInputCellOffset_gpow o0 o1 o2 o3 o4 o5 o6 o7 o8 cap ⟨c, hc⟩
    rw [gpow_eq_op s2 ho hout]
    subst hl'
    refine .keccak fun c => ?_
    have he : (keccakIns o0 o1 o2 o3 o4 o5 o6 o7 o8 cap).toArray.getD c.val 0 =
        keccakInOff o0 o1 o2 o3 o4 o5 o6 o7 o8 cap c.val := by
      have hlen : c.val < (keccakIns o0 o1 o2 o3 o4 o5 o6 o7 o8 cap).length := by simp [keccakIns]
      rw [← keccakIns_getD o0 o1 o2 o3 o4 o5 o6 o7 o8 cap c.isLt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlen]
      simp [Array.getD, hlen]
    rw [he]
    have := c.isLt
    unfold keccakInOff
    split_ifs <;> simp <;> omega

variable {κ₀ : ℕ} {W : World κ₀}

/-- **The code of a function is laid out at its entry**: the program holds it there (on
any memory), and its instructions' offsets are below `2^28`. -/
theorem code_table {a : Assembled} (hp : W.Hoists a) (hWc : W.Compiled) {tf : TracedFn} {pf : Placed}
    (hpa : World.PlacedAs W tf pf)
    {l : Lowered}
    (hl : opsKey l = opsKey (emitFn pf.fn).1) :
    (∀ {κ : ℕ} (L : MemoryImage κ), Loaded W.prog (World.cplSite (World.withL W L) tf.core.id)
      (l.code.toList.map (·.op))) ∧
    ∀ i (hi : i < l.code.size), offsetsOkB (resolveOp W.layout (W.ent tf.core.id)
      (W.layout.frame.getD tf.core.id 0) l.code[i].op) = true := by
  have hs := hp.size_eq hWc
  obtain ⟨fns', hho, ha, hko⟩ := hp.parts
  have hwt := withTables_opsKey hko W.slots
  have hnd : ((withTables fns' W.slots).1.map (·.id)).Nodup := by
    rw [names_of_opsKey hwt.1]
    exact World.nodup hWc
  have hlay : layoutOf fns' W.slots = W.layout := by
    unfold layoutOf
    rw [layout_opsKey hwt.1, hwt.2]
    rfl
  obtain ⟨hpm, hpn⟩ := hpa
  obtain ⟨l', hlm, hlh⟩ := hinted_mem hho pf hpm
  have hk : l.code.map (·.op) = l'.code.map (·.op) := congrArg (·.2.1) (hl.trans hlh.ops.symm)
  have hkl : l.code.toList.map (·.op) = l'.code.toList.map (·.op) := by
    simpa only [Array.toList_map] using congrArg Array.toList hk
  suffices hs' : (∀ {κ : ℕ} (L : MemoryImage κ), Loaded W.prog (World.cplSite (World.withL W L) tf.core.id)
      (l'.code.toList.map (·.op))) ∧
      ∀ i (hi : i < l'.code.size), offsetsOkB (resolveOp W.layout (W.ent tf.core.id)
        (W.layout.frame.getD tf.core.id 0) l'.code[i].op) = true by
    refine ⟨fun L => hkl ▸ hs'.1 L, fun i hi => ?_⟩
    have hz : l.code.size = l'.code.size := by simpa using congrArg Array.size hk
    have he : l.code[i].op = (l'.code[i]'(hz ▸ hi)).op := by
      have := congrArg (·[i]?) hk
      simpa [hi, hz ▸ hi] using this
    rw [he]
    exact hs'.2 i _
  clear hk hkl hl
  clear l
  rename' l' => l
  have hln : l.id = tf.core.id := by
    rw [← hpn]
    exact congrArg (·.1) hlh.ops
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
    exact hp.program.2 W.logSize W.hl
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
    exact Array.all_eq_true_iff_forall_mem.mp hp.offsets _ (Array.mem_toList_iff.mp hmem)

end
end LeanVM.Compiler.Complete
