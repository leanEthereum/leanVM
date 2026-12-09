/-
  LeanVM.Guest.CoreMode.Fam.RefFree

  The hinted values the reference run's `KECCAK`s take (`vTrace`), by step: the value of the entry pending after
  the hints at the step's pc (`vTrace_ref`); an occurrence whose entry is the one pending at its step takes that
  entry's value (`vTrace_of_pending`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefAlign
public import LeanVM.Guest.CoreMode.Fam.RefKSpecDefs
public import LeanVM.Guest.FreeHinted
import LeanVM.Guest.CoreMode.Fam.RefValid
import LeanVM.Guest.CoreMode.Fam.RefTypedTrace
import LeanVM.Prover.ExecuteSound
import LeanVM.Semantics.Lemmas

/-!
# The reference's hinted values by step

`vTrace C (refPcs prog img n)` lists the values the `KECCAK`s of the reference run's pcs take, in order. Its
entries are as many as the run's `KECCAK` steps before a step (`freeVals_length_ref`), so the step `k` at a
`KECCAK` takes entry `kIdx k`: the value of the entry pending after the hints at its pc (`vTrace_ref`). Given
entries of the tree's occurrences each pending at its step (`hpend`), a free occurrence takes the value its entry
gives (`vTrace_of_pending`), the form the decoration's entries are read in.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Prover.Exec (Ctx Op OpOf kHint hintedValue)

@[expose] public section

variable {κ : ℕ} {prog : LeanIsaProgram} {img : MemoryImage κ}

/-- The pcs of a run's first `k + 1` steps: its first `k`'s, then step `k`'s. -/
theorem refPcs_succ (prog : LeanIsaProgram) (img : MemoryImage κ) (k : ℕ) :
    refPcs prog img (k + 1) =
      refPcs prog img k ++ [((run prog img k Registers.initial).map fun r ↦ pcIdx r.pc).getD 0] := by
  simp only [refPcs, List.range_succ, List.map_append, List.map_cons, List.map_nil]

/-- **The values of the reference run's pcs so far are as many as its `KECCAK` steps.** -/
theorem freeVals_length_ref {adv : Prover.Exec.Advice} {C : Ctx} (hC : Ctx.of prog adv = .ok C) {n : ℕ}
    (hn : run prog img n Registers.initial = some (Registers.final prog)) :
    ∀ k ≤ n, (freeVals C FreeM.init (refPcs prog img k)).length = Mode.kIdx prog img k
  | 0, _ => rfl
  | k + 1, hk => by
    obtain ⟨R, hR, hne⟩ := run_intermediate hn (show k < n by omega)
    obtain ⟨R', hs⟩ := step_some_of_run hR hn hne
    obtain ⟨ins, hins⟩ : ∃ ins, prog.fetch R.pc = some ins := by
      cases hf : prog.fetch R.pc with
      | none => rw [step_eq_none_of_fetch_eq_none hf] at hs; cases hs
      | some ins => exact ⟨ins, rfl⟩
    obtain ⟨i, hpc, hi⟩ := (prog.fetch_eq_some_iff).mp hins
    obtain ⟨hsize, hdec⟩ := Prover.Exec.ctx_of_spec hC
    have hiC : i.val < C.ops.size := by rw [hsize]; exact i.isLt
    have hi63 : i.val < 2 ^ 63 := pc_lt hC (Array.getElem?_eq_getElem hiC)
    have hK : Mode.kIdx prog img (k + 1) =
        Mode.kIdx prog img k + (if ins.opcode = .keccak then 1 else 0) := by
      unfold Mode.kIdx
      rw [keccakStepsInRun_add (n := 1) hR]
      simp only [keccakStepsInRun, hins, hs, List.append_nil, List.length_append]
      split_ifs <;> simp
    rw [refPcs_succ, hR, Option.map_some, Option.getD_some, hpc, pcIdx_gpow hi63, freeVals_append,
      List.length_append, freeVals_length_ref hC hn k (by omega), hK]
    congr 1
    have hO := hdec i.val i.isLt hiC
    rw [hi] at hO
    simp only [freeVals, freeValAt, List.append_nil, Array.getElem?_eq_getElem hiC]
    generalize C.ops[i.val] = op at hO
    cases ins <;> cases op <;> simp_all [OpOf, LeanIsaInstruction.opcode]

/-- **The value the `KECCAK` at step `k` of the reference run takes**: `kFree` of the entry pending after the
hints at its pc, on the machine after the run's first `k` pcs. -/
theorem vTrace_ref {adv : Prover.Exec.Advice} {C : Ctx} (hC : Ctx.of prog adv = .ok C) {n : ℕ}
    (hn : run prog img n Registers.initial = some (Registers.final prog)) {k pc fp : ℕ} (hk : k < n)
    (hrk : run prog img k Registers.initial = some ⟨g ^ pc, g ^ fp⟩) {ins : Array ℕ} {tok out : ℕ} {imm : K}
    {flags : KeccakFlags} (hop : C.ops[pc]? = some (.keccak ins tok out imm flags)) :
    vTrace C (refPcs prog img n) (Mode.kIdx prog img k) =
      Prover.Exec.kFree flags (freeHintsAt C pc (freeRun C FreeM.init (refPcs prog img k))).2 := by
  have hget : (refPcs prog img n)[k]? = some pc := by
    simp [refPcs, hk, hrk, pcIdx_gpow (pc_lt hC hop)]
  have h := vTrace_at hget hop
  rwa [refPcs_take prog img hk.le, freeVals_length_ref hC hn k hk.le] at h

/-- **A free occurrence takes its entry's value**: where each free `KECCAK` step's entry in `ents` (by its index)
is the one pending after the hints at its pc, a free occurrence of the reference tree whose entry gives a value
takes it, `vTrace` of its index. -/
theorem vTrace_of_pending {r : Ref} (hr : r.OkPre) {C : Ctx} (hC : Ctx.of guestProgram r.adv = .ok C)
    (hrun : run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram))
    {ents : List (Option (List E))}
    (hpend : ∀ k < r.n, ∀ pc fp ins tok out imm flags,
      run guestProgram r.img k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ →
      C.ops[pc]? = some (.keccak ins tok out imm flags) → flags.free = true → ∀ e,
      ents[Mode.kIdx guestProgram r.img k]? = some (some e) →
      (freeHintsAt C pc (freeRun C FreeM.init (refPcs guestProgram r.img k))).2 = some (e.getD 0 0, e.getD 1 0))
    {j : ℕ} {e : List E} {o : B2C.KOcc} (he : ents[j]? = some (some e))
    (ho : (B2C.treeOccs (0, r.T.block B2C.fs coreProgram.loop) r.T)[j]? = some o) (hf : o.flags.free = true)
    {v : Vector UInt8 18} (hv : entryValue (.keccak o.msgs o.tok o.outs o.imm o.flags) e = some v) :
    v = vTrace C (refPcs guestProgram r.img r.n) j := by
  obtain ⟨-, hF⟩ := r.trace hr hrun
  obtain ⟨rg, hrg, hAt⟩ := forall₂_getElem? hF.flip ho
  obtain ⟨hj, hrgj⟩ := List.getElem?_eq_some_iff.mp hrg
  obtain ⟨k, hk, hrk, hkj, -⟩ := keccakStepsInRun_get r.n Registers.initial hrun j hj
  rw [hrgj] at hrk
  obtain ⟨⟨p, ins', -, hfetch, hKO, hreg⟩, -⟩ := hAt
  obtain ⟨i, hpc, hi⟩ := guestProgram.fetch_eq_some_iff.mp hfetch
  obtain ⟨hsize, hdec⟩ := Prover.Exec.ctx_of_spec hC
  have hiC : i.val < C.ops.size := by rw [hsize]; exact i.isLt
  have hO := hdec i.val i.isLt hiC
  rw [hi] at hO
  obtain ⟨m0, m1, m2, m3, m4, m5, run', b8, tok', out', rfl, -⟩ := hKO
  obtain ⟨insA, tokA, outA, immA, hop⟩ :
      ∃ insA tokA outA immA, C.ops[i.val]? = some (.keccak insA tokA outA immA o.flags) := by
    rw [Array.getElem?_eq_getElem hiC]
    generalize C.ops[i.val] = op at hO
    cases op with
    | keccak insA tokA outA immA f =>
      obtain ⟨-, rfl, -⟩ := hO
      exact ⟨insA, tokA, outA, immA, rfl⟩
    | _ => simp [OpOf, OffsetInstruction.toLeanIsaInstruction] at hO
  have hrk' : run guestProgram r.img k Registers.initial = some ⟨g ^ i.val, g ^ o.fp⟩ := by
    rw [hrk, hreg, hpc]
  have hp := hpend k hk i.val o.fp insA tokA outA immA o.flags hrk' hop hf e (by unfold Mode.kIdx; rw [hkj]; exact he)
  have hvt := vTrace_ref hC hrun hk hrk' hop
  unfold Mode.kIdx at hvt
  rw [hkj, hp] at hvt
  rw [hvt]
  simp only [entryValue] at hv
  simp only [Prover.Exec.kFree, hf, ↓reduceIte, kHint, Option.bind_some]
  rw [hv, Option.getD_some]

/-- **A free occurrence takes its entry's value**, each free `KECCAK` step's entry in `ents` (by its index) the
entry of the stream `S` of its pc's last hint at the cursor before the one the run's pcs through the step leave. -/
theorem vTrace_of_cursor {r : Ref} (hr : r.OkPre) {C : Ctx} (hC : Ctx.of guestProgram r.adv = .ok C)
    (hrun : run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram))
    {ents : List (Option (List E))}
    (hcur : ∀ k < r.n, ∀ pc fp ins tok out imm flags S,
      run guestProgram r.img k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ →
      C.ops[pc]? = some (.keccak ins tok out imm flags) → flags.free = true →
      ((C.hints[pc]?).getD []).getLast? = some (.keccakFree S) → ∀ e,
      ents[Mode.kIdx guestProgram r.img k]? = some (some e) →
      e = streamEntry C S ((freeRun C FreeM.init (refPcs guestProgram r.img (k + 1))).1 S - 1))
    {j : ℕ} {e : List E} {o : B2C.KOcc} (he : ents[j]? = some (some e))
    (ho : (B2C.treeOccs (0, r.T.block B2C.fs coreProgram.loop) r.T)[j]? = some o) (hf : o.flags.free = true)
    {v : Vector UInt8 18} (hv : entryValue (.keccak o.msgs o.tok o.outs o.imm o.flags) e = some v) :
    v = vTrace C (refPcs guestProgram r.img r.n) j := by
  refine vTrace_of_pending hr hC hrun (fun k hk pc fp ins tok out imm flags hrk hop hfl e he' ↦ ?_) he ho hf hv
  obtain ⟨S, hlast, -, -, hfree⟩ := freeHintsAt_free hC hop hfl (freeRun C FreeM.init (refPcs guestProgram r.img k))
  have hrun1 : (freeRun C FreeM.init (refPcs guestProgram r.img (k + 1))).1 =
      (freeHintsAt C pc (freeRun C FreeM.init (refPcs guestProgram r.img k))).1 := by
    rw [refPcs_succ, hrk, Option.map_some, Option.getD_some, pcIdx_gpow (pc_lt hC hop)]
    simp only [freeRun, List.foldl_append, List.foldl_cons, List.foldl_nil, freeStep, hop]
    split <;> rfl
  rw [hfree, hcur k hk pc fp ins tok out imm flags S hrk hop hfl hlast e he', hrun1]

end

end LeanVM.Guest.EndExec
