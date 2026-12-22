module

public import ProverAsm.Model.End.Count
public import ProverAsm.Model.ExecOrch.Segments

/-!
# The run's Keccak lanes, with segments

`lanes_length_of_seg`: `lanes_length_of` with `execute_with` the run with segments
(`ExecOrch.SegExecutesAs`) under the merge's claim (`Segments.DispatchSoundRel`) in place of the
serial run. The run's lane states are the statement's `KECCAK` steps
(`Segments.executeAsSeg_simE`, which carries `Execute.executeOnce_keccaks` through the
segments), so the lanes are as many as the specification's `KECCAK` table has rows.
-/

namespace ProverAsm.Model.End

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Extraction
open ProverAsm.Model.Orch ProverAsm.Model.ExecOrch

@[expose] public section

variable {Program Trace Block KeccakWitness : Type}

/-- **The run's lanes are as many as the `KECCAK` rows, with segments**: on a valid input whose
`execute_with` is the run with segments, under the merge's claim, when `Exec.execute` gives the
execution `t` with the witness `W`, the lanes `execute_with` returns, one per `KECCAK` step, are
as many as the specification's `KECCAK` table has rows. -/
theorem lanes_length_of_seg (C : Callees (ExecTypes Program Trace Block KeccakWitness))
    {T : Type} [Execute.GPowTable T] [Execute.LawfulGPowTable T] [Segments.SharedGPowTable T]
    {prog : LeanIsaProgram} {input : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice}
    {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx) {names : Array String}
    {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {hints : List (String × List (List E))} (hw : (hints.map (·.1)).Nodup) {threads : Nat}
    (hD : Segments.DispatchSoundRel names Cx plan (Segments.segMachine (T := T) plan) threads)
    {program : Program}
    (hex : SegExecutesAs C T plan threads program hints (input.word0, input.word1))
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (he : Exec.execute prog input adv = .ok t) (hW : witness? prog input t = some W)
    (hkec : ReplayKeccaks prog input adv t) :
    (C.executeWith program hints (input.word0, input.word1)).2.lanes.length =
      W.rows.getD opKeccak 0 := by
  obtain ⟨res, hres, hex⟩ := hex
  have h := Segments.executeAsSeg_simE hlog hC hP hstr hmf hw hD hres
  rw [he] at h
  obtain ⟨x, rfl, -, -, -, -, hk⟩ := h
  obtain ⟨steps, hs, hr⟩ := rows_keccak_of_witness hW
  obtain ⟨tr, htr⟩ := hex
  rw [htr, hr, hkec steps hs, ← hk]
  simp [blocksOf]

end

end ProverAsm.Model.End
