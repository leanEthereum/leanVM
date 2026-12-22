module

public import ProverAsm.Model.Execute.EmitKeccak
public import ProverAsm.Model.Execute.Execute

/-!
# The steps `execute_once` hands the trace

`executeOnce_emits`: when the statement's executor halts, `execute_once`'s walk starts from a
memory related to the statement's, the statement's loop splits into its steps (`loopParts`), and,
given what `lean_vm` gives of those steps (`PartFacts`), the steps the walk hands the trace match
the statement's (`walkEmits_matches_placed`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

variable {T : Type} [GPowTable T] [LawfulGPowTable T]

/-- **The steps `execute_once` hands the trace match the statement's run.** On the setting of
`executeOnce_eq`, when `Exec.execute` halts: the Rust's starting memory `rm` and the statement's
starting state `s0` are those `execute_once` and `Exec.execute` build, the statement's loop from
`s0` splits into `parts`, and for statement steps `steps` against which `lean_vm` gives each part
(`PartFacts`), the steps the walk from `rm` hands the trace match `steps`. -/
theorem executeOnce_emits (hg : GInj) (A : Arms T) (hK : KeccakPlaced T) {prog : LeanIsaProgram}
    {pi : PublicInput} {adv : Exec.Advice} {C : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok C)
    {names : Array String} {plan : Plan} (hP : PlanRel names plan C)
    (hstr : StreamRel names C plan.streams ∅) (hsz : plan.prog.size ≤ 2 ^ 29)
    (hpos : 0 < plan.prog.size) {e : LeanVM.Semantics.Execution prog} (hex : Exec.execute prog pi adv = .ok e) :
    ∃ (rm : Mem T) (sm : Exec.Mem) (parts : List (Exec.St × Exec.St)),
      ((((Mem.new (GPowTable.new (max (plan.prog.size + 2) adv.mainFrame) : T)).ensure
        (max adv.mainFrame 2 - 1)).put 0 pi.word0).bind (·.put 1 pi.word1)) = .ok rm ∧
      ((Exec.Mem.put ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ 0 pi.word0).bind
        (·.put 1 pi.word1)) = .ok sm ∧
      loopParts C Exec.maxSteps ⟨sm, Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame),
        0, 0, adv.mainFrame, ∅, 0⟩ = .ok parts ∧
      ∀ {memIdx : Std.HashMap UInt64 Nat} {κ : Nat} {img : MemoryImage κ} {steps : List Step},
        List.Forall₂ (fun p st ↦ PartFacts prog C memIdx img p.1 p.2 st) parts steps →
        List.Forall₂ (Trace.Matches memIdx img prog (plan.prog.map Op.toTables)) steps
          (walkEmits plan prog .never #[] rm ⟨0, 0, adv.mainFrame, 0, plan.streams, fun _ ↦ 0⟩) := by
  have hm : ¬ Exec.maxCells ≤ adv.mainFrame := by
    intro hm
    unfold Exec.execute at hex
    simp only [hC, bind, Except.bind, hm, ↓reduceIte] at hex
    cases hex
  have hm' : ¬ maxCells ≤ adv.mainFrame := hm
  have hsize := hP.size
  have hN : max (plan.prog.size + 2) adv.mainFrame < maxIndex := by
    unfold maxIndex; unfold maxCells at hm'; omega
  rw [execute_bind hC hm] at hex
  rcases hs1 : Exec.Mem.put ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ 0 pi.word0 with err | sm1 <;>
    rw [hs1] at hex
  · cases hex
  rcases hs2 : sm1.put 1 pi.word1 with err | sm <;> simp only [Except.bind, hs2] at hex
  · cases hex
  simp only [bind, Except.bind, Except.mapError] at hex
  rcases hsf : Exec.loop C Exec.maxSteps ⟨sm, Exec.Dlog.empty.grow (max (C.ops.size + 2)
      adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩ with err | sf <;> rw [hsf] at hex
  · cases hex
  have h0 := MemRel.init (GPowTable.new (max (plan.prog.size + 2) adv.mainFrame) : T)
    (n0 := max adv.mainFrame 2) (by omega)
  have p1 := put_rel h0 0 pi.word0
  rw [hs1] at p1
  obtain ⟨rm1, hr1, h1, hg1⟩ := p1
  have p2 := put_rel h1 1 pi.word1
  rw [hs2] at p2
  obtain ⟨rm2, hr2, h2, hg2⟩ := p2
  have hInv : LawfulGPowTable.Inv rm2.g := by
    rw [hg2, hg1, Mem.g_ensure]; exact LawfulGPowTable.inv_new hN
  have hdl : Dlog.Good (Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame)) :=
    Dlog.good_grow Dlog.good_empty (by unfold maxCells at hm'; unfold maxIndex at hN; omega)
  have hst : StRelG names C rm2 ⟨0, 0, adv.mainFrame, 0, plan.streams, fun _ ↦ 0⟩
      ⟨sm, Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩ :=
    ⟨⟨h2, hdl, rfl, rfl, rfl, rfl, hstr, show 0 < maxCells from Nat.two_pow_pos 28,
      show adv.mainFrame ≤ maxCells by unfold maxCells at hm' ⊢; omega⟩, hInv⟩
  obtain ⟨parts, hparts⟩ := loopParts_of_loop C _ _ hsf
  refine ⟨rm2, sm, parts, by rw [hr1]; exact hr2, hs2, hparts,
    fun hfacts ↦ ?_⟩
  exact walkEmits_matches_placed hg A hK hP hsz hpos Exec.maxSteps hst
    (by rw [Nat.zero_add, maxSteps_eq]) hparts hfacts

/-- **The steps `execute_once` hands the trace match the statement's run**, on the compiled
program's plan (`planNew`), as `executeOnce_compiled`. -/
theorem executeOnce_emits_compiled (hK : KeccakPlaced T) {cp : Compiled} (hcp : cp.Good)
    {prog : LeanIsaProgram} (henc : cp.Encodes prog) (hlog : prog.logSize < 30) {pi : PublicInput}
    {witness : List (String × List (List E))} (hw : (witness.map (·.1)).Nodup)
    {e : LeanVM.Semantics.Execution prog} (hex : Exec.execute prog pi (cp.advice witness) = .ok e) :
    ∃ (C : Exec.Ctx) (rm : Mem T) (sm : Exec.Mem) (parts : List (Exec.St × Exec.St)),
      Exec.Ctx.of prog (cp.advice witness) = .ok C ∧
      ((((Mem.new (GPowTable.new (max ((planNew cp witness).1.prog.size + 2)
        (cp.advice witness).mainFrame) : T)).ensure
        (max (cp.advice witness).mainFrame 2 - 1)).put 0 pi.word0).bind (·.put 1 pi.word1)) =
        .ok rm ∧
      ((Exec.Mem.put ⟨#[], #[], #[], #[], max (cp.advice witness).mainFrame 2⟩ 0 pi.word0).bind
        (·.put 1 pi.word1)) = .ok sm ∧
      loopParts C Exec.maxSteps ⟨sm, Exec.Dlog.empty.grow (max (C.ops.size + 2)
        (cp.advice witness).mainFrame), 0, 0, (cp.advice witness).mainFrame, ∅, 0⟩ = .ok parts ∧
      ∀ {memIdx : Std.HashMap UInt64 Nat} {κ : Nat} {img : MemoryImage κ} {steps : List Step},
        List.Forall₂ (fun p st ↦ PartFacts prog C memIdx img p.1 p.2 st) parts steps →
        List.Forall₂ (Trace.Matches memIdx img prog ((planNew cp witness).1.prog.map Op.toTables))
          steps (walkEmits (planNew cp witness).1 prog .never #[] rm
            ⟨0, 0, (planNew cp witness).1.mainFrame, 0, (planNew cp witness).1.streams,
              fun _ ↦ 0⟩) := by
  obtain ⟨C, hC⟩ := ctxOf_ok gInj hcp henc witness
  obtain ⟨hP, hS, hmf⟩ := planNew_rel gInj hcp henc hw hC
  have hs : (planNew cp witness).1.prog.size = 2 ^ prog.logSize := hP.size.trans (Ctx.of_size hC)
  obtain ⟨rm, sm, parts, h1, h2, h3, h4⟩ := executeOnce_emits gInj (arms T) hK hC hP hS
    (by rw [hs]; exact Nat.pow_le_pow_right (by decide) (by omega))
    (by rw [hs]; exact Nat.two_pow_pos _) hex
  refine ⟨C, rm, sm, parts, hC, h1, h2, h3, ?_⟩
  rw [hmf]
  exact h4

end

end ProverAsm.Model.Execute
