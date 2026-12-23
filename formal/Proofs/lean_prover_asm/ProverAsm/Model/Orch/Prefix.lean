module

public import ProverAsm.Model.Orch.LayoutFacts
public import ProverAsm.Script.Agree

/-!
# The verifier's first steps beside the honest prover's

The steps of `verifyExecution` before the bus, beside the honest script's moves there, up to the
verifier's failure (`Script.Sim`):

* `sim_announce`: reading the announced sizes (`readAnnouncedSizes`) beside `Witness.announce`
  returns the witness's layout and the rate, from `buildLayout` on the witness's sizes
  (`witness_buildLayout`);
* `sim_commitStack`: the stack's commitment beside the commitment of a matrix;
* `sim_readOod`: the out-of-domain sample beside `oodFast`, the point of the stack's variables;
* `sim_sampleN`, `sim_readScalars`: a run of samples, of reads, beside the same moves.
-/

namespace ProverAsm.Model.Orch

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Extraction
open LeanVM.Prover.Script (Sim)

@[expose] public section

/-! ## Runs of moves -/

/-- **A run of samples beside the same samples** returns the challenges, `n` of them. -/
theorem sim_sampleN : ∀ n : Nat,
    Sim (fun a b c ↦ a = b ∧ c = b ∧ b.length = n) (VerifierProgram.sampleChallenges n)
      (Script.sampleN n) (Script.sampleN n)
  | 0 => .ret ⟨rfl, rfl, rfl⟩
  | n + 1 => by
    show Sim _ (.sample fun x ↦ (VerifierProgram.sampleChallenges n).bind fun xs ↦ .ret (x :: xs))
      (.sample fun x ↦ (Script.sampleN n).bind fun xs ↦ .ret (x :: xs))
      (.sample fun x ↦ (Script.sampleN n).bind fun xs ↦ .ret (x :: xs))
    exact .sample fun x ↦ (sim_sampleN n).bind fun a b c h ↦ .ret (by
      obtain ⟨rfl, rfl, hl⟩ := h
      exact ⟨rfl, rfl, by rw [List.length_cons, hl]⟩)

/-- **A run of reads beside the sends of `xs`** returns `xs`. -/
theorem sim_readScalars : ∀ xs : List E,
    Sim (fun a _ _ ↦ a = xs) (VerifierProgram.readScalars xs.length) (Script.sendList xs)
      (Script.sendList xs)
  | [] => .ret rfl
  | x :: xs => by
    have h := (sim_readScalars xs).bind (f := fun ys ↦ VerifierProgram.ret (x :: ys))
      (g := Script.ret) (g' := Script.ret) fun a b c h ↦ .ret (R := fun a _ _ ↦ a = x :: xs)
        (by rw [h])
    rw [Script.bind_ret] at h
    exact .read x h

/-! ## The announced sizes -/

private theorem kToNat_eOfNat {n : Nat} (h : n < 2 ^ 64) : kToNat ((eOfNat n).limb 0) = n := by
  show (UInt64.ofNat n).toNat = n
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem limb_eOfNat (n : Nat) : (eOfNat n).limb 1 = 0 ∧ (eOfNat n).limb 2 = 0 :=
  ⟨rfl, rfl⟩

/-- What `buildLayout` checks of the sizes. -/
theorem buildLayout_bounds {bytecode : List K} {logMemory : Nat} {rows : List Nat}
    {layout : LeanVM.Protocol.Verifier.Layout} (h : buildLayout bytecode logMemory rows = some layout) :
    logMemory ≤ maxLogMem ∧ (∀ r ∈ rows, r ≤ 2 ^ 30) ∧ rows.length = 6 := by
  unfold buildLayout at h
  split at h
  · cases h
  · split at h
    · rename_i hc
      refine ⟨hc.2.2.1, fun r hr ↦ ?_, hc.2.2.2.2.2⟩
      have := hc.2.2.2.1
      simp only [List.all_eq_true, decide_eq_true_eq] at this
      exact this r hr
    · cases h

/-- **The layout of a witness is `buildLayout` of its sizes.** -/
theorem witness_buildLayout {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (h : witness? prog input t = some W) :
    buildLayout (bytecodeWords prog) W.layout.logMemory W.rows = some W.layout := by
  unfold witness? at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · obtain ⟨layout, hl, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨_, _, hm, _⟩ := buildLayout_spec hl
        show buildLayout _ layout.logMemory _ = some layout
        rw [hm]; exact hl
      · cases h
    · cases h
  · cases h

/-- **Reading the announced sizes beside `Witness.announce`** returns the witness's layout and the
rate, when the layout is `buildLayout` of the witness's sizes and the rate is in `1..=4`; or
fails. -/
theorem sim_announce {bytecode : List K} {W : LeanVM.Prover.Witness} {ρ : Nat}
    (hB : buildLayout bytecode W.layout.logMemory W.rows = some W.layout) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) :
    Sim (fun a _ _ ↦ a = (W.layout, ρ)) (readAnnouncedSizes bytecode)
      (Script.sendList (W.announce ρ)) (Script.sendList (W.announce ρ)) := by
  obtain ⟨hm, hr, hlen⟩ := buildLayout_bounds hB
  have hlen' : (W.announce ρ).length = 2 + tables.length := by
    simp only [Witness.announce, List.length_map, List.length_cons, List.length_append, hlen]
    rfl
  unfold readAnnouncedSizes
  rw [← hlen', ← Script.bind_ret (Script.sendList _)]
  refine (sim_readScalars _).bind fun a _ _ ha ↦ ?_
  subst ha
  have hm' : W.layout.logMemory < 2 ^ 64 := by unfold maxLogMem at hm; omega
  have hall : ((W.announce ρ).all fun value ↦ decide (value.limb 1 = 0 ∧ value.limb 2 = 0)) =
      true := by
    simp only [Witness.announce, List.all_eq_true, List.mem_map, decide_eq_true_eq]
    rintro _ ⟨n, -, rfl⟩
    exact limb_eOfNat n
  have hhead : kToNat (((W.announce ρ).headD 0).limb 0) = W.layout.logMemory := by
    simp only [Witness.announce, List.cons_append, List.map_cons, List.headD_cons]
    exact kToNat_eOfNat hm'
  have hrows : (((W.announce ρ).drop 1).take tables.length).map (fun value ↦ kToNat (value.limb 0)) =
      W.rows := by
    simp only [Witness.announce, List.cons_append, List.map_cons, List.drop_succ_cons,
      List.drop_zero, List.map_append, show tables.length = W.rows.length by rw [hlen]; rfl,
      List.take_left' (List.length_map ..), List.map_map]
    conv_rhs => rw [← List.map_id W.rows]
    exact List.map_congr_left fun r hr' ↦ kToNat_eOfNat (by have := hr r hr'; omega)
  have hlast : kToNat (((W.announce ρ).getLastD 0).limb 0) = ρ := by
    have he : W.announce ρ = (eOfNat W.layout.logMemory :: W.rows.map eOfNat) ++ [eOfNat ρ] := by
      simp [Witness.announce]
    rw [he, List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, Option.getD_some]
    exact kToNat_eOfNat (by omega)
  simp only [VerifierProgram.require, hall, hhead, hrows, hlast, hρ, and_self, ↓reduceIte, hB,
    LeanVM.Protocol.Verifier.liftOption]
  show Sim _ ((if Whir.minLogStack ≤ W.layout.stackLog ∧ W.layout.stackLog ≤ Whir.maxLogStack then
      VerifierProgram.ret () else VerifierProgram.fail).bind fun _ ↦
        VerifierProgram.ret (W.layout, ρ)) _ _
  split
  · exact .ret rfl
  · exact .fail _ _

/-! ## The commitment and its out-of-domain sample -/

/-- **The stack's commitment beside the commitment of `word`**, or a failure. -/
theorem sim_commitStack (logN logInvRate lanes : Nat) (word : Word) :
    Sim (fun _ _ _ ↦ True) (commitStack logN logInvRate lanes) (Script.commitS word)
      (Script.commitS word) := by
  unfold commitStack
  cases Whir.ladder logN logInvRate with
  | none => exact .fail _ _
  | some config =>
    cases config with
    | nil => exact .fail _ _
    | cons level _ => exact .commit word (.ret trivial)

/-- **The out-of-domain sample beside `oodFast`**: the two return the same point, of the stack's
variables, and value. -/
theorem sim_readOod (μ : Nat) (stack : Array K) :
    Sim (fun _ b c ↦ c = b ∧ b.1.length = μ) (readOod μ) (oodFast μ stack) (oodFast μ stack) := by
  unfold readOod oodFast
  refine (sim_sampleN μ).bind fun a b c h ↦ ?_
  obtain ⟨rfl, rfl, hl⟩ := h
  exact .read _ (.ret ⟨rfl, hl⟩)

end

end ProverAsm.Model.Orch
