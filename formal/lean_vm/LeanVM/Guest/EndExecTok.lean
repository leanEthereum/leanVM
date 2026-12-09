/-
  LeanVM.Guest.EndExecTok

  The run's tokens below the reference's token map, a hint track (`YTok`), and from it the tokens' part of
  each instruction (`TokAll`).
-/

module

public import LeanVM.Guest.EndExecX
import LeanVM.Guest.Mode.KInvKeep
import LeanVM.Guest.Mode.InvStep
import LeanVM.Prover.ExecuteSound
import LeanVM.Semantics.Lemmas

/-!
# The tokens' track

`YTok r s`: for every token map `τ`, outputs `S` and hinted values `V` typing the reference run
(`Mode.RefTok`), the run taking the values `V` (`Ref.RunFree`), the executor's tokens stay below `τ`
(`Mode.KInvLive`), its `KECCAK` steps are the reference's so far (`Mode.KAlign`) and the state is the run's. It
holds initially (`initY_tok`) and each step keeps it (`keepY_tok`): the hints write cells holding no token in
`τ`, an instruction is typed by `τ`, a `KECCAK` agrees with the reference.

`opFacts_ref`: a `KECCAK` on the reference run reads and writes words of the reference's image
(`OpFacts`), its step being a row of the valid execution's `KECCAK` table (`keccakRow?`).

`tokAll_of`: the tokens' part of each instruction (`TokAll`) on a hint track implying `YTok`, from the
reference's token map (`Ref.Ok.tok`), but for the heap's token reads and stores (`TokHeap`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Mode
open LeanVM.Prover.Exec

@[expose] public section

/-- **The run's tokens below the reference's**: for every token map typing the reference run, the run taking
its hinted values, the executor's tokens below it, its `KECCAK` steps the reference's and the state the run's. -/
def YTok (r : Ref) (s : St) : Prop :=
  ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ τ S V, RefTok guestProgram C r.img τ r.n S V →
    r.RunFree C V → KInvLive C τ S s ∧ KAlign guestProgram C r.img τ s ∧
      ∃ m, initMem r.adv r.input = .ok m ∧ Mode.Reach C (initSt C r.adv m) s

/-- **The heap's part of the tokens of each instruction**: a read of the token oracle finds a token, a store the
pairing counts as data is no token store (`CoreMode.TokAt`'s last two clauses). -/
def TokHeap (Ks : List Mode.Cert) (X : Ref → St → Prop) : Prop :=
  ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ K ∈ Ks, ∀ Cf, CoreMode.CfOk Cf →
    Cf.frame.entry = K.F.entry → ∀ s i (hi : i < K.code.length), OnRun X r s → s.pc = Cf.frame.entry + i →
      ∀ s1, ((C.hints[s.pc]?).getD []).foldlM (runHint C) s = .ok s1 → Moves (refMem r.img) s s1 →
        (CoreMode.has Cf.frame.OT i = true → CoreMode.HeapTk s1 K.code[i]) ∧
          (CoreMode.has Cf.frame.S i = true → CoreMode.has Cf.frame.ST i = false)

theorem ctx_eq {adv : Advice} {C C' : Ctx} (hC : Ctx.of guestProgram adv = .ok C)
    (hC' : Ctx.of guestProgram adv = .ok C') : C = C' :=
  Except.ok.inj (hC.symm.trans hC')

/-- **Hints at a state of the run keep its tokens below the reference's**: any of the hints at its pc, in
order. -/
theorem ytok_hints {r : Ref} {C : Ctx} {τ : ℕ → Option ℕ} {S : ℕ → KeccakState} {V : ℕ → Vector UInt8 18}
    (hR : RefTok guestProgram C r.img τ r.n S V) {s s1 : St} {l : List Hint}
    (hY : KInvLive C τ S s ∧ KAlign guestProgram C r.img τ s) (hF : Fine (refMem r.img) s)
    (hon : OnRef guestProgram r.img r.n s) (hl : ∀ h ∈ l, h ∈ (C.hints[s.pc]?).getD [])
    (e : l.foldlM (runHint C) s = .ok s1) (hm : Moves (refMem r.img) s s1) :
    KInvLive C τ S s1 ∧ KAlign guestProgram C r.img τ s1 :=
  ⟨KInvLive.hints_ref hR hon hl hY.1 ⟨hF.agree.wf, hF.dl⟩ e hm.fine.agree.get,
    ⟨by rw [hm.keccak, hm.steps]; exact hY.2.size, fun i w h ↦ by
      rw [hm.keccak] at h; rw [hm.steps]; exact hY.2.cont i w h⟩⟩

theorem KInvLive.withSteps {C : Ctx} {τ : ℕ → Option ℕ} {S : ℕ → KeccakState} {s : St} (h : KInvLive C τ S s)
    (k : ℕ) : KInvLive C τ S { s with steps := k } :=
  ⟨h.kinv.mono (Mem.le_refl _) rfl rfl, h.alive, h.tok, h.data, h.cls⟩

/-- **The tokens' track holds initially**: no token, no `KECCAK` step. -/
theorem initY_tok : InitY YTok := fun r _ C m hC hm C' hC' _ _ _ hR _ ↦ by
  obtain rfl := ctx_eq hC hC'
  exact ⟨KInvLive.init hR.input.1 hR.input.2 hm, KAlign.init, m, hm, Relation.ReflTransGen.refl⟩

/-- **Each step keeps the tokens' track**: its hints, then its instruction, typed by the reference's token map. -/
theorem keepY_tok : KeepY YTok := by
  intro r hr C hC s op s1 s' hon hop e1 hm hmo e C' hC' τ S V hR hV
  obtain rfl := ctx_eq hC hC'
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  have hon1 := onRef_moves hm hon.2.2
  have hop1 : C.ops[s1.pc]? = some op := by rw [hm.pc]; exact hop
  obtain ⟨hL0, ha0, m, hm0, hreach⟩ := hon.1.2.2 C hC τ S V hR hV
  obtain ⟨hL, ha⟩ := ytok_hints hR ⟨hL0, ha0⟩ hon.2.1 hon.2.2 (fun _ h ↦ h) e1 hm
  have hst : s'.steps = s1.steps := (step_ref hκ hC hm.fine hon1 hop1 hmo e).1
  have hty := hR.typed s1.steps hon1.lt s1.pc s1.fp op hon1.fromInitial hop1
  rw [← ha.size] at hty
  refine ⟨KInvLive.withSteps ?_ _, KAlign.step hC hon1 hop1 hL ha e hst, m, hm0, hreach.tail (step_of hop e1 e)⟩
  cases op with
  | keccak ins tok out imm flags =>
    have hx := hR.exact s1.steps hon1.lt s1.pc s1.fp ins tok out imm flags hon1.fromInitial hop1
    rw [← ha.size] at hx
    exact hL.keccak hm.fine hop1 hty hx (hV m hm0 s hreach s1 e1) e
  | _ => exact hL.runOp_data hm.fine (Array.getElem?_eq_some_iff.mp hop1).1 hty (by intros; simp) e

/-- **The tokens' part of each instruction**, on a hint track implying `YTok`: the cells a hint writes hold no
token, nor those an instruction writes as words, from the reference's token map, the heap's part given. -/
theorem tokAll_of {Ks : List Mode.Cert} {Km : Mode.Cert} {E0 : Mode.Env} (hM : ModeCerts Ks Km E0)
    {Y : Ref → St → Prop} (hY : ∀ r s, Y r s → YTok r s) (hH : TokHeap Ks (XOf Y)) : TokAll Ks (XOf Y) := by
  intro r hr C hC K hK Cf hCf hfe s i hi hon hpc
  obtain ⟨τ, S, V, hR⟩ := hr.tok
  obtain ⟨hR, hV⟩ := hR C hC
  obtain ⟨hL0, ha0, m, hm0, hreach⟩ := hY r s hon.1.2.2 C hC τ S V hR hV
  have hY0 : KInvLive C τ S s ∧ KAlign guestProgram C r.img τ s := ⟨hL0, ha0⟩
  have hop : C.ops[s.pc]? = some (opOfOff K.code[i]) := by
    rw [hpc, hfe]; exact ((progOk_of hM hC).ok K hK).ops i hi
  refine ⟨fun pre h post hp s1 e hm ↦ ?_, fun s1 e hm ↦
    ⟨fun hrd ↦ ?_, hH r hr C hC K hK Cf hCf hfe s i hi hon hpc s1 e hm⟩⟩
  · obtain ⟨hL, -⟩ := ytok_hints hR hY0 hon.2.1 hon.2.2 (fun x hx ↦ by rw [hp]; simp [hx]) e hm
    exact hintTok_ref hR hL hm.fine (onRef_moves hm hon.2.2) (by rw [hm.pc, hp]; simp)
  · obtain ⟨hL, ha⟩ := ytok_hints hR hY0 hon.2.1 hon.2.2 (fun _ h ↦ h) e hm
    exact tokOk_ref hR hL ha (onRef_moves hm hon.2.2) hm.fine.agree.get (hV m hm0 s hreach s1 e)
      (by rw [hm.pc]; exact hop) hrd

/-! ## A `KECCAK`'s cells on the reference -/

theorem guard_bind {α : Type} {p : Prop} [Decidable p] {y : Option α} {x : α}
    (h : ((guard p : Option Unit).bind fun _ ↦ y) = some x) : p ∧ y = some x := by
  by_cases hp : p <;> simp_all [guard]

theorem ite_guard_bind {α : Type} {b : Bool} {p : Prop} [Decidable p] {y : Option α} {x : α}
    (h : (if b = true then (guard p : Option Unit).bind (fun _ ↦ y) else y) = some x) :
    (b = true → p) ∧ y = some x := by
  cases b
  · exact ⟨fun h' ↦ absurd h' (by simp), by simpa using h⟩
  · obtain ⟨hp, hy⟩ := guard_bind (by simpa using h)
    exact ⟨fun _ ↦ hp, hy⟩

/-- The cells a successful message read reads: those it does not skip. -/
theorem readMessage_reads {read : K → Option E} {fp : K} {offset : Fin 9 → K} {skip : Fin 9 → Bool}
    {f : Fin 9 → E} (h : readMessage read fp offset skip = some f) (c : Fin 9) (hc : skip c = false) :
    ∃ x, read (fp * offset c) = some x := by
  have key : ∀ (l : List (Fin 9)) g, l.foldr (fun (c : Fin 9) (acc : Option (Fin 9 → E)) ↦ do
      let v ← if skip c then pure 0 else read (fp * offset c)
      let rest ← acc
      pure fun c' ↦ if c' = c then v else rest c') (some fun _ ↦ (0 : E)) = some g →
      ∀ c ∈ l, skip c = false → ∃ x, read (fp * offset c) = some x := by
    intro l
    induction l with
    | nil => intro g _ c hc; simp at hc
    | cons c0 l ih =>
      intro g hg c hc hs
      rw [List.foldr_cons] at hg
      cases hsk : skip c0
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
        obtain ⟨v, hv, rest, hrest, -⟩ := hg
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨v, hv⟩
        · exact ih rest hrest c hc hs
      · simp only [hsk, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
        obtain ⟨-, -, rest, hrest, -⟩ := hg
        rcases List.mem_cons.mp hc with rfl | hc
        · rw [hsk] at hs; cases hs
        · exact ih rest hrest c hc hs
  unfold readMessage at h
  exact key _ _ h c (List.mem_finRange c) hc

/-- **The cells a `KECCAK` row reads**: its message cells but those it skips, its token cell when linked, the
output cells it writes and, under `more`, its token's. -/
theorem keccakRow_reads {prog : LeanIsaProgram} {read : K → Option E} {p : ℕ} {prev : KeccakState}
    {v : Vector UInt8 18} {r : Registers K} {O : KeccakState} {om : Vector K 6} {orun ob8 otok oout imm : K}
    {f : KeccakFlags} (hf : prog.fetch r.pc = some (.keccak om orun ob8 otok oout imm f))
    (h : keccakRow? prog read p prev v r = some O) :
    (∀ c, f.skips c = false → ∃ x, read (r.fp * keccakMessageOffset om orun ob8 c) = some x) ∧
      (f.linked = true → ∃ x, read (r.fp * otok) = some x) ∧
      ((f.sw.isSome || f.w0) = true → ∃ x, read (r.fp * oout) = some x) ∧
      ((f.sw.isSome || f.w1) = true → ∃ x, read (r.fp * (g * oout)) = some x) ∧
      (f.more = true → ∃ x, read (r.fp * (g ^ 2 * oout)) = some x) := by
  unfold keccakRow? at h
  rw [hf] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨cells, hcells, input, -, h⟩ := h
  obtain ⟨hlk, h⟩ := ite_guard_bind h
  have hmore : ∀ {y : Option KeccakState}, (if f.more = true then
      (guard (read (r.fp * (g ^ 2 * oout)) = some (ofK (addressOfIndex (p + 1)))) : Option Unit).bind
        (fun _ ↦ y) else y) = some O → f.more = true → ∃ x, read (r.fp * (g ^ 2 * oout)) = some x :=
    fun h hm ↦ ⟨_, (ite_guard_bind h).1 hm⟩
  refine ⟨readMessage_reads hcells, fun hl ↦ ⟨_, hlk hl⟩, ?_⟩
  cases hs : f.sw with
  | some c =>
    simp only [hs, Option.bind_eq_some_iff] at h
    obtain ⟨-, -, a, ha, b, hb, -, -, h⟩ := h
    exact ⟨fun _ ↦ ⟨a, ha⟩, fun _ ↦ ⟨b, hb⟩, hmore h⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_or]
    simp only [hs] at h
    obtain ⟨h0, h⟩ := ite_guard_bind h
    obtain ⟨h1, h⟩ := ite_guard_bind h
    exact ⟨fun hw ↦ ⟨_, h0 hw⟩, fun hw ↦ ⟨_, h1 hw⟩, hmore h⟩

/-- **A `KECCAK` on a valid execution's run reads words of its image**: its step is a row of the table
(`keccakRow?`), which reads its message cells, its token cell when linked, its output cells and its token's. -/
theorem keccakImg_of_valid {prog : LeanIsaProgram} {input : PublicInput} {adv : Advice} {t : Execution prog}
    (hv : ValidExecution prog input t) {C : Ctx} (hC : Ctx.of prog adv = .ok C) {s : St} {op : Op}
    (hon : OnRef prog t.memory t.stepCount s) (hop : C.ops[s.pc]? = some op) : KeccakImg t.memory s.fp op := by
  cases op with
  | keccak ins tok out imm flags =>
    obtain ⟨hsize, hdec⟩ := ctx_of_spec hC
    obtain ⟨hpc, hop'⟩ := Array.getElem?_eq_some_iff.mp hop
    have hpc2 : s.pc < 2 ^ prog.logSize := hsize ▸ hpc
    have hof := hdec s.pc hpc2 hpc
    rw [hop'] at hof
    have hf := prog.fetch_gpow ⟨s.pc, hpc2⟩
    generalize prog.instructions ⟨s.pc, hpc2⟩ = I at hof hf
    cases I with
    | keccak om orun ob8 otok oout imm' flags' =>
      obtain ⟨rfl, rfl, htok, hout, l, rfl, hl⟩ := hof
      -- the step is a row of the table
      have T := KeccakTable.ofValid hv
      obtain ⟨k, hk⟩ : ∃ k, t.stepCount - s.steps = k + 1 := ⟨t.stepCount - s.steps - 1, by have := hon.lt; omega⟩
      have hmem := T.mem (k := k) hon.fromInitial (by unfold Safe; rw [← hk]; exact hon.toFinal) hf rfl
      obtain ⟨p, hp, hrow⟩ := T.exists_pos hmem
      have h := T.row p hp
      rw [hrow] at h
      obtain ⟨hmsg, hlk, h0, h1, hmo⟩ := keccakRow_reads hf h
      have e1 : ∀ x, g ^ (s.fp + x) = g ^ s.fp * g ^ x := fun x ↦ pow_add _ _ _
      have e0 : g ^ (s.fp + out) = g ^ s.fp * oout := by rw [e1, hout]
      have e1' : g ^ (s.fp + (out + 1)) = g ^ s.fp * (g * oout) := by
        rw [← hout, pow_add, pow_succ, mul_comm _ g]
      have e2 : g ^ (s.fp + (out + 2)) = g ^ s.fp * (g ^ 2 * oout) := by
        rw [← hout, pow_add, pow_add g out, mul_comm _ (g ^ 2)]
      refine ⟨fun c hc ↦ ?_, fun hl' ↦ by rw [e1, htok]; exact hlk hl', fun m o x hx ↦ ?_, fun d hd ↦ ?_⟩
      · obtain ⟨y, hy⟩ := hmsg c hc
        refine ⟨y, ?_⟩
        have hR := forall₂_finRange hl 0 c
        rw [show g ^ kCell s.fp (l.toArray) c = g ^ s.fp * keccakMessageOffset om orun ob8 c by
          rw [kCell, pow_add, ← hR, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?,
            List.getElem?_toArray]]
        exact hy
      · unfold kWrites at hx
        cases hs : flags.sw with
        | some c =>
          rw [hs] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · rw [e0]; exact h0 (by simp [hs])
          · rw [e1']; exact h1 (by simp [hs])
        | none =>
          rw [hs] at hx
          rcases List.mem_append.mp hx with hx | hx <;> split_ifs at hx with hw <;>
            simp only [List.mem_singleton, List.not_mem_nil] at hx
          · rw [hx, e0]; exact h0 (by simp [hs, hw])
          · rw [hx, e1']; exact h1 (by simp [hs, hw])
      · simp only [kMore] at hd
        split_ifs at hd with hm
        · simp only [List.mem_singleton] at hd
          subst hd
          rw [e2]
          exact hmo hm
        · simp at hd
    | _ => simp only [OpOf] at hof
  | _ => trivial

/-- **The `KECCAK`s on the tracks read words of the reference's image**, for any hint track. -/
theorem opFacts_ref {Y : Ref → St → Prop} : OpFacts Y := fun r hr C hC s _ s1 hon hop _ hm ↦ by
  rw [hm.fp]; exact keccakImg_of_valid hr.valid hC hon.2.2 hop

end

end LeanVM.Guest.EndExec
