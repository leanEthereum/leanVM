/-
  Aggregation.Guest.Emit.SoundGlue

  The emitter's soundness on the guest: `RunSound j` of a function whose emitter checks pass.
-/

module

public import Aggregation.Guest.Emit.Sound
public import Aggregation.Guest.Emit.Spec

/-!
# `RunSound` from the emitter's checks

`emit_sound`: function `j`'s emitter checks (`EmitAt`) give `RunSound j`; its callees are
functions the program checks, with no bounds, memory or tagged tuples, and no self frame pointer
cell but a loop callee's, which its calls store (`calleesOk`). The walk's environment is the function's (`walkEnv`, its `kret`
the return words `Local.RetW`, `Q := True`); `blockSim_body` gives the body's claim from the run at
its entry (`sim_init`) and the code agreeing (`agrees_run`), under `BodyHyps`:

* the callees' contracts (`calleeOk_of`): the callee a call names with its arity (`arityOk`) is
  the one its entry is (its index), its contract `RunSound`'s premise, its precondition
  empty but a loop callee's own pointer, which the call's frame holds (`CallFrame`);
* the return's continuation (`RetFacts` to `RetW`, `retOk`: the arity, none in `main`, no bounds
  after), a tail call's `kret []`;
* the cells' bound (`entryOk`).

The body ends in a `ret` (`retOk`), so its claim under any continuation is under `False`
(`holdsList_lastRet`), which `Local.run_of_body` reads with the parameters' cells (`entryOk`).
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
  LeanVM.Guest.Local LeanVM.Guest.EmitFacts

public section

/-- The walk's environment of function `j` at frame `fp`. -/
@[expose] noncomputable def walkEnv (j : ℕ) (X : Ctx) (A : Choices) {κ : ℕ} (L : MemoryImage κ) (fp : K) (k : ℕ)
    (Prog : Core.Program) (cert : FnId → Cert) (A' : FnId → K → List E → List E → Prop) : Env where
  X := X
  loc := locTrieFrom A.locs 0 .nil
  fs := A.fs
  np := (coreOf j).params.length
  code := (fnOf j).code
  κ := κ
  L := L
  fp := fp
  Kb := k
  CR := RL Prog L cert A'
  kret := RetW L fp (certOf j) (coreOf j).params.length (j == 1) k
  Q := True

theorem sigIs_spec {ss : List Sig} {f : FnId} {na nr : ℕ} (h : sigIs ss f na nr = true) :
    ∃ s ∈ ss, s.id = f ∧ s.nargs = na ∧ s.nret = nr := by
  obtain ⟨s, hs, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at he
  exact ⟨s, hs, he.1.1, he.1.2, he.2⟩

/-- **A callee's contract** as the walk reads it. -/
theorem calleeOk_of {j : ℕ} {X : Ctx} {A : Choices} {κ : ℕ} {L : MemoryImage κ} {fp : K} {k : ℕ}
    {Prog : Core.Program} {cert : FnId → Cert} {A' : FnId → K → List E → List E → Prop} {Kn : Prop}
    (hX : CtxOf j X) (hs : calleesOk X ((certOf j).callees.map glob.sig) = true)
    (hg : (certOf j).callees.all good = true)
    (hC : ∀ i, FunSpecLtReached guestProgram L k (glob.sig i).entry (Pre glob L i) (Post Prog glob L cert A' i))
    (hjt : JTHolds glob L) {f : FnId} {na nr : ℕ}
    (hsig : sigIs ((certOf j).callees.map glob.sig) f na nr = true) :
    CalleeOk (walkEnv j X A L fp k Prog cert A') Kn f na nr := by
  obtain ⟨s, hsm, hname, hna, hnr⟩ := sigIs_spec hsig
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hsm
  have hgood := List.all_eq_true.mp hg i hi
  have hg' := hgood
  simp only [good, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hg'
  have hok := List.all_eq_true.mp hs _ (List.mem_map_of_mem hi)
  simp only [calleeOk, Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hpre, hmem⟩, hsem⟩, henv⟩ := hok
  unfold CalleeOk
  refine ⟨Pre glob L i, Post Prog glob L cert A' i, fun e he ↦ ?_, fun pv hQ ↦ ?_,
    fun _ _ args loop pv _ _ hlen hloop hf ↦ ⟨hgood, hjt, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨i', h1, h2, hn, he'⟩ := hX.2.2.2.1 f e he
    have : i = i' := by
      have := End.coreOf_id h1 h2
      have h' : (glob.sig i).id = i := rfl
      omega
    subst this
    rw [← he']
    exact hC i
  · have := hQ.rl
    rw [hname, hna, hnr] at this
    exact this
  · rcases henv with h | ⟨h, hl⟩
    · rw [List.isEmpty_iff.mp h]; exact EnvHolds.nil
    · rw [beq_iff_eq.mp h]
      obtain ⟨w, hw, hwK, hwl, hself⟩ := hf.ptr
      refine envHolds_single (show L.read (pv * addressOfIndex (2 + (glob.sig i).nargs)) = _ from ?_)
      have h2 : L.read (pv * addressOfIndex (2 + args.length)) = some w := hself (hloop (hname ▸ hl))
      rw [hna, ← hlen, h2, Core.eq_ofK_limb hwK, hwl]
      simp [Sym.val, addressOfIndex]
  · rw [List.isEmpty_iff.mp hpre]; intro p hp; simp at hp
  · rw [List.isEmpty_iff.mp hmem]; intro p hp; simp at hp
  · rw [List.isEmpty_iff.mp hsem]; intro p hp; simp at hp

/-- **The run at a function's entry** simulates the emitter's initial state. -/
theorem sim_init {E : Env} {np : ℕ} {fp0 : ℕ} {sites : List Site} {k : ℕ} (hk : k ≤ E.Kb)
    (hs : SafeReached guestProgram E.L k ⟨addressOfIndex E.X.entry, E.fp⟩)
    (hfp0 : has fp0 = true → CellIs E.L E.fp fp0 (.fpg 0)) : Sim E (init np E.X.main fp0 sites) k := by
  unfold init
  dsimp only
  refine ⟨hk, RunAt.of_safe rfl (by simpa using hs), ⟨hfp0, fun c e h ↦ ?_, fun d l h ↦ ?_, fun p b e w h ↦ ?_⟩, rfl⟩
  all_goals simp [getF] at h

/-- **A function's `RunSound` from the emitter's checks.** -/
theorem runSound_of_emit {j : ℕ} (hj : j < nFns) {X : Ctx} {A : Choices} (h : EmitAt j X A) : RunSound j := by
  obtain ⟨hX, hok, htab, hlocs, hfp1, -, hret, har, hent, hs, hg⟩ := h
  refine ⟨hfp1, fun L fp k Prog cert A' hfind hpows hκ hfp hcert hC hjt henv hpre hmem hsem hknown hsafe ↦ ?_⟩
  simp only [retOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff, Nat.beq_eq] at hret
  obtain ⟨⟨⟨hlast, hrets⟩, hpost⟩, hmainret⟩ := hret
  simp only [entryOk, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at hent
  obtain ⟨⟨⟨hlen, hcells⟩, hrun⟩, hfp0⟩ := hent
  set E := walkEnv j X A L fp k Prog cert A' with hE
  have hloc : E.loc = locTrieFrom (certOf j).locs 0 .nil := by rw [hE, walkEnv, hlocs]
  have hσ : E.σ = valG L fp (certOf j) := Env.σ_eq_valG hloc hlen
  have hEok : EnvOk E := ⟨hX.2.2.1, fun hm ↦ hfp (by rw [hfp1]; exact hX.2.1 ▸ hm),
    by rw [show E.X.entry = (fnOf j).entryPc from hX.1]; exact Exec.guest_fetches (End.fnOf_mem hj), hκ⟩
  have hnret0 : (j == 1) = true → (certOf j).nret = 0 := fun hm ↦ by
    rcases hmainret with h | h
    · rw [hfp1, hm] at h; cases h
    · exact h
  have hB : BodyHyps E True ((certOf j).callees.map glob.sig) (certOf j).nret := by
    refine ⟨hEok, fun _ ↦ by rw [show E.X.pre = (certOf j).pre from hX.2.2.2.2.2]; exact hpre,
      fun f na nr h ↦ calleeOk_of hX hs hg hC hjt h, fun vs hl ↦ ⟨fun hm st k' hR ↦ ?_, fun hm ↦ ?_⟩,
      fun h0 k' hk' r hr hs' ↦ ?_, fun p ↦ ?_⟩
    · refine ⟨by rw [hR.words, hl]; rfl, fun _ ↦ ?_, by rw [hpost]; intro p hp; simp at hp⟩
      obtain ⟨k'', hk'', r, hr, hs'⟩ := hR.back
      exact ⟨k'', by have := hR.sim.le; exact lt_of_lt_of_le hk'' this, r, hr, hs'⟩
    · have h0 := hnret0 (hX.2.1 ▸ hm)
      rw [h0] at hl
      obtain rfl := List.eq_nil_of_length_eq_zero hl
      exact ⟨by rw [h0]; rfl, fun h ↦ absurd (hX.2.1 ▸ hm) (by rw [h]; decide), by rw [hpost]; intro p hp; simp at hp⟩
    · exact ⟨by rw [h0]; rfl, fun _ ↦ ⟨k', hk', r, hr, hs'⟩, by rw [hpost]; intro p hp; simp at hp⟩
    · rw [hloc, cellOf_locTrie hlen]
      rw [List.getD_eq_getElem?_getD]
      cases hg : (certOf j).locs[p.idx]? with
      | none => simp only [Option.getD_none]; decide
      | some c => simpa using hcells c (List.mem_of_getElem? hg)
  have hAg : Agrees E (E.B (coreOf j).body (init (coreOf j).params.length E.X.main A.fp0 A.sites)) := by
    rw [← run_eq_B (E := E) (A := A) rfl rfl rfl]
    exact agrees_run hok htab hjt
  have hS0 : Sim E (init (coreOf j).params.length E.X.main A.fp0 A.sites) k :=
    sim_init le_rfl (by show SafeReached guestProgram L k ⟨addressOfIndex X.entry, fp⟩; rw [hX.1]; exact hsafe)
      fun hc ↦ by
      rcases hfp0 with h0 | h0
      · simp [has, h0] at hc
      · split at h0
        · rename_i hg
          exact henv _ _ hg
        · cases h0
  have hall := blockSim_body hB (coreOf j).body har hrets _ k trivial hS0 hAg True fun _ _ ↦ trivial
  have hall' := (holdsListQ_true _ _ _).mp hall
  have hall'' := holdsList_lastRet hlast (N' := False) hall'
  rw [hσ] at hall''
  refine run_of_body hfind hκ hfp hcert hfp1.symm (fun m hm ↦ ?_) hall''
  rw [← cellOf_locTrie hlen]
  exact runAt_sound hrun m hm

/-- **The emitter's soundness**: the functions whose emitter checks fail keep today's local check
(`runSound_of_localPass`, `Emit/All.lean`). -/
theorem emit_sound : EmitSound := fun _ _ hj _ _ h ↦ runSound_of_emit hj h

end

end LeanVM.Guest.Emit
