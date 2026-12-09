/-
  LeanVM.Guest.Emit.SoundGlue

  The emitter's soundness on the guest: `RunSound j` of a function whose emitter checks pass.
-/

module

public import LeanVM.Guest.Emit.Sound
public import LeanVM.Guest.Emit.Spec
import LeanVM.Guest.Emit.CtlSim
import LeanVM.Guest.Emit.AtomSim
import LeanVM.Guest.Emit.SelOk
import LeanVM.Guest.SoundBase
import LeanVM.Parameters.Field
import Mathlib.Algebra.CharP.Two

/-!
# `RunSound` from the emitter's checks

`emit_sound`: function `j`'s emitter checks (`EmitAt`) give `RunSound j`; its callees are
functions the program checks, with bounds, bounds on memory and tagged tuples its calls test, bounds
after its calls file, and no self frame pointer cell but a loop callee's, which its calls store
(`calleesOk`). The walk's environment
is the function's (`walkEnv`, its `kret` the return words `Local.RetW`, `Q := True`);
`blockSim_body` gives the body's claim from the run at its entry (`sim_init`) and the code agreeing
(`agrees_run`), under `BodyHyps` (`bodyHyps_of`):

* the facts known, `CutsBelow`: each cut's bounds on memory and tagged tuples, for the cuts before
  the code's end, which the selector tests (`memsAt`) and the calls' tests (`semsAt`) read;
* the callees' contracts (`calleeOk_of`): the callee a call names with its arity (`arityOk`) is
  the one its entry is (its index), its contract `RunSound`'s premise, its precondition its
  bounds (`preCallOk_sound`), bounds on memory (`memCallOk_sound`), tagged tuples (`semCallOk_sound`)
  and a loop callee's own pointer, which the call's frame holds (`CallFrame`), its postcondition its
  bounds after;
* the return's continuation (`RetFacts` to `RetW`, `retOk`: the arity, none in `main`, no bounds
  after), a tail call's `kret []`;
* the cells' bound (`entryOk`).

A cut's facts follow from its statements before it (`RunSound`'s premise): their walk on the code
up to the cut's offset (`cutsOk`, `agrees_take`), where every test reads only earlier cuts' facts,
gives them, so `CutsBelow` holds below every offset, by induction on it.
The body ends in a `ret` (`retOk`), so its claim under any continuation is under `False`
(`holdsList_lastRet`), which `Local.run_of_body` reads with the parameters' cells (`entryOk`).
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
  LeanVM.Guest.Local LeanVM.Guest.EmitFacts

public section

/-- The walk's environment of function `j` at frame `fp`, over the code `code` with the return
continuation `kret`: the function's own (`walkEnv`), or a prefix of its code with none, for the
statements before a cut (`prefix_holds`). -/
@[expose] noncomputable def walkEnvC (j : ℕ) (X : Ctx) (A : Choices) {κ : ℕ} (L : MemoryImage κ) (R : KeccakRows) (fp : K)
    (k : ℕ)
    (Prog : Core.Program) (cert : FnId → Cert) (A' : FnId → K → List E → List E → Prop)
    (code : List OffsetInstruction) (kret : List E → Prop) : Env where
  X := X
  loc := locTrieFrom A.locs 0 .nil
  fs := A.fs
  np := (coreOf j).params.length
  code := code
  κ := κ
  L := L
  R := R
  fp := fp
  Kb := k
  CR := RL Prog L R cert A'
  kret := kret
  Q := True

/-- The walk's environment of function `j` at frame `fp`. -/
noncomputable abbrev walkEnv (j : ℕ) (X : Ctx) (A : Choices) {κ : ℕ} (L : MemoryImage κ) (R : KeccakRows) (fp : K)
    (k : ℕ)
    (Prog : Core.Program) (cert : FnId → Cert) (A' : FnId → K → List E → List E → Prop) : Env :=
  walkEnvC j X A L R fp k Prog cert A' (fnOf j).code (RetW L fp (certOf j) (coreOf j).params.length (j == 1) k)

theorem CtxOf.pre {j : ℕ} {X : Ctx} (h : CtxOf j X) : X.pre = (certOf j).pre := h.2.2.2.2.2.1
theorem CtxOf.sem {j : ℕ} {X : Ctx} (h : CtxOf j X) : X.sem = (certOf j).sem := h.2.2.2.2.2.2.1
theorem CtxOf.mem {j : ℕ} {X : Ctx} (h : CtxOf j X) : X.mem = (certOf j).mem := h.2.2.2.2.2.2.2.1
theorem CtxOf.cuts {j : ℕ} {X : Ctx} (h : CtxOf j X) : ∀ c ∈ X.cuts, c ∈ (certOf j).cuts := h.2.2.2.2.2.2.2.2.1
theorem CtxOf.post {j : ℕ} {X : Ctx} (h : CtxOf j X) : X.post = (certOf j).post := h.2.2.2.2.2.2.2.2.2

theorem sigIs_spec {ss : List Sig} {f : FnId} {na nr : ℕ} (h : sigIs ss f na nr = true) :
    ∃ s ∈ ss, s.id = f ∧ s.nargs = na ∧ s.nret = nr := by
  obtain ⟨s, hs, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at he
  exact ⟨s, hs, he.1.1, he.1.2, he.2⟩

/-! ## The cuts' facts -/

/-- **The cuts' facts** at frame `fp`, those of the context's cuts starting before offset `B`: the
bounds on memory they know and the tagged tuples they hand on. -/
def CutsBelow (X : Ctx) {κ : ℕ} (L : MemoryImage κ) (R : KeccakRows) (fp : K) (B : ℕ) : Prop :=
  ∀ c ∈ X.cuts, c.J < B → MemKnown L fp c.known ∧ MemIf L fp c.knownIf ∧ SemHolds glob L R fp c.sems

section Facts

variable {j : ℕ} {X : Ctx} {κ : ℕ} {L : MemoryImage κ} {R : KeccakRows} {fp : K} {B pc : ℕ}

theorem mem_cutsAt {c : Check.Cut} (hc : c ∈ cutsAt X pc) : c ∈ X.cuts ∧ c.J ≤ pc := by
  unfold cutsAt at hc
  obtain ⟨hc, hJ⟩ := List.mem_filter.mp hc
  exact ⟨hc, Nat.ble_eq.mp hJ⟩

/-- **The bounds on memory known at `pc`** (`memsAt`) hold, `pc` before `B`. -/
theorem memsAt_holds (hX : CtxOf j X) (hmem : MemPre L fp (certOf j).mem) (hK : CutsBelow X L R fp B)
    (hpc : pc < B) : MemIf L fp (memsAt X pc) := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rw [hX.mem] at hm
    exact memIf_of_pre hmem m hm
  · obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨hc, hJ⟩ := mem_cutsAt hc
    obtain ⟨h1, h2, -⟩ := hK c hc (by omega)
    rcases List.mem_append.mp hm with hm | hm
    · exact memIf_of_known h1 m hm
    · exact h2 m hm

/-- **The tagged tuples known at `pc`** (`semsAt`) hold, `pc` before `B`. -/
theorem semsAt_holds (hX : CtxOf j X) (hsem : SemHolds glob L R fp (certOf j).sem) (hK : CutsBelow X L R fp B)
    (hpc : pc < B) : ∀ q ∈ semsAt X pc, SemRel glob q.1 (rdG L R) (q.2.map (wd L fp)) := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · rw [hX.sem] at hq
    exact hsem q hq
  · obtain ⟨c, hc, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨hc, hJ⟩ := mem_cutsAt hc
    exact (hK c hc (by omega)).2.2 q hq

end Facts

/-- A cell the scope checks to hold the word of limbs `(k0, 0)`. -/
theorem ScopeHolds.imm {E : Env} {sc : Scope} (h : ScopeHolds E sc) {c k0 : ℕ} (hc : holds sc c k0 = true) :
    wd E.L E.fp c = OffsetInstruction.immediateWord k0 0 := by
  have hc' := hc
  simp only [holds, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hc'
  rcases hc'.2 with ha | ⟨rfl, -⟩
  · obtain ⟨w, hr, hw⟩ := h.availSet ha
    rw [wd_of hr]
    exact hw
  · rw [wd_one (h.one hc), EmitFacts.imm_one]

/-- A call's test of its callee's precondition tests its bounds. -/
theorem preCallOk_of {X : Ctx} {sc : Scope} {pc : ℕ} {oc : Option ℕ} {sel : Option (ℕ × ℕ)} {f : FnId}
    {args : List ℕ} (h : semCallOk X sc pc oc sel f args = true) : preCallOk X sc f args = true := by
  unfold semCallOk at h
  exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1

/-- A call's test of its callee's precondition tests its bounds on memory. -/
theorem memCallOk_of {X : Ctx} {sc : Scope} {pc : ℕ} {oc : Option ℕ} {sel : Option (ℕ × ℕ)} {f : FnId}
    {args : List ℕ} (h : semCallOk X sc pc oc sel f args = true) : memCallOk X sc pc f args = true := by
  unfold semCallOk at h
  exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2

/-- **A call's test of its callee's bounds is sound** (`preCallOk`): the function's precondition
holding, each callee bound is on an argument cell bounded in the scope or by the precondition, whose
word the frame the call set up holds. -/
theorem preCallOk_sound {E : Env} (hpw : E.X.pows.Ok) {sc : Scope} (hS : ScopeHolds E sc)
    (hpre : BndHolds E.L E.fp E.X.pre) {f : FnId} {args : List ℕ} {nfp : ℕ} {loop : Bool} {pv : K}
    (h : preCallOk E.X sc f args = true) (hf : CallFrame E nfp args loop pv) : BndHolds E.L pv (preOf E.X f) := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h1
  obtain ⟨⟨h2, hl⟩, hb⟩ := h1
  -- the argument cell's bound: filed, the precondition's, or a table's
  obtain ⟨e, he, hc⟩ : ∃ e < p.2, CellIs E.L E.fp (frameCell args p.1) (.gp e) := by
    unfold bndKn at hb
    rcases Bool.or_eq_true_iff.mp hb with hb | hb
    swap
    · unfold boundLe at hb
      split at hb
      · rename_i m hm
        obtain ⟨e, he, hw⟩ := hS.tabOf hpw hm
        exact ⟨e, by have := Nat.ble_eq.mp hb; omega, cellIs_of_wd hw⟩
      · cases hb
    rcases (Bool.or_eq_true _ _).mp hb with hb | hb
    · unfold bndOk at hb
      split at hb
      · rename_i m hm
        obtain ⟨e, he, hc⟩ := hS.bnd _ m hm
        exact ⟨e, by have := Nat.ble_eq.mp hb; omega, hc⟩
      · cases hb
    · obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp hb
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hq'
      obtain ⟨e, he, hr⟩ := hpre q hq
      refine ⟨e, by omega, ?_⟩
      rw [← hq'.1]
      exact hr
  have e2 := hf.stored _ hl
  rw [show 2 + (p.1 - 2) = p.1 by omega] at e2
  refine ⟨e, he, ?_⟩
  rw [← e2]
  simp only [frameCell, nth_eq hl] at hc
  exact hc

theorem loadsAny_sound {p : ℕ × ℕ → Bool} :
    ∀ {t : Trie (List (ℕ × ℕ))}, loadsAny p t = true → ∃ d l, getF t d = some l ∧ ∃ q ∈ l, p q = true
  | .nil, h => absurd h Bool.false_ne_true
  | .node v l r, h => by
    have h' : (∃ l0, v = some l0 ∧ l0.any p = true) ∨ loadsAny p l = true ∨ loadsAny p r = true := by
      cases v with
      | none =>
        have h'' : (false || loadsAny p l || loadsAny p r) = true := h
        simp only [Bool.or_eq_true, Bool.false_eq_true, false_or] at h''
        exact Or.inr h''
      | some l0 =>
        have h'' : (l0.any p || loadsAny p l || loadsAny p r) = true := h
        simp only [Bool.or_eq_true] at h''
        rcases h'' with (h'' | h'') | h''
        exacts [Or.inl ⟨l0, rfl, h''⟩, Or.inr (Or.inl h''), Or.inr (Or.inr h'')]
    rcases h' with ⟨l0, rfl, hv⟩ | hl | hr
    · obtain ⟨q, hq, hp⟩ := List.any_eq_true.mp hv
      exact ⟨0, l0, rfl, q, hq, hp⟩
    · obtain ⟨d, l', hd, hq⟩ := loadsAny_sound hl
      exact ⟨2 * d + 1, l', by rw [getF_node_left]; exact hd, hq⟩
    · obtain ⟨d, l', hd, hq⟩ := loadsAny_sound hr
      exact ⟨2 * d + 2, l', by rw [getF_node_right]; exact hd, hq⟩

/-- **A call's test of its callee's bounds on memory is sound** (`memCallOk`): the bounds on memory
known at its offset holding, the word each callee bound names was read by a dominating load through
the argument cell, whose word the frame the call set up holds, and is bounded. -/
theorem memCallOk_sound {E : Env} {sc : Scope} (hS : ScopeHolds E sc) {pc : ℕ}
    (hmem : MemIf E.L E.fp (memsAt E.X pc)) {f : FnId} {args : List ℕ} {nfp : ℕ} {loop : Bool} {pv : K}
    (h : memCallOk E.X sc pc f args = true) (hf : CallFrame E nfp args loop pv) : MemPre E.L pv (memOf E.X f) := by
  intro m hm
  have h1 := List.all_eq_true.mp h m hm
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h1
  obtain ⟨⟨⟨⟨h2, hl⟩, h32⟩, hld⟩, hk⟩ := h1
  -- a dominating load reads the word through the argument cell
  obtain ⟨d, l, hd, q, hq, hqe⟩ := loadsAny_sound hld
  simp only [Bool.and_eq_true, Nat.beq_eq] at hqe
  obtain ⟨pc', hh⟩ := hS.loads d l hd q hq
  rw [hqe.1, hqe.2] at hh
  obtain ⟨w, v, hw, hwK, -, hr⟩ := hh
  -- a bound known at `pc` bounds it
  obtain ⟨k, hk', hke⟩ := List.any_eq_true.mp hk
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hke
  obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hke
  obtain ⟨e, he, rfl⟩ := hmem.once hk' (by rw [hk2]; exact h32)
    (show Core.LoadHolds E.L.read (wd E.L E.fp k.1) k.2.1 v by rw [hk1, hk2, wd_of hw]; exact ⟨hwK, hr⟩)
  have e2 := hf.stored _ hl
  rw [show 2 + (m.1 - 2) = m.1 by omega] at e2
  simp only [frameCell, nth_eq hl] at hw
  exact ⟨w, by rw [← e2]; exact hw, hwK, e, by omega, hr⟩

/-- **A call's test of its callee's tagged tuples is sound** (`semCallOk`): the tuples known at its
offset holding, its condition not zero and a dispatch's selector at its arm, the callee's tuples
hold of the frame the call set up. -/
theorem semCallOk_sound {E : Env} {sc : Scope} (hS : ScopeHolds E sc) {pc : ℕ} {oc : Option ℕ}
    {sel : Option (ℕ × ℕ)} {f : FnId} {args : List ℕ} {nfp : ℕ} {loop : Bool} {pv : K}
    (hsems : ∀ q ∈ semsAt E.X pc, SemRel glob q.1 (rdG E.L E.R) (q.2.map (wd E.L E.fp)))
    (h : semCallOk E.X sc pc oc sel f args = true) (hoc : ∀ c ∈ oc, wd E.L E.fp c ≠ 0)
    (hsel : ∀ p ∈ sel, CellIs E.L E.fp p.1 (.gp p.2)) (hf : CallFrame E nfp args loop pv) :
    SemHolds glob E.L E.R pv (semOf E.X f) := by
  unfold semCallOk at h
  replace h := ((Bool.and_eq_true _ _).mp h).2
  intro s hs'
  have h1 := List.all_eq_true.mp h s hs'
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq] at h1
  obtain ⟨hr, hk⟩ := h1
  have hmap : s.2.map (wd E.L pv) = (s.2.map (frameCell args)).map (wd E.L E.fp) := by
    rw [List.map_map]
    refine List.map_congr_left fun o ho ↦ ?_
    obtain ⟨h2, hl⟩ := hr o ho
    have e := hf.stored _ hl
    rw [show 2 + (o - 2) = o by omega] at e
    simp only [Function.comp, frameCell, nth_eq hl, wd, e]
  rcases hk with (hk | hk) | hk
  · -- known, with its tag or conditional on a `SET`
    obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp hk
    simp only [Bool.and_eq_true, Bool.or_eq_true, beqN_eq, beq_iff_eq, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at hq'
    obtain ⟨hq2, hq1 | ⟨⟨⟨⟨h32, hb⟩, hlt⟩, hkp⟩, hset⟩⟩ := hq'
    · rw [hmap, ← hq2, ← hq1]
      exact hsems q hq
    · have hq := hsems q hq
      have hkq : impPos q.1 < q.2.length := by rw [hq2]; exact hkp
      have himm : (q.2.map (wd E.L E.fp)).getD (impPos q.1) 0 =
          OffsetInstruction.immediateWord (impImm q.1) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hkq, Option.map_some,
          Option.getD_some, ← nth_eq hkq, hq2]
        exact ScopeHolds.imm hS hset
      unfold SemRel at hq ⊢
      simp only [show ¬ 2 ^ 32 ≤ s.1 by omega, show ¬ 2 ^ 31 ≤ s.1 by omega, ↓reduceIte]
      simp only [h32, ↓reduceIte] at hq
      rw [hmap, ← hq2, ← hb]
      exact hq himm
  · -- a pair the condition's `XOR` makes differ
    obtain ⟨ht, hm⟩ := hk
    have ht' : s.1 = tagNe := Nat.eq_of_beq_eq_true ht
    obtain - | c := oc
    · simp at hm
    generalize hcs : s.2.map (frameCell args) = cs at hm hmap
    rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨d, cs⟩⟩⟩
    · simp at hm
    · simp at hm
    swap
    · simp at hm
    have hm' : availXor sc c a b = true := hm
    unfold availXor at hm'
    split at hm'
    · rename_i x y z hx
      obtain ⟨pcx, hxe⟩ := hS.avail _ _ hx
      have hsum := perm3_wd hm' (wd_xor (pc := pcx) hxe)
      have hc0 := hoc c rfl
      have hw : SemRel glob tagNe (rdG E.L E.R) [wd E.L E.fp a, wd E.L E.fp b] := by
        unfold SemRel SemRel0
        simp only [tagNe, show ¬ 2 ^ 32 ≤ 1 by omega, show ¬ 2 ^ 31 ≤ 1 by omega, ↓reduceIte,
          List.getD_cons_zero, List.getD_cons_succ]
        intro hab
        rw [hab, CharTwo.add_self_eq_zero] at hsum
        exact hc0 hsum
      rw [hmap, ht']
      exact hw
    · cases hm' 
  · -- at a dispatch's arm, known with the selector appended
    obtain - | ⟨xc, e⟩ := sel
    · cases hk
    · simp only [Bool.and_eq_true, Nat.blt_eq] at hk
      obtain ⟨⟨hlt, he⟩, hq⟩ := hk
      obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp hq
      simp only [Bool.and_eq_true, beqN_eq, beq_iff_eq, Nat.beq_eq] at hq'
      obtain ⟨hq1, hq2⟩ := hq'
      have hq := hsems q hq
      obtain ⟨h1, h2, hb, ha⟩ := selTag_decode hlt he
      unfold SemRel at hq ⊢
      rw [hq1] at hq
      simp only [h1, h2, ↓reduceIte, hb, ha] at hq
      rw [hq2] at hq
      simp only [List.map_append, List.map_cons, List.map_nil, List.getLast?_concat,
        List.dropLast_concat] at hq
      simp only [show ¬ 2 ^ 32 ≤ s.1 by omega, show ¬ 2 ^ 31 ≤ s.1 by omega, ↓reduceIte]
      rw [hmap]
      exact hq (by rw [wd_cellIs (hsel (xc, e) rfl)]; rfl)

/-- **A callee's contract** as the walk reads it, at any code and continuation: the facts known are
the cuts' before the code's end (`CutsBelow`). -/
theorem calleeOk_of {j : ℕ} {X : Ctx} {A : Choices} {κ : ℕ} {L : MemoryImage κ} {R : KeccakRows} {fp : K} {k : ℕ}
    {Prog : Core.Program} {cert : FnId → Cert} {A' : FnId → K → List E → List E → Prop}
    {code : List OffsetInstruction} {kret : List E → Prop}
    (hX : CtxOf j X) (hs : calleesOk X ((certOf j).callees.map glob.sig) = true)
    (hg : (certOf j).callees.all good = true)
    (hC : ∀ i, FunSpecLtReached guestProgram L k (glob.sig i).entry (Pre glob L R i) (Post Prog glob L R cert A' i))
    (hjt : JTHolds glob L) (hsem : SemHolds glob L R fp (certOf j).sem) (hpreJ : BndHolds L fp (certOf j).pre)
    (hmemJ : MemPre L fp (certOf j).mem)
    {f : FnId} {na nr : ℕ} (hsig : sigIs ((certOf j).callees.map glob.sig) f na nr = true) :
    CalleeOk (walkEnvC j X A L R fp k Prog cert A' code kret) (CutsBelow X L R fp code.length) f na nr := by
  obtain ⟨s, hsm, hname, hna, hnr⟩ := sigIs_spec hsig
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hsm
  have hgood := List.all_eq_true.mp hg i hi
  have hok := List.all_eq_true.mp hs _ (List.mem_map_of_mem hi)
  simp only [calleeOk, Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨hpe, hpo⟩, hmem⟩, hsemf⟩, henv⟩ := hok
  have hsemf := beq_iff_eq.mp hsemf
  have hpe := beq_iff_eq.mp hpe
  have hpo := beq_iff_eq.mp hpo
  have hmem := beq_iff_eq.mp hmem
  unfold CalleeOk
  refine ⟨Pre glob L R i, Post Prog glob L R cert A' i, fun e he ↦ ?_, fun pv hQ ↦ ?_,
    fun sc pc oc sel _ args loop pv hK hsc hpc hck hoc hsl hlen hloop hf ↦ ⟨hgood, hjt, ?_, ?_, ?_, ?_⟩⟩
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
    refine ⟨this, ?_⟩
    show BndHolds L pv (postOf X f)
    rw [← hname, hpo]
    exact hQ.bnd
  · rcases henv with h | ⟨h, hl⟩
    · rw [List.isEmpty_iff.mp h]; exact EnvHolds.nil
    · rw [beq_iff_eq.mp h]
      obtain ⟨w, hw, hwK, hwl, hself⟩ := hf.ptr
      refine envHolds_single (show L.read (pv * addressOfIndex (2 + (glob.sig i).nargs)) = _ from ?_)
      have h2 : L.read (pv * addressOfIndex (2 + args.length)) = some w := hself (hloop (hname ▸ hl))
      rw [hna, ← hlen, h2, Core.eq_ofK_limb hwK, hwl]
      simp [Sym.val, addressOfIndex]
  · rw [← hpe, hname]
    exact preCallOk_sound hX.2.2.1 hsc (by show BndHolds L fp X.pre; rw [hX.pre]; exact hpreJ) (preCallOk_of hck) hf
  · rw [← hmem, hname]
    exact memCallOk_sound hsc (memsAt_holds hX hmemJ hK hpc) (memCallOk_of hck) hf
  · rw [← hsemf, hname]
    exact semCallOk_sound hsc (semsAt_holds hX hsem hK hpc) hck hoc hsl hf

/-- **The run at a function's entry** simulates the emitter's initial state. -/
theorem sim_init {E : Env} {np : ℕ} {fp0 : ℕ} {sites : List Site} {k : ℕ} (hk : k ≤ E.Kb)
    (hs : SafeReached guestProgram E.L k ⟨addressOfIndex E.X.entry, E.fp⟩)
    (hfp0 : has fp0 = true → CellIs E.L E.fp fp0 (.fpg 0)) : Sim E (init np E.X.main fp0 sites) k := by
  unfold init
  dsimp only
  refine ⟨hk, RunAt.of_safe rfl (by simpa using hs), ⟨hfp0, fun c e h ↦ ?_, fun d l h ↦ ?_, fun p b e w h ↦ ?_,
    fun c n h ↦ ?_⟩, rfl⟩
  all_goals simp [getF] at h

/-! ## A body's prefix -/

theorem retsL_append (n : ℕ) : ∀ a b : List Core.Stmt, retsL n (a ++ b) = (retsL n a && retsL n b)
  | [], _ => by simp [retsL]
  | s :: a, b => by simp only [List.cons_append, retsL, retsL_append n a b, Bool.and_assoc]

theorem aritiesL_append (ss : List Sig) : ∀ a b : List Core.Stmt, aritiesL ss (a ++ b) = (aritiesL ss a && aritiesL ss b)
  | [], _ => by simp [aritiesL]
  | s :: a, b => by simp only [List.cons_append, aritiesL, aritiesL_append ss a b, Bool.and_assoc]

theorem fetches_take {pc : ℕ} {code : List OffsetInstruction} (h : Fetches guestProgram pc code) (n : ℕ) :
    Fetches guestProgram pc (code.take n) := fun i ins hi ↦ h i ins (by
  rw [List.getElem?_take] at hi
  split at hi
  · exact hi
  · cases hi)

/-- A state the code agrees with, its output at most `n` long, agrees with the code's first `n`
instructions. -/
theorem agrees_take {En : Env} {st : St} {n : ℕ} {kr : List E → Prop} (hA : Agrees En st)
    (hn : st.out.length ≤ n) : Agrees { En with code := En.code.take n, kret := kr } st := by
  refine ⟨fun i e he ↦ ?_, hA.2⟩
  obtain ⟨ins, hw, hok⟩ := hA.1 i e he
  have hi : i < st.out.length := by
    have := (List.getElem?_eq_some_iff.mp he).1
    rwa [List.length_reverse] at this
  exact ⟨ins, by rw [List.getElem?_take_of_lt (by omega)]; exact hw, hok⟩

/-! ## A function -/

section Run

variable {j : ℕ} {X : Ctx} {A : Choices} {κ : ℕ} {L : MemoryImage κ} {R : KeccakRows} {fp : K} {k : ℕ} {Prog : Core.Program}
  {cert : FnId → Cert} {A' : FnId → K → List E → List E → Prop}

/-- **What every walk of function `j`'s body reads**, at any code and continuation: the code
fetched, the bounds, memory and tagged tuples of its precondition, the callees' contracts, the cells' bound;
the returns' continuation given apart. -/
theorem bodyHyps_of (hj : j < nFns) (hX : CtxOf j X) (hlocs : A.locs = (certOf j).locs)
    (hlen : (certOf j).locs.length < 2 ^ indexDepth)
    (hcells : ∀ c ∈ (certOf j).locs, c + 1 < 2 ^ indexDepth)
    (hs : calleesOk X ((certOf j).callees.map glob.sig) = true) (hg : (certOf j).callees.all good = true)
    (hκ : κ ≤ 32) (hT : KeccakTable guestProgram L R) (hfp : X.main = true → fp = 1)
    (hC : ∀ i, FunSpecLtReached guestProgram L k (glob.sig i).entry (Pre glob L R i) (Post Prog glob L R cert A' i))
    (hjt : JTHolds glob L) (hpre : BndHolds L fp (certOf j).pre) (hmem : MemPre L fp (certOf j).mem)
    (hsem : SemHolds glob L R fp (certOf j).sem) {n : ℕ} {kret : List E → Prop}
    (hret : ∀ vs : List Core.V, vs.length = (certOf j).nret →
      (X.main = false → ∀ st k', RetFacts (walkEnvC j X A L R fp k Prog cert A' ((fnOf j).code.take n) kret) st k' vs →
        kret (vs.map (walkEnvC j X A L R fp k Prog cert A' ((fnOf j).code.take n) kret).σ)) ∧
      (X.main = true → kret (vs.map (walkEnvC j X A L R fp k Prog cert A' ((fnOf j).code.take n) kret).σ)))
    (htail : (certOf j).nret = 0 → ∀ k' < k, ∀ r, retRegs L fp = some r → SafeReached guestProgram L k' r → kret []) :
    BodyHyps (walkEnvC j X A L R fp k Prog cert A' ((fnOf j).code.take n) kret)
      (CutsBelow X L R fp ((fnOf j).code.take n).length) ((certOf j).callees.map glob.sig) (certOf j).nret := by
  refine ⟨⟨hX.2.2.1, hfp, ?_, hκ, hT⟩, fun _ ↦ by show BndHolds L fp X.pre; rw [hX.pre]; exact hpre,
    fun hK _ hpc ↦ memsAt_holds hX hmem hK hpc, fun f na nr h ↦ calleeOk_of hX hs hg hC hjt hsem hpre hmem h,
    hret, htail,
    fun p ↦ ?_⟩
  · show Fetches guestProgram X.entry ((fnOf j).code.take n)
    rw [hX.1]
    exact fetches_take (Exec.guest_fetches (End.fnOf_mem hj)) n
  · show cellOf (locTrieFrom A.locs 0 .nil) p + 1 < 2 ^ indexDepth
    rw [hlocs, cellOf_locTrie hlen, List.getD_eq_getElem?_getD]
    cases hg : (certOf j).locs[p.idx]? with
    | none => simp only [Option.getD_none]; decide
    | some c => simpa using hcells c (List.mem_of_getElem? hg)

/-- **The statements before a cut hold** (the premise of `RunSound`'s cut facts): the cut's prefix
is walked on the code up to its offset `J` with no return continuation, its run ending there with
nothing pending (`cutsOk`'s test `ce`), so every test inside reads only the facts of cuts before
`J` (`hK`); the whole body's run agreeing with the code, so does the prefix's (`emitL_append`,
`agrees_take`). -/
theorem prefix_holds (hj : j < nFns) (hX : CtxOf j X) (hlocs : A.locs = (certOf j).locs)
    (hlen : (certOf j).locs.length < 2 ^ indexDepth)
    (hcells : ∀ c ∈ (certOf j).locs, c + 1 < 2 ^ indexDepth)
    (hs : calleesOk X ((certOf j).callees.map glob.sig) = true) (hg : (certOf j).callees.all good = true)
    (hκ : κ ≤ 32) (hT : KeccakTable guestProgram L R) (hfp : X.main = true → fp = 1)
    (hC : ∀ i, FunSpecLtReached guestProgram L k (glob.sig i).entry (Pre glob L R i) (Post Prog glob L R cert A' i))
    (hjt : JTHolds glob L) (hpre : BndHolds L fp (certOf j).pre) (hmem : MemPre L fp (certOf j).mem)
    (hsem : SemHolds glob L R fp (certOf j).sem)
    (hinit : ∀ code kret, Sim (walkEnvC j X A L R fp k Prog cert A' code kret)
      (init (coreOf j).params.length X.main A.fp0 A.sites) k)
    (hAg : Agrees (walkEnv j X A L R fp k Prog cert A') (Emit.run X (coreOf j) A))
    (har : arityOk (coreOf j) ((certOf j).callees.map glob.sig) = true)
    (hrets : retsL (certOf j).nret (coreOf j).body = true) {c : Check.Cut}
    (ce : cutEnd c.J (emitL X (locTrieFrom A.locs 0 .nil) A.fs (coreOf j).params.length
      ((coreOf j).body.take c.start) (init (coreOf j).params.length X.main A.fp0 A.sites)) = true)
    (hK : CutsBelow X L R fp ((fnOf j).code.take c.J).length) :
    Core.Stmt.HoldsList (RL Prog L R cert A') (rdG L R)
      (walkEnvC j X A L R fp k Prog cert A' ((fnOf j).code.take c.J) (fun _ ↦ True)).σ
      ((coreOf j).body.take c.start) True (fun _ ↦ True) := by
  set P := emitL X (locTrieFrom A.locs 0 .nil) A.fs (coreOf j).params.length
    ((coreOf j).body.take c.start) (init (coreOf j).params.length X.main A.fp0 A.sites)
  -- the prefix's run is a prefix of the body's, and ends at most at `J`
  have hPg : Grows P (Emit.run X (coreOf j) A) := by
    show Grows P (emitL X (locTrieFrom A.locs 0 .nil) A.fs (coreOf j).params.length (coreOf j).body _)
    conv_rhs => rw [← List.take_append_drop c.start (coreOf j).body]
    rw [emitL_append _ _ _ ce]
    exact grows_emitL _ _ _ _ _ _
  have hPpc : P.pc = P.out.length := (grows_emitL _ _ _ _ _ _).pc_len rfl
  have hPJ : P.pc ≤ c.J := by
    simp only [cutEnd, Bool.and_eq_true, Nat.ble_eq] at ce
    exact ce.2
  have hAg' : Agrees (walkEnvC j X A L R fp k Prog cert A' ((fnOf j).code.take c.J) (fun _ ↦ True)) P :=
    agrees_take (hAg.of_grows hPg) (by omega)
  -- the prefix's calls and returns are the body's
  have hb : (retsL (certOf j).nret ((coreOf j).body.take c.start) &&
      retsL (certOf j).nret ((coreOf j).body.drop c.start)) = true := by
    rw [← retsL_append, List.take_append_drop]; exact hrets
  have ha : (aritiesL ((certOf j).callees.map glob.sig) ((coreOf j).body.take c.start) &&
      aritiesL ((certOf j).callees.map glob.sig) ((coreOf j).body.drop c.start)) = true := by
    rw [← aritiesL_append, List.take_append_drop]; exact har
  simp only [Bool.and_eq_true] at hb ha
  have hB := bodyHyps_of (n := c.J) (kret := fun _ ↦ True) hj hX hlocs hlen hcells hs hg hκ hT hfp hC hjt hpre hmem
    hsem (fun _ _ ↦ ⟨fun _ _ _ _ ↦ trivial, fun _ ↦ trivial⟩) (fun _ _ _ _ _ _ ↦ trivial)
  exact (holdsListQ_true _ _ _).mp (blockSim_body hB _ ha.1 hb.1 _ k hK (hinit _ _) hAg' True fun _ _ ↦ trivial)

/-- **Every cut's facts hold**, below any offset: each cut's prefix is walked on the code up to its offset
(`cutsOk`, `prefix_holds`), where only earlier cuts' facts are read, by induction on the offset. -/
theorem cutsBelow_of_emit (hj : j < nFns) (hX : CtxOf j X) (hlocs : A.locs = (certOf j).locs)
    (hlen : (certOf j).locs.length < 2 ^ indexDepth)
    (hcells : ∀ c ∈ (certOf j).locs, c + 1 < 2 ^ indexDepth)
    (hs : calleesOk X ((certOf j).callees.map glob.sig) = true) (hg : (certOf j).callees.all good = true)
    (hκ : κ ≤ 32) (hT : KeccakTable guestProgram L R) (hfp : X.main = true → fp = 1)
    (hC : ∀ i, FunSpecLtReached guestProgram L k (glob.sig i).entry (Pre glob L R i) (Post Prog glob L R cert A' i))
    (hjt : JTHolds glob L) (hpre : BndHolds L fp (certOf j).pre) (hmem : MemPre L fp (certOf j).mem)
    (hsem : SemHolds glob L R fp (certOf j).sem)
    (hinit : ∀ code kret, Sim (walkEnvC j X A L R fp k Prog cert A' code kret)
      (init (coreOf j).params.length X.main A.fp0 A.sites) k)
    (hAg : Agrees (walkEnv j X A L R fp k Prog cert A') (Emit.run X (coreOf j) A))
    (har : arityOk (coreOf j) ((certOf j).callees.map glob.sig) = true)
    (hrets : retsL (certOf j).nret (coreOf j).body = true) (hcut : cutsOk X (coreOf j) A = true)
    (hknown : ∀ i ≤ (certOf j).cuts.length, 0 < i → Core.Stmt.HoldsList (RL Prog L R cert A') (rdG L R)
      (valG L fp (certOf j)) ((coreOf j).body.take ((certOf j).cutAt i).start) True (fun _ ↦ True) →
        Local.CutKn glob L R fp (certOf j) i) :
    ∀ B, CutsBelow X L R fp B := by
  have hσ : ∀ code kret, (walkEnvC j X A L R fp k Prog cert A' code kret).σ = valG L fp (certOf j) :=
    fun code kret ↦ Env.σ_eq_valG (by show locTrieFrom A.locs 0 .nil = _; rw [hlocs]) hlen
  intro B
  induction B using Nat.strong_induction_on with
  | _ B ih =>
  intro c hc hJ
  have hce := List.all_eq_true.mp hcut c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hX.cuts c hc)
  have hcutAt : (certOf j).cutAt (i + 1) = (certOf j).cuts[i] := nth_eq hi
  have hlenJ : ((fnOf j).code.take (certOf j).cuts[i].J).length < B := by
    rw [List.length_take]; omega
  have hpfx := prefix_holds hj hX hlocs hlen hcells hs hg hκ hT hfp hC hjt hpre hmem hsem hinit hAg har hrets
    hce (ih _ hlenJ)
  rw [hσ] at hpfx
  have hkn := hknown (i + 1) (by omega) (by omega) (by rw [hcutAt]; exact hpfx)
  unfold CutKn at hkn
  rw [hcutAt] at hkn
  exact hkn

end Run

/-- **A function's `RunSound` from the emitter's checks.** The statements before each cut hold
(`hknown` gives the cut's facts from them): each prefix is walked on the code up to the cut's
offset (`cutsOk`), where only earlier cuts' facts are read, by induction on the offset. -/
theorem runSound_of_emit {j : ℕ} (hj : j < nFns) {X : Ctx} {A : Choices} (h : EmitAt j X A) : RunSound j := by
  obtain ⟨hX, hok, htab, hlocs, hfp1, -, hret, har, hent, hs, hg, hcut⟩ := h
  refine ⟨hfp1, fun L R fp k Prog cert A' hfind hpows hκ hT hfp hcert hC hjt henv hpre hmem hsem hknown hsafe ↦ ?_⟩
  simp only [retOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff, Nat.beq_eq] at hret
  obtain ⟨⟨⟨hlast, hrets⟩, hpost⟩, hmainret⟩ := hret
  simp only [entryOk, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at hent
  obtain ⟨⟨⟨hlen, hcells⟩, hrun⟩, hfp0⟩ := hent
  have hfpm : X.main = true → fp = 1 := fun hm ↦ hfp (by rw [hfp1]; exact hX.2.1 ▸ hm)
  have hσ : ∀ code kret, (walkEnvC j X A L R fp k Prog cert A' code kret).σ = valG L fp (certOf j) :=
    fun code kret ↦ Env.σ_eq_valG (by show locTrieFrom A.locs 0 .nil = _; rw [hlocs]) hlen
  have hinit : ∀ code kret, Sim (walkEnvC j X A L R fp k Prog cert A' code kret)
      (init (coreOf j).params.length X.main A.fp0 A.sites) k := fun code kret ↦
    sim_init le_rfl (by show SafeReached guestProgram L k ⟨addressOfIndex X.entry, fp⟩; rw [hX.1]; exact hsafe)
      fun hc ↦ by
      rcases hfp0 with h0 | h0
      · simp [has, h0] at hc
      · split at h0
        · rename_i hg
          exact henv _ _ hg
        · cases h0
  set E := walkEnv j X A L R fp k Prog cert A' with hE
  have hAg : Agrees E (Emit.run X (coreOf j) A) := agrees_run hok htab hjt
  have hcode : (fnOf j).code.take (fnOf j).code.length = (fnOf j).code := List.take_length
  have hcuts := cutsBelow_of_emit hj hX hlocs hlen hcells hs hg hκ hT hfpm hC hjt hpre hmem hsem hinit hAg har hrets
    hcut hknown
  -- the body
  have hnret0 : (j == 1) = true → (certOf j).nret = 0 := fun hm ↦ by
    rcases hmainret with h | h
    · rw [hfp1, hm] at h; cases h
    · exact h
  have hpost0 : (certOf j).nret = 0 → (certOf j).post = [] := fun h0 ↦ by
    rcases hpost with h | h
    · rw [h0] at h; cases h
    · exact h
  have hB := bodyHyps_of (n := (fnOf j).code.length)
    (kret := RetW L fp (certOf j) (coreOf j).params.length (j == 1) k) hj hX hlocs hlen hcells hs hg hκ hT hfpm hC hjt
    hpre hmem hsem (fun vs hl ↦ ⟨fun hm st k' hR ↦ ?_, fun hm ↦ ?_⟩) (fun h0 k' hk' r hr hs' ↦ ?_)
  rotate_left
  · refine ⟨by rw [hR.words, hl]; rfl, fun _ ↦ ?_, fun p hp ↦ hR.post p (by rw [← hX.post] at hp; exact hp)⟩
    obtain ⟨k'', hk'', r, hr, hs'⟩ := hR.back
    exact ⟨k'', by have := hR.sim.le; exact lt_of_lt_of_le hk'' this, r, hr, hs'⟩
  · have h0 := hnret0 (hX.2.1 ▸ hm)
    rw [h0] at hl
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    exact ⟨by rw [h0]; rfl, fun h ↦ absurd (hX.2.1 ▸ hm) (by rw [h]; decide),
      by rw [hpost0 h0]; intro p hp; simp at hp⟩
  · exact ⟨by rw [h0]; rfl, fun _ ↦ ⟨k', hk', r, hr, hs'⟩, by rw [hpost0 h0]; intro p hp; simp at hp⟩
  rw [hcode] at hB
  have hAgB : Agrees E (E.B (coreOf j).body (init (coreOf j).params.length E.X.main A.fp0 A.sites)) := by
    rw [← run_eq_B (E := E) (A := A) rfl rfl rfl]
    exact hAg
  have hall := blockSim_body hB (coreOf j).body har hrets _ k (hcuts _) (hinit _ _) hAgB True fun _ _ ↦ trivial
  have hall' := (holdsListQ_true _ _ _).mp hall
  have hall'' := holdsList_lastRet hlast (N' := False) hall'
  rw [hσ] at hall''
  refine run_of_body hfind hκ hfp hcert hfp1.symm (fun m hm ↦ ?_) hall''
  rw [← cellOf_locTrie hlen]
  exact runAt_sound hrun m hm

/-- **The emitter's soundness.** -/
theorem emit_sound : EmitSound := fun _ _ hj _ _ h ↦ runSound_of_emit hj h

end

end LeanVM.Guest.Emit
