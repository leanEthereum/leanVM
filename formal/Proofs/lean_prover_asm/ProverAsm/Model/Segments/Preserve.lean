module

public import ProverAsm.Model.Execute.Machine

/-!
# What the interpreter over a machine keeps

`walkStepM` changes its machine only through the operations of `Machine`. So a property of the
machine that every operation keeps, a successful one where it can fail, holds after a pass of the
loop (`walkStepM_pres`), and after each of the interpreter's pieces on the way (`runHintM_pres`,
`runOpM_pres`, `stepAtM_pres`). `Preserves P` lists what each operation has to keep.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

variable {M : Type} [Machine M]

/-- `P` is kept by every operation of the machine, by a failing one where it succeeds. -/
structure Preserves (P : M → Prop) : Prop where
  ensure : ∀ m c, P m → P (Machine.ensure m c)
  written : ∀ m c, P m → P (Machine.written m c).2
  get : ∀ m c, P m → P (Machine.get m c).2
  read : ∀ m c, P m → P (Machine.read m c).2.2
  put : ∀ m c v m', P m → Machine.put m c v = .ok m' → P m'
  bump : ∀ m c, P m → P (Machine.bump m c).2
  derefCell : ∀ m a b m', P m → Machine.derefCell m a b = .ok m' → P m'
  row : ∀ m t, P m → P (Machine.row m t)
  gNote : ∀ m k, P m → P (Machine.gNote m k)
  gGrow : ∀ m k, P m → P (Machine.gGrow m k)
  gPow : ∀ m k, P m → P (Machine.gPow m k).2
  gLogBelow : ∀ m x b, P m → P (Machine.gLogBelow m x b).2

section Lemmas

variable {P : M → Prop} (hP : Preserves P)
include hP

theorem Preserves.written_eq {m m' : M} {c : Nat} {b : Bool} (h : P m)
    (he : Machine.written m c = (b, m')) : P m' := by
  have := hP.written m c h; rw [he] at this; exact this
theorem Preserves.get_eq {m m' : M} {c : Nat} {w : E} (h : P m)
    (he : Machine.get m c = (w, m')) : P m' := by
  have := hP.get m c h; rw [he] at this; exact this
theorem Preserves.read_eq {m m' : M} {c n : Nat} {w : E} (h : P m)
    (he : Machine.read m c = (w, n, m')) : P m' := by
  have := hP.read m c h; rw [he] at this; exact this
theorem Preserves.bump_eq {m m' : M} {c n : Nat} (h : P m)
    (he : Machine.bump m c = (n, m')) : P m' := by
  have := hP.bump m c h; rw [he] at this; exact this
theorem Preserves.gPow_eq {m m' : M} {k : Nat} {x : K} (h : P m)
    (he : Machine.gPow m k = (x, m')) : P m' := by
  have := hP.gPow m k h; rw [he] at this; exact this
theorem Preserves.gLogBelow_eq {m m' : M} {x : K} {b : Nat} {o : Option Nat} (h : P m)
    (he : Machine.gLogBelow m x b = (o, m')) : P m' := by
  have := hP.gLogBelow m x b h; rw [he] at this; exact this

theorem gLogOr_pres {m : M} {x : K} {b : Nat} {f : Fault} {y : Nat × M} (h : P m)
    (hy : Machine.gLogOr m x b f = .ok y) : P y.2 := by
  unfold Machine.gLogOr at hy
  have := hP.gLogBelow m x b h
  revert hy this
  rcases Machine.gLogBelow m x b with ⟨_ | k', m''⟩ <;> intro hy h1
  · simp [throw, throwThe, MonadExceptOf.throw] at hy
  · simp only [pure, Except.pure, Except.ok.injEq] at hy
    subst hy
    exact h1

theorem putCounted_pres {m : M} {c : Nat} {v : E} {y : Nat × M} (h : P m)
    (hy : Machine.putCounted m c v = .ok y) : P y.2 := by
  unfold Machine.putCounted at hy
  simp only [bind, Except.bind] at hy
  split at hy
  · cases hy
  · rename_i m1 h1
    simp only [pure, Except.pure, Except.ok.injEq] at hy
    subst hy
    exact hP.bump m1 c (hP.put m c v m1 h h1)

/-- One step of `pres`. -/
local syntax "pres_step" : tactic

set_option hygiene false in
local macro_rules | `(tactic| pres_step) => `(tactic| first
  | assumption
  | apply hP.ensure | apply hP.written | apply hP.get | apply hP.read | apply hP.bump
  | apply hP.row | apply hP.gNote | apply hP.gGrow | apply hP.gPow | apply hP.gLogBelow
  | (refine hP.written_eq ?_ (by assumption)) | (refine hP.get_eq ?_ (by assumption))
  | (refine hP.read_eq ?_ (by assumption)) | (refine hP.bump_eq ?_ (by assumption))
  | (refine hP.gPow_eq ?_ (by assumption)) | (refine hP.gLogBelow_eq ?_ (by assumption))
  | (refine hP.put _ _ _ _ ?_ (by assumption))
  | (refine hP.derefCell _ _ _ _ ?_ (by assumption))
  | (refine gLogOr_pres hP ?_ (by assumption))
  | (refine putCounted_pres hP ?_ (by assumption))
  | split)

/-- Close a goal `P _` by the operations that built its machine. -/
local macro "pres" : tactic => `(tactic| (try dsimp only) <;> repeat' pres_step)

/-- Take a successful result apart. -/
local macro "chase" h:ident : tactic => `(tactic| (repeat' (first
  | (simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      Except.ok.injEq, reduceCtorEq] at $h:ident)
  | (split at $h:ident)
  | (subst $h:ident))))

omit [Machine M] hP in
theorem foldlM_pres {α : Type} {f : M → α → Except Fault M}
    (hf : ∀ m a m', P m → f m a = .ok m' → P m') :
    ∀ (l : List α) {m m' : M}, P m → l.foldlM f m = .ok m' → P m'
  | [], m, m', h, hy => by cases hy; exact h
  | a :: l, m, m', h, hy => by
    rw [List.foldlM_cons] at hy
    simp only [bind, Except.bind] at hy
    split at hy
    · cases hy
    · rename_i m1 h1
      exact foldlM_pres hf l (hf m a m1 h h1) hy

theorem getsM_pres : ∀ (cs : List Nat) {m : M}, P m → P (getsM m cs).2
  | [], _, h => h
  | c :: cs, m, h => getsM_pres cs (hP.get m c h)

theorem log2CeilWordM_pres {m : M} {b nbits : Nat} (h : P m) : P (log2CeilWordM m b nbits).2 := by
  unfold log2CeilWordM
  suffices ∀ (l : List Nat) (acc : Nat × M), P acc.2 → P (l.foldl (fun (w, m) j ↦
      let (v, m) := Machine.get m (b + j)
      (if v = 0 then w else w ||| 1 <<< j, m)) acc).2 from this _ _ h
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons j l ih => intro acc h; exact ih _ (hP.get acc.2 (b + j) h)

set_option hygiene false in
local macro_rules | `(tactic| pres_step) => `(tactic| first
  | apply getsM_pres hP | apply log2CeilWordM_pres hP)

theorem heapBaseM_pres {m : M} {c : Nat} {y : Nat × M} (h : P m)
    (hy : heapBaseM m c = .ok y) : P y.2 := by
  unfold heapBaseM at hy; chase hy <;> pres

set_option hygiene false in
local macro_rules | `(tactic| pres_step) => `(tactic| (refine heapBaseM_pres hP ?_ (by assumption)))

theorem bitsBaseM_pres {m : M} {fp len : Nat} {d : Exec.BitsDest} {y : Nat × M} (h : P m)
    (hy : bitsBaseM m fp d len = .ok y) : P y.2 := by
  unfold bitsBaseM at hy; chase hy <;> pres

set_option hygiene false in
local macro_rules | `(tactic| pres_step) => `(tactic| first
  | (refine bitsBaseM_pres hP ?_ (by assumption)))

theorem putRunM_pres {m m' : M} {b : Nat} {vs : List E} (h : P m)
    (hy : putRunM m b vs = .ok m') : P m' :=
  foldlM_pres (fun m _ m' hm h' ↦ hP.put m _ _ m' hm h') _ h hy

theorem putEachM_pres {m m' : M} {b n : Nat} {f : Nat → E} (h : P m)
    (hy : putEachM m b n f = .ok m') : P m' :=
  foldlM_pres (fun m _ m' hm h' ↦ hP.put m _ _ m' hm h') _ h hy

set_option hygiene false in
local macro_rules | `(tactic| pres_step) => `(tactic| first
  | (refine putRunM_pres hP ?_ (by assumption))
  | (refine putEachM_pres hP ?_ (by assumption)))

theorem allocateM_pres {m : M} {r : Run} {ptr size : Nat} {y : M × Run} (h : P m)
    (hy : allocateM m r ptr size = .ok y) : P y.1 := by
  unfold allocateM at hy; chase hy <;> pres

set_option hygiene false in
local macro_rules | `(tactic| pres_step) => `(tactic| (refine allocateM_pres hP ?_ (by assumption)))

theorem runArithM_pres {isXor : Bool} {m : M} {r : Run} {a b c : Nat} {y : M × Run} (h : P m)
    (hy : runArithM isXor m r a b c = .ok y) : P y.1 := by
  unfold runArithM at hy; chase hy <;> pres

theorem keccakReadsM_pres : ∀ (cs : List Nat) {m : M} {y : List (K × K) × M}, P m →
    keccakReadsM m cs = .ok y → P y.2
  | [], m, y, h, hy => by unfold keccakReadsM at hy; cases hy; exact h
  | c :: cs, m, y, h, hy => by
    unfold keccakReadsM at hy
    chase hy
    dsimp only
    exact keccakReadsM_pres cs (hP.read m c h) ‹_›

theorem keccakWriteM_pres {m m' : M} {base : Nat} {flags : KeccakFlags} {output : KeccakState}
    (h : P m) (hy : keccakWriteM m base flags output = .ok m') : P m' := by
  unfold keccakWriteM at hy
  split at hy
  · simp only [bind, Except.bind] at hy
    split at hy
    · cases hy
    · refine foldlM_pres (fun m1 x m2 h1 h2 ↦ ?_) _ (getsM_pres hP _ h) hy
      chase h2 <;> pres
  · refine foldlM_pres (fun m1 x m2 h1 h2 ↦ ?_) _ h hy
    chase h2 <;> pres

theorem runHintM_pres {m : M} {r : Run} {h : RHint} {sid : Nat} {y : M × Run} (hm : P m)
    (hy : runHintM m r h sid = .ok y) : P y.1 := by
  unfold runHintM at hy
  cases h <;> chase hy <;> pres

set_option hygiene false in
local macro_rules | `(tactic| pres_step) => `(tactic| first
  | (refine runArithM_pres hP ?_ (by assumption))
  | (refine keccakReadsM_pres hP _ ?_ (by assumption))
  | (refine keccakWriteM_pres hP ?_ (by assumption)))

theorem runOpM_pres {plan : Plan} {ks : Array KeccakState} {m : M} {r : Run} {op : Op}
    {y : M × Run × Array KeccakState} (hm : P m) (hy : runOpM plan ks m r op = .ok y) : P y.1 := by
  unfold runOpM at hy
  cases op with
  | xor => chase hy <;> pres
  | mul => chase hy <;> pres
  | set => chase hy <;> pres
  | deref => chase hy <;> pres
  | jump => chase hy <;> pres
  | keccak =>
    simp only [bind, Except.bind] at hy
    split at hy <;> try (simp only [reduceCtorEq] at hy; done)
    split at hy <;> try (simp only [reduceCtorEq] at hy; done)
    rename_i y1 h1
    split at hy <;> try (simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at hy; done)
    split at hy <;> try (simp only [reduceCtorEq] at hy; done)
    split at hy <;> try (simp only [reduceCtorEq] at hy; done)
    rename_i m2 h2
    simp only [pure, Except.pure, Except.ok.injEq] at hy
    subst hy
    exact hP.row _ _ (keccakWriteM_pres hP (keccakReadsM_pres hP _ hm h1) h2)

theorem stepAtM_pres {plan : Plan} {ks : Array KeccakState} {m : M} {r : Run}
    {y : M × Run × Array KeccakState} (hm : P m) (hy : stepAtM plan ks m r = .ok y) : P y.1 := by
  unfold stepAtM at hy
  simp only [bind, Except.bind] at hy
  split at hy
  · cases hy
  · rename_i z h1
    refine runOpM_pres hP (hP.gGrow _ _ ?_) hy
    suffices ∀ (l : List (RHint × Nat)) (acc z : M × Run), P acc.1 →
        l.foldlM (fun (m, r) (h, sid) ↦ runHintM m r h sid) acc = .ok z → P z.1 from
      this _ _ _ hm h1
    intro l
    induction l with
    | nil => intro acc z h hz; cases hz; exact h
    | cons x l ih =>
      intro acc z h hz
      obtain ⟨m0, r0⟩ := acc
      obtain ⟨h0, s0⟩ := x
      rw [List.foldlM_cons] at hz
      simp only [bind, Except.bind] at hz
      split at hz
      · cases hz
      · rename_i w hw
        exact ih w z (runHintM_pres hP h hw) hz

/-- **A pass of the loop keeps what every operation keeps.** -/
theorem walkStepM_pres {plan : Plan} {ks : Array KeccakState} {m : M} {r : Run}
    {y : M × Run × Array KeccakState} (hm : P m) (hy : walkStepM plan ks m r = .ok y) :
    P y.1 := by
  unfold walkStepM at hy
  split at hy
  · cases hy
  · split at hy
    · cases hy
    · rename_i m1 r1 ks1 heq
      cases hy
      have := stepAtM_pres hP hm heq
      exact this

end Lemmas

end

end ProverAsm.Model.Execute
