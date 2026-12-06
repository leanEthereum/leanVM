/-
  LeanVM.Guest.Count.OsCnt

  An opening arm's instructions, per opcode, callee by callee: a statically bounded callee by its
  count certificate at the exponents the arm passes it, a `level_queries` specialization within
  its ratio of its words bound.
-/

module

public import LeanVM.Guest.Count.VsCountData
public import LeanVM.Guest.Count.RatioV
public import LeanVM.Guest.Count.VsOsLeaf
public import LeanVM.Guest.B1.Place.OsWithin
public import LeanVM.Guest.ExecCore

/-!
# An opening arm's instructions

`level_queries` runs loops of hinted counts, so it has no count certificate: its instructions are
bounded within the ratios `krLqA` of its words (`Count/RatioV`), its words by `wSBos`.

`osKids m`: the arm `m`'s call statements' callees, each with the exponents the arm passes it
(`osAsgs`). `kidW op k`: a callee's instructions of `op`, `krLqA op * wSBos f / 1000` for a function
of `level_queries`' closure (`inLq`), otherwise its certificate's bound at its assignments, the
largest; `kidOkB op k` checks that the callee is of the closure or that its certificate's
preconditions hold at every assignment (`kid_weight_le`). `osCnt op m`: the arm's frame weight and,
per call statement, the largest `kidW` of its callees. `osCntOkL m cs`: over the callees `cs`, the
count is the generated table `kcOsT`'s and every callee passes; `osCntOkB m`: that at `osKids m`,
evaluated once (`kidsSeq`) and read at each opcode; `osCntOk` reads it. `osArmOk m N cs`: the arm's words
are `N` (`osCF`), its callees' words certificates pass (`leafOkB`) and so does its count, at the callees `cs`
of its call statements, decided by the kernel one module per arm (`Count/OsCnt*`) at the callees of the
function's body, which is the template (`Whir.os_body_m`): the kernel reads the body as data and never
evaluates the template (`osArm_ok_of`).
`os_weight_le`: a node of the arm with its callees within `wSBos` on the arm's arguments
(`B1.OsWithin`) weighs at most `osCnt op m`.
-/

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest
open LeanVM.Guest.B1.Whir

@[expose] public section

/-- The opcodes, in `Opcode`'s order. -/
def opsL : List Opcode := [.xor, .mulNative, .setConstant, .deref, .jump, .keccak]

theorem mem_opsL (op : Opcode) : op ∈ opsL := by cases op <;> decide

/-- A callee with the exponents an arm passes it, one assignment per rate and level. -/
abbrev KidA : Type := FnId × List (List (ℕ × ℕ))

/-- **The arm `m`'s call statements' callees**, each with its assignments. -/
noncomputable def osKids (m : ℕ) : List (List KidA) :=
  (B1.osCallees (osCfg m)).map fun names ↦ names.map fun f ↦ (f, osAsgs m f)

/-- `f` is of `level_queries`' closure, by its core index. -/
noncomputable def inLq (f : FnId) : Bool := krLqJ.any (Nat.beq (wIdx f))

/-- **A callee's instructions of `op`**: within its ratio of its words bound in `level_queries`'
closure, otherwise its certificate's bound at its assignments, the largest. -/
noncomputable def kidW (op : Opcode) (k : KidA) : ℕ :=
  bif inLq k.1 then krLqA op * wSBos k.1 / 1000 else
    match kvCertJ op (wIdx k.1) with
    | .stat _ b _ => (k.2.map fun a ↦ affAt a b).foldl max 0
    | _ => 0

/-- Core function `wIdx k.1` is the callee, of `level_queries`' closure or its certificate counting
`op`'s instructions holding at every assignment. -/
noncomputable def kidOkB (op : Opcode) (k : KidA) : Bool :=
  wNameB (wIdx k.1) k.1 && (inLq k.1 || match kvCertJ op (wIdx k.1) with
    | .stat pre b _ => k.2.all fun a ↦ statAtB pre b a (affAt a b)
    | _ => false)

/-- A call statement's instructions: the largest of its callees'. -/
noncomputable def osCallW (op : Opcode) (ks : List KidA) : ℕ := (ks.map (kidW op)).foldl max 0

/-- The arm `m`'s instructions of `op` over its call statements' callees `cs`. -/
noncomputable def osCntL (op : Opcode) (m : ℕ) (cs : List (List KidA)) : ℕ :=
  ωArmFast op (B1.openStackedName m) + (cs.map (osCallW op)).sum

/-- **The arm `m`'s instructions of `op`**: its frame's and its call statements'. -/
noncomputable def osCnt (op : Opcode) (m : ℕ) : ℕ := osCntL op m (osKids m)

/-- Over the callees `cs`, the arm `m` counts `kcOsT`'s entries and every callee passes `kidOkB`, at
every opcode. -/
noncomputable def osCntOkL (m : ℕ) (cs : List (List KidA)) : Bool :=
  opsL.all fun op ↦ Nat.beq (osCntL op m cs) ((kcOsT op).getD m 0) && cs.flatten.all (kidOkB op)

/-! ## The callees evaluated once -/

section Seq

variable {β : Type}

/-- `k a`, the assignment `a` evaluated first. -/
def asgSeq : List (ℕ × ℕ) → (List (ℕ × ℕ) → β) → β
  | [], k => k []
  | q :: l, k => Exec.natSeq q.1 fun x ↦ Exec.natSeq q.2 fun e ↦ asgSeq l fun l ↦ k ((x, e) :: l)

/-- `k as`, the assignments `as` evaluated first. -/
def asgsSeq : List (List (ℕ × ℕ)) → (List (List (ℕ × ℕ)) → β) → β
  | [], k => k []
  | a :: as, k => asgSeq a fun a ↦ asgsSeq as fun as ↦ k (a :: as)

/-- `k ks`, a call statement's callees `ks` evaluated first. -/
def kidSeq : List KidA → (List KidA → β) → β
  | [], k => k []
  | q :: l, k => Exec.natSeq q.1 fun f ↦ asgsSeq q.2 fun as ↦ kidSeq l fun l ↦ k ((f, as) :: l)

/-- `k cs`, the call statements' callees `cs` evaluated first: a value the kernel reads at every
opcode without evaluating the body's callees again. -/
def kidsSeq : List (List KidA) → (List (List KidA) → β) → β
  | [], k => k []
  | c :: cs, k => kidSeq c fun c ↦ kidsSeq cs fun cs ↦ k (c :: cs)

theorem asgSeq_eq : ∀ (l : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → β), asgSeq l k = k l
  | [], _ => rfl
  | q :: l, k => by rw [asgSeq, Exec.natSeq_eq, Exec.natSeq_eq, asgSeq_eq l]

theorem asgsSeq_eq : ∀ (l : List (List (ℕ × ℕ))) (k : List (List (ℕ × ℕ)) → β), asgsSeq l k = k l
  | [], _ => rfl
  | a :: as, k => by rw [asgsSeq, asgSeq_eq, asgsSeq_eq as]

theorem kidSeq_eq : ∀ (l : List KidA) (k : List KidA → β), kidSeq l k = k l
  | [], _ => rfl
  | q :: l, k => by rw [kidSeq, Exec.natSeq_eq, asgsSeq_eq, kidSeq_eq l]

theorem kidsSeq_eq : ∀ (l : List (List KidA)) (k : List (List KidA) → β), kidsSeq l k = k l
  | [], _ => rfl
  | c :: cs, k => by rw [kidsSeq, kidSeq_eq, kidsSeq_eq cs]

end Seq

/-- **The arm `m`'s check**: `osCntOkL` at its callees, evaluated once. -/
noncomputable def osCntOkB (m : ℕ) : Bool := kidsSeq (osKids m) (osCntOkL m)

/-- **The arm `m`'s checks** at the callees `cs` of its call statements: its words are `N`, its callees'
words certificates pass, and so does its count. -/
noncomputable def osArmOk (m N : ℕ) (cs : List (List FnId)) : Bool :=
  Nat.beq (osCFWith m (cs.map (B1.osCallB fsFast wSBos)).sum) N && cs.flatten.all (leafOkB m) &&
    kidsSeq (cs.map fun names ↦ names.map fun f ↦ (f, osAsgs m f)) (osCntOkL m)

/-- **The arm's checks** from `osArmOk` at the callees of a body that is the template. -/
theorem osArm_ok_of {m N : ℕ} {body : List Stmt} (hb : body = osBody (osCfg m))
    (h : osArmOk m N (body.filterMap B1.Stmt.calleesS) = true) :
    osCF m = N ∧ (B1.osCalleeNames (osCfg m)).all (leafOkB m) = true ∧ osCntOkB m = true := by
  rw [hb, ← B1.osCallees] at h
  simp only [osArmOk, Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1.1, h.1.2, h.2⟩

/-- **A passing check**: the arm's count is `kcOsT`'s and its callees pass. -/
theorem osCntOk {m : ℕ} (h : osCntOkB m = true) (op : Opcode) :
    osCnt op m = (kcOsT op).getD m 0 ∧ (osKids m).flatten.all (kidOkB op) = true := by
  rw [osCntOkB, kidsSeq_eq] at h
  have := List.all_eq_true.mp h op (mem_opsL op)
  rw [Bool.and_eq_true] at this
  exact ⟨Nat.eq_of_beq_eq_true this.1, this.2⟩

/-- `main_loop2`, whose arms are counted apart, is outside `level_queries`' closure. -/
theorem lq_xmss : (coreProgram[wIdx fn_idx% main_loop2]?).map Fn.id = some (fn_idx% main_loop2) ∧
    wIdx fn_idx% main_loop2 ∉ krLqJ :=
  ⟨wNameB_spec (by decide +kernel), by decide +kernel⟩

/-- **A checked callee's tree within `wSBos`, on arguments the arm passes it, weighs at most
`kidW`.** -/
theorem kid_weight_le {op : Opcode} {m : ℕ} {f : FnId} (h : kidOkB op (f, osAsgs m f) = true)
    {rd : Reader} {t : Tree} {args rets : List E} (hn : t.name = f)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram)
    (ht : t.total B2C.fs ≤ wSBos f) (ha : B1.osArgsOk m f args) :
    t.weight (B2C.ωArm B2C.xmssArmC op) ≤ kidW op (f, osAsgs m f) := by
  simp only [kidOkB, Bool.and_eq_true] at h
  obtain ⟨hnm, hk⟩ := h
  have hidx := wNameB_spec hnm
  unfold kidW
  cases hq : inLq f
  · rw [hq, Bool.false_or] at hk
    rw [Bool.cond_false]
    rcases hc : kvCertJ op (wIdx f) with _ | ⟨pre, b, ks⟩ | _
    · simp only [hc, Bool.false_eq_true] at hk
    · simp only [hc, List.all_eq_true] at hk ⊢
      obtain ⟨a, hma, hargs⟩ := osAsgs_sound ha
      obtain ⟨hpre, hle⟩ := statAtB_eval (hk a hma) hargs
      have hw := cnt_weight_le_of_stat ((kvCert_idx hidx).trans hc) hn hv hb hpre
      exact (hw.trans hle).trans (B1.le_foldl_max_map (fun a ↦ affAt a b) hma)
    · simp only [hc, Bool.false_eq_true] at hk
  · obtain ⟨j, hj, hjf⟩ := List.any_eq_true.mp hq
    rw [← Nat.eq_of_beq_eq_true hjf] at hj
    rw [Bool.cond_true]
    exact ratio_le (kr_weight krLq_closed krLq_ratio lq_xmss.1 lq_xmss.2 ⟨wIdx f, hj, hidx⟩ op hn hv) ht

/-- **The arm `m`'s instructions of `op`**: a node of the arm whose callees are within `wSBos`, on
the arguments the arm passes them, weighs at most `osCnt op m`. -/
theorem os_weight_le (op : Opcode) {m : ℕ} (hok : (osKids m).flatten.all (kidOkB op) = true)
    {rd : Reader} {t : Tree} {args rets : List E} (h : B1.OsWithin B2C.fs wSBos m t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight (B2C.ωArm B2C.xmssArmC op) ≤ osCnt op m := by
  have h1 := Budget.FlatShape.weight_le (B2C.ωArm B2C.xmssArmC op)
    ((osKids m).map (osCallW op)) h hv hb (by simp [osKids]) ?_
  · rw [osCnt, osCntL, ωArmFast_eq]; exact h1
  intro i hT hW rd' t' args' rets' hv' hb' hTi
  simp only [osKids, List.getElem_map] at hTi ⊢
  obtain ⟨hmem, htot, hargs⟩ := hTi
  have hk : (t'.name, osAsgs m t'.name) ∈
      ((B1.osCallees (osCfg m))[i]'(by simpa using hT)).map fun f ↦ (f, osAsgs m f) :=
    List.mem_map.mpr ⟨_, hmem, rfl⟩
  have hf : (t'.name, osAsgs m t'.name) ∈ (osKids m).flatten :=
    List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩, hk⟩
  exact (kid_weight_le (List.all_eq_true.mp hok _ hf) rfl hv' hb' htot (hargs rd' args' rets' hv')).trans
    (B1.le_foldl_max_map (kidW op) hk)

end
end LeanVM.Guest.Count
