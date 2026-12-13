/-
  Guest.Count.OsCnt

  An opening arm's instructions, per opcode, callee by callee: a statically bounded callee by its
  count certificate at the exponents the arm passes it, a `level_queries` specialization within
  its ratio of its words bound.
-/

module

public import Guest.Count.VsCountData
import Guest.Count.RatioV
import Guest.Count.VsOsLeaf
public import Guest.Functions.Place.OsWithin
public import Guest.ExecCore
meta import Guest.KernelCopy
public import Guest.Count.VsOsDefs
public import Guest.Count.RatioVData
public import Guest.Functions.Place.OsSpec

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
evaluates the template (`osArm_ok_of`), on its kernel copy (`osArmOk.kc`), which tests a callee's membership in
`level_queries`' specializations and closure by a bit of a mask computed once (`lqSpecK`, `inLqK`) and looks up
pairs on the kernel's own comparison (`alookK`).
`os_weight_le`: a node of the arm with its callees within `wSBos` on the arm's arguments
(`Functions.OsWithin`) weighs at most `osCnt op m`.
-/

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest
open LeanVM.Guest.Functions.Whir
open Common.Parameters

@[expose] public section

/-- The opcodes, in `Opcode`'s order. -/
def opsL : List Opcode := [.xor, .mulNative, .setConstant, .deref, .jump, .keccak]

theorem mem_opsL (op : Opcode) : op ∈ opsL := by cases op <;> decide

/-- A callee with the exponents an arm passes it, one assignment per rate and level. -/
abbrev KidA : Type := FnId × List (List (ℕ × ℕ))

/-- **The arm `m`'s call statements' callees**, each with its assignments. -/
noncomputable def osKids (m : ℕ) : List (List KidA) :=
  (Functions.osCallees (osCfg m)).map fun names ↦ names.map fun f ↦ (f, osAsgs m f)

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
  ωArmFast op (Functions.openStackedName m) + (cs.map (osCallW op)).sum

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
  Nat.beq (osCFWith m (cs.map (Functions.osCallB fsFast wSBos)).sum) N && cs.flatten.all (leafOkB m) &&
    kidsSeq (cs.map fun names ↦ names.map fun f ↦ (f, osAsgs m f)) (osCntOkL m)

/-! ## The arm's checks for the kernel -/

/-- Bit `k` of `m`, on the kernel's own operations. -/
noncomputable def bitK (m k : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m k) 1) 1

theorem bitK_idxMask (k : ℕ) (J : List ℕ) : bitK (idxMask J) k = decide (k ∈ J) := by
  have h1 : Nat.land (Nat.shiftRight (idxMask J) k) 1 = (idxMask J >>> k) % 2 := Nat.and_one_is_mod _
  rw [bitK, h1, ← testBit_idxMask, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (idxMask J / 2 ^ k) with h | h
  · simp [h]; rfl
  · simp [h]

theorem any_beq_eq (J : List ℕ) (x : ℕ) : J.any (Nat.beq x) = decide (x ∈ J) := by
  induction J with
  | nil => rfl
  | cons a J ih =>
    simp only [List.any_cons, ih, List.mem_cons]
    by_cases h : x = a
    · simp [h]
    · have hb : Nat.beq x a = false := by
        cases hb : Nat.beq x a
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) h
      simp [h, hb]

theorem any_fst_eq {α : Type} (L : List (ℕ × α)) (f : ℕ) : L.any (·.1 == f) = decide (f ∈ L.map (·.1)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.any_cons, ih, List.map_cons, List.mem_cons]
    by_cases h : f = a.1
    · simp [h]
    · have : a.1 ≠ f := fun e ↦ h e.symm
      simp [h, this]

/-- `lqSpecB`: a bit of the specializations' mask. -/
noncomputable def lqSpecK (f : FnId) : Bool := bitK (idxMask (lqTable.map (·.1))) f

theorem lqSpecK_eq : @lqSpecK = @lqSpecB := by
  funext f
  rw [lqSpecK, bitK_idxMask, lqSpecB, any_fst_eq]

/-- `inLq`: a bit of the closure's mask. -/
noncomputable def inLqK (f : FnId) : Bool := bitK (idxMask krLqJ) (wIdx f)

theorem inLqK_eq : @inLqK = @inLq := by
  funext f
  rw [inLqK, bitK_idxMask, inLq, any_beq_eq]

/-- `alook` by the recursors, keys compared by `Nat.beq`. -/
noncomputable def alookK (k : ℕ) (l : List (ℕ × ℕ)) : Option ℕ :=
  List.rec (motive := fun _ ↦ Option ℕ) none (fun q _ r ↦ Bool.rec r (some q.2) (Nat.beq q.1 k)) l

theorem alookK_eq : @alookK = @alook := by
  funext k l
  induction l with
  | nil => rfl
  | cons q l ih =>
    change Bool.rec (alookK k l) (some q.2) (Nat.beq q.1 k) = if q.1 = k then some q.2 else alook k l
    cases hb : Nat.beq q.1 k
    · simp [ih, Nat.ne_of_beq_eq_false hb]
    · simp [Nat.eq_of_beq_eq_true hb]

open LeanVM.Guest.KernelCopy in
kernel_copy osArmOk within LeanVM.Guest.Count replace lqSpecK_eq inLqK_eq alookK_eq

/-- **The arm's checks** from `osArmOk` (on its kernel copy) at the callees of a body that is the template. -/
theorem osArm_ok_of {m N : ℕ} {body : List Stmt} (hb : body = osBody (osCfg m))
    (h : osArmOk.kc m N (body.filterMap Functions.Stmt.calleesS) = true) :
    osCF m = N ∧ (Functions.osCalleeNames (osCfg m)).all (leafOkB m) = true ∧ osCntOkB m = true := by
  rw [osArmOk.kc_eq, hb, ← Functions.osCallees] at h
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
    (ht : t.total BytecodeLevel.fs ≤ wSBos f) (ha : Functions.osArgsOk m f args) :
    t.weight (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) ≤ kidW op (f, osAsgs m f) := by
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
      exact (hw.trans hle).trans (Functions.le_foldl_max_map (fun a ↦ affAt a b) hma)
    · simp only [hc, Bool.false_eq_true] at hk
  · obtain ⟨j, hj, hjf⟩ := List.any_eq_true.mp hq
    rw [← Nat.eq_of_beq_eq_true hjf] at hj
    rw [Bool.cond_true]
    exact ratio_le (kr_weight krLq_closed krLq_ratio lq_xmss.1 lq_xmss.2 ⟨wIdx f, hj, hidx⟩ op hn hv) ht

/-- **The arm `m`'s instructions of `op`**: a node of the arm whose callees are within `wSBos`, on
the arguments the arm passes them, weighs at most `osCnt op m`. -/
theorem os_weight_le (op : Opcode) {m : ℕ} (hok : (osKids m).flatten.all (kidOkB op) = true)
    {rd : Reader} {t : Tree} {args rets : List E} (h : Functions.OsWithin BytecodeLevel.fs wSBos m t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op) ≤ osCnt op m := by
  have h1 := Budget.FlatShape.weight_le (BytecodeLevel.ωArm BytecodeLevel.xmssArmC op)
    ((osKids m).map (osCallW op)) h hv hb (by simp [osKids]) ?_
  · rw [osCnt, osCntL, ωArmFast_eq]; exact h1
  intro i hT hW rd' t' args' rets' hv' hb' hTi
  simp only [osKids, List.getElem_map] at hTi ⊢
  obtain ⟨hmem, htot, hargs⟩ := hTi
  have hk : (t'.name, osAsgs m t'.name) ∈
      ((Functions.osCallees (osCfg m))[i]'(by simpa using hT)).map fun f ↦ (f, osAsgs m f) :=
    List.mem_map.mpr ⟨_, hmem, rfl⟩
  have hf : (t'.name, osAsgs m t'.name) ∈ (osKids m).flatten :=
    List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩, hk⟩
  exact (kid_weight_le (List.all_eq_true.mp hok _ hf) rfl hv' hb' htot (hargs rd' args' rets' hv')).trans
    (Functions.le_foldl_max_map (kidW op) hk)

end
end LeanVM.Guest.Count
