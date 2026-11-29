module

public import LeanVM.Ram.Sim
public import LeanVM.Ram.Steps
public import LeanVM.Ram.Repr
public import LeanVM.Ram.SimLemmas

/-!
# Running a primitive's own code

`RunsTo Q s c R`: steps inside `Q` from `s` at price at most `c` reach a state satisfying `R`, the
input and the output unchanged; one instruction at a time (`RunsTo.at`), a loop by induction on
its remaining rounds (`Reaches.loop`). A primitive's own code runs from its operands in registers
(`BodyPre`, `ArgsIn`) to its value in its destination (`BodyPost`), through `finish_put` (the value
in a register) or `finish_alloc` (a record allocated at the heap pointer).
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term PrimitiveOperation limbs_mono one_le_limbs)
open LeanVM.Machine (Instruction Program State Op limbs)

@[expose] public section

/-! ## Runs -/

/-- An instruction that neither reads input nor writes output. -/
def Plain : Instruction → Prop
  | .input _ | .output _ => False
  | _ => True

/-- Steps inside `Q` from `s` reach a state satisfying `R`, the input and the output unchanged. -/
def Reaches (Q : Program) (s : State) (R : State → Prop) : Prop :=
  ∃ s', Steps Q s s' ∧ s'.input = s.input ∧ s'.output = s.output ∧ R s'

/-- `Reaches` at price at most `c`. -/
def RunsTo (Q : Program) (s : State) (c : ℕ) (R : State → Prop) : Prop :=
  Reaches Q s fun s' ↦ s'.cost ≤ s.cost + c ∧ R s'

section Runs

variable {Q : Program} {s : State} {R R' : State → Prop}

theorem Reaches.done (h : R s) : Reaches Q s R := ⟨s, .refl s, rfl, rfl, h⟩

theorem Reaches.mono (h : Reaches Q s R) (hR : ∀ s', R s' → R' s') : Reaches Q s R' :=
  let ⟨s', h₁, h₂, h₃, h₄⟩ := h
  ⟨s', h₁, h₂, h₃, hR s' h₄⟩

theorem Reaches.trans (h : Reaches Q s fun s₁ ↦ Reaches Q s₁ R) : Reaches Q s R :=
  let ⟨_, h₁, h₂, h₃, s', h₄, h₅, h₆, h₇⟩ := h
  ⟨s', h₁.trans h₄, h₅.trans h₂, h₆.trans h₃, h₇⟩

theorem Reaches.step {i : Instruction} (hi : Q[s.pc]? = some i) (hp : Plain i)
    (h : Reaches Q (i.step s) R) : Reaches Q s R := by
  obtain ⟨s', h₁, h₂, h₃, h₄⟩ := h
  refine ⟨s', .step hi h₁, h₂.trans ?_, h₃.trans ?_, h₄⟩ <;>
    cases i <;> first | rfl | exact (hp : False).elim

/-- A loop: a round from the invariant with `r + 1` rounds left reaches it with `r` left. -/
theorem Reaches.loop (I : ℕ → State → Prop) (hstep : ∀ r s, I (r + 1) s → Reaches Q s (I r))
    (hexit : ∀ s, I 0 s → Reaches Q s R) : ∀ r s, I r s → Reaches Q s R := by
  intro r
  induction r with
  | zero => exact hexit
  | succ r ih => exact fun s hs ↦ Reaches.trans ((hstep r s hs).mono ih)

theorem RunsTo.done (h : R s) : RunsTo Q s 0 R := Reaches.done ⟨Nat.le_add_right _ _, h⟩

theorem RunsTo.mono {c c' : ℕ} (h : RunsTo Q s c R) (hc : c ≤ c') (hR : ∀ s', R s' → R' s') :
    RunsTo Q s c' R' :=
  Reaches.mono h fun _ h' ↦ ⟨by omega, hR _ h'.2⟩

theorem RunsTo.trans {c₁ c₂ : ℕ} (h : RunsTo Q s c₁ fun s₁ ↦ RunsTo Q s₁ c₂ R) :
    RunsTo Q s (c₁ + c₂) R :=
  Reaches.trans (Reaches.mono h fun _ h' ↦ Reaches.mono h'.2 fun _ h'' ↦ ⟨by omega, h''.2⟩)

/-- One instruction of `code` at `p`, the `k`-th, at price at most `c₁` of the budget `c`. -/
theorem RunsTo.at {p k c₁ c : ℕ} {code : List Instruction} {i : Instruction}
    (hc : CodeAt Q p code) (hk : s.pc = p + k) (hi : code[k]? = some i) (hp : Plain i)
    (hprice : (i.step s).cost ≤ s.cost + c₁) (hle : c₁ ≤ c) (h : RunsTo Q (i.step s) (c - c₁) R) :
    RunsTo Q s c R :=
  Reaches.step (by rw [hk]; exact codeAt_iff.1 hc k i hi) hp
    (Reaches.mono h fun _ h' ↦ ⟨by omega, h'.2⟩)

/-- The end of a run, within any budget. -/
theorem RunsTo.stop {c : ℕ} (h : R s) : RunsTo Q s c R := Reaches.done ⟨Nat.le_add_right _ _, h⟩

theorem RunsTo.of_within {s' : State} {c₁ c₂ : ℕ} (h : StepsWithin Q s s' c₁)
    (h' : RunsTo Q s' c₂ R) : RunsTo Q s (c₁ + c₂) R := by
  obtain ⟨s'', h₁, h₂, h₃, h₄, h₅⟩ := h'
  exact ⟨s'', h.steps.trans h₁, h₂.trans h.input_eq, h₃.trans h.output_eq,
    by have := h.cost_le; omega, h₅⟩

/-- A run, then another from where it ends. -/
theorem RunsTo.seq {c₁ c₂ c : ℕ} {R₁ : State → Prop} (h₁ : RunsTo Q s c₁ R₁)
    (h₂ : ∀ s', R₁ s' → RunsTo Q s' c₂ R) (hle : c₁ + c₂ ≤ c) : RunsTo Q s c R :=
  (RunsTo.trans (h₁.mono le_rfl h₂)).mono hle fun _ h ↦ h

end Runs

/-- The code from its `k`-th instruction on. -/
theorem CodeAt.drop {Q : Program} {p : ℕ} {code : List Instruction} (h : CodeAt Q p code)
    (k : ℕ) : CodeAt Q (p + k) (code.drop k) :=
  codeAt_iff.2 fun i x hx ↦ by
    rw [List.getElem?_drop] at hx
    rw [Nat.add_assoc]; exact codeAt_iff.1 h (k + i) x hx

/-- The code's first `n` instructions. -/
theorem CodeAt.take {Q : Program} {p : ℕ} {code : List Instruction} (h : CodeAt Q p code)
    (n : ℕ) : CodeAt Q p (code.take n) :=
  codeAt_iff.2 fun i x hx ↦ by
    rw [List.getElem?_take] at hx
    split at hx
    · exact codeAt_iff.1 h i x hx
    · cases hx

/-! ## Prices -/

section Prices

variable {H a x y : ℕ}

theorem limbs_le_of (ha : limbs H ≤ a) (h : x ≤ H) : limbs x ≤ a := (limbs_mono h).trans ha

theorem price_add_le (ha : limbs H ≤ a) (h : x + y ≤ H) : Op.price .add x y ≤ a := by
  simp only [Op.price, Op.eval]
  exact Nat.max_le.2 ⟨limbs_le_of ha h, Nat.max_le.2 ⟨limbs_le_of ha (by omega),
    limbs_le_of ha (by omega)⟩⟩

theorem price_sub_le (ha : limbs H ≤ a) (hx : x ≤ H) (hy : y ≤ H) : Op.price .sub x y ≤ a := by
  simp only [Op.price, Op.eval]
  exact Nat.max_le.2 ⟨limbs_le_of ha (by omega), Nat.max_le.2 ⟨limbs_le_of ha hx,
    limbs_le_of ha hy⟩⟩

theorem price_lt_le_left (ha : limbs H ≤ a) (hx : x ≤ H) : Op.price .lessThan x y ≤ a := by
  simp only [Op.price]
  exact (Nat.min_le_left _ _).trans (limbs_le_of ha hx)

theorem price_lt_le_right (ha : limbs H ≤ a) (hy : y ≤ H) : Op.price .lessThan x y ≤ a := by
  simp only [Op.price]
  exact (Nat.min_le_right _ _).trans (limbs_le_of ha hy)

end Prices


/-! ## Tactics for straight-line code -/

/-- A cell inequality after unfolding the registers' names. -/
macro "reg_omega" : tactic => `(tactic| ((try simp only [rZero, rOne, rHP, rFP, rRes, rT, rA, rB,
  rC, rP, rV, rS, rD, rE, rM, rG, regEnd] at *) <;> omega))

/-- A stepped state's fields, memory reads and operations, with the given facts. -/
syntax "step_simp" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| step_simp [$ls,*]) => `(tactic| simp (disch := reg_omega) only [Instruction.step,
      State.assign, Function.update_self, Function.update_of_ne, Op.eval, Nat.add_le_add_iff_left,
      ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, ite_true, ite_false,
      Nat.add_zero, $ls,*])

/-- `step_simp`, then `omega` on what is left. -/
syntax "step_close" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| step_close [$ls,*]) => `(tactic| ((try step_simp [$ls,*]) <;> omega))

/-- A step's price within its bound: an operation, a `load` or a `store` on cells below
`Hmax`. -/
macro "price_tac" : tactic => `(tactic| (try simp only [rZero, rOne, rHP, rFP, rRes, rT, rA, rB,
  rC, rP, rV, rS, rD, rE, rM, rG, regEnd] at *) <;> first
  | omega
  | exact price_add_le ‹_› (by omega)
  | exact price_sub_le ‹_› (by omega) (by omega)
  | exact price_lt_le_left ‹_› (by omega)
  | exact price_lt_le_right ‹_› (by omega)
  | exact limbs_le_of ‹_› (by omega))

/-- Runs instruction `k` of the code at `hc` at price `c`, with the given facts. -/
syntax "rstep " term:max ppSpace term:max ppSpace term:max " [" Lean.Parser.Tactic.simpLemma,* "]" :
  tactic
macro_rules
  | `(tactic| rstep $hc $k $c [$ls,*]) => `(tactic|
      (refine RunsTo.at (k := $k) (c₁ := $c) $hc ?_ rfl trivial ?_ (by omega) ?_
       · (try step_simp [$ls,*]) <;> omega
       · (try step_simp [$ls,*]) <;> price_tac
       try step_simp [$ls,*]))

/-- The price factor pays `20a + 16` per unit of price. -/
theorem le_priceFactor {a d c : ℕ} (hd : 1 ≤ d) (h : c ≤ 20 * a + 16 * d) :
    c ≤ priceFactor a * d := by
  have h₁ : a ≤ a * d := Nat.le_mul_of_pos_right a hd
  have h₂ : priceFactor a * d = 20 * (a * d) + 16 * d := by unfold priceFactor; ring
  omega

/-- Fields below `H`, from `q ≤ H`, the frozen cells all below `H`. -/
theorem FieldsRep.add_length_le {L : Layout} {D : ℕ → Prop} {m : ℕ → ℕ} {q H : ℕ}
    {xs : List MachineValue} (h : FieldsRep L D m q xs) (hD : ∀ x, D x → x < H) (hq : q ≤ H) :
    q + xs.length ≤ H := by
  induction xs generalizing q with
  | nil => simpa using hq
  | cons x xs ih =>
    obtain ⟨hq', -, hf⟩ := h.cons_inv
    have := ih hf (hD q hq')
    simp only [List.length_cons]; omega

/-- An array's record below `H`, the frozen cells all below `H`. -/
theorem ValRep.array_lt {L : Layout} {D : ℕ → Prop} {m : ℕ → ℕ} {w H : ℕ}
    {xs : Array MachineValue} (h : ValRep L D m w (.array xs)) (hD : ∀ x, D x → x < H) :
    w + xs.size < H := by
  obtain ⟨hw, -, hf⟩ := h.array_inv
  have := hf.add_length_le hD (hD w hw)
  simp only [Array.length_toList] at this
  omega

/-! ## A primitive's own code -/

/-- The register holding operand `j` (`fetchAllI`). -/
def argReg : ℕ → ℕ
  | 0 => rA
  | 1 => rB
  | _ => rG

/-- The registers hold the first three operands' words. -/
def ArgsIn (L : Layout) (D : ℕ → Prop) (m : ℕ → ℕ) (vs : List MachineValue) : Prop :=
  ∀ (j : ℕ) v, j < 3 → vs[j]? = some v → ValRep L D m (m (argReg j)) v

/-- Before a primitive's own code: the invariant, the layout's facts it reads, its destination a
slot not yet written below the heap pointer, or `rRes`. -/
structure BodyPre (L : Layout) (Hmax a : ℕ) (D : ℕ → Prop) (s : State) (dest : Dest) : Prop where
  inv : Inv L D s Hmax
  ha : limbs Hmax ≤ a
  pool : 4 ≤ L.poolSize
  tags : 2 ≤ L.tagCount
  tagEnd : L.tagBase + L.tagCount ≤ L.heapBase
  regHeap : regEnd ≤ L.heapBase
  dest : ∀ off, dest = .slot off → regEnd ≤ s.m rFP + off ∧ s.m rFP + off < s.m rHP ∧
    ¬ D (s.m rFP + off) ∧ off < L.poolSize

/-- After a primitive's own code, from `s`, at `pcEnd`: its value in its destination, new frozen
cells only there and from the heap pointer on, the heap grown by at most `d`, at most
`priceFactor a · d` spent with the consumer's reserve left. -/
def BodyPost (Q : Program) (L : Layout) (Hmax a : ℕ) (D : ℕ → Prop) (s : State) (dest : Dest)
    (v : MachineValue) (d pcEnd : ℕ) : Prop :=
  ∃ s' D', Steps Q s s' ∧ s'.pc = pcEnd ∧ Inv L D' s' Hmax ∧ Extends D D' s.m s'.m ∧
    (∀ x, D' x → ¬ D x → (∃ off, dest = .slot off ∧ x = s.m rFP + off) ∨ s.m rHP ≤ x) ∧
    DestHolds L D' s'.m (s.m rFP) dest v ∧ s'.m rFP = s.m rFP ∧ s.m rHP ≤ s'.m rHP ∧
    s'.m rHP ≤ s.m rHP + d ∧ s'.cost + reserve a ≤ s.cost + priceFactor a * d ∧
    s'.input = s.input ∧ s'.output = s.output

section Body

variable {Q : Program} {L : Layout} {Hmax a : ℕ} {D : ℕ → Prop} {s : State} {dest : Dest}

theorem BodyPre.one_le_a (pre : BodyPre L Hmax a D s dest) : 1 ≤ a :=
  (one_le_limbs _).trans pre.ha

theorem BodyPre.hp_le (pre : BodyPre L Hmax a D s dest) : s.m rHP ≤ Hmax := pre.inv.hp.2

theorem BodyPre.heap_le (pre : BodyPre L Hmax a D s dest) : L.heapBase ≤ s.m rHP := pre.inv.hp.1

/-- The pool cell holding `j`. -/
theorem BodyPre.pool_cell (pre : BodyPre L Hmax a D s dest) {j : ℕ} (hj : j < L.poolSize) :
    s.m (L.poolBase + j) = j :=
  (pre.inv.static.1 j hj).2

/-- The destination slot, not frozen by cells at or above the heap pointer. -/
theorem dest_free_of {D₁ : ℕ → Prop} {off : ℕ} (pre : BodyPre L Hmax a D s (.slot off))
    (hnew : ∀ x, D₁ x → ¬ D x → s.m rHP ≤ x) : ¬ D₁ (s.m rFP + off) := fun h ↦ by
  obtain ⟨-, hlt, hD, -⟩ := pre.dest off rfl
  have := hnew _ h hD
  omega

/-- The value in register `R` put into the destination: the run so far (to `s₁`, new frozen
cells only from the heap pointer on) completed. -/
theorem finish_put {D₁ : ℕ → Prop} {s₁ : State} {R d pcEnd : ℕ} {v : MachineValue}
    (pre : BodyPre L Hmax a D s dest) (hR : R ≠ rT)
    (hsteps : Steps Q s s₁) (hin : s₁.input = s.input) (hout : s₁.output = s.output)
    (hc : CodeAt Q s₁.pc (putI L dest R)) (hend : s₁.pc + 2 = pcEnd) (h₁ : Inv L D₁ s₁ Hmax)
    (hext : Extends D D₁ s.m s₁.m) (hnew : ∀ x, D₁ x → ¬ D x → s.m rHP ≤ x)
    (hfp : s₁.m rFP = s.m rFP) (hhp : s.m rHP ≤ s₁.m rHP) (hhp' : s₁.m rHP ≤ s.m rHP + d)
    (hv : ValRep L D₁ s₁.m (s₁.m R) v)
    (hcost : s₁.cost + 2 * a + reserve a ≤ s.cost + priceFactor a * d) :
    BodyPost Q L Hmax a D s dest v d pcEnd := by
  have ha1 := pre.one_le_a
  cases dest with
  | res =>
    obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := putI_res_spec hc rfl hR
    have hfp₂ : s₂.m rFP = s₁.m rFP := by rw [hm₂]; rfl
    have hhp₂ : s₂.m rHP = s₁.m rHP := by rw [hm₂]; rfl
    have he : Extends D₁ D₁ s₁.m s₂.m := by
      rw [hm₂]
      exact (Extends.update_reg (by decide) h₁.noReg).trans
        (Extends.update_reg (by decide) h₁.noReg)
    refine ⟨s₂, D₁, hsteps.trans h₂.steps, by omega, ?_, hext.trans he,
      fun x hx hx' ↦ .inr (hnew x hx hx'), ?_, by rw [hfp₂, hfp], by omega, by omega,
      by have := h₂.cost_le; omega, h₂.input_eq.trans hin, h₂.output_eq.trans hout⟩
    · exact (h₁.update_reg (s' := { s₁ with m := Function.update s₁.m rT rRes }) rfl
        (by decide) (by decide)).update_reg hm₂ (by decide) (by decide)
    · show ValRep L D₁ s₂.m (s₂.m rRes) v
      have : s₂.m rRes = s₁.m R := by rw [hm₂, Function.update_self]
      rw [this]; exact hv.mono he
  | slot off =>
    obtain ⟨hreg, hlt, -, hpool⟩ := pre.dest off rfl
    have hfree := dest_free_of pre hnew
    have hpool₁ : s₁.m (L.poolBase + off) = off := by
      rw [(hext _ (pre.inv.static.1 off hpool).1).2]; exact pre.pool_cell hpool
    obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := putI_slot_spec (a := a) hc rfl hR hpool₁
      (limbs_le_of pre.ha (by rw [hfp]; have := h₁.hp.2; omega))
    rw [hfp] at hm₂
    set x := s.m rFP + off with hx
    have hT : rT ≠ x := by unfold rT; unfold regEnd at hreg; omega
    have hfp₂ : s₂.m rFP = s₁.m rFP := by
      rw [hm₂, Function.update_of_ne (by unfold rFP; unfold regEnd at hreg; omega),
        Function.update_of_ne (by decide)]
    have hhp₂ : s₂.m rHP = s₁.m rHP := by
      rw [hm₂, Function.update_of_ne (by unfold rHP; unfold regEnd at hreg; omega),
        Function.update_of_ne (by decide)]
    have he : Extends D₁ (fun y ↦ D₁ y ∨ y = x) s₁.m s₂.m := by
      rw [hm₂]
      exact (Extends.update_reg (by decide) h₁.noReg).trans (Extends.update_fresh hfree)
    have hinv₁ : Inv L D₁ { s₁ with m := Function.update s₁.m rT x } Hmax :=
      h₁.update_reg rfl (by decide) (by decide)
    refine ⟨s₂, fun y ↦ D₁ y ∨ y = x, hsteps.trans h₂.steps, by omega, ?_, hext.trans he,
      fun y hy hy' ↦ ?_, ?_, by rw [hfp₂, hfp], by omega, by omega,
      by have := h₂.cost_le; omega, h₂.input_eq.trans hin, h₂.output_eq.trans hout⟩
    · refine hinv₁.write_freeze hm₂ hreg ?_ ?_
      · exact hfree
      · show Function.update s₁.m rT x rHP > x
        rw [Function.update_of_ne (by decide)]; omega
    · rcases hy with hy | rfl
      · exact .inr (hnew y hy hy')
      · exact .inl ⟨off, rfl, rfl⟩
    · refine ⟨.inr rfl, ?_⟩
      have : s₂.m x = s₁.m R := by rw [hm₂, Function.update_self]
      rw [this]; exact hv.mono he

/-- A run writing only scratch registers, its value in register `R`, then the put. -/
theorem finish_regs {c d q R : ℕ} {v : MachineValue} (pre : BodyPre L Hmax a D s dest)
    (hR : R ≠ rT)
    (hrun : RunsTo Q s c fun s₁ ↦ s₁.pc = q ∧ (∀ x, x < rT ∨ regEnd ≤ x → s₁.m x = s.m x) ∧
      ValRep L D s.m (s₁.m R) v)
    (hc : CodeAt Q q (putI L dest R)) (hcost : c + 2 * a + reserve a ≤ priceFactor a * d) :
    BodyPost Q L Hmax a D s dest v d (q + 2) := by
  obtain ⟨s₁, hst, hin, hout, hc₁, hpc, hm, hv⟩ := hrun
  have he : Extends D D s.m s₁.m := .of_eq fun x hx ↦ hm x (.inr (pre.inv.noReg x hx))
  have hinv : Inv L D s₁ Hmax := pre.inv.of_kept fun x hx ↦ hm x (by
    rcases hx with h | h | h | h
    · exact .inl (by rw [h]; decide)
    · exact .inl (by rw [h]; decide)
    · exact .inl (by rw [h]; decide)
    · exact .inr (pre.inv.noReg x h))
  have hfp : s₁.m rFP = s.m rFP := hm _ (.inl (by decide))
  have hhp : s₁.m rHP = s.m rHP := hm _ (.inl (by decide))
  exact finish_put pre hR hst hin hout (hpc ▸ hc) (by omega) hinv he
    (fun x hx hx' ↦ absurd hx hx') hfp hhp.ge (by omega) (hv.mono he) (by omega)

/-- The put of the heap pointer, then the heap pointer moved to `X`. -/
theorem put_bump_spec {s₁ : State} {X : ℕ} (pre : BodyPre L Hmax a D s dest)
    (hc : CodeAt Q s₁.pc (putI L dest rHP ++ [.op .add rHP X rZero])) (hX : rT < X)
    (hX' : X < regEnd) (hz : s₁.m rZero = 0) (hfp : s₁.m rFP = s.m rFP)
    (hpool : ∀ off, dest = .slot off → s₁.m (L.poolBase + off) = off)
    (hlim : limbs (s₁.m X) ≤ a) :
    ∃ s₃, StepsWithin Q s₁ s₃ (3 * a) ∧ s₃.pc = s₁.pc + 3 ∧
      s₃.m = Function.update (Function.update (Function.update s₁.m rT (destCell (s.m rFP) dest))
        (destCell (s.m rFP) dest) (s₁.m rHP)) rHP (s₁.m X) := by
  have ha1 := pre.one_le_a
  have hc₁ := hc.left
  have hc₂ := hc.right
  obtain ⟨s₂, h₂, hpc₂, hm₂⟩ : ∃ s₂, StepsWithin Q s₁ s₂ (2 * a) ∧ s₂.pc = s₁.pc + 2 ∧
      s₂.m = Function.update (Function.update s₁.m rT (destCell (s.m rFP) dest))
        (destCell (s.m rFP) dest) (s₁.m rHP) := by
    cases dest with
    | res =>
      obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := putI_res_spec hc₁ rfl (by decide)
      exact ⟨s₂, h₂.mono (by omega), hpc₂, hm₂⟩
    | slot off =>
      obtain ⟨-, hlt, -, -⟩ := pre.dest off rfl
      obtain ⟨s₂, h₂, hpc₂, hm₂⟩ := putI_slot_spec (a := a) hc₁ rfl (by decide) (hpool off rfl)
        (limbs_le_of pre.ha (by rw [hfp]; have := pre.hp_le; omega))
      exact ⟨s₂, h₂, hpc₂, by rw [hm₂, hfp]; rfl⟩
  have hW : ∀ x, x < regEnd → rRes < x → destCell (s.m rFP) dest ≠ x := by
    intro x hx hx'
    cases dest with
    | res => simp only [destCell, rRes, regEnd] at *; omega
    | slot off => have := (pre.dest off rfl).1; simp only [destCell, rRes, regEnd] at *; omega
  have hX₂ : s₂.m X = s₁.m X := by
    rw [hm₂, Function.update_of_ne (hW X hX' (by simp only [rT, rRes] at *; omega)).symm,
      Function.update_of_ne (by omega)]
  have hz₂ : s₂.m rZero = 0 := by
    have : destCell (s.m rFP) dest ≠ rZero := by
      cases dest with
      | res => simp only [destCell, rRes, rZero]; omega
      | slot off =>
        have := (pre.dest off rfl).1; simp only [destCell, regEnd, rZero] at *; omega
    rw [hm₂, Function.update_of_ne this.symm, Function.update_of_ne (by decide), hz]
  obtain ⟨s₃, h₃, hpc₃, hm₃⟩ := op_spec (o := .add) (d := rHP) (x := X) (y := rZero) hc₂
    (by rw [hpc₂]; simp)
  refine ⟨s₃, (h₂.trans h₃).mono ?_, by rw [hpc₃]; simp, ?_⟩
  · rw [hX₂, hz₂]
    have := price_add_le (x := s₁.m X) (y := 0) hlim (by omega)
    omega
  · rw [hm₃, hX₂, hz₂, hm₂]; simp [Op.eval]

/-- A run allocating a record of `n` cells at the heap pointer (frozen with the value's
representation, `X` past it), then the put of the pointer and the heap pointer moved to `X`. -/
theorem finish_alloc {c d q n X : ℕ} {v : MachineValue} (pre : BodyPre L Hmax a D s dest)
    (hX : rT < X) (hX' : X < regEnd) (hroom : s.m rHP + d ≤ Hmax) (hn : n ≤ d)
    (hrun : RunsTo Q s c fun s₁ ↦ s₁.pc = q ∧
      (∀ x, x < rT ∨ regEnd ≤ x → x < s.m rHP ∨ s.m rHP + n ≤ x → s₁.m x = s.m x) ∧
      s₁.m X = s.m rHP + n ∧
      ValRep L (fun x ↦ D x ∨ (s.m rHP ≤ x ∧ x < s.m rHP + n)) s₁.m (s.m rHP) v)
    (hc : CodeAt Q q (putI L dest rHP ++ [.op .add rHP X rZero]))
    (hcost : c + 3 * a + reserve a ≤ priceFactor a * d) :
    BodyPost Q L Hmax a D s dest v d (q + 3) := by
  obtain ⟨s₁, hst, hin, hout, hc₁, hpc, hm, hXv, hv⟩ := hrun
  have hheap := pre.heap_le
  have hrh := pre.regHeap
  have hD : ∀ x, D x → regEnd ≤ x ∧ x < s.m rHP := fun x hx ↦
    ⟨pre.inv.noReg x hx, Nat.lt_of_not_le fun h ↦ pre.inv.fresh x h hx⟩
  have hm₁ : ∀ x, x < rT ∨ (regEnd ≤ x ∧ x < s.m rHP) → s₁.m x = s.m x := fun x hx ↦ by
    rcases hx with hx | hx
    · exact hm x (.inl hx) (.inl (by unfold rT at hx; unfold regEnd at hrh; omega))
    · exact hm x (.inr hx.1) (.inl hx.2)
  have hhp₁ : s₁.m rHP = s.m rHP := hm₁ _ (.inl (by decide))
  have hfp₁ : s₁.m rFP = s.m rFP := hm₁ _ (.inl (by decide))
  have hz₁ : s₁.m rZero = 0 := (hm₁ _ (.inl (by decide))).trans pre.inv.zero
  have hpoolc : ∀ off, dest = .slot off → s₁.m (L.poolBase + off) = off := fun off h ↦ by
    have hpool := (pre.dest off h).2.2.2
    rw [hm₁ _ (.inr (hD _ (pre.inv.static.1 off hpool).1))]
    exact pre.pool_cell hpool
  obtain ⟨s₃, h₃, hpc₃, hm₃⟩ := put_bump_spec (Q := Q) (s₁ := s₁) pre (hpc ▸ hc) hX hX' hz₁ hfp₁
    hpoolc (by rw [hXv]; exact limbs_le_of pre.ha (by omega))
  set h₀ := s.m rHP with hh₀
  set W := destCell (s.m rFP) dest with hWdef
  have hWp : (dest = .res ∧ W = rRes) ∨
      (∃ off, dest = .slot off ∧ W = s.m rFP + off ∧ regEnd ≤ W ∧ W < h₀ ∧ ¬ D W) := by
    cases dest with
    | res => exact .inl ⟨rfl, rfl⟩
    | slot off =>
      obtain ⟨h₁, h₂, h₃, -⟩ := pre.dest off rfl
      exact .inr ⟨off, rfl, rfl, h₁, h₂, h₃⟩
  have hWr : W ≠ rT ∧ W ≠ rHP ∧ W ≠ rZero ∧ W ≠ rOne ∧ W ≠ rFP := by
    rcases hWp with ⟨-, h⟩ | ⟨-, -, -, h, -⟩
    · rw [h]; decide
    · simp only [rT, rHP, rZero, rOne, rFP, regEnd] at *; omega
  have hread : ∀ x, x ≠ rT → x ≠ W → x ≠ rHP → s₃.m x = s₁.m x := fun x h₁ h₂ h₃ ↦ by
    rw [hm₃, Function.update_of_ne h₃, Function.update_of_ne h₂, Function.update_of_ne h₁]
  have hrW : s₃.m W = h₀ := by
    rw [hm₃, Function.update_of_ne hWr.2.1, Function.update_self, hhp₁]
  have hrH : s₃.m rHP = h₀ + n := by rw [hm₃, Function.update_self, hXv]
  have hDW : ∀ x, D x → x ≠ W := fun x hx e ↦ by
    subst e
    rcases hWp with ⟨-, h⟩ | ⟨-, -, -, -, -, h⟩
    · have := (hD _ hx).1; rw [h] at this; exact absurd this (by decide)
    · exact h hx
  have hregs : ∀ x, regEnd ≤ x → x ≠ rT ∧ x ≠ rHP := fun x hx ↦ by
    simp only [rT, rHP, regEnd] at *; omega
  have hkeep : ∀ x, D x → s₃.m x = s.m x := fun x hx ↦ by
    rw [hread x (hregs x (hD x hx).1).1 (hDW x hx) (hregs x (hD x hx).1).2]
    exact hm₁ x (.inr (hD x hx))
  let D' : ℕ → Prop := fun x ↦ (D x ∨ (h₀ ≤ x ∧ x < h₀ + n)) ∨ (∃ off, dest = .slot off ∧ x = W)
  have hinv₀ : Inv L D s₃ Hmax := pre.inv.congr
    (fun x hx ↦ by
      rcases hx with rfl | rfl | hx
      · rw [hread _ (by decide) (Ne.symm hWr.2.2.1) (by decide)]
        exact hm₁ _ (.inl (by decide))
      · rw [hread _ (by decide) (Ne.symm hWr.2.2.2.1) (by decide)]
        exact hm₁ _ (.inl (by decide))
      · exact hkeep x hx)
    (by rw [hrH]; omega) (by rw [hrH]; omega)
  have hinv : Inv L D' s₃ Hmax := hinv₀.extend (fun x hx ↦ .inl (.inl hx)) fun x hx ↦ by
    rcases hx with (hx | hx) | ⟨off, rfl, rfl⟩
    · exact .inl hx
    · exact .inr ⟨by omega, by rw [hrH]; omega⟩
    · rcases hWp with ⟨h, -⟩ | ⟨off', h, -, h₁, h₂, -⟩
      · cases h
      · exact .inr ⟨h₁, by rw [hrH]; omega⟩
  have he₁ : Extends (fun x ↦ D x ∨ (h₀ ≤ x ∧ x < h₀ + n)) D' s₁.m s₃.m := fun x hx ↦ by
    refine ⟨.inl hx, ?_⟩
    rcases hx with hx | hx
    · exact hread x (hregs x (hD x hx).1).1 (hDW x hx) (hregs x (hD x hx).1).2
    · have : W ≠ x := by
        rcases hWp with ⟨-, h⟩ | ⟨-, -, -, -, h, -⟩
        · rw [h]; simp only [rRes, regEnd] at *; omega
        · omega
      exact hread x (hregs x (by omega)).1 this.symm (hregs x (by omega)).2
  have hv' : ValRep L D' s₃.m h₀ v := hv.mono he₁
  refine ⟨s₃, D', hst.trans h₃.steps, by rw [hpc₃, hpc], hinv,
    fun x hx ↦ ⟨.inl (.inl hx), hkeep x hx⟩, fun x hx hx' ↦ ?_, ?_, ?_, by rw [hrH]; omega,
    by rw [hrH]; omega, by have := h₃.cost_le; omega, h₃.input_eq.trans hin,
    h₃.output_eq.trans hout⟩
  · rcases hx with (hx | hx) | ⟨off, h, rfl⟩
    · exact absurd hx hx'
    · exact .inr hx.1
    · exact .inl ⟨off, h, by rw [hWdef, h]; rfl⟩
  · rcases hWp with ⟨h, hW⟩ | ⟨off, h, hW, -⟩
    · subst h
      show ValRep L D' s₃.m (s₃.m rRes) v
      rw [← hW, hrW]; exact hv'
    · subst h
      refine ⟨.inr ⟨off, rfl, hW.symm⟩, ?_⟩
      rw [← hW, hrW]; exact hv'
  · rw [hread _ (by decide) (Ne.symm hWr.2.2.2.2) (by decide)]
    exact hfp₁

end Body

end

end LeanVM.Ram
