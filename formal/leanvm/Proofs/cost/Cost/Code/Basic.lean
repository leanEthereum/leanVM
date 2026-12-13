module

public import Cost.Compile
public import Cost.Steps
import Cost.Repr
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.NeZero

/-!
# Running compiled code

`RunsTo Q s c R`: steps inside `Q` from `s` at price at most `c` reach a state satisfying `R`, the
input and the output unchanged; one instruction at a time (`RunsTo.at`), a loop by induction on its
remaining rounds (`Reaches.loop`). A primitive's own code runs from its operands in registers
(`BodyPre`, `ArgsIn`), fetched from the environment (`fetchAll_spec`). The tactics the code's proofs
step with (`code_norm`, `rstep`, `price_tac`, `reg_omega`).
-/

namespace Cost.Ram

open Cost.Ram.Lang
open Cost.Ram.Lang (MachineValue MachineProgram Term PrimitiveOperation limbs_mono one_le_limbs)
open Cost.Machine
open Cost.Machine (Instruction Program State Op limbs)

@[expose] public section

/-- The destination's cell: its slot, or `rRes`. -/
def destCell (fp : ℕ) : Dest → ℕ
  | .slot o => fp + o
  | .res => rRes

/-- A leaf's slot operand is one of the environment's. -/
theorem leafOp_mem {L : Layout} {ops : List Operand} {t : Term} {off : ℕ}
    (h : leafOp L ops t = .slot off) : Operand.slot off ∈ ops := by
  cases t with
  | position i =>
    simp only [leafOp, List.getD_eq_getElem?_getD] at h
    cases hi : ops[i]? with
    | none => rw [hi] at h; cases h
    | some o => rw [hi] at h; cases h; exact List.mem_of_getElem? hi
  | literal v => cases v <;> simp_all [leafOp]
  | constructor k ts => cases ts <;> simp_all [leafOp]
  | _ => simp [leafOp] at h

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

/-- A stepped state's fields, memory reads and operations, with the given facts; a side condition
by `decide` (two registers) or `reg_omega`. -/
syntax "step_simp" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| step_simp [$ls,*]) => `(tactic| simp (disch := first | decide | reg_omega) only
      [Instruction.step, State.assign, Cost.Machine.update_eq_update, Function.update_self,
        Function.update_of_ne, Op.eval, Nat.add_le_add_iff_left, ne_eq, one_ne_zero,
        not_false_eq_true, not_true_eq_false, ite_true, ite_false, Nat.add_zero, $ls,*])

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

/-- The code at `hc`, a primitive's body, written out as a list of instructions, so that each
`rstep` reads its instruction off the list instead of unfolding the body's definition again. -/
macro "code_norm " hc:ident : tactic => `(tactic|
  simp only [primBodyI, binI, copyLoopI, jnzI, jmpI, addrI, copyI, fwdI, List.cons_append,
    List.nil_append, List.append_assoc] at $hc:ident)

/-- Runs instruction `k` of the code at `hc` at price `c`, with the given facts. -/
syntax "rstep " term:max ppSpace term:max ppSpace term:max " [" Lean.Parser.Tactic.simpLemma,* "]" :
  tactic

macro_rules
  | `(tactic| rstep $hc $k $c [$ls,*]) => `(tactic|
      (refine RunsTo.at (k := $k) (c₁ := $c) $hc ?_ rfl trivial ?_ (by omega) ?_
       · (try step_simp [$ls,*]) <;> omega
       · (try step_simp [$ls,*]) <;> price_tac
       try step_simp [$ls,*]))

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

end Body

/-! ## Bits -/

theorem xor_eq_zero_iff {x y : ℕ} : x ^^^ y = 0 ↔ x = y := by
  refine ⟨fun h ↦ Nat.eq_of_testBit_eq fun i ↦ ?_, fun h ↦ h ▸ Nat.xor_self x⟩
  have := congrArg (Nat.testBit · i) h
  simp only [Nat.testBit_xor, Nat.zero_testBit] at this
  revert this; cases x.testBit i <;> cases y.testBit i <;> simp

theorem or_eq_xor_xor_and (x y : ℕ) : x ||| y = (x ^^^ y) ^^^ (x &&& y) :=
  Nat.eq_of_testBit_eq fun i ↦ by
    simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> rfl

/-- The record of a constructor without fields. -/
theorem valRep_tag {L : Layout} {D : ℕ → Prop} {m : ℕ → ℕ} {k w : ℕ} (hs : StaticOK L D m)
    (hk : k < L.tagCount) (hw : w = L.tagBase + k) : ValRep L D m w (.constructor k []) := by
  subst hw; exact .ctor (hs.2.1 k hk).1 (hs.2.1 k hk).2 (.nil _)

section Scalar

variable {Q : Program} {L : Layout} {Hmax a : ℕ} {D : ℕ → Prop} {s : State} {dest : Dest}

end Scalar

section Fetch

variable {Q : Program} {L : Layout} {Hmax a : ℕ} {D : ℕ → Prop} {s : State}

/-- Writes to registers keep the frozen cells. -/
theorem extends_of_regs {D : ℕ → Prop} {m m' : ℕ → ℕ} (hD : ∀ x, D x → regEnd ≤ x)
    (h : ∀ x, regEnd ≤ x → m' x = m x) : Extends D D m m' :=
  .of_eq fun x hx ↦ h x (hD x hx)

/-- An operand's word, its slot unchanged. -/
theorem Operand.read_congr {m m' : ℕ → ℕ} {fp : ℕ} {o : Operand}
    (h : ∀ off, o = .slot off → m' (fp + off) = m (fp + off)) : o.read m' fp = o.read m fp := by
  cases o with
  | slot off => exact h off rfl
  | imm n => rfl

/-- One operand into register `R`. -/
theorem fetch_one {R fp : ℕ} {o : Operand} (hc : CodeAt Q s.pc (fetchI L R o))
    (hinv : Inv L D s Hmax) (hfp : s.m rFP = fp) (hfp' : regEnd ≤ fp)
    (hslot : ∀ off, o = .slot off → off < L.poolSize ∧ fp + off ≤ Hmax)
    (ha : limbs Hmax ≤ a) :
    ∃ s', Steps Q s s' ∧ s'.pc = s.pc + (fetchI L R o).length ∧
      (∀ x, x ≠ rT → x ≠ R → s'.m x = s.m x) ∧ s'.m R = o.read s.m fp ∧
      s'.cost ≤ s.cost + 2 * a ∧ s'.input = s.input ∧ s'.output = s.output := by
  have ha1 : 1 ≤ a := (one_le_limbs _).trans ha
  obtain ⟨s', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := fetchI_spec (L := L) (R := R) (o := o) hc
    (fun off _ ↦ by rw [hfp]; unfold rT; unfold regEnd at hfp'; omega) ha1
    (fun off h ↦ (hinv.static.1 off (hslot off h).1).2)
    (fun off h ↦ by rw [hfp]; exact limbs_le_of ha (hslot off h).2)
  exact ⟨s', h₁, h₂, h₃, by rw [h₄, hfp], h₅, h₆, h₇⟩

/-- `fetch_one` keeps the invariant. -/
theorem Inv.of_regs {s' : State} (h : Inv L D s Hmax)
    (hm : ∀ x, x < rT ∨ regEnd ≤ x → s'.m x = s.m x) : Inv L D s' Hmax :=
  h.of_kept fun x hx ↦ hm x (by
    rcases hx with h' | h' | h' | h'
    · exact .inl (by rw [h']; decide)
    · exact .inl (by rw [h']; decide)
    · exact .inl (by rw [h']; decide)
    · exact .inr (h.noReg x h'))

theorem EnvOK.get {m : ℕ → ℕ} {fp i : ℕ} {os : List Operand} {vs : List MachineValue}
    {o : Operand} {v : MachineValue} (h : EnvOK L D m fp os vs) (ho : os[i]? = some o)
    (hv : vs[i]? = some v) : OpOK L D m fp o v := by
  obtain ⟨o', ho', hok⟩ := h i v hv
  rw [ho] at ho'; cases ho'; exact hok

/-- The first three operands into `rA`, `rB`, `rG`. -/
theorem fetchAll_spec {os : List Operand} {vs : List MachineValue} {fp : ℕ}
    (hc : CodeAt Q s.pc (fetchAllI L os)) (hinv : Inv L D s Hmax) (hfp : s.m rFP = fp)
    (hfp' : regEnd ≤ fp) (henv : EnvOK L D s.m fp os vs) (hlen : os.length = vs.length)
    (hslot : ∀ off, Operand.slot off ∈ os → off < L.poolSize ∧ fp + off ≤ Hmax)
    (ha : limbs Hmax ≤ a) :
    ∃ s', Steps Q s s' ∧ s'.pc = s.pc + (fetchAllI L os).length ∧
      (∀ x, x < rT ∨ regEnd ≤ x → s'.m x = s.m x) ∧ ArgsIn L D s'.m vs ∧
      s'.cost ≤ s.cost + 2 * a * vs.length ∧ s'.input = s.input ∧ s'.output = s.output := by
  have hreg : ∀ x, regEnd ≤ x → x ≠ rT ∧ x ≠ rA ∧ x ≠ rB ∧ x ≠ rG := fun x hx ↦ by
    simp only [regEnd, rT, rA, rB, rG] at *; omega
  have hlow : ∀ x, x < rT → x ≠ rT ∧ x ≠ rA ∧ x ≠ rB ∧ x ≠ rG := fun x hx ↦ by
    simp only [rT, rA, rB, rG] at *; omega
  have hkeep : ∀ x, x < rT ∨ regEnd ≤ x → x ≠ rT ∧ x ≠ rA ∧ x ≠ rB ∧ x ≠ rG := fun x hx ↦
    hx.elim (hlow x) (hreg x)
  have hslotc : ∀ {m m' : ℕ → ℕ} (o : Operand), (∀ x, regEnd ≤ x → m' x = m x) →
      o.read m' fp = o.read m fp := fun o h ↦
    Operand.read_congr fun off _ ↦ h _ (by omega)
  have hval : ∀ {m : ℕ → ℕ} {o : Operand} {v : MachineValue}, OpOK L D s.m fp o v →
      (∀ x, regEnd ≤ x → m x = s.m x) → ValRep L D m (o.read s.m fp) v := fun hok h ↦
    hok.2.mono (extends_of_regs hinv.noReg h)
  have ha1 : 1 ≤ a := (one_le_limbs _).trans ha
  match os, vs, hlen, hc, henv, hslot with
  | [], [], _, _, _, _ =>
    exact ⟨s, .refl s, by simp [fetchAllI], fun _ _ ↦ rfl, fun _ _ _ h ↦ by simp at h, by simp, rfl,
      rfl⟩
  | [o₁], [v₁], _, hc, henv, hslot =>
    obtain ⟨s₁, st₁, pc₁, k₁, r₁, c₁, i₁, u₁⟩ := fetch_one (R := rA) hc hinv hfp hfp'
      (fun off h ↦ hslot off (by simp [h])) ha
    refine ⟨s₁, st₁, pc₁, fun x hx ↦ k₁ x (hkeep x hx).1 (hkeep x hx).2.1, ?_, by simp; omega,
      i₁, u₁⟩
    intro j v hj hv
    match j, hv with
    | 0, hv =>
      cases hv
      show ValRep L D s₁.m (s₁.m rA) v₁
      rw [r₁]
      exact hval (henv.get (i := 0) rfl rfl) fun x hx ↦ k₁ x (hreg x hx).1 (hreg x hx).2.1
    | j + 1, hv => simp at hv
  | [o₁, o₂], [v₁, v₂], _, hc, henv, hslot =>
    obtain ⟨s₁, st₁, pc₁, k₁, r₁, c₁, i₁, u₁⟩ := fetch_one (R := rA) hc.left hinv hfp hfp'
      (fun off h ↦ hslot off (by simp [h])) ha
    have hinv₁ : Inv L D s₁ Hmax :=
      hinv.of_regs fun x hx ↦ k₁ x (hkeep x hx).1 (hkeep x hx).2.1
    obtain ⟨s₂, st₂, pc₂, k₂, r₂, c₂, i₂, u₂⟩ := fetch_one (R := rB) (s := s₁)
      (by rw [pc₁]; exact hc.right) hinv₁ (by rw [k₁ _ (by decide) (by decide), hfp]) hfp'
      (fun off h ↦ hslot off (by simp [h])) ha
    refine ⟨s₂, st₁.trans st₂, by rw [pc₂, pc₁]; simp [fetchAllI]; omega,
      fun x hx ↦ (k₂ x (hkeep x hx).1 (hkeep x hx).2.2.1).trans
        (k₁ x (hkeep x hx).1 (hkeep x hx).2.1), ?_, by simp; omega, i₂.trans i₁, u₂.trans u₁⟩
    have h₂₁ : ∀ x, regEnd ≤ x → s₂.m x = s.m x := fun x hx ↦
      (k₂ x (hreg x hx).1 (hreg x hx).2.2.1).trans (k₁ x (hreg x hx).1 (hreg x hx).2.1)
    intro j v hj hv
    match j, hv with
    | 0, hv =>
      cases hv
      show ValRep L D s₂.m (s₂.m rA) v₁
      rw [k₂ _ (by decide) (by decide), r₁]
      exact hval (henv.get (i := 0) rfl rfl) h₂₁
    | 1, hv =>
      cases hv
      show ValRep L D s₂.m (s₂.m rB) v₂
      rw [r₂, hslotc o₂ fun x hx ↦ k₁ x (hreg x hx).1 (hreg x hx).2.1]
      exact hval (henv.get (i := 1) rfl rfl) h₂₁
    | j + 2, hv => simp at hv
  | o₁ :: o₂ :: o₃ :: os, v₁ :: v₂ :: v₃ :: vs, _, hc, henv, hslot =>
    have hc' := hc.left
    obtain ⟨s₁, st₁, pc₁, k₁, r₁, c₁, i₁, u₁⟩ := fetch_one (R := rA) hc'.left hinv hfp hfp'
      (fun off h ↦ hslot off (by simp [h])) ha
    have hinv₁ : Inv L D s₁ Hmax :=
      hinv.of_regs fun x hx ↦ k₁ x (hkeep x hx).1 (hkeep x hx).2.1
    obtain ⟨s₂, st₂, pc₂, k₂, r₂, c₂, i₂, u₂⟩ := fetch_one (R := rB) (s := s₁)
      (by rw [pc₁]; exact hc'.right) hinv₁ (by rw [k₁ _ (by decide) (by decide), hfp]) hfp'
      (fun off h ↦ hslot off (by simp [h])) ha
    have hinv₂ : Inv L D s₂ Hmax :=
      hinv₁.of_regs fun x hx ↦ k₂ x (hkeep x hx).1 (hkeep x hx).2.2.1
    obtain ⟨s₃, st₃, pc₃, k₃, r₃, c₃, i₃, u₃⟩ := fetch_one (R := rG) (s := s₂)
      (by have := hc.right; rw [List.length_append] at this; rw [pc₂, pc₁, Nat.add_assoc]
          exact this) hinv₂
      (by rw [k₂ _ (by decide) (by decide), k₁ _ (by decide) (by decide), hfp]) hfp'
      (fun off h ↦ hslot off (by simp [h])) ha
    refine ⟨s₃, (st₁.trans st₂).trans st₃, by rw [pc₃, pc₂, pc₁]; simp [fetchAllI]; omega,
      fun x hx ↦ ((k₃ x (hkeep x hx).1 (hkeep x hx).2.2.2).trans
        (k₂ x (hkeep x hx).1 (hkeep x hx).2.2.1)).trans
        (k₁ x (hkeep x hx).1 (hkeep x hx).2.1), ?_,
      by simp only [List.length_cons, Nat.mul_succ]; omega,
      (i₃.trans i₂).trans i₁,
      (u₃.trans u₂).trans u₁⟩
    have h₁ : ∀ x, regEnd ≤ x → s₁.m x = s.m x := fun x hx ↦ k₁ x (hreg x hx).1 (hreg x hx).2.1
    have h₂ : ∀ x, regEnd ≤ x → s₂.m x = s.m x := fun x hx ↦
      (k₂ x (hreg x hx).1 (hreg x hx).2.2.1).trans (h₁ x hx)
    have h₃ : ∀ x, regEnd ≤ x → s₃.m x = s.m x := fun x hx ↦
      (k₃ x (hreg x hx).1 (hreg x hx).2.2.2).trans (h₂ x hx)
    intro j v hj hv
    match j, hv with
    | 0, hv =>
      cases hv
      show ValRep L D s₃.m (s₃.m rA) v₁
      rw [k₃ _ (by decide) (by decide), k₂ _ (by decide) (by decide), r₁]
      exact hval (henv.get (i := 0) rfl rfl) h₃
    | 1, hv =>
      cases hv
      show ValRep L D s₃.m (s₃.m rB) v₂
      rw [k₃ _ (by decide) (by decide), r₂, hslotc o₂ h₁]
      exact hval (henv.get (i := 1) rfl rfl) h₃
    | 2, hv =>
      cases hv
      show ValRep L D s₃.m (s₃.m rG) v₃
      rw [r₃, hslotc o₃ h₂]
      exact hval (henv.get (i := 2) rfl rfl) h₃
    | j + 3, _ => omega

end Fetch

section Body

variable {Q : Program} {L : Layout} {Hmax a : ℕ} {D : ℕ → Prop} {s : State} {dest : Dest}

theorem ArgsIn.nat {vs : List MachineValue} {j x : ℕ} (h : ArgsIn L D s.m vs) (hj : j < 3)
    (hv : vs[j]? = some (.nat x)) : s.m (argReg j) = x :=
  (h j _ hj hv).nat_inv

end Body

end

end Cost.Ram
