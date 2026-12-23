module

public import ProverAsm.Bus.X64.Sort.Sort8K.RangeCuts
public import ProverAsm.Bus.X64.Sort.Sort8K.Eval

/-!
# What `sort8_stable<Range<usize>>`'s edges compute

`is_less` is `ltR`: the starts compared (`x.1 < y.1`), the carry of one compare (`lt`). A comparison's byte (`bt`)
and the back's steps (`dL`, `dR`) as numbers; from them the ghosts (`sigA`, `sigB`, `sigM1`, `sigM`) and the values
each edge writes (`runW`, `m1W`, `upW`), which `Sort8K.Range` finds in its walks. The last walk's panic leaves test
`left != left_rev + 1` (`condL`) or `right != right_rev + 1` (`condR`), over the merge cut's aliases for `left_rev`
and `right_rev`; the ends' meeting falsifies both.
-/

namespace ProverAsm.Bus.X64.Sort.Sort8K.Range

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.Coarsen (add64 sub64 eq64 ult64)

@[expose] public section

/-- `Range<usize>`'s `is_less`: the starts compared. -/
def ltR (x y : Nat × Nat) : Bool := decide (x.1 < y.1)

/-- The order `sort_unstable_by_key(|r| r.start)` sorts by. -/
def LeR (x y : Nat × Nat) : Prop := x.1 ≤ y.1

theorem ltOf : LtOf ltR LeR where
  lt_iff x y := by simp only [ltR, LeR, decide_eq_true_eq]; omega
  total x y := by simp only [LeR]; omega
  trans h1 h2 := by simp only [LeR] at *; omega

/-! ## The writes -/

/-- `c5 = is_less(unknown_right, unknown_left)`. -/
def c5 : SBool := lt (wx 0 25) (wx 0 24)

/-- `sort4_stable`'s four writes to the scratch from byte `o`. -/
def runW (o : Nat) : List (Nat × Sym) :=
  [(o, wx 0 22), (o + 8, wx 8 22), (o + 16, .ite c5 (wx 0 25) (wx 0 24)), (o + 24, .ite c5 (wx 8 25) (wx 8 24)),
    (o + 32, .ite c5 (wx 0 24) (wx 0 25)), (o + 40, .ite c5 (wx 8 24) (wx 8 25)), (o + 48, wx 0 23),
    (o + 56, wx 8 23)]

/-- The merge's first steps, to `dst[0]` and `dst[7]`. -/
def m1W : List (Nat × Sym) :=
  [(0, .ite (.not m0f) (.load 3 0 8) (wx 0 22)), (8, .ite (.not m0f) (.load 3 8 8) (wx 8 22)),
    (112, .ite m0b (.load 3 48 8) (wx 0 23)), (120, .ite m0b (.load 3 56 8) (wx 8 23))]

/-- A step from each end, to `dst` at `o` and `o'`. -/
def upW (o o' : Nat) : List (Nat × Sym) :=
  [(o, .ite mf (.load 4 0 8) (.load 3 0 8)), (o + 8, .ite mf (.load 4 8 8) (.load 3 8 8)),
    (o', .ite mb (.load 5 0 8) (.load 6 0 8)), (o' + 8, .ite mb (.load 5 8 8) (.load 6 8 8))]

/-! ## The last walk's checks -/

/-- `left != left_rev + 1`, after the last steps, `left_rev` by its alias. -/
def condL : SBool :=
  .not (.cmp .eq .W64 (.bin .add .W64 (.ptr 3 0) (sh4 (bt (.not mf))))
    (.bin .add .W64 (.lit 16) (.bin .add .W64
      (.bin .shl .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.reg .rax)) (.ite mb (.lit 1) (.lit 0))) (.lit 4))
      (.bin .add .W64 (.var 40) (.var 39)))))

/-- `right_rev + 1`, after the last steps, `right_rev` by its alias. -/
def rrS : Sym := .bin .add .W64 (.lit 16) (.bin .add .W64 (dR mb) (.bin .add .W64 (.var 38) (.var 37)))

/-- `right != right_rev + 1`'s byte. -/
def neR : Sym :=
  .bin .merge .W8 rrS (.ite (.not (.cmp .eq .W64 (.bin .add .W64 (.ptr 4 0) (sh4 (bt mf))) rrS)) (.lit 1) (.lit 0))

/-- `right != right_rev + 1`. -/
def condR : SBool := .not (.cmp .eq .W8 (.bin .and .W8 neR neR) (.lit 0))

section
variable [Kraken.Labels] {E : Env}

/-! ## Comparisons -/

/-- **A comparison of two elements' starts.** -/
theorem lt_el {a b : Sym} {r o r' o' : Nat} (ha : a.eval E = E.load r o 8) (hb : b.eval E = E.load r' o' 8) :
    (lt a b).eval E = ltR (elAt E r o) (elAt E r' o') := by
  simp only [lt, SBool.eval, ha, hb, ult64]; rfl

variable {c : SBool} {p : Bool}

theorem sh4_bt (h : c.eval E = p) : (sh4 (bt c)).eval E = BitVec.ofNat 64 (16 * p.toNat) := by
  simp only [sh4, bt, Sym.eval, h]; cases p <;> decide

theorem sh4_btn (h : c.eval E = p) : (sh4 (bt (.not c))).eval E = BitVec.ofNat 64 (16 * (!p).toNat) := by
  simp only [sh4, bt, Sym.eval, SBool.eval, h]; cases p <;> decide

theorem sh4_trunc (h : c.eval E = p) : (sh4 (.un .trunc .W32 (bt c))).eval E = BitVec.ofNat 64 (16 * p.toNat) := by
  simp only [sh4, bt, Sym.eval, h]; cases p <;> decide

theorem sh4_xor3 (h : c.eval E = p) :
    (sh4 (.bin .xor .W32 (bt c) (.lit 3))).eval E = BitVec.ofNat 64 (16 * (3 - p.toNat)) := by
  simp only [sh4, bt, Sym.eval, h]; cases p <;> decide

theorem dL_eval (h : c.eval E = p) : (dL c).eval E = 0#64 - BitVec.ofNat 64 (16 * p.toNat) := by
  simp only [dL, Sym.eval, h]; cases p <;> decide

theorem dR_eval (h : c.eval E = p) : (dR c).eval E = 0#64 - BitVec.ofNat 64 (16 * (!p).toNat) := by
  simp only [dR, Sym.eval, h]; cases p <;> decide

/-- `left_rev`'s step as the last check has it: `SBB` of a register with itself. -/
theorem dLr_eval {r : Reg64} (h : c.eval E = p) :
    (Sym.bin .shl .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg r) (.reg r)) (.ite c (.lit 1) (.lit 0))) (.lit 4)).eval E =
      0#64 - BitVec.ofNat 64 (16 * p.toNat) := by
  simp only [Sym.eval, h, sub64, BitVec.sub_self]; cases p <;> decide

/-- The tactic for a word's address: the same byte offset. -/
local macro "word" : tactic => `(tactic| (simp only [w1, wx, Sym.eval]; try exact load_congr (by omega)))

theorem c1_eval {g i0 : Nat} (hg : g = 16 * i0) : (c1 g).eval E = c1E ltR E i0 := by
  subst hg; exact lt_el (by word) (by word)

theorem c2_eval {g i0 : Nat} (hg : g = 16 * i0) : (c2 g).eval E = c2E ltR E i0 := by
  subst hg; exact lt_el (by word) (by word)

theorem c3_eval {g i0 : Nat} (hg : g = 16 * i0) : (c3 g).eval E = c3E ltR E i0 := by
  subst hg; exact lt_el (by word) (by word)

theorem c4_eval {g i0 : Nat} (hg : g = 16 * i0) : (c4 g).eval E = c4E ltR E i0 := by
  subst hg; exact lt_el (by word) (by word)

theorem c5_eval : c5.eval E = c5E ltR E := lt_el (by word) (by word)

theorem m0f_eval : m0f.eval E = Sort8K.m0f ltR E := lt_el (by word) (by word)

theorem m0b_eval : m0b.eval E = Sort8K.m0b ltR E := lt_el (by word) (by word)

theorem mf_eval : mf.eval E = mF ltR E := lt_el rfl rfl

theorem mb_eval : mb.eval E = mB ltR E := lt_el rfl rfl

/-! ## The ghosts -/

theorem sigA {g i0 : Nat} (hg : g = 16 * i0) : SigA ltR (σA g) E i0 :=
  ⟨sh4_bt (c1_eval hg), sh4_btn (c1_eval hg), sh4_trunc (c2_eval hg), sh4_xor3 (c2_eval hg)⟩

theorem sigB {g i0 : Nat} (hg : g = 16 * i0) (hA : (offV (pA g)).eval E = oA E i0)
    (hB : (offV (pB g)).eval E = oB E i0) (hC : (offV (pC g)).eval E = oC E i0)
    (hD : (offV (pD g)).eval E = oD E i0) : SigB ltR (σB g) E i0 := by
  have h3 := c3_eval (E := E) hg
  have h4 := c4_eval (E := E) hg
  refine ⟨sub_ite h3 hC hA, ?_, sub_ite h3 hA (sub_ite h4 hC hB), sub_ite h4 hD (sub_ite h3 hB hC)⟩
  have h4' : (SBool.not (c4 g)).eval E = !c4E ltR E i0 := by simp only [SBool.eval, h4]
  rw [show gOf (σB g) E 23 = (offV (pMax g)).eval E from rfl, offV, pMax, sub_ite h4' hD hB]
  cases c4E ltR E i0 <;> rfl

/-- The tactic for an offset in `v`. -/
local macro "offs" : tactic =>
  `(tactic| (simp (config := { decide := true }) only [offV, pA, pB, pC, pD, pg, at1, at1g, oA, oB, oC, oD,
    reduceIte] <;> simp only [Sym.eval, add64, sub64, BitVec.ofInt_ofNat] <;> grind))

theorem sigB0 : SigB ltR (σB 0) E 0 := sigB rfl (by offs) (by offs) (by offs) (by offs)

theorem sigB4 : SigB ltR (σB 64) E 4 := sigB rfl (by offs) (by offs) (by offs) (by offs)

theorem sigM1 : SigM1 ltR σM1 E := by
  have hf := m0f_eval (E := E)
  have hb := m0b_eval (E := E)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := decide) only [σM1, gOf_head, gOf_tail, Sym.eval, add64, sh4_bt hf, sh4_btn hf, dL_eval hb,
      dR_eval hb, BitVec.ofInt_ofNat] <;>
    cases Sort8K.m0f ltR E <;> cases Sort8K.m0b ltR E <;> simp only [Bool.toNat, Bool.not, cond] <;> grind

theorem sigM {rr lr : Sym} : SigM ltR (σMs rr lr) E := by
  have hf := mf_eval (E := E)
  have hb := mb_eval (E := E)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := decide) only [σMs, gOf_head, gOf_tail, Sym.eval, add64, sh4_bt hf, sh4_btn hf, dL_eval hb,
      dR_eval hb, nL, nR, nLR, nRR, BitVec.ofInt_ofNat] <;>
    cases mF ltR E <;> cases mB ltR E <;> simp only [Bool.toNat, Bool.not, cond] <;> grind

/-! ## The writes' values -/

/-- The tactic for a word's value, on each value of the comparison `h`. -/
local macro "val " h:term : tactic =>
  `(tactic| (intro _ E; simp only [wx, Sym.eval, SBool.eval, $h:term]; first
    | (cases Sort8K.c5E ltR E <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte] <;>
        exact load_congr (by omega))
    | (cases Sort8K.m0f ltR E <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte] <;>
        exact load_congr (by omega))
    | (cases Sort8K.m0b ltR E <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte] <;>
        exact load_congr (by omega))
    | (cases mF ltR E <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte] <;>
        exact load_congr (by omega))
    | (cases mB ltR E <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte] <;>
        exact load_congr (by omega))
    | exact load_congr (by omega)))

/-- A word's write, from `wrOk`. -/
local macro "wr " h:term : tactic => `(tactic| exact wrOk_at $h (by simp +arith [runW, m1W, upW]))

omit [Kraken.Labels] in
/-- **`sort4_stable`'s writes to the scratch.** -/
theorem run_of {S : SState} {o : Nat} (h : wrOk 3 S (runW o) = true) : CopyRun ltR S o :=
  ⟨copyW_of (v0 := wx 0 22) (v1 := wx 8 22) (by wr h) (by wr h) (by val c5_eval) (by val c5_eval),
    copyW_of (v0 := .ite c5 (wx 0 25) (wx 0 24)) (v1 := .ite c5 (wx 8 25) (wx 8 24)) (by wr h) (by wr h)
      (by val c5_eval) (by val c5_eval),
    copyW_of (v0 := .ite c5 (wx 0 24) (wx 0 25)) (v1 := .ite c5 (wx 8 24) (wx 8 25)) (by wr h) (by wr h)
      (by val c5_eval) (by val c5_eval),
    copyW_of (v0 := wx 0 23) (v1 := wx 8 23) (by wr h) (by wr h) (by val c5_eval) (by val c5_eval)⟩

omit [Kraken.Labels] in
/-- **The merge's first steps' writes.** -/
theorem m1_of {S : SState} (h : wrOk 2 S m1W = true) : CopyM1 ltR S :=
  ⟨copyW_of (v0 := .ite (.not m0f) (.load 3 0 8) (wx 0 22)) (v1 := .ite (.not m0f) (.load 3 8 8) (wx 8 22))
      (by wr h) (by wr h) (by val m0f_eval) (by val m0f_eval),
    copyW_of (v0 := .ite m0b (.load 3 48 8) (wx 0 23)) (v1 := .ite m0b (.load 3 56 8) (wx 8 23))
      (by wr h) (by wr h) (by val m0b_eval) (by val m0b_eval)⟩

omit [Kraken.Labels] in
/-- **A merge step's writes.** -/
theorem step_of {S : SState} {o o' : Nat} (h : wrOk 1 S (upW o o') = true) : UpW ltR S o ∧ DownW ltR S o' :=
  ⟨copyW_of (v0 := .ite mf (.load 4 0 8) (.load 3 0 8)) (v1 := .ite mf (.load 4 8 8) (.load 3 8 8))
      (by wr h) (by wr h) (by val mf_eval) (by val mf_eval),
    copyW_of (v0 := .ite mb (.load 5 0 8) (.load 6 0 8)) (v1 := .ite mb (.load 5 8 8) (.load 6 8 8))
      (by wr h) (by wr h) (by val mb_eval) (by val mb_eval)⟩

/-! ## The merge's aliases -/

/-- An alias of a merge cut, from `AlHyp`. -/
theorem al_of {j : Nat} {x : Sym} {r : Nat} {o : Int} (h : AlHyp (cm shape j) E)
    (hx : (cm shape j).S.aliases.lookup x = some (r, o)) : x.eval E = E.base r + BitVec.ofInt 64 o :=
  h x r o hx

/-- The tactic for the aliases of a merge cut: each side's value. -/
local macro "aliases" : tactic => `(tactic| (simp only [AlIn, List.forall_mem_cons, List.not_mem_nil,
  IsEmpty.forall_iff, implies_true, and_true] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) <;>
  simp (disch := decide) only [Sym.eval, add64, env_vars, b2_base3, cm_base2, cm_base3, cm_base4, cm_base5,
    cm_base6, σM1, σMs, gOf_head, gOf_tail, gOf_nil, BitVec.ofInt_ofNat] <;> grind)

theorem alM1 (g : Nat → BitVec 64) (d d' : MachineData) (ret ret' : BitVec 64) :
    AlIn (cm shape 1) ((cm shape 1).toCut.env (gOf σM1 ((b2 shape).toCut.env g d ret)) d' ret') := by
  rw [AlIn, show (cm shape 1).aliases = aliasesM 1 from rfl, aliasesM]
  aliases

/-- The aliases after a step, `rr` and `lr` the old `right_rev` and `left_rev`. -/
theorem alM {j : Nat} (hj : j ≠ 0) {rr lr : Sym} (g : Nat → BitVec 64) (d d' : MachineData) (ret ret' : BitVec 64)
    (hrr : rr.eval ((cm shape j).toCut.env g d ret) = g 29)
    (hlr : lr.eval ((cm shape j).toCut.env g d ret) = g 28) :
    AlIn (cm shape (j + 1))
      ((cm shape (j + 1)).toCut.env (gOf (σMs rr lr) ((cm shape j).toCut.env g d ret)) d' ret') := by
  rw [AlIn, show (cm shape (j + 1)).aliases = aliasesM (j + 1) from rfl, aliasesM]
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [Sym.eval, add64, env_vars, cm_base3, cm_base4, cm_base5, cm_base6, σMs,
        gOf_head, gOf_tail, BitVec.ofInt_ofNat, hrr, hlr] <;> grind
  · omega

theorem alM12 (g : Nat → BitVec 64) (d d' : MachineData) (ret ret' : BitVec 64)
    (h : AlHyp (cm shape 1) ((cm shape 1).toCut.env g d ret)) :
    AlIn (cm shape 2) ((cm shape 2).toCut.env (gOf σM12 ((cm shape 1).toCut.env g d ret)) d' ret') :=
  alM (j := 1) (by decide) g d d' ret ret'
    ((al_of h (x := .bin .add .W64 (.bin .add .W64 (.ptr 2 0) (.var 32)) (.lit 112)) rfl).trans
      (by simp only [cm_base6, BitVec.ofInt_ofNat]; grind))
    ((al_of h (x := .bin .add .W64 (.bin .add .W64 (.ptr 2 0) (.var 33)) (.lit 48)) rfl).trans
      (by simp only [cm_base5, BitVec.ofInt_ofNat]; grind))

theorem alM23 (g : Nat → BitVec 64) (d d' : MachineData) (ret ret' : BitVec 64)
    (h : AlHyp (cm shape 2) ((cm shape 2).toCut.env g d ret)) :
    AlIn (cm shape 3) ((cm shape 3).toCut.env (gOf σM23 ((cm shape 2).toCut.env g d ret)) d' ret') :=
  alM (j := 2) (by decide) g d d' ret ret'
    ((al_of h (x := .bin .add .W64 (.var 38) (.var 37)) rfl).trans
      (by simp only [cm_base6, BitVec.ofInt_ofNat]; grind))
    ((al_of h (x := .bin .add .W64 (.var 40) (.var 39)) rfl).trans
      (by simp only [cm_base5, BitVec.ofInt_ofNat]; grind))

/-! ## The ends' meeting -/

theorem condL_met (ha : AlHyp (cm shape 3) E) (hc : condL.eval E = true) : ¬MetE ltR E := by
  rintro ⟨h1, -⟩
  have h5 := al_of ha (x := .bin .add .W64 (.var 40) (.var 39)) rfl
  simp only [condL, SBool.eval, ↓dLr_eval mb_eval, Sym.eval, add64, eq64, sh4_btn mf_eval, BitVec.ofInt_ofNat,
    Bool.not_eq_true', beq_eq_false_iff_ne] at hc h5
  simp only [nL, nLR] at h1
  revert hc h1 h5
  cases mF ltR E <;> cases mB ltR E <;> simp only [Bool.toNat, Bool.not, cond] <;>
    grind

theorem condR_met (ha : AlHyp (cm shape 3) E) (hc : condR.eval E = true) : ¬MetE ltR E := by
  rintro ⟨-, h2⟩
  have h6 := al_of ha (x := .bin .add .W64 (.var 38) (.var 37)) rfl
  simp only [condR, neR, tst_merge, SBool.eval, Sym.eval, rrS, add64, eq64, sh4_bt mf_eval, dR_eval mb_eval,
    BitVec.ofInt_ofNat, Bool.not_eq_true', beq_eq_false_iff_ne] at hc h6
  simp only [nR, nRR] at h2
  revert hc h2 h6
  cases mF ltR E <;> cases mB ltR E <;> simp only [Bool.toNat, Bool.not, cond] <;> grind

end

end

end ProverAsm.Bus.X64.Sort.Sort8K.Range
