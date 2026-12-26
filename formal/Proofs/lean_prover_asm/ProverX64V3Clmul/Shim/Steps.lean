module

public import ProverX64V3Clmul.Shim.Loop
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts

/-!
# `leanvm_prover_prove`: the witness's drop loops, their edges

The facts at the cuts of a drop loop (`PEntry`, `PHead`, `PName`, `PInner`, `PCol`, `PCols`,
`PColsFreed`, `PDone`) and each edge of the loop, for either loop (`L1`, `L2`): a leaf at its cut's
directive, or a call of `free` of the block the leaf's address names, gives the next cut's facts.
The walks' checks are the edges' hypotheses (`Loop1`, `Loop2` give them).
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

section Facts
variable [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input) (r : Run)
  (st : Bool)

/-- At the loop's entry: the witness's elements, its buffer and the program's blocks. -/
def PEntry : (Nat → BitVec 64) → MachineData → Prop := LF C c x r st (r.elems 0 ++ r.wb ++ r.bl)

/-- At the loop's head, element `i`. -/
def PHead (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  LP C c x r st (r.elems i ++ r.wb ++ r.bl) i

/-- Past the name's `free`. -/
def PName (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  LP C c x r st (r.cols i 0 ++ r.colsB i ++ r.rest i) i

/-- At column `j`. -/
def PInner (i j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LP C c x r st (r.cols i j ++ r.colsB i ++ r.rest i) i g d ∧ ColAt r i j g

/-- Past column `j`'s `free`. -/
def PCol (i j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LP C c x r st (r.cols i (j + 1) ++ r.colsB i ++ r.rest i) i g d ∧ ColAt r i j g

/-- Past the columns. -/
def PCols (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LP C c x r st (r.colsB i ++ r.rest i) i g d ∧ g 43 = r.cv i

/-- Past the columns' buffer's `free`. -/
def PColsFreed (i : Nat) : (Nat → BitVec 64) → MachineData → Prop := LP C c x r st (r.rest i) i

/-- Past the elements. -/
def PDone : (Nat → BitVec 64) → MachineData → Prop := LF C c x r st (r.wb ++ r.bl)

end Facts

/-! ## Substitutions -/

/-- Name to the columns' loop: the columns' buffer, their count, the first column's buffer field
and address. -/
def sigNI : List (Nat × Sym) :=
  [(43, .load 6 32 8), (44, .load 6 40 8), (45, .bin .add .W64 (.load 6 32 8) (.lit 8)),
    (46, .load 6 32 8)]

/-- Name to past the columns (none). -/
def sigNC : List (Nat × Sym) := [(43, .load 6 32 8)]

/-- A column to the next. -/
def sigII : List (Nat × Sym) :=
  [(44, .bin .sub .W64 (.var 44) (.lit 1)), (45, .bin .add .W64 (.lit 24) (.var 45)),
    (46, .bin .add .W64 (.lit 24) (.var 46))]

/-- An element to the next. -/
def sigH : List (Nat × Sym) :=
  [(40, .bin .add .W64 (.var 40) (.lit 1)), (41, .bin .add .W64 (.var 41) (.lit 48))]

/-- The entry to the first element. -/
def sigE : List (Nat × Sym) := [(40, .lit 0), (41, .var 21)]

/-! ## Evaluation -/

theorem eval_cmp0 [Kraken.Labels] (env : Env) (e : Sym) :
    (SBool.cmp .eq .W64 e (.lit 0)).eval env = (e.eval env == 0#64) := by
  show (low .W64 (e.eval env) == low .W64 (BitVec.ofNat 64 0)) = _
  simp [low]

theorem eval_cmp [Kraken.Labels] (env : Env) (a b : Sym) :
    (SBool.cmp .eq .W64 a b).eval env = (a.eval env == b.eval env) := by
  show (low .W64 (a.eval env) == low .W64 (b.eval env)) = _
  simp [low]

theorem eval_add [Kraken.Labels] (env : Env) (a b : Sym) :
    (Sym.bin .add .W64 a b).eval env = a.eval env + b.eval env := by
  simp [Sym.eval, BinOp.apply]

theorem eval_sub [Kraken.Labels] (env : Env) (a b : Sym) :
    (Sym.bin .sub .W64 a b).eval env = a.eval env - b.eval env := by
  simp [Sym.eval, BinOp.apply]

theorem eval_and_self [Kraken.Labels] (env : Env) (a : Sym) :
    (Sym.bin .and .W64 a a).eval env = a.eval env := by
  simp [Sym.eval, BinOp.apply]

theorem eval_lit [Kraken.Labels] (env : Env) (n : Nat) : (Sym.lit n).eval env = BitVec.ofNat 64 n :=
  rfl

/-- Two numbers below `2 ^ 64` are equal as words exactly when they are. -/
theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this
  · intro h
    rw [h]

theorem elemA_eval [Kraken.Labels] (env : Env) : elemA.eval env = env.vars 21 + env.vars 40 * 48#64 := by
  show env.vars 21 + (env.vars 40 + env.vars 40 * 2#64) <<< shiftCount .W64 4#64 = _
  have : shiftCount .W64 4#64 = 4 := by decide
  rw [this, BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 4 = 16#64 by decide,
    BitVec.add_mul, BitVec.mul_assoc, ← BitVec.mul_add, show 16#64 + 2#64 * 16#64 = 48#64 by decide]

theorem ofNat_mul48 (i : Nat) : BitVec.ofNat 64 (48 * i) = BitVec.ofNat 64 i * 48#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem ofNat_word_ne0 {d : DataMem} {a : BitVec 64}
    (h : (BitVec.ofNat 64 (wordOf d a 8) == 0#64) = false) : wordOf d a 8 ≠ 0 := fun h0 ↦ by
  rw [(ofNat_word_eq0 d a).mpr h0] at h
  cases h

theorem ofNat_word_0 {d : DataMem} {a : BitVec 64}
    (h : (BitVec.ofNat 64 (wordOf d a 8) == 0#64) = true) : wordOf d a 8 = 0 :=
  (ofNat_word_eq0 d a).mp (by simpa using h)

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop} {r : Run}

/-- The element's alias of a cut whose region `6` is the element. -/
theorem alias_elem {B : Cut2} (h6 : B.rs[6]? = some (41, 48)) {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} {i : Nat} (h21 : g 21 = BitVec.ofNat 64 r.wptr) (h40 : g 40 = BitVec.ofNat 64 i)
    (h41 : g 41 = r.elem i) :
    elemA.eval (B.env g d ret) = (B.env g d ret).base 6 + BitVec.ofInt 64 (0 : Int) := by
  have hb : (B.env g d ret).base 6 = g 41 := by
    show (((B.regions g)[6]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, h6]
    rfl
  rw [elemA_eval, hb, h41]
  show g 21 + g 40 * 48#64 = _
  rw [h21, h40, Run.elem, ofNat_mul48]
  simp

/-- The column's alias of a cut whose region `7` is the column. -/
theorem alias_col {B : Cut2} (h7 : B.rs[7]? = some (46, 24)) {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} (h : g 45 = g 46 + 8#64) :
    (Sym.var 45).eval (B.env g d ret) = (B.env g d ret).base 7 + BitVec.ofInt 64 (8 : Int) := by
  have hb : (B.env g d ret).base 7 = g 46 := by
    show (((B.regions g)[7]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, h7]
    rfl
  rw [hb]
  exact h

/-- The blocks still to give back hold no block twice. -/
theorem Rt.nodup {todo : List HeapBlock} {dh d : DataMem} (h : Rt c todo dh d) : todo.Nodup :=
  let ⟨_, _, ht⟩ := h
  ht.1

theorem ne_of_nodup {l1 l2 : List HeapBlock} (h : (l1 ++ l2).Nodup) {a b : HeapBlock} (ha : a ∈ l1)
    (hb : b ∈ l2) : a ≠ b :=
  (List.nodup_append.mp h).2.2 a ha b hb

/-- The witness's buffer is a block of the rest. -/
theorem wblk_rest (hr : RunOk PR c x r) {i : Nat} (hi : i < r.wlen) : r.wblk ∈ r.rest i := by
  simp [Run.rest, Run.wb_eq (hr.wcap_ne hi)]

/-- Element `i`'s bytes lie in the witness's buffer. -/
theorem elem_in (hr : RunOk PR c x r) {i j : Nat} (hi : i < r.wlen) (hj : j < 48) :
    r.elem i + BitVec.ofNat 64 j = r.wblk.1 + BitVec.ofNat 64 (48 * i + j) ∧
      48 * i + j < r.wblk.2 := by
  have := hr.wcap.1
  refine ⟨by simp only [Run.elem, Run.wblk, addr_add], by simp only [Run.wblk]; omega⟩

/-- Column `j`'s bytes lie in its element's columns' buffer. -/
theorem col_in (hr : RunOk PR c x r) {i j t : Nat} (hi : i < r.wlen) (hj : j < r.nc i) (ht : t < 24) :
    r.colA i j + BitVec.ofNat 64 t = (r.cblk i).1 + BitVec.ofNat 64 (24 * j + t) ∧
      24 * j + t < (r.cblk i).2 := by
  have := hr.shape i hi
  simp only [Run.nc, Run.ef, Run.elem] at hj this
  refine ⟨by simp only [Run.colA, Run.cblk, addr_add], by simp only [Run.cblk, Run.ef, Run.elem]; omega⟩

/-- A region's base in a cut's environment. -/
theorem base_of {A : Cut2} {r j n : Nat} (h : A.rs[r]? = some (j, n)) {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} : (A.env g d ret).base r = g j := by
  show (((A.regions g)[r]?).map (·.1)).getD 0 = _
  rw [Cut.regions_get, h]
  rfl

/-- A region of a cut's environment. -/
theorem region_get {A : Cut2} {r j n : Nat} (h : A.rs[r]? = some (j, n)) {k : Nat}
    {g : Nat → BitVec 64} {d : MachineData} : (A.envAt k g d).regions[r]? = some (g j, n) := by
  show (A.regions g)[r]? = _
  rw [Cut.regions_get, h]
  rfl

/-- **The element's region is new**: a cut whose regions past the first six are the element `i`
(region `6`), in the witness's buffer, still to give back. -/
theorem fresh2_elem (he : EntryHyp c x R) (hr : RunOk PR c x r) {A B : Cut2}
    (hrs : A.rs.take 6 = baseRs) (hlab : A.labels = labsIdx) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out H A P g s (rtRel c.σ₀.own))
    (hb6 : ∀ r < 6, (B.regions g')[r]? = (A.envAt c.k g s.data).regions[r]?)
    (hlen : B.rs.length = 7) (hborn : 6 ∈ B.born) {todo : List HeapBlock} {d : MachineData}
    (hrt : Rt c todo r.dh d.dmem) (hwb : r.wblk ∈ todo) {i : Nat} (hi : i < r.wlen)
    (h6 : (B.regions g')[6]? = some (r.elem i, 48)) {p : Nat} (hp : 6 ≤ p) :
    Fresh2 c.m0 d c.Out B g' p := by
  obtain ⟨σ, hn, ht⟩ := hrt
  have := hr.wcap.1
  refine fresh2_blk he hrs hlab hA hb6 (fun r h1 h2 ↦ by rw [show r = 6 by omega]; exact hborn) hn ht
    (fun _ ↦ (r.wblk, 48 * i)) (fun r' h b n hb ↦ ?_) (fun r1 r2 _ _ h1 h2 hne ↦ by omega) hp
  have hr6 : r' = 6 := by have := regions_lt hb; omega
  subst hr6
  rw [h6, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact ⟨by decide, hwb, by simp only [Run.wblk]; omega, by simp [Run.elem, Run.wblk]⟩

/-- **The column's region is new**: a cut whose regions past the first six are the element `i`
(region `6`) and its column `j` (region `7`), still to give back. -/
theorem fresh2_col (he : EntryHyp c x R) (hr : RunOk PR c x r) {A B : Cut2}
    (hrs : A.rs.take 6 = baseRs) (hlab : A.labels = labsIdx) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out H A P g s (rtRel c.σ₀.own))
    (hb6 : ∀ r < 6, (B.regions g')[r]? = (A.envAt c.k g s.data).regions[r]?)
    (hlen : B.rs.length = 8) (hborn : 6 ∈ B.born ∧ 7 ∈ B.born) {todo : List HeapBlock}
    {d : MachineData} (hrt : Rt c todo r.dh d.dmem) {i j : Nat} (hwb : r.wblk ∈ todo)
    (hcb : r.cblk i ∈ todo) (hne : r.wblk ≠ r.cblk i) (hi : i < r.wlen) (hj : j < r.nc i)
    (h6 : (B.regions g')[6]? = some (r.elem i, 48)) (h7 : (B.regions g')[7]? = some (r.colA i j, 24))
    {p : Nat} (hp : 6 ≤ p) : Fresh2 c.m0 d c.Out B g' p := by
  obtain ⟨σ, hn, ht⟩ := hrt
  have := hr.wcap.1
  have hsh := hr.shape i hi
  simp only [Run.nc, Run.ef, Run.elem] at hj hsh
  refine fresh2_blk he hrs hlab hA hb6 (fun r h1 h2 ↦ by
      rcases (show r = 6 ∨ r = 7 by omega) with rfl | rfl
      · exact hborn.1
      · exact hborn.2) hn ht
    (fun r' ↦ if r' = 6 then (r.wblk, 48 * i) else (r.cblk i, 24 * j)) (fun r' h b n hb ↦ ?_)
    (fun r1 r2 h1 h2 h1' h2' hne' ↦ ?_) hp
  · have hr7 : r' = 6 ∨ r' = 7 := by have := regions_lt hb; omega
    rcases hr7 with rfl | rfl
    · rw [h6, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by decide, hwb, by simp only [Run.wblk, ↓reduceIte]; omega, by simp [Run.elem, Run.wblk]⟩
    · rw [h7, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine ⟨by decide, by simpa using hcb, ?_, by simp [Run.colA, Run.cblk]⟩
      simp only [Run.cblk, Run.ef, Run.elem, show (7 = 6) = False by decide, ↓reduceIte]
      omega
  · rcases (show r1 = 6 ∨ r1 = 7 by omega) with rfl | rfl <;>
      rcases (show r2 = 6 ∨ r2 = 7 by omega) with rfl | rfl
    · exact absurd rfl hne'
    · exact hne
    · exact hne.symm
    · exact absurd rfl hne'

/-- A byte of a region in a block still to give back is in that block. -/
theorem inRange_blk {todo : List HeapBlock} {dh d : DataMem} (h : Rt c todo dh d) {b : HeapBlock}
    (hb : b ∈ todo) {o : Nat} (ho : o < b.2) : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 o) :=
  inRange_of (h.noWrap hb) ho

end

end

end ProverX64V3Clmul.Shim
