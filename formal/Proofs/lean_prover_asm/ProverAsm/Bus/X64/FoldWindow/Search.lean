module

public import ProverAsm.Bus.X64.FoldWindow.Step
public import ProverAsm.Bus.X64.Products.Closure.KitCovered
public import ProverAsm.Model.Gkr.Products.Runs
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.FoldWindow.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldScalarClosure2

/-!
# `fold_scalar`'s window: the runs' search

`runs` skips the runs of `identity` that end at or before the base (`partition_point`), which the
code inlines as a binary search over `(lo, size)` (`Products.Closure.KitCovered`) on the runs' ends:
from `c0` (the runs' buffer and count loaded: ghosts 112 and 113) to the step `s3` (more than one
run left), the last step `s4` (one), and `j5`, the search done with R11 (ghost 29) the count of the
runs skipped.

The search runs over the ends: `endsL identity`, each run `(s, e)` as `(e, e + 1)`, sorted when
`identity` is (`sorted_endsL`), so that `KitCovered`'s `pp` counts the runs that end at or before
the base (`pp_endsL`).
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Closure (pp BsInv bs_init bs_step bs_final)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 and64 shr1 shl4 eq64 ult64 shl4_toNat)
open ProverX64V3Clmul.Bus.FoldScalarClosure2 (code)

set_option Elab.async false

@[expose] public section

sym_walk wC0 := run code jt cuts c0.i c0.S

sym_walk wS3 := run code jt cuts s3.i s3.S

sym_walk wS4 := run code jt cuts s4.i s4.S

/-! ## The runs' ends -/

/-- The runs by their ends: `(s, e)` as `(e, e + 1)`. -/
def endsL (identity : List (Nat × Nat)) : List (Nat × Nat) := identity.map fun r => (r.2, r.2 + 1)

theorem sorted_endsL {identity : List (Nat × Nat)} (hs : Sorted identity) : Sorted (endsL identity) := by
  refine ⟨List.pairwise_map.mpr (hs.1.imp_of_mem fun {a b} ha hb h => ?_), fun r hr => ?_⟩
  · have := hs.2 b hb; simp only; omega
  · obtain ⟨r', -, rfl⟩ := List.mem_map.mp hr; simp

/-- `pp` of the ends: the runs that end at or before `s`. -/
theorem pp_endsL (identity : List (Nat × Nat)) (s : Nat) :
    pp (endsL identity) s = (identity.takeWhile fun r => decide (r.2 ≤ s)).length := by
  unfold pp endsL
  rw [List.takeWhile_map, List.length_map]
  rfl

theorem endsL_getD {identity : List (Nat × Nat)} {j : Nat} (hj : j < identity.length) :
    ((endsL identity).getD j (0, 0)).1 = identity[j].2 := by
  simp [endsL, List.getD_eq_getElem?_getD, hj]

/-! ## The edges' values -/

/-- The runs' `Vec`'s words: its buffer, its length. -/
def ptrL : Sym := .load 7 8 8
def lenL : Sym := .load 7 16 8

/-- A step's new size (ghost 30). -/
def szT : Sym := .bin .sub .W64 (.var 30) (.bin .shr .W64 (.var 30) (.lit 1))

/-- The end of the run the step reads. -/
def endL : Sym := .load 10 8 8

/-- A step's new low end (ghost 29): kept when the run read ends past the base. -/
def r11T : Sym := .ite (.and (.not (.cmp .ult .W64 endL (.var 4))) (.not (.cmp .eq .W64 endL (.var 4))))
  (.var 29) (.bin .add .W64 (.bin .shr .W64 (.var 30) (.lit 1)) (.var 29))

/-- The last step's result: the low end, plus one when its run ends at or before the base. -/
def fT : Sym := .bin .sub .W64 (.bin .sub .W64 (.var 29) (.lit 18446744073709551615))
  (.ite (.cmp .ult .W64 (.var 4) endL) (.lit 1) (.lit 0))

def σJ0 : List (Nat × Sym) := [(112, ptrL), (113, lenL), (29, lenL)]
def σS40 : List (Nat × Sym) := [(112, ptrL), (113, lenL), (29, .lit 0), (31, loT ptrL (.lit 0))]
def σS30 : List (Nat × Sym) := [(112, ptrL), (113, lenL), (29, .lit 0), (30, lenL), (31, midT ptrL lenL (.lit 0))]
def σS3 : List (Nat × Sym) := [(29, r11T), (30, szT), (31, midT (.var 112) szT r11T)]
def σS4 : List (Nat × Sym) := [(29, r11T), (31, loT (.var 112) r11T)]
def σJ5 : List (Nat × Sym) := [(29, fT)]

/-- The kinds of the search's regions: `rs0`'s and a run. -/
def ksR : List Kd := ks0 ++ [.obj]

theorem s3_kinds : kindsOk s3 ksR 10 = true := by decide +kernel

theorem s4_kinds : kindsOk s4 ksR 10 = true := by decide +kernel

/-! ## Arithmetic -/

theorem shr1_toNat (x : BitVec 64) : (x >>> 1).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem szT_toNat (x : BitVec 64) : (x - x >>> 1).toNat = x.toNat - x.toNat / 2 := by
  have h : x >>> 1 ≤ x := by
    rw [BitVec.le_def, shr1_toNat]; omega
  rw [BitVec.toNat_sub_of_le h, shr1_toNat]

theorem add_toNat {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) : (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

/-- The run `j` of the runs at `p`, as the code addresses it. -/
theorem run_at (p x : BitVec 64) : p + x <<< 4 = p + BitVec.ofNat 64 (16 * x.toNat) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  congr 1
  omega

/-- The comparison that keeps the low end: the run's end past the base. -/
theorem keep_iff (e s : BitVec 64) :
    (!decide (e.toNat < s.toNat) && !(e == s)) = decide (s.toNat < e.toNat) := by
  by_cases h : s.toNat < e.toNat
  · have : e ≠ s := fun h' => by rw [h'] at h; omega
    simp [h, this, Nat.not_lt.mpr h.le]
  · have : e.toNat < s.toNat ∨ e = s := by
      rcases Nat.lt_or_ge e.toNat s.toNat with h' | h'
      · exact .inl h'
      · exact .inr (BitVec.eq_of_toNat_eq (by omega))
    rcases this with h' | rfl
    · simp [h, h']
    · simp

/-- `midT`'s value: run `y + z / 2` of the runs at `p`. -/
theorem midT_val (p z y : BitVec 64) (h : 16 * (y.toNat + z.toNat / 2) < 2 ^ 64) :
    BinOp.apply .add .W64 p (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BinOp.apply .shr .W64 z
      (BitVec.ofNat 64 1)) y) (BitVec.ofNat 64 4)) = p + BitVec.ofNat 64 (16 * (y.toNat + z.toNat / 2)) := by
  rw [add64, shl4, add64, shr1, run_at, add_toNat (by rw [shr1_toNat]; omega), shr1_toNat, Nat.add_comm]

/-- `loT`'s value: run `y` of the runs at `p`. -/
theorem loT_val (p y : BitVec 64) :
    BinOp.apply .add .W64 p (BinOp.apply .shl .W64 y (BitVec.ofNat 64 4)) = p + BitVec.ofNat 64 (16 * y.toNat) := by
  rw [add64, shl4, run_at]

theorem midT_eval [Kraken.Labels] {env : Env} (P Z Y : Sym)
    (h : 16 * ((Y.eval env).toNat + (Z.eval env).toNat / 2) < 2 ^ 64) :
    (midT P Z Y).eval env = P.eval env + BitVec.ofNat 64 (16 * ((Y.eval env).toNat + (Z.eval env).toNat / 2)) :=
  midT_val _ _ _ h

theorem loT_eval [Kraken.Labels] {env : Env} (P Y : Sym) :
    (loT P Y).eval env = P.eval env + BitVec.ofNat 64 (16 * (Y.eval env).toNat) :=
  loT_val _ _

/-- A step's new size. -/
theorem szT_eval [Kraken.Labels] {env : Env} : (szT.eval env).toNat = (env.vars 30).toNat - (env.vars 30).toNat / 2 := by
  show (BinOp.apply .sub .W64 _ (BinOp.apply .shr .W64 _ (BitVec.ofNat 64 1))).toNat = _
  rw [sub64, shr1, szT_toNat]; rfl

/-- A step's test: more than one run left after it. -/
theorem step_cond [Kraken.Labels] {env : Env} :
    SBool.eval env (.and (.not (.cmp .ult .W64 szT (.lit 1))) (.not (.cmp .eq .W64 szT (.lit 1)))) =
      decide (1 < (env.vars 30).toNat - (env.vars 30).toNat / 2) := by
  show (!CmpOp.apply .ult .W64 (szT.eval env) (BitVec.ofNat 64 1) &&
    !CmpOp.apply .eq .W64 (szT.eval env) (BitVec.ofNat 64 1)) = _
  rw [ult64, eq64, keep_iff, szT_eval]
  rfl

/-- A step's new low end: kept when the run read ends past the base. -/
theorem r11T_eval [Kraken.Labels] {env : Env} {e : Nat} (he : env.load 10 8 8 = BitVec.ofNat 64 e)
    (he64 : e < 2 ^ 64) (hno : (env.vars 30).toNat / 2 + (env.vars 29).toNat < 2 ^ 64) :
    (r11T.eval env).toNat = if (env.vars 4).toNat < e then (env.vars 29).toNat
      else (env.vars 29).toNat + (env.vars 30).toNat / 2 := by
  show (if (!CmpOp.apply .ult .W64 (env.load 10 8 8) (env.vars 4) && !CmpOp.apply .eq .W64 (env.load 10 8 8)
    (env.vars 4)) = true then env.vars 29 else BinOp.apply .add .W64 (BinOp.apply .shr .W64 (env.vars 30)
      (BitVec.ofNat 64 1)) (env.vars 29)).toNat = _
  rw [ult64, eq64, keep_iff, he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he64]
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    rw [add64, shr1, add_toNat (by rw [shr1_toNat]; omega), shr1_toNat, Nat.add_comm]

/-- The last step: the low end, plus one when its run ends at or before the base. -/
theorem fT_eval [Kraken.Labels] {env : Env} {e : Nat} (he : env.load 10 8 8 = BitVec.ofNat 64 e)
    (he64 : e < 2 ^ 64) (hno : (env.vars 29).toNat + 1 < 2 ^ 64) :
    (fT.eval env).toNat = (env.vars 29).toNat + if e ≤ (env.vars 4).toNat then 1 else 0 := by
  show (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (env.vars 29) (BitVec.ofNat 64 18446744073709551615))
    (if CmpOp.apply .ult .W64 (env.vars 4) (env.load 10 8 8) = true then BitVec.ofNat 64 1 else
      BitVec.ofNat 64 0)).toNat = _
  have h1 : env.vars 29 - BitVec.ofNat 64 18446744073709551615 = env.vars 29 + 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [sub64, sub64, h1, ult64, he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he64]
  have h2 : (env.vars 29 + 1#64).toNat = (env.vars 29).toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  by_cases h : (env.vars 4).toNat < e
  · simp only [decide_eq_true h, ite_true, show ¬e ≤ (env.vars 4).toNat by omega, ite_false]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h2]; simp),
      h2]; simp
  · simp only [show decide ((env.vars 4).toNat < e) = false by simpa using h, show e ≤ (env.vars 4).toNat by omega,
      ite_true]
    simp [h2]

section
variable [Host] {k S n : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat}
  {m0 : MachineData}

/-! ## The runs in memory -/

omit [Host] in
/-- The runs' object. -/
theorem runs_obj : (pA m0, 16 * identity.length) ∈ objs m0 identity values := by simp [objs]

/-- The runs do not wrap. -/
theorem runs_nw (hI : Inp S identity values r base n m0) : (pA m0).toNat + 16 * identity.length ≤ 2 ^ 64 := by
  have := (hI.obj _ runs_obj).1
  unfold NoWrap at this
  exact this

/-- A word loaded from a cut's region inside an object is the entry's. -/
theorem load_obj (hI : Inp S identity values r base n m0) {d : MachineData} (hM : Mem S n m0 d) {env : Env}
    (h0 : env.mem0 = d.dmem) {o : BitVec 64 × Nat} (ho : o ∈ objs m0 identity values) {rr o' t : Nat}
    (ht : t + 8 ≤ o.2) (hb : env.base rr + BitVec.ofNat 64 o' = off o.1 t) :
    env.load rr o' 8 = word m0.dmem (off o.1 t) := by
  obtain ⟨-, hmo, -⟩ := hI.obj o ho
  have hm : Mapped env.mem0 (env.base rr + BitVec.ofNat 64 o') 8 := by
    rw [hb, h0]; intro i hi
    rw [off, addr_add, obj_get hI hM ho (by omega), off]
    exact hmo _ (by omega)
  rw [load_word hm, h0, hb]
  exact obj_word hI hM ho ht

/-- The runs' `Vec`'s words, loaded from region 7 of a cut whose ghost 23 is `cA`. -/
theorem vec_loads (hI : Inp S identity values r base n m0) {d : MachineData} (hM : Mem S n m0 d)
    {env : Env} (h0 : env.mem0 = d.dmem) (h7 : env.base 7 = cA m0) :
    env.load 7 8 8 = pA m0 ∧ env.load 7 16 8 = BitVec.ofNat 64 identity.length := by
  have ho : (cA m0, 24) ∈ objs m0 identity values := by simp [objs]
  obtain ⟨cap, -, h8, h16, -⟩ := hI.runsV
  refine ⟨?_, ?_⟩
  · rw [load_obj hI hM h0 ho (t := 8) (by simp) (by rw [h7]), word_of_usizeAt h8, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  · rw [load_obj hI hM h0 ho (t := 16) (by simp) (by rw [h7]), word_of_usizeAt h16]

/-- Run `j`'s end, loaded from region 10 of a cut whose ghost there is run `j`'s address. -/
theorem end_load (hI : Inp S identity values r base n m0) {d : MachineData} (hM : Mem S n m0 d)
    {env : Env} (h0 : env.mem0 = d.dmem) {j : Nat} (hj : j < identity.length)
    (h10 : env.base 10 = pA m0 + BitVec.ofNat 64 (16 * j)) :
    env.load 10 8 8 = BitVec.ofNat 64 identity[j].2 := by
  rw [load_obj hI hM h0 runs_obj (t := 16 * j + 8) (by simp only; omega)
    (by rw [h10, addr_add]), word_of_usizeAt ((hI.runs.2 j hj).2)]

theorem end_lt (hI : Inp S identity values r base n m0) {j : Nat} (hj : j < identity.length) :
    identity[j].2 < 2 ^ 64 := (hI.runs.2 j hj).2.1

/-- A run's address: an object's kind. -/
theorem run_inK (hI : Inp S identity values r base n m0) {j : Nat} (hj : j < identity.length) :
    InK S n m0 identity values .obj (pA m0 + BitVec.ofNat 64 (16 * j)) 16 := by
  have := runs_nw hI
  refine ⟨_, runs_obj, ?_, ?_⟩ <;> rw [toNat_add_ofNat _ _ (by omega)] <;> simp only <;> omega

/-! ## The search's facts -/

/-- The runs' buffer and count at ghosts 112 and 113. -/
def SrchB (identity : List (Nat × Nat)) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 112 = pA m0 ∧ (g 113).toNat = identity.length

/-- At a step: the invariant at the low end and size (ghosts 29, 30), more than one run left; the
run read at ghost 31. -/
def Q3 (identity : List (Nat × Nat)) (base : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (_ : MachineData) :
    Prop :=
  SrchB identity m0 g ∧ BsInv (endsL identity) base (g 29).toNat (g 30).toNat ∧ 1 < (g 30).toNat ∧
    g 31 = pA m0 + BitVec.ofNat 64 (16 * ((g 29).toNat + (g 30).toNat / 2))

/-- At the last step: one run left, read at ghost 31. -/
def Q4 (identity : List (Nat × Nat)) (base : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (_ : MachineData) :
    Prop :=
  SrchB identity m0 g ∧ BsInv (endsL identity) base (g 29).toNat 1 ∧
    g 31 = pA m0 + BitVec.ofNat 64 (16 * (g 29).toNat)

/-- The search done: ghost 29 counts the runs that end at or before the base. -/
def Q5 (identity : List (Nat × Nat)) (base : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (_ : MachineData) :
    Prop :=
  SrchB identity m0 g ∧ (g 29).toNat = (identity.takeWhile fun r => decide (r.2 ≤ base)).length

/-- The run read, its alias. -/
theorem run_alias {B : Cut2} (hB : B.rs = rs0 ++ [(31, 16)]) {X : Sym} {g : Nat → BitVec 64} {d : MachineData}
    (hX : X.eval (B.envAt k g d) = g 31) (h27 : g 27 = g 17 - BitVec.ofNat 64 8)
    (hal : B.aliases = al0 ++ [(X, 10, 0)]) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hc : B.rs.take rs0.length = rs0 := by rw [hB]; simp
  rw [hal]
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact al0_ok hc h27 q hq
  · simp only [List.mem_singleton] at hq
    subst hq
    show X.eval _ = (B.envAt k g d).base 10 + BitVec.ofInt 64 0
    rw [base_rs (rs := rs0 ++ [(31, 16)]) (by rw [hB]; simp) (by decide), hX]
    simp
    rfl

/-- The search's new regions: `rs0`'s, and run `j`. -/
theorem fresh_run (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) {B : Cut2}
    (hB : B.rs = rs0 ++ [(31, 16)]) (hkd : kindsOk B ksR 10 = true) {g : Nat → BitVec 64} {d : MachineData}
    (hk : Kept m0.dmem d.dmem) (hf : Fixed m0 440 g)
    (hlb : ∀ j < 5, g (18 + j) = lab (labs.getD j default).1) (h23 : g 23 = cA m0) (h24 : g 24 = fA m0)
    (h27 : g 27 = g 17 - BitVec.ofNat 64 8) {j : Nat} (hj : j < identity.length)
    (h31 : g 31 = pA m0 + BitVec.ofNat 64 (16 * j)) : Fresh2 m0 d (Out S n m0) B g 10 := by
  have hc : B.rs.take rs0.length = rs0 := by rw [hB]; simp
  refine fresh_by hI (by omega) hk ksR hkd fun q b len h => ?_
  have hq : q < 11 := by
    rw [Cut.regions_get, hB] at h
    by_contra hc'; rw [List.getElem?_eq_none (by simp [rs0]; omega)] at h; cases h
  rcases Nat.lt_or_ge q 10 with hq' | hq'
  · have := rs0_inK (k := 0) (d := d) hI hS hc hf hlb h23 h24 h27 q (by simp [rs0]; omega) b len h
    rwa [show ksR.getD q .frm = ks0.getD q .frm by
      simp only [ksR, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [ks0]; omega : q < ks0.length)]]
  · have hq10 : q = 10 := by omega
    subst hq10
    rw [Cut.regions_get, hB] at h
    simp only [rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h31]
    exact ⟨run_inK hI hj, by decide⟩

/-- The search's facts carried from a ghost kept: the runs' buffer and count. -/
theorem srchB_keep {g : Nat → BitVec 64} (hB : SrchB identity m0 g) {σ : List (Nat × Sym)} {env : Env}
    (hv : env.vars = g) (h : σ.lookup 112 = none ∧ σ.lookup 113 = none) : SrchB identity m0 (gOf σ env) := by
  rw [SrchB, gOf_keep h.1, gOf_keep h.2, hv]; exact hB

/-- The base, ghost 4. -/
theorem g4_base (hI : Inp S identity values r base n m0) {g : Nat → BitVec 64} (hf : Fixed m0 440 g) :
    (g 4).toNat = base := by
  rw [show (4 : Nat) = Reg64.rsi.idx from rfl, hf.regs, hI.rsi]

theorem len_lt (hI : Inp S identity values r base n m0) : 16 * identity.length ≤ 2 ^ 64 := by
  have := runs_nw hI; omega

theorem ofNat_len (hI : Inp S identity values r base n m0) :
    (BitVec.ofNat 64 identity.length).toNat = identity.length := by
  have := len_lt hI; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **From the runs' `Vec` to the search**: done at once with no run, the last step with one, a step
with more. -/
theorem c0_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH c0 (fun g d => Bs S n m0 g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 440 (Out S n m0) NoH j5 (fun g d => Bs S n m0 g d ∧ Q5 identity base m0 g d) g' st' ∨
      At2 k m0 440 (Out S n m0) NoH s4 (fun g d => Bs S n m0 g d ∧ Q4 identity base m0 g d) g' st' ∨
      At2 k m0 440 (Out S n m0) NoH s3 (fun g d => Bs S n m0 g d ∧ Q3 identity base m0 g d) g' st') st := by
  have hB := hA.p.1
  have h7 : (c0.envAt k g st.data).base 7 = cA m0 := by
    rw [base_rs (rs := rs0) rfl (by decide)]; exact hB.c
  obtain ⟨eP, eL⟩ := vec_loads hI hB.mem (env := c0.envAt k g st.data) rfl h7
  have hl := len_lt hI
  have hL := ofNat_len hI
  have hlen : ∀ v, v < 2 ^ 64 → (BitVec.ofNat 64 identity.length == BitVec.ofNat 64 v) = true →
      identity.length = v := fun v hv h => by
    have := congrArg BitVec.toNat (beq_iff_eq.mp h)
    rwa [hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wC0 ⟨trivial, trivial, trivial, trivial⟩ ?_
  have hk : ∀ {st' : MachineState} {Sy : SState}, Match (c0.envAt k g st.data) Sy st'.data →
      Kept m0.dmem st'.data.dmem := fun hm => hA.kept.trans (hm.kept_ro hA.wf)
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no run: the search done
    have h0 : identity.length = 0 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, and64, eq64, eL] at this
      exact hlen 0 (by decide) this
    have hok : edgeOk2 σJ0 c0 j5 10 wC0.S0 [(0, 0, 440)] = true := by decide +kernel
    have hkp : [18, 19, 20, 21, 22, 23, 24, 27].all (fun j => σJ0.lookup j == none) = true := by decide +kernel
    have h18 := edgeOk2_low hok
    obtain ⟨-, -, -, h27⟩ := hB.keep (σ := σJ0) (env := c0.envAt k g st.data) rfl h18 hkp
    refine .done _ ⟨_, .inl (fstep hI hS hA rfl rfl rfl rfl hm hpc (A := c0) (B := j5) (Q' := Q5 identity base m0) (σ := σJ0) (p := 10) (lim := [(0, 0, 440)]) hok hkp (fun a h => .inl h)
      (fresh2_none (by decide)) (fun _ => al0_ok rfl h27) (fun q hq => by cases hq) ⟨⟨?_, ?_⟩, ?_⟩)⟩
    · rw [gOf_lookup (T := ptrL) rfl]; exact eP
    · rw [gOf_lookup (T := lenL) rfl]; show ((c0.envAt k g st.data).load 7 16 8).toNat = _; rw [eL, hL]
    · rw [gOf_lookup (T := lenL) rfl]; show ((c0.envAt k g st.data).load 7 16 8).toNat = _
      rw [eL, hL, h0, List.length_eq_zero_iff.mp h0]; rfl
  · -- one run: the last step
    have h1 : identity.length = 1 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, eq64, eL] at this
      exact hlen 1 (by decide) this
    have hok : edgeOk2 σS40 c0 s4 10 wC0.S1 [(0, 0, 440)] = true := by decide +kernel
    have hkp : [18, 19, 20, 21, 22, 23, 24, 27].all (fun j => σS40.lookup j == none) = true := by decide +kernel
    have h18 := edgeOk2_low hok
    obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σS40) (env := c0.envAt k g st.data) rfl h18 hkp
    have h31 : gOf σS40 (c0.envAt k g st.data) 31 = pA m0 + BitVec.ofNat 64 (16 * 0) := by
      rw [gOf_lookup (T := loT ptrL (.lit 0)) rfl, loT_eval]
      show (c0.envAt k g st.data).load 7 8 8 + _ = _
      rw [eP]; rfl
    refine .done _ ⟨_, .inr (.inl (fstep hI hS hA rfl rfl rfl rfl hm hpc (A := c0) (B := s4) (Q' := Q4 identity base m0) (σ := σS40) (p := 10) (lim := [(0, 0, 440)]) hok hkp (fun a h => .inl h)
      (fresh_run hI hS rfl s4_kinds (hk hm) (fixed_gOf hA.fixed rfl h18) hlb h23 h24 h27 (by omega) h31)
      (fun _ => run_alias rfl rfl h27 rfl) (fun q hq => by cases hq) ⟨⟨?_, ?_⟩, ?_, ?_⟩))⟩
    · rw [gOf_lookup (T := ptrL) rfl]; exact eP
    · rw [gOf_lookup (T := lenL) rfl]; show ((c0.envAt k g st.data).load 7 16 8).toNat = _; rw [eL, hL]
    · rw [show (gOf σS40 (c0.envAt k g st.data) 29).toNat = 0 from rfl]
      have := bs_init (l := endsL identity) base (by simp [endsL, h1])
      simpa [endsL, h1] using this
    · rw [h31, show (gOf σS40 (c0.envAt k g st.data) 29).toNat = 0 from rfl]
  · -- more runs: a step
    have h2 : 2 ≤ identity.length := by
      have c1 := hc.1
      have c2 := hc.2.1
      simp only [SBool.eval, Sym.eval, eq64, and64, eL] at c1 c2
      have n1 : identity.length ≠ 1 := fun h => by
        rw [h] at c1; exact absurd c1 (by decide)
      have n0 : identity.length ≠ 0 := fun h => by
        rw [h] at c2; exact absurd c2 (by decide)
      omega
    have hok : edgeOk2 σS30 c0 s3 10 wC0.S2 [(0, 0, 440)] = true := by decide +kernel
    have hkp : [18, 19, 20, 21, 22, 23, 24, 27].all (fun j => σS30.lookup j == none) = true := by decide +kernel
    have h18 := edgeOk2_low hok
    obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σS30) (env := c0.envAt k g st.data) rfl h18 hkp
    have e29 : (gOf σS30 (c0.envAt k g st.data) 29).toNat = 0 := rfl
    have e30 : (gOf σS30 (c0.envAt k g st.data) 30).toNat = identity.length := by
      rw [gOf_lookup (T := lenL) rfl]; show ((c0.envAt k g st.data).load 7 16 8).toNat = _; rw [eL, hL]
    have h31 : gOf σS30 (c0.envAt k g st.data) 31 = pA m0 + BitVec.ofNat 64 (16 * (0 + identity.length / 2)) := by
      rw [gOf_lookup (T := midT ptrL lenL (.lit 0)) rfl, midT_eval]
      · show (c0.envAt k g st.data).load 7 8 8 + BitVec.ofNat 64 (16 * ((BitVec.ofNat 64 0).toNat +
          ((c0.envAt k g st.data).load 7 16 8).toNat / 2)) = _
        rw [eP, eL, hL]; rfl
      · show 16 * ((BitVec.ofNat 64 0).toNat + ((c0.envAt k g st.data).load 7 16 8).toNat / 2) < _
        rw [eL, hL]; simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega
    refine .done _ ⟨_, .inr (.inr (fstep hI hS hA rfl rfl rfl rfl hm hpc (A := c0) (B := s3) (Q' := Q3 identity base m0) (σ := σS30) (p := 10) (lim := [(0, 0, 440)]) hok hkp (fun a h => .inl h)
      (fresh_run hI hS rfl s3_kinds (hk hm) (fixed_gOf hA.fixed rfl h18) hlb h23 h24 h27 (by omega) h31)
      (fun _ => run_alias rfl rfl h27 rfl) (fun q hq => by cases hq) ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩))⟩
    · rw [gOf_lookup (T := ptrL) rfl]; exact eP
    · rw [gOf_lookup (T := lenL) rfl]; show ((c0.envAt k g st.data).load 7 16 8).toNat = _; rw [eL, hL]
    · rw [e29, e30]
      have := bs_init (l := endsL identity) base (by simp [endsL]; omega)
      simpa [endsL] using this
    · rw [e30]; omega
    · rw [h31, e29, e30]

/-- **A step of the search**: another step, its size smaller, or the last step. -/
theorem s3_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH s3 (fun g d => Bs S n m0 g d ∧ Q3 identity base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      (At2 k m0 440 (Out S n m0) NoH s3 (fun g d => Bs S n m0 g d ∧ Q3 identity base m0 g d) g' st' ∧
        (g' 30).toNat < (g 30).toNat) ∨
      At2 k m0 440 (Out S n m0) NoH s4 (fun g d => Bs S n m0 g d ∧ Q4 identity base m0 g d) g' st') st := by
  obtain ⟨hB, ⟨h112, h113⟩, hinv, hsz, h31⟩ := hA.p
  have hs := sorted_endsL hI.sorted
  obtain ⟨hmid, hinv'⟩ := bs_step hs hinv hsz
  have hml : (g 29).toNat + (g 30).toNat / 2 < identity.length := by simpa [endsL] using hmid
  have hl := len_lt hI
  have h4 := g4_base hI hA.fixed
  have h10 : (s3.envAt k g st.data).base 10 = pA m0 + BitVec.ofNat 64 (16 * ((g 29).toNat + (g 30).toNat / 2)) := by
    rw [base_rs (rs := s3.rs) rfl (by decide)]; exact h31
  have hE := end_load hI hB.mem (env := s3.envAt k g st.data) rfl hml h10
  have he64 := end_lt hI hml
  have hr11 := r11T_eval (env := s3.envAt k g st.data) hE he64
    (by show (g 30).toNat / 2 + (g 29).toNat < 2 ^ 64; omega)
  simp only [show ∀ j, (s3.envAt k g st.data).vars j = g j from fun _ => rfl, h4] at hr11
  rw [endsL_getD hml] at hinv'
  have hk : ∀ {st' : MachineState} {Sy : SState}, Match (s3.envAt k g st.data) Sy st'.data →
      Kept m0.dmem st'.data.dmem := fun hm => hA.kept.trans (hm.kept_ro hA.wf)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wS3 ⟨trivial, trivial, trivial⟩ ?_
  have e30 : (gOf σS3 (s3.envAt k g st.data) 30).toNat = (g 30).toNat - (g 30).toNat / 2 := by
    rw [gOf_lookup (T := szT) rfl, szT_eval]; rfl
  have e29 : (gOf σS3 (s3.envAt k g st.data) 29).toNat = if base < identity[(g 29).toNat + (g 30).toNat / 2].2 then
      (g 29).toNat else (g 29).toNat + (g 30).toNat / 2 := by
    rw [gOf_lookup (T := r11T) rfl, hr11]
  rw [← e29, ← e30] at hinv'
  have hlo : (gOf σS3 (s3.envAt k g st.data) 29).toNat + (gOf σS3 (s3.envAt k g st.data) 30).toNat ≤
      identity.length := by simpa [endsL] using hinv'.2.1
  have g112 : gOf σS3 (s3.envAt k g st.data) 112 = pA m0 := by rw [gOf_keep rfl]; exact h112
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- more than one run left
    have hsz' : 1 < (gOf σS3 (s3.envAt k g st.data) 30).toNat := by
      rw [e30]; exact of_decide_eq_true ((step_cond (env := s3.envAt k g st.data)).symm.trans hc.1)
    have hok : edgeOk2 σS3 s3 s3 10 wS3.S0 [(0, 0, 440)] = true := by decide +kernel
    have hkp : [18, 19, 20, 21, 22, 23, 24, 27].all (fun j => σS3.lookup j == none) = true := by decide +kernel
    have h18 := edgeOk2_low hok
    obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σS3) (env := s3.envAt k g st.data) rfl h18 hkp
    have h31' : gOf σS3 (s3.envAt k g st.data) 31 = pA m0 + BitVec.ofNat 64 (16 *
        ((gOf σS3 (s3.envAt k g st.data) 29).toNat + (gOf σS3 (s3.envAt k g st.data) 30).toNat / 2)) := by
      rw [gOf_lookup (T := midT (.var 112) szT r11T) rfl, midT_eval _ _ _ (by
        show 16 * ((gOf σS3 (s3.envAt k g st.data) 29).toNat + (gOf σS3 (s3.envAt k g st.data) 30).toNat / 2) < _
        omega)]
      show g 112 + _ = _
      rw [h112]; rfl
    refine .done _ ⟨_, .inl ⟨fstep hI hS hA rfl rfl rfl rfl hm hpc (A := s3) (B := s3) (Q' := Q3 identity base m0) (σ := σS3) (p := 10) (lim := [(0, 0, 440)]) hok hkp (fun a h => .inl h)
      (fresh_run hI hS rfl s3_kinds (hk hm) (fixed_gOf hA.fixed rfl h18) hlb h23 h24 h27 (by have := e30; omega) h31')
      (fun _ => run_alias rfl rfl h27 rfl) (fun q hq => by cases hq) ⟨⟨g112, ?_⟩, hinv', hsz', h31'⟩, ?_⟩⟩
    · rw [gOf_keep rfl]; exact h113
    · rw [e30]; omega
  · -- one run left: the last step
    have hsz1 : (gOf σS3 (s3.envAt k g st.data) 30).toNat = 1 := by
      have := of_decide_eq_false ((step_cond (env := s3.envAt k g st.data)).symm.trans hc.1)
      rw [e30]
      change ¬1 < (g 30).toNat - (g 30).toNat / 2 at this
      omega
    have hok : edgeOk2 σS4 s3 s4 10 wS3.S0 [(0, 0, 440)] = true := by decide +kernel
    have hkp : [18, 19, 20, 21, 22, 23, 24, 27].all (fun j => σS4.lookup j == none) = true := by decide +kernel
    have h18 := edgeOk2_low hok
    obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σS4) (env := s3.envAt k g st.data) rfl h18 hkp
    have e29' : (gOf σS4 (s3.envAt k g st.data) 29).toNat = (gOf σS3 (s3.envAt k g st.data) 29).toNat := rfl
    rw [hsz1] at hinv' hlo
    have h31' : gOf σS4 (s3.envAt k g st.data) 31 = pA m0 + BitVec.ofNat 64 (16 *
        (gOf σS4 (s3.envAt k g st.data) 29).toNat) := by
      rw [gOf_lookup (T := loT (.var 112) r11T) rfl, loT_eval]
      show g 112 + _ = _
      rw [h112]; rfl
    refine .done _ ⟨_, .inr (fstep hI hS hA rfl rfl rfl rfl hm hpc (A := s3) (B := s4) (Q' := Q4 identity base m0) (σ := σS4) (p := 10) (lim := [(0, 0, 440)]) hok hkp (fun a h => .inl h)
      (fresh_run hI hS rfl s4_kinds (hk hm) (fixed_gOf hA.fixed rfl h18) hlb h23 h24 h27 (by have := e30; omega) h31')
      (fun _ => run_alias rfl rfl h27 rfl) (fun q hq => by cases hq) ⟨⟨?_, ?_⟩, by rw [e29']; exact hinv', h31'⟩)⟩
    · rw [gOf_keep rfl]; exact h112
    · rw [gOf_keep rfl]; exact h113

/-- **The search's last step**: done, ghost 29 the count of the runs that end at or before the base. -/
theorem s4_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH s4 (fun g d => Bs S n m0 g d ∧ Q4 identity base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 440 (Out S n m0) NoH j5 (fun g d => Bs S n m0 g d ∧ Q5 identity base m0 g d) g' st') st := by
  obtain ⟨hB, ⟨h112, h113⟩, hinv, h31⟩ := hA.p
  have hs := sorted_endsL hI.sorted
  have hfin := bs_final hs hinv
  have hlo : (g 29).toNat < identity.length := by have := hinv.2.1; simp [endsL] at this; omega
  rw [endsL_getD hlo, pp_endsL] at hfin
  have hl := len_lt hI
  have h10 : (s4.envAt k g st.data).base 10 = pA m0 + BitVec.ofNat 64 (16 * (g 29).toNat) := by
    rw [base_rs (rs := s4.rs) rfl (by decide)]; exact h31
  have hE := end_load hI hB.mem (env := s4.envAt k g st.data) rfl hlo h10
  have hf := fT_eval (env := s4.envAt k g st.data) hE (end_lt hI hlo)
    (by show (g 29).toNat + 1 < 2 ^ 64; omega)
  simp only [show ∀ j, (s4.envAt k g st.data).vars j = g j from fun _ => rfl, g4_base hI hA.fixed] at hf
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wS4 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hok : edgeOk2 σJ5 s4 j5 10 wS4.S0 [(0, 0, 440)] = true := by decide +kernel
  have hkp : [18, 19, 20, 21, 22, 23, 24, 27].all (fun j => σJ5.lookup j == none) = true := by decide +kernel
  have h18 := edgeOk2_low hok
  obtain ⟨-, -, -, h27⟩ := hB.keep (σ := σJ5) (env := s4.envAt k g st.data) rfl h18 hkp
  refine .done _ ⟨_, fstep hI hS hA rfl rfl rfl rfl hm hpc (A := s4) (B := j5) (Q' := Q5 identity base m0) (σ := σJ5) (p := 10) (lim := [(0, 0, 440)]) hok hkp (fun a h => .inl h)
    (fresh2_none (by decide)) (fun _ => al0_ok rfl h27) (fun q hq => by cases hq)
    ⟨⟨by rw [gOf_keep rfl]; exact h112, by rw [gOf_keep rfl]; exact h113⟩, ?_⟩⟩
  rw [gOf_lookup (T := fT) rfl, hf, hfin]

end

end

end ProverAsm.Bus.X64.FoldWindow
