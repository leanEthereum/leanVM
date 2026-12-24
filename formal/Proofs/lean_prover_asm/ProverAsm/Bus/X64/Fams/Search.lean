module

public import ProverAsm.Bus.X64.Fams.Step
public import ProverAsm.Bus.X64.FoldWindow.Search
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-!
# `fold_and_message_scalar`'s task: the first search

From `f` the code reads the task's last pair `stop = min (first + 16) pairs` (ghost 32) and its
rows' end `min (2 stop) rows` (ghost 33, `TQ`), then finds the identity's first run that ends past
the task's first row `2 first` (`runs`' `dropWhile`): a binary search on the runs' ends
(`FoldWindow.endsL`, `KitCovered`'s `BsInv`), from `f` to the step `p1` (more than one run left,
`Q70`), the last step `f1` (one, `Q78`) and `e1`, the search done with RDI (ghost 36) the count of
the runs that end at or before `2 first` (`Q80`).
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (gOf_keep gOf_lookup ptr_word endsL sorted_endsL pp_endsL endsL_getD keep_iff
  shr1_toNat szT_toNat add_toNat)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 and64 shr1 shl4 eq64 ult64 shl4_toNat)
open ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0

set_option Elab.async false

@[expose] public section

sym_walk wF := run code jumpTargets cuts f.i f.S

sym_walk wP1 := run code jumpTargets cuts p1.i p1.S

sym_walk wF1 := run code jumpTargets cuts f1.i f1.S

/-! ## The edges' values -/

/-- The identity's runs' buffer and count. -/
def ptrS : Sym := .load 11 8 8
def lenS : Sym := .load 11 16 8

/-- `first + 16`. -/
def f16 : Sym := .bin .add .W64 (.bin .shl .W64 (.var 3) (.lit 4)) (.lit 16)

/-- The task's last pair, `min (first + 16) pairs`, as the code computes it. -/
def stopS : Sym := .ite (.cmp .ult .W64 (.load 9 0 8) f16) (.load 9 0 8) f16

/-- The task's rows' end, `min (2 stop) rows`. -/
def endS : Sym :=
  .ite (.cmp .ult .W64 (.load 10 0 8) (.bin .add .W64 stopS stopS)) (.load 10 0 8) (.bin .add .W64 stopS stopS)

def shl4S (x : Sym) : Sym := .bin .shl .W64 x (.lit 4)
def halfS (x : Sym) : Sym := .bin .shr .W64 x (.lit 1)

/-- A step's test: the run probed ends past `2 first`, the base kept. -/
def keepS : SBool :=
  .and (.not (.cmp .ult .W64 (.load 17 8 8) row0)) (.not (.cmp .eq .W64 (.load 17 8 8) row0))

/-- A step's new base, size, half and middle. -/
def baseS : Sym := .ite keepS (.var 34) (.var 36)
def szS : Sym := .bin .sub .W64 (.var 37) (.var 35)
def midS : Sym := .bin .add .W64 (halfS szS) baseS

/-- The last step's result: the base, plus one when its run ends at or before `2 first`. -/
def finS : Sym := .bin .sub .W64 (.bin .sub .W64 (.var 36) (.lit 18446744073709551615))
  (.ite (.cmp .ult .W64 row0 (.load 17 8 8)) (.lit 1) (.lit 0))

/-- The task's ghosts, set at `f`'s edges: the last pair, the rows' end, the address of the rows'
word, the runs' count and buffer. -/
def σT : List (Nat × Sym) := [(32, stopS), (33, endS), (60, .load 2 8 8), (61, lenS), (62, ptrS)]

def σF0 : List (Nat × Sym) := (36, lenS) :: σT
def σF1 : List (Nat × Sym) := [(36, .lit 0), (38, .lit 0), (39, .bin .add .W64 ptrS (.lit 0))] ++ σT
def σF2 : List (Nat × Sym) :=
  [(34, .lit 0), (35, halfS lenS), (36, halfS lenS), (37, lenS), (38, shl4S (halfS lenS)),
    (39, .bin .add .W64 ptrS (shl4S (halfS lenS)))] ++ σT
def σP0 : List (Nat × Sym) :=
  [(34, baseS), (35, halfS szS), (36, midS), (37, szS), (38, shl4S midS), (39, .bin .add .W64 (.var 62) (shl4S midS))]
def σP1 : List (Nat × Sym) := [(36, baseS), (38, shl4S baseS), (39, .bin .add .W64 (.var 62) (shl4S baseS))]
def σE : List (Nat × Sym) := [(36, finS)]

/-- The regions' kinds at a probe. -/
def ksP : List Kd := ksB ++ [.rd]

theorem eF0 : edgeOk2 σF0 f e1 17 wF.S0 [(7, 0, 3784)] = true := by heavy_decide
theorem eF1 : edgeOk2 σF1 f f1 17 wF.S1 [(7, 0, 3784)] = true := by heavy_decide
theorem eF2 : edgeOk2 σF2 f p1 17 wF.S2 [(7, 0, 3784)] = true := by heavy_decide
theorem eP0 : edgeOk2 σP0 p1 p1 17 wP1.S0 [(7, 0, 3784)] = true := by heavy_decide
theorem eP1 : edgeOk2 σP1 p1 f1 17 wP1.S1 [(7, 0, 3784)] = true := by heavy_decide
theorem eE : edgeOk2 σE f1 e1 17 wF1.S0 [(7, 0, 3784)] = true := by heavy_decide

theorem p1_kinds : kindsOk p1 ksP 17 = true := by decide +kernel
theorem f1_kinds : kindsOk f1 ksP 17 = true := by decide +kernel
theorem e1_kinds : kindsOk e1 ksB 17 = true := by decide +kernel

/-! ## The task's facts -/

/-- The identity's runs' buffer, as the entry's memory holds it. -/
def runsP (m0 : MachineData) : BitVec 64 := word m0.dmem (off (objA m0 2) 8)

/-- The task's last pair (ghost 32), rows' end (33), the address of the rows' word (60). -/
def TQ (pairs rows index : Nat) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  (g 32).toNat = min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs ∧
    (g 33).toNat = min (2 * min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs) rows ∧
    g 60 = objA m0 1

/-- The first search's runs: their count (ghost 61), their buffer (62). -/
def SQ (identity : List (Nat × Nat)) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  (g 61).toNat = identity.length ∧ g 62 = runsP m0

/-- At a step: the invariant at the base and size (ghosts 34, 37), more than one run left, the half
(35), the middle (36) and its offset (38). -/
def Q70 (identity : List (Nat × Nat)) (index : Nat) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  BsInv (endsL identity) (32 * index) (g 34).toNat (g 37).toNat ∧ 1 < (g 37).toNat ∧
    (g 35).toNat = (g 37).toNat / 2 ∧ (g 36).toNat = (g 34).toNat + (g 37).toNat / 2 ∧
    g 38 = BitVec.ofNat 64 (16 * (g 36).toNat) ∧ g 39 = runsP m0 + g 38

/-- At the last step: one run left, at the base (ghost 36), its offset (38), the run (39). -/
def Q78 (identity : List (Nat × Nat)) (index : Nat) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  BsInv (endsL identity) (32 * index) (g 36).toNat 1 ∧ g 38 = BitVec.ofNat 64 (16 * (g 36).toNat) ∧
    g 39 = runsP m0 + g 38

/-- The search done: ghost 36 counts the runs that end at or before `2 first`. -/
def Q80 (identity : List (Nat × Nat)) (index : Nat) (g : Nat → BitVec 64) : Prop :=
  (g 36).toNat = (identity.takeWhile fun r => decide (r.2 ≤ 32 * index)).length


end

/-! ## Arithmetic -/

public section

theorem ite_ult_toNat (x y : BitVec 64) :
    (if CmpOp.apply .ult .W64 x y = true then x else y).toNat = min x.toNat y.toNat := by
  rw [ult64]
  by_cases h : x.toNat < y.toNat
  · simp [h]; omega
  · simp [h]; omega

theorem shl5 (x : BitVec 64) : BinOp.apply .shl .W64 x 5#64 = x <<< 5 := by
  simp [BinOp.apply, NativeRustcX64.Sym.low, ext, shiftCount, shiftMask]

theorem shl5_toNat (x : BitVec 64) (h : 32 * x.toNat < 2 ^ 64) : (x <<< 5).toNat = 32 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

end

/-! ## The environment -/

public section
variable [Host] {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

omit [Host] in
theorem within_sub {a : BitVec 64} {n o m : Nat} (h : Within inp a n) (h2 : o + m ≤ n) : Within inp (off a o) m :=
  fun i hi => by
    have := h (o + i) (by omega)
    rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The environment's first three objects: the pairs' and rows' words, the identity's runs. -/
theorem env_parts (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) :
    UsizeAt m0.dmem (objA m0 0) pairs ∧ Within inp (objA m0 0) 8 ∧
      UsizeAt m0.dmem (objA m0 1) rows ∧ Within inp (objA m0 1) 8 ∧
      VecAt m0.dmem (objA m0 2) (runsP m0) identity.length ∧ RangesAt m0.dmem (runsP m0) identity ∧
      Within inp (objA m0 2) 24 ∧ Within inp (runsP m0) (16 * identity.length) := by
  obtain ⟨a, b, c, v, x, ip, e, o, h0, h1, h2, -, -, -, -, -, ha, hb, ⟨pc, hc, hr, hcw, hpw⟩, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, hwa, hwb, -, -⟩ := env_m0 hpre
  have e0 : objA m0 0 = a := ptr_word (by simpa [off] using h0)
  have e1 : objA m0 1 = b := ptr_word h1
  have e2 : objA m0 2 = c := ptr_word h2
  have ep : runsP m0 = pc := by
    obtain ⟨_, -, h8, -⟩ := hc; rw [runsP, e2]; exact ptr_word h8
  rw [e0, e1, e2, ep]
  exact ⟨ha, hwa, hb, hwb, hc, hr, hcw, hpw⟩

/-- **The loads of the task's words and the runs' `Vec`** at a cut from `f` on. -/
theorem env_loads (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 48 ≤ S) {A : Cut2} {loc : Nat} (hA : A.rs.take 17 = baseRs loc) {g : Nat → BitVec 64}
    {d : MachineData} (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) :
    (A.envAt k g d).load 9 0 8 = BitVec.ofNat 64 pairs ∧ (A.envAt k g d).load 10 0 8 = BitVec.ofNat 64 rows ∧
      (A.envAt k g d).load 11 8 8 = runsP m0 ∧
      (A.envAt k g d).load 11 16 8 = BitVec.ofNat 64 identity.length := by
  obtain ⟨hp, hwp, hr, hwr, hv, -, hwv, -⟩ := env_parts hpre
  obtain ⟨cap, -, h8, h16, -⟩ := hv
  have b9 : (A.envAt k g d).base 9 = objA m0 0 := by rw [base_of hA (by decide)]; exact hB.obj 0 (by decide)
  have b10 : (A.envAt k g d).base 10 = objA m0 1 := by rw [base_of hA (by decide)]; exact hB.obj 1 (by decide)
  have b11 : (A.envAt k g d).base 11 = objA m0 2 := by rw [base_of hA (by decide)]; exact hB.obj 2 (by decide)
  refine ⟨load_inp hpre hS hB rfl (by rw [b9]; simp) hwp hp, load_inp hpre hS hB rfl (by rw [b10]; simp) hwr hr,
    ?_, load_inp hpre hS hB rfl (by rw [b11]) (within_sub hwv (by omega)) h16⟩
  rw [load_inp hpre hS hB rfl (by rw [b11]) (within_sub hwv (by omega)) h8, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

/-- Run `j`'s end, loaded at offset 8 of a region at run `j`. -/
theorem end_load (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 48 ≤ S) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) {env : Env}
    (h0 : env.mem0 = d.dmem) {rr j : Nat} (hj : j < identity.length)
    (hb : env.base rr = runsP m0 + BitVec.ofNat 64 (16 * j)) :
    env.load rr 8 8 = BitVec.ofNat 64 identity[j].2 := by
  obtain ⟨-, -, -, -, -, hr, -, hwp⟩ := env_parts hpre
  refine load_inp hpre hS hB h0 (a := off (runsP m0) (16 * j + 8)) ?_ (within_sub hwp (by omega))
    (hr.2 j hj).2
  rw [hb, off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Run `j` of the identity's: read-only data. -/
theorem run_inK (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) {j : Nat}
    (hj : j < identity.length) :
    InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 .rd
      (runsP m0 + BitVec.ofNat 64 (16 * j)) 16 := by
  obtain ⟨-, -, -, -, -, hr, -, hwp⟩ := env_parts hpre
  have hnw := hr.1
  unfold NoWrap at hnw
  have hm := ProverAsm.Bus.X64.Coarsen.ranges_mapped hr
  refine inK_inp (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) (fun i hi => ?_)
    (within_sub hwp (by omega))
  have := hm (16 * j + i) (by omega)
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem g3_index (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    {g : Nat → BitVec 64} (hf : Fixed m0 48 g) : (g 3).toNat = index := by
  rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hf.regs]; exact hpre.2.1

/-- The bounds the arithmetic needs. -/
theorem sizes (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) :
    16 * index < pairs ∧ pairs < 2 ^ 59 ∧ rows < 2 ^ 64 ∧ 16 * identity.length ≤ 2 ^ 64 := by
  obtain ⟨hp, -, hr, -, -, hrr, -, -⟩ := env_parts hpre
  have h1 := hpre.2.2.1
  have h2 := hpre.2.2.2.1
  have h3 := hpre.2.2.2.2.2.2.2.2
  have := hrr.1
  unfold NoWrap at this
  exact ⟨h1, by omega, hr.1, by omega⟩

/-- `stop` and the rows' end, as the code computes them. -/
theorem stop_end_eval (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    {env : Env} (h9 : env.load 9 0 8 = BitVec.ofNat 64 pairs) (h10 : env.load 10 0 8 = BitVec.ofNat 64 rows)
    (h3 : (env.vars 3).toNat = index) :
    (stopS.eval env).toNat = min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs ∧
      (endS.eval env).toNat = min (2 * min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs) rows := by
  obtain ⟨h1, h2, hr, -⟩ := sizes hpre
  have ef : (f16.eval env).toNat = index * 16 + 16 := by
    show (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.vars 3) 4#64) 16#64).toNat = _
    rw [add64, shl4, add_toNat (by rw [shl4_toNat _ (by rw [h3]; omega)]; simp; omega),
      shl4_toNat _ (by rw [h3]; omega), h3]
    simp; omega
  have es : (stopS.eval env).toNat = min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs := by
    show (if CmpOp.apply .ult .W64 (env.load 9 0 8) (f16.eval env) = true then env.load 9 0 8 else f16.eval env).toNat = _
    rw [ite_ult_toNat, h9, ef, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), LayerState.pairsPerTask]
    omega
  refine ⟨es, ?_⟩
  show (if CmpOp.apply .ult .W64 (env.load 10 0 8) (BinOp.apply .add .W64 (stopS.eval env) (stopS.eval env)) = true
    then env.load 10 0 8 else BinOp.apply .add .W64 (stopS.eval env) (stopS.eval env)).toNat = _
  rw [ite_ult_toNat, h10, add64, add_toNat (by rw [es]; omega), es, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]
  omega

end

/-! ## The steps -/

public section
variable [Host] {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

omit [Host] in
theorem ofNat_beq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = true) : a = b := by
  have := congrArg BitVec.toNat (beq_iff_eq.mp h)
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

omit [Host] in
theorem ofNat_toNat_of {a : Nat} (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

/-- The address of the rows' word: region 10's base. -/
theorem task_alias {B : Cut2} {loc : Nat} (hBr : B.rs.take 17 = baseRs loc) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) (h60 : g 60 = objA m0 1) :
    ∀ q ∈ taskAl, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [taskAl, List.mem_singleton] at hq
  subst hq
  show g 60 = _ + BitVec.ofInt 64 0
  rw [base_of hBr (by decide), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h60]
  exact (hB.obj 1 (by decide)).symm

/-- A probe's aliases: the rows' word's, and the run probed at the runs' buffer plus `g 38`. -/
theorem probe_alias {B : Cut2} (hBr : B.rs.take 17 = baseRs 3784) (hB17 : B.rs[17]? = some (39, 16))
    {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) (h60 : g 60 = objA m0 1)
    (h62 : g 62 = runsP m0) (h39 : g 39 = runsP m0 + g 38) :
    ∀ q ∈ taskAl ++ [((Sym.bin .add .W64 (.var 62) (.var 38)), 17, (0 : Int))],
      q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact task_alias hBr hB h60 q hq
  simp only [List.mem_singleton] at hq
  subst hq
  have hb : (B.envAt k g d).base 17 = g 39 := by
    have : (B.regions g)[17]? = some (g 39, 16) := by rw [Cut.regions_get, hB17]; rfl
    exact Env.base_eq (env := B.envAt k g d) this
  show BinOp.apply .add .W64 (g 62) (g 38) = _
  rw [add64, hb, h39, h62, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- The task's ghosts at `f`'s edges. -/
theorem tq_f (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 48 ≤ S)
    {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) (hf : Fixed m0 48 g)
    {σ : List (Nat × Sym)} (hl : ∀ j ∈ [32, 33, 60, 61, 62], σ.lookup j = σT.lookup j) :
    TQ pairs rows index m0 (gOf σ (f.envAt k g d)) ∧ SQ identity m0 (gOf σ (f.envAt k g d)) := by
  obtain ⟨e9, e10, eP, eL⟩ := env_loads (k := k) (A := f) (loc := 3784) hpre hS rfl hB (d := d)
  obtain ⟨-, -, -, hl'⟩ := sizes hpre
  obtain ⟨hs32, hs33⟩ := stop_end_eval hpre (env := f.envAt k g d) e9 e10 (g3_index hpre hf)
  have hw := env_word (k := k) (A := f) (loc := 3784) hpre hS rfl hB hf (j := 1) (by decide)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [gOf_lookup (T := stopS) (by rw [hl 32 (by simp)]; rfl)]; exact hs32
  · rw [gOf_lookup (T := endS) (by rw [hl 33 (by simp)]; rfl)]; exact hs33
  · rw [gOf_lookup (T := .load 2 8 8) (by rw [hl 60 (by simp)]; rfl)]; exact hw
  · rw [gOf_lookup (T := lenS) (by rw [hl 61 (by simp)]; rfl), show lenS.eval (f.envAt k g d) = _ from eL]
    exact ofNat_toNat_of (by omega)
  · rw [gOf_lookup (T := ptrS) (by rw [hl 62 (by simp)]; rfl)]; exact eP

/-- **From `f` to the search**: done at once with no run, the last step with one, a step with
more. -/
theorem f_step (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) f
      (Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) e1
        (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
          TQ pairs rows index m0 g ∧ SQ identity m0 g ∧ Q80 identity index g) g' st' ∨
      At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) f1
        (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
          TQ pairs rows index m0 g ∧ SQ identity m0 g ∧ Q78 identity index m0 g) g' st' ∨
      At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) p1
        (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
          TQ pairs rows index m0 g ∧ SQ identity m0 g ∧ Q70 identity index m0 g) g' st') st := by
  have hB := hA.p
  have hf := hA.fixed
  obtain ⟨-, -, eP, eL⟩ := env_loads (k := k) (A := f) (loc := 3784) hpre (by omega) rfl hB (d := st.data)
  obtain ⟨-, -, -, hl⟩ := sizes hpre
  have hL := ofNat_toNat_of (a := identity.length) (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wF ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no run: the search done
    have h0 : identity.length = 0 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, and64, eq64] at this
      rw [show (f.envAt k g st.data).load 11 16 8 = _ from eL] at this
      exact ofNat_beq (by omega) (by decide) this
    obtain ⟨tq, sq⟩ := tq_f (σ := σF0) (k := k) hpre (by omega) hB hf (by decide)
    refine .done _ ⟨_, .inl (fstep hpre hS hA id (A := f) (B := e1) (locA := 3784) (locB := 3784) rfl rfl
      ⟨by decide, le_rfl⟩ rfl rfl hm hpc eF0 (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq) (by decide) (by decide) (by decide) ksB e1_kinds rfl
      (fun j b len hj h => absurd (no_new (B := e1) rfl hj h) id) (fun hB' => task_alias rfl hB' tq.2.2)
      (fun q hq => by cases hq) ⟨tq, sq, ?_⟩)⟩
    rw [Q80, gOf_lookup (T := lenS) rfl, show lenS.eval (f.envAt k g st.data) = _ from eL, hL, h0,
      List.length_eq_zero_iff.mp h0]
    rfl
  · -- one run: the last step
    have h1 : identity.length = 1 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, eq64] at this
      rw [show (f.envAt k g st.data).load 11 16 8 = _ from eL] at this
      exact ofNat_beq (by omega) (by decide) this
    obtain ⟨tq, sq⟩ := tq_f (σ := σF1) (k := k) hpre (by omega) hB hf (by decide)
    have g39 : gOf σF1 (f.envAt k g st.data) 39 = runsP m0 + BitVec.ofNat 64 (16 * 0) := by
      rw [gOf_lookup (T := .bin .add .W64 ptrS (.lit 0)) rfl]
      show BinOp.apply .add .W64 ((f.envAt k g st.data).load 11 8 8) (BitVec.ofNat 64 0) = _
      rw [add64, eP]
    have g38 : gOf σF1 (f.envAt k g st.data) 38 = 0#64 := rfl
    have g36 : (gOf σF1 (f.envAt k g st.data) 36).toNat = 0 := rfl
    refine .done _ ⟨_, .inr (.inl (fstep hpre hS hA id (A := f) (B := f1) (locA := 3784) (locB := 3784) rfl rfl
      ⟨by decide, le_rfl⟩ rfl rfl hm hpc eF1 (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq) (by decide) (by decide) (by decide) ksP f1_kinds rfl
      (fun j b len hj h => ?_)
      (fun hB' => probe_alias rfl rfl hB' tq.2.2 sq.2 (by rw [g39, g38]))
      (fun q hq => by cases hq) ⟨tq, sq, ?_, by rw [g38, g36], by rw [g39, g38]⟩))⟩
    · obtain ⟨rfl, rfl, rfl⟩ := one_new (B := f1) rfl hj h
      rw [g39]
      exact ⟨run_inK hpre (by omega), by decide⟩
    · rw [g36]
      have := bs_init (l := endsL identity) (32 * index) (by simp [endsL, h1])
      simpa [endsL, h1] using this
  · -- more runs: a step
    have h2 : 2 ≤ identity.length := by
      have c1 := hc.1
      have c2 := hc.2.1
      simp only [SBool.eval, Sym.eval, eq64, and64] at c1 c2
      rw [show (f.envAt k g st.data).load 11 16 8 = _ from eL] at c1 c2
      have n1 : identity.length ≠ 1 := fun h => by rw [h] at c1; exact absurd c1 (by decide)
      have n0 : identity.length ≠ 0 := fun h => by rw [h] at c2; exact absurd c2 (by decide)
      omega
    obtain ⟨tq, sq⟩ := tq_f (σ := σF2) (k := k) hpre (by omega) hB hf (by decide)
    have eh : ((halfS lenS).eval (f.envAt k g st.data)).toNat = identity.length / 2 := by
      show (BinOp.apply .shr .W64 ((f.envAt k g st.data).load 11 16 8) 1#64).toNat = _
      rw [shr1, shr1_toNat, eL, hL]
    have e38 : (shl4S (halfS lenS)).eval (f.envAt k g st.data) = BitVec.ofNat 64 (16 * (identity.length / 2)) := by
      apply BitVec.eq_of_toNat_eq
      show (BinOp.apply .shl .W64 ((halfS lenS).eval (f.envAt k g st.data)) 4#64).toNat = _
      rw [shl4, shl4_toNat _ (by rw [eh]; omega), eh, ofNat_toNat_of (by omega)]
    have g38 : gOf σF2 (f.envAt k g st.data) 38 = BitVec.ofNat 64 (16 * (identity.length / 2)) := by
      rw [gOf_lookup (T := shl4S (halfS lenS)) rfl, e38]
    have g39 : gOf σF2 (f.envAt k g st.data) 39 = runsP m0 + BitVec.ofNat 64 (16 * (identity.length / 2)) := by
      rw [gOf_lookup (T := .bin .add .W64 ptrS (shl4S (halfS lenS))) rfl]
      show BinOp.apply .add .W64 ((f.envAt k g st.data).load 11 8 8) ((shl4S (halfS lenS)).eval _) = _
      rw [add64, eP, e38]
    have g37 : (gOf σF2 (f.envAt k g st.data) 37).toNat = identity.length := by
      rw [gOf_lookup (T := lenS) rfl, show lenS.eval (f.envAt k g st.data) = _ from eL, hL]
    have g36 : (gOf σF2 (f.envAt k g st.data) 36).toNat = identity.length / 2 := by
      rw [gOf_lookup (T := halfS lenS) rfl, eh]
    have g35 : (gOf σF2 (f.envAt k g st.data) 35).toNat = identity.length / 2 := by
      rw [gOf_lookup (T := halfS lenS) rfl, eh]
    have g34 : (gOf σF2 (f.envAt k g st.data) 34).toNat = 0 := rfl
    refine .done _ ⟨_, .inr (.inr (fstep hpre hS hA id (A := f) (B := p1) (locA := 3784) (locB := 3784) rfl rfl
      ⟨by decide, le_rfl⟩ rfl rfl hm hpc eF2 (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq) (by decide) (by decide) (by decide) ksP p1_kinds rfl
      (fun j b len hj h => ?_) (fun hB' => probe_alias rfl rfl hB' tq.2.2 sq.2 (by rw [g39, g38]))
      (fun q hq => by cases hq) ⟨tq, sq, ?_, by omega, by omega, by omega, by rw [g38, g36], by rw [g39, g38]⟩))⟩
    · obtain ⟨rfl, rfl, rfl⟩ := one_new (B := p1) rfl hj h
      rw [g39]
      exact ⟨run_inK hpre (by omega), by decide⟩
    · rw [g34, g37]
      have := bs_init (l := endsL identity) (32 * index) (by simp [endsL]; omega)
      simpa [endsL] using this

omit [Host] in
/-- The task's ghosts, kept by an edge that sets none of them. -/
theorem tq_keep {σ : List (Nat × Sym)} {env : Env} [Kraken.Labels] {g : Nat → BitVec 64} (hv : env.vars = g)
    (h : [32, 33, 60, 61, 62].all (fun j => σ.lookup j == none) = true)
    (tq : TQ pairs rows index m0 g) (sq : SQ identity m0 g) :
    TQ pairs rows index m0 (gOf σ env) ∧ SQ identity m0 (gOf σ env) := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨k32, k33, k60, k61, k62⟩ := h
  rw [TQ, SQ, gOf_keep k32, gOf_keep k33, gOf_keep k60, gOf_keep k61, gOf_keep k62, hv]
  exact ⟨tq, sq⟩

omit [Host] in
theorem row0_toNat [Kraken.Labels] {env : Env} (h3 : (env.vars 3).toNat = index)
    (h : 32 * index < 2 ^ 64) : (row0.eval env).toNat = 32 * index := by
  show (BinOp.apply .shl .W64 (env.vars 3) 5#64).toNat = _
  rw [shl5, shl5_toNat _ (by rw [h3]; exact h), h3]

omit [Host] in
/-- The search's last step's result: the base, plus one when its run ends at or before `s`. -/
theorem fin_toNat (x s e : BitVec 64) (hx : x.toNat + 1 < 2 ^ 64) :
    (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 x (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.apply .ult .W64 s e = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)).toNat =
      x.toNat + if e.toNat ≤ s.toNat then 1 else 0 := by
  have h1 : x - BitVec.ofNat 64 18446744073709551615 = x + 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [sub64, sub64, h1, ult64]
  have h2 : (x + 1#64).toNat = x.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  by_cases h : s.toNat < e.toNat
  · simp only [decide_eq_true h, ite_true, show ¬e.toNat ≤ s.toNat by omega, ite_false]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h2]; simp), h2]; simp
  · simp only [show decide (s.toNat < e.toNat) = false by simpa using h, show e.toNat ≤ s.toNat by omega,
      ite_true]
    simp [h2]

/-- The probe's end, at a cut whose region 17 is run `j`. -/
theorem probe_end (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 48 ≤ S)
    {B : Cut2} (hB17 : B.rs[17]? = some (39, 16)) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) {j : Nat}
    (hj : j < identity.length) (h39 : g 39 = runsP m0 + BitVec.ofNat 64 (16 * j)) :
    (B.envAt k g d).load 17 8 8 = BitVec.ofNat 64 identity[j].2 ∧ identity[j].2 < 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, hr, -, -⟩ := env_parts hpre
  refine ⟨end_load hpre hS hB rfl hj ?_, (hr.2 j hj).2.1⟩
  have : (B.regions g)[17]? = some (g 39, 16) := by rw [Cut.regions_get, hB17]; rfl
  rw [Env.base_eq (env := B.envAt k g d) this, h39]

/-- **A step of the search**: another step, its size smaller, or the last step. -/
theorem p1_step (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) p1
      (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
        TQ pairs rows index m0 g ∧ SQ identity m0 g ∧ Q70 identity index m0 g) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      (At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) p1
        (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
          TQ pairs rows index m0 g ∧ SQ identity m0 g ∧ Q70 identity index m0 g) g' st' ∧
        (g' 37).toNat < (g 37).toNat) ∨
      At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) f1
        (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
          TQ pairs rows index m0 g ∧ SQ identity m0 g ∧ Q78 identity index m0 g) g' st') st := by
  obtain ⟨hB, tq, sq, hinv, hsz, h35, h36, h38, h39⟩ := hA.p
  have hf := hA.fixed
  have hs := sorted_endsL hpre.2.2.2.2.1
  obtain ⟨hmid, hinv'⟩ := bs_step hs hinv hsz
  have hml : (g 34).toNat + (g 37).toNat / 2 < identity.length := by simpa [endsL] using hmid
  obtain ⟨h16, hp59, -, hl⟩ := sizes hpre
  let env := p1.envAt k g st.data
  obtain ⟨hE, he64⟩ := probe_end (k := k) (B := p1) hpre (by omega) rfl hB hml
    (by rw [h39, h38, h36])
  have e0 := row0_toNat (env := env) (g3_index hpre hf) (by omega)
  have hkeep : keepS.eval env = decide (32 * index < identity[(g 34).toNat + (g 37).toNat / 2].2) := by
    show (!CmpOp.apply .ult .W64 (env.load 17 8 8) (row0.eval env) && !CmpOp.apply .eq .W64 (env.load 17 8 8)
      (row0.eval env)) = _
    rw [ult64, eq64, keep_iff, hE, e0, ofNat_toNat_of he64]
  have ebase : (baseS.eval env).toNat = if 32 * index < identity[(g 34).toNat + (g 37).toNat / 2].2 then
      (g 34).toNat else (g 34).toNat + (g 37).toNat / 2 := by
    show (if keepS.eval env = true then g 34 else g 36).toNat = _
    rw [hkeep]
    by_cases h : 32 * index < identity[(g 34).toNat + (g 37).toNat / 2].2 <;> simp [h, h36]
  have esz : (szS.eval env).toNat = (g 37).toNat - (g 37).toNat / 2 := by
    show (BinOp.apply .sub .W64 (g 37) (g 35)).toNat = _
    rw [sub64, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h35]; omega), h35]
  have ehalf : ((halfS szS).eval env).toNat = ((g 37).toNat - (g 37).toNat / 2) / 2 := by
    show (BinOp.apply .shr .W64 (szS.eval env) 1#64).toNat = _
    rw [shr1, shr1_toNat, esz]
  rw [endsL_getD hml, ← ebase, ← esz] at hinv'
  have hlo : (baseS.eval env).toNat + (szS.eval env).toNat ≤ identity.length := by
    have := hinv'.2.1; simpa only [endsL, List.length_map] using this
  have emid : (midS.eval env).toNat = (baseS.eval env).toNat + (szS.eval env).toNat / 2 := by
    show (BinOp.apply .add .W64 ((halfS szS).eval env) (baseS.eval env)).toNat = _
    rw [add64, add_toNat (by rw [ehalf]; omega), ehalf, esz]; omega
  have e38 : ∀ T : Sym, (T.eval env).toNat < identity.length →
      (shl4S T).eval env = BitVec.ofNat 64 (16 * (T.eval env).toNat) := fun T hT => by
    apply BitVec.eq_of_toNat_eq
    show (BinOp.apply .shl .W64 (T.eval env) 4#64).toNat = _
    rw [shl4, shl4_toNat _ (by omega), ofNat_toNat_of (by omega)]
  have e39 : ∀ T : Sym, (T.eval env).toNat < identity.length →
      (Sym.bin .add .W64 (.var 62) (shl4S T)).eval env = runsP m0 + BitVec.ofNat 64 (16 * (T.eval env).toNat) :=
    fun T hT => by
      show BinOp.apply .add .W64 (g 62) ((shl4S T).eval env) = _
      rw [add64, sq.2, e38 T hT]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wP1 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- more than one run left
    have hsz' : 1 < (szS.eval env).toNat := by
      have := hc.1
      change (!CmpOp.apply .ult .W64 (szS.eval env) (BitVec.ofNat 64 1) &&
        !CmpOp.apply .eq .W64 (szS.eval env) (BitVec.ofNat 64 1)) = true at this
      rw [ult64, eq64, keep_iff] at this
      simpa using this
    have hmid' : (midS.eval env).toNat < identity.length := by rw [emid]; omega
    obtain ⟨tq', sq'⟩ := tq_keep (σ := σP0) (env := env) rfl (by decide) tq sq
    have g38 : gOf σP0 env 38 = BitVec.ofNat 64 (16 * (midS.eval env).toNat) := by
      rw [gOf_lookup (T := shl4S midS) rfl, e38 _ hmid']
    have g39 : gOf σP0 env 39 = runsP m0 + BitVec.ofNat 64 (16 * (midS.eval env).toNat) := by
      rw [gOf_lookup (T := .bin .add .W64 (.var 62) (shl4S midS)) rfl, e39 _ hmid']
    refine .done _ ⟨_, .inl ⟨fstep hpre hS hA (fun h => h.1) (A := p1) (B := p1) (locA := 3784) (locB := 3784)
      rfl rfl ⟨by decide, le_rfl⟩ rfl rfl hm hpc eP0 (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq) (by decide) (by decide) (by decide) ksP p1_kinds rfl
      (fun j b len hj h => ?_) (fun hB' => probe_alias rfl rfl hB' tq'.2.2 sq'.2 (by rw [g39, g38]))
      (fun q hq => by cases hq) ⟨tq', sq', ?_, ?_, ?_, ?_, g38.trans (by rw [gOf_lookup (T := midS) rfl]),
        by rw [g39, g38]⟩, ?_⟩⟩
    · obtain ⟨rfl, rfl, rfl⟩ := one_new (B := p1) rfl hj h
      rw [g39]
      exact ⟨run_inK hpre hmid', by decide⟩
    · rw [gOf_lookup (T := baseS) rfl, gOf_lookup (T := szS) rfl]; exact hinv'
    · rw [gOf_lookup (T := szS) rfl]; exact hsz'
    · rw [gOf_lookup (T := halfS szS) rfl, gOf_lookup (T := szS) rfl, ehalf, esz]
    · rw [gOf_lookup (T := midS) rfl, gOf_lookup (T := baseS) rfl, gOf_lookup (T := szS) rfl, emid]
    · rw [gOf_lookup (T := szS) rfl, esz]; omega
  · -- one run left: the last step
    have hsz1 : (szS.eval env).toNat = 1 := by
      have := hc.1
      change (!CmpOp.apply .ult .W64 (szS.eval env) (BitVec.ofNat 64 1) &&
        !CmpOp.apply .eq .W64 (szS.eval env) (BitVec.ofNat 64 1)) = false at this
      rw [ult64, eq64, keep_iff] at this
      have h1 := hinv'.1
      simp only [decide_eq_false_iff_not] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hb' : (baseS.eval env).toNat < identity.length := by omega
    rw [hsz1] at hinv'
    obtain ⟨tq', sq'⟩ := tq_keep (σ := σP1) (env := env) rfl (by decide) tq sq
    have g38 : gOf σP1 env 38 = BitVec.ofNat 64 (16 * (baseS.eval env).toNat) := by
      rw [gOf_lookup (T := shl4S baseS) rfl, e38 _ hb']
    have g39 : gOf σP1 env 39 = runsP m0 + BitVec.ofNat 64 (16 * (baseS.eval env).toNat) := by
      rw [gOf_lookup (T := .bin .add .W64 (.var 62) (shl4S baseS)) rfl, e39 _ hb']
    refine .done _ ⟨_, .inr (fstep hpre hS hA (fun h => h.1) (A := p1) (B := f1) (locA := 3784) (locB := 3784)
      rfl rfl ⟨by decide, le_rfl⟩ rfl rfl hm hpc eP1 (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq) (by decide) (by decide) (by decide) ksP f1_kinds rfl
      (fun j b len hj h => ?_) (fun hB' => probe_alias rfl rfl hB' tq'.2.2 sq'.2 (by rw [g39, g38]))
      (fun q hq => by cases hq) ⟨tq', sq', ?_, g38.trans (by rw [gOf_lookup (T := baseS) rfl]),
        by rw [g39, g38]⟩)⟩
    · obtain ⟨rfl, rfl, rfl⟩ := one_new (B := f1) rfl hj h
      rw [g39]
      exact ⟨run_inK hpre hb', by decide⟩
    · rw [gOf_lookup (T := baseS) rfl]; exact hinv'

/-- **The search's last step**: done, ghost 36 the count of the runs that end at or before
`2 first`. -/
theorem f1_step (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) f1
      (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
        TQ pairs rows index m0 g ∧ SQ identity m0 g ∧ Q78 identity index m0 g) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) e1
        (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
          TQ pairs rows index m0 g ∧ SQ identity m0 g ∧ Q80 identity index g) g' st') st := by
  obtain ⟨hB, tq, sq, hinv, h38, h39⟩ := hA.p
  have hf := hA.fixed
  have hs := sorted_endsL hpre.2.2.2.2.1
  have hfin := bs_final hs hinv
  have hlo : (g 36).toNat < identity.length := by have := hinv.2.1; simp [endsL] at this; omega
  rw [endsL_getD hlo, pp_endsL] at hfin
  obtain ⟨h16, hp59, -, hl⟩ := sizes hpre
  let env := f1.envAt k g st.data
  obtain ⟨hE, he64⟩ := probe_end (k := k) (B := f1) hpre (by omega) rfl hB hlo (by rw [h39, h38])
  have e0 := row0_toNat (env := env) (g3_index hpre hf) (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wF1 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨tq', sq'⟩ := tq_keep (σ := σE) (env := env) rfl (by decide) tq sq
  refine .done _ ⟨_, fstep hpre hS hA (fun h => h.1) (A := f1) (B := e1) (locA := 3784) (locB := 3784)
    rfl rfl ⟨by decide, le_rfl⟩ rfl rfl hm hpc eE (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq) (by decide) (by decide) (by decide) ksB e1_kinds rfl
    (fun j b len hj h => absurd (no_new (B := e1) rfl hj h) id) (fun hB' => task_alias rfl hB' tq'.2.2)
    (fun q hq => by cases hq) ⟨tq', sq', ?_⟩⟩
  rw [Q80, gOf_lookup (T := finS) rfl, hfin]
  show (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (g 36) (BitVec.ofNat 64 18446744073709551615))
    (if CmpOp.apply .ult .W64 (row0.eval env) (env.load 17 8 8) = true then BitVec.ofNat 64 1
      else BitVec.ofNat 64 0)).toNat = _
  rw [fin_toNat _ _ _ (by omega), hE, e0, ofNat_toNat_of he64]

end

end ProverAsm.Bus.X64.Fams
