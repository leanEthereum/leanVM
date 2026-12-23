module

public import ProverAsm.Bus.X64.Sort.QsK.Code
public import ProverAsm.Bus.X64.Sort.InsUU.Facts
public import ProverAsm.Contract.Sort.Unstable
public import ProverAsm.Bus.X64.Sort.QsK.Shapes
public import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt6
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Commit.X64.Finish.Kit
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.QsK.Shapes
public meta import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt6

/-!
# `quicksort<(usize, usize)>`'s walks and their checks

The ingested code `ProverX64V3Clmul.Std.UsizeUsizeLt6.code` over the shared cuts (`QsK.Cuts`, shape `uu`), its jump
table the literal `uuJt`.
Each cut's walk (`sym_walk`) and, by the kernel on the walks' states, each edge's check: the registers, words and
regions the target cut has under the ghosts `σOf` sets (`edgeOk2`, `callOk2`), the frame's writes in its dirty range
(`covered`), the tail call's frame (`tailOk`). The leaves the facts rule out (the bounds checks' `ud2`) have no check.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.UU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Std.UsizeUsizeLt6
open ProverAsm.Commit.X64.Finish (tailOk)
open ProverAsm.Contract.Sort
open ProverAsm.Model.Sort (LexLe lexLe_trans lexLe_total)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code uuJt (cuts uu) (entry uu).i (entry uu).S

sym_walk wLp := run code uuJt (cuts uu) (lp uu).i (lp uu).S

sym_walk wM3 := run code uuJt (cuts uu) (m3 uu).i (m3 uu).S

sym_walk wAn := run code uuJt (cuts uu) (an uu).i (an uu).S

sym_walk wAnB := run code uuJt (cuts uu) (anB uu).i (anB uu).S

sym_walk wPl0 := run code uuJt (cuts uu) (pl0 uu).i (pl0 uu).S

sym_walk wPl1 := run code uuJt (cuts uu) (pl1 uu).i (pl1 uu).S

sym_walk wPlA := run code uuJt (cuts uu) (plA uu).i (plA uu).S

sym_walk wPe0 := run code uuJt (cuts uu) (pe0 uu).i (pe0 uu).S

sym_walk wPe1 := run code uuJt (cuts uu) (pe1 uu).i (pe1 uu).S

sym_walk wPeA := run code uuJt (cuts uu) (peA uu).i (peA uu).S

sym_walk wM1S := run code uuJt (cuts uu) (m1S uu).i (m1S uu).S

sym_walk wM1A := run code uuJt (cuts uu) (m1A uu).i (m1A uu).S

sym_walk wM2S := run code uuJt (cuts uu) (m2S uu).i (m2S uu).S

sym_walk wM2A := run code uuJt (cuts uu) (m2A uu).i (m2A uu).S

sym_walk wTES := run code uuJt (cuts uu) (tES uu).i (tES uu).S

sym_walk wTEA := run code uuJt (cuts uu) (tEA uu).i (tEA uu).S

sym_walk wTCS := run code uuJt (cuts uu) (tCS uu).i (tCS uu).S

sym_walk wTCA := run code uuJt (cuts uu) (tCA uu).i (tCA uu).S

sym_walk wFs0 := run code uuJt (cuts uu) (fs0 uu).i (fs0 uu).S

sym_walk wFsA := run code uuJt (cuts uu) (fsA uu).i (fsA uu).S

sym_walk wRq := run code uuJt (cuts uu) (rq uu).i (rq uu).S

sym_walk wE1S := run code uuJt (cuts uu) (e1S uu).i (e1S uu).S

sym_walk wE1A := run code uuJt (cuts uu) (e1A uu).i (e1A uu).S

sym_walk wE2S := run code uuJt (cuts uu) (e2S uu).i (e2S uu).S

sym_walk wE2A := run code uuJt (cuts uu) (e2A uu).i (e2A uu).S

sym_walk wUES := run code uuJt (cuts uu) (uES uu).i (uES uu).S

sym_walk wUEA := run code uuJt (cuts uu) (uEA uu).i (uEA uu).S

sym_walk wUCS := run code uuJt (cuts uu) (uCS uu).i (uCS uu).S

sym_walk wUCA := run code uuJt (cuts uu) (uCA uu).i (uCA uu).S

sym_walk wFe0 := run code uuJt (cuts uu) (fe0 uu).i (fe0 uu).S

sym_walk wFeA := run code uuJt (cuts uu) (feA uu).i (feA uu).S

/-! ## The code -/

/-- The ancestor test's condition, `!is_less(ancestor, pivot)`: the pivot (region 1) at most the ancestor pivot
(region 2). -/
def anC : SBool :=
  .cmp .eq .W8 (.bin .and .W8 (InsUU.lessF (.load 2 0 8) (.load 2 8 8) (.load 1 0 8) (.load 1 8 8))
    (InsUU.lessF (.load 2 0 8) (.load 2 8 8) (.load 1 0 8) (.load 1 8 8))) (.lit 0)

theorem hanC [Kraken.Labels] (E : Env) : anC.eval E = true ↔
    LexLe ((E.load 1 0 8).toNat, (E.load 1 8 8).toNat) ((E.load 2 0 8).toNat, (E.load 2 8 8).toNat) := by
  have h := InsUU.lessF_eval (env := E) (a0 := .load 2 0 8) (a1 := .load 2 8 8) (b0 := .load 1 0 8)
    (b1 := .load 1 8 8) (x := ((E.load 2 0 8).toNat, (E.load 2 8 8).toNat))
    (y := ((E.load 1 0 8).toNat, (E.load 1 8 8).toNat)) ⟨BitVec.isLt _, BitVec.isLt _⟩ ⟨BitVec.isLt _, BitVec.isLt _⟩
    (by rw [ev_load, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by rw [ev_load, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    (by rw [ev_load, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by rw [ev_load, BitVec.ofNat_toNat, BitVec.setWidth_eq])
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 _ _) (BitVec.ofNat 64 0) = true ↔ _
  rw [h]
  split <;> rename_i hl <;> simp only [hl, iff_true, iff_false] <;> decide

/-- `!is_less(b, a)` on pairs as the code computes it, the pivot `b`: the byte `1` or `0`. -/
def geF (a0 a1 b0 b1 : Sym) : Sym :=
  .ite (.cmp .eq .W64 b0 a0)
    (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 b1 a1)) (.lit 1) (.lit 0))))
    (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .ult .W64 b0 a0)) (.lit 1) (.lit 0))))

/-- The count after a turn: plus `is_less(x, p)`, or `!is_less(p, x)`. -/
def cntOk (eq : Bool) (k x0 x1 k' : Sym) : Bool :=
  k' == .bin .add .W64 k (.un (.zext .W8) .W32
    (if eq then geF x0 x1 (.var 33) (.var 34) else InsUU.lessF x0 x1 (.var 33) (.var 34)))

theorem geF_eval [Kraken.Labels] {env : Env} {a0 a1 b0 b1 : Sym} {x y : Nat × Nat} (hx : x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64)
    (hy : y.1 < 2 ^ 64 ∧ y.2 < 2 ^ 64) (ha0 : a0.eval env = BitVec.ofNat 64 x.1)
    (ha1 : a1.eval env = BitVec.ofNat 64 x.2) (hb0 : b0.eval env = BitVec.ofNat 64 y.1)
    (hb1 : b1.eval env = BitVec.ofNat 64 y.2) :
    (geF a0 a1 b0 b1).eval env = if LexLe x y then BitVec.ofNat 64 1 else BitVec.ofNat 64 0 := by
  simp only [geF, Sym.eval, SBool.eval, ha0, ha1, hb0, hb1, Coarsen.eq64, Coarsen.ult64, InsUU.flag_val,
    InsUU.beq_ofNat hy.1 hx.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hx.2,
    Nat.mod_eq_of_lt hy.1, Nat.mod_eq_of_lt hy.2]
  rcases Nat.lt_trichotomy x.1 y.1 with h | h | h
  · rw [ite_eq_left (show LexLe x y by unfold LexLe; omega)]
    simp [show y.1 ≠ x.1 by omega, show ¬y.1 < x.1 by omega]
  · by_cases h' : y.2 < x.2
    · rw [ite_eq_right (show ¬LexLe x y by unfold LexLe; omega)]
      simp [h, h']
    · rw [ite_eq_left (show LexLe x y by unfold LexLe; omega)]
      simp [h, h']
  · rw [ite_eq_right (show ¬LexLe x y by unfold LexLe; omega)]
    simp [show y.1 ≠ x.1 by omega, h]

theorem hcnt [Kraken.Labels] (E : Env) (eq : Bool) (k x0 x1 k' : Sym) (p x : Nat × Nat) (h : cntOk eq k x0 x1 k' = true)
    (hp : PivW true E.vars p) (h0 : x0.eval E = BitVec.ofNat 64 x.1) (h1 : x1.eval E = BitVec.ofNat 64 x.2)
    (hx0 : x.1 < 2 ^ 64) (hx1 : x.2 < 2 ^ 64) (hp0 : p.1 < 2 ^ 64) (hp1 : p.2 < 2 ^ 64) :
    (k'.eval E = k.eval E + 1 ∧ (if eq then LexLe x p else ¬LexLe p x)) ∨
      (k'.eval E = k.eval E ∧ ¬(if eq then LexLe x p else ¬LexLe p x)) := by
  simp only [cntOk, beq_iff_eq] at h
  subst h
  rw [ev_add]
  show (_ + UnOp.apply (.zext .W8) .W32 (Sym.eval E _) = _ ∧ _) ∨ (_ + UnOp.apply (.zext .W8) .W32 (Sym.eval E _) = _ ∧ _)
  cases eq
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [InsUU.lessF_eval (b0 := .var 33) (b1 := .var 34) ⟨hx0, hx1⟩ ⟨hp0, hp1⟩ h0 h1 hp.1 (hp.2 rfl)]
    by_cases hl : LexLe p x
    · right; simp only [hl, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true]
      rw [show UnOp.apply (.zext .W8) .W32 0#64 = 0#64 from by decide, BitVec.add_zero]
    · left; simp only [hl, ↓reduceIte, not_false_eq_true, and_true]
      rw [show UnOp.apply (.zext .W8) .W32 1#64 = 1#64 from by decide]; rfl
  · simp only [↓reduceIte]
    rw [geF_eval (b0 := .var 33) (b1 := .var 34) ⟨hx0, hx1⟩ ⟨hp0, hp1⟩ h0 h1 hp.1 (hp.2 rfl)]
    by_cases hl : LexLe x p
    · left; simp only [hl, ↓reduceIte, and_true]
      rw [show UnOp.apply (.zext .W8) .W32 1#64 = 1#64 from by decide]; rfl
    · right; simp only [hl, ↓reduceIte, not_false_eq_true, and_true]
      rw [show UnOp.apply (.zext .W8) .W32 0#64 = 0#64 from by decide, BitVec.add_zero]

/-! ## The edges -/

theorem okFs0Rq1 : callOk2 (σOf (rq uu) wFs0.S1 []) [] [] (fs0 uu) (rq uu) 1 wFs0.S1 (limOf (fs0 uu)) [] [] = true := by
  decide +kernel
theorem okFsARq1 :
    callOk2 (σOf (rq uu) wFsA.S1 []) [] [] (fsA uu) (rq uu) 1 wFsA.S1 (limOf (fsA uu)) [(1, 0, 16)] [] = true := by
  decide +kernel
theorem okRqLp0 : edgeOk2 (σOf (lp uu) wRq.S0) (rq uu) (lp uu) 1 wRq.S0 (limOf (rq uu)) = true := by
  decide +kernel
theorem okRqSs0 : edgeOk2 (σOf (ss uu) wRq.S0) (rq uu) (ss uu) 1 wRq.S0 (limOf (rq uu)) = true := by
  decide +kernel
theorem okFe0Ss0 : edgeOk2 (σOf (ss uu) wFe0.S0) (fe0 uu) (ss uu) 1 wFe0.S0 (limOf (fe0 uu)) = true := by
  decide +kernel
theorem okFe0Lp0 : edgeOk2 (σOf (lp uu) wFe0.S0) (fe0 uu) (lp uu) 1 wFe0.S0 (limOf (fe0 uu)) = true := by
  decide +kernel
theorem okFeASs0 : edgeOk2 (σOf (ss uu) wFeA.S0) (feA uu) (ss uu) 1 wFeA.S0 (limOf (feA uu)) = true := by
  decide +kernel
theorem okFeALp0 : edgeOk2 (σOf (lp uu) wFeA.S0) (feA uu) (lp uu) 1 wFeA.S0 (limOf (feA uu)) = true := by
  decide +kernel

/-- **The code**, by its walks. -/
def C : Code uu where
  code := code
  jt := uuJt
  lH := heapsortUULabel
  lM := median3UULabel
  lQ := quicksortUULabel
  Le := LexLe
  le_trans := fun _ _ _ => lexLe_trans
  le_total := lexLe_total
  anC := anC
  hanC := hanC
  wE := ⟨_, _, wEntry, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  wLp := ⟨_, wLp, by decide +kernel⟩
  wM3 := ⟨_, wM3, by decide +kernel⟩
  wAn := ⟨_, wAn, by decide +kernel⟩
  wAnB := ⟨_, wAnB, by decide +kernel⟩
  cntOk := cntOk
  pw2 := true
  hcnt := hcnt
  hk2 := by decide
  wPc := by
    intro eq r o h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases eq
    exacts [⟨_, wPl0, by decide +kernel⟩, ⟨_, wPe0, by decide +kernel⟩, ⟨_, wPl1, by decide +kernel⟩,
      ⟨_, wPe1, by decide +kernel⟩, ⟨_, wPlA, by decide +kernel⟩, ⟨_, wPeA, by decide +kernel⟩]
  wT1 := by
    intro eq same
    cases eq <;> cases same
    exacts [⟨_, wM1A, by decide +kernel⟩, ⟨_, wM1S, by decide +kernel⟩, ⟨_, wE1A, by decide +kernel⟩,
      ⟨_, wE1S, by decide +kernel⟩]
  wT2 := by
    intro eq same
    cases eq <;> cases same
    exacts [⟨_, wM2A, by decide +kernel⟩, ⟨_, wM2S, by decide +kernel⟩, ⟨_, wE2A, by decide +kernel⟩,
      ⟨_, wE2S, by decide +kernel⟩]
  wTT := by
    intro eq copy same
    cases eq <;> cases copy <;> cases same
    exacts [⟨_, wTEA, by decide +kernel⟩, ⟨_, wTES, by decide +kernel⟩, ⟨_, wTCA, by decide +kernel⟩,
      ⟨_, wTCS, by decide +kernel⟩, ⟨_, wUEA, by decide +kernel⟩, ⟨_, wUES, by decide +kernel⟩,
      ⟨_, wUCA, by decide +kernel⟩, ⟨_, wUCS, by decide +kernel⟩]

end

end ProverAsm.Bus.X64.Sort.QsK.UU
