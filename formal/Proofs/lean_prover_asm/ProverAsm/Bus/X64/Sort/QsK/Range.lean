module

public import ProverAsm.Bus.X64.Sort.QsK.Code
public import ProverAsm.Bus.X64.Sort.Kit
public import ProverAsm.Contract.Sort.Unstable
public import ProverAsm.Bus.X64.Sort.QsK.Shapes
public import Bridge.ProverX64V3Clmul.Code.Bus.Closure10Closure2Closure05
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Commit.X64.Finish.Kit
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.QsK.Shapes
public meta import Bridge.ProverX64V3Clmul.Code.Bus.Closure10Closure2Closure05

/-!
# `quicksort<Range<usize>>`'s walks and their checks

The ingested code `ProverX64V3Clmul.Bus.Closure10Closure2Closure05.code` over the shared cuts (`QsK.Cuts`, shape
`rng`), its jump table the literal `rngJt`.
Each cut's walk (`sym_walk`) and, by the kernel on the walks' states, each edge's check: the registers, words and
regions the target cut has under the ghosts `σOf` sets (`edgeOk2`, `callOk2`), the frame's writes in its dirty range
(`covered`), the tail call's frame (`tailOk`). The leaves the facts rule out (the bounds checks' `ud2`) have no check.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.Range

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.Closure10Closure2Closure05
open ProverAsm.Commit.X64.Finish (tailOk)
open ProverAsm.Contract.Sort
open ProverAsm.Model.Sort (LexLe)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code rngJt (cuts rng) (entry rng).i (entry rng).S

sym_walk wLp := run code rngJt (cuts rng) (lp rng).i (lp rng).S

sym_walk wM3 := run code rngJt (cuts rng) (m3 rng).i (m3 rng).S

sym_walk wAn := run code rngJt (cuts rng) (an rng).i (an rng).S

sym_walk wAnB := run code rngJt (cuts rng) (anB rng).i (anB rng).S

sym_walk wPl0 := run code rngJt (cuts rng) (pl0 rng).i (pl0 rng).S

sym_walk wPl1 := run code rngJt (cuts rng) (pl1 rng).i (pl1 rng).S

sym_walk wPlA := run code rngJt (cuts rng) (plA rng).i (plA rng).S

sym_walk wPe0 := run code rngJt (cuts rng) (pe0 rng).i (pe0 rng).S

sym_walk wPe1 := run code rngJt (cuts rng) (pe1 rng).i (pe1 rng).S

sym_walk wPeA := run code rngJt (cuts rng) (peA rng).i (peA rng).S

sym_walk wM1S := run code rngJt (cuts rng) (m1S rng).i (m1S rng).S

sym_walk wM1A := run code rngJt (cuts rng) (m1A rng).i (m1A rng).S

sym_walk wM2S := run code rngJt (cuts rng) (m2S rng).i (m2S rng).S

sym_walk wM2A := run code rngJt (cuts rng) (m2A rng).i (m2A rng).S

sym_walk wTES := run code rngJt (cuts rng) (tES rng).i (tES rng).S

sym_walk wTEA := run code rngJt (cuts rng) (tEA rng).i (tEA rng).S

sym_walk wTCS := run code rngJt (cuts rng) (tCS rng).i (tCS rng).S

sym_walk wTCA := run code rngJt (cuts rng) (tCA rng).i (tCA rng).S

sym_walk wFs0 := run code rngJt (cuts rng) (fs0 rng).i (fs0 rng).S

sym_walk wFsA := run code rngJt (cuts rng) (fsA rng).i (fsA rng).S

sym_walk wRq := run code rngJt (cuts rng) (rq rng).i (rq rng).S

sym_walk wE1S := run code rngJt (cuts rng) (e1S rng).i (e1S rng).S

sym_walk wE1A := run code rngJt (cuts rng) (e1A rng).i (e1A rng).S

sym_walk wE2S := run code rngJt (cuts rng) (e2S rng).i (e2S rng).S

sym_walk wE2A := run code rngJt (cuts rng) (e2A rng).i (e2A rng).S

sym_walk wUES := run code rngJt (cuts rng) (uES rng).i (uES rng).S

sym_walk wUEA := run code rngJt (cuts rng) (uEA rng).i (uEA rng).S

sym_walk wUCS := run code rngJt (cuts rng) (uCS rng).i (uCS rng).S

sym_walk wUCA := run code rngJt (cuts rng) (uCA rng).i (uCA rng).S

sym_walk wFe0 := run code rngJt (cuts rng) (fe0 rng).i (fe0 rng).S

sym_walk wFeA := run code rngJt (cuts rng) (feA rng).i (feA rng).S

/-! ## The code -/

/-- The ancestor test's condition, `!is_less(ancestor, pivot)`: the pivot's start (region 1) at most the ancestor
pivot's (region 2). -/
def anC : SBool := .not (.cmp .ult .W64 (.load 2 0 8) (.load 1 0 8))

theorem hanC [Kraken.Labels] (E : Env) : anC.eval E = true ↔
    (fun x y : Nat × Nat => x.1 ≤ y.1) ((E.load 1 0 8).toNat, (E.load 1 8 8).toNat)
      ((E.load 2 0 8).toNat, (E.load 2 8 8).toNat) := by
  show (!(SBool.cmp .ult .W64 (.load 2 0 8) (.load 1 0 8)).eval E) = true ↔ _
  rw [ev_ult]
  by_cases h : ((Sym.load 2 0 8).eval E).toNat < ((Sym.load 1 0 8).eval E).toNat
  · rw [decide_eq_true h]
    exact ⟨fun h' => (nomatch h'), fun h' => absurd h (Nat.not_lt.mpr h')⟩
  · rw [decide_eq_false h]
    exact ⟨fun _ => Nat.not_lt.mp h, fun _ => rfl⟩

/-- `is_less(x, p)` by `start`, the pivot's start ghost `33`: the bit `1` or `0`. -/
def bitR (x0 : Sym) : Sym := .ite (.cmp .ult .W64 x0 (.var 33)) (.lit 1) (.lit 0)

/-- The count after a turn: plus `is_less(x, p)` (a byte, or the second turn's sum of the two bits), or minus
`is_less(p, x)` from one more. -/
def cntOk (eq : Bool) (k x0 _x1 k' : Sym) : Bool :=
  if eq then
    k' == .bin .sub .W64 (.bin .sub .W64 k (.lit (2 ^ 64 - 1))) (.ite (.cmp .ult .W64 (.var 33) x0) (.lit 1) (.lit 0))
  else
    k' == .bin .add .W64 k (.bin .merge .W8 (.lit 0) (bitR x0)) || k' == .bin .add .W64 k (bitR x0) ||
      (k == .bin .add .W64 (.var 30) (.var 48) && k' == .bin .add .W64 (.bin .add .W64 (.var 48) (.var 30)) (bitR x0))

theorem merge_bit (c : Prop) [Decidable c] :
    BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if c then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) =
      if c then BitVec.ofNat 64 1 else BitVec.ofNat 64 0 := by
  by_cases h : c <;> simp only [h, ↓reduceIte] <;> decide

theorem ev_ult [Kraken.Labels] {E : Env} {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x)
    (hb : b.eval E = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (Sym.ite (.cmp .ult .W64 a b) (.lit 1) (.lit 0)).eval E =
      if x < y then BitVec.ofNat 64 1 else BitVec.ofNat 64 0 := by
  simp only [Sym.eval, SBool.eval, ha, hb, Coarsen.ult64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy, decide_eq_true_eq]

theorem hcnt [Kraken.Labels] (E : Env) (eq : Bool) (k x0 x1 k' : Sym) (p x : Nat × Nat) (h : cntOk eq k x0 x1 k' = true)
    (hp : PivW false E.vars p) (h0 : x0.eval E = BitVec.ofNat 64 x.1) (_ : x1.eval E = BitVec.ofNat 64 x.2)
    (hx0 : x.1 < 2 ^ 64) (_ : x.2 < 2 ^ 64) (hp0 : p.1 < 2 ^ 64) (_ : p.2 < 2 ^ 64) :
    (k'.eval E = k.eval E + 1 ∧ (if eq then x.1 ≤ p.1 else ¬p.1 ≤ x.1)) ∨
      (k'.eval E = k.eval E ∧ ¬(if eq then x.1 ≤ p.1 else ¬p.1 ≤ x.1)) := by
  have hb : (bitR x0).eval E = if x.1 < p.1 then BitVec.ofNat 64 1 else BitVec.ofNat 64 0 :=
    ev_ult h0 hp.1 hx0 hp0
  cases eq
  · simp only [cntOk, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
    have key : ∀ y : BitVec 64, k'.eval E = k.eval E + y → y = (if x.1 < p.1 then BitVec.ofNat 64 1 else
        BitVec.ofNat 64 0) → (k'.eval E = k.eval E + 1 ∧ ¬p.1 ≤ x.1) ∨ (k'.eval E = k.eval E ∧ ¬¬p.1 ≤ x.1) :=
      fun y he hy => by
        subst hy
        by_cases hl : x.1 < p.1
        · left; rw [ite_eq_left hl] at he; exact ⟨he, by omega⟩
        · right; rw [ite_eq_right hl, BitVec.add_zero] at he; exact ⟨he, by omega⟩
    rcases h with (rfl | rfl) | ⟨rfl, rfl⟩
    · refine key _ (ev_add _ _) ?_
      show BinOp.apply .merge .W8 (BitVec.ofNat 64 0) ((bitR x0).eval E) = _
      rw [hb, merge_bit]
    · exact key _ (ev_add _ _) hb
    · refine key _ ?_ hb
      rw [ev_add, ev_add, ev_add, BitVec.add_comm (Sym.eval E (.var 48))]
  · simp only [cntOk, ↓reduceIte, beq_iff_eq] at h ⊢
    subst h
    have hb' := ev_ult (E := E) (a := .var 33) (b := x0) hp.1 h0 hp0 hx0
    show (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (k.eval E) (BitVec.ofNat 64 (2 ^ 64 - 1)))
      ((Sym.ite (.cmp .ult .W64 (.var 33) x0) (.lit 1) (.lit 0)).eval E) = _ ∧ _) ∨
      (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (k.eval E) (BitVec.ofNat 64 (2 ^ 64 - 1)))
      ((Sym.ite (.cmp .ult .W64 (.var 33) x0) (.lit 1) (.lit 0)).eval E) = _ ∧ _)
    rw [hb', Coarsen.sub64, Coarsen.sub64, show BitVec.ofNat 64 (2 ^ 64 - 1) = -1 by decide]
    by_cases hl : p.1 < x.1
    · right; rw [ite_eq_left hl]; exact ⟨by rw [BitVec.sub_neg]; exact BitVec.add_sub_cancel _ _, by omega⟩
    · left; rw [ite_eq_right hl, BitVec.sub_zero, BitVec.sub_neg]; exact ⟨rfl, by omega⟩

/-! ## The edges -/

theorem okFs0Rq1 :
    callOk2 (σOf (rq rng) wFs0.S1 []) [] [] (fs0 rng) (rq rng) 1 wFs0.S1 (limOf (fs0 rng)) [] [] = true := by
  decide +kernel
theorem okFsARq1 :
    callOk2 (σOf (rq rng) wFsA.S1 []) [] [] (fsA rng) (rq rng) 1 wFsA.S1 (limOf (fsA rng)) [(1, 0, 16)] [] = true := by
  decide +kernel
theorem okRqLp0 : edgeOk2 (σOf (lp rng) wRq.S0) (rq rng) (lp rng) 1 wRq.S0 (limOf (rq rng)) = true := by
  decide +kernel
theorem okRqSs0 : edgeOk2 (σOf (ss rng) wRq.S0) (rq rng) (ss rng) 1 wRq.S0 (limOf (rq rng)) = true := by
  decide +kernel
theorem okFe0Ss0 : edgeOk2 (σOf (ss rng) wFe0.S0) (fe0 rng) (ss rng) 1 wFe0.S0 (limOf (fe0 rng)) = true := by
  decide +kernel
theorem okFe0Lp0 : edgeOk2 (σOf (lp rng) wFe0.S0) (fe0 rng) (lp rng) 1 wFe0.S0 (limOf (fe0 rng)) = true := by
  decide +kernel
theorem okFeASs0 : edgeOk2 (σOf (ss rng) wFeA.S0) (feA rng) (ss rng) 1 wFeA.S0 (limOf (feA rng)) = true := by
  decide +kernel
theorem okFeALp0 : edgeOk2 (σOf (lp rng) wFeA.S0) (feA rng) (lp rng) 1 wFeA.S0 (limOf (feA rng)) = true := by
  decide +kernel

/-- **The code**, by its walks. -/
def C : Code rng where
  code := code
  jt := rngJt
  lH := heapsortRangeLabel
  lM := median3RangeLabel
  lQ := quicksortRangeLabel
  Le := fun x y => x.1 ≤ y.1
  le_trans := fun _ _ _ => Nat.le_trans
  le_total := fun a b => Nat.le_total a.1 b.1
  anC := anC
  hanC := hanC
  wE := ⟨_, _, wEntry, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  wLp := ⟨_, wLp, by decide +kernel⟩
  wM3 := ⟨_, wM3, by decide +kernel⟩
  wAn := ⟨_, wAn, by decide +kernel⟩
  wAnB := ⟨_, wAnB, by decide +kernel⟩
  cntOk := cntOk
  pw2 := false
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

end ProverAsm.Bus.X64.Sort.QsK.Range
