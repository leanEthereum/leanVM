module

public import ProverAsm.Bus.X64.Sort.Sort8K.UUCuts
public import ProverAsm.Bus.X64.Sort.Sort8K.UUSem
public import ProverAsm.Bus.X64.Sort.Sort8K.Merge
public import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt3
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import ProverAsm.Contract.Sort.Unstable
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.Sort8K.UUCuts
public meta import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt3

/-!
# `sort8_stable<(usize, usize)>`

As the ingested code `ProverX64V3Clmul.Std.UsizeUsizeLt3.code`: 16-byte elements compared lexicographically
(`UUCuts`). Its walks, the writes they find (`wrB1`, ...), what its edges compute (`M`, by `UUSem`), and its
contract (`sort8_spec`).
-/

namespace ProverAsm.Bus.X64.Sort.Sort8K.UU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverAsm.Model.Sort (LexLe)
open ProverX64V3Clmul.Std.UsizeUsizeLt3

set_option Elab.async false

@[expose] public section

sym_walk wE := run code (jumpTable code) (cuts shape) 0 entry.S

sym_walk wA1 := run code (jumpTable code) (cuts shape) shape.iA1 (a1 shape).S

sym_walk wB1 := run code (jumpTable code) (cuts shape) shape.iB1 (b1 shape).S

sym_walk wA2 := run code (jumpTable code) (cuts shape) shape.iA2 (a2 shape).S

sym_walk wB2 := run code (jumpTable code) (cuts shape) shape.iB2 (b2 shape).S

sym_walk wM1 := run code (jumpTable code) (cuts shape) (shape.iM 1) (cm shape 1).S

sym_walk wM2 := run code (jumpTable code) (cuts shape) (shape.iM 2) (cm shape 2).S

sym_walk wM3 := run code (jumpTable code) (cuts shape) (shape.iM 3) (cm shape 3).S

/-! ## The checks, by the kernel on the walks' states -/

theorem okE : edgeOkF 18 (σA 0) entry (a1 shape) 4 wE.S0 (frW ++ []) = true := by decide +kernel
theorem okA1 : edgeOkF 18 (σB 0) (a1 shape) (b1 shape) 4 wA1.S0 (frW ++ []) = true := by decide +kernel
theorem okB1 : edgeOkF 18 (σA 64) (b1 shape) (a2 shape) 4 wB1.S0 (frW ++ [(3, 0, 64)]) = true := by
  decide +kernel
theorem okA2 : edgeOkF 18 (σB 64) (a2 shape) (b2 shape) 4 wA2.S0 (frW ++ []) = true := by decide +kernel
theorem okB2 : edgeOkF 18 σM1 (b2 shape) (cm shape 1) 3 wB2.S0
    (frW ++ [(3, 64, 128), (2, 0, 16), (2, 112, 128)]) = true := by decide +kernel
theorem okM1 : edgeOkF 18 σM (cm shape 1) (cm shape 2) 3 wM1.S0 (frW ++ [(1, 16, 32), (1, 96, 112)]) = true := by
  decide +kernel
theorem okM2 : edgeOkF 18 σM (cm shape 2) (cm shape 3) 3 wM2.S0 (frW ++ [(1, 32, 48), (1, 80, 96)]) = true := by
  decide +kernel
/-- **The code**, by its walks. -/
def W : Walks shape where
  code := code
  jt := jumpTable code
  l := sort8UULabel
  σA := σA
  σB := σB
  σM1 := σM1
  σM12 := σM
  σM23 := σM
  sE := wE.S0
  sA1 := wA1.S0
  sB1 := wB1.S0
  sA2 := wA2.S0
  sB2 := wB2.S0
  sM1 := wM1.S0
  sM2 := wM2.S0
  wE := ⟨wE, okE⟩
  wA1 := ⟨wA1, okA1⟩
  wB1 := ⟨wB1, okB1⟩
  wA2 := ⟨wA2, okA2⟩
  wB2 := ⟨wB2, okB2⟩
  wM1 := ⟨wM1, okM1⟩
  wM2 := ⟨wM2, okM2⟩
  wM3 := ⟨_, wM3, by decide +kernel⟩

/-! ## The writes the walks find -/

theorem wrB1 : wrOk 3 wB1.S0 (runW 0) = true := by decide +kernel
theorem wrB2 : wrOk 3 wB2.S0 (runW 64) = true := by decide +kernel
theorem wrB2m : wrOk 2 wB2.S0 (m1fW ++ m1bW) = true := by decide +kernel
theorem wrM1 : wrOk 1 wM1.S0 (upW 16 ++ downW 96) = true := by decide +kernel
theorem wrM2 : wrOk 1 wM2.S0 (upW 32 ++ downW 80) = true := by decide +kernel

/-- The last walk's leaves: the return writing the last steps', or the panic block under `condL` or `condR`. -/
theorem last3 : ∃ lv, run code (jumpTable code) (cuts shape) (shape.iM 3) (cm shape 3).S = some lv ∧
    lv.all (lastChk shape (upW 48 ++ downW 64) [condL, condR]) = true :=
  ⟨_, wM3, by decide +kernel⟩

/-- `W`'s code and jump table, by `simp`: the elaborator's unifier unfolds the table. -/
theorem code_eq : W.code = ProverX64V3Clmul.Std.UsizeUsizeLt3.code := by simp only [W]
theorem jt_eq : W.jt = jumpTable ProverX64V3Clmul.Std.UsizeUsizeLt3.code := by simp only [W]

theorem lastM : ∃ lv, run W.code W.jt (cuts shape) (cm shape 3).i (cm shape 3).S = some lv ∧
    ∀ lf ∈ lv, LastSem ltUU (s := shape) lf := by
  obtain ⟨lv, h1, h2⟩ := last3
  rw [code_eq, jt_eq]
  refine ⟨lv, h1, last_of (fun _ h => step_of h) (fun c hc _ _ _ h => ?_) h2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  exacts [condL_met h, condR_met h]

/-- **What the edges compute**: `is_less` the strict part of `LexLe`. -/
def M : Sem W where
  lt := ltUU
  Le := LexLe
  hlt := ltOf
  sigA0 _ := sigA rfl
  sigA4 _ := sigA rfl
  sigB0 _ := sigB0
  sigB4 _ := sigB4
  runB1 := run_of wrB1
  runB2 := run_of wrB2
  copyM1 := m1_of wrB2m
  sigM1 _ := sigM1
  alM1 := alM1
  sigM12 _ := sigM
  sigM23 _ := sigM
  alM12 g d d' ret ret' _ := alM (j := 1) (by decide) g d d' ret ret'
  alM23 g d d' ret ret' _ := alM (j := 2) (by decide) g d d' ret ret'
  copyM12 := step_of wrM1
  copyM23 := step_of wrM2
  last := lastM

/-- **`sort8_stable<(usize, usize)>` meets its contract**, with `40` bytes of stack. -/
theorem sort8_spec [Host] {rt : Runtime} {S k : Nat} (hp : Placed code k) (hS : 40 ≤ S) :
    Sort8Spec sort8UULabel rt S PairAt 16 LexLe :=
  Sort8K.sort8_spec M hp (hp.label (j := 0) rfl) hS

end

#guard_axioms sort8_spec

end ProverAsm.Bus.X64.Sort.Sort8K.UU
