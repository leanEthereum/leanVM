module

public import ProverAsm.Keccak.X64.Rebase
public import Elf.X64.Sym.Cfg.At
public import Elf.X64.Sym.Cfg.Acc

/-!
# A 4-way Keccak-f loop, run by run

What a loop of the 4-way Keccak-f carries from one symbolic run to the next (`Permute`,
`Full.Permute`): the model's rounds (`stepR`, `rounds`, `rounds_24` the whole permutation of each
state), rustc's round constants in region 1 (`RcOk`), and the lanes and round constants across a
rebase (`lanesV_envOf`, `rcOk_envOf`), and what the runs write (`sameOutside_lim`: memory outside
the ranges `lim` of the regions is as it was).
-/

namespace ProverAsm.Keccak.X64

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Keccak
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

@[expose] public section

/-- A round of the 4-way model, from its input's parities. -/
def stepR (a : Vector (Vector UInt64 4) 25) (rc : UInt64) : Vector (Vector UInt64 4) 25 :=
  (round avx2Ops 5 a a (parities avx2Ops a) rc).1

/-- The first `n` rounds of the 4-way model. -/
def rounds (A : Vector (Vector UInt64 4) 25) (n : Nat) : Vector (Vector UInt64 4) 25 :=
  (keccakRC.take n).foldl stepR A

/-- The first `n` round constants in region 1, rustc's table. -/
def RcOk [Kraken.Labels] (n : Nat) (env : Env) : Prop :=
  ∀ i < n, env.load 1 (8 * i) 8 = (keccakRC.getD i 0).toBitVec

end

/-! ## The model -/

public theorem proj_foldl_stepR (l : Fin 4) :
    ∀ (rcs : List UInt64) (A : Vector (Vector UInt64 4) 25),
      proj l (rcs.foldl stepR A) = rcs.foldl roundLanes (proj l A)
  | [], _ => rfl
  | rc :: rcs, A => by
    rw [List.foldl_cons, List.foldl_cons, proj_foldl_stepR l rcs, stepR, round_proj_fst,
      parities_proj, round_u64_fst]

public theorem take_succ_rc : ∀ n < 24, keccakRC.take (n + 1) = keccakRC.take n ++ [keccakRC.getD n 0] := by
  decide

public theorem rounds_succ (A : Vector (Vector UInt64 4) 25) {n : Nat} (h : n < 24) :
    rounds A (n + 1) = stepR (rounds A n) (keccakRC.getD n 0) := by
  rw [rounds, take_succ_rc n h, List.foldl_append]
  rfl

/-- **The rounds are `keccakF1600` of each state.** -/
public theorem rounds_24 (A : Vector (Vector UInt64 4) 25) (l : Fin 4) :
    proj l (stepR (stepR (rounds A 22) (keccakRC.getD 22 0)) (keccakRC.getD 23 0)) =
      keccakF1600 (proj l A) := by
  rw [← rounds_succ A (by decide), ← rounds_succ A (by decide), rounds, proj_foldl_stepR,
    keccakF1600_eq_foldl]
  rfl

/-! ## From one run to the next -/

section

variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

public theorem rcOk_envOf {n : Nat} (hn : n ≤ 24) (hm : Match env S m) (hwf : env.WFRo)
    (hreg : S.regions[1]? = some 192)
    (hl : ∀ i < n, loadSym S.mem 1 (8 * i) 8 = .load 1 (8 * i) 8) (h : RcOk n env) :
    RcOk n (envOf env m) := by
  intro i hi
  obtain ⟨b, hb⟩ := hm.regions 1 192 hreg
  rw [load_envOf hm hwf hb (by omega) (by omega), hl i hi]
  exact h i hi

public theorem lanesV_envOf (hm : Match env S m) (hwf : env.WFRo) {L : Vector Loc 25}
    (hL : ∀ i (h : i < 25), locOk S L[i] = true) :
    lanesV (envOf env m) L =
      Vector.ofFn fun i => Vector.ofFn fun j => UInt64.ofBitVec ((outSym S j L[i]).eval env) := by
  apply Vector.ext; intro i hi; apply Vector.ext; intro j hj
  simp only [lanesV, Vector.getElem_ofFn]
  exact congrArg _ (eval_inSym_envOf hm hwf (hL i hi) hj)

omit [Kraken.Labels] in
/-- Ranges of regions read in another environment with the same regions. -/
public theorem inLim_regions {env env' : Env} (h : env.regions = env'.regions)
    {lim : List (Nat × Nat × Nat)} {a : BitVec 64} (ha : Cfg.InLim env lim a) : Cfg.InLim env' lim a := by
  unfold Cfg.InLim at ha ⊢
  rwa [← h]

/-- **The frame of a run, by ranges**, under `Env.WFRo`: memory outside the ranges of `lim` is
`env.mem0`'s. -/
public theorem sameOutside_lim (hm : Match env S m) (hwf : env.WFRo) {lim : List (Nat × Nat × Nat)}
    (h : writesWithin S lim = true) : SameOutside env.mem0 m.dmem (Cfg.InLim env lim) := by
  refine (hm.sameOutside_ro hwf).mono fun a ⟨w, hw, b, sz, hb, h1, h2⟩ => ?_
  obtain ⟨p, hp, hpw⟩ := List.any_eq_true.mp (List.all_eq_true.mp h w hw)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpw
  obtain ⟨⟨hr, hlo⟩, hle⟩ := hpw
  exact ⟨p, hp, b, sz, hr ▸ hb, by omega, by omega⟩

/-- **A run from a state with no writes**: the machine before it is `env.mem0`, and after it the
bytes it had stay mapped and the bytes outside `lim` are as they were. -/
public theorem frame_run {T : SState} {m' : MachineData} (hm0 : Match env T m) (hT : T.mem = [])
    (hm : Match env S m') (hwf : env.WFRo) {lim : List (Nat × Nat × Nat)}
    (h : writesWithin S lim = true) :
    Kept m.dmem m'.dmem ∧ SameOutside m.dmem m'.dmem (Cfg.InLim env lim) := by
  rw [hm0.dmem_eq_ro hwf hT]
  exact ⟨hm.kept_ro hwf, sameOutside_lim hm hwf h⟩

omit [Kraken.Labels] in
/-- Lanes whose values are a model's, as `UInt64`s. -/
public theorem ofFn_eq {V : Vector (Vector UInt64 4) 25} {g : Fin 25 → Fin 4 → BitVec 64}
    (h : ∀ (i : Fin 25) (j : Fin 4), g i j = (V[i][j]).toBitVec) :
    (Vector.ofFn fun i => Vector.ofFn fun j => UInt64.ofBitVec (g i j)) = V := by
  apply Vector.ext; intro i hi; apply Vector.ext; intro j hj
  simp only [Vector.getElem_ofFn, h ⟨i, hi⟩ ⟨j, hj⟩]
  rfl

end

end ProverAsm.Keccak.X64
