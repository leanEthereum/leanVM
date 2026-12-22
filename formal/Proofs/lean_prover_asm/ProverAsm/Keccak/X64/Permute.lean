module

public import ProverAsm.Keccak.X64.RoundB
public import ProverAsm.Keccak.X64.RoundC
public import ProverAsm.Keccak.X64.Rebase

/-!
# The 4-way Keccak-f of `hash_many_from_state_uninit`, on the machine

The loop runs `RoundA` and `RoundB` for `k < 11`, each run's start rebased on the machine the run
before reached (`Rebase`), then the block after it runs `RoundC`. `LoopAt p env₀ A k`: the machine
is at the loop's head in iteration `k` (after it, at `k = 11`), as `startA k` describes over some
environment with `env₀`'s regions and round constants (`RcOk`), its lanes the first `2 k` rounds
of the input lanes `A` (`rounds`), its parities theirs.

- `iter_spec`: from iteration `k < 11` the machine reaches iteration `k + 1`;
- `permute_spec`: from the loop's head, with the input lanes and their parities, the machine runs
  the loop and the block after it, and the output holds the first four lanes of `keccakF1600` of
  each of the four states, the 32 bytes of state `j` from `32 * j`, which is what
  `hash_many_from_state_uninit` reads of the permutation.
-/

namespace ProverAsm.Keccak.X64

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak
open Kraken (label!)

@[expose] public section

/-- A round of the 4-way model, from its input's parities. -/
def stepR (a : Vector (Vector UInt64 4) 25) (rc : UInt64) : Vector (Vector UInt64 4) 25 :=
  (round avx2Ops 5 a a (parities avx2Ops a) rc).1

/-- The first `n` rounds of the 4-way model. -/
def rounds (A : Vector (Vector UInt64 4) 25) (n : Nat) : Vector (Vector UInt64 4) 25 :=
  (keccakRC.take n).foldl stepR A

/-- The round constants in region 1, rustc's table, the first 22 of them (the loop's). -/
def RcOk [Kraken.Labels] (env : Env) : Prop :=
  ∀ i < 22, env.load 1 (8 * i) 8 = (keccakRC.getD i 0).toBitVec

/-- The machine at the loop's head in iteration `k` (`k < 11`), or after the loop (`k = 11`). -/
def LoopAt [Host] (p : Nat) (env₀ : Env) (A : Vector (Vector UInt64 4) 25) (k : Nat)
    (st : MachineState) : Prop :=
  ∃ env : Env, env.regions = env₀.regions ∧ env.WFRo ∧ RcOk env ∧ Match env (startA k) st.data ∧
    st.pc = Host.addrOf (p + if k < 11 then loopOff else postOff) ∧
    lanesV env inLoc = rounds A (2 * k) ∧ parV env = parities avx2Ops (lanesV env inLoc)

end

/-! ## The model -/

theorem proj_foldl_stepR (l : Fin 4) :
    ∀ (rcs : List UInt64) (A : Vector (Vector UInt64 4) 25),
      proj l (rcs.foldl stepR A) = rcs.foldl roundLanes (proj l A)
  | [], _ => rfl
  | rc :: rcs, A => by
    rw [List.foldl_cons, List.foldl_cons, proj_foldl_stepR l rcs, stepR, round_proj_fst,
      parities_proj, round_u64_fst]

theorem take_succ_rc : ∀ n < 24, keccakRC.take (n + 1) = keccakRC.take n ++ [keccakRC.getD n 0] := by
  decide

theorem rounds_succ (A : Vector (Vector UInt64 4) 25) {n : Nat} (h : n < 24) :
    rounds A (n + 1) = stepR (rounds A n) (keccakRC.getD n 0) := by
  rw [rounds, take_succ_rc n h, List.foldl_append]
  rfl

/-- **The rounds are `keccakF1600` of each state.** -/
theorem rounds_24 (A : Vector (Vector UInt64 4) 25) (l : Fin 4) :
    proj l (stepR (stepR (rounds A 22) (keccakRC.getD 22 0)) (keccakRC.getD 23 0)) =
      keccakF1600 (proj l A) := by
  rw [← rounds_succ A (by decide), ← rounds_succ A (by decide), rounds, proj_foldl_stepR,
    keccakF1600_eq_foldl]
  rfl

/-! ## From one run to the next -/

section

variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

theorem rcOk_envOf (hm : Match env S m) (hwf : env.WFRo) (hreg : S.regions[1]? = some 192)
    (hl : ∀ i < 22, loadSym S.mem 1 (8 * i) 8 = .load 1 (8 * i) 8) (h : RcOk env) :
    RcOk (envOf env m) := by
  intro i hi
  obtain ⟨b, hb⟩ := hm.regions 1 192 hreg
  rw [load_envOf hm hwf hb (by omega) (by omega), hl i hi]
  exact h i hi

theorem lanesV_envOf (hm : Match env S m) (hwf : env.WFRo) {L : Vector Loc 25}
    (hL : ∀ i (h : i < 25), locOk S L[i] = true) :
    lanesV (envOf env m) L =
      Vector.ofFn fun i => Vector.ofFn fun j => UInt64.ofBitVec ((outSym S j L[i]).eval env) := by
  apply Vector.ext; intro i hi; apply Vector.ext; intro j hj
  simp only [lanesV, Vector.getElem_ofFn]
  exact congrArg _ (eval_inSym_envOf hm hwf (hL i hi) hj)

omit [Kraken.Labels] in
/-- Lanes whose values are a model's, as `UInt64`s. -/
theorem ofFn_eq {V : Vector (Vector UInt64 4) 25} {g : Fin 25 → Fin 4 → BitVec 64}
    (h : ∀ (i : Fin 25) (j : Fin 4), g i j = (V[i][j]).toBitVec) :
    (Vector.ofFn fun i => Vector.ofFn fun j => UInt64.ofBitVec (g i j)) = V := by
  apply Vector.ext; intro i hi; apply Vector.ext; intro j hj
  simp only [Vector.getElem_ofFn, h ⟨i, hi⟩ ⟨j, hj⟩]
  rfl

end

/-! ## The loop -/

theorem blkA_length : blkA.length = 191 := by
  rw [blkA, List.length_take, loopBlk_length]
  rfl

theorem blkB_length : blkB.length = 251 := by
  rw [blkB, List.length_drop, loopBlk_length]

theorem postOff_eq : postOff = loopOff + 442 := by decide

/-- The loop's label is the loop's first directive. -/
theorem loopLabel_at [Host] {p : Nat} (hp : Placed code p) :
    label! loopLabel = Host.addrOf (p + loopOff) := by
  have h := (List.isInfixAt_iff_getElem?.mp loopBlk_in_code) 0 (by rw [loopBlk_length]; decide)
  have h0 : loopBlk[0]'(by rw [loopBlk_length]; decide) = .label loopLabel := rfl
  rw [h0, Nat.add_zero] at h
  exact Placed.label hp h

/-- **An iteration of the loop**: from its head in iteration `k < 11`, the machine reaches the
head of iteration `k + 1` (after the loop at `k = 10`), two rounds further. -/
theorem iter_spec [Host] {p : Nat} (hp : Placed code p) {env₀ : Env}
    {A : Vector (Vector UInt64 4) 25} {k : Nat} (hk : k < 11) {st : MachineState}
    (h : LoopAt p env₀ A k st) : Eventually (step1 Host.exe) (LoopAt p env₀ A (k + 1)) st := by
  obtain ⟨env, hreg, hwf, hrc, hm, hpc, hL, hP⟩ := h
  obtain ⟨m, pc⟩ := st
  simp only [hk, ↓reduceIte] at hpc
  subst hpc
  obtain ⟨hAB, hlocA, hregA, hldA⟩ := chainA k hk
  obtain ⟨hBA, hlocB, hpar, hregB, hldB⟩ := chainB k hk
  have hrc0 : env.load 1 (16 * k) 8 = (keccakRC.getD (2 * k) 0).toBitVec := by
    rw [show 16 * k = 8 * (2 * k) by omega]; exact hrc _ (by omega)
  refine (specA hp hk hwf hm).bind fun s1 ⟨hm1, hpc1⟩ => ?_
  obtain ⟨d1, pc1⟩ := s1
  simp only [blkA_length] at hpc1
  subst hpc1
  have hwf1 := wfRo_envOf hm1 hwf
  have hrc1 := rcOk_envOf hm1 hwf hregA hldA hrc
  have hL1 : lanesV (envOf env d1) outLoc = stepR (lanesV env inLoc) (keccakRC.getD (2 * k) 0) := by
    rw [lanesV_envOf hm1 hwf hlocA]
    refine ofFn_eq fun i j => ?_
    simp only [Fin.getElem_fin]
    rw [lanesA env hk hrc0 j i i.isLt, hP]
    rfl
  have hrc1' : (envOf env d1).load 1 (16 * k + 8) 8 = (keccakRC.getD (2 * k + 1) 0).toBitVec := by
    rw [show 16 * k + 8 = 8 * (2 * k + 1) by omega]; exact hrc1 _ (by omega)
  refine (specB hp hk hwf1 (rebase hm1 hwf hAB)).mono fun s2 ⟨hm2, hpc2⟩ => ?_
  have hB : roundBV (envOf env d1) (keccakRC.getD (2 * k + 1) 0) =
      round avx2Ops 5 (stepR (lanesV env inLoc) (keccakRC.getD (2 * k) 0))
        (stepR (lanesV env inLoc) (keccakRC.getD (2 * k) 0))
        (parities avx2Ops (stepR (lanesV env inLoc) (keccakRC.getD (2 * k) 0)))
        (keccakRC.getD (2 * k + 1) 0) := by
    rw [roundBV, hL1]
  have hL2 : lanesV (envOf (envOf env d1) s2.data) inLoc = rounds A (2 * (k + 1)) := by
    rw [lanesV_envOf hm2 hwf1 hlocB, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      rounds_succ A (by omega), rounds_succ A (by omega), ← hL]
    refine ofFn_eq fun i j => ?_
    simp only [Fin.getElem_fin]
    rw [lanesB _ hk hrc1' j i i.isLt, hB]
    rfl
  refine ⟨envOf (envOf env d1) s2.data, hreg, wfRo_envOf hm2 hwf1,
    rcOk_envOf hm2 hwf1 hregB hldB hrc1, rebase hm2 hwf1 hBA, ?_, hL2, ?_⟩
  · simp only [PcOk, exitB, SBool.eval] at hpc2
    rw [hpc2]
    by_cases h10 : k = 10
    · subst h10
      simp [blkB_length, postOff_eq, Nat.add_assoc]
    · have h11 : k + 1 < 11 := by omega
      simp only [bne_iff_ne, ne_eq, h10, not_false_eq_true, ↓reduceIte, h11]
      exact loopLabel_at hp
  · apply Vector.ext; intro x hx; apply Vector.ext; intro j hj
    obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp (hpar x hx)
    have := parsB (envOf env d1) hk hrc1' ⟨j, hj⟩ x hx
    rw [hls, Option.getD_some] at this
    simp only [parV, Vector.getElem_ofFn, Fin.getElem_fin]
    rw [vreg_envOf hm2 hls (by omega), this, hL2, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      rounds_succ A (by omega), rounds_succ A (by omega), ← hL, hB]
    rfl

/-- **The loop**: from its head with the input lanes `A`, the machine reaches each iteration's
head and the end of the loop. -/
theorem loop_spec [Host] {p : Nat} (hp : Placed code p) {env₀ : Env}
    {A : Vector (Vector UInt64 4) 25} {st : MachineState} (h : LoopAt p env₀ A 0 st) :
    ∀ k ≤ 11, Eventually (step1 Host.exe) (LoopAt p env₀ A k) st
  | 0, _ => .done _ h
  | k + 1, hk => (loop_spec hp h k (by omega)).bind fun _ h' => iter_spec hp (by omega) h'

/-- **The 4-way Keccak-f of `hash_many_from_state_uninit`**: from the loop's head, its input
lanes at `inLoc` (lane `i` of state `j`, `proj j (lanesV env inLoc)` state `j`) and their column
parities in `parReg`, the machine runs the loop and the block after it. At the block's end it is
what the executor computed over some environment with the same regions, and the output (region 6)
holds lane `i < 4` of `keccakF1600` of state `j` at `32 * j + 8 * i`. -/
public theorem permute_spec [Host] {p : Nat} (hp : Placed code p) {env : Env} (hwf : env.WFRo)
    (hrc : RcOk env) {m : MachineData} (hm : Match env (startA 0) m)
    (hpar : parV env = parities avx2Ops (lanesV env inLoc)) :
    Eventually (step1 Host.exe) (fun st => ∃ env' : Env, env'.regions = env.regions ∧
      env'.WFRo ∧ Match env' outC st.data ∧
      PcOk env' exitC (Host.addrOf (p + postOff + postBlk.length)) st ∧
      ∀ (j : Fin 4) (i : Nat) (hi : i < 4),
        Mem.loadInt st.data.dmem (env.base 6 + BitVec.ofNat 64 (32 * j + 8 * i)) 8 =
          some (((keccakF1600 (proj j (lanesV env inLoc)))[i]'(by omega)).toNat : Int))
      ⟨m, Host.addrOf (p + loopOff)⟩ := by
  have h0 : LoopAt p env (lanesV env inLoc) 0 ⟨m, Host.addrOf (p + loopOff)⟩ :=
    ⟨env, rfl, hwf, hrc, hm, rfl, rfl, hpar⟩
  refine (loop_spec hp h0 11 (Nat.le_refl 11)).bind fun s ⟨env', hreg, hwf', _, hm', hpc, hL, hP⟩ => ?_
  obtain ⟨d, pc⟩ := s
  simp only [Nat.lt_irrefl, ↓reduceIte] at hpc
  subst hpc
  refine (specC hp hwf' hm').mono fun st ⟨hmC, hpcC⟩ => ⟨env', hreg, hwf', hmC, hpcC, ?_⟩
  intro j i hi
  obtain ⟨b, hb⟩ := hm'.regions 6 128 rfl
  have hbase : env.base 6 = b := Env.base_eq (hreg ▸ hb)
  rw [hbase, (hmC.loadSym_ro hwf' hb (by omega) (by omega)).1, lanesC env' j hi]
  have hC : roundCV env' = stepR (stepR (rounds (lanesV env inLoc) 22) (keccakRC.getD 22 0))
      (keccakRC.getD 23 0) := by
    rw [roundCV, hP, hL]
    rfl
  rw [hC, ← proj_getElem, rounds_24]
  rfl

end ProverAsm.Keccak.X64
