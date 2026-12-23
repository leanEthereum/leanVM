module

public import ProverAsm.Keccak.X64.RoundB
public import ProverAsm.Keccak.X64.RoundC
public import ProverAsm.Keccak.X64.Chain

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

/-- The machine at the loop's head in iteration `k` (`k < 11`), or after the loop (`k = 11`). -/
def LoopAt [Host] (p : Nat) (env₀ : Env) (d₀ : DataMem) (A : Vector (Vector UInt64 4) 25) (k : Nat)
    (st : MachineState) : Prop :=
  ∃ env : Env, env = (if k = 0 then env₀ else envOf env₀ st.data) ∧ env.regions = env₀.regions ∧
    env.WFRo ∧ RcOk 22 env ∧ Match env (startA k) st.data ∧
    st.pc = Host.addrOf (p + if k < 11 then loopOff else postOff) ∧
    lanesV env inLoc = rounds A (2 * k) ∧ parV env parReg = parities avx2Ops (lanesV env inLoc) ∧
    Kept d₀ st.data.dmem ∧ SameOutside d₀ st.data.dmem (Cfg.InLim env₀ loopLim) ∧
    st.data.df = env₀.df ∧ ∀ r ∈ keepRegs, st.data.regs.get64 r = env₀.regs r

end

/-! ## The loop -/

/-- The loop's head leaves the registers of `keepRegs` atoms. -/
theorem startA_reg {k : Nat} {r : Reg64} (hr : r ∈ keepRegs) : (startA k).reg r = some (.reg r) := by
  simp only [keepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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
theorem iter_spec [Host] {p : Nat} (hp : Placed code p) {env₀ : Env} {d₀ : DataMem}
    {A : Vector (Vector UInt64 4) 25} {k : Nat} (hk : k < 11) {st : MachineState}
    (h : LoopAt p env₀ d₀ A k st) :
    Eventually (step1Env env₀ Host.exe) (LoopAt p env₀ d₀ A (k + 1)) st := by
  obtain ⟨env, henv, hreg, hwf, hrc, hm, hpc, hL, hP, hkept, hso, hdf, hkr⟩ := h
  have hro : env.roRegions = env₀.roRegions := by split at henv <;> subst henv <;> rfl
  obtain ⟨m, pc⟩ := st
  simp only [hk, ↓reduceIte] at hpc
  subst hpc
  obtain ⟨hAB, hlocA, hregA, hldA, hwA, hrA⟩ := chainA k hk
  obtain ⟨hBA, hlocB, hpar, hregB, hldB, hwB, hrB⟩ := chainB k hk
  have hrc0 : env.load 1 (16 * k) 8 = (keccakRC.getD (2 * k) 0).toBitVec := by
    rw [show 16 * k = 8 * (2 * k) by omega]; exact hrc _ (by omega)
  refine eventually_trans _ _ _ _ ((specA hp hk hwf hm).envCongr hreg hro) fun s1 ⟨hm1, hpc1⟩ => ?_
  obtain ⟨d1, pc1⟩ := s1
  simp only [blkA_length] at hpc1
  subst hpc1
  have hwf1 := wfRo_envOf hm1 hwf
  obtain ⟨hk1, hso1⟩ := frame_run hm rfl hm1 hwf hwA
  have hrc1 := rcOk_envOf (by decide) hm1 hwf hregA hldA hrc
  have hL1 : lanesV (envOf env d1) outLoc = stepR (lanesV env inLoc) (keccakRC.getD (2 * k) 0) := by
    rw [lanesV_envOf hm1 hwf hlocA]
    refine ofFn_eq fun i j => ?_
    simp only [Fin.getElem_fin]
    rw [lanesA env hk hrc0 j i i.isLt, hP]
    rfl
  have hrc1' : (envOf env d1).load 1 (16 * k + 8) 8 = (keccakRC.getD (2 * k + 1) 0).toBitVec := by
    rw [show 16 * k + 8 = 8 * (2 * k + 1) by omega]; exact hrc1 _ (by omega)
  refine (((specB hp hk hwf1 (rebase hm1 hwf hAB)).envCongr hreg hro).monoR) fun s2 ⟨hm2, hpc2⟩ => ?_
  obtain ⟨hk2, hso2⟩ := frame_run (rebase hm1 hwf hAB) rfl hm2 hwf1 hwB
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
  refine ⟨envOf (envOf env d1) s2.data, ?_, hreg, wfRo_envOf hm2 hwf1,
    rcOk_envOf (by decide) hm2 hwf1 hregB hldB hrc1, rebase hm2 hwf1 hBA, ?_, hL2, ?_,
    hkept.trans (hk1.trans hk2), ((hso.trans hso1).trans hso2).mono fun a h => ?_, ?_,
    fun r hr => ?_⟩
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    split at henv <;> subst henv <;> rfl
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
  · rcases h with (h | h) | h
    · exact h
    · exact inLim_regions hreg h
    · exact inLim_regions (env := envOf env d1) hreg h
  · have hedf : env.df = env₀.df := by
      split at henv <;> subst henv
      · rfl
      · exact hdf
    exact hm2.df.trans (hm1.df.trans hedf)
  · have hA := List.all_eq_true.mp hrA r hr
    have hB := List.all_eq_true.mp hrB r hr
    rw [beq_iff_eq] at hA hB
    rw [hm2.regs r _ hB, ← hkr r hr]
    show d1.regs.get64 r = m.regs.get64 r
    rw [hm1.regs r _ hA, hm.regs r (.reg r) (startA_reg hr)]

/-- **The loop**: from its head with the input lanes `A`, the machine reaches each iteration's
head and the end of the loop. -/
theorem loop_spec [Host] {p : Nat} (hp : Placed code p) {env₀ : Env} {d₀ : DataMem}
    {A : Vector (Vector UInt64 4) 25} {st : MachineState} (h : LoopAt p env₀ d₀ A 0 st) :
    ∀ k ≤ 11, Eventually (step1Env env₀ Host.exe) (LoopAt p env₀ d₀ A k) st
  | 0, _ => .done _ h
  | k + 1, hk => eventually_trans _ _ _ _ (loop_spec hp h k (by omega))
      fun _ h' => iter_spec hp (by omega) h'

/-- **The 4-way Keccak-f of `hash_many_from_state_uninit`**: from the loop's head, its input
lanes at `inLoc` (lane `i` of state `j`, `proj j (lanesV env inLoc)` state `j`) and their column
parities in `parReg`, the machine runs the loop and the block after it. At the block's end it is what
the executor computed over the atoms of the machine after the loop (`envOf env d`), and the output
(region 6) holds lane `i < 4` of `keccakF1600` of state `j` at `32 * j + 8 * i`; the bytes stay
mapped, only `postLim` (spill slots, the next group's slots and lanes, the output) is written, and the direction flag and, at the loop's end
(`d`), the registers of `keepRegs` and the bytes outside `loopLim` are kept. -/
public theorem permute_spec [Host] {p : Nat} (hp : Placed code p) {env : Env} (hwf : env.WFRo)
    (hrc : RcOk 22 env) {m : MachineData} (hm : Match env (startA 0) m)
    (hpar : parV env parReg = parities avx2Ops (lanesV env inLoc)) :
    Eventually (step1Env env Host.exe) (fun st => ∃ d : MachineData, (envOf env d).WFRo ∧
      Match (envOf env d) outC st.data ∧
      PcOk (envOf env d) exitC (Host.addrOf (p + postOff + postBlk.length)) st ∧
      (∀ (j : Fin 4) (i : Nat) (hi : i < 4),
        Mem.loadInt st.data.dmem (env.base 6 + BitVec.ofNat 64 (32 * j + 8 * i)) 8 =
          some (((keccakF1600 (proj j (lanesV env inLoc)))[i]'(by omega)).toNat : Int)) ∧
      Kept m.dmem st.data.dmem ∧ SameOutside m.dmem st.data.dmem (Cfg.InLim env postLim) ∧
      st.data.df = m.df ∧ (∀ r ∈ keepRegs, d.regs.get64 r = m.regs.get64 r) ∧
      SameOutside m.dmem d.dmem (Cfg.InLim env loopLim))
      ⟨m, Host.addrOf (p + loopOff)⟩ := by
  have h0 : LoopAt p env m.dmem (lanesV env inLoc) 0 ⟨m, Host.addrOf (p + loopOff)⟩ :=
    ⟨env, rfl, rfl, hwf, hrc, hm, rfl, rfl, hpar, Kept.refl _, SameOutside.refl _ _, hm.df,
      fun r hr => hm.regs r (.reg r) (startA_reg hr)⟩
  refine eventually_trans _ _ _ _ (loop_spec hp h0 11 (Nat.le_refl 11))
    fun s ⟨env', henv, hreg, hwf', _, hm', hpc, hL, hP, hk, hso, hdf, hkr⟩ => ?_
  obtain ⟨d, pc⟩ := s
  simp only [Nat.lt_irrefl, ↓reduceIte] at hpc
  subst hpc
  simp only [show (11 = 0) = False from by decide, ite_false] at henv
  subst henv
  refine ((specC hp hwf' hm').envCongr rfl rfl).monoR fun st ⟨hmC, hpcC⟩ => ⟨d, hwf', hmC, hpcC, ?_, ?_⟩
  · intro j i hi
    obtain ⟨b, hb⟩ := hm'.regions 6 128 rfl
    have hbase : env.base 6 = b := Env.base_eq (hreg ▸ hb)
    rw [hbase, (hmC.loadSym_ro hwf' hb (by omega) (by omega)).1, lanesC _ j hi]
    have hC : roundCV (envOf env d) = stepR (stepR (rounds (lanesV env inLoc) 22)
        (keccakRC.getD 22 0)) (keccakRC.getD 23 0) := by
      rw [roundCV, hP, hL]
      rfl
    rw [hC, ← proj_getElem, rounds_24]
    rfl
  · obtain ⟨hk2, hso2⟩ := frame_run hm' rfl hmC hwf' writesC
    refine ⟨hk.trans hk2, (hso.trans hso2).mono fun a h => ?_, hmC.df.trans (hdf.trans hm.df.symm),
      fun r hr => (hkr r hr).trans (hm.regs r (.reg r) (startA_reg hr)).symm, hso⟩
    rcases h with ⟨q, hq, h⟩ | h
    · exact ⟨q, List.mem_append_left _ hq, h⟩
    · exact inLim_regions (env := envOf env d) rfl h

end ProverAsm.Keccak.X64
