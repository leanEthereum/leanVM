module

public import ProverAsm.Keccak.X64.Chain
public import ProverAsm.Keccak.X64.Layout

/-!
# A whole 4-way Keccak-f loop of two rounds an iteration, on the machine

rustc inlines `keccak_f_many`'s AVX2 permutation of four states as a loop of 12 iterations of two rounds
(`hash_many_from_state_uninit`'s, `Keccak.X64.Full`; `KECCAK`'s block closure's, `Layout.FillJob.Keccak.Perm`).
`Loop24` is such a loop in some code: its 439 directives `blk` at `off`, the first round its first `lenA`
(`blkA`), the second the rest (`blkB`, then the branch back to `label` unless `k = 11`), the symbolic states of
each iteration (`startA`, `startB` the rounds' starts, `outA`, `outB` the executor's results) and where the lanes
and parities are (`inLoc`, `outLoc`, `parReg`). `Loop24.Ok` collects what each loop's modules compute: the
executor's runs and the decided facts about their results.

From `Ok`, for every such loop:
- `specA`, `specB`, `lanesA`, `lanesB`, `parsB`: the machine runs each round, its lanes the model's round;
- `iter_spec`, `loop_spec`: from iteration `k < 12` the machine reaches iteration `k + 1` (`LoopAt`);
- `permute_spec`: from the loop's head, with the input lanes and their parities, the machine runs the loop, and
  its lanes are then `keccakF1600` of each of the four states. Each step reads and writes only the environment's
  regions
  (`step1Env`).
-/

namespace ProverAsm.Keccak.X64

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Keccak
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak
open Kraken (label!)

@[expose] public section

/-- A 4-way Keccak-f loop of 12 iterations of two rounds in `code`: its 439 directives `blk` at `off`, the first
round its first `lenA`; RCX rustc's round constants (region 1), the loop writing only `lim` and keeping
`keepRegs`. -/
structure Loop24 where
  code : List Directive
  off : Nat
  blk : List Directive
  lenA : Nat
  label : Label
  lim : List (Nat × Nat × Nat)
  keepRegs : List Reg64
  startA : Nat → SState
  startB : Nat → SState
  outA : Nat → SState
  outB : Nat → SState
  inLoc : Vector Loc 25
  outLoc : Vector Loc 25
  parReg : Vector RegMm 5

namespace Loop24

/-- The model's second round in the normal form, state `j`, its input lanes at `outLoc`. -/
def modelB (outLoc : Vector Loc 25) (k j : Nat) : Vector NF 25 × Vector NF 5 :=
  round (nfOps (rcN (16 * k + 8))) 5 (lanesN outLoc j) (lanesN outLoc j) (parities (nfOps .zero) (lanesN outLoc j)) 0

variable (L : Loop24)

/-- The loop's first round. -/
def blkA : List Directive := L.blk.take L.lenA

/-- The loop's second round. -/
def blkB : List Directive := L.blk.drop L.lenA

/-- The loop's branch after iteration `k`: back to its head unless `k = 11`. -/
def exitB (k : Nat) : Exit := .cond (.lit (k != 11)) L.label


/-- **What a loop's modules compute**: where the loop is, the executor's runs of both rounds in each
iteration, the next start describing each round's end (`rebase`) with the lanes, the parities and the round
constants there, what the rounds write and keep, and each output lane's normal form the model's round. -/
structure Ok : Prop where
  blk_in : L.blk.IsInfixAt L.code L.off
  blk_len : L.blk.length = 439
  lenA_pos : 0 < L.lenA
  lenA_lt : L.lenA < 439
  label_at : L.code[L.off]? = some (.label L.label)
  startA_mem : ∀ k, (L.startA k).mem = []
  startB_mem : ∀ k, (L.startB k).mem = []
  startA_reg : ∀ k, ∀ r ∈ L.keepRegs, (L.startA k).reg r = some (.reg r)
  runA : ∀ k < 12, exec L.blkA (L.startA k) = some (L.outA k, .fall)
  runB : ∀ k < 12, exec L.blkB (L.startB k) = some (L.outB k, L.exitB k)
  chainA : ∀ k < 12,
    rebaseOk (L.outA k) (L.startB k) = true ∧ (∀ i (h : i < 25), locOk (L.outA k) L.outLoc[i] = true) ∧
    (L.outA k).regions[1]? = some 192 ∧
    (∀ i < 24, loadSym (L.outA k).mem 1 (8 * i) 8 = .load 1 (8 * i) 8) ∧
    writesWithin (L.outA k) L.lim = true ∧ L.keepRegs.all (fun r => (L.outA k).reg r == some (.reg r))
  chainB : ∀ k < 12,
    rebaseOk (L.outB k) (L.startA (k + 1)) = true ∧ (∀ i (h : i < 25), locOk (L.outB k) L.inLoc[i] = true) ∧
    (∀ x (h : x < 5), ((L.outB k).vreg L.parReg[x]).isSome = true) ∧
    (L.outB k).regions[1]? = some 192 ∧
    (∀ i < 24, loadSym (L.outB k).mem 1 (8 * i) 8 = .load 1 (8 * i) 8) ∧
    writesWithin (L.outB k) L.lim = true ∧ L.keepRegs.all (fun r => (L.outB k).reg r == some (.reg r))
  nfA : ∀ k < 12, ∀ j < 4, ∀ i (h : i < 25),
    NF.beq (toNF (outSym (L.outA k) j L.outLoc[i]))
      (round (nfOps (rcN (16 * k))) 5 (lanesN L.inLoc j) (lanesN L.inLoc j) (parN L.parReg j) 0).1[i]
  nfB : ∀ k < 12, ∀ j < 4,
    (∀ i (h : i < 25), NF.beq (toNF (outSym (L.outB k) j L.inLoc[i])) (modelB L.outLoc k j).1[i]) ∧
    ∀ x (h : x < 5), NF.beq (toNF (vlaneAt (((L.outB k).vreg L.parReg[x]).getD []) j))
      (parities (nfOps .zero) (modelB L.outLoc k j).1)[x]

/-- The machine at the loop's head in iteration `k` (`k < 12`), or after the loop (`k = 12`), as `startA k`
describes over some environment with `env₀`'s regions and the round constants (`RcOk 24`), its lanes the first
`2 k` rounds of the input lanes `A`, its parities theirs. -/
def LoopAt [Host] (p : Nat) (env₀ : Env) (d₀ : DataMem) (A : Vector (Vector UInt64 4) 25) (k : Nat)
    (st : MachineState) : Prop :=
  ∃ env : Env, env = (if k = 0 then env₀ else envOf env₀ st.data) ∧ env.regions = env₀.regions ∧
    env.WFRo ∧ RcOk 24 env ∧ Match env (L.startA k) st.data ∧
    st.pc = Host.addrOf (p + if k < 12 then L.off else L.off + 439) ∧
    lanesV env L.inLoc = rounds A (2 * k) ∧ parV env L.parReg = parities avx2Ops (lanesV env L.inLoc) ∧
    Kept d₀ st.data.dmem ∧ SameOutside d₀ st.data.dmem (Cfg.InLim env₀ L.lim) ∧
    st.data.df = env₀.df ∧ ∀ r ∈ L.keepRegs, st.data.regs.get64 r = env₀.regs r

/-- The second round's value: the 4-way model's round of the first round's lanes, from their parities. -/
abbrev roundBV [Kraken.Labels] (env : Env) (rc : UInt64) :
    Vector (Vector UInt64 4) 25 × Vector (Vector UInt64 4) 5 :=
  round avx2Ops 5 (lanesV env L.outLoc) (lanesV env L.outLoc) (parities avx2Ops (lanesV env L.outLoc)) rc

end Loop24

end

namespace Loop24

theorem rel_parB [Kraken.Labels] {L : Loop24} (env : Env) (j : Fin 4) : ∀ x (hx : x < 5),
    Rel env (parities (nfOps .zero) (lanesN L.outLoc j))[x] (proj j (parities avx2Ops (lanesV env L.outLoc)))[x] := by
  intro x hx
  rw [parities_proj]
  exact rel_parities env (rel_lanes env L.outLoc j) _ x hx

theorem rounds_all (A : Vector (Vector UInt64 4) 25) (l : Fin 4) :
    proj l (rounds A 24) = keccakF1600 (proj l A) := by
  rw [rounds, List.take_of_length_le (by decide), proj_foldl_stepR, keccakF1600_eq_foldl]

namespace Ok

variable {L : Loop24} (h : L.Ok)
include h

theorem blkA_length : L.blkA.length = L.lenA := by
  rw [blkA, List.length_take, h.blk_len]
  exact Nat.min_eq_left (Nat.le_of_lt h.lenA_lt)

theorem blkB_length : L.blkB.length = 439 - L.lenA := by
  rw [blkB, List.length_drop, h.blk_len]

/-- **The machine runs the first round** from any state `startA k` describes to the state the executor
computed, at the round's end. -/
public theorem specA [Host] {p : Nat} (hp : Placed L.code p) {k : Nat} (hk : k < 12) {env : Env}
    (hwf : env.WFRo) {m : MachineData} (hm : Match env (L.startA k) m) :
    Eventually (step1Env env Host.exe) (fun st => Match env (L.outA k) st.data ∧
      st.pc = Host.addrOf (p + L.off + L.lenA)) ⟨m, Host.addrOf (p + L.off)⟩ := by
  have hb : L.blkA.IsInfixAt L.code L.off := by
    have := h.blk_in
    rw [← List.take_append_drop L.lenA L.blk] at this
    exact this.append.1
  have hne : L.blkA ≠ [] := List.ne_nil_of_length_pos (by rw [blkA_length h]; exact h.lenA_pos)
  exact (exec_soundE (hb.trans hp.1 hne) (h.runA k hk) hwf (fun _ h => nomatch h) hm).monoR
    fun st ⟨hm', hpc⟩ => ⟨hm', by rw [hpc, blkA_length h]⟩

/-- **The machine runs the second round** from any state `startB k` describes to the state the executor
computed, and branches as `exitB k`. -/
public theorem specB [Host] {p : Nat} (hp : Placed L.code p) {k : Nat} (hk : k < 12) {env : Env}
    (hwf : env.WFRo) {m : MachineData} (hm : Match env (L.startB k) m) :
    Eventually (step1Env env Host.exe) (fun st => Match env (L.outB k) st.data ∧
      PcOk env (L.exitB k) (Host.addrOf (p + L.off + L.lenA + L.blkB.length)) st)
      ⟨m, Host.addrOf (p + L.off + L.lenA)⟩ := by
  have hb : L.blkB.IsInfixAt L.code (L.off + L.lenA) := by
    have := h.blk_in
    rw [← List.take_append_drop L.lenA L.blk] at this
    have h2 := this.append.2
    rwa [show (L.blk.take L.lenA).length = L.lenA from blkA_length h] at h2
  have hne : L.blkB ≠ [] := List.ne_nil_of_length_pos (by rw [blkB_length h]; have := h.lenA_lt; omega)
  have := exec_soundE (hb.trans hp.1 hne) (h.runB k hk) hwf (fun _ h => nomatch h) hm
  simpa only [Nat.add_assoc] using this

/-- **Each output lane of the first round is the 4-way model's round** of the input lanes and parities, with the
round constant at offset `16 * k`. -/
public theorem lanesA [Kraken.Labels] (env : Env) {k : Nat} (hk : k < 12) {rc : UInt64}
    (hrc : env.load 1 (16 * k) 8 = rc.toBitVec) (j : Fin 4) (i : Nat) (hi : i < 25) :
    (outSym (L.outA k) j L.outLoc[i]).eval env =
      ((round avx2Ops 5 (lanesV env L.inLoc) (lanesV env L.inLoc) (parV env L.parReg) rc).1[i][j]).toBitVec :=
  lanes_of_nf env hrc j (c := parN L.parReg) (fun x _ => by simp [Rel, parN, parV, proj, NF.eval]) hi
    (NF.eq_of_beq (h.nfA k hk j j.isLt i hi))

/-- **Each output lane of the second round is the 4-way model's round** of the first round's lanes. -/
public theorem lanesB [Kraken.Labels] (env : Env) {k : Nat} (hk : k < 12) {rc : UInt64}
    (hrc : env.load 1 (16 * k + 8) 8 = rc.toBitVec) (j : Fin 4) (i : Nat) (hi : i < 25) :
    (outSym (L.outB k) j L.inLoc[i]).eval env = ((L.roundBV env rc).1[i][j]).toBitVec :=
  lanes_of_nf env hrc j (c := fun j => parities (nfOps .zero) (lanesN L.outLoc j)) (rel_parB env j) hi
    (NF.eq_of_beq ((h.nfB k hk j j.isLt).1 i hi))

/-- **Each parity register holds the parities of the second round's output.** -/
public theorem parsB [Kraken.Labels] (env : Env) {k : Nat} (hk : k < 12) {rc : UInt64}
    (hrc : env.load 1 (16 * k + 8) 8 = rc.toBitVec) (j : Fin 4) (x : Nat) (hx : x < 5) :
    (vlaneAt (((L.outB k).vreg L.parReg[x]).getD []) j).eval env =
      ((parities avx2Ops (L.roundBV env rc).1)[x][j]).toBitVec := by
  rw [← eval_toNF, NF.eq_of_beq ((h.nfB k hk j j.isLt).2 x hx), ← proj_getElem, parities_proj]
  refine rel_parities env (fun i hi => ?_) _ x hx
  rw [proj_getElem, roundBV, round_avx2_lane, modelB, ← round_nfOps_rc _ _ _ _ rc]
  exact round_rel (show Rel env (rcN (16 * k + 8)) rc from hrc) (rel_lanes env L.outLoc j)
    (rel_parB env j) i hi

/-- The loop's label is at the loop's first directive. -/
theorem label_addr [Host] {p : Nat} (hp : Placed L.code p) : label! L.label = Host.addrOf (p + L.off) :=
  Placed.label hp h.label_at

/-- **An iteration of the loop**: from its head in iteration `k < 12`, the machine reaches the head of
iteration `k + 1` (after the loop at `k = 11`), two rounds further. -/
public theorem iter_spec [Host] {p : Nat} (hp : Placed L.code p) {env₀ : Env} {d₀ : DataMem}
    {A : Vector (Vector UInt64 4) 25} {k : Nat} (hk : k < 12) {st : MachineState}
    (hL0 : L.LoopAt p env₀ d₀ A k st) : Eventually (step1Env env₀ Host.exe) (L.LoopAt p env₀ d₀ A (k + 1)) st := by
  obtain ⟨env, henv, hreg, hwf, hrc, hm, hpc, hL, hP, hkept, hso, hdf, hkr⟩ := hL0
  have hro : env.roRegions = env₀.roRegions := by split at henv <;> subst henv <;> rfl
  obtain ⟨m, pc⟩ := st
  simp only [hk, ↓reduceIte] at hpc
  subst hpc
  obtain ⟨hAB, hlocA, hregA, hldA, hwA, hrA⟩ := h.chainA k hk
  obtain ⟨hBA, hlocB, hpar, hregB, hldB, hwB, hrB⟩ := h.chainB k hk
  have hrc0 : env.load 1 (16 * k) 8 = (keccakRC.getD (2 * k) 0).toBitVec := by
    rw [show 16 * k = 8 * (2 * k) by omega]; exact hrc _ (by omega)
  refine eventually_trans _ _ _ _ ((specA h hp hk hwf hm).envCongr hreg hro) fun s1 ⟨hm1, hpc1⟩ => ?_
  obtain ⟨d1, pc1⟩ := s1
  subst hpc1
  have hwf1 := wfRo_envOf hm1 hwf
  obtain ⟨hk1, hso1⟩ := frame_run hm (h.startA_mem k) hm1 hwf hwA
  have hrc1 := rcOk_envOf (by decide) hm1 hwf hregA hldA hrc
  have hL1 : lanesV (envOf env d1) L.outLoc = stepR (lanesV env L.inLoc) (keccakRC.getD (2 * k) 0) := by
    rw [lanesV_envOf hm1 hwf hlocA]
    refine ofFn_eq fun i j => ?_
    simp only [Fin.getElem_fin]
    rw [lanesA h env hk hrc0 j i i.isLt, hP]
    rfl
  have hrc1' : (envOf env d1).load 1 (16 * k + 8) 8 = (keccakRC.getD (2 * k + 1) 0).toBitVec := by
    rw [show 16 * k + 8 = 8 * (2 * k + 1) by omega]; exact hrc1 _ (by omega)
  have hmB := rebase hm1 hwf hAB
  refine ((specB h hp hk hwf1 hmB).envCongr hreg hro).monoR fun s2 ⟨hm2, hpc2⟩ => ?_
  obtain ⟨hk2, hso2⟩ := frame_run hmB (h.startB_mem k) hm2 hwf1 hwB
  have hB : L.roundBV (envOf env d1) (keccakRC.getD (2 * k + 1) 0) =
      round avx2Ops 5 (stepR (lanesV env L.inLoc) (keccakRC.getD (2 * k) 0))
        (stepR (lanesV env L.inLoc) (keccakRC.getD (2 * k) 0))
        (parities avx2Ops (stepR (lanesV env L.inLoc) (keccakRC.getD (2 * k) 0)))
        (keccakRC.getD (2 * k + 1) 0) := by
    rw [roundBV, hL1]
  have hL2 : lanesV (envOf (envOf env d1) s2.data) L.inLoc = rounds A (2 * (k + 1)) := by
    rw [lanesV_envOf hm2 hwf1 hlocB, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      rounds_succ A (by omega), rounds_succ A (by omega), ← hL]
    refine ofFn_eq fun i j => ?_
    simp only [Fin.getElem_fin]
    rw [lanesB h _ hk hrc1' j i i.isLt, hB]
    rfl
  refine ⟨envOf (envOf env d1) s2.data, ?_, hreg, wfRo_envOf hm2 hwf1,
    rcOk_envOf (by decide) hm2 hwf1 hregB hldB hrc1, rebase hm2 hwf1 hBA, ?_, hL2, ?_,
    hkept.trans (hk1.trans hk2), ((hso.trans hso1).trans hso2).mono fun a ha => ?_, ?_,
    fun r hr => ?_⟩
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    split at henv <;> subst henv <;> rfl
  · simp only [PcOk, exitB, SBool.eval] at hpc2
    rw [hpc2]
    by_cases h11 : k = 11
    · subst h11
      have := h.lenA_lt
      simp only [blkB_length h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd,
        Nat.lt_irrefl]
      congr 1
      omega
    · have h12 : k + 1 < 12 := by omega
      simp only [bne_iff_ne, ne_eq, h11, not_false_eq_true, ↓reduceIte, h12]
      exact label_addr h hp
  · apply Vector.ext; intro x hx; apply Vector.ext; intro j hj
    obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp (hpar x hx)
    have := parsB h (envOf env d1) hk hrc1' ⟨j, hj⟩ x hx
    rw [hls, Option.getD_some] at this
    simp only [parV, Vector.getElem_ofFn, Fin.getElem_fin]
    rw [vreg_envOf hm2 hls (by omega), this, hL2, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      rounds_succ A (by omega), rounds_succ A (by omega), ← hL, hB]
    rfl
  · rcases ha with (ha | ha) | ha
    · exact ha
    · exact inLim_regions hreg ha
    · exact inLim_regions (env := envOf env d1) hreg ha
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
    rw [hm1.regs r _ hA, hm.regs r (.reg r) (h.startA_reg k r hr)]

/-- **The loop**: from its head with the input lanes `A`, the machine reaches each iteration's head and the end
of the loop. -/
public theorem loop_spec [Host] {p : Nat} (hp : Placed L.code p) {env₀ : Env} {d₀ : DataMem}
    {A : Vector (Vector UInt64 4) 25} {st : MachineState} (h0 : L.LoopAt p env₀ d₀ A 0 st) :
    ∀ k ≤ 12, Eventually (step1Env env₀ Host.exe) (L.LoopAt p env₀ d₀ A k) st
  | 0, _ => .done _ h0
  | k + 1, hk => eventually_trans _ _ _ _ (loop_spec hp h0 k (by omega)) fun _ h' => iter_spec h hp (by omega) h'

/-- **The whole 4-way Keccak-f**: from the loop's head, its input lanes at `inLoc` (lane `i` of state `j`,
`proj j (lanesV env inLoc)` state `j`) and their column parities in `parReg`, the machine runs the loop. After
it, `startA 12` describes the machine over its own atoms (`envOf env`), each state's lanes at `inLoc` are
`keccakF1600` of its input, the parities in `parReg` theirs; the loop keeps the bytes mapped, writes only `lim`
and keeps the direction flag and the registers of `keepRegs`. -/
public theorem permute_spec [Host] {p : Nat} (hp : Placed L.code p) {env : Env} (hwf : env.WFRo)
    (hrc : RcOk 24 env) {m : MachineData} (hm : Match env (L.startA 0) m)
    (hpar : parV env L.parReg = parities avx2Ops (lanesV env L.inLoc)) :
    Eventually (step1Env env Host.exe) (fun st => (envOf env st.data).WFRo ∧
      RcOk 24 (envOf env st.data) ∧ Match (envOf env st.data) (L.startA 12) st.data ∧
      st.pc = Host.addrOf (p + (L.off + 439)) ∧
      (∀ j : Fin 4, proj j (lanesV (envOf env st.data) L.inLoc) = keccakF1600 (proj j (lanesV env L.inLoc))) ∧
      parV (envOf env st.data) L.parReg = parities avx2Ops (lanesV (envOf env st.data) L.inLoc) ∧
      Kept m.dmem st.data.dmem ∧ SameOutside m.dmem st.data.dmem (Cfg.InLim env L.lim) ∧
      st.data.df = m.df ∧ ∀ r ∈ L.keepRegs, st.data.regs.get64 r = m.regs.get64 r)
      ⟨m, Host.addrOf (p + L.off)⟩ := by
  have h0 : L.LoopAt p env m.dmem (lanesV env L.inLoc) 0 ⟨m, Host.addrOf (p + L.off)⟩ :=
    ⟨env, rfl, rfl, hwf, hrc, hm, rfl, rfl, hpar, Kept.refl _, SameOutside.refl _ _, hm.df,
      fun r hr => hm.regs r (.reg r) (h.startA_reg 0 r hr)⟩
  refine (loop_spec h hp h0 12 (Nat.le_refl 12)).monoR
    fun s ⟨env', henv, _, hwf', hrc', hm', hpc, hL, hP, hk, hso, hdf, hkr⟩ => ?_
  simp only [show (12 = 0) = False from by decide, ite_false] at henv
  subst henv
  exact ⟨hwf', hrc', hm', by simpa using hpc, fun j => by rw [hL]; exact rounds_all _ j, hP, hk, hso,
    hdf.trans hm.df.symm, fun r hr => (hkr r hr).trans (hm.regs r (.reg r) (h.startA_reg 0 r hr)).symm⟩

end Ok

end Loop24

end ProverAsm.Keccak.X64
