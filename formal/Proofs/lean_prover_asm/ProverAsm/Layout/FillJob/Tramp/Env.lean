module

public import ProverAsm.Layout.FillJob.Tramp.Facts

/-!
# The fills' trampolines: the cuts' regions

Every cut from a task's head on has the frame's region (`0`, the only writable one) and the environment's
(`envRegs`: the environment's 40 bytes, `memcpy`'s GOT slot, the height's and the rows' count's words, the padding
block, the windows' array; in the column loop also the column's entry of the windows' array, `colReg`). Their bytes
were data memory at the entry; the frame's are on the claim's stack, above the callees' stacks, and no outer memory;
the others are off the claim's stack and no outer memory (`envReg_ok`).

- `cut_regions`: a cut's regions, from its ghosts (`RegG`);
- `cut_wf`, `cut_outer`: its environment is well formed, its regions apart from the outer memory.
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Layout
open ProverAsm.Witness.X64.Tramp (inRange_one)
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

section
variable [Kraken.Labels]

/-- The environment's regions of the cuts. -/
def envRegs (O : Offs) (x : Ctx) : List (BitVec 64 × Nat) :=
  [(x.y.data, 40), (gotAddr "memcpy", 8), (x.y.hp, 8), (x.y.np, 8), (x.y.pad, 256 * O.nCols),
    (x.y.wo, 16 * O.nCols)]

/-- Column `c`'s entry of the windows' array. -/
def colReg (x : Ctx) (c : Nat) : BitVec 64 × Nat := (x.y.wo + BitVec.ofNat 64 (16 * c), 16)

/-- A region whose bytes were data memory at the entry, off the claim's stack, no outer memory. -/
def RegOk (O : Offs) (x : Ctx) (q : BitVec 64 × Nat) : Prop :=
  0 < q.2 ∧ NoWrap q.1 q.2 ∧ ∀ i < q.2, (x.m0.dmem.get? (q.1 + BitVec.ofNat 64 i)).isSome ∧
    ¬ scratchRet x.m0 x.S (q.1 + BitVec.ofNat 64 i) ∧ ¬ x.Out O (q.1 + BitVec.ofNat 64 i)

end

end

public section
variable [Kraken.Labels] {O : Offs} {x : Ctx}

omit [Kraken.Labels] in
theorem memcpy_mem : "memcpy" ∈ runtimeSyms := by decide

/-- A region of the environment the claims read. -/
theorem Ok.envRegion (hx : Ok O x) {q : BitVec 64 × Nat} (hq : q ∈ fillEnvRegions x.kind x.y) (hpos : 0 < q.2) :
    RegOk O x q := by
  refine ⟨hpos, hx.inv.2.2.2.2.2.2.2.2.2.1 q (List.mem_append_left _ hq), fun i hi ↦ ?_⟩
  have hr : FillReads x.kind x.y x.a (q.1 + BitVec.ofNat 64 i) :=
    .inl ⟨q, List.mem_append_left _ hq, inRange_off _ hi⟩
  have h56 : ¬ T56 (q.1 + BitVec.ofNat 64 i) := hx.readsT56 (.inl ⟨q, List.mem_append_left _ hq, inRange_off _ hi⟩)
  exact ⟨hx.readsMapped hr, fun hs ↦ hx.stackJ _ hs (.inr hr), hx.notOut_reads hr h56⟩

/-- `memcpy`'s GOT slot. -/
theorem Ok.gotRegion (hx : Ok O x) : RegOk O x (gotAddr "memcpy", 8) := by
  obtain ⟨hw, hnw, -⟩ := hx.rtAt.2.2.1 "memcpy" memcpy_mem
  refine ⟨Nat.zero_lt_succ _, hnw, fun i hi ↦ ⟨hw.1 i hi, fun hs ↦ (hx.offRt _ (.inr hs)).2.1 "memcpy" memcpy_mem i hi
    (inRange_one.mpr rfl), hx.notOut_got memcpy_mem hi⟩⟩

omit [Kraken.Labels] in
theorem fillEnvRegions_mem {kind : TableKind} {y : FillEnv} :
    (y.data, 40) ∈ fillEnvRegions kind y ∧ (y.hp, 8) ∈ fillEnvRegions kind y ∧
      (y.pad, 8 * runRows * kind.nCommittedColumns) ∈ fillEnvRegions kind y ∧ (y.np, 8) ∈ fillEnvRegions kind y ∧
      (y.wo, 16 * kind.nCommittedColumns) ∈ fillEnvRegions kind y := by
  simp [fillEnvRegions]

/-- **The environment's regions**: data memory at the entry, off the claim's stack, no outer memory. -/
theorem Ok.envRegs_ok (hx : Ok O x) : ∀ q ∈ envRegs O x, RegOk O x q := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := fillEnvRegions_mem (kind := x.kind) (y := x.y)
  have hn := hx.nCols
  have hr : runRows = 32 := rfl
  intro q hq
  simp only [envRegs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx.envRegion m1 (Nat.zero_lt_succ _)
  · exact hx.gotRegion
  · exact hx.envRegion m2 (Nat.zero_lt_succ _)
  · exact hx.envRegion m4 (Nat.zero_lt_succ _)
  · have := hx.envRegion m3 (by simp only; rw [← hn, hr]; have := hx.colsPos; omega); rwa [hr, show 8 * 32 * x.kind.nCommittedColumns = 256 * O.nCols by omega] at this
  · have := hx.envRegion m5 (by simp only; rw [← hn]; have := hx.colsPos; omega); rwa [← hn] at this

/-- **Column `c`'s entry of the windows' array.** -/
theorem Ok.colReg_ok (hx : Ok O x) {c : Nat} (hc : c < O.nCols) : RegOk O x (colReg x c) := by
  have hw := (hx.envRegs_ok) (x.y.wo, 16 * O.nCols) (by simp [envRegs])
  obtain ⟨-, hnw, hb⟩ := hw
  unfold NoWrap at hnw
  simp only at hnw hb
  have hpos := hx.colsPos
  refine ⟨Nat.zero_lt_succ _, show (x.y.wo + BitVec.ofNat 64 (16 * c)).toNat + 16 ≤ 2 ^ 64 by
    rw [toNat_add_ofNat _ _ (by omega)]; omega, fun i hi ↦ ?_⟩
  have e : x.y.wo + BitVec.ofNat 64 (16 * c) + BitVec.ofNat 64 i = x.y.wo + BitVec.ofNat 64 (16 * c + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [colReg]
  rw [e]
  exact hb _ (by simp only [colReg] at hi; omega)

/-! ## The frame's region -/

theorem Ok.frameByte_toNat (hx : Ok O x) {i : Nat} (hi : i < O.fsz + 8) :
    (x.fr O + BitVec.ofNat 64 i).toNat = (x.fr O).toNat + i := by
  have := hx.fr_toNat; have := hx.rsp0_lt; have := hx.big; have h1 : x.S ≤ x.rsp0.toNat := hx.stack.1
  rw [toNat_add_ofNat _ _ (by omega)]

/-- **The frame's region**: on the claim's stack, above the callees' stacks. -/
theorem Ok.frameByte (hx : Ok O x) {i : Nat} (hi : i < O.fsz + 8) :
    scratchRet x.m0 x.S (x.fr O + BitVec.ofNat 64 i) ∧
      ¬ InRange x.lo (x.fr O - x.lo).toNat (x.fr O + BitVec.ofNat 64 i) := by
  have e := hx.frameByte_toNat hi
  have hf := hx.fr_toNat; have hl := hx.lo_le_fr; have hlo := hx.lo_toNat; have := hx.rsp0_lt
  have := hx.big; have h1 : x.S ≤ x.rsp0.toNat := hx.stack.1
  refine ⟨hx.stackOf (by omega) (by omega), fun h ↦ ?_⟩
  simp only [InRange] at h
  rw [BitVec.toNat_sub, BitVec.toNat_sub, e] at h
  have := x.lo.isLt; have := (x.fr O).isLt
  omega

theorem Ok.frame_ok (hx : Ok O x) : NoWrap (x.fr O) (O.fsz + 8) ∧ ∀ i < O.fsz + 8,
    (x.m0.dmem.get? (x.fr O + BitVec.ofNat 64 i)).isSome ∧ ¬ x.Out O (x.fr O + BitVec.ofNat 64 i) := by
  have hf := hx.fr_toNat; have := hx.rsp0_lt; have := hx.big; have h1 : x.S ≤ x.rsp0.toNat := hx.stack.1
  refine ⟨by unfold NoWrap; omega, fun i hi ↦
    ⟨hx.stackMapped (hx.frameByte hi).1, hx.notOut_stack (hx.frameByte hi).1 (hx.frameByte hi).2⟩⟩

/-! ## The cuts' environments -/

omit [Kraken.Labels] in
/-- Bytes in two ranges of which one's are `P` and the other's not: apart. -/
theorem apart_of_bytes {b b' : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n')
    {P : BitVec 64 → Prop} (h1 : ∀ i < n, P (b + BitVec.ofNat 64 i)) (h2 : ∀ j < n', ¬ P (b' + BitVec.ofNat 64 j)) :
    b.toNat + n ≤ b'.toNat ∨ b'.toNat + n' ≤ b.toNat := by
  by_contra hc
  obtain ⟨a, ⟨h3, h4⟩, h5, h6⟩ := common_of_not_apart hn hn' hc
  obtain ⟨i, hi, rfl⟩ := addr_of_range h3 h4
  obtain ⟨j, hj, e⟩ := addr_of_range h5 h6
  exact h2 j hj (e ▸ h1 i hi)

/-- **The well-formedness of regions**: the frame's, then regions each `RegOk`; the frame the only writable. -/
theorem wf_of_regs (hx : Ok O x) {env : Env} {E : List (BitVec 64 × Nat)}
    (hreg : env.regions = (x.fr O, O.fsz + 8) :: E) (hE : ∀ q ∈ E, RegOk O x q)
    (hk : Kept x.m0.dmem env.mem0) (hro : ∀ r, 0 < r → r ≤ E.length → r ∈ env.roRegions) : env.WFRo := by
  have hfr := hx.frame_ok
  have get : ∀ r b n, env.regions[r]? = some (b, n) → (r = 0 ∧ b = x.fr O ∧ n = O.fsz + 8) ∨
      (0 < r ∧ r ≤ E.length ∧ RegOk O x (b, n)) := by
    intro r b n h
    rw [hreg] at h
    rcases r with _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
    · simp only [List.getElem?_cons_succ] at h
      have hl := (List.getElem?_eq_some_iff.mp h).1
      exact .inr ⟨by omega, by omega, hE _ (List.mem_of_getElem? h)⟩
  refine ⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_, fun r r' b b' n n' hr hne h h' ↦ ?_⟩
  · rcases get r b n h with ⟨-, rfl, rfl⟩ | ⟨-, -, hq⟩
    · exact hfr.1
    · exact hq.2.1
  · rcases get r b n h with ⟨-, rfl, rfl⟩ | ⟨-, -, hq⟩
    · exact hk _ (hfr.2 i hi).1
    · exact hk _ ((hq.2.2 i hi).1)
  · rcases get r b n h with ⟨rfl, rfl, rfl⟩ | ⟨h0, hl, -⟩
    · rcases get r' b' n' h' with ⟨rfl, -⟩ | ⟨-, -, hq⟩
      · exact absurd rfl hne
      · exact apart_of_bytes (by omega) hq.1 (fun i hi ↦ (hx.frameByte hi).1) fun j hj ↦ (hq.2.2 j hj).2.1
    · exact absurd (hro r h0 hl) hr

/-- The regions of a cut apart from the outer memory. -/
theorem outer_of_regs (hx : Ok O x) {L E : List (BitVec 64 × Nat)}
    (hreg : L = (x.fr O, O.fsz + 8) :: E) (hE : ∀ q ∈ E, RegOk O x q) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), L[r]? = some (b, n) → ∀ i < n, ¬ x.Out O (b + BitVec.ofNat 64 i) := by
  intro r b n h i hi
  subst hreg
  rcases r with _ | r
  · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact (hx.frame_ok.2 i hi).2
  · simp only [List.getElem?_cons_succ] at h
    exact ((hE _ (List.mem_of_getElem? h)).2.2 i hi).2.2

/-- **A task's cut's regions.** -/
theorem regions_rsT {c : Cut2} (hc : c.rs = rsT O) {g : Nat → BitVec 64} (hg : RegG O x g) :
    c.regions g = (x.fr O, O.fsz + 8) :: envRegs O x := by
  obtain ⟨g17, g18, g5, g20, g21, g22, -, g24, -⟩ := hg
  simp only [Cut.regions, hc, rsT, envRegs, List.map_cons, List.map_nil, g17, g18, g5, g20, g21, g22, g24]

/-- **A column's cut's regions.** -/
theorem regions_rsC {c : Cut2} (hc : c.rs = rsC O) {g : Nat → BitVec 64} (hg : RegG O x g) {col : Nat}
    (h36 : g 36 = x.y.wo + BitVec.ofNat 64 (16 * col)) :
    c.regions g = (x.fr O, O.fsz + 8) :: (envRegs O x ++ [colReg x col]) := by
  obtain ⟨g17, g18, g5, g20, g21, g22, -, g24, -⟩ := hg
  simp only [Cut.regions, hc, rsC, rsT, envRegs, colReg, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, g17, g18, g5, g20, g21, g22, g24, h36]

/-- **New regions of a cut**: the environment's (`RegOk`), read-only. -/
theorem fresh_of_regs (hx : Ok O x) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} {E : List (BitVec 64 × Nat)}
    (hreg : B.regions g' = (x.fr O, O.fsz + 8) :: E) (hE : ∀ q ∈ E, RegOk O x q)
    (hro : ∀ r, 0 < r → r ≤ E.length → r ∈ B.ro) (hborn : B.born = []) (hk : Kept x.m0.dmem d.dmem) {p : Nat}
    (hp : 1 ≤ p) : Fresh2 x.m0 d (x.Out O) B g' p := by
  intro r hr b n hb
  rw [hreg] at hb
  rcases r with _ | r
  · omega
  simp only [List.getElem?_cons_succ] at hb
  have hl := (List.getElem?_eq_some_iff.mp hb).1
  have hq := hE _ (List.mem_of_getElem? hb)
  have hfr := hx.frame_ok
  refine ⟨fun i hi ↦ hk _ (hq.2.2 i hi).1, hq.2.1, fun r2 b2 n2 hne hb2 hro2 ↦ ?_, fun _ i hi ↦ (hq.2.2 i hi).2.2,
    fun h ↦ by rw [hborn] at h; cases h⟩
  have hr2 : r2 = 0 := by
    rcases hro2 with h | h
    · exact absurd (hro (r + 1) (by omega) (by omega)) h
    · rw [hreg] at hb2
      rcases r2 with _ | r2
      · rfl
      · simp only [List.getElem?_cons_succ] at hb2
        exact absurd (hro (r2 + 1) (by omega) (by have := (List.getElem?_eq_some_iff.mp hb2).1; omega)) h
  subst hr2
  rw [hreg] at hb2
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
  obtain ⟨rfl, rfl⟩ := hb2
  have := apart_of_bytes (P := fun p ↦ ¬ scratchRet x.m0 x.S p) hq.1 (by omega : 0 < O.fsz + 8) (fun j hj ↦ (hq.2.2 j hj).2.1) fun i hi ↦ not_not.mpr (hx.frameByte hi).1
  unfold Apart; omega

omit [Kraken.Labels] in
/-- A byte of a range of region `0`, the frame's: one of the frame's bytes. -/
theorem inLim0 {env : Env} (h0 : env.regions[0]? = some (x.fr O, O.fsz + 8)) {lo hi : Nat}
    (hhi : hi ≤ O.fsz + 8) {a : BitVec 64} (h : InLim env [(0, lo, hi)] a) :
    ∃ i < O.fsz + 8, a = x.fr O + BitVec.ofNat 64 i := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨i, hi, e⟩ := addr_of_range (n := O.fsz + 8) (Nat.le_trans (Nat.le_add_right _ _) h1) (by simp only at h2; omega)
  exact ⟨i, hi, e⟩

/-- **A write in the frame is on the claim's stack.** -/
theorem Ok.inLim0_stk (hx : Ok O x) {env : Env} (h0 : env.regions[0]? = some (x.fr O, O.fsz + 8)) {lo hi : Nat}
    (hhi : hi ≤ O.fsz + 8) {a : BitVec 64} (h : InLim env [(0, lo, hi)] a) : StkWin x a := by
  obtain ⟨i, hi, rfl⟩ := inLim0 h0 hhi h
  exact .inl (hx.frameByte hi).1

/-- A write in the frame is off the windows. -/
theorem Ok.stk_notWin (hx : Ok O x) {a : BitVec 64} (h : scratchRet x.m0 x.S a) :
    ¬ InRegions (fillColRegions x.kind x.a) a := fun hw ↦ hx.stackJ a h (hx.winJ hw)

omit [Kraken.Labels] in
/-- **Two cuts with the frame as region `0`**: a range of it in one is a range of it in the other. -/
theorem inLim0_move {env env' : Env} {b : BitVec 64} {n : Nat} (h0 : env.regions[0]? = some (b, n))
    (h0' : env'.regions[0]? = some (b, n)) {lo hi : Nat} {a : BitVec 64} (h : InLim env [(0, lo, hi)] a) :
    InLim env' [(0, lo, hi)] a := by
  obtain ⟨q, hq, b', sz, hb, h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  rw [h0] at hb
  exact ⟨_, List.mem_singleton_self _, b', sz, hb ▸ h0', h1, h2⟩

end

end ProverAsm.Contract.Layout.FillTramp
