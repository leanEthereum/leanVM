module

public import ProverX64V3Clmul.Pool.Leaves.Block0

/-!
# `build_leaves`' trampoline: what a block's cuts carry

`BP x ci j lv s1 s4 s16 g d`: block `j` of chunk `ci` of task `(g 22).toNat` (`BlockCtx`), the
runtime as at the entry, the output's bytes those of the levels `lv` over the memory before the
task, the three stages' slots `s1`, `s4`, `s16`. Each cut of the block adds the meanings of its
ghosts (`Pf`, `Pp1`, …).

- `BlockCtx.congr`: the context depends only on ghosts below `35` and above `80`;
- `StepW`: the bytes a step may change but the output: frame bytes `[lo, hi)`, the outer stack,
  the runtime's at the entry, what was not data memory then; such a change keeps the output, the
  inputs (so what the job reads) and slots out of `[lo, hi)`.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Levels Stages LeafBlock)
open LeanVM.Parameters (E)

@[expose] public section

section
variable [Kraken.Labels] (x : Ctx)

/-- The task of the ghosts `g`. -/
abbrev tk (g : Nat → BitVec 64) : Nat := (g 22).toNat

/-- **A block's facts**: the context, the runtime, the output's bytes the levels `lv`'s, the
stages' slots. -/
def BP (ci j : Nat) (lv : Levels) (s1 s4 s16 : Array (Option E)) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  BlockCtx x g ci j ∧ Rt x d ∧ d.df = false ∧ LvAt x.y (bef x (tk g)) lv d.dmem ∧
    SlotsAt d.dmem (stage x) s1 ∧ SlotsAt d.dmem (stage4 x) s4 ∧ SlotsAt d.dmem (stage16 x) s16

/-- The stages before block `j`'s chunk, their first `len`, `len / 4`, `len / 16` slots. -/
def s1B (t ci j : Nat) : Array (Option E) := (stB x.y t ci j).2.1.extract 0 (lenOf x.y t)
def s4B (t ci j : Nat) : Array (Option E) := (stB x.y t ci j).2.2.1.extract 0 (lenOf x.y t / 4)
def s16B (t ci j : Nat) : Array (Option E) := (stB x.y t ci j).2.2.2.extract 0 (lenOf x.y t / 16)

/-- **After `fill`**: its slice, the stage and `len`. -/
def Pf (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ci j, BP x ci j (stB x.y (tk g) ci j).1 (lvsB x.y (tk g) ci j) (s4B x (tk g) ci j)
    (s16B x (tk g) ci j) g d ∧ g 40 = stage x ∧ g 41 = BitVec.ofNat 64 (lenOf x.y (tk g))

/-- The ghosts of the products: the fill's slice, `live`, the block's rows. -/
def ProdG (t ci j : Nat) (g : Nat → BitVec 64) : Prop :=
  g 40 = stage x ∧ g 41 = BitVec.ofNat 64 (lenOf x.y t) ∧ g 44 = BitVec.ofNat 64 (liveB x.y t ci j) ∧
    g 46 = BitVec.ofNat 64 (blkOf x.y t j).rows

/-- **After the products of four.** -/
def Pp1 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ci j, BP x ci j (stB x.y (tk g) ci j).1 (lvsB x.y (tk g) ci j) (p4B x.y (tk g) ci j)
    (s16B x (tk g) ci j) g d ∧ ProdG x (tk g) ci j g ∧ g 42 = stage4 x ∧
    g 43 = BitVec.ofNat 64 (liveB x.y (tk g) ci j / 4)

/-- **After the products of sixteen.** -/
def Pp2 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ci j, BP x ci j (stB x.y (tk g) ci j).1 (lvsB x.y (tk g) ci j) (p4B x.y (tk g) ci j)
    (p16B x.y (tk g) ci j) g d ∧ ProdG x (tk g) ci j g

/-- **After the fours' padding.** -/
def Po4 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ci j, BP x ci j (stB x.y (tk g) ci j).1 (lvsB x.y (tk g) ci j) (f4B x.y (tk g) ci j)
    (p16B x.y (tk g) ci j) g d ∧ ProdG x (tk g) ci j g

/-- **After the sixteens' padding.** -/
def Po16 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ci j, BP x ci j (stB x.y (tk g) ci j).1 (lvsB x.y (tk g) ci j) (f4B x.y (tk g) ci j)
    (f16B x.y (tk g) ci j) g d ∧ ProdG x (tk g) ci j g

end

/-- Ghosts that keep the ghosts a block's context names. -/
def KeepCtx (g g' : Nat → BitVec 64) : Prop := ∀ j, (j < 35 ∨ 80 < j) → g' j = g j

section
variable [Kraken.Labels] (x : Ctx)

/-- **The bytes a step may change but the output's**: the frame's `[lo, hi)`, the outer stack,
the runtime's memory at the entry, what was not data memory then. -/
def StepW (lo hi : Nat) (a : BitVec 64) : Prop :=
  (x.fb.toNat + lo ≤ a.toNat ∧ a.toNat < x.fb.toNat + hi) ∨ InRange x.lo (x.fb - x.lo).toNat a ∨
    x.σ0.own a ∨ Unm x.m0 a

end

end

public section

section
variable {x : Ctx} {t ci j : Nat}

theorem size_s1B : (s1B x t ci j).size = lenOf x.y t := by
  have := (stageOk_stB (y := x.y) t ci j).1
  simp only [s1B, Array.size_extract]; omega

theorem size_s4B : (s4B x t ci j).size = lenOf x.y t / 4 := by
  have := (stageOk_stB (y := x.y) t ci j).2.1
  simp only [s4B, Array.size_extract]; omega

theorem size_s16B : (s16B x t ci j).size = lenOf x.y t / 16 := by
  have := (stageOk_stB (y := x.y) t ci j).2.2
  simp only [s16B, Array.size_extract]; omega

end

/-! ## The context's ghosts -/

theorem BlockCtx.congr [Kraken.Labels] {x : Ctx} {g g' : Nat → BitVec 64} {ci j : Nat}
    (h : BlockCtx x g ci j) (hg : KeepCtx g g') : BlockCtx x g' ci j := by
  have e : ∀ i, (i < 35 ∨ 80 < i) → g' i = g i := hg
  obtain ⟨⟨f20, f21, f81⟩, ⟨ht1, ht2, f22, f23⟩, ⟨f24, f25, f82, f26, f83, f27, f86, f28, f29, hci⟩,
    hne, ⟨hgrp, f30, f33, f34⟩, ⟨hj, f31, f85, f32⟩⟩ := h
  have e22 := e 22 (by decide)
  unfold BlockCtx BaseG TaskG ChunkG GrpG BlockG
  rw [e22]
  exact ⟨⟨(e 20 (by decide)).trans f20, (e 21 (by decide)).trans f21, (e 81 (by decide)).trans f81⟩,
    ⟨ht1, ht2, f22, (e 23 (by decide)).trans f23⟩,
    ⟨(e 24 (by decide)).trans f24, (e 25 (by decide)).trans f25, (e 82 (by decide)).trans f82,
      (e 26 (by decide)).trans f26, (e 83 (by decide)).trans f83, (e 27 (by decide)).trans f27,
      (e 86 (by decide)).trans f86, (e 28 (by decide)).trans f28, (e 29 (by decide)).trans f29, hci⟩,
    hne, ⟨hgrp, (e 30 (by decide)).trans f30, (e 33 (by decide)).trans f33, (e 34 (by decide)).trans f34⟩,
    ⟨hj, (e 31 (by decide)).trans f31, (e 85 (by decide)).trans f85, (e 32 (by decide)).trans f32⟩⟩

/-- The ghosts after a call whose results and `σ` are ghosts from `35` to `80`. -/
theorem keep_gC [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {env : Env}
    {d : MachineData} (hσ : ∀ j ∈ σ.map Prod.fst, 35 ≤ j ∧ j ≤ 80)
    (hres : ∀ j ∈ res.map Prod.snd, 35 ≤ j ∧ j ≤ 80) : KeepCtx env.vars (gC σ res [] env d) := by
  intro j hj
  refine gC_var (List.find?_eq_none.mpr fun q hq he ↦ ?_) ?_
  · have := hres q.2 (List.mem_map.mpr ⟨q, hq, rfl⟩)
    simp only [beq_iff_eq] at he
    omega
  · cases hl : σ.lookup j with
    | none => rfl
    | some v =>
      have := hσ j (List.mem_map.mpr ⟨_, mem_of_lookup hl, rfl⟩)
      omega

/-- The ghosts after an edge whose `σ` is of ghosts from `35` to `80`. -/
theorem keep_gOf [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env}
    (hσ : ∀ j ∈ σ.map Prod.fst, 35 ≤ j ∧ j ≤ 80) : KeepCtx env.vars (gOf σ env) := by
  intro j hj
  cases hl : σ.lookup j with
  | none => exact gOf_var hl
  | some v =>
    have := hσ j (List.mem_map.mpr ⟨_, mem_of_lookup hl, rfl⟩)
    omega

theorem σOf_fst (S : SState) (rs : List (Reg64 × Nat)) : (σOf S rs).map Prod.fst = rs.map Prod.snd := by
  simp [σOf]

/-! ## A step's writes -/

section
variable [Host] {x : Ctx}

theorem Ok.outMapped (hx : Ok x) {p : BitVec 64} (hp : x.y.Out p) : ¬ Unm x.m0 p := by
  obtain ⟨l, hl, s, hs, hin⟩ := hp
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hin
  have := (hx.inv.2.2.2.2.2.2.2.2.2 l hl s hs).1 i hi
  intro hu; unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at this; cases this

/-- **A step's write misses the output.** -/
theorem Ok.stepW_out (hx : Ok x) {lo hi : Nat} (hh : hi ≤ fsz + 8) {a : BitVec 64}
    (h : StepW x lo hi a) : ¬ x.y.Out a := fun ho ↦ by
  have hfb := hx.frameNoWrap
  unfold NoWrap at hfb
  rcases h with ⟨h1, h2⟩ | h | h | h
  · exact hx.apart a (hx.frameRet (by omega) (by omega)) (.inr ho)
  · exact hx.apart a (hx.lowRet h) (.inr ho)
  · exact (hx.offRt a (.inl (.inr ho))).1 h
  · exact hx.outMapped ho h

/-- **A step's write misses the inputs.** -/
theorem Ok.stepW_in (hx : Ok x) {lo hi : Nat} (hh : hi ≤ fsz + 8) {a : BitVec 64}
    (h : StepW x lo hi a) : ¬ x.y.inputs a := fun hin ↦ by
  have hfb := hx.frameNoWrap
  unfold NoWrap at hfb
  obtain ⟨hm, hs, ho, -⟩ := hx.inputOff hin
  rcases h with ⟨h1, h2⟩ | h | h | h
  · exact hs (hx.frameRet (by omega) (by omega))
  · exact hs (hx.lowRet h)
  · exact ho.1 h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- **Slots of the frame out of `[lo, hi)` survive a step's write.** -/
theorem Ok.slots_stepW (hx : Ok x) {lo hi o : Nat} {d d' : DataMem}
    {xs : Array (Option E)} (h : SlotsAt d (off x.fb o) xs) (hk : Kept d d')
    (hs : SameOutside d d' (StepW x lo hi)) (hsep : o + 24 * xs.size ≤ lo ∨ hi ≤ o)
    (hin : o + 24 * xs.size ≤ fsz + 8) : SlotsAt d' (off x.fb o) xs := by
  have hfb := hx.frameNoWrap
  unfold NoWrap at hfb
  refine SlotsAt.keep h hk hs fun i hi' hw ↦ ?_
  have hb := hx.frameByte (i := o + i) (by omega)
  rw [show off x.fb o + BitVec.ofNat 64 i = x.fb + BitVec.ofNat 64 (o + i) by
    rw [off, BitVec.add_assoc, BitVec.ofNat_add]] at hw
  rcases hw with ⟨h1, h2⟩ | hw | hw | hw
  · rw [hb.1] at h1 h2; omega
  · have := hx.lowRet hw
    have e : (x.fb - x.lo).toNat = x.fb.toNat - x.lo.toNat := by
      have := hx.fb_toNat; have := hx.lo_toNat; have := hx.big
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    have := hx.fb_toNat; have := hx.lo_toNat; have := hx.big
    rw [e, inRange_iff (by have := hx.rsp_toNat; omega), hb.1] at hw
    omega
  · exact (hx.stackOff hb.2).1 hw
  · exact (hx.stackOff hb.2).2.1 hw

/-- **The output's bytes survive a step's write.** -/
theorem Ok.lvAt_stepW (hx : Ok x) {lo hi : Nat} (hh : hi ≤ fsz + 8) {d0 d d' : DataMem} {lv : Levels}
    (h : LvAt x.y d0 lv d) (hs : SameOutside d d' (StepW x lo hi)) : LvAt x.y d0 lv d' := fun p hp ↦
  (hs p fun hw ↦ hx.stepW_out hh hw hp).trans (h p hp)

/-- The callee's stack at a call from RSP the frame's base is in a step's write. -/
theorem Ok.callee_stepW (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fb) {lo hi : Nat}
    {a : BitVec 64} (h : scratch m1 x.S' a) : StepW x lo hi a :=
  .inr (.inl (hx.calleeOut hr h).1)

end

end

end ProverX64V3Clmul.Pool.Leaves
