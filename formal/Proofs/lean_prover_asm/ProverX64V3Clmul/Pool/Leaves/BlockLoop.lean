module

public import ProverX64V3Clmul.Pool.Leaves.BlockSteps

/-!
# `build_leaves`' trampoline: a block, then the group's next

- `block_body`: from a block's head, its steps to `m6` (the block done, `Pdone`), or a stop entry;
- `m6_step`: the task's end (the task's last chunk), the next chunk, or the next block;
- `blocks_run`, `chunks_run`, `tasks_run`: the loops, by the blocks left, the chunks left and the
  tasks left;
- `trampoline_run`: from the entry, the claim's end (`ClaimEnd`) or a stop entry.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Sym.Lin ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Bus.X64 (ProductsIntoSpec)
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0

public section

/-- Two offsets from `b` within `b`'s `c` bytes are equal only if they are. -/
theorem off_eq_iff {b : BitVec 64} {a c : Nat} (ha : 0 < a) (hac : a ≤ c) (hc : b.toNat + c ≤ 2 ^ 64) :
    decide (b + BitVec.ofNat 64 a = b + BitVec.ofNat 64 c) = decide (a = c) := by
  by_cases h : a = c
  · subst h; simp
  · rw [decide_eq_false h, decide_eq_false]
    intro he
    have h' := congrArg BitVec.toNat he
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h'
    have := b.isLt
    generalize b.toNat = B at *
    omega

theorem KeepCtx.trans {g g' g'' : Nat → BitVec 64} (h1 : KeepCtx g g') (h2 : KeepCtx g' g'') :
    KeepCtx g g'' := fun j hj ↦ (h2 j hj).trans (h1 j hj)

section
variable [Host] {k : Nat} {x : Ctx}

/-- One more step of a block: a cut `B` from every state at `A`, keeping the context. -/
theorem stepK {A B : Cut2} {PA PB : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (h : Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 fsz x.Out NoH A PA g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') ∨ AtStop st') st)
    (step : ∀ g' st', At2 k x.m0 fsz x.Out NoH A PA g' st' (rtRel x.σ0.own) → Eventually (step1 Host.exe) (fun st'' ↦
      (∃ g'', At2 k x.m0 fsz x.Out NoH B PB g'' st'' (rtRel x.σ0.own) ∧ KeepCtx g' g'') ∨ AtStop st'') st') :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 fsz x.Out NoH B PB g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') ∨ AtStop st') st :=
  h.bind fun st1 h1 ↦ match h1 with
    | .inl ⟨g1, hA1, hk1⟩ => (step g1 st1 hA1).mono fun _ h2 ↦ h2.imp (fun ⟨g2, hB, hk2⟩ ↦ ⟨g2, hB, hk1.trans hk2⟩) id
    | .inr hs => .done _ (.inr hs)

/-- A step that cannot stop, as one that can. -/
theorem stopless {B : Cut2} {PB : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (h : Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 fsz x.Out NoH B PB g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 fsz x.Out NoH B PB g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') ∨ AtStop st') st :=
  h.mono fun _ h ↦ .inl h

/-- **A block's steps**: from its head, `fill`, the products, the paddings and the three copies,
to `m6` with the block's chunk state, or a stop entry. -/
theorem block_body (hp : Placed code k) (hdk : DfKept) (hx : Ok x) (hfs : FillSpec x.rt x.S')
    (hps : ProductsIntoSpec x.S') (hms : MemcpySpec x.S') {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH block (Pb x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 fsz x.Out NoH m6 (Pdone x) g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') ∨ AtStop st') st := by
  refine stepK (stepK (stepK (stepK (stepK (stepK (stepK (stepK (stepK (stepK (stepK (stepK (stepK
    (stepK (block_step hp hdk hx hfs hA)
    fun _ _ h ↦ filled_step hp hx hps h)
    fun _ _ h ↦ prod1_step hp hx hps h)
    fun _ _ h ↦ stopless (prod2_step hp hx h))
    fun _ _ h ↦ stopless (ones16_step hp hx h))
    fun _ _ h ↦ ones16_side hp hx h)
    fun _ _ h ↦ side_step hp hx hms h)
    fun _ _ h ↦ stopless (m1_step hp hx h))
    fun _ _ h ↦ x1_step hp hx hms h)
    fun _ _ h ↦ m2_step hp hx hms h)
    fun _ _ h ↦ stopless (m3_step hp hx h))
    fun _ _ h ↦ x2_step hp hx hms h)
    fun _ _ h ↦ m4_step hp hx hms h)
    fun _ _ h ↦ stopless (m5_step hp hx h))
    fun _ _ h ↦ x3_step hp hx hms h

/-- The measure of the block loop: the block's address, rising by `88` a block below `2 ^ 64`. -/
abbrev blocksLeft (g : Nat → BitVec 64) : Nat := 2 ^ 64 - (g 31).toNat

/-- The block loop's test: the next block is the group's end. -/
theorem blockEnd_eval {g : Nat → BitVec 64} {ci j : Nat} (hC : BlockCtx x g ci j)
    (hr : x.y.ReadsAt x.m0.dmem) {env : Env} (hv : env.vars = g) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.var 31) (.lit 88)) (.var 32)).eval env =
      decide (j + 1 = (grpOf x.y (g 22).toNat).length) ∧
      (g 31).toNat = (x.y.bps (task x.y (g 22).toNat).1).toNat + 88 * j ∧
      (x.y.bps (task x.y (g 22).toNat).1).toNat + 88 * (grpOf x.y (g 22).toNat).length ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, ⟨hgrp, -, -, -⟩, ⟨hj, f31, -, f32⟩⟩ := hC
  have hgl := grpOf_eq hgrp
  have hnw := (R.group hr hgrp).2.2.1
  rw [← hgl] at hnw
  unfold NoWrap at hnw
  have e31 : (g 31).toNat = (x.y.bps (task x.y (g 22).toNat).1).toNat + 88 * j := by
    rw [f31]; exact toNat_off (by omega)
  refine ⟨?_, e31, hnw⟩
  show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.vars 31) (BitVec.ofNat 64 88)) (env.vars 32) = _
  rw [hv, eq_eval, Lin.add_apply, f31, f32, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [off_eq_iff (by omega) (by omega) hnw]
  exact decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩
end

section
variable [Host] {k : Nat} {x : Ctx}

/-! ## After a block -/

/-- `ChunkEnd` from a block done that is the group's last. -/
theorem chunkEnd_of_done {g : Nat → BitVec 64} {ci j : Nat} {d : MachineData} (hC : BlockCtx x g ci j)
    (hrt : Rt x d) (hdf : d.df = false) (hst : StAt x (tk g) (stB x.y (tk g) ci (j + 1)) d)
    (hlast : j + 1 = (grpOf x.y (tk g)).length) : ChunkEnd x g ci d := by
  obtain ⟨hB, hT, hCk, hne, -, -⟩ := hC
  refine ⟨hB, hT, hCk, hne, hrt, ?_, hdf⟩
  rw [stC_succ hCk.2.2.2.2.2.2.2.2.2, ← hlast]
  exact hst

/-- **After a block**: the task's end (the chunk the task's last), the next chunk, or the next
block, the chunks left dropping at the next chunk and the blocks left at the next block. -/
theorem m6_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH m6 (Pdone x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 fsz x.Out NoH tend (Pt x) g' st' (rtRel x.σ0.own) ∧ g' 22 = g 22) ∨
      (∃ g', At2 k x.m0 fsz x.Out NoH chunk (Pc x) g' st' (rtRel x.σ0.own) ∧ g' 22 = g 22 ∧ (g' 28).toNat <
        (g 28).toNat) ∨
      (∃ g', At2 k x.m0 fsz x.Out NoH block (Pb x) g' st' (rtRel x.σ0.own) ∧ g' 22 = g 22 ∧ g' 28 = g 28 ∧
        blocksLeft g' < blocksLeft g)) st := by
  obtain ⟨ci, j, hC, hrt, hdf, hst⟩ := hA.p
  have hr := hx.readsAt hA rfl rfl fun _ h ↦ h
  have hC' := hC
  obtain ⟨⟨f20, f21, f81⟩, ⟨ht1, ht2, f22, f23⟩, ⟨f24, f25, f82, f26, f83, f27, f86, f28, f29, hci⟩,
    hne, ⟨hgrp, f30, f33, f34⟩, ⟨hj, f31, f85, f32⟩⟩ := hC
  let env := m6.envAt k g st.data
  obtain ⟨hend, e31, hbw⟩ := blockEnd_eval hC' hx.reads0 (g := g) (env := env) rfl
  have htl : (g 22).toNat < x.y.tasks.length := by have := hx.stopLe; omega
  have hnl := nch_lt hx htl
  have hcond := chunkTest_eval (x := x) (g := g) (env := env) rfl ⟨f24, f25, f82, f26, f83, f27, f86, f28, f29, hci⟩ hnl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wM6 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the group's last block, the task's last chunk
    have hlast : j + 1 = (grpOf x.y (g 22).toNat).length := by
      have h1 := hc.2.1; simp only at h1; rw [hend] at h1; simpa using h1
    have hl2 : ci + 1 = nchOf x.y (g 22).toNat := by
      have h1 := hc.1; simp only at h1; rw [hcond] at h1; simpa using h1
    obtain ⟨hrt', hst'⟩ := hx.lowKeep hA rfl hm low_wM6_S0 hrt hst
    exact .done _ (.inl ⟨g, chunkEnd_tend hA rfl rfl hm hpc e_m6_tend
      (chunkEnd_of_done hC' hrt' (hm.df.trans hdf) hst' hlast) hl2, rfl⟩)
  · -- the group's last block, not the task's last chunk
    have hlast : j + 1 = (grpOf x.y (g 22).toNat).length := by
      have h1 := hc.2.1; simp only at h1; rw [hend] at h1; simpa using h1
    have hnext : ci + 1 < nchOf x.y (g 22).toNat := by
      have h1 := hc.1; simp only at h1; rw [hcond] at h1; simp at h1; omega
    obtain ⟨hrt', hst'⟩ := hx.lowKeep hA rfl hm low_wM6_S0 hrt hst
    have hr' := (hx.leaf hA (.inl rfl) rfl hm (writes_edge e_m6_chunk)).2.2.2
    exact .done _ (.inr (.inl ⟨_, chunkEnd_chunk hx hA rfl rfl hm hpc e_m6_chunk
      (chunkEnd_of_done hC' hrt' (hm.df.trans hdf) hst' hlast) hr' hnext, gOf_var rfl,
      chunk28_lt (env := env) f28 (by omega) (by omega)⟩))
  · -- the next block
    have hnx : j + 1 < (grpOf x.y (g 22).toNat).length := by
      have h1 := hc.1; simp only at h1; rw [hend] at h1; simp at h1; omega
    obtain ⟨hk, -⟩ := (hx.lowWrites hA rfl hm low_wM6_S1).symm
    obtain ⟨hrt', hst'⟩ := hx.lowKeep hA rfl hm low_wM6_S1 hrt hst
    have hk0 : KeptRel (rtRel x.σ0.own) x.m0.dmem st1.data.dmem := hA.kept.trans hk
    have hr' := (hx.leaf hA (.inl rfl) rfl hm (writes_edge e_m6_block)).2.2.2
    have hG := R.group hr hgrp
    have hgl := grpOf_eq hgrp
    have nwB := hG.2.2.1
    rw [← hgl] at nwB
    unfold NoWrap at nwB
    have ov : ∀ q, q ∉ [31, 85] → gOf σB' env q = g q := fun q hq ↦
      gOf_var (lookup_none_of (by rw [show σB'.map Prod.fst = [31, 85] from rfl]; exact hq))
    have e31' : gOf σB' env 31 = off (x.y.bps (task x.y (g 22).toNat).1) (88 * (j + 1)) := by
      rw [gOf_some rfl]
      show BinOp.apply .add .W64 (g 31) (BitVec.ofNat 64 88) = _
      rw [f31, Lin.add_apply, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    have e85' : gOf σB' env 85 = off (x.y.bps (task x.y (g 22).toNat).1) (88 * (j + 1) + 24) := by
      rw [gOf_some rfl]
      show BinOp.apply .add .W64 (g 31) (BitVec.ofNat 64 112) = _
      rw [f31, Lin.add_apply, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    have o22 : gOf σB' env 22 = g 22 := ov 22 (by decide)
    have hleft : blocksLeft (gOf σB' env) < blocksLeft g := by
      have h1 : (gOf σB' env 31).toNat = (x.y.bps (task x.y (g 22).toNat).1).toNat + 88 * (j + 1) := by
        rw [e31']; exact toNat_off (by omega)
      simp only [blocksLeft]
      rw [h1, e31]
      omega
    refine .done _ (.inr (.inr ⟨gOf σB' env, frameEdge (B := block) (σ := σB') (p := 11) (P' := Pb x) hA rfl
      (fun q hq ↦ by simp only [m6, bcut, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) hm hpc
      e_m6_block rfl rfl ?_ ?_ (fun q hq ↦ by cases hq) ?_, o22, ov 28 (by decide), hleft⟩))
    · refine fresh_in hx hk0 ro_block rfl rfl ((ov 17 (by decide)).trans (g17_of hA)) (by decide)
        fun r hr11 b n hb ↦ ?_
      have hr11' : r = 11 := by have := regions_lt (B := block.toCut) hb; have : block.rs.length = 12 := rfl; omega
      subst hr11'
      rw [Cut.regions_get] at hb
      simp only [show block.rs[11]? = some (85, 32) from rfl, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [e85']
      have := hx.rgBlk hgrp (j := j + 1) (by rw [← hgl]; exact hnx)
      exact ⟨by decide, by unfold NoWrap; rw [toNat_off (by omega)]; omega, this⟩
    · have hC2 : BlockCtx x (gOf σB' env) ci (j + 1) := by
        unfold BlockCtx BaseG TaskG ChunkG GrpG BlockG
        rw [o22]
        exact ⟨⟨(ov 20 (by decide)).trans f20, (ov 21 (by decide)).trans f21, (ov 81 (by decide)).trans f81⟩,
          ⟨ht1, ht2, o22.trans f22, (ov 23 (by decide)).trans f23⟩,
          ⟨(ov 24 (by decide)).trans f24, (ov 25 (by decide)).trans f25, (ov 82 (by decide)).trans f82,
            (ov 26 (by decide)).trans f26, (ov 83 (by decide)).trans f83, (ov 27 (by decide)).trans f27,
            (ov 86 (by decide)).trans f86, (ov 28 (by decide)).trans f28, (ov 29 (by decide)).trans f29, hci⟩,
          hne, ⟨hgrp, (ov 30 (by decide)).trans f30, (ov 33 (by decide)).trans f33, (ov 34 (by decide)).trans f34⟩,
          ⟨hnx, e31', e85', (ov 32 (by decide)).trans f32⟩⟩
      exact blockAl_ok rfl hC2 hr'
    · show Pb x (gOf σB' env) st1.data
      unfold Pb
      rw [o22]
      refine ⟨ci, j + 1, ⟨⟨(ov 20 (by decide)).trans f20, (ov 21 (by decide)).trans f21,
        (ov 81 (by decide)).trans f81⟩, ⟨ht1, ht2, o22.trans f22, (ov 23 (by decide)).trans f23⟩,
        ⟨(ov 24 (by decide)).trans f24, (ov 25 (by decide)).trans f25, (ov 82 (by decide)).trans f82,
          (ov 26 (by decide)).trans f26, (ov 83 (by decide)).trans f83, (ov 27 (by decide)).trans f27,
          (ov 86 (by decide)).trans f86, (ov 28 (by decide)).trans f28, (ov 29 (by decide)).trans f29, hci⟩,
        hne, ⟨hgrp, (ov 30 (by decide)).trans f30, (ov 33 (by decide)).trans f33, (ov 34 (by decide)).trans f34⟩,
        ⟨hnx, e31', e85', (ov 32 (by decide)).trans f32⟩⟩, hrt', hst', hm.df.trans hdf⟩

/-! ## The loops -/

/-- **A group's blocks**, from a block's head: the task's end, or the next chunk, the chunks left
dropping, or a stop entry. -/
theorem blocks_run (hp : Placed code k) (hdk : DfKept) (hx : Ok x) (hfs : FillSpec x.rt x.S')
    (hps : ProductsIntoSpec x.S') (hms : MemcpySpec x.S') :
    ∀ (n : Nat) {g : Nat → BitVec 64} {st : MachineState}, blocksLeft g < n →
      At2 k x.m0 fsz x.Out NoH block (Pb x) g st (rtRel x.σ0.own) →
      Eventually (step1 Host.exe) (fun st' ↦
        (∃ g', At2 k x.m0 fsz x.Out NoH tend (Pt x) g' st' (rtRel x.σ0.own) ∧ g' 22 = g 22) ∨
        (∃ g', At2 k x.m0 fsz x.Out NoH chunk (Pc x) g' st' (rtRel x.σ0.own) ∧ g' 22 = g 22 ∧ (g' 28).toNat <
          (g 28).toNat) ∨
        AtStop st') st
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, g, st, hn, hA => by
    refine (block_body hp hdk hx hfs hps hms hA).bind fun st1 h1 ↦ ?_
    rcases h1 with ⟨g1, hA1, hk1⟩ | hs
    · have k22 := hk1 22 (by decide)
      have k28 := hk1 28 (by decide)
      have hbl : blocksLeft g1 = blocksLeft g := by
        simp only [blocksLeft, hk1 31 (by decide)]
      refine (m6_step hp hx hA1).bind fun st2 h2 ↦ ?_
      rcases h2 with ⟨g2, hA2, e22⟩ | ⟨g2, hA2, e22, e28⟩ | ⟨g2, hA2, e22, e28, hlt⟩
      · exact .done _ (.inl ⟨g2, hA2, e22.trans k22⟩)
      · exact .done _ (.inr (.inl ⟨g2, hA2, e22.trans k22, by rw [← k28]; exact e28⟩))
      · refine (blocks_run hp hdk hx hfs hps hms n (by omega) hA2).mono fun st3 h3 ↦ ?_
        rcases h3 with ⟨g3, hA3, e3⟩ | ⟨g3, hA3, e3, l3⟩ | hs
        · exact .inl ⟨g3, hA3, e3.trans (e22.trans k22)⟩
        · exact .inr (.inl ⟨g3, hA3, e3.trans (e22.trans k22), by rw [← k28, ← e28]; exact l3⟩)
        · exact .inr (.inr hs)
    · exact .done _ (.inr (.inr hs))

/-- **A task's chunks**, from a chunk's head: the task's end, or a stop entry. -/
theorem chunks_run (hp : Placed code k) (hdk : DfKept) (hx : Ok x) (hfs : FillSpec x.rt x.S')
    (hps : ProductsIntoSpec x.S') (hms : MemcpySpec x.S') :
    ∀ (n : Nat) {g : Nat → BitVec 64} {st : MachineState}, (g 28).toNat < n →
      At2 k x.m0 fsz x.Out NoH chunk (Pc x) g st (rtRel x.σ0.own) →
      Eventually (step1 Host.exe) (fun st' ↦
        (∃ g', At2 k x.m0 fsz x.Out NoH tend (Pt x) g' st' (rtRel x.σ0.own) ∧ g' 22 = g 22) ∨ AtStop st') st
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, g, st, hn, hA => by
    refine (chunk_step hp hx hA).bind fun st1 h1 ↦ ?_
    rcases h1 with ⟨g1, hA1, e22, e28⟩ | hs
    · refine (grp_step hp hx hA1).bind fun st2 h2 ↦ ?_
      rcases h2 with ⟨g2, hA2, f22⟩ | ⟨g2, hA2, f22, f28⟩ | ⟨g2, hA2, f22, f28⟩
      · exact .done _ (.inl ⟨g2, hA2, f22.trans e22⟩)
      · refine (chunks_run hp hdk hx hfs hps hms n (by rw [← e28] at hn; omega) hA2).mono fun _ h ↦ ?_
        exact h.imp (fun ⟨g3, hA3, f3⟩ ↦ ⟨g3, hA3, f3.trans (f22.trans e22)⟩) id
      · refine (blocks_run hp hdk hx hfs hps hms _ (Nat.lt_succ_self _) hA2).bind fun st3 h3 ↦ ?_
        rcases h3 with ⟨g3, hA3, f3⟩ | ⟨g3, hA3, f3, l3⟩ | hs
        · exact .done _ (.inl ⟨g3, hA3, f3.trans (f22.trans e22)⟩)
        · refine (chunks_run hp hdk hx hfs hps hms n (by rw [f28, e28] at l3; omega) hA3).mono fun _ h ↦ ?_
          exact h.imp (fun ⟨g4, hA4, f4⟩ ↦ ⟨g4, hA4, f4.trans (f3.trans (f22.trans e22))⟩) id
        · exact .done _ (.inr hs)
    · exact .done _ (.inr hs)

/-- **The claim's tasks**, from the task loop's head: the claim's end, or a stop entry. -/
theorem tasks_run (hp : Placed code k) (hdk : DfKept) (hx : Ok x) (hfs : FillSpec x.rt x.S')
    (hps : ProductsIntoSpec x.S') (hms : MemcpySpec x.S') :
    ∀ (n : Nat) {g : Nat → BitVec 64} {st : MachineState}, x.stop - (g 22).toNat ≤ n →
      At2 k x.m0 fsz x.Out NoH head (Ph x) g st (rtRel x.σ0.own) →
      Eventually (step1 Host.exe) (ClaimEnd x) st
  | n, g, st, hn, hA => by
    have ht : (g 22).toNat < x.stop := hA.p.2.1.2.1
    -- the task's end, from the head
    have hend : ∀ st1 g1, At2 k x.m0 fsz x.Out NoH tend (Pt x) g1 st1 (rtRel x.σ0.own) → (g1 22).toNat = (g 22).toNat →
        Eventually (step1 Host.exe) (ClaimEnd x) st1 := fun st1 g1 hA1 e1 ↦ by
      refine (tend_step hp hx hA1).bind fun st2 h2 ↦ ?_
      rcases h2 with ⟨g2, hA2, e2⟩ | hc
      · match n, hn with
        | 0, hn => omega
        | n + 1, hn => exact tasks_run hp hdk hx hfs hps hms n (by omega) hA2
      · exact .done _ hc
    refine (head_step hp hx hA).bind fun st1 h1 ↦ ?_
    unfold HeadEnd at h1
    rcases h1 with ⟨g1, hA1, e1⟩ | ⟨g1, hA1, e1⟩ | hs
    · exact hend st1 g1 hA1 e1
    · refine (chunks_run hp hdk hx hfs hps hms _ (Nat.lt_succ_self _) hA1).bind fun st2 h2 ↦ ?_
      rcases h2 with ⟨g2, hA2, e2⟩ | hs
      · exact hend st2 g2 hA2 (by rw [e2]; exact e1)
      · exact .done _ (.inr hs)
    · exact .done _ (.inr hs)

/-- **The trampoline on a claim**: from its entry, the claim's end (`ClaimEnd`), or a stop entry. -/
theorem trampoline_run (hp : Placed code k) (hdk : DfKept) (hx : Ok x) (hfs : FillSpec x.rt x.S')
    (hps : ProductsIntoSpec x.S') (hms : MemcpySpec x.S') :
    Eventually (step1 Host.exe) (ClaimEnd x) ⟨x.m0, Host.addrOf (k + entry.i)⟩ :=
  (to_head hp hx).bind fun _ ⟨_, hA, _⟩ ↦ tasks_run hp hdk hx hfs hps hms _ le_rfl hA

end

end

end ProverX64V3Clmul.Pool.Leaves
