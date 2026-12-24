module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueWalks
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueModel
public import ProverX64V3Clmul.KeccakGkr.Prove.SwCall
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FreeState
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# `AtInstance::value`'s dispatch: the chunk and the task count (x86-64)

From `c1239` to `TOPOLOGY`'s read (`c1272`): `chunk = min(512, n)` is `512` (`n = 2^n_log` with
`n_log ≥ 9`), `n / chunk` the task count `tasksM c` by `divq` (`c1250`) or, for `n < 2^32`, `divl`
(`c1254`), then `fold_reduce`'s closures in the frame.

- `MidK.congr`, `AtI.congr`, `blk1239_congr`, `P1239.congr`: the seam's facts read only the ghosts
  below `122`;
- `AtI.keep`, `MidRun.keep`, `P1239.keep`: the seam's facts across the function's writes on its
  stack that miss the first claim's `mu`;
- `PDiv`: `P1239` with the chunk (`122`), the task count (`123`) and the remainder (`124`);
  `PDivL`: with `n < 2^32`, at `divl`.

The steps are `Mid.ValueSteps`'.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile

/-! ## The seam's facts read the ghosts below `122` -/

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d : MachineData}

omit [Kraken.Labels] in
theorem MidK.congr (h : MidK c g d) (e : ∀ i < 122, g' i = g i) : MidK c g' d := by
  have e30 := e 30 (by decide); have e31 := e 31 (by decide); have e56 := e 56 (by decide)
  have e35 := e 35 (by decide); have e36 := e 36 (by decide); have e37 := e 37 (by decide)
  have e38 := e 38 (by decide); have e39 := e 39 (by decide); have e43 := e 43 (by decide)
  have e51 := e 51 (by decide); have e52 := e 52 (by decide); have e53 := e 53 (by decide)
  exact ⟨h.df, e30.trans h.g30, e31.trans h.g31, e56.trans h.g56, by rw [e36]; exact h.seg,
    e37.trans h.segLen, by rw [e35]; exact h.segCap, fun h0 ↦ e35.trans (h.segCap0 h0),
    by rw [e38]; exact h.point, by rw [e39]; exact h.pointLen, by rw [e43]; exact h.clone,
    h.weightsLen, h.mu, by rw [e52]; exact h.eq, by rw [e53, e51]; exact h.eqLen, h.value⟩

omit [Kraken.Labels] in
theorem AtI.congr (h : AtI c g d) (e : ∀ i < 122, g' i = g i) : AtI c g' d := by
  have e81 := e 81 (by decide); have e82 := e 82 (by decide); have e83 := e 83 (by decide)
  have e84 := e 84 (by decide); have e85 := e 85 (by decide); have e86 := e 86 (by decide)
  have e87 := e 87 (by decide); have e88 := e 88 (by decide); have e89 := e 89 (by decide)
  exact ⟨by rw [e82]; exact h.sums, by rw [e83, e81]; exact h.sumsLen, by rw [e85]; exact h.cw,
    by rw [e86, e84]; exact h.cwLen, by rw [e88]; exact h.bw, by rw [e89, e87]; exact h.bwLen,
    by rw [e82]; exact h.sumsAl⟩

omit [Kraken.Labels] in
theorem blk1239_congr (e : ∀ i < 122, g' i = g i) : blk1239 c g' = blk1239 c g := by
  simp only [blk1239, keptBl, segBl, e 35 (by decide), e 36 (by decide), e 38 (by decide),
    e 43 (by decide), e 51 (by decide), e 52 (by decide), e 81 (by decide), e 82 (by decide),
    e 84 (by decide), e 85 (by decide), e 87 (by decide), e 88 (by decide)]

theorem P1239.congr (h : P1239 c g d) (e : ∀ i < 122, g' i = g i) : P1239 c g' d :=
  ⟨h.k.congr e, h.ai.congr e,
    ⟨(e 112 (by decide)).trans h.tls.1, (e 113 (by decide)).trans h.tls.2⟩,
    by rw [blk1239_congr e]; exact h.run⟩

/-- `P1239` across a change of the machine that keeps memory and the direction flag. -/
theorem P1239.of_dmem (h : P1239 c g d) {d' : MachineData} (hd : d'.dmem = d.dmem)
    (hdf : d'.df = d.df) : P1239 c g d' := by
  obtain ⟨hk, hai, htls, hrun⟩ := h
  obtain ⟨⟨lines, σc, hr⟩, hpos, hdisj⟩ := hrun
  have hr' : RunAt c lines (blk1239 c g) (sp1 c) σc d' := by
    obtain ⟨f, kp, bls, blo, dsp, lf, sx, ps, arr⟩ := hr
    exact ⟨f.congr hd, kp, bls, by rw [hd]; exact blo, by rw [hd]; exact dsp, lf,
      by rw [hd]; exact sx, by rw [hd]; exact ps, by rw [hd]; exact arr⟩
  refine ⟨?_, ?_, htls, ⟨lines, σc, hr'⟩, hpos, hdisj⟩
  · obtain ⟨df, g30, g31, g56, seg, sl, sc, sc0, pt, pl, cl, wl, mu, eq, el, v⟩ := hk
    exact ⟨hdf.trans df, g30, g31, g56, by rw [hd]; exact seg, sl, sc, sc0, by rw [hd]; exact pt,
      pl, by rw [hd]; exact cl, wl, by rw [hd]; exact mu, by rw [hd]; exact eq, el, v⟩
  · obtain ⟨s, sl, cw, cwl, bw, bwl, al⟩ := hai
    exact ⟨by rw [hd]; exact s, sl, by rw [hd]; exact cw, cwl, by rw [hd]; exact bw, bwl, al⟩

end

/-! ## The seam's facts across the function's writes -/

public section

variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d d' : MachineData}

omit [Kraken.Labels] in
/-- **The `AtInstance` across a change of memory** that keeps `blk1239`'s blocks. -/
theorem AtI.keep (h : AtI c g d) (hag : AgreeBl (blk1239 c g) d.dmem d'.dmem) : AtI c g d' := by
  have hs : AgreeOn d.dmem d'.dmem (g 82) (48 * nM c) :=
    agreeOn_capBl (hag.of_sub fun b hb ↦ by simp [blk1239, hb]) h.sumsLen.2.2
  have hbwlt : c.output.blockWeights.size < 2 ^ 64 := by
    have := h.bw.2.2.1
    simp only [Array.length_toList] at this
    omega
  have hbw : AgreeOn d.dmem d'.dmem (g 88) (24 * c.output.blockWeights.size) :=
    agreeOn_capBl (cap := g 87) (hag.of_sub fun b hb ↦ by simp [blk1239, hb]) (by
      rw [h.bwLen.2, h.bwLen.1, toNat_ofNat_lt hbwlt])
  exact { h with
    sums := pairsAt_keep h.sums (by rw [toNat_ofNat_eq, h.sumsLen.1]; exact hs.mono (by omega))
    cw := sliceE_keep h.cw (by
      rw [toNat_ofNat_eq]
      exact agreeOn_capBl (b := g 85) (cap := g 84) (size := 24)
        (hag.of_sub fun b hb ↦ by
          unfold capBl at hb
          split at hb
          · simp at hb
          · simp only [List.mem_singleton] at hb; subst hb; simp [blk1239])
        (by simpa using h.cwLen.2.1))
    bw := sliceE_keep h.bw (by rw [toNat_ofNat_eq]; exact hbw.mono (by simp)) }

/-- **The run across the function's writes** on its stack. -/
theorem MidRun.keep (he : Entry c) {bl : List Region} (h : MidRun c bl d)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p) : MidRun c bl d' := by
  obtain ⟨⟨lines, σc, hr⟩, hpos, hdj⟩ := h
  exact ⟨⟨lines, σc, hr.write he hk hs fun p hp ↦ .inl (hW p hp)⟩, hpos, hdj⟩

/-- **`P1239` across the function's writes** on its stack (`W`) that keep the first claim's
`mu`. -/
theorem P1239.keep (he : Entry c) (h : P1239 c g d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p)
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) 384) (hdf : d'.df = false) :
    P1239 c g d' := by
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := h.run
  have hag : AgreeBl (blk1239 c g) d.dmem d'.dmem := hr.agree_stack he hs hW
  have hmuL : 24 * (firstM c).mu.length = 384 := by
    rw [show (firstM c).mu = muM c from rfl, muM_length he]
  exact ⟨h.k.keep (hag.of_sub fun b hb ↦ by simp [blk1239, hb]) (by rw [hmuL]; exact hmu) hdf,
    h.ai.keep hag, h.tls, h.run.keep he hk hs hW⟩

end

/-! ## The chunk and the task count -/

@[expose] public section

variable [Kraken.Labels]

/-- **From the division on** (`c1250` to `c1272`): `P1239`, the chunk `512` (ghost `122`), the task
count `tasksM c` (`123`), the remainder `0` (`124`). -/
structure PDiv (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  p : P1239 c g d
  chunk : g 122 = 512#64
  tasks : g 123 = BitVec.ofNat 64 (tasksM c)
  rem : g 124 = 0#64

/-- **At `divl`** (`c1254`): `PDiv`, and `n` below `2^32` (`n >> 32` is `0`, `1247`). -/
def PDivL (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PDiv c g d ∧ nM c < 2 ^ 32

end

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d d' : MachineData}

theorem PDiv.of_dmem (h : PDiv c g d) (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) :
    PDiv c g d' :=
  ⟨h.p.of_dmem hd hdf, h.chunk, h.tasks, h.rem⟩

theorem PDiv.keep (he : Entry c) (h : PDiv c g d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p)
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) 384) (hdf : d'.df = false) :
    PDiv c g d' :=
  ⟨h.p.keep he hk hs hW hmu hdf, h.chunk, h.tasks, h.rem⟩

/-- `PDiv` with other ghosts, the same below `125`. -/
theorem PDiv.congr (h : PDiv c g d) (e : ∀ i < 125, g' i = g i) : PDiv c g' d :=
  ⟨h.p.congr fun i hi ↦ e i (by omega), (e 122 (by decide)).trans h.chunk,
    (e 123 (by decide)).trans h.tasks, (e 124 (by decide)).trans h.rem⟩

end

public section

variable [Kraken.Labels] {c : Call}

/-- `n = 2^n_log`, `9 ≤ n_log < 59`. -/
theorem nM_facts (he : Entry c) :
    nM c = 2 ^ c.w.shape.nLog ∧ 9 ≤ c.w.shape.nLog ∧ c.w.shape.nLog < 59 :=
  ⟨rfl, he.shape.nLog_ge, he.nLog59⟩

theorem chunkM_eq (he : Entry c) : chunkM c = 512 := by
  obtain ⟨hn, h9, -⟩ := nM_facts he
  unfold chunkM; rw [hn]
  exact Nat.min_eq_left (le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) h9))

theorem tasksM_eq (he : Entry c) : tasksM c = nM c / 512 := by
  unfold tasksM; rw [chunkM_eq he]

theorem nM_lt (he : Entry c) : nM c < 2 ^ 59 :=
  Nat.pow_lt_pow_right (by decide) (nM_facts he).2.2

theorem nM_ge (he : Entry c) : 512 ≤ nM c :=
  le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) (nM_facts he).2.1)

theorem tasksM_lt (he : Entry c) : tasksM c < 2 ^ 64 := by
  rw [tasksM_eq he]; have := nM_lt he; omega

theorem nM_mod (he : Entry c) : nM c % 512 = 0 := by
  obtain ⟨hn, h9, -⟩ := nM_facts he
  rw [hn, show c.w.shape.nLog = 9 + (c.w.shape.nLog - 9) by omega, Nat.pow_add]
  exact Nat.mul_mod_right _ _

/-- The edge into the division: the chunk, the task count and the remainder evaluate as `PDiv`
has them. -/
theorem σDiv_eval (he : Entry c) {env : Env} (h83 : env.vars 83 = BitVec.ofNat 64 (nM c)) :
    chunkS.eval env = 512#64 ∧
      (Sym.bin .shr .W64 (.var 83) (.lit 9)).eval env = BitVec.ofNat 64 (tasksM c) := by
  have hlt := nM_lt he
  have hge := nM_ge he
  have hm : nM c % 18446744073709551616 = nM c := Nat.mod_eq_of_lt (by omega)
  constructor
  · simp [chunkS, Sym.eval, SBool.eval, CmpOp.apply, h83, BitVec.ult]
    intro h; omega
  · rw [tasksM_eq he]
    apply BitVec.eq_of_toNat_eq
    have h9 : (BitVec.toNat (low Width.W8 9#64) &&& shiftMask Width.W64) = 9 := by decide
    simp [Sym.eval, BinOp.apply, h83, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hm,
      shiftCount, h9]
    omega

end

end ProverX64V3Clmul.KeccakGkr.Prove
