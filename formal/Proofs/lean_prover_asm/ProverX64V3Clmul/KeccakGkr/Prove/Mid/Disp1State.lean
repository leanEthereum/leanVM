module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SeamsKeep
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Cuts
public import ProverX64V3Clmul.KeccakGkr.Prove.Steps
public import ProverX64V3Clmul.KeccakGkr.Prove.Claim

/-!
# `Witness::prove` from the groups to the `BitFold`s' dispatch: the states (x86-64)

The facts at the cuts of `Disp1Cuts`, from `P702` (the groups built):

- `P724`: after the buffer's `malloc`, its result (ghost `108`) null, or a new block of the run of
  `56` bytes a group;
- `P731`: the buffer (`bufBl`, ghosts `107` capacity, `108` pointer) among the run's blocks
  (`blk731`);
- `P745`: `__tls_get_addr`'s result (ghost `113`) the thread's block plus `IN_TASK`'s offset;
- `P746`: `IN_TASK`'s address (ghost `112`).

The lemmas: `MidK.congr100`, `P702.congr` (the facts read only their ghosts), `MidRun.sublist`,
`MidRun.perm1`, `MidK.pv` and `PV.midRun` (between the seam's run and `Steps`' `PV`),
`mu_addr`, `mu_off`, `mu_call`, `agree_muWalk` (the first claim's `mu`, region `0`'s `1576` to
`1960`: a walk that writes below misses it, and so does a runtime call's stack), `P702.write`,
`P731.keep`, `P731.write` (across the function's own writes and a runtime call).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement (SliceAt F192At)

@[expose] public section

variable [Kraken.Labels]

/-- The groups' count. -/
abbrev nG (c : Call) : Nat := (groupsM c).length

/-- The `BitFold`s' buffer (ghosts `108` its pointer, `107` its capacity): none for capacity `0`. -/
def bufBl (g : Nat → BitVec 64) : List Region := capBl (g 108) (g 107) 56

/-- The run's blocks from the buffer on. -/
def blk731 (c : Call) (g : Nat → BitVec 64) : List Region := blk702 c g ++ bufBl g

/-- **After the buffer's `malloc`** (`c724`): `P702`, a group at least; the result (ghost `108`)
null, or a new block of `56` bytes a group, among the run's. -/
structure P724 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  p : P702 c g d
  ne : nG c ≠ 0
  res : g 108 = 0 ∨ g 108 ≠ 0 ∧ MidRun c ((g 108, 56 * nG c) :: blk702 c g) d

/-- **The buffer** (`c731`): `P702`, and the buffer's block (none for no group) among the run's. -/
structure P731 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  p : P702 c g d
  run : MidRun c (blk731 c g) d
  cap : g 107 = BitVec.ofNat 64 (nG c)
  nw : (g 108).toNat + 56 * nG c ≤ 2 ^ 64

/-- **`__tls_get_addr` returned** (`c745`): `P731`; ghost `113` the thread's block plus `IN_TASK`'s
`tls_index` offset. -/
structure P745 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  p : P731 c g d
  tb : g 113 = c.X.tb + BitVec.ofNat 64 c.X.dtp

/-- **The head** (`c746`): `P745`; ghost `112` `IN_TASK`'s address. -/
structure P746 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  p : P745 c g d
  it : g 112 = c.X.it

end

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d d' : MachineData}

/-! ## The facts read only their ghosts -/

omit [Kraken.Labels] in
/-- `MidK` reads only ghosts below `100`. -/
theorem MidK.congr100 (h : MidK c g d) (e : ∀ i < 100, g' i = g i) : MidK c g' d := by
  have e30 := e 30 (by decide); have e31 := e 31 (by decide); have e56 := e 56 (by decide)
  have e35 := e 35 (by decide); have e36 := e 36 (by decide); have e37 := e 37 (by decide)
  have e38 := e 38 (by decide); have e39 := e 39 (by decide); have e43 := e 43 (by decide)
  have e51 := e 51 (by decide); have e52 := e 52 (by decide); have e53 := e 53 (by decide)
  exact ⟨h.df, e30.trans h.g30, e31.trans h.g31, e56.trans h.g56, by rw [e36]; exact h.seg,
    e37.trans h.segLen, by rw [e35]; exact h.segCap, fun h0 ↦ e35.trans (h.segCap0 h0),
    by rw [e38]; exact h.point, by rw [e39]; exact h.pointLen, by rw [e43]; exact h.clone,
    h.weightsLen, h.mu, by rw [e52]; exact h.eq, by rw [e53, e51]; exact h.eqLen, h.value⟩

omit [Kraken.Labels] in
theorem keptBl_congr (e : ∀ i < 100, g' i = g i) : keptBl c g' = keptBl c g := by
  simp only [keptBl, segBl, e 35 (by decide), e 36 (by decide), e 38 (by decide),
    e 43 (by decide), e 51 (by decide), e 52 (by decide)]

omit [Kraken.Labels] in
theorem blk702_congr (e : ∀ i < 107, g' i = g i) : blk702 c g' = blk702 c g := by
  simp only [blk702, keptBl_congr fun i hi ↦ e i (by omega), e 60 (by decide), e 61 (by decide),
    e 100 (by decide), e 101 (by decide), e 103 (by decide), e 104 (by decide), e 105 (by decide),
    e 106 (by decide)]

omit [Kraken.Labels] in
theorem slotsBuf_congr (e : ∀ i < 107, g' i = g i) : slotsBuf g' = slotsBuf g := by
  funext k
  simp only [slotsBuf, e 103 (by decide), e 105 (by decide)]

/-- `P702` reads only ghosts below `107`. -/
theorem P702.congr (h : P702 c g d) (e : ∀ i < 107, g' i = g i) : P702 c g' d := by
  have e54 := e 54 (by decide); have e55 := e 55 (by decide); have e60 := e 60 (by decide)
  have e61 := e 61 (by decide); have e62 := e 62 (by decide); have e100 := e 100 (by decide)
  have e101 := e 101 (by decide); have e102 := e 102 (by decide); have e103 := e 103 (by decide)
  have e104 := e 104 (by decide); have e105 := e 105 (by decide); have e106 := e 106 (by decide)
  exact ⟨h.k.congr100 fun i hi ↦ e i (by omega), by rw [blk702_congr e]; exact h.run,
    by rw [e61]; exact h.cw, by rw [e62, e60]; exact h.cwLen, by rw [e54]; exact h.bw,
    e55.trans h.bwLen, h.bws, by rw [e103, e104]; exact h.slots0, by rw [e105, e106]; exact h.slots1,
    by rw [e101, slotsBuf_congr e]; exact h.groups, by rw [e102, e100]; exact h.groupsLen⟩

/-! ## The run's blocks -/

/-- The run with fewer blocks. -/
theorem RunAt.mono {lines : Nat → BitVec 64 × Nat} {bl bl' : List Region}
    {sp : LeanVM.Protocol.Compile.Sponge} {σc : RtState} (h : RunAt c lines bl sp σc d)
    (hs : ∀ b ∈ bl', b ∈ bl) : RunAt c lines bl' sp σc d :=
  ⟨h.frame, h.keep, fun b hb ↦ h.blocks b (hs b hb), fun b hb ↦ h.blOff b (hs b hb), h.disp,
    h.linesFrom, h.stackX, h.ps, h.since⟩

theorem MidRun.sublist {bl bl' : List Region} (h : MidRun c bl d) (hs : bl'.Sublist bl) :
    MidRun c bl' d :=
  ⟨(let ⟨lines, σc, hr⟩ := h.1; ⟨lines, σc, hr.mono fun _ hb ↦ hs.subset hb⟩),
    fun b hb ↦ h.2.1 b (hs.subset hb), h.2.2.sublist hs⟩

theorem MidRun.perm1 {bl bl' : List Region} (h : MidRun c bl d) (hp : bl.Perm bl') :
    MidRun c bl' d :=
  ⟨(let ⟨lines, σc, hr⟩ := h.1; ⟨lines, σc, hr.mono fun _ hb ↦ hp.mem_iff.mpr hb⟩),
    fun b hb ↦ h.2.1 b (hp.mem_iff.mpr hb),
    (List.Pairwise.perm h.2.2 hp fun hab ↦ ProverX64V3Clmul.Trace.apart_symm hab)⟩

omit [Kraken.Labels] in
theorem segBl_blk702 : ∀ b ∈ segBl c g, b ∈ blk702 c g := fun b hb ↦ by
  simp [blk702, keptBl, hb]

/-- **The seam's run as `Steps`' `PV`**, no values. -/
theorem MidK.pv {bl : List Region} (h : MidK c g d) (hr : MidRun c bl d) : PV c bl [] g d where
  pk := ⟨h.df, h.g30, h.g31, hr.1, h.seg, h.segLen, h.segCap, hr.2.2, h.segCap0⟩
  pos := hr.2.1
  vals := fun _ hv ↦ absurd hv List.not_mem_nil
  inBl := fun _ ⟨_, hv, _⟩ ↦ absurd hv List.not_mem_nil

theorem PV.midRun {bl : List Region} {vs : List (Nat × List LeanVM.Parameters.E)}
    (h : PV c bl vs g d) : MidRun c bl d :=
  ⟨h.pk.run, h.pos, h.pk.disj⟩

/-! ## The first claim's `mu` -/

/-- The first claim's `mu`, `16` entries: region `0`'s bytes `1576` to `1960`. -/
theorem mu_addr (he : Entry c) {i : Nat} (hi : i < 24 * (firstM c).mu.length) :
    BitVec.ofNat 64 (fr c 1560) + BitVec.ofNat 64 i = c.base + BitVec.ofNat 64 (1576 + i) ∧
      1576 + i < 1960 := by
  have hl : (firstM c).mu.length = 16 := muM_length he
  rw [hl] at hi
  exact ⟨by rw [ofNat_fr, add_add_ofNat], by omega⟩

/-- A walk's writes below region `0`'s `1576` (`limMu`) are on the call's stack. -/
theorem limMu_stack (he : Entry c) {env : Env} (h0 : env.regions[0]? = some (c.base, 2016))
    {p : BitVec 64} (hp : InLim env limMu p) : scratchRet c.m0 c.n p := by
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := hp
  simp only [limMu, List.mem_singleton] at hq
  subst hq
  exact lim0_stack he h0 ⟨(0, 8, 2008), List.mem_singleton_self _, b, sz, hb, hlo,
    by simp only at hhi ⊢; omega⟩

/-- **A walk that writes below region `0`'s `1576`** (`limMu`) misses the first claim's `mu`. -/
theorem mu_off (he : Entry c) {env : Env} (h0 : env.regions[0]? = some (c.base, 2016)) :
    ∀ i < 24 * (firstM c).mu.length,
      ¬InLim env limMu (BitVec.ofNat 64 (fr c 1560) + BitVec.ofNat 64 i) := by
  rintro i hi ⟨q, hq, b, sz, hb, hlo, hhi⟩
  simp only [limMu, List.mem_singleton] at hq
  subst hq
  rw [h0] at hb
  cases hb
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  obtain ⟨e, hlt⟩ := mu_addr he hi
  rw [e, toNat_add_ofNat _ _ (by omega)] at hhi
  simp only at hhi
  omega

/-- **The first claim's `mu` across a runtime call** from RSP `2000` below the entry's that keeps
the call's stack above the callee's. -/
theorem mu_call (he : Entry c) {d1 d2 : MachineData}
    (hr1 : rspOf d1 = rspOf c.m0 - BitVec.ofNat 64 2000)
    (hag : ∀ p, scratchRet c.m0 c.n p → ¬scratch d1 c.S p → d2.dmem.get? p = d1.dmem.get? p) :
    AgreeOn d1.dmem d2.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length) :=
  fun i hi ↦ by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  obtain ⟨e, hlt⟩ := mu_addr he hi
  have hrs1 : (rspOf d1).toNat = c.base.toNat + 8 := by
    rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
    omega
  have hq := he.frame_stack (i := 1576 + i) (by omega)
  have hqn : (c.base + BitVec.ofNat 64 (1576 + i)).toNat = c.base.toNat + (1576 + i) :=
    toNat_add_ofNat _ _ (by omega)
  rw [e]
  exact hag _ hq fun hx ↦ by
    rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)] at hx
    omega

omit [Kraken.Labels] in
theorem AgreeOn.trans {d1 d2 d3 : DataMem} {a : BitVec 64} {n : Nat} (h1 : AgreeOn d1 d2 a n)
    (h2 : AgreeOn d2 d3 a n) : AgreeOn d1 d3 a n := fun i hi ↦ (h2 i hi).trans (h1 i hi)

omit [Kraken.Labels] in
theorem AgreeBl.trans {bl : List Region} {d1 d2 d3 : DataMem} (h1 : AgreeBl bl d1 d2)
    (h2 : AgreeBl bl d2 d3) : AgreeBl bl d1 d3 := fun b hb ↦ (h1 b hb).trans (h2 b hb)

/-- A walk's writes on the call's stack miss the run's blocks. -/
theorem MidRun.agree_stack (he : Entry c) {bl : List Region} (h : MidRun c bl d)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p) : AgreeBl bl d.dmem d'.dmem :=
  let ⟨⟨_, _, hr⟩, _, _⟩ := h
  hr.agree_stack he hs hW

/-- A walk's writes below region `0`'s `1576` keep `mu`. -/
theorem agree_muWalk (he : Entry c) {env : Env} (h0 : env.regions[0]? = some (c.base, 2016))
    (hs : SameOutside d.dmem d'.dmem (InLim env limMu)) :
    AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length) :=
  fun i hi ↦ hs _ (mu_off he h0 i hi)

/-- **`P702` across the function's own writes** `W` on the call's stack, missing the first claim's
`mu`. -/
theorem P702.write (he : Entry c) (h : P702 c g d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p)
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) : P702 c g d' := by
  obtain ⟨⟨lines, σc, hr⟩, hpos, hdj⟩ := h.run
  exact h.keep (hr.agree_stack he hs hW) hmu hdf
    ⟨⟨lines, σc, hr.write he hk hs fun p hp ↦ .inl (hW p hp)⟩, hpos, hdj⟩

/-- `MidRun` across the function's own writes on the call's stack. -/
theorem MidRun.write (he : Entry c) {bl : List Region} (h : MidRun c bl d)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p) : MidRun c bl d' :=
  let ⟨⟨lines, σc, hr⟩, hpos, hdj⟩ := h
  ⟨⟨lines, σc, hr.write he hk hs fun p hp ↦ .inl (hW p hp)⟩, hpos, hdj⟩

/-- **`P731` across a change of memory** that keeps the run's blocks and `mu`, the run at the new
memory. -/
theorem P731.keep (h : P731 c g d) (hag : AgreeBl (blk702 c g) d.dmem d'.dmem)
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) (hrun : MidRun c (blk731 c g) d') : P731 c g d' :=
  ⟨h.p.keep hag hmu hdf (hrun.sublist (List.sublist_append_left _ _)), hrun, h.cap, h.nw⟩

/-- **`P731` across the function's own writes** on the call's stack, missing `mu`. -/
theorem P731.write (he : Entry c) (h : P731 c g d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p)
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) : P731 c g d' :=
  h.keep ((h.run.agree_stack he hs hW).of_sub fun _ hb ↦ List.mem_append_left _ hb) hmu hdf
    (h.run.write he hk hs hW)

/-- `P731` reads only ghosts below `109`. -/
theorem P731.congr (h : P731 c g d) (e : ∀ i < 109, g' i = g i) : P731 c g' d := by
  have hb : blk731 c g' = blk731 c g := by
    simp only [blk731, bufBl, blk702_congr fun i hi ↦ e i (by omega), e 107 (by decide),
      e 108 (by decide)]
  exact ⟨h.p.congr fun i hi ↦ e i (by omega), by rw [hb]; exact h.run,
    (e 107 (by decide)).trans h.cap, by rw [e 108 (by decide)]; exact h.nw⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
