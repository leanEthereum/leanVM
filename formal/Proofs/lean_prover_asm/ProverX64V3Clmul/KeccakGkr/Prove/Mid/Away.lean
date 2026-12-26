module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKit
public import ProverX64V3Clmul.KeccakGkr.Prove.EqCall

/-!
# `Witness::prove` away from its cuts (x86-64)

An inline dispatch touches memory no cut of the frame holds (the statics, the `Pool`, the workers'
array, a heap buffer of a size known only at run time), so a segment leaves the cuts (`At2`) before
it and comes back after (`At2.enter`). In between, `Away … A P g st0 W lines bl σc d` holds of the
machine's data `d`:

- the machine was at the cut `A` at `st0` (`at0`), memory kept since and changed only in `W`, the
  outer memory or where the entry had no data memory (`same`);
- `W` lies in the frame's region (its `2008` bytes from `c.base`) or in the transcript (`wIn`): the
  ranges a cut of `prove` holds dirty (`base`'s `dirty`);
- the run so far (`RunAt`), its blocks `bl`, the workers' lines `lines`, the runtime at `σc`;
- the direction flag clear.

- `Away.of_at2`: at the cut itself;
- `Away.step`: across a change of memory confined to frame bytes (`W'`), the outer memory and memory
  unmapped at the entry, to a state where the run holds again (from `RunAt.write`, `RunAt.call`,
  `RunAt.dispatch`);
- `Away.write`: the function's own writes in the frame or in the run's blocks;
- `Away.call`: a runtime call from the frame (RSP `2000` below the entry's), as `RunAt.call` takes
  it, its stack's bytes in the frame written;
- `RunAt.born_out`, `scratch_call_out`: a runtime call's bytes (the runtime's, unmapped, its stack)
  are the frame's, outer memory or unmapped at the entry, as `Away.step` takes them;
- `Away.enter`: back at a cut `B` of `base`'s shape (`At2.enter`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile

@[expose] public section

variable [Host]

/-- The bytes a cut of `prove` holds dirty: the frame's `2008` bytes from its base, the
transcript's `288`. -/
def FrameW [Kraken.Labels] (c : Call) (p : BitVec 64) : Prop :=
  InRange c.base 2008 p ∨ InRange (reg c.m0 .rdx) psSize p

/-- **Away from the cuts**: the machine was at the cut `A` at `st0`; since then memory changed only
in `W` (frame or transcript bytes), the outer memory and where the entry had no data memory; the run
holds with the blocks `bl`, the lines `lines`, the runtime at `σc`; the direction flag clear. -/
structure Away (k : Nat) (c : Call) (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (st0 : MachineState) (W : BitVec 64 → Prop)
    (lines : Nat → BitVec 64 × Nat) (bl : List Region) (σc : RtState) (d : MachineData) :
    Prop where
  at0 : At2 k c.m0 2008 (Out c) NoH A P g st0 (rtRel (RelC c))
  kept : KeptRel (rtRel (RelC c)) c.m0.dmem d.dmem
  same : SameOutside st0.data.dmem d.dmem (fun p ↦ W p ∨ Out c p ∨ Unm c.m0 p)
  wIn : ∀ p, W p → FrameW c p
  run : RunAt c lines bl (sp1 c) σc d
  df : d.df = false

end

public section

variable [Host] {k : Nat} {c : Call} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st0 : MachineState} {W : BitVec 64 → Prop}
  {lines : Nat → BitVec 64 × Nat} {bl : List Region} {σc : RtState} {d d' : MachineData}

/-- **At the cut itself.** -/
theorem Away.of_at2 (hA : At2 k c.m0 2008 (Out c) NoH A P g st0 (rtRel (RelC c)))
    (hrun : RunAt c lines bl (sp1 c) σc st0.data) (hdf : st0.data.df = false) :
    Away k c A P g st0 (fun _ ↦ False) lines bl σc st0.data :=
  ⟨hA, hA.kept, fun _ _ ↦ rfl, fun _ h ↦ h.elim, hrun, hdf⟩

/-- **A step away from the cuts**: memory kept, changed only in `Z`, each byte of which is a frame
or transcript byte (`W'`), outer memory or unmapped at the entry; the run holding after it. -/
theorem Away.step (h : Away k c A P g st0 W lines bl σc d) {R Z W' : BitVec 64 → Prop}
    (hk : KeptOff R d.dmem d'.dmem) (hR : ∀ p, R p → RelC c p ∨ Unm c.m0 p)
    (hs : SameOutside d.dmem d'.dmem Z)
    (hZ : ∀ p, Z p → W' p ∨ Out c p ∨ Unm c.m0 p) (hW' : ∀ p, W' p → FrameW c p)
    {lines' : Nat → BitVec 64 × Nat} {bl' : List Region} {σc' : RtState}
    (hrun : RunAt c lines' bl' (sp1 c) σc' d') (hdf : d'.df = false) :
    Away k c A P g st0 (fun p ↦ W p ∨ W' p) lines' bl' σc' d' := by
  refine ⟨h.at0, h.kept.trans_rt hk.rel (fun _ h ↦ h) hR, fun p hp ↦ ?_, fun p hp ↦ hp.elim (h.wIn p) (hW' p), hrun, hdf⟩
  refine (hs p fun hz ↦ ?_).trans (h.same p fun hw ↦ ?_)
  · rcases hZ p hz with h1 | h1 | h1
    · exact hp (.inl (.inr h1))
    · exact hp (.inr (.inl h1))
    · exact hp (.inr (.inr h1))
  · rcases hw with h1 | h1 | h1
    · exact hp (.inl (.inl h1))
    · exact hp (.inr (.inl h1))
    · exact hp (.inr (.inr h1))

/-- A byte the runtime owns now, or that is unmapped now, is outer memory or was unmapped at the
entry. -/
theorem RunAt.born_out {sp : Sponge} (h : RunAt c lines bl sp σc d) {p : BitVec 64}
    (hp : σc.own p ∨ (d.dmem.get? p).isNone) : Out c p ∨ Unm c.m0 p := by
  rcases h.born hp with h1 | h1 | h1
  · exact .inl (.inl h1)
  · exact .inr h1
  · exact .inl (.inr (.inr (.inr (.inr h1))))

omit [Host] in
/-- A byte the runtime owned, that was unmapped or an old line's at the entry is one `prove` may release
or was unmapped at the entry. -/
theorem rel_of_born {p : BitVec 64} (hp : c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) :
    RelC c p ∨ Unm c.m0 p := by
  rcases hp with h1 | h1 | h1
  · exact .inl (.inl h1)
  · exact .inr h1
  · exact .inl (.inr (.inl h1))

/-- A byte of a block of the run is outer memory or was unmapped at the entry. -/
theorem RunAt.block_out {sp : Sponge} (h : RunAt c lines bl sp σc d) {b : Region} (hb : b ∈ bl)
    {p : BitVec 64} (hp : InRange b.1 b.2 p) : Out c p ∨ Unm c.m0 p := by
  rcases (h.blocks b hb).2 p hp with h1 | h1 | h1
  · exact .inl (.inl h1)
  · exact .inr h1
  · exact .inl (.inr (.inr (.inr (.inr h1))))

/-- A byte the runtime owned, that was unmapped or an old line's at the entry is outer memory or
was unmapped at the entry. -/
theorem born3_out {p : BitVec 64} (hp : c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) :
    Out c p ∨ Unm c.m0 p := by
  rcases hp with h1 | h1 | h1
  · exact .inl (.inl h1)
  · exact .inr h1
  · exact .inl (.inr (.inr (.inr (.inr h1))))

/-- **A callee's stack** from the frame (RSP `2000` below the entry's) is outer memory or the frame's
lowest bytes. -/
theorem scratch_call_out (he : Entry c) (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000)
    {p : BitVec 64} (hp : scratch d c.S p) : Out c p ∨ FrameW c p := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hd : (rspOf d).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [hr, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
  rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)] at hp
  by_cases hlt : p.toNat < c.lo.toNat + (c.S - 8)
  · exact .inl (.inr (.inl (by rw [inRange_iff (by omega)]; omega)))
  · exact .inr (.inl (by rw [inRange_iff (by omega)]; omega))

/-- **The function's own writes**, in the frame's region or in the run's blocks. -/
theorem Away.write (he : Entry c) (h : Away k c A P g st0 W lines bl σc d)
    (hk : Kept d.dmem d'.dmem) {W' : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W')
    (hW' : ∀ p, W' p → InRange c.base 2008 p ∨ ∃ b ∈ bl, InRange b.1 b.2 p)
    (hdf : d'.df = false) :
    Away k c A P g st0 (fun p ↦ W p ∨ (W' p ∧ InRange c.base 2008 p)) lines bl σc d' := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hfr : ∀ p, InRange c.base 2008 p → scratchRet c.m0 c.n p := fun p hp ↦ by
    rw [inRange_iff (by omega)] at hp
    rw [he.stack_iff]; omega
  refine h.step (R := fun _ ↦ False) (fun p _ hp ↦ hk p hp) (fun _ h ↦ h.elim) hs (W' := fun p ↦ W' p ∧ InRange c.base 2008 p) (fun p hp ↦ ?_)
    (fun p hp ↦ .inl hp.2) (h.run.write he hk hs fun p hp ↦ ?_) hdf
  · rcases hW' p hp with h1 | ⟨b, hb, hin⟩
    · exact .inl ⟨hp, h1⟩
    · exact .inr (h.run.block_out hb hin)
  · rcases hW' p hp with h1 | h1
    · exact .inl (hfr p h1)
    · exact .inr h1

/-- **A runtime call** from the frame (RSP `2000` below the entry's): its effect a `Frame` that
writes the callee's stack and gives `G'` (bytes the runtime's, unmapped or old lines' at the entry,
none shared); each live block still live but blocks given back; the run's new blocks `bl'` live,
their bytes the runtime's, unmapped or old lines' at the entry (as `RunAt.call`). The callee's stack's
bytes in the frame join the written ones. -/
theorem Away.call (he : Entry c) (h : Away k c A P g st0 W lines bl σc d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {σ2 : RtState} {G' : BitVec 64 → Prop}
    (hf : Frame c.rt σc σ2 (scratch d c.S) G' d d')
    (hG' : ∀ p, G' p → (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) ∧ ¬c.X.Shared lines d.dmem p)
    (hlive : ∀ b ∈ σc.live, b ∈ σ2.live ∨ (b.2 ≠ 0 ∧ ∀ p, InRange b.1 b.2 p → G' p ∧
      (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p)))
    (hnew : ∀ b ∈ σ2.live, b ∈ σc.live ∨ ∀ p, InRange b.1 b.2 p → ¬c.X.Shared lines d.dmem p)
    {bl' : List Region}
    (hbl' : ∀ b ∈ bl', b ∈ σ2.live ∧ ∀ p, InRange b.1 b.2 p →
      (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) ∧ ¬c.X.Shared lines d.dmem p ∧ ¬PsBytes c p)
    (hps : ProverStateAt σ2 d'.dmem (reg c.m0 .rdx) (sp1 c) c.pf c.os c.h) (hdf : d'.df = false) :
    Away k c A P g st0 (fun p ↦ W p ∨ (scratch d c.S p ∧ FrameW c p)) lines bl' σ2 d' := by
  refine h.step hf.1 (fun p hp ↦ ?_) hf.2.2.2.1 (W' := fun p ↦ scratch d c.S p ∧ FrameW c p) (fun p hp ↦ ?_)
    (fun p hp ↦ hp.2) (h.run.call he hf (fun p hp ↦ .inl (he.scratch_call hr hp)) hG' hlive hnew hbl' hps)
    hdf
  · exact rel_of_born (hp.elim (fun h1 ↦ h.run.born (.inl h1)) fun h1 ↦ (hG' p h1).1)
  rcases hp with hp | hp | hp | hp
  · exact .inr (h.run.born_out (.inl hp))
  · exact (scratch_call_out he hr hp).elim (fun h1 ↦ .inr (.inl h1)) fun h1 ↦ .inl ⟨hp, h1⟩
  · exact .inr (born3_out (hG' p hp).1)
  · exact .inr (h.run.born_out (.inr hp))

/-- **Back at a cut** `B` over `A`'s regions with `A`'s dirty ranges (as `base`'s cuts), the
ghosts of the regions and below `18` the same: `At2.enter`, given `B`'s registers, words, vector
registers, bounds and facts at `st2`. -/
theorem Away.enter (he : Entry c) {st2 : MachineState} (h : Away k c A P g st0 W lines bl σc st2.data)
    {B : Cut2} {P' : (Nat → BitVec 64) → MachineData → Prop} {g' : Nat → BitVec 64}
    (hpc : st2.pc = Host.addrOf (k + B.i)) (hrs : B.rs = A.rs) (hro : B.ro = A.ro)
    (hlab : B.labels = A.labels) (hborn : B.born = A.born)
    (hlu : ∀ p ∈ A.labels, A.labels.lookup p.1 = some p.2)
    (hg : ∀ p ∈ A.rs, g' p.1 = g p.1) (hlow : ∀ j < 18, g' j = g j)
    (hA0 : A.rs[0]? = some (17, 2016)) (hA3 : A.rs[3]? = some (Reg64.rdx.idx, psSize))
    (hdirty : B.dirty = A.dirty) (hd : (0, 0, 2008) ∈ A.dirty ∧ (3, 0, psSize) ∈ A.dirty)
    (hreg : ∀ p ∈ B.regs, st2.data.regs.get64 p.1 = p.2.eval (B.envAt k g' st2.data))
    (hwd : ∀ w ∈ B.words, ∀ i < w.n,
      st2.data.dmem.get? ((B.envAt k g' st2.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (B.envAt k g' st2.data)) i))
    (hal : ∀ p ∈ B.aliases, p.1.eval (B.envAt k g' st2.data) =
      (B.envAt k g' st2.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hvr : ∀ p ∈ B.vregs, VecOk (B.envAt k g' st2.data) p.2 (st2.data.zmms.get512 p.1))
    (hbd : ∀ p ∈ B.bounds, (p.1.eval (B.envAt k g' st2.data)).toNat < p.2)
    (hmap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st0.data).regions[r]? = some (b, n) → Mapped st2.data.dmem b n)
    (hP : P' g' st2.data) : At2 k c.m0 2008 (Out c) NoH B P' g' st2 (rtRel (RelC c)) := by
  have hA := h.at0
  have hreq : (B.envAt k g' st2.data).regions = (A.envAt k g st0.data).regions :=
    regions_congr hrs hg
  have hb0 := region0 hA hA0
  have hb3 : (A.envAt k g st0.data).regions[3]? = some (reg c.m0 .rdx, psSize) := by
    show (A.regions g)[3]? = _
    rw [Cut.regions_get, hA3]
    simp only [Option.map_some, hA.fixed.regs]
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  refine At2.enter hA hpc hrs hro hlab hborn hlu hg hlow h.kept hmap h.same
    (fun a ha ↦ ?_) hreg hwd hal hvr hbd hP
  rcases ha with ha | ha | ha
  · refine .inl ?_
    rw [hdirty]
    obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := ha
    exact ⟨q, hq, b, sz, by rw [hreq]; exact hb, hlo, hhi⟩
  · exact ha.elim
  · rcases ha with ha | ha | ha
    · rcases h.wIn a ha with hw | hw
      · refine .inl ⟨(0, 0, 2008), by rw [hdirty]; exact hd.1, c.base, 2016,
          by rw [hreq]; exact hb0, ?_, ?_⟩ <;>
        · rw [inRange_iff (by omega)] at hw; simp only; omega
      · have hnw := he.apart3.2.1
        unfold NoWrap at hnw
        refine .inl ⟨(3, 0, psSize), by rw [hdirty]; exact hd.2, reg c.m0 .rdx, psSize,
          by rw [hreq]; exact hb3, ?_, ?_⟩ <;>
        · rw [inRange_iff hnw] at hw; simp only; omega
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ha))

end

end ProverX64V3Clmul.KeccakGkr.Prove
