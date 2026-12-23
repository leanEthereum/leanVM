module

public import ProverAsm.Transcript.X64Tier.AddRoot.Cuts

/-!
# `add_root`: the root's bytes and the entry's facts

The root's bytes and its halves (`half1_getD`, `half2_getD`). `Entry`: `AddRootPre`,
by name, and what follows from them: the regions apart, the stack and
the `ProverState` none of the runtime's, the frame in the stack, and the regions clear of the
runtime (`Clear`), apart from any block it hands out (`Entry.apart`).
-/

namespace ProverAsm.Transcript.X64Tier.AddRoot

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Commit.X64 (Apart.symm Apart.sub InRange.exists)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustcX64.Hasher NativeProver.Transcript

public section

/-! ## The root's bytes -/

theorem digestBytes_eq (d : Digest256) : KeccakHash.digestBytes d =
    KeccakHash.wordBytes d[0] ++ KeccakHash.wordBytes d[1] ++ KeccakHash.wordBytes d[2] ++
      KeccakHash.wordBytes d[3] := by
  obtain ⟨⟨l⟩, hl⟩ := d
  match l, hl with
  | [a, b, c, e], _ => simp [KeccakHash.digestBytes]

theorem toBytes_half1 (d : Digest256) : (KeccakHash.digestHalves d).1.toBytes =
    KeccakHash.wordBytes d[0] ++ KeccakHash.wordBytes d[1] ++ KeccakHash.wordBytes 0 := rfl

theorem toBytes_half2 (d : Digest256) : (KeccakHash.digestHalves d).2.toBytes =
    KeccakHash.wordBytes d[2] ++ KeccakHash.wordBytes d[3] ++ KeccakHash.wordBytes 0 := rfl

theorem length_wordBytes' (w : UInt64) : (KeccakHash.wordBytes w).length = 8 := by
  simp [KeccakHash.wordBytes]

theorem length_digestBytes (d : Digest256) : (KeccakHash.digestBytes d).length = 32 := by
  rw [digestBytes_eq]
  simp [length_wordBytes']

theorem wordBytes_zero : KeccakHash.wordBytes 0 = List.replicate 8 0 := rfl

/-- The bytes of the first half: the root's first 16, then zeros. -/
theorem half1_getD (d : Digest256) {t : Nat} (ht : t < 8) :
    (KeccakHash.digestHalves d).1.toBytes.getD t 0 = (KeccakHash.digestBytes d).getD t 0 ∧
    (KeccakHash.digestHalves d).1.toBytes.getD (8 + t) 0 =
      (KeccakHash.digestBytes d).getD (8 + t) 0 ∧
    (KeccakHash.digestHalves d).1.toBytes.getD (16 + t) 0 = 0 := by
  have l8 := length_wordBytes'
  rw [toBytes_half1, digestBytes_eq, wordBytes_zero]
  interval_cases t <;> simp [List.getD_eq_getElem?_getD, l8]

/-- The bytes of the second half: the root's last 16, then zeros. -/
theorem half2_getD (d : Digest256) {t : Nat} (ht : t < 8) :
    (KeccakHash.digestHalves d).2.toBytes.getD t 0 = (KeccakHash.digestBytes d).getD (16 + t) 0 ∧
    (KeccakHash.digestHalves d).2.toBytes.getD (8 + t) 0 =
      (KeccakHash.digestBytes d).getD (24 + t) 0 ∧
    (KeccakHash.digestHalves d).2.toBytes.getD (16 + t) 0 = 0 := by
  have l8 := length_wordBytes'
  rw [toBytes_half2, digestBytes_eq, wordBytes_zero]
  interval_cases t <;> simp [List.getD_eq_getElem?_getD, l8]

/-- **The entry's facts**, from `AddRootPre`, by name. -/
structure Entry [Kraken.Labels] (c : Call) : Prop where
  df : c.m0.df = false
  al : (rspOf c.m0).toNat % 16 = 8
  stack : StackOk c.m0 c.n
  inv : c.rt.Inv c.σ c.m0.dmem
  liveApart : LiveApart c.σ c.m0.dmem
  scrRet : ∀ p, scratchRet c.m0 c.n p → ¬c.σ.own p
  got : GotSlots c.σ c.m0.dmem
  gotOff : GotOffStack c.m0 c.n
  gotPs : GotApart c.ps psSize
  ps : ProverStateAt c.σ c.m0.dmem c.ps c.sponge c.proof c.openings c.h
  disj : Statement.TranscriptTier.Disjoint (stackRegion c.m0 c.n ::
    [(Statement.TranscriptTier.rcAddr, rcSize), (c.ra, digestSize)] ++
    (c.ps, psSize) :: c.h.blocks)
  notOwned : NotOwned c.σ ((c.ps, psSize) :: [(Statement.TranscriptTier.rcAddr, rcSize), (c.ra, digestSize)])
  rc : RcAt c.m0.dmem
  ground : c.sponge.ground = none
  root : BytesAt c.m0.dmem c.ra c.bs

/-- The entry's facts from the precondition. -/
theorem Entry.of [Kraken.Labels] {c : Call}
    (h : AddRootPre c.rt c.S c.σ c.sponge c.proof c.openings c.h c.root c.m0) : Entry c :=
  let ⟨⟨hdf, hal, ⟨hs, hi, hl, hscr, hgot, hoff⟩, hps, hd, hno, hgps⟩, hrc, hg, hr⟩ := h
  ⟨hdf, hal, hs, hi, hl, hscr, hgot, hoff, hgps, hps, hd, hno, hrc, hg, hr⟩

namespace Entry

variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

/-- The regions of the entry, apart. -/
theorem geo : NoWrap c.stk.1 c.stk.2 ∧ NoWrap c.ra digestSize ∧
    NoWrap c.ps psSize ∧ Apart c.stk.1 c.stk.2 Statement.TranscriptTier.rcAddr rcSize ∧
    Apart c.stk.1 c.stk.2 c.ra digestSize ∧
    Apart c.stk.1 c.stk.2 c.ps psSize ∧
    Apart Statement.TranscriptTier.rcAddr rcSize c.ps psSize ∧
    Apart c.ra digestSize c.ps psSize ∧ NoWrap Statement.TranscriptTier.rcAddr rcSize ∧
    Apart Statement.TranscriptTier.rcAddr rcSize c.ra digestSize ∧
    (∀ b ∈ c.h.blocks, Apart c.stk.1 c.stk.2 b.1 b.2 ∧
      Apart c.ra digestSize b.1 b.2) := by
  have h := he.disj
  simp only [Statement.TranscriptTier.Disjoint, List.cons_append, List.nil_append,
    List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h
  obtain ⟨⟨nS, nR, nX, nP, -⟩, ⟨aSR, aSX, aSP, aSB⟩, ⟨aRX, aRP, -⟩, ⟨aXP, aXB⟩, -⟩ := h
  exact ⟨nS, nX, nP, aSR, aSX, aSP, aRP, aXP, nR, aRX, fun b hb => ⟨aSB b hb, aXB b hb⟩⟩

/-- The `ProverState`'s bytes are none of the runtime's. -/
theorem psNO : ∀ i < psSize, ¬c.σ.own (c.ps + BitVec.ofNat 64 i) := fun _ hi =>
  he.notOwned _ ⟨_, List.mem_cons_self .., inRange_add c.ps hi⟩

/-- The root's bytes are none of the runtime's. -/
theorem raNO : ∀ i < digestSize, ¬c.σ.own (c.ra + BitVec.ofNat 64 i) := fun _ hi =>
  he.notOwned _ ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
    inRange_add _ hi⟩

/-- The `ProverState`'s blocks are apart from it. -/
theorem psBlocks : ∀ b ∈ c.h.blocks, Apart c.ps psSize b.1 b.2 ∧ NoWrap b.1 b.2 := fun b hb =>
  ⟨Disjoint.head_apart he.ps.2.2.2.2.2.2 b hb,
    Disjoint.noWrap he.ps.2.2.2.2.2.2 b (List.mem_cons_of_mem _ hb)⟩

omit [Kraken.Labels] he in
/-- The proof's block at the entry is one of the `ProverState`'s blocks. -/
theorem old_mem : ∀ b ∈ c.old, b ∈ c.h.blocks := fun b hb => by
  simp only [PsHeap.blocks, List.mem_append]
  exact .inl (.inl hb)

/-- The `ProverState`'s bytes are mapped. -/
theorem psMap : Mapped c.m0.dmem c.ps psSize := fun i hi => by
  obtain ⟨hfs, ⟨⟨h0, h8, h16, -⟩, -⟩, ⟨o0, o8, o16, -⟩, -⟩ := he.ps
  have hPO : proofOff = 240 := rfl
  have hOO : openingsOff = 264 := rfl
  have hPS : psSize = 288 := rfl
  have e8 : ∀ (a : BitVec 64) (j : Nat), a + 8#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (8 + j) :=
    fun a j => by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
  have e16 : ∀ (a : BitVec 64) (j : Nat),
      a + 16#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (16 + j) :=
    fun a j => by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
  by_cases h1 : i < 240
  · exact FsAt.mapped hfs i h1
  by_cases h2 : i < 248
  · have := h0.1 (i - 240) (by omega)
    rwa [addr_add, hPO, show 240 + (i - 240) = i by omega] at this
  by_cases h3 : i < 256
  · have := h8.1 (i - 248) (by omega)
    rwa [e8, addr_add, hPO, show 240 + (8 + (i - 248)) = i by omega] at this
  by_cases h4 : i < 264
  · have := h16.1 (i - 256) (by omega)
    rwa [e16, addr_add, hPO, show 240 + (16 + (i - 256)) = i by omega] at this
  by_cases h5 : i < 272
  · have := o0.1 (i - 264) (by omega)
    rwa [addr_add, hOO, show 264 + (i - 264) = i by omega] at this
  by_cases h6 : i < 280
  · have := o8.1 (i - 272) (by omega)
    rwa [e8, addr_add, hOO, show 264 + (8 + (i - 272)) = i by omega] at this
  · have := o16.1 (i - 280) (by omega)
    rwa [e16, addr_add, hOO, show 264 + (16 + (i - 280)) = i by omega] at this

/-- The stack's bytes, the return address's included, are none of the runtime's. -/
theorem stkNO : ∀ p, InRange c.stk.1 c.stk.2 p → ¬c.σ.own p := he.scrRet

/-- The stack holds no byte of the runtime's GOT slots. -/
theorem stkGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InRange c.stk.1 c.stk.2 (gotAddr l + BitVec.ofNat 64 i) :=
  he.gotOff

/-- **The GOT slots kept**: memory changed only on the stack and in the `ProverState` keeps them. -/
theorem got_keep {σ : RtState} {d d' : DataMem} (hg : GotSlots σ d)
    (hs : SameOutside d d' fun a => InRange c.stk.1 c.stk.2 a ∨ InRange c.ps stateSize a) :
    GotSlots σ d' :=
  LibcWitness.GotSlots.frame hg fun l hl i hi => hs _ fun h => h.elim (he.stkGot l hl i hi)
    fun h => he.gotPs l hl i hi (InRange.mono h (by decide))

/-- **Outside the blocks**: a byte of the stack or of the Fiat-Shamir state is in no block of the
`ProverState` and not in its two `Vec`s' headers. -/
theorem avoid (p : BitVec 64) (hp : InRange c.stk.1 c.stk.2 p ∨ InRange c.ps stateSize p) :
    (∀ b ∈ c.h.blocks, ¬InRange b.1 b.2 p) ∧
      ¬InRange (c.ps + BitVec.ofNat 64 proofOff) (2 * vecSize) p := by
  obtain ⟨nS, -, nP, -, -, aSP, -, -, -, -, aB⟩ := he.geo
  have hPS : psSize = 288 := rfl
  have hPO : proofOff = 240 := rfl
  have hVS : vecSize = 24 := rfl
  have hSS : stateSize = 240 := rfl
  rcases hp with hp | hp
  · obtain ⟨j, hj, rfl⟩ := InRange.exists hp
    refine ⟨fun b hb => not_inRange_of_apart (aB b hb).1 nS (he.psBlocks b hb).2 hj, ?_⟩
    exact not_inRange_of_apart (Apart.sub aSP.symm (a' := c.ps + BitVec.ofNat 64 proofOff)
      (n' := 2 * vecSize) (by rw [toNat_add_ofNat _ _ (by unfold NoWrap at nP; omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by unfold NoWrap at nP; omega)]; omega)).symm
      nS (by unfold NoWrap at nP ⊢; rw [toNat_add_ofNat _ _ (by omega)]; omega) hj
  · obtain ⟨j, hj, rfl⟩ := InRange.exists hp
    exact ⟨fun b hb => not_inRange_of_apart (he.psBlocks b hb).1 nP (he.psBlocks b hb).2
      (by omega), not_inRange_off nP (by omega) (by omega) (.inl (by omega))⟩

/-- The frame lies in the stack. -/
theorem frame_stk {g : Nat → BitVec 64} (hf : Fixed c.m0 frameSize g) :
    c.stk.1.toNat ≤ (g 17).toNat ∧ (g 17).toNat + (frameSize + 8) ≤ c.stk.1.toNat + c.stk.2 := by
  have hS := he.stack
  have := hS.1
  have := hS.2.1
  have hn : frameSize ≤ c.n := by simp only [Call.n, addRootStack, frameSize]; omega
  rw [hf.base_eq]
  simp only [stackRegion, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf c.m0).isLt
  omega

/-- A byte of the frame is one of the stack's. -/
theorem frame_in {g : Nat → BitVec 64} (hf : Fixed c.m0 frameSize g) {a : BitVec 64} {n : Nat}
    (hn : n ≤ frameSize + 8) (h : InRange (g 17) n a) : InRange c.stk.1 c.stk.2 a := by
  have ⟨h1, h2⟩ := he.frame_stk hf
  obtain ⟨j, hj, rfl⟩ := InRange.exists h
  unfold InRange
  rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by have := he.geo.1; unfold NoWrap at this; omega)]
  omega

/-- What runs before the proof's block is grown write: the stack or the Fiat-Shamir state. -/
theorem fine_in {g : Nat → BitVec 64} (hf : Fixed c.m0 frameSize g) {a : BitVec 64}
    (h : InRange (g 17) frameSize a ∨ InRange (g 5) stateSize a) :
    InRange c.stk.1 c.stk.2 a ∨ InRange c.ps stateSize a :=
  h.imp (he.frame_in hf (by omega)) fun h => by
    have h5 : g 5 = c.ps := hf.regs .rdi
    rwa [h5] at h

/-! ### The stack and the blocks the runtime hands out -/

/-- The stack's base: the entry's RSP less the call's stack. -/
theorem stk_toNat : (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.n := by
  have := he.stack.1
  have := he.stack.2.1
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The frame's base. -/
theorem frame_toNat {g : Nat → BitVec 64} (hf : Fixed c.m0 frameSize g) :
    (g 17).toNat = (rspOf c.m0).toNat - 376 := by
  have := he.stack.1
  have := he.stack.2.1
  have hn : c.n = 80 + max 296 c.S := rfl
  have hF : frameSize = 376 := rfl
  rw [hf.base_eq]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The stack's bytes are mapped. -/
theorem stk_mapped {p : BitVec 64} (h : InRange c.stk.1 c.stk.2 p) : (c.m0.dmem.get? p).isSome := by
  obtain ⟨j, hj, rfl⟩ := InRange.exists h
  exact he.stack.2.2 j hj

/-- The frame's first `frameSize` bytes are the scratch stack. -/
theorem frame_scratch {g : Nat → BitVec 64} (hf : Fixed c.m0 frameSize g) {m : Nat}
    (hm : m ≤ frameSize) {a : BitVec 64} (h : InRange (g 17) m a) : scratch c.m0 c.n a := by
  have h1 := he.stack.1
  have h2 := he.stk_toNat
  have h3 := he.frame_toNat hf
  have hn : c.n = 80 + max 296 c.S := rfl
  have hF : frameSize = 376 := rfl
  unfold scratch
  exact inRange_sub h (by omega) (by omega)

omit [Kraken.Labels] he in
/-- A byte of the scratch stack is one of the stack's. -/
theorem scratch_stk {p : BitVec 64} (h : scratch c.m0 c.n p) : InRange c.stk.1 c.stk.2 p :=
  InRange.mono h (by simp only [Call.stk, stackRegion]; omega)

/-- A byte the runtime owned, unmapped after a run that kept the entry's memory mapped, or of the
proof's old block, is in no region clear of the runtime. -/
theorem out {d : DataMem} (hk : Kept c.m0.dmem d) {q : Region} (hq : Clear c q) {p : BitVec 64}
    (hp : c.σ.own p ∨ (d.get? p).isNone ∨ InRegions c.old p) : ¬InRange q.1 q.2 p := by
  intro h
  obtain ⟨hnw, hmap, hno, hold⟩ := hq
  obtain ⟨i, hi, rfl⟩ := InRange.exists h
  rcases hp with hp | hp | ⟨r, hr, hp⟩
  · exact hno i hi hp
  · have := hk _ (hmap i hi)
    rw [Option.isNone_iff_eq_none] at hp
    rw [hp] at this
    exact absurd this (by decide)
  · exact not_inRange_of_apart (hold r hr) hnw (he.psBlocks r (old_mem r hr)).2 hi hp

/-- **A block handed out** of the runtime's bytes, unmapped bytes or the old block is apart from
a region clear of the runtime. -/
theorem apart {d : DataMem} (hk : Kept c.m0.dmem d) {q : Region} (hq : Clear c q)
    (hq0 : 0 < q.2) {b : Region} (hb0 : 0 < b.2) (hnw : NoWrap b.1 b.2)
    (hby : ∀ i < b.2, c.σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (d.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions c.old (b.1 + BitVec.ofNat 64 i)) :
    Apart b.1 b.2 q.1 q.2 :=
  apart_of_bytes hb0 hq0 hnw fun i hi => he.out hk hq (hby i hi)

/-- The `ProverState`'s blocks, the proof's old block first. -/
theorem disj0 : Statement.TranscriptTier.Disjoint ((c.ps, psSize) :: (c.old ++ c.oblocks)) := by
  simpa only [PsHeap.blocks, List.append_assoc] using he.ps.2.2.2.2.2.2

/-- The openings, at the entry. -/
theorem open0 : OpenAt c c.σ c.m0.dmem := ⟨he.ps.2.2.1, he.ps.2.2.2.1, he.ps.2.2.2.2.2.1⟩

/-- The stack is clear of the runtime. -/
theorem clear_stk : Clear c c.stk := by
  obtain ⟨nS, -, -, -, -, -, -, -, -, -, aB⟩ := he.geo
  exact ⟨nS, he.stack.2.2, fun i hi => he.stkNO _ (inRange_add _ hi),
    fun r hr => (aB r (old_mem r hr)).1⟩

/-- The `ProverState` is clear of the runtime. -/
theorem clear_ps : Clear c (c.ps, psSize) :=
  ⟨he.geo.2.2.1, he.psMap, he.psNO, fun r hr => (he.psBlocks r (old_mem r hr)).1⟩

/-- The root is clear of the runtime. -/
theorem clear_ra : Clear c (c.ra, digestSize) := by
  obtain ⟨-, nX, -, -, -, -, -, -, -, -, aB⟩ := he.geo
  have hm := BytesAt.mapped he.root
  rw [length_digestBytes] at hm
  exact ⟨nX, hm, he.raNO, fun r hr => (aB r (old_mem r hr)).2⟩

/-- The openings' blocks are clear of the runtime. -/
theorem clear_oblock {q : Region} (hq : q ∈ c.oblocks) : Clear c q := by
  obtain ⟨hl, hmap, hnw⟩ := he.open0.live he.ps.2.2.2.2.1 q hq
  exact ⟨hnw, hmap, he.liveApart.1 q hl, fun r hr =>
    (Disjoint.append_apart he.disj0 r hr q hq).symm⟩

/-- The openings' blocks are not the proof's. -/
theorem oblock_not_old {q : Region} (hq : q ∈ c.oblocks) : q ∉ c.old := fun ho => by
  have h := Disjoint.append_apart he.disj0 q ho q hq
  have := PsCall.oblock_pos hq
  unfold Apart at h
  omega


/-- The frame's base is 16-byte aligned. -/
theorem base_aligned : c.base.toNat % 16 = 0 := by
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hal := he.al
  have hF : frameSize = 376 := rfl
  have hn : frameSize ≤ c.n := by simp only [Call.n, addRootStack, frameSize]; omega
  simp only [Call.base, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf c.m0).isLt
  rw [hF] at hn ⊢
  omega

/-- What `Fine` allows is in `X`. -/
theorem fine_X {g : Nat → BitVec 64} (hf : Fixed c.m0 frameSize g) {g' : Nat → BitVec 64}
    {a : BitVec 64} (h : InRange c.base frameSize a ∨ InRange c.ps stateSize a) : X c g' a :=
  h.elim (fun h => .inr (.inl (he.frame_scratch hf (le_refl _) (hf.base_eq ▸ h))))
    fun h => .inr (.inr (.inl (.inl (InRange.mono h (by decide)))))

/-- The root, where memory is as at the entry but in the frame and the state. -/
theorem root_fine {d : MachineData} (hf : Fine c d) : BytesAt d.dmem c.ra c.bs := by
  obtain ⟨nS, nX, nP, -, aSX, -, -, aXP, -, -, -⟩ := he.geo
  obtain ⟨h1, h2⟩ := he.frame_stk (g := fixedG c.m0 frameSize)
    ⟨fixedG_reg _ _, rfl, BitVec.sub_add_cancel _ _⟩
  refine BytesAt.keep he.root hf fun i hi h => ?_
  rw [length_digestBytes] at hi
  rcases h with h | h
  · exact not_inRange_of_apart (Apart.symm (Apart.sub aSX h1 h2)) nX
      (by unfold NoWrap at nS ⊢; omega) hi (InRange.mono h (by omega))
  · exact not_inRange_of_apart aXP nX nP hi (InRange.mono h (by decide))

end Entry

section
variable [Kraken.Labels]

/-- **`Fine` after a walk** writing in the frame's first `frameSize` bytes and the state, at a cut
whose frame and `ProverState` are the entry's. -/
theorem Fine.step {c : Call} {env : Env} {d d' : MachineData} (hf : Fine c d)
    (h0 : env.regions[0]? = some (c.base, frameSize + 8)) (h1 : env.regions[1]? = some (c.ps, psSize))
    (hwf : env.WFRo) (hs : SameOutside d.dmem d'.dmem (InLim env [(0, 0, frameSize), (1, 0, stateSize)])) :
    Fine c d' := by
  have n0 := hwf.noWrap 0 _ _ h0
  have n1 := hwf.noWrap 1 _ _ h1
  refine (hf.trans hs).mono fun _ h => h.elim id fun h => ?_
  rcases inLim_cons h with h | h
  · exact .inl (inLim_single h0 (by unfold NoWrap; omega) h)
  · exact .inr (inLim_single h1 (by unfold NoWrap; simp only [stateSize, psSize] at *; omega) h)

end

end

end ProverAsm.Transcript.X64Tier.AddRoot
