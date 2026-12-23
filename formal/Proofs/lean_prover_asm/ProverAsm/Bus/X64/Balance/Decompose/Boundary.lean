module

public import ProverAsm.Bus.X64.Balance.Decompose.Need
public import ProverAsm.Bus.X64.Balance.Forms.Facts
public import ProverAsm.Transcript.X64Tier.Common

/-!
# `prove_balance`'s decomposition: what the part before gives at the sides loop's head

At the sides loop's head (`cD 0`) the part before (`BalanceC1`'s `PD`) gives its own facts on a snapshot
(`Forms.Snap`): `X` on some `σS`, `dS`, `gS`, and what changed since. When `X` gives `DecNeed`, `DecNeed` holds
now (`decNeed_of_snap`): every buffer `DecStatic` reads is a block handed out since the entry (`Held`), so it is
neither the stack below the pushes, which the runtime did not own and which was data memory at the entry, nor the
runtime's memory, and `Snap` changed none of its bytes (`blkKept_of_snap`); the `ProverState` and its blocks are
data memory, none of the runtime's and off the stack, so `Snap` changed none of their bytes either
(`ProverStateAt.keep`). The blocks `L` allocated since the snapshot were the runtime's or not data memory then, so
the `ProverState` and its blocks hold none of their bytes.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Statement.TranscriptTier ProverAsm.Transcript.X64Tier ProverAsm.Statement.Transcript

@[expose] public section

section
variable {σ0 σS σ : RtState} {m0 dS d : MachineData} {S : Nat}

/-- **A block handed out since the entry, across `Snap`'s changes**: kept, none of it the runtime's. -/
theorem blkKept_of_snap (hstk : ∀ p, Below S m0 p → ¬σ0.own p ∧ ¬Unm m0 p)
    (ho : ∀ p, σ.own p → σS.own p ∨ dS.dmem.get? p = none)
    (hc : ∀ p, d.dmem.get? p ≠ dS.dmem.get? p → σS.own p ∨ dS.dmem.get? p = none ∨ Below S m0 p)
    (b : BitVec 64) : BlkKept σ0 m0 σS σ dS d b := by
  intro k _ ⟨hm, _, hnew⟩ i hi
  have hmS : dS.dmem.get? (b + BitVec.ofNat 64 i) ≠ none := fun h => by
    have := hm i hi
    rw [h] at this
    cases this
  refine ⟨Classical.byContradiction fun hne => ?_, fun hown => ?_⟩
  · rcases hc _ hne with h | h | h
    · exact (hnew i hi).2 h
    · exact hmS h
    · obtain ⟨h1, h2⟩ := hstk _ h
      exact (hnew i hi).1.elim h1 h2
  · rcases ho _ hown with h | h
    · exact (hnew i hi).2 h
    · exact hmS h

end

/-! ## The `ProverState` across a step -/

theorem inRange_off {a : BitVec 64} {i n : Nat} (h : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

theorem off_off (a : BitVec 64) (i j : Nat) :
    a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A `ProverState` across a step** that keeps its blocks live and memory and changes no byte of the state or of
its blocks. -/
theorem ProverStateAt.keep {σ σ' : RtState} {d d' : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64}
    {sp : LeanVM.Protocol.Compile.Sponge} {proof : List UInt8} {openings : List (List UInt8)} {h : PsHeap}
    (hP : ProverStateAt σ d a sp proof openings h) (hl : ∀ b ∈ h.blocks, b ∈ σ.live → b ∈ σ'.live)
    (hk : Kept d d')
    (hs : SameOutside d d' R)
    (hR : ∀ p, ProverAsm.Statement.TranscriptTier.InRegions ((a, psSize) :: h.blocks) p → ¬R p) :
    ProverStateAt σ' d' a sp proof openings h := by
  obtain ⟨hfs, hpr, hoh, hol, hsl, hslots, hdis⟩ := hP
  have hps : ∀ i < psSize, ¬R (a + BitVec.ofNat 64 i) := fun i hi =>
    hR _ ⟨_, List.mem_cons_self, inRange_off hi⟩
  have hblk : ∀ b ∈ h.blocks, ∀ i < b.2, ¬R (b.1 + BitVec.ofNat 64 i) := fun b hb i hi =>
    hR _ ⟨b, List.mem_cons_of_mem _ hb, inRange_off hi⟩
  have hlive : ∀ {bs}, (∀ b ∈ bs, b ∈ h.blocks) → BlocksLive σ d bs → BlocksLive σ' d' bs := fun hs hb =>
    BlocksLive.keep (fun b hb' => ⟨hl _ (hs b hb') (hb b hb').1, (hb b hb').2⟩) hk
  have hcap : ∀ {hv : VecHdr} {n i : Nat}, i < n → n ≤ hv.cap.toNat → hv.cap ≠ 0 := fun hi hn h0 => by
    rw [h0] at hn
    exact absurd (Nat.lt_of_lt_of_le hi hn) (Nat.not_lt_zero _)
  have hvec : ∀ x hv bytes, BytesVecAt σ d x hv bytes → (∀ i < vecSize, ¬R (x + BitVec.ofNat 64 i)) →
      hv.block 1 ⊆ h.blocks → BytesVecAt σ' d' x hv bytes := by
    intro x hv bytes ⟨hh, hlv, hby⟩ hx hsub
    refine ⟨VecHdrAt.keep hh hs hx, hlive (fun b hb => hsub hb) hlv, BytesAt.keep hby hs fun i hi => ?_⟩
    have hne := hcap hi hh.2.2.2
    exact hblk (hv.ptr, 1 * hv.cap.toNat) (hsub (by simp [VecHdr.block]; exact hne)) i (by have := hh.2.2.2; omega)
  refine ⟨FsAt.keep hfs hs fun i hi => hps i (by simp only [stateSize, psSize] at hi ⊢; omega),
    hvec _ _ _ hpr (fun i hi => by rw [off_off]; exact hps _ (by simp only [vecSize, proofOff, psSize] at hi ⊢; omega))
      (fun b hb => List.mem_append_left _ (List.mem_append_left _ hb)),
    VecHdrAt.keep hoh hs (fun i hi => by
      rw [off_off]; exact hps _ (by simp only [vecSize, openingsOff, psSize] at hi ⊢; omega)),
    hlive (fun b hb => List.mem_append_left _ (List.mem_append_right _ hb)) hol, hsl, fun i hi hi' => hvec _ _ _ (hslots i hi hi') (fun j hj => ?_)
      (fun b hb => List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.getElem_mem _, hb⟩)), hdis⟩
  have hne := hcap hi hoh.2.2.2
  rw [off_off]
  exact hblk (h.openings.ptr, vecSize * h.openings.cap.toNat)
    (List.mem_append_left _ (List.mem_append_right _ (by simp [VecHdr.block]; exact hne)))
    _ (by have := hoh.2.2.2; simp only [vecSize] at hj ⊢; omega)

/-- **What the part before gives at the sides loop's head**: when its facts `X` give `DecNeed`, `DecNeed` holds now,
the `ProverState` and its blocks apart from the blocks `L` allocated since the snapshot too.
`hstk`: the stack below the pushes was data memory at the entry and not the runtime's (`RtPre`). -/
theorem decNeed_of_snap [Kraken.Labels] {a : BalanceArgs} {σ0 σ : RtState} {m0 d : MachineData} {S : Nat}
    {X : XFacts} {g : Nat → BitVec 64} {L : List (BitVec 64 × Nat)}
    (hX : ∀ g σ (md : MachineData), X g σ md.dmem → DecNeed a S σ0 m0 σ g md)
    (hstk : ∀ p, Below S m0 p → ¬σ0.own p ∧ ¬Unm m0 p) (h : Snap X S m0 σ g d.dmem L) :
    ∃ w beta zeta sp bytes, DecModel a w beta zeta sp bytes ∧ DecStatic a σ0 m0 w beta zeta σ g d ∧
      DecTranscript a S σ0 m0 sp bytes σ g d (fun p => DecAvoid a w zeta g p ∨ InBlk L p) ∧ DecLive σ0 m0 σ g d := by
  obtain ⟨σS, dS, gS, hXS, hg, hl, hk, ho, hc, hLs⟩ := h
  let mdS : MachineData := { d with dmem := dS }
  obtain ⟨w, beta, zeta, sp, bytes, hM, hS, ⟨pv, hP, hgr, hpb, hpr⟩, hL⟩ := hX gS σS mdS hXS
  have hb := blkKept_of_snap (σS := σS) (dS := mdS) (d := d) hstk ho hc
  have hgX : ∀ j, 37 ≤ j → j < 78 → g j = gS j := fun j h1 h2 =>
    (hg j ⟨h2, by omega, by omega, by omega⟩).symm
  have h30 : gS 30 = g 30 := hg 30 (by unfold XGhost; decide)
  -- a byte of the `ProverState` or its blocks, data memory and none of the runtime's then, is kept
  have hkeep : ∀ p, ProverAsm.Statement.TranscriptTier.InRegions ((g 30, psSize) ::
      { a.ps.heap with proof := pv }.blocks) p →
      ¬(σS.own p ∨ dS.get? p = none ∨ Below S m0 p) := by
    intro p hp hR
    obtain ⟨h1, h2, h3, -⟩ := hpr p (h30 ▸ hp)
    rcases hR with hR | hR | hR
    · exact h1 hR
    · rw [hR] at h3; cases h3
    · refine h2 ?_
      unfold Below at hR
      unfold scratchRet InRange at *
      omega
  have hsame : SameOutside dS d.dmem fun p => σS.own p ∨ dS.get? p = none ∨ Below S m0 p := fun p hp =>
    Classical.byContradiction fun hne => hp (hc p hne)
  refine ⟨w, beta, zeta, sp, bytes, hM, ((hS.keep hl hk fun x _ => hb x.1).ghosts hgX),
    ⟨pv, h30 ▸ ProverStateAt.keep hP (fun b _ => hl b) hk hsame fun p hp => hkeep p (h30 ▸ hp), hgr, ?_,
      fun p hp => ?_⟩,
    fun j hj => ?_⟩
  · exact hpb
  · obtain ⟨h1, h2, h3, h4⟩ := hpr p (h30 ▸ hp)
    refine ⟨fun hown => (ho p hown).elim h1 fun h0 => ?_, h2, hk _ h3, fun hU => hU.elim (fun hA => h4 ?_)
      fun hLp => (hLs p hLp).elim h1 fun h0 => by rw [h0] at h3; cases h3⟩
    · rw [h0] at h3
      cases h3
    · have hgs : ∀ j, 37 ≤ j → j < 78 → g j = gS j := hgX
      unfold DecAvoid at hA ⊢
      rw [staticRegs_ghosts hgs] at hA
      refine hA.imp id fun ⟨j, hj, he⟩ => ⟨j, hj, he.trans (hg j ?_).symm⟩
      simp only [liveGhosts, List.mem_cons, List.not_mem_nil, or_false] at hj
      unfold XGhost
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hjX : XGhost j := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      unfold XGhost
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨n, hn, hlv, hm, hnw, hnew⟩ := hL j hj
    rw [← hg j hjX]
    have hkb := hb (gS j) n hlv ⟨hm, hnw, hnew⟩
    exact ⟨n, hn, hl _ hlv, fun i hi => hk _ (hm i hi), hnw, fun i hi => ⟨(hnew i hi).1, (hkb i hi).2⟩⟩

end

end ProverAsm.Bus.X64.Balance.Decompose
