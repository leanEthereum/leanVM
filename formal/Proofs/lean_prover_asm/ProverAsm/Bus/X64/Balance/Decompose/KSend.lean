module

public import ProverAsm.Bus.X64.Balance.Decompose.KObserve
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Stops
import ProverAsm.Bus.X64.Balance.Edge
import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `prove_balance`'s jobs loop: `send` of a job's value

After `observe` (`cJo s`) the code copies the job's value from `1248` to `272` and sends it on the `ProverState`
(ghost 30) and returns at `cJs s`. `send` appends the value's 24 bytes to the proof and may move the proof into a new
block, freeing the old one (`SendSpec`'s `ProofGrown`). The side's facts survive it (`PSideG.send`): the old proof
block's bytes were the widened entry's (`DecTranscript`, `widen`), so the runtime's new memory is too; the blocks the
side keeps (`Blocks`, `DecStatic`'s, `DecLive`'s) are none of the `ProverState`'s or its old block's (`DecAvoid`, and
the `ProverState`'s bytes were none of the widened entry's, `ps_src`), so they stay live and keep their bytes; the
new proof block's bytes come from the runtime's, unmapped memory or the old block, so none of those blocks' either.

At `cJs s` the value is observed and sent: `PJs s j` is `PJo s j`'s facts with `sentJ`, the script's transcript
with job `j`'s value observed and its bytes appended.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript ProverAsm.Transcript.X64Tier
open ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Contract.Bus.BalanceCallees (SendSpec SendPre SendPost)
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)

@[expose] public section

/-- **Job `j`'s value observed and sent.** -/
abbrev sentJ (a : BalanceArgs) (s j : Nat) : TrMod :=
  fun r cs x => (observed x.1 (jobVal a s j r cs), x.2 ++ (jobVal a s j r cs).toBytes)

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **After `send`** (`cJs s`): `PJm s j`'s facts, job `j`'s value observed and sent. -/
def PJs (s j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSideG rt S σ0 m0 a s (fun r => jobsRun a r s j) claimsW jobsW (sentJ a s j) (JmF m0 a s j)

end

/-! ## The `ProverState`'s blocks -/

/-- A byte of a region, as an offset into it. -/
theorem inRange_off_eq {b p : BitVec 64} {n : Nat} (h : InRange b n p) :
    ∃ i < n, p = b + BitVec.ofNat 64 i :=
  ⟨(p - b).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- **A `ProverState`'s blocks are live.** -/
theorem ProverStateAt.blocks_live {σ : RtState} {d : DataMem} {x : BitVec 64} {sp : Sponge} {proof : List UInt8}
    {openings : List (List UInt8)} {h : PsHeap} (hP : ProverStateAt σ d x sp proof openings h) :
    ∀ b ∈ h.blocks, b ∈ σ.live ∧ Mapped d b.1 b.2 := by
  obtain ⟨-, hpr, -, hol, hsl, hslots, -⟩ := hP
  intro b hb
  simp only [PsHeap.blocks, List.mem_append, List.mem_flatMap] at hb
  rcases hb with (hb | hb) | ⟨v, hv, hb⟩
  · exact ⟨(hpr.2.1 b hb).1, (hpr.2.1 b hb).2.1⟩
  · exact ⟨(hol b hb).1, (hol b hb).2.1⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hs := hslots i (by omega) hi
    exact ⟨(hs.2.1 b hb).1, (hs.2.1 b hb).2.1⟩

/-- The blocks of a heap with another proof block: that block's or the old heap's. -/
theorem heap_blocks_swap {h : PsHeap} {pv pv' : ProverAsm.Statement.TranscriptTier.VecHdr} {b : BitVec 64 × Nat}
    (hb : b ∈ ({ h with proof := pv' } : PsHeap).blocks) :
    b ∈ pv'.block 1 ∨ b ∈ ({ h with proof := pv } : PsHeap).blocks := by
  simp only [PsHeap.blocks, List.mem_append] at hb ⊢
  tauto

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **The `ProverState`'s bytes at the entry are data memory.** -/
theorem ps_mapped (h : BalancePre rt S σ0 T pool wp cell sc a m0) : Mapped m0.dmem (psOf m0) psSize := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hps, -⟩ := id h
  obtain ⟨hfs, hpr, hoh, -⟩ := hps.1
  have hm := FsAt.mapped hfs
  intro i hi
  by_cases h1 : i < 240
  · exact hm i h1
  have hw : ∀ (x : BitVec 64) (o : Nat) {v : Nat}, WordAt m0.dmem (x + BitVec.ofNat 64 o) 8 v → ∀ t < 8,
      (m0.dmem.get? (x + BitVec.ofNat 64 (o + t))).isSome := fun x o _ hw t ht => by
    rw [← off_off]; exact hw.1 t ht
  have e8 : ∀ x : BitVec 64, x + 8#64 = x + BitVec.ofNat 64 8 := fun _ => rfl
  have e16 : ∀ x : BitVec 64, x + 16#64 = x + BitVec.ofNat 64 16 := fun _ => rfl
  obtain ⟨w0, w8, w16, -⟩ := hpr.1
  obtain ⟨u0, u8, u16, -⟩ := hoh
  rw [e8, off_off] at w8 u8
  rw [e16, off_off] at w16 u16
  have key : ∀ o, (o = 240 ∨ o = 248 ∨ o = 256 ∨ o = 264 ∨ o = 272 ∨ o = 280) → o ≤ i → i < o + 8 →
      (m0.dmem.get? (psOf m0 + BitVec.ofNat 64 i)).isSome := by
    intro o ho h1 h2
    have e : i = o + (i - o) := by omega
    rw [e]
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hw _ _ w0 _ (by omega)
    · exact hw _ _ w8 _ (by omega)
    · exact hw _ _ w16 _ (by omega)
    · exact hw _ _ u0 _ (by omega)
    · exact hw _ _ u8 _ (by omega)
    · exact hw _ _ u16 _ (by omega)
  have hi' : i < 288 := hi
  rcases (by omega : i < 248 ∨ (248 ≤ i ∧ i < 256) ∨ (256 ≤ i ∧ i < 264) ∨ (264 ≤ i ∧ i < 272) ∨
      (272 ≤ i ∧ i < 280) ∨ 280 ≤ i) with h2 | h2 | h2 | h2 | h2 | h2
  · exact key 240 (.inl rfl) (by omega) (by omega)
  · exact key 248 (.inr (.inl rfl)) (by omega) (by omega)
  · exact key 256 (.inr (.inr (.inl rfl))) (by omega) (by omega)
  · exact key 264 (.inr (.inr (.inr (.inl rfl)))) (by omega) (by omega)
  · exact key 272 (.inr (.inr (.inr (.inr (.inl rfl))))) (by omega) (by omega)
  · exact key 280 (.inr (.inr (.inr (.inr (.inr rfl))))) (by omega) (by omega)

/-- **The `ProverState`'s bytes are not where the blocks come from.** -/
theorem ps_src (h : BalancePre rt S σ0 T pool wp cell sc a m0) {i : Nat} (hi : i < psSize) :
    ¬((widen a σ0).own (psOf m0 + BitVec.ofNat 64 i) ∨ Unm m0 (psOf m0 + BitVec.ofNat 64 i)) :=
  not_srcW (ps_mapped h i hi) (by have := (ps_facts h).2.1 i hi; exact this) (ps_pb h hi)

/-- **A byte of the `ProverState`'s is in no block handed out since the entry.** -/
theorem ps_not_new (h : BalancePre rt S σ0 T pool wp cell sc a m0) {σ : RtState} {d : MachineData}
    {b : BitVec 64} {n : Nat} (hb : NewBlk (widen a σ0) m0 σ d b n) {i : Nat} (hi : i < n) :
    ¬InRange (psOf m0) psSize (b + BitVec.ofNat 64 i) := fun hr => by
  obtain ⟨t, ht, he⟩ := inRange_off_eq hr
  exact ps_src h ht (he ▸ (hb.2.2 i hi).1)

omit [Kraken.Labels] in
/-- **A source byte of the widened entry** from `DecTranscript`'s proof block. -/
theorem src_of_pb {p : BitVec 64}
    (h : σ0.own p ∨ (m0.dmem.get? p).isNone ∨ ProverAsm.Statement.TranscriptTier.InRegions a.ps.proofBlock p) :
    (widen a σ0).own p ∨ Unm m0 p := by
  rcases h with h | h | h
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr h)

end

/-! ## The side's facts across `send` -/

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A side's facts across `send`**: the facts give the runtime at `σ`, the `ProverState` at ghost 30 holding the
script's sponge `(O r cs x).1` and the proof `prf` in the heap with the proof block `pv`, its bytes none of the
runtime's and off the entry's stack, and the cut's own facts `Q`. Across a call of `send` (entered at the frame's
base with `Sr` bytes of stack, its `ProofGrown`) to a memory with the bytes `bs` appended, the facts hold with
`O'`, the transcript with `bs` appended. -/
theorem PSideG.send (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {s : Nat}
    {R : List E × E × List E → Script (List (Array BusForm) × List ColumnClaim)}
    {C W : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {O : TrMod}
    {Q : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {d : MachineData} (hP : PSideG rt S σ0 m0 a s R C W O Q g d) :
    ∃ σ r cs x L pv prf, RtAt rt (widen a σ0) m0 σ d ∧
      ProverStateAt σ d.dmem (g 30) (O r cs x).1 prf a.ps.openings { a.ps.heap with proof := pv } ∧
      (∀ p, ProverAsm.Statement.TranscriptTier.InRegions ((g 30, psSize) :: { a.ps.heap with proof := pv }.blocks) p →
        ¬σ.own p ∧ ¬scratchRet m0 S p) ∧
      (∀ p, ProverAsm.Statement.TranscriptTier.InRegions (pv.block 1) p → (widen a σ0).own p ∨ Unm m0 p) ∧
      Q r cs L g d ∧ (∀ x ∈ W g ++ C g ++ L, NoWrap x.1 x.2) ∧
      ∀ (O' : TrMod)
        (Q' : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData →
          Prop) (d' : MachineData) (σ' : RtState) (pv' : ProverAsm.Statement.TranscriptTier.VecHdr)
        (bs : List UInt8),
        d'.df = false → rspOf d = rspOf m0 - BitVec.ofNat 64 fsz →
        RtPost rt Sr σ σ' (fun p => InRange (g 30) psSize p ∨
          ProverAsm.Statement.TranscriptTier.InRegions (pv.block 1) p ∨ False) d d' →
        ProverStateAt σ' d'.dmem (g 30) (O r cs x).1 (prf ++ bs) a.ps.openings { a.ps.heap with proof := pv' } →
        LiveSwap σ σ' (pv.block 1) (pv'.block 1) → Moved Sr σ σ' d d' (pv.block 1) (pv'.block 1) →
        NotOwned σ' [(g 30, psSize)] →
        O' r cs x = ((O r cs x).1, (O r cs x).2 ++ bs) →
        ((∀ q, InBlk (W g ++ C g ++ L) q → d'.dmem.get? q = d.dmem.get? q) → Q' r cs L g d') →
        PSideG rt S σ0 m0 a s R C W O' Q' g d' := by
  obtain ⟨-, hin0, hag, σ, hrt0, hk0, w, beta, zeta, sp, bytes, hM, hS, hL, fs, cs, sp', bytes', L, hrun,
    ⟨pv, hps, hgr, hpb, hpr⟩, hWf, hB, hC, hF, hO, hq⟩ := hP
  refine ⟨σ, (w, beta, zeta), cs, (sp', bytes'), L, pv, _, hrt0, hps, fun p hp => ⟨(hpr p hp).1, (hpr p hp).2.1⟩,
    fun p hp => src_of_pb (hpb p hp), hq, hB.nw, fun O' Q' d' σ' pv' bs hdf hd hpost hps' hsw hmv hno hO' hQ' => ?_⟩
  have h30 : g 30 = psOf m0 := args_ofNat h hag (k := 7) (by decide)
  have hk : Kept d.dmem d'.dmem := hpost.1.2
  have hfr := hpost.2.2.2.1
  -- the bytes `U` the `ProverState` avoids: none of the runtime's, data memory
  set U : BitVec 64 → Prop := fun p => InBlk (W g ++ C g ++ L) p ∨ DecAvoid a w zeta g p with hU
  have hUsrc : ∀ p, U p → ¬σ.own p ∧ (d.dmem.get? p).isSome := by
    intro p hp
    rcases hp with hp | (⟨x, hx, i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨(blk_byte hB hp).2.1, (blk_byte hB hp).2.2⟩
    · rcases hS.held x hx with h0 | ⟨k, hn, -, hnb⟩
      · omega
      · exact ⟨(hnb.2.2 i (by omega)).2, hnb.1 i (by omega)⟩
    · obtain ⟨n, hn, -, hnb⟩ := hL j hj
      have := (hnb.2.2 0 hn).2
      rw [BitVec.add_zero] at this
      exact ⟨this, by have := hnb.1 0 hn; rwa [BitVec.add_zero] at this⟩
  -- the stack: none of the runtime's, data memory
  have hstk : ∀ p, scratchRet m0 S p → ¬σ.own p ∧ (d.dmem.get? p).isSome := fun p hs =>
    ⟨entry_not_ownW hrt0 (stack_entry h hs).1 (stack_entry h hs).2 (stack_pb h hs), hk0 _ (stack_entry h hs).1⟩
  -- the gift
  set G : BitVec 64 → Prop := fun p => InRange (g 30) psSize p ∨
    ProverAsm.Statement.TranscriptTier.InRegions (pv.block 1) p ∨ False with hG
  have hpsU : ∀ p, ProverAsm.Statement.TranscriptTier.InRegions ((g 30, psSize) ::
      { a.ps.heap with proof := pv }.blocks) p → ¬U p := fun p hp => (hpr p hp).2.2.2
  have hGU : ∀ p, G p → ¬U p := by
    intro p hp
    rcases hp with hp | hp | hp
    · exact hpsU p ⟨_, List.mem_cons_self, hp⟩
    · obtain ⟨b, hb, hr⟩ := hp
      exact hpsU p ⟨b, List.mem_cons_of_mem _ (by simp [PsHeap.blocks, hb]), hr⟩
    · exact hp.elim
  -- a byte none of the runtime's, data memory, off the stack and not the gift's: kept, none of the runtime's
  have hkeep : ∀ p, ¬σ.own p → (d.dmem.get? p).isSome → ¬scratchRet m0 S p → ¬G p →
      d'.dmem.get? p = d.dmem.get? p ∧ ¬σ'.own p := fun p hno hmp hsc hg => by
    have hR : ¬(σ.own p ∨ scratch d Sr p ∨ G p ∨ (d.dmem.get? p).isNone) := fun hc => by
      rcases hc with hc | hc | hc | hc
      · exact hno hc
      · exact hsc (scratch_byte h hSr hd hc).2
      · exact hg hc
      · rw [Option.isNone_iff_eq_none.mp hc] at hmp; cases hmp
    refine ⟨hfr p hR, fun ho => ?_⟩
    rcases hpost.2.2.2.2.1 p ho with hc | hc | hc
    · exact hR (.inl hc)
    · exact hR (.inr (.inr (.inr hc)))
    · exact hR (.inr (.inr (.inl hc)))
  have hkeepU : ∀ p, U p → d'.dmem.get? p = d.dmem.get? p ∧ ¬σ'.own p := fun p hp =>
    hkeep p (hUsrc p hp).1 (hUsrc p hp).2 (fun hs => by
      obtain ⟨-, hmp⟩ := hstk p hs
      rcases hp with hp | hp
      · exact (stack_srcW h hs) (blk_byte hB hp).1
      · rcases hp with ⟨x, hx, i, hi, rfl⟩ | ⟨j, hj, rfl⟩
        · rcases hS.held x hx with h0 | ⟨k, hn, -, hnb⟩
          · omega
          · exact stack_srcW h hs (hnb.2.2 i (by omega)).1
        · obtain ⟨n, hn, -, hnb⟩ := hL j hj
          have := (hnb.2.2 0 hn).1
          rw [BitVec.add_zero] at this
          exact stack_srcW h hs this) fun hg => hGU p hg hp
  -- the old proof block: live
  have hold : ∀ b ∈ pv.block 1, b ∈ σ.live := fun b hb =>
    (ProverStateAt.blocks_live hps b (by simp [PsHeap.blocks, hb])).1
  have hLD : ∀ x ∈ σ.live, ∀ y ∈ σ.live, x ≠ y → Apart x.1 x.2 y.1 y.2 := apart_of_pairwise hrt0.2.1.1.2.1
  -- a live block handed out since the entry, not the old proof block: none of its bytes the gift's
  have hblkG : ∀ y ∈ σ.live, NewBlk (widen a σ0) m0 σ d y.1 y.2 → y ∉ pv.block 1 → ∀ i < y.2,
      ¬G (y.1 + BitVec.ofNat 64 i) := by
    intro y hy hnb hyo i hi hc
    rcases hc with hc | hc | hc
    · rw [h30] at hc; exact ps_not_new h hnb hi hc
    · obtain ⟨b, hb, hr⟩ := hc
      have hap := hLD y hy b (hold b hb) fun he => hyo (he ▸ hb)
      have hnwb : NoWrap b.1 b.2 := (hps.2.2.2.2.2.2.1 b (List.mem_cons_of_mem _ (by simp [PsHeap.blocks, hb])))
      rw [inRange_iff hnwb] at hr
      exact not_in_apart hap hnb.2.1 hi hr
    · exact hc
  have hblk : ∀ y ∈ σ.live, NewBlk (widen a σ0) m0 σ d y.1 y.2 → y ∉ pv.block 1 →
      y ∈ σ'.live ∧ NewBlk (widen a σ0) m0 σ' d' y.1 y.2 ∧
        ∀ i < y.2, d'.dmem.get? (y.1 + BitVec.ofNat 64 i) = d.dmem.get? (y.1 + BitVec.ofNat 64 i) := by
    intro y hy hnb hyo
    have hc := fun i (hi : i < y.2) => hkeep _ (hnb.2.2 i hi).2 (hnb.1 i hi)
      (fun hs => stack_srcW h hs (hnb.2.2 i hi).1) (hblkG y hy hnb hyo i hi)
    exact ⟨(hsw y).2 (.inl ⟨hy, hyo⟩), ⟨fun i hi => hk _ (hnb.1 i hi), hnb.2.1,
      fun i hi => ⟨(hnb.2.2 i hi).1, (hc i hi).2⟩⟩, fun i hi => (hc i hi).1⟩
  -- a range whose first byte is `U`'s is not the old proof block
  have hnotOld : ∀ y : BitVec 64 × Nat, 0 < y.2 → U y.1 → y ∉ pv.block 1 := fun y hy hu hyo =>
    hGU y.1 (.inr (.inl ⟨y, hyo, by
      have := inRange_off (a := y.1) hy; rwa [BitVec.add_zero] at this⟩)) hu
  have hBn : Blocks (widen a σ0) m0 σ' d' (W g ++ C g ++ L) := by
    refine ⟨hB.1, fun x hx => ?_⟩
    obtain ⟨hxn, hnbx, hlv⟩ := hB.2 x hx
    have := hblk x hlv hnbx (hnotOld x hxn (.inl (by
      have h' := inBlk_of hx hnbx.2.1 hxn; rwa [BitVec.add_zero] at h')))
    exact ⟨hxn, this.2.1, this.1⟩
  have hBk : ∀ q, InBlk (W g ++ C g ++ L) q → d'.dmem.get? q = d.dmem.get? q := fun q hq =>
    (hkeepU q (.inl hq)).1
  have hnw := hB.nw
  have hCL : ∀ q, InBlk (C g ++ L) q → d'.dmem.get? q = d.dmem.get? q := fun q ⟨x, hx, h1, h2⟩ =>
    hBk q ⟨x, by rw [List.append_assoc]; exact List.mem_append_right _ hx, h1, h2⟩
  have hnwCL : ∀ x ∈ C g ++ L, NoWrap x.1 x.2 := fun x hx => hnw x (by
    rw [List.append_assoc]; exact List.mem_append_right _ hx)
  have hnwL : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => hnwCL x (List.mem_append_right _ hx)
  have hLk : ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q := fun q hq => hCL q hq.right
  -- the data
  have hS' : DecStatic a (widen a σ0) m0 w beta zeta σ' g d' := by
    have hno : ∀ x ∈ staticRegs a w zeta g, 0 < x.2 → ∀ k, (x.1, k) ∈ σ.live → (x.1, k) ∉ pv.block 1 :=
      fun x hx hpos k hlv => hnotOld (x.1, k) (hrt0.2.1.1.2.2 _ hlv).2.2.2.2.1
        (.inr (.inl ⟨x, hx, 0, hpos, (BitVec.add_zero _).symm⟩))
    refine hS.frame (fun x hx hpos k hlv hnbk => (hblk (x.1, k) hlv hnbk (hno x hx hpos k hlv)).1) hk
      (fun x hx hpos k hlv hnbk i hi => ((hblk (x.1, k) hlv hnbk (hno x hx hpos k hlv)).2.1.2.2 i hi).2)
      fun x hx i hi => (hkeepU _ (.inr (.inl ⟨x, hx, i, hi, rfl⟩))).1
  refine ⟨hdf, fun p hp => ?_, hag, σ', ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun p hp => ?_⟩, hk0.trans hk,
    w, beta, zeta, sp, bytes, hM, hS', fun j hj => ?_, fs, cs, sp', bytes', L, hrun, ⟨pv', ?_, ?_, ?_, ?_⟩, hWf, hBn,
    ClaimsInP.keep hnwCL hCL (fun _ h => List.mem_append_right _ h) hC, fun l hl => (hF l hl).keep hnwL hLk, fun l h1 h2 => SideOk.keep hnwL hLk (hO l h1 h2),
    hQ' hBk⟩
  · -- the inputs: none of the runtime's, off the stack, none of the `ProverState`'s or the old block's
    obtain ⟨hno, hsc, hmp⟩ := input_facts h hp
    have hpbI : ¬ProverAsm.Statement.TranscriptTier.InRegions a.ps.proofBlock p := fun hb => (pb_facts h hb).2.2.2.1 hp
    refine (hkeep p (entry_not_ownW hrt0 hmp hno hpbI) (by rw [hin0 p hp]; exact hmp) hsc fun hc => ?_).1.trans
      (hin0 p hp)
    rcases hc with hc | hc | hc
    · obtain ⟨hreg, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp
      rw [h30] at hc
      exact hreg ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), hc⟩
    · rcases hpb p hc with hc | hc | hc
      · exact hno hc
      · rw [Option.isNone_iff_eq_none.mp hc] at hmp; cases hmp
      · exact hpbI hc
    · exact hc
  · -- the runtime's bytes
    rcases hpost.2.2.2.2.1 p hp with hc | hc | hc
    · exact hrt0.2.2 p hc
    · exact .inr (unm_of_kept hk0 hc)
    · rcases hc with hc | hc | hc
      · exact absurd hp (hno p ⟨_, List.mem_singleton_self _, hc⟩)
      · exact src_of_pb (hpb p hc)
      · exact hc.elim
  · -- the blocks the drops free
    obtain ⟨n, hn, hlv, hnbk⟩ := hL j hj
    have := hblk (g j, n) hlv hnbk (hnotOld (g j, n) hn (.inr (.inr ⟨j, hj, rfl⟩)))
    exact ⟨n, hn, this.1, this.2.1⟩
  · -- the `ProverState`
    rw [hO']
    simpa only [List.append_assoc] using hps'
  · rw [hO']; exact hgr
  · -- the new proof block's bytes: the runtime's, unmapped or the old block's
    intro p hp
    rcases hmv with he | hhd
    · exact hpb p (by rw [← he]; exact hp)
    · obtain ⟨b, hb, hr⟩ := hp
      obtain ⟨i, hi, rfl⟩ := inRange_off_eq hr
      rcases ((hhd b hb).2.2 i hi).1 with hc | hc | hc
      · rcases hrt0.2.2 _ hc with (hc | hc) | hc
        · exact .inl hc
        · exact .inr (.inr hc)
        · exact .inr (.inl hc)
      · exact .inr (.inl (by
          have := unm_of_kept hk0 hc
          exact this))
      · exact hpb _ hc
  · -- the `ProverState`'s bytes and blocks
    intro p hp
    obtain ⟨b, hb, hr⟩ := hp
    rcases List.mem_cons.mp hb with rfl | hb
    · have hold' := hpr p ⟨_, List.mem_cons_self, hr⟩
      exact ⟨hno p ⟨_, List.mem_singleton_self _, hr⟩, hold'.2.1, hk _ hold'.2.2.1, hold'.2.2.2⟩
    · have hlv := ProverStateAt.blocks_live hps' b hb
      obtain ⟨i, hi, rfl⟩ := inRange_off_eq hr
      have hnown : ¬σ'.own (b.1 + BitVec.ofNat 64 i) := hpost.2.2.1.1 b hlv.1 i hi
      rcases heap_blocks_swap (pv := pv) hb with hb | hb
      · rcases hmv with he | hhd
        · rw [he] at hb
          have := hpr _ ⟨b, List.mem_cons_of_mem _ (by simp [PsHeap.blocks, hb]), hr⟩
          exact ⟨hnown, this.2.1, hlv.2 i hi, this.2.2.2⟩
        · rcases ((hhd b hb).2.2 i hi).1 with hc | hc | hc
          · refine ⟨hnown, fun hs => (hstk _ hs).1 hc, hlv.2 i hi, fun hu => (hUsrc _ hu).1 hc⟩
          · refine ⟨hnown, fun hs => ?_, hlv.2 i hi, fun hu => ?_⟩
            · have := (hstk _ hs).2; rw [Option.isNone_iff_eq_none.mp hc] at this; cases this
            · have := (hUsrc _ hu).2; rw [Option.isNone_iff_eq_none.mp hc] at this; cases this
          · have := hpr _ (by
              obtain ⟨c, hc1, hc2⟩ := hc
              exact ⟨c, List.mem_cons_of_mem _ (by simp [PsHeap.blocks, hc1]), hc2⟩)
            exact ⟨hnown, this.2.1, hlv.2 i hi, this.2.2.2⟩
      · have := hpr _ ⟨b, List.mem_cons_of_mem _ hb, hr⟩
        exact ⟨hnown, this.2.1, hlv.2 i hi, this.2.2.2⟩

end


/-! ## The call -/

/-- **Two ranges apart**: every byte of the first has `P`, none of the second's. -/
theorem apart_of_split {b b' : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n') {P : BitVec 64 → Prop}
    (h1 : ∀ i < n, P (b + BitVec.ofNat 64 i)) (h2 : ∀ j < n', ¬P (b' + BitVec.ofNat 64 j)) : Apart b n b' n' :=
  Classical.byContradiction fun hap => by
    obtain ⟨q, ⟨q1, q2⟩, q3, q4⟩ := common_of_not_apart hn hn' hap
    obtain ⟨i, hi, rfl⟩ := addr_of_range q1 q2
    obtain ⟨j, hj, hj'⟩ := addr_of_range q3 q4
    exact h2 j hj (hj' ▸ h1 i hi)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

omit [Host] in
theorem cJo_rs (s : Nat) : (cJo s).rs = c0.rs ++ [] := rfl

/-- **A byte of a region of `cJo s`**: data memory at the entry, not where the blocks come from, not outer memory;
off the entry's stack but the frame's (region 0). -/
theorem cJo_bytes (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H (cJo s) P g st) {d : MachineData}
    {r : Nat} {b : BitVec 64} {n : Nat} (hb : ((cJo s).envAt k g d).regions[r]? = some (b, n)) :
    ∀ i < n, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬(widen a σ0).own (b + BitVec.ofNat 64 i) ∧
      ¬Out σ0 S pool wp T sc a m0 (b + BitVec.ofNat 64 i) ∧ (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) := by
  have hb' : ((cJo s).regions g)[r]? = some (b, n) := hb
  intro i hi
  have hout : ¬Out σ0 S pool wp T sc a m0 (b + BitVec.ofNat 64 i) :=
    hA.outer r b n hb' (by simp [cJo, jCut]) i hi
  rcases Nat.lt_or_ge r 7 with h7 | h7
  · rcases c0_reg h hA (cJo_rs s) rfl h7 hb' with ⟨rfl, rfl, rfl⟩ | ⟨-, he⟩
    · obtain ⟨hm, hn, -⟩ := frame_entry h hS hi
      exact ⟨hm, fun ho => ho.elim hn fun hp => hout (pb_out h hS hp), hout, .inl rfl⟩
    · obtain ⟨hm, hn, hsc⟩ := he i hi
      exact ⟨hm, fun ho => ho.elim hn fun hp => hout (pb_out h hS hp), hout, .inr hsc⟩
  · rw [Cut.regions_get, List.getElem?_eq_none (by rw [cJo_rs, c0_rs]; simp; omega)] at hb'
    cases hb'

/-- **`send` of job `j`'s value** (5283): from `cJo s`, the value observed, the copy at `272`, after the call at
`cJs s` with the value's bytes appended to the proof, or a stop; `PJo s j` to `PJs s j`. -/
theorem cJo_send {Ss : Nat} (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSs : Ss + fsz ≤ S) (hsend : SendSpec rt Ss)
    {s j : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJo s) (PJo rt S σ0 m0 a s j) g st)
    {lf : Leaf} (hok : leafOk (cJo s) (.callTo (cbS s)) lf = true) {st1 : MachineState}
    (hl : lf.Holds ((cJo s).envAt k g st.data) k st1)
    (hstop : lf.stop = .call ProverAsm.Contract.Bus.BalanceCallees.sendLabel 5284) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJs s)
      (PJs rt S σ0 m0 a s j) g' st2) ∨ AtStop st2) st1 := by
  have hS : fsz ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  have hlf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  obtain ⟨-, -, -, hrsp⟩ := leafOk_call_low hok
  have hws : lf.S.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 296, 8, .var 146⟩, ⟨0, 288, 8, .var 145⟩,
      ⟨0, 280, 8, .var 144⟩] := leafOk_call_ws (c := cbS s) rfl hok
  have hσ := leafOk_call_sigma (c := cbS s) rfl hok
  have hm := hl.1
  have h0 : (cJo s).rs[0]? = some (17, fsz + 72) := rfl
  have hb0 := Balance.region0 hA h0 (d := st.data)
  set fb := rspOf m0 - BitVec.ofNat 64 fsz with hfb
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hw : writesWithin lf.S [(0, 0, fsz)] = true := by unfold writesWithin; rw [hws]; decide
  have hchg1 : ∀ p, st1.data.dmem.get? p ≠ st.data.dmem.get? p → scratchRet m0 S p := fun p hne =>
    (frame_lim h hS hA h0 (Classical.byContradiction fun hn => hne (hm.sameOutside_within hA.wf hw p hn))).1
  -- the side's facts after the leaf, which writes only the frame
  have hP1 : PJo rt S σ0 m0 a s j g st1.data :=
    PSideG.keep h (by omega) hA.p (by rw [hm.df]; exact hA.p.1)
      (fun p hp => (leaf_kept h hS hA h0 hm hw (input_facts h hp).2.1).trans (hA.p.2.1 p hp))
      (fun σ hrt => rtAt_leafW h hS hA h0 hm hw hrt) hk1 hchg1 (fun _ _ => rfl) rfl rfl
      fun _ _ _ _ _ hB hLk hq => JmF.frame hB.nw hLk hq
  have hag : ArgsG g m0 := hP1.2.2.1
  have h30 : g 30 = psOf m0 := args_ofNat h hag (k := 7) (by decide)
  obtain ⟨hdf1, hin1, -, -⟩ := id hP1
  -- the arguments
  have hrdi : reg st1.data .rdi = g 30 :=
    (hm.regs .rdi (.var 30) (leafOk_call_arg hok (c := cbS s) (by simp [cbS]))).trans rfl
  have hrsi : reg st1.data .rsi = fb + BitVec.ofNat 64 280 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.ptr 0 280) (leafOk_call_arg hok (c := cbS s) (by simp [cbS]))]
    show ((cJo s).envAt k g st.data).base 0 + BitVec.ofInt 64 280 = _
    rw [Env.base_eq hb0]
    rfl
  -- the value's three words at `280`
  have hnw1 : ∀ o v, o + 8 ≤ fsz + 72 → (∀ t < 8, findWrite 0 (o + t) lf.S.mem = some (v, t)) →
      UsizeAt st1.data.dmem (fb + BitVec.ofNat 64 o) (v.eval ((cJo s).envAt k g st.data)).toNat :=
    fun o v ho hn => usizeAt_of_bytes (word_at hm hb0 ho hn)
  have hw0 : UsizeAt st1.data.dmem (fb + BitVec.ofNat 64 280) (g 144).toNat :=
    hnw1 280 (.var 144) (by omega) fun t ht => by rw [hws]; revert t; decide
  have hw1 : UsizeAt st1.data.dmem (fb + BitVec.ofNat 64 288) (g 145).toNat :=
    hnw1 288 (.var 145) (by omega) fun t ht => by rw [hws]; revert t; decide
  have hw2 : UsizeAt st1.data.dmem (fb + BitVec.ofNat 64 296) (g 146).toNat :=
    hnw1 296 (.var 146) (by omega) fun t ht => by rw [hws]; revert t; decide
  have hval : BytesAt st1.data.dmem (fb + BitVec.ofNat 64 280) (wordsBytes [g 144, g 145, g 146]) := by
    have e : ∀ o, fb + BitVec.ofNat 64 280 + BitVec.ofNat 64 o = fb + BitVec.ofNat 64 (280 + o) := fun o =>
      off_off _ _ _
    refine BytesAt.append hw0.2 (BytesAt.append ?_ (BytesAt.append ?_ fun i hi => absurd hi (by simp)))
    · simpa [e, LeanVM.Protocol.KeccakHash.wordBytes] using hw1.2
    · simpa [e, LeanVM.Protocol.KeccakHash.wordBytes, off_off] using hw2.2
  -- the facts the call reads, and the continuation
  obtain ⟨σ, r, cs, x, L, pv, prf, hrt1, hps, hpsr, hpb, hq, hLnw, hcont⟩ := PSideG.send h hSs hP1
  obtain ⟨cs0, hjc, hv⟩ := hq
  have hjv : jobVal a s j r cs = mleK (a.colsA.getD (jobOf a r s cs0 j).1 #[]) (r.2.2.take (jobOf a r s cs0 j).2) :=
    jobVal_eq hjc.1.1 hjc.1.2.1
  have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hcallee := callee_rtPreW h hSs hrsp1 hk01 hrt1
  obtain ⟨hpoff, -, hpgot, -, -, -⟩ := ps_facts h
  -- the stack and the copy: the entry's stack; the `ProverState` and its blocks: off it
  have hscr : ∀ i < Ss + 8, scratchRet m0 S (rspOf st1.data - BitVec.ofNat 64 Ss + BitVec.ofNat 64 i) := fun i hi =>
    (callee_stack h hSs hrsp1 (by
      unfold scratchRet InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by omega)]
      exact hi)).1
  have hxa : ∀ i < 24, scratchRet m0 S (fb + BitVec.ofNat 64 280 + BitVec.ofNat 64 i) := fun i hi => by
    rw [off_off]; exact frame_scr h hS (by omega)
  have hTb : ∀ y ∈ (g 30, psSize) :: ({ a.ps.heap with proof := pv } : PsHeap).blocks, 0 < y.2 ∧
      ∀ i < y.2, ¬scratchRet m0 S (y.1 + BitVec.ofNat 64 i) := by
    intro y hy
    refine ⟨?_, fun i hi => (hpsr _ ⟨y, hy, inRange_off hi⟩).2⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (by decide : 0 < 288)
    · exact (hrt1.2.1.1.2.2 y (ProverStateAt.blocks_live hps y hy).1).2.2.2.2.1
  have hdis := hps.2.2.2.2.2.2
  have hst := toNat_sub_ofNat (x := rspOf st1.data) (n := Ss) (by rw [hrsp1, hlf]; omega)
  have hpre : SendPre rt Ss σ (obsJ a s j r cs x).1 prf a.ps.openings { a.ps.heap with proof := pv }
      (jobVal a s j r cs).toBytes st1.data := by
    refine ⟨⟨hdf1, ?_, hcallee, by rw [hrdi]; exact hps, ?_, ?_, by rw [hrdi, h30]; exact hpgot⟩,
      E_toBytes_length _, by rw [hrsi, hjv, ← hv]; exact hval⟩
    · rw [hrsp1, hlf]
      have := h.2.1
      omega
    · -- the regions apart
      rw [hrdi, hrsi]
      show ProverAsm.Statement.TranscriptTier.Disjoint (stackRegion st1.data Ss :: (fb + BitVec.ofNat 64 280, 24) ::
        ((g 30, psSize) :: ({ a.ps.heap with proof := pv } : PsHeap).blocks))
      refine ⟨fun y hy => ?_, List.Pairwise.cons (fun y hy => ?_) (List.Pairwise.cons (fun y hy => ?_) hdis.2)⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · unfold stackRegion NoWrap; dsimp only; rw [hst, hrsp1, hlf]; omega
        rcases List.mem_cons.mp hy with rfl | hy
        · unfold NoWrap; dsimp only; rw [toNat_add_ofNat _ _ (by rw [hlf]; omega), hlf]; omega
        · exact hdis.1 y hy
      · rcases List.mem_cons.mp hy with rfl | hy
        · unfold stackRegion Apart; dsimp only
          rw [hst, hrsp1, hlf, toNat_add_ofNat _ _ (by rw [hlf]; omega), hlf]; omega
        · exact apart_of_split (show 0 < Ss + 8 by omega) (hTb y hy).1 (P := scratchRet m0 S) hscr (hTb y hy).2
      · exact apart_of_split (show 0 < 24 by decide) (hTb y hy).1 (P := scratchRet m0 S) hxa (hTb y hy).2
    · -- none of the runtime's
      rw [hrdi, hrsi]
      intro p ⟨y, hy, hr⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact (hpsr p ⟨_, List.mem_cons_self, hr⟩).1
      · obtain ⟨i, hi, rfl⟩ := inRange_off_eq hr
        have hs := hxa i hi
        exact entry_not_ownW hrt1 (stack_entry h hs).1 (stack_entry h hs).2 (stack_pb h hs)
  have he : callEntry ((cJo s).envAt k g st.data) lf.stop =
      some (Kraken.Labels.label! ProverAsm.Contract.Bus.BalanceCallees.sendLabel) := by
    rw [hstop]; rfl
  set G : BitVec 64 → Prop := fun p => InRange (g 30) psSize p ∨
    ProverAsm.Statement.TranscriptTier.InRegions (pv.block 1) p ∨ False with hG
  refine (Balance.At2.callStep (Stp := AtStop) hA hok hl he
    (hsend σ (obsJ a s j r cs x).1 prf a.ps.openings { a.ps.heap with proof := pv } (jobVal a s j r cs).toBytes) hpre
    (Rc := fun q => σ.own q ∨ scratch st1.data Ss q ∨ G q ∨ (st1.data.dmem.get? q).isNone)
    (H' := Hp σ0 m0) (P' := PJs rt S σ0 m0 a s j) (fun _ _ h => .inl h) fun st2 hq2 => ?_).mono
    fun _ h => h.imp (fun h => ⟨_, h⟩) id
  obtain ⟨σ', pv', hpost, hps', hsw, hmv, hno, -, hdf2⟩ := hq2
  rw [hrdi] at hpost hps' hno
  -- the gift: the `ProverState`'s bytes and the old proof block's, outer memory or not data memory at the entry
  have hGx : ∀ q, G q → Out σ0 S pool wp T sc a m0 q ∨ Unm m0 q := by
    intro q hq
    rcases hq with hq | hq | hq
    · rw [h30] at hq
      obtain ⟨t, ht, rfl⟩ := inRange_off_eq hq
      exact .inl (ps_out h hS ht)
    · rcases hpb q hq with ho | hu
      · exact .inl (ho.elim .inl (pb_out h hS))
      · exact .inr hu
    · exact hq.elim
  have hcall := rt_call_eff_out (B := cJs s) (g' := (cbS s).ghosts (cJo s) lf.S ((cJo s).envAt k g st.data) st2.data)
    (p := 7) h hSs hA h0 hrsp1 hk1 hrt1 hpost (Gx := G) (clim := []) (fun q hq => .inr hq) hGx
    (fun r b' n hr t ht hc => by
      obtain ⟨hm0, -, hout, -⟩ := cJo_bytes h hS hA hr t ht
      rcases hGx _ hc with hc | hc
      · exact hout hc
      · unfold Unm at hc; rw [Option.isNone_iff_eq_none.mp hc] at hm0; cases hm0)
    (fun r b' n hr t ht => by
      obtain ⟨hm0, hno', -, hsc⟩ := cJo_bytes h hS hA hr t ht
      refine ⟨fun ho => (hrt1.2.2 _ ho).elim hno' fun hu => ?_, hsc⟩
      unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hm0; cases hm0)
  have gv : (cbS s).ghosts (cJo s) lf.S ((cJo s).envAt k g st.data) st2.data = g := by
    funext i
    show gC (sigmaOf (cJo s) (cbS s).B lf.S (exOf (cbS s).res (cbS s).resM)) (cbS s).res (cbS s).resM _ _ i = _
    rw [hσ]
    rfl
  rw [gv] at hcall ⊢
  refine ⟨hcall, fun q hq => by simp [cbS] at hq,
    fresh2_none (by show (cJs s).rs.length ≤ 7; rw [show (cJs s).rs = c0.rs ++ [] from rfl, c0_rs]; decide),
    fun q hq => by simp [cbS, cJs, jCut] at hq, fun q hq => alignD_ok h hS (region0 (c := cJs s) rfl (base17 hA)) q hq,
    ?_⟩
  exact hcont (sentJ a s j) (JmF m0 a s j) st2.data σ' pv' (jobVal a s j r cs).toBytes hdf2 hrsp1 hpost hps' hsw hmv
    hno rfl fun hag2 => JmF.frame hLnw hag2 ⟨cs0, hjc, hv⟩


/-- **`cJo s`'s walk**: the call of `send` (`cbS s`), to `cJs s` (`PJs s j`), or a stop. -/
theorem cJo_walk {Ss : Nat} (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0)
    (hSs : Ss + fsz ≤ S) (hsend : SendSpec rt Ss) {s j : Nat} (hs : s < 3) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJo s) (PJo rt S σ0 m0 a s j) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJs s)
      (PJs rt S σ0 m0 a s j) g st) ∨ AtStop st) st := by
  have go : ∀ {S0 : SState}, run code jumpTargets cutsB (cJo s).i (cJo s).S = some
      [⟨[], S0, .call ProverAsm.Contract.Bus.BalanceCallees.sendLabel 5284⟩] → cJoChk s S0 = true →
      Eventually (step1 Host.exe) (fun st => (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJs s)
        (PJs rt S σ0 m0 a s j) g st) ∨ AtStop st) st :=
    fun hw hc => At2.walk hp hA hw ⟨rfl, trivial⟩ ⟨fun _ hl => cJo_send h hSs hsend hs hA hc hl rfl, trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cJo0 w_cJo0_ok
  · exact go w_cJo1 w_cJo1_ok
  · exact go w_cJo2 w_cJo2_ok

end

end

end ProverAsm.Bus.X64.Balance.Decompose
