module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitPub

/-!
# `Witness::prove`'s inline dispatches: the join and the inline path (x86-64)

After the publication (`DispKitPub`) the dispatch calls `drain(pool)` or, with fewer than two tasks
or threads, the trampoline on `[0, n)`; then (`ProverX64V3Clmul.Runtime.Join`) the pool path closes
`entry`, waits for `exited`, takes and releases the panic lock and the dispatch lock, finds no
payload, and both paths clear `IN_TASK` (`DispSite.clear`) and go on at `DispSite.done`.

A site states each call's contract with the same shape (`DispPost`): the callee-saved registers
kept, the direction flag clear, the runtime stepped (`RtStep`), memory changed only on the callee's
stack, in `X` (`drain`'s counter), in the output's bytes `Bf` and in the memory the runtime may
change (`RtMem`), and the site's own facts `Val` of the result.

`disp_spec`: from the head (`AtHead`), under both contracts, the machine reaches a stop entry or
the dispatch's end (`AtDone`): `IN_TASK` clear, the pool between two dispatches, the output's bytes
those the call left, `K.outRegs`, and away from the cuts again with the runtime and the lines the
call left (`Away`), the call's new blocks among the run's.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- **A dispatch call's postcondition** from `m` to `m'`, `S` bytes of stack, `X` bytes the callee
writes besides, `Bf` the output's bytes, `Val` the site's facts of the result (from the runtime
`σ` and the lines `lines` at the call, to the `σ'` and `lines'` it leaves). -/
def DispPost [Kraken.Labels] (S : Nat) (X Bf : BitVec 64 → Prop) (rt : Runtime) (σ : RtState)
    (T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (m m' : MachineData) : Prop :=
  Saved m m' ∧ m'.df = false ∧
    ∃ (σ' : RtState) (lines' : Nat → BitVec 64 × Nat),
      RtStep rt T tbs off σ lines σ' lines' m m' ∧
      SameOutside m.dmem m'.dmem (fun q ↦ scratch m S q ∨ X q ∨ Bf q ∨ RtMem σ T lines m.dmem q) ∧
      Val σ lines σ' lines' m m'

/-- **New blocks of the run** from the head's `d0` (runtime `σc`, lines `lines`) to the runtime
`σ'` with the lines `lines'`: live there; their bytes the runtime's, unmapped or a line's at the
head, none of a new line's (as `RunAt.dispatch` takes them). -/
def NewBlocks [Kraken.Labels] (c : Call) (σc : RtState) (lines : Nat → BitVec 64 × Nat)
    (d0 : MachineData) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (nb : List Region) :
    Prop :=
  ∀ b ∈ nb, b ∈ σ'.live ∧ ∀ p, InRange b.1 b.2 p →
    (σc.own p ∨ (d0.dmem.get? p).isNone ∨
      ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) ∧
      ∀ i < c.X.T, ¬ InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p

/-! ## The run after a dispatch -/

section
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open LeanVM.Protocol.Compile ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.KeccakGkr.SlotWeights (Frame.drop_born Frame.drop_gift)
variable [Kraken.Labels] {c : Call} {lines : Nat → BitVec 64 × Nat} {bl : List Region}
  {sp' : Sponge} {σc : RtState} {d d' : MachineData}

/-- **A dispatch whose call also writes the run's blocks** (a dispatch's output in a buffer of the
run): `RunAt.dispatch` with `W'` also in the bytes of `bl`. -/
theorem RunAt.dispatchW (he : Entry c) (h : RunAt c lines bl sp' σc d) {σ2 : RtState}
    {W' : BitVec 64 → Prop}
    (hf : Frame c.rt σc σ2 W'
      (fun p ↦ ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) d d')
    (hW' : ∀ p, W' p → scratchRet c.m0 c.n p ∨ c.X.W lines d.dmem p ∨ ∃ b ∈ bl, InRange b.1 b.2 p)
    (hkeep : ∀ b ∈ σc.live, 0 < b.2 → (∀ i < c.X.T, b ≠ lineBlock (lines i)) → b ∈ σ2.live)
    {lines' : Nat → BitVec 64 × Nat} (hdisp : DispAt c.X σ2 lines' d'.dmem)
    (hnew : ∀ i < c.X.T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
      σc.own p ∨ (d.dmem.get? p).isNone ∨ c.X.W lines d.dmem p)
    (harr : 2 ≤ c.X.T → ∀ q, InRange c.X.wp (workerBytes * c.X.T) q →
      d'.dmem.get? q = d.dmem.get? q)
    (hpos : ∀ b ∈ bl, 0 < b.2) {nb : List Region}
    (hnb : ∀ b ∈ nb, b ∈ σ2.live ∧ ∀ p, InRange b.1 b.2 p →
      (σc.own p ∨ (d.dmem.get? p).isNone ∨
        ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) ∧
        ∀ i < c.X.T, ¬InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p) :
    RunAt c lines' (nb ++ bl) sp' σ2 d' := by
  have hfc : ∀ q, c.X.Fixed d'.dmem q ↔ c.X.Fixed d.dmem q := Disp.fixed_congr harr
  have hfix : ∀ q, c.X.Fixed d.dmem q → c.X.Shared lines d.dmem q :=
    fun q hq ↦ Disp.shared_iff.mpr (.inl hq)
  have hwS : ∀ q, c.X.W lines d.dmem q → c.X.Shared lines d.dmem q := fun q hq ↦ .inl hq
  -- The bytes the dispatch may write: the entry's pool memory and `IN_TASK`, or a current line.
  have hWsplit : ∀ p, c.X.W lines d.dmem p → c.X.W c.lines c.m0.dmem p ∨
      ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p := fun p hp ↦ by
    rcases (Disp.W_congr h.arr p).mp hp with hp | hp | hp
    · exact .inl (.inl hp)
    · exact .inl (.inr (.inl hp))
    · exact .inr hp
  -- A shared byte now is a fixed one, or a new line's.
  have hsh' : ∀ q, c.X.Shared lines' d'.dmem q → c.X.Shared lines d.dmem q ∨
      ∃ i < c.X.T, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q := fun q hq ↦ by
    rcases Disp.shared_iff.mp hq with hq | hq
    · exact .inl (hfix q ((hfc q).mp hq))
    · exact .inr hq
  -- A new line's byte: the runtime's or unmapped at the call, or a current line's.
  have hnew' : ∀ i < c.X.T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
      σc.own p ∨ (d.dmem.get? p).isNone ∨
        ∃ j < c.X.T, InRange (lineBlock (lines j)).1 (lineBlock (lines j)).2 p :=
    fun i hi p hp ↦ by
    rcases hnew i hi p hp with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · rcases Disp.shared_iff.mp (hwS p h') with hfx | hl
      · exact absurd ((hfc p).mpr hfx) (hdisp.linesApart i hi p hp)
      · exact .inr (.inr hl)
  have hcur : ∀ p, (∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) →
      c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p := fun p ⟨i, hi, hin⟩ ↦ h.linesFrom i hi p hin
  have hcurS : ∀ p, (∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) →
      c.X.Shared lines d.dmem p := fun p hp ↦ .inl (.inr (.inr hp))
  -- A byte of a run block: off the new shared bytes.
  have hblS : ∀ b ∈ bl, ∀ p, InRange b.1 b.2 p → ¬c.X.Shared lines' d'.dmem p := fun b hb p hp hs ↦ by
    obtain ⟨hno, hmap⟩ := h.block_off hb hp
    rcases hsh' p hs with hs | ⟨i, hi, hin⟩
    · exact (h.blOff b hb p hp).1 hs
    · rcases hnew' i hi p hin with h' | h' | h'
      · exact hno h'
      · exact not_isNone_of_isSome hmap h'
      · exact (h.blOff b hb p hp).1 (hcurS p h')
  -- A run block is no current line.
  have hblL : ∀ b ∈ bl, ∀ i < c.X.T, b ≠ lineBlock (lines i) := fun b hb ↦
    ne_line (hpos b hb) (h.blOff b hb b.1 (inRange_first (hpos b hb))).1
  refine ⟨Frame.drop_gift (Frame.drop_born ((h.frame.trans hf).mono
      (W' := fun p ↦ Wr c p ∨
        ((∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) ∨
          ∃ b ∈ bl, InRange b.1 b.2 p))
      (fun p hp ↦ ?_) fun _ h ↦ h) fun p hp ↦ by
        rcases hp with hp | ⟨b, hb, hin⟩
        · exact .inr (.inr (.inr (.inr hp)))
        · rcases (h.blocks b hb).2 p hin with h' | h' | h'
          · exact .inr (.inl h')
          · exact .inr (.inr (.inl h'))
          · exact .inr (.inr (.inr (.inl h')))) hcur,
    fun b hb hp hnl ↦ hkeep b (h.keep b hb hp hnl) hp fun i hi he' ↦ ?_,
    fun b hb ↦ ?_, fun b hb p hp ↦ ?_, hdisp, fun i hi p hp ↦ ?_, fun q hq hs ↦ ?_, ?_,
    fun hT q hq ↦ (harr hT q hq).trans (h.arr hT q hq)⟩
  · -- the writes
    rcases hp with hp | hp
    · exact .inl hp
    · rcases hW' p hp with hp | hp | hp
      · exact .inl (.inl hp)
      · rcases hWsplit p hp with hp | hp
        · exact .inl (.inr (.inr hp))
        · exact .inr (.inl hp)
      · exact .inr (.inr hp)
  · -- an entry block is no current line
    have hla := he.rt.2.2.1
    have hm := (hla.2.2 b hb).1 0 hp
    have ho := hla.1 b hb 0 hp
    rw [BitVec.add_zero] at hm ho
    have h0 : InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 b.1 := by
      rw [← he']; exact inRange_first hp
    rcases h.linesFrom i hi b.1 h0 with h' | h' | h'
    · exact ho h'
    · exact not_unm_of_isSome hm h'
    · exact he.not_oldLine_of_live hb hnl (inRange_first hp) h'
  · -- the blocks
    rcases List.mem_append.mp hb with hb | hb
    · refine ⟨(hnb b hb).1, fun p hp ↦ ?_⟩
      rcases ((hnb b hb).2 p hp).1 with h' | h' | h'
      · exact h.born (.inl h')
      · exact h.born (.inr h')
      · exact hcur p h'
    · exact ⟨hkeep b (h.blocks b hb).1 (hpos b hb) (hblL b hb), (h.blocks b hb).2⟩
  · -- the blocks are off the shared bytes and the transcript
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨hbp, hnl⟩ := (hnb b hb).2 p hp
      rcases hbp with hbp | hbp | hbp
      · refine ⟨fun hs ↦ ?_, (h.off_of_born he (.inl hbp)).2⟩
        rcases hsh' p hs with hs | ⟨i, hi, hin⟩
        · exact (h.off_of_born he (.inl hbp)).1 hs
        · exact hnl i hi hin
      · refine ⟨fun hs ↦ ?_, (h.off_of_born he (.inr hbp)).2⟩
        rcases hsh' p hs with hs | ⟨i, hi, hin⟩
        · exact (h.off_of_born he (.inr hbp)).1 hs
        · exact hnl i hi hin
      · obtain ⟨i, hi, hin⟩ := hbp
        refine ⟨fun hs ↦ ?_, fun hps ↦ h.stackX p (.inr hps) (hcurS p ⟨i, hi, hin⟩)⟩
        rcases Disp.shared_iff.mp hs with hs | ⟨j, hj, hjn⟩
        · exact h.disp.linesApart i hi p hin ((hfc p).mp hs)
        · exact hnl j hj hjn
    · exact ⟨hblS b hb p hp, (h.blOff b hb p hp).2⟩
  · -- the new lines' bytes
    rcases hnew' i hi p hp with h' | h' | h'
    · exact h.born (.inl h')
    · exact h.born (.inr h')
    · exact hcur p h'
  · -- the stack and the transcript are off the new shared bytes
    rcases hsh' q hs with hs | ⟨i, hi, hin⟩
    · exact h.stackX q hq hs
    · rcases hnew' i hi q hin with h' | h' | h'
      · have := he.born_off (h.born (.inl h'))
        exact hq.elim this.1 this.2
      · have := he.born_off (h.born (.inr h'))
        exact hq.elim this.1 this.2
      · exact h.stackX q hq (hcurS q h')
  · -- the transcript
    refine psAt_keep h.ps hf.1 hf.2.2.2.1 (fun p hp ↦ ?_) fun b hb ↦
      hkeep b (h.psLive he b hb) (psBlocks_pos hb) (ne_line (psBlocks_pos hb)
        (h.stackX b.1 (.inr (.inr ⟨b, hb, inRange_first (psBlocks_pos hb)⟩))))
    have : ¬PsBytes c p := by
      rcases hp with hp | hp | hp | hp
      · exact (h.off_of_born he (.inl hp)).2
      · rcases hW' p hp with hw | hw | ⟨b, hb, hin⟩
        · exact fun hps ↦ (he.psBytes_off hps).1 hw
        · exact fun hps ↦ h.stackX p (.inr hps) (hwS p hw)
        · exact (h.blOff b hb p hin).2
      · exact fun hps ↦ h.stackX p (.inr hps) (hcurS p hp)
      · exact (h.off_of_born he (.inr hp)).2
    exact ⟨fun h1 ↦ this (.inl h1), fun h1 ↦ this (.inr h1)⟩

/-- What a dispatch's own code writes, from the run at `d`: the call's stack, and with two
threads the pool's memory, and `IN_TASK`. -/
def PubW (c : Call) (d : MachineData) (p : BitVec 64) : Prop :=
  scratchRet c.m0 c.n p ∨ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d.dmem p) ∨ InRange c.X.it 1 p

/-- **The run after an inline dispatch**, from the head's `d` (the run there, `RunAt`) to `d'`:
the publication `d → m` and the join `m' → d'` write only `PubW`; the call `m → m'` steps the
runtime (`RtStep`) and writes only its stack, `X` (dispatch bytes), `Bf` (the run's blocks) and the
memory the runtime may change; after the join the pool is between two dispatches, `IN_TASK` as at
the head, the workers' array kept. The new blocks `nb` as `RunAt.dispatch` takes them. -/
theorem RunAt.of_disp (he : Entry c) (h : RunAt c lines bl sp' σc d) {m m' : MachineData}
    {W1 W3 X Bf : BitVec 64 → Prop} {S : Nat} {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    (hk1 : Kept d.dmem m.dmem) (hs1 : SameOutside d.dmem m.dmem W1) (hW1 : ∀ p, W1 p → PubW c d p)
    (hst : RtStep c.rt c.X.T c.X.tbs c.X.off σc lines σ' lines' m m') (hk2 : Kept m.dmem m'.dmem)
    (hs2 : SameOutside m.dmem m'.dmem
      (fun q ↦ scratch m S q ∨ X q ∨ Bf q ∨ RtMem σc c.X.T lines m.dmem q))
    (hS : ∀ q, scratch m S q → scratchRet c.m0 c.n q)
    (hX : ∀ q, X q → 2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d.dmem q)
    (hBf : ∀ q, Bf q → ∃ b ∈ bl, InRange b.1 b.2 q)
    (hk3 : Kept m'.dmem d'.dmem) (hs3 : SameOutside m'.dmem d'.dmem W3)
    (hW3 : ∀ p, W3 p → PubW c d p)
    (hpool : 2 ≤ c.X.T → PoolAt c.X.p c.X.wp c.X.T d'.dmem)
    (hit : d'.dmem.get? c.X.it = d.dmem.get? c.X.it)
    (harr : 2 ≤ c.X.T → ∀ q, InRange c.X.wp (workerBytes * c.X.T) q →
      d'.dmem.get? q = d.dmem.get? q)
    (hpos : ∀ b ∈ bl, 0 < b.2) {nb : List Region}
    (hnb : ∀ b ∈ nb, b ∈ σ'.live ∧ ∀ p, InRange b.1 b.2 p →
      (σc.own p ∨ (d.dmem.get? p).isNone ∨
        ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) ∧
        ∀ i < c.X.T, ¬InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p) :
    RunAt c lines' (nb ++ bl) sp' σ' d' := by
  have hdisp := h.disp
  have hrt : RtAt c.rt σc d.dmem := ⟨h.frame.2.1, h.frame.2.2.1, h.frame.2.2.2.2.2⟩
  obtain ⟨hrt', htls', hnl, hkeep, hown', -⟩ := hst
  -- A line's byte is shared; the fixed bytes are shared.
  have hlS : ∀ q, (∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) →
      c.X.Shared lines d.dmem q := fun q hq ↦ .inl (.inr (.inr hq))
  have hfS : ∀ q, c.X.Fixed d.dmem q → c.X.Shared lines d.dmem q :=
    fun q hq ↦ Disp.shared_iff.mpr (.inl hq)
  have hmapS : ∀ q, c.X.Shared lines d.dmem q → (m.dmem.get? q).isSome := fun q hq ↦
    hk1 q (hdisp.mapped q hq)
  -- The stack: none of the runtime's (at `σc`), data memory, no shared byte.
  have hstk : ∀ q, scratchRet c.m0 c.n q → ¬ σc.own q :=
    fun q hq ↦ Frame.not_own he.rt h.frame (fun _ hp ↦ (he.oldLine_off hp).1) hq
  have hstkM : ∀ q, scratchRet c.m0 c.n q → (m.dmem.get? q).isSome :=
    fun q hq ↦ hk1 q (h.frame.1 q (he.stack_mapped hq))
  -- `PubW`'s bytes: fixed bytes or the stack.
  have hpwF : ∀ q, PubW c d q → scratchRet c.m0 c.n q ∨ c.X.Fixed d.dmem q := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
  -- The runtime at `σ'` owns no byte that is fixed or on the stack.
  have hown'F : ∀ q, c.X.Fixed d.dmem q → ¬ σ'.own q := fun q hq ho ↦ by
    rcases hown' q ho with h1 | h1 | ⟨i, hi, hin⟩
    · exact (hdisp.own q (hfS q hq)).1 h1
    · exact KeccakGkr.not_isNone_of_isSome (hmapS q (hfS q hq)) h1
    · exact hdisp.linesApart i hi q hin hq
  have hown'S : ∀ q, scratchRet c.m0 c.n q → ¬ σ'.own q := fun q hq ho ↦ by
    rcases hown' q ho with h1 | h1 | h1
    · exact hstk q hq h1
    · exact KeccakGkr.not_isNone_of_isSome (hstkM q hq) h1
    · exact h.stackX q (.inl hq) (hlS q h1)
  have pwOwn : ∀ {σ : RtState}, (∀ q, c.X.Fixed d.dmem q → ¬ σ.own q) →
      (∀ q, scratchRet c.m0 c.n q → ¬ σ.own q) → ∀ q, PubW c d q → ¬ σ.own q :=
    fun hf hs q hq ↦ (hpwF q hq).elim (hs q) (hf q)
  have pwGot : ∀ q, PubW c d q → GotApart q 1 := fun q hq l hl i hi hin ↦ by
    have he' := ProverX64V3Clmul.Runtime.eq_of_inRange_one hin
    rcases hpwF q hq with h1 | h1
    · exact he.rt.2.2.2.2.2 l hl i hi (he' ▸ h1)
    · exact (hdisp.own q (hfS q h1)).2 l hl i hi hin
  have pwGot' : ∀ {W : BitVec 64 → Prop}, (∀ p, W p → PubW c d p) →
      ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i) := fun hW l hl i hi hw ↦
    pwGot _ (hW _ hw) l hl i hi (ProverX64V3Clmul.Mle.FillTab.inRange_self _)
  have hfixOwnσ : ∀ q, c.X.Fixed d.dmem q → ¬ σc.own q := fun q hq ↦ (hdisp.own q (hfS q hq)).1
  -- The three frames.
  have f1 : Frame c.rt σc σc W1 (fun _ ↦ False) d m :=
    Frame.of_same hrt hk1 hs1 (fun q hq ↦ pwOwn hfixOwnσ hstk q (hW1 q hq)) (pwGot' hW1)
  have f2 : Frame c.rt σc σ' (fun q ↦ scratch m S q ∨ X q ∨ Bf q)
      (fun q ↦ ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) m m' := by
    refine ⟨hk2, hrt'.1, hrt'.2.1, fun q hq ↦ hs2 q fun h' ↦ hq ?_, hown', hrt'.2.2⟩
    rcases h' with h' | h' | h' | h' | h' | h'
    · exact .inr (.inl (.inl h'))
    · exact .inr (.inl (.inr (.inl h')))
    · exact .inr (.inl (.inr (.inr h')))
    · exact .inl h'
    · exact .inr (.inr (.inr h'))
    · exact .inr (.inr (.inl h'))
  have f3 : Frame c.rt σ' σ' W3 (fun _ ↦ False) m' d' :=
    Frame.of_same hrt' hk3 hs3 (fun q hq ↦ pwOwn hown'F hown'S q (hW3 q hq)) (pwGot' hW3)
  have hf := ((f1.trans f2).trans f3).mono
    (W' := fun q ↦ W1 q ∨ (scratch m S q ∨ X q ∨ Bf q) ∨ W3 q)
    (fun q hq ↦ by
      rcases hq with (h' | h') | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr h'))
    (G' := fun q ↦ ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q)
    (fun q hq ↦ by
      rcases hq with (h' | h') | h'
      · exact h'.elim
      · exact h'
      · exact h'.elim)
  have hpwW : ∀ q, PubW c d q → scratchRet c.m0 c.n q ∨ c.X.W lines d.dmem q ∨
      ∃ b ∈ bl, InRange b.1 b.2 q := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl (.inl hq))
    · exact .inr (.inl (.inr (.inl hq)))
  have hkd : Kept d.dmem d'.dmem := fun q hq ↦ hk3 q (hk2 q (hk1 q hq))
  -- A fixed byte off the pool's memory and `IN_TASK` is none of the writes.
  have hnotPW : ∀ q, c.X.Fixed d.dmem q → ¬ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d.dmem q) →
      q ≠ c.X.it → ¬ PubW c d q := fun q hf hp hi hq ↦ by
    rcases hq with hq | hq | hq
    · exact h.stackX q (.inl hq) (hfS q hf)
    · exact hp hq
    · exact hi (ProverX64V3Clmul.Runtime.eq_of_inRange_one hq)
  have hag : ∀ q, c.X.Fixed d.dmem q → ¬ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d.dmem q) →
      d'.dmem.get? q = d.dmem.get? q := fun q hf hp ↦ by
    by_cases hi : q = c.X.it
    · subst hi; exact hit
    have hn := hnotPW q hf hp hi
    refine (hs3 q fun hw ↦ hn (hW3 q hw)).trans ((hs2 q fun hw ↦ ?_).trans
      (hs1 q fun hw ↦ hn (hW1 q hw)))
    rcases hw with hw | hw | hw | hw
    · exact h.stackX q (.inl (hS q hw)) (hfS q hf)
    · exact hp (hX q hw)
    · obtain ⟨b, hb, hin⟩ := hBf q hw
      exact (h.blOff b hb q hin).1 (hfS q hf)
    · rcases hw with h1 | h1 | ⟨i, hi', hin⟩
      · exact hfixOwnσ q hf h1
      · exact KeccakGkr.not_isNone_of_isSome (hmapS q (hfS q hf)) h1
      · exact hdisp.linesApart i hi' q hin hf
  have hnl' : ∀ i < c.X.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
      RtMem σc c.X.T lines d.dmem q := fun i hi q hq ↦ by
    rcases hnl i hi q hq with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl (KeccakGkr.isNone_of_kept hk1 h1))
    · exact .inr (.inr h1)
  have htls : TlsScratch σ' c.X.T c.X.tbs c.X.off lines' d'.dmem := fun i hi ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := htls' i hi
    refine ⟨h1.of_sameOutside hk3 hs3 fun j hj _ hw ↦ ?_, h2, h3, h4⟩
    have hc : c.X.Fixed d.dmem (scratchCell (c.X.tbs i) c.X.off + BitVec.ofNat 64 j) :=
      .inr (.inr (.inr (.inr (.inl ⟨i, hi, ProverX64V3Clmul.Runtime.inRange_add (by decide) hj⟩))))
    rcases hW3 _ hw with hq | hq | hq
    · exact h.stackX _ (.inl hq) (hfS _ hc)
    · exact (hdisp.apart _ (.inl hq)).2.2.2.1 i hi (ProverX64V3Clmul.Runtime.inRange_add (by decide) hj)
    · exact (hdisp.apart _ (.inr (.inl hq))).2.2.2.1 i hi (ProverX64V3Clmul.Runtime.inRange_add (by decide) hj)
  have hdisp' : DispAt c.X σ' lines' d'.dmem :=
    hdisp.of_step_pool hkd hag harr hpool hown'F htls hnl' (ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt'.2.1 hk3)
      (ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt'.2.2 hs3 (pwGot' hW3))
  refine RunAt.dispatchW he h hf (fun q hq ↦ ?_) (fun b hb hp hnl ↦ hkeep b hb hnl) hdisp'
    (fun i hi q hq ↦ ?_) harr hpos hnb
  · rcases hq with hq | (hq | hq | hq) | hq
    · exact hpwW q (hW1 q hq)
    · exact .inl (hS q hq)
    · exact .inr (.inl (.inl (hX q hq)))
    · exact .inr (.inr (hBf q hq))
    · exact hpwW q (hW3 q hq)
  · rcases hnl' i hi q hq with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inr (.inr h1)))

end

section
variable [Host]

/-- **The dispatch's end** (`K.done`), from the head's data `d0`, with the runtime `σ'` and lines
`lines'` the call left: RSP region `0`'s `16`, the direction flag clear, `K.outRegs`; the call's
states `m`, `m'` with the site's facts `Val`, memory since the call's return changed only in
`DispW`; memory since the head changed only in `DispW`, the output's bytes `Bf` and the memory the
runtime could change at the head (`RtMem`); away from the cuts since
`A` at `st0` with the frame's bytes written, for any new blocks of the run. -/
structure AtDone (K : DispSite) (k : Nat) (c : Call) (A : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st0 : MachineState)
    (W : BitVec 64 → Prop) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (σc : RtState)
    (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (d0 : MachineData) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + K.done)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  regs : ∀ r ∈ K.outRegs, reg st.data r.1 = r.2.eval c d0
  val : ∃ m m', Val σc lines σ' lines' m m' ∧
    ∀ q, ¬ DispW K c d0 q → st.data.dmem.get? q = m'.dmem.get? q
  slots : ∀ s ∈ K.slots, WordAt st.data.dmem (c.base + BitVec.ofNat 64 s.1) s.2.1 (s.2.2.eval c d0).toNat
  same : Kept d0.dmem st.data.dmem ∧ SameOutside d0.dmem st.data.dmem (fun q ↦ DispW K c d0 q ∨
    Bf q ∨ RtMem σc c.X.T lines d0.dmem q)
  away : ∀ nb, NewBlocks c σc lines d0 σ' lines' nb →
    Away k c A P g st0 (fun q ↦ W q ∨ InRange c.base 2008 q) lines' (nb ++ bl) σ' st.data

/-- **A dispatch** (the kit's theorem `disp_spec` proves it): from the head, under `drain`'s contract on the published job (`Sd` bytes of
stack for the claims, the site's precondition `PreD` from `AtDrain`) and the trampoline's (`Si`
bytes, `PreI` from `AtTramp`), each in `DispPost`'s shape with the output's bytes `Bf` (bytes of
the run's blocks, `bl`) and the site's facts `Val`, the machine reaches a stop entry or the
dispatch's end. With no task the call does not run: `Val` must then hold of the head's memory
(`hempty`). -/
def DispSpec {code : List Directive} {K : DispSite} (_D : DispCode code K) (k : Nat) (c : Call)
    (n Sd Si Sw : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) : Prop :=
  Placed code k → Entry c → Sd + drainFrame + 8 ≤ c.S → Si + 8 ≤ c.S → Sw + 8 ≤ c.S →
  FutexWakeSpec Sw →
  ∀ (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64)
    (st0 : MachineState) (W : BitVec 64 → Prop) (lines : Nat → BitVec 64 × Nat) (bl : List Region)
    (σc : RtState) (st : MachineState),
    (∀ q, Bf q → ∃ b ∈ bl, InRange b.1 b.2 q) →
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 m ∧ PreD σc lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val m m') →
    (∀ st', AtDrain K k c n Sd st.data st' → PreD σc lines st'.data) →
    SpecOrStop (Kraken.label! K.tramp)
      (fun m ↦ reg m .rdi = K.e c ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 n ∧
        0 < n ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem c.X.cell 8 c.X.w0 ∧ c.X.w0 < c.X.T ∧ PreI σc lines m)
      (DispPost Si (fun _ ↦ False) Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val) →
    (∀ st', AtTramp K k c n st.data st' → PreI σc lines st'.data) →
    (n = 0 → Val σc lines σc lines st.data st.data) →
    AtHead K k c A P g st0 W lines bl σc n st →
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ σ' lines', AtDone K k c A P g st0 W lines bl σc Bf Val st.data σ' lines' st') st


/-- **A dispatch's pool path** (`fold_reduce`'s, whose inline path is no trampoline call): as
`DispSpec` without the trampoline, the machine reaches a stop entry, the dispatch's end after the
join, or the inline path's head (`AtInl`, the registers `rs`), which the site goes on from. -/
def DispSpecPool {code : List Directive} {K : DispSite} (_D : DispCode code K) (k : Nat) (c : Call)
    (rs : List (Reg64 × Sym)) (n Sd Sw : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) : Prop :=
  Placed code k → Entry c → Sd + drainFrame + 8 ≤ c.S → Sw + 8 ≤ c.S → FutexWakeSpec Sw →
  ∀ (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64)
    (st0 : MachineState) (W : BitVec 64 → Prop) (lines : Nat → BitVec 64 × Nat) (bl : List Region)
    (σc : RtState) (st : MachineState),
    (∀ q, Bf q → ∃ b ∈ bl, InRange b.1 b.2 q) →
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 m ∧ PreD σc lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val m m') →
    (∀ st', AtDrain K k c n Sd st.data st' → PreD σc lines st'.data) →
    AtHead K k c A P g st0 W lines bl σc n st →
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (∃ σ' lines', AtDone K k c A P g st0 W lines bl σc Bf Val st.data σ' lines' st') ∨
      AtInl K k c rs st.data st') st
end

end

end ProverX64V3Clmul.KeccakGkr.Prove
