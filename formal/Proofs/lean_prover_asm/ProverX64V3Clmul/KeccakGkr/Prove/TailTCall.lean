module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailCall
public import ProverX64V3Clmul.KeccakGkr.Prove.TailCallees
import Elf.X64.Sym.Cfg.RtPost

/-!
# `Witness::prove`'s run across a transcript call (x86-64)

`RunT.tcall`: across a call that runs the transcript and dispatches (`prove_layer`, `open`), whose
effect is `TCallPost`, the run continues with the new lines, the transcript's new proof block, the
blocks it handed out and the run's blocks it did not take.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Runtime (not_inRange_of_apart)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (Frame.drop_born Frame.drop_gift)

public section

variable [Kraken.Labels] {c : Call}

namespace ProvePre

variable (he : Entry c)
include he

/-- The opening's 48 bytes are none the run may hand out. -/
theorem opening_not_prov {p : BitVec 64} (hp : InRange (reg c.m0 .rdi) 48 p) : ¬Prov c p := by
  have hown := he.outOwn p (.inl hp)
  rintro (h | h | h | ⟨b, hb, hin⟩)
  · exact hown h
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
    exact not_unm_of_isSome (he.outMap i hi) h
  · exact he.objX p (.inl hp) (.inl (.inr (.inr h)))
  · obtain ⟨hnw, -, hap, -⟩ := he.apartRest
    have hbb : b ∈ c.h.blocks := by
      simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)
    exact not_inRange_of_apart (hap b (.tail _ (.tail _ hbb))) he.apart3.1
      (hnw b (.tail _ (.tail _ hbb))) hin hp

end ProvePre

omit [Kraken.Labels] in
theorem hT_pv {pv : VecHdr} {p : BitVec 64} (hp : InRegions (pv.block 1) p) :
    InRegions (hT c pv).blocks p := by
  obtain ⟨b, hb, hin⟩ := hp
  exact ⟨b, by simp only [hT, PsHeap.blocks, List.mem_append]; exact .inl (.inl hb), hin⟩

omit [Kraken.Labels] in
/-- The blocks of the transcript with another proof block: that block's, or the others'. -/
theorem hT_swap {pv pv' : VecHdr} {p : BitVec 64} (hp : InRegions (hT c pv').blocks p) :
    InRegions (pv'.block 1) p ∨ InRegions (hT c pv).blocks p := by
  obtain ⟨b, hb, hin⟩ := hp
  simp only [hT, PsHeap.blocks, List.mem_append] at hb
  rcases hb with (hb | hb) | hb
  · exact .inl ⟨b, hb, hin⟩
  · exact .inr ⟨b, by simp only [hT, PsHeap.blocks, List.mem_append]; exact .inl (.inr hb), hin⟩
  · exact .inr ⟨b, by simp only [hT, PsHeap.blocks, List.mem_append]; exact .inr hb, hin⟩

variable {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8}
  {pv : VecHdr} {σc : RtState} {d d' : MachineData}

/-- What a transcript call may hand out (`Gv`) was the run's to hand out. -/
theorem RunT.gv_prov (h : RunT c lines bl sp pf pv σc d) {F : List Region}
    (hF : ∀ b ∈ F, b ∈ bl) {p : BitVec 64} (hp : Gv σc c.X lines (hT c pv) F d p) : Prov c p := by
  rcases hp with hp | hp | hp | hp | ⟨b, hb, hin⟩
  · exact h.born (.inl hp)
  · exact h.born (.inr hp)
  · exact h.pvFrom p hp
  · obtain ⟨i, hi, hin⟩ := hp
    exact h.linesFrom i hi p hin
  · exact (h.blocks b (hF b hb)).2 p hin

/-- A byte of a block of the run a transcript call did not take is none it may hand out. -/
theorem RunT.notGv (h : RunT c lines bl sp pf pv σc d) {F : List Region}
    (hF : ∀ b ∈ F, b ∈ bl) {b : Region} (hbm : b ∈ bl) (hbF : b ∉ F) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬Gv σc c.X lines (hT c pv) F d p := by
  intro hg
  have hla := h.frame.2.2.1
  have hbl := h.blocks b hbm
  obtain ⟨hsh, -, hpsb⟩ := h.blOff b hbm p hp
  rcases hg with hg | hg | hg | hg | ⟨q, hq, hqin⟩
  · exact live_not_own hla hbl.1 hp hg
  · exact not_isNone_of_isSome (live_mapped hla hbl.1 hp) hg
  · exact hpsb (hT_pv hg)
  · exact hsh (.inl (.inr (.inr hg)))
  · exact live_disj hla (h.blocks q (hF q hq)).1 hbl.1 (fun he' ↦ hbF (he' ▸ hq)) hqin hp

/-- **The run across a transcript call** from `d`, its stack on the run's, its results `W` on the
stack, in the opening or in the run's blocks, taking the run's blocks `F`: the run with the blocks
`nb` it handed out and the run's blocks `bl'` it did not take, where the run's blocks are of
positive size. -/
theorem RunT.tcall (he : Entry c) (h : RunT c lines bl sp pf pv σc d) {N : Nat}
    (hsc : ∀ p, scratch d N p → scratchRet c.m0 c.n p) {W : BitVec 64 → Prop}
    (hW : ∀ p, W p → scratchRet c.m0 c.n p ∨ InRange (reg c.m0 .rdi) 48 p ∨ InRegions bl p)
    {F : List Region} (hF : ∀ b ∈ F, b ∈ bl) (hpos : ∀ b ∈ bl, 0 < b.2)
    {bl' : List Region} (hbl' : ∀ b ∈ bl', b ∈ bl ∧ b ∉ F)
    {nb : List Region} {sp' : Sponge} {pf' : List UInt8} {σ2 : RtState}
    (hpost : TCallPost c.rt N σc c.X lines (reg c.m0 .rdx) c.os (hT c pv) W F nb sp' pf' σ2 d d') :
    ∃ lines' pv', RunT c lines' (nb ++ bl') sp' pf' pv' σ2 d' := by
  obtain ⟨hrp, -, hown, hkeep, harr, pv', hps, hpvG, lines', hdisp, hlinesG, hpsX, hnb⟩ := hpost
  have hla := h.frame.2.2.1
  have hGv : ∀ p, Gv σc c.X lines (hT c pv) F d p → Prov c p := fun p hp ↦ h.gv_prov hF hp
  have hProv : ∀ p, Prov c p → c.σ.own p ∨ (c.m0.dmem.get? p).isNone ∨ (oldLine c p ∨ ProofB c p) :=
    fun p hp ↦ by
      rcases hp with h' | h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inl h'))
      · exact .inr (.inr (.inr h'))
  have hnotGv : ∀ b ∈ bl', ∀ p, InRange b.1 b.2 p → ¬Gv σc c.X lines (hT c pv) F d p :=
    fun b hb p hp ↦ h.notGv hF (hbl' b hb).1 (hbl' b hb).2 hp
  -- The frame across the call: its writes the stack's and `RtPost`'s, its gifts what it hands out.
  have f2 : ProverX64V3Clmul.KeccakGkr.Frame c.rt σc σ2
      (fun p ↦ scratch d N p ∨ (W p ∨ InRange (reg c.m0 .rdx) psSize p ∨
        InRegions ((hT c pv).proof.block 1) p ∨ c.X.W lines d.dmem p ∨ InRegions F p))
      (fun p ↦ InRegions ((hT c pv).proof.block 1) p ∨ LineByte c.X lines p ∨ InRegions F p)
      d d' := by
    refine ⟨hrp.1.2, hrp.2.1, hrp.2.2.1, fun p hp ↦ hrp.2.2.2.1 p fun hx ↦ hp ?_,
      fun p hp ↦ ?_, hrp.got, hrp.threads⟩
    · rcases hx with hx | hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl (.inl hx))
      · exact .inr (.inl (.inr hx))
      · exact .inr (.inr (.inr hx))
    · rcases hown p hp with h' | h' | h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inl h'))
      · exact .inr (.inr (.inr (.inl h')))
      · exact .inr (.inr (.inr (.inr h')))
  have hframe := Frame.drop_gift (Frame.drop_born (h.frame.trans f2) fun p hp ↦ ?wb) fun p hp ↦ ?gb
  case gb =>
    refine hProv p (hGv p ?_)
    rcases hp with hp | hp | hp
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr (.inl hp)))
    · exact .inr (.inr (.inr (.inr hp)))
  case wb =>
    have hPW : ∀ p, Prov c p → (Wr c p ∨ ProofB c p ∨ InRange (reg c.m0 .rdi) 48 p) ∨
        c.σ.own p ∨ (c.m0.dmem.get? p).isNone ∨ ((oldLine c p ∨ ProofB c p) ∨
          (InRegions ((hT c pv).proof.block 1) p ∨ LineByte c.X lines p ∨ InRegions F p)) :=
      fun p hp ↦ by
        rcases hProv p hp with h' | h' | h'
        · exact .inr (.inl h')
        · exact .inr (.inr (.inl h'))
        · exact .inr (.inr (.inr (.inl h')))
    rcases hp with hp | hp | hp | hp | hp | hp
    · exact .inl (.inl (.inl (hsc p hp)))
    · rcases hW p hp with h' | h' | ⟨b, hb, hin⟩
      · exact .inl (.inl (.inl h'))
      · exact .inl (.inr (.inr h'))
      · exact hPW p ((h.blocks b hb).2 p hin)
    · exact .inl (.inl (.inr (.inl hp)))
    · exact hPW p (h.pvFrom p hp)
    · rcases Disp.W_since h.started hp with hp | hp | ⟨i, hi, hin⟩
      · exact .inl (.inl (.inr (.inr (.inl hp))))
      · exact .inl (.inl (.inr (.inr (.inr (.inl hp)))))
      · exact hPW p (h.linesFrom i hi p hin)
    · obtain ⟨b, hb, hin⟩ := hp
      exact hPW p ((h.blocks b (hF b hb)).2 p hin)
  -- The fixed shared bytes are the same; a new line's byte is one the call handed out.
  have hfix : ∀ q, c.X.Fixed d'.dmem q ↔ c.X.Fixed d.dmem q :=
    Disp.fixed_congr fun hT q hq ↦ harr hT q hq
  have hsh' : ∀ q, c.X.Shared lines' d'.dmem q → c.X.Shared lines d.dmem q ∨
      Gv σc c.X lines (hT c pv) F d q := fun q hq ↦ by
    rcases Disp.shared_iff.mp hq with hq | ⟨i, hi, hin⟩
    · exact .inl (Disp.shared_iff.mpr (.inl ((hfix q).mp hq)))
    · exact .inr (hlinesG i hi q hin)
  refine ⟨lines', pv', hframe, fun b hb hpos' hpf hnl ↦ ?_, fun b hb ↦ ?_, fun b hb p hp ↦ ?_,
    hdisp, fun i hi p hp ↦ hGv p (hlinesG i hi p hp), fun q hq ↦ ?_, hps,
    fun p hp ↦ hGv p (hpvG p hp), fun hT ↦ started_trans (h.started hT) (.of_eq (harr hT))⟩
  · -- The entry's live blocks: none of their bytes the call may hand out.
    have hnp := he.live_not_prov hb hpos' hpf hnl
    have h0 := inRange_first hpos'
    refine hkeep b (h.keep b hb hpos' hpf hnl) hpos' (fun hm ↦ hnp (h.pvFrom _ ⟨b, hm, h0⟩))
      (fun i hi he' ↦ hnp (h.linesFrom i hi _ (he' ▸ h0))) fun hm ↦
        hnp ((h.blocks b (hF b hm)).2 _ h0)
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨hl, -, hp⟩ := hnb b hb
      exact ⟨hl, fun p hin ↦ hGv p (hp p hin).1⟩
    · obtain ⟨hbm, hbF⟩ := hbl' b hb
      have h0 := inRange_first (hpos b hbm)
      obtain ⟨hsh0, -, hpsb0⟩ := h.blOff b hbm b.1 h0
      refine ⟨hkeep b (h.blocks b hbm).1 (hpos b hbm)
        (fun hm ↦ hpsb0 ⟨b, by simp only [hT, PsHeap.blocks, List.mem_append]; exact .inl (.inl hm),
          h0⟩) (ne_line (hpos b hbm) hsh0) hbF, (h.blocks b hbm).2⟩
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨-, -, -, hs, hps1, hpsb⟩ := (hnb b hb).2.2 p hp
      exact ⟨hs, hps1, hpsb⟩
    · obtain ⟨hsh, hps1, -⟩ := h.blOff b (hbl' b hb).1 p hp
      refine ⟨fun hs ↦ ?_, hps1, fun hin ↦ ?_⟩
      · rcases hsh' p hs with hs | hs
        · exact hsh hs
        · exact hnotGv b hb p hp hs
      · rcases hT_swap (pv := pv) hin with hin | hin
        · exact hnotGv b hb p hp (hpvG p hin)
        · exact (h.blOff b (hbl' b hb).1 p hp).2.2 hin
  · rcases hq with hq | hq | hq
    · intro hs
      rcases hsh' q hs with hs | hs
      · exact h.stackX q (.inl hq) hs
      · exact he.prov_off (hGv q hs) hq
    · exact hpsX q (.inl hq)
    · exact hpsX q (.inr hq)

end

end ProverX64V3Clmul.KeccakGkr.Prove

