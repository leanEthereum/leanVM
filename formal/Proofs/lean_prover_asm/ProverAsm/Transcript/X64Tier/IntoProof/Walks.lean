module

public import ProverAsm.Transcript.X64Tier.IntoProof.Entry

/-!
# `into_proof`: what a walk keeps

A walk that writes only the frame keeps the heap (`Ctx.heap_frame`) and the openings' blocks
(`Ctx.rd_frame`): the frame is the function's own memory, apart from `ps`, `out` and every block.
`Ctx.frame_writes`: a walk's writes within the frame's first `hi` bytes.
-/

namespace ProverAsm.Transcript.X64Tier.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The frame's bytes. -/
def Frame (m0 : MachineData) (p : BitVec 64) : Prop := InRange (rspOf m0 - BitVec.ofNat 64 80) 88 p

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {sponge : Sponge}
  {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
  (hc : Ctx rt S σ0 sponge proof O h m0)

include hc

theorem Ctx.frame_ours {p : BitVec 64} (hp : Frame m0 p) : Ours S m0 p := by
  obtain ⟨f1, f2, f3⟩ := hc.frame_toNat
  have hnw : NoWrap (rspOf m0 - BitVec.ofNat 64 80) 88 := by unfold NoWrap; rw [f1]; omega
  unfold Frame at hp
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hp
  have := hc.ours_frame (i := p.toNat - (rspOf m0 - BitVec.ofNat 64 80).toNat) (by omega)
  rwa [show rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64
    (p.toNat - (rspOf m0 - BitVec.ofNat 64 80).toNat) = p by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this

/-- The frame is apart from `ps`'s and `out`'s bytes. -/
theorem Ctx.frame_not_ps {p : BitVec 64} (hp : Frame m0 p) :
    ¬InRange (reg m0 .rsi) psSize p ∧ ¬InRange (reg m0 .rdi) vecSize p := by
  obtain ⟨f1, f2, f3⟩ := hc.frame_toNat
  obtain ⟨p1, p2, -⟩ := hc.frame_aparts
  have hnw : NoWrap (rspOf m0 - BitVec.ofNat 64 80) 88 := by unfold NoWrap; rw [f1]; omega
  exact ⟨fun h2 => apart_not_both hnw hc.psNw p1 hp h2, fun h2 => apart_not_both hnw hc.outNw p2 hp h2⟩

/-- **A walk that writes only the frame keeps the heap**, for a `Vec` in `ps` or `out`. -/
theorem Ctx.heap_frame {freed : List Region} (hf : ∀ r ∈ freed, r ∈ h.blocks) {d d' : DataMem}
    {a : BitVec 64} {bytes : List UInt8} {σ' : RtState} {hp : VecHdr}
    (hH : HeapAt rt σ0 h m0 freed d a bytes σ' hp)
    (ha : ∀ p, InRange a 24 p → InRange (reg m0 .rsi) psSize p ∨ InRange (reg m0 .rdi) vecSize p)
    (hs : SameOutside d d' (Frame m0)) (hk : Kept d d') :
    HeapAt rt σ0 h m0 freed d' a bytes σ' hp :=
  hH.transport hk (fun p hp' => hs p fun hfr => by
    have ho := hc.frame_ours hfr
    rcases hp' with h1 | h1 | h1
    · exact hc.ours_not_src hf ho (hH.own p h1)
    · rcases ha p h1 with h2 | h2
      · exact (hc.frame_not_ps hfr).1 h2
      · exact (hc.frame_not_ps hfr).2 h2
    · exact hH.not_block (hc.ours_not_src (by simp) ho) h1)
    fun l hl i hi => hs _ fun hfr => hc.got_not_ours hl hi (hc.frame_ours hfr)

/-- A walk that writes only the frame keeps the openings' blocks. -/
theorem Ctx.rd_frame {d d' : MachineData} (hr : Rd h m0 d) (hs : SameOutside d.dmem d'.dmem (Frame m0)) :
    Rd h m0 d' := fun p hp => (hs p fun hfr => hc.ours_not_blocks (hc.frame_ours hfr) (by
  obtain ⟨r, hr', h1⟩ := hp
  exact ⟨r, by simp only [PsHeap.blocks, List.mem_append] at hr' ⊢; tauto, h1⟩)).trans (hr p hp)

theorem Ctx.rdA_frame {d d' : MachineData} (hr : RdA h m0 d) (hs : SameOutside d.dmem d'.dmem (Frame m0)) :
    RdA h m0 d' := fun p hp => (hs p fun hfr => hc.ours_not_blocks (hc.frame_ours hfr) (by
  obtain ⟨r, hr', h1⟩ := hp
  exact ⟨r, by simp only [PsHeap.blocks, List.mem_append]; tauto, h1⟩)).trans (hr p hp)

/-- **A walk's writes within the frame.** -/
theorem Ctx.frame_writes {k : Nat} {c : Cut2} (hrs : c.rs.take 1 = [(17, 88)]) {g : Nat → BitVec 64}
    (hg : g 17 = rspOf m0 - BitVec.ofNat 64 80) {d : MachineData} {lo hi : Nat} (hhi : hi ≤ 88)
    {a : BitVec 64} (h : InLim (c.envAt k g d) [(0, lo, hi)] a) : Frame m0 a := by
  obtain ⟨f1, f2, f3⟩ := hc.frame_toNat
  have hb : (c.envAt k g d).regions[0]? = some (g 17, 88) := by
    show (c.regions g)[0]? = _
    rw [Cut.regions_get]
    have : c.rs[0]? = some (17, 88) := by
      have := congrArg (·[0]?) hrs
      simpa using this
    rw [this]
    rfl
  have := inLim_single hb (by unfold NoWrap; rw [hg, f1]; omega) h
  unfold Frame
  rw [← hg]
  rw [inRange_iff (by rw [hg, f1]; omega)] at this ⊢
  omega

end

end

end ProverAsm.Transcript.X64Tier.IntoProof
