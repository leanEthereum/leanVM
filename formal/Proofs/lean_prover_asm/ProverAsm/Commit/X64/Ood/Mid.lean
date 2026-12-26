module

public import ProverAsm.Commit.X64.Ood.Sample

/-!
# `ood_sample` between `mle_eval_par`'s return and the store: what the cuts carry

From `mle_eval_par`'s return (`cM`) to the store's join (`cJ`) the fragment writes only the callees' stack and
return slot, the challenge's slot at `480` (and the words up to `520`), the value's at `1344` and the sponge's
state (`wW`). `Mid` is what it carries meanwhile: the runtime along the fragment and since the start as after code
that dispatches, the `ProverState` holding a sponge, its proof and heap as at the start, the challenges in the
point's `Vec` and its block handed out since the start (`Fresh`). `Mid.keep` carries it across writes in `wW`
(`wW_off`: none of them is the runtime's, a GOT slot's, a byte the pool reads, the point's `Vec`, the proof's
`Vec` or its block).
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (ProverStateAt FsAt psSize proofOff)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

@[expose] public section

section
variable [Kraken.Labels]

/-- The value `ood_sample` sends: the multilinear at the challenges of the stack padded with zeros to `2^logN`
words. -/
abbrev valOf (sponge : Sponge) (stack : List K) (m0 : MachineData) : E :=
  mleK (Array.ofFn (n := 2 ^ proveOodLoc.logN m0) fun i ↦ stack.getD i.val 0) (zOf sponge m0).1

/-- The value's limbs in ghosts 20 to 22, byte by byte. -/
def Limbs (x : E) (g : Nat → BitVec 64) : Prop :=
  ∀ t < 8, byteOf (g 20) t = x.toBytes.getD t 0 ∧ byteOf (g 21) t = x.toBytes.getD (8 + t) 0 ∧
    byteOf (g 22) t = x.toBytes.getD (16 + t) 0

/-- **What the fragment carries from `mle_eval_par`'s return to the store**, the `ProverState`'s sponge `s`: the
runtime at some `σ` along the fragment and since the start as after code that dispatches (the scratches' lines
`lines`), freeing nothing; the `ProverState` holding `s`, its proof and heap as at the start; the round constants
(`RcAt`); the challenges in the
point's `Vec` at `320(%rsp)`, of capacity `zcap` and pointer `zp`, as in a memory `dz` that agrees with `d` on the
`Vec`'s 24 bytes and its block, the block handed out since the start. -/
def Mid (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (sponge : Sponge) (proof : List UInt8) (buf : BitVec 64) (cap0 : Nat) (m0 : MachineData) (s : Sponge)
    (d : MachineData) : Prop :=
  ∃ σ lines p zcap zp, Fragment.RtF rt (rtL σ0 T sc) T sc m0 σ d ∧ DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d ∧
    ProverStateAt σ d.dmem (proveOodLoc.ps m0) s proof [] (heap0 buf cap0 p) ∧
    ProverAsm.Statement.TranscriptTier.RcAt d.dmem ∧
    (∃ dz : DataMem, ProverAsm.Statement.VecEAt (fun _ ↦ True) dz (frameAt m0 320) (zOf sponge m0).1 ∧
      WordAt dz (frameAt m0 320) 8 zcap ∧ WordAt dz (frameAt m0 320 + 8#64) 8 zp ∧
      ∀ q, InRange (frameAt m0 320) 24 q ∨ InRange (BitVec.ofNat 64 zp) (24 * zcap) q → d.dmem.get? q = dz.get? q) ∧
    Fresh S σ0 σ m0 d (BitVec.ofNat 64 zp) (24 * zcap)

/-- **The facts at `cM`**, after `mle_eval_par`: `Mid` at the sponge after the challenges, the value's limbs in
ghosts 20 to 22, the direction flag clear. -/
def PM (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (sponge : Sponge) (proof : List UInt8) (buf : BitVec 64) (cap0 : Nat) (stack : List K) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Mid rt S σ0 T pool wp cell sc sponge proof buf cap0 m0 (zOf sponge m0).2 d ∧
    Limbs (valOf sponge stack m0) g ∧ d.df = false

/-- **The facts at `cD`**, after `duplex`: `Mid` at a sponge with nothing waiting whose `observe` of the value is
the sponge's after the challenges, the limbs, the direction flag clear. -/
def PD (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (sponge : Sponge) (proof : List UInt8) (buf : BitVec 64) (cap0 : Nat) (stack : List K) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ s, Mid rt S σ0 T pool wp cell sc sponge proof buf cap0 m0 s d ∧ s.pending.length = 0 ∧
    ProverAsm.Statement.Transcript.observed s (valOf sponge stack m0) =
      ProverAsm.Statement.Transcript.observed (zOf sponge m0).2 (valOf sponge stack m0) ∧
    Limbs (valOf sponge stack m0) g ∧ d.df = false

/-- **The facts at `cJ`**, the store's join: `Mid` at a sponge with `c < 4` scalars waiting (ghost 23) whose
`observe` of the value is the sponge's after the challenges, the limbs, the direction flag clear. -/
def PJ (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (sponge : Sponge) (proof : List UInt8) (buf : BitVec 64) (cap0 : Nat) (stack : List K) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ s, Mid rt S σ0 T pool wp cell sc sponge proof buf cap0 m0 s d ∧ s.pending.length = (g 23).toNat ∧
    (g 23).toNat < 4 ∧
    ProverAsm.Statement.Transcript.observed s (valOf sponge stack m0) =
      ProverAsm.Statement.Transcript.observed (zOf sponge m0).2 (valOf sponge stack m0) ∧
    Limbs (valOf sponge stack m0) g ∧ d.df = false

/-- The frame's slots the fragment writes from `mle_eval_par`'s return to the store: the challenge's (`480`, and
the words up to `520`), the value's (`1344`), the sponge's state (the `ProverState`'s first `240` bytes). -/
abbrev midSlots (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(frameAt m0 480, 40), (frameAt m0 1344, 24), (proveOodLoc.ps m0, 240)]

/-- **What the fragment writes** from `mle_eval_par`'s return to the store: the start's stack and return address
(the callees' stacks and return slot), and `midSlots`. -/
def MidW (S : Nat) (m0 : MachineData) (q : BitVec 64) : Prop := scratchRet m0 S q ∨ InRegions (midSlots m0) q

variable {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {sponge : Sponge} {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat} {stack : List K} {m0 : MachineData}

/-- **A byte the fragment writes from `mle_eval_par`'s return to the store** (`MidW`) is data memory at the start,
none of the runtime's then, of its GOT slots or of the bytes the pool reads, and is no byte of the point's `Vec`,
of the proof's `Vec` and the openings' (from `240` in the `ProverState`) or of `OodPre`'s other regions (the proof's
block, the stack, the claim, the read-only data). -/
theorem midW_off (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hS8 : 8 ≤ S) {q : BitVec 64} (hq : MidW S m0 q) :
    (m0.dmem.get? q).isSome ∧ ¬ σ0.own q ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i) ∧
      ¬ PoolReads pool wp T cell sc.tbs sc.off m0.dmem q ∧ ¬ InRange (frameAt m0 320) 24 q ∧
      ¬ InRange (proveOodLoc.ps m0 + BitVec.ofNat 64 proofOff) (psSize - proofOff) q ∧
      ∀ r ∈ restRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel), ¬ InRange r.1 r.2 q := by
  obtain ⟨-, -, hF, hRt, hready, -, -, -, -, -, -, ⟨cap, hcap, -⟩, hcap0, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, hapF, hsp, -, -⟩ := id h
  have hreg := ood_regs h
  have hcc : cap = cap0 :=
    (Bus.X64.wordAt_of_usizeAt hcap).2.symm.trans (Bus.X64.wordAt_of_usizeAt hcap0).2
  subst hcc
  have hstk : StackOk m0 S := hRt.1
  have h8 := hF.1
  have hnwF : NoWrap (rspOf m0) 2888 := hF.2.1
  have hl := (rspOf m0).isLt
  have hsub := Fragment.sub_toNat hstk.1
  have hS0 := hstk.1
  have hfa : ∀ o, o < 2888 → (frameAt m0 o).toNat = (rspOf m0).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by unfold NoWrap at hnwF; omega)
  have hrestM : ∀ r ∈ restRegions m0 buf cap stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel), r ∈ argRegions m0 buf cap stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) := fun r hr => by
    rw [argRegions_eq]
    exact List.mem_cons_of_mem _ hr
  -- the pool's reads are off the stack, the return address, the arguments and the frame's slots
  have hrdOff := fun q (hq : PoolReads pool wp T cell sc.tbs sc.off m0.dmem q) =>
    Fragment.poolReads_off (rs := argRegions m0 buf cap stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) ++ proveOodLoc.frame m0) hF hready hsp hq
  have h320 : ¬ InRange (frameAt m0 320) 24 q ∧
      ¬ InRange (proveOodLoc.ps m0 + BitVec.ofNat 64 proofOff) (psSize - proofOff) q := by
    have hps : proveOodLoc.ps m0 + BitVec.ofNat 64 proofOff = frameAt m0 1200 := by
      show off (rspOf m0) 960 + BitVec.ofNat 64 240 = off (rspOf m0) 1200
      exact off_add _ _ _
    rw [hps]
    refine ⟨fun hin => ?_, fun hin => ?_⟩
    · rw [inRange_iff (by rw [hfa 320 (by decide)]; unfold NoWrap at hnwF; omega), hfa 320 (by decide)] at hin
      rcases hq with hq | ⟨r, hr, hq⟩
      · unfold scratchRet at hq
        rw [inRange_iff (by rw [hsub]; have := hstk.2.1; omega), hsub] at hq
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · rw [inRange_iff (by rw [hfa 480 (by decide)]; unfold NoWrap at hnwF; omega), hfa 480 (by decide)] at hq
          omega
        · rw [inRange_iff (by rw [hfa 1344 (by decide)]; unfold NoWrap at hnwF; omega),
            hfa 1344 (by decide)] at hq
          omega
        · change InRange (frameAt m0 960) 240 q at hq
          rw [inRange_iff (by rw [hfa 960 (by decide)]; unfold NoWrap at hnwF; omega), hfa 960 (by decide)] at hq
          omega
    · rw [inRange_iff (by rw [hfa 1200 (by decide)]; unfold NoWrap at hnwF; simp only [psSize, proofOff]; omega),
        hfa 1200 (by decide)] at hin
      simp only [psSize, proofOff] at hin
      rcases hq with hq | ⟨r, hr, hq⟩
      · unfold scratchRet at hq
        rw [inRange_iff (by rw [hsub]; have := hstk.2.1; omega), hsub] at hq
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · rw [inRange_iff (by rw [hfa 480 (by decide)]; unfold NoWrap at hnwF; omega), hfa 480 (by decide)] at hq
          omega
        · rw [inRange_iff (by rw [hfa 1344 (by decide)]; unfold NoWrap at hnwF; omega),
            hfa 1344 (by decide)] at hq
          omega
        · change InRange (frameAt m0 960) 240 q at hq
          rw [inRange_iff (by rw [hfa 960 (by decide)]; unfold NoWrap at hnwF; omega), hfa 960 (by decide)] at hq
          omega
  rcases hq with hq | hq
  · -- the start's stack and return address
    refine ⟨?_, hRt.2.2.2.1 q hq, fun l hl i hi he => hRt.2.2.2.2.2 l hl i hi (he ▸ hq),
      fun hr => (hrdOff q hr).2.1 hq, h320.1, h320.2, fun r hr hb => ?_⟩
    · unfold scratchRet at hq
      obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (by unfold NoWrap; rw [hsub]; have := hstk.2.1; omega) hq
      exact hstk.2.2 i hi
    · have hoff := (hreg _ (hrestM r hr)).1
      unfold scratchRet at hq
      exact Fragment.not_apart hoff.1 (by unfold NoWrap; rw [hsub]; have := hstk.2.1; omega) hb hq hoff.2
  · -- a frame slot
    have hfr : Fragment.InFrag m0 proveOodLoc.frameBytes q := by
      obtain ⟨r, hr, hin⟩ := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hF.inFrag_slot (o := 480) (n := 40) (by decide) hin
      · exact hF.inFrag_slot (o := 1344) (n := 24) (by decide) hin
      · exact hF.inFrag_slot (o := 960) (n := 240) (by decide) hin
    have hinR : InRegions (argRegions m0 buf cap stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) ++ proveOodLoc.frame m0) q := by
      obtain ⟨r, hr, hin⟩ := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), hin⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
          hin⟩
      · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)),
          ProverAsm.Transcript.X64Tier.InRange.mono hin (show 240 ≤ 288 by decide)⟩
    refine ⟨hF.isSome hstk hS8 hfr, (hF.byte hfr).1, fun l hl i hi he => hF.gotApart l hl i hi (he ▸ hfr),
      fun hr => (hrdOff q hr).2.2 hinR, h320.1, h320.2, fun r hr' hb => ?_⟩
    obtain ⟨r, hr, hin⟩ := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hapF q ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hin⟩ ⟨_, hrestM r hr', hb⟩
    · exact hapF q ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hin⟩
        ⟨_, hrestM r hr', hb⟩
    · have hpsM : (proveOodLoc.ps m0, 288) ∈ argRegions m0 buf cap stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) := by
        rw [argRegions_eq]
        exact List.mem_cons_self
      exact Fragment.not_apart (hreg _ hpsM).1.1 (hreg _ (hrestM r hr')).1.1
        (ProverAsm.Transcript.X64Tier.InRange.mono hin (show 240 ≤ 288 by decide)) hb (ps_apart h hr')

/-- **A byte the fragment writes from `mle_eval_par`'s return to the store is in no worker's scratch.** -/
theorem midW_noScratch (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    {q : BitVec 64} (hq : MidW S m0 q) : ¬ InRegions (sc.regions T) q := by
  have hF := h.2.2.1
  rcases hq with hq | ⟨r, hr, hin⟩
  · exact hF.stackScratch hq
  · have hfr : Fragment.InFrag m0 proveOodLoc.frameBytes q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hF.inFrag_slot (o := 480) (n := 40) (by decide) hin
      · exact hF.inFrag_slot (o := 1344) (n := 24) (by decide) hin
      · exact hF.inFrag_slot (o := 960) (n := 240) (by decide) hin
    exact (hF.byte hfr).2

/-- **Nor is it one the pool's threads may write** (`LateMem`). -/
theorem midW_noLate (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    {q : BitVec 64} (hq : MidW S m0 q) : ¬ (2 ≤ T ∧ LateMem σ0 T sc.tbs q) := fun hl => by
  have hF := h.2.2.1
  obtain ⟨-, hs, -, -, hin'⟩ := pool_facts h (.inr hl)
  rcases hq with hq | ⟨r, hr, hin⟩
  · exact hs hq
  · have hfr : Fragment.InFrag m0 proveOodLoc.frameBytes q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hF.inFrag_slot (o := 480) (n := 40) (by decide) hin
      · exact hF.inFrag_slot (o := 1344) (n := 24) (by decide) hin
      · exact hF.inFrag_slot (o := 960) (n := 240) (by decide) hin
    exact hin' ⟨_, List.mem_append_right _ List.mem_cons_self, hfr⟩

/-- **`Mid` across writes the fragment makes from `mle_eval_par`'s return to the store** (`MidW`), memory kept, the
sponge's state then a state of `s'`. -/
theorem Mid.keep (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hS8 : 8 ≤ S) {s s' : Sponge} {d d' : MachineData}
    (hM : Mid rt S σ0 T pool wp cell sc sponge proof buf cap0 m0 s d)
    (hfs : FsAt d'.dmem (proveOodLoc.ps m0) s') (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W) (hW : ∀ q, W q → MidW S m0 q) :
    Mid rt S σ0 T pool wp cell sc sponge proof buf cap0 m0 s' d' := by
  obtain ⟨σ, lines, p, zcap, zp, hrt, hD, hps, hrc, ⟨dz, hvec, hzc, hzp, hag⟩, hfr⟩ := hM
  have hoff := fun q (hq : W q) => midW_off h hS8 (hW q hq)
  have hno : ∀ q, W q → ¬ σ.own q := fun q hq ho => by
    obtain ⟨hm, hn, -⟩ := hoff q hq
    rcases hrt.2.2.2.1 q ho with (h0 | h0) | h0
    · exact hn h0
    · exact midW_noScratch h (hW q hq) (blocks_regions h0)
    · unfold Unm at h0
      rw [Option.isNone_iff_eq_none.mp h0] at hm
      cases hm
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i) :=
    fun l hl i hi hq => (hoff _ hq).2.2.1 l hl i hi rfl
  have hc63 : cap0 < 2 ^ 63 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨cap, hcap, -, -, -, hc63, -⟩, hcap0, -⟩ := id h
    have hcc : cap = cap0 :=
      (Bus.X64.wordAt_of_usizeAt hcap).2.symm.trans (Bus.X64.wordAt_of_usizeAt hcap0).2
    exact hcc ▸ hc63
  have hzpW : ∀ q, W q → ¬ InRange (BitVec.ofNat 64 zp) (24 * zcap) q := fun q hq hin => by
    obtain ⟨hm, hn, -⟩ := hoff q hq
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hfr.1.2.1 hin
    rcases (hfr.1.2.2 i hi).1 with h0 | h0 | h0
    · exact hn h0
    · rw [Option.isNone_iff_eq_none.mp h0] at hm
      cases hm
    · exact h0
  refine ⟨σ, lines, p, zcap, zp, hrt.frame hk hs fun q hq => ⟨hno q hq, fun l hl i hi he => hgot l hl i hi (he ▸ hq)⟩,
    hD.keep hk hs (fun q hq => ⟨hno q hq, fun hr => (poolReads_back hD hr).elim (hoff q hq).2.2.2.1
      (midW_noLate h (hW q hq))⟩) hgot,
    ProverAsm.Transcript.X64Tier.ProverStateAt.keep_fs hps hfs hk hs
      (fun q hq => ⟨(hoff q hq).2.2.2.2.2.1, fun ⟨b, hb, hin⟩ => by
        rw [mem_heap0_blocks buf hc63 p hb] at hin
        exact (hoff q hq).2.2.2.2.2.2 _ List.mem_cons_self hin⟩) ?_,
    ProverAsm.Transcript.X64Tier.BytesAt.keep hrc hs fun i hi hq => (hoff _ hq).2.2.2.2.2.2 rcR (by simp)
      (ProverAsm.Transcript.X64Tier.inRange_add rcR.1 (n := rcR.2)
        (by rw [show ProverAsm.Statement.Keccak.rcBytes.length = 192 from rfl] at hi; exact hi)),
    ⟨dz, hvec, hzc, hzp, fun q hq => (hs q fun hw => hq.elim ((hoff q hw).2.2.2.2.1) (hzpW q hw)).trans
      (hag q hq)⟩,
    ⟨⟨fun i hi => hk _ (hfr.1.1 i hi), hfr.1.2.1, hfr.1.2.2⟩, hfr.2⟩⟩
  intro b hb
  have hps' := hps
  obtain ⟨-, ⟨-, hbl, -⟩, -, hob, hsl, -⟩ := hps'
  rcases List.mem_append.mp hb with hb | hb
  · rcases List.mem_append.mp hb with hb | hb
    · exact (hbl b hb).1
    · exact (hob b hb).1
  · simp [heap0] at hb

end

end

end ProverAsm.Commit.X64.Ood
