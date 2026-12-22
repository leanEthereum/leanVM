module

public import NativeRustcVmX64.KeccakGkr.Common
public import NativeRustcVmX64.Sumcheck.Ctx
public import NativeRustcVm.Arrays.ReadLemmas

/-! # The combined Keccak opening's frame and scratch regions (x86-64) -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model LeanVM.Protocol.Verifier
open NativeRustcVm (Region InAny)
open NativeRustcVm.KeccakGkr (claimBytes weightsBytes weightsOff eqOff rowsOff wordEqOff outBytes)

@[expose] public section

abbrev F : Nat := 448
abbrev N : Nat := keccakOpenStack
abbrev slots : Slots := [(440, .rbp), (432, .r15), (424, .r14), (416, .r13), (408, .r12), (400, .rbx)]
abbrev fbA (m0 : MachineData) : BitVec 64 := stackBelow m0 F
abbrev tA (m0 : MachineData) : BitVec 64 := reg m0 .rdi
abbrev oA (m0 : MachineData) : BitVec 64 := openOut m0
abbrev slotsA (m0 : MachineData) : BitVec 64 := off (openScratch m0) eqOff
abbrev inputsA (m0 : MachineData) : BitVec 64 := off (openScratch m0) rowsOff
abbrev committedA (m0 : MachineData) : BitVec 64 := off (openScratch m0) (rowsOff + 1536)
abbrev inputWeightsA (m0 : MachineData) : BitVec 64 := off (openScratch m0) (wordEqOff + 24 * keccakInputBase)

/-- The non-stack, immutable regions appearing in `KeccakOpenPre`. -/
abbrev reads [Kraken.Labels] (a : Region) (inst : Array EW) (m0 : MachineData) : List Region :=
  [a, ewsRegion (reg m0 .rsi) inst.size, ⟨reg m0 .rcx, claimBytes⟩, ⟨reg m0 .r8, claimBytes⟩,
    ewsRegion (reg m0 .r9) 1, ewsRegion (stackArg m0 0) 1,
    ⟨openScratch m0, weightsBytes⟩, ⟨off (openScratch m0) weightsOff, weightsBytes⟩,
    ewsRegion (inputWeightsA m0) keccakInputWords, rcRegion, inputWindowsRegion, argsRegion m0 3]

abbrev Out (m0 : MachineData) : BitVec 64 → Prop :=
  InAny (⟨stackBelow m0 N, N⟩ :: openWrites m0)

/-- A fixed slot, numbered by its displacement in the assembly from body RSP. -/
abbrev frameWord (m0 d : MachineData) (o : Nat) (x : BitVec 64) : Prop :=
  NativeRustcVm.WordAt d.dmem (off (fbA m0) (o + 8)) (UInt64.ofBitVec x)

structure BodyAt (m0 : MachineData) (o : Nat) (d : MachineData) : Prop where
  fr : Frame m0 F slots o d
  same : Writes m0 d N (openWrites m0)

abbrev Body (m0 d : MachineData) := BodyAt m0 8 d

/-- Values read or sampled before the opening's two rows are built. -/
structure OpenData where
  gamma : EW
  pt : Array EW
  sl : Array EW
  value : EW
  state : TState

/-- At `b7`, after the transcript has supplied the point and slices. -/
structure RowsInput (a : Region) (inst : Array EW) (x : OpenData) (m0 d : MachineData) : Prop where
  body : Body m0 d
  ts : TStateAt d.dmem (tA m0) a x.state
  out : NativeRustcVm.KeccakGkr.KeccakOutAt d.dmem (oA m0) x.pt x.sl
  ptSize : x.pt.size = inst.size + qkeccakSlotBits
  r14 : reg d .r14 = BitVec.ofNat 64 inst.size
  r15 : reg d .r15 = oA m0
  r12 : reg d .r12 = off (oA m0) 872
  rbp : reg d .rbp = x.value.c1.toBitVec
  rbx : reg d .rbx = x.value.c2.toBitVec
  value0 : frameWord m0 d 232 x.value.c0.toBitVec
  firstPtr : frameWord m0 d 8 (reg m0 .rcx)
  ptPtr : frameWord m0 d 224 (off (oA m0) 8)
  gamma : NativeRustcVm.EWAt d.dmem (off (fbA m0) 256) x.gamma
  claimPtr : frameWord m0 d 128 (reg m0 .r8)
  instSize : frameWord m0 d 136 (BitVec.ofNat 64 inst.size)
  instPtr : frameWord m0 d 240 (reg m0 .rsi)

abbrev OpenData.slotWeights (x : OpenData) (inst : Array EW) : Array EW :=
  eqKernel (x.pt.extract inst.size x.pt.size)

abbrev OpenData.inputsRow (x : OpenData) (inst : Array EW) (claim : KeccakClaimW) : Array EW :=
  NativeVm.Model.keccakSlotRow inst.size claim 0 keccakSegments (x.slotWeights inst)

abbrev OpenData.committedRow (x : OpenData) (inst : Array EW) (first : KeccakClaimW) : Array EW :=
  NativeVm.Model.keccakSlotRow inst.size first 1 (keccakSegments - 1) (x.slotWeights inst)

abbrev OpenData.windowed (x : OpenData) (inst : Array EW) (first : KeccakClaimW)
    (inputWeights : Array EW) : Array EW :=
  NativeRustcVm.KeccakGkr.addInputWindows x.gamma inputWeights (x.slotWeights inst) (x.committedRow inst first)

abbrev OpenData.check (x : OpenData) (inst : Array EW) (first claim : KeccakClaimW)
    (inputWeights : Array EW) : EW :=
  let step := x.pt.extract 0 inst.size
  let onInputs := multilinearEval claim.mu (step.extract 0 4) *
    eqEval (claim.point.extract 0 (inst.size - 4)) (step.extract 4 step.size)
  let onInstance := eqEval inst step
  onInputs * dot (x.inputsRow inst claim) x.sl + onInstance * x.gamma * dot (x.windowed inst first inputWeights) x.sl

/-- The transcript, output and frame slots live from the window loop to the final check. -/
structure Ready (a : Region) (inst : Array EW) (claim : KeccakClaimW) (x : OpenData)
    (m0 d : MachineData) : Prop where
  body : Body m0 d
  ts : TStateAt d.dmem (tA m0) a x.state
  out : NativeRustcVm.KeccakGkr.KeccakOutAt d.dmem (oA m0) x.pt x.sl
  ptSize : x.pt.size = inst.size + qkeccakSlotBits
  inputs : NativeRustcVm.EWsAt d.dmem (inputsA m0) (x.inputsRow inst claim).toList
  ptPtr : frameWord m0 d 224 (off (oA m0) 8)
  committedPtr : frameWord m0 d 48 (committedA m0)
  packSize : frameWord m0 d 96 (BitVec.ofNat 64 (inst.size - 4))
  claimPoint : frameWord m0 d 88 (off (reg m0 .r8) 424)
  gamma : NativeRustcVm.EWAt d.dmem (off (fbA m0) 256) x.gamma
  claimPtr : frameWord m0 d 128 (reg m0 .r8)
  inputsPtr : frameWord m0 d 168 (inputsA m0)
  slicesPtr : frameWord m0 d 216 (off (oA m0) 872)
  instSize : frameWord m0 d 136 (BitVec.ofNat 64 inst.size)
  instPtr : frameWord m0 d 240 (reg m0 .rsi)
  value2 : frameWord m0 d 176 x.value.c2.toBitVec

/-- At the first turn of the outer window loop (`b18`). -/
structure WindowInput [Kraken.Labels] (a : Region) (inst : Array EW) (first claim : KeccakClaimW)
    (x : OpenData) (m0 d : MachineData) : Prop where
  ready : Ready a inst claim x m0 d
  slotsAt : NativeRustcVm.EWsAt d.dmem (slotsA m0) (x.slotWeights inst).toList
  committed : NativeRustcVm.EWsAt d.dmem (committedA m0) (x.committedRow inst first).toList
  slotsPtr : frameWord m0 d 104 (slotsA m0)
  packPtr : frameWord m0 d 112 (off (oA m0) 104)
  inputWeightsPtr : frameWord m0 d 184 (inputWeightsA m0)
  value0 : frameWord m0 d 232 x.value.c0.toBitVec
  value1 : frameWord m0 d 192 x.value.c1.toBitVec
  rax : reg d .rax = 0#64
  r14 : reg d .r14 = inputWeightsA m0
  r12 : reg d .r12 = slotsA m0

/-- At the first block of the final arithmetic check (`b37`). -/
structure CheckInput (a : Region) (inst : Array EW) (first claim : KeccakClaimW)
    (inputWeights : Array EW) (x : OpenData) (m0 d : MachineData) : Prop where
  ready : Ready a inst claim x m0 d
  committed : NativeRustcVm.EWsAt d.dmem (committedA m0) (x.windowed inst first inputWeights).toList
  r15 : reg d .r15 = off (oA m0) 104
  rbp : reg d .rbp = x.value.c0.toBitVec
  r13 : reg d .r13 = x.value.c1.toBitVec

/-- The logical parameters and memory facts of an opening. -/
structure PreOk [Kraken.Labels] (a : Region) (s : TState) (inst : Array EW) (first claim : KeccakClaimW)
    (inputWeights : Array EW) (m0 : MachineData) : Prop where
  stack : StackOk m0 N
  args : ArgsOk m0 3
  rc : RcAt m0 N
  windows : InputWindowsAt m0
  ts : TStateAt m0.dmem (tA m0) a s
  instCount : inst.size = (reg m0 .rdx).toNat
  instMin : 4 ≤ inst.size
  instMax : inst.size ≤ 30
  instAt : NativeRustcVm.EWsAt m0.dmem (reg m0 .rsi) inst.toList
  firstAt : NativeRustcVm.KeccakGkr.ClaimAt m0.dmem (reg m0 .rcx) first
  claimAt : NativeRustcVm.KeccakGkr.ClaimAt m0.dmem (reg m0 .r8) claim
  firstSize : first.point.size = inst.size - 4 + 1
  claimSize : claim.point.size = inst.size - 4 + 1
  firstWeights : NativeRustcVm.KeccakGkr.WeightsAt m0.dmem (openScratch m0) first
  claimWeights : NativeRustcVm.KeccakGkr.WeightsAt m0.dmem (off (openScratch m0) weightsOff) claim
  inputSize : inputWeights.size = keccakInputWords
  inputAt : NativeRustcVm.EWsAt m0.dmem (inputWeightsA m0) inputWeights.toList
  areas : Areas m0 N (openWrites m0) (reads a inst m0)
  got : GotAt m0 N ((openWrites m0 ++ reads a inst m0).map fun r ↦ (r.addr, r.size)) ["memcpy"]

end

public section

variable [Kraken.Labels] {a : Region} {s : TState} {inst inputWeights : Array EW} {first claim : KeccakClaimW}
  {m0 d d' : MachineData}

abbrev preOk (h : KeccakOpenPre a s inst first claim inputWeights m0) :
    PreOk a s inst first claim inputWeights m0 := by
  obtain ⟨hs, ha, hr, hw, ht, hc, hmin, hmax, hi, hf, hq, hfs, hqs, hfw, hqw, his, hiw, har, hg⟩ := h
  exact ⟨hs, ha, hr, hw, ht, hc, hmin, hmax, hi, hf, hq, hfs, hqs, hfw, hqw, his, hiw, har, hg⟩

omit [Kraken.Labels] in
public theorem slots_le : ∀ p ∈ slots, 400 ≤ p.1 ∧ p.1 + 8 ≤ F := by decide

omit [Kraken.Labels] in
public theorem slots_le' : ∀ p ∈ slots, p.1 + 8 ≤ F := fun p hp ↦ (slots_le p hp).2

omit [Kraken.Labels] in
public theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by decide

omit [Kraken.Labels] in
public theorem frame_inside (h : StackOk m0 N) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (fbA m0) F q) : Out m0 q :=
  ⟨_, .head _, inRange_frame_stack h.2.1 h.1 (by decide) hq⟩

public theorem read_kept (h : PreOk a s inst first claim inputWeights m0)
    (hs : Writes m0 d N (openWrites m0)) {r : Region} (hr : r ∈ reads a inst m0)
    {q : BitVec 64} (hq : r.Holds q) : d.dmem.get? q = m0.dmem.get? q := by
  have hn := (Areas.ok h.areas (List.mem_append_right _ hr)).2
  refine hs q fun ⟨w, hw, hwq⟩ ↦ ?_
  rcases List.mem_cons.mp hw with rfl | hw
  · exact not_inRange_of_apart (Areas.stack_read h.areas hr) (noWrap_stackBelow h.stack) hn
      (inRange_mono hwq (Nat.le_add_right N 8)) hq
  · exact not_inRange_of_apart (Areas.apart_read h.areas hw hr)
      (Areas.ok h.areas (List.mem_append_left _ hw)).2 hn hwq hq

omit [Kraken.Labels] in
public theorem written_frame {rest : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hwf : (frameEnv m0 d F rest vs ret).WF)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ F) {q : BitVec 64}
    (hq : Written (frameEnv m0 d F rest vs ret) S q) : NativeRustcVm.InRange (fbA m0) F q := by
  obtain ⟨w, hm, b, sz, hb, hlo, hhi⟩ := hq
  obtain ⟨hr, hle⟩ := hw w hm
  rw [hr] at hb
  cases hb
  have hn : NativeRustcVm.NoWrap (fbA m0) (F + 8) := hwf.noWrap 0 (fbA m0) (F + 8) rfl
  rw [inRange_iff' (hn.mono (Nat.le_add_right F 8))]
  change (stackBelow m0 F).toNat ≤ q.toNat ∧ q.toNat < (stackBelow m0 F).toNat + F
  omega

public theorem BodyAt.block {o o' : Nat} (_hs : StackOk m0 N) (hb : BodyAt m0 o d)
    {rest : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (frameEnv m0 d F rest vs ret).WF) (hm : Match (frameEnv m0 d F rest vs ret) S d')
    (hmid : MidOk F o' slots S = true)
    (hW : ∀ q, Written (frameEnv m0 d F rest vs ret) S q → Out m0 q) : BodyAt m0 o' d' :=
  ⟨hb.fr.of_block hwf hm hmid slots_le', fun q hq ↦
    (hm.get?_mem0 hwf (fun hw ↦ hq (hW q hw))).trans (hb.same q hq)⟩

public theorem BodyAt.frameBlock {o o' : Nat} (hs : StackOk m0 N) (hb : BodyAt m0 o d)
    {rest : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (frameEnv m0 d F rest vs ret).WF) (hm : Match (frameEnv m0 d F rest vs ret) S d')
    (hmid : MidOk F o' slots S = true)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ F) : BodyAt m0 o' d' :=
  hb.block hs hwf hm hmid fun _ hq ↦ frame_inside hs (written_frame hwf hw hq)

omit [Kraken.Labels] in
public theorem frame_only_wf (hs : StackOk m0 N) (hk : Kept m0.dmem d.dmem)
    {vs : Nat → BitVec 64} {ret : BitVec 64} : (frameEnv m0 d F [] vs ret).WF :=
  frame_wf ⟨Mapped.keeps (frame_mapped hs (by decide)) hk, frame_noWrap hs (by decide)⟩
    (by simp) (List.pairwise_singleton _ _)

omit [Kraken.Labels] in
public theorem BodyAt.callStack (hs : StackOk m0 N) (hb : BodyAt m0 0 d) {S : Nat} (hS : F + S ≤ N) :
    StackOk d S := by
  apply stackOk_callee hs hb.fr.kept _ hS
  simpa only [off_zero] using hb.fr.sp

omit [Kraken.Labels] in
public theorem BodyAt.call {S : Nat} (hs : StackOk m0 N) (hb : BodyAt m0 0 d) (hS : F + S ≤ N)
    (hsv : Saved d d') (hsp : rspOf d' = rspOf d + 8#64) {W : BitVec 64 → Prop}
    (hso : NativeRustcVm.SameOutside d.dmem d'.dmem
      (fun q ↦ NativeRustcVm.InRange (stackBelow d S) S q ∨ W q))
    (hW : ∀ q, W q → Out m0 q ∧ ¬ NativeRustcVm.InRange (off (fbA m0) 400) 56 q) : Body m0 d' := by
  have hbase : rspOf d = fbA m0 := by simpa only [off_zero] using hb.fr.sp
  have hstack {q : BitVec 64} (hq : NativeRustcVm.InRange (stackBelow d S) S q) :=
    inRange_callee hbase hs.2.1 hs.1 hS hq
  have hn := frame_noWrap hs (F := F) (by decide)
  have hF : F = 448 := rfl
  have keep : ∀ j, 400 ≤ j → j < F + 8 →
      ¬ (NativeRustcVm.InRange (stackBelow d S) S (off (fbA m0) j) ∨ W (off (fbA m0) j)) := by
    intro j hj hj' h
    have hl : j = 400 + (j - 400) := by omega
    have hno : (fbA m0).toNat + (F + 8) ≤ 2 ^ 64 := hn
    have hm : NativeRustcVm.InRange (off (fbA m0) 400) 56 (off (fbA m0) j) := by
      rw [hl, ← off_off]
      apply inRange_off_self (by omega)
      have hn' := toNat_off (b := fbA m0) (j := 400) (by omega : (fbA m0).toNat + 400 < 2 ^ 64)
      omega
    exact h.elim (fun h ↦ (hstack h).2 (inRange_off_self hj' (by omega))) (fun h ↦ (hW _ h).2 hm)
  refine ⟨hb.fr.call_slots hsv hsp hso (fun p hp i hi ↦ ?_) (fun j hj ↦ ?_), fun q hq ↦ ?_⟩
  · have := slots_le p hp
    exact keep (p.1 + i) (by omega) (by omega)
  · exact keep (F + j) (by omega) (by omega)
  · exact (hso q (fun h ↦ h.elim (fun h ↦ hq ⟨_, .head _, (hstack h).1⟩)
      (fun h ↦ hq (hW q h).1))).trans (hb.same q hq)

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
