module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.BatchWords
public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.RunLayers.Basis
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalar.Names
public import Bridge.NativeRustcVmArm.Code.Vm.FirstClaim.Names
public import NativeRustcVmArm.Tables.Frame

/-! Model and framing facts for the commitment prefix of `verify_keccak`. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVm.Transcript NativeRustcVm.Layout NativeVm.Model
open LeanVM.Protocol.Verifier (keccakSegmentBits keccakOutputWords keccakInputWords keccakInputBase)
open NativeRustcVm (Region InAny EWsAt EWAt Apart NoWrap)
open NativeRustcVm.KeccakGkr (scratchBytes wordEqOff)

@[expose] public section

abbrev owAddr (m0 : MachineData) := wordEqA m0

def CommitRun (s : TState) (inst values : Array EW) (m0 : MachineData) (sj : TState)
    (first : KeccakClaimW) (inputWeights : Array EW) (inputValue committed : EW) : Prop :=
  (verifyKeccakWords m0.regs.X1.toNat inst values).run s =
    (layersFrom inst.size 0 first >>= fun claim =>
      keccakOpen inst.size inst first claim committed (inputWeights, inputValue)).run sj

structure CommitRows (m0 m : MachineData) (ow iw : Array EW) : Prop where
  outputsAt : EWsAt m.dmem (owAddr m0) ow.toList
  outputSize : ow.size = keccakOutputWords
  inputsAt : EWsAt m.dmem (iwAddr m0) iw.toList
  inputSize : iw.size = keccakInputWords

structure AfterDots (a : Region) (s : TState) (inst values : Array EW) (m0 m : MachineData)
    (sj : TState) (ow iw : Array EW) (outValue inputValue : EW) : Prop where
  body : Body m0 m
  regs : BatchRegs m0 m
  x26 : m.regs.X26.toNat = wordEqOff
  ts : TStateAt m.dmem (tA m0) a sj
  rows : CommitRows m0 m ow iw
  outAt : EWAt m.dmem (loc m0 176) outValue
  inputAt : EWAt m.dmem (loc m0 200) inputValue
  run : (verifyKeccakWords m0.regs.X1.toNat inst values).run s =
    (verifyKeccak inst.size inst (keccakOutputWeights ow, outValue) (iw, inputValue)).run sj

end

public section

variable {m0 m m' : MachineData} {a : Region} {s : TState} {inst values : Array EW}

/-- A local lies in the entire `verify_keccak` stack. -/
theorem local_in (hs : StackOk m0 verifyKeccakStack) {o n : Nat} (h : o + n ≤ 3792)
    {q : BitVec 64} (hq : InRange (loc m0 o) n q) : InRange (base m0 verifyKeccakStack) verifyKeccakStack q :=
  frame_in hs (NativeRustcVm.InRange.of_sub hq (base_noWrap (frame_le.trans hs.2.1)) h)

/-- Changes below a call's SP are inside `verify_keccak`'s stack. -/
theorem callee_in (hs : StackOk m0 verifyKeccakStack) (hb : Body m0 m) {N : Nat}
    (hN : 3792 + N ≤ verifyKeccakStack) {q : BitVec 64} (hq : InRange (stackBelow m N) N q) :
    InRange (base m0 verifyKeccakStack) verifyKeccakStack q := by
  have hn := hN.trans hs.2.1
  rw [stackBelow_eq hb.sp hn, NativeRustcVmArm.inRange_iff,
    NativeRustcVm.inRange_iff (NativeRustcVm.NoWrap.mono (base_noWrap hn) (by omega)), base_toNat hn] at hq
  rw [Sym.inRange_iff (base_noWrap hs.2.1), base_toNat hs.2.1]
  omega

/-- A block's writes inhabit one contiguous local. -/
theorem block_localSame [Kraken.Labels] (hs : StackOk m0 verifyKeccakStack)
    {S : SState} (hm : Match (bodyEnv m0 m) S m') (hwf : (bodyEnv m0 m).WF) {o n : Nat}
    (hn : o + n ≤ 3792) (hw : ∀ w ∈ S.mem, w.r = 0 ∧ o ≤ w.off ∧ w.off + w.n ≤ o + n) :
    SameOutside m.dmem m'.dmem (InRange (loc m0 o) n) := by
  intro p hp
  refine hm.get?_mem0 hwf fun ⟨w, hw', z, sz, hz, hlo, hhi⟩ => hp ?_
  obtain ⟨hr, h₁, h₂⟩ := hw w hw'
  rw [hr] at hz
  cases hz
  have hl := frame_le.trans hs.2.1
  rw [base_toNat hl] at hlo hhi
  rw [NativeRustcVmArm.inRange_iff, NativeRustcVm.inRange_iff (NativeRustcVm.NoWrap.sub (base_noWrap hl) hn),
    loc_toNat hs (by omega)]
  omega

/-- Local bytes survive a callee writing another local and/or an external output. -/
theorem local_bytes_keep [Kraken.Labels] (hp : VerifyKeccakPre a s inst values m0) (hb : Body m0 m)
    {r o n N : Nat} {bs : List UInt8} (hr : r + bs.length ≤ 3792) (ho : o + n ≤ 3792)
    (hN : 3792 + N ≤ verifyKeccakStack) (hap : r + bs.length ≤ o ∨ o + n ≤ r)
    (hx : NativeRustcVm.BytesAt m.dmem (loc m0 r) bs) {R : BitVec 64 → Prop}
    (hm : SameOutside m.dmem m'.dmem R) (hR : ∀ q, R q → InRange (loc m0 o) n q ∨
      InRange (stackBelow m N) N q ∨ InAny (outputs m0) q) :
    NativeRustcVm.BytesAt m'.dmem (loc m0 r) bs := by
  have hs := hp.1
  have hn := base_noWrap (frame_le.trans hs.2.1)
  have hnr := NativeRustcVm.NoWrap.sub hn hr
  have hno := NativeRustcVm.NoWrap.sub hn ho
  refine NativeRustcVm.BytesAt.of_sameOutside hx hm fun i hi hq ↦ ?_
  have hq' := NativeRustcVm.inRange_add (a := loc m0 r) hi
    (show bs.length ≤ 2 ^ 64 from by omega)
  rcases hR _ hq with hq | hq | hq
  · rw [NativeRustcVmArm.inRange_iff, NativeRustcVm.inRange_iff hno, loc_toNat hs (by omega)] at hq
    rw [NativeRustcVm.inRange_iff hnr, loc_toNat hs (by omega)] at hq'
    omega
  · exact NativeRustcVm.Apart.not_inRange (loc_offStack hs hb (by omega) hN) hnr
      (base_noWrap (body_stack hs hb hN).2.1) hq' hq
  · exact body_outside hs (mainAreas hp) hq (NativeRustcVm.InRange.of_sub hq' hn hr)

/-- The extension-word case of `local_bytes_keep`. -/
theorem local_ew_keep [Kraken.Labels] (hp : VerifyKeccakPre a s inst values m0) (hb : Body m0 m)
    {r o n N : Nat} (hr : r + 24 ≤ 3792) (ho : o + n ≤ 3792)
    (hN : 3792 + N ≤ verifyKeccakStack) (hap : r + 24 ≤ o ∨ o + n ≤ r)
    {x : EW} (hx : EWAt m.dmem (loc m0 r) x) {R : BitVec 64 → Prop}
    (hm : SameOutside m.dmem m'.dmem R) (hR : ∀ q, R q → InRange (loc m0 o) n q ∨
      InRange (stackBelow m N) N q ∨ InAny (outputs m0) q) : EWAt m'.dmem (loc m0 r) x :=
  local_bytes_keep hp hb (by simpa only [NativeRustcVm.length_ewBytes] using hr) ho hN
    (by simpa only [NativeRustcVm.length_ewBytes] using hap) hx hm hR

/-- A scratch slice survives calls confined to stack locals and the transcript. -/
theorem scratch_row_keep [Kraken.Labels] (h : VerifyKeccakPre a s inst values m0) {o : Nat} {xs : Array EW}
    (hle : o + 24 * xs.size ≤ scratchBytes) (hx : EWsAt m.dmem (off (scA m0) o) xs.toList)
    {R : BitVec 64 → Prop} (hm : SameOutside m.dmem m'.dmem R)
    (hR : ∀ q, R q → InRange (stackBelow m0 verifyKeccakStack) verifyKeccakStack q ∨
      InRange (tA m0) tstateBytes q) : EWsAt m'.dmem (off (scA m0) o) xs.toList := by
  have ha := mainAreas h
  have hw : (⟨scA m0, scratchBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have ht : (⟨tA m0, tstateBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have hn := (KeccakGkr.Areas.ok ha (.inl hw)).2
  refine NativeRustcVm.BytesAt.of_sameOutside hx hm fun i hi hq ↦ ?_
  rw [NativeRustcVm.length_ewsBytes, Array.length_toList] at hi
  have hp : InRange (scA m0) scratchBytes (off (scA m0) o + BitVec.ofNat 64 i) := by
    change InRange _ _ (scA m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
    rw [NativeRustcVm.addr_add_add]
    exact NativeRustcVm.inRange_add (by omega) (by decide)
  rcases hR _ hq with hq | hq
  · exact NativeRustcVm.Apart.not_inRange (KeccakGkr.Areas.apart_stack ha hw) hn (noWrap_stackBelow h.1) hp hq
  · exact NativeRustcVm.Apart.not_inRange (KeccakGkr.Areas.apart_ws ha (i := 1) (j := 0)
      (by simp [outputs]) (by simp [outputs]) (by decide)) hn (KeccakGkr.Areas.ok ha (.inl ht)).2 hp hq

/-- Both sections of the word kernel survive calls that write only to the stack and transcript. -/
theorem CommitRows.keep [Kraken.Labels] (h : VerifyKeccakPre a s inst values m0) {ow iw : Array EW}
    (rows : CommitRows m0 m ow iw) {R : BitVec 64 → Prop} (hm : SameOutside m.dmem m'.dmem R)
    (hR : ∀ q, R q → InRange (stackBelow m0 verifyKeccakStack) verifyKeccakStack q ∨
      InRange (tA m0) tstateBytes q) : CommitRows m0 m' ow iw :=
  ⟨scratch_row_keep h (by rw [rows.outputSize]; decide) rows.outputsAt hm hR, rows.outputSize,
    scratch_row_keep h (by rw [rows.inputSize]; decide) rows.inputsAt hm hR, rows.inputSize⟩

end
end NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6
