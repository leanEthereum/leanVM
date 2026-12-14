module

public import NativeRustcVmX64.Bus.BytecodeShare.Calls
public import NativeRustcVmX64.Bus.BytecodeShare.Loop

namespace NativeRustcVmX64.Bus.BytecodeShare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.BytecodeShare NativeRustcVmX64.Transcript
open NativeRustcVmX64.Sumcheck NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVm (EWAt EWsAt WordAt)

set_option linter.concreteInstances false

@[expose] public section

/-- The compiler saves the three claim limbs in reverse frame order. -/
def ClaimAt (m0 d : MachineData) (x : EW) : Prop :=
  WordAt d.dmem (off (fa m0) 72) x.c0 ∧ WordAt d.dmem (off (fa m0) 64) x.c1 ∧
  WordAt d.dmem (off (fa m0) 56) x.c2

/-- The data needed after the last transcript read. -/
structure Checked (a : NativeRustcVm.Region) (m0 d : MachineData) (s : TState) (sh cl v : EW) (sp : Array EW) : Prop where
  share : EWAt d.dmem (off (fa m0) 8) sh
  value : EWAt d.dmem (off (fa m0) 32) v
  claim : ClaimAt m0 d cl
  point : EWsAt d.dmem (off (fa m0) 104) sp.toList
  size : sp.size = 4
  ts : TStateAt d.dmem (tAt m0) a s

end

public section

variable [Host] {a : NativeRustcVm.Region} {s0 s : TState} {m0 d d' : MachineData} {k : Nat}

theorem Checked.keep {sh cl v : EW} {sp : Array EW} (h : Checked a m0 d s sh cl v sp)
    (hl : Keep m0 d d' 8 80) (hr : Keep m0 d d' 104 200) (ht : TStateAt d'.dmem (tAt m0) a s) :
    Checked a m0 d' s sh cl v sp :=
  ⟨keep_ew hl (by decide) (by decide) h.share, keep_ew hl (by decide) (by decide) h.value,
    ⟨hl (by decide) (by simp [NativeRustcVm.length_wordBytes]) h.claim.1,
      hl (by decide) (by simp [NativeRustcVm.length_wordBytes]) h.claim.2.1,
      hl (by decide) (by simp [NativeRustcVm.length_wordBytes]) h.claim.2.2⟩,
    keep_point hr (by decide) (by decide) h.size h.point, h.size, ht⟩

private theorem cmp_word {src dst : Nat} {x y : UInt64}
    (hx : WordAt d.dmem (off (fa m0) src) x) (hy : WordAt d.dmem (off (fa m0) dst) y) :
    (cmpLimb src dst).eval (envB m0 d 0) = !(x == y) := by
  have h1 := load_ofMachine (r := 0) (o := src) (rs := [(fa m0,664)]) (vs := fun _ ↦ 0) (ret := 0) rfl hx
  have h2 := load_ofMachine (r := 0) (o := dst) (rs := [(fa m0,664)]) (vs := fun _ ↦ 0) (ret := 0) rfl hy
  change (!(CmpOp.apply .eq .W64 ((envB m0 d 0).load 0 src 8) ((envB m0 d 0).load 0 dst 8))) = _
  rw [h1,h2]
  simp [CmpOp.apply, low_W64]
  exact ⟨fun h ↦ congrArg UInt64.ofBitVec h, congrArg UInt64.toBitVec⟩

private theorem check_limb (hp : Placed code k) (h : BytecodeSharePre a s0 m0)
    (hf : BF m0 (OT m0) 8 d) {ds : List Directive} {j next src dst : Nat} {x y : UInt64}
    (hi : ds.IsInfixAt code j) (hne : ds ≠ []) (hn : j + ds.length = next)
    (hex : exec ds bodyS = some (after ds bodyS, .cond (cmpLimb src dst) label_15))
    (hs : MidOk 656 8 slots (after ds bodyS) = true ∧ (after ds bodyS).mem = [] ∧ KeepsB (after ds bodyS) six = true)
    (hx : WordAt d.dmem (off (fa m0) src) x) (hy : WordAt d.dmem (off (fa m0) dst) y)
    (bad : x ≠ y → res s0 m0 = none)
    (good : ∀ d', BF m0 (OT m0) 8 d' → d'.dmem = d.dmem → x = y →
      Eventually (step1 Host.exe) (Goal a s0 m0) ⟨d', Host.addrOf (k + next)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨d, Host.addrOf (k + j)⟩ := by
  have hc := cmp_word hx hy
  refine tag_test hp h hf hi hne hn hex hs (x := if x == y then some (0 : EW) else none) ?_ ?_ ?_
  · rw [hc]
    cases x == y <;> rfl
  · intro hn d' hf'
    by_cases hxy : x = y
    · simp [hxy] at hn
    · exact none17 hp h hf' OT_OA (bad hxy)
  · intro z hz d' hf' hd _
    by_cases hxy : x = y
    · exact good d' hf' hd hxy
    · simp [hxy] at hz

theorem compare_result (hp : Placed code k) (h : BytecodeSharePre a s0 m0)
    (hf : BF m0 (OT m0) 8 d) {sh cl v product : EW} {sp : Array EW}
    (hd : Checked a m0 d s sh cl v sp) (hv : EWAt d.dmem (off (fa m0) 200) product)
    (hr : res s0 m0 = if cl == product then
      some ((sh, slice m0 (bAt m0) (reg m0 .r8) ++ sp, v), s) else none) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨d, Host.addrOf (k + b11Offset)⟩ := by
  rw [NativeRustcVm.Transcript.ewAt_iff, off_off, off_off] at hv
  have bad : cl ≠ product → res s0 m0 = none := fun hn ↦ by simp [hr, hn]
  refine check_limb hp h hf b11_in_code (by simp [b11]) (next := b12Offset) b11_next exit_b11
    (ok_test _ (by simp)) hd.claim.1 hv.1 (fun hn ↦ bad fun e ↦ hn (congrArg EW.c0 e)) fun d1 hf1 hd1 h0 ↦ ?_
  refine check_limb hp h hf1 b12_in_code (by simp [b12]) (next := b13Offset) b12_next exit_b12
    (ok_test _ (by simp)) (by rw [hd1]; exact hd.claim.2.1) (by rw [hd1]; exact hv.2.1)
    (fun hn ↦ bad fun e ↦ hn (congrArg EW.c1 e)) fun d2 hf2 hd2 h1 ↦ ?_
  have hd2 := hd2.trans hd1
  refine check_limb hp h hf2 b13_in_code (by simp [b13]) (next := b14Offset) b13_next exit_b13
    (ok_test _ (by simp)) (by rw [hd2]; exact hd.claim.2.2) (by rw [hd2]; exact hv.2.2)
    (fun hn ↦ bad fun e ↦ hn (congrArg EW.c2 e)) fun d3 hf3 hd3 h2 ↦ ?_
  have hd3 := hd3.trans hd2
  have hEq : cl = product := by cases cl; cases product; congr
  exact copy_spec hp h hf3 (by rw [hd3]; exact hd.share) (by rw [hd3]; exact hd.value)
    (by rw [hd3]; exact hd.point) hd.size (by rw [hd3]; exact hd.ts) (by rw [hr]; simp [hEq])

end
end NativeRustcVmX64.Bus.BytecodeShare
