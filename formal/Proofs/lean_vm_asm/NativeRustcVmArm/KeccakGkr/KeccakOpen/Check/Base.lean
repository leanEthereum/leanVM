module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Defs
public import NativeRustcVmArm.Whir.MathFrame

/-! Frame and memory invariants for the terminal opening check. The callees use the stack
below SP and return cubic values into slots between offsets 176 and 328. -/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Check

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Arrays NativeVm.Model
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm (Region EWsAt EWAt WordAt)
open NativeRustcVm.Transcript (TStateAt tstateBytes)
open NativeRustcVm.KeccakGkr (off claimBytes pointOff outBytes KeccakOutAt rowsOff)
open LeanVM.Protocol.Verifier

set_option linter.concreteInstances false

@[expose] public section

abbrev entryOff := b37Offset
abbrev F : Nat := 448
abbrev N : Nat := keccakOpenStack

/-- The window pass sets up these pointers and values for the final arithmetic. -/
structure Ready (m : MachineData) (gamma value : EW) (st : MachineData) : Prop where
  x19 : st.regs.X19.toBitVec = scA m
  x23 : st.regs.X23.toBitVec = oA m
  x25 : st.regs.X25.toBitVec = off (oA m) 8
  w8 : WordAt st.dmem (loc m 8) value.c2
  w16 : WordAt st.dmem (loc m 16) value.c1
  w24 : WordAt st.dmem (loc m 24) m.regs.X2
  w32 : WordAt st.dmem (loc m 32) (UInt64.ofBitVec (off m.regs.X4.toBitVec (pointOff + 8)))
  w40 : WordAt st.dmem (loc m 40) (m.regs.X2 - 4)
  w48 : WordAt st.dmem (loc m 48) value.c0
  w96 : WordAt st.dmem (loc m 96) (UInt64.ofBitVec (comRowA m))
  w128 : WordAt st.dmem (loc m 128) m.regs.X1
  w136 : WordAt st.dmem (loc m 136) m.regs.X4
  gammaAt : EWAt st.dmem (loc m 328) gamma

/-- Data from a successful opening parse, before the final comparison. -/
structure Opening (a : Region) (m : MachineData) (t : TState) (p sl : Array EW) (st : MachineData) : Prop where
  ts : TStateAt st.dmem (tA m) a t
  out : KeccakOutAt st.dmem (oA m) p sl
  pointSize : p.size = m.regs.X2.toNat + qkeccakSlotBits

structure State (m orig : MachineData) (gamma value : EW) (st : MachineData) : Prop where
  body : Body m st
  ready : Ready m gamma value st
  same : SameOutside orig.dmem st.dmem (InRange (stackBelow m N) N)
  kept : Kept orig.dmem st.dmem

/-- The result slot and callee stack are the only memory a terminal call can change. -/
def Clobber (m st : MachineData) (n o : Nat) (q : BitVec 64) : Prop :=
  InRange (loc m o) 24 q ∨ InRange (stackBelow st n) n q

end

public section

variable {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m orig st st' : MachineData} {gamma value : EW}


theorem frameReadable (hS : StackOk m N) (hb : Body m st) : Readable st (fbA m) F :=
  ⟨Mapped.kept' (frame_ok hS frame_le).1 hb.kept, (frame_ok hS frame_le).2.1⟩

theorem frameArg (hS : StackOk m N) (hb : Body m st) {n o : Nat} (hle : F + n ≤ N)
    (ho : o + 24 ≤ F) : Readable st (loc m o) 24 ∧ OffStack st (loc m o) 24 n := by
  have hw := frameReadable hS hb
  have hN : N ≤ m.regs.SP.toNat := hS.2.1
  have he : (fbA m).toNat = m.regs.SP.toBitVec.toNat - F := (frame_ok hS frame_le).2.2
  have hsp : st.regs.SP.toNat = m.regs.SP.toNat - F := hb.sp_toNat hS frame_le
  refine ⟨⟨NativeRustcVm.Mapped.sub hw.1 ho, NativeRustcVm.NoWrap.sub hw.2 ho⟩, ?_⟩
  unfold OffStack Apart
  apply Or.inr
  rw [Whir.toNat_stackBelow (show n ≤ st.regs.SP.toNat by omega), hsp]
  rw [Arrays.toNat_add_ofNat' (by rw [he, UInt64.toNat_toBitVec]; have := m.regs.SP.toNat_lt; omega),
    he, UInt64.toNat_toBitVec]
  omega

theorem Clobber.stack (hS : StackOk m N) (hb : Body m st) {n o : Nat} (hle : F + n ≤ N)
    (ho : o + 24 ≤ F) {q : BitVec 64} (hq : Clobber m st n o q) :
    InRange (stackBelow m N) N q :=
  hq.elim (Whir.inRange_frame_sub hS frame_le ho) (hb.stack_in hS hle)

/-- An unrelated slot in the frame keeps all its bytes across a call. -/
theorem Clobber.keepLocal (hb : Body m st) {n o p : Nat} {bs : List UInt8}
    (hs : SameOutside st.dmem st'.dmem (Clobber m st n o))
    (hN : n ≤ N) (ho : o + 24 ≤ F) (hp : p + bs.length ≤ F)
    (hap : p + bs.length ≤ o ∨ o + 24 ≤ p) (hS : StackOk m N)
    (hat : NativeRustcVm.BytesAt st.dmem (loc m p) bs) : NativeRustcVm.BytesAt st'.dmem (loc m p) bs := by
  refine NativeRustcVm.BytesAt.of_sameOutside hat hs fun i hi hq ↦ ?_
  change Clobber m st n o (loc m p + BitVec.ofNat 64 i) at hq
  rw [NativeRustcVm.addr_add_add] at hq
  rcases hq with hq | hq
  · have hsmall : p + i < 2 ^ 63 := by have : F = 448 := rfl; omega
    have ho' : o + 24 ≤ 2 ^ 63 := by have : F = 448 := rfl; omega
    exact not_inRange_off hsmall ho' (by omega) hq
  · unfold stackBelow at hq
    rw [hb.sp] at hq
    have : N ≤ m.regs.SP.toBitVec.toNat := hS.2.1
    have hnat := m.regs.SP.toNat_lt
    have hframe := frame_le
    have hbelow : n + (p + i) < 2 ^ 64 := by
      -- The actual stack bounds are fixed, independent of the entry SP.
      have hn : N < 2 ^ 63 := by native_decide
      have hf : F = 448 := rfl
      omega
    exact not_inRange_below hbelow hq

theorem Ready.keep (h : Ready m gamma value st) (hb : Body m st) (hS : StackOk m N)
    {n o : Nat} (hle : F + n ≤ N) (hlo : 176 ≤ o) (hhi : o + 24 ≤ 328)
    (hs : SameOutside st.dmem st'.dmem (Clobber m st n o)) (hr : Saved st st') :
    Ready m gamma value st' := by
  have w {p : Nat} {v : UInt64} (hp : p + 8 ≤ 176) (hw : WordAt st.dmem (loc m p) v) :
      WordAt st'.dmem (loc m p) v := by
    have hlen : (NativeRustcVm.wordBytes v).length = 8 := NativeRustcVm.length_wordBytes _
    exact Clobber.keepLocal hb hs (by omega) (by change o + 24 ≤ 448; omega)
      (by rw [hlen]; change p + 8 ≤ 448; omega) (.inl (by omega)) hS hw
  refine ⟨(congrArg UInt64.toBitVec (hr.1 .X19 rfl)).trans h.x19,
    (congrArg UInt64.toBitVec (hr.1 .X23 rfl)).trans h.x23,
    (congrArg UInt64.toBitVec (hr.1 .X25 rfl)).trans h.x25, w (by native_decide) h.w8, w (by native_decide) h.w16,
    w (by native_decide) h.w24, w (by native_decide) h.w32, w (by native_decide) h.w40, w (by native_decide) h.w48, w (by native_decide) h.w96,
    w (by native_decide) h.w128, w (by native_decide) h.w136, ?_⟩
  exact Clobber.keepLocal hb hs (by omega) (by change o + 24 ≤ 448; omega)
    (by rw [NativeRustcVm.length_ewBytes]; native_decide) (.inr hhi) hS h.gammaAt

theorem State.call (h : State m orig gamma value st) (hS : StackOk m N)
    (hws : WsOff m N (wsOf m)) {n o : Nat} (hle : F + n ≤ N) (hlo : 176 ≤ o) (hhi : o + 24 ≤ 328)
    (hs : SameOutside st.dmem st'.dmem (Clobber m st n o)) (hr : Saved st st') :
    State m orig gamma value st' := by
  have ho : o + 24 ≤ F := Nat.le_trans hhi (by native_decide)
  have hb := h.body.call_local hS hle (fun p hp ↦ ⟨Nat.le_trans (by decide : 328 ≤ 352)
    (slots_le p hp).1, (slots_le p hp).2⟩) (by decide : 328 ≤ F) hws hs
    (fun q hq ↦ hq.elim (fun h' ↦ .inr (.inr (Arrays.inRange_mono h' hhi))) .inl) hr
  exact ⟨hb, h.ready.keep h.body hS hle hlo hhi hs hr,
    NativeRustcVm.SameOutside.trans' h.same (NativeRustcVm.SameOutside.mono hs (fun _ ↦
      Clobber.stack hS h.body hle ho)), fun p hp ↦ hr.2.2 p (h.kept p hp)⟩

variable [Labels]

theorem wsOff (h : KeccakOpenPre a s inst first claim iw m) : WsOff m N (wsOf m) :=
  wsOff_of_areas (pre_areas h) h.1

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Check
