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

abbrev entryOff := b39Offset
abbrev F : Nat := 448
abbrev N : Nat := keccakOpenStack

/-- The pointer registers the final arithmetic holds after its first `n` reloads: the scratch,
then the output's point, then the output. -/
def readyRegs : Nat → List XReg
  | 0 => [.X20]
  | 1 => [.X20, .X21]
  | _ => [.X19, .X20, .X21]

/-- The window pass sets up these pointers and values for the final arithmetic. -/
structure Ready (m : MachineData) (gamma value : EW) (n : Nat) (st : MachineData) : Prop where
  x20 : st.regs.X20.toBitVec = scA m
  x21 : 1 ≤ n → st.regs.X21.toBitVec = off (oA m) 8
  x19 : 2 ≤ n → st.regs.X19.toBitVec = oA m
  w16 : WordAt st.dmem (loc m 16) (m.regs.X2 - 4)
  w24 : WordAt st.dmem (loc m 24) (UInt64.ofBitVec (off (oA m) 8))
  w32 : WordAt st.dmem (loc m 32) value.c0
  w40 : WordAt st.dmem (loc m 40) value.c2
  w48 : WordAt st.dmem (loc m 48) value.c1
  w56 : WordAt st.dmem (loc m 56) m.regs.X2
  w64 : WordAt st.dmem (loc m 64) (UInt64.ofBitVec (oA m))
  w72 : WordAt st.dmem (loc m 72) (UInt64.ofBitVec (off m.regs.X4.toBitVec (pointOff + 8)))
  w96 : WordAt st.dmem (loc m 96) (UInt64.ofBitVec (comRowA m))
  w128 : WordAt st.dmem (loc m 128) m.regs.X1
  w136 : WordAt st.dmem (loc m 136) m.regs.X4
  gammaAt : EWAt st.dmem (loc m 328) gamma

/-- Data from a successful opening parse, before the final comparison. -/
structure Opening (a : Region) (m : MachineData) (t : TState) (p sl : Array EW) (st : MachineData) : Prop where
  ts : TStateAt st.dmem (tA m) a t
  out : KeccakOutAt st.dmem (oA m) p sl
  pointSize : p.size = m.regs.X2.toNat + qkeccakSlotBits

structure State (m orig : MachineData) (gamma value : EW) (n : Nat) (st : MachineData) : Prop where
  body : Body m st
  ready : Ready m gamma value n st
  same : SameOutside orig.dmem st.dmem (InRange (stackBelow m N) N)
  kept : Kept orig.dmem st.dmem

/-- The result slot and callee stack are the only memory a terminal call can change. -/
def Clobber (m st : MachineData) (n o : Nat) (q : BitVec 64) : Prop :=
  InRange (loc m o) 24 q ∨ InRange (stackBelow st n) n q

end

public section

variable {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m orig st st' : MachineData} {gamma value : EW} {r : Nat}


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
      have hn : N < 2 ^ 63 := by decide
      have hf : F = 448 := rfl
      omega
    exact not_inRange_below hbelow hq

theorem readyRegs_saved (r : Nat) : ∀ x ∈ readyRegs r, calleeSaved x = true := by
  match r with
  | 0 | 1 => decide
  | _ + 2 => simp only [readyRegs]; decide

theorem Ready.of_regs (h : Ready m gamma value r st)
    (hr : ∀ x ∈ readyRegs r, st'.regs.getXReg x = st.regs.getXReg x)
    (w : ∀ p : Nat, ∀ v : UInt64, p + 8 ≤ 176 → WordAt st.dmem (loc m p) v → WordAt st'.dmem (loc m p) v)
    (g : EWAt st'.dmem (loc m 328) gamma) : Ready m gamma value r st' := by
  refine ⟨(congrArg UInt64.toBitVec (hr .X20 ?_)).trans h.x20,
    fun hn ↦ (congrArg UInt64.toBitVec (hr .X21 ?_)).trans (h.x21 hn),
    fun hn ↦ (congrArg UInt64.toBitVec (hr .X19 ?_)).trans (h.x19 hn),
    w _ _ (by decide) h.w16, w _ _ (by decide) h.w24, w _ _ (by decide) h.w32, w _ _ (by decide) h.w40,
    w _ _ (by decide) h.w48, w _ _ (by decide) h.w56, w _ _ (by decide) h.w64, w _ _ (by decide) h.w72,
    w _ _ (by decide) h.w96, w _ _ (by decide) h.w128, w _ _ (by decide) h.w136, g⟩
  · match r with
    | 0 | 1 | _ + 2 => simp [readyRegs]
  · match r, hn with
    | 1, _ | _ + 2, _ => simp [readyRegs]
  · match r, hn with
    | _ + 2, _ => simp [readyRegs]

theorem Ready.keep (h : Ready m gamma value r st) (hb : Body m st) (hS : StackOk m N)
    {n o : Nat} (hle : F + n ≤ N) (hlo : 176 ≤ o) (hhi : o + 24 ≤ 328)
    (hs : SameOutside st.dmem st'.dmem (Clobber m st n o)) (hr : Saved st st') :
    Ready m gamma value r st' := by
  refine h.of_regs (fun x hx ↦ hr.1 x (readyRegs_saved r x hx)) (fun p v hp hw ↦ ?_) ?_
  · have hlen : (NativeRustcVm.wordBytes v).length = 8 := NativeRustcVm.length_wordBytes _
    exact Clobber.keepLocal hb hs (by omega) (by change o + 24 ≤ 448; omega)
      (by rw [hlen]; change p + 8 ≤ 448; omega) (.inl (by omega)) hS hw
  · exact Clobber.keepLocal hb hs (by omega) (by change o + 24 ≤ 448; omega)
      (by rw [NativeRustcVm.length_ewBytes]; decide) (.inr hhi) hS h.gammaAt

theorem State.call (h : State m orig gamma value r st) (hS : StackOk m N)
    (hws : WsOff m N (wsOf m)) {n o : Nat} (hle : F + n ≤ N) (hlo : 176 ≤ o) (hhi : o + 24 ≤ 328)
    (hs : SameOutside st.dmem st'.dmem (Clobber m st n o)) (hr : Saved st st') :
    State m orig gamma value r st' := by
  have ho : o + 24 ≤ F := Nat.le_trans hhi (by decide)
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
