module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Entry0
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVm (Region InAny)
open NativeRustcVm.Transcript (tstateBytes TStateAt)

public section

variable [Kraken.Labels] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 st st' : MachineData}

/-- Readable memory next to the frame, disjoint from the entire opening stack. -/
theorem wf_frame_extra (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st)
    {p : BitVec 64} {n : Nat} (hok : Region.Ok m0.dmem ⟨p, n⟩)
    (hap : Apart p n (stackBelow m0 keccakOpenStack) keccakOpenStack) :
    (Env.ofMachine st [(fbA m0, 448), (p, n)]).WF := by
  obtain ⟨hm, hn, _⟩ := frame_ok h.1 frame_le
  refine Env.wf_of ⟨⟨Mapped.kept' hm hb.kept, hn⟩, ⟨Mapped.kept' hok.1 hb.kept, hok.2⟩,
    trivial⟩ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
  simp only [List.mem_singleton, forall_eq]
  simpa only [Sumcheck.frAt, NativeRustcVm.addr_add_zero] using
    (ctx h).apart_of_stack (by decide : 0 + 448 ≤ 448) hap

/-- A symbolic block's register copy. -/
theorem copyReg {rs : List (BitVec 64 × Nat)} {S : SState} (hm : Match (Env.ofMachine st rs) S st')
    (r r' : XReg) (h : S.reg r = some (.reg r')) : st'.regs.getXReg r = st.regs.getXReg r' :=
  UInt64.toBitVec_inj.mp (hm.regs r _ h)

/-- A symbolic block's register with resolved value. -/
theorem valueReg {env : Env} {S : SState} (hm : Match env S st') (r : XReg)
    {e : Sym} (he : S.reg r = some e) {v : UInt64} (hv : e.eval env = v.toBitVec) :
    st'.regs.getXReg r = v :=
  UInt64.toBitVec_inj.mp ((hm.regs r _ he).trans hv)

/-- Frame bytes changed by a block lie in the designated interval. -/
theorem local_change {rs : List (BitVec 64 × Nat)} {S : SState} {N lo hi : Nat}
    (hm : Match (Env.ofMachine st ((fbA m0, N) :: rs)) S st')
    (hwf : (Env.ofMachine st ((fbA m0, N) :: rs)).WF) (hn : NoWrap (fbA m0) N) (hle : hi ≤ N)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) :
    SameOutside st.dmem st'.dmem (InRange (loc m0 lo) (hi - lo)) :=
  fun p hp ↦ hm.sameOutside hwf p fun h ↦ hp (Written.inRange_sub (r := 0) rfl hn hle hw h)

/-- A word in the frame that a callee left untouched. -/
theorem local_call_keep (hb : Body m0 st) {N o : Nat} {v : UInt64} {R : BitVec 64 → Prop}
    {d' : DataMem}
    (hword : NativeRustcVm.WordAt st.dmem (loc m0 o) v) (ho : o + 8 ≤ 448)
    (hn : N < 2 ^ 63) (hs : SameOutside st.dmem d' R)
    (hR : ∀ p, R p → InRange (stackBelow st N) N p ∨ InAny (wsOf m0) p)
    (h : KeccakOpenPre a s inst first claim iw m0) :
    NativeRustcVm.WordAt d' (loc m0 o) v := by
  refine NativeRustcVm.BytesAt.of_sameOutside hword hs fun i hi hp ↦ ?_
  rw [NativeRustcVm.length_wordBytes] at hi
  have hw := hR _ hp
  change InRange _ _ (fbA m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨ _ at hw
  rw [NativeRustcVm.addr_add_add] at hw
  rcases hw with hw | hw
  · unfold stackBelow at hw
    rw [hb.sp] at hw
    exact not_inRange_below (by omega) hw
  · exact slot_not h.1 frame_le (wsOff_of_areas (pre_areas h) h.1) (show o + i < 448 by omega) hw

/-- A transcript survives a change confined to the callee's stack. -/
theorem ts_below (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st)
    {N : Nat} {t : TState} {d' : DataMem} (hle : 448 + N ≤ keccakOpenStack)
    (ht : TStateAt st.dmem (tA m0) a t) (hk : Kept st.dmem d')
    (hs : SameOutside st.dmem d' (InRange (stackBelow st N) N)) :
    TStateAt d' (tA m0) a t :=
  ts_stack h ht hk (fun q hq ↦ hs q fun hq' ↦ hq (hb.stack_in h.1 hle hq'))

/-- A transcript survives a block changing a sub-range of the frame. -/
theorem ts_frame (h : KeccakOpenPre a s inst first claim iw m0) {lo n : Nat} {t : TState} {d d' : DataMem}
    (hle : lo + n ≤ 448) (ht : TStateAt d (tA m0) a t) (hk : Kept d d')
    (hs : SameOutside d d' (InRange (loc m0 lo) n)) :
    TStateAt d' (tA m0) a t := by
  have hc := ctx h
  have hno := hc.noWrap_frame hle
  have hf := hc.noWrap_fr
  refine ts_stack h ht hk fun q hq ↦ hs q fun hp ↦ hq (hc.inRange_frame ?_)
  rw [Sym.inRange_iff (show NoWrap (loc m0 lo) n from hno)] at hp
  rw [Sym.inRange_iff hf, hc.fr]
  rw [show (loc m0 lo).toNat = _ from hc.frame_toNat (by omega : lo ≤ 448)] at hp
  omega

omit [Kraken.Labels] in
/-- Bytes outside a block's local writes. -/
theorem local_block_keep_bytes {o lo n : Nat} {bs : List UInt8} {d d' : DataMem}
    (hw : NativeRustcVm.BytesAt d (loc m0 o) bs)
    (hs : SameOutside d d' (InRange (loc m0 lo) n))
    (ho : o + bs.length ≤ 448) (hn : lo + n ≤ 448) (hap : o + bs.length ≤ lo ∨ lo + n ≤ o) :
    NativeRustcVm.BytesAt d' (loc m0 o) bs := by
  refine NativeRustcVm.BytesAt.of_sameOutside hw hs fun i hi hq ↦ ?_
  change InRange (fbA m0 + BitVec.ofNat 64 lo) n
    (fbA m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) at hq
  rw [NativeRustcVm.addr_add_add] at hq
  exact not_inRange_off (by omega) (by omega) (by omega) hq

omit [Kraken.Labels] in
/-- A word outside a block's local writes. -/
theorem local_block_keep {o lo n : Nat} {v : UInt64} {d d' : DataMem}
    (hw : NativeRustcVm.WordAt d (loc m0 o) v)
    (hs : SameOutside d d' (InRange (loc m0 lo) n))
    (ho : o + 8 ≤ 448) (hn : lo + n ≤ 448) (hap : o + 8 ≤ lo ∨ lo + n ≤ o) :
    NativeRustcVm.WordAt d' (loc m0 o) v :=
  local_block_keep_bytes hw hs (by simpa only [NativeRustcVm.length_wordBytes]) hn
    (by simpa only [NativeRustcVm.length_wordBytes])

omit [Kraken.Labels] in
/-- Equality of an extension field element's three machine words. -/
theorem ew_eq {x y : EW} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) : x = y := by
  cases x
  cases y
  cases h0
  cases h1
  cases h2
  rfl

omit [Kraken.Labels] in
/-- A longer range with the same base contains a shorter one. -/
theorem range_mono {b p : BitVec 64} {n N : Nat} (h : InRange b n p) (hN : n ≤ N) : InRange b N p :=
  Nat.lt_of_lt_of_le h hN

omit [Kraken.Labels] in
/-- Local frame bytes outside a leaf's destination survive its output and stack writes. -/
theorem local_mul_keep (hb : Body m0 st) {o dst n : Nat} {bs : List UInt8}
    (hw : NativeRustcVm.BytesAt st.dmem (loc m0 o) bs) (hlen : bs.length = n)
    (ho : o + n ≤ 448) (hdst : dst + 24 ≤ 448) (hap : o + n ≤ dst ∨ dst + 24 ≤ o)
    {d' : DataMem} (hs : SameOutside st.dmem d'
      (fun p ↦ InRange (loc m0 dst) 24 p ∨ InRange (stackBelow st ewMulStack) ewMulStack p)) :
    NativeRustcVm.BytesAt d' (loc m0 o) bs := by
  refine NativeRustcVm.BytesAt.of_sameOutside hw hs fun i hi hq ↦ ?_
  change InRange _ _ (fbA m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨ _ at hq
  rw [NativeRustcVm.addr_add_add] at hq
  rcases hq with hq | hq
  · exact not_inRange_off (by omega) (by omega) (by omega) hq
  · unfold stackBelow at hq
    rw [hb.sp] at hq
    exact not_inRange_below (by
      have hN : ewMulStack < 1024 := by decide
      omega) hq

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
