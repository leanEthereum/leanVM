module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Model
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.ReadData
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.EntryFrame
import NativeRustcVm.Top.Same

/-! Read-only claim data and frame preservation while initializing the two opening rows. -/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVm (Region WordAt EWsAt InAny)
open NativeRustcVm.Transcript (TStateAt tstateBytes)
open NativeRustcVm.KeccakGkr (off ClaimAt WeightsAt KeccakOutAt claimBytes weightsBytes weightsOff outBytes)
open LeanVM.Protocol.Verifier

@[expose] public section

abbrev eqR (m : MachineData) : Region := ewsRegion (eqA m) 64
abbrev rowsR (m : MachineData) : Region := ewsRegion (inRowA m) 128
abbrev outR (m : MachineData) : Region := ⟨oA m, outBytes⟩
abbrev tsR (m : MachineData) : Region := ⟨tA m, tstateBytes⟩

/-- The opening state before and after the row setup differs only in its stack and scratch. -/
def RowWrites (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (stackBelow m keccakOpenStack) keccakOpenStack q ∨ (eqR m).Holds q ∨ (rowsR m).Holds q

structure RowPre (m : MachineData) (inst : Array EW) (first claim : KeccakClaimW) : Prop where
  instSize : inst.size = m.regs.X2.toNat
  instMin : 4 ≤ inst.size
  instMax : inst.size ≤ 30
  firstAt : ClaimAt m.dmem m.regs.X3.toBitVec first
  claimAt : ClaimAt m.dmem m.regs.X4.toBitVec claim
  firstSize : first.point.size = inst.size - 4 + 1
  claimSize : claim.point.size = inst.size - 4 + 1
  firstWeights : WeightsAt m.dmem (scA m) first
  claimWeights : WeightsAt m.dmem (off (scA m) weightsOff) claim

end

public section

variable [Labels] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 st st' : MachineData}

theorem row_preFacts (h : KeccakOpenPre a s inst first claim iw m0) : RowPre m0 inst first claim := by
  obtain ⟨_, _, _, _, hn, hmin, hmax, _, hfirst, hclaim, _, hflen, hclen, hfw, hcw, _, _, _⟩ := h
  exact ⟨hn, hmin, hmax, hfirst, hclaim, hflen, hclen, hfw, hcw⟩

/-- An unchanged part of a caller-owned read region. -/
theorem read_bytes (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st)
    {r : Region} (hr : r ∈ rsOf a inst.size m0) {o : Nat} {bs : List UInt8}
    (hle : o + bs.length ≤ r.size) (hm : NativeRustcVm.BytesAt m0.dmem (off r.addr o) bs) :
    NativeRustcVm.BytesAt st.dmem (off r.addr o) bs :=
  hb.bytesAt (pre_areas h) h.1 hr hle hm

omit [Labels] in
/-- Two nested slices of apart regions remain apart. -/
theorem sub_apart_rows {r w : Region} {d : DataMem} {o n o' n' : Nat}
    (h : Apart r.addr r.size w.addr w.size) (hr : r.Ok d) (hw : w.Ok d)
    (ho : o + n ≤ r.size) (ho' : o' + n' ≤ w.size) (hn : 0 < n) (hn' : 0 < n') :
    Apart (off r.addr o) n (off w.addr o') n' := Apart.sub h hr.2 hw.2 ho ho' hn hn'

omit [Labels] in
/-- A read-only region at the size and offset required by a caller. -/
theorem rows_sub_ok {r : Region} {d : DataMem} {o n : Nat} (h : r.Ok d) (hle : o + n ≤ r.size) :
    (⟨off r.addr o, n⟩ : Region).Ok d := sub_ok h hle

/-- The two scratch regions are disjoint. -/
theorem eq_rows_apart (h : KeccakOpenPre a s inst first claim iw m0) :
    Apart (eqR m0).addr (eqR m0).size (rowsR m0).addr (rowsR m0).size :=
  Areas.apart_ws (pre_areas h) (i := 2) (j := 3) (by show 2 < 4; decide)
    (by show 3 < 4; decide) (by decide)

/-- The output buffer and the slot kernel are disjoint. -/
theorem out_eq_apart (h : KeccakOpenPre a s inst first claim iw m0) :
    Apart (outR m0).addr (outR m0).size (eqR m0).addr (eqR m0).size :=
  Areas.apart_ws (pre_areas h) (i := 1) (j := 2) (by show 1 < 4; decide)
    (by show 2 < 4; decide) (by decide)

/-- A nonempty slice of a region disjoint from the opening stack is disjoint from a callee's. -/
theorem rows_slice_stack (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st)
    {r : Region} (hok : r.Ok m0.dmem)
    (ha : Apart r.addr r.size (stackBelow m0 keccakOpenStack) keccakOpenStack)
    {o n C : Nat} (hle : o + n ≤ r.size) (hn : 0 < n) (hC : 272 + C ≤ keccakOpenStack) :
    Apart (off r.addr o) n (stackBelow st C) C := by
  apply hb.apart_callee h.1 hC
  have hp := Apart.sub (o' := 0) (n' := keccakOpenStack) ha hok.2 (noWrap_stackBelow h.1)
    hle (Nat.zero_add _).le hn (by decide)
  rwa [NativeRustcVm.addr_add_zero] at hp

omit [Labels] in
/-- An array slice is represented by the corresponding slice of its bytes. -/
theorem rows_extract {d : DataMem} {b : BitVec 64} {xs : Array EW} (h : EWsAt d b xs.toList)
    (i j : Nat) : EWsAt d (off b (16 * i)) (xs.extract i j).toList := by
  rw [Array.toList_extract]
  simpa only [List.extract] using (h.drop i).take (j - i)

omit [Labels] in
/-- The compiler's left shift by four is the byte displacement of an element. -/
theorem shift_four (n : Nat) : (BitVec.ofNat 64 n <<< 4) = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Outside a block's listed frame writes, a spilled word is unchanged. -/
theorem row_word_keep {rs : List (BitVec 64 × Nat)} {S : SState} {N o : Nat} {v : UInt64}
    (hm : Match (Env.ofMachine st ((fbA m0, N) :: rs)) S st')
    (hwf : (Env.ofMachine st ((fbA m0, N) :: rs)).WF) (hn : NoWrap (fbA m0) N)
    (hw : WordAt st.dmem (loc m0 o) v) (ho : o + 8 ≤ N)
    (hS : ∀ w ∈ S.mem, w.r = 0 ∧ (w.off + w.n ≤ o ∨ o + 8 ≤ w.off)) :
    WordAt st'.dmem (loc m0 o) v := by
  intro i hi
  have hi8 : i < 8 := by simpa only [NativeRustcVm.length_wordBytes] using hi
  have hnot : ¬ Written (Env.ofMachine st ((fbA m0, N) :: rs)) S (loc m0 o + BitVec.ofNat 64 i) := by
    rintro ⟨w, hw', b, n, hb, h1, h2⟩
    obtain ⟨hr, hd⟩ := hS w hw'
    rw [hr] at hb
    change some (fbA m0, N) = some (b, n) at hb
    cases hb
    have e : (loc m0 o + BitVec.ofNat 64 i).toNat = (fbA m0).toNat + (o + i) := by
      rw [NativeRustcVm.addr_add_add]
      exact toNat_add_ofNat' (by unfold NoWrap at hn; omega)
    rw [e] at h1 h2
    omega
  rw [hm.get?_mem0 hwf hnot]
  exact hw i hi

/-- A block confined to the locals preserves the opening body and writes only to the stack. -/
theorem row_local (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st)
    {S : SState} (hm : Match (Env.ofMachine st [(fbA m0, 296)]) S st')
    (hwf : (Env.ofMachine st [(fbA m0, 296)]).WF)
    (hregs : keepsRegs bodyS S [] = true)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 176) :
    Body m0 st' ∧ SameOutside st.dmem st'.dmem (InRange (stackBelow m0 keccakOpenStack) keccakOpenStack) := by
  have hw' := (frame_args h).2
  have hwrite (q : BitVec 64) (hq : Written (Env.ofMachine st [(fbA m0, 296)]) S q) :
      InRange (fbA m0) 176 q :=
    Written.inRange_le (r := 0) rfl hw' (by decide) hw hq
  refine ⟨hb.write_local (lo := 176) h.1 frame_le slots_le (by decide)
    (wsOff_of_areas (pre_areas h) h.1) (match_body h hb).2 hm hwf rfl all_slots hregs
    (fun q hq ↦ Or.inr (hwrite q hq)), ?_⟩
  exact fun q hn ↦ hm.sameOutside hwf q fun hq ↦ hn
    (local_inStack h.1 frame_le (by decide) (hwrite q hq))

/-- A scratch-writing subcall preserves the opening body and affects only row-setup memory. -/
theorem row_call_frame (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st)
    {r : Region} {n : Nat} (hn : 272 + n ≤ keccakOpenStack)
    (hch : Changes st st' n r.addr r.size) (hsv : Saved st st')
    (hr : ∀ q, r.Holds q → (eqR m0).Holds q ∨ (rowsR m0).Holds q) :
    Body m0 st' ∧ SameOutside st.dmem st'.dmem (RowWrites m0) := by
  refine ⟨hb.call h.1 hn (fun p hp ↦ (slots_le p hp).2) (wsOff_of_areas (pre_areas h) h.1)
    hch (fun q hq ↦ ?_) hsv, ?_⟩
  · rcases hq with hq | hq
    · exact Or.inr ((hr q hq).elim (fun hq ↦ ⟨_, mem_eq, hq⟩) (fun hq ↦ ⟨_, mem_rows, hq⟩))
    · exact Or.inl hq
  · exact fun q hp ↦ hch q fun hq ↦ hp (hq.elim (fun hq ↦ Or.inr (hr q hq))
      (fun hq ↦ Or.inl (hb.stack_in h.1 hn hq)))

/-- Changes during row initialization miss the output and all transcript locations. -/
theorem row_keep_live (h : KeccakOpenPre a s inst first claim iw m0)
    {t : TState} {p sl : Array EW}
    (ht : TStateAt st.dmem (tA m0) a t) (ho : KeccakOutAt st.dmem (oA m0) p sl)
    (hk : Kept st.dmem st'.dmem) (hs : SameOutside st.dmem st'.dmem (RowWrites m0)) :
    TStateAt st'.dmem (tA m0) a t ∧ KeccakOutAt st'.dmem (oA m0) p sl := by
  have ha := pre_areas h
  have hns := noWrap_stackBelow h.1
  have he := (Areas.ok ha (Or.inl mem_eq)).2
  have hr := (Areas.ok ha (Or.inl mem_rows)).2
  have miss {r : Region} (hn : NoWrap r.addr r.size)
      (hstack : Apart r.addr r.size (stackBelow m0 keccakOpenStack) keccakOpenStack)
      (heq : Apart r.addr r.size (eqR m0).addr (eqR m0).size)
      (hrows : Apart r.addr r.size (rowsR m0).addr (rowsR m0).size)
      (q : BitVec 64) (hq : r.Holds q) : ¬ RowWrites m0 q := by
    rintro (hw | hw | hw)
    · exact NativeRustcVm.Apart.not_inRange hstack hn hns hq hw
    · exact NativeRustcVm.Apart.not_inRange heq hn he hq hw
    · exact NativeRustcVm.Apart.not_inRange hrows hn hr hq hw
  have htMiss := miss (r := tsR m0) ht.footprint.1.2 (Areas.apart_stack ha mem_ts)
    (Areas.apart_ws ha (i := 0) (j := 2) (by show 0 < 4; decide) (by show 2 < 4; decide) (by decide))
    (Areas.apart_ws ha (i := 0) (j := 3) (by show 0 < 4; decide) (by show 3 < 4; decide) (by decide))
  have haMem : a ∈ rsOf a inst.size m0 := by simp
  have haMiss := miss ht.footprint.2.1.2 (Areas.stack_rs ha haMem).symm
    (Areas.apart_rs ha mem_eq haMem).symm (Areas.apart_rs ha mem_rows haMem).symm
  have hoNo := (Areas.ok ha (Or.inl mem_out)).2
  have hoMiss := miss (r := outR m0) hoNo (Areas.apart_stack ha mem_out) (out_eq_apart h)
    (Areas.apart_ws ha (i := 1) (j := 3) (by show 1 < 4; decide) (by show 3 < 4; decide) (by decide))
  refine ⟨ht.frame hk (fun q hq ↦ ⟨fun hp ↦ htMiss q hp hq, fun hp ↦ haMiss q hp hq⟩) hs,
    NativeRustcVm.Top.KeccakOutAt.of_same ho ?_⟩
  intro i hi
  apply hs
  exact hoMiss _ (NativeRustcVm.inRange_add hi (by show outBytes ≤ 2 ^ 64; decide))

/-- Preserve a 64-element scratch buffer when stack writes or separate scratch updates occur. -/
theorem row_keep_64 (h : KeccakOpenPre a s inst first claim iw m0)
    {r : Region} (hr : r ∈ wsOf m0) {b : BitVec 64}
    (hin : ∀ q, InRange b 1024 q → r.Holds q) {xs : Array EW} (hn : xs.size = 64)
    (hd : EWsAt st.dmem b xs.toList) {R : BitVec 64 → Prop} (hs : SameOutside st.dmem st'.dmem R)
    (hR : ∀ q, R q → InRange (stackBelow m0 keccakOpenStack) keccakOpenStack q ∨ ¬InRange b 1024 q) :
    EWsAt st'.dmem b xs.toList := by
  have ha := pre_areas h
  refine NativeRustcVm.BytesAt.of_sameOutside hd hs fun i hi hq ↦ ?_
  rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hn] at hi
  have hp := NativeRustcVm.inRange_add (a := b) hi (by decide : 16 * 64 ≤ 2 ^ 64)
  rcases hR _ hq with hq' | hq'
  · exact NativeRustcVm.Apart.not_inRange (Areas.apart_stack ha hr) (Areas.ok ha (Or.inl hr)).2
      (noWrap_stackBelow h.1) (hin _ hp) hq'
  · exact hq' hp

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
