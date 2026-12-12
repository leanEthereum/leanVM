module

public import NativeRustcVmArm.KeccakGkr.Common
public import NativeRustcVmArm.KeccakGkr.FirstClaim.Exec
public import NativeRustcVmArm.Spec.Arrays
public import NativeVm.Math.Keccak.FirstClaim

/-!
# `first_claim`: the body's context

The entry's arguments (`outA` the result, `wtsA` the bit weights, `fbA` the frame), the body
(`Body`: the 944-byte frame, the result and the bit weights written), and the slices a call reads:
an argument's elements (`arg_slice`), the frame's locals (`local_readable`, `local_offStack`),
the two apart (`arg_local_apart`).
-/

namespace NativeRustcVmArm.KeccakGkr.FirstClaim

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model
open NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open NativeRustcVm (Region)
open NativeRustcVm.KeccakGkr (claimBytes weightsBytes)

@[expose] public section

/-- The result. -/
abbrev outA (m0 : MachineData) : BitVec 64 := m0.regs.X0.toBitVec
/-- The bit weights. -/
abbrev wtsA (m0 : MachineData) : BitVec 64 := firstWeights m0
/-- The frame's base. -/
abbrev fbA (m0 : MachineData) : BitVec 64 := m0.regs.SP.toBitVec - BitVec.ofNat 64 944

/-- The prologue's slots. -/
def slots : List (Nat × XReg) :=
  [(936, .X19), (928, .X20), (920, .X21), (912, .X22), (904, .X23), (896, .X24),
    (888, .X25), (880, .X26), (872, .X27), (864, .X28), (848, .X29), (856, .X30)]

/-- The regions `first_claim` writes. -/
abbrev wsOf (m0 : MachineData) : List Region := [⟨outA m0, 8 + claimBytes⟩, ⟨wtsA m0, weightsBytes⟩]

/-- The regions `first_claim` reads. -/
abbrev rsOf [Labels] (m0 : MachineData) (n : Nat) : List Region :=
  [ewsRegion m0.regs.X1.toBitVec n, ewsRegion m0.regs.X3.toBitVec 1,
    ewsRegion m0.regs.X4.toBitVec 35, outputWindowsRegion, ⟨m0.regs.SP.toBitVec, 16⟩]

/-- The body: the 944-byte frame, the result and the bit weights written. -/
abbrev Body (m0 st : MachineData) : Prop := Frame m0 944 firstClaimStack slots (wsOf m0) st

/-- The entry arguments saved as contiguous words in the frame. -/
def argWords (m0 : MachineData) : List UInt64 :=
  [(firstCommitted m0).c1, m0.regs.X5, m0.regs.X6, (firstCommitted m0).c0, m0.regs.X3,
    m0.regs.X1, m0.regs.X2, m0.regs.X0, m0.regs.X4, UInt64.ofBitVec (firstWeights m0)]

def Args (m0 st : MachineData) : Prop :=
  ∀ i (hi : i < (argWords m0).length),
    NativeRustcVm.WordAt st.dmem (fbA m0 + BitVec.ofNat 64 (16 + 8 * i)) (argWords m0)[i]

end

public section

theorem slots_le : ∀ p ∈ slots, 848 ≤ p.1 ∧ p.1 + 8 ≤ 944 := by decide

theorem slots_le' : ∀ p ∈ slots, p.1 + 8 ≤ 944 := fun p hp ↦ (slots_le p hp).2

theorem all_slots : ∀ r, calleeSaved r = true → r ∉ slots.map (·.2) → r ∈ ([] : List XReg) := by
  intro r hr hn
  exfalso
  apply hn
  cases r <;> simp_all [calleeSaved, slots]

theorem stack_eq : firstClaimStack = 1648 := rfl

variable [Labels] {inst segment output : Array EW} {m0 st : MachineData}

theorem pre_areas (hpre : FirstClaimPre inst segment output m0) :
    Areas m0 firstClaimStack (wsOf m0) (rsOf m0 inst.size) :=
  hpre.2.2.2.2.2.2.2.2.2.2

theorem wsOff (hpre : FirstClaimPre inst segment output m0) :
    WsOff m0 firstClaimStack (wsOf m0) :=
  wsOff_of_areas (pre_areas hpre) hpre.1

/-- **An argument's elements** in a body: a slice a callee using `n` bytes of stack reads. -/
theorem arg_slice (hpre : FirstClaimPre inst segment output m0) (hb : Body m0 st)
    {a : BitVec 64} {xs : Array EW} (hr : ewsRegion a xs.size ∈ rsOf m0 inst.size)
    (hx : NativeRustcVm.EWsAt m0.dmem a xs.toList) {n : Nat} (hn : 944 + n ≤ firstClaimStack)
    {x l : UInt64} (hxa : x.toBitVec = a) (hl : l.toNat = xs.size) :
    SliceOk st x l n ∧ slice st x l = xs := by
  have hA := pre_areas hpre
  have hS := hpre.1
  have hok := Areas.ok hA (Or.inr hr)
  have hst := NativeRustcVm.Apart.symm (Areas.stack_rs hA hr)
  have hx' : NativeRustcVm.EWsAt st.dmem a xs.toList := by
    have := hb.bytesAt hA hS hr (o := 0) (bs := xs.toList.flatMap NativeRustcVm.ewBytes) (by
      rw [length_flatMap_ewBytes, Array.length_toList]; show 0 + 16 * xs.size ≤ 16 * xs.size; omega)
      (by rw [NativeRustcVm.addr_add_zero]; exact hx)
    rwa [NativeRustcVm.addr_add_zero] at this
  refine ⟨⟨by rw [hxa, hl]; exact ⟨Mapped.kept' hok.1 hb.kept, hok.2⟩,
    by rw [hxa, hl]; exact hb.apart_callee hS hn hst⟩, ?_⟩
  unfold slice
  rw [hxa, hl]
  have := NativeRustcVm.ewsOf_of_ewsAt hx'
  rw [Array.length_toList] at this
  rw [this, Array.toArray_toList]

/-- **The frame's locals** below the slots are data memory and do not wrap. -/
theorem local_readable (hpre : FirstClaimPre inst segment output m0) (hb : Body m0 st)
    {o n : Nat} (hon : o + n ≤ 944) :
    Readable st (fbA m0 + BitVec.ofNat 64 o) n := by
  obtain ⟨hmap, hnw, -⟩ := frame_ok hpre.1 (show 944 ≤ firstClaimStack by decide)
  have := sub_ok (show Region.Ok m0.dmem ⟨fbA m0, 944⟩ from ⟨hmap, hnw⟩) hon
  exact ⟨Mapped.kept' this.1 hb.kept, this.2⟩

/-- **The frame's locals** are apart from a callee's stack. -/
theorem local_offStack (hpre : FirstClaimPre inst segment output m0) (hb : Body m0 st)
    {o n s : Nat} (ho : o ≤ 944) (hs : 944 + s ≤ firstClaimStack) :
    OffStack st (fbA m0 + BitVec.ofNat 64 o) n s := by
  have hS := hpre.1
  have hN : firstClaimStack ≤ m0.regs.SP.toBitVec.toNat := hS.2.1
  have hfb := (frame_ok hS (show 944 ≤ firstClaimStack by decide)).2.2
  have hSP := m0.regs.SP.toBitVec.isLt
  unfold OffStack Apart stackBelow
  right
  rw [hb.sp, toNat_sub_ofNat (by rw [hfb]; omega),
    toNat_add_ofNat' (show (fbA m0).toNat + o < 2 ^ 64 by rw [hfb]; omega), hfb]
  omega

/-- **An argument's region and a frame local** are apart. -/
theorem arg_local_apart (hpre : FirstClaimPre inst segment output m0) {r : Region}
    (hr : r ∈ rsOf m0 inst.size) {o n : Nat} (hon : o + n ≤ 944) :
    Apart r.addr r.size (fbA m0 + BitVec.ofNat 64 o) n := by
  have hA := pre_areas hpre
  have hS := hpre.1
  have hN : firstClaimStack ≤ m0.regs.SP.toBitVec.toNat := hS.2.1
  have hfb := (frame_ok hS (show 944 ≤ firstClaimStack by decide)).2.2
  have hSP := m0.regs.SP.toBitVec.isLt
  have hap := Areas.stack_rs hA hr
  have hnw := (Areas.ok hA (Or.inr hr)).2
  unfold Apart stackBelow at hap
  unfold NativeRustcVm.NoWrap at hnw
  rw [toNat_sub_ofNat hN] at hap
  unfold Apart
  rw [toNat_add_ofNat' (show (fbA m0).toNat + o < 2 ^ 64 by rw [hfb]; omega), hfb]
  rw [stack_eq] at hap hN
  omega

/-- An argument's elements `o` to `o + l` in a body: readable, apart from a callee's stack, what
`ewsOf` reads there. -/
theorem arg_sub (hpre : FirstClaimPre inst segment output m0) (hb : Body m0 st)
    {a : BitVec 64} {xs : Array EW} (hr : ewsRegion a xs.size ∈ rsOf m0 inst.size)
    (hx : NativeRustcVm.EWsAt m0.dmem a xs.toList) {o l : Nat} (hol : o + l ≤ xs.size) {n : Nat}
    (hn : 944 + n ≤ firstClaimStack) :
    Readable st (a + BitVec.ofNat 64 (16 * o)) (16 * l) ∧
      OffStack st (a + BitVec.ofNat 64 (16 * o)) (16 * l) n ∧
      NativeRustcVm.ewsOf st.dmem (a + BitVec.ofNat 64 (16 * o)) l = (xs.toList.drop o).take l := by
  have hA := pre_areas hpre
  have hS := hpre.1
  have hok := Areas.ok hA (Or.inr hr)
  have hx' : NativeRustcVm.EWsAt st.dmem a xs.toList := by
    have := hb.bytesAt hA hS hr (o := 0) (bs := xs.toList.flatMap NativeRustcVm.ewBytes) (by
      rw [length_flatMap_ewBytes, Array.length_toList]; show 0 + 16 * xs.size ≤ 16 * xs.size; omega)
      (by rw [NativeRustcVm.addr_add_zero]; exact hx)
    rwa [NativeRustcVm.addr_add_zero] at this
  have hsub := sub_ok hok (o := 16 * o) (n := 16 * l) (by show _ ≤ 16 * xs.size; omega)
  refine ⟨⟨Mapped.kept' hsub.1 hb.kept, hsub.2⟩, ?_, ?_⟩
  · have hst : Apart (stackBelow m0 firstClaimStack) firstClaimStack a (16 * xs.size) :=
      Areas.stack_rs hA hr
    have hN : firstClaimStack ≤ m0.regs.SP.toBitVec.toNat := hS.2.1
    have hnw : a.toNat + 16 * xs.size ≤ 2 ^ 64 := hok.2
    have hsp' : st.regs.SP.toBitVec.toNat = m0.regs.SP.toBitVec.toNat - 944 :=
      hb.sp_toNat hS (by decide)
    unfold Apart stackBelow at hst
    rw [toNat_sub_ofNat hN] at hst
    unfold OffStack Apart stackBelow
    rw [stack_eq] at hst hN hn
    rw [toNat_sub_ofNat (by rw [hsp']; omega), hsp']
    rcases Nat.lt_or_ge (a.toNat + 16 * o) (2 ^ 64) with hlt | hge
    · rw [toNat_add_ofNat' hlt]; omega
    · have e : (a + BitVec.ofNat 64 (16 * o)).toNat = 0 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 16 * o < 2 ^ 64 by omega),
          show a.toNat + 16 * o = 2 ^ 64 by omega, Nat.mod_self]
      rw [e]; omega
  · have := NativeRustcVm.ewsOf_of_ewsAt ((hx'.drop o).take l)
    rwa [List.length_take, List.length_drop, Array.length_toList,
      Nat.min_eq_left (by omega)] at this

/-- The frame and the two incoming stack arguments above it are data memory. -/
theorem frame_word_ok (hpre : FirstClaimPre inst segment output m0) :
    Mapped m0.dmem (fbA m0) 960 ∧ NoWrap (fbA m0) 960 := by
  have hS := hpre.1
  obtain ⟨hmap, hnw, hfb⟩ := frame_ok hS (show 944 ≤ firstClaimStack by decide)
  have hw := Areas.ok (pre_areas hpre) (r := ⟨m0.regs.SP.toBitVec, 16⟩) (Or.inr (by simp))
  have e : fbA m0 + BitVec.ofNat 64 944 = m0.regs.SP.toBitVec := by
    unfold fbA; exact BitVec.sub_add_cancel _ _
  refine ⟨show Mapped m0.dmem (fbA m0) (944 + 16) from
    NativeRustcVm.mapped_append_iff.mpr ⟨hmap, e ▸ hw.1⟩, ?_⟩
  have h16 : m0.regs.SP.toBitVec.toNat + 16 ≤ 2 ^ 64 := hw.2
  unfold NoWrap
  rw [hfb]
  have : 944 ≤ m0.regs.SP.toBitVec.toNat := Nat.le_trans (by decide) hS.2.1
  omega


/-- **A frame local kept** by a change in a callee's stack below the body's SP, in the written
regions and in the frame's bytes `o'` to `o' + n'` apart from it. -/
theorem local_keep' (hpre : FirstClaimPre inst segment output m0) (hb : Body m0 st)
    {st' : MachineData} {o n o' n' : Nat} {bs : List UInt8}
    (h : NativeRustcVm.BytesAt st.dmem (fbA m0 + BitVec.ofNat 64 o) bs) (ho : o + bs.length ≤ 944)
    (hn : n < 2 ^ 63) (ho' : o' + n' ≤ 944) (hdis : o + bs.length ≤ o' ∨ o' + n' ≤ o)
    {R : BitVec 64 → Prop} (hs : SameOutside st.dmem st'.dmem R)
    (hR : ∀ p, R p → InRange (stackBelow st n) n p ∨ NativeRustcVm.InAny (wsOf m0) p ∨
      InRange (fbA m0 + BitVec.ofNat 64 o') n' p) :
    NativeRustcVm.BytesAt st'.dmem (fbA m0 + BitVec.ofNat 64 o) bs :=
  NativeRustcVm.BytesAt.of_sameOutside h hs fun i hi hRp ↦ by
    rw [NativeRustcVm.addr_add_add] at hRp
    rcases hR _ hRp with h' | h' | h'
    · unfold stackBelow at h'
      rw [hb.sp] at h'
      exact not_inRange_below (by omega) h'
    · exact slot_not hpre.1 (by decide) (wsOff hpre) (show o + i < 944 by omega) h'
    · unfold InRange at h'
      rw [show fbA m0 + BitVec.ofNat 64 (o + i) - (fbA m0 + BitVec.ofNat 64 o') =
        BitVec.ofNat 64 (o + i) - BitVec.ofNat 64 o' by bv_omega, BitVec.toNat_sub,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h'
      omega

/-- **A frame local kept** by a change in a callee's stack below the body's SP and in the
written regions. -/
theorem local_keep (hpre : FirstClaimPre inst segment output m0) (hb : Body m0 st)
    {st' : MachineData} {o n : Nat} {bs : List UInt8}
    (h : NativeRustcVm.BytesAt st.dmem (fbA m0 + BitVec.ofNat 64 o) bs) (ho : o + bs.length ≤ 944)
    (hn : n < 2 ^ 63) {R : BitVec 64 → Prop} (hs : SameOutside st.dmem st'.dmem R)
    (hR : ∀ p, R p → InRange (stackBelow st n) n p ∨ NativeRustcVm.InAny (wsOf m0) p) :
    NativeRustcVm.BytesAt st'.dmem (fbA m0 + BitVec.ofNat 64 o) bs :=
  local_keep' hpre hb h ho hn (o' := 0) (n' := 0) (by decide) (Or.inr (Nat.zero_le _)) hs
    fun p hp ↦ (hR p hp).elim Or.inl fun h ↦ Or.inr (Or.inl h)

/-- **Elements of a written region kept** by a change in a callee's stack, `n` bytes below a
body's SP, and in the frame's bytes `o'` to `o' + n'`. -/
theorem ws_keep (hpre : FirstClaimPre inst segment output m0) (hb : Body m0 st)
    {st' : MachineData} {w : Region} (hw : w ∈ wsOf m0) {n N o' n' : Nat}
    (hn : 944 + n ≤ firstClaimStack) (ho' : o' + n' ≤ 944) (hN : 16 * N ≤ w.size)
    {f : Nat → EW} (h : ElemsAt st.dmem w.addr f N) {R : BitVec 64 → Prop}
    (hs : SameOutside st.dmem st'.dmem R)
    (hR : ∀ p, R p → InRange (stackBelow st n) n p ∨ InRange (fbA m0 + BitVec.ofNat 64 o') n' p) :
    ElemsAt st'.dmem w.addr f N := by
  have hA := pre_areas hpre
  have hS := hpre.1
  have hok := Areas.ok hA (Or.inl hw)
  have hap := Areas.apart_stack hA hw
  refine h.keep hs (fun p hp hc ↦ NativeRustcVm.Apart.not_inRange hap hok.2 (noWrap_stackBelow hS)
    (show InRange w.addr w.size p by unfold InRange at hp ⊢; omega) ?_)
    (show w.addr.toNat + 16 * N ≤ 2 ^ 64 by
      have := hok.2; unfold NativeRustcVm.NoWrap at this; omega)
  rcases hR p hc with h' | h'
  · exact hb.stack_in hS hn h'
  · exact local_inStack hS (F := 944) (by decide) (lo := 944) (by decide) (inRange_mono h' ho')

/-- **Elements of a written region kept** by a callee using `n` bytes below a body's SP. -/
theorem ws_keep_call (hpre : FirstClaimPre inst segment output m0) (hb : Body m0 st)
    {st' : MachineData} {w : Region} (hw : w ∈ wsOf m0) {n N : Nat}
    (hn : 944 + n ≤ firstClaimStack) (hN : 16 * N ≤ w.size) {f : Nat → EW}
    (h : ElemsAt st.dmem w.addr f N)
    (hs : SameOutside st.dmem st'.dmem (InRange (stackBelow st n) n)) :
    ElemsAt st'.dmem w.addr f N :=
  ws_keep hpre hb hw hn (o' := 0) (n' := 0) (by decide) hN h hs fun _ h ↦ Or.inl h

/-- Saved argument words survive changes below SP or in locations other than the argument area. -/
theorem Args.keep (ha : Args m0 st) (hpre : FirstClaimPre inst segment output m0) (hb : Body m0 st)
    {st' : MachineData} {n o k : Nat} (hn : n < 2 ^ 63) (hok : o + k ≤ 944)
    (hdis : 96 ≤ o ∨ o + k ≤ 16) {R : BitVec 64 → Prop}
    (hs : SameOutside st.dmem st'.dmem R)
    (hR : ∀ p, R p → InRange (stackBelow st n) n p ∨ NativeRustcVm.InAny (wsOf m0) p ∨
      InRange (fbA m0 + BitVec.ofNat 64 o) k p) : Args m0 st' := by
  intro i hi
  have hi' : i < 10 := hi
  refine local_keep' hpre hb (ha i hi) ?_ hn hok ?_ hs hR <;>
    rw [NativeRustcVm.length_wordBytes] <;> omega

omit [Labels] in
theorem Args.load (ha : Args m0 st) (i : Nat) (hi : i < (argWords m0).length) :
    (Env.ofMachine st [(fbA m0, 960)]).load 0 (16 + 8 * i) 8 = (argWords m0)[i].toBitVec :=
  load_word (ha i hi)

theorem body_wf (hpre : FirstClaimPre inst segment output m0) (hb : Body m0 st) :
    (Env.ofMachine st [(fbA m0, 960)]).WF :=
  let ⟨hmap, hnw⟩ := frame_word_ok hpre
  wf_one (Mapped.kept' hmap hb.kept) hnw

theorem body_match (hpre : FirstClaimPre inst segment output m0) (hb : Body m0 st) :
    Match (Env.ofMachine st [(fbA m0, 960)]) bodyS st :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hpre.1 (F := 944) (by decide) rfl, trivial⟩
    (by rw [hb.sp]; simp [Sym.eval]) trivial trivial trivial trivial

end

end NativeRustcVmArm.KeccakGkr.FirstClaim
