module

public import X86.Pilot.NewCall0XChCuts2
public import X86.Pilot.NewCall0XKit2
public import X86.Pilot.NewCall0XKit4

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, through a walk's frame writes

`keepB lim o n`: the walk's ranges (region 0, offsets from `R m`) miss the `n` frame bytes at `SP m + o`; `byte_walk`,
`bytes_walk`, `cw_walk`, `ds_walk` carry such bytes. `yb_walk`: `YB` through a walk writing the frame away from what
it keeps (`ybLim`).
-/

namespace X86.Pilot.NewCall0XChKit

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XChModel
  X86.Pilot.NewCall0XChCuts X86.Cfg

@[expose] public section

/-- The ranges miss the `n` frame bytes at `SP m + o`. -/
def keepB (lim : List (Nat × Nat × Nat)) (o n : Nat) : Bool :=
  decide (16 + o + n ≤ 3392) && lim.all fun p => decide (p.2.2 ≤ 16 + o) || decide (16 + o + n ≤ p.2.1)

/-- What `YB` keeps: `XB`'s words, the hints' header, the tag, the digits at 256 and 896. -/
def ybLim (lim : List (Nat × Nat × Nat)) : Bool :=
  xbLim lim && inF lim &&
    lim.all (fun q => decide (q.2.2 ≤ 3392) && (decide (q.2.2 ≤ 192) || decide (216 ≤ q.2.1))) &&
    keepB lim 80 1 && keepB lim 256 58 && keepB lim 896 58

/-- The walk's writes. -/
abbrev WW (m : MachineData) (lim : List (Nat × Nat × Nat)) (q : BitVec 64) : Prop :=
  ∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2

theorem keepB_of {lim : List (Nat × Nat × Nat)} {o n : Nat} (h : keepB lim o n = true) :
    16 + o + n ≤ 3392 ∧ ∀ p ∈ lim, p.2.2 ≤ 16 + o ∨ 16 + o + n ≤ p.2.1 := by
  simp only [keepB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  exact h

/-- A shift by a literal, as a product. -/
theorem shlN (a : Nat) {s : Nat} (hs : s < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (a * 2 ^ s) := by
  have e : ∀ g < 64, g % 2 ^ 64 % 2 ^ 8 &&& 63 = g := by decide
  have hc : shiftCount .W64 (BitVec.ofNat 64 s) = s := by
    simp only [shiftCount, low, shiftMask, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      show Width.W8.bits = 8 from rfl]
    exact e s hs
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mul_mod]

section
variable [AllocModel] {m : MachineData}

/-- **A frame word the ranges miss**, kept. -/
theorem word_walk (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (WW m lim)) {o : Nat} (hl : keepB lim o 8 = true) :
    word d' (SP m + BitVec.ofNat 64 o) = word d (SP m + BitVec.ofNat 64 o) := by
  obtain ⟨hn, hl⟩ := keepB_of hl
  refine hf.word fun j hj => ?_
  rintro ⟨p, hp, h1, h2⟩
  rw [sp_add, r_off hpre (by omega)] at h1 h2
  have := hl p hp
  omega

/-- **Frame bytes the ranges miss**, kept. -/
theorem bytes_walk (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (WW m lim)) {o n : Nat} (hl : keepB lim o n = true) :
    ∀ j < n, d'.get? (SP m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
      d.get? (SP m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  obtain ⟨hn, hl⟩ := keepB_of hl
  intro j hj
  rw [sp_add]
  refine hf _ ?_
  rintro ⟨p, hp, h1, h2⟩
  rw [r_off hpre (by omega)] at h1 h2
  have := hl p hp
  omega

theorem byte_walk (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (WW m lim)) {o : Nat} (hl : keepB lim o 1 = true) :
    d'.get? (SP m + BitVec.ofNat 64 o) = d.get? (SP m + BitVec.ofNat 64 o) := by
  obtain ⟨hn, hl⟩ := keepB_of hl
  rw [sp_r]
  refine hf _ ?_
  rintro ⟨p, hp, h1, h2⟩
  rw [r_off hpre (by omega)] at h1 h2
  have := hl p hp
  omega

theorem cw_walk (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (WW m lim)) {o : Nat} (hl : keepB lim o 58 = true) {x : BitVec 128}
    (h : CwAt d (SP m + BitVec.ofNat 64 o) x) : CwAt d' (SP m + BitVec.ofNat 64 o) x := fun j hj =>
  (bytes_walk hpre hf hl j hj).trans (h j hj)

/-- 16-byte values at `SP m + o` through ranges missing their `16 n` bytes. -/
theorem ds_walk (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (WW m lim)) {o n : Nat} (hl : keepB lim o (16 * n) = true) {v : Nat → List UInt8}
    (h : DsAt d (SP m + BitVec.ofNat 64 o) n v) : DsAt d' (SP m + BitVec.ofNat 64 o) n v := fun j hj => by
  rw [← h j hj]
  obtain ⟨hn, hl⟩ := keepB_of hl
  unfold bytesOf
  refine List.map_congr_left fun t ht => congrArg (fun o => Option.getD o 0) (hf _ ?_)
  have ht := List.mem_range.mp ht
  rintro ⟨p, hp, h1, h2⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, sp_add, r_off hpre (by omega)] at h1 h2
  have := hl p hp
  omega

variable [XHostV]

/-- `YB` with the same memory. -/
theorem yb_dmem {i : Nat} {d0 : DataMem} {f : Nat} {st st' : MachineState} (h : YB m i d0 f st)
    (he : st'.data.dmem = st.data.dmem) (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = SP m) :
    YB m i d0 f st' := by
  exact ⟨⟨xb_dmem h.xh.xb he hdf hsp, by rw [he]; exact h.xh.h⟩, by rw [he]; exact h.ws, h.ok,
    by rw [he]; exact h.tag, by rw [he]; exact h.cw1, by rw [he]; exact h.cw2, h.lt⟩

/-- **`YB` through a walk** writing the frame away from what it keeps. -/
theorem yb_walk [Labels] (hpre : Pre m) {i : Nat} {d0 : DataMem} {f f' : Nat} {st st' : MachineState}
    (h : YB m i d0 f st) {Rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine st.data Rs (fun _ => 0) ret) S st'.data)
    (hwf : (Env.ofMachine st.data Rs (fun _ => 0) ret).WF) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hr : Rs[0]? = some (R m, 3392)) (hl : ybLim lim = true)
    (ht : tblLim (tbF m i) lim = true) (hrsp : rspOf st'.data = SP m) (hf' : f' < 3) : YB m i d0 f' st' := by
  simp only [ybLim, Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨hx, hi⟩, hh⟩, h80⟩, h256⟩, h896⟩ := hl
  have hfr := frR hm hwf hw hr (List.all_eq_true.mpr fun q hq => by
    have := List.all_eq_true.mp hi q hq
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact beq_iff_eq.mpr this.1)
  have hB := xb_walk hpre h.xh.xb hm hwf hw hr hx hrsp
  exact ⟨⟨hB, hat_walk hpre h.xh.xb h.xh.h hfr hh (live_walk hpre hfr hi)⟩, ws_walk hpre h.ws hfr ht, h.ok,
    (byte_walk hpre hfr h80).trans h.tag, cw_walk hpre hfr h256 h.cw1, cw_walk hpre hfr h896 h.cw2, hf'⟩

end

end

end X86.Pilot.NewCall0XChKit
