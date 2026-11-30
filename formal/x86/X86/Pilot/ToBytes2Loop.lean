module

public import X86.Pilot.ToBytes2Kit

/-!
# `AggregateClaims::to_bytes`: the loops

`Mid` through a walk writing only region 0 off the header and the caller's words (`Mid.walk`); the cuts (`AtC`) and
the loops' heads (`Head`); a turn of either loop (`turn`): the pair's key copied through the frame and appended, then
its message appended from the slice.
-/

namespace X86.Pilot.ToBytes2

open X86.Sym X86.Code.F.To_bytes_2 X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Cfg
  X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel]

/-- **The vector through a change** of bytes that were data memory at the entry, off the header and the registry. -/
theorem VecOk.keep {m : MachineData} {d d' : DataMem} {bs : List UInt8} (h : Pre m) (hv : VecOk m d bs)
    (hk : Kept m.dmem d') (hk2 : Kept d d') {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hh : ∀ j < 24, ¬X (V m + BitVec.ofNat 64 j)) (hX : ∀ q, X q → (m.dmem.get? q).isSome)
    (hg : ∀ j < size, ¬X (base + BitVec.ofNat 64 j)) : VecOk m d' bs := by
  have hd := hv.hdr
  have hc : capW d' (V m) = capW d (V m) := by unfold capW; rw [hf.word fun j hj => hh j (by omega)]
  have hp : ptrW d' (V m) = ptrW d (V m) := by
    unfold ptrW
    exact hf.word fun j hj => by rw [← add_ofNat_add]; exact hh _ (by omega)
  have hl : lenW d' (V m) = lenW d (V m) := by
    unfold lenW
    rw [hf.word fun j hj => by rw [← add_ofNat_add]; exact hh _ (by omega)]
  have hb : ∀ i < capW d (V m), ¬X (ptrW d (V m) + BitVec.ofNat 64 i) := fun i hi hx => by
    have := hX _ hx
    rw [hv.fresh i hi] at this
    exact absurd this (by decide)
  have hlv := live_eq hf hg
  have hco := hd.capOk
  have hle := hd.lenle
  refine vecOk_of h hv hk (L := bs.length) (by rw [hl]; exact hv.len) (by rw [hc, ← hv.len]; exact hle)
    (by rw [hc]; omega) (fun h0 => ?_) (by rw [hc, hp]; exact hv.fresh) rfl ?_
  · rw [hc] at h0 ⊢
    rw [hp, hlv]
    obtain ⟨o1, o2, o3, o4, o5, -, -⟩ := hd.own h0
    simp only [Nat.mul_one] at o2 o3 o4 o5
    exact ⟨o1, o2, o3.of_kept hk2, o4, o5⟩
  · rw [hp]
    refine (bytesOf_congr hf fun i hi => hb i ?_).trans hv.bytes
    have := hv.len
    rw [← this] at hi
    omega

/-- The header's offsets, as entries `wordsAvoid` checks a walk's writes against. -/
def hdrW : List (Nat × BitVec 64) := [(24, 0), (32, 0), (40, 0)]

/-- **`Mid` through a walk** writing only region 0 below the return address, off the header and the caller's
words. -/
theorem Mid.walk [Labels] {m d : MachineData} {bs : List UInt8} (h : Pre m) (hM : Mid m bs d)
    {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hr : R[0]? = some (B m, 192))
    (hl : lim.all (fun p => p.1 == 0 && decide (p.2.2 ≤ 184)) = true)
    (hav : wordsAvoid (ws m ++ hdrW) 0 192 lim = true) : Mid m bs st.data := by
  have hl0 : lim.all (fun p => p.1 == 0) = true := List.all_eq_true.mpr fun p hp => by
    have := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true] at this
    exact this.1
  have hws : wordsAvoid (ws m) 0 192 lim = true := by
    unfold wordsAvoid at hav ⊢
    rw [List.all_append, Bool.and_eq_true] at hav
    exact hav.1
  have hf := frR hm hwf hw hr hl0
  obtain ⟨hW, hB, hE, -⟩ := geo h
  obtain ⟨fM, fN, fG⟩ := frame_ok h (Kept.refl m.dmem)
  have h0 := h.sp
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at fN b0
  unfold Apart at fG
  have hk2 : Kept d.dmem st.data.dmem := hm.kept hwf
  have hk : Kept m.dmem st.data.dmem := hM.cf.kept.trans hk2
  have hlo : ∀ q : BitVec 64, (∃ p ∈ lim, (B m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B m).toNat + p.2.2) →
      (B m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 184 := fun q ⟨p, hp, h1, h2⟩ => by
    have := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    omega
  have hv : VecOk m st.data.dmem bs := by
    refine hM.vec.keep h hk hk2 hf (fun j hj hx => ?_) (fun q hq => ?_) (fun j hj hx => ?_)
    · obtain ⟨p, hp, h1, h2⟩ := hx
      have hlp := List.all_eq_true.mp hl p hp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlp
      have hV : (V m).toNat = (B m).toNat + 24 := by unfold V; rw [toNat_add_ofNat _ _ (by omega)]
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
      unfold wordsAvoid at hav
      have e1 := List.all_eq_true.mp hav (24, 0) (by simp [hdrW])
      have e2 := List.all_eq_true.mp hav (32, 0) (by simp [hdrW])
      have e3 := List.all_eq_true.mp hav (40, 0) (by simp [hdrW])
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at e1 e2 e3
      have f1 := e1.2 p hp
      have f2 := e2.2 p hp
      have f3 := e3.2 p hp
      omega
    · obtain ⟨h1, h2⟩ := hlo q hq
      have e : q = B m + BitVec.ofNat 64 (q.toNat - (B m).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      rw [e]
      exact fM _ (by omega)
    · obtain ⟨h1, h2⟩ := hlo _ hx
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
      omega
  refine ⟨CallFrame.walk1 hM.cf hm hwf hw hr hws hl0, hv, (hM.fr.trans hf).mono fun q hq => ?_⟩
  rcases hq with hq | hq
  · exact hq
  · obtain ⟨h1, h2⟩ := hlo q hq
    exact .inl ((winR h).mpr ⟨by omega, by omega⟩)

end

section
variable [AllocModel] [XHost]

/-- At the cut `e`: RSP at the frame's base, the vector holding `bs`. -/
structure AtC (k : Nat) (m : MachineData) (bs : List UInt8) (e : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + e)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  mid : Mid m bs st.data

/-- A scheme's pairs: data memory at the entry, not wrapping, apart from the window and the registry. -/
structure Pairs (m : MachineData) (p : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem p (64 * n)
  nw : NoWrap p (64 * n)
  w : n ≠ 0 → Apart p (64 * n) (Wc m) (stack + 432)
  g : n ≠ 0 → Apart p (64 * n) base size

/-- **A loop's head** `h` at pair `i` of the `n` from `p`, the vector holding `pre` then the first `i` pairs. -/
structure Head (k : Nat) (m : MachineData) (pre : List UInt8) (p : BitVec 64) (n h i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + h)
  lt : i < n
  r15 : reg st.data .r15 = p + BitVec.ofNat 64 (64 * i)
  rbx : reg st.data .rbx = p + BitVec.ofNat 64 (64 * n)
  r12 : reg st.data .r12 = B m + BitVec.ofNat 64 128
  r13 : reg st.data .r13 = B m + BitVec.ofNat 64 24
  r14 : reg st.data .r14 = B m + BitVec.ofNat 64 64
  rbp : reg st.data .rbp = B m + BitVec.ofNat 64 96
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  mid : Mid m (pre ++ bytesOf m.dmem p (64 * i)) st.data

end

end

end X86.Pilot.ToBytes2
