module

public import X86.Pilot.EqSumsEqPre
public import X86.Pilot.EqSumsIface
public meta import X86.Code.F.Multilinear_eq_sums_30834eaa
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: the entry to `eq_table(lo)`'s return

`entry`: walk `w0` (the pushes, the output and the columns' slice stored) to `eq_table(&point[..lo_bits])` into the
frame's slot at 104, then `A21`. `frame_keep`: frame words above `B + 16` through a callee.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums_30834eaa

@[expose] public section

section
variable [AllocModel]

/-- The frame apart from the registry. -/
theorem frameG {D : Nat} {m : MachineData} (hs : Stk (fr D) m) : Apart (B m) 336 base size := by
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  exact (win_apart hs hs.wG.symm (by omega_only [hW, hB, hsp, fr_eq D]) (by omega_only [hB, hsp, fr_eq D])).symm

/-- **Frame words above `B + 16` through a callee** whose change outside `X` lies in `Lw`, the registry and what was
not data memory. -/
theorem frame_keep {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d d' : DataMem} (hk : Kept m.dmem d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' (fun q => X q ∨ Lw D m q ∨ InRange base size q ∨ d.get? q = none))
    {l : List (Nat × BitVec 64)} (hl : l.all (fun p => decide (16 ≤ p.1) && decide (p.1 + 8 ≤ 336)) = true)
    (hX : ∀ p ∈ l, ∀ i < 8, ¬X (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i)) (h : WordsAt d (B m) l) :
    WordsAt d' (B m) l :=
  h.keep hf fun p hp i hi hx => by
    have hq := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
    have hBm := frameM hs hk
    have w0 := hs.wNw
    have bg := base_nw (self := ‹AllocModel›)
    have hG := frameG hs
    unfold NoWrap at w0 bg
    unfold Apart at hG
    have ha : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (B m).toNat + p.1 + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rcases hx with c | c | c | c
    · exact hX p hp i hi c
    · unfold Lw at c
      rw [inRange_iff (by omega_only [w0]), ha] at c
      omega_only [c, hW, hB, hsp, fr_eq D, hq]
    · rw [inRange_iff bg, ha] at c
      omega_only [c, hG, hq, hi]
    · have := hBm.1 (p.1 + i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, c] at this
      exact absurd this (by decide)

/-- A walk writing only the frame below the pushes: the stack only, the registry kept. -/
theorem walk_fr [Labels] {D : Nat} {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st : MachineState} (hs : Stk (fr D) m)
    (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) {sz : Nat} (hr : R[0]? = some (B m, sz))
    (hl : lim.all (fun p => p.1 == 0) = true)
    (hl2 : lim.all (fun q => decide (0 ≤ q.2.1) && decide (q.2.2 ≤ 328)) = true) :
    SameOutside d.dmem st.data.dmem (InRange (W (fr D) m) (stack + fr D)) ∧
      ∀ q, live st.data.dmem q = live d.dmem q := by
  have hf := fr0 hs (frR hm hwf hw (r := 0) hr hl) hl2
  have w0 := hs.wNw
  have bg := base_nw (self := ‹AllocModel›)
  have gw := hs.wG
  unfold NoWrap at w0 bg
  unfold Apart at gw
  exact ⟨hf, live_eq hf fun i hi h => by
    rw [inRange_iff (by omega_only [w0]), toNat_add_ofNat _ _ (by omega_only [bg, hi])] at h
    omega_only [h, gw, hi]⟩

/-- `Fm` through a walk writing only the frame below the pushes. -/
theorem fm_walk [Labels] {D : Nat} {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st : MachineState} (hs : Stk (fr D) m) (hfm : Fm D m d)
    (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) {sz : Nat} (hr : R[0]? = some (B m, sz))
    (hav : wordsAvoid (ws m) 0 sz lim = true) (hl : lim.all (fun p => p.1 == 0) = true)
    (hl2 : lim.all (fun q => decide (0 ≤ q.2.1) && decide (q.2.2 ≤ 328)) = true) : Fm D m st.data := by
  obtain ⟨hf, hlv⟩ := walk_fr hs hm hwf hw hr hl hl2
  exact ⟨CallFrame.walk1 hfm.cf hm hwf hw hr hav hl, (hfm.fr.trans hf).mono fun q h => h.elim id (.inl ·),
    fun q hq => (hlv q).trans (hfm.lvo q hq)⟩

/-- A block's bytes outside the stack below the return address. -/
theorem Bk.notW {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d : DataMem} {p : BitVec 64} {n : Nat}
    (hb : Bk m d p n) {i : Nat} (hi : i < n) : ¬InRange (W (fr D) m) (stack + fr D) (p + BitVec.ofNat 64 i) := by
  have w0 := hs.wNw
  have aW : Apart p n (W (fr D) m) (stack + fr D + 8) :=
    AllocZeroed.fresh_apart hb.fresh (by omega) hs.wMap (by omega) hs.wNw
  exact not_inRange_of_apart (aW.mono (Nat.le_refl _) (by omega)) hb.fresh.1 (w0.mono (by omega)) hi

/-- A block's bytes outside a part of the frame. -/
theorem Bk.notFrame {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d : DataMem} {p : BitVec 64} {n : Nat}
    (hb : Bk m d p n) {o k : Nat} (hok : o + k ≤ 336) {i : Nat} (hi : i < n) :
    ¬InRange (B m + n64 o) k (p + BitVec.ofNat 64 i) := by
  have hBm := frameM hs (Kept.refl m.dmem)
  have aB : Apart p n (B m) 336 := AllocZeroed.fresh_apart hb.fresh (by omega) hBm.1 (by decide) hBm.2
  have hBn := hBm.2
  unfold NoWrap at hBn
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0; unfold InRange; omega
  · exact not_inRange_of_apart (frame_apart_out aB.symm hBm.2 hok hk).symm hb.fresh.1
      ((frame_part hBm.1 hBm.2 (Kept.refl _) hok hk).2) hi
end

end

end X86.Pilot.EqSums
