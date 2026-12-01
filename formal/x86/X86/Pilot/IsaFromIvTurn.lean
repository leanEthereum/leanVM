module

public import X86.Pilot.IsaFromIvHead
public import X86.Pilot.SdVec

/-!
# `Program::from`: an IV turn's call

From the IV loop's head at word `w` (`AtV`): `stacked[w]` copied into the frame, `spec_extend` (through `PostLv`) of its
eight bytes, back at 226 (`AtR`) with the vector holding the first `w + 1` words' bytes. `Mid.walk0`: `Mid` through a
walk writing region 0 below the vector's header, off the caller's words.
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Code.F.From_3aa22174
open X86.Pilot.Sd (vecOk_keep extCallLv)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **`Mid` through a walk** writing region 0 from 8 to the vector's header, off the caller's words. -/
theorem Mid.walk0 {m d2 d : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} {bs : List UInt8} (hpre : Pre m)
    (hfull : M1 m P cur d2) (hM : Mid G (ws2 m P) (vm m d2) bs d) {R : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hr : R[0]? = some (B G m, 464))
    (hl : lim.all (fun p => p.1 == 0 && decide (8 ≤ p.2.1) && decide (p.2.2 ≤ 280)) = true)
    (hav : wordsAvoid (ws2 m P) 0 464 lim = true) : Mid G (ws2 m P) (vm m d2) bs st.data := by
  have hl0 : lim.all (fun p => p.1 == 0) = true := List.all_eq_true.mpr fun p hp => by
    have := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true] at this
    exact this.1.1
  have hf := frR hm hwf hw hr hl0
  have hk := hm.kept hwf
  have g := geo hpre.sp hpre.al hpre.kNw
  have hB := g.hB
  have h0 := g.h0
  have e0 := g.e0
  have hW := wcN (d := d2) hpre
  obtain ⟨fM, fN, fG⟩ := Pre.fr0 hpre hfull.cf.kept
  have fG' := fG
  have fN' := fN
  unfold Apart at fG'
  unfold NoWrap at fN'
  have b0 := base_nw (self := ‹AllocModel›)
  have hX : ∀ q : BitVec 64,
      (∃ p ∈ lim, (B G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B G m).toNat + p.2.2) →
      InRange (Wc G (vm m d2)) (stack + G.c + 256) q ∧ ((vm m d2).dmem.get? q).isSome ∧
        ¬InRange (V G (vm m d2)) 24 q ∧ ¬InRange base size q := fun q ⟨p, hp, h1, h2⟩ => by
    have := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨-, l1⟩, l2⟩ := this
    have hq : q = B G m + BitVec.ofNat 64 (q.toNat - (B G m).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [bo hpre (by omega_only [h1, h2, l2])]
      omega_only [h1]
    refine ⟨?_, ?_, fun hv => ?_, fun hg => ?_⟩
    · rw [inRange_iff (by omega_only [hW, h0, e0, G_c])]
      omega_only [h1, h2, l1, l2, hW, hB, h0, G_c]
    · rw [hq]
      exact fM _ (by omega_only [h1, h2, l2])
    · rw [show V G (vm m d2) = B G m + BitVec.ofNat 64 280 from rfl,
        inRange_iff (by rw [bo hpre (by decide)]; omega_only [fN']), bo hpre (by decide)] at hv
      omega_only [hv, h2, l2]
    · rw [inRange_iff b0] at hg
      omega_only [hg, h1, h2, l2, fG']
  exact ⟨hM.cf.walk hm hwf hw hr hav fun q hq hne => absurd (beq_iff_eq.mp (List.all_eq_true.mp hl0 q hq)) hne,
    vecOk_keep hM.vec hf hk fun q hq => (hX q hq).2,
    (hM.fr.trans hf).mono fun q hq => hq.elim id fun hq => .inl (hX q hq).1⟩

/-- `ByteVecKit`'s window is inside the stack. -/
theorem wc_inK {m d : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (Wc G (vm m d)) (stack + G.c + 256) q) :
    InRange (K m) (stack + 1800) q := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have hK := g.hK
  have h0 := g.h0
  have e0 := g.e0
  have hW := wcN (d := d) hpre
  rw [inRange_iff (by omega_only [hW, h0, e0, G_c])] at h
  rw [inK_iff hpre]
  omega_only [h, hW, hK, h0, G_c]

/-- **Back from an IV turn's `spec_extend`** (226): the vector holding the first `w + 1` words' bytes. -/
structure AtR (k : Nat) (m : MachineData) (P : BitVec 64) (d2 : MachineData) (w : Nat) (st : MachineState) :
    Prop where
  ip : st.pc = Host.addrOf (k + 226)
  lt : w < 16 * nOf m
  rsp : rspOf st.data = B G m + BitVec.ofNat 64 16
  rbx : reg st.data .rbx = BitVec.ofNat 64 (8 * w)
  rbp : reg st.data .rbp = B G m + BitVec.ofNat 64 144
  r12 : reg st.data .r12 = B G m + BitVec.ofNat 64 280
  r13 : reg st.data .r13 = B G m + BitVec.ofNat 64 152
  r14 : reg st.data .r14 = P
  r15 : reg st.data .r15 = BitVec.ofNat 64 (128 * nOf m)
  full : M1 m P (curF m (nOf m) 0) d2
  mid : Mid G (ws2 m P) (vm m d2) (ivB m (w + 1)) st.data
  lv : ∀ q, (d2.dmem.get? q).isSome → live st.data.dmem q = live d2.dmem q

omit [AllocModel] in
/-- The IV's bytes one word on. -/
theorem ivB_succ (m : MachineData) {w : Nat} (hw : w < 16 * nOf m) :
    ivB m (w + 1) = ivB m w ++ le8 (stv m.dmem (gpD m.dmem) (progP m) (nOf m) w) := by
  unfold ivB stk stackedL
  rw [List.take_add_one, List.flatMap_append, List.append_assoc]
  congr 2
  rw [List.getElem?_map, List.getElem?_range hw]
  simp

omit [AllocModel] in
theorem ivB_len (m : MachineData) (w : Nat) : (ivB m w).length ≤ 9 + 8 * w := by
  unfold ivB
  rw [List.length_append, show tagB.length = 9 from rfl, List.length_flatMap]
  have h : ∀ l : List (BitVec 64), (l.map fun x => (le8 x).length).sum = 8 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons]
      simp only [le8, List.length_map, List.length_range]
      omega
  rw [h, List.length_take]
  have := Nat.min_le_left w (stk m).length
  omega

end

end

end X86.Pilot.IsaFrom
