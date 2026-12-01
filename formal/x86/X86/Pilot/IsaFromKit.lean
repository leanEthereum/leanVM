module

public import X86.Pilot.IsaFromCuts
public import X86.Cfg.Tac2

/-!
# `Program::from`: the kit

`Pre.fr0`: region 0 in the stack. `M1.keepX`: `M1` through writes in the stack that were data memory at the entry,
the caller's words kept; `M1.walk`, through a walk writing region 0 below the return address, off the words.
`M1.word`, `M1.bytesAt`: bytes the function only reads, as at the entry. `tup_getD`: a tuple's slot.
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit

@[expose] public section

theorem wordN4_lt {d : DataMem} {a : BitVec 64} (hm : Mapped d a 4) : (wordN d a 4).toNat < 2 ^ 32 := by
  have h := loadInt_of_get? d a 4 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  unfold wordN
  rw [h, show List.range 4 = [0, 1, 2, 3] from rfl]
  have l0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  have l1 := ((d.get? (a + BitVec.ofNat 64 1)).getD 0).toNat_lt
  have l2 := ((d.get? (a + BitVec.ofNat 64 2)).getD 0).toNat_lt
  have l3 := ((d.get? (a + BitVec.ofNat 64 3)).getD 0).toNat_lt
  simp only [List.map_cons, List.map_nil, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  omega

/-! ## Tuples -/

theorem parts_len (op : Op) : (parts op).1.length = 9 ∧ (parts op).2.2.length = 4 ∧ (parts op).2.1 ≤ 9 := by
  cases op <;> simp [parts]

theorem getD_tuple (gp : Nat → BitVec 64) {es : List Nat} {ws : List (BitVec 64)} {c : Nat} (he : es.length = 9)
    (hw : ws.length = 4) (hc : c ≤ 9) (s : Nat) :
    ((es.take c).map gp ++ ws ++ List.replicate (9 - c) 0).getD s 0 =
      if s < c then gp (es.getD s 0) else if s < c + 4 then ws.getD (s - c) 0 else 0 := by
  have hl : ((es.take c).map gp).length = c := by simp [he, hc]
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : s < c
  · simp only [h1, ↓reduceIte]
    rw [List.getElem?_append_left (by simp only [List.length_append, hl, hw]; omega),
      List.getElem?_append_left (by rw [hl]; exact h1), List.getElem?_map, List.getElem?_take]
    simp only [h1, ↓reduceIte]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  · simp only [h1, ↓reduceIte]
    by_cases h2 : s < c + 4
    · simp only [h2, ↓reduceIte]
      rw [List.getElem?_append_left (by simp only [List.length_append, hl, hw]; omega),
        List.getElem?_append_right (by rw [hl]; omega), hl]
    · simp only [h2, ↓reduceIte]
      rw [List.getElem?_append_right (by simp only [List.length_append, hl, hw]; omega),
        List.getElem?_replicate]
      split <;> rfl

section
variable [XHostV]

theorem tup_getD (m : MachineData) (pc s : Nat) : (tupM m pc).getD s 0 =
    if s < cntM m pc then gpD m.dmem (expM m pc s) else if s < cntM m pc + 4 then wdM m pc (s - cntM m pc) else 0 := by
  obtain ⟨h1, h2, h3⟩ := parts_len (opM m pc)
  exact getD_tuple _ h1 h2 h3 s

end

/-! ## The frame -/

section
variable [AllocModel] [XHostV]

theorem inK_iff {m : MachineData} (hpre : Pre m) {q : BitVec 64} :
    InRange (K m) (stack + 1800) q ↔ (K m).toNat ≤ q.toNat ∧ q.toNat < (K m).toNat + (stack + 1800) := by
  have kn : NoWrap (K m) (stack + 1800) := hpre.kNw.mono (Nat.le_add_right _ 8)
  exact inRange_iff kn

theorem inK_data {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (K m) (stack + 1800) q) :
    (m.dmem.get? q).isSome := by
  obtain ⟨j, hj, rfl⟩ := of_inRange h
  exact hpre.kMap j (by omega)

/-- Region 0 in the stack: data memory, not wrapping, apart from the registry. -/
theorem Pre.fr0 {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (B G m) 464 ∧ NoWrap (B G m) 464 ∧ Apart (B G m) 464 base size := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have hK := g.hK
  have hB := g.hB
  have h0 := g.h0
  have kg := hpre.kG
  unfold Apart at kg
  obtain ⟨hm, hn⟩ := part_ok hpre.kMap hpre.kNw hk (b := B G m) (n := 464) (by omega_only [hK, hB, h0])
    (by omega_only [hK, hB, h0])
  exact ⟨hm, hn, by unfold Apart; omega_only [hK, hB, h0, kg]⟩

omit [AllocModel] [XHostV] in
theorem ws1_off (m : MachineData) (P : BitVec 64) : ∀ p ∈ ws1 m P, 72 ≤ p.1 ∧ p.1 + 8 ≤ 464 := by
  intro p hp
  simp only [ws1, pushW, hdrW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((hp | hp | hp | hp | hp | hp | hp) | hp | hp | hp) | hp | hp | hp <;> subst hp <;> dsimp only <;>
    constructor <;> omega

/-- **`M1` through writes in the stack** that were data memory at the entry, the caller's words kept. -/
theorem M1.keepX {m d d' : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} (hpre : Pre m)
    (hM : M1 m P cur d) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hk : Kept d.dmem d'.dmem)
    (hX : ∀ q, X q → InRange (K m) (stack + 1800) q) (hcf : CallFrame m (B G m) (ws1 m P) d') :
    M1 m P cur d' := by
  have hg : ∀ i < size, ¬X (base + BitVec.ofNat 64 i) := fun i hi hx => by
    have h1 := hX _ hx
    have kg := hpre.kG
    have kn := hpre.kNw
    have b0 := base_nw (self := ‹AllocModel›)
    unfold Apart at kg
    unfold NoWrap at kn b0
    rw [inK_iff hpre, toNat_add_ofNat _ _ (by omega_only [hi, b0])] at h1
    omega_only [h1, kg, hi, b0, kn]
  have hlv := MallocKit.live_eq hf hg
  have hP : ∀ i < 128 * nOf m, ¬X (P + BitVec.ofNat 64 i) := fun i hi hx => by
    have := inK_data hpre (hX _ hx)
    rw [hM.fresh.2.1 i hi] at this
    exact absurd this (by decide)
  refine ⟨hcf, (hM.fr.trans hf).mono fun q hq => hq.elim id fun hq => .inl (hX q hq), hM.p0,
    ⟨hM.fresh.1, hM.fresh.2.1, hM.fresh.2.2.1.of_kept hk, hM.fresh.2.2.2⟩, by rw [hlv]; exact hM.lvP,
    fun i hi => ?_, fun q hq => by rw [hlv]; exact hM.lv q hq⟩
  rw [hf.word fun j hj => by rw [← add_ofNat_add]; exact hP _ (by omega)]
  exact hM.cont i hi

/-- **`M1` through a walk** writing region 0 from 8 to the return address, off the caller's words. -/
theorem M1.walk {m d : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} (hpre : Pre m) (hM : M1 m P cur d)
    {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hr : R[0]? = some (B G m, 464))
    (hl : lim.all (fun p => p.1 == 0 && decide (p.2.2 ≤ 456)) = true)
    (hav : wordsAvoid (ws1 m P) 0 464 lim = true) : M1 m P cur st.data := by
  have hl0 : lim.all (fun p => p.1 == 0) = true := List.all_eq_true.mpr fun p hp => by
    have := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true] at this
    exact this.1
  have hf := frR hm hwf hw hr hl0
  have g := geo hpre.sp hpre.al hpre.kNw
  have hK := g.hK
  have hB := g.hB
  have h0 := g.h0
  have kn := hpre.kNw
  unfold NoWrap at kn
  refine hM.keepX hpre hf (hm.kept hwf) (fun q ⟨p, hp, h1, h2⟩ => ?_)
    (hM.cf.walk hm hwf hw hr hav fun q hq hne => absurd (beq_iff_eq.mp (List.all_eq_true.mp hl0 q hq)) hne)
  have := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  rw [inK_iff hpre]
  omega_only [this, h1, h2, hK, hB, h0, kn]

/-- A byte the function only reads is outside `Xk`. -/
theorem src_notX {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hs : Src m a n) {i : Nat}
    (hi : i < n) : ¬Xk m (a + BitVec.ofNat 64 i) := by
  have kn := hs.nw
  have hk := hs.k
  have hg := hs.g
  have b0 := base_nw (self := ‹AllocModel›)
  have kk := hpre.kNw
  unfold NoWrap at kn kk
  unfold Apart at hk hg
  have ha : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat _ _ (by omega)
  intro hx
  rcases hx with hx | hx | hx
  · rw [inK_iff hpre, ha] at hx
    omega
  · rw [inRange_iff b0, ha] at hx
    omega
  · have := hs.map i hi
    rw [hx] at this
    exact absurd this (by decide)

/-- A word the function only reads, as at the entry. -/
theorem M1.word {m d : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} (hpre : Pre m) (hM : M1 m P cur d)
    {a : BitVec 64} {n : Nat} (hs : Src m a n) {o : Nat} (ho : o + 8 ≤ n) :
    _root_.X86.word d.dmem (a + BitVec.ofNat 64 o) = _root_.X86.word m.dmem (a + BitVec.ofNat 64 o) :=
  hM.fr.word fun j hj hx => by
    rw [← add_ofNat_add] at hx
    exact src_notX hpre hs (by omega) hx

/-- Bytes the function only reads, as at the entry. -/
theorem M1.bytesAt {m d : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} (hpre : Pre m) (hM : M1 m P cur d)
    {a : BitVec 64} {bs : List UInt8} (hs : Src m a bs.length) (hb : BytesAt m.dmem a bs) : BytesAt d.dmem a bs :=
  fun i hi => by rw [hM.fr _ (src_notX hpre hs hi)]; exact hb i hi

end

end

end X86.Pilot.IsaFrom
