module

public import X86.Pilot.NC6Model
public import X86.Cfg.Tac2

/-!
# `New_call_6`: the geometry, the regions the task writes, what it keeps
-/

namespace X86.Pilot.NC6Model

open X86.Sym X86.Cfg X86.Code.F.New_call_2f8a699f X86.Pilot.NC6Walks

@[expose] public section

theorem b304 (m : MachineData) : B m + BitVec.ofNat 64 304 = rspOf m := BitVec.sub_add_cancel _ _

theorem b312 (m : MachineData) : B m + BitVec.ofNat 64 312 = rspOf m + 8#64 := by
  unfold B
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem accV_succ (P : PV) (m : MachineData) (b t j : Nat) :
    accV P m b (t + 1) j = accV P m b t j ^^^ P.val (lo m b + t) j := rfl

theorem lo_mono (m : MachineData) {b b' : Nat} (h : b ≤ b') : lo m b ≤ lo m b' :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ h)

theorem word_ofNat (d : DataMem) (a : BitVec 64) : word d a = BitVec.ofNat 64 (word d a).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [XHostV]

variable {P : PV}

/-- The stack's places as numbers. -/
theorem geo {m : MachineData} (hpre : Pre P m) :
    (K m).toNat = (rspOf m).toNat - 12528 ∧ (B m).toNat = (rspOf m).toNat - 304 ∧ 12528 ≤ (rspOf m).toNat ∧
      (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h := hpre.sp
  have hn := hpre.kNw
  have hk : (K m).toNat = (rspOf m).toNat - 12528 := toNat_below h
  unfold NoWrap at hn
  exact ⟨hk, toNat_below (by omega), h, by omega⟩

/-- The frame: mapped in any memory keeping the entry's, not wrapping. -/
theorem frame_ok {m : MachineData} (hpre : Pre P m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (B m) 312 ∧ NoWrap (B m) 312 := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

/-- A byte of region 0 below the return address is in the stack the task writes. -/
theorem inK {m : MachineData} (hpre : Pre P m) {q : BitVec 64} (h1 : (B m).toNat ≤ q.toNat)
    (h2 : q.toNat < (B m).toNat + 304) : InRange (K m) 12528 q := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  rw [inRange_iff (by omega)]
  omega

/-- **A walk writing only the frame below the return address** writes only the stack. -/
theorem stackW {m d : MachineData} (hpre : Pre P m) {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hr : R[0]? = some (B m, 312)) (hl : lim.all (fun p => p.1 == 0 && decide (p.2.2 ≤ 304)) = true) :
    SameOutside d.dmem st.data.dmem (InRange (K m) 12528) :=
  (frR hm hwf hw hr (List.all_eq_true.mpr fun p hp => by
    have h := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true] at h
    exact h.1)).mono fun q ⟨p, hp, h1, h2⟩ => by
      have h := List.all_eq_true.mp hl p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact inK hpre (by omega) (by omega)

/-! ## Chunks and slots -/

/-- Chunk `i` lies in `out`. -/
theorem chunk_sub {m : MachineData} (hpre : Pre P m) {i : Nat} (hi : i < lo m (eOf m)) {q : BitVec 64}
    (h : InRange (rowsA m i) (16 * rowsL m i) q) : InRange (oP m) (16 * oLen m) q := by
  have hw := hpre.rw i hi
  have hn := hpre.oNw
  unfold NoWrap at hn
  have hl : rowsL m i ≤ oLen m - wd m * i := Nat.min_le_right _ _
  have ha : (rowsA m i).toNat = (oP m).toNat + 16 * (wd m * i) := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [ha]; omega), ha] at h
  rw [inRange_iff (by omega)]
  omega

/-- Distinct chunks are apart. -/
theorem chunk_disj {m : MachineData} (hpre : Pre P m) {i i' : Nat} (hii : i < i') (hi : i' < lo m (eOf m))
    {q : BitVec 64} (h : InRange (rowsA m i) (16 * rowsL m i) q) : ¬InRange (rowsA m i') (16 * rowsL m i') q := by
  have hw := hpre.rw i' hi
  have hn := hpre.oNw
  unfold NoWrap at hn
  have hl : rowsL m i ≤ wd m := Nat.min_le_left _ _
  have hl' : rowsL m i' ≤ oLen m - wd m * i' := Nat.min_le_right _ _
  have hm : wd m * (i + 1) ≤ wd m * i' := Nat.mul_le_mul_left _ hii
  rw [Nat.mul_succ] at hm
  have ha : (rowsA m i).toNat = (oP m).toNat + 16 * (wd m * i) := toNat_add_ofNat _ _ (by omega)
  have ha' : (rowsA m i').toNat = (oP m).toNat + 16 * (wd m * i') := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [ha]; omega), ha] at h
  rw [inRange_iff (by rw [ha']; omega), ha']
  omega

/-- Slot `b` of the range lies in the slots. -/
theorem slot_sub {m : MachineData} (hpre : Pre P m) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) {q : BitVec 64}
    (h : InRange (slotA m b) 64 q) : InRange (slotA m (sOf m)) (64 * (eOf m - sOf m)) q := by
  have hn := hpre.sLt
  have hs : (slotA m (sOf m)).toNat = (slP m).toNat + 64 * sOf m := toNat_add_ofNat _ _ (by omega)
  have hb : (slotA m b).toNat = (slP m).toNat + 64 * b := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [hb]; omega), hb] at h
  rw [inRange_iff (by rw [hs]; omega), hs]
  omega

/-- Slot `b` of the range: mapped in any memory keeping the entry's, not wrapping. -/
theorem slot_ok {m : MachineData} (hpre : Pre P m) {d : DataMem} (hk : Kept m.dmem d) {b : Nat} (h1 : sOf m ≤ b)
    (h2 : b < eOf m) : Mapped d (slotA m b) 64 ∧ NoWrap (slotA m b) 64 := by
  have hn := hpre.sLt
  have hs : (slotA m (sOf m)).toNat = (slP m).toNat + 64 * sOf m := toNat_add_ofNat _ _ (by omega)
  have hb : (slotA m b).toNat = (slP m).toNat + 64 * b := toNat_add_ofNat _ _ (by omega)
  exact part_ok hpre.sMap hpre.sNw hk (by rw [hs, hb]; omega) (by rw [hs, hb]; omega)

/-- Distinct slots are apart. -/
theorem slot_disj {m : MachineData} (hpre : Pre P m) {b b' : Nat} (hbb : b < b') (h2 : b' < eOf m)
    {q : BitVec 64} (h : InRange (slotA m b) 64 q) : ¬InRange (slotA m b') 64 q := by
  have hn := hpre.sLt
  have hb : (slotA m b).toNat = (slP m).toNat + 64 * b := toNat_add_ofNat _ _ (by omega)
  have hb' : (slotA m b').toNat = (slP m).toNat + 64 * b' := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [hb]; omega), hb] at h
  rw [inRange_iff (by rw [hb']; omega), hb']
  omega

omit [XHostV] in
/-- A byte of a range apart from another lies outside it. -/
theorem out_of_apart {a b q : BitVec 64} {n n' : Nat} (hA : Apart a n b n') (ha : NoWrap a n) (hb : NoWrap b n')
    (h : InRange a n q) : ¬InRange b n' q := by
  rw [inRange_iff ha] at h
  rw [inRange_iff hb]
  unfold Apart at hA
  omega

theorem K12528 {m : MachineData} (hpre : Pre P m) : NoWrap (K m) 12528 := by
  have h := hpre.kNw
  unfold NoWrap at h ⊢
  omega

omit [XHostV] in
theorem K_shrink {m : MachineData} {a : BitVec 64} {n : Nat} (h : Apart a n (K m) 12536) :
    Apart a n (K m) 12528 := by
  unfold Apart at h ⊢
  omega

/-- A byte of the stack is in no slot. -/
theorem inK_not {m : MachineData} (hpre : Pre P m) {q : BitVec 64} (h : InRange (K m) 12528 q) :
    ¬InRange (slotA m (sOf m)) (64 * (eOf m - sOf m)) q :=
  out_of_apart (K_shrink hpre.sK).symm (K12528 hpre) hpre.sNw h

/-- A byte of the range's chunks is not the stack's. -/
theorem chunk_notK {m : MachineData} (hpre : Pre P m) {i : Nat} (h1 : lo m (sOf m) ≤ i) (h2 : i < lo m (eOf m))
    {q : BitVec 64} (hc : InRange (rowsA m i) (16 * rowsL m i) q) : ¬InRange (K m) 12528 q := fun hk =>
  hpre.oK i h1 h2 q hc (by
    have hn := hpre.kNw
    rw [inRange_iff (K12528 hpre)] at hk
    rw [inRange_iff hn]
    omega)

/-- A slot byte is in no chunk. -/
theorem slot_not_out {m : MachineData} (hpre : Pre P m) {q : BitVec 64}
    (h : InRange (slotA m (sOf m)) (64 * (eOf m - sOf m)) q) : ¬InRange (oP m) (16 * oLen m) q :=
  out_of_apart hpre.oS.symm hpre.sNw hpre.oNw h

/-- **A read-only input is outside what the task writes.** -/
theorem Ro.notXT {m : MachineData} (hpre : Pre P m) {a : BitVec 64} {n : Nat} (hr : Ro m a n) {o : Nat}
    (ho : o < n) : ¬XT m (a + BitVec.ofNat 64 o) := by
  have hin : InRange a n (a + BitVec.ofNat 64 o) := inRange_add hr.nw ho
  rintro (h | h | ⟨i, -, hi, h⟩)
  · exact out_of_apart (K_shrink hr.k) hr.nw (K12528 hpre) hin h
  · exact out_of_apart hr.sl hr.nw hpre.sNw hin h
  · exact out_of_apart hr.ob hr.nw hpre.oNw hin (chunk_sub hpre hi h)

theorem Ro.word {m : MachineData} (hpre : Pre P m) {d : DataMem} (hf : SameOutside m.dmem d (XT m)) {a : BitVec 64}
    {n : Nat} (hr : Ro m a n) {o : Nat} (ho : o + 8 ≤ n) : X86.word d (a + BitVec.ofNat 64 o) =
      X86.word m.dmem (a + BitVec.ofNat 64 o) :=
  hf.word fun j hj => by
    rw [← add_ofNat_add]
    exact hr.notXT hpre (by omega)

/-- **Done slots and rows** through writes that miss them. -/
theorem Done.keep {m : MachineData} (hpre : Pre P m) {d d' : DataMem} {b i : Nat} (hd : Done P m d b i)
    (hb : b ≤ eOf m) (hi : i ≤ lo m (eOf m)) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hXs : ∀ b', sOf m ≤ b' → b' < b → ∀ q, X q → ¬InRange (slotA m b') 64 q)
    (hXr : ∀ i', lo m (sOf m) ≤ i' → i' < i → ∀ q, X q → ¬InRange (rowsA m i') (16 * rowsL m i') q) :
    Done P m d' b i := by
  refine ⟨fun b' h1 h2 j hj => ?_, fun i' h1 h2 => ?_⟩
  · have hn := hpre.sLt
    have hb' : (slotA m b').toNat = (slP m).toNat + 64 * b' := toNat_add_ofNat _ _ (by omega)
    rw [hf.word fun t ht hx => hXs b' h1 h2 _ hx (by
      rw [← add_ofNat_add, inRange_iff (by rw [hb']; omega), toNat_add_ofNat _ _ (by omega), hb']
      omega)]
    exact hd.slot b' h1 h2 j hj
  · exact hpre.rst i' h1 (by omega) d d' (fun q hq => hf q (hXr i' h1 h2 q · hq)) (hd.rows i' h1 h2)

/-- Through writes to the stack alone. -/
theorem Done.keepK {m : MachineData} (hpre : Pre P m) {d d' : DataMem} {b i : Nat} (hd : Done P m d b i)
    (hb : b ≤ eOf m) (hi : i ≤ lo m (eOf m)) (hf : SameOutside d d' (InRange (K m) 12528)) : Done P m d' b i :=
  hd.keep hpre hb hi hf (fun b' h1 h2 q hq hs => inK_not hpre hq (slot_sub hpre h1 (by omega) hs))
    fun i' h1 h2 q hq hc => chunk_notK hpre h1 (by omega) hc hq

omit [XHostV] in
/-- The frame through writes to the stack alone (`XT` grows by nothing). -/
theorem fr_keepK {m : MachineData} {d d' : DataMem} (hf : SameOutside m.dmem d (XT m))
    (hf' : SameOutside d d' (InRange (K m) 12528)) : SameOutside m.dmem d' (XT m) :=
  (hf.trans hf').mono fun _ h => h.elim id .inl

end

end

end X86.Pilot.NC6Model
