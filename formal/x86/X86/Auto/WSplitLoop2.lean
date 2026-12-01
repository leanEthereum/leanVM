module

public import X86.Auto.WSplitLoop1
public import X86.Auto.ViewLoop
public meta import X86.Auto.WSplitWalks
public meta import X86.Sym

/-!
# `split_stack`: the levels and the placements

`II`: the placements' head at level `v` (ghost 28), index `j` (ghost 29 is `16 j`), the running pointer and length
(26, 27) after the `Ts lv v j n` words placed, the block's elements the windows `Proc` places (`Cont`).
-/

namespace X86.Auto.WSplit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V
  X86.Code.F.Witness_split_stack_7bdb14c1

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData} {g : Nat → BitVec 64} {st : MachineState}

abbrev jN (g : Nat → BitVec 64) : Nat := (g 29).toNat / 16

/-- The placements' head. -/
def II (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m g ∧ Wr m d ∧ BlkA m d (g 19) ∧ (g 28).toNat ≤ 30 ∧ jN g < nOf m ∧ (g 29).toNat = 16 * jN g ∧
    g 26 = qP m + BitVec.ofNat 64 (8 * Ts (lvOf m) (g 28).toNat (jN g) (nOf m)) ∧
    g 27 = BitVec.ofNat 64 (qL m - Ts (lvOf m) (g 28).toNat (jN g) (nOf m)) ∧
    Cont m d.dmem (g 19) (g 28).toNat (jN g)

omit [XHostV] in
theorem Wr.ofEq {d d' : MachineData} (hw : Wr m d) (h : ∀ a, d'.dmem.get? a = d.dmem.get? a) : Wr m d' :=
  ⟨fun a ha => (h a).trans (hw.same a ha), fun a ha => by rw [h a]; exact hw.kept a ha⟩

omit [XHostV] in
theorem BlkA.ofEq {d d' : MachineData} {p : BitVec 64} (hb : BlkA m d p) (h : ∀ a, d'.dmem.get? a = d.dmem.get? a) :
    BlkA m d' p :=
  hb.step (fun a ha => by rw [h a]; exact ha) (X := fun _ => False) (fun a _ => h a) (fun _ h => h.elim)

omit [AllocModel] in
/-- The leaf's state: memory as at the cut when the walk writes nothing. -/
theorem leafEqS {fsz : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {S : SState} {d : MachineData} (hA : At2H k m0 fsz O A P g st)
    (hm : Match (A.envAt k g st.data) S d) (h0 : limOf S = []) : ∀ a, d.dmem.get? a = st.data.dmem.get? a := fun a =>
  hm.sameOutside_within hA.wf (writesWithin_limOf S) a fun ⟨q, hq, _⟩ => by rw [h0] at hq; cases hq

omit [XHostV] [AllocModel] in
theorem Cont.ofEq {d d' : DataMem} {p : BitVec 64} {v j : Nat} (hc : Cont m d p v j)
    (h : ∀ a, d'.get? a = d.get? a) : Cont m d' p v j := fun i hi => by
  have := hc i hi
  unfold pairAt at this ⊢
  rw [word_congr (fun j _ => h _), word_congr (fun j _ => h _)]
  exact this

/-- **A level's start**: the placements' head at index `0`. -/
theorem outer (hp : Placed code k) (hv : PreV m) (hO : At2H k m 80 (Ow m) cO (IO m) g st) :
    Eventually (stepX) (fun st' => ∃ g', At2H k m 80 (Ow m) cI (II m) g' st') st := by
  obtain ⟨hK, hW, hB, h28, h26, h27, hC⟩ := id hO.p
  have hn0 := hv.n0
  have hne : g 18 ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat (hK.1.symm.trans h)
    have h00 : (0#64).toNat = 0 := rfl
    unfold nOf at hn0
    omega
  refine hO.walk hp wO (by walk_ret) ?_
  auto_leaves (auto_no [hne]) (cut_to [cO => (auto_no [hne]), cI => (auto_toH hO cI (II m) [II, IO, Keep, jN] pre (
    have hs := leafEqS hO hm (by decide +kernel)
    have hW' := hW.ofEq hs
    have hB' := hB.ofEq hs
    have hC' := hC.ofEq hs))]) (fail "no call")
  all_goals first
    | (have e0 : (0#64).toNat / 16 = 0 := rfl
       rw [e0]; exact hC')

omit [XHostV] [AllocModel] in
theorem Cont.congr {d : DataMem} {p : BitVec 64} {v j v' j' : Nat} (hC : Cont m d p v j)
    (h : ∀ i < nOf m, Proc (lvOf m) v j i ↔ Proc (lvOf m) v' j' i) : Cont m d p v' j' := fun i hi => by
  rw [hC i hi]
  by_cases hp : Proc (lvOf m) v j i
  · have hp' := (h i hi).mp hp
    simp only [hp, hp', ↓reduceIte]
  · have hp' : ¬Proc (lvOf m) v' j' i := fun h' => hp ((h i hi).mpr h')
    simp only [hp, hp', ↓reduceIte]

omit [XHostV] [AllocModel] in
/-- A placement of another level changes nothing. -/
theorem Cont.skip {d : DataMem} {p : BitVec 64} {v j : Nat} (hC : Cont m d p v j) (hne : lvOf m j ≠ v) :
    Cont m d p v (j + 1) := hC.congr fun i hi => by
  unfold Proc
  constructor <;> intro h <;> obtain ⟨h1, h2⟩ := h <;> refine ⟨h1, ?_⟩ <;> rcases h2 with h2 | ⟨h2, h3⟩
  · exact .inl h2
  · exact .inr ⟨h2, by omega⟩
  · exact .inl h2
  · refine .inr ⟨h2, ?_⟩
    have : i ≠ j := fun e => hne (e ▸ h2)
    omega

omit [XHostV] [AllocModel] in
/-- The last placement of a level done (and not of this level): the next level's head. -/
theorem Cont.level {d : DataMem} {p : BitVec 64} {v j : Nat} (hC : Cont m d p v j) (hne : lvOf m j ≠ v)
    (hj : j + 1 = nOf m) (hv : 0 < v) : Cont m d p (v - 1) 0 := hC.congr fun i hi => by
  unfold Proc
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | ⟨h2, h3⟩ <;> omega
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_cases h3 : lvOf m i = v
    · have : i ≠ j := fun e => hne (e ▸ h3)
      exact .inr ⟨h3, by omega⟩
    · exact .inl (by omega)

omit [XHostV] [AllocModel] in
theorem Ts_skip (lv : Nat → Nat) {v j c : Nat} (hne : lv j ≠ v) : Ts lv v (j + 1) c = Ts lv v j c := by
  rw [Ts_succ]
  split <;> omega

omit [XHostV] [AllocModel] in
theorem Ts_place (lv : Nat → Nat) {v j n : Nat} (hj : j < n) (hl : lv j = v) (h30 : v ≤ 30) :
    Ts lv v (j + 1) n = Ts lv v j n + 2 ^ v := by
  rw [Ts_succ]
  split <;> omega

omit [XHostV] [AllocModel] in
/-- The window stored at placement `j`'s element. -/
theorem Cont.place {d d' : DataMem} {p : BitVec 64} {v j : Nat} (hC : Cont m d p v j) (hl : lvOf m j = v)
    (h30 : v ≤ 30) (hj : j < nOf m) (hP : pairAt d' p j = winOf (lvOf m) (qP m) (nOf m) j)
    (hO : ∀ i < nOf m, i ≠ j → pairAt d' p i = pairAt d p i) : Cont m d' p v (j + 1) := fun i hi => by
  by_cases hij : i = j
  · subst hij
    have hp : Proc (lvOf m) v (i + 1) i := by unfold Proc; omega
    simp only [hP, hp, ↓reduceIte]
  · rw [hO i hi hij, hC i hi]
    have hiff : Proc (lvOf m) v (j + 1) i ↔ Proc (lvOf m) v j i := by
      unfold Proc
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> rcases h2 with h2 | ⟨h2, h3⟩
      · exact .inl h2
      · exact .inr ⟨h2, by omega⟩
      · exact .inl h2
      · exact .inr ⟨h2, by omega⟩
    by_cases hp : Proc (lvOf m) v j i
    · have hp' := hiff.mpr hp
      simp only [hp, hp', ↓reduceIte]
    · have hp' : ¬Proc (lvOf m) v (j + 1) i := fun h' => hp (hiff.mp h')
      simp only [hp, hp', ↓reduceIte]

omit [XHostV] in
/-- The placements' bytes are untouched. -/
theorem plSame (hv : PreV m) {d : MachineData} (hW : Wr m d) {a : BitVec 64} (ha : InRange (plP m) (16 * nOf m) a) :
    d.dmem.get? a = m.dmem.get? a := by
  have hpl : (plP m, 16 * nOf m) ∈ ro m := by simp [ro]
  refine hW.same a fun h => ?_
  rcases h with ⟨c, hc, hca⟩ | h | h
  · have hn := hv.sep.nw (plP m, 16 * nOf m) (List.mem_append_right _ hpl)
    rcases List.mem_cons.mp hc with rfl | hc
    · exact not_in_ap (hv.sep.ro (W 112 m, stack + 120) (by simp [own]) _ hpl) (hv.sep.nw _ (by simp [own])) hn
        (InRange.mono hca (by omega)) ha
    · rw [List.mem_singleton.mp hc] at hca
      exact not_in_ap (hv.sep.ro (outP m, 24) (by simp [own]) _ hpl) (hv.sep.nw _ (by simp [own])) hn hca ha
  · exact not_in_apart (hv.sep.nw _ (List.mem_append_right _ hpl)) AllocModel.base_nw
      (hv.sep.reg _ (List.mem_append_right _ hpl)) ha h
  · have := mappedAt (hv.sep.map _ (List.mem_append_right _ hpl)) (hv.sep.nw _ (List.mem_append_right _ hpl)) ha
    rw [h] at this
    cases this

omit [XHostV] in
theorem plWord (hv : PreV m) {d : MachineData} (hW : Wr m d) {j : Nat} (hj : j < nOf m) :
    word d.dmem (plP m + BitVec.ofNat 64 (16 * j)) = word m.dmem (plP m + BitVec.ofNat 64 (16 * j)) :=
  word_same fun i hi => plSame hv hW (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact in_off (plP m) (n := 16 * nOf m) (by omega))

omit [XHostV] [AllocModel] in
theorem ap_shl_cnt' (x c : BitVec 64) : BinOp.apply .shl .W64 x c = x <<< (c.toNat % 64) := by
  simp only [BinOp.apply, ext_W64, shiftCount, low]
  congr 1
  simp only [Width.bits, shiftMask, BitVec.toNat_setWidth]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

omit [XHostV] [AllocModel] in
/-- `1 << c` for a level below `31`. -/
theorem shl1 (c : BitVec 64) (h : c.toNat ≤ 30) : (BinOp.apply .shl .W64 1#64 c).toNat = 2 ^ c.toNat := by
  have hc : c.toNat % 64 = c.toNat := Nat.mod_eq_of_lt (by omega)
  have h1 : (1#64).toNat = 1 := rfl
  have h2 : 2 ^ c.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [ap_shl_cnt', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hc, h1, Nat.one_mul]
  exact Nat.mod_eq_of_lt h2

omit [XHostV] [AllocModel] in
/-- The window's contents once every level is done. -/
theorem Cont.done {d : DataMem} {p : BitVec 64} (hC : Cont m d p 0 (nOf m)) {i : Nat} (hi : i < nOf m) :
    pairAt d p i = winOf (lvOf m) (qP m) (nOf m) i := by
  rw [hC i hi]
  by_cases h : lvOf m i ≤ 30
  · have hp : Proc (lvOf m) 0 (nOf m) i := by unfold Proc; omega
    simp only [hp, ↓reduceIte]
  · have hp : ¬Proc (lvOf m) 0 (nOf m) i := by unfold Proc; omega
    simp only [hp, ↓reduceIte, winOf, h]

omit [XHostV] in
/-- **The postcondition** from the final state's facts. -/
theorem retPost (hv : PreV m) {d' : MachineData} {p : BitVec 64} (hW : Wr m d') (hB : BlkA m d' p)
    (hC : Cont m d'.dmem p 0 (nOf m)) (h0 : word d'.dmem (outP m) = BitVec.ofNat 64 (nOf m))
    (h8 : word d'.dmem (outP m + BitVec.ofNat 64 8) = p)
    (h16 : word d'.dmem (outP m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nOf m)) (hs : Saved m d') :
    PostV m d' := by
  have hb : blk m d' = p := h8
  have hn59 := hv.n59
  obtain ⟨hne, hfr, hadds, hal⟩ := hB
  unfold PostV
  rw [hb]
  refine ⟨⟨hW, hs, hfr, hadds⟩, VecV.ofWords hne h0 h8 h16 (by omega) (Nat.le_refl _) fun i hi => ?_⟩
  have := hC.done hi
  unfold pairAt at this
  show (word d'.dmem (p + BitVec.ofNat 64 (16 * i)),
    word d'.dmem (p + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8)) = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact this

omit [XHostV] in
/-- **A step inside the window and `out`**: `Wr`, the block, and the block's bytes as they were. -/
theorem stepRet (hv : PreV m) {d d' : MachineData} {p : BitVec 64} (hW : Wr m d) (hB : BlkA m d p)
    (hk : Kept d.dmem d'.dmem) {X : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem X)
    (hX : ∀ a, X a → InRange (W 112 m) (stack + 112) a ∨ InRange (outP m) 24 a) :
    Wr m d' ∧ BlkA m d' p ∧ ∀ a, InRange p (16 * nOf m) a → d'.dmem.get? a = d.dmem.get? a := by
  have hcO := hv.sep.cell (c := (outP m, 24)) (by simp [own])
  have hcW := hv.cell0
  refine ⟨Wr.step hW hk hs fun a h => ?_, BlkA.step hB hk hs fun a h hr => ?_, fun a ha => hs a fun h => ?_⟩
  · rcases hX a h with h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rcases hX a h with h | h
    · exact not_in_apart hcW.2.1 AllocModel.base_nw hcW.2.2 (InRange.mono h (by omega)) hr
    · exact not_in_apart hcO.2.1 AllocModel.base_nw hcO.2.2 h hr
  · have hn := blkNone hB ha
    rcases hX a h with h | h
    · have := mappedAt hcW.1 hcW.2.1 (InRange.mono h (by omega))
      rw [hn] at this
      cases this
    · have := mappedAt hcO.1 hcO.2.1 h
      rw [hn] at this
      cases this

omit [XHostV] [AllocModel] in
/-- The contents through a step that keeps the block's bytes. -/
theorem Cont.ofBlk {d d' : DataMem} {p : BitVec 64} {v j : Nat} (hC : Cont m d p v j)
    (h : ∀ a, InRange p (16 * nOf m) a → d'.get? a = d.get? a) (hnw : NoWrap p (16 * nOf m)) :
    Cont m d' p v j := fun i hi => by
  have := hC i hi
  unfold NoWrap at hnw
  have hin : ∀ o < 16, InRange p (16 * nOf m) (p + BitVec.ofNat 64 (16 * i + o)) := fun o ho => by
    have hlt : (p + BitVec.ofNat 64 (16 * i + o)).toNat = p.toNat + (16 * i + o) := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by omega)]
    omega
  unfold pairAt at this ⊢
  have e : ∀ o, o ≤ 8 → word d' (p + BitVec.ofNat 64 (16 * i + o)) = word d (p + BitVec.ofNat 64 (16 * i + o)) :=
    fun o ho => word_same fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have := h _ (hin (o + j) (by omega))
      rw [show 16 * i + (o + j) = 16 * i + o + j by omega] at this
      exact this
  have e0 := e 0 (by omega)
  have e8 := e 8 (by omega)
  simp only [Nat.add_zero] at e0
  rw [e0, e8]
  exact this

omit [XHostV] [AllocModel] in
/-- Every placement of a level done: the next level's head. -/
theorem Cont.next {d : DataMem} {p : BitVec 64} {v : Nat} (hC : Cont m d p v (nOf m)) (hv : 0 < v) :
    Cont m d p (v - 1) 0 := hC.congr fun i hi => by
  unfold Proc
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_cases h3 : lvOf m i = v
    · exact .inr ⟨h3, hi⟩
    · exact .inl (by omega)

/-- The head after the compare matched: the placement's level is `v`. -/
def IS (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  II m g d ∧ lvOf m (jN g) = (g 28).toNat

/-- The return with `PostV`. -/
def RetV (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV m st.data

/-- What a placement's turn reaches. -/
def InnerPost (m : MachineData) (g : Nat → BitVec 64) (st' : MachineState) : Prop :=
  (∃ g', At2H k m 80 (Ow m) cI (II m) g' st' ∧ jN g' = jN g + 1 ∧ g' 28 = g 28) ∨
  (∃ g', At2H k m 80 (Ow m) cO (IO m) g' st' ∧ (g' 28).toNat + 1 = (g 28).toNat) ∨
  (∃ g', At2H k m 80 (Ow m) cS (IS m) g' st' ∧ g' 28 = g 28) ∨ RetV m st'

theorem inner (hp : Placed code k) (hv : PreV m) (hI : At2H k m 80 (Ow m) cI (II m) g st) :
    Eventually (stepX) (InnerPost (k := k) m g) st := by
  obtain ⟨hK, hW, hB, h28, hj, h29, h26, h27, hC⟩ := id hI.p
  have hn59 := hv.n59
  have hn18 : (g 18).toNat = nOf m := by rw [hK.1]; rfl
  have hG0 : g 29 + g 20 = plP m + BitVec.ofNat 64 (16 * jN g) := by
    rw [hK.2.1, BitVec.add_comm]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, h29]
    have := (g 29).isLt
    omega
  have hG : carveG cI cP 30 xP (cI.envAt k g st.data) 30 = plP m + BitVec.ofNat 64 (16 * jN g) := by
    auto_ghosts
    exact hG0
  have hP := At2H.carveH hI 30 16 0 xP (B := cP) (P' := II m) cpOk (by rw [heapAt hv rfl hK]; rfl)
    (by
      rw [hG]
      have hnw := hv.sep.nw (plP m, 16 * nOf m) (by simp [ro])
      unfold NoWrap at hnw
      dsimp only at hnw
      have hj' : 16 * jN g + 16 ≤ 16 * nOf m := by omega
      unfold Within
      dsimp only
      rw [toNat_add_ofNat _ _ (by omega)]
      omega)
    (by unfold II Keep BlkA jN; auto_ghosts; exact ⟨hK, hW, hB, h28, hj, h29, h26, h27, hC⟩)
  have hpw : Sym.eval (cP.envAt k (carveG cI cP 30 xP (cI.envAt k g st.data)) st.data) (load 2 0 8) =
      BitVec.ofNat 64 (lvOf m (jN g)) := by
    have hmap : Mapped st.data.dmem (plP m + BitVec.ofNat 64 (16 * jN g)) 16 := by
      have hm0 := hv.sep.map (plP m, 16 * nOf m) (by simp [ro])
      have hnw := hv.sep.nw (plP m, 16 * nOf m) (by simp [ro])
      unfold NoWrap at hnw
      dsimp only at hnw
      have hlt : (plP m + BitVec.ofNat 64 (16 * jN g)).toNat = (plP m).toNat + 16 * jN g :=
        toNat_add_ofNat _ _ (by omega)
      exact (mapped_sub hm0 (hv.sep.nw (plP m, 16 * nOf m) (by simp [ro])) (by dsimp only; omega)
        (by dsimp only; omega)).of_kept hI.kept
    rw [ev_load (b := plP m + BitVec.ofNat 64 (16 * jN g)) (by rw [Cut.regions_get, ← hG]; rfl) hmap (by decide),
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, plWord hv hW hj]
    unfold lvOf
    exact (ofNat_toNat' _).symm
  have hmul : (g 18 * 16#64).toNat = 16 * nOf m := by
    rw [BitVec.toNat_mul]
    have : (16#64).toNat = 16 := rfl
    rw [this, hn18]
    omega
  have hadd : (16#64 + g 29).toNat = (g 29).toNat + 16 := by
    rw [BitVec.toNat_add]
    have : (16#64).toNat = 16 := rfl
    rw [this]
    have h1 := (g 29).isLt
    omega
  have e1 : (1#64).toNat = 1 := rfl
  refine hP.walk hp wP (by walk_ret) ?_
  have hne' : ∀ h : lvOf m (jN g) = (g 28).toNat, True := fun _ => trivial
  auto_leaves
    (auto_retW hP [1]
     auto_vc [hpw]
     have e1' : (1#64).toNat = 1 := rfl
     have hv0 : (g 28).toNat = 0 := by have := hc.1; omega
     have hne : lvOf m (jN g) ≠ 0 := fun h => hc.2.2 (by
       rw [hpw, h]; exact BitVec.eq_of_toNat_eq (by rw [hv0]; rfl))
     have hj1 : jN g + 1 = nOf m := by
       have := congrArg BitVec.toNat hc.2.1; rw [hmul, hadd] at this; unfold jN; omega
     have hC1 : Cont m st.data.dmem (g 19) 0 (nOf m) := by
       rw [hv0] at hC
       rw [← hj1]
       exact hC.skip hne
     have hcells := At2H.leafCells hP rfl hm (R := [(1, 0, 24)]) (by decide +kernel)
     have e5 : carveG cI cP 30 xP (cI.envAt k g st.data) 5 = outP m := Fixed.rdi hP.fixed
     have ecell : cellsOf cP (carveG cI cP 30 xP (cI.envAt k g st.data)) [(1, 0, 24)] =
         [(outP m + BitVec.ofNat 64 0, 24 - 0)] := by
       simp only [cellsOf, List.filterMap_cons, (by decide +kernel : cP.rs[1]? = some (5, 24)), Option.map_some,
         List.filterMap_nil, e5]
     rw [ecell] at hcells
     have hsp := hv.sp
     have hrl := (rspOf m).isLt
     have hFb : (fb m 80).toNat = (rspOf m).toNat - 80 := toNat_below (by omega)
     have hWm : (W 112 m).toNat = (rspOf m).toNat - (stack + 112) := toNat_below hsp
     have hn := hv.cell0.2.1
     unfold NoWrap at hn
     obtain ⟨hW', hB', hsame⟩ := stepRet hv hW hB (hm.kept hP.wf) hcells (fun a ⟨c, hc', h⟩ => by
       rcases List.mem_cons.mp hc' with rfl | hc'
       · left
         have h' : InRange (fb m 80) 80 a := h
         rw [inRange_iff (by omega)] at h'
         rw [inRange_iff (by omega)]
         omega
       · right
         rw [List.mem_singleton.mp hc'] at h
         simpa using h)
     have hC' := hC1.ofBlk hsame hB.2.1.1
     have w0 := At2H.leafWord hP hm (r := 1) (j := 5) (sz := 24) rfl (o := 0) (by omega) (t := .var 18)
       (by decide +kernel)
     have w8 := At2H.leafWord hP hm (r := 1) (j := 5) (sz := 24) rfl (o := 8) (by omega) (t := .var 19)
       (by decide +kernel)
     have w16 := At2H.leafWord hP hm (r := 1) (j := 5) (sz := 24) rfl (o := 16) (by omega) (t := .var 18)
       (by decide +kernel)
     have e18 : Sym.eval (cP.envAt k (carveG cI cP 30 xP (cI.envAt k g st.data)) st.data) (var 18) = g 18 := by
       simp only [ev_var, vars_envAt]
       auto_ghosts
     have e19 : Sym.eval (cP.envAt k (carveG cI cP 30 xP (cI.envAt k g st.data)) st.data) (var 19) = g 19 := by
       simp only [ev_var, vars_envAt]
       auto_ghosts
     rw [e5, e18, BitVec.add_zero] at w0
     rw [e5, e19] at w8
     rw [e5, e18] at w16
     exact Or.inr (Or.inr (Or.inr ⟨h1, h2, retPost hv hW' hB' hC' (by rw [w0, hK.1]; exact (ofNat_toNat' _).symm)
       w8 (by rw [w16, hK.1]; exact (ofNat_toNat' _).symm) h3⟩)))
    (cut_to [
    cI => (auto_toH hP cI (II m) [II, jN, hadd] pre (
      have hs := leafEqS hP hm (by decide +kernel)
      have hW' := hW.ofEq hs
      have hB' := hB.ofEq hs
      have hC' := hC.ofEq hs)),
    cO => (auto_toH hP cO (IO m) [IO, jN, hadd] pre (
      have hs := leafEqS hP hm (by decide +kernel)
      have hW' := hW.ofEq hs
      have hB' := hB.ofEq hs
      have hC' := hC.ofEq hs)),
    cS => (auto_toH hP cS (IS m) [IS, II, jN] pre (
      have hs := leafEqS hP hm (by decide +kernel)
      have hW' := hW.ofEq hs
      have hB' := hB.ofEq hs
      have hC' := hC.ofEq hs))]) (fail "no call")
    (refine leafNo (fun hc => ?_)
     auto_vc []
     have hq := congrArg BitVec.toNat hc.2
     rw [hpw] at hq
     simp only [BitVec.toNat_ofNat] at hq
     have hlt : lvOf m (jN g) < 2 ^ 64 := (word m.dmem (plP m + BitVec.ofNat 64 (16 * jN g))).isLt
     have hlv : lvOf m (jN g) = (g 28).toNat := by omega
     have h1 := hc.1
     rw [shl1 _ h28] at h1
     have hqL : qL m < 2 ^ 64 := (reg m .rdx).isLt
     have e27 : (g 27).toNat = qL m - Ts (lvOf m) (g 28).toNat (jN g) (nOf m) := by
       rw [h27, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
     have hplace := Ts_place (lvOf m) hj hlv h28
     have hmono := Ts_mono (lvOf m) (v := (g 28).toNat) (j := jN g + 1) (v' := 0) (j' := nOf m)
       (fun i hi => by omega) (nOf m)
     have htot := hv.tot
     omega)
  all_goals first
    | (have hne : lvOf m (jN g) ≠ (g 28).toNat := fun h => hc.2 (by rw [hpw, h]; exact (ofNat_toNat' _).symm)
       have e : ((g 29).toNat + 16) / 16 = jN g + 1 := by unfold jN; omega
       rw [e, Ts_skip _ hne]; exact h26)
    | (have hne : lvOf m (jN g) ≠ (g 28).toNat := fun h => hc.2 (by rw [hpw, h]; exact (ofNat_toNat' _).symm)
       have e : ((g 29).toNat + 16) / 16 = jN g + 1 := by unfold jN; omega
       rw [e, Ts_skip _ hne]; exact h27)
    | (have hne : lvOf m (jN g) ≠ (g 28).toNat := fun h => hc.2 (by rw [hpw, h]; exact (ofNat_toNat' _).symm)
       have e : ((g 29).toNat + 16) / 16 = jN g + 1 := by unfold jN; omega
       rw [e]; exact hC'.skip hne)
    | skip
  · have hne : lvOf m (jN g) ≠ (g 28).toNat := fun h => hc.2.2 (by rw [hpw, h]; exact (ofNat_toNat' _).symm)
    have h1 : 1 ≤ (g 28).toNat := by have := hc.1; rw [e1] at this; omega
    have e28 : (g 28 - 1#64).toNat = (g 28).toNat - 1 := by
      rw [BitVec.toNat_sub, e1]; have := (g 28).isLt; omega
    have hj1 : jN g + 1 = nOf m := by
      have := congrArg BitVec.toNat hc.2.1; rw [hmul, hadd] at this; unfold jN; omega
    have e3 : Ts (lvOf m) (g 28).toNat (nOf m) (nOf m) = Ts (lvOf m) (g 28).toNat (jN g) (nOf m) := by
      have := Ts_skip (lvOf m) (v := (g 28).toNat) (j := jN g) (c := nOf m) hne
      rw [hj1] at this; exact this
    rw [e28, ← Ts_level (lvOf m) (g 28).toNat (nOf m) (nOf m) (Nat.le_refl _) h1, e3]; exact h26
  · have hne : lvOf m (jN g) ≠ (g 28).toNat := fun h => hc.2.2 (by rw [hpw, h]; exact (ofNat_toNat' _).symm)
    have h1 : 1 ≤ (g 28).toNat := by have := hc.1; rw [e1] at this; omega
    have e28 : (g 28 - 1#64).toNat = (g 28).toNat - 1 := by
      rw [BitVec.toNat_sub, e1]; have := (g 28).isLt; omega
    have hj1 : jN g + 1 = nOf m := by
      have := congrArg BitVec.toNat hc.2.1; rw [hmul, hadd] at this; unfold jN; omega
    have e3 : Ts (lvOf m) (g 28).toNat (nOf m) (nOf m) = Ts (lvOf m) (g 28).toNat (jN g) (nOf m) := by
      have := Ts_skip (lvOf m) (v := (g 28).toNat) (j := jN g) (c := nOf m) hne
      rw [hj1] at this; exact this
    rw [e28, ← Ts_level (lvOf m) (g 28).toNat (nOf m) (nOf m) (Nat.le_refl _) h1, e3]; exact h27
  · have hne : lvOf m (jN g) ≠ (g 28).toNat := fun h => hc.2.2 (by rw [hpw, h]; exact (ofNat_toNat' _).symm)
    have h1 : 1 ≤ (g 28).toNat := by have := hc.1; rw [e1] at this; omega
    have e28 : (g 28 - 1#64).toNat = (g 28).toNat - 1 := by
      rw [BitVec.toNat_sub, e1]; have := (g 28).isLt; omega
    have hj1 : jN g + 1 = nOf m := by
      have := congrArg BitVec.toNat hc.2.1; rw [hmul, hadd] at this; unfold jN; omega
    have e3 : Ts (lvOf m) (g 28).toNat (nOf m) (nOf m) = Ts (lvOf m) (g 28).toNat (jN g) (nOf m) := by
      have := Ts_skip (lvOf m) (v := (g 28).toNat) (j := jN g) (c := nOf m) hne
      rw [hj1] at this; exact this
    rw [e28]; exact hC'.level hne hj1 h1
  · have hlt := (word m.dmem (plP m + BitVec.ofNat 64 (16 * ((g 29).toNat / 16)))).isLt
    have := congrArg BitVec.toNat hc.2
    rw [hpw] at this
    simp only [BitVec.toNat_ofNat] at this
    unfold lvOf at *
    omega

omit [XHostV] in
/-- **A step inside the window, `out` and one block element**. -/
theorem stepElem (hv : PreV m) {d d' : MachineData} {p : BitVec 64} (hW : Wr m d) (hB : BlkA m d p)
    (hk : Kept d.dmem d'.dmem) {X : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem X) {e : BitVec 64}
    (he : ∀ a, InRange e 16 a → InRange p (16 * nOf m) a)
    (hX : ∀ a, X a → InRange (W 112 m) (stack + 112) a ∨ InRange (outP m) 24 a ∨ InRange e 16 a) :
    Wr m d' ∧ BlkA m d' p ∧ ∀ a, InRange p (16 * nOf m) a → ¬InRange e 16 a → d'.dmem.get? a = d.dmem.get? a := by
  have hcO := hv.sep.cell (c := (outP m, 24)) (by simp [own])
  have hcW := hv.cell0
  have hreg := hB.2.1.2.2.2
  have hnw := hB.2.1.1
  refine ⟨Wr.step hW hk hs fun a h => ?_, BlkA.step hB hk hs fun a h hr => ?_, fun a ha hne => hs a fun h => ?_⟩
  · rcases hX a h with h | h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inl (blkNone hB (he a h))
  · rcases hX a h with h | h | h
    · exact not_in_apart hcW.2.1 AllocModel.base_nw hcW.2.2 (InRange.mono h (by omega)) hr
    · exact not_in_apart hcO.2.1 AllocModel.base_nw hcO.2.2 h hr
    · exact not_in_apart hnw AllocModel.base_nw hreg (he a h) hr
  · have hn := blkNone hB ha
    rcases hX a h with h | h | h
    · have := mappedAt hcW.1 hcW.2.1 (InRange.mono h (by omega))
      rw [hn] at this
      cases this
    · have := mappedAt hcO.1 hcO.2.1 h
      rw [hn] at this
      cases this
    · exact hne h

/-- **A store's memory**: placement `j`'s window `(g 26, 1 << v)` in the block's element `j`, the rest as it was; `Wr`
and the block through it. -/
theorem storeLeaf (hv : PreV m) {P : (Nat → BitVec 64) → MachineData → Prop} {st st' : MachineState} {S : SState}
    {R : List (Nat × Nat × Nat)} (hC : At2H k m 80 (Ow m) cB P g st) (hm : Match (cB.envAt k g st.data) S st'.data)
    (hwr : wrOkR 80 R S = true) (hR : ∀ q ∈ R, q = (2, 0, 16) ∨ q = (1, 0, 24))
    (hr2 : cB.rs[2]? = some (31, 16)) (hr1 : cB.rs[1]? = some (5, 24)) (hw0 : loadSym S.mem 2 0 8 = .var 26)
    (hw8 : loadSym S.mem 2 8 8 = .bin .shl .W64 (.lit 1) (.var 28)) (hW : Wr m st.data)
    (hB : BlkA m st.data (g 19)) (hj : jN g < nOf m) (h29 : (g 29).toNat = 16 * jN g) (h28 : (g 28).toNat ≤ 30)
    (h26 : g 26 = qP m + BitVec.ofNat 64 (8 * Ts (lvOf m) (g 28).toNat (jN g) (nOf m)))
    (hlv : lvOf m (jN g) = (g 28).toNat) (hg31 : g 31 = g 19 + g 29) (hg5 : g 5 = outP m)
    (hC' : Cont m st.data.dmem (g 19) (g 28).toNat (jN g)) :
    Wr m st'.data ∧ BlkA m st'.data (g 19) ∧ Cont m st'.data.dmem (g 19) (g 28).toNat (jN g + 1) ∧
      word st'.data.dmem (g 31) = g 26 ∧
        word st'.data.dmem (g 31 + BitVec.ofNat 64 8) = BinOp.apply .shl .W64 1#64 (g 28) := by
  have hcells := At2H.leafCells hC rfl hm hwr
  have hkept : Kept st.data.dmem st'.data.dmem := hm.kept hC.wf
  have hsp := hv.sp
  have hrl := (rspOf m).isLt
  have hB0 := hB
  obtain ⟨-, ⟨hnw, hnone, hmap, hreg⟩, -, -⟩ := hB
  have hnw' := hnw
  unfold NoWrap at hnw'
  have hn := hv.cell0.2.1
  unfold NoWrap at hn
  have hWm : (W 112 m).toNat = (rspOf m).toNat - (stack + 112) := toNat_below hsp
  have hFb : (fb m 80).toNat = (rspOf m).toNat - 80 := toNat_below (by omega)
  have hg : g 31 = g 19 + BitVec.ofNat 64 (16 * jN g) := by
    rw [hg31]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, h29]
    omega
  have hmem : ∀ c ∈ cellsOf cB g R, c = (g 31 + BitVec.ofNat 64 0, 16 - 0) ∨
      c = (outP m + BitVec.ofNat 64 0, 24 - 0) := by
    intro c hc
    unfold cellsOf at hc
    obtain ⟨q, hq, hc⟩ := List.mem_filterMap.mp hc
    rcases hR q hq with rfl | rfl
    · left; simp only [hr2, Option.map_some, Option.some.injEq] at hc; rw [← hc]
    · right; simp only [hr1, Option.map_some, Option.some.injEq] at hc; rw [← hc, hg5]
  have hel : InRange (g 31 + BitVec.ofNat 64 0) (16 - 0) = InRange (g 19 + BitVec.ofNat 64 (16 * jN g)) 16 := by
    rw [hg]; simp
  have hblk : ∀ a, InRange (g 19 + BitVec.ofNat 64 (16 * jN g)) 16 a → InRange (g 19) (16 * nOf m) a := fun a h => by
    have hlt : (g 19 + BitVec.ofNat 64 (16 * jN g)).toNat = (g 19).toNat + 16 * jN g := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by omega)] at h
    rw [inRange_iff (by omega)]
    omega
  obtain ⟨hW', hB', hsame⟩ := stepElem hv hW hB0 hkept hcells (e := g 19 + BitVec.ofNat 64 (16 * jN g)) hblk
    (fun a ⟨c, hc, h⟩ => by
      rcases List.mem_cons.mp hc with rfl | hc
      · left
        have h' : InRange (fb m 80) 80 a := h
        rw [inRange_iff (by omega)] at h'
        rw [inRange_iff (by omega)]
        omega
      · rcases hmem c hc with rfl | rfl
        · right; right
          have h' : InRange (g 31 + BitVec.ofNat 64 0) (16 - 0) a := h
          rw [show g 31 + BitVec.ofNat 64 0 = g 19 + BitVec.ofNat 64 (16 * jN g) by rw [hg]; simp] at h'
          simpa using h'
        · right; left; simpa using h)
  have w0 := At2H.leafWord hC hm hr2 (o := 0) (by omega) hw0
  have w8 := At2H.leafWord hC hm hr2 (o := 8) (by omega) hw8
  rw [ev_var, vars_envAt] at w0
  rw [ev_bin, ev_lit, ev_var, vars_envAt] at w8
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  have hshl : BinOp.apply .shl .W64 1#64 (g 28) = BitVec.ofNat 64 (2 ^ (g 28).toNat) := by
    rw [← shl1 _ h28]; exact (ofNat_toNat' _).symm
  refine ⟨hW', hB', hC'.place hlv h28 hj ?_ ?_, w0, w8⟩
  · unfold pairAt winOf
    rw [show g 19 + BitVec.ofNat 64 (16 * jN g + 8) = g 31 + BitVec.ofNat 64 8 by
      rw [hg, BitVec.add_assoc, ← BitVec.ofNat_add], ← hg, w0, w8, hshl, hlv]
    simp only [show (g 28).toNat ≤ 30 from h28, ↓reduceIte, h26]
  · intro i hi hij
    have hs : ∀ j < 16, st'.data.dmem.get? (g 19 + BitVec.ofNat 64 (16 * i + j)) =
        st.data.dmem.get? (g 19 + BitVec.ofNat 64 (16 * i + j)) := fun j hj' => by
      have hlt : (g 19 + BitVec.ofNat 64 (16 * i + j)).toNat = (g 19).toNat + (16 * i + j) :=
        toNat_add_ofNat _ _ (by omega)
      apply hsame
      · rw [inRange_iff (by omega)]; omega
      · intro h2
        have hlt2 : (g 19 + BitVec.ofNat 64 (16 * jN g)).toNat = (g 19).toNat + 16 * jN g :=
          toNat_add_ofNat _ _ (by omega)
        rw [inRange_iff (by omega)] at h2
        have : i < jN g ∨ jN g < i := by omega
        rcases this with h3 | h3 <;> omega
    unfold pairAt
    have e1 : ∀ o, o ≤ 8 → word st'.data.dmem (g 19 + BitVec.ofNat 64 (16 * i + o)) =
        word st.data.dmem (g 19 + BitVec.ofNat 64 (16 * i + o)) := fun o ho =>
      word_same fun j hj' => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have := hs (o + j) (by omega)
        rw [show 16 * i + (o + j) = 16 * i + o + j by omega] at this
        exact this
    have e0 := e1 0 (by omega)
    have e8 := e1 8 (by omega)
    simp only [Nat.add_zero] at e0
    rw [e0, e8]

end

end

end X86.Auto.WSplit
