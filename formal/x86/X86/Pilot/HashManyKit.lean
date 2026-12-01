module

public import X86.Pilot.HashManyWalks

/-!
# Pilot: `hash_many_from_state_uninit`, the steps' kit

The precondition's places as numbers (`PN`), the frame and the pushes mapped (`mapG`, `mapSA`), an input's word
mapped and kept (`mapIn`, `datW`), the state's and the tables' bytes kept, what a write to the stack keeps (`doneK`,
`wrK`, `stAtK`), and `CallFrame.walk`'s apartness for literal ranges (`cf_hap`).
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

@[expose] public section

/-- The precondition's places and lengths as numbers. -/
structure PN (m : MachineData) : Prop where
  geo : Geo m
  d1 : (datOf m).toNat + dlenOf m < 2 ^ 64
  s1 : (stOf m).toNat + 200 ≤ 2 ^ 64
  o1 : (outOf m).toNat + olenOf m ≤ 2 ^ 64
  t1 : (T m).toNat + 3032 ≤ 2 ^ 64
  dT : (datOf m).toNat + dlenOf m ≤ (T m).toNat ∨ (T m).toNat + 3032 ≤ (datOf m).toNat
  sT : (stOf m).toNat + 200 ≤ (T m).toNat ∨ (T m).toNat + 3032 ≤ (stOf m).toNat
  oT : (outOf m).toNat + olenOf m ≤ (T m).toNat ∨ (T m).toNat + 3032 ≤ (outOf m).toNat
  dO : (datOf m).toNat + dlenOf m ≤ (outOf m).toNat ∨ (outOf m).toNat + olenOf m ≤ (datOf m).toNat
  sO : (stOf m).toNat + 200 ≤ (outOf m).toNat ∨ (outOf m).toNat + olenOf m ≤ (stOf m).toNat
  ol : olenOf m = 32 * nOf m
  olt : olenOf m < 2 ^ 63
  dl : dlenOf m = nOf m * lenOf m

section
variable [XHostV]

theorem pn {m : MachineData} (hpre : Pre m) : PN m := by
  have h1 := hpre.dNw; have h2 := hpre.sNw; have h3 := hpre.oNw; have h4 := hpre.kNw
  have a1 := hpre.dK; have a2 := hpre.sK; have a3 := hpre.oK; have a4 := hpre.dO; have a5 := hpre.sO
  have ho := hpre.oAl
  unfold NoWrap at h1 h2 h3 h4
  unfold Apart at a1 a2 a3 a4 a5
  exact ⟨geo hpre.kLo hpre.kNw, hpre.dLt, h2, h3, h4, a1, a2, a3, a4, a5, by unfold nOf; omega, hpre.oLt, hpre.dEq⟩

/-- The frame's first `n` bytes from `G`, mapped. -/
theorem mapG {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {n : Nat} (hn : n ≤ 2944) :
    Mapped d (G m) n ∧ NoWrap (G m) n := by
  have P := pn hpre
  have := P.geo.g; have := P.geo.f; have := P.geo.t; have := P.geo.lo; have := P.t1
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

/-- The pushes and the return address. -/
theorem mapSA {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (SA m) 56 ∧ NoWrap (SA m) 56 := by
  have P := pn hpre
  have := P.geo.sa; have := P.geo.t; have := P.geo.lo; have := P.t1
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

theorem inp_nat {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i ≤ nOf m) :
    (inp m i).toNat = (datOf m).toNat + i * lenOf m := by
  have P := pn hpre
  have := P.d1
  have hle : i * lenOf m ≤ nOf m * lenOf m := Nat.mul_le_mul_right _ hi
  unfold inp
  rw [toNat_add_ofNat _ _ (by rw [P.dl] at *; omega)]

theorem inpo_nat {m : MachineData} (hpre : Pre m) {i o : Nat} (hi : i < nOf m) (ho : o ≤ lenOf m) :
    (inp m i + BitVec.ofNat 64 o).toNat = (datOf m).toNat + i * lenOf m + o := by
  have P := pn hpre
  have d1 := P.d1
  rw [P.dl] at d1
  have hle : (i + 1) * lenOf m ≤ nOf m * lenOf m := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at hle
  have e := inp_nat hpre (Nat.le_of_lt hi)
  rw [toNat_add_ofNat _ _ (by rw [e]; omega), e]

/-- Bytes `o .. o + n` of input `i`, mapped. -/
theorem mapIn {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {i o n : Nat} (hi : i < nOf m)
    (h : o + n ≤ lenOf m) : Mapped d (inp m i + BitVec.ofNat 64 o) n ∧ NoWrap (inp m i + BitVec.ofNat 64 o) n := by
  have P := pn hpre
  have := P.d1
  have hle : (i + 1) * lenOf m ≤ nOf m * lenOf m := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at hle
  have e := inpo_nat hpre hi (o := o) (by omega)
  exact part_ok hpre.dMap hpre.dNw hk (by rw [e]; omega) (by rw [e, P.dl] at *; omega)

/-- A byte of input `i` is not written. -/
theorem notWrIn {m : MachineData} (hpre : Pre m) {c i o : Nat} (hc : c ≤ nOf m) (hi : i < nOf m)
    (ho : o < lenOf m) : ¬Wr m c (inp m i + BitVec.ofNat 64 o) := by
  have P := pn hpre
  have := P.d1; have := P.o1; have := P.t1; have := P.dT; have := P.dO; have := P.ol; have := P.dl
  have hle : (i + 1) * lenOf m ≤ nOf m * lenOf m := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at hle
  have e := inpo_nat hpre hi (o := o) (Nat.le_of_lt ho)
  rintro (h | h)
  · rw [inRange_iff (by omega), e] at h; omega
  · rw [inRange_iff (by omega), e] at h; omega

/-- A word of input `i`, as the entry's. -/
theorem datW {m : MachineData} (hpre : Pre m) {d : DataMem} {c : Nat} (hf : SameOutside m.dmem d (Wr m c))
    (hc : c ≤ nOf m) {i o : Nat} (hi : i < nOf m) (ho : o + 8 ≤ lenOf m) :
    word d (inp m i + BitVec.ofNat 64 o) = word m.dmem (inp m i + BitVec.ofNat 64 o) :=
  hf.word fun t ht => by rw [← add_ofNat_add]; exact notWrIn hpre hc hi (by omega)

/-- A byte of input `i`, as the entry's. -/
theorem datB {m : MachineData} (hpre : Pre m) {d : DataMem} {c : Nat} (hf : SameOutside m.dmem d (Wr m c))
    (hc : c ≤ nOf m) {i o : Nat} (hi : i < nOf m) (ho : o < lenOf m) :
    d.get? (inp m i + BitVec.ofNat 64 o) = m.dmem.get? (inp m i + BitVec.ofNat 64 o) :=
  hf _ (notWrIn hpre hc hi ho)

/-- A byte of the state is not written. -/
theorem notWrSt {m : MachineData} (hpre : Pre m) {c o : Nat} (hc : c ≤ nOf m) (ho : o < 200) :
    ¬Wr m c (stOf m + BitVec.ofNat 64 o) := by
  have P := pn hpre
  have := P.s1; have := P.o1; have := P.t1; have := P.sT; have := P.sO; have := P.ol
  rintro (h | h)
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega

theorem stW {m : MachineData} (hpre : Pre m) {d : DataMem} {c : Nat} (hf : SameOutside m.dmem d (Wr m c))
    (hc : c ≤ nOf m) {o : Nat} (ho : o + 8 ≤ 200) :
    word d (stOf m + BitVec.ofNat 64 o) = word m.dmem (stOf m + BitVec.ofNat 64 o) :=
  hf.word fun t ht => by rw [← add_ofNat_add]; exact notWrSt hpre hc (by omega)

/-- A table's bytes, apart from the stack and `out`, are kept. -/
theorem tblK {m : MachineData} (hpre : Pre m) {d : DataMem} {c : Nat} (hf : SameOutside m.dmem d (Wr m c))
    (hc : c ≤ nOf m) {a : BitVec 64} {bs : List UInt8} (hb : BytesAt m.dmem a bs) (hn : NoWrap a bs.length)
    (hK : Apart a bs.length (T m) 3032) (hO : Apart a bs.length (outOf m) (olenOf m)) : BytesAt d a bs := by
  have P := pn hpre
  have := P.o1; have := P.t1; have := P.ol
  unfold NoWrap at hn
  unfold Apart at hK hO
  refine hb.of_sameOutside hf fun j hj => ?_
  rintro (h | h)
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega

/-- A byte of digest bytes `o` is not on the stack. -/
theorem outNotT {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < olenOf m) :
    ¬InRange (T m) 3024 (outOf m + BitVec.ofNat 64 o) := by
  have P := pn hpre
  have := P.o1; have := P.t1; have := P.oT
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]; omega

/-- Written digests survive a write to the stack. -/
theorem doneK {m : MachineData} (hpre : Pre m) {d d' : DataMem} {c : Nat} (hd : Done m d c) (hc : c ≤ nOf m)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ p, X p → InRange (T m) 3024 p) : Done m d' c := by
  have P := pn hpre
  intro i hi j hj
  rw [hf.word fun t ht hx => outNotT hpre (o := 32 * i + 8 * j + t) (by rw [P.ol]; omega)
    (by rw [add_ofNat_add]; exact hX _ hx)]
  exact hd i hi j hj

omit [XHostV] in
theorem wrK {m : MachineData} {d d' : DataMem} {c : Nat} (hw : SameOutside m.dmem d (Wr m c))
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ p, X p → InRange (T m) 3024 p) :
    SameOutside m.dmem d' (Wr m c) := (hw.trans hf).mono fun p h => h.elim id fun h => .inr (hX p h)

/-- The frame's bytes from `G` are on the stack. -/
theorem gT {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 2944) {p : BitVec 64}
    (hp : InRange (G m + BitVec.ofNat 64 o) n p) : InRange (T m) 3024 p := by
  have P := pn hpre
  have := P.geo.g; have := P.geo.f; have := P.geo.t; have := P.geo.lo; have := P.t1
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hp
  rw [inRange_iff (by omega)]; omega

theorem saT {m : MachineData} (hpre : Pre m) {p : BitVec 64} (hp : InRange (SA m) 48 p) : InRange (T m) 3024 p := by
  have P := pn hpre
  have := P.geo.sa; have := P.geo.t; have := P.geo.lo; have := P.t1
  rw [inRange_iff (by omega)] at hp
  rw [inRange_iff (by omega)]; omega

omit [XHostV] in
/-- The state's lanes survive a write that misses them. -/
theorem stAtK {m : MachineData} {d d' : DataMem} {v : Nat → Nat → BitVec 64} (hs : StAt m d v)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ j < 25, ∀ s < 4, ∀ t < 8, ¬X (F m + BitVec.ofNat 64 (1088 + 32 * j + 8 * s) + BitVec.ofNat 64 t)) :
    StAt m d' v := fun j hj s hs' => (hf.word (hX j hj s hs')).trans (hs j hj s hs')

/-- A write below `G + 2112` misses the state's lanes. -/
theorem stLo {m : MachineData} (hpre : Pre m) {j s t : Nat} (hj : j < 25) (hs : s < 4) (ht : t < 8) :
    ¬InRange (G m) 2112 (F m + BitVec.ofNat 64 (1088 + 32 * j + 8 * s) + BitVec.ofNat 64 t) := by
  have P := pn hpre
  have := P.geo.g; have := P.geo.f; have := P.geo.t; have := P.geo.lo; have := P.t1
  rw [fo, ← add_ofNat_add]
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]; omega

/-- Group `g`'s context after a write to the stack, the registers it reads kept. -/
theorem GC.step {m : MachineData} {g : Nat} {st st' : MachineState} (hpre : Pre m) (h : GC m g st)
    (hcf : CallFrame m (SA m) (ws m) st'.data) (hcc : CallFrame m (G m) (cs m ++ gw m g) st'.data)
    (hrsp : rspOf st'.data = F m) (hbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (h12 : st'.data.regs.get64 .r12 = st.data.regs.get64 .r12)
    (h13 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → InRange (T m) 3024 p) : GC m g st' :=
  ⟨h.lt, hcf, hcc, hrsp, hbp.trans h.rbp, h12.trans h.r12, h13.trans h.r13, hbx.trans h.rbx,
    doneK hpre h.done (by have := h.lt; omega) hf hX, wrK h.frame hf hX⟩

/-- The pushes miss a range of the frame. -/
theorem saNot {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 2944) :
    ∀ p ∈ ws m, ∀ j < 8,
      ¬InRange (G m + BitVec.ofNat 64 o) n (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  have P := pn hpre
  have := P.geo.g; have := P.geo.f; have := P.geo.sa; have := P.geo.t; have := P.geo.lo; have := P.t1
  intro p hp j hj
  have hp1 : p.1 ≤ 48 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  rw [← add_ofNat_add, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] in
/-- The bytes a frame-only walk writes. -/
theorem frameW [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st' : MachineState} {m : MachineData} {sz : Nat}
    (hm : Match (Env.ofMachine d ((G m, sz) :: R) vars ret) S st'.data)
    (hwf : (Env.ofMachine d ((G m, sz) :: R) vars ret).WF) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true)
    (hl : lim.all (fun p => p.1 == 0 && decide (0 ≤ p.2.1) && decide (p.2.2 ≤ sz)) = true) :
    SameOutside d.dmem st'.data.dmem (InRange (G m) sz) := by
  have h := hm.sameOutside_range hwf hw (r := 0) (sz := sz) (lo := 0) (hi := sz) rfl (hwf.noWrap 0 _ _ rfl) hl
  simpa only [BitVec.add_zero, Nat.sub_zero, Env.ofMachine_mem0] using h

omit [XHostV] in
theorem zoneG {d : MachineData} {m : MachineData} (h : rspOf d = G m + BitVec.ofNat 64 1016) :
    rspOf d - BitVec.ofNat 64 40 = G m + BitVec.ofNat 64 976 := by
  rw [h, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 976 + BitVec.ofNat 64 40 by decide, ← BitVec.add_assoc,
    BitVec.add_sub_cancel]

theorem gT0 {m : MachineData} (hpre : Pre m) {n : Nat} (h : n ≤ 2944) {p : BitVec 64} (hp : InRange (G m) n p) :
    InRange (T m) 3024 p :=
  gT hpre (o := 0) (n := n) (by omega) (by rwa [BitVec.add_zero])

omit [XHostV] in
/-- A callee writing two windows of the frame misses frame words that `wordsOff` keeps apart from both. -/
theorem words_off2 {B : BitVec 64} {N : Nat} (hn : NoWrap B N) {lo1 n1 lo2 n2 : Nat} (h1 : lo1 + n1 ≤ N)
    (h2 : lo2 + n2 ≤ N) {L : List (Nat × BitVec 64)} (hw1 : wordsOff L N lo1 n1 = true)
    (hw2 : wordsOff L N lo2 n2 = true) : ∀ p ∈ L, ∀ j < 8,
      ¬(InRange (B + BitVec.ofNat 64 lo1) n1 (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
        InRange (B + BitVec.ofNat 64 lo2) n2 (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)) :=
  fun p hp j hj hin => hin.elim (words_off hn hw1 h1 p hp j hj) (words_off hn hw2 h2 p hp j hj)

omit [XHostV] in
theorem fG (m : MachineData) : F m = G m + BitVec.ofNat 64 1024 := fg m

end

end

end X86.Pilot.HashMany

/-- Closes `CallFrame.walk`'s apartness over a literal list of ranges, each by `omega` on the places in context. -/
macro "cf_hap" : tactic => `(tactic| (
  intro q hq hne b sz' hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  repeat' (first | (obtain hq1 | hq := hq; subst hq1) | subst hq)
  all_goals
    dsimp only at hb hne ⊢
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨hb1, hb2⟩ := hb
    subst hb1 hb2
    unfold X86.Apart
    omega))
