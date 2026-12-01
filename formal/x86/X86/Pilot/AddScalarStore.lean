module

public import X86.Pilot.AddScalarPush
public meta import X86.Code.F.Add_scalar_364b598d
public meta import X86.Sym

/-!
# `ProverState::add_scalar`: the store and the contract

The store of `s` at the slot after the stream's elements and of the length, the pops, the return (`store`, its leaf's
facts by `stFrame`, `stHdr`, `stElems`, `stFr`, `stSaved`), and the contract (`spec`).
-/

namespace X86.Pilot.AddScalar

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.AddScalarWalks
  X86.Code.F.Add_scalar_364b598d

@[expose] public section

/-- A two-word element. -/
theorem elem2 (d : DataMem) (p : BitVec 64) (j : Nat) :
    elem d p 2 j =
      [word d (p + BitVec.ofNat 64 (16 * j)), word d (p + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8)] := by
  show [word d (p + BitVec.ofNat 64 (8 * (2 * j + 0))), word d (p + BitVec.ofNat 64 (8 * (2 * j + 1)))] = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (2 * j + 0) = 16 * j by omega,
    show 8 * (2 * j + 1) = 16 * j + 8 by omega]

theorem shl4 {n : Nat} (hn : n < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mul_comm]

theorem keepM {d1 d2 : DataMem} {R : BitVec 64 → Prop} (h : ∀ q, ¬R q → (d1.get? q).isSome → (d2.get? q).isSome)
    {a : BitVec 64} {n : Nat} (hm : Mapped d1 a n) (ho : ∀ i < n, ¬R (a + BitVec.ofNat 64 i)) : Mapped d2 a n :=
  fun i hi => h _ (ho i hi) (hm i hi)

variable [AllocModel] [XHostV]

/-- The slot after the elements. -/
def sl (d : DataMem) (m : MachineData) : BitVec 64 := ptrAt d (vOf m) + BitVec.ofNat 64 (16 * lenM m)

/-- The store's environment: the frame, the header, the slot. -/
abbrev Es (st : MachineState) (m : MachineData) : Env :=
  Env.ofMachine st.data [(B m, 56), (vOf m, 24), (sl st.data.dmem m, 16)] (fun _ => 0) 0

omit [XHostV] in
/-- The store's geometry as numbers. -/
theorem stNums {m : MachineData} {st : MachineState} (hS : St m st) :
    capAt st.data.dmem (vOf m) ≠ 0 ∧
      (ptrAt st.data.dmem (vOf m)).toNat + capAt st.data.dmem (vOf m) * 16 ≤ 2 ^ 64 ∧
      16 * lenM m + 16 ≤ capAt st.data.dmem (vOf m) * 16 ∧
      (sl st.data.dmem m).toNat = (ptrAt st.data.dmem (vOf m)).toNat + 16 * lenM m ∧
      ((ptrAt st.data.dmem (vOf m)).toNat + capAt st.data.dmem (vOf m) * 16 ≤ (W 384 m).toNat ∨
        (W 384 m).toNat + (stack + 392) ≤ (ptrAt st.data.dmem (vOf m)).toNat) ∧
      ((ptrAt st.data.dmem (vOf m)).toNat + capAt st.data.dmem (vOf m) * 16 ≤ (vOf m).toNat ∨
        (vOf m).toNat + 24 ≤ (ptrAt st.data.dmem (vOf m)).toNat) ∧
      ((ptrAt st.data.dmem (vOf m)).toNat + capAt st.data.dmem (vOf m) * 16 ≤ (selfOf m).toNat ∨
        (selfOf m).toNat + 232 ≤ (ptrAt st.data.dmem (vOf m)).toNat) := by
  have hlt := hS.lt
  have hc : capAt st.data.dmem (vOf m) ≠ 0 := by omega
  obtain ⟨-, -, -, o4, -, o6⟩ := hS.vec.own hc
  have bW := hS.bW
  have bS := hS.bS
  unfold NoWrap at o4
  unfold Apart at bW o6 bS
  have hc16 : 16 * lenM m + 16 ≤ capAt st.data.dmem (vOf m) * 16 := by omega
  refine ⟨hc, o4, hc16, ?_, bW, o6, bS⟩
  unfold sl
  rw [toNat_add_ofNat _ _ (by omega)]

/-- The store's environment is well formed. -/
theorem stWf {m : MachineData} (hpre : Pre m) {st : MachineState} (hS : St m st) : (Es st m).WF := by
  obtain ⟨hB, hW, h0, w0, s0, sW, wG, sG, b0, hv⟩ := geo hpre
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre
  obtain ⟨hvM0, hvN⟩ := hdr_ok hpre
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  obtain ⟨-, -, o3, o4, -, -⟩ := hS.vec.own hc
  have hBm : Mapped st.data.dmem (B m) 56 := keepM hS.ko hBm0 (oldB hpre)
  have hvM : Mapped st.data.dmem (vOf m) 24 :=
    keepM hS.ko hvM0 (oldOut hpre hvN fun hc => (hpre.vec.own hc).2.2.2.2.2)
  have hsM : Mapped st.data.dmem (sl st.data.dmem m) 16 := mapped_sub o3 o4 (by omega) (by omega)
  have hsN : NoWrap (sl st.data.dmem m) 16 := by unfold NoWrap; omega_only [n1, n2, n3]
  have vB : (B m).toNat + 56 ≤ (vOf m).toNat ∨ (vOf m).toNat + 24 ≤ (B m).toNat := by
    omega_only [hB, hW, h0, w0, s0, sW, hv]
  have sB : (B m).toNat + 56 ≤ (sl st.data.dmem m).toNat ∨ (sl st.data.dmem m).toNat + 16 ≤ (B m).toNat := by
    omega_only [hB, hW, h0, w0, n1, n2, n3, n4]
  have sv : (vOf m).toNat + 24 ≤ (sl st.data.dmem m).toNat ∨ (sl st.data.dmem m).toNat + 16 ≤ (vOf m).toNat := by
    omega_only [n1, n2, n3, n5]
  have hBn' := hBn
  have hvN' := hvN
  have hsN' := hsN
  unfold NoWrap at hBn' hvN' hsN'
  unfold Es
  env_with [⟨hBm, hBn⟩, ⟨hvM, hvN⟩, ⟨hsM, hsN⟩] [vB, sB, sv, hBn', hvN', hsN']

theorem len16 {m : MachineData} (hpre : Pre m) : 16 * lenM m < 2 ^ 63 := by
  have h1 := hpre.vec.le
  have h2 := hpre.vec.capOk
  exact (show 16 * lenAt m.dmem (vOf m) < 2 ^ 63 by omega)

/-- The walk's writes: the length and the slot. -/
theorem stFrame {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) :
    SameOutside st.data.dmem st'.data.dmem
      (fun q => InRange (vOf m + BitVec.ofNat 64 16) 8 q ∨ InRange (sl st.data.dmem m) 16 q) := by
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  obtain ⟨-, -, -, -, s0, -, -, -, -, hv⟩ := geo hpre
  ok_split wS_ok with hk hsp hpop hw16 hw0 hw8 hww hr
  refine ((hm'.sameOutside_within (stWf hpre hS) hww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [Es, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    left
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [hv, s0])]; omega_only [hv, s0]),
      toNat_add_ofNat _ _ (by omega_only [hv, s0])]
    omega_only [h1, h2]
  · simp only [Es, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    right
    rw [inRange_iff (by omega_only [n1, n2, n3])]
    omega_only [h1, h2]

/-- The header after the store: the block kept, the length incremented, still a vector. -/
theorem stHdr {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) :
    ptrAt st'.data.dmem (vOf m) = ptrAt st.data.dmem (vOf m) ∧
      capAt st'.data.dmem (vOf m) = capAt st.data.dmem (vOf m) ∧ lenAt st'.data.dmem (vOf m) = lenM m + 1 ∧
      (∀ q, live st'.data.dmem q = live st.data.dmem q) ∧ VecAt st'.data.dmem (vOf m) 16 := by
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  obtain ⟨-, -, -, -, s0, -, -, sG, b0, hv⟩ := geo hpre
  have hlen := len16 hpre
  have hwf := stWf hpre hS
  have hfw := stFrame hpre hS hm'
  ok_split wS_ok with hk hsp hpop hw16 hw0 hw8 hww hr
  have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have hvo : ∀ o i : Nat, o + i < 16 →
      ¬(InRange (vOf m + BitVec.ofNat 64 16) 8 (vOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
        InRange (sl st.data.dmem m) 16 (vOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) := fun o i hi => by
    have e : (vOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (vOf m).toNat + (o + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hv, s0, hi])]
    rintro (h | h)
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [hv, s0])]; omega_only [hv, s0]), e,
        toNat_add_ofNat _ _ (by omega_only [hv, s0])] at h
      omega_only [h, hi]
    · rw [inRange_iff (by omega_only [n1, n2, n3]), e] at h
      omega_only [h, n1, n2, n3, n5, hi]
  have hv0 : word st'.data.dmem (vOf m) = word st.data.dmem (vOf m) := hfw.word fun i hi => by
    have := hvo 0 i (by omega); rw [BitVec.add_zero] at this; exact this
  have hv8 : ptrAt st'.data.dmem (vOf m) = ptrAt st.data.dmem (vOf m) := hfw.word fun i hi => hvo 8 i (by omega)
  have hcap : capAt st'.data.dmem (vOf m) = capAt st.data.dmem (vOf m) := by unfold capAt; rw [hv0]
  have hl : lenAt st'.data.dmem (vOf m) = lenM m + 1 := by
    unfold lenAt
    rw [hm'.word hwf (r := 1) (sz := 24) (by rw [hr]; rfl) rfl (by decide), hw16]
    show (BinOp.apply .add .W64 (reg st.data .r12) (BitVec.ofNat 64 1)).toNat = _
    rw [hS.r12]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  have hlive : ∀ q, live st'.data.dmem q = live st.data.dmem q := GrowKit.live_of_same hfw fun i hi => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [b0, hi])
    rintro (h | h)
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [hv, s0])]; omega_only [hv, s0]), e,
        toNat_add_ofNat _ _ (by omega_only [hv, s0])] at h
      omega_only [h, hv, sG, hi]
    · obtain ⟨-, -, -, -, o5, -⟩ := hS.vec.own hc
      unfold Apart at o5
      rw [inRange_iff (by omega_only [n1, n2, n3]), e] at h
      omega_only [h, n1, n2, n3, o5, hi]
  refine ⟨hv8, hcap, hl, hlive, by rw [hl, hcap]; have := hS.lt; omega, by rw [hcap]; exact hS.vec.capOk,
    fun h0' => ?_⟩
  rw [hcap] at h0' ⊢
  rw [hv8]
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hS.vec.own h0'
  exact ⟨p1, by rw [hlive]; exact p2, p3.of_kept hk', p4, p5, p6⟩

/-- `self`'s words after the store. -/
theorem stSelf {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) {o : Nat} (ho : o + 8 ≤ 232) :
    word st'.data.dmem (selfOf m + BitVec.ofNat 64 o) = word st.data.dmem (selfOf m + BitVec.ofNat 64 o) := by
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  obtain ⟨-, -, -, -, s0, -, -, -, -, hv⟩ := geo hpre
  refine (stFrame hpre hS hm').word fun i hi => ?_
  have e : (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (selfOf m).toNat + (o + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [s0, ho, hi])]
  rintro (h | h)
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [hv, s0])]; omega_only [hv, s0]), e,
      toNat_add_ofNat _ _ (by omega_only [hv, s0]), hv] at h
    omega_only [h, ho, hi]
  · rw [inRange_iff (by omega_only [n1, n2, n3]), e] at h
    omega_only [h, n1, n2, n3, n6, ho, hi]

/-- The elements after the store: `s` pushed. -/
theorem stElems {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) :
    elems st'.data.dmem (ptrAt st'.data.dmem (vOf m)) 2 (lenAt st'.data.dmem (vOf m)) =
      xsOf m ++ [[c0Of m, c1Of m]] := by
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  obtain ⟨-, -, -, -, s0, -, -, -, -, hv⟩ := geo hpre
  have hwf := stWf hpre hS
  have hfw := stFrame hpre hS hm'
  obtain ⟨hv8, -, hl, -, -⟩ := stHdr hpre hS hm'
  ok_split wS_ok with hk hsp hpop hw16 hw0 hw8 hww hr
  have hW2 : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (sl st.data.dmem m + BitVec.ofNat 64 o) =
      (loadSym wS.S0.mem 2 o 8).eval (Es st m) :=
    fun o ho => hm'.word hwf (r := 2) (sz := 16) (by rw [hr]; rfl) rfl ho
  have hel : elem st'.data.dmem (ptrAt st.data.dmem (vOf m)) 2 (lenM m) = [c0Of m, c1Of m] := by
    rw [elem2]
    have e0 := hW2 0 (by decide)
    rw [BitVec.add_zero, hw0] at e0
    have e8 := hW2 8 (by decide)
    rw [hw8] at e8
    show [word st'.data.dmem (sl st.data.dmem m), word st'.data.dmem (sl st.data.dmem m + BitVec.ofNat 64 8)] = _
    rw [e0, e8]
    show [reg st.data .r15, reg st.data .r14] = _
    rw [hS.r15, hS.r14]
  have hX : ∀ i < 8 * (2 * lenM m), ¬(InRange (vOf m + BitVec.ofNat 64 16) 8 (ptrAt st.data.dmem (vOf m) +
      BitVec.ofNat 64 i) ∨ InRange (sl st.data.dmem m) 16 (ptrAt st.data.dmem (vOf m) + BitVec.ofNat 64 i)) := by
    intro i hi
    have e : (ptrAt st.data.dmem (vOf m) + BitVec.ofNat 64 i).toNat = (ptrAt st.data.dmem (vOf m)).toNat + i :=
      toNat_add_ofNat _ _ (by omega_only [n1, n2, hi])
    rintro (h | h)
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [hv, s0])]; omega_only [hv, s0]), e,
        toNat_add_ofNat _ _ (by omega_only [hv, s0])] at h
      omega_only [h, n1, n2, n5, hi]
    · rw [inRange_iff (by omega_only [n1, n2, n3]), e, n3] at h
      omega_only [h, hi]
  rw [hv8, hl, elems_push' hfw hX, hS.xs, hel]

omit [AllocModel] [XHostV] in
theorem in_below {a b q : BitVec 64} {n N o : Nat} (hb : b.toNat = a.toNat + o) (hN : o + n ≤ N)
    (h : InRange b n q) : InRange a N q := by
  unfold InRange at *
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  have := a.isLt
  have := b.isLt
  omega

/-- The contract's frame after the store. -/
theorem stFr {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) : SameOutside m.dmem st'.data.dmem (Fr m st'.data.dmem) := by
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  obtain ⟨-, -, -, -, s0, -, -, -, -, hv⟩ := geo hpre
  obtain ⟨hv8, hcap, -, -, -⟩ := stHdr hpre hS hm'
  have h24 : (selfOf m + BitVec.ofNat 64 24).toNat = (selfOf m).toNat + 24 :=
    toNat_add_ofNat _ _ (by omega_only [s0])
  refine (hS.fr.trans (stFrame hpre hS hm')).mono fun q h => ?_
  unfold Fr
  rw [hv8, hcap]
  rcases h with (h | h | h | h | h | h) | h | h
  · exact .inl (AddScalar.inRange_le h (by decide))
  · exact .inl (in_below (o := 208) (by rw [hv, h24]) (by decide) h)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inl (in_below (o := 224) (by rw [toNat_add_ofNat _ _ (by omega_only [hv, s0]), hv, h24])
      (by decide) h)
  · exact .inr (.inr (.inl (in_below (o := 16 * lenM m) (by rw [n3]) (by omega_only [n2]) h)))

omit [XHostV] in
theorem St.word_at {m : MachineData} {st : MachineState} (hS : St m st) {o : Nat} {v : BitVec 64}
    (hp : (o, v) ∈ ws m) : word st.data.dmem (B m + BitVec.ofNat 64 o) = v := hS.words _ hp

/-- The frame mapped at the store. -/
theorem stBm {m : MachineData} (hpre : Pre m) {st : MachineState} (hS : St m st) : Mapped st.data.dmem (B m) 56 :=
  keepM hS.ko (frame_ok hpre).1 (oldB hpre)

/-- The callee-saved registers after the store's pops. -/
theorem stSaved {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) : ∀ q, calleeSaved q = true → reg st'.data q = reg m q := by
  ok_split wS_ok with hk hsp hpop hw16 hw0 hw8 hww hr
  refine exit_saved (d := st.data) (R := [(B m, 56), (vOf m, 24), (sl st.data.dmem m, 16)]) (b := B m) (sz := 56)
    hm' (r := 0) rfl (stBm hpre hS) hpop (fun p hp => ?_) (fun q hq hn => ?_)
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by decide, (hS.word_at (by simp [ws]))⟩
    · exact ⟨by decide, (hS.word_at (by simp [ws]))⟩
    · exact ⟨by decide, (hS.word_at (by simp [ws]))⟩
    · exact ⟨by decide, (hS.word_at (by simp [ws]))⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hS.rbp | exact hS.r13 | exact absurd (by simp [pops]) hn

/-- The contract's postcondition after the store. -/
theorem stPost {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) : Post m st'.data := by
  have hwf := stWf hpre hS
  obtain ⟨hv8, hcap, -, hlive, hV⟩ := stHdr hpre hS hm'
  have hrel : Realloc m.dmem st'.data.dmem (ptrM m) (blkM m) (ptrAt st'.data.dmem (vOf m))
      (capAt st'.data.dmem (vOf m) * 16) := by
    rw [hv8, hcap]
    exact hS.rel.keep hlive
  exact ⟨fun j hj => (stSelf hpre hS hm' (by omega)).trans (hS.lanes j hj),
    (stSelf hpre hS hm' (by decide)).trans hS.cnt, hV, stElems hpre hS hm', hrel, stFr hpre hS hm',
    ⟨stSaved hpre hS hm', hS.ko.trans (hm'.kept hwf), hm'.df.trans hS.df⟩⟩

omit [AllocModel] [XHostV] in
theorem b56 (m : MachineData) : B m + BitVec.ofNat 64 56 = rspOf m + 8#64 := by
  unfold B; rw [← r_add 48 m, BitVec.add_assoc]; rfl

/-- **The store's return**: the leaf's facts give the contract. -/
theorem storeLeaf {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval (Es st m))) : Ret m st' := by
  ok_split wS_ok with hk hsp hpop hw16 hw0 hw8 hww hr
  exact ⟨exit_ret (d := st.data) (R := [(B m, 56), (vOf m, 24), (sl st.data.dmem m, 16)]) (b := B m) (sz := 56)
      (r := 0) rfl (stBm hpre hS) (o := 48) (by decide) (hS.word_at (by simp [ws])) hpc',
    exit_rsp (d := st.data) (R := [(B m, 56), (vOf m, 24), (sl st.data.dmem m, 16)]) (b := B m) (sz := 56) hm'
      (r := 0) rfl hsp (k := 56) (b56 m), stPost hpre hS hm'⟩

/-- **The store**: `s` at the slot after the elements, the length incremented, the return. -/
theorem store {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 16)) (hS : St m st) : Eventually (stepX) (Ret m) st := by
  have hrsp := hS.rsp
  have hrbx : reg st.data .rbx = vOf m + BitVec.ofInt 64 (-232) := hS.rbx.trans (self_ptr m).symm
  have hr12 := hS.r12
  have hvM : Mapped st.data.dmem (vOf m) 24 :=
    keepM hS.ko (hdr_ok hpre).1 (oldOut hpre (hdr_ok hpre).2 fun hc => (hpre.vec.own hc).2.2.2.2.2)
  have hl := len16 hpre
  have hm : Match (Es st m) SS st.data := by
    match_with using [SS, slotS, Es] [hrsp, hrbx, hr12, sl] []
    show BinOp.apply .add .W64 ((Es st m).load 1 8 8)
      (BinOp.apply .shl .W64 (reg st.data .r12) (BitVec.ofNat 64 4)) = (Es st m).base 2 + BitVec.ofInt 64 0
    rw [load_eq (r := 1) rfl hvM (by decide), hr12, shl4 (by omega), Env.base_eq (r := 2) rfl,
      show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  exact walk_then hp wS (stWf hpre hS) (by walk_ret) hpc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ (storeLeaf hpre hS hm' hpc'), trivial⟩

/-- **The contract**: placed anywhere, with `absorb`'s and `grow_one`'s contracts at their labels, `add_scalar`
records the scalar and pushes it. -/
theorem spec {k : Nat} (hp : Placed code k) (hab : Spec (Labels.label absL) FsAbsorb.Pre FsAbsorb.Post)
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hab hpre) fun st0 ⟨hpc0, hH0⟩ => ?_
  exact Eventually.bind (full hp hg hpre hpc0 hH0) fun st1 ⟨hpc1, hS⟩ => store hp hpre hpc1 hS

end

end X86.Pilot.AddScalar
