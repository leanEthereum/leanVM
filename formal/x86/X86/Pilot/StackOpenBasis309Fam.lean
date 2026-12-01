module

public import X86.Pilot.DispatchAllocRg
public import X86.Pilot.NC36Model
public import X86.Pilot.StackOpenBasisDefs

/-!
# `stack_open::open`'s basis: the claim blocks' pool task as a `dispatch` family

`open` calls `dispatch(n + 1, New_call_36, &closure)` with the closure at frame 1264 (`&captures`, the claims'
`Vec<&StackClaim>` pointer `cv`, `n + 1`, `&lane_vars` at frame 624, the claims' blocks `blk`). The family
`fam m cv blk`: stack `AllocModel.stack + 488` (`NC36Model.Pre`'s), inputs the closure, the `&StackClaim`s, `lane_vars`,
the claims (the point claims, the OOD claim's copy at frame 1056), their points and `eq_table_serial`'s table; range
`s..e`'s outputs its 40-byte slots of `blk`; its result `NC36Model.Post`. `DAt`: what `open` knows at the call, each
input piece a `RoP` (data memory, not wrapping, apart from the registry, missing `blk`). `pre_of`: `NC36Model.Pre` at
every range's entry; `out_of`: its postcondition is the family's return; `apre`: `APreRg` at the call.
-/

namespace X86.Pilot.StackOpenBasis309

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
  X86.Pilot.DispatchAllocRg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenBasis
open X86.End (stackWin)

@[expose] public section

variable [XHostV] [AllocModel]

/-! ## The family -/

/-- Claim `i`'s `StackClaim`: a point claim, or the OOD claim's copy at frame 1056. -/
def clA (m : MachineData) (i : Nat) : BitVec 64 := if i < clN m then at' (clP m) (32 * i) else at' (B m) 1056

/-- Claim `i`'s point at the dispatch entry `md`: pointer and length. -/
def ptD (m md : MachineData) (i : Nat) : BitVec 64 := word md.dmem (clA m i + BitVec.ofNat 64 8)
def plD (m md : MachineData) (i : Nat) : Nat := (word md.dmem (clA m i + BitVec.ofNat 64 16)).toNat

/-- The bytes the task reads. -/
def roB (m : MachineData) (cv : BitVec 64) (md : MachineData) (p : BitVec 64) : Prop :=
  InRange (at' (B m) 1264) 40 p ∨ InRange cv (8 * (clN m + 1)) p ∨ InRange (at' (B m) 624) 8 p ∨
    (∃ i < clN m + 1, InRange (clA m i) 32 p) ∨ (∃ i < clN m + 1, InRange (ptD m md i) (16 * plD m md i) p) ∨
    InRange FieldMul.tableAddr 16 p

/-- **The task family.** -/
def fam (m : MachineData) (cv blk : BitVec 64) : Family where
  S := stack + 488
  ro := roB m cv
  out := fun _ s e p => InRange (blk + BitVec.ofNat 64 (40 * s)) (40 * (e - s)) p
  post := fun _ _ _ m1 m1' => NC36Model.Post m1 m1'

/-- A piece the task reads: data memory at the dispatch entry, not wrapping, apart from the registry, missing the
blocks, an input. -/
structure RoP (m : MachineData) (cv blk : BitVec 64) (md : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped md.dmem a n
  nw : NoWrap a n
  g : Apart a n base size
  blk : ∀ p, InRange a n p → ¬InRange blk (40 * (clN m + 1)) p
  ro : ∀ p, InRange a n p → roB m cv md p

/-- **What `open` knows at the call**: the closure's words, the `&StackClaim`s, `lane_vars`, each input a `RoP`, the
inputs' apartness `NC36Model.Pre` states, the table's words, the blocks. -/
structure DAt (m : MachineData) (cv blk : BitVec 64) (md : MachineData) : Prop where
  n : nOf md = clN m + 1
  data : dataOf md = at' (B m) 1264
  c8 : word md.dmem (at' (B m) 1264 + BitVec.ofNat 64 8) = cv
  c16 : word md.dmem (at' (B m) 1264 + BitVec.ofNat 64 16) = BitVec.ofNat 64 (clN m + 1)
  c24 : word md.dmem (at' (B m) 1264 + BitVec.ofNat 64 24) = at' (B m) 624
  c32 : word md.dmem (at' (B m) 1264 + BitVec.ofNat 64 32) = blk
  el : ∀ i < clN m + 1, word md.dmem (cv + BitVec.ofNat 64 (8 * i)) = clA m i
  lv : word md.dmem (at' (B m) 624) = BitVec.ofNat 64 (logN m - 6)
  lvb : 16 ≤ logN m ∧ logN m ≤ 30
  nlt : clN m + 1 < 2 ^ 32
  cl : RoP m cv blk md (at' (B m) 1264) 40
  cA : RoP m cv blk md cv (8 * (clN m + 1))
  lvR : RoP m cv blk md (at' (B m) 624) 8
  cs : ∀ i < clN m + 1, RoP m cv blk md (clA m i) 32
  pt : ∀ i < clN m + 1, RoP m cv blk md (ptD m md i) (16 * plD m md i)
  cl_lv : Apart cv (8 * (clN m + 1)) (at' (B m) 624) 8
  cs_c : ∀ i < clN m + 1, Apart (clA m i) 32 cv (8 * (clN m + 1))
  cs_lv : ∀ i < clN m + 1, Apart (clA m i) 32 (at' (B m) 624) 8
  t : RoP m cv blk md FieldMul.tableAddr 16
  tAl : FieldMul.tableAddr.toNat % 16 = 0
  t0 : word md.dmem FieldMul.tableAddr = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  t1 : word md.dmem (FieldMul.tableAddr + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1
  e8 : Apart 8#64 0 base size
  oMap : Mapped md.dmem blk (40 * (clN m + 1))
  oNw : NoWrap blk (40 * (clN m + 1))
  oG : Apart blk (40 * (clN m + 1)) base size

/-! ## Ranges -/

omit [XHostV] [AllocModel] in
/-- A part of a range apart from another is apart from it (an empty part too). -/
theorem apart_sub {a b : BitVec 64} {N K o k : Nat} (h : Apart a N b K) (hn : NoWrap a N) (ho : o + k ≤ N) :
    Apart (a + BitVec.ofNat 64 o) k b K := by
  unfold Apart NoWrap at *
  by_cases hlt : a.toNat + o < 2 ^ 64
  · rw [toNat_add_ofNat _ _ hlt]; omega
  · have e : (a + BitVec.ofNat 64 o).toNat = 0 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [e]; omega

omit [XHostV] [AllocModel] in
theorem nw_sub {a : BitVec 64} {N o k : Nat} (hn : NoWrap a N) (ho : o + k ≤ N) : NoWrap (a + BitVec.ofNat 64 o) k := by
  unfold NoWrap at *
  by_cases hlt : a.toNat + o < 2 ^ 64
  · rw [toNat_add_ofNat _ _ hlt]; omega
  · have e : (a + BitVec.ofNat 64 o).toNat = 0 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [e]; omega

omit [XHostV] in
/-- **A part of a read-only input.** -/
theorem ro_sub {m1 : MachineData} {a : BitVec 64} {N o k : Nat} (h : NC36Model.Ro m1 a N) (ho : o + k ≤ N) :
    NC36Model.Ro m1 (a + BitVec.ofNat 64 o) k :=
  ⟨h.map.shift ho, nw_sub h.nw ho, apart_sub h.w h.nw ho, apart_sub h.o h.nw ho, apart_sub h.g h.nw ho⟩

omit [XHostV] in
theorem ro_pre {m1 : MachineData} {a : BitVec 64} {N k : Nat} (h : NC36Model.Ro m1 a N) (hk : k ≤ N) :
    NC36Model.Ro m1 a k := by
  have := ro_sub (o := 0) (k := k) h (by omega)
  simpa using this

omit [XHostV] [AllocModel] in
theorem apart_pre {a b : BitVec 64} {N K k : Nat} (h : Apart a N b K) (hk : k ≤ N) : Apart a k b K := by
  unfold Apart at *; omega

/-! ## The task's entry -/

section
variable {m md m1 : MachineData} {cv blk : BitVec 64} {s e : Nat}

omit [XHostV] in
theorem e8' : stack + 488 + 8 = stack + 496 := by omega

/-- The task's stack is `NC36Model`'s window. -/
theorem stk {p : BitVec 64} (h : InRange (W 488 m1) (stack + 496) p) :
    InRange (stackWin (fam m cv blk).S m1) ((fam m cv blk).S + 8) p := by
  show InRange (stackWin (stack + 488) m1) (stack + 488 + 8) p
  rw [e8']
  exact h

omit [XHostV] [AllocModel] in
theorem nlt64 (m : MachineData) : nOf m < 2 ^ 64 := (reg m .rdi).isLt

theorem sOf_eq (hi : TaskInA (fam m cv blk) md s e m1) (hs : s < e) (he : e ≤ nOf md) : NC36Model.sOf m1 = s := by
  have := nlt64 md
  unfold NC36Model.sOf
  rw [show reg m1 .rsi = BitVec.ofNat 64 s from hi.toIn.start, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem eOf_eq (hi : TaskInA (fam m cv blk) md s e m1) (he : e ≤ nOf md) : NC36Model.eOf m1 = e := by
  have := nlt64 md
  unfold NC36Model.eOf
  rw [show reg m1 .rdx = BitVec.ofNat 64 e from hi.toIn.stop, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- A word of an input piece at the task's entry is the dispatch entry's. -/
theorem wq (hi : TaskInA (fam m cv blk) md s e m1) {a : BitVec 64} {n : Nat} (h : RoP m cv blk md a n) {o : Nat}
    (ho : o + 8 ≤ n) : word m1.dmem (a + BitVec.ofNat 64 o) = word md.dmem (a + BitVec.ofNat 64 o) :=
  word_of_agree h.nw ho fun p hp => hi.toIn.shared p (.inl (h.ro p hp))

/-- The closure's words. -/
theorem cw_eq (hD : DAt m cv blk md) (hi : TaskInA (fam m cv blk) md s e m1) {o : Nat} (ho : o + 8 ≤ 40) :
    NC36Model.cw m1 o = word md.dmem (at' (B m) 1264 + BitVec.ofNat 64 o) := by
  unfold NC36Model.cw NC36Model.clOf
  rw [show reg m1 .rdi = at' (B m) 1264 from hi.toIn.data.trans hD.data]
  exact wq hi hD.cl ho

theorem cP_eq (hD : DAt m cv blk md) (hi : TaskInA (fam m cv blk) md s e m1) : NC36Model.cP m1 = cv :=
  (cw_eq hD hi (o := 8) (by decide)).trans hD.c8

theorem nC_eq (hD : DAt m cv blk md) (hi : TaskInA (fam m cv blk) md s e m1) : NC36Model.nC m1 = clN m + 1 := by
  unfold NC36Model.nC
  rw [cw_eq hD hi (o := 16) (by decide), hD.c16, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := hD.nlt; omega)

theorem lvP_eq (hD : DAt m cv blk md) (hi : TaskInA (fam m cv blk) md s e m1) : NC36Model.lvP m1 = at' (B m) 624 :=
  (cw_eq hD hi (o := 24) (by decide)).trans hD.c24

theorem outP_eq (hD : DAt m cv blk md) (hi : TaskInA (fam m cv blk) md s e m1) : NC36Model.outP m1 = blk :=
  (cw_eq hD hi (o := 32) (by decide)).trans hD.c32

theorem lv_eq (hD : DAt m cv blk md) (hi : TaskInA (fam m cv blk) md s e m1) : NC36Model.lv m1 = logN m - 6 := by
  unfold NC36Model.lv
  rw [lvP_eq hD hi, show at' (B m) 624 = at' (B m) 624 + BitVec.ofNat 64 0 by simp, wq hi hD.lvR (by decide),
    show at' (B m) 624 + BitVec.ofNat 64 0 = at' (B m) 624 by simp, hD.lv, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := hD.lvb; omega)

theorem clm_eq (hD : DAt m cv blk md) (hi : TaskInA (fam m cv blk) md s e m1) {i : Nat} (hi1 : i < clN m + 1) :
    NC36Model.clm m1 i = clA m i := by
  unfold NC36Model.clm
  rw [cP_eq hD hi, wq hi hD.cA (o := 8 * i) (by omega)]
  exact hD.el i hi1

theorem ptP_eq (hD : DAt m cv blk md) (hi : TaskInA (fam m cv blk) md s e m1) {i : Nat} (hi1 : i < clN m + 1) :
    NC36Model.ptP m1 i = ptD m md i := by
  unfold NC36Model.ptP ptD
  rw [clm_eq hD hi hi1]
  exact wq hi (hD.cs i hi1) (by decide)

theorem plen_eq (hD : DAt m cv blk md) (hi : TaskInA (fam m cv blk) md s e m1) {i : Nat} (hi1 : i < clN m + 1) :
    NC36Model.plen m1 i = plD m md i := by
  unfold NC36Model.plen plD
  rw [clm_eq hD hi hi1, wq hi (hD.cs i hi1) (by decide)]

theorem offC_eq (hD : DAt m cv blk md) (hi : TaskInA (fam m cv blk) md s e m1) {i : Nat} (hi1 : i < clN m + 1) :
    NC36Model.offC m1 i = (word md.dmem (clA m i + BitVec.ofNat 64 24)).toNat := by
  unfold NC36Model.offC
  rw [clm_eq hD hi hi1, wq hi (hD.cs i hi1) (by decide)]

theorem outE_eq (hD : DAt m cv blk md) (hi : TaskInA (fam m cv blk) md s e m1) (b : Nat) :
    NC36Model.outE m1 b = blk + BitVec.ofNat 64 (40 * b) := by
  unfold NC36Model.outE
  rw [outP_eq hD hi]

/-- The range's slots inside the block. -/
theorem out_sub (hD : DAt m cv blk md) (hs : s < e) (he : e ≤ nOf md) {p : BitVec 64}
    (h : InRange (blk + BitVec.ofNat 64 (40 * s)) (40 * (e - s)) p) : InRange blk (40 * (clN m + 1)) p := by
  have hn := hD.oNw
  rw [hD.n] at he
  unfold NoWrap at hn
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  rw [inRange_iff hn]
  omega

/-- **An input piece at the task's entry is read-only.** -/
theorem ro_of (hD : DAt m cv blk md) (hi : TaskInA (fam m cv blk) md s e m1) (hs : s < e) (he : e ≤ nOf md)
    {a : BitVec 64} {n : Nat} (h : RoP m cv blk md a n) (hn : 0 < n) : NC36Model.Ro m1 a n := by
  have hs1 := sOf_eq hi hs he
  have he1 := eOf_eq hi he
  refine ⟨mapped_of_agree h.map h.nw fun p hp => hi.toIn.shared p (.inl (h.ro p hp)), h.nw,
    apart_of_notIn hn (by omega) fun p hp hk => hi.toIn.apart p (stk hk) (.inl (h.ro p hp)), ?_, h.g⟩
  rw [hs1, he1, outE_eq hD hi]
  exact apart_of_notIn hn (by omega) fun p hp hk => h.blk p hp (out_sub hD hs he hk)

/-- **The task's precondition at every range's entry.** -/
theorem pre_of (hD : DAt m cv blk md) (hi : TaskInA (fam m cv blk) md s e m1) (hs : s < e) (he : e ≤ nOf md) :
    NC36Model.Pre m1 := by
  have hs1 := sOf_eq hi hs he
  have he1 := eOf_eq hi he
  have hn := hD.n
  have knw := stack_nw hi.toIn.stack
  obtain ⟨klo, -, kmap⟩ := hi.toIn.stack
  have onw := hD.oNw
  unfold NoWrap at onw
  have hb40 : 40 * s + 40 * (e - s) ≤ 40 * (clN m + 1) := by rw [hn] at he; omega
  have oN : NoWrap (blk + BitVec.ofNat 64 (40 * s)) (40 * (e - s)) := by
    unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have oM : Mapped m1.dmem (blk + BitVec.ofNat 64 (40 * s)) (40 * (e - s)) :=
    mapped_of_agree (hD.oMap.shift hb40) oN fun p hp => hi.toIn.shared p (.inr hp)
  have hl := lv_eq hD hi
  have hlb := hD.lvb
  have hc : ∀ i, NC36Model.sOf m1 ≤ i → i < NC36Model.eOf m1 → i < clN m + 1 := fun i h1 h2 => by
    rw [he1] at h2; omega
  refine ⟨⟨klo, by rw [← e8']; exact kmap, by rw [← e8']; exact knw, by rw [← e8']; exact hi.regApart, hi.toIn.df⟩,
    hi.toIn.align, by rw [hs1, he1]; omega, by rw [he1, nC_eq hD hi]; omega, by rw [hl]; omega,
    by rw [hl]; omega, by rw [hs1, he1, outE_eq hD hi]; exact oM, by rw [hs1, he1, outE_eq hD hi]; exact oN, ?_, ?_,
    ?_, ?_, ?_, fun i h1 h2 => ?_, ?_, fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i h1 h2 h6 => ?_, hD.e8,
    ro_of hD hi hs he hD.t (by decide), hD.tAl, ?_, ?_⟩
  · rw [hs1, he1, outE_eq hD hi]
    exact apart_of_notIn (by omega) (by omega) fun p hp hk => hi.toIn.apart p (stk hk) (.inr hp)
  · rw [hs1, he1, outE_eq hD hi]
    exact apart_sub hD.oG hD.oNw hb40
  · unfold NC36Model.clOf
    rw [show reg m1 .rdi = at' (B m) 1264 from hi.toIn.data.trans hD.data]
    exact ro_of hD hi hs he hD.cl (by decide)
  · rw [cP_eq hD hi, he1]
    exact ro_pre (ro_of hD hi hs he hD.cA (by omega)) (by rw [hn] at he; omega)
  · rw [lvP_eq hD hi]; exact ro_of hD hi hs he hD.lvR (by decide)
  · rw [clm_eq hD hi (hc i h1 h2)]; exact ro_of hD hi hs he (hD.cs i (hc i h1 h2)) (by decide)
  · rw [cP_eq hD hi, lvP_eq hD hi, he1]
    exact apart_pre hD.cl_lv (by rw [hn] at he; omega)
  · rw [clm_eq hD hi (hc i h1 h2), cP_eq hD hi, he1]
    have := hD.cs_c i (hc i h1 h2)
    unfold Apart at this ⊢
    omega
  · rw [clm_eq hD hi (hc i h1 h2), lvP_eq hD hi]; exact hD.cs_lv i (hc i h1 h2)
  · have hi1 := hc i h1 h2
    rw [plen_eq hD hi hi1] at h6
    have hR := ro_of hD hi hs he (hD.pt i hi1) (by omega)
    unfold NC36Model.kq
    rw [ptP_eq hD hi hi1, plen_eq hD hi hi1, hl]
    have hm : BasisEq.midN (plD m md i) 6 (logN m - 6) ≤ plD m md i := by
      unfold BasisEq.midN
      by_cases h1 : plD m md i < 6
      · omega
      · by_cases h2 : plD m md i < logN m - 6
        · simp only [h1, h2, ite_true, ite_false]; omega
        · simp only [h1, h2, ite_false]; omega
    exact ro_sub hR (by omega)
  · rw [show FieldMul.tableAddr = FieldMul.tableAddr + BitVec.ofNat 64 0 by simp, wq hi hD.t (by decide),
      show FieldMul.tableAddr + BitVec.ofNat 64 0 = FieldMul.tableAddr by simp]
    exact hD.t0
  · rw [wq hi hD.t (by decide)]; exact hD.t1

/-- An input byte lies in a piece. -/
theorem roB_piece (hD : DAt m cv blk md) {p : BitVec 64} (h : roB m cv md p) :
    ∃ a n, RoP m cv blk md a n ∧ InRange a n p := by
  rcases h with h | h | h | ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | h
  · exact ⟨_, _, hD.cl, h⟩
  · exact ⟨_, _, hD.cA, h⟩
  · exact ⟨_, _, hD.lvR, h⟩
  · exact ⟨_, _, hD.cs i hi, h⟩
  · exact ⟨_, _, hD.pt i hi, h⟩
  · exact ⟨_, _, hD.t, h⟩

/-- **The task's postcondition is its return in the family.** -/
theorem out_of (hD : DAt m cv blk md) (hi : TaskInA (fam m cv blk) md s e m1) (hs : s < e) (he : e ≤ nOf md)
    {m1' : MachineData} (hq : NC36Model.Post m1 m1') : TaskOutA (fam m cv blk) md s e m1 m1' := by
  obtain ⟨hd, hf, hr, hsv⟩ := hq
  refine ⟨⟨hd, hf, hr, hsv⟩, hf.mono fun p hx => ?_, hr, hsv⟩
  unfold NC36Model.XT at hx
  rw [sOf_eq hi hs he, eOf_eq hi he, outE_eq hD hi] at hx
  rcases hx with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl (stk (InRange.mono h (by omega))))
  · exact Or.inr (Or.inr (Or.inr h))

end


/-! ## At the call -/

omit [XHostV] [AllocModel] in
theorem nIn {a b q : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k)
    (hq : InRange a n q) : ¬InRange b k q := by
  rw [inRange_iff ha] at hq
  rw [inRange_iff hb]
  unfold Apart at h
  omega

section
variable {m md : MachineData} {cv blk : BitVec 64}

theorem out0 (hD : DAt m cv blk md) {p : BitVec 64} :
    (fam m cv blk).out md 0 (nOf md) p ↔ InRange blk (40 * (clN m + 1)) p := by
  show InRange (blk + BitVec.ofNat 64 (40 * 0)) (40 * (nOf md - 0)) p ↔ _
  rw [hD.n]
  simp

/-- An input byte is no byte of the block. -/
theorem ro_not_blk (hD : DAt m cv blk md) {p : BitVec 64} (h : roB m cv md p) :
    ¬InRange blk (40 * (clN m + 1)) p := by
  obtain ⟨a, n, hr, hp⟩ := roB_piece hD h
  exact hr.blk p hp

/-- **`APreRg` at the call**: the stack, its window apart from the inputs and the block, the registry. -/
theorem apreG {D : Nat} (hD : DAt m cv blk md) (hst : StackOk md (D + (stack + 488)))
    (hal : (rspOf md).toNat % 16 = 8) (hdf : md.df = false)
    (hwin : ∀ p, InRange (stackWin (D + (stack + 488)) md) (D + (stack + 488) + 8) p →
      ¬roB m cv md p ∧ ¬InRange blk (40 * (clN m + 1)) p)
    (hwg : Apart (stackWin (D + (stack + 488)) md) (D + (stack + 488) + 8) base size)
    (h36 : Spec (callOf md) NC36Model.Pre fun m1 m1' => NC36Model.Post m1 m1' ∧ (RegInv m1.dmem → RegInv m1'.dmem)) :
    APreRg D (fam m cv blk) md := by
  have hn := hD.n
  have onw := hD.oNw
  unfold NoWrap at onw
  have rg : TasksRg (fam m cv blk) md :=
    tasksRg_of h36 (fun _ _ _ hs he hi => pre_of hD hi hs he) fun _ _ _ _ hs he hi hq => out_of hD hi hs he hq
  have hsub : ∀ s e p, s < e → e ≤ nOf md → InRange (blk + BitVec.ofNat 64 (40 * s)) (40 * (e - s)) p →
      blk.toNat + 40 * s ≤ p.toNat ∧ p.toNat < blk.toNat + 40 * e := fun s e p hs he h => by
    rw [hn] at he
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    have : 40 * s + 40 * (e - s) = 40 * e := by omega
    omega
  refine ⟨⟨hst, hal, hdf, fun p hp ho => ?_, fun s e p hs he ho => ⟨?_, ?_⟩, ?_, hwg, fun p hg ho => ?_, rg.toA⟩, rg⟩
  · rcases ho with ho | ho
    · exact (hwin p hp).1 ho
    · exact (hwin p hp).2 ((out0 hD).mp ho)
  · rw [out0 hD]
    exact out_sub hD hs he ho
  · exact fun hr => ro_not_blk hD hr (out_sub hD hs he ho)
  · intro s1 e1 s2 e2 p h1 hle h2 he hp hq
    have := hsub s1 e1 p h1 (by omega) hp
    have := hsub s2 e2 p h2 he hq
    omega
  · rcases ho with ho | ho
    · obtain ⟨a, n, hr, hp⟩ := roB_piece hD ho
      exact nIn hr.g hr.nw base_nw hp hg
    · exact nIn hD.oG hD.oNw base_nw ((out0 hD).mp ho) hg

end

end

end X86.Pilot.StackOpenBasis309
