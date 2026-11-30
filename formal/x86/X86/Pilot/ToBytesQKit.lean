module

public import X86.Pilot.ToBytesPhKit

/-!
# `write_phase`: the kit of the zeros, the positions and the leaves

The distinct paths (`qmem_dIdx`, `q0_mem`, `qdN_pos`); a leaf's words (`qleaf_len`, `qleaf_get`) and its leading
zeros (`qlz_stop`, `qlz_all`); the least zeros so far (`qzUpTo_one`, `qzUpTo_succ`, `qzUpTo_dN`) and the zeros below
every distinct leaf's (`qzeros_le`). `qbuf_ext`, `qdv_ext`: an owned block and `distinct` through a `spec_extend` call
(`PostLv`): its bytes are none of the call's.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg X86.Pilot.ToBytesSort

@[expose] public section

/-! ## The distinct paths and their leaves -/

/-- A distinct path is a path of the phase. -/
theorem qmem_dIdx {m : MachineData} {p j : Nat} (hj : j ∈ dIdx m p) : j < phN m p :=
  (((ins_spec (key := pkey m p) (phN m p)).2 j).mp hj).1

/-- The first path is distinct. -/
theorem q0_mem {m : MachineData} {p : Nat} (h : 0 < phN m p) : 0 ∈ dIdx m p :=
  ((ins_spec (key := pkey m p) (phN m p)).2 0).mpr ⟨h, fun _ hy => absurd hy (Nat.not_lt_zero _)⟩

theorem qdN_pos {m : MachineData} {p : Nat} (h : 0 < phN m p) : 0 < dN m p :=
  List.length_pos_of_mem (q0_mem h)

theorem qdAt_lt {m : MachineData} {p t : Nat} (ht : t < dN m p) : dAt m p t < phN m p :=
  qmem_dIdx (getD_mem ht)

theorem qleaf_len (m : MachineData) (p j : Nat) :
    (path m p j).leaf.length = (word m.dmem (pA m p j + BitVec.ofNat 64 16)).toNat := by
  simp only [path, pathAt, List.length_map, List.length_range]

theorem qleaf_get {m : MachineData} {p j u : Nat} (hu : u < (path m p j).leaf.length) :
    (path m p j).leaf.getD u 0 = word m.dmem (leafP m p j + BitVec.ofNat 64 (8 * u)) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
  simp only [path, pathAt, List.getElem_map, List.getElem_range]
  rfl

/-- The leading zeros of a leaf whose word `j` is the first nonzero one. -/
theorem qlz_stop : ∀ (l : List (BitVec 64)) (j : Nat), (∀ u < j, l.getD u 0 = 0) → j < l.length →
    l.getD j 0 ≠ 0 → (l.takeWhile fun w => decide (w = 0)).length = j
  | [], _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | a :: l, 0, _, _, hne => by
    simp only [List.getD_cons_zero] at hne
    have hd : decide (a = 0) = false := decide_eq_false hne
    simp only [List.takeWhile_cons, hd, Bool.false_eq_true, ↓reduceIte, List.length_nil]
  | a :: l, j + 1, hz, hj, hne => by
    have ha : a = 0 := by simpa using hz 0 (Nat.succ_pos _)
    have ih := qlz_stop l j (fun u hu => by simpa using hz (u + 1) (by omega)) (by simpa using hj)
      (by simpa using hne)
    have hd : decide (a = 0) = true := decide_eq_true ha
    simp only [List.takeWhile_cons, hd, ↓reduceIte, List.length_cons, ih]

/-- The leading zeros of a leaf of zeros. -/
theorem qlz_all : ∀ (l : List (BitVec 64)), (∀ u < l.length, l.getD u 0 = 0) →
    (l.takeWhile fun w => decide (w = 0)).length = l.length
  | [], _ => rfl
  | a :: l, hz => by
    have ha : a = 0 := by simpa using hz 0 (by simp)
    have ih := qlz_all l fun u hu => by simpa using hz (u + 1) (by simp; omega)
    have hd : decide (a = 0) = true := decide_eq_true ha
    simp only [List.takeWhile_cons, hd, ↓reduceIte, List.length_cons, ih]

theorem qlz_le (pa : Path) : lz pa ≤ pa.leaf.length := (List.takeWhile_sublist _).length_le

/-! ## The least zeros -/

theorem qfoldl_min : ∀ (L : List Nat) (a : Nat), L.foldl min a ≤ a ∧ ∀ x ∈ L, L.foldl min a ≤ x
  | [], _ => ⟨Nat.le_refl _, fun _ hx => absurd hx List.not_mem_nil⟩
  | b :: L, a => by
    obtain ⟨h1, h2⟩ := qfoldl_min L (min a b)
    simp only [List.foldl_cons]
    refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with hx | hx
    · omega
    · exact h2 x hx

theorem qmin_le {L : List Nat} {x : Nat} (hx : x ∈ L) : (L.min?).getD 0 ≤ x := by
  cases L with
  | nil => exact absurd hx List.not_mem_nil
  | cons a L =>
    show (L.foldl min a) ≤ x
    obtain ⟨h1, h2⟩ := qfoldl_min L a
    rcases List.mem_cons.mp hx with hx | hx
    · omega
    · exact h2 x hx

theorem qmin_snoc : ∀ (L : List Nat) (x : Nat), L ≠ [] → ((L ++ [x]).min?).getD 0 = min ((L.min?).getD 0) x
  | [], _, h => absurd rfl h
  | a :: L, x, _ => by
    show ((L ++ [x]).foldl min a) = min (L.foldl min a) x
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem qzUpTo_one {m : MachineData} {p : Nat} (h : 0 < dN m p) : zUpTo m p 1 = lz (path m p (dAt m p 0)) := by
  unfold zUpTo dAt
  unfold dN at h
  cases hd : dIdx m p with
  | nil => rw [hd] at h; exact absurd h (Nat.lt_irrefl 0)
  | cons a rest => rfl

theorem qzUpTo_succ {m : MachineData} {p t : Nat} (h : t + 1 < dN m p) :
    zUpTo m p (t + 1 + 1) = min (zUpTo m p (t + 1)) (lz (path m p (dAt m p (t + 1)))) := by
  have h' : t + 1 < (dIdx m p).length := h
  unfold zUpTo dAt
  rw [List.take_add_one, List.getElem?_eq_getElem h', Option.toList_some, List.map_append,
    List.map_singleton, qmin_snoc _ _ ?_, getD_get h']
  intro he
  have := congrArg List.length he
  simp only [List.length_map, List.length_take, List.length_nil] at this
  omega

theorem qzUpTo_le1 {m : MachineData} {p : Nat} : ∀ t, t + 1 ≤ dN m p → zUpTo m p (t + 1) ≤ zUpTo m p 1
  | 0, _ => Nat.le_refl _
  | t + 1, h => by
    rw [qzUpTo_succ (by omega)]
    exact Nat.le_trans (Nat.min_le_left _ _) (qzUpTo_le1 t (by omega))

theorem qzUpTo_dN (m : MachineData) (p : Nat) : zUpTo m p (dN m p) = zerosOf m p := by
  unfold zUpTo zerosOf dN
  rw [List.take_of_length_le (Nat.le_refl _)]

/-- The zeros at most every distinct leaf's leading zeros. -/
theorem qzeros_le {m : MachineData} {p j : Nat} (hj : j ∈ dIdx m p) : zerosOf m p ≤ lz (path m p j) :=
  qmin_le (List.mem_map_of_mem hj)

theorem qzeros_len {m : MachineData} {p t : Nat} (ht : t < dN m p) :
    zerosOf m p ≤ (path m p (dAt m p t)).leaf.length :=
  Nat.le_trans (qzeros_le (getD_mem ht)) (qlz_le _)

theorem qzeros_width {m : MachineData} {p : Nat} (h : 0 < phN m p) : zerosOf m p ≤ widthOf m p :=
  Nat.le_trans (qzeros_le (q0_mem h)) (qlz_le _)

/-! ## Numbers -/

theorem qshrN {s n : Nat} (hn : n < 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 s) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (s % 2 ^ 64 / 2 ^ n) := by
  have h : shiftCount .W64 (BitVec.ofNat 64 n) = n := by rw [shiftCount_lit]; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, h]
  rw [show ∀ (y : BitVec 64) (n : Nat), y.ushiftRight n = y >>> n from fun _ _ => rfl, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide)))).symm

/-- A count of words from its bytes, `((8 L - 8) >> 3) + 1`. -/
theorem qdec8 {L : Nat} (h1 : 1 ≤ L) (h2 : 8 * L < 2 ^ 64) :
    BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 L)
      (BitVec.ofNat 64 3)) (BitVec.ofNat 64 18446744073709551608)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 1) =
      BitVec.ofNat 64 L := by
  rw [shlN (by decide), addN, qshrN (by decide), addN]
  congr 1
  omega_only [h1, h2]

/-- `(8 L - 8) >> 3`. -/
theorem qdec8' {L : Nat} (h1 : 1 ≤ L) (h2 : 8 * L < 2 ^ 64) :
    BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 3) =
      BitVec.ofNat 64 (L - 1) := by
  rw [mulN, addN, qshrN (by decide)]
  congr 1
  omega_only [h1, h2]

theorem qsub8 {x : Nat} (h : 8 ≤ x) (hx : x < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x - 8) := by
  rw [addN]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  omega_only [h, hx]

theorem qmin_ite {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = true then BitVec.ofNat 64 b
      else BitVec.ofNat 64 a) = BitVec.ofNat 64 (min a b) := by
  rw [cult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a < b
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    congr 1
    omega
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
    congr 1
    omega

theorem qne0 [Labels] {E : Env} {a : Sym} {v : BitVec 64} (ha : a.eval E = v)
    (h : ((SBool.cmp .eq .W64 a (.lit 0)).not).eval E = true) : v ≠ 0 := fun hv =>
  absurd ((cmp_not h).mp (by rw [ha, hv]; rfl)) (by decide)

theorem qeq0 [Labels] {E : Env} {a : Sym} {v : BitVec 64} (ha : a.eval E = v)
    (h : ((SBool.cmp .eq .W64 a (.lit 0)).not).eval E = false) : v = 0 := by
  rw [← ha]
  exact (cmp_not h).mpr rfl

/-! ## Owned blocks through `spec_extend` -/

section
variable [AllocModel]

/-- Read-only bytes do not fill the address space. -/
theorem qsrc_lt {m : MachineData} {a : BitVec 64} {n : Nat} (hs : Src m a n) : n < 2 ^ 64 := by
  by_cases hn : n = 0
  · omega
  · have hw := hs.win hn
    have nw := hs.nw
    have := (Wc G m).isLt
    unfold Apart at hw
    unfold NoWrap at nw
    omega_only [hw, nw, this]

/-- A byte of the window was data memory at the entry. -/
theorem qwin_some {m : MachineData} (hwin : Win G m) {a x : BitVec 64} {n : Nat}
    (ha : (Wc G m).toNat ≤ a.toNat) (hn : a.toNat + n ≤ (Wc G m).toNat + (stack + 528)) (hx : InRange a n x) :
    (m.dmem.get? x).isSome := by
  have wN := hwin.wNw
  have gc : G.c = 264 := rfl
  rw [gc] at wN
  unfold NoWrap at wN
  rw [inRange_iff (by omega_only [wN, ha, hn])] at hx
  have := hwin.wMap (x.toNat - (Wc G m).toNat) (by rw [gc]; omega_only [wN, ha, hn, hx])
  rwa [show Wc G m + BitVec.ofNat 64 (x.toNat - (Wc G m).toNat) = x from
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega_only [wN, ha, hn, hx])]; omega_only [ha, hx])]
    at this

/-- **An owned block through `spec_extend`**: still owned, its bytes kept. -/
theorem qbuf_ext {m s s' : MachineData} {ws : List (Nat × BitVec 64)} {bs bs' : List UInt8} (hwin : Win G m)
    (hM : Mid G ws m bs s) (hsp : rspOf s = B G m + BitVec.ofNat 64 8) (hdi : reg s .rdi = V G m)
    (hP : SpecExtend.PostLv s s') (hV' : VecOk G m s'.dmem bs') (hl : 0 < bs'.length) {q : BitVec 64} {n : Nat}
    (hb : Buf m s.dmem q n) (hn : 0 < n) :
    Buf m s'.dmem q n ∧ ∀ i < n, s'.dmem.get? (q + BitVec.ofNat 64 i) = s.dmem.get? (q + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hR, -, -, hS, -⟩, hLK⟩ := hP
  have hself : SpecExtend.selfOf s = V G m := hdi
  obtain ⟨hBn, hWn, hE, -, hVn⟩ := gT hwin
  have hrs : (rspOf s).toNat = (B G m).toNat + 8 := by rw [hsp]; exact toNat_add_ofNat _ _ (by omega)
  have hWS : (SpecExtend.WS s).toNat = (Wc G m).toNat := by
    unfold SpecExtend.WS
    rw [toNat_below (by omega)]
    omega
  have hfr : ∀ i < n, m.dmem.get? (q + BitVec.ofNat 64 i) = none := hb.fresh
  have hqm := hb.map
  have hqn := hb.nw
  have hc' : capW s'.dmem (V G m) ≠ 0 := by
    have := hV'.hdr.lenle
    have := hV'.len
    omega
  have hcO := hR.capOk
  rw [hself] at hcO
  have hold : ∀ i < n, ¬SpecExtend.Old s (q + BitVec.ofNat 64 i) := fun i hi h => by
    unfold SpecExtend.Old SpecExtend.ptrOf oszW at h
    rw [hself] at h
    split at h
    · unfold InRange at h
      omega
    · rename_i hc
      obtain ⟨-, -, -, hpn, -⟩ := hM.vec.hdr.own hc
      rw [Nat.mul_one] at hpn h
      exact not_inRange_of_apart (hb.out hc) hqn hpn hi h
  have hnew : ∀ i < n, ¬InRange (ptrW s'.dmem (V G m)) (capW s'.dmem (V G m) * 1) (q + BitVec.ofNat 64 i) :=
    fun i hi h => by
      obtain ⟨j, hj, hx⟩ := of_inRange h
      have hf := hR.fresh j
      rw [hself, ← hx] at hf
      have hnone := hf hj (by
        have := hold i hi
        unfold SpecExtend.Old SpecExtend.ptrOf at this
        rwa [hself] at this)
      have := hqm i hi
      rw [hnone] at this
      exact absurd this (by decide)
  have hnot : ∀ i < n, ¬SpecExtend.Chg s s'.dmem (q + BitVec.ofNat 64 i) := by
    intro i hi h
    have hf := hfr i hi
    unfold SpecExtend.Chg at h
    rw [hself] at h
    rcases h with h | h | h | h | h
    · have := qwin_some hwin (a := V G m) (n := 24) (by omega) (by omega) h
      rw [hf] at this
      exact absurd this (by decide)
    · exact hold i hi h
    · exact hnew i hi h
    · exact not_inRange_of_apart hb.reg hqn base_nw hi h
    · have := qwin_some hwin (a := SpecExtend.WS s) (n := stack + 248) (by omega) (by omega) h
      rw [hf] at this
      exact absurd this (by decide)
  have hget : ∀ i < n, s'.dmem.get? (q + BitVec.ofNat 64 i) = s.dmem.get? (q + BitVec.ofNat 64 i) :=
    fun i hi => hS _ (hnot i hi)
  refine ⟨⟨hb.nz, ?_, fun i hi => by rw [hget i hi]; exact hqm i hi, hqn, hb.reg, hfr, fun _ => ?_⟩, hget⟩
  · rw [hLK q (fun hc0 h0 => ?_) (fun h0 => ?_)]
    · exact hb.lv
    · apply hold 0 hn
      unfold SpecExtend.Old oszW
      unfold SpecExtend.capOf at hc0
      rw [BitVec.add_zero, h0]
      simp only [hc0, ↓reduceIte, InRange, BitVec.sub_self, BitVec.toNat_zero, Nat.mul_one]
      omega
    · apply hnew 0 hn
      rw [hself] at h0
      rw [BitVec.add_zero, ← h0]
      simp only [InRange, BitVec.sub_self, BitVec.toNat_zero, Nat.mul_one]
      omega
  · refine apart_out hqn hn (by omega) fun j hj hin => ?_
    obtain ⟨i, hi, hx⟩ := of_inRange hin
    apply hnew i hi
    rw [← hx]
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

/-- **`distinct` through `spec_extend`.** -/
theorem qdv_ext {m s s' : MachineData} {ws : List (Nat × BitVec 64)} {bs bs' : List UInt8} (hwin : Win G m)
    (hM : Mid G ws m bs s) (hsp : rspOf s = B G m + BitVec.ofNat 64 8) (hdi : reg s .rdi = V G m)
    (hP : SpecExtend.PostLv s s') (hV' : VecOk G m s'.dmem bs') (hl : 0 < bs'.length) {p : Nat} {c q : BitVec 64}
    {dl : List Nat} (hd : DV m p c q dl s.dmem) : DV m p c q dl s'.dmem := by
  refine ⟨hd.le, hd.cap, fun hc => (qbuf_ext hwin hM hsp hdi hP hV' hl (hd.buf hc) (by omega)).1, fun j hj => ?_⟩
  have hle := hd.le
  have hc : c.toNat ≠ 0 := by omega
  have hg := (qbuf_ext hwin hM hsp hdi hP hV' hl (hd.buf hc) (by omega)).2
  rw [← hd.el j hj]
  exact word_congr fun t ht => by rw [← add_ofNat_add]; exact hg _ (by omega)

/-- **An owned block through writes** of bytes that were data memory at the entry, off the header and the
registry. -/
theorem qbuf_keep {m : MachineData} {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ x, X x → (m.dmem.get? x).isSome ∧ ¬InRange (V G m) 24 x ∧ ¬InRange base size x)
    (hvn : NoWrap (V G m) 24) {q : BitVec 64} {n : Nat} (hb : Buf m d q n) :
    Buf m d' q n ∧ ∀ i < n, d'.get? (q + BitVec.ofNat 64 i) = d.get? (q + BitVec.ofNat 64 i) := by
  have hget : ∀ i < n, d'.get? (q + BitVec.ofNat 64 i) = d.get? (q + BitVec.ofNat 64 i) := fun i hi =>
    hf _ fun hx => by
      have := (hX _ hx).1
      rw [hb.fresh i hi] at this
      exact absurd this (by decide)
  have hg : ∀ i < size, ¬X (base + BitVec.ofNat 64 i) := fun i hi hx => (hX _ hx).2.2 (inRange_add base_nw hi)
  have hw : ∀ o, o + 8 ≤ 24 → word d' (V G m + BitVec.ofNat 64 o) = word d (V G m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj => by
      rw [← add_ofNat_add]
      exact fun hx => (hX _ hx).2.1 (inRange_add hvn (by omega))
  have hc : capW d' (V G m) = capW d (V G m) := by
    have := hw 0 (by decide)
    rw [BitVec.add_zero] at this
    unfold capW
    rw [this]
  have hp : ptrW d' (V G m) = ptrW d (V G m) := hw 8 (by decide)
  refine ⟨⟨hb.nz, by rw [MallocKit.live_eq hf hg q]; exact hb.lv, fun i hi => by rw [hget i hi]; exact hb.map i hi,
    hb.nw, hb.reg, hb.fresh, fun h => by rw [hc, hp] at *; exact hb.out h⟩, hget⟩

/-- **`distinct` through writes** of bytes that were data memory at the entry, off the header and the registry. -/
theorem qdv_keep {m : MachineData} {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ x, X x → (m.dmem.get? x).isSome ∧ ¬InRange (V G m) 24 x ∧ ¬InRange base size x)
    (hvn : NoWrap (V G m) 24) {p : Nat} {c q : BitVec 64} {dl : List Nat} (hd : DV m p c q dl d) :
    DV m p c q dl d' := by
  refine ⟨hd.le, hd.cap, fun hc => (qbuf_keep hf hX hvn (hd.buf hc)).1, fun j hj => ?_⟩
  have hle := hd.le
  have hc : c.toNat ≠ 0 := by omega
  have hg := (qbuf_keep hf hX hvn (hd.buf hc)).2
  rw [← hd.el j hj]
  exact word_congr fun t ht => by rw [← add_ofNat_add]; exact hg _ (by omega)

omit [AllocModel] in
/-- The zeros' loops' registers through a walk keeping them. -/
theorem qzregs [Labels] {m : MachineData} {p : Nat} {q : BitVec 64} {d d' : MachineData}
    {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine d R vars ret) S d') {qs : List Reg64} (hk : ToBytesWalksA.keeps S qs = true)
    (h9 : Reg64.r9 ∈ qs) (h10 : Reg64.r10 ∈ qs) (h12 : Reg64.r12 ∈ qs) (hbx : Reg64.rbx ∈ qs)
    (hbp : Reg64.rbp ∈ qs) (h13 : S.reg .r13 = some (.ptr 0 32)) (h14 : S.reg .r14 = some (.ptr 0 36))
    (hr0 : R[0]? = some (B G m, 288)) (hr : ZRegs m p q d) : ZRegs m p q d' :=
  ⟨(keepR hm hk h9).trans hr.r9, (keepR hm hk h10).trans hr.r10, (keepR hm hk h12).trans hr.r12,
    (keepR hm hk hbx).trans hr.rbx, (reg_of hm h13).trans (eval_ptr hr0 32),
    (reg_of hm h14).trans (eval_ptr hr0 36), (keepR hm hk hbp).trans hr.rbp⟩

/-- **`distinct` through a walk** writing region 0 only, as `Mid.walk0`. -/
theorem qdv_walk0 [Labels] {m d : MachineData} {ws : List (Nat × BitVec 64)} {bs : List UInt8} (h : Win G m)
    (hM : Mid G ws m bs d) {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    {st : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hr : R[0]? = some (B G m, 288))
    (hl : limOk lim = true) {p : Nat} {c q : BitVec 64} {dl : List Nat} (hd : DV m p c q dl d.dmem) :
    DV m p c q dl st.data.dmem := by
  have hf := frR hm hwf hw (r := 0) hr (List.all_eq_true.mpr fun p hp => by
    simp only [beq_iff_eq]
    exact (limOk_mem hl hp).1)
  refine qdv_keep hf (fun x ⟨p, hp, h1, h2⟩ => ?_) hM.vec.hdr.sNw hd
  obtain ⟨-, l1, l2, l3⟩ := limOk_mem hl hp
  exact (inWinT h (by omega) (by omega) (by omega)).2

end

end

end X86.Pilot.ToBytes
