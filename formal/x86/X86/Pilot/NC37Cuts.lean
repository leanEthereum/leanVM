module

public import X86.Pilot.NC37Inv

/-!
# `induce_basis`' tables task: what writes elsewhere keep, and the cuts of query `i`

`Done.keep`: the slots done and their blocks through writes that miss them. `Cu`: query `i` with `what`'s block `p`.
The cuts: `C40` back from `what`'s `__rust_alloc`, `L52` the `novel_basis_at` loop at step `t`.
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel

@[expose] public section

/-- A mapped range and one whose bytes are no data memory are apart. -/
theorem apart_none {d : DataMem} {a p : BitVec 64} {n k : Nat} (hm : Mapped d a n) (ha : NoWrap a n)
    (hn0 : 0 < n) (hk0 : 0 < k) (hn : ∀ j < k, d.get? (p + BitVec.ofNat 64 j) = none) :
    Apart a n p k := by
  unfold NoWrap at ha
  unfold Apart
  refine Classical.byContradiction fun hc => ?_
  simp only [not_or, Nat.not_le] at hc
  rcases Nat.lt_or_ge a.toNat p.toNat with h | h
  · have hx := hm (p.toNat - a.toNat) (by omega)
    have e : a + BitVec.ofNat 64 (p.toNat - a.toNat) = p + BitVec.ofNat 64 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    rw [e, hn 0 hk0] at hx
    exact absurd hx (by decide)
  · have hx := hm 0 hn0
    have e : a + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 (a.toNat - p.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    rw [e, hn _ (by omega)] at hx
    exact absurd hx (by decide)

theorem vals_keep {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (h : ∀ j < n, word d' (p + BitVec.ofNat 64 (8 * j)) = word d (p + BitVec.ofNat 64 (8 * j))) :
    vals d' p n = vals d p n := by
  unfold vals
  apply List.map_congr_left
  intro j hj
  exact h j (List.mem_range.mp hj)

section
variable [XHostV] [AllocModel]

/-- Output slot `i` as a number. -/
theorem outE_nat {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    (outE m i).toNat = (outE m (sOf m)).toNat + 48 * (i - sOf m) := by
  have hn := hpre.oNw
  unfold NoWrap at hn
  have e : outE m i = outE m (sOf m) + BitVec.ofNat 64 (48 * (i - sOf m)) := by
    unfold outE
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  rw [e, toNat_add_ofNat _ _ (by
    have : 48 * (i - sOf m + 1) ≤ 48 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
    omega)]

/-- A word of output slot `i` lies in the outputs `s..b`. -/
theorem slot_in {m : MachineData} (hpre : Pre m) {i b : Nat} (h1 : sOf m ≤ i) (h2 : i < b) (hb : b ≤ eOf m)
    {o j : Nat} (ho : o + 8 ≤ 48) (hj : j < 8) :
    InRange (outE m (sOf m)) (48 * (b - sOf m)) (outE m i + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  have hn := hpre.oNw
  unfold NoWrap at hn
  have e1 := outE_nat hpre h1 (by omega)
  have hl : 48 * (i - sOf m + 1) ≤ 48 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
  have hl2 : 48 * (i - sOf m + 1) ≤ 48 * (b - sOf m) := Nat.mul_le_mul_left _ (by omega)
  have e2 : (outE m i + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (outE m i).toNat + (o + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  unfold InRange
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), e2, e1]
  omega

theorem slot_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {b : Nat} (hX : ∀ a, InRange (outE m (sOf m)) (48 * (b - sOf m)) a → ¬X a) {i : Nat} (h1 : sOf m ≤ i)
    (h2 : i < b) (hb : b ≤ eOf m) {o : Nat} (ho : o + 8 ≤ 48) :
    word d' (outE m i + BitVec.ofNat 64 o) = word d (outE m i + BitVec.ofNat 64 o) :=
  hf.word fun _ hj => hX _ (slot_in hpre h1 h2 hb ho hj)

theorem slot_keep0 {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {b : Nat} (hX : ∀ a, InRange (outE m (sOf m)) (48 * (b - sOf m)) a → ¬X a) {i : Nat} (h1 : sOf m ≤ i)
    (h2 : i < b) (hb : b ≤ eOf m) : word d' (outE m i) = word d (outE m i) := by
  have := slot_keep hpre hf hX h1 h2 hb (o := 0) (by decide)
  rwa [BitVec.add_zero] at this

omit [XHostV] in
/-- A block through writes that miss it, its registry entry kept. -/
theorem Blk.keep {m : MachineData} {d d' : DataMem} {p : BitVec 64} {n : Nat} (h : Blk m d p n) (hk : Kept d d')
    (hl : live d' p = live d p) : Blk m d' p n :=
  ⟨h.ne, h.nw, h.map.of_kept hk, h.rg, h.fresh, hl.trans h.lv⟩

omit [XHostV] [AllocModel] in
/-- A word of a block through writes that miss it. -/
theorem blk_word {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {p : BitVec 64} {n : Nat}
    (hnw : NoWrap p n) (hX : ∀ a, InRange p n a → ¬X a) {o : Nat} (ho : o + 8 ≤ n) :
    word d' (p + BitVec.ofNat 64 o) = word d (p + BitVec.ofNat 64 o) :=
  hf.word fun j hj => hX _ (by
    rw [← add_ofNat_add]
    exact inRange_add hnw (by omega))

/-- **The slots done and their blocks** through writes that miss them, the blocks' registry entries kept. -/
theorem Done.keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {b : Nat} (hd : Done m d b) (hb : b ≤ eOf m)
    (hk : Kept d d') {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (ho : ∀ a, InRange (outE m (sOf m)) (48 * (b - sOf m)) a → ¬X a)
    (hX : ∀ i, sOf m ≤ i → i < b → ∀ x ∈ bk m d i, ∀ a, InRange x.1 x.2 a → ¬X a)
    (hl : ∀ i, sOf m ≤ i → i < b → ∀ x ∈ bk m d i, live d' x.1 = live d x.1) : Done m d' b := by
  have hc : ∀ i, sOf m ≤ i → i < b → capL m d' i = capL m d i := fun i h1 h2 => by
    unfold capL; rw [slot_keep0 hpre hf ho h1 h2 hb]
  have hpl : ∀ i, sOf m ≤ i → i < b → ptrL m d' i = ptrL m d i := fun i h1 h2 =>
    slot_keep hpre hf ho h1 h2 hb (by decide)
  have hph : ∀ i, sOf m ≤ i → i < b → ptrH m d' i = ptrH m d i := fun i h1 h2 =>
    slot_keep hpre hf ho h1 h2 hb (by decide)
  have hbk : ∀ i, sOf m ≤ i → i < b → bk m d' i = bk m d i := fun i h1 h2 => by
    unfold bk; rw [hc i h1 h2, hpl i h1 h2, hph i h1 h2]
  refine ⟨fun i h1 h2 => ?_, fun i1 i2 h1 h12 h2 x hx y hy => ?_⟩
  · have hs := hd.slot i h1 h2
    have xL : (ptrL m d i, capL m d i * 8) ∈ bk m d i := by simp [bk]
    have xH : (ptrH m d i, nH m * 16) ∈ bk m d i := by simp [bk]
    have ec := hc i h1 h2
    have el := hpl i h1 h2
    have eh := hph i h1 h2
    refine ⟨by rw [ec]; exact hs.c63, by rw [ec]; exact hs.lcap,
      by rw [ec, el]; exact hs.lblk.keep hk (hl i h1 h2 _ xL), ?_, ?_, ?_,
      by rw [eh]; exact hs.hblk.keep hk (hl i h1 h2 _ xH), ?_, fun j hj h hh => ?_,
      by rw [ec, el, eh]; exact hs.lh⟩
    · rw [slot_keep hpre hf ho h1 h2 hb (by decide)]; exact hs.llen
    · rw [el, vals_keep fun j hj => blk_word hf hs.lblk.nw (hX i h1 h2 _ xL) (by
        have := hs.lcap
        have : 8 * (j + 1) ≤ 8 * L8 m := Nat.mul_le_mul_left _ hj
        have : L8 m * 8 ≤ capL m d i * 8 := Nat.mul_le_mul_right _ hs.lcap
        omega)]
      exact hs.lval
    · rw [slot_keep hpre hf ho h1 h2 hb (by decide)]; exact hs.hcap
    · rw [slot_keep hpre hf ho h1 h2 hb (by decide)]; exact hs.hlen
    · rw [eh, blk_word hf hs.hblk.nw (hX i h1 h2 _ xH) (by
        have : 16 * (j + 1) ≤ 16 * nH m := Nat.mul_le_mul_left _ hj
        omega)]
      exact hs.hval j hj h hh
  · rw [hbk i1 h1 (by omega)] at hx
    rw [hbk i2 (by omega) h2] at hy
    exact hd.ap i1 i2 h1 h12 h2 x hx y hy

/-! ## Query `i` -/

/-- Query `i` with `what`'s block `p` (`mu + 1` words). -/
structure Cu (m : MachineData) (i : Nat) (p : BitVec 64) (d : MachineData) : Prop where
  si : sOf m ≤ i
  ie : i < eOf m
  bs : Bs m i d
  rsp : rspOf d = B m + BitVec.ofNat 64 16
  r12 : reg d .r12 = B m + BitVec.ofNat 64 288
  wb : Blk m d.dmem p (8 * (mu m + 1))
  wap : ∀ i', sOf m ≤ i' → i' < i → ∀ x ∈ bk m d.dmem i', Apart x.1 x.2 p (8 * (mu m + 1))

/-- Back from `what`'s `__rust_alloc`. -/
structure C40 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 40)
  cu : Cu m i (reg st.data .rax) st.data
  rbx : reg st.data .rbx = BitVec.ofNat 64 i
  r14 : reg st.data .r14 = qv m i
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mu m)

/-- The frame's words of query `i`: `i`, `what`'s header (`mu + 1`, `p`, `0`), `i + 1`. -/
def iw (m : MachineData) (i : Nat) (p : BitVec 64) : List (Nat × BitVec 64) :=
  [(24, BitVec.ofNat 64 i), (48, BitVec.ofNat 64 (mu m + 1)), (56, p), (64, 0), (192, BitVec.ofNat 64 (i + 1))]

/-- The `novel_basis_at` loop at step `t <= mu`: `what[..t]` written. -/
structure L52 (k : Nat) (m : MachineData) (i : Nat) (p : BitVec 64) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 52)
  cu : Cu m i p st.data
  tm : t ≤ mu m
  iw : WordsAt st.data.dmem (B m) (iw m i p)
  rax : reg st.data .rax = XmulXAt.T + BitVec.ofNat 64 (16 * t)
  rbx : reg st.data .rbx = BitVec.ofNat 64 t
  r14 : reg st.data .r14 = wq m i t
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mu m + 1)
  rbp : reg st.data .rbp = p
  wh : ∀ j < t, word st.data.dmem (p + BitVec.ofNat 64 (8 * j)) = whatV m i j

end

end

end X86.Pilot.NC37Model
