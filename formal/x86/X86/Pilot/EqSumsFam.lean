module

public import X86.Pilot.EqSumsS81
public import X86.Pilot.DispatchView

/-!
# `multilinear::eq_sums`' dispatch: the task family

`eq_sums` calls `dispatch(blocks, New_call_39, &closure)` (the closure at `B + 104`); each block's task stores its
vector of sums in a fresh block (`NC39Model`). The family (`famE`, over `eq_sums`' entry `m0` and its blocks `lo`,
`hi`, `a`): stack `stack + 400`, inputs the frame's slots 56 to 280, the columns' headers and words, `lo`, `hi` and
`field::mul`'s table (`roE`), range `s..e`'s outputs its slots of 24 bytes in `a`, its result `NC39Model.Post`.
`AtD`: what `eq_sums` knows at the call. `Same39`: the values the task reads, from its entry, are `eq_sums`'.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.Pilot.EqTableSerial (El TblAt)
open X86.End (stackWin)

@[expose] public section

/-- One byte of a mapped word: its low 8 bits. -/
theorem wordN1b {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) :
    (wordN d a 1).toNat = (word d a).toNat % 256 := by
  have hget : ∀ i < 1, d.get? (a + BitVec.ofNat 64 i) = some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := by
    intro i hi
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
    rw [hy]; rfl
  unfold wordN
  rw [loadInt_of_get? _ _ 1 _ hget, word_eq hm]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append,
    Int.ofBytes, Nat.ofBytes, List.foldr_cons, List.foldr_nil, Option.getD_some, BitVec.toNat_ofNat]
  have b0 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 0)).getD 0)
  simp only [Nat.reducePow] at b0
  rw [BitVec.toNat_ofInt]
  omega

/-- Ranges apart share no byte. -/
theorem not_both {a b p : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h1 : InRange a n p) (h2 : InRange b k p) : False := by
  rw [inRange_iff ha] at h1
  rw [inRange_iff hb] at h2
  unfold Apart at h
  omega

theorem add0 (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := by simp

theorem bo [AllocModel] (m : MachineData) (x y : Nat) : B m + n64 x + BitVec.ofNat 64 y = B m + n64 (x + y) := by
  rw [n64, n64, BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [XHostV] [AllocModel]

/-- **What the tasks read**: the frame's slots 56 to 280, the columns' headers and words, `lo`, `hi`, the table. -/
def roE (m0 : MachineData) (lo hi : BitVec 64) (p : BitVec 64) : Prop :=
  InRange (B m0 + n64 56) 224 p ∨ InRange (cP m0) (16 * cN m0) p ∨
    (∃ t < cN m0, InRange (colP m0 t) (8 * colL m0 t) p) ∨ InRange lo (16 * 2 ^ lb m0) p ∨
    InRange hi (16 * 2 ^ nh m0) p ∨ InRange FieldMul.tableAddr 16 p

/-- **The task family.** -/
def famE (m0 : MachineData) (lo hi a : BitVec 64) : Family where
  S := stack + 400
  ro := fun _ => roE m0 lo hi
  out := fun _ s e p => e ≤ bk m0 ∧ InRange (sa a s) (24 * (e - s)) p
  post := fun _ _ _ m1 m1' => NC39Model.Post m1 m1'

/-- **What `eq_sums` knows at the call**, RSP at `B + 8`. -/
structure AtD (D : Nat) (m0 : MachineData) (lo hi a : BitVec 64) (d : MachineData) : Prop where
  fm : Fm D m0 d
  w : WordsAt d.dmem (B m0) (L88 m0 lo hi a)
  tabs : Tabs m0 d.dmem lo hi
  ab : Ab m0 d.dmem lo hi a
  rsp : rspOf d = B m0 + n64 8
  rdi : reg d .rdi = n64 (bk m0)
  rdx : reg d .rdx = B m0 + n64 104

/-! ## At the call -/

section
variable {D : Nat} {m0 d : MachineData} {lo hi a : BitVec 64} (hpre : Pre D m0) (hA : AtD D m0 lo hi a d)
include hpre hA

omit hA in
theorem atd_frame0 : Mapped m0.dmem (B m0) 336 ∧ NoWrap (B m0) 336 := frameM hpre.stk (Kept.refl _)

theorem atd_frame : Mapped d.dmem (B m0) 336 ∧ NoWrap (B m0) 336 := frameM hpre.stk hA.fm.cf.kept

omit [XHostV] hpre in
/-- A frame word at the call. -/
theorem atd_fw {o : Nat} {v : BitVec 64} (h : (o, v) ∈ L88 m0 lo hi a) : word d.dmem (B m0 + n64 o) = v :=
  hA.w (o, v) h

/-- A column header's word at the call. -/
theorem atd_hword {o : Nat} (ho : o + 8 ≤ 16 * cN m0) :
    word d.dmem (cP m0 + BitVec.ofNat 64 o) = word m0.dmem (cP m0 + BitVec.ofNat 64 o) :=
  word_keep hA.fm.fr (fun _ hi => (fx_keep hpre.stk hpre.hM hpre.hN hpre.hW hpre.hG hi).1) ho

/-- A column's word at the call. -/
theorem atd_cword {t : Nat} (ht : t < cN m0) {o : Nat} (ho : o + 8 ≤ 8 * colL m0 t) :
    word d.dmem (colP m0 t + BitVec.ofNat 64 o) = word m0.dmem (colP m0 t + BitVec.ofNat 64 o) :=
  word_keep hA.fm.fr (fun _ hi => (fx_keep hpre.stk (hpre.cM t ht) (hpre.cNw t ht) (hpre.cW t ht) (hpre.cG t ht)
    hi).1) ho

/-- The table's words at the call. -/
theorem atd_tword {o : Nat} (ho : o + 8 ≤ 16) :
    word d.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) = word m0.dmem (FieldMul.tableAddr + BitVec.ofNat 64 o) :=
  word_keep hA.fm.fr (fun _ hi => (fx_keep hpre.stk hpre.tm.map hpre.tm.nw hpre.tm.win hpre.tm.g hi).1) ho

/-- **The inputs are outside the slots' block.** -/
theorem atd_ro_out {p : BitVec 64} (hp : roE m0 lo hi p) : ¬InRange a (24 * bk m0) p := fun hq => by
  have hs := hpre.stk
  have hab := hA.ab
  have anw := hab.blk.fresh.1
  have pin : m0.dmem.get? p = none := by
    obtain ⟨i, hi, rfl⟩ := X86.Pilot.DispatchAlloc.inRange_rep hq
    exact hab.blk.none hi
  have mapped : ∀ {x : BitVec 64} {n : Nat}, Mapped m0.dmem x n → NoWrap x n → InRange x n p → False :=
    fun {x n} hm hn hx => by
      obtain ⟨i, hi, rfl⟩ := X86.Pilot.DispatchAlloc.inRange_rep hx
      have := hm i hi
      rw [pin] at this
      exact absurd this (by decide)
  have hBm := frameM hs (Kept.refl m0.dmem)
  rcases hp with h | h | ⟨t, ht, h⟩ | h | h | h
  · have hp' := frame_part hBm.1 hBm.2 (Kept.refl _) (o := 56) (n := 224) (by decide) (by decide)
    exact mapped hp'.1 hp'.2 h
  · exact mapped hpre.hM hpre.hN h
  · exact mapped (hpre.cM t ht) (hpre.cNw t ht) h
  · exact not_both hab.apLo anw hA.tabs.lB.fresh.1 hq h
  · exact not_both hab.apHi anw hA.tabs.hB.fresh.1 hq h
  · exact mapped hpre.tm.map hpre.tm.nw h

/-- A part of the frame from 56 to 280: inputs, mapped, not wrapping, apart from the registry. -/
theorem atd_frame_ro {o n : Nat} (h1 : 56 ≤ o) (h2 : o + n ≤ 280) (hn : 0 < n) :
    (∀ p, InRange (B m0 + n64 o) n p → roE m0 lo hi p) ∧ Mapped d.dmem (B m0 + n64 o) n ∧
      NoWrap (B m0 + n64 o) n ∧ Apart (B m0 + n64 o) n base size := by
  have hF := atd_frame hpre hA
  have hG := frameG hpre.stk
  obtain ⟨pm, pn⟩ := frame_part hF.1 hF.2 (Kept.refl _) (o := o) (n := n) (by omega) hn
  have hBn := hF.2
  unfold NoWrap at hBn
  refine ⟨fun p hp => .inl ?_, pm, pn, frame_apart_out hG hF.2 (by omega) hn⟩
  rw [n64, inRange_iff pn, frame_nat hF.2 (by omega)] at hp
  rw [n64, inRange_iff (hF.2.shift (by omega) (by omega)), frame_nat hF.2 (by omega)]
  omega

end

/-! ## The task's entry -/

section
variable {D : Nat} {m0 d m1 : MachineData} {lo hi a : BitVec 64} {s e : Nat}

/-- The values the task reads, from its entry. -/
structure Same39 (m0 : MachineData) (lo hi a : BitVec 64) (s e : Nat) (m1 : MachineData) : Prop where
  qsOf : NC39Model.sOf m1 = s
  qeOf : NC39Model.eOf m1 = e
  qclOf : NC39Model.clOf m1 = B m0 + n64 104
  qpP : NC39Model.pP m1 = B m0 + n64 80
  qntP : NC39Model.ntP m1 = B m0 + n64 72
  qbkP : NC39Model.bkP m1 = B m0 + n64 96
  qfc : NC39Model.fc m1 = B m0 + n64 240
  qoutP : NC39Model.outP m1 = a
  qrowsP : NC39Model.rowsP m1 = B m0 + n64 64
  qhP : NC39Model.hP m1 = B m0 + n64 192
  qlbP : NC39Model.lbP m1 = B m0 + n64 56
  qcP : NC39Model.cP m1 = B m0 + n64 224
  qlP : NC39Model.lP m1 = B m0 + n64 160
  qnW : NC39Model.nW m1 = reg m0 .r8
  qntW : NC39Model.ntW m1 = n64 (nT m0)
  qbkW : NC39Model.bkW m1 = n64 (bk m0)
  qrowsW : NC39Model.rowsW m1 = n64 (rows m0)
  qhiP : NC39Model.hiP m1 = hi
  qhiLW : NC39Model.hiLW m1 = n64 (2 ^ nh m0)
  qcolP : NC39Model.colP m1 = cP m0
  qcolLW : NC39Model.colLW m1 = reg m0 .r8
  qloP : NC39Model.loP m1 = lo
  qloL : NC39Model.loL m1 = 2 ^ lb m0
  qlbS : NC39Model.lbS m1 = lb m0

theorem same39 (hpre : Pre D m0) (hA : AtD D m0 lo hi a d) (hti : TaskInA (famE m0 lo hi a) d s e m1)
    (hs : s < e) (he : e ≤ bk m0) : Same39 m0 lo hi a s e m1 := by
  have hF := atd_frame hpre hA
  have hn58 := hpre.n58
  have hbk := bk_le m0
  have fw : ∀ o, 56 ≤ o → o + 8 ≤ 280 → word m1.dmem (B m0 + n64 o) = word d.dmem (B m0 + n64 o) := fun o h1 h2 => by
    obtain ⟨hro, -, hnw, -⟩ := atd_frame_ro hpre hA (o := o) (n := 8) h1 h2 (by decide)
    have := word_of_agree (o := 0) hnw (by decide) fun p hp => hti.toIn.shared p (.inl (hro p hp))
    rwa [add0] at this
  have wv : ∀ o v, (o, v) ∈ L88 m0 lo hi a → 56 ≤ o → o + 8 ≤ 280 → word m1.dmem (B m0 + n64 o) = v :=
    fun o v h h1 h2 => (fw o h1 h2).trans (atd_fw hA h)
  have hcl : NC39Model.clOf m1 = B m0 + n64 104 := hti.toIn.data.trans hA.rdx
  have cw : ∀ o v, (104 + o, v) ∈ L88 m0 lo hi a → o + 8 ≤ 40 → NC39Model.cw m1 o = v := fun o v h ho => by
    unfold NC39Model.cw
    rw [hcl, bo]
    exact wv _ v h (by omega) (by omega)
  have hpP : NC39Model.pP m1 = B m0 + n64 80 := cw 0 (B m0 + n64 80) (by simp [L88, Lcl]) (by decide)
  have hfc : NC39Model.fc m1 = B m0 + n64 240 := cw 24 (B m0 + n64 240) (by simp [L88, Lcl]) (by decide)
  have fwv : ∀ o v, (240 + o, v) ∈ L88 m0 lo hi a → o + 8 ≤ 40 → NC39Model.fw m1 o = v := fun o v h ho => by
    unfold NC39Model.fw
    rw [hfc, bo]
    exact wv _ v h (by omega) (by omega)
  have hhP : NC39Model.hP m1 = B m0 + n64 192 := fwv 8 (B m0 + n64 192) (by simp [L88, L28]) (by decide)
  have hcP : NC39Model.cP m1 = B m0 + n64 224 := fwv 24 (B m0 + n64 224) (by simp [L88, L28]) (by decide)
  have hlP : NC39Model.lP m1 = B m0 + n64 160 := fwv 32 (B m0 + n64 160) (by simp [L88, L28]) (by decide)
  have hlbP : NC39Model.lbP m1 = B m0 + n64 56 := fwv 16 (B m0 + n64 56) (by simp [L88, L28]) (by decide)
  have hlb : lb m0 ≤ 10 := by unfold lb; omega
  refine ⟨?_, ?_, hcl, hpP, cw 8 (B m0 + n64 72) (by simp [L88, Lcl]) (by decide),
    cw 16 (B m0 + n64 96) (by simp [L88, Lcl]) (by decide), hfc,
    cw 32 a (by simp [L88, Lcl]) (by decide), fwv 0 (B m0 + n64 64) (by simp [L88, L28]) (by decide),
    hhP, hlbP, hcP, hlP, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold NC39Model.sOf
    rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hti.toIn.start, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  · unfold NC39Model.eOf NC39Model.eW
    rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hti.toIn.stop, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  · unfold NC39Model.nW
    rw [hpP, bo]
    exact wv 88 (reg m0 .r8) (by simp [L88, L66]) (by decide) (by decide)
  · unfold NC39Model.ntW NC39Model.ntP
    rw [cw 8 (B m0 + n64 72) (by simp [L88, Lcl]) (by decide)]
    exact wv 72 (n64 (nT m0)) (by simp [L88, L66]) (by decide) (by decide)
  · unfold NC39Model.bkW NC39Model.bkP
    rw [cw 16 (B m0 + n64 96) (by simp [L88, Lcl]) (by decide)]
    exact wv 96 (n64 (bk m0)) (by simp [L88, L66]) (by decide) (by decide)
  · unfold NC39Model.rowsW NC39Model.rowsP
    rw [fwv 0 (B m0 + n64 64) (by simp [L88, L28]) (by decide)]
    exact wv 64 (n64 (rows m0)) (by simp [L88, L28]) (by decide) (by decide)
  · unfold NC39Model.hiP
    rw [hhP, bo]
    exact wv 200 hi (by simp [L88, L28]) (by decide) (by decide)
  · unfold NC39Model.hiLW
    rw [hhP, bo]
    exact wv 208 (n64 (2 ^ nh m0)) (by simp [L88, L28]) (by decide) (by decide)
  · unfold NC39Model.colP
    have := wv 224 (reg m0 .rcx) (by simp [L88, L0]) (by decide) (by decide)
    rw [hcP]
    exact this
  · unfold NC39Model.colLW
    rw [hcP, bo]
    exact wv 232 (reg m0 .r8) (by simp [L88, L0]) (by decide) (by decide)
  · unfold NC39Model.loP
    rw [hlP, bo]
    exact wv 168 lo (by simp [L88, L28]) (by decide) (by decide)
  · unfold NC39Model.loL
    rw [hlP, bo, wv 176 (n64 (2 ^ lb m0)) (by simp [L88, L28]) (by decide) (by decide), n64, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  · unfold NC39Model.lbS
    rw [hlbP]
    obtain ⟨hro, hm, hnw, -⟩ := atd_frame_ro hpre hA (o := 56) (n := 8) (by decide) (by decide) (by decide)
    have hm1 : Mapped m1.dmem (B m0 + n64 56) 8 :=
      mapped_of_agree hm hnw fun p hp => hti.toIn.shared p (.inl (hro p hp))
    rw [wordN1b hm1, wv 56 (n64 (lb m0)) (by simp [L88, L28]) (by decide) (by decide), n64, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : lb m0 < 2 ^ 64)]
    omega

end

end

end

end X86.Pilot.EqSums
