module

public import X86.Pilot.TransposeProgDefs
public import X86.Pilot.TransposeProgFam

/-!
# `Folded::transpose` at its `dispatch` call

At the call (`AtCall`: the closure written at 32 in region 0, the buffer `p`), what `TransposeDispatch` asks of the
dispatch entry (`atD`) and `dispatch`'s precondition over the bounded family (`preD`).
-/

namespace X86.Pilot.TransposeProg

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.TransposeProgWalks
open X86.End (stackWin)

@[expose] public section

/-- A byte of a mapped range is data memory. -/
theorem mapped_in {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  have := hm (q - a).toNat hq
  rwa [← ofNatT, BitVec.add_comm, BitVec.sub_add_cancel] at this

section
variable [AllocModel]

/-- A byte of a fresh block was not data memory. -/
theorem fresh_none {d d' : DataMem} {p q : BitVec 64} {n : Nat} (hF : Fresh d d' p n) (hq : InRange p n q) :
    d.get? q = none := by
  have := hF.2.1 (q - p).toNat hq
  rwa [← ofNatT, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- The buffer misses the entry's data memory. -/
theorem outNot {m : MachineData} {d : DataMem} {p q : BitVec 64}
    (hown : tot m ≠ 0 → p ≠ 0 ∧ Fresh m.dmem d p (16 * tot m)) (hq : (m.dmem.get? q).isSome) :
    ¬ InRange p (16 * tot m) q := fun hx ↦ by
  by_cases h0 : tot m = 0
  · unfold InRange at hx
    omega
  · rw [fresh_none (hown h0).2 hx] at hq
    exact absurd hq (by decide)

/-- The buffer is apart from a range of the entry's data memory above 8. -/
theorem apartP {m : MachineData} {d : DataMem} {p a : BitVec 64} {n : Nat}
    (hown : tot m ≠ 0 → p ≠ 0 ∧ Fresh m.dmem d p (16 * tot m)) (hp8 : tot m = 0 → p = 8#64)
    (hm : Mapped m.dmem a n) (hpos : tot m ≠ 0 → 0 < n) (h8 : 8 ≤ a.toNat) : Apart p (16 * tot m) a n := by
  by_cases h0 : tot m = 0
  · rw [hp8 h0, h0]
    unfold Apart
    left
    show 8 % 2 ^ 64 + 16 * 0 ≤ a.toNat
    omega
  · exact apart_of_notIn (by omega) (hpos h0) fun q hq hk ↦ outNot hown (mapped_in hm hk) hq

/-- **At `dispatch`'s call** (`d`): RSP at region 0's base, the closure at 32, the buffer `p`, `v` as at the entry. -/
structure AtCall (D : Nat) (m : MachineData) (p : BitVec 64) (d : MachineData) : Prop where
  rsp : rspOf d = B0 m
  rdi : reg d .rdi = BitVec.ofNat 64 (chunks m)
  rdx : reg d .rdx = B0 m + BitVec.ofNat 64 32
  c0 : word d.dmem (B0 m + BitVec.ofNat 64 32) = B0 m + BitVec.ofNat 64 16
  c8 : word d.dmem (B0 m + BitVec.ofNat 64 40) = B0 m + BitVec.ofNat 64 8
  c16 : word d.dmem (B0 m + BitVec.ofNat 64 48) = srcA m
  c24 : word d.dmem (B0 m + BitVec.ofNat 64 56) = reg m .rdx
  c32 : word d.dmem (B0 m + BitVec.ofNat 64 64) = B0 m + BitVec.ofNat 64 24
  c40 : word d.dmem (B0 m + BitVec.ofNat 64 72) = p
  cf : CallFrame m (B0 m) (ws m) d
  own : tot m ≠ 0 → p ≠ 0 ∧ Fresh m.dmem d.dmem p (16 * tot m)
  p8 : tot m = 0 → p = 8#64
  src : ∀ q, InRange (srcA m) (16 * sl m) q → d.dmem.get? q = m.dmem.get? q
  df : d.df = false

section
variable [XHostV] {D : Nat} {m d : MachineData} {p : BitVec 64}

omit [XHostV] in
theorem cw_eq (hA : AtCall D m p d) (o : Nat) :
    TransposeDispatch.cw d o = word d.dmem (B0 m + BitVec.ofNat 64 (32 + o)) := by
  unfold TransposeDispatch.cw dataOf
  rw [hA.rdx, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The values the task reads, at the call. -/
structure Vals (D : Nat) (m : MachineData) (p : BitVec 64) (d : MachineData) : Prop where
  data : dataOf d = B0 m + BitVec.ofNat 64 32
  wP : TransposeDispatch.wP d = B0 m + BitVec.ofNat 64 16
  hP : TransposeDispatch.hP d = B0 m + BitVec.ofNat 64 8
  srcP : TransposeDispatch.srcP d = srcA m
  nP : TransposeDispatch.nP d = B0 m + BitVec.ofNat 64 24
  outP : TransposeDispatch.outP d = p
  sLen : TransposeDispatch.sLen d = sl m
  W : TransposeDispatch.W d = strd m
  H : TransposeDispatch.H d = lq m
  N : TransposeDispatch.N d = nl m
  n : nOf d = chunks m

theorem vals (h : Pre D m) (hA : AtCall D m p d) : Vals D m p d := by
  have hN := nums h
  have tb := hN.tb
  have ct := hN.ct
  have lqs := hN.lqs
  have stt := hN.st
  have e0 : TransposeDispatch.wP d = B0 m + BitVec.ofNat 64 16 := (cw_eq hA 0).trans hA.c0
  have e8 : TransposeDispatch.hP d = B0 m + BitVec.ofNat 64 8 := (cw_eq hA 8).trans hA.c8
  have e32 : TransposeDispatch.nP d = B0 m + BitVec.ofNat 64 24 := (cw_eq hA 32).trans hA.c32
  have w16 := hA.cf.words (16, BitVec.ofNat 64 (strd m)) (by simp [ws])
  have w8 := hA.cf.words (8, BitVec.ofNat 64 (lq m)) (by simp [ws])
  have w24 := hA.cf.words (24, reg m .rcx) (by simp [ws])
  refine ⟨hA.rdx, e0, e8, (cw_eq hA 16).trans hA.c16, e32, (cw_eq hA 40).trans hA.c40, ?_, ?_, ?_, ?_, ?_⟩
  · unfold TransposeDispatch.sLen sl
    rw [cw_eq hA 24, hA.c24]
  · unfold TransposeDispatch.W
    rw [e0, w16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · unfold TransposeDispatch.H
    rw [e8, w8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · unfold TransposeDispatch.N
    rw [e32, w24]
    rfl
  · unfold nOf
    rw [hA.rdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **What `TransposeDispatch` asks at the call.** -/
theorem atD (h : Pre D m) (hA : AtCall D m p d) : TransposeDispatch.At d := by
  have hN := nums h
  have hV := vals h hA
  have tb := hN.tb
  have ct := hN.ct
  have bN := hN.bN
  have zR := hN.zR
  have r8 := hN.r8
  have n1 := hN.n1
  have lqn := hN.lqn
  have lqs := hN.lqs
  have sl8 := hN.sl8
  have ts := hN.ts
  have sb := hN.sb
  have sLo := h.sLo
  unfold Z at zR
  obtain ⟨b0m, b0n, -, -, -⟩ := reg0 h
  have hk := hA.cf.kept
  have b0d := b0m.of_kept hk
  have hb : ∀ o, o < 136 → (B0 m + BitVec.ofNat 64 o).toNat = (B0 m).toNat + o := fun o ho ↦
    toNat_add_ofNat _ _ (by omega)
  have hown : tot m ≠ 0 → p ≠ 0 ∧ Fresh m.dmem d.dmem p (16 * tot m) := hA.own
  have h128 : 128 * chunks m = 16 * tot m := by omega
  have hc8 : 0 < chunks m → 0 < c8 m := fun hc ↦ by
    unfold chunks at hc
    exact Nat.pos_of_mul_pos_right hc
  have hlq : 0 < chunks m → 1 ≤ lq m := fun hc ↦ by
    have := hc8 hc
    unfold c8 at this
    omega
  have hsl : tot m ≠ 0 → 0 < 16 * sl m := fun h0 ↦ by
    have h1 := hlq (by omega)
    have : nl m ≤ lq m * nl m := Nat.le_mul_of_pos_left _ h1
    omega
  have fr : ∀ o, 8 ≤ o → o + 8 ≤ 136 → Mapped m.dmem (B0 m + BitVec.ofNat 64 o) 8 ∧
      NoWrap (B0 m + BitVec.ofNat 64 o) 8 := fun o h1 h2 ↦ ⟨b0m.shift h2, b0n.shift h2 (by decide)⟩
  have ap : ∀ o, 8 ≤ o → o + 8 ≤ 136 → Apart p (16 * tot m) (B0 m + BitVec.ofNat 64 o) 8 := fun o h1 h2 ↦
    apartP hown hA.p8 (fr o h1 h2).1 (fun _ ↦ by decide) (by rw [hb o (by omega)]; omega)
  have apC : Apart p (16 * tot m) (B0 m + BitVec.ofNat 64 32) 48 :=
    apartP hown hA.p8 (b0m.shift (by decide)) (fun _ ↦ by decide) (by rw [hb 32 (by omega)]; omega)
  have apS : Apart p (16 * tot m) (srcA m) (16 * sl m) := apartP hown hA.p8 h.sMap hsl sLo
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hV.data]; exact b0d.shift (by decide)
  · rw [hV.data]; exact b0n.shift (by decide) (by decide)
  · rw [hV.wP]; exact (fr 16 (by decide) (by decide)).1.of_kept hk
  · rw [hV.wP]; exact (fr 16 (by decide) (by decide)).2
  · rw [hV.hP]; exact (fr 8 (by decide) (by decide)).1.of_kept hk
  · rw [hV.hP]; exact (fr 8 (by decide) (by decide)).2
  · rw [hV.wP, hV.hP]
    unfold Apart
    rw [hb 16 (by decide), hb 8 (by decide)]
    omega
  · rw [hV.nP]; exact (fr 24 (by decide) (by decide)).1.of_kept hk
  · rw [hV.nP]; exact (fr 24 (by decide) (by decide)).2
  · rw [hV.srcP, hV.sLen]; exact h.sMap.of_kept hk
  · rw [hV.srcP, hV.sLen]; exact h.sNw
  · rw [hV.outP, hV.n, h128]
    by_cases h0 : tot m = 0
    · rw [h0]; exact fun i hi ↦ absurd hi (by omega)
    · exact (hown h0).2.2.2.1
  · rw [hV.outP, hV.n, h128]
    by_cases h0 : tot m = 0
    · rw [h0]; unfold NoWrap; have := p.isLt; omega
    · exact (hown h0).2.1
  · rw [hV.outP, hV.n, h128, hV.data]; exact apC
  · rw [hV.outP, hV.n, h128, hV.wP]; exact ap 16 (by decide) (by decide)
  · rw [hV.outP, hV.n, h128, hV.hP]; exact ap 8 (by decide) (by decide)
  · rw [hV.outP, hV.n, h128, hV.nP]; exact ap 24 (by decide) (by decide)
  · rw [hV.outP, hV.n, h128, hV.srcP, hV.sLen]; exact apS
  · rw [hV.n]; omega
  · rw [hV.n, hV.W]
    intro hc
    have := hc8 hc
    unfold strd
    omega
  · rw [hV.n, hV.sLen]
    intro hc
    have := hsl (by omega)
    omega
  · rw [hV.n]
    intro i hi j hj hc
    unfold TransposeDispatch.rOf at hc
    unfold TransposeDispatch.idx TransposeDispatch.rOf TransposeDispatch.qOf
    rw [hV.W, hV.H] at hc
    rw [hV.W, hV.N, hV.sLen]
    have hs0 : 0 < strd m := by have := hc8 (by omega); unfold strd; omega
    have hq : 8 * i / strd m < nl m := (Nat.div_lt_iff_lt_mul hs0).mpr (by rw [Nat.mul_comm (nl m)]; omega)
    have hr : (8 * i % strd m + j + 1) * nl m ≤ lq m * nl m := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hr
    omega

end

end

end

end X86.Pilot.TransposeProg
