module

public import X86.Pilot.DispatchView
public import X86.Pilot.DotRowsTask

/-!
# `aggregate_deferred_claims`'s dot products: the task family

`dispatch(13 P, dot_rows' task, closure)`: the closure at `C` holds the rows `R` (`13 P 1024` words), `&width` (`Wd`,
holding 1024), `&low_eq` (`Hd`, the slice `(Lp, 1024)`) and the output `P`. Every range reads the closure, `width`,
the slice's header and elements, the rows (`ro`); range `s..e` writes `P`'s entries `s..e` (`out`), each the dot
product `dv i` the model gives (`post`). `DAt`: the facts at `dispatch`'s entry; `pre_of`: the task's precondition
on every range's entry.
-/

namespace X86.Pilot.ADFam

open X86 X86.Sym X86.Pilot.DispatchKit

@[expose] public section

/-- The addresses: closure, `width`, the slice's header, its elements, the rows, the output; the live rows `nr`. -/
structure Addr where
  C : BitVec 64
  Wd : BitVec 64
  Hd : BitVec 64
  Lp : BitVec 64
  R : BitVec 64
  P : BitVec 64
  nr : Nat

/-- The bytes every range reads. -/
def RO (a : Addr) (p : BitVec 64) : Prop :=
  InRange a.C 40 p ∨ InRange a.Wd 8 p ∨ InRange a.Hd 16 p ∨ InRange a.Lp 16384 p ∨ InRange a.R (8192 * a.nr) p

/-- **The family**, given the dot products `dv`. -/
def fam (a : Addr) (dv : Nat → BitVec 128) : Family where
  S := 200
  ro := fun _ p => RO a p
  out := fun _ s e p => InRange (a.P + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) p
  post := fun _ s e _ m1' => ∀ i, s ≤ i → i < e → word128 m1'.dmem (a.P + BitVec.ofNat 64 (16 * i)) = dv i

/-- **At `dispatch`'s entry**: the closure's words, `width`, the slice; the ranges data memory, not wrapping, apart. -/
structure DAt (a : Addr) (d : MachineData) : Prop where
  c0 : word d.dmem a.C = a.R
  c8 : word d.dmem (a.C + BitVec.ofNat 64 8) = BitVec.ofNat 64 (1024 * a.nr)
  c16 : word d.dmem (a.C + BitVec.ofNat 64 16) = a.Wd
  c24 : word d.dmem (a.C + BitVec.ofNat 64 24) = a.Hd
  c32 : word d.dmem (a.C + BitVec.ofNat 64 32) = a.P
  w0 : word d.dmem a.Wd = BitVec.ofNat 64 1024
  h0 : word d.dmem a.Hd = a.Lp
  h8 : word d.dmem (a.Hd + BitVec.ofNat 64 8) = BitVec.ofNat 64 1024
  nr : 1024 * a.nr < 2 ^ 63
  cM : Mapped d.dmem a.C 40
  cN : NoWrap a.C 40
  wM : Mapped d.dmem a.Wd 8
  wN : NoWrap a.Wd 8
  hM : Mapped d.dmem a.Hd 16
  hN : NoWrap a.Hd 16
  lM : Mapped d.dmem a.Lp 16384
  lN : NoWrap a.Lp 16384
  rM : Mapped d.dmem a.R (8192 * a.nr)
  rN : NoWrap a.R (8192 * a.nr)
  oM : Mapped d.dmem a.P (16 * a.nr)
  oN : NoWrap a.P (16 * a.nr)
  wh : Apart a.Wd 8 a.Hd 16
  lr : Apart a.Lp 16384 a.R (8192 * a.nr)
  oC : Apart a.P (16 * a.nr) a.C 40
  oW : Apart a.P (16 * a.nr) a.Wd 8
  oH : Apart a.P (16 * a.nr) a.Hd 16
  oL : Apart a.P (16 * a.nr) a.Lp 16384
  oR : Apart a.P (16 * a.nr) a.R (8192 * a.nr)
  rd : reg d .rdx = a.C
  n : reg d .rdi = BitVec.ofNat 64 a.nr

section
variable {a : Addr} {dv : Nat → BitVec 128} {m m1 : MachineData} {s e : Nat}

/-- Range `s..e`'s output within the whole output. -/
theorem out_sub (h : DAt a m) (hs : s < e) (he : e ≤ a.nr) :
    (a.P + BitVec.ofNat 64 (16 * s)).toNat = a.P.toNat + 16 * s ∧
      NoWrap (a.P + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) := by
  have hn := h.oN
  unfold NoWrap at hn ⊢
  have e1 : (a.P + BitVec.ofNat 64 (16 * s)).toNat = a.P.toNat + 16 * s := toNat_add_ofNat _ _ (by omega)
  exact ⟨e1, by rw [e1]; omega⟩

/-- A byte of range `s..e`'s output, as a number. -/
theorem out_nat (h : DAt a m) (hs : s < e) (he : e ≤ a.nr) {p : BitVec 64}
    (hp : InRange (a.P + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) p) :
    a.P.toNat + 16 * s ≤ p.toNat ∧ p.toNat < a.P.toNat + 16 * e := by
  obtain ⟨e1, hn⟩ := out_sub h hs he
  rw [inRange_iff hn, e1] at hp
  omega

end

end

end X86.Pilot.ADFam
