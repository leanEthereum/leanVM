module

public import X86.Pilot.EqTabMallocStep
public import X86.Pilot.EqTabFam2

/-!
# `multilinear::eq_table`: at `dispatch`'s call

`AtD`: what holds at `dispatch(1 << n, New_call_38, &[&high, &low, out])`, RSP at the frame's base. From it the
closure's values (`vals`), the task family's view (`atFam`) and `dispatch`'s precondition over the bounded family
(`preD`).
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt outOf rP nOf rV lenOf szOf blk)
open X86.End (stackWin)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **At `dispatch`'s call**: the closure `[&high, &low, out]` at `B + 32`, `low`'s header at `B + 8`, the output's
capacity and pointer written, its block `o` fresh. -/
structure AtD (D : Nat) (m : MachineData) (q h o : BitVec 64) (d : MachineData) : Prop where
  rsp : rspOf d = B m
  rdi : reg d .rdi = BitVec.ofNat 64 (lenOf m)
  rdx : reg d .rdx = B m + BitVec.ofNat 64 32
  rbx : reg d .rbx = BitVec.ofNat 64 (lenOf m)
  r15 : reg d .r15 = outOf m
  call : DispatchKit.callOf d = Labels.label taskL
  c0 : word d.dmem (B m + BitVec.ofNat 64 32) = B m + BitVec.ofNat 64 56
  c8 : word d.dmem (B m + BitVec.ofNat 64 40) = B m + BitVec.ofNat 64 8
  c16 : word d.dmem (B m + BitVec.ofNat 64 48) = o
  l8 : word d.dmem (B m + BitVec.ofNat 64 8) = BitVec.ofNat 64 1024
  l16 : word d.dmem (B m + BitVec.ofNat 64 16) = q
  l24 : word d.dmem (B m + BitVec.ofNat 64 24) = BitVec.ofNat 64 1024
  mid : Mid D m q h d
  o0 : o ≠ 0
  oF : Fresh m.dmem d.dmem o (szOf m)
  lo : live d.dmem o = some (szOf m)
  oq : Apart o (szOf m) q 16384
  oh : Apart o (szOf m) h (16 * 2 ^ (nOf m - 10))
  oal : o.toNat % 16 = 0
  w0 : word d.dmem (outOf m) = BitVec.ofNat 64 (lenOf m)
  w8 : word d.dmem (outOf m + BitVec.ofNat 64 8) = o

/-- The numbers at the call. -/
structure DN (D : Nat) (m : MachineData) (q h o : BitVec 64) : Prop where
  bN : (B m).toNat = (rspOf m).toNat - 112
  zR : Z D (nOf m) ≤ (rspOf m).toNat
  r8 : (rspOf m).toNat + 8 ≤ 2 ^ 64
  kN : (K D m).toNat = (rspOf m).toNat - Z D (nOf m)
  zB : 112 + stack + D + 176 ≤ Z D (nOf m)
  oN : o.toNat + 16 * 2 ^ nOf m ≤ 2 ^ 64
  oK : o.toNat + 16 * 2 ^ nOf m ≤ (K D m).toNat ∨ (K D m).toNat + (Z D (nOf m) + 8) ≤ o.toNat
  hN : h.toNat + 16 * 2 ^ (nOf m - 10) ≤ 2 ^ 64
  hK : h.toNat + 16 * 2 ^ (nOf m - 10) ≤ (K D m).toNat ∨ (K D m).toNat + (Z D (nOf m) + 8) ≤ h.toNat
  qN : q.toNat + 16384 ≤ 2 ^ 64
  qK : q.toNat + 16384 ≤ (K D m).toNat ∨ (K D m).toNat + (Z D (nOf m) + 8) ≤ q.toNat
  oq : o.toNat + 16 * 2 ^ nOf m ≤ q.toNat ∨ q.toNat + 16384 ≤ o.toNat
  oh : o.toNat + 16 * 2 ^ nOf m ≤ h.toNat ∨ h.toNat + 16 * 2 ^ (nOf m - 10) ≤ o.toNat
  tN : T3.toNat + 16 ≤ 2 ^ 64
  tK : T3.toNat + 16 ≤ (K D m).toNat ∨ (K D m).toNat + (Z D (nOf m) + 8) ≤ T3.toNat
  oT : o.toNat + 16 * 2 ^ nOf m ≤ T3.toNat ∨ T3.toNat + 16 ≤ o.toNat
  hp : 0 < 2 ^ (nOf m - 10)
  e2 : 2 ^ nOf m = 2 ^ (nOf m - 10) * 1024
  n62 : 16 * 2 ^ nOf m ≤ 2 ^ 62

theorem dn {D : Nat} {m : MachineData} (hpre : Pre D m) (h16 : 15 < nOf m) {q h o : BitVec 64} {d : MachineData}
    (hD : AtD D m q h o d) : DN D m q h o := by
  obtain ⟨hBN, -⟩ := frame hpre
  have hN := nums hpre
  have hz := z_rec D (n := nOf m) (by omega)
  have zS := hN.zS
  have hM := hD.mid
  have hp : 0 < 2 ^ (nOf m - 10) := Nat.two_pow_pos _
  have hsz : 0 < szOf m := by unfold szOf lenOf; have := Nat.two_pow_pos (nOf m); omega
  have oK := AllocZeroed.fresh_apart hD.oF hsz hpre.wMap (by omega) hpre.wNw
  have hK := AllocZeroed.fresh_apart hM.hF (by omega) hpre.wMap (by omega) hpre.wNw
  have qK := AllocZeroed.fresh_apart hM.qF (by decide) hpre.wMap (by omega) hpre.wNw
  have oT := AllocZeroed.fresh_apart hD.oF hsz hpre.t3.map (by decide) hpre.t3.nw
  have oN := hD.oF.1
  have hNw := hM.hF.1
  have qNw := hM.qF.1
  have oq := hD.oq
  have oh := hD.oh
  have tK := hpre.t3.win
  have tN := hpre.t3.nw
  unfold szOf lenOf at oK oT oN oq oh
  unfold Apart at oK hK qK oT oq oh tK
  unfold NoWrap at oN hNw qNw tN
  have zB : 112 + stack + D + 176 ≤ Z D (nOf m) := by
    have : 1 ≤ nOf m / 10 := by omega
    unfold Z
    omega
  refine ⟨hBN, hN.zR, hN.r8, hN.kN, zB, oN, oK, hNw, hK, qNw, qK, oq, oh, tN, tK, oT, hp, ?_,
    EqTableSerial.pow_lt hpre.n58⟩
  rw [show (1024 : Nat) = 2 ^ 10 from rfl, ← Nat.pow_add]
  congr 1
  omega

/-- A word of the entry's data memory through `Mid`'s frame, its range apart from the output. -/
theorem keepWO {D : Nat} {m : MachineData} (hpre : Pre D m) {d : DataMem}
    (hf : SameOutside m.dmem d (fun a => InRange (outOf m) 24 a ∨ Fr D m a)) {a : BitVec 64} {L : Nat}
    (hm : Mapped m.dmem a L) (hn : NoWrap a L) (hg : Apart a L base size) (hw : Apart a L (K D m) (Z D (nOf m) + 8))
    (ho : Apart a L (outOf m) 24) {o : Nat} (h8 : o + 8 ≤ L) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  refine hf.word fun j hj => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rintro (h | h | h | h)
  · exact not_inRange_of_apart ho hn hpre.oNw (by omega) h
  · exact not_inRange_of_apart (hw.mono (Nat.le_refl _) (by omega)) hn (hpre.wNw.mono (by omega)) (by omega) h
  · exact not_inRange_of_apart hg hn base_nw (by omega) h
  · have := hm (o + j) (by omega)
    rw [h] at this
    exact absurd this (by decide)

/-- The closure's values at the call. -/
structure Vals (m : MachineData) (q h o : BitVec 64) (d : MachineData) : Prop where
  data : DispatchKit.dataOf d = B m + BitVec.ofNat 64 32
  aH : EqTabFam.aH d = B m + BitVec.ofNat 64 56
  bH : EqTabFam.bH d = B m + BitVec.ofNat 64 8
  outP : EqTabFam.outP d = o
  aP : EqTabFam.aP d = h
  aLen : EqTabFam.aLen d = 2 ^ (nOf m - 10)
  bP : EqTabFam.bP d = q
  bLen : EqTabFam.bLen d = 1024
  n : DispatchKit.nOf d = lenOf m

theorem vals {D : Nat} {m : MachineData} (hpre : Pre D m) {q h o : BitVec 64} {d : MachineData}
    (hD : AtD D m q h o d) : Vals m q h o d := by
  have hM := hD.mid
  have n62 := EqTableSerial.pow_lt hpre.n58
  have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) (show nOf m - 10 ≤ nOf m by omega)
  have hdata : DispatchKit.dataOf d = B m + BitVec.ofNat 64 32 := hD.rdx
  have haH : EqTabFam.aH d = B m + BitVec.ofNat 64 56 := by
    unfold EqTabFam.aH EqTabFam.cw
    rw [hdata, BitVec.add_zero]
    exact hD.c0
  have hbH : EqTabFam.bH d = B m + BitVec.ofNat 64 8 := by
    unfold EqTabFam.bH EqTabFam.cw
    rw [hdata, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hD.c8
  refine ⟨hdata, haH, hbH, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold EqTabFam.outP EqTabFam.cw
    rw [hdata, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hD.c16
  · unfold EqTabFam.aP
    rw [haH, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hM.h8
  · unfold EqTabFam.aLen
    rw [haH, BitVec.add_assoc, ← BitVec.ofNat_add]
    show (word d.dmem (B m + BitVec.ofNat 64 72)).toNat = _
    rw [hM.h16, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · unfold EqTabFam.bP
    rw [hbH, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hD.l16
  · unfold EqTabFam.bLen
    rw [hbH, BitVec.add_assoc, ← BitVec.ofNat_add]
    show (word d.dmem (B m + BitVec.ofNat 64 24)).toNat = _
    rw [hD.l24]
    rfl
  · unfold DispatchKit.nOf
    rw [hD.rdi, BitVec.toNat_ofNat]
    unfold lenOf at n62 ⊢
    exact Nat.mod_eq_of_lt (by omega)

end

end

end X86.Pilot.EqTab
