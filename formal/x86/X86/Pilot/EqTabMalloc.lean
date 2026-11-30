module

public import X86.Pilot.EqTabMid

/-!
# `multilinear::eq_table`: `low`'s header, then `malloc(16 << n)` for the output

From the recursive call's return (`At85`): `low`'s `Vec` header in the frame, the size check (it passes for `n ≤ 58`),
`malloc`, to its return (`At102`).
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks X86.Code.F.Multilinear_eq_table
open X86.Pilot.EqTableSerial (El eqT TblAt outOf rP nOf rV lenOf szOf shlB ofNatTo)

@[expose] public section

/-- `n & 63` at 32 bits. -/
def kR : Sym := .bin .and .W32 (.reg .rbx) (.lit 63)
/-- The size check: `n & 63 < 60` and `16 << (n & 63) < isize::MAX - 6`. -/
def okR : SBool :=
  .not (.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 (.lit 16) (.ite (.cmp .ult .W64 kR (.lit 60)) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.lit 9223372036854775801) (.ite (.cmp .ult .W64 (.bin .shl .W64 (.lit 16) kR)
    (.lit 9223372036854775801)) (.lit 1) (.lit 0)))) (.lit 0))

theorem kR_val (x : BitVec 64) (h : x.toNat ≤ 58) : BinOp.apply .and .W32 x (BitVec.ofNat 64 63) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    show Width.W32.bits = 32 from rfl]
  rw [show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem okR_true [Labels] {E : Env} (h : (E.regs .rbx).toNat ≤ 58) : okR.eval E = true := by
  have hk : kR.eval E = E.regs .rbx := kR_val _ h
  have hn : E.regs .rbx = BitVec.ofNat 64 (E.regs .rbx).toNat := ofNatTo _
  have hu : CmpOp.apply .ult .W64 (kR.eval E) (BitVec.ofNat 64 60) = true := by
    rw [hk]
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq,
      show Width.W64.bits = 64 from rfl]
    omega
  have hv : CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 16) (kR.eval E))
      (BitVec.ofNat 64 9223372036854775801) = true := by
    rw [hk, hn, shlB _ (by omega)]
    have := EqTableSerial.pow_lt h
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq,
      show Width.W64.bits = 64 from rfl]
    omega
  simp only [okR, SBool.eval, Sym.eval]
  rw [Bool.not_eq_true']
  refine (RustAlloc.flags _ _ _ _).trans ?_
  rw [hu, hv]
  rfl

section
variable [XHost] [AllocModel]

/-- Where `malloc` returns: the output's block `o`. -/
structure At102 (D k : Nat) (m : MachineData) (q h o : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 102)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rax : reg st.data .rax = o
  rbx : reg st.data .rbx = reg m .rdx
  r12 : reg st.data .r12 = q
  r14 : reg st.data .r14 = B m + BitVec.ofNat 64 56
  r15 : reg st.data .r15 = outOf m
  mid : Mid D m q h st.data
  l8 : word st.data.dmem (B m + BitVec.ofNat 64 8) = BitVec.ofNat 64 1024
  l16 : word st.data.dmem (B m + BitVec.ofNat 64 16) = q
  l24 : word st.data.dmem (B m + BitVec.ofNat 64 24) = BitVec.ofNat 64 1024
  o0 : o ≠ 0
  oF : Fresh m.dmem st.data.dmem o (szOf m)
  lo : live st.data.dmem o = some (szOf m)
  oq : Apart o (szOf m) q 16384
  oh : Apart o (szOf m) h (16 * 2 ^ (nOf m - 10))
  oal : o.toNat % 16 = 0

/-- A call's stack from the frame's base: the allocator's window below `B`. -/
theorem baseAt {D : Nat} {m d : MachineData} (hpre : Pre D m) (h16 : 15 < nOf m) (hsp : rspOf d = B m)
    (hk : Kept m.dmem d.dmem) (hdf : d.df = m.df) : Base d := by
  obtain ⟨hBN, -⟩ := frame hpre
  have hN := nums hpre
  have zR := hN.zR
  have kN := hN.kN
  have zS := hN.zS
  have hz := z_rec D (n := nOf m) (by omega)
  have hW : (win d).toNat = (rspOf m).toNat - 112 - stack := by
    unfold win
    rw [hsp, toNat_below (by rw [hBN]; omega), hBN]
  obtain ⟨wm, wn, wg, -, -⟩ := sub hpre (b := win d) (n := stack + 8) (by rw [hW, kN]; omega)
    (by rw [hW, kN]; omega)
  exact ⟨by rw [hsp, hBN]; omega, wm.of_kept hk, wn, wg, hdf.trans hpre.df⟩

omit [XHost] [AllocModel] in
/-- A byte in a mapped range is data memory. -/
theorem mapped_at {d : DataMem} {p a : BitVec 64} {n : Nat} (hm : Mapped d p n) (h : InRange p n a) :
    (d.get? a).isSome := by
  have := hm _ h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- An allocator's frame from the frame's base is within `Cx`, its block not data memory before. -/
theorem allocCx {D : Nat} {m d : MachineData} (hpre : Pre D m) (h16 : 15 < nOf m) (hsp : rspOf d = B m)
    {q h p : BitVec 64} {n : Nat} (hM : Mid D m q h d) (hF : ∀ a, InRange p n a → d.dmem.get? a = none) :
    ∀ a, (InRange p n a ∨ InRange base size a ∨ InRange (win d) stack a) → Cx D m q h a := by
  obtain ⟨hBN, -⟩ := frame hpre
  have hN := nums hpre
  have zR := hN.zR
  have kN := hN.kN
  have zS := hN.zS
  have hz := z_rec D (n := nOf m) (by omega)
  have hW : (win d).toNat = (rspOf m).toNat - 112 - stack := by
    unfold win
    rw [hsp, toNat_below (by rw [hBN]; omega), hBN]
  have hpos : 0 < 16 * 2 ^ (nOf m - 10) := by have := Nat.two_pow_pos (nOf m - 10); omega
  rintro a (ha | ha | ha)
  · have hn := hF a ha
    refine .inr (.inr ⟨none_of_kept hM.cf.kept hn, fun hq => ?_, fun hh => ?_⟩)
    · have := mapped_at hM.qF.2.2.1 hq
      rw [hn] at this
      exact absurd this (by decide)
    · have := mapped_at hM.hF.2.2.1 hh
      rw [hn] at this
      exact absurd this (by decide)
  · exact .inr (.inl ha)
  · refine .inl ?_
    have w0 := hpre.wNw
    unfold NoWrap at w0
    rw [inRange_iff (x := win d) (n := stack) (by rw [hW]; omega), hW] at ha
    rw [inRange_iff (x := K D m) (n := Z D (nOf m) - 112) (by omega), kN]
    omega

end

end

end X86.Pilot.EqTab
