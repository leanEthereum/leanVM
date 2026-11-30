module

public import X86.Pilot.WitPHKeep
public import X86.Code.F.Field_mul

/-!
# `Witness::prove`'s head: the weights' loop, the product (walk `w162`, cut 162 to 175)

Walk `w162` (`j / 64 < lanes.len()`, else the `ud2`; `field::mul`'s arguments: `lanes[j / 64]` in RSI:RDI,
`(0, 1 << j)` in RCX:RDX), then `field::mul` by its contract: weight `j` in RDX:RAX.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept stkR nb2)

@[expose] public section

/-- `field::mul`'s label. -/
def fmulL : Label := X86.Code.F.Field_mul.sym

/-- The shift by 6. -/
theorem shr6 {j : Nat} (hj : j < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (j / 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount]
  rw [show (BitVec.ofNat 64 6 |> low .W8).toNat &&& shiftMask .W64 = 6 from rfl,
    show (BitVec.ofNat 64 j).ushiftRight 6 = BitVec.ofNat 64 j >>> 6 from rfl, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hj]
  omega

/-- The element's offset, `(j >> 6) << 4`. -/
theorem shrShl {j : Nat} (hj : j < 2 ^ 64) :
    BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 4) =
      BitVec.ofNat 64 (16 * (j / 64)) := by
  rw [shr6 hj]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  rw [show (BitVec.ofNat 64 4 |> low .W8).toNat &&& shiftMask .W64 = 4 from rfl]
  rw [Nat.mod_eq_of_lt (a := j / 64) (by omega)]
  omega

/-- `1 << j` as `F128::new`'s low limb. -/
theorem shlUnit (j : Nat) :
    BinOp.apply .shl .W64 1#64 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 j)) = BitVec.ofNat 64 (2 ^ (j % 64)) := by
  have hc : shiftCount .W64 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 j)) = j % 64 := by
    unfold shiftCount
    simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show shiftMask .W64 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [Width.bits]
    omega
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp

section
variable [XHost] [AllocModel]

/-- **The weights' loop, the product** (162 to 175 at turn `j`). -/
theorem s162 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K)
    (hmul : Spec (Labels.label fmulL) FieldMul.Pre FieldMul.Post) (j : Nat) :
    HStep C R K (fun m seg rl => H162 C R K k m seg rl j) fun m seg rl => H175 C R K k m seg rl j := by
  intro m hpre seg rl st a
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.hk.bd
  have wl := a.wl
  have hj := wl.lt
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  -- `lanes`, its element `j / 64`
  obtain ⟨lV, lE, lF⟩ := wl.kp.lanes
  have hlen : lenAt st.data.dmem (ab m 3040) = 32 := by
    have := congrArg List.length lE
    simp only [vecE, esAt, eqL, List.length_map, List.length_range, a.hk.rlL] at this
    exact this
  have hcap0 : capAt st.data.dmem (ab m 3040) ≠ 0 := by have := lV.le; omega
  obtain ⟨-, -, pM, pN, -, -⟩ := lV.own hcap0
  have hcp := lV.le
  rw [hlen] at hcp
  have hi : 16 * (j / 64) + 16 ≤ capAt st.data.dmem (ab m 3040) * 16 := by omega
  have eM := pM.shift hi
  have eN := pN.shift hi (by decide)
  have eA : Apart (ptrAt st.data.dmem (ab m 3040) + BitVec.ofNat 64 (16 * (j / 64))) 16 (G m) 87936 :=
    freshApart hK hpre (by decide) (by decide) (fun i hi' => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact lF hcap0 _ (by omega)) (by omega) (by omega)
  unfold NoWrap at eN
  unfold Apart at eA
  let E := Env.ofMachine st.data [(G m, 87936),
    (ptrAt st.data.dmem (ab m 3040) + BitVec.ofNat 64 (16 * (j / 64)), 16)] (fun _ => 0)
    (Host.addrOf (k + 175)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩, ⟨eM, by unfold NoWrap; exact eN⟩] [hg, h0, h8, a1, a2, eN, eA]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 j := a.rbx
  have hr12 : st.data.regs.get64 .r12 = ptrAt st.data.dmem (ab m 3040) := wl.r12.trans (by
    unfold fw ptrAt; rw [at_8])
  have hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 32 := by
    refine wl.r13.trans ?_
    unfold lenAt at hlen
    unfold fw
    rw [← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq, ab, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hm : Match E S162 st.data := by
    match_with using [S162] [hrsp] [hg, h0, h8, a1, a2, hga]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r12)
      (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 6))
        (BitVec.ofNat 64 4)) = (Sym.ptr 1 0).eval E
    rw [hr12, hrbx, shrShl (by omega), (ptr0 rfl)]
    simp only [BinOp.apply, low_W64, ext_W64]
  walk_keep hp w162 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals simp -failIfUnchanged only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc1
  · exfalso
    rw [show E.regs .rbx = BitVec.ofNat 64 j from hrbx, show E.regs .r13 = BitVec.ofNat 64 32 from hr13,
      show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, shr6 (by omega)] at hc1
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat] at hc1
    have : j / 64 % 2 ^ 64 < 32 % 2 ^ 64 := by omega
    simp [this] at hc1
  · ok_split w162_ok with cs0 kp0 ax0 sp0 mm0 rg0 kp ax bx cx dx si di sp l24 ww rg
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 8) :=
      hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 32) rfl (gN.mono (by decide))
        (by decide)
    have h : CS m 8 st st1 :=
      ⟨(reg_of hm1 sp).trans (eval_ptr rfl 24), hm1.kept hwf, hf1, hm1.df, by decide, by decide⟩
    have hx : CXOk K 32 0 0 := ⟨Nat.le_refl _, by decide, by omega⟩
    have hbS : ∀ q, InRange (G m + BitVec.ofNat 64 24) 8 q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq =>
      stack_in hpre (by omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hq
    obtain ⟨tM, tw0, tw1⟩ := tbAt (by omega) hpre bd h.f1 hbS (t := FieldMul.tableAddr) (by simp)
    obtain ⟨⟨-, tN, tS, -, -, -⟩, tA, -, -, -⟩ := hpre.tb FieldMul.tableAddr (by simp)
    have e24 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
    have hP : FieldMul.Pre st1.data := by
      refine ⟨tM, tN, by rw [show (2 : Nat) ^ 4 = 16 from rfl]; exact tA, ?_, ?_, ?_⟩
      · rw [h.sp]; exact (gM.shift (by decide)).of_kept h.k1
      · rw [h.sp]; exact gN.shift (by decide) (by decide)
      · rw [h.sp]; exact subApart (by omega) hpre tS (by rw [e24]; omega) (by rw [e24]; omega)
    refine CallFrame.step (hcCf hK hpre bd h) hpc1 hmul hP (X := CX m 32 0 0 st1.data)
      (fun d' hq => ⟨SameOutside.of_eq hq.2.2.1 _, hq.2.2.2⟩) (hcWs hK hpre bd h hx)
      fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
    obtain ⟨hax, hdx, hd2, -⟩ := hq
    have hf : SameOutside st1.data.dmem st2.data.dmem (CX m 32 0 0 st1.data) := SameOutside.of_eq hd2 _
    have hk : Kept st1.data.dmem st2.data.dmem := by rw [hd2]; exact Kept.refl _
    have hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q := fun q _ => by
      rw [hd2]
    have hcs : ∀ r ∈ [Reg64.r12, .r13, .r14, .r15], st2.data.regs.get64 r = st.data.regs.get64 r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact (hcs2 _ rfl).trans (reg_all hm1 kp (by simp))
    -- the product
    have hg2 : word128 st1.data.dmem FieldMul.tableAddr = gT := by
      unfold word128 gT; rw [tw1, tw0]
    have hel : (eqL rl).getD (j / 64) 0 = eAt st.data.dmem (ptrAt st.data.dmem (ab m 3040)) (j / 64) := by
      rw [← lE]
      unfold vecE esAt
      rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      rfl
    have hrsi : reg st1.data .rsi = word st.data.dmem (ptrAt st.data.dmem (ab m 3040) +
        BitVec.ofNat 64 (16 * (j / 64) + 8)) := by
      refine (reg_of hm1 si).trans ((load_eq (r := 1) rfl eM (by decide)).trans ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrdi : reg st1.data .rdi = word st.data.dmem (ptrAt st.data.dmem (ab m 3040) +
        BitVec.ofNat 64 (16 * (j / 64))) := by
      refine (reg_of hm1 di).trans ((load_eq (r := 1) rfl eM (by decide)).trans ?_)
      rw [BitVec.add_zero]
    have hrcx : reg st1.data .rcx = 0 := reg_of hm1 cx
    have hrdx : reg st1.data .rdx = BitVec.ofNat 64 (2 ^ (j % 64)) := by
      refine (reg_of hm1 dx).trans ?_
      show BinOp.apply .shl .W64 (st.data.regs.get64 .r14) (UnOp.apply .trunc .W32 (st.data.regs.get64 .rbx)) = _
      rw [show st.data.regs.get64 .r14 = 1#64 from wl.r14, hrbx, shlUnit]
    have hprod : FieldMul.prod st1.data = wgt rl j := by
      unfold FieldMul.prod FieldMul.a FieldMul.b wgt mulV unit
      rw [hg2, hrsi, hrdi, hrcx, hrdx, hel]
      rfl
    refine ⟨hpc2, hkCall hK hpre a.hk h (by decide) hx (.inr ⟨rfl, rfl⟩) hsp2 hf hk hlv hcf2
      ((hcs2 .rbp rfl).trans (reg_all hm1 kp (by simp))), hcTr hK hpre bd a.hk.sep h hx hf hk hlv a.tr,
      wlCall hK hpre bd a.hk.sep wl h (by decide) hx hf hk hlv hcs, ?_, hax.trans (by rw [hprod]),
      hdx.trans (by rw [hprod])⟩
    refine (hcs2 .rbx rfl).trans ((reg_of hm1 bx).trans ?_)
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
    rw [hrbx]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]

end

end

end X86.Pilot.WitPHead
