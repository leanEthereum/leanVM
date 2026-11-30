module

public import X86.Pilot.LeafBalanceRootKit2
public import X86.Pilot.LeafBalanceRW
public import X86.Pilot.LeafBalanceW4

/-!
# `prove_balance`: a product of a tree's root (701 to 701 or 718, `StepProd`)

Walk `w701` calls `field::mul(acc, v_j)` on value `j` (region 1, 16 bytes in the top's values' block), which writes
nothing; walk `wC` keeps the product in R15 and R12, moves RBX to the next value and counts R13 down: the next
value's head, or the product's end with the root (`accT` of all the values).
-/

namespace X86.Pilot.LeafBalanceRoot

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE eAt)

@[expose] public section

theorem acc_succ {I : In} {al : List V} {be : V} {t j : Nat} (hj : j < (valsT I al be t).length) :
    accT I al be t (j + 1) = mulE (accT I al be t j) ((valsT I al be t)[j]'hj) := by
  unfold accT
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.foldl_append]
  rfl

theorem acc_len {I : In} {al : List V} {be : V} {t : Nat} :
    accT I al be t (valsT I al be t).length = rootT I al be t := by
  unfold accT rootT rootOf
  rw [List.take_length]
  rfl

theorem val_at {d : DataMem} {v : BitVec 64} {vs : List V} (h : vecE d v = vs) {j : Nat} (hj : j < vs.length) :
    vs[j] = eAt d (ptrAt d v) j := by
  subst h
  simp only [vecE, esAt, List.getElem_map, List.getElem_range]

theorem notCmp0_true [Labels] {E : Env} {x : Sym}
    (h : (SBool.not (SBool.cmp .eq .W64 x (.lit 0))).eval E = true) : x.eval E ≠ 0#64 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  exact h

theorem notCmp0_false [Labels] {E : Env} {x : Sym}
    (h : (SBool.not (SBool.cmp .eq .W64 x (.lit 0))).eval E = false) : x.eval E = 0#64 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.not_eq_false', beq_iff_eq] at h
  exact h

theorem sub1_eval [Labels] {E : Env} {r : Reg64} {n : Nat} (hr : E.regs r = BitVec.ofNat 64 n) (hn : 1 ≤ n) :
    (Sym.bin .sub .W64 (.reg r) (.lit 1)).eval E = BitVec.ofNat 64 (n - 1) := by
  simp only [Sym.eval, hr]
  exact subN hn

theorem ofNat_ne0 {n : Nat} (h : BitVec.ofNat 64 n ≠ 0#64) : n ≠ 0 := fun h0 => h (by rw [h0])

theorem ofNat_eq0 {n : Nat} (hn : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 0#64) : n = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
  exact this

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat} {m : MachineData}

/-- **A product.** -/
theorem stepProd (hK : 32 ≤ K) : StepProd C I k K Kc Kg D := by
  intro hp hc m hpre al be t j st h
  have hpop := h.pop
  have hbd := hpop.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  obtain ⟨hv, he⟩ := hpop.top
  have hlen : lenAt st.data.dmem (topE st.data.dmem m t) = (valsT I al be t).length := by
    rw [← he]; unfold vecE esAt; simp
  have hj := h.lt
  have hcap : (valsT I al be t).length ≤ capAt st.data.dmem (topE st.data.dmem m t) := hlen ▸ hv.le
  have hc0 : capAt st.data.dmem (topE st.data.dmem m t) ≠ 0 := by omega
  obtain ⟨-, -, vM, vN, -, -⟩ := hv.own hc0
  -- value `j`'s 16 bytes, in the values' block
  obtain ⟨vp, hvp⟩ : ∃ x, ptrAt st.data.dmem (topE st.data.dmem m t) = x := ⟨_, rfl⟩
  rw [hvp] at vM vN
  have hmV : blkR st.data.dmem (topE st.data.dmem m t) 16 ∈ popBlks st.data.dmem m t :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hA := Own.apart hpop.own hmV (by simp only [blkR, blkAt_eq]; omega) (b := Stack K m) (by simp)
    (by simp only [Stack]; omega)
  simp only [blkR, blkAt_eq] at hA
  rw [hvp] at hA
  have vN' := vN
  unfold NoWrap at vN'
  have hvj : (vp + BitVec.ofNat 64 (16 * j)).toNat = vp.toNat + 16 * j := X86.Sym.toNat_add_ofNat _ _ (by omega)
  obtain ⟨eM, eN⟩ := part_ok vM vN (Kept.refl _) (b := vp + BitVec.ofNat 64 (16 * j)) (n := 16) (by omega)
    (by rw [hvj]; omega)
  have hsep : (vp + BitVec.ofNat 64 (16 * j)).toNat + 16 ≤ (b0 m).toNat ∨
      (b0 m).toNat + 2400 ≤ (vp + BitVec.ofNat 64 (16 * j)).toNat := by
    unfold Apart at hA; rw [hvj, e0]; rw [g4, g5] at hA; omega
  let E := Env.ofMachine st.data [(b0 m, 2400), (vp + BitVec.ofNat 64 (16 * j), 16)] (fun _ => 0)
    (Host.addrOf (k + 708)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨eM, eN⟩] [hsep]
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hrbx : st.data.regs.get64 .rbx = vp + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hvp]; exact h.rbx
  have hm : Match E LeafBalanceW4.S701 st.data := by
    match_with using [LeafBalanceW4.S701] [hrsp, hrbx] [hal]
  ok_split LeafBalanceW4.w701_ok with cs kp cx dx si di sp l24 ww rg
  walk_open hp LeafBalanceW4.w701 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32)]) := frR hm1 hwf ww (r := 0) rfl rfl
  have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
  have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
    rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
  refine call_leaf hpc1 hc.mul (fmPre hpre hK hbd hk1 hs1) fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hax, hdx, hmem, hsv⟩ := hq
  have hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r := hsv.1
  -- the product
  have htb : word128 st1.data.dmem FieldMul.tableAddr = gS := by
    rw [hf1.word128 fun i hi hx => (tbl_rd hpre (inRange_add hpre.gs.1 hi)).2.1
      (fwF_stack hpre hK (by decide) hx)]
    exact (tbl_at hpre hbd).2
  have ha : FieldMul.a st1.data = accT I al be t j := by
    show pair (st1.data.regs.get64 .rsi) (st1.data.regs.get64 .rdi) = _
    rw [reg_of hm1 si, reg_of hm1 di]
    show pair (st.data.regs.get64 .r12) (st.data.regs.get64 .r15) = _
    rw [show st.data.regs.get64 .r12 = _ from h.r12, show st.data.regs.get64 .r15 = _ from h.r15, pair_hi_lo]
  have hb : FieldMul.b st1.data = (valsT I al be t)[j] := by
    show pair (st1.data.regs.get64 .rcx) (st1.data.regs.get64 .rdx) = _
    rw [reg_of hm1 cx, reg_of hm1 dx, val_at he hj, hvp]
    show pair (E.load 1 8 8) (E.load 1 0 8) = _
    rw [load_eq (r := 1) rfl eM (by decide), load_eq (r := 1) rfl eM (by decide)]
    unfold eAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_zero]
  have hprod : FieldMul.prod st1.data = accT I al be t (j + 1) := by
    unfold FieldMul.prod; rw [htb, ha, hb, acc_succ hj]; rfl
  -- the second walk
  have hrsp2 : rspOf st2.data = B m := by
    rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 8 = 32 from rfl, b0_add]
  have hk2 : Kept st.data.dmem st2.data.dmem := fun q hq => by rw [hmem]; exact hk1 q hq
  have hf2 : SameOutside st.data.dmem st2.data.dmem (FW m [(0, 24, 32)]) := fun q hq => by
    rw [hmem]; exact hf1 q hq
  have hdf2 : st2.data.df = st.data.df := hsv.2.2.trans hm1.df
  have hrbp2 : st2.data.regs.get64 .rbp = st.data.regs.get64 .rbp := (hcs .rbp rfl).trans (reg_cs hm1 cs rfl)
  have hr132 : st2.data.regs.get64 .r13 = BitVec.ofNat 64 ((valsT I al be t).length - j) :=
    (hcs .r13 rfl).trans ((reg_cs hm1 cs rfl).trans h.r13)
  have hrbx2 : st2.data.regs.get64 .rbx = vp + BitVec.ofNat 64 (16 * j + 8) :=
    (hcs .rbx rfl).trans ((reg_cs hm1 cs rfl).trans (h.rbx.trans (by rw [hvp])))
  let E2 := Env.ofMachine st2.data [(b0 m, 2400)] (fun _ => 0) 0
  have hwf2 : E2.WF := by env_with [⟨fM.of_kept hk2, fN⟩] []
  have hrsp2' : st2.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hrsp2.trans (b0_add m).symm
  have hm2 : Match E2 LeafBalanceRW.SB st2.data := by match_with using [LeafBalanceRW.SB] [hrsp2'] [hal]
  have hsub : (Sym.bin .sub .W64 (.reg .r13) (.lit 1)).eval E2 =
      BitVec.ofNat 64 ((valsT I al be t).length - j - 1) := sub1_eval hr132 (by omega)
  have hlt : (valsT I al be t).length - j - 1 < 2 ^ 64 := by
    have := hv.capOk; omega
  ok_split LeafBalanceRW.wC_ok with k3 sp3 bx3 r123 r133 r153 ww3 rg3
  have hge : 1 ≤ (valsT I al be t).length - j := by omega
  walk_open hp LeafBalanceRW.wC hwf2 hpc2 hm2 [hr132] [hge, hlt] as st3 hm3 hc3 hpc3
  all_goals
    have hk3 := hm3.kept hwf2
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (FW m []) := frR hm3 hwf2 ww3 (r := 0) rfl rfl
    have hlow : SameOutside st.data.dmem st3.data.dmem (Low (K := K) m) := (hf2.trans hf3).mono fun q hq =>
      hq.elim (fw_low hpre (by omega)) fun ⟨p, hp, _⟩ => absurd hp (by simp)
    have hsp3 : rspOf st3.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
    have hrbp3 : reg st3.data .rbp = reg st.data .rbp := (reg_all hm3 k3 (q := .rbp) (by simp)).trans hrbp2
    obtain ⟨hpop3, hvp3, hte3⟩ := popKeep hpre hpop hlow (hk2.trans hk3) (hsp3.trans (b0_add m)) hrbp3
      (hm3.df.trans hdf2)
    have hr15 : reg st3.data .r15 = FieldPowers.lo (accT I al be t (j + 1)) := by
      show st3.data.regs.get64 .r15 = _
      rw [reg_of hm3 r153, ← hprod]; exact hax
    have hr12 : reg st3.data .r12 = FieldPowers.hi (accT I al be t (j + 1)) := by
      show st3.data.regs.get64 .r12 = _
      rw [reg_of hm3 r123, ← hprod]; exact hdx
    have hr13 : reg st3.data .r13 = BitVec.ofNat 64 ((valsT I al be t).length - j - 1) := by
      show st3.data.regs.get64 .r13 = _
      rw [reg_of hm3 r133]; exact hsub
    have hr14 : reg st3.data .r14 = topE st3.data.dmem m t := by
      show st3.data.regs.get64 .r14 = _
      rw [reg_all hm3 k3 (q := .r14) (by simp), hte3]
      exact (hcs .r14 rfl).trans ((reg_cs hm1 cs rfl).trans h.r14)
  · have hne := ofNat_ne0 (hsub ▸ notCmp0_true hc3.1)
    refine .done _ (.inl ⟨hpc3, hpop3, by omega, ?_, by rw [hr13, Nat.sub_sub], hr15, hr12, hr14⟩)
    show st3.data.regs.get64 .rbx = _
    rw [reg_of hm3 bx3, hvp3, hvp]
    show BitVec.ofNat 64 16 + st2.data.regs.get64 .rbx = _
    rw [hrbx2, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  · have he0 := ofNat_eq0 hlt (hsub ▸ notCmp0_false hc3.1)
    have hjl : j + 1 = (valsT I al be t).length := by omega
    refine .done _ (.inr ⟨hpc3, hpop3, ?_, ?_, hr14⟩)
    · rw [hr15, hjl, acc_len]
    · rw [hr12, hjl, acc_len]

end

end

end X86.Pilot.LeafBalanceRoot
