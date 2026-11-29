module

public import X86.Pilot.LeavesMid
import all X86.Pilot.LeavesWalks

/-!
# `leaf::Formula::leaves`: a product term

`n ≥ 8`: column `j`'s check and column `i`'s words (`a2Step`, to `P85`), column `j`'s words, the product and
`mul_base_unreduced` (`bStep`). `n < 8`: column `i`'s words kept and `partial` of column `j` (`p1Step`, to `P2`), the
product and `mul_base_unreduced` (`p2Step`). The product's lanes are `prod_lane`'s.
-/

namespace X86.Pilot.LeavesProd

open X86.Sym X86.Code.F.Leaves X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv
  X86.Pilot.LeavesGeo X86.Pilot.LeavesCalls X86.Pilot.LeavesLoop X86.Pilot.LeavesTail X86.Pilot.LeavesVec
  X86.Pilot.LeavesHeadKit X86.Pilot.LeavesHeadF X86.Pilot.LeavesHeadQ
open X86.Pilot.XmulXAt (mulF64)

@[expose] public section

theorem wA2_ok : (wA2.S1.reg .rcx == some (.load 0 144 8) && wA2.S1.reg .r12 == some (.bin .shl .W64 (.reg .r12)
    (.lit 4)) &&
    wA2.S1.reg .rsp == some (.ptr 0 128) && keeps wA2.S1 [.rdi, .r9, .r13, .r15, .rbx, .rbp] &&
    wA2.S1.vreg .mm3 == some (ld4 2 0) && wA2.S1.vreg .mm6 == some (ld4 2 32) && wA2.S1.mem == []) = true := by
  decide +kernel

theorem wB_ok : (wB.S0.reg .rsp == some (.ptr 0 120) && wB.S0.reg .rdi == some (.ptr 0 256) &&
    wB.S0.reg .rsi == some (.ptr 0 544) && wB.S0.reg .r14 == some (.load 0 168 8) &&
    keeps wB.S0 [.r13, .rbx, .rbp] &&
    wB.S0.vreg .mm0 == some (prodV (v4 0) (ld4 2 0)) && wB.S0.vreg .mm1 == some (prodV (v4 4) (ld4 2 32)) &&
    splatS wB.S0 (.reg .r9) (.reg .r15) && writesWithin wB.S0 [(0, 120, 128), (0, 544, 672)] &&
    wB.S0.regions == [1024, 16, 64, 16]) = true := by decide +kernel

theorem wP1_ok : (wP1.S1.reg .rsp == some (.ptr 0 120) && wP1.S1.reg .rdi == some (.ptr 0 256) &&
    wP1.S1.reg .rsi == some (.load 1 0 8) && wP1.S1.reg .rdx == some (.load 1 8 8) &&
    wP1.S1.reg .rcx == some (.load 0 144 8) && wP1.S1.reg .r8 == some (.reg .r14) &&
    keeps wP1.S1 [.r13, .r15, .rbx, .rbp] &&
    (List.range 4).all (fun e => loadSym wP1.S1.mem 0 (704 + 8 * e) 8 == .load 0 (256 + 8 * e) 8 &&
      loadSym wP1.S1.mem 0 (672 + 8 * e) 8 == .load 0 (288 + 8 * e) 8) &&
    writesWithin wP1.S1 [(0, 120, 128), (0, 672, 736)] && wP1.S1.regions == [1024, 16]) = true := by decide +kernel

theorem wP2_ok : (wP2.S0.reg .rsp == some (.ptr 0 120) && wP2.S0.reg .rdi == some (.ptr 0 256) &&
    wP2.S0.reg .rsi == some (.ptr 0 544) && wP2.S0.reg .r14 == some (.load 0 168 8) &&
    keeps wP2.S0 [.r13, .rbx, .rbp] &&
    wP2.S0.vreg .mm0 == some (prodV (ld4 0 704) (ld4 0 256)) && wP2.S0.vreg .mm1 == some (prodV (ld4 0 672)
        (ld4 0 288)) &&
    splatS wP2.S0 (.load 0 224 8) (.reg .r15) && writesWithin wP2.S0 [(0, 120, 128), (0, 544, 672)] &&
    wP2.S0.regions == [1024, 16]) = true := by decide +kernel

theorem knownG : knownOk 3 gBytes [⟨3, 0, 8, .lit G0⟩, ⟨3, 8, 8, .lit G1⟩] = true := by decide +kernel
theorem knownG1 : knownOk 1 gBytes [⟨1, 0, 8, .lit G0⟩, ⟨1, 8, 8, .lit G1⟩] = true := by decide +kernel

/-- The product's factors from YMM0 and YMM1. -/
theorem facP [Labels] {d : MachineData} {E : Env} {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Sym}
    (h0 : d.zmms.get512 .mm0 = (prodV (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3)).eval E)
    (h1 : d.zmms.get512 .mm1 = (prodV (.lanes4 a4 a5 a6 a7) (.lanes4 b4 b5 b6 b7)).eval E) {e : Nat} (he : e < 8) :
    MulBaseUnreduced.factor d e = mulF64 (([a0, a1, a2, a3, a4, a5, a6, a7].getD e (.lit 0)).eval E)
      (([b0, b1, b2, b3, b4, b5, b6, b7].getD e (.lit 0)).eval E) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 := by omega
  · show (d.zmms.get512 .mm0).extractLsb' (64 * 0) 64 = _
    rw [h0]; exact prod_lane E _ _ _ _ _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm0).extractLsb' (64 * 1) 64 = _
    rw [h0]; exact prod_lane E _ _ _ _ _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm0).extractLsb' (64 * 2) 64 = _
    rw [h0]; exact prod_lane E _ _ _ _ _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm0).extractLsb' (64 * 3) 64 = _
    rw [h0]; exact prod_lane E _ _ _ _ _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm1).extractLsb' (64 * 0) 64 = _
    rw [h1]; exact prod_lane E _ _ _ _ _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm1).extractLsb' (64 * 1) 64 = _
    rw [h1]; exact prod_lane E _ _ _ _ _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm1).extractLsb' (64 * 2) 64 = _
    rw [h1]; exact prod_lane E _ _ _ _ _ _ _ _ (by decide)
  · show (d.zmms.get512 .mm1).extractLsb' (64 * 3) 64 = _
    rw [h1]; exact prod_lane E _ _ _ _ _ _ _ _ (by decide)

theorem getD_ld8 (r o o' : Nat) {e : Nat} (he : e < 8) :
    [Sym.load r o 8, .load r (o + 8) 8, .load r (o + 16) 8, .load r (o + 24) 8, .load r o' 8, .load r (o' + 8) 8,
      .load r (o' + 16) 8, .load r (o' + 24) 8].getD e (.lit 0) =
      if e < 4 then .load r (o + 8 * e) 8 else .load r (o' + 8 * (e - 4)) 8 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 := by omega
  all_goals rfl

theorem getD_v8 {e : Nat} (he : e < 8) :
    [Sym.var 0, .var (0 + 1), .var (0 + 2), .var (0 + 3), .var 4, .var (4 + 1), .var (4 + 2), .var (4 + 3)].getD e
      (.lit 0) = .var e := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 := by omega
  all_goals rfl

variable [Host]

/-- **A product's checks, `n ≥ 8`**: column `j`'s length, column `i`'s words to YMM3 and YMM6. -/
theorem a2Step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState)
    (hP : P78 k m t st) : Eventually (step1 Host.exe) (P85 k m t) st := by
  have hC0 := hP.ctx
  have hB := hC0.base
  have hk := hB.cf.kept
  have hT := hpre.terms hC0.zr t hC0.tl
  have hCi := hT.colI (by rw [hP.kind]; decide)
  have hCj := hT.colJ hP.kind
  have hwn : wn m = 8 := Nat.min_eq_right hP.big
  have dMap : Mapped m.dmem (dataA m (tI m t)) 64 := by have h := hCi.dMap; rwa [hwn] at h
  have dNw : NoWrap (dataA m (tI m t)) 64 := by have h := hCi.dNw; rwa [hwn] at h
  have dT : Apart (dataA m (tI m t)) 64 (T m) 1112 := by have h := hCi.dT; rwa [hwn] at h
  have hjd : Apart (hA m (tJ m t)) 16 (dataA m (tI m t)) 64 := by have h := hT.hjdi hP.kind; rwa [hwn] at h
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a1 := fbApart hpre hCj.hT
  have a2 := fbApart hpre dT
  let E := Env.ofMachine st.data [(FB m, 1024), (hA m (tJ m t), 16), (dataA m (tI m t), 64)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hCj.hMap.of_kept hk, hCj.hNw⟩, ⟨dMap.of_kept hk, dNw⟩, trivial⟩
    (by simp [E, a1, a2, hjd])
  have hl0 : ∀ o, o + 8 ≤ 1024 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => loadF rfl hmF ho
  have hhd : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval E = word m.dmem (hA m (tJ m t) + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre hB.fr hk (r := 1) rfl hCj.hMap hCj.hNw hCj.hT ho
  have hdd : ∀ o, o + 8 ≤ 64 → (Sym.load 2 o 8).eval E = word m.dmem (dataA m (tI m t) + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre hB.fr hk (r := 2) rfl dMap dNw dT ho
  have h144 : (Sym.load 0 144 8).eval E = zW m := (hl0 144 (by decide)).trans (cst_at hB (by simp [cws]))
  have hm : Match E SA2 st.data := by
    have h0 : Match E (init [1024, 16, 64] [(.rsp, .ptr 0 128)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 128).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (alignF hpre rfl)).withAlias ?_).withAlias ?_
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .shl .W64 (st.data.regs.get64 .r12)
        (BitVec.ofNat 64 4)) = _
      rw [hP.rdi, hP.r12, toN (tw m t 16), shl4, Env.base_eq (b := hA m (tJ m t)) (n := 16) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BinOp.apply .mul .W64 ((Sym.load 0 144 8).eval E)
        (BitVec.ofNat 64 8)) = _
      rw [hP.rsi, h144, Env.base_eq (b := dataA m (tI m t)) (n := 64) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
  have hlen := hCj.len
  rw [hwn] at hlen
  have h160 : (Sym.load 0 160 8).eval E = BitVec.ofNat 64 (zN m + 8) := by
    rw [hl0 160 (by decide), cst_at hB (o := 160) (v := BinOp.apply .add .W64 (BitVec.ofNat 64 8) (zW m))
      (by simp [cws]), toN (zW m)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add, Nat.add_comm]
    rfl
  have hcl : colLen m (tJ m t) < 2 ^ 64 := (word m.dmem (hA m (tJ m t) + BitVec.ofNat 64 8)).isLt
  have eL : (SBool.and (.not (.cmp .ult .W64 (.load 0 160 8) (.load 1 8 8)))
      (.not (.cmp .eq .W64 (.load 0 160 8) (.load 1 8 8)))).eval E = decide (colLen m (tJ m t) < zN m + 8) := by
    show (!CmpOp.apply .ult .W64 ((Sym.load 0 160 8).eval E) ((Sym.load 1 8 8).eval E) &&
      !CmpOp.apply .eq .W64 ((Sym.load 0 160 8).eval E) ((Sym.load 1 8 8).eval E)) = _
    rw [h160, hhd 8 (by decide)]
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show zN m + 8 < 2 ^ 64 by
      unfold zN colLen at *; omega)]
    rw [bv_beq_ofNat (by unfold zN colLen at *; omega)]
    unfold colLen
    rcases h : decide ((word m.dmem (hA m (tJ m t) + BitVec.ofNat 64 8)).toNat < zN m + 8) with _ | _ <;> simp_all <;>
      omega
  ok_split wA2_ok with a_cx a_12 a_sp a_kp a_m3 a_m6 a_mem
  refine walk_then hp wA2 hwf (by walk_ret) hP.pc hm ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
  · have h := hc.1
    dsimp only at h
    rw [eL] at h
    simp at h
    omega
  · have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf a_mem
    have hB' : Base m st' := base_walk hpre hB hm' hwf rfl (lim := []) (by simp [writesWithin, a_mem]) rfl rfl
      (keeps_reg hm' a_kp (by simp))
    have hbig := hP.big
    have hy : ∀ o, o % 8 = 0 → o + 32 ≤ 64 → (ld4 2 o).eval E = (v4 (o / 8)).eval
        (Env.ofMachine st'.data [] (fun i => ld m (tI m t) i) 0) := fun o h8 ho => by
      simp only [ld4, v4, VSym.eval]
      rw [hdd o (by omega), hdd (o + 8) (by omega), hdd (o + 16) (by omega), hdd (o + 24) (by omega)]
      simp only [Sym.eval]
      show _ = BitVec.zeroExtend 512 (ld m (tI m t) (o / 8 + 3) ++ ld m (tI m t) (o / 8 + 2) ++
        (ld m (tI m t) (o / 8 + 1) ++ ld m (tI m t) (o / 8)))
      unfold ld
      simp only [show o / 8 < nN m by omega, show o / 8 + 1 < nN m by omega, show o / 8 + 2 < nN m by omega,
        show o / 8 + 3 < nN m by omega, ↓reduceIte]
      rw [show 8 * (o / 8) = o by omega, show 8 * (o / 8 + 1) = o + 8 by omega, show 8 * (o / 8 + 2) = o + 16 by omega,
        show 8 * (o / 8 + 3) = o + 24 by omega]
    refine .done _ ⟨hpc', ⟨hC0.zr, hC0.tl, (keeps_reg hm' a_kp (by simp)).trans hC0.r13, by rw [hd]; exact hC0.spill,
        hB'⟩,
      hP.kind, hP.big, (hm'.regs .rsp _ a_sp).trans (eval_ptr rfl 128), (keeps_reg hm' a_kp (by simp)).trans hP.rbx,
      (keeps_reg hm' a_kp (by simp)).trans hP.rdi, (hm'.regs .rcx _ a_cx).trans h144, ?_,
      (keeps_reg hm' a_kp (by simp)).trans hP.r9, (keeps_reg hm' a_kp (by simp)).trans hP.r15,
      (hm'.vregs _ _ a_m3).trans (hy 0 (by decide) (by decide)), (hm'.vregs _ _ a_m6).trans (hy 32 (by decide)
          (by decide))⟩
    rw [hm'.regs .r12 _ a_12]
    show BinOp.apply .shl .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 4) = _
    rw [hP.r12, toN (tw m t 16), shl4]
    rfl

/-- A frame word a walk's writes miss. -/
theorem lim_miss {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)} {o : Nat}
    (hl : lim.all (fun q => decide (q.2.2 ≤ 1024) && (decide (q.2.2 ≤ o) || decide (o + 8 ≤ q.2.1))) = true)
    (ho : o + 8 ≤ 1024) {i : Nat} (hi : i < 8)
    (h : ∃ q ∈ lim, InRange (FB m + BitVec.ofNat 64 q.2.1) (q.2.2 - q.2.1)
        (FB m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) :
    False := by
  obtain ⟨q, hq, hin⟩ := h
  have hc := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  have g := fbNw hpre
  unfold NoWrap at g
  by_cases hle : q.2.1 ≤ q.2.2
  · by_cases hz : q.2.2 - q.2.1 = 0
    · rw [hz] at hin; exact absurd hin (Nat.not_lt_zero _)
    · rw [inRange_iff (by rw [fb_add hpre (by omega)]; omega), fb_add hpre (by omega),
        toNat_add_ofNat _ _ (by rw [fb_add hpre (by omega)]; omega), fb_add hpre (by omega)] at hin
      omega
  · rw [show q.2.2 - q.2.1 = 0 by omega] at hin; exact absurd hin (Nat.not_lt_zero _)

/-- `G_SPILL`'s bytes, kept. -/
theorem gAt_of {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (InRange (T m) 1104)) :
    BytesAt d gT gBytes := hpre.gAt.of_sameOutside hf fun i hi hx => by
  have tG := (sep hpre).tG
  have gN := hpre.gNw
  have hi' : i < 16 := hi
  unfold Apart at tG
  unfold NoWrap at gN
  rw [inRange_iff (by have := (geo hpre).2.2.2.2.2; have := (geo hpre).2.1; omega), toNat_add_ofNat _ _
      (by omega)] at hx
  omega

theorem mapG {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (InRange (T m) 1104)) :
    Mapped d gT 16 := by
  have h := Mapped.of_bytesAt (gAt_of hpre hf)
  rwa [show gBytes.length = 16 from rfl] at h

/-- **A product, `n ≥ 8`**: column `j`'s words, the product, `mul_base_unreduced`. -/
theorem bStep {k : Nat} (hp : Placed code k) (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hP : P85 k m t st) :
    Eventually (step1 Host.exe) (AM k m t) st := by
  have hC0 := hP.ctx
  have hB := hC0.base
  have hk := hB.cf.kept
  have hT := hpre.terms hC0.zr t hC0.tl
  have hCj := hT.colJ hP.kind
  have hS := sep hpre
  have hwn : wn m = 8 := Nat.min_eq_right hP.big
  have hbig := hP.big
  have dMap : Mapped m.dmem (dataA m (tJ m t)) 64 := by have h := hCj.dMap; rwa [hwn] at h
  have dNw : NoWrap (dataA m (tJ m t)) 64 := by have h := hCj.dNw; rwa [hwn] at h
  have dT : Apart (dataA m (tJ m t)) 64 (T m) 1112 := by have h := hCj.dT; rwa [hwn] at h
  have hd : Apart (hA m (tJ m t)) 16 (dataA m (tJ m t)) 64 := by have h := hCj.hd; rwa [hwn] at h
  have dg : Apart (dataA m (tJ m t)) 64 gT 16 := by have h := hCj.dg; rwa [hwn] at h
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a1 := fbApart hpre hCj.hT
  have a2 := fbApart hpre dT
  have a3 := fbApart hpre hS.tG.symm
  let E := Env.ofMachine st.data [(FB m, 1024), (hA m (tJ m t), 16), (dataA m (tJ m t), 64), (gT, 16)]
    (fun i => ld m (tI m t) i) (Host.addrOf (k + 235)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hCj.hMap.of_kept hk, hCj.hNw⟩, ⟨dMap.of_kept hk, dNw⟩,
    ⟨mapG hpre hB.fr, hpre.gNw⟩, trivial⟩ (by simp [E, a1, a2, a3, hd, hCj.hg, dg])
  have hl0 : ∀ o, o + 8 ≤ 1024 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => loadF rfl hmF ho
  have hhd : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval E = word m.dmem (hA m (tJ m t) + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre hB.fr hk (r := 1) rfl hCj.hMap hCj.hNw hCj.hT ho
  have hdd : ∀ o, o + 8 ≤ 64 → (Sym.load 2 o 8).eval E = word m.dmem (dataA m (tJ m t) + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre hB.fr hk (r := 2) rfl dMap dNw dT ho
  have hm : Match E SB st.data := by
    have h0 : Match E (init [1024, 16, 64, 16] [(.rsp, .ptr 0 128)] [(gL, 3)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 128).symm, trivial⟩
        ⟨Env.base_eq rfl, trivial⟩ trivial trivial
    have hb3 : BytesAt E.mem0 (E.base 3) gBytes := by
      rw [Env.base_eq (b := gT) (n := 16) rfl]; exact gAt_of hpre hB.fr
    refine (((((h0.withAlign (alignF hpre rfl)).withAlias ?_).withAlias ?_).withVReg .mm3 ?_).withVReg .mm6
      ?_).withKnownTable hb3 knownG
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (st.data.regs.get64 .r12) = _
      rw [hP.rdi, hP.r12, Env.base_eq (b := hA m (tJ m t)) (n := 16) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 ((Sym.load 1 0 8).eval E) (BinOp.apply .mul .W64 (st.data.regs.get64 .rcx)
        (BitVec.ofNat 64 8)) = _
      have h10 := hhd 0 (by decide)
      rw [BitVec.add_zero] at h10
      rw [h10, hP.rcx, Env.base_eq (b := dataA m (tJ m t)) (n := 64) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · rw [hP.y3]; rfl
    · rw [hP.y6]; rfl
  ok_split wB_ok with b_sp b_di b_si b_14 b_kp b_m0 b_m1 b_bc b_ww b_rg
  refine walk_then hp wB hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  refine mbuCall hmbu hpre hpc1 ⟨⟨hC0.zr, hC0.tl, (keeps_reg hm1 b_kp (by simp)).trans hC0.r13,
    spill_keep hpre hC0.spill (X86.Match.sameOutside_lim hm1 hwf b_ww (r := 0) rfl hnF (by decide))
      fun p hp => lim_below hpre (by decide) (by decide) hp,
    base_walk hpre hB hm1 hwf rfl b_ww (by decide) (by rw [wordsAvoid_cws]; decide) (keeps_reg hm1 b_kp (by simp))⟩,
    (hm1.regs .rsp _ b_sp).trans (eval_ptr rfl 120), (hm1.regs .rdi _ b_di).trans (eval_ptr rfl 256),
    (hm1.regs .rsi _ b_si).trans (eval_ptr rfl 544), (keeps_reg hm1 b_kp (by simp)).trans hP.rbx,
    (hm1.regs .r14 _ b_14).trans ((hl0 168 (by decide)).trans ((cst_at hB (by simp [cws])).trans (toN _))),
    bc_of hm1 hwf rfl (by rw [b_rg]; rfl) b_bc
        (by show st.data.regs.get64 .r9 = _; rw [hP.r9]; unfold wT; simp [hP.kind])
      (by show st.data.regs.get64 .r15 = _; rw [hP.r15]; unfold wT; simp [hP.kind]), fun e he => ?_⟩
  rw [facP (hm1.vregs _ _ b_m0) (hm1.vregs _ _ b_m1) he, getD_v8 he, getD_ld8 2 0 32 he]
  unfold kT
  simp only [hP.kind, Nat.one_ne_zero, ↓reduceIte]
  congr 1
  split
  · rw [hdd _ (by omega)]
    unfold ld
    simp [show e < nN m by omega]
  · rw [hdd _ (by omega)]
    unfold ld
    simp only [show e < nN m by omega, ↓reduceIte]
    rw [show 32 + 8 * (e - 4) = 8 * e by omega]

/-- **A product's first column after `partial`, `n < 8`**: its words kept, `partial` of column `j`. -/
theorem p1Step {k : Nat} (hp : Placed code k) (hpart : Spec (Labels.label partL) Partial.Pre Partial.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hP : P1 k m t st) :
    Eventually (step1 Host.exe) (P2 k m t) st := by
  have hC0 := hP.ctx
  have hB := hC0.base
  have hk := hB.cf.kept
  have hT := hpre.terms hC0.zr t hC0.tl
  have hCj := hT.colJ hP.kind
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a1 := fbApart hpre hCj.hT
  let E := Env.ofMachine st.data [(FB m, 1024), (hA m (tJ m t), 16)] (fun _ => 0) (Host.addrOf (k + 176)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hCj.hMap.of_kept hk, hCj.hNw⟩, trivial⟩ (by simp [E, a1])
  have hl0 : ∀ o, o + 8 ≤ 1024 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => loadF rfl hmF ho
  have hhd : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval E = word m.dmem (hA m (tJ m t) + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre hB.fr hk (r := 1) rfl hCj.hMap hCj.hNw hCj.hT ho
  have h184 : (Sym.load 0 184 8).eval E = colsP m := (hl0 184 (by decide)).trans (cst_at hB (by simp [cws]))
  have hm : Match E SP1 st.data := by
    have h0 : Match E (init [1024, 16] [(.rsp, .ptr 0 128)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 128).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (alignF hpre rfl)).withAlias ?_
    show BinOp.apply .add .W64 ((Sym.load 0 184 8).eval E) (BinOp.apply .shl .W64 (st.data.regs.get64 .r12)
      (BitVec.ofNat 64 4)) = _
    rw [h184, hP.r12, toN (tw m t 16), shl4, Env.base_eq (b := hA m (tJ m t)) (n := 16) rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.add_zero _).symm
  have hcn : colsN m < 2 ^ 64 := (m.regs.get64 .rcx).isLt
  have eJ := cUlt (E := E) (x := .reg .r12) (y := .load 0 152 8) (a := tJ m t) (b := colsN m)
    (by show st.data.regs.get64 .r12 = _; rw [hP.r12]; exact toN _)
    ((hl0 152 (by decide)).trans ((cst_at hB (by simp [cws])).trans (toN _))) (by unfold tJ; exact (tw m t 16).isLt) hcn
  have hj := hCj.lt
  ok_split wP1_ok with p_sp p_di p_si p_dx p_cx p_8 p_kp p_cp p_ww p_rg
  refine walk_then hp wP1 hwf (by walk_ret) hP.pc hm ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · have h := hc.1
    dsimp only at h
    rw [eJ] at h
    simp at h
    omega
  have hB1 : Base m st1 := base_walk hpre hB hm1 hwf rfl p_ww (by decide) (by rw [wordsAvoid_cws]; decide)
    (keeps_reg hm1 p_kp (by simp))
  have h10 := hhd 0 (by decide)
  rw [BitVec.add_zero] at h10
  obtain ⟨hPre, hQ⟩ := partPre hpre hCj hP.small hB1.cf.kept hB1.fr ((hm1.regs .rdi _ p_di).trans (eval_ptr rfl 256))
    ((hm1.regs .rsi _ p_si).trans h10) ((hm1.regs .rdx _ p_dx).trans (hhd 8 (by decide)))
    ((hm1.regs .rcx _ p_cx).trans ((hl0 144 (by decide)).trans (cst_at hB (by simp [cws]))))
    ((hm1.regs .r8 _ p_8).trans hP.r14) ((hm1.regs .rsp _ p_sp).trans (eval_ptr rfl 120))
  have hw1 : ∀ o, o + 8 ≤ 1024 → word st1.data.dmem (FB m + BitVec.ofNat 64 o) = (loadSym wP1.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 1024) (by rw [p_rg]; rfl) rfl ho
  have hf1 := X86.Match.sameOutside_lim hm1 hwf p_ww (r := 0) rfl hnF (by decide)
  refine call_leaf hpc1 hpart hPre fun st2 hpc2 hsp2 hQ2 => .done _ ?_
  obtain ⟨hld, hfr, hsv⟩ := hQ st2.data hQ2
  have hX : ∀ p, (InRange (FB m + BitVec.ofNat 64 256) 64 p ∨ InRange (FB m + BitVec.ofNat 64 56) 64 p) →
      ((FB m).toNat + 256 ≤ p.toNat ∧ p.toNat < (FB m).toNat + 320) ∨
        ((FB m).toNat + 56 ≤ p.toNat ∧ p.toNat < (FB m).toNat + 120) := fun p hp =>
    hp.elim (fun h => .inl (by have := inF hpre (by decide) h; omega))
      (fun h => .inr (by have := inF hpre (by decide) h; omega))
  have hkp : ∀ o, (o + 8 ≤ 56 ∨ (120 ≤ o ∧ o + 8 ≤ 256) ∨ 320 ≤ o) → o + 8 ≤ 1024 →
      fwd m st2.data.dmem o = fwd m st1.data.dmem o := fun o h1 h2 => by
    have g := fbNw hpre
    unfold NoWrap at g
    unfold fwd
    exact hfr.word fun i hi hx => by
      have := hX _ hx
      rw [toNat_add_ofNat _ _ (by rw [fb_add hpre (by omega)]; omega), fb_add hpre (by omega)] at this
      omega
  have hcp : ∀ e < 4, fwd m st1.data.dmem (704 + 8 * e) = fwd m st.data.dmem (256 + 8 * e) ∧
      fwd m st1.data.dmem (672 + 8 * e) = fwd m st.data.dmem (288 + 8 * e) := fun e he => by
    have hq := List.all_eq_true.mp p_cp e (List.mem_range.mpr he)
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    unfold fwd
    rw [hw1 _ (by omega), hq.1, hw1 _ (by omega), hq.2]
    exact ⟨hl0 _ (by omega), hl0 _ (by omega)⟩
  refine ⟨hpc2, ⟨hC0.zr, hC0.tl, (hsv.1 .r13 rfl).trans ((keeps_reg hm1 p_kp (by simp)).trans hC0.r13),
    spill_keep hpre (spill_keep hpre hC0.spill hf1 fun p hp => lim_below hpre (by decide) (by decide) hp) hfr
      fun p hp => by have := hX p hp; omega,
    base_call hpre hB1 hsv hfr (fun p hp => hp.elim (inF_fb hpre (by decide)) (inF_fb hpre (by decide)))
      fun q hq j hj hx => hx.elim (cws_off hpre (by rw [wordsOff_cws]; decide) (by decide) q hq j hj)
        (cws_off hpre (by rw [wordsOff_cws]; decide) (by decide) q hq j hj)⟩,
    hP.kind, rsp_back ((hm1.regs .rsp _ p_sp).trans (eval_ptr rfl 120)) hsp2,
    (hsv.1 .rbx rfl).trans ((keeps_reg hm1 p_kp (by simp)).trans hP.rbx),
    (hsv.1 .r15 rfl).trans ((keeps_reg hm1 p_kp (by simp)).trans hP.r15), ?_, fun e he => ?_, fun e he => ?_, hld⟩
  · rw [hkp 224 (by omega) (by decide)]
    unfold fwd
    rw [hf1.word fun i hi hx => lim_miss hpre (by decide) (by decide) hi hx]
    exact hP.w224
  · rw [hkp _ (by omega) (by omega), (hcp e he).1]
    exact hP.ld8 e (by omega)
  · rw [hkp _ (by omega) (by omega), (hcp e he).2, show 288 + 8 * e = 256 + 8 * (4 + e) by omega]
    exact hP.ld8 (4 + e) (by omega)

/-- **A product after `partial`, `n < 8`**: the product of the two columns' words, `mul_base_unreduced`. -/
theorem p2Step {k : Nat} (hp : Placed code k) (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hP : P2 k m t st) :
    Eventually (step1 Host.exe) (AM k m t) st := by
  have hC0 := hP.ctx
  have hB := hC0.base
  have hk := hB.cf.kept
  have hS := sep hpre
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a3 := fbApart hpre hS.tG.symm
  let E := Env.ofMachine st.data [(FB m, 1024), (gT, 16)] (fun _ => 0) (Host.addrOf (k + 235)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨mapG hpre hB.fr, hpre.gNw⟩, trivial⟩ (by simp [E, a3])
  have hl0 : ∀ o, o + 8 ≤ 1024 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => loadF rfl hmF ho
  have hm : Match E SP2 st.data := by
    have h0 : Match E (init [1024, 16] [(.rsp, .ptr 0 128)] [(gL, 1)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 128).symm, trivial⟩
        ⟨Env.base_eq rfl, trivial⟩ trivial trivial
    have hb1 : BytesAt E.mem0 (E.base 1) gBytes := by
      rw [Env.base_eq (b := gT) (n := 16) rfl]; exact gAt_of hpre hB.fr
    exact (h0.withAlign (alignF hpre rfl)).withKnownTable hb1 knownG1
  ok_split wP2_ok with q_sp q_di q_si q_14 q_kp q_m0 q_m1 q_bc q_ww q_rg
  refine walk_then hp wP2 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  refine mbuCall hmbu hpre hpc1 ⟨⟨hC0.zr, hC0.tl, (keeps_reg hm1 q_kp (by simp)).trans hC0.r13,
    spill_keep hpre hC0.spill (X86.Match.sameOutside_lim hm1 hwf q_ww (r := 0) rfl hnF (by decide))
      fun p hp => lim_below hpre (by decide) (by decide) hp,
    base_walk hpre hB hm1 hwf rfl q_ww (by decide) (by rw [wordsAvoid_cws]; decide) (keeps_reg hm1 q_kp (by simp))⟩,
    (hm1.regs .rsp _ q_sp).trans (eval_ptr rfl 120), (hm1.regs .rdi _ q_di).trans (eval_ptr rfl 256),
    (hm1.regs .rsi _ q_si).trans (eval_ptr rfl 544), (keeps_reg hm1 q_kp (by simp)).trans hP.rbx,
    (hm1.regs .r14 _ q_14).trans ((hl0 168 (by decide)).trans ((cst_at hB (by simp [cws])).trans (toN _))),
    bc_of hm1 hwf rfl (by rw [q_rg]; rfl) q_bc
      ((hl0 224 (by decide)).trans (by rw [hP.w224]; unfold wT; simp [hP.kind]))
      (by show st.data.regs.get64 .r15 = _; rw [hP.r15]; unfold wT; simp [hP.kind]), fun e he => ?_⟩
  rw [facP (hm1.vregs _ _ q_m0) (hm1.vregs _ _ q_m1) he, getD_ld8 0 704 672 he, getD_ld8 0 256 288 he]
  unfold kT
  simp only [hP.kind, Nat.one_ne_zero, ↓reduceIte]
  split
  · rw [hl0 _ (by omega), hl0 _ (by omega), hP.ldI0 e (by omega), hP.ldJ e (by omega)]
  · rw [hl0 _ (by omega), hl0 _ (by omega), hP.ldI1 (e - 4) (by omega), show 288 + 8 * (e - 4) = 256 + 8 * e by omega,
      hP.ldJ e he, show 4 + (e - 4) = e by omega]

end

end X86.Pilot.LeavesProd
