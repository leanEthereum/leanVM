module

public import X86.Pilot.NodeAggStepDa
import all X86.Pilot.NodeAggWalks
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: `DaOk`

Walk `w81` at child `i`, its three leaves: the root found (to `after_call`), the next child (to 81), the last child
without a root (to `after_call`).
-/

namespace X86.Pilot.NodeAggStepDa

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- A byte of child `i` at a cut is the entry's. -/
theorem child_get (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {i : Nat} (hi : i < nCh m) {o : Nat}
    (ho : o < 160) : st.data.dmem.get? (chA m i + BitVec.ofNat 64 o) = m.dmem.get? (chA m i + BitVec.ofNat 64 o) := by
  have h := ro_same hpre hB (r := (chP m, 160 * nCh m)) (by simp [roL]) (i := 160 * i + o) (by dsimp only; omega)
  dsimp only at h
  rwa [chA, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [XHost] [AllocModel] in
/-- Child `i`'s root, as its bytes from 49. -/
theorem da_some {i : Nat} (ht : (m.dmem.get? (chA m i + 48#64)).getD 0 = 1) :
    (childOf m i).da =
      some ((List.range 32).map fun j => (m.dmem.get? (chA m i + BitVec.ofNat 64 (49 + j))).getD 0) := by
  show daAt m.dmem (chA m i + 48#64) = _
  unfold daAt bytesAt
  rw [ite_eq_left ht]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc]

omit [XHost] [AllocModel] in
theorem da_none {i : Nat} (ht : (m.dmem.get? (chA m i + 48#64)).getD 0 = 0) : (childOf m i).da = none := by
  show daAt m.dmem (chA m i + 48#64) = none
  unfold daAt
  rw [ite_eq_right (by rw [ht]; decide)]

/-- **The root's search** (81 to 81, or to 141). -/
theorem daOk : DaOk F k K Kc D := by
  intro hp hc m hpre i st hA
  obtain ⟨-, hi, hnone, L⟩ := hA.inv
  rw [nC_eq] at hi
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hn16 := nch_le hpre
  have hR := r0_map hpre hA.bd.ko
  have hC := ro_kept hpre hA.bd (r := (chP m, 160 * nCh m)) (by simp [roL])
  have hCn := (hpre.roMap (chP m, 160 * nCh m) (by simp [roL])).2
  obtain ⟨ca1, ca2, ca3⟩ := ro_ap hpre (r := (chP m, 160 * nCh m)) (by simp [roL]) (by dsimp only; omega)
  dsimp only at hC hCn ca1 ca2 ca3
  have hal := hpre.al
  unfold Apart at ca1 ca2 ca3
  unfold NoWrap at hCn
  have hci : (chA m i).toNat = (chP m).toNat + 160 * i := by
    unfold chA; exact toNat_add_ofNat _ _ (by omega)
  have hCi := part_ok hC (by unfold NoWrap; omega) (Kept.refl _) (b := chA m i) (n := 81) (by omega) (by omega)
  let E := Env.ofMachine st.data [(R0 m, 1424), (chA m i, 81)] (fun _ => 0) (Host.addrOf (k + 127)).toBitVec
  have hwf : E.WF := by env_with [hR, hCi] [h1, h2, h3, hw, hr, h8, ca2, ca3, hCn, hci, hi]
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hA.bd.rsp.trans (r0_g m).symm
  have hdxE : E.regs .rdx = chP m := L.rdx
  have haxE : E.regs .rax = BitVec.ofNat 64 (160 * i) := L.rax
  have h12E : E.regs .r12 = BitVec.ofNat 64 i := L.r12
  have hm : Match E S81 st.data := by
    match_with using [S81] [hrsp, hdxE, haxE, h12E, alias160 i (by omega), chA] [hr, hal, h1, h2]
  -- The tag's byte.
  have hTm : (E.load 1 48 1).toNat = ((m.dmem.get? (chA m i + 48#64)).getD 0).toNat := by
    rw [load_eqN (r := 1) rfl hCi.1 (by decide), byte1 (hCi.1.shift (by decide))]
    rw [show chA m i + BitVec.ofNat 64 48 = chA m i + 48#64 from rfl, child_get hpre hA.bd hi (o := 48) (by decide)]
  have htg := hpre.tags i hi
  have hT : E.load 1 48 1 = BitVec.ofNat 64 ((m.dmem.get? (chA m i + 48#64)).getD 0).toNat := by
    apply BitVec.eq_of_toNat_eq; rw [hTm, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm
  have hT8 := eq8 _ (UInt8.toNat_lt ((m.dmem.get? (chA m i + 48#64)).getD 0))
  ok_split w81_ok with k0 bx0 si0 di0 sp0 r140 ret0 c1 c2 c3 c4 ww0 rg0 k1 ax1 r121 sp1 mem1 rg1 k2 bx2 si2 di2 sp2
    r122 r142 ret2 l208 ww2 rg2
  have hlt : nCh m < 17 := Nat.lt_succ_of_le hn16
  have hrc : E.regs .r8 = BitVec.ofNat 64 (nCh m) := L.r8.trans (rcx_eq m)
  walk_open hp w81 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- the root found
    have ht0 : ((m.dmem.get? (chA m i + 48#64)).getD 0).toNat ≠ 0 := by
      have h := hc1
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, hT, hT8, and_true] at h
      simpa using h
    have ht1 : (m.dmem.get? (chA m i + 48#64)).getD 0 = 1 := by
      apply UInt8.toNat_inj.mp; have := UInt8.le_iff_toNat_le.mp htg; simp only [UInt8.toNat_one] at this ⊢; omega
    have hpick : daPick m = i := daPick_eq hi hnone (by rw [da_some ht1]; rfl)
    have hroot : daRoot m = (childOf m i).da := by
      unfold daRoot; rw [hpick]; simp [inOf, hi]
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem
        (InLim m [(0, 24, 32), (0, 39, 40), (0, 184, 191), (0, 208, 216), (0, 600, 624)]) :=
      frR hm1 hwf ww0 (r := 0) rfl (by decide)
    have hcp : ∀ {o s n : Nat}, copyOk w81.S0.mem 0 o 1 s n = true → ∀ j < n, o + n ≤ 1424 → s + n ≤ 81 →
        st1.data.dmem.get? (R0 m + BitVec.ofNat 64 (o + j)) =
          some ((m.dmem.get? (chA m i + BitVec.ofNat 64 (s + j))).getD 0) := fun hc j hj ho hs => by
      rw [hm1.copy hc (bd := R0 m) (szd := 1424) rfl ho (bs := chA m i) (szs := 81) rfl hj]
      show some ((st.data.dmem.get? _).getD 0) = _
      rw [child_get hpre hA.bd hi (by omega)]
    have hda : daFr m st1.data.dmem = daRoot m := by
      rw [hroot, da_some ht1]
      unfold daFr
      have h176 : (st1.data.dmem.get? (fa m 176)).getD 0 = 1 := by
        rw [← r0_fa m 176, hcp c4 0 (by decide) (by decide) (by decide)]
        exact ht1
      rw [h176, ite_eq_right (by decide), ite_eq_left (by decide)]
      congr 1
      refine List.map_congr_left fun j hj => ?_
      rw [List.mem_range] at hj
      unfold rootOff
      by_cases h7 : j < 7
      · rw [ite_eq_left h7, ← r0_fa, show 152 + j + 32 = 184 + j by omega, hcp c1 j h7 (by decide) (by decide)]
        rfl
      · rw [ite_eq_right h7]
        by_cases h31 : j < 31
        · rw [ite_eq_left h31, ← r0_fa, show 561 + j + 32 = 600 + (j - 7) by omega,
            hcp c2 (j - 7) (by omega) (by decide) (by decide), show 56 + (j - 7) = 49 + j by omega]
          rfl
        · rw [ite_eq_right h31, ← r0_fa, show (7 : Nat) + 32 = 39 + 0 from rfl, hcp c3 0 (by decide) (by decide)
            (by decide), show j = 31 by omega]
          rfl
    have hws : WordsAt st1.data.dmem (G m) ((48, rsH m) :: (80, outOf m) :: ws66 m) :=
      ws_lim hpre L.ws hf1 (by simp [ws66])
    refine Eventually.mono (after_call hp hc hpre hA.bd hpc1 hf1 (by decide) hk1 hm1.df
      ((reg_of hm1 sp0).trans (eval_ptr rfl 24)) ?_ (reg_of hm1 si0) ((reg_of hm1 bx0).trans L.r8) ?_
      ((reg_all hm1 k0 (q := .r12) (by simp)).trans (by rw [hpick]; exact L.r12))
      ((reg_all hm1 k0 (q := .r15) (by simp)).trans L.r15) hws hda (by omega)) fun _ h => .inr h
    · rw [reg_of hm1 di0]
      show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (E.regs .r8) (BitVec.ofNat 64 4))
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (E.regs .r8) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 2)) = _
      rw [hrc, shl48 _ hlt]
    · rw [reg_of hm1 r140]
      show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (E.regs .r8) (BitVec.ofNat 64 4))
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (E.regs .r8) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 2)) = _
      rw [hrc, shl48 _ hlt]
  · -- no root, a next child
    have ht0 : (m.dmem.get? (chA m i + 48#64)).getD 0 = 0 := by
      have h := hc1
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, hT, hT8, and_true] at h
      apply UInt8.toNat_inj.mp
      simpa using h.2
    have hcx : E.regs .rcx = BitVec.ofNat 64 (160 * nCh m) := L.rcx
    have hnx : i + 1 < nCh m := by
      have h := hc1.1
      simp only [SBool.eval, Sym.eval, hcx, haxE, addN, eqN, BitVec.toNat_ofNat, Bool.not_eq_true',
        decide_eq_false_iff_not] at h
      have h' : ¬160 * nCh m = 160 + 160 * i := fun e => h (by rw [e])
      omega_only [h', hi]
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m []) := frR hm1 hwf w81_s1 (r := 0) rfl (by decide)
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp1).trans ((eval_ptr rfl 32).trans (r0_g m))
    refine .done _ (.inl ⟨hpc1, body_r0 hpre hA.bd hf1 (by decide) hk1 hm1.df hsp1, pts_all hpre,
      by rw [nC_eq]; exact hnx, fun j hj => ?_, ?_⟩)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hnone j hj
      · exact da_none ht0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ws_lim hpre L.ws hf1 (by simp [ws66])⟩
    · rw [reg_of hm1 ax1]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 160) (E.regs .rax) = _
      rw [haxE, addN, show 160 + 160 * i = 160 * (i + 1) by omega]
    · rw [reg_of hm1 r121]
      show BinOp.apply .add .W64 (E.regs .r12) (BitVec.ofNat 64 1) = _
      rw [h12E, addN]
    · rw [reg_all hm1 k1 (q := .rcx) (by simp)]; exact L.rcx
    · rw [reg_all hm1 k1 (q := .rdx) (by simp)]; exact L.rdx
    · rw [reg_all hm1 k1 (q := .r8) (by simp)]; exact L.r8
    · rw [reg_all hm1 k1 (q := .r15) (by simp)]; exact L.r15
  · -- no root, the last child
    have ht0 : (m.dmem.get? (chA m i + 48#64)).getD 0 = 0 := by
      have h := hc1
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, hT, hT8, and_true] at h
      apply UInt8.toNat_inj.mp
      simpa using h.2
    have hcx : E.regs .rcx = BitVec.ofNat 64 (160 * nCh m) := L.rcx
    have hlast : i + 1 = nCh m := by
      have h := hc1.1
      simp only [SBool.eval, Sym.eval, hcx, haxE, addN, eqN, BitVec.toNat_ofNat, Bool.not_eq_false',
        decide_eq_true_eq] at h
      have h' : 160 * nCh m = 160 + 160 * i :=
        (Nat.mod_eq_of_lt (by omega_only [hn16] : 160 * nCh m < 2 ^ 64)).symm.trans
          (h.trans (Nat.mod_eq_of_lt (by omega_only [hi, hn16] : 160 + 160 * i < 2 ^ 64)))
      omega_only [h', hi]
    have hall : ∀ j < nCh m, (childOf m j).da = none := fun j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hlast ▸ hj) with hj | rfl
      · exact hnone j hj
      · exact da_none ht0
    obtain ⟨hpick, hroot⟩ := daPick_none hall
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 24, 32), (0, 208, 216)]) :=
      frR hm1 hwf ww2 (r := 0) rfl (by decide)
    have hda : daFr m st1.data.dmem = daRoot m := by
      rw [hroot]
      unfold daFr
      have hM : Mapped st1.data.dmem (fa m 176) 8 := by
        rw [show fa m 176 = R0 m + BitVec.ofNat 64 208 from (r0_fa m 176).symm]
        exact (hR.1.of_kept hk1).shift (by decide)
      have hb := get?_of_word hM (i := 0) (by decide)
      rw [BitVec.add_zero] at hb
      rw [hb, show fa m 176 = R0 m + BitVec.ofNat 64 208 from (r0_fa m 176).symm,
        hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg2]; rfl) rfl (by decide), l208]
      rw [ite_eq_left (by show (some (byteOf (BitVec.ofNat 64 0) 0)).getD 0 = 0; decide)]
    refine Eventually.mono (after_call hp hc hpre hA.bd hpc1 hf1 (by decide) hk1 hm1.df
      ((reg_of hm1 sp2).trans (eval_ptr rfl 24)) ?_ (reg_of hm1 si2) ((reg_of hm1 bx2).trans L.r8) ?_
      ((reg_of hm1 r122).trans (by rw [hpick]; exact hrc))
      ((reg_all hm1 k2 (q := .r15) (by simp)).trans L.r15) (ws_lim hpre L.ws hf1 (by simp [ws66])) hda
      (by omega)) fun _ h => .inr h
    · rw [reg_of hm1 di2]
      show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (E.regs .r8) (BitVec.ofNat 64 4))
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (E.regs .r8) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 2)) = _
      rw [hrc, shl48 _ hlt]
    · rw [reg_of hm1 r142]
      show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (E.regs .r8) (BitVec.ofNat 64 4))
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (E.regs .r8) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 2)) = _
      rw [hrc, shl48 _ hlt]

end

end X86.Pilot.NodeAggStepDa
