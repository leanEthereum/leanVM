module

public import X86.Pilot.WitPH209Q
public import X86.Code.F.Open_slot_weights

/-!
# `Witness::prove`'s head: `slot_weights` (walk `w209`, cut 209 to 219)

Walk `w209` (`slot_weights(&mut frame[8224], n_log, segments, &claim, 1, segments - 1)`), then `slot_weights` by
its contract (`oswPre`); back at 219 the output vector holds `swL` (`post209`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.EqTableSerial (El toV TblAt)
open X86.Pilot.WitPChal (G geo stackPart stack_in bd_stk bd_gone none_of_kept run_ok aG)

@[expose] public section

/-- `n - 1` as the binary computes it. -/
theorem subOne {n : Nat} (h : 1 ≤ n) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 (n - 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.ofNat_add_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show n + 18446744073709551615 = (n - 1) + 2 ^ 64 by omega,
    Nat.add_mod_right]

/-- `slot_weights`' label. -/
def oswL : Label := X86.Code.F.Open_slot_weights.sym

section
variable [XHost] [AllocModel]

omit [XHost] in
/-- `slot_weights`' frame as a callee's (`CX`): the output's 24 bytes, its window, the registry, fresh bytes. -/
theorem oswX {m : MachineData} {D : Nat} {m1 m2 : MachineData} (hq : OSW.Post D m1 m2)
    (hdi : OSW.outOf m1 = G m + BitVec.ofNat 64 8256) (hsp : rspOf m1 = G m + BitVec.ofNat 64 24) :
    SameOutside m1.dmem m2.dmem (CX m 8256 24 (stack + D + 880) m1) := by
  refine hq.2.2.2.2.2.2.2.2.1.mono fun q hx => ?_
  rcases hx with h' | h' | h' | h'
  · rw [hdi] at h'; exact .inl h'
  · unfold MallocKit.W OSW.fr at h'
    rw [hsp, ← Nat.add_assoc] at h'
    exact .inr (.inr (.inr h'))
  · exact .inr (.inr (.inl h'))
  · exact .inr (.inl h')

/-- **Cut 219 from `slot_weights`' postcondition.** -/
theorem post209 {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {D : Nat} (hD : D + 888 ≤ K)
    {m : MachineData} (hpre : Pre C R K m) {seg rl : List V} {st st1 st2 : MachineState}
    (a : H209 C R K k m seg rl st) (h : CS m 8 st st1) (hdi : OSW.outOf st1.data = G m + BitVec.ofNat 64 8256)
    (hrbx : reg st1.data .rbx = ilen m) (hrbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (hv : ∀ i, OSW.val st1.data i = swE (shapeOf m) (firstM (instOf m) seg rl) 1 ((shapeOf m).segments - 1) i)
    (hL : OSW.L st1.data = 64 * 2 ^ (shapeOf m).slotLog) (hq : OSW.Post D st1.data st2.data)
    (hpc2 : st2.pc = Host.addrOf (k + 219)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hcf2 : CallFrame st.data (PB m) (svWs m) st2.data) : H219 C R K k m seg rl st2 := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have bd := a.hk.bd
  have hS := oswX hq hdi h.sp
  obtain ⟨q0, q16, qp0, -, qF, qlv, qlvO, qT, -, qcs, qk, -⟩ := hq
  simp only [hdi, hL] at q0 q16 qp0 qF qlv qlvO qT
  have hx : CXOk K 8256 24 (stack + D + 880) := ⟨by decide, by decide, by omega⟩
  have hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q := fun q hq1 =>
    qlvO q (fun he => by
      have := qF.2.1 0 (by have := Nat.two_pow_pos (shapeOf m).slotLog; omega)
      rw [BitVec.add_zero, ← he] at this
      rw [this] at hq1
      exact absurd hq1 (by decide)) hq1
  have hsl := (shArith hpre.sh).2.2.2.2.1
  obtain ⟨cp, cw, cmu⟩ := a.kp.claim
  have e1464 : at' (at' (B m) 1440) 24 = G m + BitVec.ofNat 64 1496 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have e1488 : at' (at' (B m) 1440) 48 = G m + BitVec.ofNat 64 1520 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have eo : (G m + BitVec.ofNat 64 8256).toNat = (G m).toNat + 8256 := toNat_add_ofNat _ _ (by omega)
  obtain ⟨oM, oN, -⟩ := bd_stk hpre (by omega) bd (b := G m + BitVec.ofNat 64 8256) (n := 24)
    (by rw [eo]; omega) (by rw [eo]; omega)
  have hpos : 0 < 64 * 2 ^ (shapeOf m).slotLog * 16 := by have := Nat.two_pow_pos (shapeOf m).slotLog; omega
  refine ⟨hpc2, hkCall hK hpre a.hk h (by decide) hx (.inl (by decide)) hsp2 hS qk hlv hcf2
    ((qcs .rbp rfl).trans hrbp), hcTr hK hpre bd a.hk.sep h hx hS qk hlv a.tr,
    ⟨(hcFw hK hpre bd h hx hS (by omega) (by omega) (.inl (by omega))).trans a.kp.o544,
    (hcFw hK hpre bd h hx hS (by omega) (by omega) (.inl (by omega))).trans a.kp.t536, ?_, ?_, ?_⟩,
    (qcs .rbx rfl).trans hrbx, ?_, ?_⟩
  · show OwnV m st2.data.dmem (at' (B m) 1440) _
    have cp' : OwnV m st.data.dmem (at' (B m) 1440) _ := cp
    rw [aG] at cp' ⊢
    exact hcOwn hK hpre bd h hx hS qk hlv (by omega) (by omega) (.inl (by omega)) cp'
  · have cw' : OwnV m st.data.dmem (at' (at' (B m) 1440) 24) _ := cw
    rw [e1464] at cw' ⊢
    exact hcOwn hK hpre bd h hx hS qk hlv (by omega) (by omega) (.inl (by omega)) cw'
  · rw [← cmu]
    show esAt st2.data.dmem (at' (at' (B m) 1440) 48) 16 = esAt st.data.dmem (at' (at' (B m) 1440) 48) 16
    rw [e1488]
    refine StackOpenHead.esAt_congr fun o ho => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hcWord hK hpre bd h hx hS (by omega) (by omega) (.inl (by omega))
  · show OwnV m st2.data.dmem (at' (B m) 8224) _
    rw [aG]
    show OwnV m st2.data.dmem (G m + BitVec.ofNat 64 8256) _
    rw [Nat.mul_comm 16] at qlv qF
    refine ownOf (n := 64 * 2 ^ (shapeOf m).slotLog) q0 rfl q16 ?_ qp0 qlv qF.2.2.1 qF.1 qF.2.2.2
      (apart_fresh qF.2.1 (oM.of_kept h.k1) oN (Nat.pos_iff_ne_zero.mp hpos) (by decide))
      (fun i hi => bd_gone bd (none_of_kept h.k1 (qF.2.1 i hi))) ?_
    · have : 2 ^ (shapeOf m).slotLog ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hsl
      omega_only [this]
    · rw [tblEs qT]
      unfold swL
      exact List.map_congr_left fun i _ => by rw [hv i]
  · -- the blocks: `slot_weights`' new one, the claim's
    have kf : ∀ x, 32 ≤ x → 32 + x + 8 ≤ 8256 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x h1 h2 =>
      hcFw hK hpre bd h hx hS (by omega) (by omega) (.inl h2)
    rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
      (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
      vb_fw (kf 1440 (by decide) (by decide)) (kf 1448 (by decide) (by decide)),
      vb_fw (kf 1464 (by decide) (by decide)) (kf 1472 (by decide) (by decide))]
    have v8 : vb st2.data.dmem (ab m 8224) = (word st2.data.dmem (G m + BitVec.ofNat 64 8256 + BitVec.ofNat 64 8),
        64 * 2 ^ (shapeOf m).slotLog * 16) := by
      unfold vb ptrAt capAt ab
      rw [aG]
      show (word st2.data.dmem (G m + BitVec.ofNat 64 8256 + BitVec.ofNat 64 8),
        (word st2.data.dmem (G m + BitVec.ofNat 64 8256)).toNat * 16) = _
      have : 2 ^ (shapeOf m).slotLog ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hsl
      rw [q0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 64 * 2 ^ (shapeOf m).slotLog < 2 ^ 64 by omega_only [this])]
    rw [v8]
    have hm' : ∀ r ∈ [vb st.data.dmem (ab m 1440), vb st.data.dmem (ab m 1464)] ++ old m st.data.dmem, r.2 ≠ 0 →
        Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := by
      intro r hr
      simp only [old, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact vecAt_map cp.1
      · have cwV := cw.1
        rw [e1464] at cwV
        have e : vb st.data.dmem (ab m 1464) = (ptrAt st.data.dmem (G m + BitVec.ofNat 64 1496),
            capAt st.data.dmem (G m + BitVec.ofNat 64 1496) * 16) := by
          unfold vb ab; rw [aG]
        rw [e]
        exact vecAt_map cwV
      · exact vecAt_map a.hk.seg.1
      · exact vecAt_map a.hk.rl.1
    rw [Nat.mul_comm 16] at qF
    exact ownB_alloc hpre bd a.hk.sep a.tr.2 h.k1 a.ob hm' qF.2.1 (hcPsSame hK hpre bd a.hk.sep h hx hS)

/-- **`slot_weights`' entries and length at its call** are the model's. -/
theorem val209 {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 : MachineState} (h : CS m 8 st st1) (hsgL : seg.length = (shapeOf m).segLog)
    (hpt : OwnV m st.data.dmem (G m + BitVec.ofNat 64 1472) ((instOf m).drop 4 ++ seg))
    (hwt : OwnV m st.data.dmem (G m + BitVec.ofNat 64 1496) (firstM (instOf m) seg rl).weights)
    (hsi : reg st1.data .rsi = ilen m) (hdx : reg st1.data .rdx = BitVec.ofNat 64 (shapeOf m).segments)
    (hcx : OSW.clOf st1.data = G m + BitVec.ofNat 64 1472) (hr8 : reg st1.data .r8 = BitVec.ofNat 64 1)
    (hr9 : reg st1.data .r9 = BitVec.ofNat 64 ((shapeOf m).segments - 1)) :
    (∀ i, OSW.val st1.data i = swE (shapeOf m) (firstM (instOf m) seg rl) 1 ((shapeOf m).segments - 1) i) ∧
      OSW.L st1.data = 64 * 2 ^ (shapeOf m).slotLog := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hok := run_ok hpre
  have hsh := hpre.sh
  have hn9 := hsh.nLog
  have hseg24 : (shapeOf m).segments ≤ 24 := (shArith hsh).2.2.2.2.2
  have hnl : OSW.nLog st1.data = (shapeOf m).nLog := by
    unfold OSW.nLog; rw [hsi]; exact hok.1
  have hsg : OSW.segs st1.data = (shapeOf m).segments := by
    unfold OSW.segs; rw [hdx, BitVec.toNat_ofNat]; omega
  have hf1 : OSW.fOf st1.data = 1 := by unfold OSW.fOf; rw [hr8]; rfl
  have hc1 : OSW.cOf st1.data = (shapeOf m).segments - 1 := by
    unfold OSW.cOf; rw [hr9, BitVec.toNat_ofNat]; omega
  have hsl : OSW.slotLog st1.data = (shapeOf m).slotLog := by
    unfold OSW.slotLog Shape.slotLog; rw [hsg, log2CeilN_eq]
  have cw : ∀ x, 1472 ≤ x → x + 8 ≤ 1520 → word st1.data.dmem (G m + BitVec.ofNat 64 x) =
      word st.data.dmem (G m + BitVec.ofNat 64 x) := fun x h1 h2 => csWord hK hpre h (by omega) (by omega)
  have e8 : ∀ a b : Nat, G m + BitVec.ofNat 64 a + BitVec.ofNat 64 b = G m + BitVec.ofNat 64 (a + b) :=
    fun a b => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hptP : OSW.ptP st1.data = ptrAt st.data.dmem (G m + BitVec.ofNat 64 1472) := by
    unfold OSW.ptP ptrAt; rw [hcx, e8]; exact cw _ (by decide) (by decide)
  have hptL : OSW.ptL st1.data = lenAt st.data.dmem (G m + BitVec.ofNat 64 1472) := by
    unfold OSW.ptL lenAt; rw [hcx, e8, cw _ (by decide) (by decide)]
  have hwP : OSW.wP st1.data = ptrAt st.data.dmem (G m + BitVec.ofNat 64 1496) := by
    unfold OSW.wP ptrAt; rw [hcx, e8, e8]; exact cw _ (by decide) (by decide)
  obtain ⟨pV, pE, pF⟩ := hpt
  have pLen : lenAt st.data.dmem (G m + BitVec.ofNat 64 1472) = ((shapeOf m).nLog - 4) + (shapeOf m).segLog := by
    have := congrArg List.length pE
    simp only [vecE, esAt, List.length_map, List.length_range, List.length_append, List.length_drop,
      WitPChal.instOf_length, hok.1, hsgL] at this
    exact this
  have pCap := pV.le
  have pC0 : capAt st.data.dmem (G m + BitVec.ofNat 64 1472) ≠ 0 := by omega
  obtain ⟨wV, wE, wF⟩ := hwt
  have wLen : lenAt st.data.dmem (G m + BitVec.ofNat 64 1496) = 1600 := by
    have := congrArg List.length wE
    simp only [vecE, esAt, firstM, List.length_map, List.length_range] at this
    exact this
  have wCap := wV.le
  have wC0 : capAt st.data.dmem (G m + BitVec.ofNat 64 1496) ≠ 0 := by omega
  have hbS : ∀ q, InRange (G m + BitVec.ofNat 64 24) 8 q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq =>
    stack_in hpre (by omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hq
  refine ⟨fun i => swVal rfl hptP hptL hwP hnl hf1 hc1 pE wE (fun i hi => h.f1 _ fun hx =>
    fresh_stk hK hpre (pF pC0 i (by omega)) (hbS _ hx)) (fun i hi => h.f1 _ fun hx =>
    fresh_stk hK hpre (wF wC0 i (by omega)) (hbS _ hx)) wLen (by rw [pLen]; omega) i, ?_⟩
  unfold OSW.L; rw [hsl]

/-- **`slot_weights`' call** from its call site to cut 219. -/
theorem call209 {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {D : Nat} (hD : D + 888 ≤ K)
    (hosw : Spec (Labels.label oswL) (OSW.Pre D) (OSW.Post D)) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 : MachineState} (a : H209 C R K k m seg rl st) (h : CS m 8 st st1)
    (hdi : OSW.outOf st1.data = G m + BitVec.ofNat 64 8256) (hsi : reg st1.data .rsi = ilen m)
    (hbx : reg st1.data .rbx = ilen m) (hdx : reg st1.data .rdx = BitVec.ofNat 64 (shapeOf m).segments)
    (hcx : OSW.clOf st1.data = G m + BitVec.ofNat 64 1472) (hr8 : reg st1.data .r8 = BitVec.ofNat 64 1)
    (hr9 : reg st1.data .r9 = BitVec.ofNat 64 ((shapeOf m).segments - 1))
    (hrbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (hz : (Labels.label EqTabWalks.taskL).toBitVec.toNat < 2 ^ 32) {env : Env}
    (hpc1 : Stop.Ok env k st1 (.call oswL 219)) : Eventually stepX (H219 C R K k m seg rl) st1 := by
  have bd := a.hk.bd
  obtain ⟨cp, cw, -⟩ := a.kp.claim
  have cp' : OwnV m st.data.dmem (at' (B m) 1440) ((instOf m).drop 4 ++ seg) := cp
  rw [aG] at cp'
  have cw' : OwnV m st.data.dmem (at' (at' (B m) 1440) 24) (firstM (instOf m) seg rl).weights := cw
  rw [show at' (at' (B m) 1440) 24 = G m + BitVec.ofNat 64 1496 by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]] at cw'
  have hP := oswPre hK hD hpre bd h a.hk.sgL cp' cw' hdi hsi hdx hcx hr8 hr9 hz
  have hx : CXOk K 8256 24 (stack + D + 880) := ⟨by decide, by decide, by omega⟩
  refine CallFrame.step (hcCf hK hpre bd h) hpc1 hosw hP (X := CX m 8256 24 (stack + D + 880) st1.data)
    (fun d' hq => ⟨oswX hq hdi h.sp, hq.2.2.2.2.2.2.2.2.2⟩) (hcWs hK hpre bd h hx)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hv, hL⟩ := val209 hK hpre h a.hk.sgL cp' cw' hsi hdx hcx hr8 hr9
  exact post209 hK hD hpre a h hdi hbx hrbp hv hL hq hpc2 hsp2 hcf2


/-- **`slot_weights`** (209 to 219). -/
theorem s209 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {D : Nat}
    (hD : D + 888 ≤ K) (hosw : Spec (Labels.label oswL) (OSW.Pre D) (OSW.Post D))
    (hz : (Labels.label EqTabWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hargB : ∀ m, Pre C R K m → ∀ q, InRange (at' (rspOf m) 8) 8 q → ¬PsBlocks m q) :
    HStep C R K (H209 C R K k) (H219 C R K k) := by
  intro m hpre seg rl st a
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have pb := gm.pb
  have bd := a.hk.bd
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  obtain ⟨pM, pN⟩ := pbMap hpre hK (hargB m hpre) bd
  have e40 : (PB m + BitVec.ofNat 64 40).toNat = (PB m).toNat + 40 := toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(G m, 87936), (PB m + BitVec.ofNat 64 40, 24)] (fun _ => 0)
    (Host.addrOf (k + 219)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩, ⟨pM, pN⟩] [hg, h0, h8, a1, a2, pb, e40]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hrbp : st.data.regs.get64 .rbp = PB m + BitVec.ofNat 64 40 := a.hk.rbp
  have hm : Match E S209 st.data := by
    match_with using [S209] [hrsp, hrbp] [hg, h0, h8, a1, a2, hga, pb, e40]
  have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM ho
  walk_keep hp w209 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w209_ok with kp bx cx dx si di sp r8 r9 l24 ww rg
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 8) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 32) rfl (gN.mono (by decide))
      (by decide)
  have h : CS m 8 st st1 :=
    ⟨(reg_of hm1 sp).trans (eval_ptr rfl 24), hm1.kept hwf, hf1, hm1.df, by decide, by decide⟩
  have hsh := hpre.sh
  have s1 : 1 ≤ (shapeOf m).segments := (shArith hsh).1
  have hseg24 : (shapeOf m).segments ≤ 24 := (shArith hsh).2.2.2.2.2
  have hok := run_ok hpre
  -- the registers
  have hilen : E.load 1 16 8 = ilen m := by
    rw [load_eq (r := 1) rfl pM (by decide)]; exact ilenAt hpre hK (hargB m hpre) bd
  have hsi : reg st1.data .rsi = ilen m := (reg_of hm1 si).trans hilen
  have hbx : reg st1.data .rbx = ilen m := (reg_of hm1 bx).trans hilen
  have hdi : OSW.outOf st1.data = G m + BitVec.ofNat 64 8256 := (reg_of hm1 di).trans (eval_ptr rfl 8256)
  have hcx : OSW.clOf st1.data = G m + BitVec.ofNat 64 1472 := (reg_of hm1 cx).trans (eval_ptr rfl 1472)
  have h168 : E.load 0 168 8 = BitVec.ofNat 64 (shapeOf m).segments := by
    rw [hld 168 (by decide)]
    have := a.hk.args.seg
    unfold fw at this
    rw [aG] at this
    rw [this]
    unfold shapeOf
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 (shapeOf m).segments := (reg_of hm1 dx).trans h168
  have hr8 : reg st1.data .r8 = BitVec.ofNat 64 1 := reg_of hm1 r8
  have hr9 : reg st1.data .r9 = BitVec.ofNat 64 ((shapeOf m).segments - 1) := by
    refine (reg_of hm1 r9).trans ?_
    show BinOp.apply .add .W64 (E.load 0 168 8) (BitVec.ofNat 64 18446744073709551615) = _
    rw [h168]
    exact subOne s1
  -- the claim
  exact call209 hK hD hosw hpre a h hdi hsi hbx hdx hcx hr8 hr9 (reg_all hm1 kp (by simp)) hz hpc1

end

end

end X86.Pilot.WitPHead
