module

public import X86.Pilot.WitPH333M

/-!
# `Witness::prove`'s head: `dot` (walk `w333`, the call, cut 333 to 336)

Walk `w333` passes the word weights (frame 128, 424); `dot(words, weights)` by its contract (`dotPre`), its frame
`CX m 32 0 944`; `q328Call`: `Q328` through the call; cut 336 with `dot`'s value (`dotV`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept run_ok stkR
  cmOf_length)

@[expose] public section

/-- `dot`'s label. -/
def dotL : Label := X86.Code.F.Field_dot.sym

section
variable [XHost] [AllocModel]

/-- **`Q328` through a walk to a call site and a call** with no slot and `w` bytes of stack. -/
theorem q328Call {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 st2 : MachineState} (a : Q328 C R K m seg rl st) (h : CS m 8 st st1) {w : Nat}
    (hx : CXOk K 32 0 w) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m 32 0 w st1.data)) (hk : Kept st1.data.dmem st2.data.dmem)
    (hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q)
    (hcf2 : CallFrame st.data (PB m) (svWs m) st2.data)
    (hr : ∀ r ∈ [Reg64.rbx, .rbp, .r15], st2.data.regs.get64 r = st.data.regs.get64 r) : Q328 C R K m seg rl st2 := by
  have bd := a.hk.bd
  have kf : ∀ x, 32 ≤ x → 32 + x + 8 ≤ 87936 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x h1 h2 =>
    hcFw hK hpre bd h hx hf (by omega) h2 (.inr (by omega))
  have own : ∀ v xs, 64 ≤ v → v + 24 ≤ 87936 → OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs →
      OwnV m st2.data.dmem (G m + BitVec.ofNat 64 v) xs := fun v xs h1 h2 hO =>
    hcOwn hK hpre bd h hx hf hk hlv (by omega) h2 (.inr (by omega)) hO
  obtain ⟨cp, cw, cmu⟩ := a.kp.kp.claim
  have cp' : OwnV m st.data.dmem (at' (B m) 1440) _ := cp
  have cw' : OwnV m st.data.dmem (at' (at' (B m) 1440) 24) _ := cw
  have e1464 : at' (at' (B m) 1440) 24 = G m + BitVec.ofNat 64 1496 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have e1488 : at' (at' (B m) 1440) 48 = G m + BitVec.ofNat 64 1520 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [aG] at cp'
  rw [e1464] at cw'
  have wws := a.kp.wws
  have k416 := kf 416 (by decide) (by decide)
  have k424 := kf 424 (by decide) (by decide)
  have k128 := kf 128 (by decide) (by decide)
  refine ⟨hkCall hK hpre a.hk h (by decide) hx (.inr ⟨rfl, rfl⟩) hsp2 hf hk hlv hcf2 (hr .rbp (by simp)),
    hcTr hK hpre bd a.hk.sep h hx hf hk hlv a.tr,
    ⟨⟨(kf 544 (by decide) (by decide)).trans a.kp.kp.o544, (kf 536 (by decide) (by decide)).trans a.kp.kp.t536,
      ?_, ?_, ?_⟩, ?_, (kf 120 (by decide) (by decide)).trans a.kp.n120, (hr .rbx (by simp)).trans a.kp.rbx⟩, ?_,
    (hr .r15 (by simp)).trans a.r15, ?_⟩
  · show OwnV m st2.data.dmem (at' (B m) 1440) _
    rw [aG]; exact own _ _ (by decide) (by decide) cp'
  · show OwnV m st2.data.dmem (at' (at' (B m) 1440) 24) _
    rw [e1464]; exact own _ _ (by decide) (by decide) cw'
  · rw [← cmu]
    show esAt st2.data.dmem (at' (at' (B m) 1440) 48) 16 = esAt st.data.dmem (at' (at' (B m) 1440) 48) 16
    rw [e1488]
    refine StackOpenHead.esAt_congr fun x hx' => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hcWord hK hpre bd h hx hf (by omega) (by omega) (.inr (by omega))
  · rw [k416, k128, k424]
    refine ownS_keep wws (fun i hi => ?_) fun h0' => ?_
    · have hc0 : (fw m st.data.dmem 416).toNat ≠ 0 := by omega
      obtain ⟨-, -, wM, wN, wG⟩ := wws.1.own hc0
      exact hcFresh hK hpre h hx hf (h.k1 _ (wM i hi)) (wws.2 hc0 i hi) (not_inRange_of_apart wG wN base_nw hi)
    · obtain ⟨-, -, wM, -, -⟩ := wws.1.own h0'
      have hp0 := wM 0 (by omega)
      rw [BitVec.add_zero] at hp0
      rw [hlv _ (h.k1 _ hp0), hcWalkLive hK hpre h]
  · show OwnV m st2.data.dmem (at' (B m) 8224) _
    have wd : OwnV m st.data.dmem (at' (B m) 8224) _ := a.words
    rw [aG] at wd ⊢
    exact own _ _ (by decide) (by decide) wd
  · unfold ob328
    rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
      (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
      vb_fw (kf 8224 (by decide) (by decide)) (kf 8232 (by decide) (by decide)),
      vb_fw (kf 1440 (by decide) (by decide)) (kf 1448 (by decide) (by decide)),
      vb_fw (kf 1464 (by decide) (by decide)) (kf 1472 (by decide) (by decide)), k128, k416]
    exact a.ob.keep (hcPsSame hK hpre bd a.hk.sep h hx hf)

/-- The words' and the word weights' lengths are `2 ^ slot_log`, their headers as the frame holds them. -/
theorem lens333 {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) {seg rl : List V}
    {st : MachineState} (a : Q328 C R K m seg rl st) :
    lenAt st.data.dmem (ab m 8224) = cn m ∧ (fw m st.data.dmem 424).toNat = cn m ∧
      ptrAt st.data.dmem (ab m 8224) = fw m st.data.dmem 8232 ∧
      lenAt st.data.dmem (ab m 8224) = (fw m st.data.dmem 8240).toNat := by
  have hok := run_ok hpre
  have hl : (eqSumsM (shapeOf m) (cmOf m) (instOf m)).length = cn m := by
    simp only [eqSumsM, List.length_map, List.length_range]
    rw [cmOf_length, hok.2]; unfold Shape.stackLog cn
    rw [Nat.pow_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congrArg List.length a.words.2.1
    simp only [vecE, esAt, List.length_map, List.length_range] at this
    rw [this, hl]
  · have := congrArg List.length a.kp.wws.1.els
    simp only [esAt, List.length_map, List.length_range] at this
    rw [this]; exact wwL_length m seg rl
  · unfold ptrAt fw ab; rw [at_8]
  · unfold lenAt fw ab at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **`dot`'s precondition** at its call. -/
theorem dotPre {C : Callees} {R : Rep C} {K k : Nat} (hK : 960 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 : MachineState} (a : M333 C R K k m seg rl st) (h : CS m 8 st st1)
    (hdi : FieldDot.aP st1.data = fw m st.data.dmem 8232) (hsi : FieldDot.nOf st1.data = cn m)
    (hdx : FieldDot.bP st1.data = fw m st.data.dmem 128) (hcx : FieldDot.mOf st1.data = cn m) :
    FieldDot.Pre st1.data := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have q := a.q
  have bd := q.hk.bd
  have hcp := cn_pos m
  obtain ⟨hl, h424, hptr, -⟩ := lens333 hpre q
  have g1 : 944 ≤ (G m).toNat + 24 := by omega_only [hg, a1, a2, h0, hK]
  have g2 : (rspOf m).toNat - (stack + 87976 + K) ≤ (G m).toNat + 24 - 944 := by omega_only [hg, a1, a2, h0, hK]
  have g3 : (G m).toNat + 32 ≤ (rspOf m).toNat + 8 := by omega_only [hg, a1, a2]
  have g4 : (G m).toNat + 24 + 8 ≤ 2 ^ 64 := by omega_only [hg, a1, a2, h8]
  have hr1 : (rspOf st1.data).toNat = (G m).toNat + 24 := by rw [h.sp, toNat_add_ofNat _ _ (by omega_only [g4])]
  have hT : (FieldDot.T st1.data).toNat = (G m).toNat + 24 - 944 := by
    unfold FieldDot.T; rw [toNat_below (by omega_only [hr1, g1]), hr1]
  obtain ⟨tM, tN, -⟩ := bd_stk hpre (by omega_only [hK]) bd (b := FieldDot.T st1.data) (n := 952)
    (by rw [hT]; omega_only [g2]) (by rw [hT]; omega_only [g1, g3])
  -- the words' block
  obtain ⟨wV, -, wF⟩ := q.words
  have wc0 : capAt st.data.dmem (ab m 8224) ≠ 0 := by have := wV.le; omega
  obtain ⟨-, -, aM, aN, -, -⟩ := wV.own wc0
  rw [hptr] at aM aN
  have wle := wV.le
  rw [hl] at wle
  -- the word weights' block
  have wws := q.kp.wws
  have bc0 : (fw m st.data.dmem 416).toNat ≠ 0 := by have := wws.1.le; omega
  obtain ⟨-, -, bM, bN, -⟩ := wws.1.own bc0
  have ble := wws.1.le
  rw [h424] at ble
  have sub : ∀ {b : BitVec 64} {n : Nat}, Apart b n (Stack K m).1 (Stack K m).2 → Apart b n (FieldDot.T st1.data) 952 :=
    fun hA => subApart (by omega_only [hK]) hpre hA (by rw [hT]; omega_only [g2]) (by rw [hT]; omega_only [g1, g3])
  have fA : ∀ {p : BitVec 64} {N : Nat}, 0 < N → (∀ i < N, m.dmem.get? (p + BitVec.ofNat 64 i) = none ∨
      PsBlocks m (p + BitVec.ofNat 64 i)) → Apart p N (FieldDot.T st1.data) 952 := fun hN hF =>
    freshApart (by omega_only [hK]) hpre hN (by decide) hF (by rw [hT]; omega_only [g2])
      (by rw [hT]; omega_only [g1, g3])
  have hbS : ∀ q, InRange (G m + BitVec.ofNat 64 24) 8 q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq =>
    stack_in hpre (by omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hq
  obtain ⟨tbM, w0, w1⟩ := tbAt (by omega) hpre bd h.f1 hbS (t := FieldMul.tableAddr) (by simp)
  obtain ⟨⟨-, tbN, tbS, -, -, -⟩, tbA, -, -, -⟩ := hpre.tb FieldMul.tableAddr (by simp)
  -- the two blocks apart
  have hAB : Apart (ptrAt st.data.dmem (ab m 8224)) (capAt st.data.dmem (ab m 8224) * 16) (fw m st.data.dmem 128)
      ((fw m st.data.dmem 416).toNat * 16) :=
    (List.pairwise_cons.mp q.ob.sep).1 (fw m st.data.dmem 128, (fw m st.data.dmem 416).toNat * 16) (by simp)
      (by simp only [vb]; omega) (by simp only; omega)
  rw [hptr] at hAB
  refine ⟨by rw [hr1]; omega_only [g1], tM.of_kept h.k1, tN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => by rw [hsi, hcx],
    tbM, tbN, tbA, sub tbS⟩
  · rw [hdi, hsi]; exact fun i hi => h.k1 _ (aM i (by omega))
  · rw [hdi, hsi]; exact aN.mono (by omega)
  · rw [hdx, hcx]; exact fun i hi => h.k1 _ (bM i (by omega))
  · rw [hdx, hcx]; exact bN.mono (by omega)
  · rw [hdi, hsi]
    refine fA (by omega) fun i hi => ?_
    have := wF wc0 i (by omega)
    rwa [hptr] at this
  · rw [hdx, hcx]
    exact fA (by omega) fun i hi => wws.2 bc0 i (by omega)
  · rw [hdi, hsi, hdx, hcx]
    unfold Apart at hAB ⊢
    omega

end

end

end X86.Pilot.WitPHead
