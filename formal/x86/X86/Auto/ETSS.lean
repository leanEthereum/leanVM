module

public import X86.Auto.ETSO
public meta import X86.Auto.ETSWalks
public meta import X86.Sym

/-!
# `Multilinear_eq_table_serial_5b3c2f89`: the turn's call

`eq[t]` carved, `mul(eq[t], r_i)`; back with the product (`InvK`).
-/

namespace X86.Auto.ETS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Multilinear_eq_table_serial_5b3c2f89 X86.Pilot
open X86.Pilot.MallocKit (Stk)
open X86.Pilot.EqTableSerial (outOf rP nOf rV lenOf szOf blk eqT midT TblAt El mulEl kS_val shlB shrB pow_lt)
open X86.Model (pair)

@[expose] public section

/-- `mul` writes nothing. -/
theorem mulS [XHostV] (hmul : Spec (Labels.label X86.Code.F.X86_mul_b93ad682.sym) FieldMul.Pre FieldMul.Post) :
    StackSpec X86.Code.F.X86_mul_b93ad682.sym FieldMul.Pre FieldMul.Post 0 :=
  ⟨hmul, fun _ _ h => ⟨fun _ _ => by rw [h.2.2.1], h.2.2.2⟩⟩

/-- `lanes::mul` of two elements, its words: `mulEl`'s. -/
theorem prodEq (a b : El) :
    (X86.Model.mulF128 EqTableSerial.gSpill (pair a.2 a.1) (pair b.2 b.1)).extractLsb' 0 64 = (mulEl a b).1 ∧
    (X86.Model.mulF128 EqTableSerial.gSpill (pair a.2 a.1) (pair b.2 b.1)).extractLsb' 64 64 = (mulEl a b).2 := by
  have e := EqTableSerial.mulF128_toV _ EqTableSerial.gSpill_ok a b
  simp only [EqTableSerial.toV] at e
  rw [e]
  exact ⟨BitVec.extractLsb'_append64_lo _ _, BitVec.extractLsb'_append64_hi _ _⟩

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The frame and `mul`'s table, at the entry. -/
theorem frameT (hpre : PreH m) : Mapped m.dmem (rspOf m - BitVec.ofNat 64 96) 104 ∧
    NoWrap (rspOf m - BitVec.ofNat 64 96) 104 ∧ Apart FieldMul.tableAddr 16 (rspOf m - BitVec.ofNat 64 96) 104 := by
  have hsp := hpre.stk.sp
  have hwn := hpre.stk.wNw
  have hW : (MallocKit.W 96 m).toNat = (rspOf m).toNat - (stack + 96) := toNat_below (by omega)
  have hf : (rspOf m - BitVec.ofNat 64 96).toNat = (rspOf m).toNat - 96 := toNat_below (by omega)
  have htw := hpre.tW
  unfold NoWrap at hwn
  unfold Apart at htw
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega, by unfold Apart; omega⟩
  rw [addr_eq (b := MallocKit.W 96 m) (j := stack + i) (by omega) (by omega)]
  exact hpre.stk.wMap _ (by omega)

/-- **`mul`'s table `G_SPILL`** at a cut after `calloc`: nothing the function or its callees write reaches it. -/
theorem tabKeep (hpre : PreH m) {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k m 96 (O0 m) A P g st)
    (hH : A.H k g st.data = [(rP m, 16 * nOf m), (g 23, szOf m)]) (hd : A.dirty = [(0, 0, 96), (1, 0, 24)])
    (hr0 : A.rs[0]? = some (17, 104)) (hr1 : (A.regions g)[1]? = some (outOf m, 24)) (hB : Blk m g st.data) :
    word128 st.data.dmem FieldMul.tableAddr = EqTableSerial.gSpill := by
  obtain ⟨fM, fN, fT⟩ := frameT hpre
  have htn := hpre.tNw
  have hto := hpre.tO
  have htg := hpre.tG
  have htw := hpre.tW
  have hsp := hpre.stk.sp
  have hW : (MallocKit.W 96 m).toNat = (rspOf m).toNat - (stack + 96) := toNat_below (by omega)
  have hf : (rspOf m - BitVec.ofNat 64 96).toNat = (rspOf m).toNat - 96 := toNat_below (by omega)
  have hwb : (winBase m 96 0).toNat = (rspOf m).toNat - (stack + 96) := toNat_below (by omega)
  have g17 : g 17 = rspOf m - BitVec.ofNat 64 96 := Fixed.base_eq hA.fixed
  unfold NoWrap at fN htn
  unfold Apart at fT hto htg htw
  have hb0 : (A.regions g)[0]? = some (g 17, 104) := by rw [Cut.regions_get, hr0]; rfl
  have keep : ∀ i < 16, st.data.dmem.get? (FieldMul.tableAddr + BitVec.ofNat 64 i) =
      m.dmem.get? (FieldMul.tableAddr + BitVec.ofNat 64 i) := fun i hi => by
    have ea : (FieldMul.tableAddr + BitVec.ofNat 64 i).toNat = FieldMul.tableAddr.toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    by_cases hr : InRange (rP m) (16 * nOf m) (FieldMul.tableAddr + BitVec.ofNat 64 i)
    · exact hB.2.2.2.2.2 _ (List.mem_singleton_self _) _ hr
    refine hA.frame _ fun h => ?_
    rcases h with ⟨q, hq, b, n, hbq, h1, h2⟩ | ⟨o, ho, h⟩ | ⟨o, ho, h⟩
    · rw [hd] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · have hb' : (A.regions g)[0]? = some (b, n) := hbq
        rw [hb0] at hb'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        rw [g17, hf] at h1 h2
        simp only at h1 h2
        omega
      · have hb' : (A.regions g)[1]? = some (b, n) := hbq
        rw [hr1] at hb'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        simp only at h1 h2
        omega
    · simp only [O0, allocO, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · rw [inRange_iff (by rw [hwb]; omega), hwb, ea] at h
        omega
      · have := base_nw (self := ‹AllocModel›)
        unfold NoWrap at this
        rw [inRange_iff this, ea] at h
        omega
    · rw [hH] at ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact hr h
      · have hs := sep_fresh (y := FieldMul.tableAddr) (m := 16) hpre.tMap hB.2.2.2.1.2.1
        have hqn := hB.2.2.2.1.1
        unfold SepH Apart at hs
        unfold NoWrap at hqn
        rw [inRange_iff hqn, ea] at h
        unfold szOf at *
        omega
  have w0 : word st.data.dmem FieldMul.tableAddr = word m.dmem FieldMul.tableAddr :=
    word_congr fun i hi => keep i (by omega)
  have w8 : word st.data.dmem (FieldMul.tableAddr + BitVec.ofNat 64 8) =
      word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 8) := word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keep _ (by omega)
  unfold word128 EqTableSerial.gSpill
  rw [w0, w8, hpre.t0, hpre.t1]

omit [XHostV] in
theorem InvI.congr {g g' : Nat → BitVec 64} {d : MachineData}
    (h : [18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 37, 38].map g' =
      [18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 37, 38].map g) (hA : InvI m g d) : InvI m g' d := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  obtain ⟨e18, e19, e20, e21, e22, e23, e25, e27, e28, e29, e31, e37, e38⟩ := h
  unfold InvI Lp Blk Nm Hdr iN tN at *
  rw [e18, e19, e20, e21, e22, e23, e25, e27, e28, e29, e31, e37, e38]
  exact hA

omit [XHostV] [AllocModel] in
theorem addr16 (q t : BitVec 64) (_ht : 16 * t.toNat < 2 ^ 64) :
    q + BitVec.ofNat 64 8 + (BitVec.ofNat 64 18446744073709551608 + t * BitVec.ofNat 64 16) =
      q + BitVec.ofNat 64 (16 * t.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- **The turn's call**: `eq[t]` carved, `mul(eq[t], r_i)`; back with the product. -/
theorem sStep (hp : Placed code k) (hpre : PreH m)
    (hmul : Spec (Labels.label X86.Code.F.X86_mul_b93ad682.sym) FieldMul.Pre FieldMul.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hI : At2H k m 96 (O0 m) cI (InvI m) g st) :
    Eventually (stepX) (fun st' => ∃ g', At2H k m 96 (O0 m) cK (InvK m) g' st' ∧ iN g' = iN g ∧ tN g' = tN g)
      st := by
  obtain ⟨hL, hi, ht, -, -, -, -⟩ := id hI.p
  have hH := heapAt (k := k) hpre (c := cI) rfl hL.1.1 st.data
  have hn := hpre.n58
  have hl := lenLt hpre
  have hpi : 2 ^ iN g ≤ lenOf m := Nat.pow_le_pow_right (by decide) (by omega)
  have htL : tN g < lenOf m := by omega
  have hqn : (g 23).toNat + szOf m ≤ 2 ^ 64 := hI.hnw (g 23, szOf m) (by rw [hH]; simp)
  have e32 : g 37 + (BitVec.ofNat 64 18446744073709551608 + g 31 * BitVec.ofNat 64 16) =
      g 23 + BitVec.ofNat 64 (16 * tN g) := by
    rw [hL.2.2.1]
    exact addr16 _ _ (by unfold lenOf at *; unfold tN at htL; omega)
  have hS := At2H.carveH hI 32 16 1 etX etOk (B := cS) (P' := InvS m) (by rw [hH]; rfl)
    (by
      auto_ghosts
      rw [e32]
      unfold Within szOf at *
      rw [toNat_add_ofNat _ _ (by omega)]
      constructor <;> omega)
    ⟨InvI.congr (by simp only [List.map_cons, List.map_nil]; auto_ghosts) hI.p, by
      unfold tN
      auto_ghosts
      exact e32⟩
  obtain ⟨fM, fN, fT⟩ := frameT hpre
  refine hS.walk hp wS (by walk_ret) ?_
  auto_leaves (fail "no return") (fail "no cut")
    (refine fun st1 hl => (At2H.callStackV hS (mulS hmul) (res := [(.rax, 33), (.rdx, 34)]) (B := cK)
       (P' := InvK m) mulOk rfl (fun st1 hm hk1 hf _ _ hw _ => ?_) (fun st1 st2 hm hf hq hkh => ?_) st1 hl).mono
       fun st2 h => ⟨_, h, ?_, ?_⟩)
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero, Nat.zero_add] at hw
    exact ⟨hpre.tMap.of_kept hk1, hpre.tNw, hpre.tAl, mapped_within hw fN (fM.of_kept hk1),
      nowrap_within hw fN, (apart_within hw fT.symm).symm⟩
  · obtain ⟨hax, hdx, hd, -⟩ := hq
    have hSp := hS.p
    have hHS := heapAt (k := k) hpre (c := cS) rfl hSp.1.1.1.1 st.data
    have hb1 : (cS.regions (carveG cI cS 32 etX (cI.envAt k g st.data)))[1]? = some (outOf m, 24) := by
      rw [Cut.regions_get]
      exact congrArg (fun x => some (x, 24)) (Fixed.rdi hS.fixed)
    have hb2 : (cS.regions (carveG cI cS 32 etX (cI.envAt k g st.data)))[2]? = some ((carveG cI cS 32 etX (cI.envAt k
        g st.data)) 32, 16) := by
      rw [Cut.regions_get]
      rfl
    have hm2 : Mapped st.data.dmem ((carveG cI cS 32 etX (cI.envAt k g st.data)) 32) 16 := hS.wf.mapped 2 _ _ hb2
    obtain ⟨⟨hLS, hiS, htS, h27S, h28S, h29S, hTS⟩, h32S⟩ := hSp
    obtain ⟨hLp, hT1⟩ := lp_keep hS hm hHS hb1 (by decide +kernel) (by decide +kernel) hLS
      (g' := gCH [] [(.rax, 33), (.rdx, 34)] [] cS cK (relinE [] cS.toCut cK.toCut wS.S0)
        (cS.envAt k (carveG cI cS 32 etX (cI.envAt k g st.data)) st.data) st2.data)
      (by simp only [List.map_cons, List.map_nil]; auto_ghosts) hTS
    have htab : word128 st1.data.dmem FieldMul.tableAddr = EqTableSerial.gSpill := by
      have hk : ∀ i < 16, st1.data.dmem.get? (FieldMul.tableAddr + BitVec.ofNat 64 i) =
          st.data.dmem.get? (FieldMul.tableAddr + BitVec.ofNat 64 i) := fun i hi =>
        leafApart hS hm (by decide +kernel) hpre.tNw (fun q hq b n hb => by
          have h0 : q.1 = 0 := by
            have := List.all_eq_true.mp (show (limOf wS.S0).all (·.1 == 0) = true by decide +kernel) q hq
            simpa using this
          rw [h0, Cut.regions_get] at hb
          simp only [show cS.rs[0]? = some (17, 104) from rfl, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          rw [Fixed.base_eq hS.fixed]
          exact .inr (.inr fT.symm)) _ (by
          have := hpre.tNw
          unfold NoWrap at this
          rw [inRange_iff this, toNat_add_ofNat _ _ (by omega)]
          omega)
      have e0 : word st1.data.dmem FieldMul.tableAddr = word st.data.dmem FieldMul.tableAddr :=
        word_congr fun i hi => hk i (by omega)
      have e8 : word st1.data.dmem (FieldMul.tableAddr + BitVec.ofNat 64 8) =
          word st.data.dmem (FieldMul.tableAddr + BitVec.ofNat 64 8) :=
        word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hk _ (by omega)
      rw [← tabKeep hpre hS hHS rfl rfl hb1 hLS.1]
      unfold word128
      rw [e0, e8]
    have r27 := hm.regs .rdx (.var 27) (by decide +kernel)
    have r28 := hm.regs .rcx (.var 28) (by decide +kernel)
    have r0 := (hm.regs .rdi (.load 2 0 8) (by decide +kernel)).trans (ev_load hb2 hm2 (by decide))
    have r8 := (hm.regs .rsi (.load 2 8 8) (by decide +kernel)).trans (ev_load hb2 hm2 (by decide))
    rw [h32S, BitVec.add_zero] at r0
    rw [h32S] at r8
    have hpG : 2 ^ iN (carveG cI cS 32 etX (cI.envAt k g st.data)) ≤ lenOf m := Nat.pow_le_pow_right (by decide) (by
        omega)
    have htj := hTS (tN (carveG cI cS 32 etX (cI.envAt k g st.data))) (by omega)
    rw [htj.1] at r0
    rw [htj.2] at r8
    have hpr := prodEq (midT (rV m) (iN (carveG cI cS 32 etX (cI.envAt k g st.data))) (tN (carveG cI cS 32 etX
        (cI.envAt k g st.data))) (tN (carveG cI cS 32 etX (cI.envAt k g st.data)))) (rV m (iN (carveG cI cS 32 etX
            (cI.envAt k g st.data))))
    unfold FieldMul.prod FieldMul.a FieldMul.b reg at hax hdx
    rw [htab, r0, r8, r27, r28, ev_var, ev_var, vars_envAt, h27S, h28S, hpr.1] at hax
    rw [htab, r0, r8, r27, r28, ev_var, ev_var, vars_envAt, h27S, h28S, hpr.2] at hdx
    have eL : Lp m (gCH [] [(.rax, 33), (.rdx, 34)] [] cS cK (relinE [] cS.toCut cK.toCut wS.S0) (cS.envAt k (carveG
        cI cS 32 etX (cI.envAt k g st.data)) st.data)
      st2.data) st2.data := by
      unfold Lp Blk Hdr at hLp ⊢
      rw [hd]
      exact hLp
    have e25 : (gCH [] [(.rax, 33), (.rdx, 34)] [] cS cK (relinE [] cS.toCut cK.toCut wS.S0) (cS.envAt k (carveG cI cS
        32 etX (cI.envAt k g st.data)) st.data)
      st2.data) 25 = (carveG cI cS 32 etX (cI.envAt k g st.data)) 25 := by auto_ghosts
    have e31 : (gCH [] [(.rax, 33), (.rdx, 34)] [] cS cK (relinE [] cS.toCut cK.toCut wS.S0) (cS.envAt k (carveG cI cS
        32 etX (cI.envAt k g st.data)) st.data)
      st2.data) 31 = (carveG cI cS 32 etX (cI.envAt k g st.data)) 31 := by auto_ghosts
    have e27 : (gCH [] [(.rax, 33), (.rdx, 34)] [] cS cK (relinE [] cS.toCut cK.toCut wS.S0) (cS.envAt k (carveG cI cS
        32 etX (cI.envAt k g st.data)) st.data)
      st2.data) 27 = (carveG cI cS 32 etX (cI.envAt k g st.data)) 27 := by auto_ghosts
    have e28 : (gCH [] [(.rax, 33), (.rdx, 34)] [] cS cK (relinE [] cS.toCut cK.toCut wS.S0) (cS.envAt k (carveG cI cS
        32 etX (cI.envAt k g st.data)) st.data)
      st2.data) 28 = (carveG cI cS 32 etX (cI.envAt k g st.data)) 28 := by auto_ghosts
    have e29 : (gCH [] [(.rax, 33), (.rdx, 34)] [] cS cK (relinE [] cS.toCut cK.toCut wS.S0) (cS.envAt k (carveG cI cS
        32 etX (cI.envAt k g st.data)) st.data)
      st2.data) 29 = (carveG cI cS 32 etX (cI.envAt k g st.data)) 29 := by auto_ghosts
    have e33 : (gCH [] [(.rax, 33), (.rdx, 34)] [] cS cK (relinE [] cS.toCut cK.toCut wS.S0) (cS.envAt k (carveG cI cS
        32 etX (cI.envAt k g st.data)) st.data)
      st2.data) 33 = st2.data.regs.get64 .rax := by auto_ghosts
    have e34 : (gCH [] [(.rax, 33), (.rdx, 34)] [] cS cK (relinE [] cS.toCut cK.toCut wS.S0) (cS.envAt k (carveG cI cS
        32 etX (cI.envAt k g st.data)) st.data)
      st2.data) 34 = st2.data.regs.get64 .rdx := by auto_ghosts
    unfold InvK InvI prod iN tN
    simp only [iN, tN] at hiS htS h27S h28S h29S hT1 hax hdx
    rw [e25, e31, e27, e28, e29, e33, e34, hd]
    exact ⟨⟨eL, hiS, htS, h27S, h28S, h29S, hT1⟩, hax, hdx⟩
  · unfold iN
    auto_ghosts
  · unfold tN
    auto_ghosts

end

end

end X86.Auto.ETS
