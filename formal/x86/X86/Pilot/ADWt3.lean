module

public import X86.Pilot.ADWt2
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s weights: to `eq_table_serial` and back (472 to 485)
-/

namespace X86.Pilot.ADWt

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.SampleVecModel X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

theorem elV_drop (d : DataMem) (p : BitVec 64) (n k : Nat) :
    (elV d p n).drop k = elV d (p + BitVec.ofNat 64 (16 * k)) (n - k) := by
  apply List.ext_getElem
  · simp [elV]
  · intro t h1 h2
    simp only [elV, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
theorem hs5_hdr : ∀ v ∈ hs5 m, v = sv m ∨ ∃ o, v = fa m o ∧ o + 24 ≤ 256 := by
  intro v hv
  simp only [hs5, hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨232, rfl, by decide⟩
  · exact .inr ⟨56, rfl, by decide⟩
  · exact .inr ⟨104, rfl, by decide⟩
  · exact .inr ⟨128, rfl, by decide⟩
  · exact .inr ⟨208, rfl, by decide⟩
  · exact .inr ⟨80, rfl, by decide⟩

omit [XHost] [AllocModel] in
/-- `ws5` reads the headers below frame offset 256. -/
theorem ws5_eq {d d' : DataMem} (h : ∀ o, o + 8 ≤ 256 → word d' (fa m o) = word d (fa m o)) :
    ws5 m d' = ws5 m d := by
  unfold ws5 ptrAt lenAt
  simp only [fa_off]
  rw [h 88 (by decide), h 96 (by decide), h 112 (by decide), h 144 (by decide), h 216 (by decide)]

/-- **From the weights' head to `eq_table_serial`'s return** (472 to 485). -/
theorem step472 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n i : Nat}
    {st : MachineState} (hA : C5 k K m n i st) : Eventually stepX (A485 k K m n i) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hi := hA.lt
  have hR := r0_map hpre hA.bd.ko
  -- Region 1: claim `i`.
  have mC : (clP m, 40 * nc m) ∈ roL m := by simp [roL]
  have hCn := (hpre.roMap _ mC).2
  dsimp only at hCn
  unfold NoWrap at hCn
  have eC : (cla m i).toNat = (clP m).toNat + 40 * i := toNat_add_ofNat _ _ (by omega)
  have hC := ro_part hpre hA.bd mC (b := cla m i) (n := 24) (by dsimp only; omega) (by dsimp only; omega)
    (by decide)
  -- Region 2: the claim's low weight.
  have hl104 : lenAt st.data.dmem (fa m 104) = nc m := by rw [← vecV_len, hA.lo.lw, lw10_len hpre]
  obtain ⟨hPm, hPn, eP, hPw, hPb⟩ := el_part hpre hA.hp (v := fa m 104) (by simp [hs5, hs3]) (o := 16 * i)
    (n := 16) (by decide) (by omega)
  have hP0 : (ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16 * i)).toNat + 16 ≤ (R0 m).toNat ∨
      (R0 m).toNat + 1032 ≤ (ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16 * i)).toNat := by
    rw [eP]; omega_only [hPw, hw, h8, hr, h1, h2, h3]
  have hPC : Apart (ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16 * i)) 16 (cla m i) 24 :=
    nb_ro hpre hPb hPn mC (by dsimp only; omega) (by dsimp only; omega) (by decide) (by decide)
  unfold Apart at hPC
  have hCr0 := hC.r0
  let E := Env.ofMachine st.data [(R0 m, 1032), (cla m i, 24),
    (ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16 * i), 16)] (fun _ => 0) (Host.addrOf (k + 485)).toBitVec
  have hwf : E.WF := by
    env_with [hR, ⟨hC.map, hC.nw⟩, ⟨hPm, hPn⟩] [hP0, hCr0, hPC]
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hl48 : E.load 0 48 8 = clP m := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 40) rfl]
    exact hA.ws (40, clP m) (by simp [wsU])
  have hal1 : (Sym.bin .add .W64 (.load 0 48 8) (.reg .rbp)).eval E = E.base 1 + BitVec.ofInt 64 0 := by
    refine Eq.trans ?_ (ptr0 (env := E) (r := 1) rfl).symm
    show BinOp.apply .add .W64 (E.load 0 48 8) (st.data.regs.get64 .rbp) = _
    rw [hl48, hA.rbp]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have hal2 : (Sym.reg .r12).eval E = E.base 2 + BitVec.ofInt 64 8 := by
    show st.data.regs.get64 .r12 = _
    rw [Env.base_eq (env := E) (r := 2) rfl, hA.r12, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 8]
  have hm : Match E S472 st.data := by
    match_with using [S472] [hrsp] []
    all_goals first | exact hal1 | exact hal2
  clear hal1 hal2
  ok_split w472_ok with c0 k0 ax0 dx0 sp0 m0 rg0 k1 ax1 dx1 si1 di1 sp1 r141 r151 ra1 ww1 rg1
  have hl116 : E.load 1 16 8 = BitVec.ofNat 64 (vars m) := by
    rw [load_eq (r := 1) rfl hC.map (by decide), hC.word (o := 16) (by decide)]
    have hv := hpre.ptLen i hi
    unfold ptN at hv
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hpre.v40; omega)]
    exact hv
  have hv17 := hpre.v17
  have hv40 := hpre.v40
  walk_open hp w472 hwf hA.pc hm [hl116] [hv17, hv40] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf ww1 (r := 0) rfl (by decide)
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 1032 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp1).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 256 := (reg_of hm1 di1).trans ((eval_ptr rfl 264).trans (r0_fa m rfl))
  have hsi1 : reg st1.data .rsi = ptP m i + BitVec.ofNat 64 160 := by
    refine (reg_of hm1 si1).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 160) (E.load 1 8 8) = _
    rw [load_eq (r := 1) rfl hC.map (by decide), hC.word (o := 8) (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm]
    rfl
  have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 (vars m - 10) := by
    refine (reg_of hm1 dx1).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551606) (E.load 1 16 8) = _
    rw [hl116, addN]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.reducePow]
    omega
  have hE1 : Env0 K m st1.data := (env0_body hpre hA.bd).lo hpre hf1 (lim_lo hpre (by decide)) hk1 hm1.df
  have himg1 := img_lo hpre (img_body hpre hA.bd) hf1 (lim_lo hpre (by decide))
  have hpl := hpre.ptLen i hi
  have hpN := (hpre.ptMap i hi).2
  rw [hpl] at hpN
  unfold NoWrap at hpN
  have hpt0 := pt_part hpre hA.bd hi (b := ptP m i + BitVec.ofNat 64 160) (n := 16 * (vars m - 10))
    (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    (by rw [toNat_add_ofNat _ _ (by omega), hpl]; omega) (by omega)
  have hpt1 := ADLow.RoPart.keep hpt0 hf1 hlim hk1
  refine call_leaf hpc1 hc.eq (eq_pre2 hpre hE1 himg1 hsp1 hdi1 hi (o := 160) (c := vars m - 10) (by omega)
    (by omega) (by omega) hsi1 hpt1 hdx1) fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hB2, hH2, hvk, -, hfrk⟩ := eq_gen2 hpre hA.bd hA.hp hs5_hdr (fun r hr => by simp at hr) hf1 hk1
    hm1.df hsp1 hdi1 hsp2 hq
  obtain ⟨hv, hlen, hvv, -, -, -, hsv2⟩ := hq
  have hO : EqTS.outOf st1.data = fa m 256 := hdi1
  have hK : EqTS.kOf st1.data = vars m - 10 := by
    unfold EqTS.kOf; rw [hdx1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hRr : EqTS.rOf st1.data = ptP m i + BitVec.ofNat 64 160 := hsi1
  rw [hO] at hv hlen hvv
  rw [hK] at hlen hvv
  rw [hRr] at hvv
  have hwd : ∀ o, o + 8 ≤ 256 → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
    (word_congr fun j hj => hfrk _ (by rw [faI_nat hpre (by omega)]; omega)
      (by rw [faI_nat hpre (by omega)]; omega) (by rw [faI_nat hpre (by omega)]; omega))
  have hp104 : ptrAt st2.data.dmem (fa m 104) = ptrAt st.data.dmem (fa m 104) := by
    unfold ptrAt; rw [fa_off]; exact hwd 112 (by decide)
  have hlw : (vecV st.data.dmem (fa m 104)).getD i 0 =
      word128 st.data.dmem (ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16 * i)) := vecV_get (by omega)
  refine ⟨hpc2, hB2, hA.nonce, hi, ?_, ?_, ?_, ?_, ?_, ?_, hH2,
    (hvk _ (by simp [hs5, hs3])).trans hA.ms, (hvk _ (by simp [hs5, hs3])).trans hA.cs,
    ⟨(hvk _ (by simp [hs5, hs3])).trans hA.lo.us, (hvk _ (by simp [hs5, hs3])).trans hA.lo.lw,
      (hvk _ (by simp [hs5, hs3])).trans hA.lo.le⟩,
    (hvk _ (by simp [hs5, hs3])).trans hA.rw, (hvk _ (by simp [hs5, hs3])).trans hA.wt, hv, hlen, ?_⟩
  · rw [hsv2.1 .rbp rfl, reg_all hm1 k1 (by simp)]; exact hA.rbp
  · rw [hsv2.1 .r12 rfl, reg_all hm1 k1 (by simp), hp104]; exact hA.r12
  · rw [hsv2.1 .r13 rfl, reg_all hm1 k1 (by simp)]; exact hA.r13
  · rw [hsv2.1 .r15 rfl, hsv2.1 .r14 rfl, reg_of hm1 r151, reg_of hm1 r141, ← hA.lo.lw, hlw]
    show pair (E.load 2 8 8) (E.load 2 0 8) = _
    rw [load_eq (r := 2) rfl hPm (by decide), load_eq (r := 2) rfl hPm (by decide), BitVec.add_zero]
    rfl
  · rw [ws5_eq hwd]
    intro p hp
    rw [← hA.ws p hp]
    exact hwd p.1 (ws5_le hp).2
  · exact fsAt_keep hA.fs (X := fun q => ¬((R0 m).toNat + 8 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 ∧
      ¬((R0 m).toNat + 264 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 288)))
      (fun q hq => hfrk q (Classical.not_not.mp hq).1 (Classical.not_not.mp hq).2.1 (Classical.not_not.mp hq).2.2)
      fun j hj hx => hx ⟨by rw [fs_nat hpre hj]; omega, by rw [fs_nat hpre hj]; omega,
        by rw [fs_nat hpre hj]; omega⟩
  · have he : elV st1.data.dmem (ptP m i + BitVec.ofNat 64 160) (vars m - 10) =
        elV m.dmem (ptP m i + BitVec.ofNat 64 160) (vars m - 10) := by
      unfold elV
      refine List.map_congr_left fun t ht => word128_congr fun j hj => ?_
      rw [List.mem_range] at ht
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hpt1.same _ (by omega)
    rw [hvv, ADLow.inOf_pt, elV_drop, he, hpl]

end

end

end X86.Pilot.ADWt
