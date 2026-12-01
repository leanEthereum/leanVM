module

public import X86.Auto.PfFP
public meta import X86.Auto.PfFCuts
public meta import X86.Sym

/-!
# `Keccak256_path_fold_ec9af614`: the block's writes and the push's call leaf
-/

namespace X86.Auto.PfF

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt)
open X86.Auto.PfFC (cE cH cM cB cP cD named vH vB bornC)
open X86.Code.F.Keccak256_path_fold_ec9af614

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- The push's window with its return slot is the stack's first cell. -/
theorem wWi (hp : PreV hs m) {d : MachineData} (hr : rspOf d = rspOf m - BitVec.ofNat 64 232 + BitVec.ofNat 64 8) :
    Wi (X86.Pilot.MallocKit.W 1088 d, stack + 1088 + 8) (wnd m) := by
  have h' : stack + 1312 ≤ (rspOf m).toNat := hp.sp
  have hrN : (rspOf d).toNat = (rspOf m).toNat - 224 := by
    rw [hr]
    exact (toNat_below_add (x := rspOf m) (c := 232) (o := 8) (by omega_only [h']) (by omega)).trans
      (by omega_only [h'])
  have hW : (W FR m).toNat = (rspOf m).toNat - (stack + 1312) := toNat_below h'
  have e := toNat_below (x := rspOf d) (c := stack + 1088) (by omega_only [hrN, h'])
  have e1 : (X86.Pilot.MallocKit.W 1088 d).toNat = (rspOf m).toNat - (stack + 1312) := by
    unfold X86.Pilot.MallocKit.W
    rw [e, hrN]
    omega_only [h']
  show (W FR m).toNat ≤ (X86.Pilot.MallocKit.W 1088 d).toNat ∧
    (X86.Pilot.MallocKit.W 1088 d).toNat + (stack + 1088 + 8) ≤ (W FR m).toNat + (stack + 1096)
  omega_only [hW, e1]

/-- **The views at the push's call leaf**: the block and the frame written. -/
theorem pushIn {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState} (hpre : PreV hs m)
    (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cB (IB hs m) g st)
    (hm : Match (cB.envAt k g st.data) vB.S1 st1.data) :
    HintsV st1.data.dmem (ownS m ++ [(g 26, 32)]) (ro m) (hOf m) (hsZ hs m (g 18).toNat) ∧
      HintsMov m.dmem st1.data.dmem (hOf m) hs (base, 0) (Fw m) (hsZ hs m (g 18).toNat) ∧
      live st1.data.dmem (g 26) = some 32 ∧ Kp m st1.data.dmem ∧
      (∀ i c, (ownS m ++ [(g 26, 32)])[i]? = some c → i ∉ [0, 1, 10] → SameOn st.data.dmem st1.data.dmem c) ∧
      ∀ c ∈ ro m, SameOn st.data.dmem st1.data.dmem c := by
  obtain ⟨⟨hz, h19, h21, h22, h23, hnz, hV, hM, hblk, hlive, hcur, hK, hb1, hb2⟩, h27⟩ := id hA.p
  have hso0 := At2H.leafCells hA rfl hm (R := [(4, 0, 32)]) (by decide +kernel)
  have hce : cellsOf cB g [(4, 0, 32)] = [(g 26, 32)] := by
    show [(g 27 + BitVec.ofNat 64 0, 32 - 0)] = _
    rw [h27, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hso : SameOutside st.data.dmem st1.data.dmem fun a => ∃ c ∈ [fw0 m, fw1 m, (g 26, 32)], In c a := by
    have := frameSplitT hpre (T := cellsOf cB g [(4, 0, 32)]) hso0
    rwa [hce] at this
  have hF : All2 (WIn (ownS m ++ [(g 26, 32)])) [0, 1, 10] [fw0 m, fw1 m, (g 26, 32)] :=
    .cons ⟨_, rfl, fw0_wi hpre⟩ (.cons ⟨_, rfl, fw1_wi⟩ (.cons ⟨_, rfl, wi_refl _⟩ .nil))
  obtain ⟨hV1, hM1, hown, hro, hl⟩ := HintsV.leafM hV hM hF hso (hm.kept hA.wf) (iH := 4) rfl (by decide)
    (fun a ⟨c, hc, h⟩ => by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact .inl (fwFm hpre a ⟨_, by simp, h⟩)
      rcases List.mem_cons.mp hc with rfl | hc
      · exact .inl (fwFm hpre a ⟨_, by simp, h⟩)
      · rw [List.mem_singleton.mp hc] at h
        exact .inr (hblk a h))
  have hcnw := hV.sep.nw (curOf m, 16) (by simp [ownS, own])
  refine ⟨hV1, hM1, (hl (g 26)).trans hlive, Kp.mono hK ?_ hro (I := [0, 1]) (by decide), hown, hro⟩
  intro i c hc hi
  have hi10 : i < 10 := by
    have := (List.getElem?_eq_some_iff.mp hc).1
    simpa [ownS, own] using this
  refine hown i c ?_ (by simp at hi ⊢; omega)
  rw [List.getElem?_append_left (by simpa [ownS, own] using hi10)]
  exact hc

/-- **The registers and words at the push's call leaf**: its arguments, the entry vector's header, the block's words. -/
theorem pushRegs {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState} (hpre : PreV hs m)
    (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cB (IB hs m) g st)
    (hm : Match (cB.envAt k g st.data) vB.S1 st1.data) :
    reg st1.data .rdi = hOf m ∧ reg st1.data .rsi = nmA ∧ reg st1.data .rdx = BitVec.ofNat 64 13 ∧
      reg st1.data .rcx = g 17 + BitVec.ofNat 64 16 ∧
      word st1.data.dmem (g 17 + BitVec.ofNat 64 16) = BitVec.ofNat 64 2 ∧
      word st1.data.dmem (g 17 + BitVec.ofNat 64 24) = g 26 ∧
      word st1.data.dmem (g 17 + BitVec.ofNat 64 32) = BitVec.ofNat 64 2 ∧
      (word st1.data.dmem (g 26), word st1.data.dmem (g 26 + BitVec.ofNat 64 8)) = (g 28, g 29) ∧
      (word st1.data.dmem (g 26 + BitVec.ofNat 64 16), word st1.data.dmem (g 26 + BitVec.ofNat 64 24)) =
        (g 30, g 31) := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -⟩, h27⟩ := id hA.p
  have h8 : g 8 = hOf m := Fixed.r8 (m0 := E0 hs m) hA.fixed
  have lw : ∀ {r j sz o : Nat} {t : Sym}, cB.rs[r]? = some (j, sz) → o + 8 ≤ sz →
      loadSym vB.S1.mem r o 8 = t →
      word st1.data.dmem (g j + BitVec.ofNat 64 o) = t.eval (cB.envAt k g st.data) :=
    fun hr ho ht => At2H.leafWord hA hm hr ho ht
  refine ⟨(At2H.argV hm .rdi 8 (by decide +kernel)).trans h8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reg, hm.regs .rsi _ (show vB.S1.reg .rsi = some (.un .trunc .W32 (.label ".Lanon.07933720fe02")) by
      decide +kernel)]
    exact trunc_small _ hpre.nmLt
  · exact (hm.regs .rdx (.lit 13) (by decide +kernel)).trans (ev_lit _ _)
  · exact At2H.argP hm (r := 0) (j := 17) (sz := 240) rfl .rcx 16 (by decide +kernel)
  · rw [lw (r := 0) (j := 17) (sz := 240) (o := 16) (t := .lit 2) rfl (by omega) (by decide +kernel)]
    exact ev_lit _ _
  · rw [lw (r := 0) (j := 17) (sz := 240) (o := 24) (t := .var 26) rfl (by omega) (by decide +kernel)]
    simp only [ev_var, vars_envAt]
  · rw [lw (r := 0) (j := 17) (sz := 240) (o := 32) (t := .lit 2) rfl (by omega) (by decide +kernel)]
    exact ev_lit _ _
  · have a0 := lw (r := 4) (j := 27) (sz := 32) (o := 0) (t := .var 28) rfl (by omega) (by decide +kernel)
    have a8 := lw (r := 4) (j := 27) (sz := 32) (o := 8) (t := .var 29) rfl (by omega) (by decide +kernel)
    rw [h27, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at a0
    rw [h27] at a8
    rw [a0, a8]
    simp only [ev_var, vars_envAt]
  · have a0 := lw (r := 4) (j := 27) (sz := 32) (o := 16) (t := .var 30) rfl (by omega) (by decide +kernel)
    have a8 := lw (r := 4) (j := 27) (sz := 32) (o := 24) (t := .var 31) rfl (by omega) (by decide +kernel)
    rw [h27] at a0 a8
    rw [a0, a8]
    simp only [ev_var, vars_envAt]

open X86.Pilot.ADCallees (vecV hPush)
open X86.Pilot.PushKit (capAt ptrAt lenAt VecAt)

/-- **`Hints::push`'s precondition at the call leaf**. -/
theorem pushPre {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState} (hpre : PreV hs m)
    (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cB (IB hs m) g st)
    (hm : Match (cB.envAt k g st.data) vB.S1 st1.data)
    (hr : rspOf st1.data = rspOf (E0 hs m) - BitVec.ofNat 64 232 + BitVec.ofNat 64 8) (hdf : st1.data.df = false) :
    HintsPush.PreV 1088 (hsZ hs m (g 18).toNat) st1.data := by
  obtain ⟨hV1, hM1, hlive, hK, hown, hro⟩ := pushIn hpre hA hm
  obtain ⟨hrdi, hrsi, hrdx, hrcx, w0, w8, w16, -⟩ := pushRegs hpre hA hm
  obtain ⟨⟨hz, h19, h21, h22, h23, hnz, -⟩, h27⟩ := id hA.p
  have h' : stack + 1312 ≤ (rspOf m).toNat := hpre.sp
  have hf17 : g 17 = rspOf m - BitVec.ofNat 64 232 := Fixed.frame (m0 := E0 hs m) hA.fixed
  have hrN : (rspOf st1.data).toNat = (rspOf m).toNat - 224 := by
    rw [hr]
    exact (toNat_below_add (x := rspOf m) (c := 232) (o := 8) (by omega_only [h']) (by omega)).trans
      (by omega_only [h'])
  have eE : X86.Pilot.ADCallees.HPush.eOf st1.data = g 17 + BitVec.ofNat 64 16 := hrcx
  have eH : X86.Pilot.ADCallees.HPush.hOf st1.data = hOf m := hrdi
  have eN : X86.Pilot.ADCallees.HPush.nmOf st1.data = nmA := hrsi
  have eL : X86.Pilot.ADCallees.HPush.nlOf st1.data = 13 := by
    unfold X86.Pilot.ADCallees.HPush.nlOf
    rw [hrdx]
    rfl
  have a16 : g 17 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = g 17 + BitVec.ofNat 64 24 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have a32 : g 17 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = g 17 + BitVec.ofNat 64 32 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hcap : capAt st1.data.dmem (g 17 + BitVec.ofNat 64 16) = 2 := by
    unfold capAt; rw [w0]; rfl
  have hptr : ptrAt st1.data.dmem (g 17 + BitVec.ofNat 64 16) = g 26 := by
    unfold ptrAt; rw [a16, w8]
  have hlen : lenAt st1.data.dmem (g 17 + BitVec.ofNat 64 16) = 2 := by
    unfold lenAt; rw [a32, w16]; rfl
  have eB : HintsPush.blk st1.data = (g 26, 32) := by
    unfold HintsPush.blk
    rw [eE]
    simp only [hptr, hcap]
  have hVb : HintsV st1.data.dmem (ownS m ++ [HintsPush.blk st1.data]) (ro m)
      (X86.Pilot.ADCallees.HPush.hOf st1.data) (hsZ hs m (g 18).toNat) := by
    rw [eB, eH]
    exact hV1
  have hcell := hV1.sep.cell (c := (g 26, 32)) (by simp)
  have hWi : Wi (g 17 + BitVec.ofNat 64 16, 24) (frm m) := by
    have e : (g 17 + BitVec.ofNat 64 16).toNat = (rspOf m).toNat - 216 := by
      rw [hf17]
      exact (toNat_below_add (x := rspOf m) (c := 232) (o := 16) (by omega_only [h']) (by omega)).trans
        (by omega_only [h'])
    have e2 := toNat_below (x := rspOf m) (c := 216) (by omega_only [h'])
    show (rspOf m - BitVec.ofNat 64 216).toNat ≤ (g 17 + BitVec.ofNat 64 16).toNat ∧
      (g 17 + BitVec.ofNat 64 16).toNat + 24 ≤ (rspOf m - BitVec.ofNat 64 216).toNat + 224
    omega_only [e, e2, h']
  have hWw := wWi hpre hr
  have hho : All2 (WIn (ownS m)) [0, 4, 1] (HintsPush.own 1088 st1.data) := by
    unfold HintsPush.own
    rw [eE, eH]
    exact .cons ⟨_, rfl, hWw⟩ (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, hWi⟩ .nil))
  have hhr : All2 (WIn (ro m)) [0] [(X86.Pilot.ADCallees.HPush.nmOf st1.data,
      X86.Pilot.ADCallees.HPush.nlOf st1.data)] := by
    rw [eN, eL]
    exact .cons ⟨_, rfl, wi_refl _⟩ .nil
  have hev : VecAt st1.data.dmem (X86.Pilot.ADCallees.HPush.eOf st1.data) 16 := by
    rw [eE]
    refine ⟨by rw [hlen, hcap]; exact Nat.le_refl _, by rw [hcap]; decide, fun _ => ?_⟩
    rw [hcap, hptr]
    refine ⟨hnz, by rw [hlive], hcell.1, hcell.2.1, hcell.2.2, ?_⟩
    have hap := ap_wi (wi_refl (g 26, 32)) hWi
      (hV1.sep.ap_own (i := 10) (j := 1) (x := (g 26, 32)) (y := frm m) rfl rfl (by decide))
    exact hap.apart (by show 0 < 32; omega) (by show 0 < 24; omega)
  refine HintsPush.preOf hVb (I := [0, 4, 1]) (J := [0]) (by decide) hho hhr (by omega_only [hrN, h']) ?_ hdf hev
    (by rw [eE, hcap]; omega) ?_
  · omega_only [hrN, h', hpre.al]
  · have := push_fit hpre.fit (pkB m) (idxOf m) (cOf m) (sOf m) (sibOf m) (leafOf m) hz
    refine ⟨by rw [eL]; omega, this.1, this.2⟩

/-- **What `Hints::push` reads at the call leaf**, as the model's: the header's vector is the block, the name is
`sp_fors_nodes`, the entry is the pair of children. -/
theorem pushEq {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState} (hpre : PreV hs m)
    (hA : At2H k (E0 hs m) 232 (allocO m 232 cW ++ J) cB (IB hs m) g st)
    (hm : Match (cB.envAt k g st.data) vB.S1 st1.data) :
    X86.Pilot.ADCallees.HPush.hOf st1.data = hOf m ∧ HintsPush.blk st1.data = (g 26, 32) ∧
      X86.Pilot.ADCallees.HPush.nameOf st1.data = spNodes ∧
      vecV st1.data.dmem (X86.Pilot.ADCallees.HPush.eOf st1.data) = entryF (prZ m (g 18).toNat) := by
  obtain ⟨hV1, hM1, hlive, hK, hown, hro⟩ := pushIn hpre hA hm
  obtain ⟨hrdi, hrsi, hrdx, hrcx, w0, w8, w16, bw0, bw1⟩ := pushRegs hpre hA hm
  obtain ⟨⟨hz, h19, h21, h22, h23, hnz, -, -, -, -, -, -, hb0, hb1, -, -⟩, h27⟩ := id hA.p
  have eE : X86.Pilot.ADCallees.HPush.eOf st1.data = g 17 + BitVec.ofNat 64 16 := hrcx
  have a16 : g 17 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = g 17 + BitVec.ofNat 64 24 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have a32 : g 17 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = g 17 + BitVec.ofNat 64 32 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hcap : capAt st1.data.dmem (g 17 + BitVec.ofNat 64 16) = 2 := by
    unfold capAt; rw [w0]; rfl
  have hptr : ptrAt st1.data.dmem (g 17 + BitVec.ofNat 64 16) = g 26 := by
    unfold ptrAt; rw [a16, w8]
  have hlen : lenAt st1.data.dmem (g 17 + BitVec.ofNat 64 16) = 2 := by
    unfold lenAt; rw [a32, w16]; rfl
  refine ⟨hrdi, ?_, ?_, ?_⟩
  · unfold HintsPush.blk
    rw [eE]
    simp only [hptr, hcap]
  · unfold X86.Pilot.ADCallees.HPush.nameOf
    rw [show X86.Pilot.ADCallees.HPush.nmOf st1.data = nmA from hrsi,
      show X86.Pilot.ADCallees.HPush.nlOf st1.data = 13 by unfold X86.Pilot.ADCallees.HPush.nlOf; rw [hrdx]; rfl]
    have := hK.2.2 (nmA, 13) (by simp [ro])
    rw [← hpre.nm]
    unfold X86.Pilot.ADCallees.bytesAt bytesOf
    refine List.map_congr_left fun i hi => ?_
    have hn : NoWrap nmA 13 := hpre.hv.sep.nw (nmA, 13) (by simp [ro])
    exact (this _ (DispatchKit.inRange_self hn (List.mem_range.mp hi))).symm ▸ rfl
  · unfold vecV
    rw [eE, hptr, hlen]
    unfold X86.Pilot.ADCallees.elV entryF dgV
    simp only [List.range_succ, List.range_zero, List.nil_append]
    have x0 := congrArg Prod.fst (bw0.trans hb0)
    have x8 := congrArg Prod.snd (bw0.trans hb0)
    have y0 := congrArg Prod.fst (bw1.trans hb1)
    have y8 := congrArg Prod.snd (bw1.trans hb1)
    simp only at x0 x8 y0 y8
    have c8 : g 26 + BitVec.ofNat 64 (16 * 1) + BitVec.ofNat 64 8 = g 26 + BitVec.ofNat 64 24 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    change [word128 st1.data.dmem (g 26 + BitVec.ofNat 64 (16 * 0)), word128 st1.data.dmem
      (g 26 + BitVec.ofNat 64 (16 * 1))] = _
    unfold word128
    rw [show 16 * 0 = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, c8, y8, y0, x0, x8]

end

end

end X86.Auto.PfF
