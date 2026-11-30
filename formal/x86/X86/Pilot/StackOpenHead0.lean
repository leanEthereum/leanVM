module

public import X86.Pilot.StackOpenHeadKit
public import X86.Pilot.WdcRgKit

/-!
# `stack_open::open`'s head: the entry to `derive_config`'s return (`H0`)

Walk `w0` (the pushes, the frame, the spills of `ps`, `&stack`, `&committed`, `log_n` and the OOD claim), then
`derive_config(log_n, log_inv_rate)` by its contract with the registry kept (`WdcRg.PostRg`, its stack `Stk 408`
inside the precondition's for `K ≥ 368`), to `At26`: the config's `Ok` at frame 1264, `Body` (the entry's live blocks
by `LvI`), `RegInv` (`Pre.reg0` through the walk and the call), nothing of the transcript run.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksA X86.Code.F.Stack_open_open

@[expose] public section

/-- `derive_config`'s label. -/
def dcL : Label := "_RNvNtCskJOmfFTGJj7_8verifier4whir13derive_config"

section
variable [XHost] [AllocModel]

omit [XHost] in
/-- A block fresh since `derive_config`'s entry is fresh since `open`'s. -/
theorem blkOf {m d1 : MachineData} {d : DataMem} {p : BitVec 64} {c : Nat} (hb : WdcModel.Blk d1 d p c)
    (hk : Kept m.dmem d1.dmem) : WdcModel.Blk m d p c :=
  ⟨hb.nz, hb.live, hb.map, hb.nw, hb.ag, fun i hi => WdcKit.none_of_kept hk (hb.fr i hi)⟩

/-- A frame byte from region offset 32 outside `out`'s 64 misses `derive_config`'s writes. -/
theorem dcMiss {C : Callees} {K : Nat} {m d : MachineData} (hpre : Pre C K m) (hK : 368 ≤ K)
    (hk : Kept m.dmem d.dmem) (hsp : rspOf d = G m + BitVec.ofNat 64 24)
    (hdi : reg d .rdi = G m + BitVec.ofNat 64 1296) {o : Nat} (h1 : 32 ≤ o) (h2 : o < 5456)
    (h3 : o < 1296 ∨ 1360 ≤ o) : ¬WdcModel.Wr d (G m + BitVec.ofNat 64 o) := by
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPart hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hd : (rspOf d).toNat = (rspOf m).toNat - 5424 := by rw [hsp, toNat_add_ofNat _ _ (by omega), hG]; omega
  have hw : (W 408 d).toNat = (rspOf m).toNat - 5424 - (stack + 408) := by
    unfold W; rw [toNat_below (by omega), hd]
  have eo : (G m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 5448 + o := by
    rw [toNat_add_ofNat _ _ (by omega), hG]
  unfold WdcModel.Wr WdcModel.outOf
  rw [hdi]
  rintro (h | h | h | h)
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      eo] at h
    omega
  · exact not_inRange_of_apart gA gN base_nw h2 h
  · rw [inRange_iff (by rw [hw]; omega_only [h0, h8, hK]), hw, eo] at h
    omega_only [h, h1, h0, h8, hK]
  · have := hk _ (gM o h2)
    rw [h] at this
    exact absurd this (by decide)

/-- **The entry to `derive_config`'s return.** -/
theorem h0 {C : Callees} {K k : Nat} (hp : Placed code k) (hK : 368 ≤ K)
    (hdc : Spec (Labels.label dcL) WdcModel.Pre WdcRg.PostRg) : H0 C K k := by
  intro m hpre
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPart hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hro : RO K m (comP m) 112 := hpre.ro .com trivial
  obtain ⟨cM, cN, cS, cG, cP⟩ := hro
  have hrT : RO K m WdcModel.T 960 := hpre.ro .qtab trivial
  obtain ⟨tM, tN, tS, tG, tP⟩ := hrT
  have hal := hpre.al
  have cS' := cS
  unfold Apart at cS'
  rw [hS1, hS2] at cS'
  have tS' := tS
  unfold Apart at tS'
  rw [hS1, hS2] at tS'
  have cN' := cN
  unfold NoWrap at cN'
  have tN' := tN
  unfold NoWrap at tN'
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine m [(G m, 5456), (comP m, 112)] (fun _ => 0) (Host.addrOf (k + 26)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩, ⟨cM, cN⟩] [hG, h0, h8, cS', cN']
  have hrsp : m.regs.get64 .rsp = G m + BitVec.ofNat 64 5448 := (r_add 5448 m).symm
  have hm : Match E S0 m := by
    match_with using [S0] [hrsp] [hG, hal, h0, h8, hGa]
    rw [Env.base_eq (b := comP m) (n := 112) rfl, show (BitVec.ofInt 64 0 : BitVec 64) = BitVec.ofNat 64 0 by decide,
      add_ofNat_zero]
    rfl
  walk_keep hp w0 hwf rfl hm as st1 hm1 hc1 hpc1
  ok_split w0_ok with kp ax bx dx si di sp r12 r14 r15 l24 l120 l1112 l1104 l1096 l1088 l304 l136 l184 l1304 l5400
    l5408 l5416 l5424 l5432 l5440 ww rg
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 5424) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 5456) (lo := 24) (hi := 5448) rfl (gN.mono (by decide)) (by decide)
  obtain ⟨-, g24N, g24A⟩ := stackPart hpre (b := G m + BitVec.ofNat 64 24) (n := 5424)
    (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have hl1 : ∀ q, live st1.data.dmem q = live m.dmem q :=
    live_eq hf1 fun i hi h => not_inRange_of_apart g24A.symm base_nw g24N hi h
  have hw1 : ∀ o, o + 8 ≤ 5456 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w0.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 5456) (by rw [rg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := by reg_fast [] []
  have hdi1 : reg st1.data .rdi = G m + BitVec.ofNat 64 1296 := by show st1.data.regs.get64 .rdi = _; reg_fast [] []
  have ld : ∀ o, o + 8 ≤ 112 → E.load 1 o 8 = word m.dmem (comP m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl cM ho
  have hsi1 : reg st1.data .rsi = word m.dmem (at' (comP m) 96) := (reg_of hm1 si).trans (ld 96 (by decide))
  have hdx1 : reg st1.data .rdx = word m.dmem (at' (comP m) 104) := (reg_of hm1 dx).trans (ld 104 (by decide))
  have hdf1 : st1.data.df = false := hm1.df.trans hpre.stk.df
  -- the caller's words
  have hret : word st1.data.dmem (G m + BitVec.ofNat 64 5448) = word m.dmem (rspOf m) := by
    rw [hf1.word fun j hj h => ?_, ← hrsp]
    · rfl
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff g24N, toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)] at h
    omega
  have hcf1 : CallFrame m (B m) (svWs m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
    · rw [show B m + BitVec.ofNat 64 5368 = G m + BitVec.ofNat 64 5400 from aG hpre _, hw1 _ (by decide), l5400]; rfl
    · rw [show B m + BitVec.ofNat 64 5376 = G m + BitVec.ofNat 64 5408 from aG hpre _, hw1 _ (by decide), l5408]; rfl
    · rw [show B m + BitVec.ofNat 64 5384 = G m + BitVec.ofNat 64 5416 from aG hpre _, hw1 _ (by decide), l5416]; rfl
    · rw [show B m + BitVec.ofNat 64 5392 = G m + BitVec.ofNat 64 5424 from aG hpre _, hw1 _ (by decide), l5424]; rfl
    · rw [show B m + BitVec.ofNat 64 5400 = G m + BitVec.ofNat 64 5432 from aG hpre _, hw1 _ (by decide), l5432]; rfl
    · rw [show B m + BitVec.ofNat 64 5408 = G m + BitVec.ofNat 64 5440 from aG hpre _, hw1 _ (by decide), l5440]; rfl
    · rw [show B m + BitVec.ofNat 64 5416 = G m + BitVec.ofNat 64 5448 from aG hpre _]; exact hret
  -- `derive_config`'s precondition
  have hd : (rspOf st1.data).toNat = (rspOf m).toNat - 5424 := by
    rw [hsp1, toNat_add_ofNat _ _ (by omega_only [hG, h0, h8]), hG]; omega_only [h0]
  have hw408 : (W 408 st1.data).toNat = (rspOf m).toNat - 5424 - (stack + 408) := by
    unfold W; rw [toNat_below (by omega_only [hd, h0, hK]), hd]
  obtain ⟨wM, wN, wG⟩ := stackPart hpre (b := W 408 st1.data) (n := stack + 408 + 8) (by omega_only [hw408, h0, hK])
    (by omega_only [hw408, h0, hK])
  have eO : (G m + BitVec.ofNat 64 1296).toNat = (rspOf m).toNat - 5448 + 1296 := by
    rw [toNat_add_ofNat _ _ (by omega_only [hG, h0, h8]), hG]
  obtain ⟨oM, oN, oG⟩ := stackPart hpre (b := G m + BitVec.ofNat 64 1296) (n := 64)
    (by rw [eO]; omega_only [h0, hK]) (by rw [eO]; omega_only [h0, h8])
  have hP : WdcModel.Pre st1.data := by
    refine ⟨⟨by omega_only [hd, h0, hK], wM.of_kept hk1, wN, wG, hdf1⟩, by omega_only [hd, hal, h0], ?_, ?_, ?_, ?_,
      tM.of_kept hk1, tN, hpre.tNz, ?_, tG, ?_⟩
    all_goals try unfold WdcModel.outOf
    all_goals try rw [hdi1]
    · exact oM.of_kept hk1
    · exact oN
    · unfold Apart; rw [eO, hw408]; omega_only [h0, h8, hK]
    · exact oG
    · unfold Apart; rw [hw408]; omega_only [tS', h0, hK]
    · unfold Apart; rw [eO]; omega_only [tS', h0, hK, h8]
  refine CallFrame.step hcf1 hpc1 hdc hP (fun d' hq => ⟨hq.1.1.2.2.2.1, hq.1.1.2.2.2.2⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · intro p hp j hj
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 5368 ≤ p.1 ∧ p.1 ≤ 5416 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show B m + BitVec.ofNat 64 (p.1 + j) =
      G m + BitVec.ofNat 64 (32 + (p.1 + j)) from aG hpre _]
    exact dcMiss hpre hK hk1 hsp1 hdi1 (by omega_only [o1]) (by omega_only [o2, hj]) (.inr (by omega_only [o1]))
  obtain ⟨⟨⟨-, -, hok, hfr, hsv⟩, hlv⟩, hri⟩ := hq
  -- `derive_config`'s arguments and its table
  have hn : WdcModel.nOf st1.data = logN m := by unfold WdcModel.nOf logN; rw [hsi1]
  have hr : WdcModel.rOf st1.data = rateOf m := by unfold WdcModel.rOf rateOf; rw [hdx1]
  obtain ⟨s1, s2, s3, s4⟩ := hpre.sh
  have hsh : WdcModel.Shape st1.data := ⟨by rw [hr]; exact s1, by rw [hr]; exact s2, by rw [hn]; exact s3,
    by rw [hn]; exact s4⟩
  have he16 : 240 * (rateOf m - 1) + 16 * (logN m - 16) + 16 ≤ 960 := by omega_only [s1, s2, s3, s4]
  have htk : ∀ o, o + 8 ≤ 960 → ∀ x, x = WdcModel.T + BitVec.ofNat 64 o → word st1.data.dmem x = word m.dmem x :=
    fun o ho x hx => by
      subst hx
      refine hf1.word fun i hi h => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff g24N,
        toNat_add_ofNat _ _ (by omega_only [tN', ho, hi, hG, h0, h8]),
        toNat_add_ofNat _ _ (by omega_only [tN', ho, hi, hG, h0, h8])] at h
      omega_only [h, tS', hG, h0, hK, ho, hi]
  have hent : WdcModel.ent st1.data = qEnt (logN m) (rateOf m) := by unfold WdcModel.ent qEnt; rw [hn, hr]
  have hq0 : WdcModel.qp st1.data = qPtr m.dmem (logN m) (rateOf m) := by
    unfold WdcModel.qp qPtr
    rw [hent]
    exact htk _ (by omega_only [he16]) _ rfl
  have hq8 : WdcModel.ql st1.data = word m.dmem (at' (qEnt (logN m) (rateOf m)) 8) := by
    unfold WdcModel.ql
    rw [hent]
    exact htk (240 * (rateOf m - 1) + 16 * (logN m - 16) + 8) (by omega_only [he16]) _
      (by unfold qEnt; simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add])
  have hqlN : (WdcModel.ql st1.data).toNat = WdcModel.rounds (WdcModel.nOf st1.data) + 1 := by
    rw [hq8, hn]; exact hpre.ql
  obtain ⟨vL, vF, wqp, wql⟩ := hok hsh hqlN
  have ho : ∀ x, WdcModel.outOf st1.data + BitVec.ofNat 64 x = at' (B m) (1264 + x) := fun x => by
    unfold WdcModel.outOf
    rw [hdi1, aG hpre, BitVec.add_assoc, ← BitVec.ofNat_add, show 32 + (1264 + x) = 1296 + x by omega]
  have hcfg : Cfg26 m st2.data.dmem := by
    obtain ⟨l1, l2, l3, l4⟩ := vL
    obtain ⟨f1, f2, f3, f4⟩ := vF
    simp only [ho, hn, hr] at l1 l2 l3 l4 f1 f2 f3 f4 wqp wql
    exact ⟨l1, l2, blkOf l3 hk1, l4, f1, f2, blkOf f3 hk1, f4, wqp.trans hq0, wql.trans hq8⟩
  -- the frame
  have eB : rspOf st2.data = B m := by
    have := aG hpre 0
    simp only [at', add_ofNat_zero] at this
    rw [hsp2, hsp1, BitVec.add_assoc, this]
    rfl
  have hX : ∀ q, (InRange (G m + BitVec.ofNat 64 24) 5424 q ∨ WdcModel.Wr st1.data q) →
      InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨ m.dmem.get? q = none := by
    rintro q (h | h | h | h | h)
    · exact .inl (stack_in hpre (b := G m + BitVec.ofNat 64 24) (n := 5424)
        (by rw [toNat_add_ofNat _ _ (by omega_only [hG, h0, h8]), hG]; omega_only [h0])
        (by rw [toNat_add_ofNat _ _ (by omega_only [hG, h0, h8]), hG]; omega_only [h0]) h)
    · unfold WdcModel.outOf at h
      rw [hdi1] at h
      exact .inl (stack_in hpre (b := G m + BitVec.ofNat 64 1296) (n := 64) (by rw [eO]; omega_only [h0, hK])
        (by rw [eO]; omega_only [h0, h8]) h)
    · exact .inr (.inl h)
    · exact .inl (stack_in hpre (b := W 408 st1.data) (n := stack + 408) (by rw [hw408]; omega_only [h0, hK])
        (by rw [hw408]; omega_only [h0, hK]) h)
    · exact .inr (.inr (WdcKit.none_of_kept hk1 h))
  have hfX := hf1.trans hfr
  have hps := ps_keep hpre hfX hX
  have hlv2 : ∀ q, (m.dmem.get? q).isSome → live st2.data.dmem q = live m.dmem q :=
    fun q hq => (hlv q (hk1 q hq)).trans (hl1 q)
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hkw : ∀ o, 32 ≤ o → o + 8 ≤ 1296 → word st2.data.dmem (G m + BitVec.ofNat 64 o) =
      word st1.data.dmem (G m + BitVec.ofNat 64 o) := fun o h1 h2 => hfr.word fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact dcMiss hpre hK hk1 hsp1 hdi1 (by omega_only [h1]) (by omega_only [h2, hj]) (.inl (by omega_only [h2, hj]))
  refine ⟨hpc2, ⟨eB, hcf2.toE, hfX.mono fun q hq => ?_, fun q hq _ _ => hlv2 q hq,
    psOk_keep hpre.psOk (fun q hq => hps q (.inl hq)) hk2 hlv2, hri (Reg0Alloc.regInv_same hpre.reg0 hl1 hk1),
    OodK.stepW hpre (d := m.dmem) (fun _ _ => rfl) hfX fun q hq => by
      rcases hX q hq with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))⟩, hcfg,
    (hcs2 _ rfl).trans ((reg_of hm1 r12).trans ((eval_ptr rfl 1296).trans (aG hpre 1264).symm)),
    (hcs2 _ rfl).trans (reg_of hm1 r14), (hcs2 _ rfl).trans (reg_of hm1 r15), (hcs2 _ rfl).trans (reg_of hm1 bx),
    fun p hp => ?_, by rw [psOf_congr hps]; exact Cont.start hpre.run, hps, hk2⟩
  · rcases hX q hq with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
  · simp only [headWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
    · rw [show B m + BitVec.ofNat 64 88 = G m + BitVec.ofNat 64 120 from aG hpre _, hkw _ (by decide) (by decide),
        hw1 _ (by decide), l120]
      exact ld 96 (by decide)
    · rw [show B m + BitVec.ofNat 64 104 = G m + BitVec.ofNat 64 136 from aG hpre _, hkw _ (by decide) (by decide),
        hw1 _ (by decide), l136]
      rfl
    · rw [show B m + BitVec.ofNat 64 152 = G m + BitVec.ofNat 64 184 from aG hpre _, hkw _ (by decide) (by decide),
        hw1 _ (by decide), l184]
      rfl
    · rw [show B m + BitVec.ofNat 64 272 = G m + BitVec.ofNat 64 304 from aG hpre _, hkw _ (by decide) (by decide),
        hw1 _ (by decide), l304]
      rfl
    · rw [show B m + BitVec.ofNat 64 1056 = G m + BitVec.ofNat 64 1088 from aG hpre _, hkw _ (by decide) (by decide),
        hw1 _ (by decide), l1088]
      exact ld 64 (by decide)
    · rw [show B m + BitVec.ofNat 64 1064 = G m + BitVec.ofNat 64 1096 from aG hpre _, hkw _ (by decide) (by decide),
        hw1 _ (by decide), l1096]
      exact ld 72 (by decide)
    · rw [show B m + BitVec.ofNat 64 1072 = G m + BitVec.ofNat 64 1104 from aG hpre _, hkw _ (by decide) (by decide),
        hw1 _ (by decide), l1104]
      exact ld 80 (by decide)
    · rw [show B m + BitVec.ofNat 64 1080 = G m + BitVec.ofNat 64 1112 from aG hpre _, hkw _ (by decide) (by decide),
        hw1 _ (by decide), l1112]
      exact ld 88 (by decide)

end

end

end X86.Pilot.StackOpenHead
