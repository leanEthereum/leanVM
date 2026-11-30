module

public import X86.Pilot.NC10Program
public import X86.Pilot.NC10RgSnap
public import X86.Pilot.NC10RgFromElem

/-!
# `New_call_10`: the registry through `vec!`

`NC10TaskCall.s39` again over `from_elem`'s `FromElemF64.PostRg`: the entries of the entry kept (`PostLv`), every
other entry but the new buffer's kept or gone, so every entry is the entry's or `staged`'s.
-/

namespace X86.Pilot.NC10Rg

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10Entry
  X86.Pilot.NC10TaskWalks X86.Pilot.NC10TaskKit X86.Pilot.NC10TaskCall X86.Pilot.RegSnap

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The task head through `vec!`**, the registry's entries of the entry kept, `staged`'s added. -/
theorem s39Rg {k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemF64.Pre FromElemF64.PostRg)
    {cv : Cv} {m : MachineData} (hpre : Pre m) (hal : (rspOf m).toNat % 16 = 8) {t : Nat} (st : MachineState)
    (hT : At39 k cv m t st) (hw : 0 < widthOf m) (hrk : RK m.dmem st.data.dmem) (hsub : Sub0 m.dmem st.data.dmem) :
    Eventually (stepX) (fun st' => ∃ c p, At56 k cv m t c p st' ∧ RK m.dmem st'.data.dmem ∧
      Sub m.dmem p st'.data.dmem) st := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre
  have hk : Kept m.dmem st.data.dmem := hT.cf.kept
  have wN := hpre.wNw
  have fW := hpre.fW
  have fR := hpre.fR
  have bN := (base_nw : NoWrap base size)
  have big := hpre.big
  have wB := hpre.wBig
  unfold NoWrap at wN bN
  unfold Apart at fW fR
  have hte : t ≤ eOf m := Nat.le_of_lt hT.hi
  let E := Env.ofMachine st.data [(G m, 392), (widthP m, 8)] (fun _ => 0) (Host.addrOf (k + 56)).toBitVec
  have hwf : E.WF := by
    env_with [⟨fm.of_kept hk, fn⟩, ⟨hpre.wMap.of_kept hk, hpre.wNw⟩] [g0, g1, g2, fW, wN]
  have hm : Match E S39b st.data := by match_with using [S39b] [hT.rsp, hT.r13] [g0, g1, g2]
  have hL : ∀ o v, (o, v) ∈ wsT m t → E.load 0 o 8 = v := fun o v h =>
    (load_eq (r := 0) rfl (fm.of_kept hk) (by have := wsT_off h; omega)).trans (hT.cf.words _ h)
  have h136 : E.load 0 136 8 = 1#64 := (hL 136 _ (by simp [wsT, wsE])).trans hpre.csz
  have h12 : E.regs .r12 = BitVec.ofNat 64 t := hT.r12
  ok_split w39b_ok with b1kp b1bx b1si b1di b1sp b1ww b1rg
  walk_open hp w39b hwf hT.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hcl : c39.eval E = true := hc1.1
    rw [c39_false h136 (hL 128 (cw m 88) (by simp [wsT, wsE])) h12
      (by have := hpre.eLe; have := hT.hi; unfold tlenOf at *; omega)]
      at hcl
    exact absurd hcl (by decide)
  · have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 0 := by reg_fast [] []
    have hsp1' : (rspOf st1.data).toNat = (G m).toNat := by rw [hsp1, BitVec.add_zero]
    have hdi1 : st1.data.regs.get64 .rdi = G m + BitVec.ofNat 64 312 := by reg_fast [] []
    have hw0 := width_word hpre hte hT.frame
    have hsi1 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (64 * widthOf m) := by
      rw [reg_of hm1 b1si]
      show BinOp.apply .shl .W64 (E.load 1 0 8) (BitVec.ofNat 64 6) = _
      rw [load_eq (r := 1) rfl (hpre.wMap.of_kept hk) (by decide), BitVec.add_zero, hw0,
        X86.Pilot.HashMany.shlN _ (by decide)]
      unfold widthOf
      congr 1
      omega
    have hbx1 : st1.data.regs.get64 .rbx = tv m t := by
      rw [reg_of hm1 b1bx]
      show BinOp.apply .add .W64 (E.load 0 120 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (BinOp.apply .mul .W64 (E.regs .r12) (E.load 0 136 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64
        (E.regs .r12) (E.load 0 136 8)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [h136, h12, hL 120 (cw m 72) (by simp [wsT, wsE]), rbx_eq]
      rfl
    have hcf1 : CallFrame m (G m) (wsT m t) st1.data :=
      CallFrame.walk1 hT.cf hm1 hwf b1ww (r := 0) (sz := 392) rfl
        (by simp [wordsAvoid, wsT, wsE, wsX]) (by decide)
    have gW := g1
    unfold WIN at gW
    have eW : (FromElemF64.W st1.data).toNat = (G m).toNat - (stack + 296) := by
      unfold FromElemF64.W
      rw [toNat_below (by rw [hsp1']; omega_only [gW]), hsp1']
    have eO : (FromElemF64.outOf st1.data).toNat = (G m).toNat + 312 := by
      unfold FromElemF64.outOf
      rw [show reg st1.data .rdi = _ from hdi1, toNat_add_ofNat _ _ (by omega_only [g2])]
    obtain ⟨wM, wNw⟩ := part_ok hpre.fMap hpre.fNw hk1 (b := FromElemF64.W st1.data) (n := stack + 304)
      (by rw [eW]; omega_only [gW]) (by rw [eW]; omega_only [gW, g1])
    obtain ⟨oM, oNw⟩ := part_ok hpre.fMap hpre.fNw hk1 (b := FromElemF64.outOf st1.data) (n := 24)
      (by rw [eO]; omega_only [g1]) (by rw [eO]; omega_only [g1])
    have hP : FromElemF64.Pre st1.data := by
      refine ⟨by rw [hsp1']; omega_only [gW], by rw [hsp1']; omega_only [g0, hal], wM, wNw,
        by unfold Apart; rw [eW]; omega_only [fR, gW, g1], oM, oNw, by unfold Apart; rw [eW, eO]; omega_only [gW],
        by unfold Apart; rw [eO]; omega_only [fR, g1], ?_,
        hm1.df.trans (hT.cf.df.trans hpre.df)⟩
      unfold FromElemF64.nOf
      rw [show reg st1.data .rsi = _ from hsi1, BitVec.toNat_ofNat]
      omega_only [wB]
    have wNw' := wNw
    have oNw' := oNw
    unfold NoWrap at wNw' oNw'
    refine CallFrame.step hcf1 hpc1 hfe hP (X := fun q => InRange (FromElemF64.outOf st1.data) 24 q ∨
      InRange base size q ∨ InRange (FromElemF64.W st1.data) (stack + 296) q ∨ st1.data.dmem.get? q = none)
      (fun d' hq => ⟨hq.1.1.2.2.2.2.2.2.1, hq.1.1.2.2.2.2.2.2.2⟩) (fun p hp j hj hx => ?_)
      fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
    · have ho := wsT_off hp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with h | h | h | h
      · exact g_not hpre (by omega_only [ho, hj]) oNw (by rw [eO]; omega_only [ho, hj]) h
      · exact g_reg hpre (by omega_only [ho, hj]) h
      · exact g_not hpre (by omega_only [ho, hj]) (wNw.mono (by omega_only [])) (by rw [eW]; omega_only [ho, hj, gW]) h
      · have := (fm.of_kept hk1) (p.1 + j) (by omega_only [ho, hj])
        rw [h] at this
        exact absurd this (by decide)
    obtain ⟨⟨⟨hlen, hge, hlt, hblk, -, -, hfr, -⟩, hlvK⟩, -, htri⟩ := hq
    have hO : FromElemF64.outOf st1.data = G m + BitVec.ofNat 64 312 := hdi1
    have hn : FromElemF64.nOf st1.data = 64 * widthOf m := by
      unfold FromElemF64.nOf
      rw [show reg st1.data .rsi = _ from hsi1, BitVec.toNat_ofNat]
      omega_only [wB]
    have hc : FromElemF64.capO st1.data st2.data = (word st2.data.dmem (G m + BitVec.ofNat 64 312)).toNat := by
      unfold FromElemF64.capO ExtKit.capW
      rw [hO]
    have hpp : FromElemF64.ptrO st1.data st2.data = word st2.data.dmem (G m + BitVec.ofNat 64 320) := by
      unfold FromElemF64.ptrO ExtKit.ptrW
      rw [hO, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hn, hc] at hge
    rw [hc] at hlt
    rw [hc, hpp] at hblk
    have none_of : ∀ q, st1.data.dmem.get? q = none → m.dmem.get? q = none := fun q h => by
      cases hq : m.dmem.get? q with
      | none => rfl
      | some x =>
        have := hk1 q (by rw [hq]; rfl)
        rw [h] at this
        exact absurd this (by decide)
    have hNc : ∀ q, ((∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat))], (G m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (G m).toNat + p.2.2) ∨ (InRange (FromElemF64.outOf st1.data) 24 q ∨ InRange base size q ∨
        InRange (FromElemF64.W st1.data) (stack + 296) q ∨ st1.data.dmem.get? q = none)) → Nc m q := by
      rintro q (h | h | h | h | h)
      · exact nc_frR hpre (by decide) h
      · exact nc_in hpre oNw (by rw [eO]; omega_only [g1]) (by rw [eO]; omega_only []) h
      · exact .inr (.inl h)
      · exact nc_in hpre (wNw.mono (by omega_only [])) (by rw [eW]; omega_only [gW]) (by rw [eW]; omega_only [gW]) h
      · exact .inr (.inr (none_of q h))
    have hft := (frR hm1 hwf b1ww (r := 0) rfl rfl).trans hfr
    have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
      live_walk hpre (by decide) (frR hm1 hwf b1ww (r := 0) rfl rfl)
    have hc0 : (word st2.data.dmem (G m + BitVec.ofNat 64 312)).toNat ≠ 0 := by omega
    obtain ⟨-, hF, -⟩ := hblk hc0
    have hp1 : st1.data.dmem.get? (word st2.data.dmem (G m + BitVec.ofNat 64 320)) = none := by
      have := hF.2.1 0 (by omega)
      rwa [BitVec.add_zero] at this
    have hrk2 : RK m.dmem st2.data.dmem := fun q hq0 => by
      have hq1 := hk1 q hq0
      have hqp : q ≠ FromElemF64.ptrO st1.data st2.data := fun e => by
        rw [e, hpp, hp1] at hq1
        exact absurd hq1 (by decide)
      rw [hlvK q (fun _ => hqp) hq1, hl1 q]
      exact hrk q hq0
    have hsub2 : Sub m.dmem (word st2.data.dmem (G m + BitVec.ofNat 64 320)) st2.data.dmem := fun q n e => by
      by_cases hqp : q = FromElemF64.ptrO st1.data st2.data
      · exact .inr (hqp.trans hpp)
      · rcases htri q hqp with h0 | h1
        · rw [h0] at e
          exact absurd e (by simp)
        · rw [h1, hl1 q] at e
          exact .inl (hsub q n e)
    refine ⟨word st2.data.dmem (G m + BitVec.ofNat 64 312), word st2.data.dmem (G m + BitVec.ofNat 64 320),
      ⟨hpc2, hT.lo, hT.hi, rsp_back hsp1 hsp2,
      by show st2.data.regs.get64 .rbx = _; rw [hcs2 .rbx rfl]; exact hbx1,
      by show st2.data.regs.get64 .r12 = _; reg_fast [hT.r12] [],
      by show st2.data.regs.get64 .r13 = _; reg_fast [hT.r13] [], ⟨hge, hlt, fun h0 => ?_⟩,
      ⟨WordsAt.append hcf2.words fun q hq => ?_, hcf2.df, hcf2.kept⟩,
      (hT.frame.trans hft).mono fun q h => h.elim id fun h => nc_xt (hNc q h),
      dones_keep hpre hte hT.done hft hNc⟩, hrk2, hsub2⟩
    · obtain ⟨hp0, ⟨fnw, fnone, fmap, fap⟩, hlive⟩ := hblk fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
      rw [Nat.mul_comm] at fnw fnone fmap fap hlive
      exact ⟨hp0, fnw, fmap, fap, fun i hi => none_of _ (fnone i hi), hlive⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rfl
      · rfl
      · rw [hO, BitVec.add_assoc, ← BitVec.ofNat_add] at hlen
        exact hlen.trans hsi1


end

end

end X86.Pilot.NC10Rg
