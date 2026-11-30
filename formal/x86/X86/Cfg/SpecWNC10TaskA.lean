module

public import X86.Cfg.SpecWNC10Kit
public import X86.Cfg.SpecWNC10Walks

/-!
# `FillCtx::fill`'s pool task, every step's writes confined: the entry and a task's head

The pilot's `entry`, `s39` (`from_elem`'s window: its `out` and stack in the frame, its fresh bytes), `s56`, `s61` over
`wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC10Entry

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Walks X86.Pilot.NC10Model

section
variable [AllocModel] [XHost]

/-- **The entry**: no tasks, the return; else the first task's head. -/
theorem entryW {k : Nat} (hp : Placed code k) (cv : Cv) {m : MachineData} (hpre : Pre m) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st => AtRet cv m st ∨ At39 k cv m (sOf m) st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre
  have cA := hpre.fC
  have cN := hpre.cNw
  have bg := hpre.big
  unfold Apart at cA
  unfold NoWrap at cN
  have hrsp : m.regs.get64 .rsp = G m + BitVec.ofNat 64 384 := (g384 m).symm
  let E := Env.ofMachine m [(G m, 392), (clo m, 96)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨fm, fn⟩, ⟨hpre.cMap, hpre.cNw⟩] [g0, g1, g2, cA, cN]
  have hm : Match E S0 m := by match_with using [S0] [hrsp, clo] [g0]
  ok_split w0_ok with a0cs a0kp a0sp a0144 a0336 a0344 a0352 a0360 a0368 a0376 a0ww a0rg a1kp a1ax a1sp a1r12
    a1r13 a1w160 a1w72 a1w192 a1w184 a1w208 a1w8 a1w200 a1w48 a1w216 a1w240 a1w128 a1w120 a1w136 a1w144 a1w336
    a1w344 a1w352 a1w360 a1w368 a1w376 a1ww a1rg
  walk_openWX hp w0 hwf (allWithin_box w0 w0_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) rfl hm [] []
      as st1 hm1 hc1 hpc1
  · -- No tasks: the return.
    have hse0 : (m.regs.get64 .rdx).toNat ≤ (m.regs.get64 .rsi).toNat := by
      have hc := hc1
      simp +zetaDelta only [CondsOk, AllOf, SBool.eval, Sym.eval, Env.ofMachine_regs, CmpOp.apply, BitVec.ult,
        low_W64, and_true, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      omega
    have hse : eOf m ≤ sOf m := hse0
    refine .done _ (.inl ⟨exit_ret (r := 0) rfl fm (by decide) (by rw [g384]) hpc1,
      exit_rsp hm1 rfl a0sp (by rw [← g384, BitVec.add_assoc]; rfl), ?_, ?_, ?_⟩)
    · exact fun t ht => absurd ht.2 (by have := ht.1; omega)
    · refine (hm1.sameOutside_within hwf a0ww).mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ => g_xt hpre ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> cases hb <;> simp only at h1 h2
      all_goals exact (inRange_iff (by omega_only [g2])).mpr ⟨by omega_only [h1], by omega_only [h2]⟩
    · exact ⟨fun r hr => hm1.calleeSaved a0cs r hr, hm1.kept hwf, hm1.df⟩
  · -- The first task's head.
    have hse0 : (m.regs.get64 .rsi).toNat < (m.regs.get64 .rdx).toNat := by
      have hc := hc1
      simp +zetaDelta only [CondsOk, AllOf, SBool.eval, Sym.eval, Env.ofMachine_regs, CmpOp.apply, BitVec.ult,
        low_W64, and_true, Bool.not_eq_eq_eq_not, decide_eq_true_eq, Bool.not_false] at hc
      omega
    have hse : sOf m < eOf m := hse0
    have e384 : (G m + BitVec.ofNat 64 384).toNat = (G m).toNat + 384 := toNat_add_ofNat _ _ (by omega_only [g2])
    have h384 : WordsAt st1.data.dmem (G m) [(384, word m.dmem (rspOf m))] := by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      refine (keepW (a := G m + BitVec.ofNat 64 384) (hm1.sameOutside_within hwf a1ww)
        (by omega_only [e384, g2])
        fun p ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_).trans (by rw [g384]; rfl)
      rw [e384]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hb <;> simp only at h1 h2 <;>
        omega_only [h1, h2]
    have hL : ∀ o, o + 8 ≤ 96 → (Sym.load 1 o 8).eval E = cw m o := fun o ho => load_eq (r := 1) rfl hpre.cMap ho
    have hsh : (Sym.bin .shl .W64 (.reg .rsi) (.lit 14)).eval E = BitVec.ofNat 64 (16384 * sOf m) := by
      show BinOp.apply .shl .W64 (m.regs.get64 .rsi) (BitVec.ofNat 64 14) = _
      rw [X86.Pilot.HashMany.shlN _ (by decide)]
      congr 1
      unfold sOf reg
      omega
    have hsv := words_walk hm1 hwf (r := 0) (sz' := 392) (by rw [a1rg]; rfl) rfl w0_syms
    simp (disch := decide) only [List.map_cons, List.map_nil, hL, hsh] at hsv
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs] at hsv
    refine .done _ (.inr ⟨hpc1, Nat.le_refl _, hse, by reg_fast [] [], ?_, ?_,
      ⟨WordsAt.sub (WordsAt.append hsv h384) fun p hp => ?_, hm1.df, hm1.kept hwf⟩, ?_,
      fun t' h1 h2 => absurd h2 (by omega)⟩)
    · show st1.data.regs.get64 .r12 = _
      rw [reg_of hm1 a1r12]
      exact ((BitVec.ofNat_toNat 64 (m.regs.get64 .rsi)).trans (BitVec.setWidth_eq _)).symm
    · show st1.data.regs.get64 .r13 = _
      rw [reg_of hm1 a1r13]
      exact hL 0 (by decide)
    · simp only [wsT, wsE, wsX, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, reg, widthP] at hp ⊢
      rcases hp with ((((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl)) | rfl)
      all_goals simp
    · refine (hm1.sameOutside_within hwf a1ww).mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ => g_xt hpre ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hb <;> simp only at h1 h2
      all_goals exact (inRange_iff (by omega_only [g2])).mpr ⟨by omega_only [h1], by omega_only [h2]⟩

end

end X86.Pilot.NC10Entry

namespace X86.Pilot.NC10TaskCall

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10Entry
  X86.Pilot.NC10TaskWalks X86.Pilot.NC10TaskKit

section
variable [AllocModel] [XHost]

/-- **The task head through `vec!`**: `staged`'s buffer fresh, every task row and frame word kept. -/
theorem s39W {k : Nat} (hp : Placed code k) (hfe : SpecWX Alloc.Reg (Labels.label feL) FromElemF64.Pre FromElemF64.Wt
    FromElemF64.Post)
    {cv : Cv} {m : MachineData} (hpre : Pre m) (hal : (rspOf m).toNat % 16 = 8) {t : Nat} (st : MachineState)
    (hT : At39 k cv m t st) : Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => ∃ c p, At56 k cv m t c p st') st := by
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
  walk_openWX hp w39b hwf (allWithin_box w39b w39b_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) hT.pc
      hm [] [] as st1 hm1 hc1 hpc1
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
    refine CallFrame.stepWX hcf1 hpc1 hfe hP
      (fun q hq => hq.elim (fun h => wtIn hpre oNw (by rw [eO]; omega_only [g1]) (by rw [eO]; omega_only []) h)
      fun h => h.elim (fun h => wtIn hpre (wNw.mono (by omega_only [])) (by rw [eW]; omega_only [gW])
        (by rw [eW]; omega_only [gW]) h) fun h => wtNone hk1 h) (X := fun q => InRange (FromElemF64.outOf st1.data) 24
            q ∨
      InRange base size q ∨ InRange (FromElemF64.W st1.data) (stack + 296) q ∨ st1.data.dmem.get? q = none)
      (fun d' hq => ⟨hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2⟩) (fun p hp j hj hx => ?_)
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
    obtain ⟨hlen, hge, hlt, hblk, -, -, hfr, -⟩ := hq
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
    refine ⟨word st2.data.dmem (G m + BitVec.ofNat 64 312), word st2.data.dmem (G m + BitVec.ofNat 64 320), hpc2,
      hT.lo, hT.hi, rsp_back hsp1 hsp2,
      by show st2.data.regs.get64 .rbx = _; rw [hcs2 .rbx rfl]; exact hbx1,
      by show st2.data.regs.get64 .r12 = _; reg_fast [hT.r12] [],
      by show st2.data.regs.get64 .r13 = _; reg_fast [hT.r13] [], ⟨hge, hlt, fun h0 => ?_⟩,
      ⟨WordsAt.append hcf2.words fun q hq => ?_, hcf2.df, hcf2.kept⟩,
      (hT.frame.trans hft).mono fun q h => h.elim id fun h => nc_xt (hNc q h),
      dones_keep hpre hte hT.done hft hNc⟩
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

end X86.Pilot.NC10TaskCall

namespace X86.Pilot.NC10TaskMid

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10Entry
  X86.Pilot.NC10TaskWalks X86.Pilot.NC10TaskKit X86.Pilot.NC10TaskCall

section
variable [AllocModel] [XHost]

/-- **`tasks[t]` read**: its chunks and their count. -/
theorem s56W {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) {t : Nat} {c p : BitVec 64}
    (st : MachineState) (hT : At56 k cv m t c p st) : Eventually (wstepX Alloc.Reg (Wt m)) (At61 k cv m t c p) st := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre
  obtain ⟨e1, e2, e3⟩ := tv_nat hpre hT.hi
  have hk : Kept m.dmem st.data.dmem := hT.cf.kept
  have fT := hpre.fT
  unfold Apart at fT
  have hte : t ≤ eOf m := Nat.le_of_lt hT.hi
  obtain ⟨tM, tN⟩ := part_ok hpre.tMap hpre.tNw hk (b := tv m t) (n := 24) (by omega_only [e1])
    (by omega_only [e1, e3])
  let E := Env.ofMachine st.data [(G m, 392), (tv m t, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨fm.of_kept hk, fn⟩, ⟨tM, tN⟩] [g0, g1, g2, fT, e1, e3]
  have hm : Match E S56a st.data := by match_with using [S56a] [hT.rsp, hT.rbx] [g0, g1, g2]
  have hL : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word m.dmem (tv m t + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq (r := 1) rfl tM ho).trans (tv_word hpre hT.hi hT.frame ho)
  have hl16 := hL 16 (by decide)
  have hn0 : (word m.dmem (tv m t + BitVec.ofNat 64 16)).toNat ≠ 0 := hpre.nchPos t ⟨hT.lo, hT.hi⟩
  ok_split w56a_ok with a0kp a0bp a0sp a0mem a1kp a1ax a1bp a1sp a1w24 a1ww a1rg
  walk_openWX hp w56a hwf (allWithin_box w56a w56a_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) hT.pc
      hm [hl16] [hn0] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hfw := frR hm1 hwf a1ww (r := 0) rfl rfl
  have hw24 : word st1.data.dmem (G m + BitVec.ofNat 64 24) = chP m t := by
    rw [hm1.word hwf (r := 0) (sz := 392) (by rw [a1rg]; rfl) rfl (by decide), a1w24]
    exact hL 8 (by decide)
  refine .done _ ⟨hpc1, hT.lo, hT.hi, by reg_fast [hT.rsp] [], ?_, ?_,
    by show st1.data.regs.get64 .r12 = _; reg_fast [hT.r12] [],
    by show st1.data.regs.get64 .r13 = _; reg_fast [hT.r13] [],
    NC10TaskKit.Stg.keep hT.stg hk1 (live_walk hpre (by decide) hfw),
    ⟨WordsAt.append (WordsAt.walk1 hT.cf.words hm1 hwf a1ww (r := 0) (sz := 392) rfl
      (by simp [wordsAvoid, wsV, wsT, wsE, wsX]) (by decide))
      fun q hq => by
        simp only [List.mem_singleton] at hq
        subst hq
        exact hw24, hm1.df.trans hT.cf.df, hT.cf.kept.trans hk1⟩,
    (hT.frame.trans hfw).mono fun q h => h.elim id fun h => nc_xt (nc_frR hpre (by decide) h),
    dones_keep hpre hte hT.done hfw fun q h => nc_frR hpre (by decide) h⟩
  · show st1.data.regs.get64 .rax = _
    rw [reg_of hm1 a1ax]
    exact hL 8 (by decide)
  · show st1.data.regs.get64 .rbp = _
    rw [reg_of hm1 a1bp]
    exact hl16

/-- **Column 0's length decides**: the tail for an empty task, else stage 0's head. -/
theorem s61W {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) {t : Nat} {c p : BitVec 64}
    (st : MachineState) (hT : At61 k cv m t c p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At86 k cv m t 0 c p st' ∨ AtTail k cv m t c p st') st := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre
  have ht : InT m t := ⟨hT.lo, hT.hi⟩
  have hk : Kept m.dmem st.data.dmem := hT.cf.kept
  have fC := hpre.fCh t ht
  have cN := hpre.chNw t ht
  have n0 := hpre.nchPos t ht
  have big := hpre.big
  unfold Apart at fC
  unfold NoWrap at cN
  have hte : t ≤ eOf m := Nat.le_of_lt hT.hi
  obtain ⟨cM, cNw⟩ := part_ok (hpre.chMap t ht) (hpre.chNw t ht) hk (b := chP m t) (n := 16) (Nat.le_refl _)
    (by omega_only [n0])
  let E := Env.ofMachine st.data [(G m, 392), (chP m t, 16)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨fm.of_kept hk, fn⟩, ⟨cM, cNw⟩] [g0, g1, g2, fC, cN, n0]
  have hm : Match E S61 st.data := by match_with using [S61] [hT.rsp, hT.rax] [g0, g1, g2]
  have hl8 : E.load 1 8 8 = word m.dmem (chP m t + BitVec.ofNat 64 8) :=
    (load_eq (r := 1) rfl cM (by decide)).trans (chunks_word hpre ht hte hT.frame (by omega_only [n0]))
  have hlen : lenOf m t = (word m.dmem (chP m t + BitVec.ofNat 64 8)).toNat := rfl
  have hW : ∀ o v, (o, v) ∈ wsV m t c p ++ [(24, chP m t)] → E.load 0 o 8 = v := fun o v h =>
    (load_eq (r := 0) rfl (fm.of_kept hk) (wsV24_off h)).trans (hT.cf.words _ h)
  ok_split w61_ok with b0kp b0sp b0w176 b0ww b0rg b1kp b1ax b1bp b1sp b1rg b1ww
  walk_openWX hp w61 hwf (allWithin_box w61 w61_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) hT.pc hm
      [] [] as st1 hm1 hc1 hpc1
  · have hz : (word m.dmem (chP m t + BitVec.ofNat 64 8)).toNat = 0 := by leaf_only hc1 [hl8] []
    have hfw := frR hm1 hwf b0ww (r := 0) rfl rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    refine .done _ (.inr ⟨hpc1, hT.lo, hT.hi, by reg_fast [hT.rsp] [],
      by show st1.data.regs.get64 .r12 = _; reg_fast [hT.r12] [],
      by show st1.data.regs.get64 .r13 = _; reg_fast [hT.r13] [],
      NC10TaskKit.Stg.keep hT.stg hk1 (live_walk hpre (by decide) hfw),
      ⟨WordsAt.sub (WordsAt.walk1 hT.cf.words hm1 hwf b0ww (r := 0) (sz := 392) rfl
        (by simp [wordsAvoid, wsV, wsT, wsE, wsX]) (by decide)) fun q hq => ?_, hm1.df.trans hT.cf.df,
        hT.cf.kept.trans hk1⟩,
      (hT.frame.trans hfw).mono fun q h => h.elim (xt_mono (by omega_only [])) fun h =>
        nc_xt (nc_frR hpre (by decide) h), fun t' h1 h2 => ?_⟩)
    · simp only [wsL, wsV, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr (.inl h)))
    · rcases Nat.lt_or_ge t' t with h3 | h3
      · exact dones_keep hpre hte hT.done hfw (fun q h => nc_frR hpre (by decide) h) t' h1 h3
      · have e : t' = t := by omega_only [h2, h3]
        subst e
        exact fun _ _ i _ hl => absurd hl (by rw [hlen, hz]; omega_only [])
  · have hnz : (word m.dmem (chP m t + BitVec.ofNat 64 8)).toNat ≠ 0 := by leaf_only hc1 [hl8] []
    have hfw := frR hm1 hwf b1ww (r := 0) rfl rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hsv := words_walk hm1 hwf (r := 0) (sz' := 392) (by rw [b1rg]; rfl) rfl w61_syms
    simp only [List.map_cons, List.map_nil] at hsv
    have hbp : BinOp.apply .add .W64 (E.load 0 24 8) (BinOp.apply .shl .W64 (E.regs .rbp) (BitVec.ofNat 64 4)) =
        chP m t + BitVec.ofNat 64 (16 * nch m t) := by
      rw [hW 24 (chP m t) (by simp), show E.regs .rbp = _ from hT.rbp, rbp_eq]
      rfl
    have h2 : WordsAt st1.data.dmem (G m) [(168, BitVec.ofNat 64 t), (32, chP m t + BitVec.ofNat 64 (16 * nch m t)),
        (80, BitVec.ofNat 64 (16384 * t + 256 * 0)), (112, BitVec.ofNat 64 (512 * 0)),
        (16, BitVec.ofNat 64 (64 * widthOf m)), (88, p), (152, BitVec.ofNat 64 (4096 * t)),
        (176, BitVec.ofNat 64 (nst m t))] := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hsv (168, (Sym.reg .r12).eval E) (by simp)).trans hT.r12
      · exact (hsv (32, (Sym.bin .add .W64 (.load 0 24 8) (.bin .shl .W64 (.reg .rbp) (.lit 4))).eval E)
          (by simp)).trans hbp
      · exact (hsv (80, (Sym.load 0 72 8).eval E) (by simp)).trans
          ((hW 72 (BitVec.ofNat 64 (16384 * t)) (by simp [wsV, wsT])).trans (by rw [Nat.mul_zero, Nat.add_zero]))
      · exact (hsv (112, (Sym.lit 0).eval E) (by simp)).trans rfl
      · exact (hsv (16, (Sym.load 0 328 8).eval E) (by simp)).trans (hW 328 _ (by simp [wsV]))
      · exact (hsv (88, (Sym.load 0 320 8).eval E) (by simp)).trans (hW 320 _ (by simp [wsV]))
      · refine (hsv (152, (Sym.bin .shl .W64 (.reg .r12) (.lit 12)).eval E) (by simp)).trans ?_
        show BinOp.apply .shl .W64 (E.regs .r12) (BitVec.ofNat 64 12) = _
        rw [show E.regs .r12 = _ from hT.r12, X86.Pilot.HashMany.shlN _ (by decide), BitVec.toNat_ofNat]
        congr 1
        omega_only [big, hT.hi]
      · refine (hsv (176, (nstS (.load 1 8 8)).eval E) (by simp)).trans ?_
        rw [nstS_eval, show (Sym.load 1 8 8).eval E = E.load 1 8 8 from rfl, hl8]
        rfl
    refine .done _ (.inl ⟨hpc1, hT.lo, hT.hi, by unfold nst; omega_only [hnz, hlen], by reg_fast [hT.rsp] [],
      by show st1.data.regs.get64 .rax = _; rw [reg_of hm1 b1ax]; rfl,
      by show st1.data.regs.get64 .r12 = _; reg_fast [hT.r12] [],
      by show st1.data.regs.get64 .r13 = _; reg_fast [hT.r13] [],
      by show st1.data.regs.get64 .rbp = _; rw [reg_of hm1 b1bp]; exact hbp,
      NC10TaskKit.Stg.keep hT.stg hk1 (live_walk hpre (by decide) hfw),
      ⟨wsJ0_of (WordsAt.walk1 hT.cf.words hm1 hwf b1ww (r := 0) (sz := 392) rfl
        (by simp [wordsAvoid, wsV, wsT, wsE, wsX]) (by decide)) h2, hm1.df.trans hT.cf.df, hT.cf.kept.trans hk1⟩,
      (hT.frame.trans hfw).mono fun q h => h.elim (xt_mono (by omega_only [])) fun h =>
        nc_xt (nc_frR hpre (by decide) h),
      dones_keep hpre hte hT.done hfw fun q h => nc_frR hpre (by decide) h,
      fun _ _ i hi _ => absurd hi (by omega_only [])⟩)

end

end X86.Pilot.NC10TaskMid

end
