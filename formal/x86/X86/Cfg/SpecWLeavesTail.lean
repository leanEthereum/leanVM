module

public import X86.Cfg.SpecWLeavesC
public import X86.Cfg.SpecWLeavesLoop
public meta import X86.Code.F.Leaves_4f5325c5
public meta import X86.Sym
public meta import X86.Pilot.LeavesWalks

/-!
# `leaf::leaves`, every step's writes confined: the copy-out

The pilot's `rStep` (`memcpy` into the frame), `cStep` (the output) over `wstep (Wt m)`; their walks re-run here
(`wRL`, `wCL`).
-/

namespace X86.Pilot.LeavesTail

open X86.Sym X86.Code.F.Leaves_4f5325c5 X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv
  X86.Pilot.LeavesGeo X86.Pilot.LeavesCalls X86.Pilot.LeavesLoop
open X86.Pilot.ReduceMap (red64)

@[expose] public section

sym_walk wRL := run code jumps [] 291 SR

theorem wRL_w : allWithin (run code jumps [] 291 SR) [(0, 0, 1024)] = true := by decide +kernel

theorem wRL_ok : (wRL.S0.reg .rsp == some (.ptr 0 120) && wRL.S0.reg .rbx == some (.ptr 0 544) &&
    keeps wRL.S0 [.r14, .rbp] && wRL.S0.reg .rdi == some dstS && wRL.S0.reg .rsi == some srcS &&
    wRL.S0.reg .rdx == some lenS &&
    (List.range 16).all (fun w => loadSym wRL.S0.mem 0 (544 + 8 * w) 8 == rW (w / 4) (w % 4)) &&
    writesWithin wRL.S0 [(0, 120, 128), (0, 544, 672)]) = true := by decide +kernel

sym_walk wCL := run code jumps [320] 312 SC

theorem wCL_w : allWithin (run code jumps [320] 312 SC) [(1, 0, 128)] = true := by decide +kernel

theorem wCL_ok : (wCL.S0.reg .rsp == some (.ptr 0 128) && keeps wCL.S0 [.rbp] &&
    (List.range 16).all (fun w => loadSym wCL.S0.mem 1 (8 * w) 8 == .load 0 (544 + 8 * w) 8) &&
    writesWithin wCL.S0 [(1, 0, 128)]) = true := by decide +kernel

end

@[expose] public section

section
variable [XHostV]

/-- **Back from `reduce`**: the constant XORed in, `memcpy` of the identities past `min(n, 8)` rows. -/
theorem rStepW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (hR : AR k m st) :
    Eventually (wstep (Wt m)) (AC k m) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hR.base
  have hk := hB.cf.kept
  have hS := sep hpre
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a1 : Apart (FB m) 1024 (selfP m) 64 := fbApart hpre hS.tS.symm
  let E := Env.ofMachine st.data [(FB m, 1024), (selfP m, 64)] (fun _ => 0) (Host.addrOf (k + 312)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hpre.sMap.of_kept hk, hpre.sNw⟩, trivial⟩ (by simp [E, a1])
  have hl0 : ∀ o, o + 8 ≤ 1024 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => loadF rfl hmF ho
  have h0 : Match E (init [1024, 64] [(.rsp, .ptr 0 128), (.rbx, .ptr 0 544)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hR.rsp.trans (eval_ptr rfl 128).symm, hR.rbx.trans (eval_ptr rfl 544).symm,
      trivial⟩ trivial trivial trivial
  have hm : Match E SR st.data := (h0.withAlign (alignF hpre rfl)).withAlias (by
    show st.data.regs.get64 .r15 = _
    rw [hR.r15, Env.base_eq (b := selfP m) (n := 64) rfl]
    exact (BitVec.add_zero _).symm)
  ok_split wRL_ok with r_sp r_bx r_kp r_di r_si r_dx r_out r_ww
  refine walk_thenW hp wRL hwf (by walk_ret)
    (allWithin_box wRL wRL_w (r := 0) (lo := 0) (hi := 1024) rfl (by decide) (covF hpre)) hR.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hB1 : Base0 m st1 := base_walk hpre hB hm1 hwf rfl r_ww (by decide) (by rw [wordsAvoid_cws0]; decide)
    (keeps_reg hm1 r_kp (by simp))
  -- `min(n, 8)`.
  have hz := hR.zr
  have hrow : rowsN m < 2 ^ 64 := (sw m 40).isLt
  have h176 : (Sym.load 0 176 8).eval E = BitVec.ofNat 64 (nN m) := by
    rw [hl0 176 (by decide), cst_at hB (o := 176) (v := BinOp.apply .sub .W64 (sw m 40) (zW m)) (by simp [cws0]),
      toN (zW m), subW _ (by unfold zN at hz; unfold rowsN at hz; omega)]
    rfl
  have hsh := shS_eval (by unfold nN; omega) h176
  have hwn : wn m ≤ 8 := Nat.min_le_right _ _
  have hdst : (dstS).eval E = FB m + BitVec.ofNat 64 (544 + 16 * wn m) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 416) (BinOp.apply .add .W64 ((Sym.ptr 0 128).eval E) (shS.eval E)) = _
    have hp128 : (Sym.ptr 0 128).eval E = FB m + BitVec.ofNat 64 128 := eval_ptr rfl 128
    rw [hsh, hp128]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold wn
    rw [BitVec.add_comm, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega
  have hsrc : (srcS).eval E = onesT + BitVec.ofNat 64 (16 * wn m) := by
    show BinOp.apply .add .W64 (shS.eval E) (Labels.label onesL).toBitVec = _
    rw [hsh]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm]
    rfl
  have hlen : (lenS).eval E = BitVec.ofNat 64 (128 - 16 * wn m) := by
    show BinOp.apply .sub .W64 (BitVec.ofNat 64 128) (shS.eval E) = _
    rw [hsh, show 16 * min (nN m) 8 = 16 * wn m from rfl]
    exact subW _ (by rw [lt64 (by omega)]; omega) |>.trans (by rw [lt64 (by omega)])
  -- The call's arguments.
  have hdi : st1.data.regs.get64 .rdi = FB m + BitVec.ofNat 64 (544 + 16 * wn m) := (hm1.regs .rdi _ r_di).trans hdst
  have hsi : st1.data.regs.get64 .rsi = onesT + BitVec.ofNat 64 (16 * wn m) := (hm1.regs .rsi _ r_si).trans hsrc
  have hdx : (st1.data.regs.get64 .rdx).toNat = 128 - 16 * wn m := by
    rw [(hm1.regs .rdx _ r_dx).trans hlen, lt64 (by omega)]
  have hsp1 : rspOf st1.data = FB m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ r_sp).trans (eval_ptr rfl 120)
  have hk1 := hB1.cf.kept
  have tOn := hS.tOn
  have onN := hpre.onNw
  unfold Apart at tOn
  unfold NoWrap at onN
  have hon : BytesAt st1.data.dmem onesT onesBytes := hpre.onAt.of_sameOutside hB1.fr fun i hi hx => by
    rw [onesBytes_length] at hi
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have eD := fb_add hpre (o := 544 + 16 * wn m) (by omega)
  have eZ := fb_add hpre (o := 80) (by decide)
  have eS : (onesT + BitVec.ofNat 64 (16 * wn m)).toNat = (onesT.toNat + 16 * wn m) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 16 * wn m < 2 ^ 64 by omega)]
  have hz1 : Memcpy.zone st1.data = FB m + BitVec.ofNat 64 80 := by
    unfold Memcpy.zone
    rw [hsp1, show (120 : Nat) = 80 + 40 from rfl, ← fb_off, BitVec.add_sub_cancel]
  have hpre1 : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [Memcpy.dst, Memcpy.src, Memcpy.len, reg, hdi, hsi, hdx, hz1])
    · exact (mapF hpre hk1 (by omega)).1
    · exact (mapF hpre hk1 (by omega)).2
    · have h := Mapped.of_bytesAt (hon.drop (16 * wn m))
      rwa [List.length_drop, onesBytes_length] at h
    · unfold NoWrap; rw [eS]; omega
    · unfold Apart; rw [eD, eS]; omega
    · exact (mapF hpre hk1 (by decide)).1
    · exact (mapF hpre hk1 (by decide)).2
    · unfold Apart; rw [eD, eZ]; omega
    · unfold Apart; rw [eS, eZ]; omega
    · rw [hsp1, fb_add hpre (by decide)]; omega
    · exact hB1.cf.df.trans hpre.df
  refine call_leafW hpc1 hmc hpre1 (fun p h => h.elim
      (fun h => fbW hpre (o := 544 + 16 * wn m) (n := 128 - 16 * wn m)
        (by have : wn m ≤ 8 := Nat.min_le_right _ _; omega) hdi p
        (by have e : Memcpy.len st1.data = 128 - 16 * wn m := hdx; rw [e] at h; exact h))
      (fun h => fbW hpre (o := 80) (n := 40) (by decide) hz1 p h)) fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hby, -, hf, hsv⟩ := hQ
  simp only [Memcpy.dst, Memcpy.src, Memcpy.len, reg, hdi, hsi, hdx, hz1] at hby hf
  have hX : ∀ p, (InRange (FB m + BitVec.ofNat 64 (544 + 16 * wn m)) (128 - 16 * wn m) p ∨
      InRange (FB m + BitVec.ofNat 64 80) 40 p) → InRange (FB m) 1024 p := fun p hp =>
    hp.elim (fun h => inF_fb hpre (by omega) h) (fun h => inF_fb hpre (by decide) h)
  refine ⟨hpc2, rsp_back hsp1 hsp2, (hsv.1 .rbx rfl).trans ((hm1.regs .rbx _ r_bx).trans (eval_ptr rfl 544)),
    (hsv.1 .r14 rfl).trans ((keeps_reg hm1 r_kp (by simp)).trans hR.r14), fun e he c hc => ?_,
    base_call hpre hB1 hsv hf hX fun q hq j hj hx => hx.elim
      (fun h => cws_off hpre (o := 544 + 16 * wn m) (n := 128 - 16 * wn m) (by
        rw [wordsOff, List.all_eq_true]
        intro p hp
        simp only [cws0, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega) (by omega) q hq j hj h)
      (fun h => cws_off hpre (by rw [wordsOff_cws0]; decide) (by decide) q hq j hj h)⟩
  have hzr : ¬ rowsN m ≤ zN m := by omega
  by_cases hew : e < wn m
  · -- A reduced row.
    have hout : word st2.data.dmem (FB m + BitVec.ofNat 64 (544 + 16 * e + 8 * c)) =
        word st1.data.dmem (FB m + BitVec.ofNat 64 (544 + 16 * e + 8 * c)) := hf.word fun i hi hx => by
      have e1 := fb_add hpre (o := 544 + 16 * e + 8 * c) (by omega)
      rcases hx with hx | hx
      · have := inF hpre (by omega) hx
        rw [toNat_add_ofNat _ _ (by omega), e1] at this
        omega
      · have := inF hpre (by decide) hx
        rw [toNat_add_ofNat _ _ (by omega), e1] at this
        omega
    have hr := Match.read hm1 hwf (r := 0) (o := 544 + 8 * (2 * e + c)) (n := 8) rfl (by omega) (by decide)
    rw [beq_iff_eq.mp (List.all_eq_true.mp r_out (2 * e + c) (List.mem_range.mpr (by omega))),
      rW_eval _ _ (Nat.mod_lt _ (by decide))] at hr
    have hw1 := word_of_li hr
    rw [Env.base_eq (b := FB m) (n := 1024) rfl] at hw1
    unfold fwd
    rw [hout, show 544 + 16 * e + 8 * c = 544 + 8 * (2 * e + c) by omega]
    refine hw1.trans ?_
    rw [show (2 * e + c) % 4 % 2 = c by omega, show 544 + 32 * ((2 * e + c) / 4) + 8 * ((2 * e + c) % 4) =
      544 + 16 * e + 8 * c by omega, hl0 _ (by omega), hR.res e he c hc,
      loadIn hpre hB.fr hk (r := 1) rfl hpre.sMap hpre.sNw hS.tS.symm (by omega)]
    have hen : e < nN m := by unfold wn at hew; omega
    unfold leafW
    simp only [hzr, hen, ↓reduceIte]
    rw [dotW_eq m e c 0 hc (by decide),
      dotW_eq m e c 1 hc (by decide), BitVec.xor_comm]
    rfl
  · -- An identity.
    have hmS : Mapped st1.data.dmem (onesT + BitVec.ofNat 64 (16 * wn m)) (128 - 16 * wn m) := by
      have h := Mapped.of_bytesAt (hon.drop (16 * wn m))
      rwa [List.length_drop, onesBytes_length] at h
    have hw2 := word_of_bytesOf hby hmS (mapF hpre (hk1.trans hsv.2.1) (o := 544 + 16 * wn m) (n := 128 - 16 * wn m)
      (by omega)).1 (o := 16 * e + 8 * c - 16 * wn m) (by omega)
    rw [fb_off, ← add_ofNat_add, show 544 + 16 * wn m + (16 * e + 8 * c - 16 * wn m) = 544 + 16 * e + 8 * c by omega,
      show 16 * wn m + (16 * e + 8 * c - 16 * wn m) = 16 * e + 8 * c by omega,
      word_bytesAt hon (by rw [onesBytes_length]; omega), ones_word e he c hc] at hw2
    unfold fwd
    rw [hw2]
    have hen : ¬ e < nN m := by unfold wn at hew; omega
    unfold leafW
    simp only [hzr, hen, ↓reduceIte]

/-- **The result**: the rows copied out, to the exit. -/
theorem cStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hC : AC k m st) :
    Eventually (wstep (Wt m)) (EX k m) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hC.base
  have hk := hB.cf.kept
  have hS := sep hpre
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a1 : Apart (FB m) 1024 (outP m) 128 := fbApart hpre hS.tO.symm
  let E := Env.ofMachine st.data [(FB m, 1024), (outP m, 128)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩, trivial⟩ (by simp [E, a1])
  have h0 : Match E (init [1024, 128] [(.rsp, .ptr 0 128), (.rbx, .ptr 0 544)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hC.rsp.trans (eval_ptr rfl 128).symm, hC.rbx.trans (eval_ptr rfl 544).symm,
      trivial⟩ trivial trivial trivial
  have hm : Match E SC st.data := (h0.withAlign (alignF hpre rfl)).withAlias (by
    show st.data.regs.get64 .r14 = _
    rw [hC.r14, Env.base_eq (b := outP m) (n := 128) rfl]
    exact (BitVec.add_zero _).symm)
  ok_split wCL_ok with c_sp c_kp c_out c_ww
  refine walk_thenW hp wCL hwf (by walk_ret)
    (allWithin_box wCL wCL_w (r := 1) (lo := 0) (hi := 128) rfl (by decide) (covOut hpre)) hC.pc hm
      ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hf := X86.Match.sameOutside_lim hm' hwf c_ww (r := 1) (b := outP m) (sz := 128) rfl hpre.oNw (by decide)
  have hX : ∀ a, (∃ p ∈ [((1 : Nat), (0 : Nat), (128 : Nat))], InRange (outP m + BitVec.ofNat 64 p.2.1)
      (p.2.2 - p.2.1) a) →
      InRange (outP m) 128 a := fun a ⟨p, hp, h⟩ => by
    simp only [List.mem_singleton] at hp
    subst hp
    simpa using h
  have tO := hS.tO
  have oN := hpre.oNw
  unfold Apart at tO
  unfold NoWrap at oN
  refine ⟨hpc', (keeps_reg hm' c_kp (by simp)).trans hB.rbp, hB.cf.keep hf (fun p hp i hi hx => ?_) hm'.df
      (hm'.kept hwf),
    (hB.fr.trans hf).mono fun p hp => hp.elim .inr fun h => .inl (hX p h), fun e he c hc => ?_⟩
  · have hp1 : p.1 ≤ 48 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have h := hX _ hx
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)] at h
    omega
  · have hr := Match.read hm' hwf (r := 1) (o := 16 * e + 8 * c) (n := 8) rfl (by omega) (by decide)
    rw [show 16 * e + 8 * c = 8 * (2 * e + c) by omega,
      beq_iff_eq.mp (List.all_eq_true.mp c_out (2 * e + c) (List.mem_range.mpr (by omega)))] at hr
    have hw1 := word_of_li hr
    rw [Env.base_eq (b := outP m) (n := 128) rfl, ← show 16 * e + 8 * c = 8 * (2 * e + c) by omega,
      loadF rfl hmF (by omega)] at hw1
    rw [hw1, ← Nat.add_assoc]
    exact hC.res e he c hc

end

end

end X86.Pilot.LeavesTail
