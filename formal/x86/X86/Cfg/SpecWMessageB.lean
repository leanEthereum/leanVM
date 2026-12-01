module

public import X86.Cfg.SpecWMessageA

/-!
# The pool task of `constraints::message_joined`, every step's writes confined: the tasks

The pilot's `tstep`, `mstep`, `sstep`, `nstep` over `wstep (Wt m)`: the walks write the frame (`covF`), `memset`
and `partial` a part of it (`frW`).
-/

namespace X86.Pilot.MessageSteps3

open X86.Sym X86.Code.F.New_call_9c1f59df X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2

@[expose] public section

section
variable [XHostV]

/-- **A task's head**: the accumulators zeroed by `memset`. -/
theorem tstepW {k : Nat} (hp : Placed code k) (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    {m : MachineData} (hpre : Pre m) {i t : Nat} (st : MachineState) (hT : T52 k m i t st) :
    Eventually (wstep (Wt m)) (M59 k m i t) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hT.tk
  obtain ⟨hwf, hm⟩ := envF hpre hK.bs.cf.kept hT.rsp (Host.addrOf (k + 59)).toBitVec
  ok_split wT_0 with hdi hsi hdx hbx hsp hbp hww hrg
  refine walk_thenW hp wT hwf (by walk_ret)
    (allWithin_box wT wT_w (r := 0) (lo := 0) (hi := 2144) rfl (by decide) (covF hpre)) hT.pc hm ⟨fun st1 ⟨hm1, _,
        hpc1⟩ => ?_, trivial⟩
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hK1 := tkb_keep hpre hK hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df (hm1.kept hwf)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 152 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 152)
  have hdi1 : Memset.dst st1.data = G m + BitVec.ofNat 64 1344 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 1344)
  have hk1 : Kept m.dmem st1.data.dmem := hK1.bs.cf.kept
  have hz1 : Memset.zone st1.data = G m + BitVec.ofNat 64 112 := by
    unfold Memset.zone
    rw [hsp1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, g_add hpre (by decide), g_add hpre (by decide), BitVec.toNat_ofNat]
    omega
  have hlen : Memset.len st1.data = 768 := by
    unfold Memset.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]; rfl
  have hbyte : Memset.byte st1.data = 0 := by
    unfold Memset.byte; rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi]
    show byteOf (BitVec.ofNat 64 0) 0 = 0
    decide
  obtain ⟨hmG, hnG⟩ := mapG hpre hk1
  have hd := frame_part hmG hnG (Kept.refl _) (o := 1344) (n := 768) (by decide) (by decide)
  have hzz := frame_part hmG hnG (Kept.refl _) (o := 112) (n := 48) (by decide) (by decide)
  have hP : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlen, hdi1]; exact hd.1
    · rw [hlen, hdi1]; exact hd.2
    · rw [hz1]; exact hzz.1
    · rw [hz1]; exact hzz.2
    · rw [hlen, hdi1, hz1]; exact frame_apart hnG (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hsp1, g_add hpre (by decide)]; omega
    · exact hm1.df.trans (hK.bs.cf.df.trans hpre.df)
  have hX : ∀ p, (InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p) →
      FrL m [(1344, 2112), (112, 152)] p := by
    rintro p (h | h)
    · rw [hlen, hdi1] at h
      exact frL_mono (by simp) (frL_of_inRange (by omega) (by decide) h)
    · rw [hz1] at h
      exact frL_mono (by simp) (frL_of_inRange (by omega) (by decide) h)
  refine CallFrame.stepW hK1.bs.cf hpc1 hms hP
    (fun p h => frW hpre (by decide) (hX p h)) (X := FrL m [(1344, 2112), (112, 152)])
    (fun d' hq => ⟨hq.2.2.1.mono hX, hq.2.2.2⟩) (ws_notFr hpre (by decide)) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hbytes, -, hf2', hsv2⟩ := hq
  have hf2 := hf2'.mono hX
  have hK2 := tkb_keep hpre hK1 hf2 (by decide) (by decide) (hcs2 .rbp rfl) hsv2.2.2 hsv2.2.1
  refine ⟨hpc2, hK2, by rw [rsp_back hsp1 hsp2], (hcs2 .rbx rfl).trans ((hm1.regs .rbx _ hbx).trans hT.rax), ?_⟩
  intro e he el hel c hc q hq
  rw [hlen, hdi1, hbyte] at hbytes
  have hz := zero_of_bytesOf hbytes (hd.1.of_kept hsv2.2.1)
  have := accOff_lt hel hc hq
  rw [show G m + BitVec.ofNat 64 (1344 + 256 * e + accOff el c q) =
    G m + BitVec.ofNat 64 1344 + BitVec.ofNat 64 (256 * e + accOff el c q) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]]
  refine (word_zero ((hd.1.of_kept hsv2.2.1).shift (by omega)) fun j hj => ?_).trans rfl
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hz _ (by omega)

/-- **Back from `memset`**: the task's first vector's head, or past the task when it has none. -/
theorem mstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t : Nat} (st : MachineState)
    (hM : M59 k m i t st) :
    Eventually (wstep (Wt m)) (fun st' => B90 k m i t (bS m t) st' ∨ S402 k m i t st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hM.tk
  have hi : i ≤ eOf m := Nat.le_of_lt hK.lt
  have hB := hK.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmS := ro_map hB hpre.svC
  have hmF := ro_map hB hpre.fC
  have hmW := ro_map hB hpre.wC
  have a1 := ro_apart hpre hpre.svC
  have a2 := ro_apart hpre hpre.fC
  have a3 := ro_apart hpre hpre.wC
  have a4 := hpre.svf
  have a5 := hpre.svw
  have a6 := hpre.fwd
  let E := Env.ofMachine st.data [(G m, 2144), (svP m, 24), (fP m, 72), (fw m 0, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmS, hpre.svC.nw⟩, ⟨hmF, hpre.fC.nw⟩, ⟨hmW, hpre.wC.nw⟩, trivial⟩
    (by simp [E, a1, a2, a3, a4, a5, a6])
  have hm : Match E SM st.data := by
    have h0 : Match E (init [2144, 24, 72, 8] [(.rsp, .ptr 0 160)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hM.rsp.trans (eval_ptr rfl 160).symm, trivial⟩ trivial trivial
        trivial
    refine (((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)
    · exact alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl (hB.cst (200, svP m) (by simp [cstW]))
    · exact alias_ld (r0 := 1) (r := 2) rfl hmS (by decide) rfl (ro_word hpre hi hB hpre.svC (o := 16) (by decide))
    · exact alias_ld (r0 := 2) (r := 3) rfl hmF (by decide) rfl (ro_word hpre hi hB hpre.fC (o := 0) (by decide))
  have hld : ∀ o, o + 8 ≤ 2144 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hl3 : (Sym.load 3 0 8).eval E = widthW m := by
    have h0 := ro_word hpre hi hB hpre.wC (o := 0) (by decide)
    simp only [BitVec.add_zero] at h0
    rw [show (Sym.load 3 0 8).eval E = E.load 3 0 8 from rfl, load_eq rfl hmW (by decide), BitVec.add_zero, h0]
    rfl
  have hl216 : (Sym.load 2 16 8).eval E = fw m 16 :=
    (load_eq (r := 2) rfl hmF (by decide)).trans (ro_word hpre hi hB hpre.fC (o := 16) (by decide))
  have hl116 : (Sym.load 1 16 8).eval E = fP m :=
    (load_eq (r := 1) rfl hmS (by decide)).trans (ro_word hpre hi hB hpre.svC (o := 16) (by decide))
  have h320 : (Sym.load 0 320 8).eval E = chunkW m := (hld 320 (by decide)).trans (hK.it (320, chunkW m)
      (by simp [itW]))
  have h312 : (Sym.load 0 312 8).eval E = vecW m := (hld 312 (by decide)).trans (hK.it (312, vecW m) (by simp [itW]))
  have hrbx : (Sym.reg .rbx).eval E = BitVec.ofNat 64 t := hM.rbx
  have hbs : bsS.eval E = BitVec.ofNat 64 (bS m t) := by
    show BinOp.apply .mul .W64 _ _ = _
    rw [h320, hrbx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.mul_comm, bS, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hend : endS.eval E = BitVec.ofNat 64 (bE m t) := by
    have hc1 : c1S.eval E = BitVec.ofNat 64 (t + 1) * chunkW m := by
      show BinOp.apply .mul .W64 _ (BinOp.apply .add .W64 _ _) = _
      rw [h320, hrbx]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.mul_comm, show (Sym.lit 1).eval E = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    show (if CmpOp.apply .ult .W64 _ _ = true then _ else _) = _
    rw [h312, hc1]
    simp only [CmpOp.apply, low_W64]
    rw [minA]
    rfl
  have hcond : ∀ b : Bool, cM.eval E = b → (b = true ↔ bE m t ≤ bS m t) := by
    intro b hb
    simp only [cM, SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, hbs, hend]
    have h1 : bE m t < 2 ^ 64 := by unfold bE; have := (vecW m).isLt; unfold vecs; omega
    have h2 : bS m t < 2 ^ 64 := (BitVec.ofNat 64 t * chunkW m).isLt
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt h2]
  have hacc : ∀ (st1 : MachineState) (lim : List (Nat × Nat)), SameOutside st.data.dmem st1.data.dmem (FrL m lim) →
      avoidL accO lim = true → AccAt m t (fun _ => 0) st1.data.dmem :=
    fun st1 lim hf hav => acc_keep (by omega) hM.acc hf hav
  refine walk_thenW hp wM hwf (by walk_ret)
    (allWithin_box wM wM_w (r := 0) (lo := 0) (hi := 2144) rfl (by decide) (covF hpre)) hM.pc hm ⟨fun st1 ⟨hm1, hc1,
        hpc1⟩ => .done _ (.inr ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · ok_split wM_0 with hsp hbp h360 h336 hww hrg
    have hle := (hcond _ hc1.1).mp rfl
    have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
    have hK1 := tkb_keep hpre hK hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df
      (hm1.kept hwf)
    have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wM.S0.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 2144) (by rw [hrg]; rfl) rfl ho
    refine ⟨hpc1, hK1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), fun p hp => ?_, ?_⟩
    · simp only [tkW, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hK1.w208
      · dsimp only
        rw [hw 336 (by decide), h336]
        show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) _ = _
        rw [hM.rbx]
        simp only [BinOp.apply, low_W64, ext_W64]
        exact (BitVec.ofNat_add t 1).symm
      · dsimp only
        rw [hw 360 (by decide), h360, hend]
    · rw [show bE m t - bS m t = 0 by omega]
      exact hacc st1 _ hf1 (by decide)
  · ok_split wM_1 with hsp hbp hcx hdi h360 h336 h192 h344 h240 h248 h352 h216 hww hrg
    have hlt : bS m t < bE m t := by
      have := hcond _ hc1.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
    have hK1 := tkb_keep hpre hK hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df
      (hm1.kept hwf)
    have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wM.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 2144) (by rw [hrg]; rfl) rfl ho
    refine ⟨hpc1, ⟨hK1, Nat.le_refl _, hlt, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩,
      (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), (hm1.regs .rcx _ hcx).trans hbs,
      (hm1.regs .rdi _ hdi).trans hl3, ?_⟩
    · simp only [tkW, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hK1.w208
      · dsimp only
        rw [hw 336 (by decide), h336]
        show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) _ = _
        rw [hM.rbx]
        simp only [BinOp.apply, low_W64, ext_W64]
        exact (BitVec.ofNat_add t 1).symm
      · dsimp only
        rw [hw 360 (by decide), h360, hend]
    · simp only [wkW, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · dsimp only; rw [hw 192 (by decide), h192]; exact hl3
      · dsimp only; rw [hw 344 (by decide), h344]
        show BinOp.apply .shl .W64 _ (BitVec.ofNat 64 6) = _
        rw [hl3, shl6]; rfl
      · dsimp only; rw [hw 248 (by decide), h248]
        show BinOp.apply .shr .W64 _ (BitVec.ofNat 64 1) = _
        rw [hl3, shr1]; rfl
      · dsimp only; rw [hw 352 (by decide), h352]; exact hl216
      · dsimp only; rw [hw 216 (by decide), h216]; exact hl116
    · simp only [w240, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only
      rw [hw 240 (by decide), h240]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (BinOp.apply .mul .W64 _ _) = _
      rw [hl3, hld 208 (by decide), hK.w208, toN (widthW m), r240_val]
      rfl
    · rw [Nat.sub_self]
      exact hacc st1 _ hf1 (by decide)

end

end

end X86.Pilot.MessageSteps3

namespace X86.Pilot.MessageSteps4

open X86.Sym X86.Code.F.New_call_9c1f59df X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3
open X86.Pilot.ReduceMap (red64 vS add_self_shl mul8_shl)
open X86.Pilot.VecLanes (lanes4_lane)
open X86.Pilot.LayerMulAdd (xor128)
open X86.Pilot.XmulXAt (redX redX_eval)

@[expose] public section

section
variable [XHostV]

/-- **Past a task's vectors**: its accumulators' sums into the item's; the next task, or past the item. -/
theorem sstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t : Nat} (st : MachineState)
    (hS : S402 k m i t st) :
    Eventually (wstep (Wt m)) (fun st' => T52 k m i (t + 1) st' ∨ O467 k m i st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hS.tk
  obtain ⟨hmG, hnG⟩ := mapG hpre hK.bs.cf.kept
  obtain ⟨hwf, hm⟩ := envF hpre hK.bs.cf.kept hS.rsp 0
  let E := Env.ofMachine st.data [(G m, 2144)] (fun _ => 0) 0
  have hld : ∀ o, o + 8 ≤ 2144 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have h336 : (Sym.load 0 336 8).eval E = BitVec.ofNat 64 (t + 1) := (hld 336 (by decide)).trans (hS.tw (336,
      BitVec.ofNat 64 (t + 1)) (by simp [tkW]))
  have h328 : (Sym.load 0 328 8).eval E = hiW m i := (hld 328 (by decide)).trans (hK.it (328, hiW m i) (by simp [itW]))
  have ht2 := hK.t2
  have hh64 : hiT m i < 2 ^ 64 := (hiW m i).isLt
  have hcond : ∀ b : Bool, cS.eval E = b → (b = true ↔ t + 1 ≠ hiT m i) := by
    intro b hb
    simp only [cS, SBool.eval, CmpOp.apply, low_W64] at hb
    rw [← hb, h336, h328]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    rw [ofN_eq' (by omega)]
    rfl
  have hsum := sums_next hS hld
  have hax := wS_rax
  have hsp := wS_rsp
  have hbp := wS_rbp
  have h208 := wS_208
  have hww := wS_ww
  have hrg := wS_rg
  have hf1 : ∀ st1 : MachineState, Match E wS.S0 st1.data →
      SameOutside st.data.dmem st1.data.dmem (FrL m [(208, 216), (384, 432)]) :=
    fun st1 hm1 => frL_walk hm1 hwf hww (m := m) rfl rfl
  have hw : ∀ st1 : MachineState, Match E wS.S0 st1.data → ∀ o, o + 8 ≤ 2144 →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wS.S0.mem 0 o 8).eval E :=
    fun st1 hm1 o ho => hm1.word hwf (r := 0) (sz := 2144) (by rw [hrg]; rfl) rfl ho
  have hsums : ∀ st1 : MachineState, Match E wS.S0 st1.data → SumsAt m i (t + 1 - loT m i) st1.data.dmem := by
    intro st1 hm1 e he c hc
    rw [hw st1 hm1 _ (by omega), wS_sums e he c hc]
    exact hsum e he c hc
  have hB1 : ∀ st1 : MachineState, Match E wS.S0 st1.data → Bs m i st1.data := fun st1 hm1 =>
    bs_keep hpre (Nat.le_of_lt hK.lt) hK.bs (hf1 st1 hm1) (by decide) (by decide) (hm1.regs .rbp _ hbp)
      hm1.df (hm1.kept hwf)
  have hit : ∀ st1 : MachineState, Match E wS.S0 st1.data → WordsAt st1.data.dmem (G m) (itW m i) := fun st1 hm1 =>
    words_keepL (by omega) hK.it (hf1 st1 hm1)
      (by rw [show (itW m i).map Prod.fst = [296, 328, 304, 312, 320] from rfl]; decide) (by simp [itW])
  refine walk_thenW hp wS hwf (by walk_ret)
    (allWithin_box wS wS_w (r := 0) (lo := 0) (hi := 2144) rfl (by decide) (covF hpre)) hS.pc hm ⟨fun st1 ⟨hm1, hc1,
        hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hne := (hcond _ hc1.1).mp rfl
    refine ⟨hpc1, ⟨hK.ge, hK.lt, hB1 st1 hm1, by have := hK.t1; omega, by omega, hit st1 hm1, ?_, hsums st1 hm1⟩,
      (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), (hm1.regs .rax _ hax).trans h336⟩
    rw [hw st1 hm1 208 (by decide), h208]
    show BinOp.apply .add .W64 ((Sym.load 0 304 8).eval E) ((Sym.load 0 208 8).eval E) = _
    rw [hld 304 (by decide), hld 208 (by decide), hK.it (304, BitVec.ofNat 64 (64 * (chunkW m).toNat))
        (by simp [itW]), hK.w208]
    exact bS_succ t (chunkW m)
  · have he : t + 1 = hiT m i := by
      have := hcond _ hc1.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    refine ⟨hpc1, hK.ge, hK.lt, hB1 st1 hm1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160),
      hit st1 hm1 (296, BitVec.ofNat 64 i) (by simp [itW]), ?_⟩
    rw [← he]
    exact hsums st1 hm1

end

end

end X86.Pilot.MessageSteps4

namespace X86.Pilot.MessageSteps5

open X86.Sym X86.Code.F.New_call_9c1f59df X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3

@[expose] public section

section
variable [XHostV]

/-- **A vector's head**: its checks, then `partial` (`per < 8`, `eq`'s values at 1216) or the eight values' load. -/
theorem nstepW {k : Nat} (hp : Placed code k) (hpart : SpecW (Labels.label partialL) Partial16.Pre Partial16.Wt
    Partial16.Post)
    {m : MachineData} (hpre : Pre m) {i t b : Nat} (st : MachineState) (hN : B90 k m i t b st) :
    Eventually (wstep (Wt m)) (fun st' => P134 k m i t b st' ∨ Q120 k m i t b st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hV := hN.vb
  have hK := hV.tk
  have hi : i ≤ eOf m := Nat.le_of_lt hK.lt
  have hB := hK.bs
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := vb_nat hpre hV
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmF := ro_map hB hpre.fC
  have hmP := ro_map hB hpre.pC
  have a1 := ro_apart hpre hpre.fC
  have a2 := ro_apart hpre hpre.pC
  have a3 := hpre.fpe
  let E := Env.ofMachine st.data [(G m, 2144), (fP m, 72), (fw m 56, 8)] (fun _ => 0) (Host.addrOf (k + 134)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmF, hpre.fC.nw⟩, ⟨hmP, hpre.pC.nw⟩, trivial⟩
    (by simp [E, a1, a2, a3])
  have hm : Match E SN st.data := by
    have h0 : Match E (init [2144, 72, 8] [(.rsp, .ptr 0 160)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hN.rsp.trans (eval_ptr rfl 160).symm, trivial⟩ trivial trivial
        trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)
    · exact alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl (hV.wk (216, fP m) (by simp [wkW]))
    · exact alias_ld (r0 := 1) (r := 2) rfl hmF (by decide) rfl (ro_word hpre hi hB hpre.fC (o := 56) (by decide))
  have hl1 : ∀ o, o + 8 ≤ 72 → (Sym.load 1 o 8).eval E = fw m o :=
    fun o ho => (load_eq (r := 1) rfl hmF ho).trans (ro_word hpre hi hB hpre.fC (o := o) ho)
  have hl2 : (Sym.load 2 0 8).eval E = BitVec.ofNat 64 (per m) := by
    have h0 := ro_word hpre hi hB hpre.pC (o := 0) (by decide)
    simp only [BitVec.add_zero] at h0
    rw [show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl, load_eq rfl hmP (by decide), BitVec.add_zero, h0]
    exact toN _
  have hl352 : (Sym.load 0 352 8).eval E = BitVec.ofNat 64 (lowsN m) :=
    ((load_eq (r := 0) (off := 352) rfl hmG (by decide)).trans (hV.wk (352, fw m 16) (by simp [wkW]))).trans (toN _)
  have hdi : (Sym.reg .rdi).eval E = BitVec.ofNat 64 (wd m) := hN.rdi.trans (toN _)
  have hcx : (Sym.reg .rcx).eval E = BitVec.ofNat 64 b := hN.rcx
  have hr0 : rS0.eval E = BitVec.ofNat 64 (wd m * b) := by
    rw [rS0, ev_mul, hdi, hcx, mulN]
  have hr1 : rS1.eval E = BitVec.ofNat 64 (wd m * (b + 1)) := by
    rw [rS1, ev_mul, ev_add, hdi, hcx, ev_lit, addN, mulN]
  have hpb : pbS.eval E = BitVec.ofNat 64 (per m * b) := by
    rw [pbS, ev_mul, hcx, hl2, mulN, Nat.mul_comm]
  have hpb8 : (Sym.bin .add .W64 pbS (.lit 8)).eval E = BitVec.ofNat 64 (per m * b + 8) := by
    rw [ev_add, hpb, ev_lit, addN]
  have hw1 : wd m * b ≤ wd m * (b + 1) := Nat.mul_le_mul_left _ (Nat.le_succ b)
  have hpl : per m < 2 ^ 64 := (perW m).isLt
  have hhs : highsN m < 2 ^ 64 := (fw m 32).isLt
  have heq : eqN m < 2 ^ 64 := (fw m 48).isLt
  have hacc : ∀ (d : MachineData) (lim : List (Nat × Nat)), SameOutside st.data.dmem d.dmem (FrL m lim) →
      avoidL accO lim = true → AccAt m t (fun _ => b - bS m t) d.dmem :=
    fun d lim hf hav => acc_keep (by omega) hN.acc hf hav
  refine walk_thenW hp wN hwf (by walk_ret)
    (allWithin_box wN wN_w (r := 0) (lo := 0) (hi := 2144) rfl (by decide) (covF hpre)) hN.pc hm ⟨fun st1 ⟨_, hc, _⟩ =>
        ?_,
    fun st1 ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have := ult_lt hr1 hr0 (by omega) (by omega) hc.1
    omega
  · have := gt_lt hr1 hl352 (by omega) (by omega) hc.1
    omega
  · have := gt_lt (c := highsN m) hr1 ((hl1 32 (by decide)).trans (toN _)) (by omega) hhs hc.1
    omega
  · -- `partial`
    have hp7 := p7_le hl2 hpl hc.1
    have w3 := wN_3
    unfold nOk at w3
    ok_split w3 with hcx1 hsi1 hdx1 hr81 hbx1 hr151 hr131 hbp1 h3681 hrg1 hdi1 hsp1 hww1
    have hf1 := frL_walk hm1 hwf hww1 (m := m) rfl rfl
    have hV1 := vb_keep hpre hV hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp1)) hm1.df (hm1.kept hwf)
    have hB1 := hV1.tk.bs
    have hk1 : Kept m.dmem st1.data.dmem := hB1.cf.kept
    obtain ⟨hmG1, -⟩ := mapG hpre hk1
    have hsp : rspOf st1.data = G m + BitVec.ofNat 64 152 := (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 152)
    have e_out : Partial16.outOf st1.data = G m + BitVec.ofNat 64 1216 :=
      (hm1.regs .rdi _ hdi1).trans (eval_ptr rfl 1216)
    have e_n : Partial16.nOf st1.data = per m := by
      unfold Partial16.nOf; rw [hm1.regs .r8 _ hr81, hl2, ofN_lt hpl]
    have e_rcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (per m * b) := (hm1.regs .rcx _ hcx1).trans hpb
    have e_i : Partial16.iOf st1.data = per m * b := by
      unfold Partial16.iOf; rw [e_rcx, ofN_lt (by omega)]
    have e_len : Partial16.lenOf st1.data = eqN m := by
      unfold Partial16.lenOf; rw [hm1.regs .rdx _ hdx1, hl1 48 (by decide)]; rfl
    have e_val : Partial16.valOf st1.data = eqP m + BitVec.ofNat 64 (16 * (per m * b)) := by
      unfold Partial16.valOf; rw [hm1.regs .rsi _ hsi1, e_rcx, hl1 40 (by decide), shl4]; rfl
    have e_zone : Partial16.zoneOf st1.data = G m := by
      unfold Partial16.zoneOf; rw [hsp, BitVec.add_sub_cancel]
    have eqn := hpre.eq.nw
    have eqa := ro_apart hpre hpre.eq
    have eqp := (eqP m).isLt
    have hpbz : per m * b = 0 ∨ 0 < per m := by
      rcases Nat.eq_zero_or_pos (per m) with h | h
      · left; rw [h, Nat.zero_mul]
      · right; exact h
    unfold NoWrap at eqn
    unfold Apart at eqa
    have hvn : (eqP m + BitVec.ofNat 64 (16 * (per m * b))).toNat = (eqP m).toNat + 16 * (per m * b) :=
      toNat_add_ofNat _ _ (by omega)
    have e1216 := g_add hpre (o := 1216) (by decide)
    have e152 := g_add hpre (o := 152) (by decide)
    have hP : Partial16.Pre st1.data := by
      refine ⟨by rw [e_n]; omega, by rw [e_i, e_n, e_len]; omega, by rw [hsp, e152]; omega,
        by rw [hsp, e152]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [e_out]; exact (frame_part hmG1 hnG (Kept.refl _) (o := 1216) (n := 128) (by decide) (by decide)).1
      · rw [e_out]; exact (frame_part hmG1 hnG (Kept.refl _) (o := 1216) (n := 128) (by decide) (by decide)).2
      · rw [e_zone]; exact mapped_sub hmG1 hnG (Nat.le_refl _) (by omega)
      · rw [e_zone]; unfold NoWrap at hnG ⊢; omega
      · rw [e_val, e_n]
        exact (part_ok hpre.eq.map hpre.eq.nw hk1 (by rw [hvn]; omega) (by rw [hvn]; omega)).1
      · rw [e_val, e_n]; unfold NoWrap; rw [hvn]; omega
      · rw [e_out, e_zone]; unfold Apart; rw [e1216]; omega
      · rw [e_out, e_val, e_n]; unfold Apart; rw [e1216, hvn]; omega
      · rw [e_zone, e_val, e_n]; unfold Apart; rw [hvn]; omega
    have hX : ∀ p, (InRange (Partial16.outOf st1.data) 128 p ∨ InRange (Partial16.zoneOf st1.data) 152 p) →
        FrL m [(1216, 1344), (0, 152)] p := by
      rintro p (h | h)
      · rw [e_out] at h
        exact frL_mono (by simp) (frL_of_inRange (by omega) (by decide) h)
      · rw [e_zone, show G m = G m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm] at h
        exact frL_mono (by simp) (frL_of_inRange (by omega) (by decide) h)
    refine CallFrame.stepW hB1.cf hpc1 hpart hP
      (fun p h => frW hpre (by decide) (hX p h)) (X := FrL m [(1216, 1344), (0, 152)])
      (fun d' hq => ⟨hq.2.1.mono hX, hq.2.2⟩) (ws_notFr hpre (by decide))
      fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ (.inl ?_)
    obtain ⟨hwords, hf2', hsv2⟩ := hq
    have hf2 := hf2'.mono hX
    have hw368 : word st1.data.dmem (G m + BitVec.ofNat 64 368) = BitVec.ofNat 64 (b + 1) := by
      rw [hm1.word hwf (r := 0) (o := 368) (sz := 2144) (by rw [hrg1]; rfl) rfl (by decide), h3681, ev_add, hcx,
        ev_lit, addN]
    refine ⟨hpc2, vb_keep hpre hV1 hf2 (by decide) (by decide) (hcs2 .rbp rfl) hsv2.2.2 hsv2.2.1,
      by rw [rsp_back hsp hsp2], ?_, ?_, ?_, ?_, ?_,
      acc_keep (by omega) (hacc st1.data _ hf1 (by decide)) hf2 (by decide)⟩
    · rw [hcs2 .rbx rfl, hm1.regs .rbx _ hbx1, hr0]
    · exact (hcs2 .r15 rfl).trans ((hm1.regs .r15 _ hr151).trans (hl1 8 (by decide)))
    · exact (hcs2 .r13 rfl).trans ((hm1.regs .r13 _ hr131).trans (hl1 24 (by decide)))
    · rw [word_keepL (by omega) hf2 (by decide) (by decide), hw368]
    · intro l hl h hh
      have hw := hwords (2 * l + h) (by omega)
      rw [e_out, e_n, e_val] at hw
      have ea : G m + BitVec.ofNat 64 1216 + BitVec.ofNat 64 (8 * (2 * l + h)) =
          G m + BitVec.ofNat 64 (1216 + 16 * l + 8 * h) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1216 + 8 * (2 * l + h) = 1216 + 16 * l + 8 * h by omega]
      rw [ea] at hw
      rw [hw]
      unfold eqW
      by_cases hlp : l < per m
      · simp only [show 2 * l + h < 2 * per m by omega, show (8 ≤ per m ∨ l < per m) from Or.inr hlp,
          ↓reduceIte]
        have ev : eqP m + BitVec.ofNat 64 (16 * (per m * b)) + BitVec.ofNat 64 (8 * (2 * l + h)) =
            eqP m + BitVec.ofNat 64 (16 * (per m * b + l) + 8 * h) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add,
            show 16 * (per m * b) + 8 * (2 * l + h) = 16 * (per m * b + l) + 8 * h by omega]
        rw [ev]
        exact ro_word hpre hi hB1 hpre.eq (o := 16 * (per m * b + l) + 8 * h) (by omega)
      · simp only [show ¬(2 * l + h < 2 * per m) by omega, show ¬(8 ≤ per m ∨ l < per m) by omega, ↓reduceIte]
  · have := gt_lt hpb (ev_lit E _) (by omega) (by decide) hc.1
    omega
  · have hp8 := p7_ge hl2 hpl hc.2.2.1
    have := gt_lt (c := eqN m) hpb8 ((hl1 48 (by decide)).trans (toN _)) (by omega) heq hc.1
    omega
  · -- the eight values' load
    have hp8 := p7_ge hl2 hpl hc.2.2.1
    have w5 := wN_5
    unfold nOk at w5
    ok_split w5 with hcx1 hsi1 hdx1 hr81 hbx1 hr151 hr131 hbp1 h3681 hrg1 hdi1 hsp1 hww1
    have hf1 := frL_walk hm1 hwf hww1 (m := m) rfl rfl
    refine ⟨hpc1, vb_keep hpre hV hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp1)) hm1.df
      (hm1.kept hwf), (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 160), hp8, (hm1.regs .rcx _ hcx1).trans hpb,
      (hm1.regs .rsi _ hsi1).trans (hl1 40 (by decide)), (hm1.regs .rbx _ hbx1).trans hr0,
      (hm1.regs .rdi _ hdi1).trans hN.rdi, (hm1.regs .r15 _ hr151).trans (hl1 8 (by decide)),
      (hm1.regs .r13 _ hr131).trans (hl1 24 (by decide)), ?_, hacc st1.data _ hf1 (by decide)⟩
    rw [hm1.word hwf (r := 0) (o := 368) (sz := 2144) (by rw [hrg1]; rfl) rfl (by decide), h3681, ev_add, hcx,
        ev_lit, addN]

end

end

end X86.Pilot.MessageSteps5
