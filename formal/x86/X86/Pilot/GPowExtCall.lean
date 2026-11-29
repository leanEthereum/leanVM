module

public import X86.Pilot.GPowExtSew
public import X86.Cfg.Tac2Kit

/-!
# `GPow::extend`: `spec_extend_with`'s call, then the loop's head

From the entry walk's call leaf: `spec_extend_with(self, upto + 1 - len)` (its precondition from the `GPowOk`), the
loop's invariant by `Inv.sew`, then `w22` to the head (`At23`, `sewCall`).
-/

namespace X86.Pilot.GPowX

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit X86.Cfg X86.Code.F.Extend_2
  X86.Pilot.GPowExtWalks

@[expose] public section

section
variable [AllocModel] [Host]

/-- **The loop's head** at turn `K`: the registers, the frame's words, the memory (`Inv`). -/
structure At23 (k : Nat) (m : MachineData) (K : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 23)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = selfOf m
  r12 : reg st.data .r12 = BitVec.ofNat 64 (upOf m + 1)
  r14 : reg st.data .r14 = BitVec.ofNat 64 K
  r15 : reg st.data .r15 = selfOf m + BitVec.ofNat 64 56
  rbp : reg st.data .rbp = reg m .rbp
  lo : a0 m ≤ K
  hi : K ≤ upOf m
  words : WordsAt st.data.dmem (F m) (ws m)
  df : st.data.df = m.df
  inv : Inv m K K st.data.dmem

theorem EA_wf {k : Nat} {m : MachineData} (hpre : Pre m) : (EA k m).WF := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have sW := hpre.aw.hs
  unfold Apart at sW
  obtain ⟨fM, fN⟩ := frame_ok hpre (d := m.dmem) fun _ _ h => h
  have fS : (F m).toNat + 56 ≤ (selfOf m).toNat ∨ (selfOf m).toNat + 24 ≤ (F m).toNat := by
    omega_only [sW, gf, gw, glo, gtop]
  env_with [⟨fM, fN⟩, ⟨hpre.gp.sMap, hpre.gp.sNw.mono (by omega)⟩] [fS]

/-- **`spec_extend_with`'s call**, from the entry walk's leaf, to the loop's head at the old length. -/
theorem sewCall {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label sewL) SpecExtendWith2.Pre SpecExtendWith2.Post) {m : MachineData} (hpre : Pre m)
    {st1 : MachineState} (hm1 : Match (EA k m) w0.S1 st1.data) (hpc1 : Stop.Ok (EA k m) k st1 (.call sewL 22))
    (hle : a0 m ≤ upOf m) : Eventually (step1 Host.exe) (At23 k m (a0 m)) st1 := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have gal := g.al
  have gp := hpre.gp
  have aw := hpre.aw
  have hup := hpre.up
  have sW := aw.hs
  have sP := aw.hp
  have wG := hpre.wG
  unfold Apart at sW sP wG
  have pn := gp.pNw
  unfold NoWrap at pn
  have bn := base_nw (self := inferInstance)
  unfold NoWrap at bn
  have sn' : (selfOf m).toNat + 88 ≤ 2 ^ 64 := gp.sNw
  obtain ⟨fM, fN⟩ := frame_ok hpre (d := m.dmem) fun _ _ h => h
  have hwf := EA_wf (k := k) hpre
  ok_split w0_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
    c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11
  have hsi := hsi_of m
  have hl := EA_load (k := k) hpre
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (F m) 48) :=
    (frR hm1 hwf b13 (r := 0) rfl rfl).mono fun q ⟨pr, hpr, h1, h2⟩ => by
      simp only [List.mem_singleton] at hpr
      subst hpr
      dsimp only at h1 h2
      rw [inRange_iff (fN.mono (by decide))]
      omega
  have hk1 := hm1.kept hwf
  obtain ⟨hc1, e8, e16, hlv1⟩ := walkEq hpre hf1
  have hl1 := gp.len1
  have hll := gp.lenle
  have hcap0 : capW m.dmem (selfOf m) ≠ 0 := by unfold a0 at *; omega
  have hos : oszW 8 st1.data.dmem (selfOf m) = capW m.dmem (selfOf m) * 8 := by
    unfold oszW
    rw [hc1]
    simp only [hcap0, ↓reduceIte]
  have hal : a0 m < 2 ^ 64 := (word m.dmem (selfOf m + BitVec.ofNat 64 16)).isLt
  have hsp1 : rspOf st1.data = F m := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ b4]
    exact (eval_ptr (env := EA k m) (sz := 56) rfl 0).trans (BitVec.add_zero _)
  have hdi1 : reg st1.data .rdi = selfOf m := reg_all hm1 b1 (by simp)
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 (upOf m + 1 - a0 m) := by
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ b3]
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (m.regs.get64 .rsi) (BitVec.ofNat 64 1))
      ((EA k m).load 1 16 8) = _
    rw [hsi, hl]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    omega_only [hup, hle, hal]
  have hws : WordsAt st1.data.dmem (F m) (ws m) := by
    intro p hp
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hw : ∀ o, o + 8 ≤ 56 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym w0.S1.mem 0 o 8).eval (EA k m) := fun o ho =>
      hm1.word hwf (r := 0) (sz := 56) (by rw [b14]; rfl) rfl ho
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hw 8 (by decide), b8]
      rfl
    · rw [hw 16 (by decide), b9]
      rfl
    · rw [hw 24 (by decide), b10]
      rfl
    · rw [hw 32 (by decide), b11]
      rfl
    · rw [hw 40 (by decide), b12]
      rfl
    · dsimp only
      rw [hf1.word fun i hi hx => ?_]
      · unfold F
        rw [below_add]
      · rw [inRange_iff (fN.mono (by decide)), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat _ _ (by omega)] at hx
        omega
  have hcf : CallFrame m (F m) (ws m) st1.data := ⟨hws, hm1.df, hk1⟩
  have hWS : SpecExtendWith2.WS st1.data = WE m := by
    unfold SpecExtendWith2.WS
    rw [hsp1]
    unfold F WE
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hself : SpecExtendWith2.selfOf st1.data = selfOf m := hdi1
  have hn1 : SpecExtendWith2.nOf st1.data = upOf m + 1 - a0 m := by
    unfold SpecExtendWith2.nOf SpecExtendWith2.nB
    rw [show reg st1.data .rsi = _ from hsi1, BitVec.toNat_ofNat]
    omega
  have hcapS : SpecExtendWith2.capOf st1.data = capW m.dmem (selfOf m) := by
    unfold SpecExtendWith2.capOf
    rw [hself, hc1]
  have hlenS : SpecExtendWith2.lenOf st1.data = a0 m := by
    unfold SpecExtendWith2.lenOf
    rw [hself, e16]
  have wn : NoWrap (WE m) (stack + 240) := hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)
  have hpre1 : SpecExtendWith2.Pre st1.data := by
    refine ⟨by rw [hsp1, gf]; omega, by rw [hsp1, gf]; omega, ?_, ?_, ?_, ?_, ?_, hm1.df.trans hpre.df⟩
    · rw [hWS]
      exact (hpre.wMap.mono (by omega)).of_kept hk1
    · rw [hWS]
      exact wn
    · rw [hWS]
      exact hpre.wG.mono (by omega) (Nat.le_refl _)
    · rw [hWS, hself]
      refine ⟨gp.sMap.of_kept hk1, gp.sNw.mono (by decide), gp.sG.mono (by decide) (Nat.le_refl _),
        aw.hs.mono (by decide) (by omega), by rw [e16, hc1]; exact hll, by rw [hc1]; exact gp.capOk, fun _ => ?_⟩
      rw [e8, hc1]
      exact ⟨gp.pNz, by rw [hlv1]; exact gp.pLive, gp.pMap.of_kept hk1, gp.pNw, gp.pG,
        aw.hp.mono (Nat.le_refl _) (by omega), gp.pS.mono (Nat.le_refl _) (by decide)⟩
    · intro h
      rw [hcapS, hlenS, hn1] at h ⊢
      refine ⟨by omega, ?_⟩
      simp only [Nat.max_def]
      split <;> split <;> omega
  have hXW : ∀ d' : MachineData, SpecExtendWith2.Post st1.data d' →
      SameOutside st1.data.dmem d'.dmem (XW m st1.data.dmem) := fun d' hq => by
    obtain ⟨hroom, -, -, hf2, -⟩ := hq
    rw [hself, hn1] at hroom
    refine hf2.mono fun q hq => ?_
    rcases hq with h | h | h | h | h
    · rw [hself] at h
      exact .inl h
    · unfold SpecExtendWith2.Old SpecExtendWith2.ptrOf at h
      rw [hself] at h
      exact .inr (.inl h)
    · rw [hself] at h
      obtain ⟨e, hlt⟩ := inRange_at h
      by_cases hin : InRange (ptrW st1.data.dmem (selfOf m)) (oszW 8 st1.data.dmem (selfOf m)) q
      · exact .inr (.inl hin)
      · rw [e] at hin ⊢
        exact .inr (.inr (.inr (.inr (hroom.fresh _ hlt hin))))
    · exact .inr (.inr (.inl h))
    · rw [hWS] at h
      exact .inr (.inr (.inr (.inl h)))
  refine X86.Cfg.CallFrame.free hcf hpc1 hse hpre1 (X := XW m st1.data.dmem) (Rf := SpecExtendWith2.Old st1.data)
    (fun d' hq => ⟨hXW d' hq, hq.2.2.2.2⟩) (fun p hp j hj hx => ?_) fun st2 hpc2 hsp2 hq hcfo hcs => ?_
  · have ho : 8 ≤ p.1 ∧ p.1 ≤ 48 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e : (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (F m).toNat + p.1 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rcases hx with hx | hx | hx | hx | hx
    · rw [inRange_iff (gp.sNw.mono (by decide)), e] at hx
      omega_only [hx, sW, gf, gw, glo, ho, hj]
    · rw [e8, hos, inRange_iff gp.pNw, e] at hx
      omega_only [hx, sP, gf, gw, glo, ho, hj]
    · rw [inRange_iff base_nw, e] at hx
      omega_only [hx, wG, gf, gw, glo, ho, hj]
    · rw [inRange_iff (hpre.wNw.mono (by omega)), e] at hx
      omega_only [hx, gf, gw, glo, ho, hj]
    · have h := (fM.of_kept hk1) (p.1 + j) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hx] at h
      exact absurd h (by simp)
  have hf2 := hXW st2.data hq
  obtain ⟨hroom, hlen, -, -, hsv⟩ := hq
  rw [hself, hn1] at hroom
  rw [hself, hlenS, hn1] at hlen
  have hk2 : ∀ q, ¬InRange (ptrW st1.data.dmem (selfOf m)) (oszW 8 st1.data.dmem (selfOf m)) q →
      (st1.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome := fun q hq h =>
    hsv.2.1 q (by unfold SpecExtendWith2.Old SpecExtendWith2.ptrOf; rw [hself]; exact hq) h
  have hI := Inv.sew hpre hf1 hk1 hroom hlen hf2 hk2 hle
  have fM2 : Mapped st2.data.dmem (F m) 56 := hcfo.kept_of fM fun i hi hx => by
    unfold SpecExtendWith2.Old SpecExtendWith2.ptrOf at hx
    rw [hself, e8, hos, inRange_iff gp.pNw, toNat_add_ofNat _ _ (by omega_only [gf, glo, gtop, hi])] at hx
    omega_only [hx, sP, gf, gw, glo, hi]
  have hwf2 : (Env.ofMachine st2.data [(F m, 56)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨fM2, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hsp2' : rspOf st2.data = F m + BitVec.ofNat 64 8 := by rw [hsp2, hsp1]
  have hm2 : Match (Env.ofMachine st2.data [(F m, 56)] (fun _ => 0) 0) S22 st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w22_ok with e1 e2 e3 e4 e5
  walk_open hp w22 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf2 e4
  have hbx : reg st2.data .rbx = selfOf m := (hcs .rbx rfl).trans (hm1.regs .rbx _ b2)
  refine .done _ ⟨hpc3, (hm3.regs .rsp _ e2).trans (eval_ptr rfl 8), (reg_all hm3 e1 (q := .rbx) (by simp)).trans hbx,
    ?_, ?_, ?_, (reg_all hm3 e1 (q := .rbp) (by simp)).trans ((hcs .rbp rfl).trans (reg_all hm1 b1 (by simp))),
    Nat.le_refl _, hle, hd3 ▸ hcfo.words, hm3.df.trans hcfo.df, hd3 ▸ hI⟩
  · refine (reg_all hm3 e1 (q := .r12) (by simp)).trans ((hcs .r12 rfl).trans ((hm1.regs .r12 _ b5).trans ?_))
    show BinOp.apply .add .W64 (m.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
    rw [hsi]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    omega_only [hup]
  · exact (reg_all hm3 e1 (q := .r14) (by simp)).trans ((hcs .r14 rfl).trans ((hm1.regs .r14 _ b6).trans hl))
  · refine (hm3.regs .r15 _ e3).trans ?_
    show BinOp.apply .add .W64 (st2.data.regs.get64 .rbx) (BitVec.ofNat 64 56) = _
    rw [show st2.data.regs.get64 .rbx = selfOf m from hbx]
    rfl

end

end

end X86.Pilot.GPowX
