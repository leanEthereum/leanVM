module

public import X86.Cfg.SpecWNC13Iface

/-!
# `gkr::Layer::pass`' pool task, every step's writes confined: the outer steps and the contract

The pilot's `entry`, `exitStep`, `hstep` (`block`), `bstep`, `c1Step`, `c2Step` (`memcpy`), `c3Step`, `tasks`,
`block`, `spec` over `wstep (Wt m)`.
-/

namespace X86.Pilot.NC13Steps1

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv

@[expose] public section

section
variable [XHostV]

/-- **The entry**: the pushes, the frame, the closure's copies; the first block's head, or no blocks. -/
theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreX m) :
    Eventually (wstep (Wt m)) (fun st => At22 k m (sOf m) st ∨ EX k m st) ⟨m, Host.addrOf k⟩ := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hSA := mapSA hP (Kept.refl _)
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨hSA, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  refine walk_thenW hp wE hwf0 (by walk_ret)
    (allWithin_box wE wE_cw (r := 0) (lo := 0) (hi := 48) rfl (by decide) (covSA hpre.toPre)) rfl hm0
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hcf1, hrsp1, hrbp1, hf1⟩ := push_cf hP hm1
  ok_split wE_ok with hkp hbp1 hsp1 hs0 hs1 hs2 hs3 hs4 hs5 hww1 hrg1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hrdi1 : st1.data.regs.get64 .rdi = clP m := keep_reg hm1 hkp .rdi (by simp)
  have hrsi1 : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := keep_reg hm1 hkp .rsi (by simp)
  have hrdx1 : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := keep_reg hm1 hkp .rdx (by simp)
  have hmG := mapG0 hP hk1
  obtain ⟨hCm, hCn, hCa⟩ := envQ hP (q := (clP m, 40)) (by simp [env0])
  dsimp only at hCm hCn hCa
  unfold Apart at hCa
  have c0 := hCn
  unfold NoWrap at c0
  let EP := Env.ofMachine st1.data [(G m, 2368), (clP m, 40)] (fun _ => 0) 0
  have a1 : Apart (G m) 2368 (clP m) 40 := by unfold Apart; omega
  have hwfP : EP.WF := Env.wf_of ⟨hmG, ⟨hCm.of_kept hk1, hCn⟩, trivial⟩ (by simp [EP, a1])
  have hcl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval EP = cw m o := fun o ho => by
    have e : (clP m + BitVec.ofNat 64 o).toNat = (clP m).toNat + o := toNat_add_ofNat _ _ (by omega)
    refine (load_eq (r := 1) rfl (hCm.of_kept hk1) ho).trans (keepW hf1 (by rw [e]; omega) fun p hp => ?_)
    rw [inRange_iff (by rw [BitVec.add_zero]; omega), BitVec.add_zero] at hp
    rw [e]
    omega
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [2368, 40] [(.rsp, .ptr 0 32)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    exact (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)).withAlias
      (hrdi1.trans (ptr0 rfl).symm)
  ok_split wP_ok with p0cs p0kp p0sp p0128 p0ww p0rg p1cs p1kp p1ax p1cx p1sp p196 p1112 p1120 p1104 p1128 p1ww p1rg
  -- What the prologue's walk keeps: the saves and the return address, its writes inside the stack.
  have keep : ∀ (S : SState) (st' : MachineState) (lim : List (Nat × Nat × Nat)), Match EP S st'.data →
      writesWithin S lim = true → lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 2368)) = true →
      CallFrame m (SA m) (svWs m) st'.data ∧ SameOutside m.dmem st'.data.dmem (InRange (Z m) 8200) := by
    intro S st' lim hm' hw hl
    have hf := hm'.sameOutside_within hwfP hw
    have hX : ∀ q : BitVec 64, (∃ p ∈ lim, ∃ b sz, EP.regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < b.toNat + p.2.2) → (G m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat + 2368 := by
      intro q ⟨p, hp, b, sz, hb, h1, h2⟩
      have hq := List.all_eq_true.mp hl p hp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
      rw [show EP.regions = [(G m, 2368), (clP m, 40)] from rfl, hq.1] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      omega
    refine ⟨hcf1.keep hf (fun p hp j hj h => svWs_G hP p hp j hj (hX _ h)) hm'.df (hm'.kept hwfP),
      (hf1.trans hf).mono fun q hq => ?_⟩
    rw [inRange_iff (by omega)]
    rcases hq with hq | hq
    · rw [inRange_iff (by rw [BitVec.add_zero]; omega), BitVec.add_zero] at hq
      omega
    · have := hX q hq
      omega
  refine walk_thenW hp wP hwfP (by walk_ret)
    (allWithin_box wP wP_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) hpc1 hmP
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- No blocks.
    have hes0 : (m.regs.get64 .rdx).toNat ≤ (m.regs.get64 .rsi).toNat := by leaf_nat hc [hrsi1, hrdx1]
    have hes : eOf m ≤ sOf m := hes0
    obtain ⟨hcf, hfr⟩ := keep _ st' _ hm' p0ww (by decide)
    exact ⟨hpc', (reg_cs hm' p0cs (q := .rbp) rfl).trans hrbp1, hcf, hfr.mono fun q hq => .inr (.inr hq),
      ⟨fun b' h1 h2 => absurd h2 (by omega), fun b' _ _ _ h2 hg => absurd hg.1 (by omega)⟩⟩
  · -- The first block's head.
    have hlt0 : (m.regs.get64 .rsi).toNat < (m.regs.get64 .rdx).toNat := by leaf_nat hc [hrsi1, hrdx1]
    have hlt : sOf m < eOf m := hlt0
    obtain ⟨hcf, hfr⟩ := keep _ st' _ hm' p1ww (by decide)
    have hw : ∀ o, o + 8 ≤ 2368 → fwd m st'.data.dmem o = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (sz := 2368) (by rw [p1rg]; rfl) rfl ho
    refine ⟨hpc', (reg_of hm' p1ax).trans (hrsi1.trans (toN _)),
      ⟨Nat.le_refl _, hlt, hfr.mono fun q hq => .inr (.inr hq),
        ⟨fun b' h1 h2 => absurd h2 (by omega), fun b' _ _ _ h2 hg => absurd h2 (by have := hg.1; omega)⟩⟩,
      ⟨(reg_of hm' p1sp).trans (eval_ptr rfl 32), (reg_cs hm' p1cs (q := .rbp) rfl).trans hrbp1, hcf,
        ⟨?_, ?_, ?_, ?_, ?_⟩⟩⟩
    · exact (hw 96 (by decide)).trans (by rw [p196]; exact hcl1 24 (by decide))
    · exact (hw 104 (by decide)).trans (by rw [p1104]; exact hcl1 32 (by decide))
    · exact (hw 112 (by decide)).trans (by rw [p1112]; exact hcl1 16 (by decide))
    · exact (hw 120 (by decide)).trans (by rw [p1120]; exact hcl1 8 (by decide))
    · exact (hw 128 (by decide)).trans (by rw [p1128]; exact hrdx1)

/-- **The exit**: the saves popped, the return. -/
theorem exitStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : EX k m st) : Eventually (wstep (Wt m)) (Ret m) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hcf := hX.cf
  obtain ⟨hmS, hnS⟩ := mapSA hpre hcf.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with s0kp s0bx s0bp s0sp s012 s013 s014 s015 s0mem s0rg
  refine walk_thenW hp wX hwf (by walk_ret)
    (allWithin_cov wX wX_cw (fun _ h => by simp at h)) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
  have hw : ∀ p ∈ svWs m, word st.data.dmem (SA m + BitVec.ofNat 64 p.1) = p.2 := hcf.words
  refine ⟨exit_ret (sz := 56) (o := 48) rfl hmS (by decide) (hw (48, word m.dmem (rspOf m)) (by simp [svWs])) hpc',
    exit_rsp hm' rfl s0sp (by rw [← sa48 m, BitVec.add_assoc]; rfl), ⟨fun b h1 h2 t ht c hc w hw' => ?_,
      fun b task t j hg q hq => ?_, ?_,
    exit_saved hm' rfl hmS wX_pops (fun p hp => ?_)
      (fun q hq hn => (hn (by cases q <;> simp_all [calleeSaved, pops])).elim), hd ▸ hcf.kept,
    hm'.df.trans hcf.df⟩⟩
  · rw [hd]
    exact hX.done.out b h1 h2 t ht c hc w hw'
  · rw [hd]
    exact hX.done.grp b task t j hg.2.1 hg q hq
  · rw [hd]
    have h48 : word st.data.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m) :=
      hw (48, word m.dmem (rspOf m)) (by simp [svWs])
    rw [sa48] at h48
    exact retFrame hpre hX.frame hcf.kept h48
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hw (0, m.regs.get64 .rbx) (by simp [svWs])⟩
    · exact ⟨by decide, hw (8, m.regs.get64 .r12) (by simp [svWs])⟩
    · exact ⟨by decide, hw (16, m.regs.get64 .r13) (by simp [svWs])⟩
    · exact ⟨by decide, hw (24, m.regs.get64 .r14) (by simp [svWs])⟩
    · exact ⟨by decide, hw (32, m.regs.get64 .r15) (by simp [svWs])⟩
    · exact ⟨by decide, hw (40, m.regs.get64 .rbp) (by simp [svWs])⟩

end

end

end X86.Pilot.NC13Steps1

namespace X86.Pilot.NC13Steps2

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv

@[expose] public section

section
variable [XHostV]

/-- **A block's head through `block`**: its tasks' bounds, the messages zeroed. -/
theorem hstepW {k : Nat} (hp : Placed code k) (hbl : SpecW (Labels.label blockL) Block.Pre Block.Wt Block.Post)
    {m : MachineData} (hpre : PreX m) {b : Nat} (st : MachineState) (hH : At22 k m b st) :
    Eventually (wstep (Wt m)) (At38 k m b) st := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hB := hH.base
  have hk : Kept m.dmem st.data.dmem := hB.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  obtain ⟨hmN, hnN, haN⟩ := envQ hP (q := (nP m, 8)) (by simp [env0])
  obtain ⟨hmK, hnK, haK⟩ := envQ hP (q := (bP m, 8)) (by simp [env0])
  have aNK : Apart (nP m) 8 (bP m) 8 := envAp hP (i := 2) (j := 3) (by decide) (by simp [env0])
  dsimp only at haN haK
  unfold Apart at haN haK
  have aN : Apart (G m) 2368 (nP m) 8 := by unfold Apart; omega
  have aK : Apart (G m) 2368 (bP m) 8 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(G m, 2368), (nP m, 8), (bP m, 8)] (fun _ => 0) (Host.addrOf (k + 38)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmN.of_kept hk, hnN⟩, ⟨hmK.of_kept hk, hnK⟩, trivial⟩
    (by simp [E, aN, aK, aNK])
  have hm : Match E SI st.data := by
    have h0 : Match E (init [2368, 8, 8] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · exact alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl hB.cst.c120
    · exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl hB.cst.c112
  ok_split wI_1 with hcs hdx hsi hdi hsp h136 hww hrg
  refine walk_thenW hp wI hwf (by walk_ret)
    (allWithin_box wI wI_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) hH.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hcf1, hC1, hf1, hP1⟩ := walkG hpre rfl hm1 hwf hww (by decide) hB hH.blk
  have hw : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = (loadSym wI.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2368) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
  have hrsi : st1.data.regs.get64 .rsi = nT m := by
    have h0 := envKeep hP hH.blk.frame (q := (nP m, 8)) (by simp [env0]) (o := 0) (by simp)
    rw [hm1.regs .rsi _ hsi, show (Sym.load 1 0 8).eval E = E.load 1 0 8 from rfl,
      load_eq rfl (hmN.of_kept hk) (by simp), h0]
    rfl
  have hrdx : st1.data.regs.get64 .rdx = nBl m := by
    have h0 := envKeep hP hH.blk.frame (q := (bP m, 8)) (by simp [env0]) (o := 0) (by simp)
    rw [hm1.regs .rdx _ hdx, show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl,
      load_eq rfl (hmK.of_kept hk) (by simp), h0]
    rfl
  have hrdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 b := (hm1.regs .rdi _ hdi).trans hH.rax
  have hBP : Block.Pre st1.data := by
    obtain ⟨h8m, h8n⟩ := mapG hP (hm1.kept hwf |> hk.trans) (o := 24) (n := 8) (by decide)
    exact ⟨by rw [hrdx]; exact hP.bNz, by rw [hsp1]; exact h8m, by rw [hsp1]; exact h8n⟩
  refine CallFrame.stepW hcf1 hpc1 hbl hBP (fun _ h => h.elim) (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.2.1], hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, -⟩ := hq
  refine ⟨hpc2, by rw [hax, hrsi, hrdi, hrdx], by rw [hdx2, hrsi, hrdi, hrdx], ?_, fun o ho => ?_,
    ⟨hH.blk.ge, hH.blk.lt, by rw [hd2]; exact hf1, by rw [hd2]; exact hP1⟩,
    ⟨by rw [rsp_back hsp1 hsp2], (hcs2 .rbp rfl).trans ((reg_cs hm1 hcs (q := .rbp) rfl).trans hB.rbp), hcf2,
      by rw [hd2]; exact hC1⟩⟩
  · unfold fwd
    rw [hd2]
    exact (hw 136 (by decide)).trans (by rw [h136]; exact hH.rax)
  · unfold fwd
    rw [hd2]
    refine (hw (512 + 8 * o) (by omega)).trans ?_
    rw [beq_iff_eq.mp (List.all_eq_true.mp wI_z o (List.mem_range.mpr ho))]
    rfl

end

end

end X86.Pilot.NC13Steps2

namespace X86.Pilot.NC13Steps3

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task

@[expose] public section

section
variable [XHostV]

/-- **The task range**: the first task's head, or for an empty range the block's tail with the messages zero. -/
theorem bstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreX m) {b : Nat} (st : MachineState)
    (hA : At38 k m b st) :
    Eventually (wstep (Wt m)) (fun st' => AtT k m b st' ∨ At58 k m b (bLo m b) st') st := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hB := hA.base
  have hk : Kept m.dmem st.data.dmem := hB.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  obtain ⟨hmF, hnF, haF⟩ := envQ hP (q := (fP m, 16)) (by simp [env0])
  obtain ⟨hmQ, hnQ, haQ⟩ := envQ hP (q := (gP m, 40)) (by simp [env0])
  have aFQ : Apart (fP m) 16 (gP m) 40 := envAp hP (i := 4) (j := 5) (by decide) (by simp [env0])
  dsimp only at haF haQ
  unfold Apart at haF haQ
  have aF : Apart (G m) 2368 (fP m) 16 := by unfold Apart; omega
  have aQ : Apart (G m) 2368 (gP m) 40 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(G m, 2368), (fP m, 16), (gP m, 40)] (fun _ => 0) (Host.addrOf (k + 383)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmF.of_kept hk, hnF⟩, ⟨hmQ.of_kept hk, hnQ⟩, trivial⟩
    (by simp [E, aF, aQ, aFQ])
  have hgw : word st.data.dmem (fP m + BitVec.ofNat 64 8) = gP m :=
    envKeep hP hA.blk.frame (q := (fP m, 16)) (by simp [env0]) (o := 8) (by simp)
  have hm : Match E SB st.data := by
    have h0 : Match E (init [2368, 16, 40] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · exact alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl hB.cst.c96
    · exact alias_ld (r0 := 1) (r := 2) rfl (hmF.of_kept hk) (by decide) rfl hgw
  ok_split wB_ok with s0kp s0bx s0dx s0si s0di s0sp s014 s015 s0ret s0152 s0ww s0rg s1kp s1ax s1bx s1cx s1sp
    s1184 s1200 s1192 s1208 s1216 s1168 s1144 s1152 s1ww s1rg
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 (bLo m b) := hA.rax.trans (toN _)
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (bHi m b) := by
    rw [hA.rdx, ofNat_succ]
    exact toN _
  have hcond : ∀ c : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rax) (.reg .rdx))).eval E = c →
      (c = true ↔ bHi m b ≤ bLo m b) := by
    intro c hc
    rw [← hc]
    show (!CmpOp.apply .ult .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rdx)) = true ↔ _
    rw [hA.rax, hA.rdx, ofNat_succ, ultN]
    show (!decide (bLo m b < bHi m b)) = true ↔ _
    simp
  have hmsg : ∀ (S : SState) (st1 : MachineState) (lim : List (Nat × Nat × Nat)), Match E S st1.data →
      writesWithin S lim = true → avOk lim 224 2368 = true → ∀ t < 3, ∀ c < 4, ∀ w < 2,
      fwd m st1.data.dmem (512 + 64 * t + 16 * c + 8 * w) = 0 := by
    intro S st1 lim hm1 hww hav t ht c hc w hw
    rw [walk_avoid hm1 hwf hww rfl hav (by omega) (by omega) (by decide),
      show 512 + 64 * t + 16 * c + 8 * w = 512 + 8 * (8 * t + 2 * c + w) by omega]
    exact hA.msg _ (by omega)
  refine walk_thenW hp wB hwf (by walk_ret)
    (allWithin_box wB wB_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) hA.pc hm
      ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · -- No tasks: the block's tail.
    have hle : bHi m b ≤ bLo m b := (hcond _ hc.1).mp rfl
    obtain ⟨hcf1, hC1, hf1, hP1⟩ := walkG hpre rfl hm1 hwf s0ww (by decide) hB hA.blk
    refine .done _ (.inl ⟨hpc1.1, hpc1.2, (hm1.regs .rsp _ s0sp).trans (eval_ptr rfl 24),
      (hm1.regs .rdi _ s0di).trans (eval_ptr rfl 1312), (hm1.regs .rsi _ s0si).trans (eval_ptr rfl 512),
      (hm1.regs .rdx _ s0dx).trans rfl, ?_, (keep_reg hm1 s0kp .rbp (by simp)).trans hB.rbp, ?_,
      (hm1.regs .r15 _ s015).trans (eval_ptr rfl 1312), hcf1, hC1, fun t ht c hc' w hw => ?_,
      ⟨hA.blk.ge, hA.blk.lt, hf1.mono fun q hq => .inl hq, hP1, fun task' t j h1 hg => absurd hg.2.2.1 (by omega)⟩⟩)
    · rw [hm1.regs .rbx _ s0bx]
      show BinOp.apply .add .W64 ((Sym.load 0 104 8).eval E) (BinOp.apply .shl .W64 (BinOp.apply .add .W64
        ((Sym.load 0 136 8).eval E) (BinOp.apply .mul .W64 ((Sym.load 0 136 8).eval E) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 6)) = outA m b
      rw [ldG rfl hmG (by decide), ldG rfl hmG (by decide), hB.cst.c104, hA.w136, outA_eval]
      rfl
    · rw [hm1.regs .r14 _ s014]
      show BinOp.apply .add .W64 ((Sym.load 0 136 8).eval E) (BitVec.ofNat 64 1) = _
      rw [ldG rfl hmG (by decide), hA.w136, addN]
    · rw [hmsg _ st1 _ hm1 s0ww (by decide) t ht c hc' w hw]
      simp only [blkMsg, Nat.sub_eq_zero_of_le hle, List.range'_zero, List.foldl_nil]
  · -- The first task's head.
    have hlt : bLo m b < bHi m b := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    obtain ⟨hcf1, hC1, hf1, hP1⟩ := walkG hpre rfl hm1 hwf s1ww (by decide) hB hA.blk
    have hw : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = (loadSym wB.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 2368) (by rw [s1rg]; rfl) rfl ho
    have hq : ∀ o, o + 8 ≤ 40 → (Sym.load 2 o 8).eval E = gw m o := fun o ho =>
      (load_eq (r := 2) rfl (hmQ.of_kept hk) ho).trans
        (envKeep hP hA.blk.frame (q := (gP m, 40)) (by simp [env0]) (o := o) ho)
    refine .done _ (.inr ⟨hpc1, (hm1.regs .rbx _ s1bx).trans hrax, Nat.le_refl _, hlt,
      ⟨(hm1.regs .rsp _ s1sp).trans (eval_ptr rfl 32), (keep_reg hm1 s1kp .rbp (by simp)).trans hB.rbp, hcf1, hC1⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun t ht c hc' w hw => ?_,
      ⟨hA.blk.ge, hA.blk.lt, hf1.mono fun q hq => .inl hq, hP1, fun task' t j h1 hg => absurd hg.2.2.1 (by omega)⟩⟩)
    · rw [walk_avoid hm1 hwf s1ww rfl (lo := 136) (hi := 144) (by decide) (Nat.le_refl _) (by decide) (by decide)]
      exact hA.w136
    · refine (hw 144 (by decide)).trans ?_
      rw [s1144]
      exact (load_eq (r := 1) rfl (hmF.of_kept hk) (by simp)).trans
        (envKeep hP hA.blk.frame (q := (fP m, 16)) (by simp [env0]) (o := 0) (by simp))
    · refine (hw 152 (by decide)).trans ?_
      rw [s1152]
      exact hrdx
    · refine (hw 168 (by decide)).trans ?_
      rw [s1168]
      exact hq 0 (by decide)
    · refine (hw 184 (by decide)).trans ?_
      rw [s1184]
      show BinOp.apply .add .W64 ((Sym.load 2 24 8).eval E) (BitVec.ofNat 64 32) = _
      rw [hq 24 (by decide)]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    · refine (hw 192 (by decide)).trans ?_
      rw [s1192]
      exact hq 32 (by decide)
    · refine (hw 200 (by decide)).trans ?_
      rw [s1200]
      exact hq 24 (by decide)
    · refine (hw 208 (by decide)).trans ?_
      rw [s1208]
      exact hq 16 (by decide)
    · refine (hw 216 (by decide)).trans ?_
      rw [s1216]
      exact hq 8 (by decide)
    · rw [hmsg _ st1 _ hm1 s1ww (by decide) t ht c hc' w hw, msgTo_lo]

end

end

end X86.Pilot.NC13Steps3

namespace X86.Pilot.NC13Steps3b

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3

@[expose] public section

section
variable [XHostV]

/-- **The first copy**: the messages to the scratch at 1312. -/
theorem c1StepW {k : Nat} (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) {m : MachineData}
    (hpre : PreX m) {b : Nat} (st : MachineState) (hT : AtT k m b st) :
    Eventually (wstep (Wt m)) (At383 k m b) st := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hk : Kept m.dmem st.data.dmem := hT.cf.kept
  have hdst : Memcpy.dst st.data = G m + BitVec.ofNat 64 1312 := hT.rdi
  have hsrc : Memcpy.src st.data = G m + BitVec.ofNat 64 512 := hT.rsi
  have hlen : Memcpy.len st.data = 192 := by
    show (st.data.regs.get64 .rdx).toNat = 192
    rw [hT.rdx]
    rfl
  have hz := zone_nat hP hT.rsp
  have e1312 := g_add hP (o := 1312) (by decide)
  have e512 := g_add hP (o := 512) (by decide)
  have hpm : Memcpy.Pre st.data := by
    obtain ⟨hzm, hzn⟩ := zone_ok hP hk hT.rsp
    refine ⟨?_, ?_, ?_, ?_, ?_, hzm, hzn, ?_, ?_, ?_, hT.cf.df.trans hP.df⟩
    · rw [hdst, hlen]; exact (mapG hP hk (by decide)).1
    · rw [hdst, hlen]; exact (mapG hP hk (by decide)).2
    · rw [hsrc, hlen]; exact (mapG hP hk (by decide)).1
    · rw [hsrc, hlen]; exact (mapG hP hk (by decide)).2
    · rw [hdst, hsrc, hlen]; unfold Apart; rw [e1312, e512]; omega
    · rw [hdst, hlen]; unfold Apart; rw [e1312, hz]; omega
    · rw [hsrc, hlen]; unfold Apart; rw [e512, hz]; omega
    · rw [hT.rsp, g_add hP (by decide)]; omega
  have hXn : ∀ p, (InRange (Memcpy.dst st.data) (Memcpy.len st.data) p ∨ InRange (Memcpy.zone st.data) 40 p) →
      ((G m).toNat + 1312 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1504) ∨
        ((G m).toNat - 16 ≤ p.toNat ∧ p.toNat < (G m).toNat + 24) := by
    intro p hp
    rcases hp with hp | hp
    · rw [hdst, hlen, inRange_iff (by rw [e1312]; omega), e1312] at hp
      omega
    · rw [inRange_iff (by rw [hz]; omega), hz] at hp
      omega
  refine CallFrame.stepW (env := Env.ofMachine st.data [] (fun _ => 0) 0) (k := k) (i := 383) (l := "memcpy") hT.cf
    ⟨hT.pc, hT.ret⟩ hmc hpm (fun p h => (hXn p h).elim
      (fun h => gW hpre.toPre (lo := 0) (hi := 2368) (by omega) (by omega) (by decide) (by decide))
      (fun h => gW hpre.toPre (lo := 16) (hi := 24) (by omega) (by omega) (by decide) (by decide)))
        (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) (fun p hp j hj h => ?_)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have := hXn _ h
    have := svWs_in hP p hp j hj
    omega
  obtain ⟨hcopy, -, hf2, hsv2⟩ := hq
  rw [hdst, hsrc, hlen] at hcopy
  have hkm2 := hk.trans hsv2.2.1
  refine ⟨hpc2, (hcs2 .rbx rfl).trans hT.rbx, (hcs2 .r14 rfl).trans hT.r14, (hcs2 .r15 rfl).trans hT.r15,
    fun t ht c hc w hw => ?_, done_keep hpre hT.dn hf2 fun p h => ?_,
    ⟨by rw [rsp_back hT.rsp hsp2], (hcs2 .rbp rfl).trans hT.rbp, hcf2, cst_keep hP hT.cst hf2 fun p h => ?_⟩⟩
  · show word st2.data.dmem (G m + BitVec.ofNat 64 (1312 + 64 * t + 16 * c + 8 * w)) = _
    rw [show 1312 + 64 * t + 16 * c + 8 * w = 1312 + (64 * t + 16 * c + 8 * w) by omega, ← offG,
      word_of_bytesOf hcopy (mapG hP hk (o := 512) (n := 192) (by decide)).1
        (mapG hP hkm2 (o := 1312) (n := 192) (by decide)).1 (o := 64 * t + 16 * c + 8 * w) (by omega), offG,
      show 512 + (64 * t + 16 * c + 8 * w) = 512 + 64 * t + 16 * c + 8 * w by omega]
    exact hT.msg t ht c hc w hw
  · have := hXn p h
    rw [inRange_iff (by omega)]
    omega
  · have := hXn p h
    omega

/-- **The second copy**: the scratch to block `b`'s output; blocks `s..b + 1` done. -/
theorem c2StepW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    {m : MachineData} (hpre : PreX m) {b : Nat} (st : MachineState) (hA : At383 k m b st) :
    Eventually (wstep (Wt m)) (At387 k m b) st := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hB := hA.base
  have hD := hA.dn
  have hk : Kept m.dmem st.data.dmem := hB.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  let E := Env.ofMachine st.data [(G m, 2368)] (fun _ => 0) (Host.addrOf (k + 387)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SY st.data := matchSY hP hB hA.r15 _ _
  ok_split wY_ok with y0kp y0dx y0si y0di y0sp y015 y0ret y0ww y0rg
  refine walk_thenW hp wY hwf (by walk_ret)
    (allWithin_box wY wY_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) hA.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hcf1, hC1, hf1⟩ := walkZ hpre rfl hm1 hwf y0ww (by decide) hB
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hD1 := done_keep hpre hD hf1 fun p h => h
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ y0sp).trans (eval_ptr rfl 24)
  have hdst : Memcpy.dst st1.data = outA m b := (hm1.regs .rdi _ y0di).trans hA.rbx
  have hsrc : Memcpy.src st1.data = G m + BitVec.ofNat 64 1312 := (hm1.regs .rsi _ y0si).trans (eval_ptr rfl 1312)
  have hlen : Memcpy.len st1.data = 192 := by
    show (st1.data.regs.get64 .rdx).toNat = 192
    rw [hm1.regs .rdx _ y0dx]
    rfl
  have hOM : Mapped m.dmem (outA m (sOf m)) (192 * (eOf m - sOf m)) := hP.outMap
  have hON : NoWrap (outA m (sOf m)) (192 * (eOf m - sOf m)) := hP.outNw
  have hOZ : Apart (Z m) 8200 (outA m (sOf m)) (192 * (eOf m - sOf m)) := hpre.zOut
  have u0 := hON
  unfold NoWrap at u0
  unfold Apart at hOZ
  have hge := hD.ge
  have hlt := hD.lt
  have eb : (outA m b).toNat = (outA m (sOf m)).toNat + 192 * (b - sOf m) :=
    outW_nat hP hge hlt (o := 0) (by decide)
  have hbnd : 192 * (b - sOf m) + 192 ≤ 192 * (eOf m - sOf m) := by
    have : b - sOf m + 1 ≤ eOf m - sOf m := by omega
    omega
  have hmO : Mapped st1.data.dmem (outA m b) 192 ∧ NoWrap (outA m b) 192 :=
    part_ok hOM hON hk1 (by omega) (by omega)
  have hz := zone_nat hP hsp1
  have e1312 := g_add hP (o := 1312) (by decide)
  have hpm : Memcpy.Pre st1.data := by
    obtain ⟨hzm, hzn⟩ := zone_ok hP hk1 hsp1
    refine ⟨?_, ?_, ?_, ?_, ?_, hzm, hzn, ?_, ?_, ?_, hcf1.df.trans hP.df⟩
    · rw [hdst, hlen]; exact hmO.1
    · rw [hdst, hlen]; exact hmO.2
    · rw [hsrc, hlen]; exact (mapG hP hk1 (by decide)).1
    · rw [hsrc, hlen]; exact (mapG hP hk1 (by decide)).2
    · rw [hdst, hsrc, hlen]; unfold Apart; rw [eb, e1312]; omega
    · rw [hdst, hlen]; unfold Apart; rw [eb, hz]; omega
    · rw [hsrc, hlen]; unfold Apart; rw [e1312, hz]; omega
    · rw [hsp1, g_add hP (by decide)]; omega
  have hXn : ∀ p, (InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p) →
      ((outA m b).toNat ≤ p.toNat ∧ p.toNat < (outA m b).toNat + 192) ∨
        ((G m).toNat - 16 ≤ p.toNat ∧ p.toNat < (G m).toNat + 24) := by
    intro p hp
    rcases hp with hp | hp
    · rw [hdst, hlen, inRange_iff (by omega)] at hp
      exact .inl hp
    · rw [inRange_iff (by rw [hz]; omega), hz] at hp
      omega
  refine CallFrame.stepW hcf1 hpc1 hmc hpm (fun p h => (hXn p h).elim
      (fun h => .inl
        (show InRange (outA m (sOf m)) (192 * (eOf m - sOf m)) p from inRange_of_nat u0 (by omega) (by omega)))
      (fun h => gW hpre.toPre (lo := 16) (hi := 24) (by omega) (by omega) (by decide) (by decide)))
        (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) (fun p hp j hj h => ?_)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have := hXn _ h
    have := svWs_in hP p hp j hj
    omega
  obtain ⟨hcopy, -, hf2, hsv2⟩ := hq
  rw [hdst, hsrc, hlen] at hcopy
  have hnew : ∀ t < 3, ∀ c < 4, ∀ w < 2,
      word st2.data.dmem (outB m + BitVec.ofNat 64 (192 * b + 64 * t + 16 * c + 8 * w)) = blkMsg m b t c w := by
    intro t ht c hc w hw
    rw [show 192 * b + 64 * t + 16 * c + 8 * w = 192 * b + (64 * t + 16 * c + 8 * w) by omega, ← offG,
      show outB m + BitVec.ofNat 64 (192 * b) = outA m b from rfl,
      word_of_bytesOf hcopy (mapG hP hk1 (o := 1312) (n := 192) (by decide)).1 (hmO.1.of_kept hsv2.2.1)
        (o := 64 * t + 16 * c + 8 * w) (by omega), offG,
      show 1312 + (64 * t + 16 * c + 8 * w) = 1312 + 64 * t + 16 * c + 8 * w by omega]
    show fwd m st1.data.dmem _ = _
    rw [walk_avoid hm1 hwf y0ww rfl (lo := 32) (hi := 2368) (by decide) (by omega) (by omega) (by decide)]
    exact hA.scr t ht c hc w hw
  obtain ⟨hdone, hfr⟩ := blk_step hpre hD1 hf2 (fun p h => by
    rcases hXn p h with h | h
    · exact .inl ((inRange_iff (by omega)).mpr h)
    · exact .inr ((inRange_iff (by omega)).mpr (by omega))) hnew
  refine ⟨hpc2, (hcs2 .r14 rfl).trans ((keep_reg hm1 y0kp .r14 (by simp)).trans hA.r14),
    (hcs2 .r15 rfl).trans ((hm1.regs .r15 _ y015).trans (eval_ptr rfl 1312)), hge, hlt, hfr, hdone,
    ⟨by rw [rsp_back hsp1 hsp2], (hcs2 .rbp rfl).trans ((keep_reg hm1 y0kp .rbp (by simp)).trans hB.rbp), hcf2,
      cst_keep hP hC1 hf2 fun p h => ?_⟩⟩
  have := hXn p h
  omega

/-- **The next block's head, or the exit.** -/
theorem c3StepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreX m) {b : Nat} (st : MachineState)
    (hA : At387 k m b st) : Eventually (wstep (Wt m)) (fun st' => At22 k m (b + 1) st' ∨ EX k m st') st := by
  have hP := hpre.toPre
  have hB := hA.base
  have hk : Kept m.dmem st.data.dmem := hB.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  let E := Env.ofMachine st.data [(G m, 2368)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SY st.data := matchSY hP hB hA.r15 _ _
  have hlt := hA.lt
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have e128 : (Sym.load 0 128 8).eval E = BitVec.ofNat 64 (eOf m) :=
    (ldG rfl hmG (by decide)).trans (hB.cst.c128.trans (toN _))
  have hcond : ∀ c : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .r14) (.load 0 128 8))).eval E = c →
      (c = true ↔ b + 1 ≠ eOf m) := by
    intro c hc
    rw [← hc]
    show (!CmpOp.apply .eq .W64 (st.data.regs.get64 .r14) ((Sym.load 0 128 8).eval E)) = true ↔ _
    rw [hA.r14, e128, eqN, lt64 (n := b + 1) (by omega), lt64 he]
    simp
  ok_split wW_ok with w0kp w0ax w0sp w015 w0mem w0rg
  have hcf : ∀ st' : MachineState, Match E wW.S0 st'.data → st'.data.dmem = st.data.dmem →
      CallFrame m (SA m) (svWs m) st'.data := fun st' hm' hd =>
    ⟨by rw [hd]; exact hB.cf.words, hm'.df.trans hB.cf.df, by rw [hd]; exact hB.cf.kept⟩
  refine walk_thenW hp wW hwf (by walk_ret)
    (allWithin_box wW wW_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) hA.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hn := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf w0mem
    refine ⟨hpc', (hm'.regs .rax _ w0ax).trans hA.r14,
      ⟨by have := hA.ge; omega, by omega, by rw [hd]; exact hA.frame, by rw [hd]; exact hA.done⟩,
      ⟨(hm'.regs .rsp _ w0sp).trans (eval_ptr rfl 32), (keep_reg hm' w0kp .rbp (by simp)).trans hB.rbp,
        hcf st' hm' hd, by rw [hd]; exact hB.cst⟩⟩
  · have hn : b + 1 = eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf w0mem
    exact ⟨hpc', (keep_reg hm' w0kp .rbp (by simp)).trans hB.rbp, hcf st' hm' hd,
      by rw [hd, ← hn]; exact hA.frame, by rw [hd, ← hn]; exact hA.done⟩

end

end

end X86.Pilot.NC13Steps3b

namespace X86.Pilot.NC13SpecY

open X86.Sym X86.Pilot.NC13Model X86.Pilot.NC13Inv X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task
  X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b X86.Pilot.NC13BodyInv

@[expose] public section

section
variable [XHostV]

theorem tasksW {k : Nat} (htask : TaskOkYW k) {m : MachineData} (hpre : PreY m) {b task : Nat} (st : MachineState)
    (hT : At58 k m b task st) : Eventually (wstep (Wt m)) (AtT k m b) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := AtT k m b) (fun n st => ∃ task, At58 k m b task st ∧ n = bHi m b - task)
    (fun _ st ⟨task, hT, hn⟩ => Eventually.monoW (htask m hpre.1 hpre.2 b task st hT) fun _ h => h.elim
      (fun hT' => .inr ⟨bHi m b - (task + 1), by have := hT.hi; have := hT'.hi; omega, task + 1, hT', rfl⟩) .inl)
    ⟨task, hT, rfl⟩

theorem blockW {k : Nat} (hp : Placed X86.Code.F.New_call_48a0ed0b.code k) (htask : TaskOkYW k)
    (hbl : SpecW (Labels.label blockL) Block.Pre Block.Wt Block.Post)
    (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) {m : MachineData} (hpre : PreY m) {b : Nat}
    (st : MachineState) (hH : At22 k m b st) :
    Eventually (wstep (Wt m)) (fun st' => At22 k m (b + 1) st' ∨ EX k m st') st :=
  Eventually.bindW (hstepW hp hbl hpre.1 st hH) fun st1 h1 =>
    Eventually.bindW (bstepW hp hpre.1 st1 h1) fun st2 h2 =>
      Eventually.bindW (h2.elim (fun hT => .done _ hT) fun h58 => tasksW htask hpre st2 h58) fun st3 h3 =>
        Eventually.bindW (c1StepW hmc hpre.1 st3 h3) fun st4 h4 =>
          Eventually.bindW (c2StepW hp hmc hpre.1 st4 h4) fun st5 h5 => c3StepW hp hpre.1 st5 h5

/-- **The contract** over `PreY`, given one turn of the task loop (`TaskOkY`), `stable_parallel::block` and
`memcpy`. -/
theorem specW {k : Nat} (hp : Placed X86.Code.F.New_call_48a0ed0b.code k) (htask : TaskOkYW k)
    (hbl : SpecW (Labels.label blockL) Block.Pre Block.Wt Block.Post)
    (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) : SpecW (Host.addrOf k) PreY Wt Post := by
  intro m hpre
  have hblocks : ∀ {n : Nat} {st : MachineState}, (∃ b, n = eOf m - b ∧ At22 k m b st) →
      Eventually (wstep (Wt m)) (EX k m) st :=
    Sym.loop (tr := wstep (Wt m)) (Q := EX k m) (fun n st => ∃ b, n = eOf m - b ∧ At22 k m b st)
      (fun _ st ⟨b, hn, hH⟩ => Eventually.monoW (blockW hp htask hbl hmc hpre st hH) fun st' h' =>
        h'.elim (fun h' => .inr ⟨_, by have := hH.blk.lt; have := h'.blk.lt; omega, b + 1, rfl, h'⟩) .inl)
  refine Eventually.bindW (entryW hp hpre.1) fun st h => ?_
  refine Eventually.bindW (h.elim (fun h => hblocks ⟨_, rfl, h⟩) fun h => .done _ h) fun st' h' => ?_
  exact exitStepW hp hpre.1.toPre st' h'

end

end

end X86.Pilot.NC13SpecY
