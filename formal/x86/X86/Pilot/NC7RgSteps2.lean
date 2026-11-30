module

public import X86.Pilot.NC7RgSteps1
public import X86.Pilot.NC7Steps20

/-!
# `New_call_7`'s output `calloc` and its last round's `free`s, with the registry's effect

`NC7Steps17.aft`, `NC7Steps18.o238`, `NC7Steps20.n306` again, each also stating the registry's effect.
-/

namespace X86.Pilot.NC7Rg

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Walks2
  X86.Pilot.NC7Model X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2
  X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8
  X86.Pilot.NC7Steps16 X86.Pilot.NC7Steps17 X86.Pilot.NC7Steps18 X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps20
  X86.Pilot.NC7Facts3

@[expose] public section

variable [XHost] [AllocModel]

/-- `aft`, the registry's other entries kept. -/
theorem aftRg {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {sP uP : BitVec 64} {st st1 : MachineState}
    {env : Env} (hA : A238 k m g sP uP st) (hcf1 : CallFrame m (G m) (ws285 m g sP uP) st1.data)
    (hsp1 : rspOf st1.data = G m) {X1 : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem st1.data.dmem X1)
    (hX1 : ∀ q, X1 q → InRange (WB m) (WIN + 41712) q) (h23 : ¬X1 (G m + BitVec.ofNat 64 23))
    (hk1 : Kept st.data.dmem st1.data.dmem)
    (hn : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = 8 * lenOf m)
    (hbx : reg st1.data .rbx = 0) (h12 : reg st1.data .r12 = sP)
    (h15 : reg st1.data .r15 = BitVec.ofNat 64 NC7Inv2.mag5)
    (hbp : reg st1.data .rbp = G m + BitVec.ofNat 64 21216) (hpc : Stop.Ok env k st1 (.call "calloc" 285))
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost)) :
    Eventually (stepX) (fun st' => ∃ oP, (∀ q, q ≠ oP → live st'.data.dmem q = live st.data.dmem q) ∧
      A285 k m g sP uP oP st') st1 := by
  have htf := hA.tf
  have hkm := htf.cf.kept
  have hkm1 : Kept m.dmem st1.data.dmem := hcf1.kept
  have hws : InFrame (ws285 m g sP uP) := inFrame_of (by simp [ws285, wsB, wsG, wsE, wsX])
  have hreg : ∀ i < size, ¬X1 (base + BitVec.ofNat 64 i) := fun i hi h =>
    not_inRange_of_apart hpre.fR.symm base_nw hpre.fNw hi ((hX1 _ h).mono (by omega))
  have hl1 := MallocKit.live_eq hf1 hreg
  have hlp := len_pos hpre
  refine calloc_step (env := env) hpre hcf1 hws hpc hca hsp1 fun st2 hpc2 hsp2 hq hcf2 hf2 hcs =>
    .done _ ⟨reg st2.data .rax, ?_⟩
  obtain ⟨hB, hZ, hF, hL⟩ := calloc_blk hkm1 hq hn
  refine ⟨fun q hq => (hL q hq).trans (hl1 q), ?_⟩
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq.1.2.2.2.1
  have hne : ∀ p, (st1.data.dmem.get? (p + BitVec.ofNat 64 0)).isSome → p ≠ reg st2.data .rax := fun p hp he => by
    rw [he, hF.2.1 0 (by omega)] at hp
    exact absurd hp (by decide)
  have hf : SameOutside st.data.dmem st2.data.dmem fun q => X1 q ∨ AX st1.data q := hf1.trans hf2
  have hX : ∀ q, (X1 q ∨ AX st1.data q) → Out m st.data.dmem q ∨ False := fun q h => by
    rcases h with h | h
    · exact .inl (.inl (hX1 q h))
    · exact .inl (out_back hk1 (ax_out hpre hsp1 h))
  have hw2 : ∀ g', sOf m ≤ g' → g' < g → word st2.data.dmem (slot m g' + BitVec.ofNat 64 8) =
      word st.data.dmem (slot m g' + BitVec.ofNat 64 8) := fun g' h1 h2 =>
    slot_wordB hpre hkm h1 (by have := htf.hi; omega) hf hX (fun _ h => h.elim) (by decide)
  have hD1 : ∀ g', sOf m ≤ g' → g' < g →
      Mapped st1.data.dmem (word st.data.dmem (slot m g' + BitVec.ofNat 64 8)) (8 * lenOf m) :=
    fun g' h1 h2 => (htf.done g' h1 h2).blk.map.of_kept hk1
  have hl : ∀ p, (st1.data.dmem.get? (p + BitVec.ofNat 64 0)).isSome → live st2.data.dmem p = live st.data.dmem p :=
    fun p hp => (hL p (hne p hp)).trans (hl1 p)
  have hsm := htf.sB.map.of_kept hk1
  have hum := htf.uB.map.of_kept hk1
  have htf2 : TF m g sP uP (ws285 m g sP uP) st2.data :=
    TF.stepB hpre htf hcf2 hsp2 hf hX (hk1.trans hk2)
      (fun h => h.elim (fun h => h23 h) fun h => frame_notAX hpre hkm1 hsp1 (by decide) h) (fun _ h => h.elim)
      (fun _ _ _ _ _ h => h.elim) (hl sP (hsm 0 (by decide))) (hl uP (hum 0 (by decide)))
      fun g' h1 h2 => hl _ (hD1 g' h1 h2 0 (by omega))
  refine ⟨hpc2, htf2, hB, hZ, AllocZeroed.fresh_apart hF (by omega) hsm (by decide) htf.sB.nw,
    AllocZeroed.fresh_apart hF (by omega) hum (by decide) htf.uB.nw, fun g' h1 h2 => ?_, rfl, ?_, ?_, ?_, ?_,
    fun j hj => ?_⟩
  · rw [hw2 g' h1 h2]
    exact AllocZeroed.fresh_apart hF (by omega) (hD1 g' h1 h2) (by omega) (htf.done g' h1 h2).blk.nw
  · rw [show reg st2.data .rbx = reg st1.data .rbx from hcs .rbx rfl]
    exact hbx
  · rw [show reg st2.data .r12 = reg st1.data .r12 from hcs .r12 rfl]
    exact h12
  · rw [show reg st2.data .r15 = reg st1.data .r15 from hcs .r15 rfl]
    exact h15
  · rw [show reg st2.data .rbp = reg st1.data .rbp from hcs .rbp rfl]
    exact hbp
  · rw [← hA.st0 j hj]
    refine hf.word fun i hi hq => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
    rcases hX _ hq with h | h
    · exact blk_out hpre htf.sB (i := 8 * j + i) (by omega) h
    · exact h

/-- `o238`, the registry's other entries kept. -/
theorem o238Rg {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    (st : MachineState) (hA : A238 k m g sP uP st)
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost)) :
    Eventually (stepX) (fun st' => ∃ oP, (∀ q, q ≠ oP → live st'.data.dmem q = live st.data.dmem q) ∧
      A285 k m g sP uP oP st') st := by
  have hP := hpre.toPre
  have hcf := hA.tf.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have hd1 := hP.d1
  have hd24 := hP.d24
  obtain ⟨hlX, hl23⟩ := lim3 hP
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) (Host.addrOf (k + 285)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hA.tf.rsp]
  have l112 : E.load 0 112 8 = BitVec.ofNat 64 (depthOf m) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsB]))
  have l72 : E.load 0 72 8 = sP := (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsB]))
  have l23 : E.load 0 23 1 = BitVec.ofNat 64 (keepB m).toNat :=
    (load_eqN (r := 0) rfl hmG (by decide)).trans (wordN1_of hA.tf.keep)
  have hdN : ((Sym.load 0 112 8).eval E).toNat = depthOf m := by
    show (E.load 0 112 8).toNat = _
    rw [l112, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have h24 : ((Sym.lit 24).eval E).toNat = 24 := rfl
  refine walk_then hp yO hwf (by simp only [AllOf, Stop.RetOk, and_true, true_and]; exact ⟨rfl, rfl⟩) hA.pc hm ?_
  simp only [AllOf, and_true]
  repeat' apply And.intro
  all_goals
    intro st1 hl
    have hm1 := hl.1
    have hc1 := hl.2.1
    have hpc1 := hl.2.2
    clear hl
    dsimp only at hm1 hc1 hpc1
    simp only [Stop.Ok] at hpc1
  all_goals try (exfalso
                 first
                 | (have h0 := NC7Conds.zero_t hc1.1; rw [hdN] at h0; exact Nat.pos_iff_ne_zero.mp hd1 h0)
                 | (have h0 := NC7Conds.and_t hc1.1; rw [hdN, h24] at h0; exact absurd hd24 (Nat.not_le.mpr h0))
                 | (have h0 := NC7Conds.nult_f hc1.1; rw [hdN, h24] at h0; exact absurd hd24 (Nat.not_le.mpr h0)))
  · -- `24 / depth` by `DIV`, then the output's `calloc`.
    have hkf : keepOf m = false := by
      have := keep_c l23 hc1.2.2.2.1
      simpa only [Bool.not_true] using this
    ok_split yO_2 with ax bx cx dx bp sp r12 r15 k1 k2 w64 ww rg
    obtain ⟨d1, pc1⟩ := st1
    subst hpc1
    have hdp : (divD .W32 .rcx :: b52.drop 3).IsInfixAt Host.prog (k + 274) :=
      List.IsInfixAt.trans (List.IsInfixAt.trans
        (show (divD .W32 .rcx :: b52.drop 3).IsInfixAt b52 2 from ⟨[], rfl⟩) b52_in_code (List.cons_ne_nil _ _))
        hp.1 (List.cons_ne_nil _ _)
    have hcx : d1.regs.get64 .rcx = BitVec.ofNat 64 (depthOf m) := (reg_of hm1 cx).trans l112
    refine Eventually.bind (div_ok rfl hdp hwf hm1 dY ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [get_low, show d1.regs.get64 .rdx = _ from reg_of hm1 dx]
      rfl
    · rw [get_low, hcx]
      simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
      omega
    walk_leaves hp wV hwf hpc2 hm2 [] as st3 hm3 hc3 hpc3
    ok_split wV_0 with di si sp3 bx3 bp3 r123 r153 k3 ra3 w32 w643 ww3 rg3
    have hd32 : ((Sym.load 0 112 8).eval E).toNat < 2 ^ 32 := by rw [hdN]; omega
    have hseg := seg_val (depthOf m) (by omega) hd1
    have hsE : segS.eval E = BitVec.ofNat 64 24 / BitVec.ofNat 64 (depthOf m) := by
      rw [segS_eval hd32]
      exact congrArg (fun x => BitVec.ofNat 64 24 / x) l112
    have hw1 : ∀ o, o + 8 ≤ 41720 → word st3.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym wV.S0.mem 0 o 8).eval E :=
      fun o ho => hm3.word hwf (r := 0) (sz := 41720) (by rw [rg3]; rfl) rfl ho
    have hcf0 : CallFrame m (G m) (wsB m g sP uP) st3.data := by cf_walk hcf hm3 hwf ww3
    have hcf1 : CallFrame m (G m) (ws285 m g sP uP) st3.data := by
      refine cf285 hcf0 ?_ ?_
      · rw [hw1 32 (by decide), w32, len_nk hkf]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [hsE]
        exact hseg.1
      · rw [hw1 64 (by decide), w643, hkf]
        simp only [Bool.false_eq_true, ↓reduceIte, Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [l112]
        exact sub_val _ (by omega)
    have hfX := X86.Match.sameOutside_lim hm3 hwf ww3 (r := 0) (b := G m) (sz := 41720) rfl
      (by unfold NoWrap; omega) (by decide)
    refine aftRg (env := E) hP hA hcf1 (by reg_auto []) hfX hlX hl23 (hm3.kept hwf) ?_ ?_ ?_ ?_ ?_ hpc3 hca
    · rw [show reg st3.data .rdi = _ from reg_of hm3 di, show reg st3.data .rsi = _ from reg_of hm3 si, len_nk hkf]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hsE, hseg.2, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : 24 / depthOf m ≤ 24 := Nat.div_le_self _ _
      omega
    · rw [show reg st3.data .rbx = _ from reg_of hm3 bx3]
      rfl
    · show st3.data.regs.get64 .r12 = _
      reg_auto [l72]
    · rw [show reg st3.data .r15 = _ from reg_of hm3 r153]
      rfl
    · show st3.data.regs.get64 .rbp = _
      reg_auto []
  · -- `keep`: the output's `calloc(2457600, 1)`.
    have hkt : keepOf m = true := by
      have := keep_c l23 hc1.1
      simpa only [Bool.not_false] using this
    ok_split yO_4 with ax bx si di bp sp r12 r15 k1 k2 ra w32 w64 ww rg
    have hw1 : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym yO.S4.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl ho
    have hcf0 : CallFrame m (G m) (wsB m g sP uP) st1.data := by cf_walk hcf hm1 hwf ww
    have hcf1 : CallFrame m (G m) (ws285 m g sP uP) st1.data := by
      refine cf285 hcf0 ?_ ?_
      · rw [hw1 32 (by decide), w32, len_keep hkt]
        rfl
      · rw [hw1 64 (by decide), w64, hkt]
        rfl
    have hfX := X86.Match.sameOutside_lim hm1 hwf ww (r := 0) (b := G m) (sz := 41720) rfl
      (by unfold NoWrap; omega) (by decide)
    refine aftRg (env := E) hP hA hcf1 (by reg_auto []) hfX hlX hl23 (hm1.kept hwf) ?_ ?_ ?_ ?_ ?_ hpc1 hca
    · rw [show reg st1.data .rdi = _ from reg_of hm1 di, show reg st1.data .rsi = _ from reg_of hm1 si,
        len_keep hkt]
      simp only [Sym.eval, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
    · rw [show reg st1.data .rbx = _ from reg_of hm1 bx]
      rfl
    · show st1.data.regs.get64 .r12 = _
      reg_auto [l72]
    · rw [show reg st1.data .r15 = _ from reg_of hm1 r15]
      rfl
    · show st1.data.regs.get64 .rbp = _
      reg_auto []

/-- `n306`, the registry kept, or the two blocks' entries gone. -/
theorem n306Rg {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP oP : BitVec 64}
    {r : Nat} (st : MachineState) (hN : N306 k m g sP uP oP r st)
    (hfr : Spec (Labels.label "free") FreePre FreePost) :
    Eventually (stepX) (fun st' =>
      (H314 k m g sP uP oP (r + 1) st' ∧ ∀ q, live st'.data.dmem q = live st.data.dmem q) ∨
      (F44 k m g sP uP oP st' ∧ (∀ q, q ≠ sP → q ≠ uP → live st'.data.dmem q = live st.data.dmem q) ∧
        live st'.data.dmem sP = none ∧ live st'.data.dmem uP = none)) st := by
  have hP := hpre.toPre
  have htf := hN.rf.tf
  have hcf := htf.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) (Host.addrOf (k + 42)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [htf.rsp]
  have l80 : E.load 0 80 8 = BitVec.ofNat 64 r := (load_eq (r := 0) rfl hmG (by decide)).trans hN.w80
  have l64 : E.load 0 64 8 = BitVec.ofNat 64 (lastOf m) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, lastOf]))
  have l96 : E.load 0 96 8 = BitVec.ofNat 64 (r + 1) := (load_eq (r := 0) rfl hmG (by decide)).trans hN.w96
  have l72 : E.load 0 72 8 = sP := (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB]))
  have l40 : E.load 0 40 8 = uP := (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB]))
  have l48 : E.load 0 48 8 = BitVec.ofNat 64 g :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB, wsG]))
  have hrl := hN.rl
  have hl24 := last_le m
  walk_leaves hp yN hwf hN.pc hm [] as st1 hm1 hc1 hpc1
  · -- The last round: `free(u)`, `free(state)`.
    ok_split yN_0 with ax bx di sp r10 r12 r15 k1 k2 ra ww rg
    have hlast : r = lastOf m := by
      have h1 := congrArg BitVec.toNat (NC7Conds.eq_t hc1.1)
      rw [show (Sym.load 0 80 8).eval E = E.load 0 80 8 from rfl,
        show (Sym.load 0 64 8).eval E = E.load 0 64 8 from rfl, l80, l64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        at h1
      exact h1
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 0) (8 - 0)) :=
      hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega)
        (by decide)
    have hX1 : ∀ q, InRange (G m + BitVec.ofNat 64 0) (8 - 0) q → InRange (WB m) (WIN + 41712) q :=
      fun q h => fr_in0 hP h (by decide)
    have hcf1 : CallFrame m (G m) (wsR m g sP uP oP) st1.data := by cf_walk hcf hm1 hwf ww
    have hsp1 : rspOf st1.data = G m := by reg_auto []
    have hws : InFrame (wsR m g sP uP oP) := inFrame_of (by simp [wsR, wsB, wsG, wsE, wsX])
    have hdi : reg st1.data .rdi = uP := (reg_of hm1 di).trans l40
    have hl1 := MallocKit.live_eq hf1 (reg_notG hP (by decide))
    have huB1 : Blk m st1.data.dmem uP 102400 :=
      Blk.so htf.uB hf1 (fun i hi h => blk_out hP htf.uB hi (.inl (hX1 _ h))) (hl1 uP)
    have hsB1 : Blk m st1.data.dmem sP 102400 :=
      Blk.so htf.sB hf1 (fun i hi h => blk_out hP htf.sB hi (.inl (hX1 _ h))) (hl1 sP)
    have hbx1 : st1.data.regs.get64 .rbx = BitVec.ofNat 64 (3 * g) := by reg_auto [l48]
    have hr12 : st1.data.regs.get64 .r12 = sP := by reg_auto [l72]
    have hout : OutAt m g oP (wrOf m (lastOf m + 1)) st.data.dmem := hlast ▸ hN.out
    obtain ⟨pf1, hw1⟩ := PF.step hP (pf_of hP hN.rf hout) hcf.kept (by decide) htf.uB.nw htf.uB.fresh
      hN.rf.ou.symm htf.uD hf1 (fun q h => .inl (.inl (hX1 q h))) fun q _ => hl1 q
    refine free_stepR (env := E) hP hcf1 hws hpc1 hfr hsp1 (hdi ▸ huB1) (by decide)
      fun st2 hpc2 hsp2 hcf2 hf2 hn2 hl2 hcs => ?_
    rw [hdi] at hf2 hn2 hl2
    have hsu : sP ≠ uP := apart_ne htf.su (by decide) (by decide)
    obtain ⟨pf2, hw2⟩ := PF.step hP pf1 hcf1.kept (by decide) htf.uB.nw htf.uB.fresh hN.rf.ou.symm
      (fun g' h1 h2 => by rw [hw1 g' h1 h2]; exact htf.uD g' h1 h2) hf2
      (fun q h => h.elim (fun h => .inr h) fun h => .inl (ax_out hP hsp1 h)) hl2
    have hsB2 : Blk m st2.data.dmem sP 102400 :=
      Blk.so hsB1 hf2 (fun i hi h => h.elim (fun h => not_inRange_of_apart htf.su htf.sB.nw htf.uB.nw hi h)
        fun h => blk_out hP hsB1 hi (ax_out hP hsp1 h)) (hl2 sP hsu)
    -- At 42: `free(state)`.
    obtain ⟨hmG2, -⟩ := mapG hP hcf2.kept
    let E2 := Env.ofMachine st2.data [(G m, 41720)] (fun _ => 0) (Host.addrOf (k + 44)).toBitVec
    have hwf2 : E2.WF := by env_auto
    have hm2 : Match E2 SF st2.data := by match_auto using [SF] [hsp2]
    walk_leaves hp yF2 hwf2 hpc2 hm2 [] as st3 hm3 hc3 hpc3
    ok_split yF2_0 with di3 sp3 k31 k32 ra3 ww3 rg3
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (G m + BitVec.ofNat 64 0) (8 - 0)) :=
      hm3.sameOutside_range hwf2 ww3 (r := 0) (sz := 41720) (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega)
        (by decide)
    have hcf3 : CallFrame m (G m) (wsR m g sP uP oP) st3.data := by cf_walk hcf2 hm3 hwf2 ww3
    have hsp3 : rspOf st3.data = G m := by reg_auto [hsp2]
    have h2r12 : st2.data.regs.get64 .r12 = sP := (hcs .r12 rfl).trans hr12
    have h2bx : st2.data.regs.get64 .rbx = BitVec.ofNat 64 (3 * g) := (hcs .rbx rfl).trans hbx1
    have hdi3 : reg st3.data .rdi = sP := (reg_of hm3 di3).trans h2r12
    have hl3 := MallocKit.live_eq hf3 (reg_notG hP (by decide))
    have hsB3 : Blk m st3.data.dmem sP 102400 :=
      Blk.so hsB2 hf3 (fun i hi h => blk_out hP hsB2 hi (.inl (hX1 _ h))) (hl3 sP)
    obtain ⟨pf3, hw3⟩ := PF.step hP pf2 hcf2.kept (by decide) htf.uB.nw htf.uB.fresh hN.rf.ou.symm
      (fun g' h1 h2 => by rw [hw2 g' h1 h2, hw1 g' h1 h2]; exact htf.uD g' h1 h2) hf3
      (fun q h => .inl (.inl (hX1 q h))) fun q _ => hl3 q
    have hbx3 : st3.data.regs.get64 .rbx = BitVec.ofNat 64 (3 * g) := by reg_auto [h2bx]
    refine free_stepR (env := E2) hP hcf3 hws hpc3 hfr hsp3 (hdi3 ▸ hsB3) (by decide)
      fun st4 hpc4 hsp4 hcf4 hf4 hn4 hl4 hcs4 => ?_
    rw [hdi3] at hf4 hn4 hl4
    obtain ⟨pf4, -⟩ := PF.step hP pf3 hcf3.kept (by decide) htf.sB.nw htf.sB.fresh hN.rf.os.symm
      (fun g' h1 h2 => by rw [hw3 g' h1 h2, hw2 g' h1 h2, hw1 g' h1 h2]; exact htf.sD g' h1 h2) hf4
      (fun q h => h.elim (fun h => .inr h) fun h => .inl (ax_out hP hsp3 h)) hl4
    exact .done _ (.inr ⟨⟨hpc4, hcf4, hsp4, (hcs4 .rbx rfl).trans hbx3, pf4⟩,
      fun q hs hu => (((hl4 q hs).trans (hl3 q)).trans (hl2 q hu)).trans (hl1 q), hn4,
      ((hl4 uP hsu.symm).trans (hl3 uP)).trans hn2⟩)
  · -- Not the last round: the round head with `r + 1`.
    ok_split yN_1 with ax bx sp r10 r12 r15 k1 k2 mm rg
    have hne : r ≠ lastOf m := fun h => NC7Conds.eq_f hc1.1
      (by rw [show (Sym.load 0 80 8).eval E = E.load 0 80 8 from rfl,
        show (Sym.load 0 64 8).eval E = E.load 0 64 8 from rfl, l80, l64, h])
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
    refine .done _ (.inl ⟨⟨hpc1, RF.of_eq hN.rf hd hm1.df (by reg_auto [htf.rsp]), by omega, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩, fun q => by rw [hd]⟩)
    · show st1.data.regs.get64 .r10 = _
      reg_auto [l96]
    · show st1.data.regs.get64 .r14 = _
      reg_auto [hN.r14]
    · show st1.data.regs.get64 .r12 = _
      reg_auto [l72]
    · rw [show reg st1.data .rbx = _ from reg_of hm1 bx]
      rfl
    · rw [show reg st1.data .r15 = _ from reg_of hm1 r15]
      rfl
    · show st1.data.regs.get64 .rbp = _
      reg_auto [hN.rbp]
    · rw [hd, Nat.add_sub_cancel]
      exact hN.sat
    · rw [hd]
      exact hN.out

end

end X86.Pilot.NC7Rg
