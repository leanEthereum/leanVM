module

public import X86.Pilot.LiftGeo
public import X86.Pilot.LiftLemmas
import all X86.Pilot.LiftWalks
public meta import X86.Code.F.New_call_31
public meta import X86.Sym

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): the entry, `memset`, the patterns' start

The prologue to the first block's head or the exit (`entry`: `wE`, `wP`), `out` zeroed by `memset` (`memsetStep`:
`wM`, `memset`'s contract through `CallFrame.step`), and past it the first pattern or the rings (`zStep`: `wA`). Also
the step lemmas the later modules share: a register a walk keeps (`kp_reg`), `Base` and `Blk` when memory is
unchanged, a zero test (`eqz`).
-/

namespace X86.Pilot.LiftSteps1

open X86.Sym X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo X86.Pilot.LiftLemmas

@[expose] public section

theorem wE_regs : (wE.S0.reg .rsp == some (.bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584))
    (.lit 2784)) && wE.S0.reg .rdi == some (.reg .rdi) && wE.S0.reg .rsi == some (.reg .rsi) &&
    wE.S0.reg .rdx == some (.reg .rdx) && wE.S0.regions == [56]) = true := by decide +kernel

/-! ## Shared step lemmas -/

theorem kp_reg [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : kp S qs = true) (q : Reg64) (hq : q ∈ qs) : d.regs.get64 q = (Sym.reg q).eval E :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

/-- An equality test with zero of a number below `2 ^ 64`. -/
theorem eqz {c : Nat} (hc : c < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 c)) (BitVec.ofNat 64 0) =
      decide (c = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc]

theorem fwd_dmem {m : MachineData} {d d' : DataMem} (h : d' = d) (o : Nat) : fwd m d' o = fwd m d o := by rw [h]

section
variable [Host]

omit [Host] in
theorem cst_dmem {m : MachineData} {d d' : DataMem} (h : d' = d) (hC : Cst m d) : Cst m d' := by rw [h]; exact hC

omit [Host] in
theorem base_dmem {m : MachineData} {st st' : MachineState} (hB : Base m st) (hd : st'.data.dmem = st.data.dmem)
    (hrsp : rspOf st'.data = G m + BitVec.ofNat 64 32) (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (hdf : st'.data.df = st.data.df) : Base m st' :=
  ⟨hrsp, hrbp.trans hB.rbp, hB.cf.keep (X := fun _ => False) (fun p _ => by rw [hd]) (fun _ _ _ _ h => h) hdf
    (by rw [hd]; exact Kept.refl _), cst_dmem hd hB.cst⟩

theorem blk_dmem {m : MachineData} {h : Nat} {st st' : MachineState} (hb : Blk m h st)
    (hd : st'.data.dmem = st.data.dmem) : Blk m h st' :=
  ⟨hb.ge, hb.lt, by rw [hd]; exact hb.frame, by rw [hd]; exact hb.done⟩

omit [Host] in
theorem outw_dmem {m : MachineData} {d d' : DataMem} (h : d' = d) {f : Nat → Nat → BitVec 64} (hO : OutW m d f) :
    OutW m d' f := by rw [h]; exact hO

/-- The saves and the return address lie above the frame. -/
theorem svWs_G {m : MachineData} (hpre : Pre m) : ∀ p ∈ svWs m, ∀ j < 8,
    ¬((G m).toNat ≤ (LiftModel.SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat ∧
      (LiftModel.SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat < (G m).toNat + 2816) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  intro p hp j hj hL
  have hp1 : p.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hL
  omega

/-! ## The entry -/

omit [Host] in
/-- RSP after the prologue's alignment: the frame's base plus 32. -/
theorem rsp_al {m : MachineData} (x : BitVec 64) (hx : x = LiftModel.SA m) :
    BinOp.apply .sub .W64 (BinOp.apply .and .W64 x (BitVec.ofNat 64 18446744073709551584)) (BitVec.ofNat 64 2784) =
      G m + BitVec.ofNat 64 32 := by
  subst hx
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold G
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  generalize (LiftModel.SA m &&& BitVec.ofNat 64 18446744073709551584).toNat = a
  omega

/-- The pushes: the saves and the return address as `CallFrame` has them, RSP at the frame's base plus 32. -/
theorem push_cf {m : MachineData} (hpre : Pre m) {st1 : MachineState}
    (hm1 : Match (Env.ofMachine m [(LiftModel.SA m, 56)] (fun _ => 0) 0) wE.S0 st1.data) :
    CallFrame m (LiftModel.SA m) (svWs m) st1.data ∧ rspOf st1.data = G m + BitVec.ofNat 64 32 ∧
      st1.data.regs.get64 .rbp = LiftModel.SA m + BitVec.ofNat 64 40 ∧
      SameOutside m.dmem st1.data.dmem (InRange (LiftModel.SA m + BitVec.ofNat 64 0) 48) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hT := fxK hpre
  have hSA : Mapped m.dmem (LiftModel.SA m) 56 ∧ NoWrap (LiftModel.SA m) 56 :=
    part_ok hT.1 hT.2 (Kept.refl _) (by omega) (by omega)
  have hwf0 : (Env.ofMachine m [(LiftModel.SA m, 56)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨hSA, trivial⟩ (List.pairwise_singleton _ _)
  ok_split wE_ok with hbp1 hs0 hs1 hs2 hs3 hs4 hs5 hww1
  ok_split wE_regs with hsp1 hdi1 hsi1 hdx1 hrg1
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (LiftModel.SA m + BitVec.ofNat 64 0) 48) :=
    hm1.sameOutside_range hwf0 hww1 (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hSA.2.mono (by omega))
      (by decide)
  have hw : ∀ o, o + 8 ≤ 56 → word st1.data.dmem (LiftModel.SA m + BitVec.ofNat 64 o) =
      (loadSym wE.S0.mem 0 o 8).eval (Env.ofMachine m [(LiftModel.SA m, 56)] (fun _ => 0) 0) :=
    fun o ho => hm1.word hwf0 (r := 0) (sz := 56) (by rw [hrg1]; rfl) rfl ho
  refine ⟨⟨fun p hp => ?_, hm1.df, hm1.kept hwf0⟩, ?_, (hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40), hf1⟩
  · simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hw 0 (by decide)).trans (by rw [hs0]; rfl)
    · exact (hw 8 (by decide)).trans (by rw [hs1]; rfl)
    · exact (hw 16 (by decide)).trans (by rw [hs2]; rfl)
    · exact (hw 24 (by decide)).trans (by rw [hs3]; rfl)
    · exact (hw 32 (by decide)).trans (by rw [hs4]; rfl)
    · exact (hw 40 (by decide)).trans (by rw [hs5]; rfl)
    · show word st1.data.dmem (LiftModel.SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
      rw [hf1.word fun j hj h => by
        rw [inRange_iff (by rw [BitVec.add_zero]; omega), BitVec.add_zero,
          toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
        omega, sa48]
  · rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    exact rsp_al _ (ptr0 rfl)

/-- **The entry**: the pushes, the frame, the closure's copies; the first block's head, or no blocks. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => AtH k m (sOf m) st ∨ EX k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hT := fxK hpre
  have hs := sep hpre
  have hSA : Mapped m.dmem (LiftModel.SA m) 56 ∧ NoWrap (LiftModel.SA m) 56 :=
    part_ok hT.1 hT.2 (Kept.refl _) (by omega) (by omega)
  let E0 := Env.ofMachine m [(LiftModel.SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨hSA, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_regs with hsp1 hdi1 hsi1 hdx1 hrg1
  refine walk_then hp wE hwf0 (by walk_ret) rfl hm0 ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hcf1, hrsp1, hrbp1, hf1⟩ := push_cf hpre hm1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hrdi1 : st1.data.regs.get64 .rdi = clOf m := hm1.regs .rdi _ hdi1
  have hrsi1 : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := hm1.regs .rsi _ hsi1
  have hrdx1 : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := hm1.regs .rdx _ hdx1
  have hmG := mapG0 hpre hk1
  have hC := fxC hpre
  have kC := hs.kC
  unfold Apart at kC
  have c0 := hC.2
  unfold NoWrap at c0
  let EP := Env.ofMachine st1.data [(G m, 2816), (clOf m, 40)] (fun _ => 0) 0
  have a1 : Apart (G m) 2816 (clOf m) 40 := by unfold Apart; omega
  have hwfP : EP.WF := Env.wf_of ⟨hmG, ⟨hC.1.of_kept hk1, hC.2⟩, trivial⟩ (by simp [EP, a1])
  have hcl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval EP = cw m o := fun o ho => by
    have e : (clOf m + BitVec.ofNat 64 o).toNat = (clOf m).toNat + o := toNat_add_ofNat _ _ (by omega)
    refine (load_eq (r := 1) rfl (hC.1.of_kept hk1) ho).trans (keepW hf1 (by rw [e]; omega) fun p hp => ?_)
    rw [inRange_iff (by rw [BitVec.add_zero]; omega), BitVec.add_zero] at hp
    rw [e]
    omega
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [2816, 40] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 32).symm, hrdi1.trans (ptr0 rfl).symm, trivial⟩
        trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
  ok_split wP_0 with s0sp s0kp s0ww s0rg
  ok_split wP_1 with s1sp s115 s1si s1kp s148 s172 s196 s1104 s1128 s1136 s1ww s1rg
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval EP = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rsi).eval EP = _ from hrsi1, show (Sym.reg .rdx).eval EP = _ from hrdx1]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  -- What the prologue's walk keeps: the saves and the return address, the frame's writes inside the stack.
  have keep : ∀ (S : SState) (st' : MachineState) (lim : List (Nat × Nat × Nat)), Match EP S st'.data →
      writesWithin S lim = true → lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 2816)) = true →
      CallFrame m (LiftModel.SA m) (svWs m) st'.data ∧ SameOutside m.dmem st'.data.dmem (InRange (T m) 2912) := by
    intro S st' lim hm' hw hl
    have hf := hm'.sameOutside_within hwfP hw
    have hX : ∀ q : BitVec 64, (∃ p ∈ lim, ∃ b sz, EP.regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < b.toNat + p.2.2) → (G m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat + 2816 := by
      intro q ⟨p, hp, b, sz, hb, h1, h2⟩
      have hq := List.all_eq_true.mp hl p hp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
      rw [show EP.regions = [(G m, 2816), (clOf m, 40)] from rfl, hq.1] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      omega
    refine ⟨hcf1.keep hf (fun p hp j hj h => svWs_G hpre p hp j hj (hX _ h)) hm'.df (hm'.kept hwfP),
      (hf1.trans hf).mono fun q hq => ?_⟩
    rw [inRange_iff (by omega)]
    rcases hq with hq | hq
    · rw [inRange_iff (by rw [BitVec.add_zero]; omega), BitVec.add_zero] at hq
      omega
    · have := hX q hq
      omega
  refine walk_then hp wP hwfP (by walk_ret) hpc1 hmP ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- No blocks.
    have hes := (hcond _ hc.1).mp rfl
    obtain ⟨hcf, hfr⟩ := keep _ st' _ hm' s0ww (by decide)
    exact ⟨hpc', (hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32),
      (kp_reg hm' s0kp .rbp (by simp)).trans hrbp1, hcf, hfr.mono fun q hq => .inr hq,
      fun h' h1 h2 => absurd h2 (by omega)⟩
  · -- The first block's head.
    have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    obtain ⟨hcf, hfr⟩ := keep _ st' _ hm' s1ww (by decide)
    have hw : ∀ o, o + 8 ≤ 2816 → fwd m st'.data.dmem o = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (sz := 2816) (by rw [s1rg]; rfl) rfl ho
    refine ⟨hpc', (hm'.regs .rsi _ s1si).trans (hrsi1.trans (toN _)), (hm'.regs .r15 _ s115).trans (eval_ptr rfl 736),
      ⟨Nat.le_refl _, hlt, hfr.mono fun q hq => .inr hq, fun h' h1 h2 => absurd h2 (by omega)⟩,
      ⟨(hm'.regs .rsp _ s1sp).trans (eval_ptr rfl 32), (kp_reg hm' s1kp .rbp (by simp)).trans hrbp1, hcf,
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
    · exact (hw 48 (by decide)).trans (by rw [s148]; exact hcl1 0 (by decide))
    · exact (hw 72 (by decide)).trans (by rw [s172]; exact hcl1 24 (by decide))
    · exact (hw 96 (by decide)).trans (by rw [s196]; exact hcl1 32 (by decide))
    · exact (hw 104 (by decide)).trans (by rw [s1104]; exact hrdx1)
    · exact (hw 128 (by decide)).trans (by rw [s1128]; exact hcl1 8 (by decide))
    · exact (hw 136 (by decide)).trans (by rw [s1136]; exact hcl1 16 (by decide))


/-! ## `memset` -/

/-- `memset`'s frame: `out` and its red zone below the call's return address. -/
theorem ms_lw {m : MachineData} (hpre : Pre m) {d : MachineData} (hdi : Memset.dst d = G m + BitVec.ofNat 64 736)
    (hdx : Memset.len d = 1024) (hsp : rspOf d = G m + BitVec.ofNat 64 24) {p : BitVec 64}
    (h : InRange (Memset.dst d) (Memset.len d) p ∨ InRange (Memset.zone d) 40 p) : LW m p := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have e736 := g_add hpre (o := 736) (by decide)
  have hz : (Memset.zone d).toNat = (G m).toNat - 16 := by
    unfold Memset.zone
    rw [hsp, BitVec.toNat_sub, g_add hpre (by decide), BitVec.toNat_ofNat]
    omega
  unfold LW
  rcases h with h | h
  · rw [hdi, hdx, inRange_iff (by rw [e736]; omega), e736] at h
    omega
  · rw [inRange_iff (by rw [hz]; omega), hz] at h
    omega

/-- **`out` zeroed**: from the block's head, `h` saved at 40, `memset(out, 0, 1024)`. -/
theorem memsetStep {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    {m : MachineData} (hpre : Pre m) {h : Nat} (st : MachineState) (hH : AtH k m h st) :
    Eventually (step1 Host.exe) (AtZ k m h) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hH.base
  have hk := hB.cf.kept
  have hT := fxK hpre
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => 0) (Host.addrOf (k + 30)).toBitVec
  have hwf : E.WF := envG hpre hk _ _
  have hm : Match E SM st.data := matchSM hpre hB.rsp _ _
  ok_split wM_ok with hdx hsi hdi hsp h40 hww
  ok_split wM_kp with hret hkp hrg
  refine walk_then hp wM hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (LW m) := walk_lw hm1 hwf hww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 : CallFrame m (LiftModel.SA m) (svWs m) st1.data :=
    hB.cf.keep hf1 (fun p hp j hj h => svWs_out hpre p hp j hj h) hm1.df hk1
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
  have hdst : Memset.dst st1.data = G m + BitVec.ofNat 64 736 := (hm1.regs .rdi _ hdi).trans hH.r15
  have hlen : Memset.len st1.data = 1024 := by
    show (st1.data.regs.get64 .rdx).toNat = 1024
    rw [hm1.regs .rdx _ hdx]
    rfl
  have hbyte : Memset.byte st1.data = 0 := by
    unfold Memset.byte
    rw [show reg st1.data .rsi = BitVec.ofNat 64 0 from hm1.regs .rsi _ hsi]
    decide
  have hz : (Memset.zone st1.data).toNat = (G m).toNat - 16 := by
    unfold Memset.zone
    rw [hsp1, BitVec.toNat_sub, g_add hpre (by decide), BitVec.toNat_ofNat]
    omega
  have hkm := hk.trans hk1
  have hP : Memset.Pre st1.data := by
    obtain ⟨hmO, hnO⟩ := mapG hpre hkm (o := 736) (n := 1024) (by decide)
    have e736 := g_add hpre (o := 736) (by decide)
    have hzk := part_ok (b := Memset.zone st1.data) (n := 48) hT.1 hT.2 hkm (by omega) (by omega)
    refine ⟨?_, ?_, hzk.1, hzk.2, ?_, ?_, hcf1.df.trans hpre.df⟩
    · rw [hdst, hlen]; exact hmO
    · rw [hdst, hlen]; exact hnO
    · rw [hdst, hlen]; unfold Apart; rw [e736, hz]; omega
    · rw [hsp1, g_add hpre (by decide)]; omega
  refine CallFrame.step hcf1 hpc1 hms hP (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (fun p hp j hj h => svWs_out hpre p hp j hj (ms_lw hpre hdst hlen hsp1 h)) fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  obtain ⟨hz2, -, hf2, hsv2⟩ := hq
  have hX2 : ∀ p, (InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p) →
      LW m p := fun p h => ms_lw hpre hdst hlen hsp1 h
  rw [hdst, hlen, hbyte] at hz2
  have hmO := (mapG hpre (hkm.trans hsv2.2.1) (o := 736) (n := 1024) (by decide)).1
  refine .done _ ⟨hpc2, ?_, fun x hx w hw => ?_, blk_keep hpre (blk_keep hpre hH.blk hf1 fun p h => lw_T hpre h) hf2
    fun p h => lw_T hpre (hX2 p h), ⟨rsp_back hsp1 hsp2, ?_, hcf2,
      cst_keep hpre (cst_keep hpre hB.cst hf1 fun p h => h) hf2 hX2⟩⟩
  · have e40 := g_add hpre (o := 40) (by decide)
    have e736 := g_add hpre (o := 736) (by decide)
    unfold fwd
    rw [keepW hf2 (by rw [e40]; omega) fun p hp => by
      rcases hp with hp | hp
      · rw [hdst, hlen, inRange_iff (by rw [e736]; omega), e736] at hp
        rw [e40]
        omega
      · rw [inRange_iff (by rw [hz]; omega), hz] at hp
        rw [e40]
        omega]
    rw [hm1.word hwf (r := 0) (sz := 2816) (by rw [hrg]; rfl) rfl (o := 40) (by decide), h40]
    exact hH.rsi
  · unfold fwd
    rw [show 736 + 16 * x + 8 * w = 736 + (16 * x + 8 * w) by omega, ← offA]
    exact word_zero_of hz2 hmO (by omega)
  · exact (hcs2 .rbp rfl).trans ((kp_reg hm1 hkp .rbp (by simp)).trans hB.rbp)

/-! ## The patterns' start -/

/-- The environment of the walk past `memset`: the frame, `Terms`. -/
theorem envA {m : MachineData} (hpre : Pre m) {h : Nat} {st : MachineState} (hb : Blk m h st) (hB : Base m st)
    (ret : BitVec 64) :
    (Env.ofMachine st.data [(G m, 2816), (termsP m, 72)] (fun _ => 0) ret).WF ∧
      Match (Env.ofMachine st.data [(G m, 2816), (termsP m, 72)] (fun _ => 0) ret) LiftWalks.SA st.data ∧
      ∀ o, o + 8 ≤ 72 → (Sym.load 1 o 8).eval (Env.ofMachine st.data [(G m, 2816), (termsP m, 72)] (fun _ => 0) ret)
        = tw m o := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hs := sep hpre
  have hk := hB.cf.kept
  have hR := fxR hpre
  have a1 := g_apart hpre hs.kR.symm
  refine ⟨Env.wf_of ⟨mapG0 hpre hk, ⟨hR.1.of_kept hk, hR.2⟩, trivial⟩ (by simp [a1]), ?_,
    fun o ho => loadIn hpre (Nat.le_of_lt hb.lt) hb.frame hk (r := 1) rfl hR.1 hR.2 hs.kR.symm hs.oR.symm ho⟩
  have h0 : Match (Env.ofMachine st.data [(G m, 2816), (termsP m, 72)] (fun _ => 0) ret)
      (init [2816, 72] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
  refine (h0.withAlias ?_).withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
  rw [show (Sym.load 0 48 8).eval (Env.ofMachine st.data [(G m, 2816), (termsP m, 72)] (fun _ => 0) ret) =
    fwd m st.data.dmem 48 from ldG rfl (mapG0 hpre hk).1 (by decide), hB.cst.c48,
    Env.base_eq (b := termsP m) (n := 72) rfl]
  exact (BitVec.add_zero _).symm

/-- **Past `memset`**: no patterns (to the rings), or the first pattern's head. -/
theorem zStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h : Nat} (st : MachineState)
    (hZ : AtZ k m h st) : Eventually (step1 Host.exe) (fun st' => AtP k m h 0 st' ∨ AtR0 k m h st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hZ.base
  have hk := hB.cf.kept
  obtain ⟨hwf, hm, hld⟩ := envA hpre hZ.blk hB 0
  let E := Env.ofMachine st.data [(G m, 2816), (termsP m, 72)] (fun _ => 0) 0
  have hP := fxP hpre
  have h40 : E.load 1 40 8 = BitVec.ofNat 64 (patsN m) := (hld 40 (by decide)).trans (toN _)
  have hpn : patsN m < 2 ^ 64 := (tw m 40).isLt
  have hcond : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 40 8) (.load 1 40 8)) (.lit 0)).eval E = b →
      (b = true ↔ patsN m = 0) := by
    intro b hb
    simp only [SBool.eval, Sym.eval, h40, eqz hpn] at hb
    rw [← hb, decide_eq_true_iff]
  ok_split wA_0 with s0sp s0kp s0mem s0rg
  ok_split wA_1 with s1sp s1bx s1kp s156 s1ww s1rg
  refine walk_then hp wA hwf (by walk_ret) hZ.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- No patterns.
    have h0 := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    refine ⟨hpc', (fwd_dmem hd 40).trans hZ.w40, fun x hx w hw => ?_, blk_dmem hZ.blk hd,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩
    rw [ringAcc_zero, h0, patAcc_zero, fwd_dmem hd]
    exact hZ.out x hx w hw
  · -- The first pattern.
    have h0 : patsN m ≠ 0 := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      exact this
    have hf := walk_lw hm' hwf s1ww rfl (by decide)
    refine ⟨hpc', by omega, ?_, ⟨?_, ?_⟩, fun x hx w hw => ?_, blk_keep hpre hZ.blk hf fun p h => lw_T hpre h,
      base_keep hpre hB hf (fun p h => h) ((hm'.regs .rsp _ s1sp).trans (eval_ptr rfl 32))
        (kp_reg hm' s1kp .rbp (by simp)) hm'.df (hm'.kept hwf)⟩
    · rw [hm'.regs .rbx _ s1bx, hld 32 (by decide)]
      unfold patA patsP
      rw [Nat.mul_zero, BitVec.add_zero]
    · rw [walk_avoid hm' hwf s1ww rfl (lo := 40) (hi := 48) (by decide) (Nat.le_refl _) (by decide) (by decide)]
      exact hZ.w40
    · unfold fwd
      rw [hm'.word hwf (r := 0) (sz := 2816) (by rw [s1rg]; rfl) rfl (o := 56) (by decide), s156]
      exact patEnd_eval (hld 32 (by decide)) h40
    · rw [walk_out hm' hwf s1ww rfl (by decide) hZ.out x hx w hw, patAcc_zero]

end

end

end X86.Pilot.LiftSteps1
