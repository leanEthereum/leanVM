module

public import X86.Pilot.NC13BodyN
import all X86.Pilot.NC13Walks
public meta import X86.Code.F.New_call_48a0ed0b
public meta import X86.Sym

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): a fold turn's calls

What the fold turns keep through writes to the stack (`fi_keep`, outside `FIOk`'s windows), ranges apart from a
pointwise fact (`apart_pt`), and the turn through `Acc8::reduce` (`s217`, `wU`).
-/

namespace X86.Pilot.NC13BodyF

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyN
open X86.Pilot.GkrMsgModel (addA add8 mul8 mulU8 accOff)

@[expose] public section

/-- Two ranges no byte of which is in both are apart. -/
theorem apart_pt {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ p, InRange b k p → ¬ InRange a n p) : Apart a n b k := by
  unfold NoWrap at ha hb
  unfold Apart
  by_cases h1 : a.toNat + n ≤ b.toNat
  · exact .inl h1
  by_cases h2 : b.toNat + k ≤ a.toNat
  · exact .inr h2
  exfalso
  have hlt : max a.toNat b.toNat < 2 ^ 64 := by omega
  have e : (BitVec.ofNat 64 (max a.toNat b.toNat)).toNat = max a.toNat b.toNat := by
    rw [BitVec.toNat_ofNat]; omega
  refine h (BitVec.ofNat 64 (max a.toNat b.toNat)) ?_ ?_
  · rw [inRange_iff (by omega), e]; omega
  · rw [inRange_iff (by omega), e]; omega

/-- A byte the fold turns may write: in the stack, off the frame words the cuts read, `j` and the group's words
(40..96), `r`'s splat (928..1056) and `acc` (1312..2336). -/
def FIOk (m : MachineData) (p : BitVec 64) : Prop :=
  (Z m).toNat ≤ p.toNat ∧ p.toNat < (Z m).toNat + 8200 ∧ ¬ Prot m p ∧
    (p.toNat < (G m).toNat + 40 ∨ (G m).toNat + 96 ≤ p.toNat) ∧
    (p.toNat < (G m).toNat + 928 ∨ (G m).toNat + 1056 ≤ p.toNat) ∧
    (p.toNat < (G m).toNat + 1312 ∨ (G m).toNat + 2336 ≤ p.toNat)

theorem loc_range {e : Nat} (he : e < 8) : 256 ≤ loc e ∧ loc e + 16 ≤ 384 := by
  unfold loc
  split
  · omega
  split
  · omega
  split <;> omega

/-- `Acc8::reduce` of `mul_unreduced`'s words: the product. -/
theorem red_mulU (a b : GkrMsgModel.V8) (e c : Nat) :
    ReduceMap.red64 (mulU8 a b e c 0) (mulU8 a b e c 1) = mul8 a b e c := rfl

section
variable [XHostV]

/-- **The fold turns' facts through writes to the stack.** -/
theorem fi_keep {m : MachineData} (hpre : PreX m) {b task t j : Nat} {d d' : MachineData} (h : FI m b task t j d)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ p, X p → FIOk m p)
    (hrsp : rspOf d' = G m + BitVec.ofNat 64 32) (hrbp : d'.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (hcf : CallFrame m (SA m) (svWs m) d') (hbx : d'.regs.get64 .rbx = G m + BitVec.ofNat 64 800)
    (h13 : d'.regs.get64 .r13 = G m + BitVec.ofNat 64 1056) (h14 : d'.regs.get64 .r14 = d.regs.get64 .r14)
    (h15 : d'.regs.get64 .r15 = d.regs.get64 .r15) : FI m b task t j d' := by
  have hP := hpre.toPre
  have hk : ∀ o, o + 8 ≤ 2368 → (40 ≤ o ∧ o + 8 ≤ 96 ∨ 96 ≤ o ∧ o + 8 ≤ 224 ∨ 928 ≤ o ∧ o + 8 ≤ 1056 ∨
      1312 ≤ o ∧ o + 8 ≤ 2336) → fwd m d'.dmem o = fwd m d.dmem o := fun o ho hp =>
    fwd_keep hP hf ho fun p hq => by
      have := hX p hq
      unfold FIOk Prot at this
      omega
  have hgi := h.gi
  have hgw := hgi.gw
  refine ⟨⟨tc_keep hpre hgi.tc hf (fun p hp => by
      have := hX p hp
      exact ⟨this.1, this.2.1, this.2.2.1⟩) hrsp hrbp hcf,
    ⟨hgw.t3, hgw.jlt, (hk 64 (by decide) (by omega)).trans hgw.w64, (hk 72 (by decide) (by omega)).trans hgw.w72,
      (hk 88 (by decide) (by omega)).trans hgw.w88, (hk 176 (by decide) (by omega)).trans hgw.w176⟩,
    (hk 40 (by decide) (by omega)).trans hgi.w40, (hk 80 (by decide) (by omega)).trans hgi.w80⟩,
    fun c hc e he c' hc' q hq => (hk _ (by unfold accOff; omega) (by unfold accOff; omega)).trans
      (h.acc c hc e he c' hc' q hq), h.np, h.rs, (hk 56 (by decide) (by omega)).trans h.w56,
    fun e he hh hh' => (hk _ (by omega) (by omega)).trans (h.splat e he hh hh'), hbx, h13, h14.trans h.r14,
    h15.trans h.r15⟩

/-- A group's word through writes to the stack. -/
theorem out_keep {m : MachineData} (hpre : PreX m) {b task t j : Nat} (hg : Grp m b task t j) {d d' : DataMem}
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ p, X p → FIOk m p) {q : Nat} (hq : q < 128) :
    word d' (grA m t task j + BitVec.ofNat 64 (8 * q)) = word d (grA m t task j + BitVec.ofNat 64 (8 * q)) := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  refine grp_keep hpre hg hq hf fun p hp => ?_
  have := hX p hp
  unfold FIOk at this
  rw [inRange_iff (by omega)]
  omega

/-- The saves lie off a frame window. -/
theorem svWs_off {m : MachineData} (hpre : Pre m) {lo n : Nat} (h : lo + n ≤ 2368) :
    ∀ p ∈ svWs m, ∀ j < 8, ¬ InRange (G m + BitVec.ofNat 64 lo) n (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  intro p hp j hj hin
  have e := g_add hpre (o := lo) (by omega)
  rw [inRange_iff (by rw [e]; omega), e] at hin
  exact svWs_G hpre p hp j hj ⟨by omega, by omega⟩

/-- **Through `Acc8::reduce`**: `r (lo + hi)` at 800. -/
theorem s217 {k : Nat} (hp : Placed code k) (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) :
    S217 k := by
  intro m hpre b task t j i st h
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hfi := h.fi
  have htc := hfi.gi.tc
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  let E := Env.ofMachine st.data [(G m, 2368)] (fun _ => 0) (Host.addrOf (k + 220)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (by simp [E])
  have hm : Match E SU st.data := by
    have h0 : Match E (init [2368] [(.rsp, .ptr 0 32), (.r13, .ptr 0 1056), (.rbx, .ptr 0 800)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨htc.rsp.trans (eval_ptr rfl 32).symm, hfi.r13.trans (eval_ptr rfl 1056).symm,
        hfi.rbx.trans (eval_ptr rfl 800).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)
  ok_split wU_ok with kp bx si di sp r13 ret ww rg
  refine walk_then hp wU hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) htc.cf
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp).trans (eval_ptr rfl 24)
  have eA : AccReduce.accOf st1.data = G m + BitVec.ofNat 64 1056 := (hm1.regs .rsi _ si).trans (eval_ptr rfl 1056)
  have eO : AccReduce.outOf st1.data = G m + BitVec.ofNat 64 800 := (hm1.regs .rdi _ di).trans (eval_ptr rfl 800)
  have hW1 : ∀ p, LimX (G m).toNat [(0, 24, 32)] p → (G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32 :=
    fun p hp => by
      rw [limX_cons] at hp
      exact hp.elim id fun h => absurd h limX_nil
  -- `G_SPILL` kept, apart from the stack.
  have hF1 := htc.frame.trans hf1
  have hTw : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (AccReduce.T + BitVec.ofNat 64 o) =
      word m.dmem (AccReduce.T + BitVec.ofNat 64 o) := fun o ho => rdW hF1 (fun p hp => by
    rcases hp with hp | hp
    · exact (wr_rd hpre (frT_wr hp)).2.1
    · have := hW1 p hp
      exact (hpre.zRd p (by rw [inRange_iff (by omega)]; omega)).2.1) hP.tNw ho
  have hTZ : ∀ o n, o + n ≤ 2368 → 0 < n → Apart AccReduce.T 16 (G m + BitVec.ofNat 64 o) n := fun o n ho hn => by
    have e := g_add hP (o := o) (by omega)
    refine apart_pt hP.tNw (by unfold NoWrap; rw [e]; omega) (by decide) hn fun p hp => ?_
    rw [inRange_iff (by rw [e]; omega), e] at hp
    exact (hpre.zRd p (by rw [inRange_iff (by omega)]; omega)).2.1
  have hPre : AccReduce.Pre st1.data := by
    obtain ⟨aM, aN⟩ := mapG hP hk1 (o := 1056) (n := 256) (by decide)
    obtain ⟨oM, oN⟩ := mapG hP hk1 (o := 800) (n := 128) (by decide)
    obtain ⟨kM, kN⟩ := mapG hP hk1 (o := 24) (n := 8) (by decide)
    have e1 := g_add hP (o := 1056) (by decide)
    have e2 := g_add hP (o := 800) (by decide)
    have e3 := g_add hP (o := 24) (by decide)
    have h0 := hTw 0 (by decide)
    simp only [BitVec.add_zero] at h0
    exact ⟨eA ▸ aM, eA ▸ aN, eO ▸ oM, eO ▸ oN, hsp1 ▸ kM, hsp1 ▸ kN, hP.tMap.of_kept hk1, hP.tNw, h0.trans hP.t0,
      (hTw 8 (by decide)).trans hP.t1, by rw [eA, e1]; omega, by rw [eO, e2]; omega,
      by rw [eA, eO]; unfold Apart; rw [e1, e2]; omega, by rw [eA, hsp1]; unfold Apart; rw [e1, e3]; omega,
      by rw [eA]; exact Or.symm (hTZ 1056 256 (by decide) (by decide)),
      by rw [eO, hsp1]; unfold Apart; rw [e2, e3]; omega,
      by rw [eO]; exact Or.symm (hTZ 800 128 (by decide) (by decide)),
      by rw [hsp1]; exact Or.symm (hTZ 24 8 (by decide) (by decide))⟩
  refine CallFrame.step hcf1 hpc1 hred hPre (X := InRange (G m + BitVec.ofNat 64 800) 128)
    (fun d' hq => ⟨eO ▸ hq.2.1, hq.2.2⟩) (svWs_off hP (by decide))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hwd, hf2, -⟩ := hq
  rw [eO] at hf2
  have e2 := g_add hP (o := 800) (by decide)
  have hX : ∀ p, (LimX (G m).toNat [(0, 24, 32)] p ∨ InRange (G m + BitVec.ofNat 64 800) 128 p) → FIOk m p :=
    fun p hp => by
      unfold FIOk Prot
      rcases hp with hp | hp
      · have := hW1 p hp; omega
      · rw [inRange_iff (by rw [e2]; omega), e2] at hp; omega
  have hf := hf1.trans hf2
  have hfw : ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 800 ∨ 928 ≤ o) → (o + 8 ≤ 24 ∨ 32 ≤ o) →
      fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o ho h1 h2 => fwd_keep hP hf ho fun p hq => by
    rcases hq with hq | hq
    · have := hW1 p hq; omega
    · rw [inRange_iff (by rw [e2]; omega), e2] at hq; omega
  have hg := grp_of htc hfi.gi.gw.t3 hfi.gi.gw.jlt
  refine ⟨hpc2, fi_keep hpre hfi hf hX (by rw [rsp_back hsp1 hsp2])
    ((hcs2 .rbp rfl).trans ((keep_reg hm1 kp .rbp (by simp)).trans htc.rbp)) hcf2
    ((hcs2 .rbx rfl).trans ((hm1.regs .rbx _ bx).trans (eval_ptr rfl 800)))
    ((hcs2 .r13 rfl).trans ((hm1.regs .r13 _ r13).trans (eval_ptr rfl 1056)))
    ((hcs2 .r14 rfl).trans (keep_reg hm1 kp .r14 (by simp)))
    ((hcs2 .r15 rfl).trans (keep_reg hm1 kp .r15 (by simp))), h.i8,
    (hcs2 .r12 rfl).trans ((keep_reg hm1 kp .r12 (by simp)).trans h.r12),
    fun q hq => (out_keep hpre hg hf hX (by have := h.i8; omega)).trans (h.out q hq),
    fun e he hh hh' => (hfw _ (by have := loc_range he; omega) (by have := loc_range he; omega)
      (by have := loc_range he; omega)).trans (h.lo e he hh hh'), fun e he c hc => ?_⟩
  have hacc : ∀ h' < 2, AccReduce.accW st1.data e c h' = mulU8 (rV m) (add8 (loV m t task j i) (hiV m t task j i))
      e c h' := fun h' hh' => by
    unfold AccReduce.accW
    rw [eA, offG]
    refine (fwd_keep hP hf1 (o := 1056 + accOff e c h') (by unfold accOff; omega) fun p hq => ?_).trans
      (h.mu e he c hc h' hh')
    have := hW1 p hq
    omega
  unfold fwd
  rw [show 800 + 16 * e + 8 * c = 800 + (16 * e + 8 * c) by omega, ← offG, ← eO, hwd e he c hc,
    hacc 0 (by decide), hacc 1 (by decide), red_mulU]

end

end

end X86.Pilot.NC13BodyF
