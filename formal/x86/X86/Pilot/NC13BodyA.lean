module

public import X86.Pilot.NC13BodyN
import all X86.Pilot.NC13Walks
public meta import X86.Code.F.New_call_13
public meta import X86.Sym

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): the calls to `add_message`

`add_message` called from the frame (`add_step`: the group's 1024 bytes in RDI, `eq.lanes` at 1056, `acc` at 1312),
after the fold (`s246`, `wL`) and for a half group of the `None` arm (`s286`, `wD`).
-/

namespace X86.Pilot.NC13BodyA

open X86.Sym X86.Cfg X86.Code.F.New_call_13 X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyN
open X86.Pilot.GkrMsgModel (V8 A8 addA add8 mul8 mulU8 message accOff)

@[expose] public section

/-! ## Helpers -/

theorem al_test {x : BitVec 64} {b : Bool} (h : low .W8 x = if b then 1 else 0) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x x) (BitVec.ofNat 64 0) = !b := by
  simp only [CmpOp.apply, BinOp.apply, low_ext, BitVec.and_self, h]
  cases b <;> decide

/-- Two ranges apart, from no byte of the second in the first. -/
theorem apart_of_pt {a b : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n') (hn : 0 < n) (hn' : 0 < n')
    (h : ∀ p, InRange b n' p → ¬ InRange a n p) : Apart a n b n' := by
  unfold Apart
  unfold NoWrap at ha hb
  by_cases h1 : a.toNat + n ≤ b.toNat
  · exact .inl h1
  by_cases h2 : b.toNat + n' ≤ a.toNat
  · exact .inr h2
  exfalso
  by_cases hab : a.toNat ≤ b.toNat
  · refine h b ?_ ?_
    · rw [inRange_iff hb]
      omega
    · rw [inRange_iff ha]
      omega
  · refine h a ?_ ?_
    · rw [inRange_iff hb]
      omega
    · rw [inRange_iff ha]
      omega

/-- Two `F128x8`s agree at element `e`. -/
def Ag (e : Nat) (a a' : V8) : Prop := ∀ h < 2, a e h = a' e h

theorem ag_add {e : Nat} {a a' b b' : V8} (ha : Ag e a a') (hb : Ag e b b') : Ag e (add8 a b) (add8 a' b') :=
  fun h hh => by simp only [add8, ha h hh, hb h hh]

theorem ag_mul {e : Nat} {a a' b b' : V8} (ha : Ag e a a') (hb : Ag e b b') : Ag e (mul8 a b) (mul8 a' b') :=
  fun _ _ => by simp only [mul8, ha 0 (by decide), ha 1 (by decide), hb 0 (by decide), hb 1 (by decide)]

theorem mulU8_ag {e : Nat} {a a' b b' : V8} (ha : Ag e a a') (hb : Ag e b b') (c q : Nat) :
    mulU8 a b e c q = mulU8 a' b' e c q := by
  simp only [mulU8, ha 0 (by decide), ha 1 (by decide), hb 0 (by decide), hb 1 (by decide)]

/-- `add_message`'s terms at element `e` read the inputs at `e` alone. -/
theorem message_congr {e : Nat} {eq eq' : V8} {g g' : Nat → V8} (he : Ag e eq eq') (hg : ∀ j < 8, Ag e (g j) (g' j))
    (i c q : Nat) : message eq g i e c q = message eq' g' i e c q := by
  have a0 := ag_mul he (hg 0 (by decide))
  have d0 := ag_mul he (ag_add (hg 0 (by decide)) (hg 4 (by decide)))
  have l0 := ag_mul a0 (hg 1 (by decide))
  have l2 := ag_mul d0 (ag_add (hg 1 (by decide)) (hg 5 (by decide)))
  have l1 := ag_add (ag_add (ag_mul (ag_add a0 d0) (hg 5 (by decide))) l0) l2
  have r0 := ag_mul (hg 2 (by decide)) (hg 3 (by decide))
  have r2 := ag_mul (ag_add (hg 2 (by decide)) (hg 6 (by decide))) (ag_add (hg 3 (by decide)) (hg 7 (by decide)))
  have r1 := ag_add (ag_add (ag_mul (hg 6 (by decide)) (hg 7 (by decide))) r0) r2
  unfold message
  rcases i with _ | _ | _ | i <;>
    simp only [addA, mulU8_ag l0 r0, mulU8_ag l2 r2, mulU8_ag l1 r1,
      mulU8_ag (ag_add (ag_add l0 l1) l2) (ag_add (ag_add r0 r1) r2), mulU8_ag (ag_add l0 l2) (ag_add r0 r2),
      mulU8_ag (ag_add l1 l2) (ag_add r1 r2)]

theorem grpAcc_some {m : MachineData} {t task j : Nat} (hnp : pad m t task j = false) (hrs : rSome m = true)
    (heq : eqS m ≠ 0) (c : Nat) :
    grpAcc m t task j c = message (eqL m (gK m task j)) (fun j' e h => grpW m t task j (2 * (8 * e + j') + h)) c := by
  have he : (eqS m == 0) = false := by simpa using heq
  simp only [grpAcc, hnp, he, hrs, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

theorem accH_succ (m : MachineData) (t task j i c : Nat) :
    accH m t task j (i + 1) c = addA (accH m t task j i c) (halfA m t (kH m task j i) c) := by
  unfold accH
  rw [List.range_succ, List.foldl_append]
  rfl

section
variable [Host]

/-- A half group's rows lie inside the tree's rows (`pad` false, the rows a multiple of 128 values). -/
theorem kH_bound {m : MachineData} (hpre : Pre m) {t task j i : Nat} (ht : t < 3) (hi : i < 2)
    (hnp : pad m t task j = false) : (kH m task j i <<< 6).toNat + 64 * (2 - i) ≤ (rowsN m t).toNat := by
  have h128 := hpre.rowsM t ht
  have hsp := hpre.sp
  simp only [pad, Bool.or_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def] at hnp
  have h1 := hnp.1
  rw [hsp] at h1
  have hg := (gK m task j).isLt
  have hr := (rowsN m t).isLt
  simp only [BitVec.toNat_mul, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h1
  unfold kH
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [↓reduceIte, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
    generalize (gK m task j).toNat = g at *
    generalize (rowsN m t).toNat = r at *
    omega
  · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
    generalize (gK m task j).toNat = g at *
    generalize (rowsN m t).toNat = r at *
    omega

/-- The bytes `add_message` writes, called from the frame: `acc` at 1312 or below RSP's 24. -/
def AddX (m : MachineData) (p : BitVec 64) : Prop :=
  (G m).toNat + 1312 ≤ p.toNat ∧ p.toNat < (G m).toNat + 2336 ∨
    (G m).toNat - 4832 ≤ p.toNat ∧ p.toNat < (G m).toNat + 24

/-- **`add_message` called from the frame** (RSP at 24): the group's 1024 bytes in RDI, apart from the stack;
`eq.lanes` at 1056, `acc` at 1312, `acc += message`. -/
theorem add_step {k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m : MachineData}
    (hpre : PreX m) (hcf : CallFrame m (SA m) (svWs m) st.data) (hpc : Stop.Ok env k st (.call addL i))
    (hadd : Spec (Labels.label addL) GkrMsgModel.Pre GkrMsgModel.Post)
    (hsp : rspOf st.data = G m + BitVec.ofNat 64 24) {g : BitVec 64}
    (hdi : st.data.regs.get64 .rdi = g) (hsi : st.data.regs.get64 .rsi = G m + BitVec.ofNat 64 1056)
    (hdx : st.data.regs.get64 .rdx = G m + BitVec.ofNat 64 1312)
    (hgM : Mapped st.data.dmem g 1024) (hgN : NoWrap g 1024) (hgZ : Apart g 1024 (Z m) 8200)
    (hT0 : word st.data.dmem AccReduce.T = BitVec.ofNat 64 VecLanes.G0)
    (hT1 : word st.data.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m + BitVec.ofNat 64 32 →
      (∀ c < 4, ∀ e < 8, ∀ c' < 2, ∀ q < 2, fwd m st'.data.dmem (1312 + (256 * c + accOff e c' q)) =
        fwd m st.data.dmem (1312 + (256 * c + accOff e c' q)) ^^^
          message (fun e h => fwd m st.data.dmem (1056 + 16 * e + 8 * h))
            (fun j e h => word st.data.dmem (g + BitVec.ofNat 64 (16 * (8 * e + j) + 8 * h))) c e c' q) →
      SameOutside st.data.dmem st'.data.dmem (AddX m) → CallFrame m (SA m) (svWs m) st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hk : Kept m.dmem st.data.dmem := hcf.kept
  have e24 := g_add hP (o := 24) (by decide)
  have e1056 := g_add hP (o := 1056) (by decide)
  have e1312 := g_add hP (o := 1312) (by decide)
  have hG' : (GkrMsgModel.G st.data).toNat = (G m).toNat - 4832 := by
    unfold GkrMsgModel.G GkrMsgModel.SA
    rw [hsp, BitVec.toNat_sub, and_m32, BitVec.toNat_sub, e24, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hSA' : (GkrMsgModel.SA st.data).toNat = (G m).toNat - 24 := by
    unfold GkrMsgModel.SA
    rw [hsp, BitVec.toNat_sub, e24, BitVec.toNat_ofNat]
    omega
  have hzG : Mapped st.data.dmem (GkrMsgModel.G st.data) 4896 ∧ NoWrap (GkrMsgModel.G st.data) 4896 :=
    part_ok hP.kMap hP.kNw hk (by rw [hG']; omega) (by rw [hG']; omega)
  obtain ⟨heM, heN⟩ := mapG hP hk (o := 1056) (n := 128) (by decide)
  obtain ⟨haM, haN⟩ := mapG hP hk (o := 1312) (n := 1024) (by decide)
  have hgz := hgZ
  unfold Apart at hgz
  have hTG : Apart AccReduce.T 16 (GkrMsgModel.G st.data) 4896 := by
    have hn := hzG.2
    refine apart_of_pt hP.tNw hn (by decide) (by decide) fun p hp => (hpre.zRd p ?_).2.1
    rw [inRange_iff hn, hG'] at hp
    rw [inRange_iff (by omega)]
    omega
  have hPre : GkrMsgModel.Pre st.data :=
    { kLo := by rw [hsp, e24]; omega
      kMap := hzG.1
      kNw := hzG.2
      eMap := by unfold GkrMsgModel.eqP; rw [hsi]; exact heM
      eNw := by unfold GkrMsgModel.eqP; rw [hsi]; exact heN
      aMap := by unfold GkrMsgModel.accP; rw [hdx]; exact haM
      aNw := by unfold GkrMsgModel.accP; rw [hdx]; exact haN
      gMap := by unfold GkrMsgModel.grpP; rw [hdi]; exact hgM
      gNw := by unfold GkrMsgModel.grpP; rw [hdi]; exact hgN
      eAl := by unfold GkrMsgModel.eqP; rw [hsi, e1056]; omega
      aAl := by unfold GkrMsgModel.accP; rw [hdx, e1312]; omega
      tMap := hP.tMap.of_kept hk
      tNw := hP.tNw
      t0 := hT0
      t1 := hT1
      eK := by unfold Apart GkrMsgModel.eqP; rw [hsi, e1056, hG']; omega
      aK := by unfold Apart GkrMsgModel.accP; rw [hdx, e1312, hG']; omega
      gK := by unfold Apart GkrMsgModel.grpP; rw [hdi, hG']; omega
      tK := hTG
      ea := by unfold Apart GkrMsgModel.eqP GkrMsgModel.accP; rw [hsi, hdx, e1056, e1312]; omega
      eg := by unfold Apart GkrMsgModel.eqP GkrMsgModel.grpP; rw [hsi, hdi, e1056]; omega
      ag := by unfold Apart GkrMsgModel.accP GkrMsgModel.grpP; rw [hdx, hdi, e1312]; omega }
  have hXn : ∀ p, (InRange (GkrMsgModel.accP st.data) 1024 p ∨ GkrMsgModel.Fr st.data p) → AddX m p := by
    intro p hp
    unfold AddX
    rcases hp with hp | hp | hp
    · unfold GkrMsgModel.accP at hp
      rw [hdx, inRange_iff (by rw [e1312]; omega), e1312] at hp
      omega
    · rw [inRange_iff (by rw [hG']; omega), hG'] at hp
      omega
    · rw [inRange_iff (by rw [hSA']; omega), hSA'] at hp
      omega
  refine CallFrame.step hcf hpc hadd hPre
    (X := fun p => InRange (GkrMsgModel.accP st.data) 1024 p ∨ GkrMsgModel.Fr st.data p)
    (fun d' hq => ⟨hq.2.1, hq.2.2⟩) (fun p hp j hj h => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · have := svWs_in hP p hp j hj
    have := hXn _ h
    unfold AddX at this
    omega
  refine cont st2 hpc2 (rsp_back hsp hsp2) (fun c hc e he c' hc' q hq' => ?_) (hq.2.1.mono hXn) hcf2 hcs2
  have h1 := hq.1 c hc e he c' hc' q hq'
  have heq : GkrMsgModel.eqOf st.data = fun e h => fwd m st.data.dmem (1056 + 16 * e + 8 * h) := by
    funext e h
    unfold GkrMsgModel.eqOf GkrMsgModel.eqP fwd
    rw [hsi, offG, Nat.add_assoc]
  have hg : GkrMsgModel.gOf st.data =
      fun j e h => word st.data.dmem (g + BitVec.ofNat 64 (16 * (8 * e + j) + 8 * h)) := by
    funext j e h
    unfold GkrMsgModel.gOf GkrMsgModel.grpP
    rw [hdi]
  rw [heq, hg] at h1
  unfold GkrMsgModel.accOf GkrMsgModel.accP at h1
  unfold fwd
  rw [hdx, offG] at h1
  exact h1

/-- What a walk writing frame offsets 24..32 and the call to `add_message` after it write, as numbers. -/
theorem addX_z {m : MachineData} (hpre : Pre m) {p : BitVec 64}
    (h : LimX (G m).toNat [(0, 24, 32)] p ∨ AddX m p) :
    (Z m).toNat ≤ p.toNat ∧ p.toNat < (Z m).toNat + 8200 ∧ ¬ Prot m p := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  unfold Prot
  rcases h with h | h
  · rw [limX_cons] at h
    rcases h with h | h
    · simp only at h
      omega
    · exact absurd h limX_nil
  · unfold AddX at h
    omega

/-- The bytes a cut's frame and such a walk wrote are the task's. -/
theorem wr_lim {m : MachineData} (hpre : Pre m) {b task : Nat} {p : BitVec 64}
    (h : FrT m b (task + 1) p ∨ LimX (G m).toNat [(0, 24, 32)] p) : Wr m p := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  rcases h with h | h
  · exact frT_wr h
  · refine .inr (.inr ?_)
    rw [limX_cons] at h
    rcases h with h | h
    · simp only at h
      rw [inRange_iff (by omega)]
      omega
    · exact absurd h limX_nil

/-- `G_SPILL`'s words, kept. -/
theorem tWords {m : MachineData} (hpre : PreX m) {d : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside m.dmem d X)
    (hX : ∀ p, X p → Wr m p) :
    word d AccReduce.T = BitVec.ofNat 64 VecLanes.G0 ∧
      word d (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1 := by
  have hap : ∀ p, X p → ¬ InRange AccReduce.T 16 p := fun p hp => (wr_rd hpre (hX p hp)).2.1
  have h0 := rdW hf hap hpre.tNw (o := 0) (by decide)
  rw [BitVec.add_zero] at h0
  exact ⟨h0.trans hpre.t0, (rdW hf hap hpre.tNw (o := 8) (by decide)).trans hpre.t1⟩

/-- **Through `add_message` after the fold** (`wL`): group `j` done. -/
theorem s246 {k : Nat} (hp : Placed code k) (hadd : Spec (Labels.label addL) GkrMsgModel.Pre GkrMsgModel.Post) :
    S246 k := by
  intro m hpre b task t j st h
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hgi := h.gi
  have htc := hgi.tc
  have hgw := hgi.gw
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  let E := Env.ofMachine st.data [(G m, 2368)] (fun _ => 0) (Host.addrOf (k + 250)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (by simp [E])
  have hm : Match E SL st.data := by
    have h0 : Match E (init [2368] [(.rsp, .ptr 0 32), (.r14, .ptr 0 1056)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨htc.rsp.trans (eval_ptr rfl 32).symm, h.r14.trans (eval_ptr rfl 1056).symm,
        trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)
  ok_split wL_ok with kp dx si di sp r14 ret ww rg
  refine walk_then hp wL hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) htc.cf
  have hg := grp_of htc hgw.t3 hgw.jlt
  have hfr1 := htc.frame.trans hf1
  obtain ⟨hT0, hT1⟩ := tWords hpre hfr1 fun p hp => wr_lim hP hp
  have hgn := hP.gNw b task t j hg
  have hgz := hpre.zGrp b task t j hg
  unfold NoWrap at hgn
  unfold Apart at hgz
  -- Frame words at or past 32 and group words, kept by the walk.
  have hfw1 : ∀ o, o + 8 ≤ 2368 → 32 ≤ o → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun o ho h32 =>
    fwd_keep hP hf1 ho fun p hp => by
      rw [limX_cons] at hp
      rcases hp with hp | hp
      · simp only at hp
        omega
      · exact absurd hp limX_nil
  have hgw1 : ∀ q < 128, word st1.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) =
      word st.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) := fun q hq => by
    have e : (grA m t task j + BitVec.ofNat 64 (8 * q)).toNat = (grA m t task j).toNat + 8 * q :=
      toNat_add_ofNat _ _ (by omega)
    refine keepW hf1 (by rw [e]; omega) fun p hp => ?_
    rw [limX_cons] at hp
    rcases hp with hp | hp
    · simp only at hp
      rw [e]
      omega
    · exact absurd hp limX_nil
  refine add_step hpre hcf1 hpc1 hadd ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 24)) (g := grA m t task j)
    ((hm1.regs .rdi _ di).trans h.r15) ((hm1.regs .rsi _ si).trans (eval_ptr rfl 1056))
    ((hm1.regs .rdx _ dx).trans (eval_ptr rfl 1312)) ((hP.gMap b task t j hg).of_kept (hk.trans (hm1.kept hwf)))
    (hP.gNw b task t j hg) (hpre.zGrp b task t j hg) hT0 hT1 fun st2 hpc2 hsp2 hacc hf2 hcf2 hcs2 => .done _ ?_
  have hf12 := hf1.trans hf2
  have hfw : ∀ o, o + 8 ≤ 1312 → 32 ≤ o → fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o ho h32 =>
    fwd_keep hP hf12 (by omega) fun p hp => by
      have := addX_z hP hp
      rcases hp with hp | hp
      · rw [limX_cons] at hp
        rcases hp with hp | hp
        · simp only at hp
          omega
        · exact absurd hp limX_nil
      · unfold AddX at hp
        omega
  refine ⟨hpc2, tc_keep hpre (tc_next htc h.out) hf12 (fun p hp => addX_z hP hp) hsp2
    ((hcs2 .rbp rfl).trans ((keep_reg hm1 kp .rbp (by simp)).trans htc.rbp)) hcf2,
    ⟨hgw.t3, hgw.jlt, (hfw 64 (by decide) (by decide)).trans hgw.w64, (hfw 72 (by decide) (by decide)).trans hgw.w72,
      (hfw 88 (by decide) (by decide)).trans hgw.w88, (hfw 176 (by decide) (by decide)).trans hgw.w176⟩,
    (hfw 40 (by decide) (by decide)).trans hgi.w40, fun c hc e he c' hc' q hq => ?_,
    (hcs2 .rbx rfl).trans ((keep_reg hm1 kp .rbx (by simp)).trans h.rbx),
    (hcs2 .r13 rfl).trans ((keep_reg hm1 kp .r13 (by simp)).trans h.r13),
    (hcs2 .r15 rfl).trans ((keep_reg hm1 kp .r15 (by simp)).trans h.r15)⟩
  rw [hacc c hc e he c' hc' q hq, accTo_succ, grpAcc_some h.np h.rs h.eq,
    hfw1 _ (by unfold accOff; omega) (by omega), h.acc c hc e he c' hc' q hq]
  simp only [addA]
  refine congrArg (accTo m t task j c e c' q ^^^ ·)
    (message_congr (e := e) (fun hh hh2 => ?_) (fun j' hj' hh hh2 => ?_) c c' q)
  · rw [hfw1 _ (by omega) (by omega)]
    exact h.lanes e he hh hh2
  · show word st1.data.dmem _ = _
    rw [show 16 * (8 * e + j') + 8 * hh = 8 * (2 * (8 * e + j') + hh) by omega, hgw1 _ (by omega)]
    exact h.out _ (by omega)

/-- Half group `i`'s rows: their address as a number, inside the tree's rows. -/
theorem rowsH {m : MachineData} (hpre : Pre m) {t task j i : Nat} (ht : t < 3) (hi : i < 2)
    (hnp : pad m t task j = false) :
    (rowsP m t + (kH m task j i <<< 10)).toNat = (rowsP m t).toNat + (kH m task j i <<< 10).toNat ∧
      (kH m task j i <<< 10).toNat + 1024 ≤ 16 * (rowsN m t).toNat := by
  have hb := kH_bound hpre ht hi hnp
  have hn := hpre.rNw t ht
  unfold NoWrap at hn
  have e : (kH m task j i <<< 10).toNat = 16 * (kH m task j i <<< 6).toNat := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at hb
    generalize (kH m task j i).toNat = a at *
    omega
  rw [BitVec.toNat_add, e]
  constructor
  · rw [Nat.mod_eq_of_lt (by omega)]
  · omega

/-- **Through the `None` arm's `add_message`** (`wD`): half group `i`'s terms in `acc`. -/
theorem s286 {k : Nat} (hp : Placed code k) (hadd : Spec (Labels.label addL) GkrMsgModel.Pre GkrMsgModel.Post) :
    S286 k := by
  intro m hpre b task t j i st h
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hgi := h.gi
  have htc := hgi.tc
  have hgw := hgi.gw
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  let E := Env.ofMachine st.data [(G m, 2368)] (fun _ => 0) (Host.addrOf (k + 291)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (by simp [E])
  have hm : Match E SD st.data := by
    have h0 : Match E (init [2368] [(.rsp, .ptr 0 32), (.r13, .ptr 0 1056)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨htc.rsp.trans (eval_ptr rfl 32).symm, h.r13.trans (eval_ptr rfl 1056).symm,
        trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)
  ok_split wD_ok with kp dx si di sp r13 ret ww rg
  refine walk_then hp wD hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) htc.cf
  have hfr1 := htc.frame.trans hf1
  obtain ⟨hT0, hT1⟩ := tWords hpre hfr1 fun p hp => wr_lim hP hp
  obtain ⟨eR, hR⟩ := rowsH hP hgw.t3 h.i2 h.np
  have hrn := hP.rNw t hgw.t3
  unfold NoWrap at hrn
  have hgN : NoWrap (rowsP m t + (kH m task j i <<< 10)) 1024 := by unfold NoWrap; rw [eR]; omega
  have hgM : Mapped st1.data.dmem (rowsP m t + (kH m task j i <<< 10)) 1024 :=
    (part_ok (hP.rMap t hgw.t3) (hP.rNw t hgw.t3) (hk.trans (hm1.kept hwf)) (by rw [eR]; omega)
      (by rw [eR]; omega)).1
  have hgZ : Apart (rowsP m t + (kH m task j i <<< 10)) 1024 (Z m) 8200 := by
    refine apart_of_pt hgN (by unfold NoWrap; omega) (by decide) (by decide) fun p hp hin => ?_
    refine ((hpre.zRd p hp).1 t hgw.t3).1 ?_
    rw [inRange_iff hgN, eR] at hin
    rw [inRange_iff (by omega)]
    omega
  -- The rows' words: their entry values.
  have hrw : ∀ o, o + 8 ≤ 1024 → word st1.data.dmem (rowsP m t + (kH m task j i <<< 10) + BitVec.ofNat 64 o) =
      at8 m (rowsP m t + (kH m task j i <<< 10)) o := fun o ho => by
    unfold at8
    have e2 : rowsP m t + (kH m task j i <<< 10) + BitVec.ofNat 64 o =
        rowsP m t + BitVec.ofNat 64 ((kH m task j i <<< 10).toNat + o) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
    rw [e2]
    exact rdW hfr1 (fun p hp => ((wr_rd hpre (wr_lim hP hp)).1 t hgw.t3).1) (hP.rNw t hgw.t3) (by omega)
  have hfw1 : ∀ o, o + 8 ≤ 2368 → 32 ≤ o → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun o ho h32 =>
    fwd_keep hP hf1 ho fun p hp => by
      rw [limX_cons] at hp
      rcases hp with hp | hp
      · simp only at hp
        omega
      · exact absurd hp limX_nil
  refine add_step hpre hcf1 hpc1 hadd ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 24))
    (g := rowsP m t + (kH m task j i <<< 10)) ((hm1.regs .rdi _ di).trans h.r14)
    ((hm1.regs .rsi _ si).trans (eval_ptr rfl 1056)) ((hm1.regs .rdx _ dx).trans (eval_ptr rfl 1312)) hgM hgN hgZ
    hT0 hT1 fun st2 hpc2 hsp2 hacc hf2 hcf2 hcs2 => .done _ ?_
  have hf12 := hf1.trans hf2
  have hfw : ∀ o, o + 8 ≤ 1312 → 32 ≤ o → fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o ho h32 =>
    fwd_keep hP hf12 (by omega) fun p hp => by
      rcases hp with hp | hp
      · rw [limX_cons] at hp
        rcases hp with hp | hp
        · simp only at hp
          omega
        · exact absurd hp limX_nil
      · unfold AddX at hp
        omega
  refine ⟨hpc2, ⟨⟨tc_keep hpre htc hf12 (fun p hp => addX_z hP hp) hsp2
    ((hcs2 .rbp rfl).trans ((keep_reg hm1 kp .rbp (by simp)).trans htc.rbp)) hcf2,
    ⟨hgw.t3, hgw.jlt, (hfw 64 (by decide) (by decide)).trans hgw.w64, (hfw 72 (by decide) (by decide)).trans hgw.w72,
      (hfw 88 (by decide) (by decide)).trans hgw.w88, (hfw 176 (by decide) (by decide)).trans hgw.w176⟩,
    (hfw 40 (by decide) (by decide)).trans hgi.w40, (hfw 80 (by decide) (by decide)).trans hgi.w80⟩, h.np, h.rs, h.eq,
    (hfw 56 (by decide) (by decide)).trans h.w56, (hfw 400 (by decide) (by decide)).trans h.w400,
    (hfw 408 (by decide) (by decide)).trans h.w408, ?_,
    (hcs2 .r15 rfl).trans ((keep_reg hm1 kp .r15 (by simp)).trans h.r15)⟩, h.i2, fun c hc e he c' hc' q hq => ?_,
    (hcs2 .r12 rfl).trans ((keep_reg hm1 kp .r12 (by simp)).trans h.r12)⟩
  · rw [hcs2 .r13 rfl, hm1.regs .r13 _ r13]
    exact (load_eq rfl hmG (by decide)).trans hgw.w88
  rw [hacc c hc e he c' hc' q hq, accH_succ, hfw1 _ (by unfold accOff; omega) (by omega), h.acc c hc e he c' hc' q hq]
  simp only [addA, halfA, h.nk, Bool.false_eq_true, ↓reduceIte]
  refine congrArg (accH m t task j i c e c' q ^^^ ·)
    (message_congr (e := e) (fun hh hh2 => ?_) (fun j' hj' hh hh2 => ?_) c c' q)
  · rw [hfw1 _ (by omega) (by omega)]
    exact h.lanes e he hh hh2
  · exact hrw _ (by omega)

end

end

end X86.Pilot.NC13BodyA
