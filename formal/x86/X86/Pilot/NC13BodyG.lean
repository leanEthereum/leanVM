module

public import X86.Pilot.NC13BodyN
import all X86.Pilot.NC13Walks
public meta import X86.Code.F.New_call_13
public meta import X86.Sym

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): `known` calls

A half group of the `None` arm through `known` (`s262`, `wH i`). `known`'s precondition puts `ones` apart from the
return address it is called with; `PreX` says nothing of an empty `ones` (`OnesZ`, from `EqPre`).
-/

namespace X86.Pilot.NC13BodyG

open X86.Sym X86.Cfg X86.Code.F.New_call_13 X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyN

@[expose] public section

theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = x <<< 4 := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]

/-- A range starting in neither of two nonempty ranges' heads is apart. -/
theorem ap_pts {a b : BitVec 64} {n w : Nat} (ha : a.toNat + n ≤ 2 ^ 64) (hb : b.toNat + w ≤ 2 ^ 64)
    (h1 : ¬ InRange b w a) (h2 : ¬ InRange a n b) : Apart a n b w := by
  rw [inRange_iff hb] at h1
  rw [inRange_iff ha] at h2
  unfold Apart
  omega

theorem keeps_sub {S : SState} {qs qs' : List Reg64} (h : NC13Walks.keeps S qs = true) (hs : ∀ q ∈ qs', q ∈ qs) :
    NC13Walks.keeps S qs' = true :=
  List.all_eq_true.mpr fun q hq => List.all_eq_true.mp h q (hs q hq)

section
variable [Host]

/-- An empty `ones` lies off the stack. -/
def OnesZ (m : MachineData) : Prop := ∀ t < 3, onesN m t = 0 → Apart (onesP m t) 0 (Z m) 8200

/-- Tree `t`'s `ones` apart from 8 bytes of the stack. -/
theorem onesAp {m : MachineData} (hO : OnesZ m) (hpre : PreX m) {t : Nat} (ht : t < 3) {a : BitVec 64}
    (h1 : (Z m).toNat ≤ a.toNat) (h2 : a.toNat + 8 ≤ (Z m).toNat + 8200) : Apart (onesP m t) (16 * onesN m t) a 8 := by
  have hn := hpre.oNw t ht
  have k0 := hpre.kNw
  unfold NoWrap at hn k0
  by_cases h0 : onesN m t = 0
  · have := hO t ht h0
    unfold Apart at this ⊢
    rw [h0]
    omega
  · refine ap_pts hn (by omega) (fun h => ?_) fun h => ?_
    · have hz : InRange (Z m) 8200 (onesP m t) := by
        rw [inRange_iff (by omega)] at h ⊢
        omega
      exact ((hpre.zRd _ hz).1 t ht).2 (by rw [inRange_iff hn]; omega)
    · have hz : InRange (Z m) 8200 a := by
        rw [inRange_iff (by omega)]
        omega
      exact ((hpre.zRd _ hz).1 t ht).2 h

/-- Tree `t`'s word `o`, kept. -/
theorem treeW {m : MachineData} (hpre : Pre m) {b task : Nat} {d : DataMem} (hf : SameOutside m.dmem d (FrT m b task))
    {t o : Nat} (ht : t < 3) (ho : o + 8 ≤ 48) :
    word d (treesP m + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 o) = tw m t o := by
  rw [offG]
  exact envKeepT hpre hf (q := (treesP m, 144)) (by simp [env0]) (by omega)

/-- Tree `t`'s region: mapped, not wrapping, apart from the stack. -/
theorem treeR {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {t : Nat} (ht : t < 3) :
    (treesP m + BitVec.ofNat 64 (48 * t)).toNat = (treesP m).toNat + 48 * t ∧
      Mapped d (treesP m + BitVec.ofNat 64 (48 * t)) 48 ∧ NoWrap (treesP m + BitVec.ofNat 64 (48 * t)) 48 ∧
      ((Z m).toNat + 8200 ≤ (treesP m).toNat ∨ (treesP m).toNat + 144 ≤ (Z m).toNat) := by
  obtain ⟨hmT, hnT, haT⟩ := envQ hpre (q := (treesP m, 144)) (by simp [env0])
  dsimp only at hmT hnT haT
  unfold NoWrap at hnT
  unfold Apart at haT
  have e : (treesP m + BitVec.ofNat 64 (48 * t)).toNat = (treesP m).toNat + 48 * t := toNat_add_ofNat _ _ (by omega)
  obtain ⟨h1, h2⟩ := part_ok hmT (by unfold NoWrap; omega) hk (b := treesP m + BitVec.ofNat 64 (48 * t)) (n := 48)
    (by omega) (by omega)
  exact ⟨e, h1, h2, by omega⟩

/-- The leaf facts of `wH i`, a call to `known`. -/
theorem s262_leaf {k : Nat} (hkn : Spec (Labels.label knownL) GkrKnown.Pre GkrKnown.Post) 
    {m : MachineData} (hO : OnesZ m) (hpre : PreX m) {b task t j i : Nat} {st : MachineState}
    (h : At262 k m b task t j i st)
    {S : SState} {st1 : MachineState}
    (hm1 : Match (Env.ofMachine st.data [(G m, 2368), (treesP m + BitVec.ofNat 64 (48 * t), 48)] (fun _ => 0)
      (Host.addrOf (k + 270)).toBitVec) S st1.data)
    (hwf : (Env.ofMachine st.data [(G m, 2368), (treesP m + BitVec.ofNat 64 (48 * t), 48)] (fun _ => 0)
      (Host.addrOf (k + 270)).toBitVec).WF)
    (hpc1 : Stop.Ok (Env.ofMachine st.data [(G m, 2368), (treesP m + BitVec.ofNat 64 (48 * t), 48)] (fun _ => 0)
      (Host.addrOf (k + 270)).toBitVec) k st1 (.call knownL 270))
    (kp : keeps S [.rbp, .r13, .r15] = true) (bx : S.reg .rbx = some (.load 0 (400 + 8 * i) 8))
    (cx : S.reg .rcx = some (.lit 16)) (dx : S.reg .rdx = some (.bin .shl .W64 (.load 0 (400 + 8 * i) 8) (.lit 4)))
    (si : S.reg .rsi = some (.load 1 40 8)) (di : S.reg .rdi = some (.load 1 32 8)) (sp : S.reg .rsp = some (.ptr 0 24))
    (r12 : S.reg .r12 = some (.lit i)) (ww : writesWithin S [(0, 24, 32)] = true) :
    Eventually (step1 Host.exe) (At270 k m b task t j i) st1 := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hni := h.ni
  have hgi := hni.gi
  have hgw := hgi.gw
  have ht := hgw.t3
  have hk : Kept m.dmem st.data.dmem := hgi.tc.cf.kept
  obtain ⟨hmG, -⟩ := mapG0 hP hk
  obtain ⟨eT, hmT, -, -⟩ := treeR hP hk ht
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) hgi.tc.cf
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hlim : ∀ p, LimX (G m).toNat [(0, 24, 32)] p → (G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32 :=
    fun p hp => by
      rw [limX_cons] at hp
      exact hp.elim id fun hp => absurd hp limX_nil
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp).trans (eval_ptr rfl 24)
  have e24 := g_add hP (o := 24) (by decide)
  have hdi : st1.data.regs.get64 .rdi = onesP m t := by
    rw [hm1.regs .rdi _ di]
    exact (load_eq rfl hmT (by decide)).trans (treeW hP hgi.tc.frame ht (by decide))
  have hsi : GkrKnown.lenOf st1.data = onesN m t := by
    unfold GkrKnown.lenOf
    rw [hm1.regs .rsi _ si]
    exact congrArg BitVec.toNat ((load_eq rfl hmT (by decide)).trans (treeW hP hgi.tc.frame ht (by decide)))
  have hw4 : (Sym.load 0 (400 + 8 * i) 8).eval (Env.ofMachine st.data [(G m, 2368),
      (treesP m + BitVec.ofNat 64 (48 * t), 48)] (fun _ => 0) (Host.addrOf (k + 270)).toBitVec) = kH m task j i := by
    refine (load_eq rfl hmG (by have := h.i2; omega)).trans ?_
    obtain rfl | rfl : i = 0 ∨ i = 1 := by have := h.i2; omega
    · exact hni.w400
    · exact hni.w408
  have hdx : st1.data.regs.get64 .rdx = kH m task j i <<< 4 := by
    rw [hm1.regs .rdx _ dx]
    show BinOp.apply .shl .W64 _ (BitVec.ofNat 64 4) = _
    rw [hw4, shl4]
  have hPre : GkrKnown.Pre st1.data := by
    have hz : (Z m).toNat ≤ (G m + BitVec.ofNat 64 24).toNat := by rw [e24]; omega
    have hz2 : (G m + BitVec.ofNat 64 24).toNat + 8 ≤ (Z m).toNat + 8200 := by rw [e24]; omega
    obtain ⟨h8m, h8n⟩ := mapG hP hk1 (o := 24) (n := 8) (by decide)
    refine ⟨?_, ?_, by rw [hsp1]; exact h8m, by rw [hsp1]; exact h8n, ?_⟩
    · rw [hdi, hsi]; exact (hpre.oMap t ht).of_kept hk1
    · rw [hdi, hsi]; exact hpre.oNw t ht
    · rw [hdi, hsi, hsp1]; exact onesAp hO hpre ht hz hz2
  refine CallFrame.step hcf1 hpc1 hkn hPre (X := fun _ => False) (fun d' hq => ⟨fun p _ => by rw [hq.2.1], hq.2.2⟩)
    (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hal, hd2, -⟩ := hq
  have hf2 : SameOutside st.data.dmem st2.data.dmem (LimX (G m).toNat [(0, 24, 32)]) := by rw [hd2]; exact hf1
  have hfw : ∀ o, o + 8 ≤ 2368 → (32 ≤ o ∨ o + 8 ≤ 24) → fwd m st2.data.dmem o = fwd m st.data.dmem o :=
    fun o ho ho' => fwd_keep hP hf2 ho fun p hp => by have := hlim p hp; omega
  have tc2 := tc_keep hpre hgi.tc hf2 (fun p hp => by
      have := hlim p hp
      unfold Prot
      omega) (by rw [rsp_back hsp1 hsp2])
    ((hcs2 .rbp rfl).trans ((keep_reg hm1 kp .rbp (by simp)).trans hgi.tc.rbp)) hcf2
  have hknown : GkrKnown.known st1.data.dmem (onesP m t) (onesN m t) (kH m task j i <<< 4) 16 =
      GkrKnown.known m.dmem (onesP m t) (onesN m t) (kH m task j i <<< 4) 16 :=
    known_keep hpre (hgi.tc.frame.trans hf1) (fun p hp => hp.elim frT_wr fun hp => .inr (.inr (by
      have := hlim p hp
      rw [inRange_iff (by omega)]
      omega))) ht _ _
  refine ⟨hpc2, ⟨⟨tc2, ⟨ht, hgw.jlt, (hfw 64 (by decide) (by decide)).trans hgw.w64,
    (hfw 72 (by decide) (by decide)).trans hgw.w72, (hfw 88 (by decide) (by decide)).trans hgw.w88,
    (hfw 176 (by decide) (by decide)).trans hgw.w176⟩, (hfw 40 (by decide) (by decide)).trans hgi.w40,
    (hfw 80 (by decide) (by decide)).trans hgi.w80⟩, hni.np, hni.rs, hni.eq,
    (hfw 56 (by decide) (by decide)).trans hni.w56,
    (hfw 400 (by decide) (by decide)).trans hni.w400, (hfw 408 (by decide) (by decide)).trans hni.w408,
    (hcs2 .r13 rfl).trans ((keep_reg hm1 kp .r13 (by simp)).trans hni.r13),
    (hcs2 .r15 rfl).trans ((keep_reg hm1 kp .r15 (by simp)).trans hni.r15)⟩, h.i2,
    fun c hc e he c' hc' q hq => (hfw _ (by unfold GkrMsgModel.accOff; omega) (by omega)).trans
      (h.acc c hc e he c' hc' q hq), ?_, ?_, ?_⟩
  · have hcx : st1.data.regs.get64 .rcx = 16 := hm1.regs .rcx _ cx
    rw [hal, hdi, hsi, hdx, hcx, hknown]
  · rw [hcs2 .rbx rfl, hm1.regs .rbx _ bx, hw4]
  · rw [hcs2 .r12 rfl, hm1.regs .r12 _ r12]
    rfl

/-- **A half group through `known`.** -/
theorem s262 {k : Nat} (hp : Placed code k) (hkn : Spec (Labels.label knownL) GkrKnown.Pre GkrKnown.Post) :
    S262 k := by
  intro m hpre heqp b task t j i st h
  have hO : OnesZ m := heqp.oZ
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hni := h.ni
  have ht := hni.gi.gw.t3
  have hk : Kept m.dmem st.data.dmem := hni.gi.tc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  obtain ⟨eT, hmT, hnT, haT⟩ := treeR hP hk ht
  have aGT : Apart (G m) 2368 (treesP m + BitVec.ofNat 64 (48 * t)) 48 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(G m, 2368), (treesP m + BitVec.ofNat 64 (48 * t), 48)] (fun _ => 0)
    (Host.addrOf (k + 270)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmT, hnT⟩, trivial⟩ (by simp [E, aGT])
  have hm : ∀ i' : Nat, st.data.regs.get64 .rax = BitVec.ofNat 64 i' → st.data.regs.get64 .r12 = BitVec.ofNat 64 i' →
      Match E (((init [2368, 48] [(.rsp, .ptr 0 32), (.rax, .lit i'), (.r12, .lit i')]).withAlign 0 5).withAlias
        (.reg .r13) 1 0) st.data := fun i' hax h12 => by
    have h0 : Match E (init [2368, 48] [(.rsp, .ptr 0 32), (.rax, .lit i'), (.r12, .lit i')]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hni.gi.tc.rsp.trans (eval_ptr rfl 32).symm, hax, h12, trivial⟩ trivial
        trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (r := 1) rfl]
    show st.data.regs.get64 .r13 = _
    rw [hni.r13]
    simp
  obtain rfl | rfl : i = 0 ∨ i = 1 := by have := h.i2; omega
  · ok_split wH0_ok with kp ax bx cx dx si di sp r12 ret ww rg
    refine walk_then hp wH0 hwf (by walk_ret) h.pc (hm 0 h.rax h.r12) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    exact s262_leaf hkn hO hpre h hm1 hwf hpc1 (keeps_sub kp (by simp)) bx cx dx si di sp r12 ww
  · ok_split wH1_ok with kp ax bx cx dx si di sp r12 ret ww rg
    refine walk_then hp wH1 hwf (by walk_ret) h.pc (hm 1 h.rax h.r12) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    exact s262_leaf hkn hO hpre h hm1 hwf hpc1 (keeps_sub kp (by simp)) bx cx dx si di sp r12 ww


/-! ## A group's head -/

omit [Host] in
theorem le_or (x y : BitVec 64) : (x.ult y || x == y) = decide (x ≤ y) := by
  by_cases h : x ≤ y
  · rw [decide_eq_true h]
    rw [BitVec.le_def] at h
    by_cases h' : x = y
    · simp [h']
    · have : x.toNat ≠ y.toNat := fun e => h' (BitVec.eq_of_toNat_eq e)
      simp [BitVec.ult, h']
      omega
  · rw [decide_eq_false h]
    rw [BitVec.le_def] at h
    have : x ≠ y := fun e => h (by rw [e]; omega)
    simp [BitVec.ult, this]
    omega

omit [Host] in
theorem pos_env {m : MachineData} {q : BitVec 64 × Nat} (hq : q ∈ env0 m) : 0 < q.2 := by
  simp only [env0, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- A group and an object the walks read are apart. -/
theorem grpEnvAp {m : MachineData} (hpre : PreX m) {b task t j : Nat} (hg : Grp m b task t j) {q : BitVec 64 × Nat}
    (hq : q ∈ env0 m) : Apart (grA m t task j) 1024 q.1 q.2 := by
  have hP := hpre.toPre
  have hgn := hP.gNw b task t j hg
  have hqn := hP.eNw q hq
  have hgz := hpre.zGrp b task t j hg
  obtain ⟨-, -, hqz⟩ := envQ hP hq
  have hpos := pos_env hq
  have k0 := hP.kNw
  unfold NoWrap at hgn hqn k0
  unfold Apart at hgz hqz
  refine ap_pts hgn hqn (fun h => ?_) fun h => ?_
  · have hw : Wr m (grA m t task j) := .inr (.inl ⟨b, task, t, j, hg, by rw [inRange_iff hgn]; omega⟩)
    exact (hpre.wAp _ hw (by rw [inRange_iff (by omega)]; omega)).1 q hq h
  · have hw : Wr m q.1 := .inr (.inl ⟨b, task, t, j, hg, h⟩)
    exact (hpre.wAp _ hw (by rw [inRange_iff (by omega)]; omega)).1 q hq (by rw [inRange_iff hqn]; omega)

omit [Host] in
theorem acc_pad {m : MachineData} {t task j : Nat} (hpad : pad m t task j = true) (c : Nat) :
    accTo m t task (j + 1) c = accTo m t task j c := by
  rw [accTo_succ]
  funext e c' q
  simp [GkrMsgModel.addA, grpAcc, hpad, zA]

omit [Host] in
theorem wG_0 : (NC13Walks.keeps wG.S0 [.rbx, .rdx, .rbp, .r13, .r15] && wG.S0.reg .rsp == some (.ptr 0 32) &&
    writesWithin wG.S0 [(0, 80, 88), (4, 0, 1024)] && wG.S0.regions == [2368, 8, 8, 48, 1024] &&
    (List.range 128).all (fun q => loadSym wG.S0.mem 4 (8 * q) 8 == .lit (if q % 2 = 0 then 1 else 0))) = true := by
  decide +kernel

/-- `k * span`, as `wG` forms it. -/
def kS : Sym := .bin .mul .W64 (.load 2 0 8) (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.load 1 0 8) (.reg .rbx)))

omit [Host] in
theorem wG_1 : (NC13Walks.keeps wG.S1 [.rbx, .rbp, .r13, .r15] && wG.S1.reg .rcx == some (.load 2 0 8) &&
    wG.S1.reg .rdx == some kS && wG.S1.reg .rsi == some (.load 3 40 8) && wG.S1.reg .rdi == some (.load 3 32 8) &&
    wG.S1.reg .rsp == some (.ptr 0 24) &&
    wG.S1.reg .r12 == some (.bin .sub .W64 (.load 3 16 8) (.bin .mul .W64 kS (.lit 4))) && wG.S1.reg .r14 == some kS &&
    loadSym wG.S1.mem 0 40 8 == .reg .rdx &&
    loadSym wG.S1.mem 0 80 8 == .bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.load 1 0 8) (.reg .rbx)) &&
    writesWithin wG.S1 [(0, 24, 32), (0, 40, 48), (0, 80, 88)] && wG.S1.regions == [2368, 8, 8, 48, 1024]) = true := by
  decide +kernel

/-- The walks' environment at a group's head. -/
abbrev EG (k : Nat) (m : MachineData) (t task j : Nat) (st : MachineState) : Env :=
  Env.ofMachine st.data [(G m, 2368), (chunkP m, 8), (spanP m, 8), (treesP m + BitVec.ofNat 64 (48 * t), 48),
    (grA m t task j, 1024)] (fun _ => 0) (Host.addrOf (k + 153)).toBitVec

theorem eg_wf {k : Nat} {m : MachineData} (hpre : PreX m) {b task t j : Nat} {st : MachineState}
    (h : At133 k m b task t j st) :
    (EG k m t task j st).WF := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have htc := h.tc
  have hgw := h.gw
  have ht := hgw.t3
  have hg := grp_of htc ht hgw.jlt
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  obtain ⟨eT, hmT, hnT, haT⟩ := treeR hP hk ht
  obtain ⟨hmC, hnC, haC⟩ := envQ hP (q := (chunkP m, 8)) (by simp [env0])
  obtain ⟨hmS, hnS, haS⟩ := envQ hP (q := (spanP m, 8)) (by simp [env0])
  obtain ⟨hmT0, hnT0, -⟩ := envQ hP (q := (treesP m, 144)) (by simp [env0])
  have hmR := (hP.gMap b task t j hg).of_kept hk
  have hnR := hP.gNw b task t j hg
  have aRZ := hpre.zGrp b task t j hg
  have aCS : Apart (chunkP m) 8 (spanP m) 8 := envAp hP (i := 8) (j := 9) (by decide) (by simp [env0])
  have aTC : Apart (treesP m) 144 (chunkP m) 8 := envAp hP (i := 7) (j := 8) (by decide) (by simp [env0])
  have aTS : Apart (treesP m) 144 (spanP m) 8 := envAp hP (i := 7) (j := 9) (by decide) (by simp [env0])
  have aRC := grpEnvAp hpre hg (q := (chunkP m, 8)) (by simp [env0])
  have aRS := grpEnvAp hpre hg (q := (spanP m, 8)) (by simp [env0])
  have aRT := grpEnvAp hpre hg (q := (treesP m, 144)) (by simp [env0])
  dsimp only at haC haS hnT0 aRC aRS aRT hnC hnS
  unfold Apart at haC haS aRZ aCS aTC aTS aRC aRS aRT
  unfold NoWrap at hnT0 hnR
  have a1 : Apart (G m) 2368 (chunkP m) 8 := by unfold Apart; omega
  have a2 : Apart (G m) 2368 (spanP m) 8 := by unfold Apart; omega
  have a3 : Apart (G m) 2368 (treesP m + BitVec.ofNat 64 (48 * t)) 48 := by unfold Apart; omega
  have a4 : Apart (G m) 2368 (grA m t task j) 1024 := by unfold Apart; omega
  have a5 : Apart (chunkP m) 8 (spanP m) 8 := by unfold Apart; omega
  have a6 : Apart (chunkP m) 8 (treesP m + BitVec.ofNat 64 (48 * t)) 48 := by unfold Apart; rw [eT]; omega
  have a7 : Apart (chunkP m) 8 (grA m t task j) 1024 := by unfold Apart; omega
  have a8 : Apart (spanP m) 8 (treesP m + BitVec.ofNat 64 (48 * t)) 48 := by unfold Apart; rw [eT]; omega
  have a9 : Apart (spanP m) 8 (grA m t task j) 1024 := by unfold Apart; omega
  have a10 : Apart (treesP m + BitVec.ofNat 64 (48 * t)) 48 (grA m t task j) 1024 := by unfold Apart; rw [eT]; omega
  exact Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmC.of_kept hk, hnC⟩, ⟨hmS.of_kept hk, hnS⟩,
    ⟨hmT, hnT⟩, ⟨hmR, hnR⟩, trivial⟩ (by simp [EG, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10])

theorem eg_match {k : Nat} {m : MachineData} (hpre : PreX m) {b task t j : Nat} {st : MachineState}
    (h : At133 k m b task t j st) :
    Match (EG k m t task j st) SG st.data := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have htc := h.tc
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  have h0 : Match (EG k m t task j st) (init [2368, 8, 8, 48, 1024] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨htc.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial
      trivial
  refine ((((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)).withAlias
    ?_).withAlias ?_).withAlias ?_).withAlias ?_
  · exact alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl htc.c2.c216
  · exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl htc.c2.c208
  · rw [Env.base_eq (r := 3) rfl]
    show st.data.regs.get64 .r13 = _
    rw [h.r13]
    simp
  · rw [Env.base_eq (r := 4) rfl]
    show st.data.regs.get64 .r15 = _
    rw [h.r15]
    simp

/-- The loads `wG` makes, and its branch. -/
theorem eg_loads {k : Nat} {m : MachineData} (hpre : PreX m) {b task t j : Nat} {st : MachineState}
    (h : At133 k m b task t j st) :
    (Sym.load 1 0 8).eval (EG k m t task j st) = chunkV m ∧ (Sym.load 2 0 8).eval (EG k m t task j st) = span m ∧
    (∀ o, o + 8 ≤ 48 → (Sym.load 3 o 8).eval (EG k m t task j st) = tw m t o) ∧
    (Sym.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.load 1 0 8) (.reg .rbx))).eval (EG k m t task j st) =
      gK m task j ∧ kS.eval (EG k m t task j st) = span m * gK m task j ∧
    (SBool.or (SBool.cmp .ult .W64 (.load 3 16 8) (.bin .mul .W64 kS (.lit 4)))
      (SBool.cmp .eq .W64 (.load 3 16 8) (.bin .mul .W64 kS (.lit 4)))).eval (EG k m t task j st) =
      decide (rowsN m t ≤ span m * gK m task j * 4) := by
  have hP := hpre.toPre
  have htc := h.tc
  have ht := h.gw.t3
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨-, hmT, -, -⟩ := treeR hP hk ht
  obtain ⟨hmC, -, -⟩ := envQ hP (q := (chunkP m, 8)) (by simp [env0])
  obtain ⟨hmS, -, -⟩ := envQ hP (q := (spanP m, 8)) (by simp [env0])
  have lC : (Sym.load 1 0 8).eval (EG k m t task j st) = chunkV m :=
    (load_eq rfl (hmC.of_kept hk) (Nat.le_refl _)).trans
      (envKeepT hP htc.frame (q := (chunkP m, 8)) (by simp [env0]) (o := 0) (Nat.le_refl _))
  have lS : (Sym.load 2 0 8).eval (EG k m t task j st) = span m :=
    (load_eq rfl (hmS.of_kept hk) (Nat.le_refl _)).trans
      (envKeepT hP htc.frame (q := (spanP m, 8)) (by simp [env0]) (o := 0) (Nat.le_refl _))
  have lT : ∀ o, o + 8 ≤ 48 → (Sym.load 3 o 8).eval (EG k m t task j st) = tw m t o := fun o ho =>
    (load_eq rfl hmT ho).trans (treeW hP htc.frame ht ho)
  have lK : (Sym.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.load 1 0 8) (.reg .rbx))).eval (EG k m t task j st) =
      gK m task j := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BinOp.apply .mul .W64 ((Sym.load 1 0 8).eval _)
      (st.data.regs.get64 .rbx)) = _
    rw [lC, h.rdx, h.rbx]
    simp only [BinOp.apply, low_W64, ext_W64, gK]
    exact BitVec.add_comm _ _
  have lKS : kS.eval (EG k m t task j st) = span m * gK m task j := by
    show BinOp.apply .mul .W64 ((Sym.load 2 0 8).eval _) ((Sym.bin .add .W64 (.reg .rdx) (.bin .mul .W64
      (.load 1 0 8) (.reg .rbx))).eval _) = _
    rw [lS, lK]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hcond : (SBool.or (SBool.cmp .ult .W64 (.load 3 16 8) (.bin .mul .W64 kS (.lit 4)))
      (SBool.cmp .eq .W64 (.load 3 16 8) (.bin .mul .W64 kS (.lit 4)))).eval (EG k m t task j st) =
      decide (rowsN m t ≤ span m * gK m task j * 4) := by
    show ((low .W64 ((Sym.load 3 16 8).eval _)).ult (low .W64 (BinOp.apply .mul .W64 (kS.eval _) (BitVec.ofNat 64 4)))
      || low .W64 ((Sym.load 3 16 8).eval _) == low .W64 (BinOp.apply .mul .W64 (kS.eval _) (BitVec.ofNat 64 4))) = _
    rw [lT 16 (by decide), lKS]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact le_or _ _
  exact ⟨lC, lS, lT, lK, lKS, hcond⟩

/-- `wG`'s first leaf: past the rows, the group padded. -/
theorem s133_pad {k : Nat} {m : MachineData} (hpre : PreX m) {b task t j : Nat} {st : MachineState}
    (h : At133 k m b task t j st)
    {st1 : MachineState} (hm1 : Match (EG k m t task j st) wG.S0 st1.data)
    (hle : decide (rowsN m t ≤ span m * gK m task j * 4) = true) (hpc1 : st1.pc = Host.addrOf (k + 164)) :
    At164 k m b task t j st1 := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have htc := h.tc
  have hgw := h.gw
  have ht := hgw.t3
  have hg := grp_of htc ht hgw.jlt
  have hnR := hP.gNw b task t j hg
  have aRZ := hpre.zGrp b task t j hg
  unfold Apart at aRZ
  unfold NoWrap at hnR
  have hwf := eg_wf hpre h
  have hpad : pad m t task j = true := by simp only [pad, hle, Bool.true_or]
  ok_split wG_0 with kp sp ww rg st0
  have hf := hm1.sameOutside_within hwf ww
  have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 80, 88), (4, 0, 1024)], ∃ b sz,
      (EG k m t task j st).regions[q.1]? = some (b, sz) ∧ b.toNat + q.2.1 ≤ p.toNat ∧ p.toNat < b.toNat + q.2.2) →
      ((grA m t task j).toNat ≤ p.toNat ∧ p.toNat < (grA m t task j).toNat + 1024) ∨
      ((G m).toNat + 80 ≤ p.toNat ∧ p.toNat < (G m).toNat + 88) := fun p ⟨q, hq, b', sz, hb, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp only [EG, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact .inr ⟨h1, h2⟩
    · simp only [EG, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact .inl ⟨h1, by omega⟩
  have hf' : SameOutside st.data.dmem st1.data.dmem (fun p : BitVec 64 =>
      ((grA m t task j).toNat ≤ p.toNat ∧ p.toNat < (grA m t task j).toNat + 1024) ∨
      ((G m).toNat + 80 ≤ p.toNat ∧ p.toNat < (G m).toNat + 88)) := hf.mono hX
  clear hf
  have hcf1 : CallFrame m (SA m) (svWs m) st1.data :=
    htc.cf.keep hf' (fun p hp j hj hh => by
      have := svWs_in hP p hp j hj
      rcases hh with h1 | h1 <;> omega) hm1.df (hm1.kept hwf)
  have hv : ∀ q < 128, word st1.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q :=
    fun q hq => by
      rw [hm1.word hwf (r := 4) (sz := 1024) (by rw [rg]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp st0 q (List.mem_range.mpr hq))]
      simp only [grpW, hpad, ↓reduceIte]
      split <;> rfl
  have tc1 := tc_grp hpre htc hg hf' (fun p hp => by
      rcases hp with h1 | h1
      · exact .inl (by rw [inRange_iff (by omega)]; exact h1)
      · refine .inr ⟨by omega, by omega, ?_⟩
        unfold Prot
        omega) (fun q hq => .inr (hv q hq)) ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 32))
    ((keep_reg hm1 kp .rbp (by simp)).trans htc.rbp) hcf1
  have hfw : ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 80 ∨ 88 ≤ o) → fwd m st1.data.dmem o = fwd m st.data.dmem o :=
    fun o ho ho' => fwd_keep hP hf' ho fun p hp => by rcases hp with h1 | h1 <;> omega
  refine ⟨hpc1, tc_next tc1 hv, ⟨ht, hgw.jlt, (hfw 64 (by decide) (by decide)).trans hgw.w64,
    (hfw 72 (by decide) (by decide)).trans hgw.w72, (hfw 88 (by decide) (by decide)).trans hgw.w88,
    (hfw 176 (by decide) (by decide)).trans hgw.w176⟩, fun c hc e he c' hc' q hq => ?_,
    (keep_reg hm1 kp .rbx (by simp)).trans h.rbx, (keep_reg hm1 kp .rdx (by simp)).trans h.rdx,
    (keep_reg hm1 kp .r13 (by simp)).trans h.r13, (keep_reg hm1 kp .r15 (by simp)).trans h.r15⟩
  rw [hfw _ (by unfold GkrMsgModel.accOff; omega) (by omega), acc_pad hpad]
  exact h.acc c hc e he c' hc' q hq


/-- `wG`'s second leaf: through `known`. -/
theorem s133_call (hkn : Spec (Labels.label knownL) GkrKnown.Pre GkrKnown.Post) {k : Nat}
    {m : MachineData} (hO : OnesZ m) (hpre : PreX m) {b task t j : Nat} {st : MachineState}
    (h : At133 k m b task t j st)
    {st1 : MachineState} (hm1 : Match (EG k m t task j st) wG.S1 st1.data)
    (hnle : decide (rowsN m t ≤ span m * gK m task j * 4) = false)
    (hpc1 : Stop.Ok (EG k m t task j st) k st1 (.call knownL 153)) :
    Eventually (step1 Host.exe) (At153 k m b task t j) st1 := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have htc := h.tc
  have hgw := h.gw
  have ht := hgw.t3
  have hwf := eg_wf hpre h
  obtain ⟨lC, lS, lT, lK, lKS, -⟩ := eg_loads hpre h
  ok_split wG_1 with kp cx dx si di sp r12 r14 m40 m80 ww rg
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) htc.cf
  have hk1 : Kept m.dmem st1.data.dmem := hcf1.kept
  have hlim : ∀ p : BitVec 64, LimX (G m).toNat [(0, 24, 32), (0, 40, 48), (0, 80, 88)] p →
      (G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32 ∨
      (G m).toNat + 40 ≤ p.toNat ∧ p.toNat < (G m).toNat + 48 ∨
      (G m).toNat + 80 ≤ p.toNat ∧ p.toNat < (G m).toNat + 88 := fun p hp => by
    simp only [limX_cons] at hp
    rcases hp with hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr hp)
    · exact absurd hp limX_nil
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp).trans (eval_ptr rfl 24)
  have e24 := g_add hP (o := 24) (by decide)
  have hdi : st1.data.regs.get64 .rdi = onesP m t := (hm1.regs .rdi _ di).trans (lT 32 (by decide))
  have hsi : GkrKnown.lenOf st1.data = onesN m t := by
    unfold GkrKnown.lenOf
    rw [hm1.regs .rsi _ si]
    exact congrArg BitVec.toNat (lT 40 (by decide))
  have hPre : GkrKnown.Pre st1.data := by
    have hz : (Z m).toNat ≤ (G m + BitVec.ofNat 64 24).toNat := by rw [e24]; omega
    have hz2 : (G m + BitVec.ofNat 64 24).toNat + 8 ≤ (Z m).toNat + 8200 := by rw [e24]; omega
    obtain ⟨h8m, h8n⟩ := mapG hP hk1 (o := 24) (n := 8) (by decide)
    refine ⟨?_, ?_, by rw [hsp1]; exact h8m, by rw [hsp1]; exact h8n, ?_⟩
    · rw [hdi, hsi]; exact (hpre.oMap t ht).of_kept hk1
    · rw [hdi, hsi]; exact hpre.oNw t ht
    · rw [hdi, hsi, hsp1]; exact onesAp hO hpre ht hz hz2
  refine CallFrame.step hcf1 hpc1 hkn hPre (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.1], hq.2.2⟩) (fun _ _ _ _ h => h)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hal, hd2, -⟩ := hq
  have hf2 : SameOutside st.data.dmem st2.data.dmem (LimX (G m).toNat [(0, 24, 32), (0, 40, 48), (0, 80, 88)]) := by
    rw [hd2]; exact hf1
  have hfw : ∀ o, o + 8 ≤ 2368 → (32 ≤ o ∧ o + 8 ≤ 40 ∨ 48 ≤ o ∧ o + 8 ≤ 80 ∨ 88 ≤ o) →
      fwd m st2.data.dmem o = fwd m st.data.dmem o :=
    fun o ho ho' => fwd_keep hP hf2 ho fun p hp => by have := hlim p hp; omega
  have hw1 : ∀ o, o + 8 ≤ 2368 → fwd m st2.data.dmem o = (loadSym wG.S1.mem 0 o 8).eval (EG k m t task j st) :=
    fun o ho => by
      unfold fwd
      rw [hd2]
      exact hm1.word hwf (r := 0) (sz := 2368) (by rw [rg]; rfl) rfl ho
  have tc2 := tc_keep hpre htc hf2 (fun p hp => by
      have := hlim p hp
      unfold Prot
      omega) (by rw [rsp_back hsp1 hsp2])
    ((hcs2 .rbp rfl).trans ((keep_reg hm1 kp .rbp (by simp)).trans htc.rbp)) hcf2
  have hknown : GkrKnown.known st1.data.dmem (onesP m t) (onesN m t) (span m * gK m task j) (span m) =
      GkrKnown.known m.dmem (onesP m t) (onesN m t) (span m * gK m task j) (span m) :=
    known_keep hpre (htc.frame.trans hf1) (fun p hp => hp.elim frT_wr fun hp => .inr (.inr (by
      have := hlim p hp
      rw [inRange_iff (by omega)]
      omega))) ht _ _
  refine ⟨hpc2, ⟨tc2, ⟨ht, hgw.jlt, (hfw 64 (by decide) (by decide)).trans hgw.w64,
    (hfw 72 (by decide) (by decide)).trans hgw.w72, (hfw 88 (by decide) (by decide)).trans hgw.w88,
    (hfw 176 (by decide) (by decide)).trans hgw.w176⟩, ?_, ?_⟩,
    fun c hc e he c' hc' q hq => (hfw _ (by unfold GkrMsgModel.accOff; omega) (by omega)).trans
      (h.acc c hc e he c' hc' q hq), by simpa using hnle, ?_,
    (hcs2 .rbx rfl).trans ((keep_reg hm1 kp .rbx (by simp)).trans h.rbx), ?_,
    (hcs2 .r13 rfl).trans ((keep_reg hm1 kp .r13 (by simp)).trans h.r13), ?_,
    (hcs2 .r15 rfl).trans ((keep_reg hm1 kp .r15 (by simp)).trans h.r15)⟩
  · rw [hw1 40 (by decide), m40]
    exact h.rdx
  · rw [hw1 80 (by decide), m80]
    exact lK
  · have hcx : st1.data.regs.get64 .rcx = span m := (hm1.regs .rcx _ cx).trans lS
    have hdx : st1.data.regs.get64 .rdx = span m * gK m task j := (hm1.regs .rdx _ dx).trans lKS
    rw [hal, hdi, hsi, hdx, hcx, hknown]
  · rw [hcs2 .r12 rfl, hm1.regs .r12 _ r12]
    show BinOp.apply .sub .W64 ((Sym.load 3 16 8).eval _) (BinOp.apply .mul .W64 (kS.eval _)
      (BitVec.ofNat 64 4)) = _
    rw [lT 16 (by decide), lKS]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  · rw [hcs2 .r14 rfl, hm1.regs .r14 _ r14]
    exact lKS

/-- **A group's head**: padded past the rows, or through `known`. -/
theorem s133 {k : Nat} (hp : Placed code k) (hkn : Spec (Labels.label knownL) GkrKnown.Pre GkrKnown.Post) :
    S133 k := by
  intro m hpre heqp b task t j st h
  have hO : OnesZ m := heqp.oZ
  have hcond := (eg_loads hpre h).2.2.2.2.2
  refine walk_then hp wG (eg_wf hpre h) (by walk_ret) h.pc (eg_match hpre h) ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · exact .done _ (.inl (s133_pad hpre h hm1 (by rw [← hcond]; exact hc.1) hpc1))
  · exact Eventually.mono (s133_call hkn hO hpre h hm1 (by rw [← hcond]; exact hc.1) hpc1) fun _ h => .inr h

end

end

end X86.Pilot.NC13BodyG
