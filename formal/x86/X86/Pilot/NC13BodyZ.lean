module

public import X86.Pilot.NC13BodyN
import all X86.Pilot.NC13Walks
public meta import X86.Code.F.New_call_48a0ed0b
public meta import X86.Sym

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): a tree's sums into its messages

From the reduction (300) of tree `t` (`wZ t`): each message word gets `acc[c].sum()` added in (`msgS_ev`, the
binary's `red64` over the eight elements' halves), then the next tree's head, the next task's head, or after the
block's last task the block's tail (`s300`).
-/

namespace X86.Pilot.NC13BodyZ

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyN
open X86.Pilot.ReduceMap (red64 add_self_shl mul8_shl)
open X86.Pilot.GkrMsgModel (A8 accOff)

@[expose] public section

/-! ## The reduction's value -/

theorem vS0 [Labels] (E : Env) (a : Nat) : (vS a 0).eval E = (xS (a + 16)).eval E ^^^ (xS a).eval E := by
  simp only [vS, Sym.eval]
  rw [show (0 : Nat) = 64 * 0 from rfl, X86.Pilot.LayerMulAdd.xor128 E _ _ (by decide)]
  simp only [VSym.eval]
  lane_simp

theorem vS1 [Labels] (E : Env) (a : Nat) : (vS a 1).eval E = (xS (a + 24)).eval E ^^^ (xS (a + 8)).eval E := by
  simp only [vS, Sym.eval]
  have h := X86.Pilot.LayerMulAdd.xor128 E (VSym.lanes4 (xS (a + 16)) (xS (a + 24)) (lit 0) (lit 0))
    (VSym.lanes4 (xS a) (xS (a + 8)) (xS (a + 16)) (xS (a + 24))) (k := 1) (by decide)
  simp only [Nat.mul_one] at h
  rw [h]
  simp only [VSym.eval]
  lane_simp

/-- `m ^ red64 lo h`. -/
theorem redS_ev [Labels] (E : Env) (lo h m : Sym) :
    (redS lo h m).eval E = m.eval E ^^^ red64 (lo.eval E) (h.eval E) := by
  have hu : ∀ (x : BitVec 64) (n : Nat), x.ushiftRight n = x >>> n := fun _ _ => rfl
  simp only [redS, foldS, Sym.eval, BinOp.apply, low_W64, ext_W64,
    show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl, show shiftCount .W64 (BitVec.ofNat 64 61) = 61 from rfl,
    show shiftCount .W64 (BitVec.ofNat 64 63) = 63 from rfl, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, hu]
  rw [add_self_shl, show BitVec.ofNat 64 8 = 8#64 from rfl, mul8_shl]
  simp only [red64]
  generalize Sym.eval E h = x
  rw [show x >>> 60 ^^^ x ^^^ (x >>> 61 ^^^ x >>> 63) = x ^^^ (x >>> 63 ^^^ x >>> 61 ^^^ x >>> 60) by ac_rfl]
  ac_rfl

/-- **Message word `w` of coefficient `c` after the reduction**: the old word plus `acc[c].sum()`'s word. -/
theorem msgS_ev [Labels] (E : Env) (t c w : Nat) (acc : A8) (old : BitVec 64)
    (hA : ∀ e < 8, ∀ q < 2, E.load 0 (1312 + (256 * c + accOff e w q)) 8 = acc e w q)
    (hO : E.load 0 (512 + 64 * t + 16 * c + 8 * w) 8 = old) :
    (msgS t c w).eval E = old ^^^ accSum acc w := by
  have L : ∀ e < 8, ∀ q < 2, ∀ o, o = 1312 + (256 * c + accOff e w q) → E.load 0 o 8 = acc e w q :=
    fun e he q hq o ho => ho ▸ hA e he q hq
  unfold msgS
  rw [redS_ev, vS0, vS1]
  simp only [xS, Sym.eval, BinOp.apply, low_W64, ext_W64, hO]
  rw [L 0 (by decide) 0 (by decide) (1312 + 256 * c + 32 * w) (by unfold accOff; omega),
    L 2 (by decide) 0 (by decide) (1312 + 256 * c + 32 * w + 64) (by unfold accOff; omega),
    L 4 (by decide) 0 (by decide) (1312 + 256 * c + 32 * w + 128) (by unfold accOff; omega),
    L 6 (by decide) 0 (by decide) (1312 + 256 * c + 32 * w + 192) (by unfold accOff; omega),
    L 1 (by decide) 0 (by decide) (1312 + 256 * c + 32 * w + 16) (by unfold accOff; omega),
    L 3 (by decide) 0 (by decide) (1312 + 256 * c + 32 * w + 16 + 64) (by unfold accOff; omega),
    L 5 (by decide) 0 (by decide) (1312 + 256 * c + 32 * w + 16 + 128) (by unfold accOff; omega),
    L 7 (by decide) 0 (by decide) (1312 + 256 * c + 32 * w + 16 + 192) (by unfold accOff; omega),
    L 0 (by decide) 1 (by decide) (1312 + 256 * c + 32 * w + 8) (by unfold accOff; omega),
    L 2 (by decide) 1 (by decide) (1312 + 256 * c + 32 * w + 8 + 64) (by unfold accOff; omega),
    L 4 (by decide) 1 (by decide) (1312 + 256 * c + 32 * w + 8 + 128) (by unfold accOff; omega),
    L 6 (by decide) 1 (by decide) (1312 + 256 * c + 32 * w + 8 + 192) (by unfold accOff; omega),
    L 1 (by decide) 1 (by decide) (1312 + 256 * c + 32 * w + 24) (by unfold accOff; omega),
    L 3 (by decide) 1 (by decide) (1312 + 256 * c + 32 * w + 24 + 64) (by unfold accOff; omega),
    L 5 (by decide) 1 (by decide) (1312 + 256 * c + 32 * w + 24 + 128) (by unfold accOff; omega),
    L 7 (by decide) 1 (by decide) (1312 + 256 * c + 32 * w + 24 + 192) (by unfold accOff; omega)]
  unfold accSum
  simp only [List.range, List.range.loop, List.foldl]
  congr 2 <;> ac_rfl

/-- The walks' message words, as `wZ_msg` decides them. -/
theorem zmsg {S : SState} {t : Nat} (hin : (S, t) ∈ [(wZ0.S0, 0), (wZ1.S0, 1), (wZ2.S0, 2), (wZ2.S1, 2)]) :
    ∀ c < 4, ∀ w < 2, loadSym S.mem 0 (512 + 64 * t + 16 * c + 8 * w) 8 = msgS t c w := by
  intro c hc w hw
  have h1 := List.all_eq_true.mp wZ_msg _ hin
  have h2 := List.all_eq_true.mp h1 c (List.mem_range.mpr hc)
  exact beq_iff_eq.mp (List.all_eq_true.mp h2 w (List.mem_range.mpr hw))

/-! ## The cut's memory after the reduction -/

/-- What `TC` says of memory. -/
structure TM (m : MachineData) (b task t J : Nat) (d : DataMem) : Prop where
  cst : Cst m d
  c2 : Cst2 m b d
  lo : bLo m b ≤ task
  hi : task < bHi m b
  ge : sOf m ≤ b
  lt : b < eOf m
  w48 : fwd m d 48 = BitVec.ofNat 64 task
  w160 : fwd m d 160 = BitVec.ofNat 64 (task + 1)
  sl : ∀ t' < 3, fwd m d (744 + 16 * t') = chP m t' task ∧ fwd m d (752 + 16 * t') = chN m t' task
  msg : ∀ t' < 3, ∀ c < 4, ∀ w < 2, fwd m d (512 + 64 * t' + 16 * c + 8 * w) =
    msgTo m b (if t' < t then task + 1 else task) t' c w
  frame : SameOutside m.dmem d (FrT m b (task + 1))
  prog : Prog m d b
  old : ∀ task' t' j', task' < task → Grp m b task' t' j' → ∀ q < 128,
    word d (grA m t' task' j' + BitVec.ofNat 64 (8 * q)) = grpW m t' task' j' q
  cur : ∀ t' j', Grp m b task t' j' → (Before t J t' j' ∨ (pad m t' task j' = false ∧ rSome m = false)) →
    ∀ q < 128, word d (grA m t' task j' + BitVec.ofNat 64 (8 * q)) = grpW m t' task j' q

theorem tc_of {m : MachineData} {b task t J : Nat} {d : MachineData} (h : TM m b task t J d.dmem)
    (hrsp : rspOf d = G m + BitVec.ofNat 64 32) (hrbp : d.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (hcf : CallFrame m (SA m) (svWs m) d) : TC m b task t J d :=
  ⟨hrsp, hrbp, hcf, h.cst, h.c2, h.lo, h.hi, h.ge, h.lt, h.w48, h.w160, h.sl, h.msg, h.frame, h.prog, h.old, h.cur⟩

/-- After the last tree: task `task` done. -/
theorem done_of {m : MachineData} {b task : Nat} {d : DataMem} (h : TM m b task 3 0 d) : Done m b (task + 1) d :=
  ⟨h.ge, h.lt, h.frame, h.prog, fun task' t j h1 hg q hq => by
    by_cases h2 : task' < task
    · exact h.old task' t j h2 hg q hq
    · obtain rfl : task' = task := by omega
      exact h.cur t j hg (.inl (.inl hg.2.2.2.2.1)) q hq⟩

section
variable [XHostV]

/-- **Tree `t`'s messages summed in**: writes to its messages and to the stack off the frame words the cuts read. -/
theorem tm_msg {m : MachineData} (hpre : PreX m) {b task t : Nat} {d d' : MachineData}
    (h : TC m b task t (nGr m t task) d) (ht : t < 3) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ p, X p → ((G m).toNat + (512 + 64 * t) ≤ p.toNat ∧ p.toNat < (G m).toNat + (576 + 64 * t)) ∨
      ((Z m).toNat ≤ p.toNat ∧ p.toNat < (Z m).toNat + 8200 ∧ ¬ Prot m p))
    (hnew : ∀ c < 4, ∀ w < 2, fwd m d'.dmem (512 + 64 * t + 16 * c + 8 * w) = msgTo m b (task + 1) t c w) :
    TM m b task (t + 1) 0 d'.dmem := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hZ : ∀ p, X p → InRange (Z m) 8200 p := fun p hp => by
    have := hX p hp
    rw [inRange_iff (by omega)]
    omega
  have hk : ∀ o, o + 8 ≤ 2368 → (48 ≤ o ∧ o + 8 ≤ 56 ∨ 96 ≤ o ∧ o + 8 ≤ 224 ∨ 744 ≤ o ∧ o + 8 ≤ 800 ∨
      (512 ≤ o ∧ o + 8 ≤ 704 ∧ (o + 8 ≤ 512 + 64 * t ∨ 576 + 64 * t ≤ o))) → fwd m d'.dmem o = fwd m d.dmem o :=
    fun o ho hp => fwd_keep hP hf ho fun p hq => by
      have := hX p hq
      unfold Prot at this
      omega
  have c2 := h.c2
  refine ⟨cst_keep hP h.cst hf fun p hp => ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h.lo, h.hi, h.ge, h.lt, ?_, ?_,
    fun t' ht' => ?_, fun t' ht' c hc w hw => ?_, (h.frame.trans hf).mono fun p hp => ?_,
    prog_keep hpre (Nat.le_of_lt h.lt) h.prog hf hZ, fun task' t' j' h1 hg q hq => ?_,
    fun t' j' hg hb q hq => ?_⟩
  · have := hX p hp
    unfold Prot at this
    omega
  · rw [hk 136 (by decide) (by omega)]; exact c2.c136
  · rw [hk 144 (by decide) (by omega)]; exact c2.c144
  · rw [hk 152 (by decide) (by omega)]; exact c2.c152
  · rw [hk 168 (by decide) (by omega)]; exact c2.c168
  · rw [hk 184 (by decide) (by omega)]; exact c2.c184
  · rw [hk 192 (by decide) (by omega)]; exact c2.c192
  · rw [hk 200 (by decide) (by omega)]; exact c2.c200
  · rw [hk 208 (by decide) (by omega)]; exact c2.c208
  · rw [hk 216 (by decide) (by omega)]; exact c2.c216
  · rw [hk 48 (by decide) (by omega)]; exact h.w48
  · rw [hk 160 (by decide) (by omega)]; exact h.w160
  · rw [hk (744 + 16 * t') (by omega) (by omega), hk (752 + 16 * t') (by omega) (by omega)]
    exact h.sl t' ht'
  · by_cases e : t' = t
    · subst e
      simp only [Nat.lt_succ_self, ↓reduceIte]
      exact hnew c hc w hw
    · rw [hk (512 + 64 * t' + 16 * c + 8 * w) (by omega) (by omega), h.msg t' ht' c hc w hw]
      by_cases h2 : t' < t
      · simp only [h2, show t' < t + 1 by omega, ↓reduceIte]
      · simp only [h2, show ¬ t' < t + 1 by omega, ↓reduceIte]
  · exact hp.elim id fun hp => .inl (.inr (.inr (hZ p hp)))
  · rw [grp_keep hpre hg hq hf hZ]
    exact h.old task' t' j' h1 hg q hq
  · rw [grp_keep hpre hg hq hf hZ]
    refine h.cur t' j' hg (hb.elim (fun hb => .inl ?_) .inr) q hq
    unfold Before at hb ⊢
    by_cases h2 : t' < t
    · exact .inl h2
    · obtain rfl : t' = t := by omega
      exact .inr ⟨rfl, hg.2.2.2.2.2⟩

/-! ## The step -/

/-- The walks' environment, the return address after the block tail's first `memcpy`. -/
abbrev EZ (k : Nat) (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(G m, 2368)] (fun _ => 0) (Host.addrOf (k + 383)).toBitVec

theorem wfZ {k : Nat} {m : MachineData} (hpre : Pre m) {st : MachineState} (hk : Kept m.dmem st.data.dmem) :
    (EZ k m st).WF := by
  obtain ⟨hmG, hnG⟩ := mapG0 hpre hk
  exact Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (by simp [EZ])

theorem ptr_slot {m : MachineData} {st : MachineState} {k t : Nat} :
    (Sym.ptr 0 (520 + 64 * t)).eval (EZ k m st) = slot m t := by
  rw [show (520 + 64 * (t : Int)) = ((520 + 64 * t : Nat) : Int) by omega, eval_ptr rfl]
  rfl

theorem matchZ {k : Nat} {m : MachineData} (hpre : Pre m) {b task t : Nat} {st : MachineState}
    (h : At300 k m b task t st) :
    Match (EZ k m st) (withKw ((init [2368] [(.rsp, .ptr 0 32)]).withAlign 0 5) t) st.data := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk : Kept m.dmem st.data.dmem := h.tc.cf.kept
  have h0 : Match (EZ k m st) (init [2368] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.tc.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
  have h1 := h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)
  refine h1.withKnownWords (ks := kw t) fun w hw => ?_
  simp only [kw, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · refine ⟨rfl, G m, 2368, rfl, (mapG hpre hk (o := 176) (n := 8) (by decide)).1, ?_⟩
    show fwd m st.data.dmem 176 = _
    rw [h.w176, ptr_slot]
  · refine ⟨rfl, G m, 2368, rfl, (mapG hpre hk (o := 64) (n := 8) (by decide)).1, ?_⟩
    show fwd m st.data.dmem 64 = _
    rw [h.w64]
    rfl

omit [XHostV] in
theorem bHi_lt (m : MachineData) (b : Nat) : bHi m b < 2 ^ 64 := by
  unfold bHi
  exact BitVec.isLt _

/-- **The reduction**: tree `t`'s sums into its messages; the next tree, the next task, or the block's tail. -/
theorem s300 {k : Nat} (hp : Placed code k) : S300 k := by
  intro m hpre b task t st h
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hk : Kept m.dmem st.data.dmem := h.tc.cf.kept
  obtain ⟨hmG, -⟩ := mapG0 hP hk
  have hwf := wfZ (k := k) hP hk
  have hm := matchZ (k := k) hP h
  have hO : ∀ c < 4, ∀ w < 2, (EZ k m st).load 0 (512 + 64 * t + 16 * c + 8 * w) 8 = msgTo m b task t c w := by
    intro c hc w hw
    rw [show (EZ k m st).load 0 (512 + 64 * t + 16 * c + 8 * w) 8 =
      (Sym.load 0 (512 + 64 * t + 16 * c + 8 * w) 8).eval (EZ k m st) from rfl,
      ldG rfl hmG (by have := h.t3; omega), h.tc.msg t h.t3 c hc w hw]
    simp only [Nat.lt_irrefl, ↓reduceIte]
  have hA : ∀ c < 4, ∀ w < 2, ∀ e < 8, ∀ q < 2,
      (EZ k m st).load 0 (1312 + (256 * c + accOff e w q)) 8 = treeAcc m t task c e w q := by
    intro c hc w hw e he q hq
    rw [show (EZ k m st).load 0 (1312 + (256 * c + accOff e w q)) 8 =
      (Sym.load 0 (1312 + (256 * c + accOff e w q)) 8).eval (EZ k m st) from rfl,
      ldG rfl hmG (by unfold accOff; omega)]
    exact h.acc c hc e he w hw q hq
  have hnew : ∀ (S : SState) (st1 : MachineState), Match (EZ k m st) S st1.data → S.regions = [2368] →
      (S, t) ∈ [(wZ0.S0, 0), (wZ1.S0, 1), (wZ2.S0, 2), (wZ2.S1, 2)] →
      ∀ c < 4, ∀ w < 2, fwd m st1.data.dmem (512 + 64 * t + 16 * c + 8 * w) = msgTo m b (task + 1) t c w := by
    intro S st1 hm1 hrg hin c hc w hw
    unfold fwd
    rw [hm1.word hwf (r := 0) (sz := 2368) (by rw [hrg]; rfl) rfl (by have := h.t3; omega), zmsg hin c hc w hw,
      msgS_ev _ t c w _ _ (hA c hc w hw) (hO c hc w hw), msgTo_succ m h.tc.lo]
  obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by have := h.t3; omega
  · ok_split wZ0_ok with kp ax bx cx sp r12 r15 ww rg
    refine walk_then hp wZ0 hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) h.tc.cf
    have tm := tm_msg hpre h.tc (by decide) hf1 (fun p hp => by
      simp only [limX_cons] at hp
      rcases hp with hp | hp
      · exact .inl (by omega)
      · exact absurd hp limX_nil) (hnew _ st1 hm1 rg (.head _))
    exact .done _ (.inl ⟨by decide, hpc1, tc_of tm ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 32))
      ((keep_reg hm1 kp .rbp (by simp)).trans h.tc.rbp) hcf1, by decide,
      (hm1.regs .rbx _ bx).trans ((ldG rfl hmG (by decide)).trans h.tc.w48), (hm1.regs .r12 _ r12).trans rfl,
      (hm1.regs .r15 _ r15).trans ((eval_ptr rfl 584).trans rfl)⟩)
  · ok_split wZ1_ok with kp ax bx cx sp r12 r15 ww rg
    refine walk_then hp wZ1 hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) h.tc.cf
    have tm := tm_msg hpre h.tc (by decide) hf1 (fun p hp => by
      simp only [limX_cons] at hp
      rcases hp with hp | hp
      · exact .inl (by omega)
      · exact absurd hp limX_nil) (hnew _ st1 hm1 rg (.tail _ (.head _)))
    exact .done _ (.inl ⟨by decide, hpc1, tc_of tm ((hm1.regs .rsp _ sp).trans (eval_ptr rfl 32))
      ((keep_reg hm1 kp .rbp (by simp)).trans h.tc.rbp) hcf1, by decide,
      (hm1.regs .rbx _ bx).trans ((ldG rfl hmG (by decide)).trans h.tc.w48), (hm1.regs .r12 _ r12).trans rfl,
      (hm1.regs .r15 _ r15).trans ((eval_ptr rfl 648).trans rfl)⟩)
  · ok_split wZ2_ok with kp0 ax0 bx0 cx0 sp0 r120 r150 ww0 rg0 kp1 ax1 bx1 cx1 dx1 si1 di1 sp1 r121 r141 r151 ret1
      ww1 rg1
    have hcond : (SBool.cmp .eq .W64 (.load 0 160 8) (.load 0 152 8)).eval (EZ k m st) = true ↔
        task + 1 = bHi m b := by
      show decide ((Sym.load 0 160 8).eval (EZ k m st) = (Sym.load 0 152 8).eval (EZ k m st)) = true ↔ _
      rw [ldG rfl hmG (by decide), ldG rfl hmG (by decide), h.tc.w160, h.tc.c2.c152]
      simp only [decide_eq_true_eq]
      have h1 := bHi_lt m b
      have h2 := h.tc.hi
      refine ⟨fun e => ?_, fun e => by rw [e]⟩
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
    refine walk_then hp wZ2 hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
      fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
    · -- The next task's head.
      have hne : task + 1 ≠ bHi m b := fun e => by
        have h1 : (SBool.cmp .eq .W64 (.load 0 160 8) (.load 0 152 8)).eval (EZ k m st) = false := by
          simpa [CondsOk, AllOf, SBool.eval] using hc
        rw [hcond.mpr e] at h1
        cases h1
      obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww0 (by decide) h.tc.cf
      have tm := tm_msg hpre h.tc (by decide) hf1 (fun p hp => by
        simp only [limX_cons] at hp
        rcases hp with hp | hp
        · exact .inl (by omega)
        · exact absurd hp limX_nil) (hnew _ st1 hm1 rg0 (.tail _ (.tail _ (.head _))))
      have h2 := h.tc.hi
      exact .done _ (.inr ⟨rfl, .inl ⟨hpc1, (hm1.regs .rbx _ bx0).trans ((ldG rfl hmG (by decide)).trans h.tc.w160),
        by have := h.tc.lo; omega, by omega, ⟨(hm1.regs .rsp _ sp0).trans (eval_ptr rfl 32),
          (keep_reg hm1 kp0 .rbp (by simp)).trans h.tc.rbp, hcf1, tm.cst⟩, tm.c2,
        fun t' ht' c hc' w hw => by
          have := tm.msg t' ht' c hc' w hw
          simp only [show t' < 2 + 1 by omega, ↓reduceIte] at this
          exact this, done_of tm⟩⟩)
    · -- The block's tail.
      have he : task + 1 = bHi m b := by
        have h1 : (SBool.cmp .eq .W64 (.load 0 160 8) (.load 0 152 8)).eval (EZ k m st) = true := by
          simpa [CondsOk, AllOf, SBool.eval] using hc
        exact hcond.mp h1
      obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww1 (by decide) h.tc.cf
      have tm := tm_msg hpre h.tc (by decide) hf1 (fun p hp => by
        simp only [limX_cons] at hp
        rcases hp with hp | hp | hp
        · refine .inr ⟨by omega, by omega, ?_⟩
          unfold Prot
          omega
        · exact .inl (by omega)
        · exact absurd hp limX_nil) (hnew _ st1 hm1 rg1 (.tail _ (.tail _ (.tail _ (.head _)))))
      have hdn := done_of tm
      rw [he] at hdn
      refine .done _ (.inr ⟨rfl, .inr ⟨hpc1.1, hpc1.2, (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24),
        (hm1.regs .rdi _ di1).trans (eval_ptr rfl 1312), (hm1.regs .rsi _ si1).trans (eval_ptr rfl 512),
        (hm1.regs .rdx _ dx1).trans rfl, ?_, (keep_reg hm1 kp1 .rbp (by simp)).trans h.tc.rbp, ?_,
        (hm1.regs .r15 _ r151).trans (eval_ptr rfl 1312), hcf1, tm.cst, fun t' ht' c hc' w hw => ?_, hdn⟩⟩)
      · rw [hm1.regs .rbx _ bx1]
        show BinOp.apply .add .W64 ((Sym.load 0 104 8).eval (EZ k m st)) (BinOp.apply .shl .W64
          (BinOp.apply .add .W64 ((Sym.load 0 136 8).eval (EZ k m st)) (BinOp.apply .mul .W64
            ((Sym.load 0 136 8).eval (EZ k m st)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6)) = outA m b
        rw [ldG rfl hmG (by decide), ldG rfl hmG (by decide), h.tc.cst.c104, h.tc.c2.c136, outA_eval]
        rfl
      · rw [hm1.regs .r14 _ r141]
        show BinOp.apply .add .W64 ((Sym.load 0 136 8).eval (EZ k m st)) (BitVec.ofNat 64 1) = _
        rw [ldG rfl hmG (by decide), h.tc.c2.c136, addN]
      · have := tm.msg t' ht' c hc' w hw
        simp only [show t' < 2 + 1 by omega, ↓reduceIte] at this
        rw [this, he]
        exact msgTo_hi m b t' c w

end

end

end X86.Pilot.NC13BodyZ
