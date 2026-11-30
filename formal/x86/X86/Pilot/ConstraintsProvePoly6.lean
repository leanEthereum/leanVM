module

public import X86.Pilot.ConstraintsProvePoly5
public import X86.Pilot.ConstraintsProveChiKit
import all X86.Pilot.ConstraintsProveWalksV
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: `u` stored, `chi[m] = r`, the binds' head (634 to 656)

Walk `w634v`: `u` at 40 and 32, the bounds check `m < chi.len` (its panic refuted); `w638`: `chi[m] = r` (region 1,
inside `chi`'s block, `inRounds_chiw`); `w642`: with airs (the no-airs leaf refuted), `r`'s low limb at 16, `1 + zeta_m
+ r` at 64 and 24, `r`'s splat at 736, the tables' cursor and count: `C656` at table 0.
-/

namespace X86.Pilot.ConstraintsProvePoly6

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveLen X86.Pilot.ConstraintsProvePolyDefs
open X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveWalksV
open X86.Pilot.ConstraintsProveAccum2 (xorB pair_lohi)
open X86.Pilot.ConstraintsProveAccum3 (env0)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.ConstraintsProvePoly5 (A634 env14)
open X86.Pilot.ConstraintsProvePoly1 (len_of')
open X86.Pilot.ConstraintsProveSetupPre (n40)
open X86.Pilot.ConstraintsProveMax (eqN)
open X86.Pilot.ConstraintsProveInit (addB)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- The words from 638: the round's fixed ones, the variable and `16 m`, `1 + zeta_m`'s low limb and `zeta_m`'s high
one, the next claim and `u`. -/
def ws638 (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (r : V) : List (Nat × BitVec 64) :=
  wsN m tp ++ [(192, BitVec.ofNat 64 (mOf m j)), (680, BitVec.ofNat 64 (16 * mOf m j))] ++
    [(64, FieldPowers.lo (eq0 m j)), (24, FieldPowers.hi (zmOf m j))] ++ eW 96 128 (nextOf m j s r).claim ++
    eW 40 32 (nextOf m j s r).u

theorem hi_one : FieldPowers.hi oneE = 0#64 := by decide

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **At 638 or 642**, `chi` as `chi`: `r` in RBX (low) and R12, the variable in R15; `ws638`. -/
structure B6 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (r : V) (i : Nat) (chi : List V)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  bd : Body K m st
  lt : j < nOf m
  rbx : reg st.data .rbx = FieldPowers.lo r
  r12 : reg st.data .r12 = FieldPowers.hi r
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mOf m j)
  ws : WordsAt st.data.dmem (G m) (ws638 m tp j s r)
  rd : InRounds K m tp st.data.dmem (tabsAt m j s (nA m)) (fun _ => mOf m j) (fun _ => 2 ^ (nOf m - j))
    (shrink s.eqr) chi
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (mOf m j) (nextOf m j s r)) (psAt m st.data.dmem)

def lim634 : List (Nat × Nat × Nat) := [(0, 64, 80)]
def lim642 : List (Nat × Nat × Nat) := [(0, 48, 64), (0, 96, 104), (0, 768, 800)]

/-- **634 to 638**: `u` stored, `m < chi.len`. -/
theorem to638 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat} {s : RS} {r : V}
    {st : MachineState} (h : A634 k K m tp j s r st) : Eventually stepX (B6 k K m tp j s r 638 s.chi) st := by
  have hB := h.bd
  have hrg := h.regs
  simp only [List.cons.injEq, and_true] at hrg
  obtain ⟨rax0, rdx0, rbx0, r120, r150⟩ := hrg
  obtain ⟨hwf, -, ld⟩ := env0 hpre hB 0
  have hm := env14 hpre hB h.r14 0
  have hl : lenAt st.data.dmem (fa m 584) = nOf m := (len_of' h.rd.chiV.2).trans h.rd.chiL
  have h40 := n40 hpre
  have hlt := h.lt
  ok_split w634v_ok with kp sp m64 m72 ww rg
  refine walk_then hp w634v hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨_, hc1, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · have hc : (!(CmpOp.apply .ult .W64 (reg st.data .r15) ((Sym.load 0 (600 + 32) 8).eval
        (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) 0)))) = true := hc1.1
    have hw : word st.data.dmem (fa m 600) = BitVec.ofNat 64 (nOf m) := by
      rw [← hl]; unfold lenAt; rw [fa_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [ld 600 (by decide), hw, r150, ultNN (by unfold mOf; omega) (by omega)] at hc
    simp at hc
    unfold mOf at hc
    omega
  · simp only [Stop.Ok] at hpc1
    have kp' : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15],
        reg d1 q = reg st.data q := fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
    have hf : SameOutside st.data.dmem d1.dmem (Xof m lim634) := frR hm1 hwf ww (r := 0) rfl (by decide)
    have hX : ∀ q, Xof m lim634 q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
    have hk : Kept st.data.dmem d1.dmem := hm1.kept hwf
    have hsp : rspOf d1 = G m := (hm1.regs .rsp _ sp).trans ((eval_ptr rfl 32).trans (r0_32 m))
    have e1 : ∀ o, o + 8 ≤ 800 → word d1.dmem (fa m o) = (loadSym w634v.S0.mem 0 (o + 32) 8).eval
        (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) 0) := fun o ho => by
      rw [← r0_add]; exact hm1.word hwf (r := 0) (sz := 832) (by rw [rg]; rfl) rfl (by omega)
    refine .done _ ⟨hpc1, body_lo hpre hB hf hX hk hm1.df hsp ((kp' .rbp (by simp)).trans hB.rbp), hlt,
      (kp' .rbx (by simp)).trans rbx0, (kp' .r12 (by simp)).trans r120, (kp' .r15 (by simp)).trans r150, ?_,
      inRounds_walk hpre h.rd (fun _ hr => pow_dvd8 hr) (by decide) hf hk hB.psSt, ?_⟩
    · have kk : ∀ o v, (o, v) ∈ wsN m tp ++ [(192, BitVec.ofNat 64 (mOf m j)),
          (680, BitVec.ofNat 64 (16 * mOf m j))] ++ [(64, FieldPowers.lo (eq0 m j)), (24, FieldPowers.hi (zmOf m j))] ++
          eW 96 128 (nextOf m j s r).claim → missW lim634 o = true → o + 8 ≤ 800 → word d1.dmem (fa m o) = v :=
        fun o v hv hmw ho => (kw hpre hf ho hmw).trans (h.ws _ hv)
      rintro ⟨o, v⟩ hp
      show word d1.dmem (fa m o) = v
      simp only [ws638, wsN, eW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc,
        Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      rotate_right 2
      · rw [e1 40 (by decide), m72]; exact rax0
      · rw [e1 32 (by decide), m64]; exact rdx0
      all_goals exact kk _ _ (by simp [wsN, eW]) (by decide) (by decide)
    · show Cont _ _ _ (psAt m d1.dmem)
      rw [ps_lo hB hf hX]
      exact h.cont

/-- **638 to 642**: `chi[m] = r`. -/
theorem to642 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat} {s : RS} {r : V}
    {st : MachineState} (h : B6 k K m tp j s r 638 s.chi st) :
    Eventually stepX (B6 k K m tp j s r 642 (s.chi.set (mOf m j) r)) st := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  have hR := h.rd
  have hC : blkR st.data.dmem (fa m 584) 16 ∈ blks m st.data.dmem tp := by simp [blks]
  have hV := hR.chiV.1
  have hval := hR.chiV.2
  have hlen : lenAt st.data.dmem (fa m 584) = s.chi.length := len_of' hval
  have hmm : mOf m j < s.chi.length := by rw [hR.chiL]; have := h.lt; unfold mOf; omega
  have hle := hV.le
  have hcap := hV.capOk
  have hc0 : capAt st.data.dmem (fa m 584) ≠ 0 := by omega
  have hbE : (blkR st.data.dmem (fa m 584) 16).2 = capAt st.data.dmem (fa m 584) * 16 := by
    simp only [blkR, blkAt, hc0, ↓reduceIte]
  have hmE : Mapped st.data.dmem (ptrAt st.data.dmem (fa m 584)) (capAt st.data.dmem (fa m 584) * 16) ∧
      NoWrap (ptrAt st.data.dmem (fa m 584)) (capAt st.data.dmem (fa m 584) * 16) := by
    have := hR.hp.map _ hC
    rw [hbE] at this
    exact this
  have hPn := hmE.2
  unfold NoWrap at hPn
  have eI : (at' (ptrAt st.data.dmem (fa m 584)) (16 * mOf m j)).toNat =
      (ptrAt st.data.dmem (fa m 584)).toNat + 16 * mOf m j := toNat_add_ofNat _ _ (by omega)
  obtain ⟨mI, nI⟩ := part_ok (b := at' (ptrAt st.data.dmem (fa m 584)) (16 * mOf m j)) (n := 16) hmE.1 hmE.2
    (Kept.refl _) (by omega) (by omega)
  have hS : Apart (blkR st.data.dmem (fa m 584) 16).1 (blkR st.data.dmem (fa m 584) 16).2 (W K m) (stack + K + 8) :=
    blk_wr hR.hp hC (w := Stack K m) (by simp [wrL]) (by rw [hbE]; omega) (by show stack + K + 8 ≠ 0; omega)
  rw [hbE] at hS
  simp only [blkR] at hS
  have aI : Apart (R0 m) 832 (at' (ptrAt st.data.dmem (fa m 584)) (16 * mOf m j)) 16 := by
    unfold Apart at hS ⊢; rw [eI]; omega
  let E := Env.ofMachine st.data [(R0 m, 832), (at' (ptrAt st.data.dmem (fa m 584)) (16 * mOf m j), 16)]
    (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨mI, nI⟩, trivial⟩
    (List.Pairwise.cons (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact aI)
      (List.pairwise_singleton _ _))
  have ld : ∀ o, o + 8 ≤ 800 → (Sym.load 0 (o + 32) 8).eval E = word st.data.dmem (fa m o) := fun o ho => by
    rw [show (Sym.load 0 (o + 32) 8).eval E = E.load 0 (o + 32) 8 from rfl, load_eq (r := 0) rfl m0 (by omega),
      r0_add]
  have w680 : word st.data.dmem (fa m 680) = BitVec.ofNat 64 (16 * mOf m j) :=
    h.ws (680, BitVec.ofNat 64 (16 * mOf m j)) (by simp [ws638])
  have hm : Match E S638 st.data := by
    have h0 : Match E (init [832, 16] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans ((eval_ptr rfl 32).trans (r0_32 m)).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    · rw [Env.base_eq (b := at' (ptrAt st.data.dmem (fa m 584)) (16 * mOf m j)) (n := 16) rfl]
      show BinOp.apply .add .W64 ((Sym.load 0 (592 + 32) 8).eval E) ((Sym.load 0 (680 + 32) 8).eval E) = _
      rw [ld 592 (by decide), ld 680 (by decide), w680, addB]
      unfold ptrAt at'
      rw [fa_add]
      exact (BitVec.add_zero _).symm
  ok_split w638_ok with kp sp m0' m8 ww rg
  have hX : ∀ q, InRange (at' (ptrAt st.data.dmem (fa m 584)) (16 * mOf m j)) 16 q →
      InRange (blkR st.data.dmem (fa m 584) 16).1 (blkR st.data.dmem (fa m 584) 16).2 q := fun q hq => by
    rw [inRange_iff (by omega), eI] at hq
    rw [hbE]
    show InRange (ptrAt st.data.dmem (fa m 584)) _ q
    rw [inRange_iff hPn]
    omega
  refine walk_then hp w638 hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  simp only [Stop.Ok] at hpc1
  have kp' : ∀ q ∈ [Reg64.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      reg d1 q = reg st.data q := fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
  have hf1 : SameOutside st.data.dmem d1.dmem (InRange (at' (ptrAt st.data.dmem (fa m 584)) (16 * mOf m j)) 16) :=
    (frR hm1 hwf ww (r := 1) rfl (by decide)).mono fun q ⟨p, hp, a, b⟩ => by
      rw [List.mem_singleton] at hp
      subst hp
      rw [inRange_iff (by omega)]
      exact ⟨by simp only at a; omega, by simp only at b; omega⟩
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hsp1 : rspOf d1 = G m := (hm1.regs .rsp _ sp).trans ((eval_ptr rfl 32).trans (r0_32 m))
  have hptr : ptrAt d1.dmem (fa m 584) = ptrAt st.data.dmem (fa m 584) := by
    unfold ptrAt; rw [fa_add]; exact fw_blk hpre hR.hp hC hf1 hX (by decide)
  have hl1 : lenAt d1.dmem (fa m 584) = lenAt st.data.dmem (fa m 584) := by
    unfold lenAt; rw [fa_add, fw_blk hpre hR.hp hC hf1 hX (by decide)]
  have hwd : ∀ o, o + 8 ≤ 16 → word d1.dmem (at' (ptrAt st.data.dmem (fa m 584)) (16 * mOf m j) +
      BitVec.ofNat 64 o) = (loadSym w638.S0.mem 1 o 8).eval E := fun o ho =>
    hm1.word hwf (r := 1) (sz := 16) (by rw [rg]; rfl) rfl ho
  have hv : vecV d1.dmem (fa m 584) = s.chi.set (mOf m j) r := by
    unfold vecV elV
    rw [hptr, hl1, hlen]
    refine set_step (f := fun x => word128 st.data.dmem (ptrAt st.data.dmem (fa m 584) +
      BitVec.ofNat 64 (16 * x))) ?_ (fun x hx hxi => ?_) ?_
    · rw [← hlen]; exact hval
    · refine word128_congr fun c hc => hf1 _ fun hin => hxi ?_
      rw [inRange_iff (by omega), eI, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at hin
      omega
    · show pair (word d1.dmem (at' (ptrAt st.data.dmem (fa m 584)) (16 * mOf m j) + BitVec.ofNat 64 8))
        (word d1.dmem (at' (ptrAt st.data.dmem (fa m 584)) (16 * mOf m j))) = r
      have w0 := hwd 0 (by decide)
      have w8 := hwd 8 (by decide)
      rw [m0'] at w0
      rw [m8] at w8
      simp only [add_ofNat_zero] at w0
      rw [w0, w8]
      show pair (reg st.data .r12) (reg st.data .rbx) = r
      rw [h.rbx, h.r12, pair_lohi]
  refine .done _ ⟨hpc1, body_blk hpre hB hR.hp hC hf1 hX hk1 hm1.df hsp1 ((kp' .rbp (by simp)).trans hB.rbp), h.lt,
    (kp' .rbx (by simp)).trans h.rbx, (kp' .r12 (by simp)).trans h.r12, (kp' .r15 (by simp)).trans h.r15,
    ConstraintsProveInit.ws_blk hpre hR.hp hC h.ws (by simp [ws638, wsN, eW]) hf1 hX,
    inRounds_chiw hpre hR (fun _ hr => pow_dvd8 hr) hf1 hX hk1 hv (by rw [List.length_set]; exact hR.chiL), ?_⟩
  show Cont _ _ _ (psAt m d1.dmem)
  rw [show psAt m d1.dmem = psAt m st.data.dmem from
    StackOpenPs.psOf_congr fun q hq => hf1 q fun hx => hR.hp.ps _ hC q hq (hX q hx)]
  exact h.cont

end

end

end X86.Pilot.ConstraintsProvePoly6
