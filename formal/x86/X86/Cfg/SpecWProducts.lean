module

public import X86.Pilot.ProductsTask
public import X86.Cfg.SpecWGkrKnown
public import X86.Cfg.SpecWLeaf

/-!
# `gkr::products`' pool task, every step's writes confined: the head, `known`, the first products

`Wt m`, what `Post` frames: the range's outputs and the stack below the return address. Each walk's writes, decided
by `allWithin` on the walk, lie in the frame (`covG`), the saves' area (`covSA`) or item `k`'s output (`covU`);
`mul_unreduced`'s and `reduce`'s windows are frame elements (`inG`), `known` writes nothing.
-/

namespace X86.Pilot.ProductsTask

open X86.Sym X86.Code.F.New_call_9e4341ad
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.EndRun (and_m32 mapped_sub offE)
open X86.Pilot.FoldStateTask (mulL redL keepW frR ofN_eq toN subW lt64 shl7)

@[expose] public section

theorem wH_w : allWithin (run code jumps [113] 33 SH) [(0, 0, 1280)] = true := by decide +kernel
theorem wK_w : allWithin (run code jumps [113] 46 SK) [(0, 0, 1280)] = true := by decide +kernel
theorem wR1_w : allWithin (run code jumps [] 80 SR) [(0, 0, 1280)] = true := by decide +kernel
theorem wG_w : allWithin (run code jumps [] 83 SG) [(0, 0, 1280)] = true := by decide +kernel
theorem wR2_w : allWithin (run code jumps [] 102 SR) [(0, 0, 1280)] = true := by decide +kernel
theorem wM_w : allWithin (run code jumps [] 105 SR) [(0, 0, 1280)] = true := by decide +kernel
theorem wR3_w : allWithin (run code jumps [] 109 SR) [(0, 0, 1280)] = true := by decide +kernel
theorem wB_nil : allWithin (run code jumps [113] 112 SH) [] = true := by decide +kernel
theorem wT_w : allWithin (run code jumps [33, 133] 113 SO) [(1, 0, 128)] = true := by decide +kernel
theorem wX_nil : allWithin (run code jumps [] 133 SX) [] = true := by decide +kernel
theorem wE_w : allWithin (run code jumps [10] 0 SE) [(0, 0, 48)] = true := by decide +kernel
theorem wP_w : allWithin (run code jumps [33, 133] 10 SP) [(0, 0, 1280)] = true := by decide +kernel

section
variable [XHostV]

/-- What every step may write: the range's outputs, the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop :=
  fun p => InRange (uE m (sOf m)) (128 * (eOf m - sOf m)) p ∨ InRange (T m) 1360 p

theorem covG {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (G m).toNat + 0 ≤ q.toNat → q.toNat < (G m).toNat + 1280 → Wt m q := by
  obtain ⟨-, g1, g2, g3, g4, g5⟩ := gp hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

theorem covSA {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (SA m).toNat + 0 ≤ q.toNat → q.toNat < (SA m).toNat + 48 → Wt m q := by
  obtain ⟨-, g1, g2, g3, g4, g5⟩ := gp hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

theorem covU {m : MachineData} (hpre : Pre m) {k : Nat} (h1 : sOf m ≤ k) (h2 : k < eOf m) :
    ∀ q : BitVec 64, (uE m k).toNat + 0 ≤ q.toNat → q.toNat < (uE m k).toNat + 128 → Wt m q := by
  intro q hq1 hq2
  have e := uE_nat hpre h1 h2 (o := 0) (by decide)
  rw [BitVec.add_zero] at e
  have u0 := hpre.uNw
  unfold NoWrap at u0
  exact .inl (inRange_of_nat u0 (by omega) (by omega))

/-- Frame bytes `[o, o + n)` are in the window. -/
theorem inG {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 1280) :
    ∀ p, InRange (G m + BitVec.ofNat 64 o) n p → Wt m p := by
  obtain ⟨-, g1, g2, g3, g4, g5⟩ := gp hpre
  intro p hp
  have hn : NoWrap (G m) 1280 := by unfold NoWrap; omega
  have hw := hp.widen0 h hn
  rw [inRange_iff hn] at hw
  exact covG hpre p (by omega) hw.2

/-- **An item's head**: the identity when it has no values, else `known`. -/
theorem oheadW {kk : Nat} (hp : Placed code kk) (hkn : SpecW (Labels.label knL) GkrKnown.Pre GkrKnown.Wt GkrKnown.Post)
    {m : MachineData} (hpre : Pre m) {k : Nat} (st : MachineState) (hH : OH kk m k st) :
    Eventually (wstep (Wt m)) (fun st' => AtS kk m k st' ∨ AtK kk m k st') st := by
  obtain ⟨hga, g1, g2W, g3, g4, g5⟩ := gp hpre
  have hk1 := hH.ge
  have hk2 := hH.lt
  have heB := hpre.eB
  have hke := hH.base.ke
  obtain ⟨hwf, hm, hld⟩ := envF hpre hH.base.fix.kept hH.rsp (Host.addrOf (kk + 46)).toBitVec
  have h80 := (hld 80 (by decide)).trans hH.base.cst.c80
  have hsh : BinOp.apply .shl .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * k) := by
    rw [hH.r12, shl5, lt64 (by omega)]
  have hx : (BitVec.ofNat 64 (32 * k)).toNat = 32 * k := lt64 (by omega)
  have hcv : ∀ b : Bool, ((SBool.cmp .ult .W64 (.load 0 80 8) (.bin .shl .W64 (.reg .r12) (.lit 5))).or
      (SBool.cmp .eq .W64 (.load 0 80 8) (.bin .shl .W64 (.reg .r12) (.lit 5)))).eval
      (Env.ofMachine st.data [(G m, 1280)] (fun _ => 0) (Host.addrOf (kk + 46)).toBitVec) = b →
      (b = true ↔ vN m ≤ 32 * k) := by
    intro b hb
    have e1 : (CmpOp.apply .ult .W64 ((Sym.load 0 80 8).eval
        (Env.ofMachine st.data [(G m, 1280)] (fun _ => 0) (Host.addrOf (kk + 46)).toBitVec))
        (BinOp.apply .shl .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 5)) ||
      CmpOp.apply .eq .W64 ((Sym.load 0 80 8).eval
        (Env.ofMachine st.data [(G m, 1280)] (fun _ => 0) (Host.addrOf (kk + 46)).toBitVec))
        (BinOp.apply .shl .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 5))) = b := hb
    rw [h80, hsh] at e1
    rw [← e1]
    simp only [CmpOp.apply, low_W64, BitVec.ult, hx, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    unfold vN
    constructor
    · rintro (h | h)
      · omega
      · have := congrArg BitVec.toNat h
        rw [hx] at this
        omega
    · intro h
      rcases Nat.lt_or_ge (vNw m).toNat (32 * k) with h' | h'
      · exact .inl h'
      · exact .inr (BitVec.eq_of_toNat_eq (by rw [hx]; omega))
  refine walk_thenW hp wH hwf (by walk_ret) (allWithin_box (r := 0) (lo := 0) (hi := 1280) wH wH_w rfl (by decide)
    (covG hpre)) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- No values: the identity.
    have hz := (hcv _ hc.1).mp rfl
    ok_split wH_0 with hkr hdx hsp0 hon hww hrg
    have hf := frR hm' hwf hww (r := 0) (b := G m) (sz := 1280) rfl (by decide)
    have hkq : ∀ q ∈ keepR, st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
    refine ⟨hpc', hk1, hk2, (hkq .r12 (by simp [keepR])).trans hH.r12, (hm'.regs .rdx _ hdx).trans hH.rdx,
      (hkq .r15 (by simp [keepR])).trans hH.r15, (hkq .rbx (by simp [keepR])).trans hH.rbx,
      (hkq .r14 (by simp [keepR])).trans hH.r14, (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 32),
      base_keep hpre hH.base hf (fun p hp => lwLim (by decide) hp) (hkq .rbp (by simp [keepR])) hm'.df (hm'.kept hwf),
      fun e he c hc => ?_⟩
    rw [hm'.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl (o := 96 + 16 * e + 8 * c) (by omega)]
    unfold onesOk at hon
    have := List.all_eq_true.mp hon e (List.mem_range.mpr he)
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    unfold outW
    simp only [hz, true_or, ↓reduceIte]
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · rw [show 96 + 16 * e + 8 * 0 = 96 + 16 * e by omega, this.1]; rfl
    · rw [show 96 + 16 * e + 8 * 1 = 104 + 16 * e by omega, this.2]; rfl
  · -- `known`.
    have hlt : 32 * k < vN m := by
      have := hcv _ hc1.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    ok_split wH_1 with hkr hdi hsi hdx hcx hsp hr13 h48 hww hrg
    have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 1280) rfl (by decide)
    have hk1m : Kept m.dmem st1.data.dmem := hH.base.fix.kept.trans (hm1.kept hwf)
    have hdi1 : st1.data.regs.get64 .rdi = oP m := (hm1.regs .rdi _ hdi).trans ((hld 64 (by decide)).trans
      hH.base.cst.c64)
    have hsi1 : st1.data.regs.get64 .rsi = oNw m := (hm1.regs .rsi _ hsi).trans ((hld 56 (by decide)).trans
      hH.base.cst.c56)
    have hln1 : GkrKnown.lenOf st1.data = oN m := by unfold GkrKnown.lenOf; rw [hsi1]; rfl
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
    have hdx1 : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (8 * k) := by
      rw [hm1.regs .rdx _ hdx]
      show BinOp.apply .mul .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 8) = _
      rw [hH.r12, mul8]
    have hcx1 : st1.data.regs.get64 .rcx = BitVec.ofNat 64 8 := hm1.regs .rcx _ hcx
    have oK := hpre.oK
    have o0 := hpre.oNw'
    unfold Apart at oK
    unfold NoWrap at o0
    have hpreK : GkrKnown.Pre st1.data := by
      have eK := g_add hpre.kLo (o := 24) (by decide)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hdi1, hln1]; exact hpre.oMap.of_kept hk1m
      · rw [hdi1, hln1]; exact hpre.oNw'
      · rw [hsp1]; exact (mapT hpre hk1m (by decide)).1
      · rw [hsp1]; exact (mapT hpre hk1m (by decide)).2
      · intro _; rw [hdi1, hln1, hsp1]; unfold Apart; rw [eK]; omega
    refine call_leafW hpc1 hkn hpreK (fun _ h => False.elim h) fun st2 hpc2 hsp2 hQ => .done _ (.inr ?_)
    obtain ⟨hal, hd2, hsv2⟩ := hQ
    rw [hdi1, hln1, hdx1, hcx1,
      known_congr (fun o ho => onesKeep hpre hke hH.base.frame hf1 (fun p hp => lwLim (by decide) hp) ho)] at hal
    have hkq : ∀ q ∈ keepR, st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
    have hcs := hsv2.1
    have hf : SameOutside st.data.dmem st2.data.dmem
        (fun q => ∃ p ∈ [(0, 24, 32), (0, 48, 56)], (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2) := by
      rw [hd2]; exact hf1
    refine ⟨hpc2, hk1, hk2, hlt, ?_, hal, (hcs .r12 rfl).trans ((hkq .r12 (by simp [keepR])).trans hH.r12),
      (hcs .r15 rfl).trans ((hkq .r15 (by simp [keepR])).trans hH.r15),
      (hcs .rbx rfl).trans ((hkq .rbx (by simp [keepR])).trans hH.rbx),
      (hcs .r14 rfl).trans ((hkq .r14 (by simp [keepR])).trans hH.r14), ?_,
      hsp2.trans (by rw [hsp1, BitVec.add_assoc]; rfl),
      base_keep hpre hH.base hf (fun p hp => lwLim (by decide) hp) ((hcs .rbp rfl).trans (hkq .rbp (by simp [keepR])))
        (hsv2.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv2.2.1)⟩
    · rw [hcs .r13 rfl, hm1.regs .r13 _ hr13]
      show BinOp.apply .sub .W64 ((Sym.load 0 80 8).eval _) (BinOp.apply .shl .W64 (st.data.regs.get64 .r12)
        (BitVec.ofNat 64 5)) = _
      rw [h80, hsh, subW _ (by unfold vN at hlt; omega)]
      rfl
    · rw [hd2, hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl (o := 48) (by decide), h48]
      exact hH.rdx

/-! ## The products -/

/-- A call of `mul_unreduced` on frame elements. -/
theorem mulCallW {kk : Nat} (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post) {m :
  MachineData}
    (hpre : Pre m) {i oS oR : Nat} {env : Env} {st1 : MachineState} (hpc1 : Stop.Ok env kk st1 (.call mulL i))
    (hk : Kept m.dmem st1.data.dmem) (hs : MulUnreduced.selfOf st1.data = G m + BitVec.ofNat 64 oS)
    (hr : MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 oR)
    (ho : MulUnreduced.outOf st1.data = G m + BitVec.ofNat 64 992) (hsp : rspOf st1.data = G m + BitVec.ofNat 64 24)
    (h1 : oS % 32 = 0) (h2 : oR % 32 = 0) (h3 : 32 ≤ oS) (h4 : 32 ≤ oR) (h5 : oS + 128 ≤ 992) (h6 : oR + 128 ≤ 992)
    (h7 : oS + 128 ≤ oR ∨ oR + 128 ≤ oS) {a b : Nat → Nat → BitVec 64} (ha : ElD m oS a st1.data.dmem)
    (hb : ElD m oR b st1.data.dmem) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (kk + i) → rspOf st2.data = G m + BitVec.ofNat 64 32 →
      AccD m a b st2.data.dmem →
      SameOutside st1.data.dmem st2.data.dmem (fun p => (G m).toNat + 992 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1248) →
      Saved st1.data st2.data → Eventually (wstep (Wt m)) R st2) : Eventually (wstep (Wt m)) R st1 :=
  call_leafW hpc1 hmul (mulPre hpre hk hs hr ho hsp h1 h2 h3 h4 h5 h6 h7) (fun p h => inG hpre (o := 992) (n := 256)
    (by decide) p (by rw [← ho]; exact h)) fun st2 hpc2 hsp2 hQ => by
    obtain ⟨h1', h2', h3'⟩ := mulGet hpre hs hr ho ha hb hQ
    exact cont st2 hpc2 (hsp2.trans (by rw [hsp, BitVec.add_assoc]; rfl)) h1' h2' h3'

/-- A call of `reduce` of the accumulator into frame elements. -/
theorem redCallW {kk : Nat} (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) {m :
  MachineData}
    (hpre : Pre m) {i oO : Nat} {env : Env} {st1 : MachineState} (hpc1 : Stop.Ok env kk st1 (.call redL i))
    (hk : Kept m.dmem st1.data.dmem) (ha : AccReduce.accOf st1.data = G m + BitVec.ofNat 64 992)
    (ho : AccReduce.outOf st1.data = G m + BitVec.ofNat 64 oO) (hsp : rspOf st1.data = G m + BitVec.ofNat 64 24)
    (h1 : oO % 32 = 0) (h2 : 32 ≤ oO) (h3 : oO + 128 ≤ 992)
    (ht : ∀ o,
      o + 8 ≤ 16 → word st1.data.dmem (AccReduce.T + BitVec.ofNat 64 o) = word m.dmem (AccReduce.T + BitVec.ofNat 64 o))
    {a b : Nat → Nat → BitVec 64} (hacc : AccD m a b st1.data.dmem) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (kk + i) → rspOf st2.data = G m + BitVec.ofNat 64 32 →
      ElD m oO (fun e c => mulE (a e 0) (a e 1) (b e 0) (b e 1) c) st2.data.dmem →
      SameOutside st1.data.dmem st2.data.dmem (fun p => (G m).toNat + oO ≤ p.toNat ∧ p.toNat < (G m).toNat + oO + 128) →
      Saved st1.data st2.data → Eventually (wstep (Wt m)) R st2) : Eventually (wstep (Wt m)) R st1 :=
  call_leafW hpc1 hred (redPre hpre hk ha ho hsp h1 h2 h3 ht) (fun p h => inG hpre (o := oO) (n := 128) (by omega) p
    (by rw [← ho]; exact h)) fun st2 hpc2 hsp2 hQ => by
    obtain ⟨h1', h2', h3'⟩ := redGet hpre h3 ha ho hacc hQ
    exact cont st2 hpc2 (hsp2.trans (by rw [hsp, BitVec.add_assoc]; rfl)) h1' h2' h3'

/-- **Back from `known`**: the identity when the rows are known, else the first children's product. -/
theorem kstepW {kk : Nat} (hp : Placed code kk) (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt
  MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {k : Nat} (st : MachineState) (hK : AtK kk m k st) :
    Eventually (wstep (Wt m)) (fun st' => AtS kk m k st' ∨
      (Mid kk m k 80 st' ∧ AccD m (ch0 m k) (ch1 m k) st'.data.dmem)) st := by
  obtain ⟨hga, g1, g2W, g3, g4, g5⟩ := gp hpre
  have hk1 := hK.ge
  have hk2 := hK.lt
  have hke := hK.base.ke
  have hv := hpre.vL k hk1 hk2 hK.vlt
  have hkd := hK.base.fix.kept
  have hvn : vN m < 2 ^ 64 := (vNw m).isLt
  obtain ⟨hmG, hnG⟩ := mapG hpre hkd
  have hwf := wfV hpre hv hkd (Host.addrOf (kk + 80)).toBitVec
  have hm : Match (Env.ofMachine st.data [(G m, 1280), (vB m k, 512)] (fun _ => 0) (Host.addrOf (kk + 80)).toBitVec) SK
      st.data := by
    have h0 : Match (Env.ofMachine st.data [(G m, 1280), (vB m k, 512)] (fun _ => 0) (Host.addrOf (kk + 80)).toBitVec)
        (init [1280, 512] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hK.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5) ?_
    · show (Env.ofMachine st.data [(G m, 1280), (vB m k,
      512)] (fun _ => 0) (Host.addrOf (kk + 80)).toBitVec).load 0 48 8 =
        (Env.ofMachine st.data [(G m, 1280), (vB m k, 512)] (fun _ => 0) (Host.addrOf (kk + 80)).toBitVec).base 1 +
          BitVec.ofInt 64 8
      rw [load_eq (r := 0) rfl hmG (by decide), hK.w48, Env.base_eq (b := vB m k) (n := 512) rfl,
        show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
    · show st.data.regs.get64 .r15 = _ + BitVec.ofInt 64 24
      rw [Env.base_eq (b := vB m k) (n := 512) rfl, hK.r15, show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl]
    · rw [Env.base_eq (b := G m) (n := 1280) rfl]; omega
  have hx : (BitVec.ofNat 64 (vN m - 32 * k)).toNat = vN m - 32 * k := lt64 (by omega)
  refine walk_thenW hp wK hwf (by walk_ret) (allWithin_box (r := 0) (lo := 0) (hi := 1280) wK wK_w rfl (by decide)
    (covG hpre)) hK.pc hm ⟨fun _ ⟨_, hc0, _⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st' ⟨hm', hc2, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- A short item: impossible.
    exfalso
    have h : (CmpOp.apply .ult .W64 (BitVec.ofNat 64 (vN m - 32 * k)) (BitVec.ofNat 64 31) ||
        CmpOp.apply .eq .W64 (BitVec.ofNat 64 (vN m - 32 * k)) (BitVec.ofNat 64 31)) = true := by
      have := hc0.1
      rw [← hK.r13]
      exact this
    simp only [CmpOp.apply, low_W64, BitVec.ult, hx, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with h | h
    · rw [lt64 (by decide)] at h; omega
    · have := congrArg BitVec.toNat h
      rw [hx, lt64 (by decide)] at this
      omega
  · -- Not known: the first product.
    have hnk : kn m k = false := by
      have h : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
          (BitVec.ofNat 64 0) = true := hc1.2.1
      rw [al_test hK.al] at h
      simpa using h
    ok_split wK_1 with hkr hdi hsi hdx hsp hr13 hc0' hc1' hww hrg
    have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 1280) rfl (by decide)
    have hk1m : Kept m.dmem st1.data.dmem := hkd.trans (hm1.kept hwf)
    have hkq : ∀ q ∈ keepR, st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
    have hA := childEl hpre hv hke hK.base.frame hkd hwf hm1 hrg (o := 480) (c := 0) (by decide) (by decide) hc0'
    have hB := childEl hpre hv hke hK.base.frame hkd hwf hm1 hrg (o := 608) (c := 1) (by decide) (by decide) hc1'
    refine mulCallW hmul hpre hpc1 hk1m ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 480))
      ((hm1.regs .rdx _ hdx).trans (eval_ptr rfl 608)) ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 992))
      ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hA hB fun st2 hpc2 hsp2 hacc hfQ hsv => .done _ (.inr ⟨?_, hacc⟩)
    have hX : ∀ p : BitVec 64, ((∃ q ∈ [(0, 24, 32), (0, 480, 736)], (G m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (G m).toNat + q.2.2) ∨ ((G m).toNat + 992 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1248)) → LW2 m p :=
      fun p hp => hp.elim (fun h => lw2Lim (by decide) h) fun h => by unfold LW2; omega
    have hcs := hsv.1
    refine ⟨hpc2, hk1, hk2, hv, hnk, (hcs .r12 rfl).trans ((hkq .r12 (by simp [keepR])).trans hK.r12),
      (hcs .r15 rfl).trans ((hkq .r15 (by simp [keepR])).trans hK.r15),
      (hcs .rbx rfl).trans ((hkq .rbx (by simp [keepR])).trans hK.rbx),
      (hcs .r14 rfl).trans ((hkq .r14 (by simp [keepR])).trans hK.r14),
      (hcs .r13 rfl).trans ((hm1.regs .r13 _ hr13).trans (eval_ptr rfl 992)),
      (keepG hpre (hf1.trans hfQ) (o := 48) (by decide) fun p hp => by
        have := hX p hp; unfold LW2 at this; omega).trans hK.w48, hsp2,
      base_keep hpre hK.base (hf1.trans hfQ) (fun p hp => by have := hX p hp; unfold LW2 at this; unfold LW; omega)
        ((hcs .rbp rfl).trans (hkq .rbp (by simp [keepR]))) (hsv.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv.2.1)⟩
  · -- Known: the identity.
    have hkn : kn m k = true := by
      have h : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
          (BitVec.ofNat 64 0) = false := hc2.1
      rw [al_test hK.al] at h
      simpa using h
    ok_split wK_2 with hkr hdx hsp0 hon hww hrg
    have hf := frR hm' hwf hww (r := 0) (b := G m) (sz := 1280) rfl (by decide)
    have hkq : ∀ q ∈ keepR, st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
    refine ⟨hpc', hk1, hk2, (hkq .r12 (by simp [keepR])).trans hK.r12, ?_,
      (hkq .r15 (by simp [keepR])).trans hK.r15, (hkq .rbx (by simp [keepR])).trans hK.rbx,
      (hkq .r14 (by simp [keepR])).trans hK.r14, (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 32),
      base_keep hpre hK.base hf (fun p hp => lwLim (by decide) hp) (hkq .rbp (by simp [keepR])) hm'.df (hm'.kept hwf),
      fun e he c hc => ?_⟩
    · rw [hm'.regs .rdx _ hdx]
      show (Env.ofMachine st.data [(G m, 1280), (vB m k,
        512)] (fun _ => 0) (Host.addrOf (kk + 80)).toBitVec).load 0 48 8 = _
      rw [load_eq (r := 0) rfl hmG (by decide)]
      exact hK.w48
    · rw [hm'.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl (o := 96 + 16 * e + 8 * c) (by omega)]
      unfold onesOk at hon
      have := List.all_eq_true.mp hon e (List.mem_range.mpr he)
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      unfold outW
      simp only [hkn, or_true, ↓reduceIte]
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · rw [show 96 + 16 * e + 8 * 0 = 96 + 16 * e by omega, this.1]; rfl
      · rw [show 96 + 16 * e + 8 * 1 = 104 + 16 * e by omega, this.2]; rfl

/-- **The first reduction**: `v[4p] * v[4p + 1]`. -/
theorem r1W {kk : Nat} (hp : Placed code kk) (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt
  AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {k : Nat} (st : MachineState) (hM : Mid kk m k 80 st)
    (hA : AccD m (ch0 m k) (ch1 m k) st.data.dmem) :
    Eventually (wstep (Wt m)) (fun st' => Mid kk m k 83 st' ∧ ElD m 224 (p01 m k) st'.data.dmem) st := by
  obtain ⟨hga, g1, g2W, g3, g4, g5⟩ := gp hpre
  obtain ⟨hwf, -, -⟩ := envF hpre hM.base.fix.kept hM.rsp (Host.addrOf (kk + 83)).toBitVec
  have hm := matchR hpre hM.rsp hM.r13 (Host.addrOf (kk + 83)).toBitVec
  have hok := wR1_ok
  unfold redOk at hok
  ok_split hok with hkr hdi hsi hsp h13 hww hrg
  refine walk_thenW hp wR1 hwf (by walk_ret) (allWithin_box (r := 0) (lo := 0) (hi := 1280) wR1 wR1_w rfl (by decide)
    (covG hpre)) hM.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 1280) rfl (by decide)
  have hk1m : Kept m.dmem st1.data.dmem := hM.base.fix.kept.trans (hm1.kept hwf)
  have hkq : ∀ q ∈ keepR, st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
  refine redCallW hred hpre hpc1 hk1m ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 992))
    ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 224)) ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)) (by decide)
    (by decide) (by decide)
    (fun o ho => tabKeep hpre hM.base.ke hM.base.frame hf1 (fun p hp => lwLim (by decide) hp) ho)
    (accKeep hpre hf1 (fun p hp => outLim (o := 992) (n := 256) (by decide) hp) hA)
    fun st2 hpc2 hsp2 hel hfQ hsv => .done _ ⟨?_, hel⟩
  exact mid_after hpre hM hpc2 hsp2 (fun q hq => (hsv.1 q (keepR_cs q hq)).trans (hkq q hq))
    ((hsv.1 .r13 rfl).trans ((hm1.regs .r13 _ h13).trans (eval_ptr rfl 992))) (hf1.trans hfQ)
    (fun p hp => hp.elim (fun h => lw2Lim (by decide) h) fun h => by unfold LW2; omega)
    (hsv.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv.2.1)

/-- **The second children's product.** -/
theorem g2W {kk : Nat} (hp : Placed code kk) (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt
  MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {k : Nat} (st : MachineState) (hM : Mid kk m k 83 st)
    (hP : ElD m 224 (p01 m k) st.data.dmem) :
    Eventually (wstep (Wt m)) (fun st' => Mid kk m k 102 st' ∧ ElD m 224 (p01 m k) st'.data.dmem ∧
      AccD m (ch2 m k) (ch3 m k) st'.data.dmem) st := by
  obtain ⟨hga, g1, g2W, g3, g4, g5⟩ := gp hpre
  have hkd := hM.base.fix.kept
  have hv := hM.vl
  have hwf := wfV hpre hv hkd (Host.addrOf (kk + 102)).toBitVec
  have hm : Match (Env.ofMachine st.data [(G m, 1280), (vB m k, 512)] (fun _ => 0) (Host.addrOf (kk + 102)).toBitVec) SG
      st.data := by
    have h0 : Match (Env.ofMachine st.data [(G m, 1280), (vB m k, 512)] (fun _ => 0) (Host.addrOf (kk + 102)).toBitVec)
        (init [1280, 512] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hM.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5) ?_
    · show st.data.regs.get64 .rbx = _ + BitVec.ofInt 64 40
      rw [Env.base_eq (b := vB m k) (n := 512) rfl, hM.rbx, show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl]
    · show st.data.regs.get64 .r14 = _ + BitVec.ofInt 64 56
      rw [Env.base_eq (b := vB m k) (n := 512) rfl, hM.r14, show BitVec.ofInt 64 56 = BitVec.ofNat 64 56 from rfl]
    · rw [Env.base_eq (b := G m) (n := 1280) rfl]; omega
  ok_split wG_ok with hkr hdi hsi hdx hsp h13 hc2 hc3 hww hrg
  refine walk_thenW hp wG hwf (by walk_ret) (allWithin_box (r := 0) (lo := 0) (hi := 1280) wG wG_w rfl (by decide)
    (covG hpre)) hM.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 1280) rfl (by decide)
  have hk1m : Kept m.dmem st1.data.dmem := hkd.trans (hm1.kept hwf)
  have hkq : ∀ q ∈ keepR, st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
  have hA := childEl hpre hv hM.base.ke hM.base.frame hkd hwf hm1 hrg (o := 736) (c := 2) (by decide) (by decide) hc2
  have hB := childEl hpre hv hM.base.ke hM.base.frame hkd hwf hm1 hrg (o := 864) (c := 3) (by decide) (by decide) hc3
  refine mulCallW hmul hpre hpc1 hk1m ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 736))
    ((hm1.regs .rdx _ hdx).trans (eval_ptr rfl 864)) ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 992))
    ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hA hB fun st2 hpc2 hsp2 hacc hfQ hsv => .done _ ⟨?_, ?_, hacc⟩
  · exact mid_after hpre hM hpc2 hsp2 (fun q hq => (hsv.1 q (keepR_cs q hq)).trans (hkq q hq))
      ((hsv.1 .r13 rfl).trans ((hm1.regs .r13 _ h13).trans (eval_ptr rfl 992))) (hf1.trans hfQ)
      (fun p hp => hp.elim (fun h => lw2Lim (by decide) h) fun h => by unfold LW2; omega)
      (hsv.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv.2.1)
  · exact elKeep hpre (hf1.trans hfQ) (o := 224) (by decide)
      (fun p hp => hp.elim (fun h => outLim (o := 224) (n := 128) (by decide) h) fun h => by omega) hP

end

end

end X86.Pilot.ProductsTask
