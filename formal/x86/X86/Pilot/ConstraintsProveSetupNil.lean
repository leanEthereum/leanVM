module

public import X86.Pilot.ConstraintsProveSetupEval
public import X86.Pilot.ConstraintsProveCallFree
public import X86.Pilot.ConstraintsProveWalksS
import all X86.Pilot.ConstraintsProveWalksA
import all X86.Pilot.ConstraintsProveWalksS
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`'s setup without airs: the result and the `eq` table's `free` (808 to 812)

For `nA = 0` (so `n = 0`): `w86s` wrote `chi` (empty, its block if any owned) and `evals = Vec::new()` to the slot;
walk `w808` tests the `eq` table's capacity (one entry) and frees its block (16 bytes). At 812 (`N812`): the claims
`([], [])` at the slot.
-/

namespace X86.Pilot.ConstraintsProveSetupNil

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveKit X86.Pilot.ConstraintsProveSetupEq
open X86.Pilot.ConstraintsProveSetupFe X86.Pilot.ConstraintsProveSetupW86
open X86.Pilot.ConstraintsProveSetupEval (len_of)
open X86.Pilot.ConstraintsProveInit (Apart.sub)
open X86.Pilot.ConstraintsProveWalksA X86.Pilot.ConstraintsProveWalksS X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveMax (toN)
open X86.Pilot.StackOpenDefs (at' PsBytes)

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **At 812 without airs**: the airs' count zero at 72 and 608, the claims `([], [])` at the slot, the transcript as
at the entry. -/
structure N812 (k K : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 812)
  bd : Body K m st
  w72 : word st.data.dmem (fa m 72) = 0
  w608 : word st.data.dmem (fa m 608) = 0
  out : OutAt m st.data.dmem (outP m) [] []
  ps : psAt m st.data.dmem = s0 m

/-- The slot lies apart from the stack. -/
theorem out_stk (hpre : Pre K Kc D m) : Apart (outP m) 48 (W K m) (stack + K + 8) := by
  obtain ⟨g1, g2, -⟩ := geo hpre
  exact ConstraintsProveKit.Sep.ap hpre.wSep (i := 0) (j := 1) (by decide) (by simp [wrL]) (by simp [wrL])
    (by show stack + K + 8 ≠ 0; omega)

/-- **The result and the `free`** (`w86s`'s leaf at 808 to 812, `nA = 0`). -/
theorem toN812 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc D m) {tp : BitVec 64}
    {st : MachineState} (h : C86 k K m tp st) {d0 : MachineData} {pc0 : Int64} (hm0 : Match (E86 k m st) w86s.S0 d0)
    (hpc0 : pc0 = Host.addrOf (k + 808)) (hA : nA m = 0) : Eventually stepX (N812 k K m) ⟨d0, pc0⟩ := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  obtain ⟨hwf, -⟩ := env86 hpre h
  have hB := h.bd
  have hn0 : nOf m = 0 := by unfold nOf; rw [show airsOf m = [] by simp [airsOf, hA]]; rfl
  ok_split w86s_ok0 with cs0 _kp0 sp0 o32 o24 o40 o8 o0 o16 ww0 rg0
  have hk0 : Kept st.data.dmem d0.dmem := hm0.kept hwf
  have oN : NoWrap (outP m) 48 := (hpre.wMap (outP m, 48) (by simp)).2
  have hoS := out_stk hpre
  -- The walk writes region 0 below the frame's words it keeps, and the slot.
  let lim00 : List (Nat × Nat × Nat) := [(0, 208, 224), (0, 232, 256)]
  have hf0 : SameOutside st.data.dmem d0.dmem (fun q => Xof m lim00 q ∨ InRange (outP m) 48 q) :=
    (hm0.sameOutside_within hwf ww0).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
      simp only [E86, Env.ofMachine_regions] at hbq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hbq <;> obtain ⟨rfl, rfl⟩ := hbq
      · exact .inl ⟨_, List.mem_cons_self, h1, h2⟩
      · exact .inl ⟨_, by simp [lim00], h1, h2⟩
      · refine .inr ?_
        rw [inRange_iff oN]; simp only at h1 h2; omega
  have hfw0 : ∀ o, o + 8 ≤ 800 → missW lim00 o = true → word d0.dmem (fa m o) = word st.data.dmem (fa m o) := by
    intro o ho hm
    refine word_congr fun i hi => hf0 _ ?_
    have e : (fa m o + BitVec.ofNat 64 i).toNat = (G m).toNat + o + i := by
      rw [toNat_add_ofNat _ _ (by rw [fa_nat hpre (by omega)]; omega), fa_nat hpre (by omega)]
    rintro (hx | hx)
    · exact miss_word hpre ho hm hi hx
    · unfold Apart at hoS; rw [inRange_iff oN, e] at hx; omega
  -- Walk `w808`: the `eq` table's capacity tested (one entry), its `free`.
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  let E8 := Env.ofMachine d0 [(R0 m, 832)] (fun _ => 0) (Host.addrOf (k + 812)).toBitVec
  have hwf8 : E8.WF := Env.wf_of ⟨⟨m0.of_kept hk0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp0 : d0.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := (hm0.regs .rsp _ sp0).trans (eval_ptr rfl 32)
  have hm8 : Match E8 S808 d0 := by
    have h0 : Match E8 (init [832] [(.rsp, .ptr 0 32)]) d0 :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp0.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlign (r := 0) (k := 5) ?_
    rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
  have hW8 : ∀ o, o + 8 ≤ 800 → (Sym.load 0 (o + 32) 8).eval E8 = word d0.dmem (fa m o) := fun o ho => by
    rw [show (Sym.load 0 (o + 32) 8).eval E8 = E8.load 0 (o + 32) 8 from rfl,
      load_eq (r := 0) rfl (m0.of_kept hk0) (by omega), r0_add]
  ok_split w808_ok with _sp80 _mem80 cs8 di8 sp8 _ra8 ww8 _rg8
  have hc1' : capAt st.data.dmem (fa m 472) = 1 := by rw [h.eqC, hn0]
  refine walk_then hp w808 hwf8 (by walk_ret) hpc0 hm8 ⟨fun ⟨d1, pc1⟩ ⟨_, hc1, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · have hc : CmpOp.apply .eq .W64 ((Sym.load 0 504 8).eval E8) (BitVec.ofNat 64 0) = true := hc1.1
    rw [hW8 472 (by decide), hfw0 472 (by decide) (by decide),
      show word st.data.dmem (fa m 472) = BitVec.ofNat 64 1 by
        rw [toN (word _ _)]; exact congrArg (BitVec.ofNat 64) hc1'] at hc
    exact absurd hc (by decide)
  have hk1 : Kept st.data.dmem d1.dmem := hk0.trans (hm1.kept hwf8)
  let lim0 : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 208, 224), (0, 232, 256)]
  have hf01 : SameOutside d0.dmem d1.dmem (Xof m [(0, 24, 32)]) := frR hm1 hwf8 ww8 (r := 0) rfl (by decide)
  have hf1 : SameOutside st.data.dmem d1.dmem (fun q => Xof m lim0 q ∨ InRange (outP m) 48 q) :=
    (hf0.trans hf01).mono fun q hq => by
      rcases hq with (⟨p, hp, a, b⟩ | hq) | ⟨p, hp, a, b⟩
      · refine .inl ⟨p, ?_, a, b⟩
        simp only [lim00, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp [lim0]
      · exact .inr hq
      · refine .inl ⟨p, ?_, a, b⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp; simp [lim0]
  have hcs1 : ∀ q, calleeSaved q = true → d1.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    (hm1.calleeSaved cs8 q hq).trans (hm0.calleeSaved cs0 q hq)
  have hdf1 : d1.df = st.data.df := hm1.df.trans hm0.df
  have hL : ∀ q, Xof m lim0 q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
  have hlv1 : ∀ q, live d1.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx => hx.elim
    (fun hx => lo_reg hpre (hL _ hx) i hi rfl) fun hx => by
      have bnw := AllocModel.base_nw
      unfold NoWrap at bnw
      by_cases hs0 : size = 0
      · omega
      · have hA' : Apart (outP m) 48 base size :=
          ConstraintsProveKit.Sep.ap hpre.wSep (i := 0) (j := 3) (by decide) (by simp [wrL]) (by simp [wrL]) hs0
        unfold Apart at hA'
        rw [inRange_iff oN, toNat_add_ofNat _ _ (by omega)] at hx
        omega
  have hko1 : KeptOut m.dmem d1.dmem (PsBlocks m) := hB.ko.trans hk1
  have hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp8).trans (eval_ptr rfl 24)
  have hsp1N : (rspOf d1).toNat = (G m).toNat - 8 := by rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
  have hdL := hpre.dLo
  -- The `eq` table's block: one entry.
  have hc1 : capAt st.data.dmem (fa m 472) = 1 := by rw [h.eqC, hn0]
  have hblk : blkR st.data.dmem (fa m 472) 16 = (ptrAt st.data.dmem (fa m 472), 16) := by
    unfold blkR blkAt; rw [hc1]; rfl
  have hrE : (ptrAt st.data.dmem (fa m 472), 16) ∈ blks m st.data.dmem tp := by rw [← hblk]; simp [blks]
  have hCm : blkR st.data.dmem (fa m 584) 16 ∈ blks m st.data.dmem tp := by simp [blks]
  have hown1 := h.eqV.1.own (by rw [hc1]; decide)
  rw [hc1] at hown1
  have hrdi : reg d1 .rdi = ptrAt st.data.dmem (fa m 472) := by
    rw [show reg d1 .rdi = _ from hm1.regs .rdi _ di8, hW8 480 (by decide), hfw0 480 (by decide) (by decide)]
    unfold ptrAt; rw [fa_add]
  have hlive : live d1.dmem (ptrAt st.data.dmem (fa m 472)) = some 16 := (hlv1 _).trans (h.hp.live _ hrE (by simp))
  have hWn : (Alloc.win d1).toNat = (G m).toNat - 8 - stack := by
    unfold Alloc.win; rw [toNat_below (by omega), hsp1N]
  obtain ⟨wM, wN, wG, -⟩ := ConstraintsProveSetupPre.win hpre hko1 (b := Alloc.win d1) (n := stack + 8)
    (by omega) (by omega)
  have hpS : Apart (ptrAt st.data.dmem (fa m 472)) 16 (W K m) (stack + K + 8) :=
    blk_wr h.hp hrE (w := Stack K m) (by simp [wrL]) (by simp) (by show stack + K + 8 ≠ 0; omega)
  have hFP : FreePre d1 := by
    refine ⟨⟨by omega, wM, wN, wG, hdf1.trans (hB.df.trans hpre.df)⟩, .inr ⟨16, ?_⟩⟩
    rw [hrdi]
    refine ⟨hlive, (h.hp.map _ hrE).1.of_kept hk1, (h.hp.map _ hrE).2, by simpa using hown1.2.2.2.2.1, ?_⟩
    exact Apart.sub hpS (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)
  refine call_leaf (env := E8) hpc1 hc.fr hFP fun st2 hpc2 hsp2 hq => ?_
  have wN' : (Alloc.win d1).toNat + (stack + 8) ≤ 2 ^ 64 := wN
  have hpn : NoWrap (ptrAt st.data.dmem (fa m 472)) 16 := (h.hp.map _ hrE).2
  have hq2 := hq.2 16 (by rw [hrdi]; exact hlive) (by rw [hrdi]; exact hown1.1)
  rw [hrdi] at hq2
  obtain ⟨-, -, hlvo, hAF, hSO⟩ := hq2
  -- What the step writes.
  have hf := hf1.trans hAF
  have bnw := AllocModel.base_nw
  unfold NoWrap at bnw
  have hX : ∀ q, ((Xof m lim0 q ∨ InRange (outP m) 48 q) ∨ (InRange (ptrAt st.data.dmem (fa m 472)) 16 q ∨
      InRange base size q ∨ InRange (Alloc.win d1) stack q)) →
      CallX K m st.data.dmem q ∨ InRange (ptrAt st.data.dmem (fa m 472)) 16 q ∨ InRange (outP m) 48 q := by
    rintro q ((hq | hq) | hq | hq | hq)
    · exact .inl (.inl (hL q hq))
    · exact .inr (.inr hq)
    · exact .inr (.inl hq)
    · exact .inl (.inr (.inl hq))
    · rw [inRange_iff (by omega_only [wN']), hWn] at hq
      exact .inl (.inl ⟨by omega, by omega⟩)
  have hk : KeptOut st.data.dmem st2.data.dmem (InRange (ptrAt st.data.dmem (fa m 472)) 16) :=
    fun q hn hq => hSO.2.1 q hn (hk1 q hq)
  have hlv : ∀ q, q ≠ ptrAt st.data.dmem (fa m 472) → live st2.data.dmem q = live st.data.dmem q :=
    fun q hq => (hlvo q hq).trans (hlv1 q)
  have hsp : rspOf st2.data = G m := by rw [hsp2, hsp1, BitVec.add_assoc]; exact r0_32 m
  have hbp : reg st2.data .rbp = SA m + 40#64 :=
    (hSO.1 .rbp rfl).trans ((hcs1 .rbp rfl).trans hB.rbp)
  have hbd : Body K m st2 := body_free hpre hB h.hp (r := (ptrAt st.data.dmem (fa m 472), 16)) hrE (by simp)
    hf hX hk hlv (hSO.2.2.trans hdf1) hsp hbp
  -- A byte the step keeps: off the written ranges.
  have hnX : ∀ q, (st.data.dmem.get? q).isSome → ¬InRange base size q → ¬Lo K m q →
      ¬InRange (ptrAt st.data.dmem (fa m 472)) 16 q → ¬InRange (outP m) 48 q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q a b c e o => hf q fun hx =>
    (hX q hx).elim (callX_not (fun _ h => h) a b c) fun h => h.elim e o
  -- The frame's words the step misses.
  have hfw : ∀ o, o + 8 ≤ 800 → missW lim0 o = true → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := by
    intro o ho hm
    refine word_congr fun i hi => hf _ ?_
    have hb := stk_byte hpre hB (q := fa m o + BitVec.ofNat 64 i) (by
      rw [toNat_add_ofNat _ _ (by rw [fa_nat hpre (by omega)]; omega), fa_nat hpre (by omega)]; omega)
    have e : (fa m o + BitVec.ofNat 64 i).toNat = (G m).toNat + o + i := by
      rw [toNat_add_ofNat _ _ (by rw [fa_nat hpre (by omega)]; omega), fa_nat hpre (by omega)]
    rintro ((hx | hx) | hx | hx | hx)
    · exact miss_word hpre ho hm hi hx
    · unfold Apart at hoS; rw [inRange_iff oN, e] at hx; omega
    · unfold Apart at hpS
      rw [inRange_iff hpn, e] at hx; unfold NoWrap at hpn; omega
    · exact hb.2 hx
    · rw [inRange_iff (by omega_only [wN']), hWn, e] at hx; omega
  -- The slot's words the walk wrote, kept by the `free`.
  have hpO : Apart (ptrAt st.data.dmem (fa m 472)) 16 (outP m) 48 :=
    blk_wr h.hp hrE (w := (outP m, 48)) (by simp [wrL]) (by simp) (by simp)
  have hfo : ∀ o, o + 8 ≤ 48 → word st2.data.dmem (outP m + BitVec.ofNat 64 o) =
      (loadSym w86s.S0.mem 1 o 8).eval (E86 k m st) := by
    intro o ho
    rw [← hm0.word hwf (r := 1) (sz := 48) (by rw [rg0]; rfl) rfl ho]
    have oN' := oN
    unfold NoWrap at oN'
    have e : ∀ i, i < 8 → (outP m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (outP m).toNat + o + i :=
      fun i hi => by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    refine (word_congr fun i hi => hAF _ ?_).trans (word_congr fun i hi => hf01 _ ?_)
    · rintro (hx | hx | hx)
      · unfold Apart at hpO; rw [inRange_iff hpn, e i hi] at hx; unfold NoWrap at hpn; omega
      · by_cases hs0 : size = 0
        · unfold InRange at hx; omega
        · have hA' : Apart (outP m) 48 base size :=
            ConstraintsProveKit.Sep.ap hpre.wSep (i := 0) (j := 3) (by decide) (by simp [wrL]) (by simp [wrL]) hs0
          unfold Apart at hA'; rw [inRange_iff bnw, e i hi] at hx; omega
      · unfold Apart at hoS; rw [inRange_iff (by omega_only [wN']), hWn, e i hi] at hx; omega
    · rintro ⟨p, hp, a, b⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      unfold Apart at hoS
      rw [e i hi] at a b
      simp only at a b
      omega
  have h584 : word st2.data.dmem (outP m) = word st.data.dmem (fa m 584) := by
    have := hfo 0 (by decide); rw [add_ofNat_zero, o0] at this
    exact this.trans (load86 hpre hB (o := 584) (by decide))
  have h592 : word st2.data.dmem (outP m + BitVec.ofNat 64 8) = word st.data.dmem (fa m 592) := by
    rw [hfo 8 (by decide), o8]; exact load86 hpre hB (o := 592) (by decide)
  have h600 : word st2.data.dmem (outP m + BitVec.ofNat 64 16) = word st.data.dmem (fa m 600) := by
    rw [hfo 16 (by decide), o16]; exact load86 hpre hB (o := 600) (by decide)
  have e24 : ∀ o, at' (outP m) 24 + BitVec.ofNat 64 o = outP m + BitVec.ofNat 64 (24 + o) := fun o => by
    simp only [at', BitVec.add_assoc, BitVec.ofNat_add]
  have h24 : word st2.data.dmem (at' (outP m) 24) = 0 := by
    have := hfo 24 (by decide); rw [o24] at this; exact this
  have h40 : word st2.data.dmem (at' (outP m) 24 + BitVec.ofNat 64 16) = 0 := by
    rw [e24]; have := hfo 40 (by decide); rw [o40] at this; exact this
  have hlenC := len_of h.chiV.2
  rw [List.length_replicate, hn0] at hlenC
  have hcapE : capAt st2.data.dmem (outP m) = capAt st.data.dmem (fa m 584) := by unfold capAt; rw [h584]
  have hptrE : ptrAt st2.data.dmem (outP m) = ptrAt st.data.dmem (fa m 584) := by
    unfold ptrAt; rw [h592, fa_add]
  have hlenE : lenAt st2.data.dmem (outP m) = 0 := by
    unfold lenAt at hlenC ⊢; rw [h600]; rwa [fa_add] at hlenC
  have hblkE : blkAt st2.data.dmem (outP m) 16 = blkAt st.data.dmem (fa m 584) 16 := by unfold blkAt; rw [hcapE]
  -- `chi`'s block: apart from the `eq` table's, kept.
  have hchi : capAt st.data.dmem (fa m 584) ≠ 0 →
      live st2.data.dmem (ptrAt st.data.dmem (fa m 584)) = some (capAt st.data.dmem (fa m 584) * 16) ∧
      Mapped st2.data.dmem (ptrAt st.data.dmem (fa m 584)) (capAt st.data.dmem (fa m 584) * 16) ∧
      Apart (ptrAt st.data.dmem (fa m 584)) (capAt st.data.dmem (fa m 584) * 16) (outP m) 24 := by
    intro hc0
    obtain ⟨_, hl, hM, hN, -, -⟩ := h.chiV.1.own hc0
    have hb : blkR st.data.dmem (fa m 584) 16 =
        (ptrAt st.data.dmem (fa m 584), capAt st.data.dmem (fa m 584) * 16) := by
      unfold blkR blkAt; simp only [hc0, ↓reduceIte]
    have hCm' : (ptrAt st.data.dmem (fa m 584), capAt st.data.dmem (fa m 584) * 16) ∈ blks m st.data.dmem tp := by
      rw [← hb]; exact hCm
    have hs := h.hp.sep
    unfold blks ADCallees.Sep at hs
    simp only [List.cons_append, List.pairwise_cons] at hs
    have hAp0 := hs.2.1 _ List.mem_cons_self
    rw [hblk, hb] at hAp0
    have hAp : Apart (ptrAt st.data.dmem (fa m 472)) 16 (ptrAt st.data.dmem (fa m 584))
        (capAt st.data.dmem (fa m 584) * 16) := hAp0 (by simp) (by simp; omega)
    have hne : ptrAt st.data.dmem (fa m 584) ≠ ptrAt st.data.dmem (fa m 472) := fun he => by
      unfold Apart at hAp; rw [he] at hAp; omega
    unfold NoWrap at hN
    refine ⟨(hlv _ hne).trans hl, fun i hi => hSO.2.1 _ (fun hin => ?_) (hk1 _ (hM i hi)), ?_⟩
    · unfold Apart at hAp
      rw [inRange_iff hpn, toNat_add_ofNat _ _ (by omega)] at hin
      unfold NoWrap at hpn
      omega
    · have := blk_wr h.hp hCm' (w := (outP m, 48)) (by simp [wrL]) (by simp; omega) (by simp)
      exact Apart.sub this (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by simp only; omega)
  have hps : ∀ q, PsBytes st.data.dmem (psP m) q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hnX q (hB.psD q hq).1 (hB.psD q hq).2 (hB.psSt q hq) (h.hp.ps _ hrE q hq) (hB.psO q hq)
  refine .done _ ⟨hpc2, hbd, ?_, ?_, ⟨⟨by rw [hlenE]; omega, by rw [hcapE]; exact h.chiV.1.capOk, fun hc0 => ?_⟩,
    by unfold vecV elV; rw [hlenE]; rfl, ⟨?_, ?_, fun hc0 => ?_⟩, ?_, fun v hv => ?_⟩,
    (X86.Pilot.StackOpenPs.psOf_congr hps).trans h.ps⟩
  · rw [hfw 72 (by decide) (by decide)]
    exact (h.ws (72, BitVec.ofNat 64 (nA m)) (by simp [wsE])).trans (by rw [hA]; rfl)
  · rw [hfw 608 (by decide) (by decide)]
    exact (h.ws (608, BitVec.ofNat 64 (nA m)) (by simp [wsE])).trans (by rw [hA]; rfl)
  · rw [hcapE] at hc0 ⊢
    rw [hptrE]
    obtain ⟨hnz, -, -, hN, hG, -⟩ := h.chiV.1.own hc0
    obtain ⟨hl, hM, hAo⟩ := hchi hc0
    exact ⟨hnz, hl, hM, hN, hG, hAo⟩
  · have : lenAt st2.data.dmem (at' (outP m) 24) = 0 := by unfold lenAt; rw [h40]; rfl
    have hc : capAt st2.data.dmem (at' (outP m) 24) = 0 := by unfold capAt; rw [h24]; rfl
    omega
  · have hc : capAt st2.data.dmem (at' (outP m) 24) = 0 := by unfold capAt; rw [h24]; rfl
    rw [hc]; decide
  · exact absurd (by unfold capAt; rw [h24]; rfl) hc0
  · have : lenAt st2.data.dmem (at' (outP m) 24) = 0 := by unfold lenAt; rw [h40]; rfl
    unfold vecV elV; rw [this]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · rw [hblkE, hptrE]
      refine ⟨fun i hi => h.hp.new _ hCm i hi, fun hb0 => ?_⟩
      have hc0 : capAt st.data.dmem (fa m 584) ≠ 0 := by intro h0; unfold blkAt at hb0; simp [h0] at hb0
      unfold blkAt; simp only [hc0, ↓reduceIte]
      exact (hchi hc0).1
    · have hb : blkAt st2.data.dmem (at' (outP m) 24) 16 = 0 := by
        unfold blkAt capAt; rw [h24]; rfl
      rw [hb]
      exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun h => absurd rfl h⟩

end

end

end X86.Pilot.ConstraintsProveSetupNil
