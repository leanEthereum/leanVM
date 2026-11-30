module

public import X86.Pilot.ConstraintsProvePoly6
import all X86.Pilot.ConstraintsProveWalksV
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the binds' head (642 to 656) and the round polynomial step (`PolyOk`)

Walk `w642`: the no-airs leaf (742) refuted by `nA > 0`; at 656 `r`'s low limb at 16, `1 + zeta_m + r` at 64 and 24
(`1`'s high limb zero), `r`'s splat at 736, the tables' cursor in R13 and `72 nA` in RBX: `C656` at table 0.
`polyOk`: 520 to 656 (`toQ`, `from537` or `from570`, `from591`, `from618`, `from634`).
-/

namespace X86.Pilot.ConstraintsProvePoly7

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveLen X86.Pilot.ConstraintsProvePolyDefs
open X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveWalksV
open X86.Pilot.ConstraintsProvePoly6
open X86.Pilot.ConstraintsProveAccum2 (xorB)
open X86.Pilot.ConstraintsProveAccum3 (env0)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.ConstraintsProvePoly5 (A634 from618)
open X86.Pilot.ConstraintsProvePoly1 (toQ)
open X86.Pilot.ConstraintsProvePoly2 (from570)
open X86.Pilot.ConstraintsProvePoly3 (from537)
open X86.Pilot.ConstraintsProvePoly4 (from591)
open X86.Pilot.ConstraintsProveMax (eqN)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **642 to 656**: the binds' head at table 0. -/
theorem from642 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat} {s : RS} {r : V}
    {st : MachineState} (h : B6 k K m tp j s r 642 (s.chi.set (mOf m j) r) st) :
    Eventually stepX (C656 k K m tp j s r 0) st := by
  have hB := h.bd
  have hR := h.rd
  obtain ⟨hwf, hm, ld⟩ := env0 hpre hB 0
  have hA := nA_pos h.lt
  have w72 : word st.data.dmem (fa m 72) = BitVec.ofNat 64 (nA m) := hR.ws (72, BitVec.ofNat 64 (nA m)) (by simp [wsS])
  have w176 : word st.data.dmem (fa m 176) = BitVec.ofNat 64 (72 * nA m) :=
    hR.ws (176, BitVec.ofNat 64 (72 * nA m)) (by simp [wsS])
  have w184 : word st.data.dmem (fa m 184) = tp := hR.ws (184, tp) (by simp [wsS])
  have hw : ∀ o v, (o, v) ∈ ws638 m tp j s r → word st.data.dmem (fa m o) = v := fun o v hv => h.ws _ hv
  ok_split w642_ok with kp bx cx dx r13 sp m48 m56 m96 m768 m776 m784 m792 ww rg
  refine walk_then hp w642 hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨_, hc1, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · have hc : CmpOp.apply .eq .W64 ((Sym.load 0 (72 + 32) 8).eval
        (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) 0)) (BitVec.ofNat 64 0) = true := hc1.1
    rw [ld 72 (by decide), w72, eqN (a := nA m) (b := 0) (reg m .rdx).isLt (by decide)] at hc
    simp only [decide_eq_true_eq] at hc
    omega
  · simp only [Stop.Ok] at hpc1
    have kp' : ∀ q ∈ [Reg64.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15], reg d1 q = reg st.data q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
    have hf : SameOutside st.data.dmem d1.dmem (Xof m lim642) := frR hm1 hwf ww (r := 0) rfl (by decide)
    have hX : ∀ q, Xof m lim642 q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
    have hk : Kept st.data.dmem d1.dmem := hm1.kept hwf
    have hsp : rspOf d1 = G m := (hm1.regs .rsp _ sp).trans ((eval_ptr rfl 32).trans (r0_32 m))
    have e1 : ∀ o, o + 8 ≤ 800 → word d1.dmem (fa m o) = (loadSym w642.S1.mem 0 (o + 32) 8).eval
        (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) 0) := fun o ho => by
      rw [← r0_add]; exact hm1.word hwf (r := 0) (sz := 832) (by rw [rg]; rfl) rfl (by omega)
    have kk : ∀ o v, (o, v) ∈ ws638 m tp j s r → missW lim642 o = true → o + 8 ≤ 800 → word d1.dmem (fa m o) = v :=
      fun o v hv hmw ho => (kw hpre hf ho hmw).trans (hw _ _ hv)
    have e3 : nOf m - j - 1 = mOf m j := by unfold mOf; omega
    refine .done _ ⟨hpc1, body_lo hpre hB hf hX hk hm1.df hsp ((kp' .rbp (by simp)).trans hB.rbp), h.lt, hA,
      tabs_len hR,
      (hm1.regs .r13 _ r13).trans ((ld 184 (by decide)).trans (w184.trans (by simp [tabA, at']))),
      (hm1.regs .rbx _ bx).trans ((ld 176 (by decide)).trans (w176.trans (by rw [Nat.sub_zero]))),
      (kp' .r15 (by simp)).trans h.r15, (hm1.regs .rcx _ cx).trans h.r12, (hm1.regs .rdx _ dx).trans h.rbx, ?_, ?_,
      ?_⟩
    · rintro ⟨o, v⟩ hp
      show word d1.dmem (fa m o) = v
      simp only [wsN, eW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc,
        Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact kk _ _ (by simp [ws638, wsN, eW]) (by decide) (by decide)
      · exact kk _ _ (by simp [ws638, wsN, eW]) (by decide) (by decide)
      · exact kk _ _ (by simp [ws638, wsN, eW]) (by decide) (by decide)
      · rw [e1 16 (by decide), m48]; exact h.rbx
      · rw [e1 64 (by decide), m96]
        show BinOp.apply .xor .W64 ((Sym.load 0 (64 + 32) 8).eval
          (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) 0)) (reg st.data .rbx) = _
        rw [xorB, ld 64 (by decide), hw 64 (FieldPowers.lo (eq0 m j)) (by simp [ws638, wsN, eW]), h.rbx]
        exact (lo_xor (eq0 m j) r).symm
      · rw [e1 24 (by decide), m56]
        show BinOp.apply .xor .W64 ((Sym.load 0 (24 + 32) 8).eval
          (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) 0)) (reg st.data .r12) = _
        rw [xorB, ld 24 (by decide), hw 24 (FieldPowers.hi (zmOf m j)) (by simp [ws638, wsN, eW]), h.r12, hi_xor,
          hi_xor, hi_one, BitVec.zero_xor, zmOf]
      · rw [e1 736 (by decide), m768, splR_ev _ (show 0 % 2 = 0 by decide)]; exact h.rbx
      · rw [e1 744 (by decide), m776, splR_od _ (show 1 % 2 = 1 by decide)]; exact h.r12
      · rw [e1 752 (by decide), m784, splR_ev _ (show 2 % 2 = 0 by decide)]; exact h.rbx
      · rw [e1 760 (by decide), m792, splR_od _ (show 3 % 2 = 1 by decide)]; exact h.r12
      all_goals exact kk _ _ (by simp [ws638, wsN, eW]) (by decide) (by decide)
    · have hR1 := inRounds_walk hpre hR (fun _ hr => pow_dvd8 hr) (by decide) hf hk hB.psSt
      have e4 : (nextOf m j s r).tabs.take 0 ++ (tabsAt m j s (nA m)).drop 0 = tabsAt m j s (nA m) := by simp
      have e5 : (fun i : Nat => if i < 0 then 2 ^ mOf m j else 2 ^ (nOf m - j)) = fun _ => 2 ^ (nOf m - j) :=
        funext fun i => by simp
      rw [e4, e5]
      exact hR1
    · show Cont _ _ _ (psAt m d1.dmem)
      rw [ps_lo hB hf hX, e3]
      exact h.cont

/-- **634 to 656.** -/
theorem from634 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat} {s : RS} {r : V}
    {st : MachineState} (h : A634 k K m tp j s r st) : Eventually stepX (C656 k K m tp j s r 0) st :=
  Eventually.bind (to638 hp hpre h) fun _ h1 => Eventually.bind (to642 hp hpre h1) fun _ h2 => from642 hp hpre h2

/-- **The round polynomial and the challenge** (520 to 656). -/
theorem polyOk {k : Nat} : PolyOk k K Kc D := by
  intro hp hc m hpre tp j s st h
  have tail : ∀ st2, A591 k K m tp j s st2 → Eventually stepX (fun st' => ∃ r, C656 k K m tp j s r 0 st') st2 :=
    fun st2 h2 => Eventually.bind (from591 hp hc hpre h2) fun st3 h3 =>
      Eventually.bind (from618 hp hc hpre h3) fun st4 h4 => by
        obtain ⟨r, h4⟩ := h4
        exact Eventually.mono (from634 hp hpre h4) fun _ h5 => ⟨r, h5⟩
  refine Eventually.bind (toQ hp hpre h) fun st1 h1 => ?_
  rcases h1 with ⟨hz, hq⟩ | ⟨hz, hq⟩
  · exact Eventually.bind (from537 hp hc hpre hz hq) tail
  · exact Eventually.bind (from570 hp hc hpre hz hq) tail

end

end

end X86.Pilot.ConstraintsProvePoly7
