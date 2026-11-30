module

public import X86.Pilot.ConstraintsProvePoly1
import all X86.Pilot.ConstraintsProveWalksP
import all X86.Pilot.ConstraintsProveWalksE
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the round polynomial, `zeta_m = 0` (570 to 591)

Walk `w570`: `p(0) = claim + u` (`p(1)` is the endpoint), `field::mul` by `1 + zeta_m` (`h`'s constant); `w580`:
stored at 88 and 120, `1 + zeta_m`'s low limb at 64, `field::mul` of the quadratic coefficient by `1 + zeta_m`.
-/

namespace X86.Pilot.ConstraintsProvePoly2

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveLen X86.Pilot.ConstraintsProvePolyDefs
open X86.Pilot.ConstraintsProveWalksP
open X86.Pilot.ConstraintsProveAccumDefs (after_mul)
open X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.ConstraintsProveAccum2 (xorB pair_lohi pair_x)
open X86.Pilot.ConstraintsProveAccum3 (xof_sub env0)
open X86.Pilot.ConstraintsProveWalksE (w580 w580_ok)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- `1 + zeta_m` from `zeta_m`'s limbs. -/
theorem eq0_pair (m : MachineData) (j : Nat) :
    pair (FieldPowers.hi (zmOf m j)) (FieldPowers.lo (zmOf m j) ^^^ BitVec.ofNat 64 1) = eq0 m j := by
  rw [← pair_lohi (eq0 m j)]
  unfold eq0
  rw [hi_xor, lo_xor, show FieldPowers.hi oneE = 0 by decide, show FieldPowers.lo oneE = BitVec.ofNat 64 1 by decide,
    BitVec.xor_comm (BitVec.ofNat 64 1)]
  congr 1
  exact BitVec.zero_xor.symm

theorem eq0_lo (m : MachineData) (j : Nat) :
    FieldPowers.lo (eq0 m j) = FieldPowers.lo (zmOf m j) ^^^ BitVec.ofNat 64 1 := by
  rw [← eq0_pair]; exact BitVec.extractLsb'_append64_lo _ _

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

def lim3 : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 96, 104), (0, 120, 128), (0, 152, 160)]

/-- **570 to 591** (`zeta_m = 0`). -/
theorem from570 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat}
    {s : RS} {st : MachineState} (hz : zmOf m j = 0) (h : Q53 k K m tp j s 570 st) :
    Eventually stepX (A591 k K m tp j s) st := by
  have hB := h.bd
  have hrg := h.regs
  simp only [List.cons.injEq, and_true] at hrg
  obtain ⟨-, r120, r140, r110, r150⟩ := hrg
  have w0 : ∀ o v, (o, v) ∈ wsN m tp ++ [(192, BitVec.ofNat 64 (mOf m j)), (680, BitVec.ofNat 64 (16 * mOf m j))] ++
      eW 16 736 (pO m j s).1.1 ++ eW 296 304 (pO m j s).1.2 ++ eW 40 32 (pO m j s).2.2 ++ eW 96 128 s.claim ++
      [(24, FieldPowers.hi (zmOf m j))] → word st.data.dmem (fa m o) = v := fun o v hv => h.ws _ hv
  have hp0 : (p01 m j s).1 = s.claim ^^^ (pO m j s).2.2 := by simp only [p01, hz, ↓reduceIte]
  have hp1 : (p01 m j s).2 = (pO m j s).1.1 := by simp only [p01, hz, ↓reduceIte]
  -- Walk `w570`: `h`'s constant's product.
  obtain ⟨hwf, hm, ld⟩ := env0 hpre hB (Host.addrOf (k + 580)).toBitVec
  ok_split w570_ok with kp1 sp1 bx1 cx1 dx1 r131 si1 di1 _ra1 ww1 _rg1
  refine walk_then hp w570 hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have kp : ∀ q ∈ [Reg64.rbp, .r11, .r12, .r14, .r15], reg d1 q = reg st.data q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
  have hf1 : SameOutside st.data.dmem d1.dmem (Xof m [(0, 24, 32)]) := frR hm1 hwf ww1 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24)
  obtain ⟨hP1, hQ1⟩ := mul_call hpre hB hf1 (fun q hq => xof_lo hpre (by decide) hq) hk1 hsp1
  have pa : pair (reg d1 .rsi) (reg d1 .rdi) = eq0 m j := by
    rw [show reg d1 .rsi = _ from hm1.regs .rsi _ si1, show reg d1 .rdi = _ from hm1.regs .rdi _ di1]
    show pair (reg st.data .r12) (reg st.data .r14) = _
    rw [r120, r140]
    exact eq0_pair m j
  have pb : pair (reg d1 .rcx) (reg d1 .rdx) = (p01 m j s).1 := by
    rw [show reg d1 .rcx = _ from hm1.regs .rcx _ cx1, show reg d1 .rdx = _ from hm1.regs .rdx _ dx1]
    show pair (BinOp.apply .xor .W64 ((Sym.load 0 (32 + 32) 8).eval _) (reg st.data .r11))
      (BinOp.apply .xor .W64 ((Sym.load 0 (40 + 32) 8).eval _) ((Sym.load 0 (96 + 32) 8).eval _)) = _
    rw [xorB, xorB, ld 32 (by decide), ld 40 (by decide), ld 96 (by decide),
      w0 32 (FieldPowers.hi (pO m j s).2.2) (by simp [eW]),
      w0 40 (FieldPowers.lo (pO m j s).2.2) (by simp [eW]), w0 96 (FieldPowers.lo s.claim) (by simp [eW]), r110,
        pair_x, hp0, BitVec.xor_comm]
  refine call_leaf hpc1 hc.mul hP1 fun st2 hpc2 hsp2 hq2 => ?_
  obtain ⟨hd2, hax2, hdx2, hsv2⟩ := hQ1 st2.data hq2
  rw [pa, pb] at hax2 hdx2
  obtain ⟨hB2, hf2, hk2⟩ := after_mul (pc := st2.pc) hpre hB (by decide) hf1 hk1 hm1.df hsp1 (kp .rbp (by simp))
    hd2 hsv2 hsp2
  have cs2 : ∀ q, calleeSaved q = true → reg st2.data q = reg d1 q := hsv2.1
  -- Walk `w580`: stored, the quadratic coefficient's product.
  obtain ⟨hwf3, hm3, ld3⟩ := env0 hpre hB2 (Host.addrOf (k + 591)).toBitVec
  ok_split w580_ok with kp3 cx3 dx3 si3 di3 sp3 r123 r143 _ra3 m96 m152 m120 ww3 rg3
  refine walk_then hp w580 hwf3 (by walk_ret) hpc2 hm3 ⟨fun ⟨d3, pc3⟩ ⟨hm3', _, hpc3⟩ => ?_, trivial⟩
  have kp3' : ∀ q ∈ [Reg64.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15], reg d3 q = reg st2.data q :=
    fun q hq => hm3'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp3 q hq))
  have hf3 : SameOutside st2.data.dmem d3.dmem (Xof m lim3) := frR hm3' hwf3 ww3 (r := 0) rfl (by decide)
  have hk3 : Kept st2.data.dmem d3.dmem := hm3'.kept hwf3
  have hsp3 : rspOf d3 = R0 m + BitVec.ofNat 64 24 := (hm3'.regs .rsp _ sp3).trans (eval_ptr rfl 24)
  obtain ⟨hP3, hQ3⟩ := mul_call hpre hB2 hf3 (fun q hq => xof_lo hpre (by decide) hq) hk3 hsp3
  have k2 : ∀ o, o + 8 ≤ 800 → missW [(0, 24, 32)] o = true →
      word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho hm => kw hpre hf2 ho hm
  have pa3 : pair (reg d3 .rsi) (reg d3 .rdi) = eq0 m j := by
    rw [show reg d3 .rsi = _ from hm3'.regs .rsi _ si3, show reg d3 .rdi = _ from hm3'.regs .rdi _ di3]
    show pair (reg st2.data .r12) (reg st2.data .r14) = _
    rw [cs2 .r12 rfl, cs2 .r14 rfl, kp .r12 (by simp), kp .r14 (by simp), r120, r140]
    exact eq0_pair m j
  have pb3 : pair (reg d3 .rcx) (reg d3 .rdx) = (pO m j s).1.2 := by
    rw [show reg d3 .rcx = _ from hm3'.regs .rcx _ cx3, show reg d3 .rdx = _ from hm3'.regs .rdx _ dx3]
    show pair ((Sym.load 0 (304 + 32) 8).eval _) ((Sym.load 0 (296 + 32) 8).eval _) = _
    rw [ld3 304 (by decide), ld3 296 (by decide), k2 304 (by decide) (by decide), k2 296 (by decide) (by decide),
      w0 304 (FieldPowers.hi (pO m j s).1.2) (by simp [eW]), w0 296 (FieldPowers.lo (pO m j s).1.2) (by simp [eW]),
        pair_lohi]
  refine call_leaf hpc3 hc.mul hP3 fun st4 hpc4 hsp4 hq4 => ?_
  obtain ⟨hd4, hax4, hdx4, hsv4⟩ := hQ3 st4.data hq4
  rw [pa3, pb3] at hax4 hdx4
  obtain ⟨hB4, hf4, hk4⟩ := after_mul (pc := st4.pc) hpre hB2 (by decide) hf3 hk3 hm3'.df hsp3
    (kp3' .rbp (by simp)) hd4 hsv4 hsp4
  have cs4 : ∀ q, calleeSaved q = true → reg st4.data q = reg d3 q := hsv4.1
  have hf04 : SameOutside st.data.dmem st4.data.dmem (Xof m lim3) := (hf2.trans hf4).mono fun q hq =>
    hq.elim (fun hx => xof_sub (l := [(0, 24, 32)]) (l' := lim3) (by decide) hx) id
  have hk04 : Kept st.data.dmem st4.data.dmem := fun q hq => hk4 q (hk2 q hq)
  have hL : ∀ q, Xof m lim3 q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
  have k4 : ∀ o, o + 8 ≤ 800 → missW lim3 o = true → word st4.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
    fun o ho hm => kw hpre hf04 ho hm
  have e3 : ∀ o, o + 8 ≤ 800 → word st4.data.dmem (fa m o) = (loadSym w580.S0.mem 0 (o + 32) 8).eval
      (Env.ofMachine st2.data [(R0 m, 832)] (fun _ => 0) (Host.addrOf (k + 591)).toBitVec) := fun o ho => by
    rw [hd4, ← r0_add]
    exact hm3'.word hwf3 (r := 0) (sz := 832) (by rw [rg3]; rfl) rfl (by omega)
  have r13v : reg st4.data .r13 = FieldPowers.lo (p01 m j s).1 := by
    rw [cs4 .r13 rfl, kp3' .r13 (by simp), cs2 .r13 rfl, show reg d1 .r13 = _ from hm1.regs .r13 _ r131]
    show BinOp.apply .xor .W64 ((Sym.load 0 (40 + 32) 8).eval _) ((Sym.load 0 (96 + 32) 8).eval _) = _
    rw [xorB, ld 40 (by decide), ld 96 (by decide), w0 40 (FieldPowers.lo (pO m j s).2.2) (by simp [eW]),
      w0 96 (FieldPowers.lo s.claim) (by simp [eW]), hp0, lo_xor,
      BitVec.xor_comm]
  have rbxv : reg st4.data .rbx = FieldPowers.hi (p01 m j s).1 := by
    rw [cs4 .rbx rfl, kp3' .rbx (by simp), cs2 .rbx rfl, show reg d1 .rbx = _ from hm1.regs .rbx _ bx1]
    show BinOp.apply .xor .W64 ((Sym.load 0 (32 + 32) 8).eval _) (reg st.data .r11) = _
    rw [xorB, ld 32 (by decide), w0 32 (FieldPowers.hi (pO m j s).2.2) (by simp [eW]), r110, hp0, hi_xor,
      BitVec.xor_comm]
  have r14v : reg st4.data .r14 = FieldPowers.lo (pO m j s).1.2 := by
    rw [cs4 .r14 rfl, show reg d3 .r14 = _ from hm3'.regs .r14 _ r143]
    show (Sym.load 0 (296 + 32) 8).eval _ = _
    rw [ld3 296 (by decide), k2 296 (by decide) (by decide), w0 296 (FieldPowers.lo (pO m j s).1.2) (by simp [eW])]
  have r12v : reg st4.data .r12 = FieldPowers.hi (pO m j s).1.2 := by
    rw [cs4 .r12 rfl, show reg d3 .r12 = _ from hm3'.regs .r12 _ r123]
    show (Sym.load 0 (304 + 32) 8).eval _ = _
    rw [ld3 304 (by decide), k2 304 (by decide) (by decide), w0 304 (FieldPowers.hi (pO m j s).1.2) (by simp [eW])]
  have r15v : reg st4.data .r15 = BitVec.ofNat 64 (mOf m j) := by
    rw [cs4 .r15 rfl, kp3' .r15 (by simp), cs2 .r15 rfl, kp .r15 (by simp), r150]
  refine .done _ ⟨hpc4, hB4, h.lt, ?_, ?_, inRounds_walk hpre h.rd (fun _ hr => pow_dvd8 hr) (by decide) hf04 hk04
    hB.psSt, ?_⟩
  · simp only [List.cons.injEq, and_true]
    exact ⟨hax4, hdx4, r13v, rbxv, r14v, r12v, r15v⟩
  · intro p hp
    simp only [wsP, wsN, eW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (((((((rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl) |
      rfl | rfl
    · exact (k4 160 (by decide) (by decide)).trans (w0 _ _ (by simp [wsN]))
    · exact (k4 624 (by decide) (by decide)).trans (w0 _ _ (by simp [wsN]))
    · exact (k4 192 (by decide) (by decide)).trans (w0 _ _ (by simp))
    · exact (k4 680 (by decide) (by decide)).trans (w0 _ _ (by simp))
    · exact (k4 296 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (k4 304 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (k4 40 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (k4 32 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (k4 96 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (k4 128 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · rw [hp1]; exact (k4 16 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · rw [hp1]; exact (k4 736 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · show word st4.data.dmem (fa m 88) = _
      rw [e3 88 (by decide), m120]; exact hax2
    · show word st4.data.dmem (fa m 120) = _
      rw [e3 120 (by decide), m152]; exact hdx2
    · show word st4.data.dmem (fa m 64) = _
      rw [e3 64 (by decide), m96, eq0_lo]
      show reg st2.data .r14 = _
      rw [cs2 .r14 rfl, kp .r14 (by simp), r140]
    · exact (k4 24 (by decide) (by decide)).trans (w0 _ _ (by simp))
  · show Cont _ _ _ (psAt m st4.data.dmem)
    rw [ps_lo hB hf04 hL]
    exact h.cont

end

end

end X86.Pilot.ConstraintsProvePoly2
