module

public import X86.Pilot.ConstraintsProvePoly2
import all X86.Pilot.ConstraintsProveWalksP
import all X86.Pilot.ConstraintsProveWalksE
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the round polynomial, `zeta_m ≠ 0` (537 to 591)

Walk `w537`: `field::mul` of the endpoint `p(0)` by `1 + zeta_m` (`h`'s constant); `w545`: stored at 88 and 120,
`claim + u + h_0` formed, `F128::inv` of `zeta_m`; `w558`: `field::mul` by the inverse (`p(1)`); `w564`: `p(1)` at 16
and 736, `1 + zeta_m`'s low limb at 64, `field::mul` of the quadratic coefficient by `1 + zeta_m`.
-/

namespace X86.Pilot.ConstraintsProvePoly3

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveLen X86.Pilot.ConstraintsProvePolyDefs
open X86.Pilot.ConstraintsProveWalksP
open X86.Pilot.ConstraintsProvePoly2 (eq0_pair eq0_lo)
open X86.Pilot.ConstraintsProveAccumDefs (after_mul)
open X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.ConstraintsProveAccum2 (xorB pair_lohi pair_x)
open X86.Pilot.ConstraintsProveAccum3 (xof_sub env0)
open X86.Pilot.ConstraintsProveWalksE (w545 w545_ok w558 w558_ok w564 w564_ok)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

def limA : List (Nat × Nat × Nat) :=
  [(0, 24, 32), (0, 48, 56), (0, 120, 128), (0, 152, 160), (0, 96, 104), (0, 768, 776)]

/-- A run's writes: a walk's (`lim`) and a callee's below the frame. -/
def XL (K : Nat) (m : MachineData) (lim : List (Nat × Nat × Nat)) (q : BitVec 64) : Prop := Xof m lim q ∨ Bel K m q

omit [XHost] in
theorem xl_mono {l l' : List (Nat × Nat × Nat)} (h : ∀ p ∈ l, p ∈ l') {q : BitVec 64}
    (hq : XL K m l q) : XL K m l' q :=
  hq.elim (fun hx => .inl (xof_sub h hx)) .inr

theorem xl_lo (hpre : Pre K Kc D m) {lim : List (Nat × Nat × Nat)} (hav : avoidP lim = true) {q : BitVec 64}
    (h : XL K m lim q) : Lo K m q ∧ ¬InP m q := by
  rcases h with h | ⟨a, b⟩
  · exact lo_avoid hpre hav h
  · obtain ⟨g1, g2, g3, gw, gs, gg, -⟩ := geo hpre
    refine ⟨⟨a, by omega⟩, fun ⟨r, _, c, _⟩ => by omega⟩

/-- A frame word missed by a walk's writes, kept through them and a callee's below the frame. -/
theorem kwL (hpre : Pre K Kc D m) {lim : List (Nat × Nat × Nat)} {d d' : DataMem} (hf : SameOutside d d' (XL K m lim))
    {o : Nat} (ho : o + 8 ≤ 800) (hm : missW lim o = true) : word d' (fa m o) = word d (fa m o) := by
  obtain ⟨g1, g2, g3, gw, gs, gg, -⟩ := geo hpre
  refine word_congr fun i hi => hf _ fun hx => ?_
  rcases hx with hx | ⟨-, b⟩
  · exact miss_word hpre ho hm hi hx
  · rw [toNat_add_ofNat _ _ (by rw [fa_nat hpre (by omega)]; omega), fa_nat hpre (by omega)] at b
    omega

def limB : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 48, 56), (0, 96, 104), (0, 768, 776)]

/-- **537 to 591** (`zeta_m ≠ 0`). -/
theorem from537 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat}
    {s : RS} {st : MachineState} (hz : zmOf m j ≠ 0) (h : Q53 k K m tp j s 537 st) :
    Eventually stepX (A591 k K m tp j s) st := by
  have hB := h.bd
  have hrg := h.regs
  simp only [List.cons.injEq, and_true] at hrg
  obtain ⟨bx0, r120, r140, r110, -⟩ := hrg
  have w0 : ∀ o v, (o, v) ∈ wsN m tp ++ [(192, BitVec.ofNat 64 (mOf m j)), (680, BitVec.ofNat 64 (16 * mOf m j))] ++
      eW 16 736 (pO m j s).1.1 ++ eW 296 304 (pO m j s).1.2 ++ eW 40 32 (pO m j s).2.2 ++ eW 96 128 s.claim ++
      [(24, FieldPowers.hi (zmOf m j))] → word st.data.dmem (fa m o) = v := fun o v hv => h.ws _ hv
  have hp0 : (p01 m j s).1 = (pO m j s).1.1 := by simp only [p01, hz, ↓reduceIte]
  have hp1 : (p01 m j s).2 = mulE (s.claim ^^^ (pO m j s).2.2 ^^^ mulE (eq0 m j) (pO m j s).1.1)
      (invE (zmOf m j)) := by simp only [p01, hz, ↓reduceIte]
  -- Walk `w537`: `h`'s constant's product.
  obtain ⟨hwf, hm, ld⟩ := env0 hpre hB (Host.addrOf (k + 545)).toBitVec
  ok_split w537_ok with kp1 sp1 cx1 dx1 si1 di1 r121 r151 _ra1 _m48 ww1 rg1
  refine walk_then hp w537 hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have kp : ∀ q ∈ [Reg64.rbx, .rbp, .r11, .r13, .r14], reg d1 q = reg st.data q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
  have hf1 : SameOutside st.data.dmem d1.dmem (Xof m [(0, 24, 32), (0, 48, 56)]) :=
    frR hm1 hwf ww1 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24)
  obtain ⟨hP1, hQ1⟩ := mul_call hpre hB hf1 (fun q hq => xof_lo hpre (by decide) hq) hk1 hsp1
  have pa : pair (reg d1 .rsi) (reg d1 .rdi) = eq0 m j := by
    rw [show reg d1 .rsi = _ from hm1.regs .rsi _ si1, show reg d1 .rdi = _ from hm1.regs .rdi _ di1]
    show pair (reg st.data .r12) (reg st.data .r14) = _
    rw [r120, r140]
    exact eq0_pair m j
  have pb : pair (reg d1 .rcx) (reg d1 .rdx) = (pO m j s).1.1 := by
    rw [show reg d1 .rcx = _ from hm1.regs .rcx _ cx1, show reg d1 .rdx = _ from hm1.regs .rdx _ dx1]
    show pair ((Sym.load 0 (736 + 32) 8).eval _) ((Sym.load 0 (16 + 32) 8).eval _) = _
    rw [ld 736 (by decide), ld 16 (by decide), w0 736 (FieldPowers.hi (pO m j s).1.1) (by simp [eW]),
      w0 16 (FieldPowers.lo (pO m j s).1.1) (by simp [eW]), pair_lohi]
  have e12 : reg d1 .r12 = FieldPowers.hi (pO m j s).1.1 := by
    rw [show reg d1 .r12 = _ from hm1.regs .r12 _ r121]
    show (Sym.load 0 (736 + 32) 8).eval _ = _
    rw [ld 736 (by decide), w0 736 (FieldPowers.hi (pO m j s).1.1) (by simp [eW])]
  have e15 : reg d1 .r15 = FieldPowers.hi s.claim := by
    rw [show reg d1 .r15 = _ from hm1.regs .r15 _ r151]; exact r110
  refine call_leaf hpc1 hc.mul hP1 fun st2 hpc2 hsp2 hq2 => ?_
  obtain ⟨hd2, hax2, hdx2, hsv2⟩ := hQ1 st2.data hq2
  rw [pa, pb] at hax2 hdx2
  obtain ⟨hB2, hf2, hk2⟩ := after_mul (pc := st2.pc) hpre hB (by decide) hf1 hk1 hm1.df hsp1 (kp .rbp (by simp))
    hd2 hsv2 hsp2
  have cs2 : ∀ q, calleeSaved q = true → reg st2.data q = reg d1 q := hsv2.1
  have k2 : ∀ o, o + 8 ≤ 800 → missW [(0, 24, 32), (0, 48, 56)] o = true →
      word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho hm => kw hpre hf2 ho hm
  have w16 : word st2.data.dmem (fa m 16) = FieldPowers.lo (pO m j s).1.1 := by
    rw [hd2, ← r0_add, hm1.word hwf (r := 0) (sz := 832) (o := 16 + 32) (by rw [rg1]; rfl) rfl (by decide), _m48]
    exact (ld 16 (by decide)).trans (w0 16 (FieldPowers.lo (pO m j s).1.1) (by simp [eW]))
  -- Walk `w545`: stored, `claim + u + h_0`, `F128::inv` of `zeta_m`.
  obtain ⟨hwf3, hm3, ld3⟩ := env0 hpre hB2 (Host.addrOf (k + 558)).toBitVec
  ok_split w545_ok with kp3 ax3 cx3 si3 di3 sp3 r133 r153 _ra3 m152 m120 ww3 rg3
  refine walk_then hp w545 hwf3 (by walk_ret) hpc2 hm3 ⟨fun ⟨d3, pc3⟩ ⟨hm3', _, hpc3⟩ => ?_, trivial⟩
  have kp3' : ∀ q ∈ [Reg64.rbx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14], reg d3 q = reg st2.data q :=
    fun q hq => hm3'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp3 q hq))
  have hf3 : SameOutside st2.data.dmem d3.dmem (Xof m [(0, 24, 32), (0, 120, 128), (0, 152, 160)]) :=
    frR hm3' hwf3 ww3 (r := 0) rfl (by decide)
  have hk3 : Kept st2.data.dmem d3.dmem := hm3'.kept hwf3
  have hsp3 : rspOf d3 = R0 m + BitVec.ofNat 64 24 := (hm3'.regs .rsp _ sp3).trans (eval_ptr rfl 24)
  obtain ⟨hP3, hQ3⟩ := inv_call hpre hB2 hf3 (fun q hq => xof_lo hpre (by decide) hq) hk3 hsp3
  have pz : pair (reg d3 .rsi) (reg d3 .rdi) = zmOf m j := by
    rw [show reg d3 .rsi = _ from hm3'.regs .rsi _ si3, show reg d3 .rdi = _ from hm3'.regs .rdi _ di3]
    show pair ((Sym.load 0 (24 + 32) 8).eval _) (reg st2.data .rbx) = _
    rw [ld3 24 (by decide), k2 24 (by decide) (by decide), w0 24 (FieldPowers.hi (zmOf m j)) (by simp), cs2 .rbx rfl,
      kp .rbx (by simp), bx0,
      pair_lohi]
  have e13 : reg d3 .r13 = FieldPowers.lo (s.claim ^^^ (pO m j s).2.2 ^^^ mulE (eq0 m j) (pO m j s).1.1) := by
    rw [show reg d3 .r13 = _ from hm3'.regs .r13 _ r133]
    show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 ((Sym.load 0 (96 + 32) 8).eval _)
      ((Sym.load 0 (40 + 32) 8).eval _)) (reg st2.data .rax) = _
    rw [xorB, xorB, ld3 96 (by decide), ld3 40 (by decide), k2 96 (by decide) (by decide),
      k2 40 (by decide) (by decide), w0 96 (FieldPowers.lo s.claim) (by simp [eW]),
        w0 40 (FieldPowers.lo (pO m j s).2.2) (by simp [eW]), hax2, lo_xor, lo_xor]
  have e15' : reg d3 .r15 = FieldPowers.hi (s.claim ^^^ (pO m j s).2.2 ^^^ mulE (eq0 m j) (pO m j s).1.1) := by
    rw [show reg d3 .r15 = _ from hm3'.regs .r15 _ r153]
    show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (reg st2.data .r15) ((Sym.load 0 (32 + 32) 8).eval _))
      (reg st2.data .rdx) = _
    rw [xorB, xorB, ld3 32 (by decide), k2 32 (by decide) (by decide),
      w0 32 (FieldPowers.hi (pO m j s).2.2) (by simp [eW]), hdx2, cs2 .r15 rfl,
      e15, hi_xor, hi_xor]
  refine call_leaf hpc3 hc.inv hP3 fun st4 hpc4 hsp4 hq4 => ?_
  obtain ⟨hf4, hiv, hsv4⟩ := hQ3 st4.data hq4
  rw [pz] at hiv
  have cs4 : ∀ q, calleeSaved q = true → reg st4.data q = reg d3 q := hsv4.1
  have hk4 : Kept d3.dmem st4.data.dmem := hsv4.2.1
  have hf04 : SameOutside st2.data.dmem st4.data.dmem
      (fun q => Xof m [(0, 24, 32), (0, 120, 128), (0, 152, 160)] q ∨ Bel K m q) := hf3.trans hf4
  have hsp4' : rspOf st4.data = G m := by rw [hsp4, hsp3, BitVec.add_assoc]; exact r0_32 m
  have hB4 : Body K m st4 := body_lo hpre hB2 hf04 (fun q hq => hq.elim (fun hx => xof_lo hpre (by decide) hx)
      fun ⟨a, b⟩ => by obtain ⟨g1, g2, g3, gw, gs, gg, -⟩ := geo hpre; exact ⟨a, by omega⟩)
    (fun q hq => hk4 q (hk3 q hq)) (hsv4.2.2.trans hm3'.df) hsp4'
    (((cs4 .rbp rfl).trans (kp3' .rbp (by simp))).trans hB2.rbp)
  -- Walk `w558`: `p(1)`'s product.
  obtain ⟨hwf5, hm5, ld5⟩ := env0 hpre hB4 (Host.addrOf (k + 564)).toBitVec
  ok_split w558_ok with kp5 cx5 dx5 si5 di5 sp5 r155 _ra5 ww5 _rg5
  refine walk_then hp w558 hwf5 (by walk_ret) hpc4 hm5 ⟨fun ⟨d5, pc5⟩ ⟨hm5', _, hpc5⟩ => ?_, trivial⟩
  have kp5' : ∀ q ∈ [Reg64.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14], reg d5 q = reg st4.data q :=
    fun q hq => hm5'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp5 q hq))
  have hf5 : SameOutside st4.data.dmem d5.dmem (Xof m [(0, 24, 32)]) := frR hm5' hwf5 ww5 (r := 0) rfl (by decide)
  have hk5 : Kept st4.data.dmem d5.dmem := hm5'.kept hwf5
  have hsp5 : rspOf d5 = R0 m + BitVec.ofNat 64 24 := (hm5'.regs .rsp _ sp5).trans (eval_ptr rfl 24)
  obtain ⟨hP5, hQ5⟩ := mul_call hpre hB4 hf5 (fun q hq => xof_lo hpre (by decide) hq) hk5 hsp5
  have pa5 : pair (reg d5 .rsi) (reg d5 .rdi) = s.claim ^^^ (pO m j s).2.2 ^^^ mulE (eq0 m j) (pO m j s).1.1 := by
    rw [show reg d5 .rsi = _ from hm5'.regs .rsi _ si5, show reg d5 .rdi = _ from hm5'.regs .rdi _ di5]
    show pair (reg st4.data .r15) (reg st4.data .r13) = _
    rw [cs4 .r15 rfl, cs4 .r13 rfl, e15', e13, pair_lohi]
  have pb5 : pair (reg d5 .rcx) (reg d5 .rdx) = invE (zmOf m j) := by
    rw [show reg d5 .rcx = _ from hm5'.regs .rcx _ cx5, show reg d5 .rdx = _ from hm5'.regs .rdx _ dx5]
    exact hiv
  have hfA4 : SameOutside st.data.dmem st4.data.dmem (XL K m limA) := (hf2.trans hf04).mono fun q hq =>
    hq.elim (fun hx => .inl (xof_sub (l := [(0, 24, 32), (0, 48, 56)]) (l' := limA) (by decide) hx))
      fun hx => xl_mono (l := [(0, 24, 32), (0, 120, 128), (0, 152, 160)]) (l' := limA) (by decide) hx
  have kA4 : ∀ o, o + 8 ≤ 800 → missW limA o = true → word st4.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
    fun o ho hm => kwL hpre hfA4 ho hm
  refine call_leaf hpc5 hc.mul hP5 fun st6 hpc6 hsp6 hq6 => ?_
  obtain ⟨hd6, hax6, hdx6, hsv6⟩ := hQ5 st6.data hq6
  rw [pa5, pb5, ← hp1] at hax6 hdx6
  obtain ⟨hB6, hf6, hk6⟩ := after_mul (pc := st6.pc) hpre hB4 (by decide) hf5 hk5 hm5'.df hsp5
    (kp5' .rbp (by simp)) hd6 hsv6 hsp6
  have cs6 : ∀ q, calleeSaved q = true → reg st6.data q = reg d5 q := hsv6.1
  have hfA6 : SameOutside st.data.dmem st6.data.dmem (XL K m limA) := (hfA4.trans hf6).mono fun q hq =>
    hq.elim id fun hx => .inl (xof_sub (l := [(0, 24, 32)]) (l' := limA) (by decide) hx)
  have kA6 : ∀ o, o + 8 ≤ 800 → missW limA o = true → word st6.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
    fun o ho hm => kwL hpre hfA6 ho hm
  -- Walk `w564`: `p(1)` stored, the quadratic coefficient's product.
  obtain ⟨hwf7, hm7, ld7⟩ := env0 hpre hB6 (Host.addrOf (k + 591)).toBitVec
  ok_split w564_ok with kp7 bx7 cx7 dx7 si7 di7 sp7 r127 r137 r147 _ra7 m96 m48 m768 ww7 rg7
  refine walk_then hp w564 hwf7 (by walk_ret) hpc6 hm7 ⟨fun ⟨d7, pc7⟩ ⟨hm7', _, hpc7⟩ => ?_, trivial⟩
  have kp7' : ∀ q ∈ [Reg64.rax, .rbp, .r8, .r9, .r10, .r11, .r15], reg d7 q = reg st6.data q :=
    fun q hq => hm7'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp7 q hq))
  have hf7 : SameOutside st6.data.dmem d7.dmem (Xof m [(0, 24, 32), (0, 48, 56), (0, 96, 104), (0, 768, 776)]) :=
    frR hm7' hwf7 ww7 (r := 0) rfl (by decide)
  have hk7 : Kept st6.data.dmem d7.dmem := hm7'.kept hwf7
  have hsp7 : rspOf d7 = R0 m + BitVec.ofNat 64 24 := (hm7'.regs .rsp _ sp7).trans (eval_ptr rfl 24)
  obtain ⟨hP7, hQ7⟩ := mul_call hpre hB6 hf7 (fun q hq => xof_lo hpre (by decide) hq) hk7 hsp7
  have r14e : reg st6.data .r14 = FieldPowers.lo (zmOf m j) ^^^ BitVec.ofNat 64 1 := by
    rw [cs6 .r14 rfl, kp5' .r14 (by simp), cs4 .r14 rfl, kp3' .r14 (by simp), cs2 .r14 rfl, kp .r14 (by simp), r140]
  have pa7 : pair (reg d7 .rsi) (reg d7 .rdi) = eq0 m j := by
    rw [show reg d7 .rsi = _ from hm7'.regs .rsi _ si7, show reg d7 .rdi = _ from hm7'.regs .rdi _ di7]
    show pair ((Sym.load 0 (24 + 32) 8).eval _) (reg st6.data .r14) = _
    rw [ld7 24 (by decide), kA6 24 (by decide) (by decide), w0 24 (FieldPowers.hi (zmOf m j)) (by simp), r14e]
    exact eq0_pair m j
  have pb7 : pair (reg d7 .rcx) (reg d7 .rdx) = (pO m j s).1.2 := by
    rw [show reg d7 .rcx = _ from hm7'.regs .rcx _ cx7, show reg d7 .rdx = _ from hm7'.regs .rdx _ dx7]
    show pair ((Sym.load 0 (304 + 32) 8).eval _) ((Sym.load 0 (296 + 32) 8).eval _) = _
    rw [ld7 304 (by decide), ld7 296 (by decide), kA6 304 (by decide) (by decide), kA6 296 (by decide) (by decide),
      w0 304 (FieldPowers.hi (pO m j s).1.2) (by simp [eW]), w0 296 (FieldPowers.lo (pO m j s).1.2) (by simp [eW]),
        pair_lohi]
  refine call_leaf hpc7 hc.mul hP7 fun st8 hpc8 hsp8 hq8 => ?_
  obtain ⟨hd8, hax8, hdx8, hsv8⟩ := hQ7 st8.data hq8
  rw [pa7, pb7] at hax8 hdx8
  obtain ⟨hB8, hf8, hk8⟩ := after_mul (pc := st8.pc) hpre hB6 (by decide) hf7 hk7 hm7'.df hsp7
    (kp7' .rbp (by simp)) hd8 hsv8 hsp8
  have cs8 : ∀ q, calleeSaved q = true → reg st8.data q = reg d7 q := hsv8.1
  have hfA8 : SameOutside st.data.dmem st8.data.dmem (XL K m limA) := (hfA6.trans hf8).mono fun q hq =>
    hq.elim id fun hx => .inl (xof_sub (l := [(0, 24, 32), (0, 48, 56), (0, 96, 104), (0, 768, 776)]) (l' := limA)
      (by decide) hx)
  have kA8 : ∀ o, o + 8 ≤ 800 → missW limA o = true → word st8.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
    fun o ho hm => kwL hpre hfA8 ho hm
  have hfB8 : SameOutside d3.dmem st8.data.dmem (XL K m limB) := ((hf4.trans hf6).trans hf8).mono fun q hq =>
    hq.elim (fun hq => hq.elim .inr fun hx => .inl (xof_sub (l := [(0, 24, 32)]) (l' := limB) (by decide) hx))
      fun hx => .inl (xof_sub (l := [(0, 24, 32), (0, 48, 56), (0, 96, 104), (0, 768, 776)]) (l' := limB)
        (by decide) hx)
  have hk08 : Kept st.data.dmem st8.data.dmem :=
    fun q hq => hk8 q (hk6 q (hk4 q (hk3 q (hk2 q hq))))
  have hL : ∀ q, XL K m limA q → Lo K m q := fun q hq => (xl_lo hpre (by decide) hq).1
  have e7 : ∀ o, o + 8 ≤ 800 → word st8.data.dmem (fa m o) = (loadSym w564.S0.mem 0 (o + 32) 8).eval
      (Env.ofMachine st6.data [(R0 m, 832)] (fun _ => 0) (Host.addrOf (k + 591)).toBitVec) := fun o ho => by
    rw [hd8, ← r0_add]
    exact hm7'.word hwf7 (r := 0) (sz := 832) (by rw [rg7]; rfl) rfl (by omega)
  have e3 : ∀ o, o + 8 ≤ 800 → missW limB o = true → word st8.data.dmem (fa m o) =
      (loadSym w545.S0.mem 0 (o + 32) 8).eval
        (Env.ofMachine st2.data [(R0 m, 832)] (fun _ => 0) (Host.addrOf (k + 558)).toBitVec) := fun o ho hm => by
    rw [kwL hpre hfB8 ho hm, ← r0_add]
    exact hm3'.word hwf3 (r := 0) (sz := 832) (by rw [rg3]; rfl) rfl (by omega)
  have r16 : word st6.data.dmem (fa m 16) = FieldPowers.lo (pO m j s).1.1 := by
    have h46 : word st6.data.dmem (fa m 16) = word st4.data.dmem (fa m 16) := kw hpre hf6 (o := 16) (by decide)
      (by decide)
    have h24 : word st4.data.dmem (fa m 16) = word st2.data.dmem (fa m 16) :=
      kwL hpre (lim := [(0, 24, 32), (0, 120, 128), (0, 152, 160)]) hf04 (by decide) (by decide)
    rw [h46, h24, w16]
  have r13v : reg st8.data .r13 = FieldPowers.lo (p01 m j s).1 := by
    rw [cs8 .r13 rfl, show reg d7 .r13 = _ from hm7'.regs .r13 _ r137, hp0]
    show (Sym.load 0 (16 + 32) 8).eval _ = _
    rw [ld7 16 (by decide), r16]
  have rbxv : reg st8.data .rbx = FieldPowers.hi (p01 m j s).1 := by
    rw [cs8 .rbx rfl, show reg d7 .rbx = _ from hm7'.regs .rbx _ bx7, hp0]
    show reg st6.data .r12 = _
    rw [cs6 .r12 rfl, kp5' .r12 (by simp), cs4 .r12 rfl, kp3' .r12 (by simp), cs2 .r12 rfl, e12]
  have r14v : reg st8.data .r14 = FieldPowers.lo (pO m j s).1.2 := by
    rw [cs8 .r14 rfl, show reg d7 .r14 = _ from hm7'.regs .r14 _ r147]
    show (Sym.load 0 (296 + 32) 8).eval _ = _
    rw [ld7 296 (by decide), kA6 296 (by decide) (by decide), w0 296 (FieldPowers.lo (pO m j s).1.2) (by simp [eW])]
  have r12v : reg st8.data .r12 = FieldPowers.hi (pO m j s).1.2 := by
    rw [cs8 .r12 rfl, show reg d7 .r12 = _ from hm7'.regs .r12 _ r127]
    show (Sym.load 0 (304 + 32) 8).eval _ = _
    rw [ld7 304 (by decide), kA6 304 (by decide) (by decide), w0 304 (FieldPowers.hi (pO m j s).1.2) (by simp [eW])]
  have r15v : reg st8.data .r15 = BitVec.ofNat 64 (mOf m j) := by
    rw [cs8 .r15 rfl, kp7' .r15 (by simp), cs6 .r15 rfl, show reg d5 .r15 = _ from hm5'.regs .r15 _ r155]
    show (Sym.load 0 (192 + 32) 8).eval _ = _
    rw [ld5 192 (by decide), kA4 192 (by decide) (by decide), w0 192 (BitVec.ofNat 64 (mOf m j)) (by simp)]
  refine .done _ ⟨hpc8, hB8, h.lt, ?_, ?_,
    inRounds_keep hpre h.rd (fun _ hr => pow_dvd8 hr) hfA8 (fun q hq => xl_lo hpre (by decide) hq) hk08 hB.psSt, ?_⟩
  · simp only [List.cons.injEq, and_true]
    exact ⟨hax8, hdx8, r13v, rbxv, r14v, r12v, r15v⟩
  · intro p hp
    simp only [wsP, wsN, eW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (((((((rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl) |
      rfl | rfl
    · exact (kA8 160 (by decide) (by decide)).trans (w0 _ _ (by simp [wsN]))
    · exact (kA8 624 (by decide) (by decide)).trans (w0 _ _ (by simp [wsN]))
    · exact (kA8 192 (by decide) (by decide)).trans (w0 _ _ (by simp))
    · exact (kA8 680 (by decide) (by decide)).trans (w0 _ _ (by simp))
    · exact (kA8 296 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kA8 304 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kA8 40 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kA8 32 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kA8 96 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kA8 128 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · show word st8.data.dmem (fa m 16) = _
      rw [e7 16 (by decide), m48]; exact hax6
    · show word st8.data.dmem (fa m 736) = _
      rw [e7 736 (by decide), m768]; exact hdx6
    · show word st8.data.dmem (fa m 88) = _
      rw [e3 88 (by decide) (by decide), m120, hp0]; exact hax2
    · show word st8.data.dmem (fa m 120) = _
      rw [e3 120 (by decide) (by decide), m152, hp0]; exact hdx2
    · show word st8.data.dmem (fa m 64) = _
      rw [e7 64 (by decide), m96, eq0_lo]; exact r14e
    · exact (kA8 24 (by decide) (by decide)).trans (w0 _ _ (by simp))
  · show Cont _ _ _ (psAt m st8.data.dmem)
    rw [ps_lo hB hfA8 hL]
    exact h.cont

end

end

end X86.Pilot.ConstraintsProvePoly3
